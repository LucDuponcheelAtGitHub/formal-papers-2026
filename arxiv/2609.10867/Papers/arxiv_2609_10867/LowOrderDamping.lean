module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Adarsh Ganeshram, Valentin Duruisseaux, and
Anima Anandkumar, "Self-Similar Singularity of the Euler Equations on R^3",
arXiv:2609.10867 (v2), https://arxiv.org/abs/2609.10867v2. Original paper copyright (c) 2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2609_10867.Linearization
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Low-Order Signed Damping Matrix, Analytic Tail Closure, and Localized Estimates

Low-order signed linear damping estimate for the linearized axisymmetric Euler perturbation
operator $\mathcal{L}$ from `arXiv:2609.10867v2`: real Hermitian largest-eigenvalue Rayleigh
theory, weighted transport damping coefficient and 2D meridional half-plane integration by parts,
exact 28-term low-order operator split and symmetric $3 \times 3$ damping matrix
$\mathbb{M}_{\mathcal{L}}$, analytic far-field tail closure across four radial continuation
families, meridional fixed points, localized matrix splitting, and $L^\infty$/$L^2$ local
concentration bounds.

## Main declarations

* `maxHermitianEigenvalue`, `dotProduct_mulVec_le_maxHermitianEigenvalue`,
  `maxHermitianEigenvalue_lt_zero_iff`, `maxHermitianEigenvalue_diagonal`
* `transportDampingCoeff`, `mul_transportDampingCoeff_eq_div`, `transport_pointwise_flux_identity`,
  `weightedInner_transport_eq`, `weightedInner_refTransport_eq`
* `weightedLowOrderState`, `lowOrderDampingMat`, `isHermitian_lowOrderDampingMat`,
  `lowOrderRetainedVec`, `lowOrderRemainderVec`,
  `linearizedVec_eq_transport_add_retained_add_remainder`,
  `vecWeightedInner_transport_add_retained_eq_matrix`
* `computationalBox`, `lowOrderDampingMat_tail`, `maxHermitianEigenvalue_tail_le_of_scalar_bound`,
  `radial_log_transport_formula`, `radial_tail_factor_bounds`, `tail_exponential_decay_closes`,
  `tail_algebraic_decay_closes`, `tail_algebraic_growth_closes`,
  `tail_algebraic_growth_p_one_closes`, `tail_compatible_growth_nonempty_iff`,
  `tail_exponential_growth_unbounded`
* `IsMeridionalFixedPoint`, `transportDampingCoeff_eq_of_isMeridionalFixedPoint`,
  `localizedLowOrderMatConst`, `localizedHighOrderLossConst`,
  `integral_dotProduct_lowOrderDampingMat_localized_le`, `local_concentration_of_pointwise_bound`,
  `local_concentration_of_L2_bound`, `exists_smooth_strict_lowOrderDampingMat_witness`

## Source correspondence

* Source preprint: `arXiv:2609.10867v2` (`main_short_version.tex` lines 1004–1015;
  `main_supplemental.tex` Sections 4.1–4.4 and Section 12.1).
* `\label{sssec:numerical-low-order-signed-damping}`, `\label{app:low-order-linear-setup}` —
  `transportDampingCoeff`, `weightedInner_transport_eq`, `weightedInner_refTransport_eq`,
  `lowOrderDampingMat`, `lowOrderRetainedVec`, `lowOrderRemainderVec`,
  `linearizedVec_eq_transport_add_retained_add_remainder`,
  `vecWeightedInner_transport_add_retained_eq_matrix`.
* `\label{sssec:low-order-linear-tail-closure}`, `\label{app:tail-weight-models}` —
  `computationalBox`, `lowOrderDampingMat_tail`, `maxHermitianEigenvalue_tail_le_of_scalar_bound`,
  `radial_log_transport_formula`, `tail_exponential_decay_closes`, `tail_algebraic_decay_closes`,
  `tail_algebraic_growth_closes`, `tail_exponential_growth_unbounded`.
* `\label{sssec:numerical-low-transport-points}`, `\label{sssec:localized-matrix-certificate}` —
  `IsMeridionalFixedPoint`, `transportDampingCoeff_eq_of_isMeridionalFixedPoint`,
  `integral_dotProduct_lowOrderDampingMat_localized_le`, `local_concentration_of_pointwise_bound`,
  `local_concentration_of_L2_bound`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2609_10867

open Filter Matrix MeasureTheory Set TauCeti.PDE
open scoped ContDiff ENNReal Function Real RealInnerProductSpace Topology

/-! ### 1. Real Hermitian largest-eigenvalue API -/

/-- Largest real eigenvalue of a Hermitian matrix on a nonempty finite index type. -/
def maxHermitianEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hM.eigenvalues
theorem maxHermitianEigenvalue_def {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    maxHermitianEigenvalue hM = Finset.univ.sup' Finset.univ_nonempty hM.eigenvalues := rfl

/-- Equality of `maxHermitianEigenvalue` across equal Hermitian matrices. -/
theorem maxHermitianEigenvalue_congr {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M₁ M₂ : Matrix ι ι ℝ} (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian) (h : M₁ = M₂) :
    maxHermitianEigenvalue hM₁ = maxHermitianEigenvalue hM₂ := by subst h; rfl

private lemma eigenvectorBasis_dotProduct_ite {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (j k : ι) :
    dotProduct (hM.eigenvectorBasis j).ofLp (hM.eigenvectorBasis k).ofLp =
      if j = k then 1 else 0 := by
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
    (orthonormal_iff_ite (𝕜 := ℝ)).mp hM.eigenvectorBasis.orthonormal j k

private lemma eigenvector_dotProduct_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (k : ι) :
    dotProduct (hM.eigenvectorBasis k).ofLp (hM.eigenvectorBasis k).ofLp = 1 := by
  simpa using eigenvectorBasis_dotProduct_ite hM k k

/-- Spectral Rayleigh upper bound: $\eta^\top M \eta \le \lambda_{\max}(M) (\eta^\top \eta)$. -/
theorem dotProduct_mulVec_le_maxHermitianEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (η : ι → ℝ) :
    dotProduct η (M *ᵥ η) ≤ maxHermitianEigenvalue hM * dotProduct η η := by
  let b := hM.eigenvectorBasis; let c : ι → ℝ := fun k ↦ inner ℝ (b k) (WithLp.toLp 2 η)
  have hη_eq : η = ∑ k : ι, c k • (b k).ofLp := by
    ext i; simpa [c, Finset.sum_apply, Pi.smul_apply] using
      congrFun (congrArg WithLp.ofLp (b.sum_repr' (WithLp.toLp 2 η)).symm) i
  have hMv : M *ᵥ η = ∑ k : ι, (c k * hM.eigenvalues k) • (b k).ofLp := by
    rw [hη_eq, Matrix.mulVec_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Matrix.mulVec_smul, hM.mulVec_eigenvectorBasis k, smul_smul]
  have hbilin (a d : ι → ℝ) :
      dotProduct (∑ j : ι, a j • (b j).ofLp) (∑ k : ι, d k • (b k).ofLp) = ∑ j : ι, a j * d j := by
    rw [sum_dotProduct]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_dotProduct, smul_eq_mul, dotProduct_sum]; congr 1
    rw [Finset.sum_eq_single j]
    · rw [dotProduct_smul, smul_eq_mul, eigenvector_dotProduct_self, mul_one]
    · intro k _ hkj
      rw [dotProduct_smul, smul_eq_mul, eigenvectorBasis_dotProduct_ite]; simp [hkj.symm]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  have hquad : dotProduct η (M *ᵥ η) = ∑ k : ι, hM.eigenvalues k * c k ^ 2 := by
    rw [hMv, hη_eq, hbilin]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hnorm : dotProduct η η = ∑ k : ι, c k ^ 2 := by
    rw [hη_eq, hbilin]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hquad, hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_right (Finset.le_sup' hM.eigenvalues (Finset.mem_univ k)) (sq_nonneg _)

/-- **Pointwise damping sign equivalence**: $\lambda_{\max}(M) < 0$ iff
$\eta^\top M \eta < 0$ for every nonzero $\eta : \iota \to \mathbb{R}$. -/
theorem maxHermitianEigenvalue_lt_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    maxHermitianEigenvalue hM < 0 ↔ ∀ η : ι → ℝ, η ≠ 0 → dotProduct η (M *ᵥ η) < 0 := by
  refine ⟨fun hlt η hη ↦ ?_, fun hneg ↦ ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hη
    have hpos : 0 < dotProduct η η :=
      Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (η j)) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    nlinarith [dotProduct_mulVec_le_maxHermitianEigenvalue hM η]
  · rw [maxHermitianEigenvalue_def, Finset.sup'_lt_iff]; intro k _
    let w : ι → ℝ := (hM.eigenvectorBasis k).ofLp
    have hw1 : dotProduct w w = 1 := eigenvector_dotProduct_self hM k
    have hw_ne : w ≠ 0 := fun h0 ↦ by
      rw [h0, dotProduct_zero] at hw1; exact zero_ne_one hw1
    have hlt := hneg w hw_ne
    have hMw : M *ᵥ w = hM.eigenvalues k • w := hM.mulVec_eigenvectorBasis k
    rw [hMw, dotProduct_smul, smul_eq_mul, hw1, mul_one] at hlt
    exact hlt

/-- Largest eigenvalue of a real diagonal matrix equals the maximum of its diagonal entries. -/
theorem maxHermitianEigenvalue_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (d : ι → ℝ) :
    maxHermitianEigenvalue (Matrix.isHermitian_diagonal d) =
      Finset.univ.sup' Finset.univ_nonempty d := by
  set D := Matrix.diagonal d; set hD := Matrix.isHermitian_diagonal d
  refine le_antisymm ?_ ?_
  · rw [maxHermitianEigenvalue_def, Finset.sup'_le_iff]; intro k _
    let w : ι → ℝ := (hD.eigenvectorBasis k).ofLp
    have hww : dotProduct w w = 1 := eigenvector_dotProduct_self hD k
    have hDw : ∑ i : ι, d i * w i ^ 2 = hD.eigenvalues k := by
      calc ∑ i : ι, d i * w i ^ 2 = dotProduct w (D *ᵥ w) := by
            simp only [dotProduct, D, Matrix.mulVec_diagonal]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = hD.eigenvalues k := by
            rw [hD.mulVec_eigenvectorBasis k, dotProduct_smul, smul_eq_mul, hww, mul_one]
    have hsum_w : ∑ i : ι, w i ^ 2 = 1 := by simpa [dotProduct, sq] using hww
    rw [← hDw, ← mul_one (Finset.univ.sup' Finset.univ_nonempty d), ← hsum_w, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (Finset.le_sup' d (Finset.mem_univ i)) (sq_nonneg _)
  · rw [Finset.sup'_le_iff]; intro i _
    have hray := dotProduct_mulVec_le_maxHermitianEigenvalue hD (Pi.single i 1)
    simpa [D, dotProduct, Matrix.mulVec_diagonal, Pi.single_apply] using hray

/-! ### 2. Weighted transport coefficient and 2D half-plane integration by parts -/

/-- Weighted transport damping coefficient
$\frac{1}{2}(\partial_r G_r + \partial_z G_z + G_r \partial_r \log \varphi +
G_z \partial_z \log \varphi)$. -/
def transportDampingCoeff (G_r G_z φ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * (partialRho G_r q + partialZ G_z q +
    G_r q * partialRho (fun p ↦ Real.log (φ p)) q +
    G_z q * partialZ (fun p ↦ Real.log (φ p)) q)
theorem transportDampingCoeff_def (G_r G_z φ : ℝ × ℝ → ℝ) :
    transportDampingCoeff G_r G_z φ = fun q ↦ (1 / 2 : ℝ) * (partialRho G_r q + partialZ G_z q +
      G_r q * partialRho (fun p ↦ Real.log (φ p)) q +
      G_z q * partialZ (fun p ↦ Real.log (φ p)) q) := rfl
@[simp, grind =] theorem transportDampingCoeff_apply (G_r G_z φ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    transportDampingCoeff G_r G_z φ q = (1 / 2 : ℝ) * (partialRho G_r q + partialZ G_z q +
      G_r q * partialRho (fun p ↦ Real.log (φ p)) q +
      G_z q * partialZ (fun p ↦ Real.log (φ p)) q) := rfl

/-- Radial logarithmic derivative $\partial_r \log \varphi(q) = \partial_r \varphi(q) / \varphi(q)$
for positive differentiable $\varphi$. -/
theorem partialRho_log_of_pos {φ : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hφ : 0 < φ q) (hdiff : DifferentiableAt ℝ φ q) :
    partialRho (fun p ↦ Real.log (φ p)) q = partialRho φ q / φ q := by
  rw [partialRho_def, partialRho_def]; exact ((hasDerivAt_partialRho_slice hdiff).log hφ.ne').deriv

/-- Axial logarithmic derivative $\partial_z \log \varphi(q) = \partial_z \varphi(q) / \varphi(q)$
for positive differentiable $\varphi$. -/
theorem partialZ_log_of_pos {φ : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hφ : 0 < φ q) (hdiff : DifferentiableAt ℝ φ q) :
    partialZ (fun p ↦ Real.log (φ p)) q = partialZ φ q / φ q := by
  rw [partialZ_def, partialZ_def]; exact ((hasDerivAt_partialZ_slice hdiff).log hφ.ne').deriv

/-- Expanded product form $\varphi(q)\,D(q) = \frac{1}{2}(\varphi(\partial_r G_r + \partial_z G_z) +
G_r \partial_r \varphi + G_z \partial_z \varphi)$ for positive differentiable $\varphi$. -/
theorem mul_transportDampingCoeff_eq {G_r G_z φ : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hφ : 0 < φ q) (hφ_diff : DifferentiableAt ℝ φ q) :
    φ q * transportDampingCoeff G_r G_z φ q =
      (1 / 2 : ℝ) * (φ q * (partialRho G_r q + partialZ G_z q) +
        G_r q * partialRho φ q + G_z q * partialZ φ q) := by
  rw [transportDampingCoeff_apply, partialRho_log_of_pos hφ hφ_diff,
    partialZ_log_of_pos hφ hφ_diff]; field_simp [hφ.ne']

/-- Divergence reformulation $\varphi(q)\, D(q) = \frac{1}{2}(\partial_r(G_r\varphi)(q) +
\partial_z(G_z\varphi)(q))$ for positive differentiable $\varphi$ and differentiable
$(G_r, G_z)$. -/
theorem mul_transportDampingCoeff_eq_div {G_r G_z φ : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hφ : 0 < φ q) (hφ_diff : DifferentiableAt ℝ φ q)
    (hGr_diff : DifferentiableAt ℝ G_r q) (hGz_diff : DifferentiableAt ℝ G_z q) :
    φ q * transportDampingCoeff G_r G_z φ q =
      (1 / 2 : ℝ) * (partialRho (fun p ↦ G_r p * φ p) q + partialZ (fun p ↦ G_z p * φ p) q) := by
  have hGrφ : partialRho (fun p ↦ G_r p * φ p) q =
      partialRho G_r q * φ q + G_r q * partialRho φ q := by
    rw [partialRho_def]
    simpa only [Prod.mk.eta] using ((hasDerivAt_partialRho_slice hGr_diff).fun_mul
      (hasDerivAt_partialRho_slice hφ_diff)).deriv
  have hGzφ : partialZ (fun p ↦ G_z p * φ p) q =
      partialZ G_z q * φ q + G_z q * partialZ φ q := by
    rw [partialZ_def]
    simpa only [Prod.mk.eta] using ((hasDerivAt_partialZ_slice hGz_diff).fun_mul
      (hasDerivAt_partialZ_slice hφ_diff)).deriv
  rw [mul_transportDampingCoeff_eq hφ hφ_diff, hGrφ, hGzφ]; ring

/-- Pointwise transport flux identity: $(-G_r \partial_r f - G_z \partial_z f) f \varphi =
-\frac{1}{2}(\partial_r(G_r f^2 \varphi) + \partial_z(G_z f^2 \varphi)) + f^2 \varphi D$. -/
theorem transport_pointwise_flux_identity {G_r G_z φ f : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hφ : 0 < φ q) (hφ_diff : DifferentiableAt ℝ φ q)
    (hGr_diff : DifferentiableAt ℝ G_r q) (hGz_diff : DifferentiableAt ℝ G_z q)
    (hf_diff : DifferentiableAt ℝ f q) :
    (-G_r q * partialRho f q - G_z q * partialZ f q) * f q * φ q =
      -(1 / 2 : ℝ) * (partialRho (fun p ↦ G_r p * f p ^ 2 * φ p) q +
          partialZ (fun p ↦ G_z p * f p ^ 2 * φ p) q) +
        f q ^ 2 * φ q * transportDampingCoeff G_r G_z φ q := by
  have hfr : partialRho (fun p ↦ G_r p * f p ^ 2 * φ p) q =
      (partialRho G_r q * f q ^ 2 + G_r q * (2 * f q * partialRho f q)) * φ q +
        G_r q * f q ^ 2 * partialRho φ q := by
    rw [partialRho_def]
    have hd := (((hasDerivAt_partialRho_slice hGr_diff).fun_mul
      ((hasDerivAt_partialRho_slice hf_diff).fun_pow 2)).fun_mul
      (hasDerivAt_partialRho_slice hφ_diff)).deriv
    simp only [Prod.mk.eta] at hd
    exact hd.trans (by ring)
  have hfz : partialZ (fun p ↦ G_z p * f p ^ 2 * φ p) q =
      (partialZ G_z q * f q ^ 2 + G_z q * (2 * f q * partialZ f q)) * φ q +
        G_z q * f q ^ 2 * partialZ φ q := by
    rw [partialZ_def]
    have hd := (((hasDerivAt_partialZ_slice hGz_diff).fun_mul
      ((hasDerivAt_partialZ_slice hf_diff).fun_pow 2)).fun_mul
      (hasDerivAt_partialZ_slice hφ_diff)).deriv
    simp only [Prod.mk.eta] at hd
    exact hd.trans (by ring)
  rw [hfr, hfz,
    show f q ^ 2 * φ q * transportDampingCoeff G_r G_z φ q =
      f q ^ 2 * (φ q * transportDampingCoeff G_r G_z φ q) by ring,
    mul_transportDampingCoeff_eq hφ hφ_diff]
  ring

private lemma measurableSet_halfPlane : MeasurableSet {q : ℝ × ℝ | 0 ≤ q.1} :=
  measurableSet_le measurable_const measurable_fst
private lemma halfPlaneMeasure_eq_prod :
    halfPlaneMeasure = (volume.restrict (Ici (0 : ℝ))).prod volume := by
  rw [halfPlaneMeasure_def, Measure.volume_eq_prod,
    show {q : ℝ × ℝ | 0 ≤ q.1} = Ici (0 : ℝ) ×ˢ (univ : Set ℝ) from by ext q; simp,
    ← Measure.prod_restrict, Measure.restrict_univ]

/-- **2D half-plane weighted transport integration-by-parts identity**:
under $G_r(0, z) = 0$, positivity and differentiability on $\{0 \le r\}$, integrability of the
flux derivatives and quadratic terms, and 1D boundary decay at infinity,
$\langle -G_r \partial_r f - G_z \partial_z f, f \rangle_\varphi =
\int_{\mathbb{D}} f^2 \varphi \, D(G_r, G_z, \varphi)\,dr\,dz$. -/
theorem weightedInner_transport_eq {G_r G_z φ f : ℝ × ℝ → ℝ}
    (hGr0 : ∀ z : ℝ, G_r (0, z) = 0)
    (hφ_pos : ∀ q : ℝ × ℝ, 0 ≤ q.1 → 0 < φ q)
    (hφ_diff : ∀ q : ℝ × ℝ, 0 ≤ q.1 → DifferentiableAt ℝ φ q)
    (hGr_diff : ∀ q : ℝ × ℝ, 0 ≤ q.1 → DifferentiableAt ℝ G_r q)
    (hGz_diff : ∀ q : ℝ × ℝ, 0 ≤ q.1 → DifferentiableAt ℝ G_z q)
    (hf_diff : ∀ q : ℝ × ℝ, 0 ≤ q.1 → DifferentiableAt ℝ f q)
    (h_rhs_int : Integrable (fun q ↦ f q ^ 2 * φ q * transportDampingCoeff G_r G_z φ q)
      halfPlaneMeasure)
    (h_fluxR_int : Integrable (fun q ↦ partialRho (fun p ↦ G_r p * f p ^ 2 * φ p) q)
      halfPlaneMeasure)
    (h_fluxZ_int : Integrable (fun q ↦ partialZ (fun p ↦ G_z p * f p ^ 2 * φ p) q)
      halfPlaneMeasure)
    (h_decayR : ∀ᵐ z ∂volume,
      Tendsto (fun r ↦ G_r (r, z) * f (r, z) ^ 2 * φ (r, z)) atTop (𝓝 0))
    (h_decayZ_bot : ∀ r : ℝ, 0 ≤ r →
      Tendsto (fun z ↦ G_z (r, z) * f (r, z) ^ 2 * φ (r, z)) atBot (𝓝 0))
    (h_decayZ_top : ∀ r : ℝ, 0 ≤ r →
      Tendsto (fun z ↦ G_z (r, z) * f (r, z) ^ 2 * φ (r, z)) atTop (𝓝 0)) :
    weightedInner φ (fun q ↦ -G_r q * partialRho f q - G_z q * partialZ f q) f =
      ∫ q, f q ^ 2 * φ q * transportDampingCoeff G_r G_z φ q ∂halfPlaneMeasure := by
  have hpt : ∀ᵐ q ∂halfPlaneMeasure,
      (-G_r q * partialRho f q - G_z q * partialZ f q) * f q * φ q =
        (-(1 / 2 : ℝ) * partialRho (fun p ↦ G_r p * f p ^ 2 * φ p) q +
          f q ^ 2 * φ q * transportDampingCoeff G_r G_z φ q) -
          (1 / 2 : ℝ) * partialZ (fun p ↦ G_z p * f p ^ 2 * φ p) q := by
    filter_upwards [self_mem_ae_restrict measurableSet_halfPlane] with q hq
    linarith [transport_pointwise_flux_identity (hφ_pos q hq) (hφ_diff q hq) (hGr_diff q hq)
      (hGz_diff q hq) (hf_diff q hq)]
  have hfluxR_zero : ∫ q, partialRho (fun p ↦ G_r p * f p ^ 2 * φ p) q ∂halfPlaneMeasure = 0 := by
    rw [halfPlaneMeasure_eq_prod, integral_prod_symm _ (halfPlaneMeasure_eq_prod ▸ h_fluxR_int)]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [(halfPlaneMeasure_eq_prod ▸ h_fluxR_int).prod_left_ae, h_decayR] with z hz htz
    rw [← setIntegral_congr_set Ioi_ae_eq_Ici]
    have hz' := hz.mono_measure (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)
    have hderivR : ∀ r ∈ Ici (0 : ℝ), HasDerivAt (fun x ↦ G_r (x, z) * f (x, z) ^ 2 * φ (x, z))
        (partialRho (fun p ↦ G_r p * f p ^ 2 * φ p) (r, z)) r := fun r hr ↦
      hasDerivAt_partialRho_slice
        (((hGr_diff (r, z) hr).mul ((hf_diff (r, z) hr).pow 2)).mul (hφ_diff (r, z) hr))
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderivR hz' htz]; simp [hGr0 z]
  have hfluxZ_zero : ∫ q, partialZ (fun p ↦ G_z p * f p ^ 2 * φ p) q ∂halfPlaneMeasure = 0 := by
    rw [halfPlaneMeasure_eq_prod, integral_prod _ (halfPlaneMeasure_eq_prod ▸ h_fluxZ_int)]
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    have hint_ae := (halfPlaneMeasure_eq_prod ▸ h_fluxZ_int).prod_right_ae
    rw [ae_restrict_iff' measurableSet_Ici] at hint_ae
    filter_upwards [hint_ae] with r hr_int hr
    have hderivZ : ∀ z : ℝ, HasDerivAt (fun y ↦ G_z (r, y) * f (r, y) ^ 2 * φ (r, y))
        (partialZ (fun p ↦ G_z p * f p ^ 2 * φ p) (r, z)) z := fun z ↦
      hasDerivAt_partialZ_slice
        (((hGz_diff (r, z) hr).mul ((hf_diff (r, z) hr).pow 2)).mul (hφ_diff (r, z) hr))
    rw [integral_of_hasDerivAt_of_tendsto hderivZ (hr_int hr) (h_decayZ_bot r hr)
      (h_decayZ_top r hr), sub_self]
  let A := fun q ↦ -(1 / 2 : ℝ) * partialRho (fun p ↦ G_r p * f p ^ 2 * φ p) q
  let B := fun q ↦ f q ^ 2 * φ q * transportDampingCoeff G_r G_z φ q
  let C := fun q ↦ (1 / 2 : ℝ) * partialZ (fun p ↦ G_z p * f p ^ 2 * φ p) q
  have hA : Integrable A halfPlaneMeasure := h_fluxR_int.const_mul _
  have hB : Integrable B halfPlaneMeasure := h_rhs_int
  have hC : Integrable C halfPlaneMeasure := h_fluxZ_int.const_mul _
  have hAB : Integrable (fun q ↦ A q + B q) halfPlaneMeasure := hA.add hB
  have hsplit : ∫ q, (A q + B q - C q) ∂halfPlaneMeasure =
      (∫ q, A q ∂halfPlaneMeasure + ∫ q, B q ∂halfPlaneMeasure) - ∫ q, C q ∂halfPlaneMeasure := by
    rw [integral_sub hAB hC, integral_add hA hB]
  rw [weightedInner_def, integral_congr_ae hpt]
  change ∫ q, (A q + B q - C q) ∂halfPlaneMeasure = _
  rw [hsplit]; dsimp only [A, B, C]
  rw [integral_const_mul, integral_const_mul, hfluxR_zero, hfluxZ_zero]; ring

/-- Specialization of `weightedInner_transport_eq` to the reference transport field
$(G_r, G_z) = (\mathrm{refTransportR}\;\lambda\;\bar\psi,
\mathrm{refTransportZ}\;\lambda\;\bar C\;\bar\psi)$, automatically discharging $G_r(0, z) = 0$. -/
theorem weightedInner_refTransport_eq {lam CBar : ℝ} {ψBar φ f : ℝ × ℝ → ℝ}
    (hψBar : ∀ q : ℝ × ℝ, 0 ≤ q.1 → ContDiffAt ℝ 2 ψBar q)
    (hφ_pos : ∀ q : ℝ × ℝ, 0 ≤ q.1 → 0 < φ q)
    (hφ_diff : ∀ q : ℝ × ℝ, 0 ≤ q.1 → DifferentiableAt ℝ φ q)
    (hf_diff : ∀ q : ℝ × ℝ, 0 ≤ q.1 → DifferentiableAt ℝ f q)
    (h_rhs_int : Integrable (fun q ↦ f q ^ 2 * φ q *
      transportDampingCoeff (refTransportR lam ψBar) (refTransportZ lam CBar ψBar) φ q)
      halfPlaneMeasure)
    (h_fluxR_int : Integrable (fun q ↦
      partialRho (fun p ↦ refTransportR lam ψBar p * f p ^ 2 * φ p) q) halfPlaneMeasure)
    (h_fluxZ_int : Integrable (fun q ↦
      partialZ (fun p ↦ refTransportZ lam CBar ψBar p * f p ^ 2 * φ p) q) halfPlaneMeasure)
    (h_decayR : ∀ᵐ z ∂volume,
      Tendsto (fun r ↦ refTransportR lam ψBar (r, z) * f (r, z) ^ 2 * φ (r, z)) atTop (𝓝 0))
    (h_decayZ_bot : ∀ r : ℝ, 0 ≤ r →
      Tendsto (fun z ↦ refTransportZ lam CBar ψBar (r, z) * f (r, z) ^ 2 * φ (r, z)) atBot (𝓝 0))
    (h_decayZ_top : ∀ r : ℝ, 0 ≤ r →
      Tendsto (fun z ↦ refTransportZ lam CBar ψBar (r, z) * f (r, z) ^ 2 * φ (r, z)) atTop (𝓝 0)) :
    weightedInner φ (fun q ↦ -refTransportR lam ψBar q * partialRho f q -
        refTransportZ lam CBar ψBar q * partialZ f q) f =
      ∫ q, f q ^ 2 * φ q *
        transportDampingCoeff (refTransportR lam ψBar) (refTransportZ lam CBar ψBar) φ q
        ∂halfPlaneMeasure := by
  have hGr_diff : ∀ q, 0 ≤ q.1 → DifferentiableAt ℝ (refTransportR lam ψBar) q := fun q hq ↦ by
    rw [refTransportR_def, meridianVelR_def]
    exact (differentiableAt_fst.const_mul lam).add (differentiableAt_fst.neg.mul
      ((contDiffAt_partialZ (hψBar q hq) (by norm_num)).differentiableAt one_ne_zero))
  have hGz_diff : ∀ q, 0 ≤ q.1 → DifferentiableAt ℝ (refTransportZ lam CBar ψBar) q := fun q hq ↦ by
    rw [refTransportZ_def, meridianVelZ_def]
    exact ((differentiableAt_snd.const_mul lam).add_const CBar).add
      ((((hψBar q hq).differentiableAt (by norm_num)).const_mul 2).add (differentiableAt_fst.mul
        ((contDiffAt_partialRho (hψBar q hq) (by norm_num)).differentiableAt one_ne_zero)))
  exact weightedInner_transport_eq (refTransportR_zero_left lam ψBar) hφ_pos hφ_diff hGr_diff
    hGz_diff hf_diff h_rhs_int h_fluxR_int h_fluxZ_int h_decayR h_decayZ_bot h_decayZ_top

section TransportJacobian
variable (lam CBar : ℝ) {ψBar : ℝ × ℝ → ℝ} {q : ℝ × ℝ}

/-- Radial derivative $\partial_r G_r = \lambda + \partial_r \bar u^r$. -/
theorem partialRho_refTransportR (hψ : ContDiffAt ℝ 2 ψBar q) :
    partialRho (refTransportR lam ψBar) q = lam + partialRho (meridianVelR ψBar) q := by
  have hur : DifferentiableAt ℝ (meridianVelR ψBar) q := by
    rw [meridianVelR_def]
    exact differentiableAt_fst.neg.mul
      ((contDiffAt_partialZ hψ (by norm_num)).differentiableAt one_ne_zero)
  rw [partialRho_def, refTransportR_def]
  exact ((((hasDerivAt_id' q.1).const_mul lam).fun_add
    (hasDerivAt_partialRho_slice hur)).deriv).trans (by ring)

/-- Axial derivative $\partial_z G_r = \partial_z \bar u^r$. -/
theorem partialZ_refTransportR (ψBar : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    partialZ (refTransportR lam ψBar) q = partialZ (meridianVelR ψBar) q := by
  rw [partialZ_def, refTransportR_def]; simp only [deriv_const_add]; rfl

/-- Radial derivative $\partial_r G_z = \partial_r \bar u^z$. -/
theorem partialRho_refTransportZ (ψBar : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    partialRho (refTransportZ lam CBar ψBar) q = partialRho (meridianVelZ ψBar) q := by
  rw [partialRho_def, refTransportZ_def]; simp only [deriv_const_add]; rfl

/-- Axial derivative $\partial_z G_z = \lambda + \partial_z \bar u^z$. -/
theorem partialZ_refTransportZ (hψ : ContDiffAt ℝ 2 ψBar q) :
    partialZ (refTransportZ lam CBar ψBar) q = lam + partialZ (meridianVelZ ψBar) q := by
  have huz : DifferentiableAt ℝ (meridianVelZ ψBar) q := by
    rw [meridianVelZ_def]
    exact ((hψ.differentiableAt (by norm_num)).const_mul 2).add (differentiableAt_fst.mul
      ((contDiffAt_partialRho hψ (by norm_num)).differentiableAt one_ne_zero))
  rw [partialZ_def, refTransportZ_def]
  exact (((((hasDerivAt_id' q.2).const_mul lam).add_const CBar).fun_add
    (hasDerivAt_partialZ_slice huz)).deriv).trans (by ring)

end TransportJacobian

/-! ### 3. Complete 28-term low-order decomposition and symmetric $3\times 3$ damping matrix -/

/-- Weighted low-order state vector
$d\xi(q) = (\Phi_\omega(q)^{1/2} v_\omega(q), \Phi_r(q)^{1/2} v_r(q), \Phi_z(q)^{1/2} v_z(q))$. -/
def weightedLowOrderState (Φ v : Fin 3 → (ℝ × ℝ → ℝ)) (q : ℝ × ℝ) : Fin 3 → ℝ :=
  fun i ↦ Real.sqrt (Φ i q) * v i q
theorem weightedLowOrderState_def (Φ v : Fin 3 → (ℝ × ℝ → ℝ)) (q : ℝ × ℝ) :
    weightedLowOrderState Φ v q = fun i ↦ Real.sqrt (Φ i q) * v i q := rfl
@[simp, grind =] theorem weightedLowOrderState_apply (Φ v : Fin 3 → (ℝ × ℝ → ℝ))
    (q : ℝ × ℝ) (i : Fin 3) :
    weightedLowOrderState Φ v q i = Real.sqrt (Φ i q) * v i q := rfl

/-- Integral identity $\int_{\mathbb{D}} |d\xi|^2\,dr\,dz = \mathfrak{E}_0(v)^2$ for
integrable nonnegative weights. -/
theorem integral_dotProduct_weightedLowOrderState {Φ v : Fin 3 → (ℝ × ℝ → ℝ)}
    (hΦ : ∀ i, ∀ᵐ q ∂halfPlaneMeasure, 0 ≤ Φ i q)
    (hint : ∀ i, Integrable (fun q ↦ v i q ^ 2 * Φ i q) halfPlaneMeasure) :
    ∫ q, dotProduct (weightedLowOrderState Φ v q) (weightedLowOrderState Φ v q)
        ∂halfPlaneMeasure =
      lowOrderEnergySq Φ v := by
  have hcomp_eq : ∀ i : Fin 3,
      (fun q ↦ Real.sqrt (Φ i q) ^ 2 * v i q ^ 2) =ᵐ[halfPlaneMeasure]
        fun q ↦ v i q ^ 2 * Φ i q := fun i ↦ by
    filter_upwards [hΦ i] with q hq; rw [Real.sq_sqrt hq, mul_comm]
  have hpt : (fun q ↦ dotProduct (weightedLowOrderState Φ v q) (weightedLowOrderState Φ v q)) =
      fun q ↦ ∑ i : Fin 3, Real.sqrt (Φ i q) ^ 2 * v i q ^ 2 := by
    ext q; simp only [dotProduct, weightedLowOrderState_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hpt, integral_finsetSum _ fun i _ ↦ (hint i).congr (hcomp_eq i).symm,
    lowOrderEnergySq_def, vecWeightedNormSq_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [weightedNormSq_def]; exact integral_congr_ae (hcomp_eq i)

/-- Explicit symmetric $3 \times 3$ low-order signed damping matrix
$\mathbb{M}_{\mathcal{L}}(q)$. -/
def lowOrderDampingMat (lam CBar cuBar cuRes : ℝ) (ψBar : ℝ × ℝ → ℝ)
    (Φ : Fin 3 → (ℝ × ℝ → ℝ)) (q : ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let D : Fin 3 → ℝ := fun i ↦
    transportDampingCoeff (refTransportR lam ψBar) (refTransportZ lam CBar ψBar) (Φ i) q
  let offRZ : ℝ := -(1 / 2 : ℝ) *
    (partialRho (meridianVelZ ψBar) q * Real.sqrt (Φ 1 q / Φ 2 q) +
      partialZ (meridianVelR ψBar) q * Real.sqrt (Φ 2 q / Φ 1 q))
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => D 0 + cuBar + cuRes - lam
    | 1, 1 => D 1 + 2 * partialZ ψBar q + cuBar + cuRes - lam - partialRho (meridianVelR ψBar) q
    | 2, 2 => D 2 + 2 * partialZ ψBar q + cuBar + cuRes - lam - partialZ (meridianVelZ ψBar) q
    | 1, 2 => offRZ
    | 2, 1 => offRZ
    | _, _ => 0

theorem lowOrderDampingMat_apply (lam CBar cuBar cuRes : ℝ) (ψBar : ℝ × ℝ → ℝ)
    (Φ : Fin 3 → (ℝ × ℝ → ℝ)) (q : ℝ × ℝ) (i j : Fin 3) :
    lowOrderDampingMat lam CBar cuBar cuRes ψBar Φ q i j =
      let D : Fin 3 → ℝ := fun k ↦
        transportDampingCoeff (refTransportR lam ψBar) (refTransportZ lam CBar ψBar) (Φ k) q
      let offRZ : ℝ := -(1 / 2 : ℝ) *
        (partialRho (meridianVelZ ψBar) q * Real.sqrt (Φ 1 q / Φ 2 q) +
          partialZ (meridianVelR ψBar) q * Real.sqrt (Φ 2 q / Φ 1 q))
      match i, j with
        | 0, 0 => D 0 + cuBar + cuRes - lam
        | 1, 1 => D 1 + 2 * partialZ ψBar q + cuBar + cuRes - lam - partialRho (meridianVelR ψBar) q
        | 2, 2 => D 2 + 2 * partialZ ψBar q + cuBar + cuRes - lam - partialZ (meridianVelZ ψBar) q
        | 1, 2 => offRZ
        | 2, 1 => offRZ
        | _, _ => 0 := rfl

/-- Symmetry (`IsHermitian`) of the $3 \times 3$ real matrix `lowOrderDampingMat`. -/
theorem isHermitian_lowOrderDampingMat (lam CBar cuBar cuRes : ℝ) (ψBar : ℝ × ℝ → ℝ)
    (Φ : Fin 3 → (ℝ × ℝ → ℝ)) (q : ℝ × ℝ) :
    (lowOrderDampingMat lam CBar cuBar cuRes ψBar Φ q).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lowOrderDampingMat]

/-- Retained non-transport linear couplings $\mathcal{S}_{\mathcal{L}} =
\{B_{\omega,1}, B_{r,1}, B_{r,2}, B_{z,1}, B_{z,2}\}$ acting pointwise on $v$. -/
def lowOrderRetainedVec (lam cuBar cuRes : ℝ) (ψBar : ℝ × ℝ → ℝ)
    (v : Fin 3 → (ℝ × ℝ → ℝ)) : Fin 3 → (ℝ × ℝ → ℝ) :=
  ![fun q ↦ (cuBar - lam + cuRes) * v 0 q,
    fun q ↦ (2 * partialZ ψBar q + cuBar - lam - partialRho (meridianVelR ψBar) q + cuRes) *
        v 1 q -
      partialRho (meridianVelZ ψBar) q * v 2 q,
    fun q ↦ -partialZ (meridianVelR ψBar) q * v 1 q +
      (2 * partialZ ψBar q + cuBar - lam - partialZ (meridianVelZ ψBar) q + cuRes) * v 2 q]

@[simp, grind =] theorem lowOrderRetainedVec_zero (lam cuBar cuRes : ℝ) (ψBar : ℝ × ℝ → ℝ)
    (v : Fin 3 → (ℝ × ℝ → ℝ)) (q : ℝ × ℝ) :
    lowOrderRetainedVec lam cuBar cuRes ψBar v 0 q = (cuBar - lam + cuRes) * v 0 q := rfl
@[simp, grind =] theorem lowOrderRetainedVec_one (lam cuBar cuRes : ℝ) (ψBar : ℝ × ℝ → ℝ)
    (v : Fin 3 → (ℝ × ℝ → ℝ)) (q : ℝ × ℝ) :
    lowOrderRetainedVec lam cuBar cuRes ψBar v 1 q =
      (2 * partialZ ψBar q + cuBar - lam - partialRho (meridianVelR ψBar) q + cuRes) *
          v 1 q -
        partialRho (meridianVelZ ψBar) q * v 2 q := rfl
@[simp, grind =] theorem lowOrderRetainedVec_two (lam cuBar cuRes : ℝ) (ψBar : ℝ × ℝ → ℝ)
    (v : Fin 3 → (ℝ × ℝ → ℝ)) (q : ℝ × ℝ) :
    lowOrderRetainedVec lam cuBar cuRes ψBar v 2 q =
      -partialZ (meridianVelR ψBar) q * v 1 q +
        (2 * partialZ ψBar q + cuBar - lam - partialZ (meridianVelZ ψBar) q + cuRes) *
          v 2 q := rfl

/-- Non-matrix low-order remainder vector summing the 23 terms outside
$\mathcal{S}_{\mathcal{L}}$ ($B_{\omega,2..8}$, $B_{r,3..10}$, $B_{z,3..10}$). -/
def lowOrderRemainderVec (uBar ωBar ψBar δu δψ : ℝ × ℝ → ℝ) (δC δcu : ℝ) :
    Fin 3 → (ℝ × ℝ → ℝ) :=
  ![fun q ↦ 2 * partialZ uBar q * δu q + 2 * uBar q * partialZ δu q -
      2 * partialZ ωBar q * δψ q + q.1 * partialRho ωBar q * partialZ δψ q -
      q.1 * partialZ ωBar q * partialRho δψ q - partialZ ωBar q * δC + ωBar q * δcu,
    fun q ↦ 2 * partialRho (partialZ ψBar) q * δu q +
      (2 * uBar q + q.1 * partialRho uBar q) * partialRho (partialZ δψ) q +
      (3 * partialRho uBar q + q.1 * partialRho (partialRho uBar) q) * partialZ δψ q -
      q.1 * partialZ uBar q * partialRho (partialRho δψ) q -
      (3 * partialZ uBar q + q.1 * partialRho (partialZ uBar) q) * partialRho δψ q -
      2 * partialRho (partialZ uBar) q * δψ q - partialRho (partialZ uBar) q * δC +
      partialRho uBar q * δcu,
    fun q ↦ 2 * partialZ (partialZ ψBar) q * δu q +
      (2 * uBar q + q.1 * partialRho uBar q) * partialZ (partialZ δψ) q +
      q.1 * partialRho (partialZ uBar) q * partialZ δψ q -
      q.1 * partialZ uBar q * partialRho (partialZ δψ) q -
      q.1 * partialZ (partialZ uBar) q * partialRho δψ q -
      2 * partialZ (partialZ uBar) q * δψ q - partialZ (partialZ uBar) q * δC +
      partialZ uBar q * δcu]

@[simp, grind =] theorem lowOrderRemainderVec_zero (uBar ωBar ψBar δu δψ : ℝ × ℝ → ℝ)
    (δC δcu : ℝ) (q : ℝ × ℝ) :
    lowOrderRemainderVec uBar ωBar ψBar δu δψ δC δcu 0 q =
      2 * partialZ uBar q * δu q + 2 * uBar q * partialZ δu q -
        2 * partialZ ωBar q * δψ q + q.1 * partialRho ωBar q * partialZ δψ q -
        q.1 * partialZ ωBar q * partialRho δψ q - partialZ ωBar q * δC + ωBar q * δcu := rfl
@[simp, grind =] theorem lowOrderRemainderVec_one (uBar ωBar ψBar δu δψ : ℝ × ℝ → ℝ)
    (δC δcu : ℝ) (q : ℝ × ℝ) :
    lowOrderRemainderVec uBar ωBar ψBar δu δψ δC δcu 1 q =
      2 * partialRho (partialZ ψBar) q * δu q +
        (2 * uBar q + q.1 * partialRho uBar q) * partialRho (partialZ δψ) q +
        (3 * partialRho uBar q + q.1 * partialRho (partialRho uBar) q) * partialZ δψ q -
        q.1 * partialZ uBar q * partialRho (partialRho δψ) q -
        (3 * partialZ uBar q + q.1 * partialRho (partialZ uBar) q) * partialRho δψ q -
        2 * partialRho (partialZ uBar) q * δψ q - partialRho (partialZ uBar) q * δC +
        partialRho uBar q * δcu := rfl
@[simp, grind =] theorem lowOrderRemainderVec_two (uBar ωBar ψBar δu δψ : ℝ × ℝ → ℝ)
    (δC δcu : ℝ) (q : ℝ × ℝ) :
    lowOrderRemainderVec uBar ωBar ψBar δu δψ δC δcu 2 q =
      2 * partialZ (partialZ ψBar) q * δu q +
        (2 * uBar q + q.1 * partialRho uBar q) * partialZ (partialZ δψ) q +
        q.1 * partialRho (partialZ uBar) q * partialZ δψ q -
        q.1 * partialZ uBar q * partialRho (partialZ δψ) q -
        q.1 * partialZ (partialZ uBar) q * partialRho δψ q -
        2 * partialZ (partialZ uBar) q * δψ q - partialZ (partialZ uBar) q * δC +
        partialZ uBar q * δcu := rfl

/-- **Exact 28-term low-order operator split**: for $v = (\delta\omega, \partial_r \delta u,
\partial_z \delta u)$ and $C^2$ $\delta u$ at $q$,
$\mathcal{L}_i(\delta)(q) = (-G_r\partial_r v_i - G_z\partial_z v_i)(q) +
\mathcal{S}_{\mathcal{L}, i}(v)(q) + \mathcal{R}_{\mathcal{L}, i}^{\mathrm{rem}}(\delta)(q)$. -/
theorem linearizedVec_eq_transport_add_retained_add_remainder
    {lam CBar cuBar cuRes : ℝ} {uBar ωBar ψBar δu δω δψ : ℝ × ℝ → ℝ} {δC δcu : ℝ}
    {q : ℝ × ℝ} (hδu : ContDiffAt ℝ 2 δu q) (i : Fin 3) :
    linearizedVec lam CBar cuBar cuRes uBar ωBar ψBar δu δω δψ δC δcu i q =
      (-refTransportR lam ψBar q * partialRho (scaleConsistentVec δω δu i) q -
          refTransportZ lam CBar ψBar q * partialZ (scaleConsistentVec δω δu i) q) +
        lowOrderRetainedVec lam cuBar cuRes ψBar (scaleConsistentVec δω δu) i q +
        lowOrderRemainderVec uBar ωBar ψBar δu δψ δC δcu i q := by
  fin_cases i
  · simp only [Fin.zero_eta, linearizedVec_zero, linearizedVortOp_apply,
      scaleConsistentVec_zero, lowOrderRetainedVec_zero, lowOrderRemainderVec_zero]; ring
  · simp only [Fin.mk_one, linearizedVec_one, linearizedROp_apply, scaleConsistentVec_one,
      scaleConsistentVec_two, lowOrderRetainedVec_one, lowOrderRemainderVec_one]
    rw [partialRho_partialZ_comm hδu]; ring
  · simp only [Fin.reduceFinMk, linearizedVec_two, linearizedZOp_apply, scaleConsistentVec_one,
      scaleConsistentVec_two, lowOrderRetainedVec_two, lowOrderRemainderVec_two]; ring

private lemma dotProduct_weightedLowOrderState_lowOrderDampingMat
    {lam CBar cuBar cuRes : ℝ} {ψBar : ℝ × ℝ → ℝ} {Φ v : Fin 3 → (ℝ × ℝ → ℝ)} {q : ℝ × ℝ}
    (hΦ : ∀ i : Fin 3, 0 < Φ i q) :
    dotProduct (weightedLowOrderState Φ v q)
        (lowOrderDampingMat lam CBar cuBar cuRes ψBar Φ q *ᵥ weightedLowOrderState Φ v q) =
      ∑ i : Fin 3, (v i q ^ 2 * Φ i q *
        transportDampingCoeff (refTransportR lam ψBar) (refTransportZ lam CBar ψBar) (Φ i) q +
        lowOrderRetainedVec lam cuBar cuRes ψBar v i q * v i q * Φ i q) := by
  have hsq (i : Fin 3) : Real.sqrt (Φ i q) * Real.sqrt (Φ i q) = Φ i q :=
    Real.mul_self_sqrt (hΦ i).le
  have hdiv (i j : Fin 3) :
      Real.sqrt (Φ i q) * Real.sqrt (Φ j q) * Real.sqrt (Φ i q / Φ j q) = Φ i q := by
    rw [Real.sqrt_div (hΦ i).le, mul_assoc, mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (hΦ j)), hsq]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, lowOrderDampingMat_apply,
    weightedLowOrderState_apply, lowOrderRetainedVec_zero, lowOrderRetainedVec_one,
    lowOrderRetainedVec_two]
  linear_combination
    v 0 q ^ 2 * (transportDampingCoeff (refTransportR lam ψBar) (refTransportZ lam CBar ψBar)
      (Φ 0) q + cuBar + cuRes - lam) * hsq 0 +
    v 1 q ^ 2 * (transportDampingCoeff (refTransportR lam ψBar) (refTransportZ lam CBar ψBar)
      (Φ 1) q + 2 * partialZ ψBar q + cuBar + cuRes - lam -
      partialRho (meridianVelR ψBar) q) * hsq 1 +
    v 2 q ^ 2 * (transportDampingCoeff (refTransportR lam ψBar) (refTransportZ lam CBar ψBar)
      (Φ 2) q + 2 * partialZ ψBar q + cuBar + cuRes - lam -
      partialZ (meridianVelZ ψBar) q) * hsq 2 -
    v 1 q * v 2 q * partialRho (meridianVelZ ψBar) q * hdiv 1 2 -
    v 1 q * v 2 q * partialZ (meridianVelR ψBar) q * hdiv 2 1

/-- **Low-order signed matrix identity**: under positivity of the weights $\Phi_i$ and
half-plane transport IBP regularity, the weighted pairing of the transport and retained terms
equals $\int_{\mathbb{D}} d\xi^\top \mathbb{M}_{\mathcal{L}} d\xi\,dr\,dz$. -/
theorem vecWeightedInner_transport_add_retained_eq_matrix
    {lam CBar cuBar cuRes : ℝ} {ψBar : ℝ × ℝ → ℝ} {Φ v : Fin 3 → (ℝ × ℝ → ℝ)}
    (hψBar : ∀ q : ℝ × ℝ, 0 ≤ q.1 → ContDiffAt ℝ 2 ψBar q)
    (hΦ_pos : ∀ i : Fin 3, ∀ q : ℝ × ℝ, 0 ≤ q.1 → 0 < Φ i q)
    (hΦ_diff : ∀ i : Fin 3, ∀ q : ℝ × ℝ, 0 ≤ q.1 → DifferentiableAt ℝ (Φ i) q)
    (hv_diff : ∀ i : Fin 3, ∀ q : ℝ × ℝ, 0 ≤ q.1 → DifferentiableAt ℝ (v i) q)
    (h_tr_int : ∀ i : Fin 3, Integrable (fun q ↦
      (-refTransportR lam ψBar q * partialRho (v i) q -
        refTransportZ lam CBar ψBar q * partialZ (v i) q) * v i q * Φ i q) halfPlaneMeasure)
    (h_damp_int : ∀ i : Fin 3, Integrable (fun q ↦
      v i q ^ 2 * Φ i q *
        transportDampingCoeff (refTransportR lam ψBar) (refTransportZ lam CBar ψBar) (Φ i) q)
      halfPlaneMeasure)
    (h_ret_int : ∀ i : Fin 3, Integrable (fun q ↦
      lowOrderRetainedVec lam cuBar cuRes ψBar v i q * v i q * Φ i q) halfPlaneMeasure)
    (h_fluxR_int : ∀ i : Fin 3, Integrable (fun q ↦
      partialRho (fun p ↦ refTransportR lam ψBar p * v i p ^ 2 * Φ i p) q) halfPlaneMeasure)
    (h_fluxZ_int : ∀ i : Fin 3, Integrable (fun q ↦
      partialZ (fun p ↦ refTransportZ lam CBar ψBar p * v i p ^ 2 * Φ i p) q) halfPlaneMeasure)
    (h_decayR : ∀ i : Fin 3, ∀ᵐ z ∂volume,
      Tendsto (fun r ↦ refTransportR lam ψBar (r, z) * v i (r, z) ^ 2 * Φ i (r, z)) atTop (𝓝 0))
    (h_decayZ_bot : ∀ i : Fin 3, ∀ r : ℝ, 0 ≤ r →
      Tendsto (fun z ↦ refTransportZ lam CBar ψBar (r, z) * v i (r, z) ^ 2 * Φ i (r, z))
        atBot (𝓝 0))
    (h_decayZ_top : ∀ i : Fin 3, ∀ r : ℝ, 0 ≤ r →
      Tendsto (fun z ↦ refTransportZ lam CBar ψBar (r, z) * v i (r, z) ^ 2 * Φ i (r, z))
        atTop (𝓝 0)) :
    vecWeightedInner Φ (fun i q ↦
        (-refTransportR lam ψBar q * partialRho (v i) q -
          refTransportZ lam CBar ψBar q * partialZ (v i) q) +
          lowOrderRetainedVec lam cuBar cuRes ψBar v i q) v =
      ∫ q, dotProduct (weightedLowOrderState Φ v q)
        (lowOrderDampingMat lam CBar cuBar cuRes ψBar Φ q *ᵥ weightedLowOrderState Φ v q)
        ∂halfPlaneMeasure := by
  let F : Fin 3 → ℝ × ℝ → ℝ := fun i q ↦
    v i q ^ 2 * Φ i q *
      transportDampingCoeff (refTransportR lam ψBar) (refTransportZ lam CBar ψBar) (Φ i) q +
    lowOrderRetainedVec lam cuBar cuRes ψBar v i q * v i q * Φ i q
  have hcomp_sum : ∀ i : Fin 3,
      weightedInner (Φ i) (fun q ↦ (-refTransportR lam ψBar q * partialRho (v i) q -
        refTransportZ lam CBar ψBar q * partialZ (v i) q) +
        lowOrderRetainedVec lam cuBar cuRes ψBar v i q) (v i) =
      ∫ q, F i q ∂halfPlaneMeasure := fun i ↦ by
    change weightedInner (Φ i)
      ((fun q ↦ -refTransportR lam ψBar q * partialRho (v i) q -
        refTransportZ lam CBar ψBar q * partialZ (v i) q) +
        lowOrderRetainedVec lam cuBar cuRes ψBar v i) (v i) = _
    rw [weightedInner_add_left (h_tr_int i) (h_ret_int i),
      weightedInner_refTransport_eq hψBar (hΦ_pos i) (hΦ_diff i) (hv_diff i) (h_damp_int i)
        (h_fluxR_int i) (h_fluxZ_int i) (h_decayR i) (h_decayZ_bot i) (h_decayZ_top i),
      weightedInner_def, ← integral_add (h_damp_int i) (h_ret_int i)]
  have hF_int : ∀ i : Fin 3, Integrable (F i) halfPlaneMeasure := fun i ↦
    (h_damp_int i).add (h_ret_int i)
  rw [vecWeightedInner_def]; simp_rw [hcomp_sum]
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hF_int i]
  refine integral_congr_ae ?_
  filter_upwards [self_mem_ae_restrict measurableSet_halfPlane] with q hq
  simpa only [F, Finset.sum_apply] using
    (dotProduct_weightedLowOrderState_lowOrderDampingMat (fun i ↦ hΦ_pos i q hq)).symm

/-! ### 4. Analytic far-field tail closure and four radial continuation families -/

/-- Numerical enclosure box $\mathbb{D}_{\mathrm{box}} = [0, R_{\mathrm{box}}] \times
[-R_{\mathrm{box}}, R_{\mathrm{box}}]$. -/
def computationalBox (R_box : ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ R_box ∧ |q.2| ≤ R_box}
theorem computationalBox_def (R_box : ℝ) :
    computationalBox R_box = {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ R_box ∧ |q.2| ≤ R_box} := rfl
@[simp, grind =] theorem mem_computationalBox_iff (R_box : ℝ) (q : ℝ × ℝ) :
    q ∈ computationalBox R_box ↔ 0 ≤ q.1 ∧ q.1 ≤ R_box ∧ |q.2| ≤ R_box := Iff.rfl

/-- Lower bound $\rho(r, z) = r^2 + z^2 \ge R_{\mathrm{box}}^2$ on the tail
$\mathbb{D} \setminus \mathbb{D}_{\mathrm{box}}$ when $R_{\mathrm{box}} > 0$. -/
theorem sq_le_meridionalRhoSq_on_tail {R_box : ℝ} (hR : 0 < R_box) {q : ℝ × ℝ}
    (hq_dom : 0 ≤ q.1) (hq_out : q ∉ computationalBox R_box) :
    R_box ^ 2 ≤ meridionalRhoSq q := by
  rw [mem_computationalBox_iff] at hq_out; rw [meridionalRhoSq_apply]
  have hlt : R_box < q.1 ∨ R_box < |q.2| := by
    by_contra! hle; exact hq_out ⟨hq_dom, hle.1, hle.2⟩
  rcases hlt with hr | hz
  · nlinarith [sq_nonneg q.2]
  · have hz2 : R_box ^ 2 < q.2 ^ 2 := by
      simpa [sq_abs] using show R_box ^ 2 < |q.2| ^ 2 by nlinarith [hR, abs_nonneg q.2]
    nlinarith [sq_nonneg q.1]

/-- **Tail diagonal reduction**: where $\bar\psi$ vanishes on a neighborhood of $q$ with
$\lambda = 1/2$ and $\bar c_u = -1$, `lowOrderDampingMat` reduces to the diagonal matrix with
entries $-1 + c_{u,\mathrm{res}} + \frac{1}{4}(r\partial_r + z\partial_z)\log \Phi_i +
\frac{1}{2}\bar C \partial_z \log \Phi_i$. -/
theorem lowOrderDampingMat_tail {CBar cuRes : ℝ} {ψBar : ℝ × ℝ → ℝ}
    {Φ : Fin 3 → (ℝ × ℝ → ℝ)} {q : ℝ × ℝ} (hψ : ψBar =ᶠ[𝓝 q] 0) :
    lowOrderDampingMat (1 / 2) CBar (-1) cuRes ψBar Φ q =
      Matrix.diagonal (fun i ↦ -1 + cuRes +
        (1 / 4 : ℝ) * (q.1 * partialRho (fun p ↦ Real.log (Φ i p)) q +
          q.2 * partialZ (fun p ↦ Real.log (Φ i p)) q) +
        (1 / 2 : ℝ) * CBar * partialZ (fun p ↦ Real.log (Φ i p)) q) := by
  have hslice_r (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (hg : g =ᶠ[𝓝 p] 0) : partialRho g p = 0 := by
    have hev : (fun r ↦ g (r, p.2)) =ᶠ[𝓝 p.1] fun _ ↦ (0 : ℝ) :=
      hg.comp_tendsto (continuousAt_id.prodMk continuousAt_const).tendsto
    rw [partialRho_def, hev.deriv_eq, deriv_const]
  have hslice_z (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (hg : g =ᶠ[𝓝 p] 0) : partialZ g p = 0 := by
    have hev : (fun z ↦ g (p.1, z)) =ᶠ[𝓝 p.2] fun _ ↦ (0 : ℝ) :=
      hg.comp_tendsto (continuousAt_const.prodMk continuousAt_id).tendsto
    rw [partialZ_def, hev.deriv_eq, deriv_const]
  have hψr_ev : partialRho ψBar =ᶠ[𝓝 q] 0 := hψ.eventually_nhds.mono fun p hp ↦ hslice_r ψBar p hp
  have hψz_ev : partialZ ψBar =ᶠ[𝓝 q] 0 := hψ.eventually_nhds.mono fun p hp ↦ hslice_z ψBar p hp
  have hur_ev : meridianVelR ψBar =ᶠ[𝓝 q] 0 := hψz_ev.mono fun p hp ↦ by
    simp [meridianVelR_apply, hp]
  have huz_ev : meridianVelZ ψBar =ᶠ[𝓝 q] 0 :=
    (hψ.and hψr_ev).mono fun p ⟨hp, hpr⟩ ↦ by simp [meridianVelZ_apply, hp, hpr]
  have hψq : ψBar q = 0 := hψ.eq_of_nhds
  have hψrq : partialRho ψBar q = 0 := hψr_ev.eq_of_nhds
  have hψzq : partialZ ψBar q = 0 := hψz_ev.eq_of_nhds
  have hur_r := hslice_r _ q hur_ev; have hur_z := hslice_z _ q hur_ev
  have huz_r := hslice_r _ q huz_ev; have huz_z := hslice_z _ q huz_ev
  have hψ_c2 : ContDiffAt ℝ 2 ψBar q := (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hψ
  have hGr_r : partialRho (refTransportR (1 / 2) ψBar) q = 1 / 2 := by
    rw [partialRho_refTransportR (1 / 2) hψ_c2, hur_r, add_zero]
  have hGz_z : partialZ (refTransportZ (1 / 2) CBar ψBar) q = 1 / 2 := by
    rw [partialZ_refTransportZ (1 / 2) CBar hψ_c2, huz_z, add_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [lowOrderDampingMat_apply, transportDampingCoeff_apply, Matrix.diagonal_apply,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, refTransportR_apply, refTransportZ_apply,
      meridianVelR_apply, meridianVelZ_apply, hψq, hψrq, hψzq, hur_r, hur_z, huz_r, huz_z,
      hGr_r, hGz_z, Fin.isValue, ↓reduceIte, Fin.reduceEq] <;> ring

/-- **Scalar tail eigenvalue bound**: if $\bar\psi = 0$ near $q$, $\lambda = 1/2$, $\bar c_u = -1$,
and $(r\partial_r + z\partial_z + 2\bar C \partial_z) \log \Phi_i(q) \le
4(1 - c_{u,\mathrm{res}} - \gamma_{\mathrm{tail}})$ for all $i \in \{0, 1, 2\}$, then
$\lambda_{\max}(\mathbb{M}_{\mathcal{L}}(q)) \le -\gamma_{\mathrm{tail}}$. -/
theorem maxHermitianEigenvalue_tail_le_of_scalar_bound {CBar cuRes γ_tail : ℝ}
    {ψBar : ℝ × ℝ → ℝ} {Φ : Fin 3 → (ℝ × ℝ → ℝ)} {q : ℝ × ℝ} (hψ : ψBar =ᶠ[𝓝 q] 0)
    (hscalar : ∀ i : Fin 3,
      q.1 * partialRho (fun p ↦ Real.log (Φ i p)) q +
        q.2 * partialZ (fun p ↦ Real.log (Φ i p)) q +
        2 * CBar * partialZ (fun p ↦ Real.log (Φ i p)) q ≤
        4 * (1 - cuRes - γ_tail)) :
    maxHermitianEigenvalue (isHermitian_lowOrderDampingMat (1 / 2) CBar (-1) cuRes ψBar Φ q) ≤
      -γ_tail := by
  let d : Fin 3 → ℝ := fun i ↦ -1 + cuRes +
    (1 / 4 : ℝ) * (q.1 * partialRho (fun p ↦ Real.log (Φ i p)) q +
      q.2 * partialZ (fun p ↦ Real.log (Φ i p)) q) +
    (1 / 2 : ℝ) * CBar * partialZ (fun p ↦ Real.log (Φ i p)) q
  rw [maxHermitianEigenvalue_congr _ (Matrix.isHermitian_diagonal d)
      (lowOrderDampingMat_tail (CBar := CBar) (cuRes := cuRes) (Φ := Φ) hψ),
    maxHermitianEigenvalue_diagonal, Finset.sup'_le_iff]
  intro i _; dsimp only [d]; linarith [hscalar i]

/-- Radial weight chain rule: for $\Phi_i(r, z) = \phi_i(r^2 + z^2)$ with $\phi_i$
differentiable and positive at $\rho = r^2 + z^2 > 0$,
$(r\partial_r + z\partial_z + 2\bar C \partial_z)\log \Phi_i(r, z) =
(1 + \frac{2 z \bar C}{\rho}) (2\rho \frac{d}{d\rho}\log \phi_i(\rho))$. -/
theorem radial_log_transport_formula {φ : ℝ → ℝ} {CBar : ℝ} {q : ℝ × ℝ}
    (hρ_pos : 0 < meridionalRhoSq q) (hφ_pos : 0 < φ (meridionalRhoSq q))
    (hφ_diff : DifferentiableAt ℝ φ (meridionalRhoSq q)) :
    q.1 * partialRho (fun p ↦ Real.log (φ (meridionalRhoSq p))) q +
      q.2 * partialZ (fun p ↦ Real.log (φ (meridionalRhoSq p))) q +
      2 * CBar * partialZ (fun p ↦ Real.log (φ (meridionalRhoSq p))) q =
      (1 + 2 * q.2 / meridionalRhoSq q * CBar) *
        (2 * meridionalRhoSq q * deriv (Real.log ∘ φ) (meridionalRhoSq q)) := by
  let ρ := meridionalRhoSq q
  have hlog_ρ := ((Real.differentiableAt_log hφ_pos.ne').comp ρ hφ_diff).hasDerivAt
  have hr_deriv : deriv (fun r ↦ Real.log (φ (meridionalRhoSq (r, q.2)))) q.1 =
      2 * q.1 * deriv (Real.log ∘ φ) ρ := by
    have hr_in : HasDerivAt (fun r ↦ meridionalRhoSq (r, q.2)) (2 * q.1) q.1 := by
      simpa only [meridionalRhoSq_apply] using
        ((hasDerivAt_pow 2 q.1).add_const (q.2 ^ 2)).congr_deriv (by ring)
    exact ((HasDerivAt.comp q.1 (by simpa only [ρ, Prod.mk.eta] using hlog_ρ) hr_in).congr_deriv
      (mul_comm _ _)).deriv
  have hz_deriv : deriv (fun z ↦ Real.log (φ (meridionalRhoSq (q.1, z)))) q.2 =
      2 * q.2 * deriv (Real.log ∘ φ) ρ := by
    have hz_in : HasDerivAt (fun z ↦ meridionalRhoSq (q.1, z)) (2 * q.2) q.2 := by
      simpa only [meridionalRhoSq_apply] using
        ((hasDerivAt_pow 2 q.2).const_add (q.1 ^ 2)).congr_deriv (by ring)
    exact ((HasDerivAt.comp q.2 (by simpa only [ρ, Prod.mk.eta] using hlog_ρ) hz_in).congr_deriv
      (mul_comm _ _)).deriv
  rw [partialRho_def, partialZ_def, hr_deriv, hz_deriv]
  have hρ_eq : ρ = q.1 ^ 2 + q.2 ^ 2 := meridionalRhoSq_apply q
  field_simp [hρ_pos.ne']; rw [← hρ_eq]; ring

/-- Finite-box geometric correction factor bounds on
$\mathbb{D} \setminus \mathbb{D}_{\mathrm{box}}$:
$1 - \frac{2|\bar C|}{R_{\mathrm{box}}} \le 1 + \frac{2z\bar C}{\rho} \le
1 + \frac{2|\bar C|}{R_{\mathrm{box}}}$. -/
theorem radial_tail_factor_bounds (CBar : ℝ) {R_box : ℝ} (hR : 0 < R_box) {q : ℝ × ℝ}
    (hq_dom : 0 ≤ q.1) (hq_out : q ∉ computationalBox R_box) :
    1 - 2 * |CBar| / R_box ≤ 1 + 2 * q.2 / meridionalRhoSq q * CBar ∧
      1 + 2 * q.2 / meridionalRhoSq q * CBar ≤ 1 + 2 * |CBar| / R_box := by
  have hρ_ge := sq_le_meridionalRhoSq_on_tail hR hq_dom hq_out
  have hρ_pos : 0 < meridionalRhoSq q := lt_of_lt_of_le (sq_pos_of_pos hR) hρ_ge
  have hz_le : |q.2| ≤ Real.sqrt (meridionalRhoSq q) :=
    Real.abs_le_sqrt (by rw [meridionalRhoSq_apply]; linarith [sq_nonneg q.1])
  have hsqrt_ge : R_box ≤ Real.sqrt (meridionalRhoSq q) := Real.le_sqrt_of_sq_le hρ_ge
  have hratio : |q.2| / meridionalRhoSq q ≤ 1 / R_box := calc
    |q.2| / meridionalRhoSq q ≤ Real.sqrt (meridionalRhoSq q) / meridionalRhoSq q :=
        div_le_div_of_nonneg_right hz_le hρ_pos.le
    _ = 1 / Real.sqrt (meridionalRhoSq q) := by
        rw [div_eq_div_iff hρ_pos.ne' (lt_of_lt_of_le hR hsqrt_ge).ne', one_mul,
          Real.mul_self_sqrt hρ_pos.le]
    _ ≤ 1 / R_box := one_div_le_one_div_of_le hR hsqrt_ge
  have habs : |2 * q.2 / meridionalRhoSq q * CBar| ≤ 2 * |CBar| / R_box := by
    rw [show |2 * q.2 / meridionalRhoSq q * CBar| = 2 * |CBar| * (|q.2| / meridionalRhoSq q) by
      rw [abs_mul, abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hρ_pos]; ring]
    exact (mul_le_mul_of_nonneg_left hratio (by positivity)).trans_eq (by ring)
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs
  exact ⟨by linarith, by linarith⟩

private lemma tail_nonpos_of_log_deriv_nonpos {φ : ℝ → ℝ} {CBar R_box cuRes γ_tail : ℝ}
    (hR : 2 * |CBar| < R_box) (hγ_lt : γ_tail < 1 - cuRes)
    {q : ℝ × ℝ} (hq_dom : 0 ≤ q.1) (hq_out : q ∉ computationalBox R_box)
    (hφ_pos : 0 < φ (meridionalRhoSq q)) (hφ_diff : DifferentiableAt ℝ φ (meridionalRhoSq q))
    (hlog_nonpos : deriv (Real.log ∘ φ) (meridionalRhoSq q) ≤ 0) :
    q.1 * partialRho (fun x ↦ Real.log (φ (meridionalRhoSq x))) q +
      q.2 * partialZ (fun x ↦ Real.log (φ (meridionalRhoSq x))) q +
      2 * CBar * partialZ (fun x ↦ Real.log (φ (meridionalRhoSq x))) q ≤
      4 * (1 - cuRes - γ_tail) := by
  have hR_pos : 0 < R_box := lt_of_le_of_lt (by positivity) hR
  have hρ_pos : 0 < meridionalRhoSq q :=
    lt_of_lt_of_le (sq_pos_of_pos hR_pos) (sq_le_meridionalRhoSq_on_tail hR_pos hq_dom hq_out)
  have hfac_pos : 0 < 1 + 2 * q.2 / meridionalRhoSq q * CBar := by
    have h1 : 0 < 1 - 2 * |CBar| / R_box := by rw [sub_pos, div_lt_one hR_pos]; exact hR
    linarith [(radial_tail_factor_bounds CBar hR_pos hq_dom hq_out).1]
  rw [radial_log_transport_formula hρ_pos hφ_pos hφ_diff]
  have hprod := mul_nonpos_of_nonneg_of_nonpos hfac_pos.le
    (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * meridionalRhoSq q) hlog_nonpos)
  linarith

private lemma deriv_log_comp_eq {φ : ℝ → ℝ} {ρ d : ℝ}
    (hd : HasDerivAt φ d ρ) (hφ : φ ρ ≠ 0) : deriv (Real.log ∘ φ) ρ = d / φ ρ :=
  (HasDerivAt.log hd hφ).deriv

private lemma hasDerivAt_rpow_pos {p ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun x : ℝ ↦ x ^ p) (p * ρ ^ (p - 1)) ρ := by
  simpa [one_mul, mul_comm] using (hasDerivAt_id ρ).rpow_const (p := p) (Or.inl hρ.ne')

/-- **Tail family 1 (exponential decay)**: $\phi(\rho) = C_{\mathrm{floor}} + a \exp(-b\rho^p)$
with $C_{\mathrm{floor}}, a, b, p > 0$, $c_{u,\mathrm{res}} < 1$, and $2|\bar C| < R_{\mathrm{box}}$
closes for every $0 < \gamma_{\mathrm{tail}} < 1 - c_{u,\mathrm{res}}$. -/
theorem tail_exponential_decay_closes (C_floor a b p CBar R_box cuRes γ_tail : ℝ)
    (hC_floor : 0 < C_floor) (ha : 0 < a) (hb : 0 < b) (hp : 0 < p)
    (hR : 2 * |CBar| < R_box) (hγ_pos : 0 < γ_tail) (hγ_lt : γ_tail < 1 - cuRes)
    {q : ℝ × ℝ} (hq_dom : 0 ≤ q.1) (hq_out : q ∉ computationalBox R_box) :
    0 < γ_tail ∧
      q.1 * partialRho (fun x ↦ Real.log (C_floor + a * Real.exp (-b * meridionalRhoSq x ^ p))) q +
        q.2 * partialZ (fun x ↦ Real.log (C_floor + a * Real.exp (-b * meridionalRhoSq x ^ p))) q +
        2 * CBar *
          partialZ (fun x ↦ Real.log (C_floor + a * Real.exp (-b * meridionalRhoSq x ^ p))) q ≤
        4 * (1 - cuRes - γ_tail) := by
  refine ⟨hγ_pos, ?_⟩
  let φ : ℝ → ℝ := fun ρ ↦ C_floor + a * Real.exp (-b * ρ ^ p)
  have hR_pos : 0 < R_box := lt_of_le_of_lt (by positivity) hR
  have hρ_pos : 0 < meridionalRhoSq q :=
    lt_of_lt_of_le (sq_pos_of_pos hR_pos) (sq_le_meridionalRhoSq_on_tail hR_pos hq_dom hq_out)
  have hφ_pos : 0 < φ (meridionalRhoSq q) := by dsimp [φ]; positivity
  have hφ_deriv : HasDerivAt φ
      (-a * b * p * meridionalRhoSq q ^ (p - 1) * Real.exp (-b * meridionalRhoSq q ^ p))
      (meridionalRhoSq q) :=
    (((((hasDerivAt_rpow_pos hρ_pos).const_mul (-b)).exp).const_mul a).const_add
      C_floor).congr_deriv (by ring)
  have hlog_nonpos : deriv (Real.log ∘ φ) (meridionalRhoSq q) ≤ 0 := by
    rw [deriv_log_comp_eq hφ_deriv hφ_pos.ne']
    refine div_nonpos_of_nonpos_of_nonneg ?_ hφ_pos.le
    have hpow_nn : 0 ≤ meridionalRhoSq q ^ (p - 1) := Real.rpow_nonneg hρ_pos.le _
    nlinarith [mul_nonneg (mul_nonneg ha.le hb.le) hp.le,
      mul_nonneg hpow_nn (Real.exp_pos (-b * meridionalRhoSq q ^ p)).le]
  exact tail_nonpos_of_log_deriv_nonpos hR hγ_lt hq_dom hq_out hφ_pos
    hφ_deriv.differentiableAt hlog_nonpos

/-- **Tail family 2 (algebraic decay)**: $\phi(\rho) = C_{\mathrm{floor}} + a \rho^{-p}$
with $C_{\mathrm{floor}}, a, p > 0$, $c_{u,\mathrm{res}} < 1$, and $2|\bar C| < R_{\mathrm{box}}$
closes for every $0 < \gamma_{\mathrm{tail}} < 1 - c_{u,\mathrm{res}}$. -/
theorem tail_algebraic_decay_closes (C_floor a p CBar R_box cuRes γ_tail : ℝ)
    (hC_floor : 0 < C_floor) (ha : 0 < a) (hp : 0 < p)
    (hR : 2 * |CBar| < R_box) (hγ_pos : 0 < γ_tail) (hγ_lt : γ_tail < 1 - cuRes)
    {q : ℝ × ℝ} (hq_dom : 0 ≤ q.1) (hq_out : q ∉ computationalBox R_box) :
    0 < γ_tail ∧
      q.1 * partialRho (fun x ↦ Real.log (C_floor + a * meridionalRhoSq x ^ (-p))) q +
        q.2 * partialZ (fun x ↦ Real.log (C_floor + a * meridionalRhoSq x ^ (-p))) q +
        2 * CBar * partialZ (fun x ↦ Real.log (C_floor + a * meridionalRhoSq x ^ (-p))) q ≤
        4 * (1 - cuRes - γ_tail) := by
  refine ⟨hγ_pos, ?_⟩
  let φ : ℝ → ℝ := fun ρ ↦ C_floor + a * ρ ^ (-p)
  have hR_pos : 0 < R_box := lt_of_le_of_lt (by positivity) hR
  have hρ_pos : 0 < meridionalRhoSq q :=
    lt_of_lt_of_le (sq_pos_of_pos hR_pos) (sq_le_meridionalRhoSq_on_tail hR_pos hq_dom hq_out)
  have hφ_pos : 0 < φ (meridionalRhoSq q) := by dsimp [φ]; positivity
  have hφ_deriv : HasDerivAt φ (-a * p * meridionalRhoSq q ^ (-p - 1)) (meridionalRhoSq q) :=
    (((hasDerivAt_rpow_pos hρ_pos).const_mul a).const_add C_floor).congr_deriv (by ring)
  have hlog_nonpos : deriv (Real.log ∘ φ) (meridionalRhoSq q) ≤ 0 := by
    rw [deriv_log_comp_eq hφ_deriv hφ_pos.ne']
    refine div_nonpos_of_nonpos_of_nonneg ?_ hφ_pos.le
    have hpow_nn : 0 ≤ meridionalRhoSq q ^ (-p - 1) := Real.rpow_nonneg hρ_pos.le _
    nlinarith [mul_nonneg ha.le hp.le]
  exact tail_nonpos_of_log_deriv_nonpos hR hγ_lt hq_dom hq_out hφ_pos
    hφ_deriv.differentiableAt hlog_nonpos

/-- **Tail family 3 (algebraic growth)**: $\phi(\rho) = C_{\mathrm{floor}} + a \rho^p$ with
$C_{\mathrm{floor}}, a, p > 0$, $R_{\mathrm{box}} > 0$, and
$p(1 + 2|\bar C|/R_{\mathrm{box}}) < 2(1 - c_{u,\mathrm{res}})$ closes with
$\gamma_{\mathrm{tail}} = (1 - c_{u,\mathrm{res}}) - \frac{p}{2}(1 + 2|\bar C|/R_{\mathrm{box}})
> 0$. -/
theorem tail_algebraic_growth_closes (C_floor a p CBar R_box cuRes : ℝ)
    (hC_floor : 0 < C_floor) (ha : 0 < a) (hp : 0 < p) (hR : 0 < R_box)
    (hcond : p * (1 + 2 * |CBar| / R_box) < 2 * (1 - cuRes))
    {q : ℝ × ℝ} (hq_dom : 0 ≤ q.1) (hq_out : q ∉ computationalBox R_box) :
    let γ_tail : ℝ := 1 - cuRes - (p / 2) * (1 + 2 * |CBar| / R_box)
    0 < γ_tail ∧
      q.1 * partialRho (fun x ↦ Real.log (C_floor + a * meridionalRhoSq x ^ p)) q +
        q.2 * partialZ (fun x ↦ Real.log (C_floor + a * meridionalRhoSq x ^ p)) q +
        2 * CBar * partialZ (fun x ↦ Real.log (C_floor + a * meridionalRhoSq x ^ p)) q ≤
        4 * (1 - cuRes - γ_tail) := by
  intro γ_tail; refine ⟨by dsimp [γ_tail]; linarith, ?_⟩
  let φ : ℝ → ℝ := fun ρ ↦ C_floor + a * ρ ^ p
  have hρ_pos : 0 < meridionalRhoSq q :=
    lt_of_lt_of_le (sq_pos_of_pos hR) (sq_le_meridionalRhoSq_on_tail hR hq_dom hq_out)
  have hφ_pos : 0 < φ (meridionalRhoSq q) := by dsimp [φ]; positivity
  have hφ_deriv : HasDerivAt φ (a * p * meridionalRhoSq q ^ (p - 1)) (meridionalRhoSq q) :=
    (((hasDerivAt_rpow_pos hρ_pos).const_mul a).const_add C_floor).congr_deriv (by ring)
  have hlog_val : 2 * meridionalRhoSq q * deriv (Real.log ∘ φ) (meridionalRhoSq q) =
      2 * p * (a * meridionalRhoSq q ^ p / (C_floor + a * meridionalRhoSq q ^ p)) := by
    rw [deriv_log_comp_eq hφ_deriv hφ_pos.ne']
    have hpow_eq : meridionalRhoSq q * meridionalRhoSq q ^ (p - 1) = meridionalRhoSq q ^ p := by
      rw [← Real.rpow_one_add' hρ_pos.le (by linarith : (1 : ℝ) + (p - 1) ≠ 0), add_sub_cancel]
    dsimp only [φ]
    rw [show 2 * meridionalRhoSq q * (a * p * meridionalRhoSq q ^ (p - 1) /
        (C_floor + a * meridionalRhoSq q ^ p)) = 2 * p *
        (a * (meridionalRhoSq q * meridionalRhoSq q ^ (p - 1)) /
          (C_floor + a * meridionalRhoSq q ^ p)) by ring, hpow_eq]
  have hrate_nonneg : 0 ≤ 2 * meridionalRhoSq q * deriv (Real.log ∘ φ) (meridionalRhoSq q) := by
    rw [hlog_val]; have := Real.rpow_nonneg hρ_pos.le p; positivity
  have hrate_le : 2 * meridionalRhoSq q * deriv (Real.log ∘ φ) (meridionalRhoSq q) ≤ 2 * p := by
    rw [hlog_val]
    have hnum_nn : 0 ≤ a * meridionalRhoSq q ^ p := mul_nonneg ha.le (Real.rpow_nonneg hρ_pos.le _)
    have hratio := div_le_one_of_le₀
      (by linarith : a * meridionalRhoSq q ^ p ≤ φ (meridionalRhoSq q)) hφ_pos.le
    nlinarith [mul_le_mul_of_nonneg_left hratio (by linarith : 0 ≤ 2 * p)]
  rw [radial_log_transport_formula hρ_pos hφ_pos hφ_deriv.differentiableAt]
  calc (1 + 2 * q.2 / meridionalRhoSq q * CBar) *
        (2 * meridionalRhoSq q * deriv (Real.log ∘ φ) (meridionalRhoSq q))
      ≤ (1 + 2 * |CBar| / R_box) *
        (2 * meridionalRhoSq q * deriv (Real.log ∘ φ) (meridionalRhoSq q)) :=
        mul_le_mul_of_nonneg_right (radial_tail_factor_bounds CBar hR hq_dom hq_out).2 hrate_nonneg
    _ ≤ (1 + 2 * |CBar| / R_box) * (2 * p) := mul_le_mul_of_nonneg_left hrate_le (by positivity)
    _ = 4 * (1 - cuRes - γ_tail) := by dsimp [γ_tail]; ring

/-- **Linear algebraic growth specialization ($p = 1$)**: $\phi(\rho) = C_{\mathrm{floor}} + a\rho$
closes whenever $1 + 2|\bar C|/R_{\mathrm{box}} < 2(1 - c_{u,\mathrm{res}})$. -/
theorem tail_algebraic_growth_p_one_closes (C_floor a CBar R_box cuRes : ℝ)
    (hC_floor : 0 < C_floor) (ha : 0 < a) (hR : 0 < R_box)
    (hcond : 1 + 2 * |CBar| / R_box < 2 * (1 - cuRes))
    {q : ℝ × ℝ} (hq_dom : 0 ≤ q.1) (hq_out : q ∉ computationalBox R_box) :
    let γ_tail : ℝ := 1 - cuRes - (1 / 2 : ℝ) * (1 + 2 * |CBar| / R_box)
    0 < γ_tail ∧
      q.1 * partialRho (fun x ↦ Real.log (C_floor + a * meridionalRhoSq x)) q +
        q.2 * partialZ (fun x ↦ Real.log (C_floor + a * meridionalRhoSq x)) q +
        2 * CBar * partialZ (fun x ↦ Real.log (C_floor + a * meridionalRhoSq x)) q ≤
        4 * (1 - cuRes - γ_tail) := by
  simpa using tail_algebraic_growth_closes C_floor a 1 CBar R_box cuRes hC_floor ha one_pos hR
    (by simpa using hcond) hq_dom hq_out

/-- **Compatible algebraic growth range nonemptiness equivalence**:
there exists $p \ge 1$ satisfying $p(1 + 2|\bar C|/R_{\mathrm{box}}) < 2(1 - c_{u,\mathrm{res}})$
iff $1 + 2|\bar C|/R_{\mathrm{box}} < 2(1 - c_{u,\mathrm{res}})$. -/
theorem tail_compatible_growth_nonempty_iff (CBar R_box cuRes : ℝ) (hR : 0 < R_box) :
    (∃ p : ℝ, 1 ≤ p ∧ p * (1 + 2 * |CBar| / R_box) < 2 * (1 - cuRes)) ↔
      1 + 2 * |CBar| / R_box < 2 * (1 - cuRes) := by
  have hfac_pos : 0 < 1 + 2 * |CBar| / R_box := by positivity
  exact ⟨fun ⟨p, hp1, hlt⟩ ↦ by nlinarith [mul_le_mul_of_nonneg_right hp1 hfac_pos.le],
    fun hlt ↦ ⟨1, le_rfl, by simpa using hlt⟩⟩

/-- **Tail family 4 (positive exponential growth impossibility)**: for $\phi(\rho) =
C_{\mathrm{floor}} + a \exp(b \rho^p)$ with $C_{\mathrm{floor}}, a, b, p > 0$,
$2\rho \frac{d}{d\rho}\log \phi(\rho) \to +\infty$ as $\rho \to +\infty$, so no finite tail
bound can hold on $\mathbb{D} \setminus \mathbb{D}_{\mathrm{box}}$ when
$2|\bar C| < R_{\mathrm{box}}$. -/
theorem tail_exponential_growth_unbounded (C_floor a b p CBar R_box : ℝ)
    (hC_floor : 0 < C_floor) (ha : 0 < a) (hb : 0 < b) (hp : 0 < p)
    (hR : 2 * |CBar| < R_box) :
    let φ : ℝ → ℝ := fun ρ ↦ C_floor + a * Real.exp (b * ρ ^ p)
    Tendsto (fun ρ ↦ 2 * ρ * deriv (Real.log ∘ φ) ρ) atTop atTop ∧
      ∀ M : ℝ, ∃ q : ℝ × ℝ, 0 ≤ q.1 ∧ q ∉ computationalBox R_box ∧
        M < q.1 * partialRho (fun x ↦ Real.log (φ (meridionalRhoSq x))) q +
          q.2 * partialZ (fun x ↦ Real.log (φ (meridionalRhoSq x))) q +
          2 * CBar * partialZ (fun x ↦ Real.log (φ (meridionalRhoSq x))) q := by
  intro φ
  have hderiv : ∀ ρ > 0, 2 * ρ * deriv (Real.log ∘ φ) ρ =
      2 * b * p * ρ ^ p * (a * Real.exp (b * ρ ^ p) / (C_floor + a * Real.exp (b * ρ ^ p))) := by
    intro ρ hρ
    have hφ_pos : 0 < φ ρ := by dsimp [φ]; positivity
    have hφ_deriv : HasDerivAt φ (a * b * p * ρ ^ (p - 1) * Real.exp (b * ρ ^ p)) ρ :=
      (((((hasDerivAt_rpow_pos hρ).const_mul b).exp).const_mul a).const_add C_floor).congr_deriv
        (by ring)
    have hpow_eq : ρ * ρ ^ (p - 1) = ρ ^ p := by
      rw [← Real.rpow_one_add' hρ.le (by linarith : (1 : ℝ) + (p - 1) ≠ 0), add_sub_cancel]
    rw [deriv_log_comp_eq hφ_deriv hφ_pos.ne']; dsimp [φ]
    rw [show 2 * ρ * (a * b * p * ρ ^ (p - 1) * Real.exp (b * ρ ^ p) /
        (C_floor + a * Real.exp (b * ρ ^ p))) = 2 * b * p * (ρ * ρ ^ (p - 1)) *
        (a * Real.exp (b * ρ ^ p) / (C_floor + a * Real.exp (b * ρ ^ p))) by ring, hpow_eq]
  have hrpow_top : Tendsto (fun ρ : ℝ ↦ ρ ^ p) atTop atTop := tendsto_rpow_atTop hp
  have hratio_top : Tendsto (fun ρ : ℝ ↦
      a * Real.exp (b * ρ ^ p) / (C_floor + a * Real.exp (b * ρ ^ p))) atTop (𝓝 1) := by
    have hexp_top : Tendsto (fun ρ : ℝ ↦ a * Real.exp (b * ρ ^ p)) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos ha).mpr
        (Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos hb).mpr hrpow_top))
    have hden : Tendsto (fun ρ : ℝ ↦ 1 + C_floor / (a * Real.exp (b * ρ ^ p))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hexp_top)
    refine (show Tendsto (fun ρ : ℝ ↦ (1 + C_floor / (a * Real.exp (b * ρ ^ p)))⁻¹) atTop (𝓝 1)
      from by simpa using hden.inv₀ one_ne_zero).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ _
    have hae : a * Real.exp (b * ρ ^ p) ≠ 0 := (mul_pos ha (Real.exp_pos _)).ne'
    field_simp [hae]; ring
  have hprod_top : Tendsto (fun ρ : ℝ ↦ 2 * ρ * deriv (Real.log ∘ φ) ρ) atTop atTop := by
    refine (((tendsto_const_mul_atTop_of_pos (by positivity : 0 < 2 * b * p)).mpr
      hrpow_top).atTop_mul_pos one_pos hratio_top).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ; exact (hderiv ρ hρ).symm
  refine ⟨hprod_top, fun M ↦ ?_⟩
  have hR_pos : 0 < R_box := lt_of_le_of_lt (by positivity) hR
  obtain ⟨ρ₀, hρ₀⟩ := eventually_atTop.mp (hprod_top (Ici_mem_atTop (M + 1)))
  let r : ℝ := max (R_box + 1) (Real.sqrt (max ρ₀ 1))
  have hr_gt_R : R_box < r := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  let q : ℝ × ℝ := (r, 0)
  have hq_out : q ∉ computationalBox R_box := fun ⟨_, hle, _⟩ ↦ absurd hle (not_le_of_gt hr_gt_R)
  have hρ_ge : max ρ₀ 1 ≤ meridionalRhoSq q := by
    rw [meridionalRhoSq_apply]
    calc max ρ₀ 1 = Real.sqrt (max ρ₀ 1) ^ 2 :=
          (Real.sq_sqrt (le_trans zero_le_one (le_max_right _ _))).symm
      _ ≤ r ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
      _ = q.1 ^ 2 + q.2 ^ 2 := by simp [q]
  have hρ_pos : 0 < meridionalRhoSq q :=
    lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_max_right _ _)) hρ_ge
  have hφ_pos : 0 < φ (meridionalRhoSq q) := by dsimp [φ]; positivity
  have hφ_diff : DifferentiableAt ℝ φ (meridionalRhoSq q) :=
    (((Real.differentiableAt_rpow_const_of_ne p hρ_pos.ne').const_mul b).exp.const_mul
      a).const_add C_floor
  refine ⟨q, le_trans hR_pos.le hr_gt_R.le, hq_out, ?_⟩
  rw [radial_log_transport_formula hρ_pos hφ_pos hφ_diff,
    show 1 + 2 * q.2 / meridionalRhoSq q * CBar = 1 by simp [q], one_mul]
  exact lt_of_lt_of_le (lt_add_one M) (hρ₀ (meridionalRhoSq q) (le_trans (le_max_left _ _) hρ_ge))

/-! ### 5. Meridional fixed points, localized matrix estimate, and concentration bounds -/

/-- A point $(r, z)$ is a meridional fixed point if both reference transport components
$G_r(r, z)$ and $G_z(r, z)$ vanish there. -/
def IsMeridionalFixedPoint (lam CBar : ℝ) (ψBar : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : Prop :=
  refTransportR lam ψBar q = 0 ∧ refTransportZ lam CBar ψBar q = 0
theorem isMeridionalFixedPoint_def (lam CBar : ℝ) (ψBar : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    IsMeridionalFixedPoint lam CBar ψBar q =
      (refTransportR lam ψBar q = 0 ∧ refTransportZ lam CBar ψBar q = 0) := rfl
@[simp, grind =] theorem isMeridionalFixedPoint_iff (lam CBar : ℝ) (ψBar : ℝ × ℝ → ℝ)
    (q : ℝ × ℝ) :
    IsMeridionalFixedPoint lam CBar ψBar q ↔
      refTransportR lam ψBar q = 0 ∧ refTransportZ lam CBar ψBar q = 0 := Iff.rfl

/-- At any meridional fixed point, the weight-gradient contribution vanishes and
$D(G_r, G_z, \varphi)(q) = \frac{1}{2}(\partial_r G_r(q) + \partial_z G_z(q))$. -/
theorem transportDampingCoeff_eq_of_isMeridionalFixedPoint {lam CBar : ℝ}
    {ψBar φ : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hfp : IsMeridionalFixedPoint lam CBar ψBar q) :
    transportDampingCoeff (refTransportR lam ψBar) (refTransportZ lam CBar ψBar) φ q =
      (1 / 2 : ℝ) * (partialRho (refTransportR lam ψBar) q +
        partialZ (refTransportZ lam CBar ψBar) q) := by
  rw [transportDampingCoeff_apply, hfp.1, hfp.2]; ring

/-- Effective localized low-order matrix damping constant
$\Lambda_{\mathcal{L}}^{\mathrm{mat,loc}} = \Lambda_{\mathcal{L}}^{\mathrm{damp}} -
\sum_{\ell} (\Lambda_{\mathcal{L}}^{\mathrm{damp}} + \Lambda_{\mathcal{L}}^{\mathrm{loc},\ell})
m_{\mathcal{L}}^{0,\mathrm{loc},\ell}$. -/
def localizedLowOrderMatConst {ι : Type*} [Fintype ι] (Λ_damp : ℝ) (Λ_loc m0 : ι → ℝ) : ℝ :=
  Λ_damp - ∑ ℓ : ι, (Λ_damp + Λ_loc ℓ) * m0 ℓ

/-- Effective localized high-order loss constant
$A_{\mathcal{L}}^{k,\mathrm{loc}} =
\sum_{\ell} (\Lambda_{\mathcal{L}}^{\mathrm{damp}} + \Lambda_{\mathcal{L}}^{\mathrm{loc},\ell})
m_{\mathcal{L}}^{k,\mathrm{loc},\ell}$. -/
def localizedHighOrderLossConst {ι : Type*} [Fintype ι] (Λ_damp : ℝ) (Λ_loc mk : ι → ℝ) : ℝ :=
  ∑ ℓ : ι, (Λ_damp + Λ_loc ℓ) * mk ℓ

theorem localizedLowOrderMatConst_def {ι : Type*} [Fintype ι] (Λ_damp : ℝ) (Λ_loc m0 : ι → ℝ) :
    localizedLowOrderMatConst Λ_damp Λ_loc m0 = Λ_damp - ∑ ℓ : ι, (Λ_damp + Λ_loc ℓ) * m0 ℓ := rfl
theorem localizedHighOrderLossConst_def {ι : Type*} [Fintype ι] (Λ_damp : ℝ) (Λ_loc mk : ι → ℝ) :
    localizedHighOrderLossConst Λ_damp Λ_loc mk = ∑ ℓ : ι, (Λ_damp + Λ_loc ℓ) * mk ℓ := rfl

/-- **Localized low-order matrix estimate**: splitting the half-plane into
$\mathbb{D} \setminus \bigcup_\ell B_\ell$ with $\lambda_{\max}(\mathbb{M}_{\mathcal{L}}) \le
-\Lambda_{\mathcal{L}}^{\mathrm{damp}} < 0$ and disjoint measurable pieces $B_\ell$ with
$\lambda_{\max}(\mathbb{M}_{\mathcal{L}}) \le \Lambda_{\mathcal{L}}^{\mathrm{loc},\ell}$ and
concentration bounds yields $\int_{\mathbb{D}} d\xi^\top \mathbb{M}_{\mathcal{L}} d\xi\,dr\,dz \le
-\Lambda_{\mathcal{L}}^{\mathrm{mat,loc}} \mathfrak{E}_0^2 +
A_{\mathcal{L}}^{k,\mathrm{loc}} \mathfrak{H}_k^2$. -/
theorem integral_dotProduct_lowOrderDampingMat_localized_le {ι : Type*} [Fintype ι]
    {lam CBar cuBar cuRes : ℝ} {ψBar : ℝ × ℝ → ℝ}
    {Φ v : Fin 3 → (ℝ × ℝ → ℝ)}
    {B : ι → Set (ℝ × ℝ)} {Λ_damp : ℝ} {Λ_loc m0 mk : ι → ℝ} {k : ℕ}
    (hB_meas : ∀ ℓ, MeasurableSet (B ℓ))
    (hB_disj : Pairwise (Disjoint on B))
    (hΛ_damp_pos : 0 < Λ_damp)
    (hΛ_loc_nn : ∀ ℓ, 0 ≤ Λ_loc ℓ)
    (hdamp : ∀ q : ℝ × ℝ, 0 ≤ q.1 → q ∉ (⋃ ℓ, B ℓ) →
      maxHermitianEigenvalue
        (isHermitian_lowOrderDampingMat lam CBar cuBar cuRes ψBar Φ q) ≤ -Λ_damp)
    (hloc : ∀ ℓ, ∀ q ∈ B ℓ,
      maxHermitianEigenvalue
        (isHermitian_lowOrderDampingMat lam CBar cuBar cuRes ψBar Φ q) ≤ Λ_loc ℓ)
    (hΦ : ∀ i : Fin 3, ∀ᵐ q ∂halfPlaneMeasure, 0 ≤ Φ i q)
    (hv_int : ∀ i : Fin 3, Integrable (fun q ↦ v i q ^ 2 * Φ i q) halfPlaneMeasure)
    (hquad_int : Integrable (fun q ↦ dotProduct (weightedLowOrderState Φ v q)
      (lowOrderDampingMat lam CBar cuBar cuRes ψBar Φ q *ᵥ weightedLowOrderState Φ v q))
      halfPlaneMeasure)
    (hconc : ∀ ℓ, ∫ q in B ℓ, dotProduct (weightedLowOrderState Φ v q)
        (weightedLowOrderState Φ v q) ∂halfPlaneMeasure ≤
      m0 ℓ * lowOrderEnergySq Φ v + mk ℓ * highOrderEnergySq Φ k v) :
    ∫ q, dotProduct (weightedLowOrderState Φ v q)
        (lowOrderDampingMat lam CBar cuBar cuRes ψBar Φ q *ᵥ weightedLowOrderState Φ v q)
        ∂halfPlaneMeasure ≤
      -localizedLowOrderMatConst Λ_damp Λ_loc m0 * lowOrderEnergySq Φ v +
        localizedHighOrderLossConst Λ_damp Λ_loc mk * highOrderEnergySq Φ k v := by
  let dξ := weightedLowOrderState Φ v; let M := lowOrderDampingMat lam CBar cuBar cuRes ψBar Φ
  let hM := fun q ↦ isHermitian_lowOrderDampingMat lam CBar cuBar cuRes ψBar Φ q
  let U : Set (ℝ × ℝ) := ⋃ ℓ, B ℓ
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion hB_meas
  have hnorm_int : Integrable (fun q ↦ dotProduct (dξ q) (dξ q)) halfPlaneMeasure := by
    refine (integrable_finsetSum Finset.univ fun i _ ↦ hv_int i).congr ?_
    filter_upwards [ae_all_iff.mpr hΦ] with q hq
    simp only [dξ, dotProduct, weightedLowOrderState_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show Real.sqrt (Φ i q) * v i q * (Real.sqrt (Φ i q) * v i q) =
      v i q ^ 2 * (Real.sqrt (Φ i q) * Real.sqrt (Φ i q)) by ring, Real.mul_self_sqrt (hq i)]
  have hray_set (S : Set (ℝ × ℝ)) (c : ℝ)
      (hbound : ∀ᵐ q ∂halfPlaneMeasure.restrict S, maxHermitianEigenvalue (hM q) ≤ c) :
      ∫ q in S, dotProduct (dξ q) (M q *ᵥ dξ q) ∂halfPlaneMeasure ≤
        c * ∫ q in S, dotProduct (dξ q) (dξ q) ∂halfPlaneMeasure := by
    rw [← integral_const_mul]
    refine setIntegral_mono_ae_restrict hquad_int.integrableOn
      (hnorm_int.integrableOn.const_mul c) ?_
    filter_upwards [hbound] with q hq
    exact (dotProduct_mulVec_le_maxHermitianEigenvalue (hM q) (dξ q)).trans
      (mul_le_mul_of_nonneg_right hq (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (dξ q i)))
  have hdamp_region := hray_set Uᶜ (-Λ_damp) (by
    filter_upwards [ae_restrict_of_ae (self_mem_ae_restrict measurableSet_halfPlane),
      ae_restrict_mem hU_meas.compl] with q hr hq; exact hdamp q hr hq)
  have hloc_piece (ℓ : ι) := hray_set (B ℓ) (Λ_loc ℓ) (by
    filter_upwards [ae_restrict_mem (hB_meas ℓ)] with q hq; exact hloc ℓ q hq)
  have hU_quad := integral_iUnion_fintype hB_meas hB_disj fun _ ↦ hquad_int.integrableOn
  have hUc_norm : ∫ q in Uᶜ, dotProduct (dξ q) (dξ q) ∂halfPlaneMeasure =
      lowOrderEnergySq Φ v - ∑ ℓ : ι, ∫ q in B ℓ, dotProduct (dξ q) (dξ q) ∂halfPlaneMeasure := by
    rw [setIntegral_compl hU_meas hnorm_int, integral_dotProduct_weightedLowOrderState hΦ hv_int,
      integral_iUnion_fintype hB_meas hB_disj fun _ ↦ hnorm_int.integrableOn]
  have hsplit_bound : ∫ q, dotProduct (dξ q) (M q *ᵥ dξ q) ∂halfPlaneMeasure ≤
      -Λ_damp * lowOrderEnergySq Φ v +
        ∑ ℓ : ι, (Λ_damp + Λ_loc ℓ) * ∫ q in B ℓ, dotProduct (dξ q) (dξ q) ∂halfPlaneMeasure := calc
    ∫ q, dotProduct (dξ q) (M q *ᵥ dξ q) ∂halfPlaneMeasure
        = ∫ q in Uᶜ, dotProduct (dξ q) (M q *ᵥ dξ q) ∂halfPlaneMeasure +
            ∫ q in U, dotProduct (dξ q) (M q *ᵥ dξ q) ∂halfPlaneMeasure := by
          rw [add_comm]; exact (integral_add_compl hU_meas hquad_int).symm
      _ ≤ -Λ_damp * ∫ q in Uᶜ, dotProduct (dξ q) (dξ q) ∂halfPlaneMeasure +
            ∑ ℓ : ι, Λ_loc ℓ * ∫ q in B ℓ, dotProduct (dξ q) (dξ q) ∂halfPlaneMeasure :=
          add_le_add hdamp_region (hU_quad ▸ Finset.sum_le_sum fun ℓ _ ↦ hloc_piece ℓ)
      _ = -Λ_damp * lowOrderEnergySq Φ v + ∑ ℓ : ι, (Λ_damp + Λ_loc ℓ) *
            ∫ q in B ℓ, dotProduct (dξ q) (dξ q) ∂halfPlaneMeasure := by
          rw [hUc_norm, mul_sub, Finset.mul_sum, sub_eq_add_neg, add_assoc]; congr 1
          rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
  refine (hsplit_bound.trans (add_le_add le_rfl (Finset.sum_le_sum fun ℓ _ ↦
    mul_le_mul_of_nonneg_left (hconc ℓ) (by linarith [hΛ_damp_pos, hΛ_loc_nn ℓ])))).trans_eq ?_
  simp only [mul_add, Finset.sum_add_distrib, localizedLowOrderMatConst_def,
    localizedHighOrderLossConst_def, ← mul_assoc, ← Finset.sum_mul]; ring

/-- **Pointwise $L^\infty(B_\ell)$ local concentration bound**: if
$|v_i(q)| \le P_i^0 \mathfrak{E}_0 + P_i^k \mathfrak{H}_k$ and $\Phi_i(q) \le W_i$ on a
finite-measure piece $B_\ell$, then
$\int_{B_\ell} |d\xi|^2\,dr\,dz \le m_0 \mathfrak{E}_0^2 + m_k \mathfrak{H}_k^2$ with
$m_0 = 2 |B_\ell| \sum_i W_i (P_i^0)^2$ and $m_k = 2 |B_\ell| \sum_i W_i (P_i^k)^2$. -/
theorem local_concentration_of_pointwise_bound {Φ v : Fin 3 → (ℝ × ℝ → ℝ)}
    {B : Set (ℝ × ℝ)} {k : ℕ} {W P0 Pk : Fin 3 → ℝ}
    (hB_meas : MeasurableSet B) (hB_fin : halfPlaneMeasure B ≠ ⊤)
    (hΦ_nn : ∀ i : Fin 3, ∀ q ∈ B, 0 ≤ Φ i q) (hΦ_le : ∀ i : Fin 3, ∀ q ∈ B, Φ i q ≤ W i)
    (hv_le : ∀ i : Fin 3, ∀ q ∈ B,
      |v i q| ≤ P0 i * lowOrderEnergy Φ v + Pk i * highOrderEnergy Φ k v)
    (hΦ_ae : ∀ i : Fin 3, ∀ᵐ q ∂halfPlaneMeasure, 0 ≤ Φ i q)
    (h_int : IntegrableOn (fun q ↦ dotProduct (weightedLowOrderState Φ v q)
      (weightedLowOrderState Φ v q)) B halfPlaneMeasure) :
    ∫ q in B, dotProduct (weightedLowOrderState Φ v q) (weightedLowOrderState Φ v q)
        ∂halfPlaneMeasure ≤
      (2 * halfPlaneMeasure.real B * ∑ i : Fin 3, W i * P0 i ^ 2) * lowOrderEnergySq Φ v +
        (2 * halfPlaneMeasure.real B * ∑ i : Fin 3, W i * Pk i ^ 2) *
          highOrderEnergySq Φ k v := by
  let E0 := lowOrderEnergy Φ v; let Hk := highOrderEnergy Φ k v
  let C : ℝ := ∑ i : Fin 3, W i * (2 * (P0 i * E0) ^ 2 + 2 * (Pk i * Hk) ^ 2)
  have hpt : ∀ q ∈ B,
      dotProduct (weightedLowOrderState Φ v q) (weightedLowOrderState Φ v q) ≤ C := fun q hqB ↦ by
    simp only [dotProduct, weightedLowOrderState_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hΦi_nn := hΦ_nn i q hqB
    rw [show Real.sqrt (Φ i q) * v i q * (Real.sqrt (Φ i q) * v i q) = Φ i q * |v i q| ^ 2 by
      rw [sq_abs, show Real.sqrt (Φ i q) * v i q * (Real.sqrt (Φ i q) * v i q) =
        (Real.sqrt (Φ i q) * Real.sqrt (Φ i q)) * v i q ^ 2 by ring, Real.mul_self_sqrt hΦi_nn]]
    have hv_sq : |v i q| ^ 2 ≤ 2 * (P0 i * E0) ^ 2 + 2 * (Pk i * Hk) ^ 2 :=
      (pow_le_pow_left₀ (abs_nonneg _) (hv_le i q hqB) 2).trans
        (by nlinarith [sq_nonneg (P0 i * E0 - Pk i * Hk)])
    exact (mul_le_mul_of_nonneg_left hv_sq hΦi_nn).trans
      (mul_le_mul_of_nonneg_right (hΦ_le i q hqB) (by positivity))
  refine (setIntegral_mono_ae_restrict h_int (integrableOn_const hB_fin)
    (ae_restrict_of_forall_mem hB_meas hpt)).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul]
  have hC_eq : C = (2 * ∑ i : Fin 3, W i * P0 i ^ 2) * E0 ^ 2 +
      (2 * ∑ i : Fin 3, W i * Pk i ^ 2) * Hk ^ 2 := by
    simp only [C, mul_pow, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
  change halfPlaneMeasure.real B * C = _
  rw [hC_eq, lowOrderEnergy_sq hΦ_ae v, highOrderEnergy_sq hΦ_ae k v]; ring

/-- **Local $L^2(B_\ell)$ concentration bound**: if $\int_{B_\ell} v_i^2\,dr\,dz \le
Q_i^0 \mathfrak{E}_0^2 + Q_i^k \mathfrak{H}_k^2$ and $\Phi_i(q) \le W_i$ on $B_\ell$, then
$\int_{B_\ell} |d\xi|^2\,dr\,dz \le (\sum_i W_i Q_i^0)\mathfrak{E}_0^2 +
(\sum_i W_i Q_i^k)\mathfrak{H}_k^2$. -/
theorem local_concentration_of_L2_bound {Φ v : Fin 3 → (ℝ × ℝ → ℝ)}
    {B : Set (ℝ × ℝ)} {k : ℕ} {W Q0 Qk : Fin 3 → ℝ}
    (hB_meas : MeasurableSet B) (hW_nn : ∀ i : Fin 3, 0 ≤ W i)
    (hΦ_nn : ∀ i : Fin 3, ∀ q ∈ B, 0 ≤ Φ i q) (hΦ_le : ∀ i : Fin 3, ∀ q ∈ B, Φ i q ≤ W i)
    (hL2_int : ∀ i : Fin 3, IntegrableOn (fun q ↦ v i q ^ 2) B halfPlaneMeasure)
    (hL2 : ∀ i : Fin 3, ∫ q in B, v i q ^ 2 ∂halfPlaneMeasure ≤
      Q0 i * lowOrderEnergySq Φ v + Qk i * highOrderEnergySq Φ k v)
    (hv_int : ∀ i : Fin 3, IntegrableOn (fun q ↦ v i q ^ 2 * Φ i q) B halfPlaneMeasure) :
    ∫ q in B, dotProduct (weightedLowOrderState Φ v q) (weightedLowOrderState Φ v q)
        ∂halfPlaneMeasure ≤
      (∑ i : Fin 3, W i * Q0 i) * lowOrderEnergySq Φ v +
        (∑ i : Fin 3, W i * Qk i) * highOrderEnergySq Φ k v := by
  have hdot_eq : ∫ q in B, dotProduct (weightedLowOrderState Φ v q)
      (weightedLowOrderState Φ v q) ∂halfPlaneMeasure =
      ∑ i : Fin 3, ∫ q in B, v i q ^ 2 * Φ i q ∂halfPlaneMeasure := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hv_int i]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hB_meas] with q hqB
    simp only [dotProduct, weightedLowOrderState_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show Real.sqrt (Φ i q) * v i q * (Real.sqrt (Φ i q) * v i q) =
      v i q ^ 2 * (Real.sqrt (Φ i q) * Real.sqrt (Φ i q)) by ring,
      Real.mul_self_sqrt (hΦ_nn i q hqB)]
  have hcomp_le (i : Fin 3) : ∫ q in B, v i q ^ 2 * Φ i q ∂halfPlaneMeasure ≤
      W i * (Q0 i * lowOrderEnergySq Φ v + Qk i * highOrderEnergySq Φ k v) := by
    have hmono : ∫ q in B, v i q ^ 2 * Φ i q ∂halfPlaneMeasure ≤
        ∫ q in B, W i * v i q ^ 2 ∂halfPlaneMeasure := by
      refine setIntegral_mono_ae_restrict (hv_int i) ((hL2_int i).const_mul (W i)) ?_
      filter_upwards [ae_restrict_mem hB_meas] with q hqB
      exact (mul_le_mul_of_nonneg_left (hΦ_le i q hqB) (sq_nonneg _)).trans_eq (mul_comm _ _)
    exact hmono.trans
      ((integral_const_mul (W i) _).symm ▸ mul_le_mul_of_nonneg_left (hL2 i) (hW_nn i))
  rw [hdot_eq]
  refine (Finset.sum_le_sum fun i _ ↦ hcomp_le i).trans_eq ?_
  simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]

/-- **Smooth non-degenerate strict damping witness**: for $\lambda = 1/2$, $\bar C = 0$,
$\bar c_u = -1$, $c_{u,\mathrm{res}} = 0$, $\bar\psi = 0$, and the admissible quadratic weight
$\Phi_i(q) = 1 + r^2 + z^2$ (`smoothQuadraticWeight`), `lowOrderDampingMat` is strictly negative
definite everywhere with $\lambda_{\max}(\mathbb{M}_{\mathcal{L}}(q)) \le -1/2 < 0$. -/
theorem exists_smooth_strict_lowOrderDampingMat_witness :
    ∃ (lam CBar cuBar cuRes : ℝ) (ψBar : ℝ × ℝ → ℝ) (Φ : Fin 3 → (ℝ × ℝ → ℝ)),
      ContDiff ℝ ∞ ψBar ∧
      (∀ i, ContDiff ℝ ∞ (Φ i) ∧ ∀ q, 1 ≤ Φ i q) ∧
      HasWeightCoercivityFloor 1 Φ ∧ HasFarFieldVelocityGrowth 1 1 Φ ∧
      (∀ i, IsRadiallyEven (Φ i)) ∧
      ∀ q : ℝ × ℝ,
        maxHermitianEigenvalue
          (isHermitian_lowOrderDampingMat lam CBar cuBar cuRes ψBar Φ q) ≤ -(1 / 2 : ℝ) ∧
        maxHermitianEigenvalue
          (isHermitian_lowOrderDampingMat lam CBar cuBar cuRes ψBar Φ q) < 0 := by
  have hΦ_cd : ∀ i : Fin 3, ContDiff ℝ ∞ (smoothQuadraticWeight i) := fun _ ↦
    contDiff_const.add ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))
  refine ⟨1 / 2, 0, -1, 0, fun _ ↦ 0, smoothQuadraticWeight, contDiff_const,
    fun i ↦ ⟨hΦ_cd i, fun q ↦ by
      simp only [smoothQuadraticWeight_apply]; linarith [meridionalRhoSq_nonneg q]⟩,
    admissible_smoothQuadraticWeight.1, admissible_smoothQuadraticWeight.2.1,
    admissible_smoothQuadraticWeight.2.2, fun q ↦ ?_⟩
  have hle : maxHermitianEigenvalue
      (isHermitian_lowOrderDampingMat (1 / 2) 0 (-1) 0 (fun _ ↦ 0) smoothQuadraticWeight q) ≤
        -(1 / 2 : ℝ) := by
    refine maxHermitianEigenvalue_tail_le_of_scalar_bound
      (Eventually.of_forall fun _ ↦ rfl) fun i ↦ ?_
    have hpos : 0 < smoothQuadraticWeight i q := by
      simp only [smoothQuadraticWeight_apply]; linarith [meridionalRhoSq_nonneg q]
    have hdiff := ((hΦ_cd i).contDiffAt (x := q)).differentiableAt (by simp)
    have hpr : partialRho (smoothQuadraticWeight i) q = 2 * q.1 := by
      rw [partialRho_def]
      exact ((((hasDerivAt_pow 2 q.1).add_const (q.2 ^ 2)).const_add 1).congr_deriv (by ring)).deriv
    have hpz : partialZ (smoothQuadraticWeight i) q = 2 * q.2 := by
      rw [partialZ_def]
      exact ((((hasDerivAt_pow 2 q.2).const_add (q.1 ^ 2)).const_add 1).congr_deriv (by ring)).deriv
    rw [partialRho_log_of_pos hpos hdiff, partialZ_log_of_pos hpos hdiff, hpr, hpz]
    have hnum : q.1 * (2 * q.1 / smoothQuadraticWeight i q) +
        q.2 * (2 * q.2 / smoothQuadraticWeight i q) +
        2 * 0 * (2 * q.2 / smoothQuadraticWeight i q) =
        2 * ((q.1 ^ 2 + q.2 ^ 2) / (1 + (q.1 ^ 2 + q.2 ^ 2))) := by
      simp only [smoothQuadraticWeight_apply, meridionalRhoSq_apply]; ring
    rw [hnum]
    linarith [div_le_one_of_le₀ (by linarith : q.1 ^ 2 + q.2 ^ 2 ≤ 1 + (q.1 ^ 2 + q.2 ^ 2))
      (by positivity : 0 ≤ 1 + (q.1 ^ 2 + q.2 ^ 2))]
  exact ⟨hle, by linarith⟩

end Papers.arxiv_2609_10867
end
