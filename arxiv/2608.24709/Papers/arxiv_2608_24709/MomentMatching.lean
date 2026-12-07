module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Martinelli, Lucia Pezzetti, Niklas
   Schmid, Florian Dorfler, John Lygeros, "Bounded Linear Programs for Data-Driven Optimal
   Control via Moment-Matching", arXiv:2608.24709 (v1), https://arxiv.org/abs/2608.24709, DOI:
   https://doi.org/10.1109/LCSYS.2026.3706924. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Papers.arxiv_2608_24709.PolynomialFeatures

import Mathlib.Analysis.Matrix.PosDef

/-!
# Quadratic Moment Characterization and Polynomial Moment-Matching Guarantees

This module formalizes Propositions 2 and 3 of Section IV.B and the $\ell_1$ scale normalization of
Section V.C in Martinelli et al. (`arXiv:2608.24709v1`):

1. **Proposition 2 (lines 323–330)**: for quadratic features
   $\mathcal{S}^{\text{quad}}$ ($d = 1$), the data-driven LP Eq. (6) admits a
   finite solution if and only if there exists $\lambda \in \mathbb{R}^N_+ \setminus \{0\}$ with
   $\mathrm{mat}(\mathbf{\Phi} \lambda) \succeq 0$ (proved constructively on
   $\mathbb{R}^{n+m}$ via the Schur complement covariance and spectral square-root Dirac atoms,
   both for the full $(k+1)^2$ representation and the reduced $(k+1)(k+2)/2$ symmetric
   parameterization `quadSymmFeatureMapFin`, including finite weighted total variation
   $\int w\,dc < \infty$ for any weight $w$, plus a sharpness counterexample on bounded subsets
   showing why $\mathbf{Z} = \mathbb{R}^k$ is required).
2. **Proposition 3 (lines 336–351)**: given auxiliary samples
   $y_1, \ldots, y_M \in \mathbf{Z}$ and auxiliary data matrix $\mathbf{\Phi}_A$, if
   $\mathrm{mat}(\mathbf{\Phi} \lambda) = \mathrm{mat}(\mathbf{\Phi}_A \mu)$ for some
   $\lambda \in \mathbb{R}^N_+ \setminus \{0\}$ and $\mu \in \mathbb{R}^M_+ \setminus \{0\}$, then
   choosing the discrete Dirac mixture $c = \sum_{i=1}^M \mu_i \delta_{y_i}$ guarantees a finite
   solution to Eq. (6), and implies $\mathrm{mat}(\mathbf{\Phi} \lambda)
   \succeq 0$ (proved for both the reduced $r = \rho(\rho+1)/2$ symmetric parameterization
   `polySymmDataLP_bounded_of_momentMatching` and the full $\rho^2$ parameterization
   `polyDataLP_bounded_of_momentMatching`).
3. **Scale normalization (Section V.C, line 590)**: normalizing $\lambda \in \mathbb{R}^N_+
   \setminus \{0\}$ to $\|\tilde{\lambda}\|_1 = 1$ while preserving the moment-matching equation.

## Main declarations

- `quadBasisVec`, `quadFeatureMap`, `quadFeatureMapFin`, `quadMatMulVec`,
  `quadDataLP_posSemidef_of_bounded`, `quadDataLP_bounded_of_posSemidef`,
  `quadDataLP_bounded_iff_exists_posSemidef`, `quadDataLP_bounded_of_posSemidef_weighted`,
  `quadDataLP_bounded_iff_exists_posSemidef_weighted`,
  `exists_posSemidef_no_measure_supportedOn_ball`.
- `quadBasisVecFin`, `quadSymmFeatureMap`, `quadSymmFeatureMapFin`, `quadSymmMatMulVec`,
  `quadSymmDataLP_posSemidef_of_bounded`, `quadSymmDataLP_bounded_of_posSemidef`,
  `quadSymmDataLP_bounded_iff_exists_posSemidef`,
  `quadSymmDataLP_bounded_of_posSemidef_weighted`,
  `quadSymmDataLP_bounded_iff_exists_posSemidef_weighted`.
- `auxDataMatrix`, `unvecMat_auxDataMatrix_mulVec`, `posSemidef_unvecMat_auxDataMatrix`,
  `polyDataLP_bounded_of_momentMatching`, `svecInv_auxSymmDataMatrix_mulVec`,
  `posSemidef_svecInv_auxSymmDataMatrix`, `polySymmDataLP_bounded_of_momentMatching`,
  `l1_normalize_momentMatching`.

## Source correspondence

In `L-CSS_Final_Version.tex`:
- Section IV.B, Proposition 2 (Eq. (10), lines 323–330):
  `quadBasisVec`, `quadFeatureMap`, `quadFeatureMapFin`, `quadMatMulVec`,
  `quadDataLP_posSemidef_of_bounded`, `quadDataLP_bounded_of_posSemidef`,
  `quadDataLP_bounded_iff_exists_posSemidef`,
  `quadDataLP_bounded_iff_exists_posSemidef_weighted`, `quadSymmFeatureMapFin`,
  `quadSymmDataLP_bounded_iff_exists_posSemidef`,
  `quadSymmDataLP_bounded_iff_exists_posSemidef_weighted`,
  `exists_posSemidef_no_measure_supportedOn_ball`.
- Section IV.B, Proposition 3 (Eq. (11), lines 336–351):
  `auxDataMatrix`, `unvecMat_auxDataMatrix_mulVec`, `posSemidef_unvecMat_auxDataMatrix`,
  `polyDataLP_bounded_of_momentMatching`, `svecInv_auxSymmDataMatrix_mulVec`,
  `posSemidef_svecInv_auxSymmDataMatrix`, `polySymmDataLP_bounded_of_momentMatching`.
- Section V.C (line 590): `l1_normalize_momentMatching`.
-/

public section

open Filter MeasureTheory
open scoped Matrix

namespace Papers.arxiv_2608_24709

section Proposition2

variable {k N : ℕ}

/-- Degree-1 monomial vector `p(z) = [1; z] : Option (Fin k) → ℝ` (`none ↦ 1`, `some j ↦ z j`)
for quadratic value/Q-function approximation `𝒮^{quad}` (Section IV.B, line 322). -/
@[expose] def quadBasisVec (z : Fin k → ℝ) : Option (Fin k) → ℝ
  | none => 1
  | some j => z j

@[simp, grind =]
lemma quadBasisVec_none (z : Fin k → ℝ) : quadBasisVec z none = 1 := rfl

@[simp, grind =]
lemma quadBasisVec_some (z : Fin k → ℝ) (j : Fin k) : quadBasisVec z (some j) = z j := rfl

/-- Quadratic feature map `φ(z) = vec([1; z] [1; z]ᵀ)` indexed by `Option (Fin k) × Option (Fin k)`
for `𝒮^{quad}` (Section IV.B, line 322). -/
@[expose] def quadFeatureMap (z : Fin k → ℝ) : Option (Fin k) × Option (Fin k) → ℝ :=
  matVec (Matrix.vecMulVec (quadBasisVec z) (quadBasisVec z))

/-- Equivalently indexed quadratic feature map `φ(z) : Fin ((k + 1)^2) → ℝ`. -/
@[expose] noncomputable def quadFeatureMapFin (z : Fin k → ℝ) :
    Fin (Fintype.card (Option (Fin k) × Option (Fin k))) → ℝ :=
  quadFeatureMap z ∘ (Fintype.equivFin (Option (Fin k) × Option (Fin k))).symm

/-- Matricized combination `mat(Φ λ)` for quadratic features `quadFeatureMapFin`. -/
@[expose] noncomputable def quadMatMulVec (γ : ℝ) (z zPlus : Fin N → (Fin k → ℝ))
    (lam : Fin N → ℝ) : Matrix (Option (Fin k)) (Option (Fin k)) ℝ :=
  unvecMat
    ((dataMatrix quadFeatureMapFin γ z zPlus *ᵥ lam) ∘
      Fintype.equivFin (Option (Fin k) × Option (Fin k)))

lemma quadMatMulVec_apply (γ : ℝ) (z zPlus : Fin N → (Fin k → ℝ)) (lam : Fin N → ℝ)
    (a b : Option (Fin k)) :
    quadMatMulVec γ z zPlus lam a b =
      ∑ i : Fin N, lam i *
        (quadBasisVec (z i) a * quadBasisVec (z i) b -
          γ * (quadBasisVec (zPlus i) a * quadBasisVec (zPlus i) b)) := by
  simp only [quadMatMulVec, unvecMat_apply, Function.comp_apply, Matrix.mulVec, dotProduct,
    dataMatrix_apply, quadFeatureMapFin, Equiv.symm_apply_apply, quadFeatureMap, matVec_apply,
    Matrix.vecMulVec_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Top-left entry `(mat(Φ λ))_{0,0} = (1 - γ) ∑_i λ_i`. -/
theorem quadMatMulVec_none_none (γ : ℝ) (z zPlus : Fin N → (Fin k → ℝ)) (lam : Fin N → ℝ) :
    quadMatMulVec γ z zPlus lam none none = (1 - γ) * ∑ i : Fin N, lam i := by
  rw [quadMatMulVec_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [quadBasisVec_none, mul_one]
  ring

private lemma integrable_finset_sum_fn {α ι : Type*} [MeasurableSpace α] (c : Measure α)
    (s : Finset ι) (g : ι → α → ℝ) (hg : ∀ i ∈ s, Integrable (g i) c) :
    Integrable (fun w ↦ ∑ i ∈ s, g i w) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hg a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hfun : (fun w ↦ ∑ i ∈ insert a s, g i w) = (fun w ↦ g a w + ∑ i ∈ s, g i w) := by
      funext w
      simp [Finset.sum_insert ha]
    rw [hfun]
    exact h1.add h2

private lemma integral_finset_sum_fn {α ι : Type*} [MeasurableSpace α] (c : Measure α)
    (s : Finset ι) (g : ι → α → ℝ) (hg : ∀ i ∈ s, Integrable (g i) c) :
    ∫ w, (∑ i ∈ s, g i w) ∂c = ∑ i ∈ s, ∫ w, g i w ∂c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hg a (Finset.mem_insert_self a s)
    have h2 := integrable_finset_sum_fn c s g fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add h1 h2, ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-- **Proposition 2, Necessity (line 324)**: if `q ∈ 𝒮^{quad}` and the
data-driven LP Eq. (6) is bounded for a positive finite measure `c` with
second moments, then there exists `λ ∈ ℝ^N_+ \ {0}` such that `mat(Φ λ) ⪰ 0`. -/
theorem quadDataLP_posSemidef_of_bounded
    (c : Measure (Fin k → ℝ)) [IsFiniteMeasure c] (hc_pos : 0 < c Set.univ)
    (hc_int : ∀ a b : Option (Fin k), Integrable (fun w ↦ quadBasisVec w a * quadBasisVec w b) c)
    (γ : ℝ)
    (z zPlus : Fin N → (Fin k → ℝ)) (ℓVec : Fin N → ℝ) (hℓ : ∀ i : Fin N, 0 ≤ ℓVec i)
    (hbdd : IsDataLPBounded (dataMatrix quadFeatureMapFin γ z zPlus) ℓVec
      (featureMomentVec c quadFeatureMapFin)) :
    ∃ lam : Fin N → ℝ, (∀ i : Fin N, 0 ≤ lam i) ∧ lam ≠ 0 ∧
      (quadMatMulVec γ z zPlus lam).PosSemidef := by
  obtain ⟨lam, hlam, hmul⟩ := (dataLP_bounded_iff_exists_nonneg_mulVec hℓ).mp hbdd
  let e := Fintype.equivFin (Option (Fin k) × Option (Fin k))
  have hmat_entry : ∀ a b : Option (Fin k),
      quadMatMulVec γ z zPlus lam a b = ∫ w, quadBasisVec w a * quadBasisVec w b ∂c := by
    intro a b
    have hj := congrFun hmul (e (a, b))
    dsimp only [e] at hj
    simpa [quadMatMulVec, unvecMat_apply, Function.comp_apply, featureMomentVec_def,
      quadFeatureMapFin, Equiv.symm_apply_apply, quadFeatureMap, matVec_apply,
      Matrix.vecMulVec_apply] using hj
  have hsymm : (quadMatMulVec γ z zPlus lam).IsSymm := by
    ext a b
    simp only [Matrix.transpose_apply, hmat_entry]
    exact integral_congr_ae (Eventually.of_forall fun w ↦ mul_comm _ _)
  have hpsd : (quadMatMulVec γ z zPlus lam).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun v ↦ ?_
    simp only [star_trivial]
    have hquad_eq : v ⬝ᵥ (quadMatMulVec γ z zPlus lam *ᵥ v) =
        ∫ w, (v ⬝ᵥ quadBasisVec w) ^ 2 ∂c := by
      have hpoint : ∀ w : Fin k → ℝ,
          (∑ a : Option (Fin k), ∑ b : Option (Fin k),
            v a * (quadBasisVec w a * quadBasisVec w b * v b)) =
          (v ⬝ᵥ quadBasisVec w) ^ 2 := by
        intro w
        simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      have hint_ab : ∀ a b : Option (Fin k),
          Integrable (fun w ↦ v a * (quadBasisVec w a * quadBasisVec w b * v b)) c := by
        intro a b
        have h1 := ((hc_int a b).const_mul (v a)).mul_const (v b)
        simpa [mul_assoc] using h1
      simp only [dotProduct, Matrix.mulVec, hmat_entry, Finset.mul_sum]
      have hinner : ∀ a : Option (Fin k),
          (∑ b : Option (Fin k), v a * ((∫ w, quadBasisVec w a * quadBasisVec w b ∂c) * v b)) =
            ∫ w, (∑ b : Option (Fin k), v a * (quadBasisVec w a * quadBasisVec w b * v b)) ∂c := by
        intro a
        rw [integral_finset_sum_fn c Finset.univ _ fun b _ ↦ hint_ab a b]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← mul_assoc, ← integral_const_mul, ← integral_mul_const]
        simp only [mul_assoc]
      simp_rw [hinner]
      rw [← integral_finset_sum_fn c Finset.univ _ fun a _ ↦
        integrable_finset_sum_fn c Finset.univ _ fun b _ ↦ hint_ab a b]
      exact integral_congr_ae (Eventually.of_forall hpoint)
    rw [hquad_eq]
    exact integral_nonneg fun w ↦ sq_nonneg _
  have hne : lam ≠ 0 := by
    intro hzero
    have h00 := hmat_entry none none
    rw [quadMatMulVec_none_none, hzero] at h00
    simp only [Pi.zero_apply, Finset.sum_const_zero, mul_zero, quadBasisVec_none, mul_one,
      integral_const, smul_eq_mul, Measure.real] at h00
    have hfin : c Set.univ ≠ ⊤ := measure_ne_top c Set.univ
    have hpos : 0 < (c Set.univ).toReal := ENNReal.toReal_pos hc_pos.ne' hfin
    linarith
  exact ⟨lam, hlam, hne, hpsd⟩

/-- Schur complement covariance matrix `Cov = m₀⁻¹ M_{11} - μ μᵀ` for a positive semidefinite
quadratic moment matrix `M` with `m₀ = M none none > 0`. -/
private noncomputable def schurCovMatrix (M : Matrix (Option (Fin k)) (Option (Fin k)) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  let m₀ := M none none
  let μ : Fin k → ℝ := fun j ↦ m₀⁻¹ * M (some j) none
  Matrix.of fun i j ↦ m₀⁻¹ * M (some i) (some j) - μ i * μ j

private theorem posSemidef_schurCovMatrix
    {M : Matrix (Option (Fin k)) (Option (Fin k)) ℝ} (hM : M.PosSemidef) (hm₀ : 0 < M none none) :
    (schurCovMatrix M).PosSemidef := by
  have hsymmM : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
  have hsymmCov : (schurCovMatrix M).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, schurCovMatrix, Matrix.of_apply]
    have hij : M (some j) (some i) = M (some i) (some j) :=
      congrFun (congrFun hsymmM (some i)) (some j)
    rw [hij]
    ring
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hsymmCov) fun v ↦ ?_
  simp only [star_trivial]
  let m₀ := M none none
  let μ : Fin k → ℝ := fun j ↦ m₀⁻¹ * M (some j) none
  let w : Option (Fin k) → ℝ := fun o ↦ Option.elim o (-(v ⬝ᵥ μ)) v
  have hw_nonneg : 0 ≤ w ⬝ᵥ (M *ᵥ w) := by
    simpa using hM.dotProduct_mulVec_nonneg w
  have hrow_symm : ∀ j : Fin k, M none (some j) = M (some j) none := fun j ↦
    congrFun (congrFun hsymmM (some j)) none
  have hquad_id : w ⬝ᵥ (M *ᵥ w) = m₀ * (v ⬝ᵥ (schurCovMatrix M *ᵥ v)) := by
    have hm₀_ne : m₀ ≠ 0 := hm₀.ne'
    have hm₀_mul : m₀ * m₀⁻¹ = 1 := mul_inv_cancel₀ hm₀_ne
    simp only [w, dotProduct, Matrix.mulVec, Fintype.sum_option, Option.elim_none, Option.elim_some,
      schurCovMatrix, Matrix.of_apply, hrow_symm]
    change (-(v ⬝ᵥ μ)) * (m₀ * (-(v ⬝ᵥ μ)) + ∑ x : Fin k, M (some x) none * v x) +
        ∑ x : Fin k, v x * (M (some x) none * (-(v ⬝ᵥ μ)) +
          ∑ y : Fin k, M (some x) (some y) * v y) =
      m₀ * ∑ x : Fin k, v x * ∑ y : Fin k, (m₀⁻¹ * M (some x) (some y) - μ x * μ y) * v y
    have h1 : (∑ x : Fin k, M (some x) none * v x) = m₀ * (v ⬝ᵥ μ) := by
      simp only [μ, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      calc M (some x) none * v x = (m₀ * m₀⁻¹) * M (some x) none * v x := by
            rw [hm₀_mul, one_mul]
        _ = m₀ * (v x * (m₀⁻¹ * M (some x) none)) := by ring
    have h2 : (∑ x : Fin k, v x * (-(v ⬝ᵥ μ) * M (some x) none)) =
        -(m₀ * (v ⬝ᵥ μ) ^ 2) := by
      have hsum : (∑ x : Fin k, v x * M (some x) none) = m₀ * (v ⬝ᵥ μ) := by
        rw [← h1]
        refine Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
      calc (∑ x : Fin k, v x * (-(v ⬝ᵥ μ) * M (some x) none))
          = -(v ⬝ᵥ μ) * ∑ x : Fin k, v x * M (some x) none := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ by ring
        _ = -(v ⬝ᵥ μ) * (m₀ * (v ⬝ᵥ μ)) := by rw [hsum]
        _ = -(m₀ * (v ⬝ᵥ μ) ^ 2) := by ring
    have h3 : (∑ x : Fin k, v x * ∑ y : Fin k,
          (m₀⁻¹ * M (some x) (some y) - μ x * μ y) * v y) =
        m₀⁻¹ * (∑ x : Fin k, v x * ∑ y : Fin k, M (some x) (some y) * v y) -
          (v ⬝ᵥ μ) ^ 2 := by
      simp only [sub_mul, Finset.sum_sub_distrib, mul_sub]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ by ring
      · simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
    have hexpand : ∑ x : Fin k, v x * (M (some x) none * (-(v ⬝ᵥ μ)) +
          ∑ y : Fin k, M (some x) (some y) * v y) =
        (∑ x : Fin k, v x * (-(v ⬝ᵥ μ) * M (some x) none)) +
          ∑ x : Fin k, v x * ∑ y : Fin k, M (some x) (some y) * v y := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hexpand, h1, h2, h3]
    have hzero_term : -(v ⬝ᵥ μ) * (m₀ * -(v ⬝ᵥ μ) + m₀ * (v ⬝ᵥ μ)) = 0 := by ring
    have hcancel : m₀ * (m₀⁻¹ * ∑ x : Fin k, v x * ∑ y : Fin k,
        M (some x) (some y) * v y) =
        ∑ x : Fin k, v x * ∑ y : Fin k, M (some x) (some y) * v y := by
      rw [← mul_assoc, hm₀_mul, one_mul]
    linarith
  rw [hquad_id] at hw_nonneg
  exact nonneg_of_mul_nonneg_right hw_nonneg hm₀

/-- Spectral square-root columns `b_r(i) = √(λ_r) U_{i,r}` of a positive semidefinite matrix `Cov`
satisfying `∑_r b_r(i) b_r(j) = Cov_{i,j}`. -/
private noncomputable def psdFactorCols {Cov : Matrix (Fin k) (Fin k) ℝ} (hCov : Cov.PosSemidef)
    (r : Fin k) : Fin k → ℝ :=
  fun i ↦ Real.sqrt (hCov.isHermitian.eigenvalues r) *
    (hCov.isHermitian.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ) i r

private theorem sum_psdFactorCols_mul {Cov : Matrix (Fin k) (Fin k) ℝ} (hCov : Cov.PosSemidef)
    (i j : Fin k) :
    ∑ r : Fin k, psdFactorCols hCov r i * psdFactorCols hCov r j = Cov i j := by
  have hspec := hCov.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hij := congrFun (congrFun hspec i) j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply,
    RCLike.ofReal_real_eq_id, Function.comp_apply, id_eq, star_trivial, mul_ite, mul_zero] at hij
  rw [hij]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hev : 0 ≤ hCov.isHermitian.eigenvalues r := hCov.eigenvalues_nonneg r
  dsimp [psdFactorCols]
  have hsq : Real.sqrt (hCov.isHermitian.eigenvalues r) *
      Real.sqrt (hCov.isHermitian.eigenvalues r) = hCov.isHermitian.eigenvalues r :=
    Real.mul_self_sqrt hev
  calc Real.sqrt (hCov.isHermitian.eigenvalues r) *
        (hCov.isHermitian.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ) i r *
        (Real.sqrt (hCov.isHermitian.eigenvalues r) *
          (hCov.isHermitian.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ) j r)
      = (Real.sqrt (hCov.isHermitian.eigenvalues r) *
          Real.sqrt (hCov.isHermitian.eigenvalues r)) *
        (hCov.isHermitian.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ) i r *
        (hCov.isHermitian.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ) j r := by ring
    _ = (hCov.isHermitian.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ) i r *
        hCov.isHermitian.eigenvalues r *
        (hCov.isHermitian.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ) j r := by rw [hsq]; ring

private lemma integrable_finset_sum_dirac {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α)
    (hfin : ∀ j ∈ s, IsFiniteMeasure (μ j)) (f : α → ℝ) (hf : ∀ j ∈ s, Integrable f (μ j)) :
    Integrable f (∑ j ∈ s, μ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun j hj ↦ hfin j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert ha]
    exact h1.add_measure h2

private lemma integral_finset_sum_dirac {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α)
    (hfin : ∀ j ∈ s, IsFiniteMeasure (μ j)) (f : α → ℝ) (hf : ∀ j ∈ s, Integrable f (μ j)) :
    ∫ x, f x ∂(∑ j ∈ s, μ j) = ∑ j ∈ s, ∫ x, f x ∂(μ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := integrable_finset_sum_dirac s μ
      (fun j hj ↦ hfin j (Finset.mem_insert_of_mem hj)) f
      (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    simp_rw [Finset.sum_insert ha]
    rw [integral_add_measure h1 h2,
      ih (fun j hj ↦ hfin j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]

/-- Explicit finitely supported Dirac measure matching any positive semidefinite degree-2 moment
matrix `M` with `M none none > 0` on `ℝ^k`. -/
private noncomputable def quadMomentMeasure {M : Matrix (Option (Fin k)) (Option (Fin k)) ℝ}
    (hM : M.PosSemidef) (hm₀ : 0 < M none none) : Measure (Fin k → ℝ) :=
  if _ : k = 0 then
    ENNReal.ofReal (M none none) • Measure.dirac 0
  else
    let m₀ := M none none
    let μ : Fin k → ℝ := fun j ↦ m₀⁻¹ * M (some j) none
    let b := psdFactorCols (posSemidef_schurCovMatrix hM hm₀)
    ∑ r : Fin k, ENNReal.ofReal (m₀ / (2 * (k : ℝ))) •
      (Measure.dirac (μ + Real.sqrt k • b r) + Measure.dirac (μ - Real.sqrt k • b r))

private theorem quadMomentMeasure_isFiniteMeasure
    {M : Matrix (Option (Fin k)) (Option (Fin k)) ℝ} (hM : M.PosSemidef) (hm₀ : 0 < M none none) :
    IsFiniteMeasure (quadMomentMeasure hM hm₀) := by
  dsimp [quadMomentMeasure]
  split_ifs
  · exact ⟨by simp⟩
  · exact ⟨by simp [ENNReal.mul_lt_top]⟩

private theorem quadMomentMeasure_integral_quadBasis
    {M : Matrix (Option (Fin k)) (Option (Fin k)) ℝ} (hM : M.PosSemidef) (hm₀ : 0 < M none none)
    (a b : Option (Fin k)) :
    ∫ w, quadBasisVec w a * quadBasisVec w b ∂(quadMomentMeasure hM hm₀) = M a b := by
  have hsymmM : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
  dsimp [quadMomentMeasure]
  split_ifs with hk
  · subst hk
    cases a with
    | none =>
      cases b with
      | none =>
        rw [integral_smul_measure, integral_dirac]
        simp [ENNReal.toReal_ofReal hm₀.le]
      | some j => exact Fin.elim0 j
    | some i => exact Fin.elim0 i
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hw_nonneg : 0 ≤ M none none / (2 * (k : ℝ)) := by positivity
    rw [integral_finset_sum_dirac Finset.univ _ (fun _ _ ↦ ⟨by simp⟩) _ fun r _ ↦ ?_]
    · have hterm : ∀ r : Fin k,
          ∫ w, quadBasisVec w a * quadBasisVec w b ∂
            (ENNReal.ofReal (M none none / (2 * (k : ℝ))) •
              (Measure.dirac (fun j ↦ (M none none)⁻¹ * M (some j) none +
                Real.sqrt k * psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r j) +
               Measure.dirac (fun j ↦ (M none none)⁻¹ * M (some j) none -
                Real.sqrt k * psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r j))) =
          (M none none / (2 * (k : ℝ))) *
            ((quadBasisVec (fun j ↦ (M none none)⁻¹ * M (some j) none +
                Real.sqrt k * psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r j) a *
              quadBasisVec (fun j ↦ (M none none)⁻¹ * M (some j) none +
                Real.sqrt k * psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r j) b) +
             (quadBasisVec (fun j ↦ (M none none)⁻¹ * M (some j) none -
                Real.sqrt k * psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r j) a *
              quadBasisVec (fun j ↦ (M none none)⁻¹ * M (some j) none -
                Real.sqrt k * psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r j) b)) := by
        intro r
        rw [integral_smul_measure, integral_add_measure, integral_dirac, integral_dirac,
          smul_eq_mul, ENNReal.toReal_ofReal hw_nonneg]
        · exact integrable_dirac (eNorm_lt_top)
        · exact integrable_dirac (eNorm_lt_top)
      refine (Finset.sum_congr rfl fun r _ ↦ hterm r).trans ?_
      cases a with
      | none =>
        cases b with
        | none =>
          simp only [quadBasisVec_none, mul_one]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
          field_simp
          ring
        | some j =>
          simp only [quadBasisVec_none, quadBasisVec_some, one_mul]
          have hpair : ∀ r : Fin k,
              ((M none none)⁻¹ * M (some j) none +
                Real.sqrt k * psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r j) +
              ((M none none)⁻¹ * M (some j) none -
                Real.sqrt k * psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r j) =
              2 * ((M none none)⁻¹ * M (some j) none) := fun _ ↦ by ring
          simp_rw [hpair]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
          have hm₀_ne : M none none ≠ 0 := hm₀.ne'
          have hsym : M none (some j) = M (some j) none := congrFun (congrFun hsymmM (some j)) none
          rw [hsym]
          field_simp
      | some i =>
        cases b with
        | none =>
          simp only [quadBasisVec_some, quadBasisVec_none, mul_one]
          have hpair : ∀ r : Fin k,
              ((M none none)⁻¹ * M (some i) none +
                Real.sqrt k * psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r i) +
              ((M none none)⁻¹ * M (some i) none -
                Real.sqrt k * psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r i) =
              2 * ((M none none)⁻¹ * M (some i) none) := fun _ ↦ by ring
          simp_rw [hpair]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
          have hm₀_ne : M none none ≠ 0 := hm₀.ne'
          field_simp
        | some j =>
          simp only [quadBasisVec_some]
          let μi := (M none none)⁻¹ * M (some i) none
          let μj := (M none none)⁻¹ * M (some j) none
          have hpair : ∀ r : Fin k,
              (μi + Real.sqrt k * psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r i) *
                (μj + Real.sqrt k * psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r j) +
              (μi - Real.sqrt k * psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r i) *
                (μj - Real.sqrt k * psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r j) =
              2 * (μi * μj) + 2 * (k : ℝ) *
                (psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r i *
                  psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r j) := by
            intro r
            have hsq : Real.sqrt k * Real.sqrt k = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
            calc (μi + Real.sqrt k * psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r i) *
                  (μj + Real.sqrt k * psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r j) +
                (μi - Real.sqrt k * psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r i) *
                  (μj - Real.sqrt k * psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r j)
                = 2 * (μi * μj) + 2 * (Real.sqrt k * Real.sqrt k) *
                  (psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r i *
                    psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r j) := by ring
              _ = 2 * (μi * μj) + 2 * (k : ℝ) *
                  (psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r i *
                    psdFactorCols (posSemidef_schurCovMatrix hM hm₀) r j) := by rw [hsq]
          refine (Finset.sum_congr rfl fun r _ ↦ by rw [hpair r]).trans ?_
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [sum_psdFactorCols_mul (posSemidef_schurCovMatrix hM hm₀) i j]
          simp only [schurCovMatrix, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
          have hm₀_ne : M none none ≠ 0 := hm₀.ne'
          dsimp [μi, μj]
          field_simp
          ring
    · exact ((integrable_dirac (eNorm_lt_top)).add_measure
        (integrable_dirac (eNorm_lt_top))).smul_measure ENNReal.ofReal_ne_top

private theorem quadMomentMeasure_integrable_quadBasis
    {M : Matrix (Option (Fin k)) (Option (Fin k)) ℝ} (hM : M.PosSemidef) (hm₀ : 0 < M none none)
    (a b : Option (Fin k)) :
    Integrable (fun w ↦ quadBasisVec w a * quadBasisVec w b) (quadMomentMeasure hM hm₀) := by
  dsimp [quadMomentMeasure]
  split_ifs
  · exact (integrable_dirac (eNorm_lt_top)).smul_measure ENNReal.ofReal_ne_top
  · exact integrable_finset_sum_dirac Finset.univ _ (fun _ _ ↦ ⟨by simp⟩) _ fun _ _ ↦
      ((integrable_dirac (eNorm_lt_top)).add_measure
        (integrable_dirac (eNorm_lt_top))).smul_measure ENNReal.ofReal_ne_top

/-- **Proposition 2, Sufficiency (lines 324–330)**: on `Z = ℝ^k` with `0 ≤ γ < 1`
and `0 ≤ ℓVec`, if there exists `λ ∈ ℝ^N_+ \ {0}` such that `mat(Φ λ) ⪰ 0` (Eq. (10)),
then there exists a positive finite measure `c` on `ℝ^k` whose moment vector equals `Φ λ` and for
which the data-driven LP Eq. (6) admits a finite optimal solution. -/
theorem quadDataLP_bounded_of_posSemidef
    {γ : ℝ} (hγ₁ : γ < 1)
    (z zPlus : Fin N → (Fin k → ℝ)) (ℓVec : Fin N → ℝ) (hℓ : ∀ i : Fin N, 0 ≤ ℓVec i)
    {lam : Fin N → ℝ} (hlam : ∀ i : Fin N, 0 ≤ lam i) (hne : lam ≠ 0)
    (hpsd : (quadMatMulVec γ z zPlus lam).PosSemidef) :
    ∃ c : Measure (Fin k → ℝ), IsFiniteMeasure c ∧ 0 < c Set.univ ∧
      (∀ a b : Option (Fin k), Integrable (fun w ↦ quadBasisVec w a * quadBasisVec w b) c) ∧
      featureMomentVec c quadFeatureMapFin = dataMatrix quadFeatureMapFin γ z zPlus *ᵥ lam ∧
      IsDataLPBounded (dataMatrix quadFeatureMapFin γ z zPlus) ℓVec
        (featureMomentVec c quadFeatureMapFin) := by
  have hm₀ : 0 < quadMatMulVec γ z zPlus lam none none := by
    rw [quadMatMulVec_none_none]
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
    have hsum_pos : 0 < ∑ i : Fin N, lam i := by
      have hne_i : ∃ i : Fin N, lam i ≠ 0 := Function.ne_iff.mp hne
      obtain ⟨i₀, hi₀⟩ := hne_i
      have hpos_i₀ : 0 < lam i₀ := lt_of_le_of_ne (hlam i₀) hi₀.symm
      exact Finset.sum_pos' (fun i _ ↦ hlam i) ⟨i₀, Finset.mem_univ i₀, hpos_i₀⟩
    exact mul_pos h1γ hsum_pos
  let c := quadMomentMeasure hpsd hm₀
  have hfin : IsFiniteMeasure c := quadMomentMeasure_isFiniteMeasure hpsd hm₀
  have hmom :
      featureMomentVec c quadFeatureMapFin = dataMatrix quadFeatureMapFin γ z zPlus *ᵥ lam := by
    let e := Fintype.equivFin (Option (Fin k) × Option (Fin k))
    ext j
    obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective j
    have heq := quadMomentMeasure_integral_quadBasis hpsd hm₀ a b
    dsimp only [e, c]
    simpa [featureMomentVec_def, quadFeatureMapFin, Equiv.symm_apply_apply, quadFeatureMap,
      matVec_apply, Matrix.vecMulVec_apply, quadMatMulVec, unvecMat_apply] using heq
  have hc_pos : 0 < c Set.univ := by
    by_contra hzero
    rw [not_lt, nonpos_iff_eq_zero] at hzero
    have hc_zero : quadMomentMeasure hpsd hm₀ = 0 := Measure.measure_univ_eq_zero.mp hzero
    have h00 := quadMomentMeasure_integral_quadBasis hpsd hm₀ none none
    rw [hc_zero, integral_zero_measure] at h00
    linarith
  refine ⟨c, hfin, hc_pos, quadMomentMeasure_integrable_quadBasis hpsd hm₀, hmom, ?_⟩
  rw [hmom]
  exact (dataLP_bounded_iff_exists_nonneg_mulVec hℓ).mpr ⟨lam, hlam, rfl⟩

/-- **Proposition 2 (lines 323–330)**: for quadratic features `q ∈ 𝒮^{quad}` on
`ℝ^k` (`γ < 1`, `0 ≤ ℓVec`), there exists a positive finite measure `c` with finite second moments
for which the data-driven LP Eq. (6) is bounded if and only if there exists
`λ ∈ ℝ^N_+ \ {0}` such that `mat(Φ λ) ⪰ 0` (Eq. (10)). -/
theorem quadDataLP_bounded_iff_exists_posSemidef
    {γ : ℝ} (hγ₁ : γ < 1)
    (z zPlus : Fin N → (Fin k → ℝ)) (ℓVec : Fin N → ℝ) (hℓ : ∀ i : Fin N, 0 ≤ ℓVec i) :
    (∃ c : Measure (Fin k → ℝ), IsFiniteMeasure c ∧ 0 < c Set.univ ∧
        (∀ a b : Option (Fin k), Integrable (fun w ↦ quadBasisVec w a * quadBasisVec w b) c) ∧
        IsDataLPBounded (dataMatrix quadFeatureMapFin γ z zPlus) ℓVec
          (featureMomentVec c quadFeatureMapFin)) ↔
      ∃ lam : Fin N → ℝ, (∀ i : Fin N, 0 ≤ lam i) ∧ lam ≠ 0 ∧
        (quadMatMulVec γ z zPlus lam).PosSemidef := by
  constructor
  · rintro ⟨c, hfin, hc_pos, hc_int, hbdd⟩
    exact quadDataLP_posSemidef_of_bounded c hc_pos hc_int γ z zPlus ℓVec hℓ hbdd
  · rintro ⟨lam, hlam, hne, hpsd⟩
    obtain ⟨c, hfin, hc_pos, hc_int, _, hbdd⟩ :=
      quadDataLP_bounded_of_posSemidef hγ₁ z zPlus ℓVec hℓ hlam hne hpsd
    exact ⟨c, hfin, hc_pos, hc_int, hbdd⟩

private lemma quadMomentMeasure_integrable_any
    {M : Matrix (Option (Fin k)) (Option (Fin k)) ℝ} (hM : M.PosSemidef) (hm₀ : 0 < M none none)
    (w : (Fin k → ℝ) → ℝ) :
    Integrable w (quadMomentMeasure hM hm₀) := by
  classical
  dsimp only [quadMomentMeasure]
  split_ifs
  · exact (integrable_dirac (eNorm_lt_top)).smul_measure ENNReal.ofReal_ne_top
  · exact integrable_finset_sum_dirac Finset.univ _ (fun _ _ ↦ ⟨by simp⟩) _ fun _ _ ↦
      ((integrable_dirac (eNorm_lt_top)).add_measure
        (integrable_dirac (eNorm_lt_top))).smul_measure ENNReal.ofReal_ne_top

/-- **Proposition 2, Sufficiency with finite weighted total variation (lines 138, 324–330)**:
for any weight function `w : (Fin k → ℝ) → ℝ`, the constructive Dirac mixture `c`
also belongs to `ℳ_+(ℝ^k)` (`Integrable w c`). -/
theorem quadDataLP_bounded_of_posSemidef_weighted
    (w : (Fin k → ℝ) → ℝ) {γ : ℝ} (hγ₁ : γ < 1)
    (z zPlus : Fin N → (Fin k → ℝ)) (ℓVec : Fin N → ℝ) (hℓ : ∀ i : Fin N, 0 ≤ ℓVec i)
    {lam : Fin N → ℝ} (hlam : ∀ i : Fin N, 0 ≤ lam i) (hne : lam ≠ 0)
    (hpsd : (quadMatMulVec γ z zPlus lam).PosSemidef) :
    ∃ c : Measure (Fin k → ℝ), IsFiniteMeasure c ∧ 0 < c Set.univ ∧ Integrable w c ∧
      (∀ a b : Option (Fin k), Integrable (fun x ↦ quadBasisVec x a * quadBasisVec x b) c) ∧
      featureMomentVec c quadFeatureMapFin = dataMatrix quadFeatureMapFin γ z zPlus *ᵥ lam ∧
      IsDataLPBounded (dataMatrix quadFeatureMapFin γ z zPlus) ℓVec
        (featureMomentVec c quadFeatureMapFin) := by
  have hm₀ : 0 < quadMatMulVec γ z zPlus lam none none := by
    rw [quadMatMulVec_none_none]
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
    have hsum_pos : 0 < ∑ i : Fin N, lam i := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
      exact Finset.sum_pos' (fun i _ ↦ hlam i)
        ⟨i₀, Finset.mem_univ i₀, lt_of_le_of_ne (hlam i₀) hi₀.symm⟩
    exact mul_pos h1γ hsum_pos
  refine ⟨quadMomentMeasure hpsd hm₀, quadMomentMeasure_isFiniteMeasure hpsd hm₀, ?_,
    quadMomentMeasure_integrable_any hpsd hm₀ w, quadMomentMeasure_integrable_quadBasis hpsd hm₀,
    ?_, ?_⟩
  · by_contra hzero
    rw [not_lt, nonpos_iff_eq_zero] at hzero
    have hc_zero : quadMomentMeasure hpsd hm₀ = 0 := Measure.measure_univ_eq_zero.mp hzero
    have h00 := quadMomentMeasure_integral_quadBasis hpsd hm₀ none none
    rw [hc_zero, integral_zero_measure] at h00
    linarith
  · let e := Fintype.equivFin (Option (Fin k) × Option (Fin k))
    ext j
    obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective j
    have heq := quadMomentMeasure_integral_quadBasis hpsd hm₀ a b
    dsimp only [e]
    simpa [featureMomentVec_def, quadFeatureMapFin, Equiv.symm_apply_apply, quadFeatureMap,
      matVec_apply, Matrix.vecMulVec_apply, quadMatMulVec, unvecMat_apply] using heq
  · have hmom :
        featureMomentVec (quadMomentMeasure hpsd hm₀) quadFeatureMapFin =
          dataMatrix quadFeatureMapFin γ z zPlus *ᵥ lam := by
      let e := Fintype.equivFin (Option (Fin k) × Option (Fin k))
      ext j
      obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective j
      have heq := quadMomentMeasure_integral_quadBasis hpsd hm₀ a b
      dsimp only [e]
      simpa [featureMomentVec_def, quadFeatureMapFin, Equiv.symm_apply_apply, quadFeatureMap,
        matVec_apply, Matrix.vecMulVec_apply, quadMatMulVec, unvecMat_apply] using heq
    rw [hmom]
    exact (dataLP_bounded_iff_exists_nonneg_mulVec hℓ).mpr ⟨lam, hlam, rfl⟩

/-- **Proposition 2 with finite weighted total variation (lines 138, 323–330)**:
equivalence over `ℳ_+(ℝ^k)` (`Integrable w c`, `0 < c(ℝ^k)`, finite second moments). -/
theorem quadDataLP_bounded_iff_exists_posSemidef_weighted
    (w : (Fin k → ℝ) → ℝ) {γ : ℝ} (hγ₁ : γ < 1)
    (z zPlus : Fin N → (Fin k → ℝ)) (ℓVec : Fin N → ℝ) (hℓ : ∀ i : Fin N, 0 ≤ ℓVec i) :
    (∃ c : Measure (Fin k → ℝ), IsFiniteMeasure c ∧ 0 < c Set.univ ∧ Integrable w c ∧
        (∀ a b : Option (Fin k), Integrable (fun x ↦ quadBasisVec x a * quadBasisVec x b) c) ∧
        IsDataLPBounded (dataMatrix quadFeatureMapFin γ z zPlus) ℓVec
          (featureMomentVec c quadFeatureMapFin)) ↔
      ∃ lam : Fin N → ℝ, (∀ i : Fin N, 0 ≤ lam i) ∧ lam ≠ 0 ∧
        (quadMatMulVec γ z zPlus lam).PosSemidef := by
  constructor
  · rintro ⟨c, hfin, hc_pos, _, hc_int, hbdd⟩
    exact quadDataLP_posSemidef_of_bounded c hc_pos hc_int γ z zPlus ℓVec hℓ hbdd
  · rintro ⟨lam, hlam, hne, hpsd⟩
    obtain ⟨c, hfin, hc_pos, hwc, hc_int, _, hbdd⟩ :=
      quadDataLP_bounded_of_posSemidef_weighted w hγ₁ z zPlus ℓVec hℓ hlam hne hpsd
    exact ⟨c, hfin, hc_pos, hwc, hc_int, hbdd⟩

/-- **Sharpness of the unconstrained domain `Z = ℝ^k` in Proposition 2**: for any bounded subset
`Z = {z : Fin 1 → ℝ | |z 0| ≤ R}` (`0 < R`), there exist in-domain data `z_i, z_i^+ ∈ Z` and
`λ ∈ ℝ^2_+ \ {0}` with `mat(Φ λ) ⪰ 0` (`γ = 1 / 2`) for which no positive finite measure `c`
supported on `Z` with finite second moments makes the data-driven LP Eq. (6) bounded. -/
theorem exists_posSemidef_no_measure_supportedOn_ball {R : ℝ} (hR : 0 < R) :
    let Z : Set (Fin 1 → ℝ) := {w | |w 0| ≤ R}
    let z : Fin 2 → (Fin 1 → ℝ) := ![fun _ ↦ R, fun _ ↦ -R]
    let zPlus : Fin 2 → (Fin 1 → ℝ) := ![0, 0]
    let lam : Fin 2 → ℝ := ![1, 1]
    (∀ i : Fin 2, z i ∈ Z ∧ zPlus i ∈ Z) ∧
      (∀ i : Fin 2, 0 ≤ lam i) ∧ lam ≠ 0 ∧
      (quadMatMulVec (1 / 2) z zPlus lam).PosSemidef ∧
      ¬ ∃ c : Measure (Fin 1 → ℝ), IsFiniteMeasure c ∧ 0 < c Set.univ ∧ c Zᶜ = 0 ∧
        (∀ a b : Option (Fin 1), Integrable (fun w ↦ quadBasisVec w a * quadBasisVec w b) c) ∧
        IsDataLPBounded (dataMatrix quadFeatureMapFin (1 / 2) z zPlus) (fun _ ↦ 0)
          (featureMomentVec c quadFeatureMapFin) := by
  intro Z z zPlus lam
  have hin : ∀ i : Fin 2, z i ∈ Z ∧ zPlus i ∈ Z := by
    intro i
    fin_cases i
    · constructor
      · change |R| ≤ R
        rw [abs_of_pos hR]
      · change |(0 : ℝ)| ≤ R
        simpa using hR.le
    · constructor
      · change |-R| ≤ R
        rw [abs_neg, abs_of_pos hR]
      · change |(0 : ℝ)| ≤ R
        simpa using hR.le
  have hlam : ∀ i : Fin 2, 0 ≤ lam i := fun i ↦ by
    fin_cases i <;> exact zero_le_one
  have hne : lam ≠ 0 := by
    intro h
    have := congrFun h 0
    norm_num [lam] at this
  have hpsd : (quadMatMulVec (1 / 2) z zPlus lam).PosSemidef := by
    have hsymm : (quadMatMulVec (1 / 2) z zPlus lam).IsSymm := by
      ext a b
      simp [Matrix.transpose_apply, quadMatMulVec_apply, mul_comm]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun v ↦ ?_
    simp only [star_trivial]
    have hquad : v ⬝ᵥ (quadMatMulVec (1 / 2) z zPlus lam *ᵥ v) =
        (v none) ^ 2 + 2 * (R * v (some 0)) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_option, Fin.sum_univ_one,
        quadMatMulVec_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        quadBasisVec_none, quadBasisVec_some, Pi.zero_apply, lam, z, zPlus]
      ring
    rw [hquad]
    positivity
  refine ⟨hin, hlam, hne, hpsd, ?_⟩
  rintro ⟨c, hfin, hc_pos, hc_supp, hc_int, hbdd⟩
  obtain ⟨mu, hmu, hmul⟩ :=
    (dataLP_bounded_iff_exists_nonneg_mulVec (fun (_ : Fin 2) ↦ le_rfl)).mp hbdd
  let e := Fintype.equivFin (Option (Fin 1) × Option (Fin 1))
  have hmat_entry : ∀ a b : Option (Fin 1),
      quadMatMulVec (1 / 2) z zPlus mu a b = ∫ w, quadBasisVec w a * quadBasisVec w b ∂c := by
    intro a b
    have hj := congrFun hmul (e (a, b))
    dsimp only [e] at hj
    simpa [quadMatMulVec, unvecMat_apply, Function.comp_apply, featureMomentVec_def,
      quadFeatureMapFin, Equiv.symm_apply_apply, quadFeatureMap, matVec_apply,
      Matrix.vecMulVec_apply] using hj
  have h00 := hmat_entry none none
  rw [quadMatMulVec_none_none] at h00
  simp only [Fin.sum_univ_two, quadBasisVec_none, mul_one, integral_const, smul_eq_mul,
    Measure.real] at h00
  have hfin_univ : c Set.univ ≠ ⊤ := measure_ne_top c Set.univ
  have hc_real_pos : 0 < (c Set.univ).toReal := ENNReal.toReal_pos hc_pos.ne' hfin_univ
  have hsum_mu : mu 0 + mu 1 = 2 * (c Set.univ).toReal := by linarith
  have h11 := hmat_entry (some 0) (some 0)
  simp only [quadMatMulVec_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    quadBasisVec_some, Pi.zero_apply, z, zPlus, mul_zero, sub_zero] at h11
  have hbound : ∫ w, w 0 * w 0 ∂c ≤ ∫ _ : Fin 1 → ℝ, R ^ 2 ∂c := by
    refine integral_mono_ae (hc_int (some 0) (some 0)) (integrable_const _) ?_
    filter_upwards [ae_iff.mpr hc_supp] with w hw
    have hwZ : |w 0| ≤ R := by simpa [Z] using hw
    have hsq : w 0 * w 0 = |w 0| ^ 2 := by rw [sq_abs, sq]
    rw [hsq]
    exact pow_le_pow_left₀ (abs_nonneg _) hwZ 2
  have hconst : ∫ _ : Fin 1 → ℝ, R ^ 2 ∂c = (c Set.univ).toReal * R ^ 2 := by
    simp [integral_const, Measure.real]
  rw [← h11, hconst] at hbound
  have hlhs : mu 0 * (R * R) + mu 1 * (-R * -R) = 2 * (c Set.univ).toReal * R ^ 2 := by
    calc mu 0 * (R * R) + mu 1 * (-R * -R) = (mu 0 + mu 1) * R ^ 2 := by ring
      _ = (2 * (c Set.univ).toReal) * R ^ 2 := by rw [hsum_mu]
      _ = 2 * (c Set.univ).toReal * R ^ 2 := by ring
  rw [hlhs] at hbound
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
  nlinarith [mul_pos hc_real_pos hR2]

/-- Equivalence between `Option (Fin k)` and `Fin (k + 1)` sending `none ↦ 0` and
`some j ↦ j.succ`. -/
@[expose] def optionFinEquiv (k : ℕ) : Option (Fin k) ≃ Fin (k + 1) where
  toFun
    | none => 0
    | some j => j.succ
  invFun := Fin.cases none some
  left_inv x := by cases x <;> rfl
  right_inv i := by refine Fin.cases rfl (fun _ ↦ rfl) i

/-- Degree-1 monomial vector `p(z) = [1; z] : Fin (k + 1) → ℝ` (`0 ↦ 1`, `j.succ ↦ z j`) for
the reduced `(k + 1)(k + 2)/2` symmetric parameterization of `𝒮^{quad}`. -/
@[expose] def quadBasisVecFin (z : Fin k → ℝ) : Fin (k + 1) → ℝ :=
  Fin.cons 1 z

@[simp, grind =]
lemma quadBasisVecFin_comp_optionFinEquiv (z : Fin k → ℝ) (a : Option (Fin k)) :
    quadBasisVecFin z (optionFinEquiv k a) = quadBasisVec z a := by
  cases a <;> rfl

/-- Reduced symmetric quadratic feature map `φ(z) = svec([1; z] [1; z]ᵀ)` indexed by
`Matrix.UpperTriIdx (k + 1)` of dimension `(k + 1)(k + 2)/2`. -/
@[expose] noncomputable def quadSymmFeatureMap (z : Fin k → ℝ) :
    Matrix.UpperTriIdx (k + 1) → ℝ :=
  (Matrix.vecMulVec (quadBasisVecFin z) (quadBasisVecFin z)).svec

/-- Reduced `(k + 1)(k + 2)/2`-dimensional symmetric quadratic feature map. -/
@[expose] noncomputable def quadSymmFeatureMapFin (z : Fin k → ℝ) :
    Fin (Fintype.card (Matrix.UpperTriIdx (k + 1))) → ℝ :=
  quadSymmFeatureMap z ∘ (Fintype.equivFin (Matrix.UpperTriIdx (k + 1))).symm

/-- Matricized combination `mat(Φ λ) = svecInv(Φ λ)` for the reduced symmetric quadratic
feature map `quadSymmFeatureMapFin`. -/
@[expose] noncomputable def quadSymmMatMulVec (γ : ℝ) (z zPlus : Fin N → (Fin k → ℝ))
    (lam : Fin N → ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.svecInv
    ((dataMatrix quadSymmFeatureMapFin γ z zPlus *ᵥ lam) ∘
      Fintype.equivFin (Matrix.UpperTriIdx (k + 1)))

lemma quadSymmMatMulVec_apply (γ : ℝ) (z zPlus : Fin N → (Fin k → ℝ)) (lam : Fin N → ℝ)
    (a b : Fin (k + 1)) :
    quadSymmMatMulVec γ z zPlus lam a b =
      ∑ i : Fin N, lam i *
        (quadBasisVecFin (z i) a * quadBasisVecFin (z i) b -
          γ * (quadBasisVecFin (zPlus i) a * quadBasisVecFin (zPlus i) b)) := by
  have hvec :
      ((dataMatrix quadSymmFeatureMapFin γ z zPlus *ᵥ lam) ∘
          Fintype.equivFin (Matrix.UpperTriIdx (k + 1))) =
        (∑ i : Fin N, lam i •
          (Matrix.vecMulVec (quadBasisVecFin (z i)) (quadBasisVecFin (z i)) -
            γ • Matrix.vecMulVec (quadBasisVecFin (zPlus i))
              (quadBasisVecFin (zPlus i)))).svec := by
    ext u
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, dataMatrix_apply,
      quadSymmFeatureMapFin, Equiv.symm_apply_apply, Matrix.svec_sum, Matrix.svec_smul,
      Matrix.svec_sub, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (quadSymmFeatureMap (z i) u - γ * quadSymmFeatureMap (zPlus i) u) * lam i =
      lam i * (quadSymmFeatureMap (z i) u - γ * quadSymmFeatureMap (zPlus i) u)
    ring
  have hmat : quadSymmMatMulVec γ z zPlus lam =
      ∑ i : Fin N, lam i •
        (Matrix.vecMulVec (quadBasisVecFin (z i)) (quadBasisVecFin (z i)) -
          γ • Matrix.vecMulVec (quadBasisVecFin (zPlus i)) (quadBasisVecFin (zPlus i))) := by
    rw [quadSymmMatMulVec, hvec, Matrix.svecInv_svec]
    ext p q
    simp only [Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hmat]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]

private lemma quadSymmMatMulVec_posSemidef_iff (γ : ℝ) (z zPlus : Fin N → (Fin k → ℝ))
    (lam : Fin N → ℝ) :
    (quadSymmMatMulVec γ z zPlus lam).PosSemidef ↔ (quadMatMulVec γ z zPlus lam).PosSemidef := by
  have hentry : ∀ a b : Option (Fin k),
      quadSymmMatMulVec γ z zPlus lam (optionFinEquiv k a) (optionFinEquiv k b) =
        quadMatMulVec γ z zPlus lam a b := by
    intro a b
    simp [quadSymmMatMulVec_apply, quadMatMulVec_apply]
  have hsymm1 : (quadSymmMatMulVec γ z zPlus lam).IsSymm := by
    ext a b
    simp only [Matrix.transpose_apply, quadSymmMatMulVec_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hsymm2 : (quadMatMulVec γ z zPlus lam).IsSymm := by
    ext a b
    simp only [Matrix.transpose_apply, quadMatMulVec_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  constructor
  · intro hpsd
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hsymm2) fun v ↦ ?_
    let w : Fin (k + 1) → ℝ := v ∘ (optionFinEquiv k).symm
    have hdot := hpsd.dotProduct_mulVec_nonneg w
    simp only [star_trivial] at hdot ⊢
    have heq : v ⬝ᵥ (quadMatMulVec γ z zPlus lam *ᵥ v) =
        w ⬝ᵥ (quadSymmMatMulVec γ z zPlus lam *ᵥ w) := by
      simp only [dotProduct, Matrix.mulVec]
      rw [← (optionFinEquiv k).sum_comp]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← (optionFinEquiv k).sum_comp]
      simp only [w, Function.comp_apply, Equiv.symm_apply_apply]
      refine congrArg (v a * ·) (Finset.sum_congr rfl fun b _ ↦ ?_)
      rw [hentry]
    linarith
  · intro hpsd
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hsymm1) fun w ↦ ?_
    let v : Option (Fin k) → ℝ := w ∘ optionFinEquiv k
    have hdot := hpsd.dotProduct_mulVec_nonneg v
    simp only [star_trivial] at hdot ⊢
    have heq : w ⬝ᵥ (quadSymmMatMulVec γ z zPlus lam *ᵥ w) =
        v ⬝ᵥ (quadMatMulVec γ z zPlus lam *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec]
      rw [← (optionFinEquiv k).sum_comp]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← (optionFinEquiv k).sum_comp]
      simp only [v, Function.comp_apply]
      refine congrArg (w (optionFinEquiv k a) * ·) (Finset.sum_congr rfl fun b _ ↦ ?_)
      rw [hentry]
    linarith

private lemma quadSymm_bounded_iff_quad_bounded
    (c : Measure (Fin k → ℝ))
    (γ : ℝ) (z zPlus : Fin N → (Fin k → ℝ)) (ℓVec : Fin N → ℝ) (hℓ : ∀ i : Fin N, 0 ≤ ℓVec i) :
    IsDataLPBounded (dataMatrix quadSymmFeatureMapFin γ z zPlus) ℓVec
        (featureMomentVec c quadSymmFeatureMapFin) ↔
      IsDataLPBounded (dataMatrix quadFeatureMapFin γ z zPlus) ℓVec
        (featureMomentVec c quadFeatureMapFin) := by
  rw [dataLP_bounded_iff_exists_nonneg_mulVec hℓ, dataLP_bounded_iff_exists_nonneg_mulVec hℓ]
  refine exists_congr fun lam ↦ and_congr_right fun _ ↦ ?_
  let e₁ := Fintype.equivFin (Matrix.UpperTriIdx (k + 1))
  let e₂ := Fintype.equivFin (Option (Fin k) × Option (Fin k))
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.of fun a b ↦ ∫ w, quadBasisVecFin w a * quadBasisVecFin w b ∂c
  let R : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := quadSymmMatMulVec γ z zPlus lam
  have hM_symm : M.IsSymm := by
    ext a b
    simp only [M, Matrix.transpose_apply, Matrix.of_apply]
    exact integral_congr_ae (Eventually.of_forall fun w ↦ mul_comm _ _)
  have hR_symm : R.IsSymm := by
    ext a b
    simp only [R, Matrix.transpose_apply, quadSymmMatMulVec_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hM_svec : (featureMomentVec c quadSymmFeatureMapFin) ∘ e₁ = M.svec := by
    ext u
    dsimp only [e₁, M]
    simp only [Function.comp_apply, featureMomentVec_def, quadSymmFeatureMapFin,
      Equiv.symm_apply_apply, quadSymmFeatureMap, Matrix.svec_apply, Matrix.vecMulVec_apply,
      Matrix.of_apply]
    split_ifs
    · rfl
    · rw [integral_const_mul]
  have hR_svec :
      ((dataMatrix quadSymmFeatureMapFin γ z zPlus *ᵥ lam) ∘ e₁) = R.svec := by
    dsimp only [e₁, R, quadSymmMatMulVec]
    rw [Matrix.svec_svecInv]
  have hsymm_eq :
      dataMatrix quadSymmFeatureMapFin γ z zPlus *ᵥ lam =
          featureMomentVec c quadSymmFeatureMapFin ↔ M = R := by
    constructor
    · intro h
      apply Matrix.svec_injective_of_isSymm hM_symm hR_symm
      rw [← hM_svec, ← hR_svec, h]
    · intro h
      have hsvec : M.svec = R.svec := by rw [h]
      rw [← hM_svec, ← hR_svec] at hsvec
      ext j
      obtain ⟨u, rfl⟩ := e₁.surjective j
      exact congrFun hsvec.symm u
  have hfull_eq :
      dataMatrix quadFeatureMapFin γ z zPlus *ᵥ lam =
          featureMomentVec c quadFeatureMapFin ↔ M = R := by
    constructor
    · intro h
      ext a b
      obtain ⟨oa, rfl⟩ := (optionFinEquiv k).surjective a
      obtain ⟨ob, rfl⟩ := (optionFinEquiv k).surjective b
      have hj := congrFun h (e₂ (oa, ob))
      dsimp only [e₂, M, R] at hj ⊢
      rw [Matrix.of_apply, quadSymmMatMulVec_apply]
      simp only [quadBasisVecFin_comp_optionFinEquiv, ← quadMatMulVec_apply]
      rw [quadMatMulVec, unvecMat_apply, Function.comp_apply]
      simpa [featureMomentVec_def, quadFeatureMapFin, Equiv.symm_apply_apply, quadFeatureMap,
        matVec_apply, Matrix.vecMulVec_apply] using hj.symm
    · intro h
      ext j
      obtain ⟨⟨oa, ob⟩, rfl⟩ := e₂.surjective j
      have hab := congrFun (congrFun h (optionFinEquiv k oa)) (optionFinEquiv k ob)
      dsimp only [e₂, M, R] at hab ⊢
      rw [Matrix.of_apply, quadSymmMatMulVec_apply] at hab
      simp only [quadBasisVecFin_comp_optionFinEquiv, ← quadMatMulVec_apply] at hab
      rw [quadMatMulVec, unvecMat_apply, Function.comp_apply] at hab
      simpa [featureMomentVec_def, quadFeatureMapFin, Equiv.symm_apply_apply, quadFeatureMap,
        matVec_apply, Matrix.vecMulVec_apply] using hab.symm
  exact hsymm_eq.trans hfull_eq.symm

/-- **Proposition 2, Necessity (reduced `(k + 1)(k + 2)/2` symmetric parameterization)**:
if the data-driven LP with `quadSymmFeatureMapFin` is bounded for a positive finite measure `c`
with finite second moments, then there exists `λ ∈ ℝ^N_+ \ {0}` with `mat(Φ λ) ⪰ 0`. -/
theorem quadSymmDataLP_posSemidef_of_bounded
    (c : Measure (Fin k → ℝ)) [IsFiniteMeasure c] (hc_pos : 0 < c Set.univ)
    (hc_int : ∀ a b : Option (Fin k), Integrable (fun w ↦ quadBasisVec w a * quadBasisVec w b) c)
    (γ : ℝ) (z zPlus : Fin N → (Fin k → ℝ)) (ℓVec : Fin N → ℝ) (hℓ : ∀ i : Fin N, 0 ≤ ℓVec i)
    (hbdd : IsDataLPBounded (dataMatrix quadSymmFeatureMapFin γ z zPlus) ℓVec
      (featureMomentVec c quadSymmFeatureMapFin)) :
    ∃ lam : Fin N → ℝ, (∀ i : Fin N, 0 ≤ lam i) ∧ lam ≠ 0 ∧
      (quadSymmMatMulVec γ z zPlus lam).PosSemidef := by
  rw [quadSymm_bounded_iff_quad_bounded c γ z zPlus ℓVec hℓ] at hbdd
  obtain ⟨lam, hlam, hne, hpsd⟩ :=
    quadDataLP_posSemidef_of_bounded c hc_pos hc_int γ z zPlus ℓVec hℓ hbdd
  exact ⟨lam, hlam, hne, (quadSymmMatMulVec_posSemidef_iff γ z zPlus lam).mpr hpsd⟩

private lemma quadSymm_featureMomentVec_eq_mulVec
    (c : Measure (Fin k → ℝ)) (γ : ℝ) (z zPlus : Fin N → (Fin k → ℝ)) (lam : Fin N → ℝ)
    (hmom_full :
      featureMomentVec c quadFeatureMapFin = dataMatrix quadFeatureMapFin γ z zPlus *ᵥ lam) :
    featureMomentVec c quadSymmFeatureMapFin =
      dataMatrix quadSymmFeatureMapFin γ z zPlus *ᵥ lam := by
  let e₁ := Fintype.equivFin (Matrix.UpperTriIdx (k + 1))
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.of fun a b ↦ ∫ w, quadBasisVecFin w a * quadBasisVecFin w b ∂c
  let R : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := quadSymmMatMulVec γ z zPlus lam
  have hM_svec : (featureMomentVec c quadSymmFeatureMapFin) ∘ e₁ = M.svec := by
    ext u
    dsimp only [e₁, M]
    simp only [Function.comp_apply, featureMomentVec_def, quadSymmFeatureMapFin,
      Equiv.symm_apply_apply, quadSymmFeatureMap, Matrix.svec_apply, Matrix.vecMulVec_apply,
      Matrix.of_apply]
    split_ifs
    · rfl
    · rw [integral_const_mul]
  have hR_svec :
      ((dataMatrix quadSymmFeatureMapFin γ z zPlus *ᵥ lam) ∘ e₁) = R.svec := by
    dsimp only [e₁, R, quadSymmMatMulVec]
    rw [Matrix.svec_svecInv]
  have hMR : M = R := by
    ext a b
    obtain ⟨oa, rfl⟩ := (optionFinEquiv k).surjective a
    obtain ⟨ob, rfl⟩ := (optionFinEquiv k).surjective b
    have heq : ∫ w, quadBasisVec w oa * quadBasisVec w ob ∂c =
        quadMatMulVec γ z zPlus lam oa ob := by
      have hfull := congrFun hmom_full
        (Fintype.equivFin (Option (Fin k) × Option (Fin k)) (oa, ob))
      rw [quadMatMulVec, unvecMat_apply, Function.comp_apply]
      simpa [featureMomentVec_def, quadFeatureMapFin, Equiv.symm_apply_apply, quadFeatureMap,
        matVec_apply, Matrix.vecMulVec_apply] using hfull
    dsimp only [M, R]
    rw [Matrix.of_apply, quadSymmMatMulVec_apply]
    simp only [quadBasisVecFin_comp_optionFinEquiv, ← quadMatMulVec_apply]
    exact heq
  have hsvec : M.svec = R.svec := by rw [hMR]
  rw [← hM_svec, ← hR_svec] at hsvec
  ext j
  obtain ⟨u, rfl⟩ := e₁.surjective j
  exact congrFun hsvec u

/-- **Proposition 2, Sufficiency (reduced `(k + 1)(k + 2)/2` symmetric parameterization)** on
`Z = ℝ^k` (`γ < 1`, `0 ≤ ℓVec`). -/
theorem quadSymmDataLP_bounded_of_posSemidef
    {γ : ℝ} (hγ₁ : γ < 1)
    (z zPlus : Fin N → (Fin k → ℝ)) (ℓVec : Fin N → ℝ) (hℓ : ∀ i : Fin N, 0 ≤ ℓVec i)
    {lam : Fin N → ℝ} (hlam : ∀ i : Fin N, 0 ≤ lam i) (hne : lam ≠ 0)
    (hpsd : (quadSymmMatMulVec γ z zPlus lam).PosSemidef) :
    ∃ c : Measure (Fin k → ℝ), IsFiniteMeasure c ∧ 0 < c Set.univ ∧
      (∀ a b : Option (Fin k), Integrable (fun w ↦ quadBasisVec w a * quadBasisVec w b) c) ∧
      featureMomentVec c quadSymmFeatureMapFin = dataMatrix quadSymmFeatureMapFin γ z zPlus *ᵥ lam ∧
      IsDataLPBounded (dataMatrix quadSymmFeatureMapFin γ z zPlus) ℓVec
        (featureMomentVec c quadSymmFeatureMapFin) := by
  obtain ⟨c, hfin, hc_pos, hc_int, hmom_full, hbdd⟩ :=
    quadDataLP_bounded_of_posSemidef hγ₁ z zPlus ℓVec hℓ hlam hne
      ((quadSymmMatMulVec_posSemidef_iff γ z zPlus lam).mp hpsd)
  have hbdd_symm :
      IsDataLPBounded (dataMatrix quadSymmFeatureMapFin γ z zPlus) ℓVec
        (featureMomentVec c quadSymmFeatureMapFin) :=
    (quadSymm_bounded_iff_quad_bounded c γ z zPlus ℓVec hℓ).mpr hbdd
  exact ⟨c, hfin, hc_pos, hc_int,
    quadSymm_featureMomentVec_eq_mulVec c γ z zPlus lam hmom_full, hbdd_symm⟩

/-- **Proposition 2 (reduced `(k + 1)(k + 2)/2` symmetric parameterization, lines 323–330)**
on `ℝ^k` (`γ < 1`, `0 ≤ ℓVec`). -/
theorem quadSymmDataLP_bounded_iff_exists_posSemidef
    {γ : ℝ} (hγ₁ : γ < 1)
    (z zPlus : Fin N → (Fin k → ℝ)) (ℓVec : Fin N → ℝ) (hℓ : ∀ i : Fin N, 0 ≤ ℓVec i) :
    (∃ c : Measure (Fin k → ℝ), IsFiniteMeasure c ∧ 0 < c Set.univ ∧
        (∀ a b : Option (Fin k), Integrable (fun w ↦ quadBasisVec w a * quadBasisVec w b) c) ∧
        IsDataLPBounded (dataMatrix quadSymmFeatureMapFin γ z zPlus) ℓVec
          (featureMomentVec c quadSymmFeatureMapFin)) ↔
      ∃ lam : Fin N → ℝ, (∀ i : Fin N, 0 ≤ lam i) ∧ lam ≠ 0 ∧
        (quadSymmMatMulVec γ z zPlus lam).PosSemidef := by
  constructor
  · rintro ⟨c, hfin, hc_pos, hc_int, hbdd⟩
    exact quadSymmDataLP_posSemidef_of_bounded c hc_pos hc_int γ z zPlus ℓVec hℓ hbdd
  · rintro ⟨lam, hlam, hne, hpsd⟩
    obtain ⟨c, hfin, hc_pos, hc_int, _, hbdd⟩ :=
      quadSymmDataLP_bounded_of_posSemidef hγ₁ z zPlus ℓVec hℓ hlam hne hpsd
    exact ⟨c, hfin, hc_pos, hc_int, hbdd⟩

/-- **Proposition 2, Sufficiency with finite weighted total variation (reduced
`(k + 1)(k + 2)/2` symmetric parameterization, lines 138, 324–330)**: for any weight function
`w : (Fin k → ℝ) → ℝ`, the constructive Dirac mixture `c` also belongs to `ℳ_+(ℝ^k)`
(`Integrable w c`). -/
theorem quadSymmDataLP_bounded_of_posSemidef_weighted
    (w : (Fin k → ℝ) → ℝ) {γ : ℝ} (hγ₁ : γ < 1)
    (z zPlus : Fin N → (Fin k → ℝ)) (ℓVec : Fin N → ℝ) (hℓ : ∀ i : Fin N, 0 ≤ ℓVec i)
    {lam : Fin N → ℝ} (hlam : ∀ i : Fin N, 0 ≤ lam i) (hne : lam ≠ 0)
    (hpsd : (quadSymmMatMulVec γ z zPlus lam).PosSemidef) :
    ∃ c : Measure (Fin k → ℝ), IsFiniteMeasure c ∧ 0 < c Set.univ ∧ Integrable w c ∧
      (∀ a b : Option (Fin k), Integrable (fun x ↦ quadBasisVec x a * quadBasisVec x b) c) ∧
      featureMomentVec c quadSymmFeatureMapFin = dataMatrix quadSymmFeatureMapFin γ z zPlus *ᵥ lam ∧
      IsDataLPBounded (dataMatrix quadSymmFeatureMapFin γ z zPlus) ℓVec
        (featureMomentVec c quadSymmFeatureMapFin) := by
  obtain ⟨c, hfin, hc_pos, hwc, hc_int, hmom_full, hbdd⟩ :=
    quadDataLP_bounded_of_posSemidef_weighted w hγ₁ z zPlus ℓVec hℓ hlam hne
      ((quadSymmMatMulVec_posSemidef_iff γ z zPlus lam).mp hpsd)
  have hbdd_symm :
      IsDataLPBounded (dataMatrix quadSymmFeatureMapFin γ z zPlus) ℓVec
        (featureMomentVec c quadSymmFeatureMapFin) :=
    (quadSymm_bounded_iff_quad_bounded c γ z zPlus ℓVec hℓ).mpr hbdd
  exact ⟨c, hfin, hc_pos, hwc, hc_int,
    quadSymm_featureMomentVec_eq_mulVec c γ z zPlus lam hmom_full, hbdd_symm⟩

/-- **Proposition 2 with finite weighted total variation (reduced `(k + 1)(k + 2)/2` symmetric
parameterization, lines 138, 323–330)**: equivalence over `ℳ_+(ℝ^k)` (`Integrable w c`,
`0 < c(ℝ^k)`, finite second moments). -/
theorem quadSymmDataLP_bounded_iff_exists_posSemidef_weighted
    (w : (Fin k → ℝ) → ℝ) {γ : ℝ} (hγ₁ : γ < 1)
    (z zPlus : Fin N → (Fin k → ℝ)) (ℓVec : Fin N → ℝ) (hℓ : ∀ i : Fin N, 0 ≤ ℓVec i) :
    (∃ c : Measure (Fin k → ℝ), IsFiniteMeasure c ∧ 0 < c Set.univ ∧ Integrable w c ∧
        (∀ a b : Option (Fin k), Integrable (fun x ↦ quadBasisVec x a * quadBasisVec x b) c) ∧
        IsDataLPBounded (dataMatrix quadSymmFeatureMapFin γ z zPlus) ℓVec
          (featureMomentVec c quadSymmFeatureMapFin)) ↔
      ∃ lam : Fin N → ℝ, (∀ i : Fin N, 0 ≤ lam i) ∧ lam ≠ 0 ∧
        (quadSymmMatMulVec γ z zPlus lam).PosSemidef := by
  constructor
  · rintro ⟨c, hfin, hc_pos, _, hc_int, hbdd⟩
    exact quadSymmDataLP_posSemidef_of_bounded c hc_pos hc_int γ z zPlus ℓVec hℓ hbdd
  · rintro ⟨lam, hlam, hne, hpsd⟩
    obtain ⟨c, hfin, hc_pos, hwc, hc_int, _, hbdd⟩ :=
      quadSymmDataLP_bounded_of_posSemidef_weighted w hγ₁ z zPlus ℓVec hℓ hlam hne hpsd
    exact ⟨c, hfin, hc_pos, hwc, hc_int, hbdd⟩

end Proposition2

section Proposition3

variable {k N M : ℕ}

/-- Auxiliary data matrix `Φ_A` whose `j`-th column is `φ(y_j)` for auxiliary state-action samples
`y_1, ..., y_M ∈ Z` (Section IV.B, line 332). -/
@[expose] def auxDataMatrix {r : ℕ} (φ : (Fin k → ℝ) → (Fin r → ℝ))
    (y : Fin M → (Fin k → ℝ)) : Matrix (Fin r) (Fin M) ℝ :=
  Matrix.of fun p j ↦ φ (y j) p

@[simp, grind =]
lemma auxDataMatrix_apply {r : ℕ} (φ : (Fin k → ℝ) → (Fin r → ℝ))
    (y : Fin M → (Fin k → ℝ)) (p : Fin r) (j : Fin M) :
    auxDataMatrix φ y p j = φ (y j) p := rfl

/-- Explicit matrix formula `mat(Φ_A μ) = ∑_{j=1}^M μ_j p(y_j) p(y_j)ᵀ`
(Proposition 3, Eq. (11), line 341). -/
theorem unvecMat_auxDataMatrix_mulVec (d : ℕ) (y : Fin M → (Fin k → ℝ)) (mu : Fin M → ℝ) :
    unvecMat
        ((auxDataMatrix (polyFeatureMapFin d) y *ᵥ mu) ∘
          Fintype.equivFin (MonomialIdx k d × MonomialIdx k d)) =
      ∑ j : Fin M, mu j • Matrix.vecMulVec (monomialVec d (y j)) (monomialVec d (y j)) := by
  ext a b
  simp only [unvecMat_apply, Function.comp_apply, Matrix.mulVec, dotProduct,
    auxDataMatrix_apply, polyFeatureMapFin_apply, Equiv.symm_apply_apply, polyFeatureMap_apply,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Positive semidefiniteness `mat(Φ_A μ) ⪰ 0` for any `μ ≥ 0` (Section IV.B, line 349). -/
theorem posSemidef_unvecMat_auxDataMatrix (d : ℕ) (y : Fin M → (Fin k → ℝ))
    {mu : Fin M → ℝ} (hmu : ∀ j : Fin M, 0 ≤ mu j) :
    (unvecMat
      ((auxDataMatrix (polyFeatureMapFin d) y *ᵥ mu) ∘
        Fintype.equivFin (MonomialIdx k d × MonomialIdx k d))).PosSemidef := by
  rw [unvecMat_auxDataMatrix_mulVec]
  have hsymm : (∑ j : Fin M, mu j •
      Matrix.vecMulVec (monomialVec d (y j)) (monomialVec d (y j))).IsSymm := by
    ext a b
    simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, mul_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun v ↦ ?_
  have hquad_sum :
      (∑ idx : Fin M, mu idx * (v ⬝ᵥ monomialVec d (y idx)) ^ 2) =
        star v ⬝ᵥ ((∑ idx : Fin M, mu idx •
          Matrix.vecMulVec (monomialVec d (y idx)) (monomialVec d (y idx))) *ᵥ v) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun idx _ ↦ ?_
    ring
  rw [← hquad_sum]
  exact Finset.sum_nonneg fun idx _ ↦ mul_nonneg (hmu idx) (sq_nonneg _)

/-- **Proposition 3** of Martinelli et al. (`arXiv:2608.24709v1`,
lines 336–348): for polynomial features `q ∈ 𝒮^{poly}` and auxiliary points `y_1, ..., y_M ∈ Z`,
if there exist `λ ∈ ℝ^N_+ \ {0}` and `μ ∈ ℝ^M_+ \ {0}` such that `mat(Φ λ) = mat(Φ_A μ)`
(Eq. (11)), then selecting the discrete Dirac measure `c = ∑_{j=1}^M μ_j δ_{y_j}` yields
`c(Z) > 0`, `∫ φ(z) c(dz) = Φ λ = Φ_A μ`, and a finite optimal value for the data-driven LP
Eq. (6). -/
theorem polyDataLP_bounded_of_momentMatching
    {Z : Set (Fin k → ℝ)} (d : ℕ) (γ : ℝ)
    (z zPlus : Fin N → (Fin k → ℝ)) (ℓVec : Fin N → ℝ) (hℓ : ∀ i : Fin N, 0 ≤ ℓVec i)
    (y : Fin M → (Fin k → ℝ)) (hy : ∀ j : Fin M, y j ∈ Z)
    {lam : Fin N → ℝ} (hlam : ∀ i : Fin N, 0 ≤ lam i)
    {mu : Fin M → ℝ} (hmu : ∀ j : Fin M, 0 ≤ mu j) (hmu_ne : mu ≠ 0)
    (hmatch : unvecMat
        ((dataMatrix (polyFeatureMapFin d) γ z zPlus *ᵥ lam) ∘
          Fintype.equivFin (MonomialIdx k d × MonomialIdx k d)) =
      unvecMat
        ((auxDataMatrix (polyFeatureMapFin d) y *ᵥ mu) ∘
          Fintype.equivFin (MonomialIdx k d × MonomialIdx k d))) :
    let c : Measure (Fin k → ℝ) := ∑ j : Fin M, ENNReal.ofReal (mu j) • Measure.dirac (y j)
    IsFiniteMeasure c ∧ 0 < c Z ∧
      featureMomentVec c (polyFeatureMapFin d) = dataMatrix (polyFeatureMapFin d) γ z zPlus *ᵥ lam ∧
      featureMomentVec c (polyFeatureMapFin d) = auxDataMatrix (polyFeatureMapFin d) y *ᵥ mu ∧
      IsDataLPBounded (dataMatrix (polyFeatureMapFin d) γ z zPlus) ℓVec
        (featureMomentVec c (polyFeatureMapFin d)) := by
  intro c
  have hfin : IsFiniteMeasure c := by
    change IsFiniteMeasure (∑ j : Fin M, ENNReal.ofReal (mu j) • Measure.dirac (y j))
    exact ⟨by simp⟩
  have hcZ : 0 < c Z := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hmu_ne
    have hpos_j₀ : 0 < mu j₀ := lt_of_le_of_ne (hmu j₀) hj₀.symm
    have hle : (ENNReal.ofReal (mu j₀) • Measure.dirac (y j₀)) Z ≤ c Z := by
      dsimp only [c]
      rw [← Measure.sum_fintype, Measure.sum_apply_of_countable, tsum_fintype]
      exact Finset.single_le_sum
        (f := fun j : Fin M ↦ (ENNReal.ofReal (mu j) • Measure.dirac (y j)) Z)
        (fun _ _ ↦ zero_le) (Finset.mem_univ j₀)
    have hdir : (ENNReal.ofReal (mu j₀) • Measure.dirac (y j₀)) Z = ENNReal.ofReal (mu j₀) := by
      simp [Measure.dirac_apply_of_mem (hy j₀)]
    rw [hdir] at hle
    exact (ENNReal.ofReal_pos.mpr hpos_j₀).trans_le hle
  have hmom_aux : featureMomentVec c (polyFeatureMapFin d) =
      auxDataMatrix (polyFeatureMapFin d) y *ᵥ mu := by
    ext p
    dsimp only [c]
    rw [featureMomentVec_def,
      integral_finset_sum_dirac Finset.univ _ (fun _ _ ↦ ⟨by simp⟩) _
        fun _ _ ↦ (integrable_dirac (eNorm_lt_top)).smul_measure ENNReal.ofReal_ne_top]
    simp only [integral_smul_measure, integral_dirac, Matrix.mulVec, dotProduct,
      auxDataMatrix_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.toReal_ofReal (hmu j), smul_eq_mul, mul_comm]
  have hvec_eq : auxDataMatrix (polyFeatureMapFin d) y *ᵥ mu =
      dataMatrix (polyFeatureMapFin d) γ z zPlus *ᵥ lam := by
    let e := Fintype.equivFin (MonomialIdx k d × MonomialIdx k d)
    ext p
    obtain ⟨ab, rfl⟩ := e.surjective p
    have hab := congrFun (congrFun hmatch ab.1) ab.2
    dsimp only [e]
    simpa [unvecMat_apply, Function.comp_apply, Equiv.symm_apply_apply] using hab.symm
  have hmom_data : featureMomentVec c (polyFeatureMapFin d) =
      dataMatrix (polyFeatureMapFin d) γ z zPlus *ᵥ lam :=
    hmom_aux.trans hvec_eq
  refine ⟨hfin, hcZ, hmom_data, hmom_aux, ?_⟩
  rw [hmom_data]
  exact (dataLP_bounded_iff_exists_nonneg_mulVec hℓ).mpr ⟨lam, hlam, rfl⟩

/-- **Scale normalization** (Section V.C, line 590): any nontrivial nonnegative solution
`(λ, μ)` to the moment-matching system Eq. (11) normalizes to `λ̃ = (‖λ‖_1)⁻¹ λ` with
`‖λ̃‖_1 = ∑_i λ̃_i = 1` and `μ̃ = (‖λ‖_1)⁻¹ μ`, preserving `mat(Φ λ̃) = mat(Φ_A μ̃)`. -/
theorem l1_normalize_momentMatching {r : ℕ}
    (Φ : Matrix (Fin r) (Fin N) ℝ) (Φ_A : Matrix (Fin r) (Fin M) ℝ)
    {lam : Fin N → ℝ} (hlam : ∀ i : Fin N, 0 ≤ lam i) (hne : lam ≠ 0)
    {mu : Fin M → ℝ} (hmu : ∀ j : Fin M, 0 ≤ mu j)
    (hmatch : Φ *ᵥ lam = Φ_A *ᵥ mu) :
    let s : ℝ := ∑ i : Fin N, lam i
    let lamNorm : Fin N → ℝ := s⁻¹ • lam
    let muNorm : Fin M → ℝ := s⁻¹ • mu
    (∀ i : Fin N, 0 ≤ lamNorm i) ∧
      (∑ i : Fin N, lamNorm i) = 1 ∧
      (∀ j : Fin M, 0 ≤ muNorm j) ∧
      Φ *ᵥ lamNorm = Φ_A *ᵥ muNorm := by
  intro s lamNorm muNorm
  have hs_pos : 0 < s := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
    have hpos_i₀ : 0 < lam i₀ := lt_of_le_of_ne (hlam i₀) hi₀.symm
    exact Finset.sum_pos' (fun i _ ↦ hlam i) ⟨i₀, Finset.mem_univ i₀, hpos_i₀⟩
  refine ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hs_pos.le) (hlam i), ?_,
    fun j ↦ mul_nonneg (inv_nonneg.mpr hs_pos.le) (hmu j), ?_⟩
  · dsimp only [lamNorm]
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hs_pos.ne'
  · dsimp only [lamNorm, muNorm]
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hmatch]

/-- Explicit matrix formula `svecInv(Φ_A μ) = ∑_{j=1}^M μ_j p(y_j) p(y_j)ᵀ` for the reduced
`r = ρ(ρ+1)/2` symmetric parameterization (Proposition 3, Eq. (11), line 341). -/
theorem svecInv_auxSymmDataMatrix_mulVec (d : ℕ) (y : Fin M → (Fin k → ℝ)) (mu : Fin M → ℝ) :
    Matrix.svecInv
        ((auxDataMatrix (polySymmFeatureMapFin d) y *ᵥ mu) ∘
          Fintype.equivFin (Matrix.UpperTriIdx (Fintype.card (MonomialIdx k d)))) =
      ∑ j : Fin M,
        mu j • Matrix.vecMulVec (monomialVecFin d (y j)) (monomialVecFin d (y j)) := by
  have hvec :
      ((auxDataMatrix (polySymmFeatureMapFin d) y *ᵥ mu) ∘
          Fintype.equivFin (Matrix.UpperTriIdx (Fintype.card (MonomialIdx k d)))) =
        (∑ j : Fin M,
          mu j • Matrix.vecMulVec (monomialVecFin d (y j)) (monomialVecFin d (y j))).svec := by
    ext u
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, auxDataMatrix_apply,
      polySymmFeatureMapFin_apply, Equiv.symm_apply_apply, Matrix.svec_sum, Matrix.svec_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change polySymmFeatureMap d (y j) u * mu j = mu j * polySymmFeatureMap d (y j) u
    ring
  rw [hvec, Matrix.svecInv_svec]
  ext a b
  simp only [Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Positive semidefiniteness `svecInv(Φ_A μ) ⪰ 0` for any `μ ≥ 0` in the reduced `r = ρ(ρ+1)/2`
symmetric parameterization (Section IV.B, line 349). -/
theorem posSemidef_svecInv_auxSymmDataMatrix (d : ℕ) (y : Fin M → (Fin k → ℝ))
    {mu : Fin M → ℝ} (hmu : ∀ j : Fin M, 0 ≤ mu j) :
    (Matrix.svecInv
      ((auxDataMatrix (polySymmFeatureMapFin d) y *ᵥ mu) ∘
        Fintype.equivFin (Matrix.UpperTriIdx (Fintype.card (MonomialIdx k d))))).PosSemidef := by
  rw [svecInv_auxSymmDataMatrix_mulVec]
  have hsymm : (∑ j : Fin M, mu j •
      Matrix.vecMulVec (monomialVecFin d (y j)) (monomialVecFin d (y j))).IsSymm := by
    ext a b
    simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, mul_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun v ↦ ?_
  have hquad_sum :
      (∑ idx : Fin M, mu idx * (v ⬝ᵥ monomialVecFin d (y idx)) ^ 2) =
        star v ⬝ᵥ ((∑ idx : Fin M, mu idx •
          Matrix.vecMulVec (monomialVecFin d (y idx)) (monomialVecFin d (y idx))) *ᵥ v) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun idx _ ↦ ?_
    ring
  rw [← hquad_sum]
  exact Finset.sum_nonneg fun idx _ ↦ mul_nonneg (hmu idx) (sq_nonneg _)

/-- **Proposition 3 (reduced `r = ρ(ρ+1)/2` symmetric parameterization)** of Martinelli et al.
(`arXiv:2608.24709v1`, lines 308, 336–348): for `φ(z) = svec(p(z) p(z)ᵀ) ∈ ℝ^r`, if
`mat(Φ λ) = mat(Φ_A μ)` (Eq. (11)), then `c = ∑_{j=1}^M μ_j δ_{y_j}` yields `c(Z) > 0`,
`∫ φ(z) c(dz) = Φ λ = Φ_A μ`, and a finite optimal value for Eq. (6). -/
theorem polySymmDataLP_bounded_of_momentMatching
    {Z : Set (Fin k → ℝ)} (d : ℕ) (γ : ℝ)
    (z zPlus : Fin N → (Fin k → ℝ)) (ℓVec : Fin N → ℝ) (hℓ : ∀ i : Fin N, 0 ≤ ℓVec i)
    (y : Fin M → (Fin k → ℝ)) (hy : ∀ j : Fin M, y j ∈ Z)
    {lam : Fin N → ℝ} (hlam : ∀ i : Fin N, 0 ≤ lam i)
    {mu : Fin M → ℝ} (hmu : ∀ j : Fin M, 0 ≤ mu j) (hmu_ne : mu ≠ 0)
    (hmatch : Matrix.svecInv
        ((dataMatrix (polySymmFeatureMapFin d) γ z zPlus *ᵥ lam) ∘
          Fintype.equivFin (Matrix.UpperTriIdx (Fintype.card (MonomialIdx k d)))) =
      Matrix.svecInv
        ((auxDataMatrix (polySymmFeatureMapFin d) y *ᵥ mu) ∘
          Fintype.equivFin (Matrix.UpperTriIdx (Fintype.card (MonomialIdx k d))))) :
    let c : Measure (Fin k → ℝ) := ∑ j : Fin M, ENNReal.ofReal (mu j) • Measure.dirac (y j)
    IsFiniteMeasure c ∧ 0 < c Z ∧
      featureMomentVec c (polySymmFeatureMapFin d) =
        dataMatrix (polySymmFeatureMapFin d) γ z zPlus *ᵥ lam ∧
      featureMomentVec c (polySymmFeatureMapFin d) =
        auxDataMatrix (polySymmFeatureMapFin d) y *ᵥ mu ∧
      IsDataLPBounded (dataMatrix (polySymmFeatureMapFin d) γ z zPlus) ℓVec
        (featureMomentVec c (polySymmFeatureMapFin d)) := by
  intro c
  have hfin : IsFiniteMeasure c := by
    change IsFiniteMeasure (∑ j : Fin M, ENNReal.ofReal (mu j) • Measure.dirac (y j))
    exact ⟨by simp⟩
  have hcZ : 0 < c Z := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hmu_ne
    have hpos_j₀ : 0 < mu j₀ := lt_of_le_of_ne (hmu j₀) hj₀.symm
    have hle : (ENNReal.ofReal (mu j₀) • Measure.dirac (y j₀)) Z ≤ c Z := by
      dsimp only [c]
      rw [← Measure.sum_fintype, Measure.sum_apply_of_countable, tsum_fintype]
      exact Finset.single_le_sum
        (f := fun j : Fin M ↦ (ENNReal.ofReal (mu j) • Measure.dirac (y j)) Z)
        (fun _ _ ↦ zero_le) (Finset.mem_univ j₀)
    have hdir : (ENNReal.ofReal (mu j₀) • Measure.dirac (y j₀)) Z = ENNReal.ofReal (mu j₀) := by
      simp [Measure.dirac_apply_of_mem (hy j₀)]
    rw [hdir] at hle
    exact (ENNReal.ofReal_pos.mpr hpos_j₀).trans_le hle
  have hmom_aux : featureMomentVec c (polySymmFeatureMapFin d) =
      auxDataMatrix (polySymmFeatureMapFin d) y *ᵥ mu := by
    ext p
    dsimp only [c]
    rw [featureMomentVec_def,
      integral_finset_sum_dirac Finset.univ _ (fun _ _ ↦ ⟨by simp⟩) _
        fun _ _ ↦ (integrable_dirac (eNorm_lt_top)).smul_measure ENNReal.ofReal_ne_top]
    simp only [integral_smul_measure, integral_dirac, Matrix.mulVec, dotProduct,
      auxDataMatrix_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.toReal_ofReal (hmu j), smul_eq_mul, mul_comm]
  have hvec_eq : auxDataMatrix (polySymmFeatureMapFin d) y *ᵥ mu =
      dataMatrix (polySymmFeatureMapFin d) γ z zPlus *ᵥ lam := by
    let e := Fintype.equivFin (Matrix.UpperTriIdx (Fintype.card (MonomialIdx k d)))
    have hsvec := congrArg Matrix.svec hmatch
    rw [Matrix.svec_svecInv, Matrix.svec_svecInv] at hsvec
    ext p
    obtain ⟨u, rfl⟩ := e.surjective p
    exact congrFun hsvec.symm u
  have hmom_data : featureMomentVec c (polySymmFeatureMapFin d) =
      dataMatrix (polySymmFeatureMapFin d) γ z zPlus *ᵥ lam :=
    hmom_aux.trans hvec_eq
  refine ⟨hfin, hcZ, hmom_data, hmom_aux, ?_⟩
  rw [hmom_data]
  exact (dataLP_bounded_iff_exists_nonneg_mulVec hℓ).mpr ⟨lam, hlam, rfl⟩

end Proposition3

end Papers.arxiv_2608_24709
