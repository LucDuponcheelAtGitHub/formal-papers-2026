module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Han Huang, Boris Hanin, "Top Singular
   Value in Sum-Products of Random Matrices", arXiv:2607.04047,
   https://arxiv.org/abs/2607.04047. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_04047.Defs

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Geometry.Sphere.LinearIsometry
import TauCeti.LinearAlgebra.Matrix.PosDef.Rank
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.MatrixNormal.Rank

/-!
# Orthogonal Invariance, Almost-Sure Invertibility, and Product-Norm Chi-Squared Law

This module develops the distributional foundations for Section 2 (`2_rearrange_to_REM.tex`) of
Huang–Hanin under standard Lean axioms: right-orthogonal invariance and almost-sure invertibility
of the sum-product random matrix $X = m^{-1/2} \sum_{i=1}^m X_i$, almost-sure positivity of
truncated product actions, and the exact log-chi-squared representation of truncated matrix-product
norms (Lemma 3 and `\eqref{eq:REM:first:derivation}`).

## Main declarations

* **Orthogonal invariance and almost-sure invertibility**:
  `transpose_mul_self_of_orthogonal`, `exists_orthogonal_matVec_eq`,
  `IsSumProductModel.hasLaw_factors`, `measurePreserving_mul_right_sumProduct`,
  `identDistrib_sumProductMatrix_mul_right`,
  `identDistrib_matVec_sumProductMatrix_of_mem_unitSphere`, `ae_isUnit_det_gaussianFactorLaw`,
  `ae_isUnit_det_truncProductMatrix`, `ae_norm_matVec_truncProductMatrix_pos`,
  `ae_isUnit_det_sumProductMatrix`, `ae_supSphereLogNorm_eq_log_topSingularValue`.
* **Product-norm chi-squared law (Lemma 3 and eq. (7))**:
  `map_matVec_gaussianFactorLaw`, `map_norm_matVec_gaussianFactorLaw`, `lem_vector_norm_to_chi_sq`,
  `identDistrib_truncProductMatrix_norms`,
  `identDistrib_log_avg_sq_truncProductMatrix_remLogPartition`, `eq_REM_first_derivation`.

## Source correspondence

* Lemma 3 and REM reduction identity: `2_rearrange_to_REM.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2607_04047

/-! ### 1. Orthogonal Invariance and Almost-Sure Invertibility -/

section OrthogonalInvarianceAndInvertibility

/-- An orthogonal matrix $R \in \mathrm{O}(n)$ satisfies $R^\top R = I_n$. -/
theorem transpose_mul_self_of_orthogonal {n : ℕ} (R : Matrix.orthogonalGroup (Fin n) ℝ) :
    (R : Matrix (Fin n) (Fin n) ℝ)ᵀ * (R : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp R.2
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- Transitivity of $\mathrm{O}(n)$ on `unitSphere n`: for any $\theta, u \in \mathcal{S}^{n-1}$,
there exists $R \in \mathrm{O}(n)$ with $R \theta = u$. -/
theorem exists_orthogonal_matVec_eq {n : ℕ} {θ u : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ unitSphere n) (hu : u ∈ unitSphere n) :
    ∃ R : Matrix.orthogonalGroup (Fin n) ℝ,
      matVec (R : Matrix (Fin n) (Fin n) ℝ) θ = u := by
  rw [unitSphere_def] at hθ hu
  obtain ⟨e, he⟩ := MulAction.exists_smul_eq
    (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (⟨θ, hθ⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ⟨u, hu⟩
  obtain ⟨R, hR⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective e
  refine ⟨R, ?_⟩
  have he' : e θ = u := by
    simpa [LinearIsometryEquiv.coe_smul_unitSphere] using congrArg Subtype.val he
  rw [← he', ← hR, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, matVec_def]
  rfl

/-- Under `IsSumProductModel P X`, the joint factor family $(X_{ij})$ has law
`sumProductMeasure m n N`. -/
theorem IsSumProductModel.hasLaw_factors {m n N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSumProductModel P X) :
    HasLaw (fun ω (p : Fin m × Fin N) ↦ X p.1 p.2 ω) (sumProductMeasure m n N) P := by
  let _ := h.isProbabilityMeasure
  have hmeas : ∀ p : Fin m × Fin N, AEMeasurable (X p.1 p.2) P := fun p ↦ h.aemeasurable p.1 p.2
  refine ⟨aemeasurable_pi_iff.mpr hmeas, ?_⟩
  rw [h.iIndepFun.map_fun_eq_pi_map hmeas, sumProductMeasure_def]
  congr 1; funext p; exact (h.hasLaw p.1 p.2).map_eq

private lemma map_sumProductMatrix_eq {m n N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSumProductModel P X) :
    P.map (sumProductMatrix X) =
      (sumProductMeasure m n N).map (sumProductMatrix (canonicalFactors m n N)) := by
  have hmeas : Measurable (sumProductMatrix (canonicalFactors m n N)) :=
    Measurable.sumProductMatrix fun i j ↦ measurable_canonicalFactors m n N i j
  have hcomp : sumProductMatrix X =
      sumProductMatrix (canonicalFactors m n N) ∘ fun ω (p : Fin m × Fin N) ↦ X p.1 p.2 ω := by
    funext ω
    simp only [Function.comp_apply, sumProductMatrix_def, productMatrix_def, canonicalFactors_apply]
  rw [hcomp,
    ← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable h.hasLaw_factors.aemeasurable,
    h.hasLaw_factors.map_eq]

private lemma matrixProdUpTo_mul_right_first {n N : ℕ} (hN : 1 ≤ N)
    (W : Fin N → Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (hk : 1 ≤ k) :
    matrixProdUpTo (fun j ↦ if j = ⟨0, hN⟩ then W j * R else W j) k =
      matrixProdUpTo W k * R := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k'
    · simp [matrixProdUpTo_one _ hN]
    · by_cases hlt : k' + 1 < N
      · have hne : (⟨k' + 1, hlt⟩ : Fin N) ≠ ⟨0, hN⟩ := by simp [Fin.ext_iff]
        rw [matrixProdUpTo_succ_of_lt _ hlt, matrixProdUpTo_succ_of_lt _ hlt, ite_eq_right hne,
          ih (Nat.succ_pos k'), Matrix.mul_assoc]
      · rw [matrixProdUpTo_succ_of_ge _ (not_lt.mp hlt),
          matrixProdUpTo_succ_of_ge _ (not_lt.mp hlt), ih (Nat.succ_pos k')]

/-- Right multiplication by an orthogonal matrix $R \in \mathrm{O}(n)$ preserves the law of
`sumProductMatrix X` whenever $1 \le N$. -/
theorem measurePreserving_mul_right_sumProduct {m n N : ℕ} (hN : 1 ≤ N) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSumProductModel P X) (R : Matrix.orthogonalGroup (Fin n) ℝ) :
    MeasurePreserving (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A * (R : Matrix (Fin n) (Fin n) ℝ))
      (P.map (sumProductMatrix X)) (P.map (sumProductMatrix X)) := by
  have hmeasR :
      Measurable (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A * (R : Matrix (Fin n) (Fin n) ℝ)) :=
    (continuous_id.matrix_mul continuous_const).measurable
  refine ⟨hmeasR, ?_⟩
  rw [map_sumProductMatrix_eq h]
  let f : Fin m × Fin N → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun p G ↦ if p.2 = ⟨0, hN⟩ then G * (R : Matrix (Fin n) (Fin n) ℝ) else G
  have hf_mp : ∀ p : Fin m × Fin N,
      MeasurePreserving (f p) (gaussianFactorLaw n) (gaussianFactorLaw n) := fun p ↦ by
    dsimp only [f]
    split_ifs
    · exact measurePreserving_mul_right_gaussianFactorLaw (transpose_mul_self_of_orthogonal R)
    · exact MeasurePreserving.id _
  have hT_mp : MeasurePreserving (fun W p ↦ f p (W p))
      (sumProductMeasure m n N) (sumProductMeasure m n N) := by
    rw [sumProductMeasure_def]
    exact measurePreserving_pi (fun _ ↦ gaussianFactorLaw n) (fun _ ↦ gaussianFactorLaw n) hf_mp
  have hS_meas : Measurable (sumProductMatrix (canonicalFactors m n N)) :=
    Measurable.sumProductMatrix fun i j ↦ measurable_canonicalFactors m n N i j
  have hcomm :
      ((fun A : Matrix (Fin n) (Fin n) ℝ ↦ A * (R : Matrix (Fin n) (Fin n) ℝ)) ∘
        sumProductMatrix (canonicalFactors m n N)) =
      sumProductMatrix (canonicalFactors m n N) ∘ fun W p ↦ f p (W p) := by
    funext W
    simp only [Function.comp_apply, sumProductMatrix_def, productMatrix_def, canonicalFactors_apply,
      Matrix.smul_mul, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (matrixProdUpTo_mul_right_first hN (fun j ↦ W (i, j)) _ hN).symm
  rw [Measure.map_map hmeasR hS_meas, hcomm, ← Measure.map_map hS_meas hT_mp.measurable,
    hT_mp.map_eq]

/-- Right-orthogonal distributional invariance of `sumProductMatrix X`: for $1 \le N$ and
$R \in \mathrm{O}(n)$, $X R \overset{d}{=} X$. -/
theorem identDistrib_sumProductMatrix_mul_right {m n N : ℕ} (hN : 1 ≤ N) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSumProductModel P X) (R : Matrix.orthogonalGroup (Fin n) ℝ) :
    IdentDistrib (fun ω ↦ sumProductMatrix X ω * (R : Matrix (Fin n) (Fin n) ℝ))
      (sumProductMatrix X) P P := by
  have hmeasR :
      Measurable (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A * (R : Matrix (Fin n) (Fin n) ℝ)) :=
    (continuous_id.matrix_mul continuous_const).measurable
  refine ⟨hmeasR.comp_aemeasurable h.aemeasurable_sumProductMatrix,
    h.aemeasurable_sumProductMatrix, ?_⟩
  rw [show (fun ω ↦ sumProductMatrix X ω * (R : Matrix (Fin n) (Fin n) ℝ)) =
      (fun A ↦ A * (R : Matrix (Fin n) (Fin n) ℝ)) ∘ sumProductMatrix X from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hmeasR.aemeasurable h.aemeasurable_sumProductMatrix]
  exact (measurePreserving_mul_right_sumProduct hN h R).map_eq

/-- For $1 \le N$ and any two unit vectors $\theta, u \in \mathcal{S}^{n-1}$, $X \theta$ and
$X u$ are identically distributed. -/
theorem identDistrib_matVec_sumProductMatrix_of_mem_unitSphere {m n N : ℕ} (hN : 1 ≤ N)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} (h : IsSumProductModel P X)
    {θ u : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ unitSphere n) (hu : u ∈ unitSphere n) :
    IdentDistrib (fun ω ↦ matVec (sumProductMatrix X ω) θ)
      (fun ω ↦ matVec (sumProductMatrix X ω) u) P P := by
  obtain ⟨R, hR⟩ := exists_orthogonal_matVec_eq hθ hu
  have hid := (identDistrib_sumProductMatrix_mul_right hN h R).comp (measurable_matVec_left θ)
  have hfun : ((fun A ↦ matVec A θ) ∘ fun ω ↦ sumProductMatrix X ω *
      (R : Matrix (Fin n) (Fin n) ℝ)) = fun ω ↦ matVec (sumProductMatrix X ω) u := by
    funext ω; simp [Function.comp_apply, matVec_mul, hR]
  rw [hfun] at hid
  exact hid.symm

private lemma isUnit_det_of_rank_eq_card {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hr : A.rank = Fintype.card (Fin n)) : IsUnit A.det := by
  have hinj : Function.Injective A.mulVec := (Matrix.rank_eq_card_iff_mulVec_injective A).mp hr
  have hli : LinearIndependent ℝ A.col := Matrix.mulVec_injective_iff.mp hinj
  exact (Matrix.isUnit_iff_isUnit_det A).mp (Matrix.linearIndependent_col_iff_isUnit.mp hli)

private lemma gaussianFactorLaw_eq_matrixNormalMeasure {n : ℕ} (hn : 1 ≤ n) :
    gaussianFactorLaw n =
      TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin n) (Fin n) ℝ)
        ((1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)) 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [gaussianFactorLaw_def, TauCeti.Probability.scaledGaussianMatrix_eq_matrixNormalMeasure]
  congr 1; simp [Real.sq_sqrt hn_pos.le]

/-- A Gaussian matrix factor drawn from `gaussianFactorLaw n` ($1 \le n$) is invertible almost
surely. -/
theorem ae_isUnit_det_gaussianFactorLaw {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ G ∂gaussianFactorLaw n, IsUnit G.det := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [gaussianFactorLaw_eq_matrixNormalMeasure hn]
  have hU : ((1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by positivity)
  filter_upwards [TauCeti.Probability.ae_rank_eq_min_matrixNormalMeasure_of_posDef
    (0 : Matrix (Fin n) (Fin n) ℝ) hU Matrix.PosDef.one] with G hG
  rw [min_self] at hG
  exact isUnit_det_of_rank_eq_card hG

private lemma measurableSet_isUnit_det (n : ℕ) :
    MeasurableSet {A : Matrix (Fin n) (Fin n) ℝ | IsUnit A.det} := by
  have hset : {A : Matrix (Fin n) (Fin n) ℝ | IsUnit A.det} =
      (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.det) ⁻¹' {0}ᶜ := by
    ext A; simp [isUnit_iff_ne_zero]
  rw [hset]
  exact (measurableSet_singleton 0).compl.preimage continuous_id.matrix_det.measurable

private lemma ae_isUnit_det_matrixProdUpTo {n N : ℕ} (hn : 1 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (hW : ∀ j, HasLaw (W j) (gaussianFactorLaw n) P) (k : ℕ) :
    ∀ᵐ ω ∂P, IsUnit (matrixProdUpTo (fun j ↦ W j ω) k).det := by
  have hall : ∀ᵐ ω ∂P, ∀ j : Fin N, IsUnit (W j ω).det := by
    rw [ae_all_iff]
    intro j
    have hae : ∀ᵐ G ∂(P.map (W j)), IsUnit G.det := by
      rw [(hW j).map_eq]; exact ae_isUnit_det_gaussianFactorLaw hn
    exact (ae_map_iff (hW j).aemeasurable (measurableSet_isUnit_det n)).mp hae
  filter_upwards [hall] with ω hω
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k < N
    · rw [matrixProdUpTo_succ_of_lt _ hk, Matrix.det_mul]
      exact (hω ⟨k, hk⟩).mul ih
    · rw [matrixProdUpTo_succ_of_ge _ (not_lt.mp hk)]
      exact ih

/-- Under `IsSumProductModel P X` ($1 \le n$), each truncated matrix product
`truncProductMatrix X i` is invertible almost surely. -/
theorem ae_isUnit_det_truncProductMatrix {m n N : ℕ} (hn : 1 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSumProductModel P X) (i : Fin m) :
    ∀ᵐ ω ∂P, IsUnit (truncProductMatrix X i ω).det := by
  simp_rw [truncProductMatrix_def]
  exact ae_isUnit_det_matrixProdUpTo hn (fun j ↦ h.hasLaw i j) (N - 1)

/-- Under `IsSumProductModel P X` ($1 \le n$), for every nonzero vector $\theta \in \mathbb{R}^n$,
$\|X_{i, N-1:1} \theta\| > 0$ almost surely. -/
theorem ae_norm_matVec_truncProductMatrix_pos {m n N : ℕ} (hn : 1 ≤ n) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSumProductModel P X) (i : Fin m) {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ≠ 0) :
    ∀ᵐ ω ∂P, 0 < ‖matVec (truncProductMatrix X i ω) θ‖ := by
  filter_upwards [ae_isUnit_det_truncProductMatrix hn h i] with ω hω
  refine norm_pos_iff.mpr fun h0 ↦ hθ ?_
  apply ((truncProductMatrix X i ω).toEuclideanCLE hω.ne_zero).injective
  rw [Matrix.toEuclideanCLE_apply, map_zero, ← matVec_def]
  exact h0

private lemma matrixProdUpTo_congr_cast {n N₁ N₂ : ℕ}
    {W₁ : Fin N₁ → Matrix (Fin n) (Fin n) ℝ} {W₂ : Fin N₂ → Matrix (Fin n) (Fin n) ℝ}
    {k : ℕ} (h1 : k ≤ N₁) (h2 : k ≤ N₂)
    (h : ∀ (j : ℕ) (hj1 : j < N₁) (hj2 : j < N₂), j < k → W₁ ⟨j, hj1⟩ = W₂ ⟨j, hj2⟩) :
    matrixProdUpTo W₁ k = matrixProdUpTo W₂ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk1 : k < N₁ := by omega
    have hk2 : k < N₂ := by omega
    rw [matrixProdUpTo_succ_of_lt _ hk1, matrixProdUpTo_succ_of_lt _ hk2,
      h k hk1 hk2 (Nat.lt_succ_self k),
      ih (by omega) (by omega) fun j hj1 hj2 hj ↦ h j hj1 hj2 (Nat.lt_succ_of_lt hj)]

/-- Under `IsSumProductModel P X` ($1 \le m, 1 \le n, 1 \le N$), the sum-product matrix
`sumProductMatrix X` is invertible almost surely. -/
theorem ae_isUnit_det_sumProductMatrix {m n N : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hN : 1 ≤ N)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} (h : IsSumProductModel P X) :
    ∀ᵐ ω ∂P, IsUnit (sumProductMatrix X ω).det := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdet_meas := measurableSet_isUnit_det n
  suffices hcanon :
      ∀ᵐ W ∂sumProductMeasure m n N, IsUnit (sumProductMatrix (canonicalFactors m n N) W).det by
    have hS_meas : Measurable (sumProductMatrix (canonicalFactors m n N)) :=
      Measurable.sumProductMatrix fun i j ↦ measurable_canonicalFactors m n N i j
    have hae_map : ∀ᵐ A ∂(P.map (sumProductMatrix X)), IsUnit A.det := by
      rw [map_sumProductMatrix_eq h]
      exact (ae_map_iff hS_meas.aemeasurable hdet_meas).mpr hcanon
    exact (ae_map_iff h.aemeasurable_sumProductMatrix hdet_meas).mp hae_map
  let i₀ : Fin m := ⟨0, hm⟩
  let j₀ : Fin N := ⟨N - 1, by omega⟩
  let p₀ : Fin m × Fin N := (i₀, j₀)
  let e := Equiv.piSplitAt p₀ (fun _ : Fin m × Fin N ↦ Matrix (Fin n) (Fin n) ℝ)
  let me : (Fin m × Fin N → Matrix (Fin n) (Fin n) ℝ) ≃ᵐ
      Matrix (Fin n) (Fin n) ℝ × ({q : Fin m × Fin N // q ≠ p₀} → Matrix (Fin n) (Fin n) ℝ) :=
    { toEquiv := e
      measurable_toFun :=
        (measurable_pi_apply p₀).prodMk (measurable_pi_iff.mpr fun q ↦ measurable_pi_apply q.1)
      measurable_invFun := by
        refine measurable_pi_iff.mpr fun q ↦ ?_
        by_cases hq : q = p₀
        · subst hq
          have : (fun x : Matrix (Fin n) (Fin n) ℝ ×
              ({q : Fin m × Fin N // q ≠ p₀} → Matrix (Fin n) (Fin n) ℝ) ↦ e.symm x p₀) =
              Prod.fst := by
            funext x; simp [e, Equiv.piSplitAt_symm_apply]
          rw [this]; exact measurable_fst
        · let q' : {q : Fin m × Fin N // q ≠ p₀} := ⟨q, hq⟩
          have : (fun x : Matrix (Fin n) (Fin n) ℝ ×
              ({q : Fin m × Fin N // q ≠ p₀} → Matrix (Fin n) (Fin n) ℝ) ↦ e.symm x q) =
              (fun y : {q : Fin m × Fin N // q ≠ p₀} → Matrix (Fin n) (Fin n) ℝ ↦ y q') ∘
                Prod.snd := by
            funext x; simp [e, q', Equiv.piSplitAt_symm_apply, hq]
          rw [this]; exact (measurable_pi_apply q').comp measurable_snd }
  let μ_rest : Measure ({q : Fin m × Fin N // q ≠ p₀} → Matrix (Fin n) (Fin n) ℝ) :=
    Measure.pi fun _ ↦ gaussianFactorLaw n
  have hmp : MeasurePreserving me (sumProductMeasure m n N)
      ((gaussianFactorLaw n).prod μ_rest) := by
    rw [sumProductMeasure_def]
    exact TauCeti.measurePreserving_piSplitAt (fun _ : Fin m × Fin N ↦ gaussianFactorLaw n) p₀
  have hS_meas : Measurable (sumProductMatrix (canonicalFactors m n N)) :=
    Measurable.sumProductMatrix fun i j ↦ measurable_canonicalFactors m n N i j
  suffices hprod : ∀ᵐ x ∂((gaussianFactorLaw n).prod μ_rest),
      IsUnit (sumProductMatrix (canonicalFactors m n N) (me.symm x)).det by
    filter_upwards [hmp.quasiMeasurePreserving.ae hprod] with W hW
    simpa only [MeasurableEquiv.symm_apply_apply] using hW
  have hbad_meas : MeasurableSet
      {x : Matrix (Fin n) (Fin n) ℝ ×
        ({q : Fin m × Fin N // q ≠ p₀} → Matrix (Fin n) (Fin n) ℝ) |
        ¬ IsUnit (sumProductMatrix (canonicalFactors m n N) (me.symm x)).det} :=
    (hdet_meas.preimage (hS_meas.comp me.symm.measurable)).compl
  rw [ae_iff, Measure.prod_apply_symm hbad_meas]
  have hme_symm_eq (G : Matrix (Fin n) (Fin n) ℝ)
      (z : {q : Fin m × Fin N // q ≠ p₀} → Matrix (Fin n) (Fin n) ℝ) :
      me.symm (G, z) p₀ = G := by
    change e.symm (G, z) p₀ = G; simp [e, Equiv.piSplitAt_symm_apply]
  have hme_symm_ne (G : Matrix (Fin n) (Fin n) ℝ)
      (z : {q : Fin m × Fin N // q ≠ p₀} → Matrix (Fin n) (Fin n) ℝ)
      {q : Fin m × Fin N} (hq : q ≠ p₀) :
      me.symm (G, z) q = z ⟨q, hq⟩ := by
    change e.symm (G, z) q = z ⟨q, hq⟩; simp [e, Equiv.piSplitAt_symm_apply, hq]
  have hB₀_ae : ∀ᵐ z ∂μ_rest,
      IsUnit (truncProductMatrix (canonicalFactors m n N) i₀ (me.symm (0, z))).det := by
    have hlaw_z : ∀ j : Fin N, j.1 < N - 1 →
        HasLaw (fun z : {q : Fin m × Fin N // q ≠ p₀} → Matrix (Fin n) (Fin n) ℝ ↦
          me.symm (0, z) (i₀, j)) (gaussianFactorLaw n) μ_rest := fun j hj ↦ by
      have hne : (i₀, j) ≠ p₀ := by
        intro heq
        have : j.1 = N - 1 := congrArg Fin.val (congrArg Prod.snd heq)
        omega
      let q' : {q : Fin m × Fin N // q ≠ p₀} := ⟨(i₀, j), hne⟩
      have hfun : (fun z ↦ me.symm (0, z) (i₀, j)) = fun z ↦ z q' := by
        funext z; exact hme_symm_ne 0 z hne
      rw [hfun]
      exact (measurePreserving_eval (fun _ : {q : Fin m × Fin N // q ≠ p₀} ↦
        gaussianFactorLaw n) q').hasLaw
    have hall : ∀ᵐ z ∂μ_rest, ∀ j : Fin N, j.1 < N - 1 → IsUnit (me.symm (0, z) (i₀, j)).det := by
      rw [ae_all_iff]
      intro j
      by_cases hj : j.1 < N - 1
      · have hae : ∀ᵐ G ∂(μ_rest.map fun z ↦ me.symm (0, z) (i₀, j)), IsUnit G.det := by
          rw [(hlaw_z j hj).map_eq]; exact ae_isUnit_det_gaussianFactorLaw hn
        filter_upwards [(ae_map_iff (hlaw_z j hj).aemeasurable hdet_meas).mp hae] with z hz _
        exact hz
      · exact ae_of_all _ fun _ hlt ↦ absurd hlt hj
    filter_upwards [hall] with z hz
    rw [truncProductMatrix_def]
    simp only [canonicalFactors_apply]
    suffices ∀ k ≤ N - 1, IsUnit (matrixProdUpTo (fun j ↦ me.symm (0, z) (i₀, j)) k).det from
      this (N - 1) le_rfl
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hkN : k < N := by omega
      rw [matrixProdUpTo_succ_of_lt _ hkN, Matrix.det_mul]
      exact (hz ⟨k, hkN⟩ (by dsimp; omega)).mul (ih (by omega))
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hbad_meas)).mpr ?_
  filter_upwards [hB₀_ae] with z hz
  let B₀ : Matrix (Fin n) (Fin n) ℝ :=
    truncProductMatrix (canonicalFactors m n N) i₀ (me.symm (0, z))
  let S_rest : Matrix (Fin n) (Fin n) ℝ :=
    ∑ i ∈ Finset.univ.erase i₀, productMatrix (canonicalFactors m n N) i (me.symm (0, z))
  let c : ℝ := 1 / Real.sqrt (m : ℝ)
  have haffine (G : Matrix (Fin n) (Fin n) ℝ) :
      sumProductMatrix (canonicalFactors m n N) (me.symm (G, z)) =
        (c • (1 : Matrix (Fin n) (Fin n) ℝ)) * G * B₀ + c • S_rest := by
    have htrunc_eq :
        truncProductMatrix (canonicalFactors m n N) i₀ (me.symm (G, z)) = B₀ := by
      dsimp only [B₀]; rw [truncProductMatrix_def, truncProductMatrix_def]
      refine matrixProdUpTo_congr_cast (by omega) (by omega) fun j hj1 _ hlt ↦ ?_
      have hne : (i₀, (⟨j, hj1⟩ : Fin N)) ≠ p₀ := by
        intro heq; have : j = N - 1 := congrArg Fin.val (congrArg Prod.snd heq); omega
      simp only [canonicalFactors_apply]
      rw [hme_symm_ne G z hne, hme_symm_ne 0 z hne]
    have hrest_eq : ∀ i ∈ Finset.univ.erase i₀,
        productMatrix (canonicalFactors m n N) i (me.symm (G, z)) =
          productMatrix (canonicalFactors m n N) i (me.symm (0, z)) := fun i hi ↦ by
      have hi_ne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      rw [productMatrix_def, productMatrix_def]
      refine matrixProdUpTo_congr_cast le_rfl le_rfl fun j hj1 _ _ ↦ ?_
      have hne : (i, (⟨j, hj1⟩ : Fin N)) ≠ p₀ := fun heq ↦ hi_ne (congrArg Prod.fst heq)
      simp only [canonicalFactors_apply]
      rw [hme_symm_ne G z hne, hme_symm_ne 0 z hne]
    have htop_eq : canonicalFactors m n N i₀ j₀ (me.symm (G, z)) = G := by
      simp only [canonicalFactors_apply]; exact hme_symm_eq G z
    rw [sumProductMatrix_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      productMatrix_eq_mul_truncProductMatrix _ i₀ _ hN, htop_eq, htrunc_eq,
      Finset.sum_congr rfl hrest_eq, smul_add]
    simp [c, S_rest]
  let φ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun G ↦ (c • (1 : Matrix (Fin n) (Fin n) ℝ)) * G * B₀ + c • S_rest
  have hφ_meas : Measurable φ :=
    (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).add
      continuous_const).measurable
  have hmap : (gaussianFactorLaw n).map φ =
      TauCeti.Probability.matrixNormalMeasure (c • S_rest)
        (((1 / ((m : ℝ) * (n : ℝ))) • (1 : Matrix (Fin n) (Fin n) ℝ))) (B₀ᵀ * B₀) := by
    rw [gaussianFactorLaw_eq_matrixNormalMeasure hn,
      TauCeti.Probability.map_mul_mul_add_matrixNormalMeasure 0
        (Matrix.PosSemidef.one.smul (by positivity)) Matrix.PosSemidef.one
        (c • (1 : Matrix (Fin n) (Fin n) ℝ)) B₀ (c • S_rest)]
    have hc2 : c * ((n : ℝ)⁻¹ * c) = (n : ℝ)⁻¹ * (m : ℝ)⁻¹ := by
      dsimp only [c]
      rw [show (1 / Real.sqrt (m : ℝ)) * ((n : ℝ)⁻¹ * (1 / Real.sqrt (m : ℝ))) =
          (n : ℝ)⁻¹ * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ))⁻¹ by ring,
        Real.mul_self_sqrt hm_pos.le]
    simp [smul_smul, hc2]
  have hU_pd : ((1 / ((m : ℝ) * (n : ℝ))) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by positivity)
  have hV_pd : (B₀ᵀ * B₀).PosDef := by
    have hrank : B₀ᵀ.rank = Fintype.card (Fin n) := by
      rw [Matrix.rank_transpose]
      exact Matrix.rank_of_det_ne_zero hz.ne_zero
    have hpd := (Matrix.PosDef.one (n := Fin n)).mul_mul_transpose_same_iff_rank_eq_card B₀ᵀ |>.mpr
      hrank
    simpa [Matrix.mul_one] using hpd
  have hae_φ : ∀ᵐ G ∂gaussianFactorLaw n, IsUnit (φ G).det := by
    have hae_mn : ∀ᵐ A ∂((gaussianFactorLaw n).map φ), IsUnit A.det := by
      rw [hmap]
      filter_upwards [TauCeti.Probability.ae_rank_eq_min_matrixNormalMeasure_of_posDef
        (c • S_rest) hU_pd hV_pd] with A hA
      rw [min_self] at hA
      exact isUnit_det_of_rank_eq_card hA
    exact (ae_map_iff hφ_meas.aemeasurable hdet_meas).mp hae_mn
  have hpre_eq : (fun G ↦ (G, z)) ⁻¹'
      {x | ¬ IsUnit (sumProductMatrix (canonicalFactors m n N) (me.symm x)).det} =
      {G | ¬ IsUnit (φ G).det} := by
    ext G; simp [φ, haffine G]
  rw [hpre_eq]
  exact ae_iff.mp hae_φ

/-- Under `IsSumProductModel P X` ($1 \le m, 1 \le n, 1 \le N$),
$\sup_{\theta \in \mathcal{S}^{n-1}} \log \|X \theta\| = \log s_1(X)$ almost surely. -/
theorem ae_supSphereLogNorm_eq_log_topSingularValue {m n N : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hN : 1 ≤ N) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} (h : IsSumProductModel P X) :
    ∀ᵐ ω ∂P,
      supSphereLogNorm (sumProductMatrix X ω) =
        Real.log (topSingularValue (sumProductMatrix X ω)) :=
  (ae_isUnit_det_sumProductMatrix hm hn hN h).mono fun _ hω ↦
    supSphereLogNorm_eq_log_topSingularValue hn hω

end OrthogonalInvarianceAndInvertibility

/-! ### 2. Lemma 3 (`lem:vector:norm:to:chi:sq`) and Eq. (`eq:REM:first:derivation`) -/

section Lemma3AndREMReduction

/-- For $1 \le n$ and any deterministic vector $v \in \mathbb{R}^n$, the action $G \mapsto G v$
of a Gaussian factor $G \sim \mathrm{gaussianFactorLaw}\, n$ has law
$\mathcal{N}(0, (\|v\|^2 / n) I_n)$. -/
theorem map_matVec_gaussianFactorLaw {n : ℕ} (hn : 1 ≤ n) (v : EuclideanSpace ℝ (Fin n)) :
    (gaussianFactorLaw n).map (fun G ↦ matVec G v) =
      multivariateGaussian 0 ((‖v‖ ^ 2 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let B : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun j _ ↦ v j
  have hcol : (fun G : Matrix (Fin n) (Fin n) ℝ ↦ matVec G v) =
      (fun H : Matrix (Fin n) (Fin 1) ℝ ↦ WithLp.toLp 2 fun i ↦ H i 0) ∘
        fun G ↦ (1 : Matrix (Fin n) (Fin n) ℝ) * G * B + 0 := by
    funext G; ext i
    simp [B, matVec_def, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have hB : Bᵀ * B = Matrix.of fun _ _ : Fin 1 ↦ ‖v‖ ^ 2 := by
    ext i j; fin_cases i; fin_cases j
    simp only [B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, ← sq]
    exact (EuclideanSpace.real_norm_sq_eq v).symm
  have hB_psd : (Bᵀ * B).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using
      (Matrix.PosSemidef.one (n := Fin n)).conjTranspose_mul_mul_same B
  have hU_psd : ((1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by positivity)
  have hmeas_aff : Measurable
      (fun G : Matrix (Fin n) (Fin n) ℝ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) * G * B + 0) :=
    (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).add
      continuous_const).measurable
  have hmeas_col : Measurable
      (fun H : Matrix (Fin n) (Fin 1) ℝ ↦ WithLp.toLp 2 fun i ↦ H i 0) := by fun_prop
  rw [hcol, ← Measure.map_map hmeas_col hmeas_aff,
    gaussianFactorLaw_eq_matrixNormalMeasure hn,
    TauCeti.Probability.map_mul_mul_add_matrixNormalMeasure 0 hU_psd Matrix.PosSemidef.one 1 B 0]
  simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.transpose_one,
    Matrix.mul_one]
  rw [TauCeti.Probability.map_col_matrixNormalMeasure 0 hU_psd hB_psd 0, hB]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- For $1 \le n$ and any deterministic vector $v \in \mathbb{R}^n$, the Euclidean norm
$\|G v\|$ under $G \sim \mathrm{gaussianFactorLaw}\, n$ has the same law as $\|v\| e^Y$ for
$Y \sim \mathrm{logScaledChiSqLaw}\, n$. -/
theorem map_norm_matVec_gaussianFactorLaw {n : ℕ} (hn : 1 ≤ n) (v : EuclideanSpace ℝ (Fin n)) :
    (gaussianFactorLaw n).map (fun G ↦ ‖matVec G v‖) =
      (logScaledChiSqLaw n).map (fun y ↦ ‖v‖ * Real.exp y) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnorm_meas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) :=
    continuous_norm.measurable
  have hscale :
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
          ((‖v‖ ^ 2 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
        (stdGaussian (EuclideanSpace ℝ (Fin n))).map
          (fun z ↦ (‖v‖ / Real.sqrt (n : ℝ)) • z) := by
    have h := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin n)) Matrix.PosSemidef.one 0 (‖v‖ / Real.sqrt (n : ℝ))
    simp only [zero_add, smul_zero, multivariateGaussian_zero_one, div_pow,
      Real.sq_sqrt hn_pos.le] at h
    exact h.symm
  have hstep1 : (gaussianFactorLaw n).map (fun G ↦ ‖matVec G v‖) =
      (TauCeti.Probability.chiSquaredMeasure (n : ℝ)).map
        (fun x ↦ ‖v‖ * Real.sqrt ((1 / (n : ℝ)) * x)) := by
    have h1 : (gaussianFactorLaw n).map (fun G ↦ ‖matVec G v‖) =
        ((gaussianFactorLaw n).map (fun G ↦ matVec G v)).map (fun x ↦ ‖x‖) := by
      rw [Measure.map_map hnorm_meas (measurable_matVec_left v)]; rfl
    rw [h1, map_matVec_gaussianFactorLaw hn v, hscale,
      Measure.map_map hnorm_meas (continuous_const_smul _).measurable]
    have hstd_sq : (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun z ↦ ‖z‖ ^ 2) =
        TauCeti.Probability.chiSquaredMeasure (n : ℝ) := by
      simp
    rw [← hstd_sq, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; funext z
    simp only [Function.comp_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (norm_nonneg v) (Real.sqrt_nonneg _)),
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ)),
      Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (norm_nonneg z)]
    ring
  rw [hstep1, logScaledChiSqLaw_def, Measure.map_map (by fun_prop) (by fun_prop)]
  refine Measure.map_congr ?_
  filter_upwards [TauCeti.Probability.ae_pos_chiSquaredMeasure hn_pos] with x hx
  have hnx : 0 < (1 / (n : ℝ)) * x := by positivity
  simp only [Function.comp_apply]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hnx, mul_comm]

private lemma map_norm_matVec_matrixProdUpTo_pi {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ unitSphere n) :
    (Measure.pi fun _ : Fin k ↦ gaussianFactorLaw n).map
        (fun W ↦ ‖matVec (matrixProdUpTo W k) θ‖) =
      (Measure.pi fun _ : Fin k ↦ logScaledChiSqLaw n).map
        (fun z ↦ Real.exp (∑ j : Fin k, z j)) := by
  induction k with
  | zero =>
    have h1 : (fun W : Fin 0 → Matrix (Fin n) (Fin n) ℝ ↦ ‖matVec (matrixProdUpTo W 0) θ‖) =
        fun _ ↦ (1 : ℝ) := by
      funext W; simp [mem_unitSphere_iff.mp hθ]
    have h2 : (fun z : Fin 0 → ℝ ↦ Real.exp (∑ j : Fin 0, z j)) = fun _ ↦ (1 : ℝ) := by
      funext z; simp
    rw [h1, h2]
    simp
  | succ k ih =>
    set μG : Measure (Fin k → Matrix (Fin n) (Fin n) ℝ) :=
      Measure.pi fun _ : Fin k ↦ gaussianFactorLaw n
    set μY : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ logScaledChiSqLaw n
    have hmpG := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (k + 1) ↦ gaussianFactorLaw n) (Fin.last k)).symm
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ Matrix (Fin n) (Fin n) ℝ) (Fin.last k))
    have hmpY := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (k + 1) ↦ logScaledChiSqLaw n) (Fin.last k)).symm
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k))
    have hmeas_lhs : Measurable
        (fun W : Fin (k + 1) → Matrix (Fin n) (Fin n) ℝ ↦ ‖matVec (matrixProdUpTo W (k + 1)) θ‖) :=
      continuous_norm.measurable.comp
        ((measurable_matVec_left θ).comp (measurable_matrixProdUpTo (k + 1)))
    have hmeas_rhs : Measurable (fun z : Fin (k + 1) → ℝ ↦ Real.exp (∑ j : Fin (k + 1), z j)) := by
      fun_prop
    have hprod_G (p : Matrix (Fin n) (Fin n) ℝ × (Fin k → Matrix (Fin n) (Fin n) ℝ)) :
        ‖matVec (matrixProdUpTo
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ Matrix (Fin n) (Fin n) ℝ)
            (Fin.last k)).symm p) (k + 1)) θ‖ =
          ‖matVec p.1 (matVec (matrixProdUpTo p.2 k) θ)‖ := by
      rw [matrixProdUpTo_succ_of_lt _ (Nat.lt_succ_self k), matVec_mul]
      have hhead : (MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (k + 1) ↦ Matrix (Fin n) (Fin n) ℝ) (Fin.last k)).symm p (Fin.last k) =
          p.1 := by simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
      have htail : matrixProdUpTo (fun j : Fin (k + 1) ↦
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ Matrix (Fin n) (Fin n) ℝ)
            (Fin.last k)).symm p j) k = matrixProdUpTo p.2 k := by
        refine matrixProdUpTo_congr_cast (Nat.le_succ k) le_rfl fun j hj1 hj2 _ ↦ ?_
        have hcast : (⟨j, hj1⟩ : Fin (k + 1)) = (⟨j, hj2⟩ : Fin k).castSucc := by ext; rfl
        rw [hcast, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
        have := Fin.insertNth_apply_succAbove (α := fun _ : Fin (k + 1) ↦ Matrix (Fin n) (Fin n) ℝ)
          (Fin.last k) p.1 p.2 ⟨j, hj2⟩
        simpa only [Fin.succAbove_last] using this
      have hlast_eq : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := rfl
      rw [hlast_eq, hhead, htail]
    have hprod_Y (p : ℝ × (Fin k → ℝ)) :
        Real.exp (∑ j : Fin (k + 1),
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)).symm p j) =
          Real.exp (∑ j : Fin k, p.2 j) * Real.exp p.1 := by
      rw [Fin.sum_univ_castSucc, Real.exp_add]
      congr 1
      · congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
        have := Fin.insertNth_apply_succAbove (α := fun _ : Fin (k + 1) ↦ ℝ)
          (Fin.last k) p.1 p.2 j
        simpa only [Fin.succAbove_last] using this
      · congr 1
        simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hmeas_v : Measurable (fun W' : Fin k → Matrix (Fin n) (Fin n) ℝ ↦
        matVec (matrixProdUpTo W' k) θ) :=
      (measurable_matVec_left θ).comp (measurable_matrixProdUpTo k)
    have hmeas_n : Measurable (fun W' : Fin k → Matrix (Fin n) (Fin n) ℝ ↦
        ‖matVec (matrixProdUpTo W' k) θ‖) :=
      continuous_norm.measurable.comp hmeas_v
    have hmeas_ey : Measurable (fun z' : Fin k → ℝ ↦ Real.exp (∑ j : Fin k, z' j)) := by fun_prop
    rw [← hmpG.map_eq, Measure.map_map hmeas_lhs hmpG.measurable,
      ← hmpY.map_eq, Measure.map_map hmeas_rhs hmpY.measurable]
    ext s hs
    rw [Measure.map_apply (hmeas_lhs.comp hmpG.measurable) hs,
      Measure.map_apply (hmeas_rhs.comp hmpY.measurable) hs]
    have hsetG : ((fun W ↦ ‖matVec (matrixProdUpTo W (k + 1)) θ‖) ∘
        (MeasurableEquiv.piFinSuccAbove _ (Fin.last k)).symm) ⁻¹' s =
        {p : Matrix (Fin n) (Fin n) ℝ × (Fin k → Matrix (Fin n) (Fin n) ℝ) |
          ‖matVec p.1 (matVec (matrixProdUpTo p.2 k) θ)‖ ∈ s} := by
      ext p; simp only [mem_preimage, Function.comp_apply, Set.mem_ofPred_eq, hprod_G p]
    have hsetY : ((fun z ↦ Real.exp (∑ j : Fin (k + 1), z j)) ∘
        (MeasurableEquiv.piFinSuccAbove _ (Fin.last k)).symm) ⁻¹' s =
        {p : ℝ × (Fin k → ℝ) | Real.exp (∑ j : Fin k, p.2 j) * Real.exp p.1 ∈ s} := by
      ext p; simp only [mem_preimage, Function.comp_apply, Set.mem_ofPred_eq, hprod_Y p]
    have hmeas_Gset : MeasurableSet
        {p : Matrix (Fin n) (Fin n) ℝ × (Fin k → Matrix (Fin n) (Fin n) ℝ) |
          ‖matVec p.1 (matVec (matrixProdUpTo p.2 k) θ)‖ ∈ s} := by
      rw [← hsetG]; exact (hmeas_lhs.comp hmpG.measurable) hs
    have hmeas_Yset : MeasurableSet
        {p : ℝ × (Fin k → ℝ) | Real.exp (∑ j : Fin k, p.2 j) * Real.exp p.1 ∈ s} := by
      rw [← hsetY]; exact (hmeas_rhs.comp hmpY.measurable) hs
    rw [hsetG, hsetY, Measure.prod_apply_symm hmeas_Gset, Measure.prod_apply_symm hmeas_Yset]
    have hkernel_meas : Measurable (fun r : ℝ ↦
        (logScaledChiSqLaw n) {y : ℝ | r * Real.exp y ∈ s}) := by
      have hms : MeasurableSet {q : ℝ × ℝ | q.2 * Real.exp q.1 ∈ s} :=
        hs.preimage (by fun_prop)
      simpa [Set.preimage] using measurable_measure_prodMk_right (μ := logScaledChiSqLaw n) hms
    calc
      ∫⁻ W', gaussianFactorLaw n {G | ‖matVec G (matVec (matrixProdUpTo W' k) θ)‖ ∈ s} ∂μG
          = ∫⁻ W', (gaussianFactorLaw n).map
              (fun G ↦ ‖matVec G (matVec (matrixProdUpTo W' k) θ)‖) s ∂μG := by
            refine lintegral_congr fun W' ↦ ?_
            have hmg : Measurable (fun G ↦ ‖matVec G (matVec (matrixProdUpTo W' k) θ)‖) :=
              continuous_norm.measurable.comp (measurable_matVec_left _)
            rw [Measure.map_apply hmg hs]; rfl
      _ = ∫⁻ W', (logScaledChiSqLaw n).map
            (fun y ↦ ‖matVec (matrixProdUpTo W' k) θ‖ * Real.exp y) s ∂μG := by
            refine lintegral_congr fun W' ↦ ?_
            rw [map_norm_matVec_gaussianFactorLaw hn]
      _ = ∫⁻ W', (logScaledChiSqLaw n)
            {y | ‖matVec (matrixProdUpTo W' k) θ‖ * Real.exp y ∈ s} ∂μG := by
            refine lintegral_congr fun W' ↦ ?_
            rw [Measure.map_apply (by fun_prop) hs]; rfl
      _ = ∫⁻ r, (logScaledChiSqLaw n) {y | r * Real.exp y ∈ s}
            ∂(μG.map fun W' ↦ ‖matVec (matrixProdUpTo W' k) θ‖) :=
            (lintegral_map hkernel_meas hmeas_n).symm
      _ = ∫⁻ r, (logScaledChiSqLaw n) {y | r * Real.exp y ∈ s}
            ∂(μY.map fun z' ↦ Real.exp (∑ j : Fin k, z' j)) := by rw [ih]
      _ = ∫⁻ z', (logScaledChiSqLaw n)
            {y | Real.exp (∑ j : Fin k, z' j) * Real.exp y ∈ s} ∂μY :=
            lintegral_map hkernel_meas hmeas_ey

private lemma hasLaw_row_truncProductMatrix {m n N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSumProductModel P X) (i : Fin m) :
    HasLaw (fun ω (j : Fin (N - 1)) ↦ X i ⟨j.1, by omega⟩ ω)
      (Measure.pi fun _ : Fin (N - 1) ↦ gaussianFactorLaw n) P := by
  let _ := h.isProbabilityMeasure
  let e : Fin (N - 1) ↪ Fin m × Fin N :=
    ⟨fun j ↦ (i, ⟨j.1, by omega⟩), fun j₁ j₂ heq ↦ by
      dsimp only at heq
      have hval : j₁.1 = j₂.1 := congrArg (Fin.val (n := N)) (congrArg Prod.snd heq)
      exact Fin.ext hval⟩
  have hind : iIndepFun (fun j : Fin (N - 1) ↦ X i ⟨j.1, by omega⟩) P :=
    h.iIndepFun.precomp e.injective
  have hmeas : ∀ j : Fin (N - 1), AEMeasurable (X i ⟨j.1, by omega⟩) P :=
    fun j ↦ h.aemeasurable i ⟨j.1, by omega⟩
  refine ⟨aemeasurable_pi_iff.mpr hmeas, ?_⟩
  rw [hind.map_fun_eq_pi_map hmeas]
  congr 1; funext j; exact (h.hasLaw i ⟨j.1, by omega⟩).map_eq

private lemma truncProductMatrix_eq_sub {m n N : ℕ} {Ω : Type*}
    (X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (i : Fin m) (ω : Ω) :
    truncProductMatrix X i ω =
      matrixProdUpTo (fun j : Fin (N - 1) ↦ X i ⟨j.1, by omega⟩ ω) (N - 1) := by
  rw [truncProductMatrix_def]
  exact matrixProdUpTo_congr_cast (by omega) le_rfl fun _ _ _ _ ↦ rfl

/-- **Lemma 3 (`lem:vector:norm:to:chi:sq`)**: for $1 \le n$, any unit vector
$\theta \in \mathcal{S}^{n-1}$, and any $i \in \mathrm{Fin}\,m$, the truncated matrix-product norm
$\|X_{i, N-1:1} \theta\|$ is identically distributed to $\exp(\sum_{j=1}^{N-1} Y_{ij})$, where
$Y_{ij} \sim \frac{1}{2} \log(\frac{1}{n} \chi^2_n)$ are i.i.d. -/
theorem lem_vector_norm_to_chi_sq {m n N : ℕ} (hn : 1 ≤ n)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {Y : Fin m → Fin (N - 1) → Ω' → ℝ}
    (hX : IsSumProductModel P X) (hY : IsIIDLogChiSq n Q Y)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ unitSphere n) (i : Fin m) :
    IdentDistrib (fun ω ↦ ‖matVec (truncProductMatrix X i ω) θ‖)
      (fun ω' ↦ Real.exp (∑ j : Fin (N - 1), Y i j ω')) P Q := by
  let _ := hX.isProbabilityMeasure
  let _ := hY.isProbabilityMeasure
  have hlawX := hasLaw_row_truncProductMatrix hX i
  have hlawY : HasLaw (fun ω' (j : Fin (N - 1)) ↦ Y i j ω')
      (Measure.pi fun _ : Fin (N - 1) ↦ logScaledChiSqLaw n) Q := by
    have hind : iIndepFun (fun j : Fin (N - 1) ↦ Y i j) Q :=
      hY.iIndepFun.precomp (g := fun j : Fin (N - 1) ↦ (i, j))
        fun _ _ heq ↦ (Prod.ext_iff.mp heq).2
    have hmeas : ∀ j, AEMeasurable (Y i j) Q := fun j ↦ hY.aemeasurable i j
    refine ⟨aemeasurable_pi_iff.mpr hmeas, ?_⟩
    rw [hind.map_fun_eq_pi_map hmeas]
    congr 1; funext j; exact (hY.hasLaw i j).map_eq
  have hfX : Measurable (fun W : Fin (N - 1) → Matrix (Fin n) (Fin n) ℝ ↦
      ‖matVec (matrixProdUpTo W (N - 1)) θ‖) :=
    continuous_norm.measurable.comp
      ((measurable_matVec_left θ).comp (measurable_matrixProdUpTo (N - 1)))
  have hfY : Measurable (fun z : Fin (N - 1) → ℝ ↦ Real.exp (∑ j : Fin (N - 1), z j)) := by
    fun_prop
  have hcompX : (fun ω ↦ ‖matVec (truncProductMatrix X i ω) θ‖) =
      (fun W ↦ ‖matVec (matrixProdUpTo W (N - 1)) θ‖) ∘
        fun ω (j : Fin (N - 1)) ↦ X i ⟨j.1, by omega⟩ ω := by
    funext ω; simp [Function.comp_apply, truncProductMatrix_eq_sub]
  have hcompY : (fun ω' ↦ Real.exp (∑ j : Fin (N - 1), Y i j ω')) =
      (fun z ↦ Real.exp (∑ j : Fin (N - 1), z j)) ∘ fun ω' j ↦ Y i j ω' := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hcompX]; exact hfX.comp_aemeasurable hlawX.aemeasurable
  · rw [hcompY]; exact hfY.comp_aemeasurable hlawY.aemeasurable
  · rw [hcompX, hcompY,
      ← AEMeasurable.map_map_of_aemeasurable hfX.aemeasurable hlawX.aemeasurable,
      ← AEMeasurable.map_map_of_aemeasurable hfY.aemeasurable hlawY.aemeasurable,
      hlawX.map_eq, hlawY.map_eq]
    exact map_norm_matVec_matrixProdUpTo_pi hn (N - 1) hθ

private lemma iIndepFun_exp_sum_logChiSq {m n N : ℕ} {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} {Y : Fin m → Fin (N - 1) → Ω' → ℝ} (hY : IsIIDLogChiSq n Q Y) :
    iIndepFun (fun i ω' ↦ Real.exp (∑ j : Fin (N - 1), Y i j ω')) Q := by
  let _ := hY.isProbabilityMeasure
  have hrow_meas (i : Fin m) : AEMeasurable (fun ω' j ↦ Y i j ω') Q :=
    aemeasurable_pi_iff.mpr fun j ↦ hY.aemeasurable i j
  have hrow_indep : iIndepFun (fun i ω' j ↦ Y i j ω') Q := by
    rw [iIndepFun_iff_map_fun_eq_pi_map hrow_meas]
    have hp_meas : ∀ p : Fin m × Fin (N - 1), AEMeasurable (Y p.1 p.2) Q :=
      fun p ↦ hY.aemeasurable p.1 p.2
    have hmap_prod : Q.map (fun ω' (p : Fin m × Fin (N - 1)) ↦ Y p.1 p.2 ω') =
        Measure.pi (fun p : Fin m × Fin (N - 1) ↦ Q.map (Y p.1 p.2)) :=
      hY.iIndepFun.map_fun_eq_pi_map hp_meas
    have hrow_eq (i : Fin m) :
        Q.map (fun ω' j ↦ Y i j ω') = Measure.pi (fun j : Fin (N - 1) ↦ Q.map (Y i j)) := by
      have hi : iIndepFun (fun j : Fin (N - 1) ↦ Y i j) Q :=
        hY.iIndepFun.precomp (g := fun j ↦ (i, j)) fun _ _ heq ↦ (Prod.ext_iff.mp heq).2
      exact hi.map_fun_eq_pi_map fun j ↦ hY.aemeasurable i j
    simp_rw [hrow_eq]
    let e : ((i : Fin m) × Fin (N - 1)) ≃ Fin m × Fin (N - 1) :=
      Equiv.sigmaEquivProd (Fin m) (Fin (N - 1))
    have hmp1 := (measurePreserving_piCongrLeft (fun p : Fin m × Fin (N - 1) ↦ Q.map (Y p.1 p.2))
      e).symm (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e)
    have hmp2 := TauCeti.measurePreserving_piCurry (fun (i : Fin m) (j : Fin (N - 1)) ↦
      Q.map (Y i j))
    have hmp := hmp2.comp hmp1
    have hcomp : ((MeasurableEquiv.piCurry fun (_ : Fin m) (_ : Fin (N - 1)) ↦ ℝ) ∘
        (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e).symm) ∘
        (fun ω' (p : Fin m × Fin (N - 1)) ↦ Y p.1 p.2 ω') = fun ω' i j ↦ Y i j ω' := by
      funext ω' i j; rfl
    rw [← hcomp, ← AEMeasurable.map_map_of_aemeasurable hmp.measurable.aemeasurable
      (aemeasurable_pi_iff.mpr hp_meas), hmap_prod]
    exact hmp.map_eq
  exact hrow_indep.comp (fun _ z ↦ Real.exp (∑ j : Fin (N - 1), z j)) (fun _ ↦ by fun_prop)

/-- Joint distributional identity for the $m$-tuple of truncated product norms:
$(\|X_{1,N-1:1} \theta\|, \ldots, \|X_{m,N-1:1} \theta\|) \overset{d}{=}
(\exp(\sum_{j=1}^{N-1} Y_{1j}), \ldots, \exp(\sum_{j=1}^{N-1} Y_{mj}))$. -/
theorem identDistrib_truncProductMatrix_norms {m n N : ℕ} (hn : 1 ≤ n)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {Y : Fin m → Fin (N - 1) → Ω' → ℝ}
    (hX : IsSumProductModel P X) (hY : IsIIDLogChiSq n Q Y)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ unitSphere n) :
    IdentDistrib (fun ω (i : Fin m) ↦ ‖matVec (truncProductMatrix X i ω) θ‖)
      (fun ω' (i : Fin m) ↦ Real.exp (∑ j : Fin (N - 1), Y i j ω')) P Q := by
  let _ := hX.isProbabilityMeasure
  let _ := hY.isProbabilityMeasure
  have hmeasX (i : Fin m) : AEMeasurable (fun ω ↦ ‖matVec (truncProductMatrix X i ω) θ‖) P :=
    (continuous_norm.measurable.comp (measurable_matVec_left θ)).comp_aemeasurable
      (hX.aemeasurable_truncProductMatrix i)
  have hmeasY (i : Fin m) :
      AEMeasurable (fun ω' ↦ Real.exp (∑ j : Fin (N - 1), Y i j ω')) Q := by
    have hj : ∀ j : Fin (N - 1), AEMeasurable (Y i j) Q := fun j ↦ hY.aemeasurable i j
    fun_prop
  have hindX : iIndepFun (fun i ω ↦ ‖matVec (truncProductMatrix X i ω) θ‖) P :=
    hX.iIndepFun_truncProductMatrix.comp (fun _ A ↦ ‖matVec A θ‖)
      (fun _ ↦ continuous_norm.measurable.comp (measurable_matVec_left θ))
  have hindY : iIndepFun (fun i ω' ↦ Real.exp (∑ j : Fin (N - 1), Y i j ω')) Q :=
    iIndepFun_exp_sum_logChiSq hY
  refine ⟨aemeasurable_pi_iff.mpr hmeasX, aemeasurable_pi_iff.mpr hmeasY, ?_⟩
  rw [hindX.map_fun_eq_pi_map hmeasX, hindY.map_fun_eq_pi_map hmeasY]
  congr 1; funext i
  exact (lem_vector_norm_to_chi_sq hn hX hY hθ i).map_eq

/-- Unscaled REM log-partition distributional identity:
$\log\big(\frac{1}{m} \sum_{i=1}^m \|X_{i, N-1:1} \theta\|^2\big) \overset{d}{=}
\mathrm{remLogPartition}\, Y$. -/
theorem identDistrib_log_avg_sq_truncProductMatrix_remLogPartition {m n N : ℕ} (hn : 1 ≤ n)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {Y : Fin m → Fin (N - 1) → Ω' → ℝ}
    (hX : IsSumProductModel P X) (hY : IsIIDLogChiSq n Q Y)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ unitSphere n) :
    IdentDistrib
      (fun ω ↦ Real.log ((1 / (m : ℝ)) * ∑ i : Fin m, ‖matVec (truncProductMatrix X i ω) θ‖ ^ 2))
      (remLogPartition Y) P Q := by
  let g : (Fin m → ℝ) → ℝ := fun r ↦ Real.log ((1 / (m : ℝ)) * ∑ i : Fin m, r i ^ 2)
  have hg : Measurable g := by dsimp only [g]; fun_prop
  have hid := (identDistrib_truncProductMatrix_norms hn hX hY hθ).comp hg
  have hrhs : g ∘ (fun ω' (i : Fin m) ↦ Real.exp (∑ j : Fin (N - 1), Y i j ω')) =
      remLogPartition Y := by
    funext ω'
    simp only [g, Function.comp_apply, remLogPartition_def]
    congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sq, ← Real.exp_add, two_mul]
  rw [hrhs] at hid
  exact hid

/-- **Equation (`eq:REM:first:derivation`)**: for $1 \le n$ and $\theta \in \mathcal{S}^{n-1}$,
$\frac{1}{2N} \log\big(\frac{1}{m} \sum_{i=1}^m \|X_{i, N-1:1} \theta\|^2\big) \overset{d}{=}
\frac{1}{2N} \mathrm{remLogPartition}\, Y$. -/
theorem eq_REM_first_derivation {m n N : ℕ} (hn : 1 ≤ n)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {X : Fin m → Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {Y : Fin m → Fin (N - 1) → Ω' → ℝ}
    (hX : IsSumProductModel P X) (hY : IsIIDLogChiSq n Q Y)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ unitSphere n) :
    IdentDistrib
      (fun ω ↦ (1 / (2 * (N : ℝ))) *
        Real.log ((1 / (m : ℝ)) * ∑ i : Fin m, ‖matVec (truncProductMatrix X i ω) θ‖ ^ 2))
      (fun ω' ↦ (1 / (2 * (N : ℝ))) * remLogPartition Y ω') P Q :=
  (identDistrib_log_avg_sq_truncProductMatrix_remLogPartition hn hX hY hθ).comp
    (measurable_const_mul (1 / (2 * (N : ℝ))))

end Lemma3AndREMReduction

end Papers.arxiv_2607_04047
