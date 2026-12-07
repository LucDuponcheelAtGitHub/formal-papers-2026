module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenxuan Guo, Panos Toulis, Yuhao Wang,
   "Finite-sample Valid Permutation Inference under Multi-way Clustering", arXiv:2601.08610
   (v2), https://arxiv.org/abs/2601.08610. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_08610.DyadicTest
public import TauCeti.Probability.Distributions.Rademacher.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.FinCases

/-! # Pairwise Invariant Permutation Test and Canonical Projections
Canonical Moore–Penrose projection (Sec. 3.1, L300), Remark 2 (L316–318),
and Appendix B.2 (L1000–1024) of `arXiv:2601.08610v2` under
standard Lean axioms. -/

public section
namespace Papers.arxiv_2601_08610
open MeasureTheory Matrix ProbabilityTheory
open scoped Finset Matrix ProbabilityTheory

/-! ### 1. Pairwise Weights, Statistics, $p$-Value, and Confidence Region -/

/-- Pairwise weight $\omega(a, a') = \mathbf{1}\{a < a'\} + \frac{1}{2}\mathbf{1}\{a' = a\}$. -/
noncomputable def pairwiseWeight (a a' : ℝ) : ℝ :=
  if a < a' then 1 else if a' = a then 1 / 2 else 0
theorem pairwiseWeight_def (a a' : ℝ) :
    pairwiseWeight a a' = if a < a' then 1 else if a' = a then 1 / 2 else 0 := by rfl
@[simp, grind =] theorem pairwiseWeight_self (a : ℝ) : pairwiseWeight a a = 1 / 2 := by
  simp [pairwiseWeight]
theorem pairwiseWeight_nonneg (a a' : ℝ) : 0 ≤ pairwiseWeight a a' := by
  rw [pairwiseWeight_def]; split_ifs <;> norm_num
theorem pairwiseWeight_le_one (a a' : ℝ) : pairwiseWeight a a' ≤ 1 := by
  rw [pairwiseWeight_def]; split_ifs <;> norm_num
theorem pairwiseWeight_add_symm (a b : ℝ) : pairwiseWeight a b + pairwiseWeight b a = 1 := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp [pairwiseWeight, h, h.ne, h.not_gt]
  · simp [pairwiseWeight]; norm_num
  · simp [pairwiseWeight, h, h.ne, h.not_gt]
theorem measurable_pairwiseWeight : Measurable (fun p : ℝ × ℝ ↦ pairwiseWeight p.1 p.2) :=
  Measurable.ite (measurableSet_lt measurable_fst measurable_snd) measurable_const (Measurable.ite
    (measurableSet_eq_fun measurable_snd measurable_fst) measurable_const measurable_const)

/-- Pairwise randomization $p$-value $p_{\mathrm{pair}}$. -/
noncomputable def pairwiseIptPValue {N d r K : ℕ} (D : Matrix (Fin N) (Fin d) ℝ)
    (V : Fin K → Matrix (Fin N) (Fin r) ℝ) (P : Fin K → Matrix (Fin N) (Fin N) ℝ)
    (y : Fin N → ℝ) : ℝ := (1 + ∑ k : Fin K, pairwiseWeight (partiallingStat D (V k) y)
  (partiallingStat (P k * D) (V k) y)) / ((K + 1 : ℕ) : ℝ)

section VecPValue
variable {N d r K : ℕ} (D : Matrix (Fin N) (Fin d) ℝ) (V : Fin K → Matrix (Fin N) (Fin r) ℝ)
  (P : Fin K → Matrix (Fin N) (Fin N) ℝ) (y : Fin N → ℝ)
theorem pairwiseIptPValue_def : pairwiseIptPValue D V P y = (1 + ∑ k : Fin K, pairwiseWeight
  (partiallingStat D (V k) y) (partiallingStat (P k * D) (V k) y)) / ((K + 1 : ℕ) : ℝ) := by rfl
theorem pairwiseIptPValue_nonneg : 0 ≤ pairwiseIptPValue D V P y := div_nonneg (add_nonneg
  zero_le_one (Finset.sum_nonneg fun _ _ ↦ pairwiseWeight_nonneg _ _)) (by positivity)
theorem pairwiseIptPValue_le_one : pairwiseIptPValue D V P y ≤ 1 := by
  have h : ∑ k : Fin K, pairwiseWeight (partiallingStat D (V k) y)
      (partiallingStat (P k * D) (V k) y) ≤ K :=
    (Finset.sum_le_sum fun _ _ ↦ pairwiseWeight_le_one _ _).trans (by simp)
  rw [pairwiseIptPValue_def, div_le_one (by positivity : (0 : ℝ) < ((K + 1 : ℕ) : ℝ))]
  push_cast; linarith
/-- Shifted pairwise $p$-value $p_{\mathrm{pair}}(b)$ for testing $H_0^b : \beta = b$. -/
noncomputable def pairwiseIptPValueAt (b : Fin d → ℝ) : ℝ :=
  pairwiseIptPValue D V P (y - D.mulVec b)
theorem pairwiseIptPValueAt_def (b : Fin d → ℝ) :
    pairwiseIptPValueAt D V P y b = pairwiseIptPValue D V P (y - D.mulVec b) := by rfl
@[simp, grind =] theorem pairwiseIptPValueAt_zero :
    pairwiseIptPValueAt D V P y 0 = pairwiseIptPValue D V P y := by simp [pairwiseIptPValueAt_def]
/-- Half-level $(1 - \alpha)$ confidence region $\{b : \alpha / 2 < p_{\mathrm{pair}}(b)\}$. -/
def pairwiseIptConfidenceRegion (α : ℝ) : Set (Fin d → ℝ) :=
  {b | α / 2 < pairwiseIptPValueAt D V P y b}
theorem pairwiseIptConfidenceRegion_def (α : ℝ) :
    pairwiseIptConfidenceRegion D V P y α = {b | α / 2 < pairwiseIptPValueAt D V P y b} := by rfl
@[simp, grind =] theorem mem_pairwiseIptConfidenceRegion_iff (α : ℝ) (b : Fin d → ℝ) :
    b ∈ pairwiseIptConfidenceRegion D V P y α ↔ α / 2 < pairwiseIptPValueAt D V P y b := Iff.rfl
end VecPValue

/-- Specialization of `pairwiseIptPValue` to scalar treatment $d = 1$ (lines 1005–1009). -/
theorem pairwiseIptPValue_fin_one {N r K : ℕ} (D : Matrix (Fin N) (Fin 1) ℝ)
    (V : Fin K → Matrix (Fin N) (Fin r) ℝ) (P : Fin K → Matrix (Fin N) (Fin N) ℝ)
    (y : Fin N → ℝ) : pairwiseIptPValue D V P y = (1 + ∑ k : Fin K, pairwiseWeight
      |dotProduct ((V k)ᵀ.mulVec fun i ↦ D i 0) ((V k)ᵀ.mulVec y)|
      |dotProduct ((V k)ᵀ.mulVec fun i ↦ (P k * D) i 0) ((V k)ᵀ.mulVec y)|) /
      ((K + 1 : ℕ) : ℝ) := by simp only [pairwiseIptPValue_def, partiallingStat_fin_one]

/-- Projection-matrix partialling-out statistic $\|D^\top Q y\|_2$. -/
noncomputable def pairwiseProjStat {N d : ℕ} (D : Matrix (Fin N) (Fin d) ℝ)
    (Q : Matrix (Fin N) (Fin N) ℝ) (y : Fin N → ℝ) : ℝ :=
  Real.sqrt (∑ m : Fin d, ((Dᵀ * Q).mulVec y m) ^ 2)
theorem pairwiseProjStat_def {N d : ℕ} (D : Matrix (Fin N) (Fin d) ℝ) (Q : Matrix (Fin N) (Fin N) ℝ)
    (y : Fin N → ℝ) : pairwiseProjStat D Q y = Real.sqrt (∑ m : Fin d, ((Dᵀ * Q).mulVec y m) ^ 2) :=
  by rfl
theorem pairwiseProjStat_nonneg {N d : ℕ} (D : Matrix (Fin N) (Fin d) ℝ) (Q : Matrix (Fin N)
    (Fin N) ℝ) (y : Fin N → ℝ) : 0 ≤ pairwiseProjStat D Q y := Real.sqrt_nonneg _
theorem pairwiseProjStat_mul_transpose_eq_partiallingStat {N d r : ℕ}
    (D : Matrix (Fin N) (Fin d) ℝ) (V : Matrix (Fin N) (Fin r) ℝ) (y : Fin N → ℝ) :
    pairwiseProjStat D (V * Vᵀ) y = partiallingStat D V y := by
  rw [pairwiseProjStat_def, partiallingStat_def, Matrix.mul_assoc]
theorem measurable_pairwiseProjStat {N d : ℕ} (D : Matrix (Fin N) (Fin d) ℝ)
    (Q : Matrix (Fin N) (Fin N) ℝ) : Measurable (pairwiseProjStat D Q) := by
  unfold pairwiseProjStat; refine Real.continuous_sqrt.measurable.comp (Finset.measurable_sum
    Finset.univ fun m _ ↦ (continuous_pow 2).measurable.comp ?_)
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)

/-- Projection-matrix pairwise $p$-value using projection matrices `Q : Fin K → Matrix`. -/
noncomputable def pairwiseIptPValueProj {N d K : ℕ} (D : Matrix (Fin N) (Fin d) ℝ)
    (Q P : Fin K → Matrix (Fin N) (Fin N) ℝ) (y : Fin N → ℝ) : ℝ :=
  (1 + ∑ k : Fin K, pairwiseWeight (pairwiseProjStat D (Q k) y)
    (pairwiseProjStat (P k * D) (Q k) y)) / ((K + 1 : ℕ) : ℝ)

section ProjPValue
variable {N d K : ℕ} (D : Matrix (Fin N) (Fin d) ℝ) (Q P : Fin K → Matrix (Fin N) (Fin N) ℝ)
  (y : Fin N → ℝ)
theorem pairwiseIptPValueProj_def : pairwiseIptPValueProj D Q P y = (1 + ∑ k : Fin K,
    pairwiseWeight (pairwiseProjStat D (Q k) y) (pairwiseProjStat (P k * D) (Q k) y)) /
    ((K + 1 : ℕ) : ℝ) := by rfl
/-- Shifted projection-matrix pairwise $p$-value $p_{\mathrm{pair}}^{\mathrm{proj}}(b)$. -/
noncomputable def pairwiseIptPValueProjAt (b : Fin d → ℝ) : ℝ :=
  pairwiseIptPValueProj D Q P (y - D.mulVec b)
theorem pairwiseIptPValueProjAt_def (b : Fin d → ℝ) :
    pairwiseIptPValueProjAt D Q P y b = pairwiseIptPValueProj D Q P (y - D.mulVec b) := by rfl
@[simp, grind =] theorem pairwiseIptPValueProjAt_zero : pairwiseIptPValueProjAt D Q P y 0 =
    pairwiseIptPValueProj D Q P y := by simp [pairwiseIptPValueProjAt_def]
/-- Half-level confidence region for `pairwiseIptPValueProjAt`. -/
def pairwiseIptConfidenceRegionProj (α : ℝ) : Set (Fin d → ℝ) :=
  {b | α / 2 < pairwiseIptPValueProjAt D Q P y b}
theorem pairwiseIptConfidenceRegionProj_def (α : ℝ) : pairwiseIptConfidenceRegionProj D Q P y α =
    {b | α / 2 < pairwiseIptPValueProjAt D Q P y b} := by rfl
@[simp, grind =] theorem mem_pairwiseIptConfidenceRegionProj_iff (α : ℝ) (b : Fin d → ℝ) : b ∈
    pairwiseIptConfidenceRegionProj D Q P y α ↔ α / 2 < pairwiseIptPValueProjAt D Q P y b := Iff.rfl
end ProjPValue

theorem pairwiseIptPValueProj_eq_pairwiseIptPValue {N d r K : ℕ} (D : Matrix (Fin N) (Fin d) ℝ)
    (V : Fin K → Matrix (Fin N) (Fin r) ℝ) (Q P : Fin K → Matrix (Fin N) (Fin N) ℝ)
    (y : Fin N → ℝ) (hQ : ∀ k : Fin K, Q k = V k * (V k)ᵀ) :
    pairwiseIptPValueProj D Q P y = pairwiseIptPValue D V P y := by
  simp only [pairwiseIptPValueProj_def, pairwiseIptPValue_def]
  congr 1; simp_rw [hQ, pairwiseProjStat_mul_transpose_eq_partiallingStat]

/-! ### 2. Canonical Partialling-Out Projection and Equivariance -/

section CanonicalProj
variable {N p : ℕ} (X X_perm : Matrix (Fin N) (Fin p) ℝ)
/-- Nuisance subspace $\mathrm{span}(\mathrm{col}(X) \cup \mathrm{col}(X_{\mathrm{perm}}))$. -/
def nuisanceSubspace : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := Submodule.span ℝ (Set.range
  (Sum.elim (fun l : Fin p ↦ (WithLp.equiv 2 (Fin N → ℝ)).symm fun i ↦ X i l)
    (fun l : Fin p ↦ (WithLp.equiv 2 (Fin N → ℝ)).symm fun i ↦ X_perm i l)))
theorem nuisanceSubspace_def : nuisanceSubspace X X_perm = Submodule.span ℝ (Set.range (Sum.elim
    (fun l : Fin p ↦ (WithLp.equiv 2 (Fin N → ℝ)).symm fun i ↦ X i l)
    (fun l : Fin p ↦ (WithLp.equiv 2 (Fin N → ℝ)).symm fun i ↦ X_perm i l))) := by rfl
/-- Canonical Moore–Penrose projection $I_N - \mathbf{X}_k(\mathbf{X}_k^\top \mathbf{X}_k)^+
\mathbf{X}_k^\top$ (Sec. 3.1, L300). -/
noncomputable def canonicalPartiallingProj : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.toEuclideanLin.symm ((nuisanceSubspace X X_perm)ᗮ.starProjection.toLinearMap)
theorem canonicalPartiallingProj_def : canonicalPartiallingProj X X_perm =
    Matrix.toEuclideanLin.symm ((nuisanceSubspace X X_perm)ᗮ.starProjection.toLinearMap) := by rfl
theorem canonicalPartiallingProj_mulVec (v : Fin N → ℝ) :
    (canonicalPartiallingProj X X_perm).mulVec v = ((nuisanceSubspace X X_perm)ᗮ.starProjection
      ((WithLp.equiv 2 (Fin N → ℝ)).symm v)).ofLp := by
  simpa only [canonicalPartiallingProj_def, Matrix.toLpLin_apply, ContinuousLinearMap.coe_coe,
    WithLp.equiv_symm_apply, WithLp.ofLp_toLp] using congrArg
    (fun f : _ →ₗ[ℝ] _ ↦ (f ((WithLp.equiv 2 (Fin N → ℝ)).symm v)).ofLp)
    (Matrix.toEuclideanLin.apply_symm_apply
      ((nuisanceSubspace X X_perm)ᗮ.starProjection.toLinearMap))
theorem canonicalPartiallingProj_transpose :
    (canonicalPartiallingProj X X_perm)ᵀ = canonicalPartiallingProj X X_perm := by
  apply Matrix.toEuclideanLin.injective
  have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (canonicalPartiallingProj X X_perm)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
  rw [hadj, canonicalPartiallingProj_def, Matrix.toEuclideanLin.apply_symm_apply]
  refine LinearMap.ext fun x ↦ ?_
  simpa [ContinuousLinearMap.adjoint_toLinearMap] using congrArg
    (fun f : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) ↦ f x)
    (isSelfAdjoint_starProjection (nuisanceSubspace X X_perm)ᗮ).adjoint_eq
theorem canonicalPartiallingProj_mul_self : canonicalPartiallingProj X X_perm *
    canonicalPartiallingProj X X_perm = canonicalPartiallingProj X X_perm := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul, canonicalPartiallingProj_def, Matrix.toEuclideanLin.apply_symm_apply]
  ext x i; exact congrArg (fun y : EuclideanSpace ℝ (Fin N) ↦ y.ofLp i) (congrArg
    (fun f : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) ↦ f x)
    (nuisanceSubspace X X_perm)ᗮ.isIdempotentElem_starProjection.eq)
private lemma mulVec_eq_zero_of_mem_nuisance {v : Fin N → ℝ}
    (hv : (WithLp.equiv 2 (Fin N → ℝ)).symm v ∈ nuisanceSubspace X X_perm) :
    (canonicalPartiallingProj X X_perm).mulVec v = 0 := by
  rw [canonicalPartiallingProj_mulVec, (Submodule.starProjection_apply_eq_zero_iff _).mpr
    (Submodule.le_orthogonal_orthogonal _ hv)]; rfl
theorem canonicalPartiallingProj_mul_left : canonicalPartiallingProj X X_perm * X = 0 := by
  ext i l; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun
    (mulVec_eq_zero_of_mem_nuisance X X_perm (Submodule.subset_span ⟨Sum.inl l, rfl⟩)) i
theorem canonicalPartiallingProj_mul_right : canonicalPartiallingProj X X_perm * X_perm = 0 := by
  ext i l; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun
    (mulVec_eq_zero_of_mem_nuisance X X_perm (Submodule.subset_span ⟨Sum.inr l, rfl⟩)) i
end CanonicalProj

private noncomputable def orthMatrixEquiv {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (h1 : Pᵀ * P = 1) (h2 : P * Pᵀ = 1) :
    EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearEquiv.isometryOfInner (LinearEquiv.ofLinearMap (Matrix.toEuclideanLin Pᵀ)
    (Matrix.toEuclideanLin P) (by rw [← Matrix.toLpLin_mul, h1, Matrix.toLpLin_one])
    (by rw [← Matrix.toLpLin_mul, h2, Matrix.toLpLin_one])) fun x y ↦ by
    have hdot : dotProduct (Pᵀ.mulVec x.ofLp) (Pᵀ.mulVec y.ofLp) = dotProduct x.ofLp y.ofLp := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, h2,
        Matrix.one_mulVec]
    simpa only [LinearEquiv.coe_ofLinearMap, Matrix.toLpLin_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using hdot

/-- Equivariance $P^\top \Pi(X, P X) P = \Pi(X, P^\top X)$ under any orthogonal `P`. -/
theorem canonicalPartiallingProj_equivariant {N p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ)
    {P : Matrix (Fin N) (Fin N) ℝ} (h1 : Pᵀ * P = 1) (h2 : P * Pᵀ = 1) :
    Pᵀ * canonicalPartiallingProj X (P * X) * P = canonicalPartiallingProj X (Pᵀ * X) := by
  let f := orthMatrixEquiv P h1 h2
  have hP : ∀ (M : Matrix (Fin N) (Fin p) ℝ) l,
      f ((WithLp.equiv 2 (Fin N → ℝ)).symm fun r ↦ M r l) =
        (WithLp.equiv 2 (Fin N → ℝ)).symm fun r ↦ (Pᵀ * M) r l := fun M l ↦ by
    ext i; simp [f, orthMatrixEquiv, Matrix.toLpLin_apply, Matrix.mul_apply, Matrix.mulVec,
      dotProduct]
  have hcol : Pᵀ * (P * X) = X := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have horth : (nuisanceSubspace X (P * X))ᗮ.map (f.toLinearEquiv : _ →ₗ[ℝ] _) =
      (nuisanceSubspace X (Pᵀ * X))ᗮ := by
    rw [Submodule.map_orthogonal_equiv, nuisanceSubspace_def, nuisanceSubspace_def,
      Submodule.map_span]
    congr 2; ext v; simp only [Set.mem_image, Set.mem_range, Sum.exists, Sum.elim_inl,
      Sum.elim_inr]
    exact ⟨by rintro ⟨w, ⟨l, rfl⟩ | ⟨l, rfl⟩, rfl⟩; exacts [Or.inr ⟨l, (hP X l).symm⟩,
        Or.inl ⟨l, by simpa [hcol] using (hP (P * X) l).symm⟩],
      by rintro (⟨l, rfl⟩ | ⟨l, rfl⟩); exacts [⟨_, Or.inr ⟨l, rfl⟩,
        by simpa [hcol] using hP (P * X) l⟩, ⟨_, Or.inl ⟨l, rfl⟩, hP X l⟩]⟩
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul, Matrix.toLpLin_mul, canonicalPartiallingProj_def,
    canonicalPartiallingProj_def, Matrix.toEuclideanLin.apply_symm_apply,
    Matrix.toEuclideanLin.apply_symm_apply]
  ext x i
  have hstar : (nuisanceSubspace X (Pᵀ * X))ᗮ.starProjection x =
      f ((nuisanceSubspace X (P * X))ᗮ.starProjection (f.symm x)) := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (horth ▸ ⟨_, Submodule.starProjection_apply_mem _ _, rfl⟩) fun w hw ↦ ?_
    rw [← horth] at hw; rcases hw with ⟨u, hu, rfl⟩
    rw [show x - f ((nuisanceSubspace X (P * X))ᗮ.starProjection (f.symm x)) =
      f (f.symm x - (nuisanceSubspace X (P * X))ᗮ.starProjection (f.symm x)) by simp [map_sub]]
    exact (f.inner_map_map _ u).symm ▸ Submodule.starProjection_inner_eq_zero (f.symm x) u hu
  exact congrArg (fun z : EuclideanSpace ℝ (Fin N) ↦ z.ofLp i) hstar.symm

/-- Uniqueness: when `IsPartiallingOutMatrix X X_perm V` and `r + finrank(W) = N`, `V * Vᵀ =
canonicalPartiallingProj X X_perm`. -/
theorem proj_eq_canonicalPartiallingProj_of_fullRank {N p r : ℕ}
    {X X_perm : Matrix (Fin N) (Fin p) ℝ} {V : Matrix (Fin N) (Fin r) ℝ}
    (hV : IsPartiallingOutMatrix X X_perm V)
    (hr : r + Module.finrank ℝ (nuisanceSubspace X X_perm) = N) :
    V * Vᵀ = canonicalPartiallingProj X X_perm := by
  let W := nuisanceSubspace X X_perm
  let T := Matrix.toEuclideanLin V; let Tt := Matrix.toEuclideanLin Vᵀ
  have hadj : ∀ a b, inner ℝ a (T b) = inner ℝ (Tt a) b := fun a b ↦ by
    have h := congrArg (fun f : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) ↦
      inner ℝ (f a) b) (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint V)
    exact (LinearMap.adjoint_inner_left T b a).symm.trans h.symm
  have hTtT : Tt.comp T = LinearMap.id := by
    rw [← Matrix.toLpLin_mul, hV.transpose_mul_self, Matrix.toLpLin_one]
  have hT_inj : Function.Injective T := fun a b hab ↦ by
    simpa only [← LinearMap.comp_apply, hTtT, LinearMap.id_apply] using congrArg Tt hab
  have hker_le : W ≤ LinearMap.ker Tt := by
    dsimp only [W]; rw [nuisanceSubspace_def, Submodule.span_le]
    intro v hv; simp only [Set.mem_range, Sum.exists, Sum.elim_inl, Sum.elim_inr] at hv
    rcases hv with ⟨l, rfl⟩ | ⟨l, rfl⟩
    · ext j; simpa [Tt, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.transpose_apply] using congrFun (congrFun hV.transpose_mul_left j) l
    · ext j; simpa [Tt, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.transpose_apply] using congrFun (congrFun hV.transpose_mul_right j) l
  have hrange_eq : LinearMap.range T = Wᗮ := Submodule.eq_of_le_of_finrank_eq
    (fun _ ⟨u, hu⟩ ↦ hu ▸ (Submodule.mem_orthogonal _ _).mpr fun w hw ↦ by
      rw [hadj w u, hker_le hw, inner_zero_left]) (by
    have hsum := W.finrank_add_finrank_orthogonal; dsimp only [W] at hsum ⊢
    rw [finrank_euclideanSpace_fin] at hsum
    rw [LinearMap.finrank_range_of_inj hT_inj, finrank_euclideanSpace_fin]; omega)
  apply Matrix.toEuclideanLin.injective; ext x i
  have hproj : T (Tt x) = Wᗮ.starProjection x := by
    refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hrange_eq ▸ ⟨Tt x, rfl⟩)
      fun w hw ↦ ?_).symm
    rw [← hrange_eq] at hw; rcases hw with ⟨u, rfl⟩
    rw [hadj _ u, map_sub, show Tt (T (Tt x)) = Tt x from
      by simpa only [LinearMap.comp_apply, LinearMap.id_apply] using congrArg (· (Tt x)) hTtT,
      sub_self, inner_zero_left]
  have hL : (Matrix.toEuclideanLin (V * Vᵀ) x).ofLp i = (T (Tt x)).ofLp i := by
    rw [Matrix.toLpLin_mul]; rfl
  have hR : (Matrix.toEuclideanLin (canonicalPartiallingProj X X_perm) x).ofLp i =
      (Wᗮ.starProjection x).ofLp i := by simp [canonicalPartiallingProj_def, W]
  rw [hL, hR, hproj]

theorem proj_eq_canonicalPartiallingProj_of_two_mul_rank {N p r : ℕ}
    {X X_perm : Matrix (Fin N) (Fin p) ℝ} {V : Matrix (Fin N) (Fin r) ℝ}
    (hV : IsPartiallingOutMatrix X X_perm V) (hr : r + 2 * p = N)
    (hdim : Module.finrank ℝ (nuisanceSubspace X X_perm) = 2 * p) :
    V * Vᵀ = canonicalPartiallingProj X X_perm :=
  proj_eq_canonicalPartiallingProj_of_fullRank hV (by rw [hdim, hr])

/-! ### 3. Guan (2024) Deterministic $2\alpha$ Bound and Finite-Sample Validity -/

/-- Deterministic Guan (2024) $2\alpha$ bound: level-$\alpha$ rejections have size $\le
2\alpha(K + 1)$. -/
theorem card_pairwise_le_two_mul {K : ℕ} (A A' : Fin (K + 1) → Fin K → ℝ)
    (diff : Fin (K + 1) → Fin (K + 1) → Fin (K + 1)) (inv : Equiv.Perm (Fin K))
    (h_inv_inv : ∀ k, inv (inv k) = k) (h_bij : ∀ r, Function.Bijective (diff r))
    (h_diag : ∀ r, diff r r = 0)
    (h_anti : ∀ r s (k : Fin K), diff r s = k.succ → diff s r = (inv k).succ)
    (h_swap : ∀ r s (k : Fin K), diff r s = k.succ → A' r k = A s (inv k)) {α : ℝ} (hα : 0 ≤ α) :
    ((Finset.univ.filter fun r : Fin (K + 1) ↦
      (1 + ∑ k : Fin K, pairwiseWeight (A r k) (A' r k)) / ((K + 1 : ℕ) : ℝ) ≤ α).card : ℝ) ≤
      2 * α * ((K + 1 : ℕ) : ℝ) := by
  let S := Finset.univ.filter fun r : Fin (K + 1) ↦
    (1 + ∑ k : Fin K, pairwiseWeight (A r k) (A' r k)) / ((K + 1 : ℕ) : ℝ) ≤ α
  change (S.card : ℝ) ≤ 2 * α * ((K + 1 : ℕ) : ℝ)
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Finset.card_empty, Nat.cast_zero]; positivity
  let e : Fin (K + 1) → Equiv.Perm (Fin (K + 1)) := fun r ↦ Equiv.ofBijective (diff r) (h_bij r)
  let F : Fin (K + 1) → Fin (K + 1) → ℝ := fun r s ↦
    if h : diff r s = 0 then 0 else pairwiseWeight (A r ((diff r s).pred h))
      (A' r ((diff r s).pred h))
  have hF_diag : ∀ r, F r r = 0 := fun r ↦ by simp [F, h_diag r]
  have hF_anti : ∀ r s, r ≠ s → F r s + F s r = 1 := fun r s hrs ↦ by
    have hrs0 : diff r s ≠ 0 := fun h0 ↦ hrs ((h_bij r).1 ((h_diag r).trans h0.symm))
    have hsr0 : diff s r ≠ 0 := fun h0 ↦ hrs.symm ((h_bij s).1 ((h_diag s).trans h0.symm))
    let k := (diff r s).pred hrs0; have hk : diff r s = k.succ := (Fin.succ_pred _ hrs0).symm
    have hsr := h_anti r s k hk; have hsw := h_swap s r (inv k) hsr; rw [h_inv_inv k] at hsw
    have hp : (diff s r).pred hsr0 = inv k := Fin.succ_injective _ (by rw [Fin.succ_pred, hsr])
    rw [show F r s = pairwiseWeight (A r k) (A s (inv k)) by dsimp only [F]; rw [dite_eq_right hrs0,
        h_swap r s k hk], show F s r = pairwiseWeight (A s (inv k)) (A r k) by
        dsimp only [F]; rw [dite_eq_right hsr0, hp, hsw], pairwiseWeight_add_symm]
  have hrow : ∀ r, ∑ s ∈ S, F r s ≤ ∑ k : Fin K, pairwiseWeight (A r k) (A' r k) := fun r ↦
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun s _ _ ↦ by
      dsimp only [F]; split_ifs; exacts [le_rfl, pairwiseWeight_nonneg _ _]).trans_eq (by
      rw [← Equiv.sum_comp (e r).symm (fun s ↦ F r s), Fin.sum_univ_succ]
      have hd0 : diff r ((e r).symm 0) = 0 := (e r).apply_symm_apply 0
      rw [show F r ((e r).symm 0) = 0 by simp [F, hd0], zero_add]
      exact Finset.sum_congr rfl fun k _ ↦ by
        have hdk : diff r ((e r).symm k.succ) = k.succ := (e r).apply_symm_apply k.succ
        simp [F, hdk, Fin.succ_ne_zero])
  have hsum_le : (S.card : ℝ) + ∑ r ∈ S, ∑ s ∈ S, F r s ≤
      (S.card : ℝ) * ((K + 1 : ℕ) : ℝ) * α := calc
    (S.card : ℝ) + ∑ r ∈ S, ∑ s ∈ S, F r s ≤
        ∑ r ∈ S, (1 + ∑ k : Fin K, pairwiseWeight (A r k) (A' r k)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact add_le_add_right (Finset.sum_le_sum fun r _ ↦ hrow r) _
    _ ≤ ∑ _r ∈ S, α * ((K + 1 : ℕ) : ℝ) := Finset.sum_le_sum fun r hr ↦
      (div_le_iff₀ (by positivity : (0 : ℝ) < ((K + 1 : ℕ) : ℝ))).mp (Finset.mem_filter.mp hr).2
    _ = (S.card : ℝ) * ((K + 1 : ℕ) : ℝ) * α := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hsym : 2 * ∑ r ∈ S, ∑ s ∈ S, F r s = (S.card : ℝ) * ((S.card : ℝ) - 1) := by
    have h2 : 2 * ∑ r ∈ S, ∑ s ∈ S, F r s =
        ∑ r ∈ S, ∑ s ∈ S, (if r = s then (0 : ℝ) else 1) := by
      rw [two_mul, show (∑ r ∈ S, ∑ s ∈ S, F r s) + ∑ r ∈ S, ∑ s ∈ S, F r s =
        ∑ r ∈ S, ∑ s ∈ S, (F r s + F s r) from by
        conv_lhs => rhs; rw [Finset.sum_comm]
        simp_rw [← Finset.sum_add_distrib]]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
        by_cases hrs : r = s <;> simp [hrs, hF_diag, hF_anti]
    rw [h2, ← nsmul_eq_mul, ← Finset.sum_const]; refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [← Finset.add_sum_erase _ _ hr, ite_eq_left rfl, zero_add, Finset.sum_congr rfl
      fun s hs ↦ ite_eq_right (Finset.ne_of_mem_erase hs).symm, Finset.sum_const, nsmul_eq_mul,
      mul_one, Finset.card_erase_of_mem hr, Nat.cast_sub hS.card_pos, Nat.cast_one]
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos; nlinarith

/-- Permutation matrix associated with an index permutation `g : Equiv.Perm (Fin N)`. -/
def idxPermMat {N : ℕ} (g : Equiv.Perm (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun r s ↦ if s = g r then 1 else 0
@[simp, grind =] theorem idxPermMat_mulVec {N : ℕ} (g : Equiv.Perm (Fin N)) (v : Fin N → ℝ) :
    (idxPermMat g).mulVec v = fun r ↦ v (g r) := by
  ext r; simp [idxPermMat, Matrix.mulVec, dotProduct]
private lemma idxPermMat_trans {N : ℕ} (g₁ g₂ : Equiv.Perm (Fin N)) :
    idxPermMat (g₁.trans g₂) = idxPermMat g₁ * idxPermMat g₂ := by
  ext r s; simp only [idxPermMat, Matrix.of_apply, Matrix.mul_apply, Equiv.trans_apply]
  rw [Finset.sum_eq_single (g₁ r) (fun t _ ht ↦ by simp [ht]) (by simp)]; simp; rfl
private def liftFinSuccPerm {K : ℕ} (inv : Equiv.Perm (Fin K)) : Equiv.Perm (Fin (K + 1)) where
  toFun := Fin.cases 0 (fun k ↦ (inv k).succ)
  invFun := Fin.cases 0 (fun k ↦ (inv.symm k).succ)
  left_inv x := by cases x using Fin.cases with | zero => rfl | succ k => simp
  right_inv x := by cases x using Fin.cases with | zero => rfl | succ k => simp
private lemma measurable_pairwiseIptPValueProj {N d K : ℕ} (D : Matrix (Fin N) (Fin d) ℝ)
    (Q P : Fin K → Matrix (Fin N) (Fin N) ℝ) : Measurable (pairwiseIptPValueProj D Q P) :=
  (measurable_const.add (Finset.measurable_sum Finset.univ fun k _ ↦ measurable_pairwiseWeight.comp
    ((measurable_pairwiseProjStat D (Q k)).prodMk
      (measurable_pairwiseProjStat (P k * D) (Q k))))).div_const _

/-- Super-uniformity ($\le 2\alpha$) of `pairwiseIptPValueProj` for an indexed group family. -/
theorem measureReal_indexGroupPairwisePValue_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {N d K : ℕ}
    (D : Matrix (Fin N) (Fin d) ℝ) {g : Fin (K + 1) → Equiv.Perm (Fin N)}
    {τ : Fin (K + 1) → Equiv.Perm (Fin (K + 1))}
    (h_mul : ∀ r s : Fin (K + 1), ∀ i : Fin N, g (τ r s) i = g r (g s i))
    (hτ0 : ∀ r, τ r 0 = r) {inv : Equiv.Perm (Fin K)} (h_inv_inv : ∀ k, inv (inv k) = k)
    (h_inv_cancel : ∀ r s (k : Fin K), τ s k.succ = r ↔ s = τ r (inv k).succ)
    {Q : Fin K → Matrix (Fin N) (Fin N) ℝ}
    (h_eqv : ∀ k, (idxPermMat (g k.succ))ᵀ * Q k * idxPermMat (g k.succ) = Q (inv k))
    {ε : Ω → Fin N → ℝ} (hε_meas : Measurable ε)
    (hε_inv : ∀ k, Measure.map (fun ω i ↦ ε ω (g k i)) μ = Measure.map ε μ)
    {α : ℝ} (hα : 0 ≤ α) :
    μ.real {ω | pairwiseIptPValueProj D Q (fun k ↦ idxPermMat (g k.succ)) (ε ω) ≤ α} ≤ 2 * α := by
  let P : Fin K → Matrix (Fin N) (Fin N) ℝ := fun k ↦ idxPermMat (g k.succ)
  let pvalFn : (Fin N → ℝ) → ℝ := fun v ↦ pairwiseIptPValueProj D Q P v
  have hpval_meas : Measurable pvalFn := measurable_pairwiseIptPValueProj D Q P
  have hact : ∀ r : Fin (K + 1), Measurable (fun v : Fin N → ℝ ↦ fun i ↦ v (g r i)) :=
    fun r ↦ Measurable.of_eval fun i ↦ measurable_pi_apply (g r i)
  have hE : MeasurableSet {v | pvalFn v ≤ α} := hpval_meas measurableSet_Iic
  have hmr : ∀ r, MeasurableSet {ω | pvalFn (fun i ↦ ε ω (g r i)) ≤ α} :=
    fun r ↦ (hpval_meas.comp ((hact r).comp hε_meas)) measurableSet_Iic
  have hint : ∀ r, Integrable (Set.indicator {ω | pvalFn (fun i ↦ ε ω (g r i)) ≤ α}
      (1 : Ω → ℝ)) μ := fun r ↦ (integrable_const (1 : ℝ)).indicator (hmr r)
  have h_sum_int : ((K + 1 : ℕ) : ℝ) * μ.real {ω | pvalFn (ε ω) ≤ α} = ∫ ω, (∑ r : Fin (K + 1),
      Set.indicator {ω | pvalFn (fun i ↦ ε ω (g r i)) ≤ α} (1 : Ω → ℝ) ω) ∂μ := by
    rw [integral_finsetSum Finset.univ fun r _ ↦ hint r]
    have h_each : ∀ r, μ.real {ω | pvalFn (fun i ↦ ε ω (g r i)) ≤ α} =
        μ.real {ω | pvalFn (ε ω) ≤ α} := fun r ↦ by
      have hcomp : Measure.map ((fun v : Fin N → ℝ ↦ fun i ↦ v (g r i)) ∘ ε) μ =
          Measure.map ε μ := hε_inv r
      have hmap := congrArg (fun ν : Measure (Fin N → ℝ) ↦ (ν {v | pvalFn v ≤ α}).toReal) hcomp
      rwa [Measure.map_apply ((hact r).comp hε_meas) hE, Measure.map_apply hε_meas hE] at hmap
    simp [fun r ↦ (integral_indicator_one (hmr r)).trans (h_each r)]
  let liftInv := liftFinSuccPerm inv
  let diff : Fin (K + 1) → Fin (K + 1) → Fin (K + 1) := fun r s ↦ liftInv ((τ r).symm s)
  have hs_eq : ∀ r s (k : Fin K), diff r s = k.succ → s = τ r (inv k).succ := fun r s k hk ↦ by
    have h1 : liftInv.symm k.succ = (τ r).symm s := by rw [← hk, liftInv.symm_apply_apply]
    simpa [liftInv, liftFinSuccPerm, inv.symm_apply_eq.mpr (h_inv_inv k).symm] using
      (congrArg (τ r) h1).symm
  have h_det : ∀ v : Fin N → ℝ, ((Finset.univ.filter fun r : Fin (K + 1) ↦
      pvalFn (fun i ↦ v (g r i)) ≤ α).card : ℝ) ≤ 2 * α * ((K + 1 : ℕ) : ℝ) := fun v ↦ by
    let A : Fin (K + 1) → Fin K → ℝ := fun r k ↦ pairwiseProjStat D (Q k) (fun i ↦ v (g r i))
    let A' : Fin (K + 1) → Fin K → ℝ :=
      fun r k ↦ pairwiseProjStat (P k * D) (Q k) (fun i ↦ v (g r i))
    have h_swap : ∀ r s (k : Fin K), diff r s = k.succ → A' r k = A s (inv k) := fun r s k hk ↦ by
      have hg : g r = (g k.succ).trans (g s) := Equiv.ext fun i ↦ by
        rw [Equiv.trans_apply, ← h_mul s k.succ i, (h_inv_cancel r s k).mpr (hs_eq r s k hk)]
      have hmat : Dᵀ * (P k)ᵀ * Q k * (idxPermMat (g k.succ) * idxPermMat (g s)) =
          Dᵀ * Q (inv k) * idxPermMat (g s) := calc
        Dᵀ * (P k)ᵀ * Q k * (idxPermMat (g k.succ) * idxPermMat (g s))
            = Dᵀ * ((idxPermMat (g k.succ))ᵀ * Q k * idxPermMat (g k.succ)) *
                idxPermMat (g s) := by simp only [P, Matrix.mul_assoc]
          _ = Dᵀ * Q (inv k) * idxPermMat (g s) := by rw [h_eqv k]
      have hvec : ((P k * D)ᵀ * Q k).mulVec (fun i ↦ v (g r i)) =
          (Dᵀ * Q (inv k)).mulVec (fun i ↦ v (g s i)) := by
        rw [← idxPermMat_mulVec, ← idxPermMat_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          Matrix.transpose_mul, hg, idxPermMat_trans, hmat]
      simp only [A', A, pairwiseProjStat_def, hvec]
    simpa [pvalFn, pairwiseIptPValueProj_def, A, A'] using card_pairwise_le_two_mul A A' diff inv
      h_inv_inv (fun r ↦ liftInv.bijective.comp (τ r).symm.bijective)
      (fun r ↦ by simp [diff, (τ r).symm_apply_eq.mpr (hτ0 r).symm, liftInv, liftFinSuccPerm])
      (fun r s k hk ↦ by
        have h4 : (τ s).symm r = k.succ :=
          (τ s).symm_apply_eq.mpr ((h_inv_cancel r s k).mpr (hs_eq r s k hk)).symm
        simp [diff, h4, liftInv, liftFinSuccPerm]) h_swap hα
  have h_int_le : ∫ ω, (∑ r : Fin (K + 1),
      Set.indicator {ω | pvalFn (fun i ↦ ε ω (g r i)) ≤ α} (1 : Ω → ℝ) ω) ∂μ ≤
      ∫ _ : Ω, (2 * α * ((K + 1 : ℕ) : ℝ)) ∂μ :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω ↦ Finset.sum_nonneg fun r _ ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω) (integrable_const _)
      (Filter.Eventually.of_forall fun ω ↦ by
        simpa only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, Finset.card_filter,
          Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using h_det (ε ω))
  rw [integral_const, probReal_univ, one_smul, ← h_sum_int] at h_int_le
  exact le_of_mul_le_mul_left (by linarith) (by positivity : (0 : ℝ) < ((K + 1 : ℕ) : ℝ))

private lemma dyadicPermMat_eq_idxPermMat {n : ℕ} (π σ : Equiv.Perm (Fin n)) :
    dyadicPermMat π σ = idxPermMat (dyadicIndexPerm π σ) := by ext i j; simp [idxPermMat]

private lemma pairwiseIptPValueProj_null_eq {N p d K : ℕ} {X : Matrix (Fin N) (Fin p) ℝ}
    {P Q : Fin K → Matrix (Fin N) (Fin N) ℝ} (hQ : ∀ k, Q k * X = 0)
    (D : Matrix (Fin N) (Fin d) ℝ) (γ : Fin p → ℝ) (ε : Fin N → ℝ) :
    pairwiseIptPValueProj D Q P (X.mulVec γ + ε) = pairwiseIptPValueProj D Q P ε := by
  have hs : ∀ (M : Matrix (Fin N) (Fin d) ℝ) k,
      pairwiseProjStat M (Q k) (X.mulVec γ + ε) = pairwiseProjStat M (Q k) ε := fun M k ↦ by
    simp only [pairwiseProjStat_def, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      hQ k, Matrix.mul_zero, Matrix.zero_mulVec, zero_add]
  simp only [pairwiseIptPValueProj_def, hs]

private lemma measurable_pairwiseIptPValue_outcome {Ω : Type*} [MeasurableSpace Ω] {N p d r K : ℕ}
    (X : Matrix (Fin N) (Fin p) ℝ) (D : Matrix (Fin N) (Fin d) ℝ) (γ : Fin p → ℝ)
    (V : Fin K → Matrix (Fin N) (Fin r) ℝ) (P : Fin K → Matrix (Fin N) (Fin N) ℝ)
    {ε : Ω → Fin N → ℝ} (hε : Measurable ε) :
    Measurable fun ω ↦ pairwiseIptPValue D V P (X.mulVec γ + ε ω) := by
  simp_rw [← pairwiseIptPValueProj_eq_pairwiseIptPValue D V (fun k ↦ V k * (V k)ᵀ) P _
    (fun _ ↦ rfl)]
  exact (measurable_pairwiseIptPValueProj D _ P).comp (measurable_const.add hε)

section PairGroup
variable {n K : ℕ} {π σ : Fin (K + 1) → Equiv.Perm (Fin n)}
  (h_closed : ∀ r s : Fin (K + 1), ∃ k : Fin (K + 1),
    π k = (π s).trans (π r) ∧ σ k = (σ s).trans (σ r))
  (h_inj : Function.Injective (fun k : Fin (K + 1) ↦ (π k, σ k)))
include h_closed h_inj

private noncomputable def pairGroupMulEquiv (r : Fin (K + 1)) : Equiv.Perm (Fin (K + 1)) :=
  Equiv.ofBijective (fun s ↦ (h_closed r s).choose) (Finite.injective_iff_bijective.mp
    fun s₁ s₂ hs ↦ by
      obtain ⟨hπ₁, hσ₁⟩ := (h_closed r s₁).choose_spec; obtain ⟨hπ₂, hσ₂⟩ :=
        (h_closed r s₂).choose_spec
      refine h_inj (Prod.ext (Equiv.ext fun i ↦ (π r).injective ?_)
        (Equiv.ext fun j ↦ (σ r).injective ?_))
      exacts [by simpa using Equiv.congr_fun (hπ₁.symm.trans ((congrArg π hs).trans hπ₂)) i,
        by simpa using Equiv.congr_fun (hσ₁.symm.trans ((congrArg σ hs).trans hσ₂)) j])

private lemma exists_pairGroupInv (hπ0 : π 0 = 1) (hσ0 : σ 0 = 1) :
    ∃ inv : Equiv.Perm (Fin K), ∀ k : Fin K,
      π (inv k).succ = (π k.succ).symm ∧ σ (inv k).succ = (σ k.succ).symm := by
  let τ := pairGroupMulEquiv h_closed h_inj; let ι₀ := fun r ↦ (τ r).symm 0
  have hspec : ∀ r, π (ι₀ r) = (π r).symm ∧ σ (ι₀ r) = (σ r).symm := fun r ↦ by
    obtain ⟨hπ, hσ⟩ := (h_closed r (ι₀ r)).choose_spec
    have h0 : (h_closed r (ι₀ r)).choose = 0 := (τ r).apply_symm_apply 0
    rw [h0, hπ0] at hπ; rw [h0, hσ0] at hσ
    exact ⟨Equiv.ext fun i ↦ (Equiv.eq_symm_apply (π r)).mpr (Equiv.congr_fun hπ i).symm,
      Equiv.ext fun j ↦ (Equiv.eq_symm_apply (σ r)).mpr (Equiv.congr_fun hσ j).symm⟩
  have hι₀_invol : ∀ r, ι₀ (ι₀ r) = r := fun r ↦ h_inj (by
    dsimp only; exact Prod.ext ((hspec (ι₀ r)).1.trans (by rw [(hspec r).1, Equiv.symm_symm]))
      ((hspec (ι₀ r)).2.trans (by rw [(hspec r).2, Equiv.symm_symm])))
  have hι₀_zero : ι₀ 0 = 0 := h_inj (by
    dsimp only; exact Prod.ext (by rw [(hspec 0).1, hπ0]; rfl) (by rw [(hspec 0).2, hσ0]; rfl))
  have hne : ∀ k : Fin K, ι₀ k.succ ≠ 0 := fun k hk ↦
    Fin.succ_ne_zero k (by rw [← hι₀_invol k.succ, hk, hι₀_zero])
  exact ⟨⟨fun k ↦ (ι₀ k.succ).pred (hne k), fun k ↦ (ι₀ k.succ).pred (hne k),
    fun k ↦ Fin.succ_injective _ (by simp [Fin.succ_pred, hι₀_invol]),
    fun k ↦ Fin.succ_injective _ (by simp [Fin.succ_pred, hι₀_invol])⟩, fun k ↦ by
    dsimp only [Equiv.coe_fn_mk]; rw [Fin.succ_pred]; exact hspec k.succ⟩

private lemma pairGroup_props (hπ0 : π 0 = 1) (hσ0 : σ 0 = 1) {inv : Equiv.Perm (Fin K)}
    (h_inv : ∀ k : Fin K, π (inv k).succ = (π k.succ).symm ∧ σ (inv k).succ = (σ k.succ).symm) :
    (∀ r : Fin (K + 1), pairGroupMulEquiv h_closed h_inj r 0 = r) ∧
      (∀ k : Fin K, inv (inv k) = k) ∧ (∀ r s : Fin (K + 1), ∀ k : Fin K,
        pairGroupMulEquiv h_closed h_inj s k.succ = r ↔
          s = pairGroupMulEquiv h_closed h_inj r (inv k).succ) := by
  let τ := pairGroupMulEquiv h_closed h_inj
  have hm : ∀ r s, π (τ r s) = (π s).trans (π r) ∧ σ (τ r s) = (σ s).trans (σ r) :=
    fun r s ↦ (h_closed r s).choose_spec
  have h1 : ∀ (f : Fin (K + 1) → Equiv.Perm (Fin n)) a b c,
      (∀ r s, f (τ r s) = (f s).trans (f r)) → f c = (f b).symm → f (τ (τ a b) c) = f a :=
    fun f a b c hf hbc ↦ Equiv.ext fun i ↦ by
      rw [hf, Equiv.trans_apply, hf, Equiv.trans_apply, hbc, Equiv.apply_symm_apply]
  refine ⟨fun r ↦ h_inj ?_, fun k ↦ Fin.succ_injective _ (h_inj ?_),
    fun r s k ↦ ⟨fun hrs ↦ ?_, fun hrs ↦ ?_⟩⟩
  · dsimp only; exact Prod.ext (by rw [(hm r 0).1, hπ0]; exact Equiv.refl_trans (π r))
      (by rw [(hm r 0).2, hσ0]; exact Equiv.refl_trans (σ r))
  · dsimp only; exact Prod.ext (by rw [(h_inv (inv k)).1, (h_inv k).1, Equiv.symm_symm])
      (by rw [(h_inv (inv k)).2, (h_inv k).2, Equiv.symm_symm])
  · apply h_inj; subst hrs; dsimp only
    exact Prod.ext (h1 π s k.succ (inv k).succ (fun a b ↦ (hm a b).1) (h_inv k).1).symm
      (h1 σ s k.succ (inv k).succ (fun a b ↦ (hm a b).2) (h_inv k).2).symm
  · apply h_inj; subst hrs; dsimp only; exact Prod.ext
      (h1 π r (inv k).succ k.succ (fun a b ↦ (hm a b).1) (by rw [(h_inv k).1, Equiv.symm_symm]))
      (h1 σ r (inv k).succ k.succ (fun a b ↦ (hm a b).2) (by rw [(h_inv k).2, Equiv.symm_symm]))
end PairGroup

private lemma dyadicPermMat_canonical_eqv {n p K : ℕ} (X : Matrix (Fin (n ^ 2)) (Fin p) ℝ)
    {π σ : Fin (K + 1) → Equiv.Perm (Fin n)} {inv : Equiv.Perm (Fin K)}
    (h_inv : ∀ k, π (inv k).succ = (π k.succ).symm ∧ σ (inv k).succ = (σ k.succ).symm) (k : Fin K) :
    (dyadicPermMat (π k.succ) (σ k.succ))ᵀ *
      canonicalPartiallingProj X (dyadicPermMatrix (π k.succ) (σ k.succ) X) *
      dyadicPermMat (π k.succ) (σ k.succ) =
      canonicalPartiallingProj X (dyadicPermMatrix (π (inv k).succ) (σ (inv k).succ) X) := by
  rw [← dyadicPermMat_mul, canonicalPartiallingProj_equivariant X
    (dyadicPermMat_transpose_mul_self _ _) (dyadicPermMat_mul_transpose_self _ _),
    dyadicPermMat_transpose, ← (h_inv k).1, ← (h_inv k).2, dyadicPermMat_mul]

private lemma coverage_of_half_valid_gen {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n p d : ℕ} (X : Matrix (Fin (n ^ 2)) (Fin p) ℝ)
    (D : Matrix (Fin (n ^ 2)) (Fin d) ℝ) (γ : Fin p → ℝ) (β : Fin d → ℝ)
    (pval : (Fin (n ^ 2) → ℝ) → ℝ) {ε : Ω → Fin (n ^ 2) → ℝ}
    (hpval : Measurable fun ω ↦ pval (X.mulVec γ + ε ω)) {α : ℝ}
    (hv : μ.real {ω | pval (dyadicOutcomeVec X D γ 0 (ε ω)) ≤ α / 2} ≤ α) :
    1 - α ≤ μ.real {ω | α / 2 < pval (dyadicOutcomeVec X D γ β (ε ω) - D.mulVec β)} := by
  let A : Set Ω := {ω | pval (dyadicOutcomeVec X D γ 0 (ε ω)) ≤ α / 2}
  have hA : MeasurableSet A := by
    rw [show A = (fun ω ↦ pval (X.mulVec γ + ε ω)) ⁻¹' Set.Iic (α / 2) from
      by ext ω; simp [A, dyadicOutcomeVec_zero_beta]]
    exact hpval measurableSet_Iic
  rw [show {ω | α / 2 < pval (dyadicOutcomeVec X D γ β (ε ω) - D.mulVec β)} = Aᶜ from by
    ext ω; simp [A, dyadicOutcomeVec_sub_mulVec, dyadicOutcomeVec_zero_beta, not_le],
    probReal_compl_eq_one_sub hA]; linarith

/-- Index-inversion permutation `k ↦ K - 1 - k` on `Fin K` matching `cyclicIndexShiftPerm K`. -/
def algConstructInv (K : ℕ) : Equiv.Perm (Fin K) where
  toFun k := ⟨K - 1 - k.val, by have := k.isLt; omega⟩
  invFun k := ⟨K - 1 - k.val, by have := k.isLt; omega⟩
  left_inv k := Fin.ext (by have := k.isLt; dsimp; omega)
  right_inv k := Fin.ext (by have := k.isLt; dsimp; omega)

private lemma algConstruct_group_props {n K : ℕ} (π₀ : Equiv.Perm (Fin n)) :
    (∀ r : Fin (K + 1), cyclicIndexShiftPerm K r 0 = r) ∧
      (∀ k : Fin K, algConstructInv K (algConstructInv K k) = k) ∧
      (∀ r s : Fin (K + 1), ∀ k : Fin K, cyclicIndexShiftPerm K s k.succ = r ↔
        s = cyclicIndexShiftPerm K r (algConstructInv K k).succ) ∧
      (∀ k : Fin K, algConstructPerm K π₀ (algConstructInv K k).succ =
        (algConstructPerm K π₀ k.succ).symm) := by
  refine ⟨fun r ↦ Fin.ext <| by simp [coe_cyclicIndexShiftPerm, Nat.mod_eq_of_lt r.isLt],
    fun k ↦ Fin.ext (by have := k.isLt; dsimp [algConstructInv]; omega), fun r s k ↦ ?_, fun k ↦ ?_⟩
  · have hk := k.isLt; have hr := r.isLt; have hs := s.isLt
    have hv : ((algConstructInv K k).succ : ℕ) = K - k.val := by simp [algConstructInv]; omega
    refine ⟨fun h ↦ Fin.ext ?_, fun h ↦ Fin.ext ?_⟩
    · have h1 : (s.val + (k.val + 1)) % (K + 1) = r.val := by simpa using congrArg Fin.val h
      rw [coe_cyclicIndexShiftPerm, hv, ← h1, Nat.mod_add_mod,
        show s.val + (k.val + 1) + (K - k.val) = s.val + (K + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hs]
    · have h1 : (r.val + (K - k.val)) % (K + 1) = s.val := by
        simpa only [coe_cyclicIndexShiftPerm, hv] using (congrArg Fin.val h).symm
      rw [coe_cyclicIndexShiftPerm, Fin.val_succ, ← h1, Nat.mod_add_mod,
        show r.val + (K - k.val) + (k.val + 1) = r.val + (K + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  · have hk := k.isLt
    have hz : (⟨(k.succ.val + (algConstructInv K k).succ.val) % (K + 1),
        Nat.mod_lt _ (Nat.succ_pos K)⟩ : Fin (K + 1)) = 0 := Fin.ext <| by
      simp only [algConstructInv, Equiv.coe_fn_mk, Fin.val_succ]
      rw [show k.val + 1 + (K - 1 - k.val + 1) = K + 1 by omega, Nat.mod_self, Fin.val_zero]
    have hcomp : (algConstructPerm K π₀ (algConstructInv K k).succ).trans
        (algConstructPerm K π₀ k.succ) = 1 := by
      rw [algConstructPerm_trans, hz, algConstructPerm_zero]
    exact Equiv.ext fun i ↦ (Equiv.eq_symm_apply _).mpr (Equiv.congr_fun hcomp i)

section PairwiseValidity
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  {n p d r K : ℕ} (X : Matrix (Fin (n ^ 2)) (Fin p) ℝ) (D : Matrix (Fin (n ^ 2)) (Fin d) ℝ)
  (γ : Fin p → ℝ) {ε : Ω → Fin (n ^ 2) → ℝ} (hε_meas : Measurable ε)
  (hε_ex : IsDoublyExchangeableStacked μ ε)
include hε_meas hε_ex

private theorem dyadic_indexGroup_valid {π σ : Fin (K + 1) → Equiv.Perm (Fin n)}
    {τ : Fin (K + 1) → Equiv.Perm (Fin (K + 1))}
    (h_mul : ∀ r s, π (τ r s) = (π s).trans (π r) ∧ σ (τ r s) = (σ s).trans (σ r))
    (hτ0 : ∀ r, τ r 0 = r) {inv : Equiv.Perm (Fin K)} (h_inv_inv : ∀ k, inv (inv k) = k)
    (h_inv_cancel : ∀ r s k, τ s k.succ = r ↔ s = τ r (inv k).succ)
    (Q : Fin K → Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℝ) (hQ_left : ∀ k, Q k * X = 0)
    (hQ_eqv : ∀ k, (dyadicPermMat (π k.succ) (σ k.succ))ᵀ * Q k *
      dyadicPermMat (π k.succ) (σ k.succ) = Q (inv k)) {α : ℝ} (hα : 0 ≤ α) :
    μ.real {ω | pairwiseIptPValueProj D Q (fun k ↦ dyadicPermMat (π k.succ) (σ k.succ))
      (dyadicOutcomeVec X D γ 0 (ε ω)) ≤ α} ≤ 2 * α := by
  let g : Fin (K + 1) → Equiv.Perm (Fin (n ^ 2)) := fun k ↦ dyadicIndexPerm (π k) (σ k)
  rw [show {ω | pairwiseIptPValueProj D Q (fun k ↦ dyadicPermMat (π k.succ) (σ k.succ))
      (dyadicOutcomeVec X D γ 0 (ε ω)) ≤ α} = {ω | pairwiseIptPValueProj D Q (fun k ↦
      idxPermMat (g k.succ)) (ε ω) ≤ α} from by ext ω; simp only [Set.mem_ofPred_eq,
      dyadicOutcomeVec_zero_beta, pairwiseIptPValueProj_null_eq hQ_left]; simp_rw [g,
      ← dyadicPermMat_eq_idxPermMat]]
  exact measureReal_indexGroupPairwisePValue_le μ D (fun r s i ↦ by
      obtain ⟨hπ, hσ⟩ :=
        h_mul r s; simp only [g, hπ, hσ, ← dyadicIndexPerm_trans, Equiv.trans_apply])
    hτ0 h_inv_inv h_inv_cancel (fun k ↦ by simpa [← dyadicPermMat_eq_idxPermMat, g] using hQ_eqv k)
    hε_meas (fun k ↦ by simpa only [g, dyadicPermVec_def] using
      (isDoublyExchangeableStacked_iff μ ε).mp hε_ex (π k) (σ k)) hα

section IndexPerm
variable {π σ : Fin (K + 1) → Equiv.Perm (Fin n)} {τ : Fin (K + 1) → Equiv.Perm (Fin (K + 1))}
  (h_mul : ∀ r s, π (τ r s) = (π s).trans (π r) ∧ σ (τ r s) = (σ s).trans (σ r))
  (hτ0 : ∀ r, τ r 0 = r) {inv : Equiv.Perm (Fin K)} (h_inv_inv : ∀ k, inv (inv k) = k)
  (h_inv_cancel : ∀ r s k, τ s k.succ = r ↔ s = τ r (inv k).succ)
  {V : Fin K → Matrix (Fin (n ^ 2)) (Fin r) ℝ}
  (hV : ∀ k, IsPartiallingOutMatrix X (dyadicPermMatrix (π k.succ) (σ k.succ) X) (V k))
  (hV_eqv : ∀ k, (dyadicPermMat (π k.succ) (σ k.succ))ᵀ * (V k * (V k)ᵀ) *
    dyadicPermMat (π k.succ) (σ k.succ) = V (inv k) * (V (inv k))ᵀ)
include h_mul hτ0 h_inv_inv h_inv_cancel hV hV_eqv
/-- Finite-sample $2\alpha$ validity bound for `pairwiseIptPValue` over an indexed group `τ`. -/
theorem pairwiseIptPValue_valid_two_alpha_of_indexPerm {α : ℝ} (hα : 0 ≤ α) :
    μ.real {ω | pairwiseIptPValue D V (fun k ↦ dyadicPermMat (π k.succ) (σ k.succ))
      (dyadicOutcomeVec X D γ 0 (ε ω)) ≤ α} ≤ 2 * α := by
  rw [show {ω | pairwiseIptPValue D V (fun k ↦ dyadicPermMat (π k.succ) (σ k.succ))
      (dyadicOutcomeVec X D γ 0 (ε ω)) ≤ α} = {ω | pairwiseIptPValueProj D (fun k ↦ V k *
      (V k)ᵀ) (fun k ↦ dyadicPermMat (π k.succ) (σ k.succ)) (dyadicOutcomeVec X D γ 0 (ε ω)) ≤
      α} from by ext ω; simp only [Set.mem_ofPred_eq,
      (pairwiseIptPValueProj_eq_pairwiseIptPValue D V _ _ _ (fun _ ↦ rfl)).symm]]
  exact dyadic_indexGroup_valid μ X D γ hε_meas hε_ex h_mul hτ0 h_inv_inv h_inv_cancel _
    (fun k ↦ by rw [Matrix.mul_assoc, (show IsPartiallingOutMatrix X (dyadicPermMat (π k.succ)
      (σ k.succ) * X) (V k) by simpa [dyadicPermMat_mul] using hV k).transpose_mul_left,
      Matrix.mul_zero]) hV_eqv hα
theorem pairwiseIptPValue_half_level_valid_of_indexPerm {α : ℝ} (hα : 0 ≤ α) :
    μ.real {ω | pairwiseIptPValue D V (fun k ↦ dyadicPermMat (π k.succ) (σ k.succ))
      (dyadicOutcomeVec X D γ 0 (ε ω)) ≤ α / 2} ≤ α :=
  (pairwiseIptPValue_valid_two_alpha_of_indexPerm μ X D γ hε_meas hε_ex h_mul hτ0 h_inv_inv
    h_inv_cancel hV hV_eqv (div_nonneg hα zero_le_two)).trans_eq (mul_div_cancel₀ α two_ne_zero)
theorem pairwiseIptConfidenceRegion_half_level_coverage_of_indexPerm (β : Fin d → ℝ) {α : ℝ}
    (hα : 0 ≤ α) : 1 - α ≤ μ.real {ω | β ∈ pairwiseIptConfidenceRegion D V
      (fun k ↦ dyadicPermMat (π k.succ) (σ k.succ)) (dyadicOutcomeVec X D γ β (ε ω)) α} :=
  coverage_of_half_valid_gen μ X D γ β _ (measurable_pairwiseIptPValue_outcome X D γ V _ hε_meas)
    (pairwiseIptPValue_half_level_valid_of_indexPerm μ X D γ hε_meas hε_ex h_mul hτ0
      h_inv_inv h_inv_cancel hV hV_eqv hα)
end IndexPerm

section ClosedGroup
variable {π σ : Fin (K + 1) → Equiv.Perm (Fin n)} (hπ0 : π 0 = 1) (hσ0 : σ 0 = 1)
  (h_closed : ∀ r s, ∃ k : Fin (K + 1), π k = (π s).trans (π r) ∧ σ k = (σ s).trans (σ r))
  (h_inj : Function.Injective (fun k : Fin (K + 1) ↦ (π k, σ k)))
include hπ0 hσ0 h_closed h_inj

section WithV
variable {inv : Equiv.Perm (Fin K)}
  (h_inv : ∀ k, π (inv k).succ = (π k.succ).symm ∧ σ (inv k).succ = (σ k.succ).symm)
  {V : Fin K → Matrix (Fin (n ^ 2)) (Fin r) ℝ}
  (hV : ∀ k, IsPartiallingOutMatrix X (dyadicPermMatrix (π k.succ) (σ k.succ) X) (V k))
  (hV_eqv : ∀ k, (dyadicPermMat (π k.succ) (σ k.succ))ᵀ * (V k * (V k)ᵀ) *
    dyadicPermMat (π k.succ) (σ k.succ) = V (inv k) * (V (inv k))ᵀ)
include h_inv hV hV_eqv
/-- $2\alpha$ validity of `pairwiseIptPValue` for a composition-closed permutation family. -/
theorem pairwiseIptPValue_valid_two_alpha {α : ℝ} (hα : 0 ≤ α) :
    μ.real {ω | pairwiseIptPValue D V (fun k ↦ dyadicPermMat (π k.succ) (σ k.succ))
      (dyadicOutcomeVec X D γ 0 (ε ω)) ≤ α} ≤ 2 * α := by
  obtain ⟨hτ0, h_inv_inv, h_inv_cancel⟩ := pairGroup_props h_closed h_inj hπ0 hσ0 h_inv
  exact pairwiseIptPValue_valid_two_alpha_of_indexPerm μ X D γ hε_meas hε_ex
    (fun r s ↦ (h_closed r s).choose_spec) hτ0 h_inv_inv h_inv_cancel hV hV_eqv hα
theorem pairwiseIptPValue_half_level_valid {α : ℝ} (hα : 0 ≤ α) :
    μ.real {ω | pairwiseIptPValue D V (fun k ↦ dyadicPermMat (π k.succ) (σ k.succ))
      (dyadicOutcomeVec X D γ 0 (ε ω)) ≤ α / 2} ≤ α :=
  (pairwiseIptPValue_valid_two_alpha μ X D γ hε_meas hε_ex hπ0 hσ0 h_closed h_inj h_inv hV hV_eqv
    (div_nonneg hα zero_le_two)).trans_eq (mul_div_cancel₀ α two_ne_zero)
theorem pairwiseIptConfidenceRegion_half_level_coverage (β : Fin d → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤ μ.real {ω | β ∈ pairwiseIptConfidenceRegion D V
      (fun k ↦ dyadicPermMat (π k.succ) (σ k.succ)) (dyadicOutcomeVec X D γ β (ε ω)) α} :=
  coverage_of_half_valid_gen μ X D γ β _ (measurable_pairwiseIptPValue_outcome X D γ V _ hε_meas)
    (pairwiseIptPValue_half_level_valid μ X D γ hε_meas hε_ex hπ0 hσ0 h_closed h_inj h_inv hV hV_eqv
      hα)
end WithV

/-- Full-rank validity of `pairwiseIptPValue` deriving equivariance from `r + 2p = n^2` and
`finrank (nuisanceSubspace X (P_k X)) = 2 * p`. -/
theorem pairwiseIptPValue_valid_of_fullRank {V : Fin K → Matrix (Fin (n ^ 2)) (Fin r) ℝ}
    (hV : ∀ k, IsPartiallingOutMatrix X (dyadicPermMatrix (π k.succ) (σ k.succ) X) (V k))
    (hr : r + 2 * p = n ^ 2) (hdim : ∀ k : Fin K, Module.finrank ℝ (nuisanceSubspace X
      (dyadicPermMatrix (π k.succ) (σ k.succ) X)) = 2 * p) {α : ℝ} (hα : 0 ≤ α) :
    μ.real {ω | pairwiseIptPValue D V (fun k ↦ dyadicPermMat (π k.succ) (σ k.succ))
      (dyadicOutcomeVec X D γ 0 (ε ω)) ≤ α} ≤ 2 * α := by
  obtain ⟨inv, h_inv⟩ := exists_pairGroupInv h_closed h_inj hπ0 hσ0
  exact pairwiseIptPValue_valid_two_alpha μ X D γ hε_meas hε_ex hπ0 hσ0 h_closed h_inj h_inv hV
    (fun k ↦ by
      rw [proj_eq_canonicalPartiallingProj_of_two_mul_rank (hV k) hr (hdim k),
        proj_eq_canonicalPartiallingProj_of_two_mul_rank (hV (inv k)) hr (hdim (inv k))]
      exact dyadicPermMat_canonical_eqv X h_inv k) hα
/-- Unconditional $2\alpha$ validity of `pairwiseIptPValueProj` with `canonicalPartiallingProj`. -/
theorem pairwiseIptPValueProj_canonical_valid {α : ℝ} (hα : 0 ≤ α) :
    μ.real {ω | pairwiseIptPValueProj D
      (fun k ↦ canonicalPartiallingProj X (dyadicPermMatrix (π k.succ) (σ k.succ) X))
      (fun k ↦ dyadicPermMat (π k.succ) (σ k.succ)) (dyadicOutcomeVec X D γ 0 (ε ω)) ≤ α} ≤
      2 * α := by
  obtain ⟨inv, h_inv⟩ := exists_pairGroupInv h_closed h_inj hπ0 hσ0
  obtain ⟨hτ0, h_inv_inv, h_inv_cancel⟩ := pairGroup_props h_closed h_inj hπ0 hσ0 h_inv
  exact dyadic_indexGroup_valid μ X D γ hε_meas hε_ex (fun r s ↦ (h_closed r s).choose_spec)
    hτ0 h_inv_inv h_inv_cancel _ (fun k ↦ canonicalPartiallingProj_mul_left _ _)
    (dyadicPermMat_canonical_eqv X h_inv) hα
theorem pairwiseIptPValueProj_canonical_half_level_valid {α : ℝ} (hα : 0 ≤ α) :
    μ.real {ω | pairwiseIptPValueProj D
      (fun k ↦ canonicalPartiallingProj X (dyadicPermMatrix (π k.succ) (σ k.succ) X))
      (fun k ↦ dyadicPermMat (π k.succ) (σ k.succ)) (dyadicOutcomeVec X D γ 0 (ε ω)) ≤ α / 2} ≤
      α :=
  (pairwiseIptPValueProj_canonical_valid μ X D γ hε_meas hε_ex hπ0 hσ0 h_closed h_inj
    (div_nonneg hα zero_le_two)).trans_eq (mul_div_cancel₀ α two_ne_zero)
theorem pairwiseIptConfidenceRegionProj_canonical_half_level_coverage (β : Fin d → ℝ)
    {α : ℝ} (hα : 0 ≤ α) : 1 - α ≤ μ.real {ω | β ∈ pairwiseIptConfidenceRegionProj D
      (fun k ↦ canonicalPartiallingProj X (dyadicPermMatrix (π k.succ) (σ k.succ) X))
      (fun k ↦ dyadicPermMat (π k.succ) (σ k.succ)) (dyadicOutcomeVec X D γ β (ε ω)) α} :=
  coverage_of_half_valid_gen μ X D γ β _
    ((measurable_pairwiseIptPValueProj D _ _).comp (measurable_const.add hε_meas))
    (pairwiseIptPValueProj_canonical_half_level_valid μ X D γ hε_meas hε_ex hπ0 hσ0 h_closed
      h_inj hα)
end ClosedGroup

/-- Diagonal $\sigma_k = \pi_k$ $2\alpha$ validity bound (Appendix B.2, line 1003). -/
theorem pairwiseIptPValue_diag_valid_two_alpha {π : Fin (K + 1) → Equiv.Perm (Fin n)}
    (hπ0 : π 0 = 1) (h_closed : ∀ r s, ∃ k : Fin (K + 1), π k = (π s).trans (π r))
    (h_inj : Function.Injective π) {inv : Equiv.Perm (Fin K)}
    (h_inv : ∀ k, π (inv k).succ = (π k.succ).symm)
    {V : Fin K → Matrix (Fin (n ^ 2)) (Fin r) ℝ}
    (hV : ∀ k, IsPartiallingOutMatrix X (dyadicPermMatrix (π k.succ) (π k.succ) X) (V k))
    (hV_eqv : ∀ k, (dyadicPermMat (π k.succ) (π k.succ))ᵀ * (V k * (V k)ᵀ) *
      dyadicPermMat (π k.succ) (π k.succ) = V (inv k) * (V (inv k))ᵀ)
    {α : ℝ} (hα : 0 ≤ α) :
    μ.real {ω | pairwiseIptPValue D V (fun k ↦ dyadicPermMat (π k.succ) (π k.succ))
      (dyadicOutcomeVec X D γ 0 (ε ω)) ≤ α} ≤ 2 * α :=
  pairwiseIptPValue_valid_two_alpha μ X D γ hε_meas hε_ex hπ0 hπ0
    (fun r s ↦ let ⟨k, hk⟩ := h_closed r s; ⟨k, hk, hk⟩) (fun _ _ h ↦ h_inj (Prod.mk.inj h).1)
    (fun k ↦ ⟨h_inv k, h_inv k⟩) hV hV_eqv hα

section AlgConstruct
variable (π₀ : Equiv.Perm (Fin n))
section WithV
variable {V : Fin K → Matrix (Fin (n ^ 2)) (Fin r) ℝ}
  (hV : ∀ k, IsPartiallingOutMatrix X (dyadicPermMatrix
    (algConstructPerm K π₀ k.succ) (algConstructPerm K π₀ k.succ) X) (V k))
  (hV_eqv : ∀ k, (dyadicPermMat (algConstructPerm K π₀ k.succ) (algConstructPerm K π₀ k.succ))ᵀ *
    (V k * (V k)ᵀ) * dyadicPermMat (algConstructPerm K π₀ k.succ)
      (algConstructPerm K π₀ k.succ) = V (algConstructInv K k) * (V (algConstructInv K k))ᵀ)
include hV hV_eqv
theorem pairwiseIptPValue_algConstructPerm_valid_two_alpha {α : ℝ} (hα : 0 ≤ α) :
    μ.real {ω | pairwiseIptPValue D V (fun k ↦ dyadicPermMat
      (algConstructPerm K π₀ k.succ) (algConstructPerm K π₀ k.succ))
      (dyadicOutcomeVec X D γ 0 (ε ω)) ≤ α} ≤ 2 * α := by
  obtain ⟨hτ0, hinv2, hcancel, _⟩ := algConstruct_group_props (K := K) π₀
  exact pairwiseIptPValue_valid_two_alpha_of_indexPerm μ X D γ hε_meas hε_ex
    (fun r s ↦ ⟨algConstructPerm_cyclicIndexShiftPerm K π₀ r s,
      algConstructPerm_cyclicIndexShiftPerm K π₀ r s⟩) hτ0 hinv2 hcancel hV hV_eqv hα
theorem pairwiseIptPValue_algConstructPerm_half_level_valid {α : ℝ} (hα : 0 ≤ α) :
    μ.real {ω | pairwiseIptPValue D V (fun k ↦ dyadicPermMat
      (algConstructPerm K π₀ k.succ) (algConstructPerm K π₀ k.succ))
      (dyadicOutcomeVec X D γ 0 (ε ω)) ≤ α / 2} ≤ α :=
  (pairwiseIptPValue_algConstructPerm_valid_two_alpha μ X D γ hε_meas hε_ex π₀ hV hV_eqv
    (div_nonneg hα zero_le_two)).trans_eq (mul_div_cancel₀ α two_ne_zero)
theorem pairwiseIptConfidenceRegion_algConstructPerm_half_level_coverage (β : Fin d → ℝ)
    {α : ℝ} (hα : 0 ≤ α) : 1 - α ≤ μ.real {ω | β ∈ pairwiseIptConfidenceRegion D V
      (fun k ↦ dyadicPermMat (algConstructPerm K π₀ k.succ) (algConstructPerm K π₀ k.succ))
      (dyadicOutcomeVec X D γ β (ε ω)) α} :=
  coverage_of_half_valid_gen μ X D γ β _ (measurable_pairwiseIptPValue_outcome X D γ V _ hε_meas)
    (pairwiseIptPValue_algConstructPerm_half_level_valid μ X D γ hε_meas hε_ex π₀ hV hV_eqv hα)
end WithV

/-- Unconditional $2\alpha$ validity of `pairwiseIptPValueProj` with `canonicalPartiallingProj`
and diagonal `algConstructPerm K π₀`. -/
theorem pairwiseIptPValueProj_algConstructPerm_valid {α : ℝ} (hα : 0 ≤ α) :
    μ.real {ω | pairwiseIptPValueProj D
      (fun k ↦ canonicalPartiallingProj X (dyadicPermMatrix
        (algConstructPerm K π₀ k.succ) (algConstructPerm K π₀ k.succ) X))
      (fun k ↦ dyadicPermMat (algConstructPerm K π₀ k.succ) (algConstructPerm K π₀ k.succ))
      (dyadicOutcomeVec X D γ 0 (ε ω)) ≤ α} ≤ 2 * α := by
  obtain ⟨hτ0, hinv2, hcancel, hperm⟩ := algConstruct_group_props (K := K) π₀
  exact dyadic_indexGroup_valid μ X D γ hε_meas hε_ex
    (fun r s ↦ ⟨algConstructPerm_cyclicIndexShiftPerm K π₀ r s,
      algConstructPerm_cyclicIndexShiftPerm K π₀ r s⟩) hτ0 hinv2 hcancel _
    (fun k ↦ canonicalPartiallingProj_mul_left _ _)
    (dyadicPermMat_canonical_eqv X fun k ↦ ⟨hperm k, hperm k⟩) hα
end AlgConstruct
end PairwiseValidity

/-! ### 4. Non-Degenerate Rademacher Non-Vacuity Witness ($n = 3, K = 2, p = 1, d = 1, r = 7$) -/

/-- Non-degenerate Rademacher witness ($n = 3, K = 2, p = 1, d = 1, r = 7$, $X = e_0$, $\pi_0 = 1$)
verifying `finrank = 2`, canonical projection equality, and $2\alpha < 1$ validity at $\alpha =
1 / 3$. -/
theorem nonvacuity_pairwise_ipt_n3_K2 (D : Matrix (Fin (3 ^ 2)) (Fin 1) ℝ) (γ : Fin 1 → ℝ) :
    let X : Matrix (Fin (3 ^ 2)) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let P : Fin 2 → Matrix (Fin (3 ^ 2)) (Fin (3 ^ 2)) ℝ :=
      fun k ↦ dyadicPermMat (algConstructPerm 2 1 k.succ) (algConstructPerm 2 1 k.succ)
    let μ := randomEffectsMeasure (n := 3) TauCeti.Probability.rademacherMeasure
      TauCeti.Probability.rademacherMeasure TauCeti.Probability.rademacherMeasure
    ∃ (V : Fin 2 → Matrix (Fin (3 ^ 2)) (Fin 7) ℝ),
      (∀ k : Fin 2, IsPartiallingOutMatrix X (P k * X) (V k)) ∧
      (∀ k : Fin 2, Module.finrank ℝ (nuisanceSubspace X (P k * X)) = 2) ∧
      (∀ k : Fin 2, V k * (V k)ᵀ = canonicalPartiallingProj X (P k * X)) ∧
      (μ.real {ω | pairwiseIptPValue D V P
        (dyadicOutcomeVec X D γ 0 (dyadicStackVec (randomEffectsError 3 ω))) ≤ 1 / 3} ≤
          2 * (1 / 3 : ℝ) ∧ 2 * (1 / 3 : ℝ) < 1) ∧
      (μ.real {ω | pairwiseIptPValueProj D (fun k ↦ canonicalPartiallingProj X (P k * X)) P
        (dyadicOutcomeVec X D γ 0 (dyadicStackVec (randomEffectsError 3 ω))) ≤ 1 / 3} ≤
          2 * (1 / 3 : ℝ)) := by
  intro X P μ
  let V : Fin 2 → Matrix (Fin (3 ^ 2)) (Fin 7) ℝ := fun k ↦ choosePartiallingOutMatrix X
    (dyadicPermMatrix (algConstructPerm 2 1 k.succ) (algConstructPerm 2 1 k.succ) X) (by decide)
  have hV_perm : ∀ k, IsPartiallingOutMatrix X (dyadicPermMatrix (algConstructPerm 2 1 k.succ)
      (algConstructPerm 2 1 k.succ) X) (V k) :=
    fun k ↦ isPartiallingOutMatrix_choosePartiallingOutMatrix _ _ (by decide)
  have hV : ∀ k, IsPartiallingOutMatrix X (P k * X) (V k) := fun k ↦ by
    dsimp only [P]; rw [dyadicPermMat_mul]; exact hV_perm k
  have hdim : ∀ k : Fin 2, Module.finrank ℝ (nuisanceSubspace X (P k * X)) = 2 := fun k ↦ by
    let g_k := dyadicIndexPerm (algConstructPerm (n := 3) 2 1 k.succ)
      (algConstructPerm (n := 3) 2 1 k.succ)
    have hg0 : g_k 0 ≠ 0 := fun h ↦ by
      rw [show (0 : Fin (3 ^ 2)) = dyadicIdxEquiv 3 (0, 0) from Fin.ext (by
        rw [Fin.val_zero, coe_dyadicIdxEquiv]; rfl), dyadicIndexPerm_dyadicIdxEquiv] at h
      exact algConstructPerm_ne_self_of_dvd (by decide : (2 + 1) ∣ 3) 1 (Fin.succ_ne_zero k) 0
        (Prod.mk.inj ((dyadicIdxEquiv 3).injective h)).1
    have hgs0 : g_k.symm 0 ≠ 0 := fun h ↦ hg0 (by simpa [h] using g_k.apply_symm_apply 0)
    let u₀ : EuclideanSpace ℝ (Fin (3 ^ 2)) := (WithLp.equiv 2 _).symm fun i ↦ X i 0
    let u₁ : EuclideanSpace ℝ (Fin (3 ^ 2)) := (WithLp.equiv 2 _).symm fun i ↦ (P k * X) i 0
    have hspan_eq : nuisanceSubspace X (P k * X) = Submodule.span ℝ (Set.range ![u₀, u₁]) := by
      rw [nuisanceSubspace_def]; congr 1; ext v; simp only [Set.mem_range, Sum.exists,
        Fin.exists_fin_one, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, u₀, u₁,
        Sum.elim_inl, Sum.elim_inr]
    have hlin : LinearIndependent ℝ ![u₀, u₁] := Fintype.linearIndependent_iff.mpr fun c hc j ↦ by
      have hc0 : (∑ j : Fin 2, c j • ![u₀, u₁] j).ofLp 0 = 0 := by rw [hc]; rfl
      have hc1 : (∑ j : Fin 2, c j • ![u₀, u₁] j).ofLp (g_k.symm 0) = 0 := by rw [hc]; rfl
      simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, u₀, u₁, WithLp.equiv_symm_apply, P,
        dyadicPermMat_mul, dyadicPermMatrix_apply, show dyadicIndexPerm (algConstructPerm 2 1
          k.succ) (algConstructPerm 2 1 k.succ) = g_k from rfl, X, Matrix.of_apply, ↓reduceIte,
        hg0, hgs0, g_k.apply_symm_apply, mul_one, mul_zero, add_zero, zero_add] at hc0 hc1
      fin_cases j <;> assumption
    rw [hspan_eq, finrank_span_eq_card hlin, Fintype.card_fin]
  have hproj : ∀ k, V k * (V k)ᵀ = canonicalPartiallingProj X (P k * X) := fun k ↦
    proj_eq_canonicalPartiallingProj_of_two_mul_rank (hV k) (by decide) (hdim k)
  have hε_meas := (measurable_dyadicStackVec 3).comp (measurable_randomEffectsError 3)
  have hε_ex := (isDoublyExchangeableStacked_dyadicStackVec_iff μ
    (measurable_randomEffectsError 3)).mpr (isDoublyExchangeable_randomEffectsError _ _ _)
  have hperm_eq := (algConstruct_group_props (K := 2) (1 : Equiv.Perm (Fin 3))).2.2.2
  refine ⟨V, hV, hdim, hproj, ⟨pairwiseIptPValue_algConstructPerm_valid_two_alpha μ X D γ hε_meas
    hε_ex 1 hV_perm (fun k ↦ by
      rw [hproj k, hproj (algConstructInv 2 k)]; dsimp only [P]; rw [dyadicPermMat_mul,
        dyadicPermMat_mul]
      exact dyadicPermMat_canonical_eqv X (fun j ↦ ⟨hperm_eq j, hperm_eq j⟩) k) (by norm_num),
    by norm_num⟩, by dsimp only [P]; simp_rw [dyadicPermMat_mul]; exact
      pairwiseIptPValueProj_algConstructPerm_valid μ X D γ hε_meas hε_ex 1 (by norm_num)⟩

end Papers.arxiv_2601_08610
