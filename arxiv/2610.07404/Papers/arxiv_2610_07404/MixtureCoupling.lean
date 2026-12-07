module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Guéant, "Convex Order Beyond
   Dimension One: Projection Tests, Counterexamples and Gaussian Mixtures", arXiv:2610.07404,
   https://arxiv.org/abs/2610.07404. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2610_07404.CholeskyBasis
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Polar
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Equiv
public import TauCeti.Topology.Algebra.UnitaryGroup
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Topology.Instances.Matrix

/-!
# Arbitrary-Dimension Cholesky Change of Basis and PSD Matrix Couplings

This module lifts the planar Cholesky change-of-basis result from
`Papers/arxiv-2610.07404/CholeskyBasis.lean` to arbitrary dimensions $d \ge 2$ via Schur complement
induction, and proves the equivalence between the directional square-root inequality and both the
orthogonal square-root coupling and the Jourdain–Pagès block positive semidefinite condition for
arbitrary (possibly singular) positive semidefinite matrices $\Sigma, \Sigma_1, \Sigma_2$.

## Main declarations

* `Papers.«arxiv-2610.07404».exists_orthogonal_cholesky_diagonal` and
  `Papers.«arxiv-2610.07404».exists_orthogonal_tauCetiCholesky_diagonal`: arbitrary-dimension
  ($d \ge 2$) orthogonal change of basis making $p L_1 + (1 - p) L_2$ diagonal with nondecreasing
  entries starting at $\min_{\mathbb{S}^{d-1}} f$.
* `Papers.«arxiv-2610.07404».exists_orthogonal_sqrt_factorization_of_directional_le`: existence of
  $O \in \mathcal{O}_d$ such that $M_1 = \Sigma_1^{1/2}$ and $M_2 = \Sigma_2^{1/2} O$ satisfy
  $\Sigma \le (p M_1 + (1 - p) M_2)(p M_1 + (1 - p) M_2)^\top$ for any positive semidefinite
  $\Sigma, \Sigma_1, \Sigma_2$.
* `Papers.«arxiv-2610.07404».mixtureWeightMatrix`: the $d \times 2d$ block projection matrix
  $P = (p I_d \ \ (1 - p) I_d)$.
* `Papers.«arxiv-2610.07404».directional_sqrt_le_iff_exists_block_posSemidef`: equivalence between
  the directional square-root inequality and the Jourdain–Pagès $2d \times 2d$ block positive
  semidefinite condition, valid in every dimension $d \ge 0$ including singular matrices.

## Source correspondence

* Proposition 10 (Section 3.2, lines 2128–2209):
  `exists_orthogonal_cholesky_diagonal`, `exists_orthogonal_tauCetiCholesky_diagonal`.
* Remark 11 and Eq. (5) (Section 3.2, lines 2263–2294):
  `exists_orthogonal_sqrt_factorization_of_directional_le`,
  `exists_block_posSemidef_of_directional_sqrt_le`,
  `directional_sqrt_le_of_block_posSemidef`,
  `directional_sqrt_le_iff_exists_block_posSemidef`.
-/

public section

noncomputable section

open Filter Matrix Metric Set
open scoped Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2610_07404

/-! ### 1. Schur Complement Induction for Arbitrary-Dimension Change of Basis -/

private lemma exists_orthogonal_extension_firstCol {m : ℕ}
    {u : EuclideanSpace ℝ (Fin (m + 1))}
    (hu : u ∈ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ, ∀ i, Q i 0 = u i := by
  have hu_norm : ‖u‖ = 1 := by simpa using hu
  let f : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) := fun j ↦ if (j : ℕ) = 0 then u else 0
  have horth : Orthonormal ℝ (({0} : Set (Fin (m + 1))).domRestrict f) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    rw [Set.mem_singleton_iff] at hi hj
    subst hi hj
    simp only [Set.domRestrict_apply, f, Fin.val_zero, ↓reduceIte, ↓reduceIte]
    rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hb0 : b 0 = u := by simpa [f] using hb 0 (Set.mem_singleton 0)
  let Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis.toMatrix b.toBasis
  have hQ_mem : Q ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ :=
    (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toMatrix_orthonormalBasis_mem_unitary b
  refine ⟨Q, hQ_mem, fun i ↦ ?_⟩
  simp [Q, Module.Basis.toMatrix_apply, hb0]

private noncomputable def schurTailMatrix {m : ℕ} (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (u : EuclideanSpace ℝ (Fin (m + 1))) (V : Matrix (Fin (m + 1)) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  let b : Fin m → ℝ := fun j ↦
    ⟪V.toEuclideanLin (EuclideanSpace.single j 1), S.toEuclideanLin u⟫
  Vᵀ * S * V - (⟪u, S.toEuclideanLin u⟫)⁻¹ • Matrix.vecMulVec b b

private lemma euclideanSpace_eq_sum_single {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    y = ∑ j : Fin m, y j • EuclideanSpace.single j 1 := by
  ext k
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, PiLp.ofLp_single, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single k (fun b _ hbk ↦ by simp [hbk.symm])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  simp

private lemma schurTailMatrix_quad {m : ℕ} {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (u : EuclideanSpace ℝ (Fin (m + 1)))
    (V : Matrix (Fin (m + 1)) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪y, (schurTailMatrix S u V).toEuclideanLin y⟫ =
      ⟪V.toEuclideanLin y, S.toEuclideanLin (V.toEuclideanLin y)⟫ -
        ⟪V.toEuclideanLin y, S.toEuclideanLin u⟫ ^ 2 / ⟪u, S.toEuclideanLin u⟫ := by
  let b : Fin m → ℝ := fun j ↦
    ⟪V.toEuclideanLin (EuclideanSpace.single j 1), S.toEuclideanLin u⟫
  have hVSV : ⟪y, (Vᵀ * S * V).toEuclideanLin y⟫ =
      ⟪V.toEuclideanLin y, S.toEuclideanLin (V.toEuclideanLin y)⟫ := by
    have := Matrix.inner_toEuclideanLin_toEuclideanLin V S y
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this.symm
  have hVy_eq : V.toEuclideanLin y =
      ∑ j : Fin m, y j • V.toEuclideanLin (EuclideanSpace.single j 1) := by
    conv_lhs => rw [euclideanSpace_eq_sum_single y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
  have hby : y.ofLp ⬝ᵥ b = ⟪V.toEuclideanLin y, S.toEuclideanLin u⟫ := by
    rw [hVy_eq, sum_inner]
    simp only [real_inner_smul_left, dotProduct, b]
  have hrank1 : ⟪y, (Matrix.vecMulVec b b).toEuclideanLin y⟫ = (y.ofLp ⬝ᵥ b) ^ 2 := by
    rw [inner_toEuclideanLin_eq_dotProduct]
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct]
    have hprod : (∑ i : Fin m, y.ofLp i * b i) ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, y.ofLp i * (b i * b j * y.ofLp j) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hprod]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum]
  have hlin : (schurTailMatrix S u V).toEuclideanLin y =
      (Vᵀ * S * V).toEuclideanLin y -
        (⟪u, S.toEuclideanLin u⟫)⁻¹ • (Matrix.vecMulVec b b).toEuclideanLin y := by
    change Matrix.toEuclideanLin (Vᵀ * S * V - (⟪u, S.toEuclideanLin u⟫)⁻¹ •
      Matrix.vecMulVec b b) y = _
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
  rw [hlin, inner_sub_right, real_inner_smul_right, hVSV, hrank1, hby, div_eq_inv_mul]

private lemma schurTailMatrix_posDef {m : ℕ} {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hS : S.PosDef) {u : EuclideanSpace ℝ (Fin (m + 1))}
    (hu : u ∈ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    {V : Matrix (Fin (m + 1)) (Fin m) ℝ}
    (hVV : Vᵀ * V = 1) (hVu : ∀ j, ⟪u, V.toEuclideanLin (EuclideanSpace.single j 1)⟫ = 0) :
    (schurTailMatrix S u V).PosDef := by
  have hsymm : (schurTailMatrix S u V).IsHermitian := by
    dsimp [schurTailMatrix]
    have h1 : (Vᵀ * S * V).IsHermitian := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_conjTranspose_mul_mul V hS.isHermitian
    have h2 : (Matrix.vecMulVec
        (fun j ↦ ⟪V.toEuclideanLin (EuclideanSpace.single j 1), S.toEuclideanLin u⟫)
        (fun j ↦ ⟪V.toEuclideanLin (EuclideanSpace.single j 1), S.toEuclideanLin u⟫)).IsHermitian :=
      by
        rw [Matrix.isHermitian_iff_isSymm]
        ext i j
        simp [Matrix.vecMulVec_apply, mul_comm]
    have hsc : IsSelfAdjoint (⟪u, S.toEuclideanLin u⟫)⁻¹ := isSelfAdjoint_iff.mpr rfl
    exact h1.sub (hsc.smul h2)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  let y : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 x
  have hy_ne : y ≠ 0 := fun h ↦ hx (by simpa [y] using congrArg WithLp.ofLp h)
  have hnorm_y : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  set y₀ : EuclideanSpace ℝ (Fin m) := ‖y‖⁻¹ • y
  have hy₀_sphere : y₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := by
    simp [y₀, norm_smul, hnorm_y.ne']
  have hVy₀_sphere : V.toEuclideanLin y₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
    have hsq : ‖V.toEuclideanLin y₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      have h1 : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).toEuclideanLin
          (V.toEuclideanLin y₀) = V.toEuclideanLin y₀ := by
        ext r; simp
      have h2 := Matrix.inner_toEuclideanLin_toEuclideanLin V
        (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) y₀
      simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one, hVV] at h2
      rw [h1] at h2
      rw [h2]
      have h3 : (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin y₀ = y₀ := by
        ext k; simp
      rw [h3, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp hy₀_sphere, one_pow]
    rw [mem_sphere_zero_iff_norm]
    nlinarith [norm_nonneg (V.toEuclideanLin y₀)]
  have huv_orth : ⟪u, V.toEuclideanLin y₀⟫ = 0 := by
    rw [euclideanSpace_eq_sum_single y₀, map_sum, inner_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [map_smul, real_inner_smul_right, hVu j, mul_zero]
  have hpos₀ : 0 < ⟪y₀, (schurTailMatrix S u V).toEuclideanLin y₀⟫ := by
    rw [schurTailMatrix_quad u V y₀]
    exact schur_scalar_pos hS hu hVy₀_sphere huv_orth
  have hy_eq : y = ‖y‖ • y₀ := by simp [y₀, smul_smul, mul_inv_cancel₀ hnorm_y.ne']
  have hpos_y : 0 < ⟪y, (schurTailMatrix S u V).toEuclideanLin y⟫ := by
    rw [hy_eq, map_smul, real_inner_smul_left, real_inner_smul_right]
    positivity
  have hdot : x ⬝ᵥ schurTailMatrix S u V *ᵥ x =
      ⟪y, (schurTailMatrix S u V).toEuclideanLin y⟫ :=
    (inner_toEuclideanLin_eq_dotProduct (schurTailMatrix S u V) y y).symm
  rwa [star_trivial, hdot]

/-- **Arbitrary-dimension Cholesky change of basis** (relational Cholesky formulation): for any
$d \ge 2$, positive definite matrices $S_1, S_2 \in \mathcal{S}_d^{++}$, and weight $p \in (0, 1)$,
there exist an orthogonal matrix $O \in \mathcal{O}_d$, lower-triangular matrices $L_1, L_2$ with
positive diagonal entries, and a nondecreasing tuple $\eta : \mathrm{Fin}\,d \to \mathbb{R}$ such
that $O^\top S_1 O = L_1 L_1^\top$, $O^\top S_2 O = L_2 L_2^\top$,
$p L_1 + (1 - p) L_2 = \mathrm{diag}(\eta)$, $0 < \eta_0$, and $\eta_0$ is the minimum of
`mixtureQuadObjective p S₁ S₂` on the unit sphere $\mathbb{S}^{d-1}$. -/
theorem exists_orthogonal_cholesky_diagonal {d : ℕ} (hd : 2 ≤ d)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    ∃ (O : Matrix (Fin d) (Fin d) ℝ), O ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
      ∃ (L₁ L₂ : Matrix (Fin d) (Fin d) ℝ) (η : Fin d → ℝ),
        (L₁.IsLowerTriangular ∧ (∀ i, 0 < L₁ i i) ∧ Oᵀ * S₁ * O = L₁ * L₁ᵀ) ∧
        (L₂.IsLowerTriangular ∧ (∀ i, 0 < L₂ i i) ∧ Oᵀ * S₂ * O = L₂ * L₂ᵀ) ∧
        p • L₁ + (1 - p) • L₂ = Matrix.diagonal η ∧
        Monotone η ∧
        0 < η ⟨0, by omega⟩ ∧
        IsLeast (mixtureQuadObjective p S₁ S₂ '' sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
          (η ⟨0, by omega⟩) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = k + 2 := ⟨d - 2, by omega⟩
  induction k with
  | zero =>
    obtain ⟨u, hu, hmin⟩ := exists_isMinOn_sphere_mixtureQuadObjective (by omega) p S₁ S₂
    set v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-u 1, u 0]
    have hv : v ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      have hu_sq : ‖u‖ ^ 2 = 1 := by simp [mem_sphere_zero_iff_norm.mp hu]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hu_sq
      have hv_sq : ‖v‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        simp only [Real.norm_eq_abs, sq_abs] at hu_sq
        linarith
      rw [mem_sphere_zero_iff_norm]
      nlinarith [norm_nonneg v]
    have huv : ⟪u, v⟫ = 0 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, v]
      ring
    obtain ⟨A₁, A₂, hA₁_eq, hA₂_eq, hcomb, hpos, hle⟩ :=
      planar_cholesky_exists hp hS₁ hS₂ hu hmin hv huv
    refine ⟨planarOrthogonalMatrix u v, planarOrthogonalMatrix_mem_orthogonalGroup hu hv huv,
      (TauCeti.cholesky A₁).1, (TauCeti.cholesky A₂).1,
      ![mixtureQuadObjective p S₁ S₂ u, planarSecondDiag p S₁ S₂ u v],
      ⟨(TauCeti.cholesky A₁).2.1, (TauCeti.cholesky A₁).2.2,
        hA₁_eq.symm.trans (TauCeti.cholesky_mul_transpose A₁).symm⟩,
      ⟨(TauCeti.cholesky A₂).2.1, (TauCeti.cholesky A₂).2.2,
        hA₂_eq.symm.trans (TauCeti.cholesky_mul_transpose A₂).symm⟩,
      hcomb, ?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact le_rfl
      · exact hle
      · exact absurd hij (by decide)
      · exact le_rfl
    · simpa using hpos
    · refine ⟨⟨u, hu, rfl⟩, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact hmin hx
  | succ k ih =>
    set m := k + 2
    obtain ⟨u, hu, hmin⟩ := exists_isMinOn_sphere_mixtureQuadObjective (by omega) p S₁ S₂
    obtain ⟨Q, hQ_orth, hQ_col0⟩ := exists_orthogonal_extension_firstCol hu
    let V : Matrix (Fin (m + 1)) (Fin m) ℝ := Matrix.of fun i j ↦ Q i j.succ
    have hQQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin (m + 1)) ℝ).mp hQ_orth
    have hVV : Vᵀ * V = 1 := by
      ext i j
      have h := congrFun (congrFun hQQ i.succ) j.succ
      simpa [V, Matrix.mul_apply, Matrix.one_apply] using h
    have hVu : ∀ j : Fin m, ⟪u, V.toEuclideanLin (EuclideanSpace.single j 1)⟫ = 0 := by
      intro j
      have h := congrFun (congrFun hQQ 0) j.succ
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
        (Fin.succ_ne_zero j).symm, ↓reduceIte] at h
      have hcol : (V.toEuclideanLin (EuclideanSpace.single j 1)).ofLp = fun i ↦ Q i j.succ := by
        ext i; simp [V, Matrix.toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single]
      rw [PiLp.inner_apply]
      simp only [hcol, RCLike.inner_apply, conj_trivial]
      calc ∑ i : Fin (m + 1), Q i j.succ * u i
          = ∑ i : Fin (m + 1), Q i 0 * Q i j.succ :=
              Finset.sum_congr rfl fun i _ ↦ by rw [hQ_col0 i, mul_comm]
        _ = 0 := h
    set T₁ := schurTailMatrix S₁ u V
    set T₂ := schurTailMatrix S₂ u V
    have hT₁_pos : T₁.PosDef := schurTailMatrix_posDef hS₁ hu hVV hVu
    have hT₂_pos : T₂.PosDef := schurTailMatrix_posDef hS₂ hu hVV hVu
    have hT_bound : ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
        mixtureQuadObjective p S₁ S₂ u ≤ mixtureQuadObjective p T₁ T₂ y := by
      intro y hy
      set v := V.toEuclideanLin y
      have hv_sphere : v ∈ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
        have hsq : ‖v‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq]
          have h1 : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).toEuclideanLin
              (V.toEuclideanLin y) = V.toEuclideanLin y := by
            ext r; simp
          have h2 := Matrix.inner_toEuclideanLin_toEuclideanLin V
            (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) y
          simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one, hVV] at h2
          rw [h1] at h2
          dsimp [v]
          rw [h2]
          have h3 : (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin y = y := by
            ext r; simp
          rw [h3, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp hy, one_pow]
        rw [mem_sphere_zero_iff_norm]
        nlinarith [norm_nonneg v]
      have huv_orth : ⟪u, v⟫ = 0 := by
        dsimp [v]
        rw [euclideanSpace_eq_sum_single y, map_sum, inner_sum]
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [map_smul, real_inner_smul_right, hVu j, mul_zero]
      have hmin_plane : ∀ x₁ x₂ : ℝ, x₁ ^ 2 + x₂ ^ 2 = 1 →
          mixtureQuadObjective p S₁ S₂ u ≤ mixtureQuadObjective p S₁ S₂ (x₁ • u + x₂ • v) := by
        intro x₁ x₂ hx
        apply hmin
        have hu_n : ‖u‖ = 1 := by simpa using hu
        have hv_n : ‖v‖ = 1 := by simpa using hv_sphere
        have hnsq : ‖x₁ • u + x₂ • v‖ ^ 2 = 1 := by
          rw [@norm_add_sq_real (EuclideanSpace ℝ (Fin (m + 1))), norm_smul, norm_smul,
            Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, hu_n, hv_n,
            real_inner_smul_left, real_inner_smul_right, huv_orth]
          linarith
        rw [mem_sphere_zero_iff_norm]
        nlinarith [norm_nonneg (x₁ • u + x₂ • v)]
      have hplanar := mixtureQuadObjective_le_planarSecondDiag hp hS₁ hS₂ hu hv_sphere
        huv_orth hmin_plane
      have hTy : mixtureQuadObjective p T₁ T₂ y = planarSecondDiag p S₁ S₂ u v := by
        simp only [mixtureQuadObjective_apply, planarSecondDiag_apply, T₁, T₂,
          schurTailMatrix_quad u V y, v]
      rwa [hTy]
    obtain ⟨O', hO'_orth, L₁', L₂', η', hL₁', hL₂', hcomb', hmono', hη'0_pos, hη'0_least⟩ :=
      ih (by omega) hT₁_pos hT₂_pos
    let W : Matrix (Fin (m + 1)) (Fin m) ℝ := V * O'
    let O : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.of fun i j ↦ Fin.cases (u i) (fun j' ↦ W i j') j
    have hO'O' : O'ᵀ * O' = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hO'_orth
    have hWW : Wᵀ * W = 1 := by
      calc Wᵀ * W = O'ᵀ * (Vᵀ * V) * O' := by
            simp only [W, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hVV, Matrix.mul_one, hO'O']
    have hWu : ∀ j' : Fin m, ⟪u, W.toEuclideanLin (EuclideanSpace.single j' 1)⟫ = 0 := by
      intro j'
      have hWj : W.toEuclideanLin (EuclideanSpace.single j' 1) =
          V.toEuclideanLin (O'.toEuclideanLin (EuclideanSpace.single j' 1)) := by
        change Matrix.toLpLin 2 2 (V * O') (EuclideanSpace.single j' 1) =
          Matrix.toLpLin 2 2 V (Matrix.toLpLin 2 2 O' (EuclideanSpace.single j' 1))
        rw [Matrix.toLpLin_mul 2 2 2 V O', LinearMap.comp_apply]
      rw [hWj]
      set z := O'.toEuclideanLin (EuclideanSpace.single j' 1)
      rw [euclideanSpace_eq_sum_single z, map_sum, inner_sum]
      exact Finset.sum_eq_zero fun l _ ↦ by
        rw [map_smul, real_inner_smul_right, hVu l, mul_zero]
    have hO_orth : O ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff']
      ext i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · have hn : ‖u‖ ^ 2 = 1 := by simp [mem_sphere_zero_iff_norm.mp hu]
        rw [EuclideanSpace.norm_sq_eq] at hn
        simpa [O, Matrix.mul_apply, Function.swap, Real.norm_eq_abs, sq_abs, sq] using hn
      · have horth_j := hWu j'
        have hcol : (W.toEuclideanLin (EuclideanSpace.single j' 1)).ofLp = fun r ↦ W r j' := by
          ext r; simp [Matrix.toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single]
        rw [PiLp.inner_apply] at horth_j
        simp only [hcol, RCLike.inner_apply, conj_trivial] at horth_j
        simpa [O, Matrix.mul_apply, Function.swap, Matrix.one_apply,
          (Fin.succ_ne_zero j').symm, mul_comm] using horth_j
      · have horth_i := hWu i'
        have hcol : (W.toEuclideanLin (EuclideanSpace.single i' 1)).ofLp = fun r ↦ W r i' := by
          ext r; simp [Matrix.toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single]
        rw [PiLp.inner_apply] at horth_i
        simp only [hcol, RCLike.inner_apply, conj_trivial] at horth_i
        simpa [O, Matrix.mul_apply, Function.swap, Matrix.one_apply, Fin.succ_ne_zero i']
          using horth_i
      · have h := congrFun (congrFun hWW i') j'
        simpa [O, Matrix.mul_apply, Function.swap, Matrix.one_apply] using h
    have hu_ne : u ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨u, hu⟩
    let c₁ : Fin m → ℝ := fun i' ↦
      ⟪W.toEuclideanLin (EuclideanSpace.single i' 1), S₁.toEuclideanLin u⟫ /
        Real.sqrt ⟪u, S₁.toEuclideanLin u⟫
    let c₂ : Fin m → ℝ := fun i' ↦
      ⟪W.toEuclideanLin (EuclideanSpace.single i' 1), S₂.toEuclideanLin u⟫ /
        Real.sqrt ⟪u, S₂.toEuclideanLin u⟫
    let L₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.of fun i j ↦
        Fin.cases
          (Fin.cases (Real.sqrt ⟪u, S₁.toEuclideanLin u⟫) (fun _ ↦ 0) j)
          (fun i' ↦ Fin.cases (c₁ i') (fun j' ↦ L₁' i' j') j) i
    let L₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.of fun i j ↦
        Fin.cases
          (Fin.cases (Real.sqrt ⟪u, S₂.toEuclideanLin u⟫) (fun _ ↦ 0) j)
          (fun i' ↦ Fin.cases (c₂ i') (fun j' ↦ L₂' i' j') j) i
    let η : Fin (m + 1) → ℝ := Fin.cases (mixtureQuadObjective p S₁ S₂ u) η'
    have hL_block : ∀ (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hS : S.PosDef)
        (L' : Matrix (Fin m) (Fin m) ℝ)
        (_hL'_tri : L'.IsLowerTriangular) (_hL'_diag : ∀ i', 0 < L' i' i')
        (_hL'_eq : O'ᵀ * schurTailMatrix S u V * O' = L' * L'ᵀ),
        let c : Fin m → ℝ := fun i' ↦
          ⟪W.toEuclideanLin (EuclideanSpace.single i' 1), S.toEuclideanLin u⟫ /
            Real.sqrt ⟪u, S.toEuclideanLin u⟫
        let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
          Matrix.of fun i j ↦
            Fin.cases
              (Fin.cases (Real.sqrt ⟪u, S.toEuclideanLin u⟫) (fun _ ↦ 0) j)
              (fun i' ↦ Fin.cases (c i') (fun j' ↦ L' i' j') j) i
        L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ Oᵀ * S * O = L * Lᵀ := by
      intro S hS L' hL'_tri hL'_diag hL'_eq c L
      have ha_pos : 0 < ⟪u, S.toEuclideanLin u⟫ := inner_toEuclideanLin_pos hS hu_ne
      have hra_pos : 0 < Real.sqrt ⟪u, S.toEuclideanLin u⟫ := Real.sqrt_pos.mpr ha_pos
      refine ⟨?_, ?_, ?_⟩
      · intro i j hij
        change i < j at hij
        refine Fin.cases (fun j _ hij ↦ ?_) (fun i' j _ hij ↦ ?_) i j hij hij
        · refine Fin.cases (fun hij ↦ absurd hij (lt_irrefl _)) (fun j' _ ↦ rfl) j hij
        · refine Fin.cases (fun hij ↦ absurd hij (Fin.not_lt_zero _)) (fun j' hij ↦ ?_) j hij
          exact hL'_tri (Fin.succ_lt_succ_iff.mp hij)
      · intro i
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · simpa [L] using hra_pos
        · simpa [L] using hL'_diag i'
      · have hOSO_entry : ∀ i j : Fin (m + 1), (Oᵀ * S * O) i j =
            ⟪O.toEuclideanLin (EuclideanSpace.single i 1),
              S.toEuclideanLin (O.toEuclideanLin (EuclideanSpace.single j 1))⟫ := by
          intro i j
          have hcol : ∀ k : Fin (m + 1),
              (O.toEuclideanLin (EuclideanSpace.single k 1)).ofLp = fun r ↦ O r k := by
            intro k; ext r
            simp [Matrix.toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single]
          rw [inner_toEuclideanLin_eq_dotProduct, hcol i, hcol j]
          simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
            Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
        have hO_col0 : O.toEuclideanLin (EuclideanSpace.single 0 1) = u := by
          ext r
          simp [O, Matrix.toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single, Function.swap]
        have hO_colSucc : ∀ j' : Fin m,
            O.toEuclideanLin (EuclideanSpace.single j'.succ 1) =
              W.toEuclideanLin (EuclideanSpace.single j' 1) := by
          intro j'
          ext r
          simp [O, Matrix.toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single, Function.swap]
        ext i j
        refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
        · rw [hOSO_entry 0 0, hO_col0]
          simp only [L, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
            Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, mul_zero,
            Finset.sum_const_zero, add_zero]
          exact (Real.mul_self_sqrt ha_pos.le).symm
        · rw [hOSO_entry 0 j'.succ, hO_col0, hO_colSucc j',
            inner_toEuclideanLin_symm hS.isHermitian u _]
          simp only [L, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
            Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, zero_mul,
            Finset.sum_const_zero, add_zero]
          exact (mul_div_cancel₀ _ hra_pos.ne').symm
        · rw [hOSO_entry i'.succ 0, hO_colSucc i', hO_col0]
          simp only [L, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
            Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, mul_zero,
            Finset.sum_const_zero, add_zero]
          exact (div_mul_cancel₀ _ hra_pos.ne').symm
        · have hLL' : (L * Lᵀ) i'.succ j'.succ = c i' * c j' + (L' * L'ᵀ) i' j' := by
            simp only [L, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
              Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ]
          rw [hLL', ← hL'_eq]
          let b : Fin m → ℝ := fun l ↦
            ⟪V.toEuclideanLin (EuclideanSpace.single l 1), S.toEuclideanLin u⟫
          have hW_b : ∀ k' : Fin m,
              (O'ᵀ *ᵥ b) k' =
                ⟪W.toEuclideanLin (EuclideanSpace.single k' 1), S.toEuclideanLin u⟫ := by
            intro k'
            have hWk : W.toEuclideanLin (EuclideanSpace.single k' 1) =
                V.toEuclideanLin (O'.toEuclideanLin (EuclideanSpace.single k' 1)) := by
              change Matrix.toLpLin 2 2 (V * O') (EuclideanSpace.single k' 1) =
                Matrix.toLpLin 2 2 V (Matrix.toLpLin 2 2 O' (EuclideanSpace.single k' 1))
              rw [Matrix.toLpLin_mul 2 2 2 V O', LinearMap.comp_apply]
            have hOk : O'.toEuclideanLin (EuclideanSpace.single k' 1) =
                ∑ l : Fin m, O' l k' • EuclideanSpace.single l 1 := by
              ext l
              simp only [ofLp_toLpLin, PiLp.ofLp_single, toLin'_apply, mulVec_single,
                MulOpposite.op_one, Pi.smul_apply, col_apply, one_smul, WithLp.ofLp_sum,
                WithLp.ofLp_smul, Finset.sum_apply, smul_eq_mul]
              rw [Finset.sum_eq_single l (fun b _ hbl ↦ by simp [hbl.symm])
                (fun hl ↦ absurd (Finset.mem_univ l) hl)]
              simp
            rw [hWk, hOk, map_sum, sum_inner]
            simp [Matrix.mulVec, dotProduct, real_inner_smul_left, b]
          have hOVSVO : (O'ᵀ * (Vᵀ * S * V) * O') i' j' = (Oᵀ * S * O) i'.succ j'.succ := by
            have h1 : O'ᵀ * (Vᵀ * S * V) * O' = Wᵀ * S * W := by
              simp only [W, Matrix.transpose_mul, Matrix.mul_assoc]
            rw [h1, hOSO_entry i'.succ j'.succ, hO_colSucc i', hO_colSucc j']
            have hcolW : ∀ k' : Fin m,
                (W.toEuclideanLin (EuclideanSpace.single k' 1)).ofLp = fun r ↦ W r k' := by
              intro k'; ext r
              simp [Matrix.toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single]
            rw [inner_toEuclideanLin_eq_dotProduct, hcolW i', hcolW j']
            simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
              Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
          have hrank1_entry :
              (O'ᵀ * ((⟪u, S.toEuclideanLin u⟫)⁻¹ • Matrix.vecMulVec b b) * O') i' j' =
                c i' * c j' := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
            have hvec : (O'ᵀ * Matrix.vecMulVec b b * O') i' j' =
                (O'ᵀ *ᵥ b) i' * (O'ᵀ *ᵥ b) j' := by
              simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
                Matrix.mulVec, dotProduct]
              calc ∑ x : Fin m, (∑ i : Fin m, O' i i' * (b i * b x)) * O' x j'
                  = ∑ x : Fin m, ∑ i : Fin m, (O' i i' * b i) * (O' x j' * b x) := by
                      refine Finset.sum_congr rfl fun x _ ↦ ?_
                      rw [Finset.sum_mul]
                      refine Finset.sum_congr rfl fun i _ ↦ by ring
                _ = ∑ i : Fin m, ∑ x : Fin m, (O' i i' * b i) * (O' x j' * b x) :=
                      Finset.sum_comm
                _ = (∑ i : Fin m, O' i i' * b i) * (∑ x : Fin m, O' x j' * b x) := by
                      rw [Finset.sum_mul]
                      refine Finset.sum_congr rfl fun i _ ↦ ?_
                      rw [Finset.mul_sum]
            rw [hvec, hW_b i', hW_b j']
            dsimp [c]
            have hsq : Real.sqrt ⟪u, S.toEuclideanLin u⟫ * Real.sqrt ⟪u, S.toEuclideanLin u⟫ =
                ⟪u, S.toEuclideanLin u⟫ := Real.mul_self_sqrt ha_pos.le
            calc (⟪u, S.toEuclideanLin u⟫)⁻¹ *
                    (⟪W.toEuclideanLin (EuclideanSpace.single i' 1), S.toEuclideanLin u⟫ *
                      ⟪W.toEuclideanLin (EuclideanSpace.single j' 1), S.toEuclideanLin u⟫)
                = (⟪W.toEuclideanLin (EuclideanSpace.single i' 1), S.toEuclideanLin u⟫ *
                    ⟪W.toEuclideanLin (EuclideanSpace.single j' 1), S.toEuclideanLin u⟫) /
                    (Real.sqrt ⟪u, S.toEuclideanLin u⟫ * Real.sqrt ⟪u, S.toEuclideanLin u⟫) := by
                  rw [hsq, div_eq_inv_mul, mul_comm]
              _ = (⟪W.toEuclideanLin (EuclideanSpace.single i' 1), S.toEuclideanLin u⟫ /
                    Real.sqrt ⟪u, S.toEuclideanLin u⟫) *
                    (⟪W.toEuclideanLin (EuclideanSpace.single j' 1), S.toEuclideanLin u⟫ /
                    Real.sqrt ⟪u, S.toEuclideanLin u⟫) := by
                  rw [div_mul_div_comm]
          have hsub : (O'ᵀ * schurTailMatrix S u V * O') i' j' =
              (O'ᵀ * (Vᵀ * S * V) * O') i' j' -
                (O'ᵀ * ((⟪u, S.toEuclideanLin u⟫)⁻¹ • Matrix.vecMulVec b b) * O') i' j' := by
            dsimp [schurTailMatrix]
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
          rw [hsub, hOVSVO, hrank1_entry]
          ring
    have hL₁_props := hL_block S₁ hS₁ L₁' hL₁'.1 hL₁'.2.1 hL₁'.2.2
    have hL₂_props := hL_block S₂ hS₂ L₂' hL₂'.1 hL₂'.2.1 hL₂'.2.2
    have hc_foc : ∀ i' : Fin m, p * c₁ i' + (1 - p) * c₂ i' = 0 := by
      intro i'
      set w := W.toEuclideanLin (EuclideanSpace.single i' 1)
      have hw_sphere : w ∈ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
        have hsq : ‖w‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq]
          have h1 : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).toEuclideanLin
              (W.toEuclideanLin (EuclideanSpace.single i' 1)) =
              W.toEuclideanLin (EuclideanSpace.single i' 1) := by
            ext r; simp
          have h2 := Matrix.inner_toEuclideanLin_toEuclideanLin W
            (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (EuclideanSpace.single i' 1)
          simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one, hWW] at h2
          rw [h1] at h2
          dsimp [w]
          rw [h2]
          have h3 : (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin
              (EuclideanSpace.single i' 1) = EuclideanSpace.single i' 1 := by
            ext r; simp
          rw [h3, real_inner_self_eq_norm_sq]
          simp
        rw [mem_sphere_zero_iff_norm]
        nlinarith [norm_nonneg w]
      have huw : ⟪u, w⟫ = 0 := hWu i'
      have hmin_circle : ∀ t : ℝ, mixtureQuadObjective p S₁ S₂ u ≤
          mixtureQuadObjective p S₁ S₂ ((Real.sqrt (1 + t ^ 2))⁻¹ • (u + t • w)) :=
        fun t ↦ hmin (sphere_curve_mem hu hw_sphere huw t)
      exact (circle_optimality_conditions hS₁ hS₂ hu hw_sphere huw hmin_circle).1
    refine ⟨O, hO_orth, L₁, L₂, η, hL₁_props, hL₂_props, ?_, ?_, ?_, ?_⟩
    · ext i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [L₁, L₂, η, mixtureQuadObjective_apply]
      · simp [L₁, L₂, η, (Fin.succ_ne_zero j').symm]
      · simpa [L₁, L₂, η] using hc_foc i'
      · have h := congrFun (congrFun hcomb' i') j'
        simpa [L₁, L₂, η, Matrix.diagonal_apply] using h
    · have hη0_le_η'0 : mixtureQuadObjective p S₁ S₂ u ≤ η' ⟨0, by omega⟩ := by
        obtain ⟨⟨y₀, hy₀, hy₀_eq⟩, _⟩ := hη'0_least
        rw [← hy₀_eq]
        exact hT_bound y₀ hy₀
      intro i j hij
      refine Fin.cases (fun j hij ↦ ?_) (fun i' j hij ↦ ?_) i j hij
      · refine Fin.cases (fun _ ↦ le_rfl) (fun j' _ ↦ ?_) j hij
        exact hη0_le_η'0.trans (hmono' (Fin.zero_le j'))
      · refine Fin.cases (fun hij ↦ absurd hij (Nat.not_le_of_gt (Fin.succ_pos i')))
          (fun j' hij ↦ hmono' (Fin.succ_le_succ_iff.mp hij)) j hij
    · simpa [η] using mixtureQuadObjective_pos hp hS₁ hS₂ hu_ne
    · change IsLeast (mixtureQuadObjective p S₁ S₂ '' sphere 0 1)
          (mixtureQuadObjective p S₁ S₂ u)
      refine ⟨⟨u, hu, rfl⟩, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact hmin hx

/-- **Arbitrary-dimension Cholesky change of basis** (`TauCeti.cholesky` formulation): for
$d \ge 2$, $S_1, S_2 \in \mathcal{S}_d^{++}$, and $p \in (0, 1)$, there exist
$O \in \mathcal{O}_d$, $A_1, A_2 : \mathrm{TauCeti.PosDefMatrix}\,d$ representing $O^\top S_1 O$
and $O^\top S_2 O$, and $\eta : \mathrm{Fin}\,d \to \mathbb{R}$ such that the `TauCeti.cholesky`
factors satisfy $p \mathrm{cholesky}(A_1) + (1 - p) \mathrm{cholesky}(A_2) = \mathrm{diag}(\eta)$
with $0 < \eta_0 \le \dots \le \eta_{d-1}$ and $\eta_0 = \min_{\mathbb{S}^{d-1}} f$. -/
theorem exists_orthogonal_tauCetiCholesky_diagonal {d : ℕ} (hd : 2 ≤ d)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    ∃ (O : Matrix (Fin d) (Fin d) ℝ), O ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
      ∃ (A₁ A₂ : TauCeti.PosDefMatrix d) (η : Fin d → ℝ),
        (A₁.1 : Matrix (Fin d) (Fin d) ℝ) = Oᵀ * S₁ * O ∧
        (A₂.1 : Matrix (Fin d) (Fin d) ℝ) = Oᵀ * S₂ * O ∧
        p • (TauCeti.cholesky A₁).1 + (1 - p) • (TauCeti.cholesky A₂).1 = Matrix.diagonal η ∧
        Monotone η ∧
        0 < η ⟨0, by omega⟩ ∧
        IsLeast (mixtureQuadObjective p S₁ S₂ '' sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
          (η ⟨0, by omega⟩) := by
  obtain ⟨O, hO, L₁, L₂, η, hL₁, hL₂, hcomb, hmono, hpos, hleast⟩ :=
    exists_orthogonal_cholesky_diagonal hd hp hS₁ hS₂
  have hO_unit : IsUnit O := @Unitary.isUnit_coe _ _ _ ⟨O, hO⟩
  have hOS₁ : (Oᵀ * S₁ * O).PosDef := by
    have : star O * S₁ * O = Oᵀ * S₁ * O := by simp [Matrix.star_eq_conjTranspose]
    rw [← this]
    exact hO_unit.posDef_star_left_conjugate_iff.mpr hS₁
  have hOS₂ : (Oᵀ * S₂ * O).PosDef := by
    have : star O * S₂ * O = Oᵀ * S₂ * O := by simp [Matrix.star_eq_conjTranspose]
    rw [← this]
    exact hO_unit.posDef_star_left_conjugate_iff.mpr hS₂
  let A₁ : TauCeti.PosDefMatrix d :=
    ⟨⟨Oᵀ * S₁ * O, Matrix.isHermitian_iff_isSelfAdjoint.mp hOS₁.isHermitian⟩, hOS₁⟩
  let A₂ : TauCeti.PosDefMatrix d :=
    ⟨⟨Oᵀ * S₂ * O, Matrix.isHermitian_iff_isSelfAdjoint.mp hOS₂.isHermitian⟩, hOS₂⟩
  have hL₁_eq : (TauCeti.cholesky A₁).1 = L₁ := by
    have := TauCeti.eq_cholesky_of_mul_transpose_self_eq A₁ ⟨L₁, hL₁.1, hL₁.2.1⟩ hL₁.2.2.symm
    exact congrArg Subtype.val this.symm
  have hL₂_eq : (TauCeti.cholesky A₂).1 = L₂ := by
    have := TauCeti.eq_cholesky_of_mul_transpose_self_eq A₂ ⟨L₂, hL₂.1, hL₂.2.1⟩ hL₂.2.2.symm
    exact congrArg Subtype.val this.symm
  refine ⟨O, hO, A₁, A₂, η, rfl, rfl, ?_, hmono, hpos, hleast⟩
  rwa [hL₁_eq, hL₂_eq]

/-! ### 2. Orthogonal Square-Root Coupling and Block PSD Equivalence -/

private lemma posDef_sqrt_inv_sandwich {d : ℕ} {Sigma T : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : Sigma.PosDef) (hT : T.PosDef) :
    ((CFC.sqrt Sigma)⁻¹ * T * (CFC.sqrt Sigma)⁻¹).PosDef := by
  have hunit : IsUnit ((CFC.sqrt Sigma)⁻¹ : Matrix (Fin d) (Fin d) ℝ) :=
    Matrix.isUnit_nonsing_inv_iff.2 (hSigma.isStrictlyPositive.isUnit_cfcSqrt Sigma)
  have hstar : star ((CFC.sqrt Sigma)⁻¹ : Matrix (Fin d) (Fin d) ℝ) = (CFC.sqrt Sigma)⁻¹ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_nonsing_inv,
      ← Matrix.star_eq_conjTranspose, (CFC.sqrt_nonneg Sigma).star_eq]
  have hconj := hunit.posDef_star_left_conjugate_iff.mpr hT
  rwa [hstar] at hconj

private lemma exists_orthogonal_sqrt_factorization_posDef {d : ℕ} (hd : 2 ≤ d)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    {Sigma Sigma₁ Sigma₂ : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : Sigma.PosDef) (hSigma₁ : Sigma₁.PosDef) (hSigma₂ : Sigma₂.PosDef)
    (hdir : ∀ ξ : EuclideanSpace ℝ (Fin d),
      Real.sqrt ⟪ξ, Sigma.toEuclideanLin ξ⟫ ≤
        p * Real.sqrt ⟪ξ, Sigma₁.toEuclideanLin ξ⟫ +
          (1 - p) * Real.sqrt ⟪ξ, Sigma₂.toEuclideanLin ξ⟫) :
    ∃ O ∈ Matrix.orthogonalGroup (Fin d) ℝ,
      let M₁ := CFC.sqrt Sigma₁
      let M₂ := CFC.sqrt Sigma₂ * O
      Sigma ≤ (p • M₁ + (1 - p) • M₂) * (p • M₁ + (1 - p) • M₂)ᵀ := by
  set R := CFC.sqrt Sigma
  have hR_symm : Rᵀ = R := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Sigma)).isHermitian.eq
  have hR_sq : R * R = Sigma := CFC.sqrt_mul_sqrt_self Sigma hSigma.posSemidef.nonneg
  have hR_unit : IsUnit R := hSigma.isStrictlyPositive.isUnit_cfcSqrt Sigma
  have hR_det : R.det ≠ 0 := isUnit_iff_ne_zero.mp (Matrix.isUnit_iff_isUnit_det R |>.mp hR_unit)
  have hRinv_symm : R⁻¹ᵀ = R⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_nonsing_inv,
      Matrix.conjTranspose_eq_transpose_of_trivial, hR_symm]
  set S₁ := R⁻¹ * Sigma₁ * R⁻¹
  set S₂ := R⁻¹ * Sigma₂ * R⁻¹
  have hS₁ : S₁.PosDef := posDef_sqrt_inv_sandwich hSigma hSigma₁
  have hS₂ : S₂.PosDef := posDef_sqrt_inv_sandwich hSigma hSigma₂
  obtain ⟨Q, hQ, L₁, L₂, η, hL₁, hL₂, hcomb, hmono, _, hη0_least⟩ :=
    exists_orthogonal_cholesky_diagonal hd hp hS₁ hS₂
  have hη0_ge_one : 1 ≤ η ⟨0, by omega⟩ := by
    obtain ⟨⟨u, hu, hu_eq⟩, _⟩ := hη0_least
    rw [← hu_eq]
    set ξ := R⁻¹.toEuclideanLin u
    have hξ_Sigma : ⟪ξ, Sigma.toEuclideanLin ξ⟫ = 1 := by
      have h1 : ⟪R⁻¹.toEuclideanLin u, Sigma.toEuclideanLin (R⁻¹.toEuclideanLin u)⟫ =
          ⟪u, (R⁻¹ᵀ * Sigma * R⁻¹).toEuclideanLin u⟫ := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.inner_toEuclideanLin_toEuclideanLin R⁻¹ Sigma u
      rw [h1, hRinv_symm]
      have hRR : R⁻¹ * Sigma * R⁻¹ = 1 := by
        rw [← hR_sq, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hR_det),
          Matrix.one_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hR_det)]
      rw [hRR]
      have hone : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin u = u := by
        ext k; simp
      rw [hone, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp hu, one_pow]
    have hξ_S₁ : ⟪ξ, Sigma₁.toEuclideanLin ξ⟫ = ⟪u, S₁.toEuclideanLin u⟫ := by
      have := Matrix.inner_toEuclideanLin_toEuclideanLin R⁻¹ Sigma₁ u
      simpa [S₁, Matrix.conjTranspose_eq_transpose_of_trivial, hRinv_symm] using this
    have hξ_S₂ : ⟪ξ, Sigma₂.toEuclideanLin ξ⟫ = ⟪u, S₂.toEuclideanLin u⟫ := by
      have := Matrix.inner_toEuclideanLin_toEuclideanLin R⁻¹ Sigma₂ u
      simpa [S₂, Matrix.conjTranspose_eq_transpose_of_trivial, hRinv_symm] using this
    have hd_u : Real.sqrt ⟪ξ, Sigma.toEuclideanLin ξ⟫ ≤
        p * Real.sqrt ⟪ξ, Sigma₁.toEuclideanLin ξ⟫ +
          (1 - p) * Real.sqrt ⟪ξ, Sigma₂.toEuclideanLin ξ⟫ := hdir ξ
    rw [hξ_Sigma, Real.sqrt_one, hξ_S₁, hξ_S₂] at hd_u
    simpa [mixtureQuadObjective_apply] using hd_u
  have hη_ge_one : ∀ i : Fin d, 1 ≤ η i := by
    have : NeZero d := ⟨by omega⟩
    exact fun i ↦ hη0_ge_one.trans (hmono (Fin.zero_le i))
  set N₁ := R * Q * L₁
  set N₂ := R * Q * L₂
  have hQ_orth : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hQ
  have hN_gram : ∀ (Sigma_i : Matrix (Fin d) (Fin d) ℝ) (L_i : Matrix (Fin d) (Fin d) ℝ),
      Qᵀ * (R⁻¹ * Sigma_i * R⁻¹) * Q = L_i * L_iᵀ →
      (R * Q * L_i) * (R * Q * L_i)ᵀ = Sigma_i := by
    intro Sigma_i L_i hL_i
    have hQL : Q * (L_i * L_iᵀ) * Qᵀ = R⁻¹ * Sigma_i * R⁻¹ := by
      rw [← hL_i]
      calc Q * (Qᵀ * (R⁻¹ * Sigma_i * R⁻¹) * Q) * Qᵀ
          = (Q * Qᵀ) * (R⁻¹ * Sigma_i * R⁻¹) * (Q * Qᵀ) := by simp only [Matrix.mul_assoc]
        _ = R⁻¹ * Sigma_i * R⁻¹ := by rw [hQ_orth, Matrix.one_mul, Matrix.mul_one]
    calc (R * Q * L_i) * (R * Q * L_i)ᵀ
        = R * (Q * (L_i * L_iᵀ) * Qᵀ) * R := by
            simp only [Matrix.transpose_mul, hR_symm, Matrix.mul_assoc]
      _ = (R * R⁻¹) * Sigma_i * (R⁻¹ * R) := by rw [hQL]; simp only [Matrix.mul_assoc]
      _ = Sigma_i := by
          rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hR_det),
            Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hR_det),
            Matrix.one_mul, Matrix.mul_one]
  have hN₁_gram : N₁ * N₁ᵀ = Sigma₁ := hN_gram Sigma₁ L₁ hL₁.2.2
  have hN₂_gram : N₂ * N₂ᵀ = Sigma₂ := hN_gram Sigma₂ L₂ hL₂.2.2
  have hN_le : Sigma ≤ (p • N₁ + (1 - p) • N₂) * (p • N₁ + (1 - p) • N₂)ᵀ := by
    have havg : p • N₁ + (1 - p) • N₂ = R * Q * Matrix.diagonal η := by
      calc p • (R * Q * L₁) + (1 - p) • (R * Q * L₂)
          = R * Q * (p • L₁ + (1 - p) • L₂) := by
              rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
        _ = R * Q * Matrix.diagonal η := by rw [hcomb]
    rw [havg]
    have hrhs : (R * Q * Matrix.diagonal η) * (R * Q * Matrix.diagonal η)ᵀ =
        R * (Q * Matrix.diagonal (fun i ↦ η i ^ 2) * Qᵀ) * R := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose, hR_symm]
      have hdiag_sq : Matrix.diagonal η * Matrix.diagonal η =
          Matrix.diagonal (fun i ↦ η i ^ 2) := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; ext i; ring
      calc R * Q * Matrix.diagonal η * (Matrix.diagonal η * (Qᵀ * R))
          = R * (Q * (Matrix.diagonal η * Matrix.diagonal η) * Qᵀ) * R := by
              simp only [Matrix.mul_assoc]
        _ = R * (Q * Matrix.diagonal (fun i ↦ η i ^ 2) * Qᵀ) * R := by rw [hdiag_sq]
    rw [hrhs, Matrix.le_iff]
    have hdiff : R * (Q * Matrix.diagonal (fun i ↦ η i ^ 2) * Qᵀ) * R - Sigma =
        R * Q * Matrix.diagonal (fun i ↦ η i ^ 2 - 1) * (R * Q)ᵀ := by
      rw [Matrix.transpose_mul, hR_symm]
      have h1 : Sigma = R * (Q * 1 * Qᵀ) * R := by
        rw [Matrix.mul_one, hQ_orth, Matrix.mul_one, hR_sq]
      conv_lhs => rw [h1]
      have hsub_diag : Matrix.diagonal (fun i ↦ η i ^ 2) - (1 : Matrix (Fin d) (Fin d) ℝ) =
          Matrix.diagonal (fun i ↦ η i ^ 2 - 1) := by
        rw [← Matrix.diagonal_one, ← Matrix.diagonal_sub]
      calc R * (Q * Matrix.diagonal (fun i ↦ η i ^ 2) * Qᵀ) * R - R * (Q * 1 * Qᵀ) * R
          = R * (Q * (Matrix.diagonal (fun i ↦ η i ^ 2) - 1) * Qᵀ) * R := by
              simp only [Matrix.mul_sub, Matrix.sub_mul]
        _ = R * Q * Matrix.diagonal (fun i ↦ η i ^ 2 - 1) * (Qᵀ * R) := by
              rw [hsub_diag]; simp only [Matrix.mul_assoc]
    rw [hdiff]
    have hdiag_psd : (Matrix.diagonal fun i : Fin d ↦ η i ^ 2 - 1).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      have hi := hη_ge_one i
      nlinarith
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hdiag_psd.mul_mul_conjTranspose_same (R * Q)
  have hN₁_det : N₁.det ≠ 0 := by
    intro h0
    have hdet := congrArg Matrix.det hN₁_gram
    rw [Matrix.det_mul, Matrix.det_transpose, h0, zero_mul] at hdet
    exact hSigma₁.det_pos.ne hdet
  have hN₂_det : N₂.det ≠ 0 := by
    intro h0
    have hdet := congrArg Matrix.det hN₂_gram
    rw [Matrix.det_mul, Matrix.det_transpose, h0, zero_mul] at hdet
    exact hSigma₂.det_pos.ne hdet
  let g₁ : Matrix.GeneralLinearGroup (Fin d) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero N₁ hN₁_det
  let g₂ : Matrix.GeneralLinearGroup (Fin d) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero N₂ hN₂_det
  let U₁ : Matrix.orthogonalGroup (Fin d) ℝ := Units.polarUnitary g₁
  let U₂ : Matrix.orthogonalGroup (Fin d) ℝ := Units.polarUnitary g₂
  have hN₁_polar : CFC.sqrt Sigma₁ * (U₁ : Matrix (Fin d) (Fin d) ℝ) = N₁ := by
    have hp1 := Units.sqrt_mul_star_mul_polarUnitary g₁
    have hstar1 : (g₁ : Matrix (Fin d) (Fin d) ℝ) * star (g₁ : Matrix (Fin d) (Fin d) ℝ) =
        Sigma₁ := by
      simpa [g₁, Matrix.star_eq_conjTranspose] using hN₁_gram
    rwa [hstar1] at hp1
  have hN₂_polar : CFC.sqrt Sigma₂ * (U₂ : Matrix (Fin d) (Fin d) ℝ) = N₂ := by
    have hp2 := Units.sqrt_mul_star_mul_polarUnitary g₂
    have hstar2 : (g₂ : Matrix (Fin d) (Fin d) ℝ) * star (g₂ : Matrix (Fin d) (Fin d) ℝ) =
        Sigma₂ := by
      simpa [g₂, Matrix.star_eq_conjTranspose] using hN₂_gram
    rwa [hstar2] at hp2
  let O_grp : Matrix.orthogonalGroup (Fin d) ℝ := U₂ * U₁⁻¹
  refine ⟨(O_grp : Matrix (Fin d) (Fin d) ℝ), O_grp.2, ?_⟩
  intro M₁ M₂
  have hU₁_orth : (U₁ : Matrix (Fin d) (Fin d) ℝ)ᵀ * (U₁ : Matrix (Fin d) (Fin d) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp U₁.2
  have hU₁_orth' : (U₁ : Matrix (Fin d) (Fin d) ℝ) * (U₁ : Matrix (Fin d) (Fin d) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp U₁.2
  have hO_coe : (O_grp : Matrix (Fin d) (Fin d) ℝ) =
      (U₂ : Matrix (Fin d) (Fin d) ℝ) * (U₁ : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
    rfl
  have hprod_eq : (p • M₁ + (1 - p) • M₂) * (p • M₁ + (1 - p) • M₂)ᵀ =
      (p • N₁ + (1 - p) • N₂) * (p • N₁ + (1 - p) • N₂)ᵀ := by
    have hfactor : p • M₁ + (1 - p) • M₂ =
        (p • N₁ + (1 - p) • N₂) * (U₁ : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
      congr 1
      · rw [← hN₁_polar, Matrix.mul_assoc, hU₁_orth', Matrix.mul_one]
      · rw [← hN₂_polar]
        simp only [M₂, hO_coe, Matrix.mul_assoc]
    rw [hfactor, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc (p • N₁ + (1 - p) • N₂) * (U₁ : Matrix (Fin d) (Fin d) ℝ)ᵀ *
            ((U₁ : Matrix (Fin d) (Fin d) ℝ) * (p • N₁ + (1 - p) • N₂)ᵀ)
        = (p • N₁ + (1 - p) • N₂) *
            ((U₁ : Matrix (Fin d) (Fin d) ℝ)ᵀ * (U₁ : Matrix (Fin d) (Fin d) ℝ)) *
            (p • N₁ + (1 - p) • N₂)ᵀ := by simp only [Matrix.mul_assoc]
      _ = (p • N₁ + (1 - p) • N₂) * (p • N₁ + (1 - p) • N₂)ᵀ := by
            rw [hU₁_orth, Matrix.mul_one]
  rwa [hprod_eq]

private lemma continuousOn_matrix_cfcSqrt {d : ℕ} :
    ContinuousOn (CFC.sqrt : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) {A | 0 ≤ A} := by
  open scoped Matrix.Norms.L2Operator in
  let := Matrix.l2OpNormedAlgebraReal (n := Fin d) (𝕜 := ℝ)
  exact CFC.continuousOn_sqrt

/-- **Orthogonal square-root coupling for positive semidefinite matrices**: for any $d \in
\mathbb{N}$, mixing weight $p \in (0, 1)$, and positive semidefinite matrices
$\Sigma, \Sigma_1, \Sigma_2 \in \mathcal{S}_d^+$ (possibly singular), if
$$\forall \xi \in \mathbb{R}^d,\quad
  \sqrt{\langle \xi, \Sigma \xi \rangle} \le
  p \sqrt{\langle \xi, \Sigma_1 \xi \rangle} + (1 - p) \sqrt{\langle \xi, \Sigma_2 \xi \rangle},$$
then there exists an orthogonal matrix $O \in \mathcal{O}_d$ such that, setting
$M_1 = \Sigma_1^{1/2}$ and $M_2 = \Sigma_2^{1/2} O$, one has $M_1 M_1^\top = \Sigma_1$,
$M_2 M_2^\top = \Sigma_2$, and
$$\Sigma \le (p M_1 + (1 - p) M_2)(p M_1 + (1 - p) M_2)^\top.$$ -/
theorem exists_orthogonal_sqrt_factorization_of_directional_le {d : ℕ}
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    {Sigma Sigma₁ Sigma₂ : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : Sigma.PosSemidef) (hSigma₁ : Sigma₁.PosSemidef) (hSigma₂ : Sigma₂.PosSemidef)
    (hdir : ∀ ξ : EuclideanSpace ℝ (Fin d),
      Real.sqrt ⟪ξ, Sigma.toEuclideanLin ξ⟫ ≤
        p * Real.sqrt ⟪ξ, Sigma₁.toEuclideanLin ξ⟫ +
          (1 - p) * Real.sqrt ⟪ξ, Sigma₂.toEuclideanLin ξ⟫) :
    ∃ O ∈ Matrix.orthogonalGroup (Fin d) ℝ,
      let M₁ := CFC.sqrt Sigma₁
      let M₂ := CFC.sqrt Sigma₂ * O
      M₁ * M₁ᵀ = Sigma₁ ∧ M₂ * M₂ᵀ = Sigma₂ ∧
        Sigma ≤ (p • M₁ + (1 - p) • M₂) * (p • M₁ + (1 - p) • M₂)ᵀ := by
  have hM₁_gram : CFC.sqrt Sigma₁ * (CFC.sqrt Sigma₁)ᵀ = Sigma₁ :=
    hSigma₁.sqrt_mul_transpose_sqrt
  have hM₂_gram : ∀ O ∈ Matrix.orthogonalGroup (Fin d) ℝ,
      (CFC.sqrt Sigma₂ * O) * (CFC.sqrt Sigma₂ * O)ᵀ = Sigma₂ := by
    intro O hO
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (CFC.sqrt Sigma₂) O Oᵀ,
      (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hO, Matrix.mul_one]
    exact hSigma₂.sqrt_mul_transpose_sqrt
  rcases Nat.lt_or_ge d 2 with hd_lt | hd_ge
  · interval_cases d
    · refine ⟨1, Submonoid.one_mem _, ?_⟩
      refine ⟨hM₁_gram, hM₂_gram 1 (Submonoid.one_mem _), ?_⟩
      rw [Matrix.le_iff]
      have h0 : (p • CFC.sqrt Sigma₁ + (1 - p) • (CFC.sqrt Sigma₂ * 1)) *
          (p • CFC.sqrt Sigma₁ + (1 - p) • (CFC.sqrt Sigma₂ * 1))ᵀ - Sigma = 0 :=
        Subsingleton.elim _ _
      rw [h0]
      exact Matrix.PosSemidef.zero
    · refine ⟨1, Submonoid.one_mem _, ?_⟩
      refine ⟨hM₁_gram, hM₂_gram 1 (Submonoid.one_mem _), ?_⟩
      rw [Matrix.mul_one]
      let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
      have hquad_entry : ∀ A : Matrix (Fin 1) (Fin 1) ℝ, ⟪e₀, A.toEuclideanLin e₀⟫ = A 0 0 := by
        intro A
        simp [e₀, inner_toEuclideanLin_eq_dotProduct, EuclideanSpace.single, PiLp.ofLp_single]
      have hsqrt_entry : ∀ {A : Matrix (Fin 1) (Fin 1) ℝ} (hA : A.PosSemidef),
          (CFC.sqrt A) 0 0 = Real.sqrt (A 0 0) := by
        intro A hA
        have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
        have h00 := congrFun (congrFun hsq 0) 0
        simp only [Matrix.mul_apply, Fin.sum_univ_one] at h00
        have hnn : 0 ≤ (CFC.sqrt A) 0 0 :=
          (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).diag_nonneg
        rw [← h00, ← sq, Real.sqrt_sq hnn]
      have hd0 := hdir e₀
      rw [hquad_entry, hquad_entry, hquad_entry, ← hsqrt_entry hSigma₁,
        ← hsqrt_entry hSigma₂] at hd0
      have hSigma00_nn : 0 ≤ Sigma 0 0 := hSigma.diag_nonneg
      have hrhs_nn : 0 ≤ p * (CFC.sqrt Sigma₁) 0 0 + (1 - p) * (CFC.sqrt Sigma₂) 0 0 :=
        (Real.sqrt_nonneg _).trans hd0
      have hsq_le : Sigma 0 0 ≤ (p * (CFC.sqrt Sigma₁) 0 0 + (1 - p) * (CFC.sqrt Sigma₂) 0 0) ^ 2 :=
        by
          have hm := mul_le_mul hd0 hd0 (Real.sqrt_nonneg _) hrhs_nn
          rwa [Real.mul_self_sqrt hSigma00_nn, ← sq] at hm
      rw [Matrix.le_iff]
      set D := (p • CFC.sqrt Sigma₁ + (1 - p) • CFC.sqrt Sigma₂) *
        (p • CFC.sqrt Sigma₁ + (1 - p) • CFC.sqrt Sigma₂)ᵀ - Sigma
      have hD_symm : D.IsHermitian := by
        rw [Matrix.isHermitian_iff_isSymm]
        ext i j; fin_cases i; fin_cases j; rfl
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hD_symm fun x ↦ ?_
      simp only [Fin.sum_univ_one, dotProduct, Matrix.mulVec, star_trivial]
      have hD00 : 0 ≤ D 0 0 := by
        simp only [D, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.add_apply,
          Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
        linarith [sq (p * (CFC.sqrt Sigma₁) 0 0 + (1 - p) * (CFC.sqrt Sigma₂) 0 0)]
      have : x 0 * (D 0 0 * x 0) = D 0 0 * x 0 ^ 2 := by ring
      rw [this]
      exact mul_nonneg hD00 (sq_nonneg _)
  · have : NeZero d := ⟨by omega⟩
    let ε : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
    have hε_pos : ∀ m, 0 < ε m := fun m ↦ by dsimp [ε]; positivity
    have hε_tendsto : Tendsto ε atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hreg_dir : ∀ (m : ℕ) (ξ : EuclideanSpace ℝ (Fin d)),
        Real.sqrt ⟪ξ, (Sigma + ε m • 1).toEuclideanLin ξ⟫ ≤
          p * Real.sqrt ⟪ξ, (Sigma₁ + ε m • 1).toEuclideanLin ξ⟫ +
            (1 - p) * Real.sqrt ⟪ξ, (Sigma₂ + ε m • 1).toEuclideanLin ξ⟫ := by
      intro m ξ
      have hadd_I : ∀ A : Matrix (Fin d) (Fin d) ℝ,
          ⟪ξ, (A + ε m • 1).toEuclideanLin ξ⟫ = ⟪ξ, A.toEuclideanLin ξ⟫ + ε m * ‖ξ‖ ^ 2 := by
        intro A
        rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right,
          real_inner_smul_right]
        have hone : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ = ξ := by
          ext k; simp
        rw [hone, real_inner_self_eq_norm_sq]
      rw [hadd_I, hadd_I, hadd_I]
      exact sqrt_add_le_convex_combination
        (inner_toEuclideanLin_nonneg hSigma ξ)
        (inner_toEuclideanLin_nonneg hSigma₁ ξ)
        (inner_toEuclideanLin_nonneg hSigma₂ ξ)
        hp.1.le hp.2.le (hdir ξ) (mul_nonneg (hε_pos m).le (sq_nonneg _))
    have hreg_ex : ∀ m : ℕ, ∃ O ∈ Matrix.orthogonalGroup (Fin d) ℝ,
        Sigma + ε m • 1 ≤
          (p • CFC.sqrt (Sigma₁ + ε m • 1) + (1 - p) • (CFC.sqrt (Sigma₂ + ε m • 1) * O)) *
            (p • CFC.sqrt (Sigma₁ + ε m • 1) + (1 - p) • (CFC.sqrt (Sigma₂ + ε m • 1) * O))ᵀ := by
      intro m
      exact exists_orthogonal_sqrt_factorization_posDef hd_ge hp
        (Matrix.PosDef.posSemidef_add hSigma (Matrix.PosDef.one.smul (hε_pos m)))
        (Matrix.PosDef.posSemidef_add hSigma₁ (Matrix.PosDef.one.smul (hε_pos m)))
        (Matrix.PosDef.posSemidef_add hSigma₂ (Matrix.PosDef.one.smul (hε_pos m)))
        (hreg_dir m)
    choose O_seq hO_mem hO_le using hreg_ex
    have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) := inferInstance
    obtain ⟨O_hat, hO_hat_mem, φ, hφ_mono, hφ_lim⟩ :=
      TauCeti.Matrix.isCompact_unitaryGroup.tendsto_subseq hO_mem
    have hsqrt_lim : ∀ {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef),
        Tendsto (fun k ↦ CFC.sqrt (A + ε (φ k) • (1 : Matrix (Fin d) (Fin d) ℝ)))
          atTop (𝓝 (CFC.sqrt A)) := by
      intro A hA
      have hA_lim : Tendsto (fun k ↦ A + ε (φ k) • (1 : Matrix (Fin d) (Fin d) ℝ))
          atTop (𝓝 A) := by
        simpa using tendsto_const_nhds.add
          ((hε_tendsto.comp hφ_mono.tendsto_atTop).smul_const (1 : Matrix (Fin d) (Fin d) ℝ))
      have hA_mem : ∀ k, A + ε (φ k) • (1 : Matrix (Fin d) (Fin d) ℝ) ∈
          {B : Matrix (Fin d) (Fin d) ℝ | 0 ≤ B} := fun k ↦
        Matrix.nonneg_iff_posSemidef.mpr
          (hA.add (Matrix.PosSemidef.one.smul (hε_pos (φ k)).le))
      exact (continuousOn_matrix_cfcSqrt.continuousWithinAt
        (Matrix.nonneg_iff_posSemidef.mpr hA)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hA_lim
            (Eventually.of_forall hA_mem))
    have hM₁_lim := hsqrt_lim hSigma₁
    have hM₂_lim : Tendsto
        (fun k ↦ CFC.sqrt (Sigma₂ + ε (φ k) • (1 : Matrix (Fin d) (Fin d) ℝ)) * O_seq (φ k))
        atTop (𝓝 (CFC.sqrt Sigma₂ * O_hat)) :=
      (hsqrt_lim hSigma₂).mul hφ_lim
    have hlhs_lim : Tendsto (fun k ↦ Sigma + ε (φ k) • (1 : Matrix (Fin d) (Fin d) ℝ))
        atTop (𝓝 Sigma) := by
      simpa using tendsto_const_nhds.add
        ((hε_tendsto.comp hφ_mono.tendsto_atTop).smul_const (1 : Matrix (Fin d) (Fin d) ℝ))
    have hcomb_lim : Tendsto
        (fun k ↦ p • CFC.sqrt (Sigma₁ + ε (φ k) • 1) +
          (1 - p) • (CFC.sqrt (Sigma₂ + ε (φ k) • 1) * O_seq (φ k)))
        atTop (𝓝 (p • CFC.sqrt Sigma₁ + (1 - p) • (CFC.sqrt Sigma₂ * O_hat))) :=
      (hM₁_lim.const_smul p).add (hM₂_lim.const_smul (1 - p))
    have hcomb_tr_lim : Tendsto
        (fun k ↦ (p • CFC.sqrt (Sigma₁ + ε (φ k) • 1) +
          (1 - p) • (CFC.sqrt (Sigma₂ + ε (φ k) • 1) * O_seq (φ k)))ᵀ)
        atTop (𝓝 (p • CFC.sqrt Sigma₁ + (1 - p) • (CFC.sqrt Sigma₂ * O_hat))ᵀ) :=
      (continuous_matrix fun i j ↦ continuous_apply_apply j i).continuousAt.tendsto.comp
        hcomb_lim
    have hrhs_lim : Tendsto
        (fun k ↦
          (p • CFC.sqrt (Sigma₁ + ε (φ k) • 1) +
              (1 - p) • (CFC.sqrt (Sigma₂ + ε (φ k) • 1) * O_seq (φ k))) *
            (p • CFC.sqrt (Sigma₁ + ε (φ k) • 1) +
              (1 - p) • (CFC.sqrt (Sigma₂ + ε (φ k) • 1) * O_seq (φ k)))ᵀ)
        atTop
        (𝓝 ((p • CFC.sqrt Sigma₁ + (1 - p) • (CFC.sqrt Sigma₂ * O_hat)) *
          (p • CFC.sqrt Sigma₁ + (1 - p) • (CFC.sqrt Sigma₂ * O_hat))ᵀ)) :=
      hcomb_lim.mul hcomb_tr_lim
    have hlim_ineq := le_of_tendsto_of_tendsto hlhs_lim hrhs_lim
      (Eventually.of_forall fun k ↦ hO_le (φ k))
    exact ⟨O_hat, hO_hat_mem, hM₁_gram, hM₂_gram O_hat hO_hat_mem, hlim_ineq⟩

/-- The $d \times 2d$ block projection matrix $P = (p I_d \ \ (1 - p) I_d)$ from the Jourdain–Pagès
coupling condition. -/
def mixtureWeightMatrix (d : ℕ) (p : ℝ) : Matrix (Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromCols (p • (1 : Matrix (Fin d) (Fin d) ℝ)) ((1 - p) • (1 : Matrix (Fin d) (Fin d) ℝ))

theorem mixtureWeightMatrix_def (d : ℕ) (p : ℝ) :
    mixtureWeightMatrix d p =
      Matrix.fromCols (p • (1 : Matrix (Fin d) (Fin d) ℝ))
        ((1 - p) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rfl

@[simp, grind =]
theorem mixtureWeightMatrix_apply_inl {d : ℕ} (p : ℝ) (i j : Fin d) :
    mixtureWeightMatrix d p i (Sum.inl j) = p * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  simp [mixtureWeightMatrix]

@[simp, grind =]
theorem mixtureWeightMatrix_apply_inr {d : ℕ} (p : ℝ) (i j : Fin d) :
    mixtureWeightMatrix d p i (Sum.inr j) = (1 - p) * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  simp [mixtureWeightMatrix]

private lemma mixtureWeightMatrix_sandwich {d : ℕ} (p : ℝ)
    (Sigma₁ C D Sigma₂ : Matrix (Fin d) (Fin d) ℝ) :
    mixtureWeightMatrix d p * Matrix.fromBlocks Sigma₁ C D Sigma₂ *
        (mixtureWeightMatrix d p)ᵀ =
      (p ^ 2) • Sigma₁ + (p * (1 - p)) • C + (p * (1 - p)) • D + ((1 - p) ^ 2) • Sigma₂ := by
  rw [mixtureWeightMatrix_def, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromBlocks,
    Matrix.fromCols_mul_fromRows]
  have hp_tr : (p • (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ = p • 1 := by
    rw [Matrix.transpose_smul, Matrix.transpose_one]
  have h1p_tr : ((1 - p) • (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ = (1 - p) • 1 := by
    rw [Matrix.transpose_smul, Matrix.transpose_one]
  rw [hp_tr, h1p_tr]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Necessity of the Jourdain–Pagès block PSD condition**: for any $d \in \mathbb{N}$,
$p \in (0, 1)$, and positive semidefinite matrices $\Sigma, \Sigma_1, \Sigma_2 \in \mathcal{S}_d^+$
(including singular matrices), the directional square-root inequality implies the existence of a
cross-covariance block $C \in \mathcal{M}_d(\mathbb{R})$ such that the $2d \times 2d$ block matrix
$\Gamma = \begin{pmatrix} \Sigma_1 & C \\ C^\top & \Sigma_2 \end{pmatrix}$ is positive semidefinite
and $\Sigma \le P \Gamma P^\top$ where $P = (p I_d \ \ (1 - p) I_d)$. -/
theorem exists_block_posSemidef_of_directional_sqrt_le {d : ℕ}
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    {Sigma Sigma₁ Sigma₂ : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : Sigma.PosSemidef) (hSigma₁ : Sigma₁.PosSemidef) (hSigma₂ : Sigma₂.PosSemidef)
    (hdir : ∀ ξ : EuclideanSpace ℝ (Fin d),
      Real.sqrt ⟪ξ, Sigma.toEuclideanLin ξ⟫ ≤
        p * Real.sqrt ⟪ξ, Sigma₁.toEuclideanLin ξ⟫ +
          (1 - p) * Real.sqrt ⟪ξ, Sigma₂.toEuclideanLin ξ⟫) :
    ∃ C : Matrix (Fin d) (Fin d) ℝ,
      (Matrix.fromBlocks Sigma₁ C Cᵀ Sigma₂).PosSemidef ∧
        Sigma ≤ mixtureWeightMatrix d p * Matrix.fromBlocks Sigma₁ C Cᵀ Sigma₂ *
          (mixtureWeightMatrix d p)ᵀ := by
  obtain ⟨O, hO, hM₁_gram, hM₂_gram, hSigma_le⟩ :=
    exists_orthogonal_sqrt_factorization_of_directional_le hp hSigma hSigma₁ hSigma₂ hdir
  set M₁ := CFC.sqrt Sigma₁
  set M₂ := CFC.sqrt Sigma₂ * O
  refine ⟨M₁ * M₂ᵀ, ?_, ?_⟩
  · have hGamma_fac : Matrix.fromBlocks Sigma₁ (M₁ * M₂ᵀ) (M₁ * M₂ᵀ)ᵀ Sigma₂ =
        Matrix.fromRows M₁ M₂ * (Matrix.fromRows M₁ M₂)ᵀ := by
      have htr : (M₁ * M₂ᵀ)ᵀ = M₂ * M₁ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols, hM₁_gram, hM₂_gram, htr]
    rw [hGamma_fac, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_self_mul_conjTranspose (Matrix.fromRows M₁ M₂)
  · have hP_eq : mixtureWeightMatrix d p *
          Matrix.fromBlocks Sigma₁ (M₁ * M₂ᵀ) (M₁ * M₂ᵀ)ᵀ Sigma₂ * (mixtureWeightMatrix d p)ᵀ =
        (p • M₁ + (1 - p) • M₂) * (p • M₁ + (1 - p) • M₂)ᵀ := by
      rw [mixtureWeightMatrix_sandwich]
      simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
        Matrix.mul_smul, hM₁_gram, hM₂_gram]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rwa [hP_eq]

/-- **Sufficiency of the Jourdain–Pagès block PSD condition**: if there exists a matrix $C$ such
that $\Gamma = \begin{pmatrix} \Sigma_1 & C \\ C^\top & \Sigma_2 \end{pmatrix}$ is positive
semidefinite and $\Sigma \le P \Gamma P^\top$ with $p \in [0, 1]$, then the directional square-root
inequality holds for every $\xi \in \mathbb{R}^d$. -/
theorem directional_sqrt_le_of_block_posSemidef {d : ℕ}
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Sigma Sigma₁ Sigma₂ C : Matrix (Fin d) (Fin d) ℝ}
    (hΓ : (Matrix.fromBlocks Sigma₁ C Cᵀ Sigma₂).PosSemidef)
    (hle : Sigma ≤ mixtureWeightMatrix d p * Matrix.fromBlocks Sigma₁ C Cᵀ Sigma₂ *
      (mixtureWeightMatrix d p)ᵀ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    Real.sqrt ⟪ξ, Sigma.toEuclideanLin ξ⟫ ≤
      p * Real.sqrt ⟪ξ, Sigma₁.toEuclideanLin ξ⟫ +
        (1 - p) * Real.sqrt ⟪ξ, Sigma₂.toEuclideanLin ξ⟫ := by
  by_cases hξ_pos : 0 < ⟪ξ, Sigma.toEuclideanLin ξ⟫
  · have hSigma₁_psd : Sigma₁.PosSemidef := by
      have hsub := hΓ.submatrix (Sum.inl : Fin d → Fin d ⊕ Fin d)
      have heq : (Matrix.fromBlocks Sigma₁ C Cᵀ Sigma₂).submatrix Sum.inl Sum.inl = Sigma₁ := by
        ext i j; rfl
      rwa [heq] at hsub
    have hSigma₂_psd : Sigma₂.PosSemidef := by
      have hsub := hΓ.submatrix (Sum.inr : Fin d → Fin d ⊕ Fin d)
      have heq : (Matrix.fromBlocks Sigma₁ C Cᵀ Sigma₂).submatrix Sum.inr Sum.inr = Sigma₂ := by
        ext i j; rfl
      rwa [heq] at hsub
    set q₁ := ⟪ξ, Sigma₁.toEuclideanLin ξ⟫
    set q₂ := ⟪ξ, Sigma₂.toEuclideanLin ξ⟫
    set q₁₂ := ⟪ξ, C.toEuclideanLin ξ⟫
    have hq₁_nn : 0 ≤ q₁ := inner_toEuclideanLin_nonneg hSigma₁_psd ξ
    have hq₂_nn : 0 ≤ q₂ := inner_toEuclideanLin_nonneg hSigma₂_psd ξ
    have hquad_2x2 : ∀ a b : ℝ, 0 ≤ a ^ 2 * q₁ + 2 * a * b * q₁₂ + b ^ 2 * q₂ := by
      intro a b
      let z : Fin d ⊕ Fin d → ℝ := Sum.elim (a • ξ.ofLp) (b • ξ.ofLp)
      have hz := hΓ.dotProduct_mulVec_nonneg z
      rw [star_trivial, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block] at hz
      have hcomp_inl : z ∘ Sum.inl = a • ξ.ofLp := rfl
      have hcomp_inr : z ∘ Sum.inr = b • ξ.ofLp := rfl
      rw [hcomp_inl, hcomp_inr] at hz
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_add, Matrix.mulVec_smul,
        smul_dotProduct, dotProduct_smul, smul_eq_mul] at hz
      have hCt : ξ.ofLp ⬝ᵥ Cᵀ *ᵥ ξ.ofLp = q₁₂ := by
        calc ξ.ofLp ⬝ᵥ Cᵀ *ᵥ ξ.ofLp
            = (C *ᵥ ξ.ofLp) ⬝ᵥ ξ.ofLp := by
                rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
          _ = ξ.ofLp ⬝ᵥ C *ᵥ ξ.ofLp := dotProduct_comm _ _
          _ = q₁₂ := (inner_toEuclideanLin_eq_dotProduct C ξ ξ).symm
      have hq1_eq : ξ.ofLp ⬝ᵥ Sigma₁ *ᵥ ξ.ofLp = q₁ :=
        (inner_toEuclideanLin_eq_dotProduct Sigma₁ ξ ξ).symm
      have hq2_eq : ξ.ofLp ⬝ᵥ Sigma₂ *ᵥ ξ.ofLp = q₂ :=
        (inner_toEuclideanLin_eq_dotProduct Sigma₂ ξ ξ).symm
      have hq12_eq : ξ.ofLp ⬝ᵥ C *ᵥ ξ.ofLp = q₁₂ :=
        (inner_toEuclideanLin_eq_dotProduct C ξ ξ).symm
      rw [hq1_eq, hq12_eq, hCt, hq2_eq] at hz
      linarith
    have hcs : q₁₂ ≤ Real.sqrt q₁ * Real.sqrt q₂ := by
      by_cases hq₁_zero : q₁ = 0
      · have hlin : ∀ a : ℝ, 0 ≤ 2 * a * (-1) * q₁₂ + q₂ := by
          intro a
          simpa [hq₁_zero] using hquad_2x2 a (-1)
        have hq₁₂_zero : q₁₂ = 0 := by
          by_contra hne
          have h := hlin ((q₂ + 1) / (2 * q₁₂))
          have : 2 * ((q₂ + 1) / (2 * q₁₂)) * (-1) * q₁₂ = -(q₂ + 1) := by
            field_simp [hne]
          linarith
        rw [hq₁_zero, hq₁₂_zero, Real.sqrt_zero, zero_mul]
      · have hq₁_pos : 0 < q₁ := lt_of_le_of_ne hq₁_nn (Ne.symm hq₁_zero)
        have hd := hquad_2x2 (-q₁₂) q₁
        have hsq_le : q₁₂ ^ 2 ≤ q₁ * q₂ := by
          have : 0 ≤ q₁ * (q₁ * q₂ - q₁₂ ^ 2) := by linarith
          have := nonneg_of_mul_nonneg_right this hq₁_pos
          linarith
        by_cases hq₁₂_nn : 0 ≤ q₁₂
        · rw [← Real.sqrt_sq hq₁₂_nn, ← Real.sqrt_mul hq₁_nn]
          exact Real.sqrt_le_sqrt hsq_le
        · exact le_trans (le_of_lt (lt_of_not_ge hq₁₂_nn)) (by positivity)
    have hSigma_le_P : ⟪ξ, Sigma.toEuclideanLin ξ⟫ ≤
        ⟪ξ, (mixtureWeightMatrix d p * Matrix.fromBlocks Sigma₁ C Cᵀ Sigma₂ *
          (mixtureWeightMatrix d p)ᵀ).toEuclideanLin ξ⟫ := by
      have hdiff_nn := inner_toEuclideanLin_nonneg (Matrix.le_iff.mp hle) ξ
      have hsub : (mixtureWeightMatrix d p * Matrix.fromBlocks Sigma₁ C Cᵀ Sigma₂ *
            (mixtureWeightMatrix d p)ᵀ - Sigma).toEuclideanLin ξ =
          (mixtureWeightMatrix d p * Matrix.fromBlocks Sigma₁ C Cᵀ Sigma₂ *
            (mixtureWeightMatrix d p)ᵀ).toEuclideanLin ξ - Sigma.toEuclideanLin ξ := by
        rw [map_sub, LinearMap.sub_apply]
      rw [hsub, inner_sub_right] at hdiff_nn
      linarith
    have hP_quad : ⟪ξ, (mixtureWeightMatrix d p * Matrix.fromBlocks Sigma₁ C Cᵀ Sigma₂ *
          (mixtureWeightMatrix d p)ᵀ).toEuclideanLin ξ⟫ =
        p ^ 2 * q₁ + 2 * p * (1 - p) * q₁₂ + (1 - p) ^ 2 * q₂ := by
      rw [mixtureWeightMatrix_sandwich]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right,
        real_inner_smul_right]
      have hCt : ⟪ξ, Cᵀ.toEuclideanLin ξ⟫ = q₁₂ := by
        rw [inner_toEuclideanLin_eq_dotProduct, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose, dotProduct_comm, ← inner_toEuclideanLin_eq_dotProduct]
      rw [hCt]
      dsimp [q₁, q₂, q₁₂]
      ring
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    have hrhs_nn : 0 ≤ p * Real.sqrt q₁ + (1 - p) * Real.sqrt q₂ := by positivity
    rw [← Real.sqrt_sq hrhs_nn]
    refine Real.sqrt_le_sqrt ?_
    have hrhs_sq : (p * Real.sqrt q₁ + (1 - p) * Real.sqrt q₂) ^ 2 =
        p ^ 2 * q₁ + 2 * p * (1 - p) * (Real.sqrt q₁ * Real.sqrt q₂) + (1 - p) ^ 2 * q₂ := by
      calc (p * Real.sqrt q₁ + (1 - p) * Real.sqrt q₂) ^ 2
          = p ^ 2 * Real.sqrt q₁ ^ 2 + 2 * p * (1 - p) * (Real.sqrt q₁ * Real.sqrt q₂) +
              (1 - p) ^ 2 * Real.sqrt q₂ ^ 2 := by ring
        _ = p ^ 2 * q₁ + 2 * p * (1 - p) * (Real.sqrt q₁ * Real.sqrt q₂) + (1 - p) ^ 2 * q₂ := by
            rw [Real.sq_sqrt hq₁_nn, Real.sq_sqrt hq₂_nn]
    have hprod_nn : 0 ≤ 2 * p * (1 - p) := by positivity
    nlinarith [hSigma_le_P, hP_quad, hrhs_sq, mul_le_mul_of_nonneg_left hcs hprod_nn]
  · have h0 : Real.sqrt ⟪ξ, Sigma.toEuclideanLin ξ⟫ = 0 :=
      Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hξ_pos)
    rw [h0]
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    positivity

/-- **Exact equivalence between the directional square-root inequality and the Jourdain–Pagès
block PSD coupling condition** for arbitrary (possibly singular) positive semidefinite matrices
$\Sigma, \Sigma_1, \Sigma_2 \in \mathcal{S}_d^+$ and mixing weight $p \in (0, 1)$ in any dimension
$d \in \mathbb{N}$. -/
theorem directional_sqrt_le_iff_exists_block_posSemidef {d : ℕ}
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    {Sigma Sigma₁ Sigma₂ : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : Sigma.PosSemidef) (hSigma₁ : Sigma₁.PosSemidef) (hSigma₂ : Sigma₂.PosSemidef) :
    (∀ ξ : EuclideanSpace ℝ (Fin d),
      Real.sqrt ⟪ξ, Sigma.toEuclideanLin ξ⟫ ≤
        p * Real.sqrt ⟪ξ, Sigma₁.toEuclideanLin ξ⟫ +
          (1 - p) * Real.sqrt ⟪ξ, Sigma₂.toEuclideanLin ξ⟫) ↔
    (∃ C : Matrix (Fin d) (Fin d) ℝ,
      (Matrix.fromBlocks Sigma₁ C Cᵀ Sigma₂).PosSemidef ∧
        Sigma ≤ mixtureWeightMatrix d p * Matrix.fromBlocks Sigma₁ C Cᵀ Sigma₂ *
          (mixtureWeightMatrix d p)ᵀ) :=
  ⟨exists_block_posSemidef_of_directional_sqrt_le hp hSigma hSigma₁ hSigma₂,
    fun ⟨_C, hΓ, hle⟩ ξ ↦ directional_sqrt_le_of_block_posSemidef hp.1.le hp.2.le hΓ hle ξ⟩

end Papers.arxiv_2610_07404
