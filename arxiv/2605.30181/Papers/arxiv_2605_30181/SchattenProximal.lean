module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongbiao Thomas Wang, Chi-Kwong Li,
   Lek-Heng Lim, "Generalized matrix nearness problems II", arXiv:2605.30181,
   https://arxiv.org/abs/2605.30181. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import Papers.arxiv_2605_30181.Defs

import PaperLib.Analysis.Matrix.MatrixShrinkage
import PaperLib.Analysis.Matrix.VonNeumannTrace
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Minima Attainment and Schatten Proximal Updates (Section 5.2)

This module formalizes Section 5.2 (lines 954–1145) of Wang, Li, and Lim,
"Generalized matrix nearness problems II" (`arXiv:2605.30181`):
1. **Minima attainment (Proposition 5.4)**: Coercivity and orthogonal
   projection attainment across all structured constraint families of Section 1 (excluding the
   positive semidefinite cone) and Sections 3.3–3.4.
2. **Nuclear-norm proximal update (Lemma 5.5)**: Soft-thresholding at `1 / μ`.
3. **Spectral-norm proximal update (Lemma 5.6 — repaired)**: Clipped simplex
   projection `σ_* i = if i < l then max 0 ((∑_{j < l} σ_j - 1 / μ) / l) else σ i`, proved
   optimal via von Neumann's trace inequality.
4. **Schatten `p`-norm proximal update (Lemma 5.7)**: Existence, uniqueness, and
   proximal optimality for `1 < p < ∞` via `p * x ^ (p - 1) + μ * (x - σ_i) = 0`.
5. **Unified Schatten proximal operator (Algorithm 3)**:
   `schattenProxUpdate p μ M` unifying `p = 1`, `p = ⊤`, and `1 < p < ⊤`.
-/

public section

namespace Papers.arxiv_2605_30181

open scoped ENNReal Kronecker Matrix Matrix.Norms.Frobenius

/-! ### 1. Coercive Matrix Norms and Attainment Infrastructure (Proposition 5.4) -/

section CoerciveNorm

variable {m n : Type*} [Fintype m] [Fintype n]

/-- A real matrix function `f : Matrix m n ℝ → ℝ` is a *coercive continuous norm* if it is
nonnegative, vanishes at `0`, satisfies the triangle inequality, is continuous, and dominates a
positive multiple of the Frobenius norm. -/
def IsCoerciveMatrixNorm (f : Matrix m n ℝ → ℝ) : Prop :=
  (∀ X, 0 ≤ f X) ∧ f 0 = 0 ∧ (∀ X Y, f (X + Y) ≤ f X + f Y) ∧
    Continuous f ∧ ∃ c : ℝ, 0 < c ∧ ∀ X, c * ‖X‖ ≤ f X

/-- Definitional expansion of `IsCoerciveMatrixNorm`. -/
theorem isCoerciveMatrixNorm_def (f : Matrix m n ℝ → ℝ) :
    IsCoerciveMatrixNorm f ↔
      (∀ X, 0 ≤ f X) ∧ f 0 = 0 ∧ (∀ X Y, f (X + Y) ≤ f X + f Y) ∧
        Continuous f ∧ ∃ c : ℝ, 0 < c ∧ ∀ X, c * ‖X‖ ≤ f X :=
  Iff.rfl

private lemma frobenius_norm_le_sqrt_card_mul_spectralNorm [DecidableEq n] (X : Matrix m n ℝ) :
    ‖X‖ ≤ √(Fintype.card n : ℝ) * Matrix.spectralNorm X := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Matrix.spectralNorm_nonneg X))
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← Matrix.frobeniusBilin_self_eq_norm_sq,
    Matrix.frobeniusBilin_apply, Finset.sum_comm]
  have hcol (j : n) : ∑ i : m, X i j * X i j ≤ Matrix.spectralNorm X ^ 2 := by
    let ej : EuclideanSpace ℝ n := EuclideanSpace.single j 1
    have hv := Matrix.norm_toEuclideanLin_le_spectralNorm X ej
    have hej_norm : ‖ej‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simp [ej])
    rw [hej_norm, mul_one] at hv
    have hcoord : ‖X.toEuclideanLin ej‖ ^ 2 = ∑ i : m, X i j * X i j := by
      rw [EuclideanSpace.real_norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (X.toEuclideanLin ej).ofLp i = X i j := by
        simp [ej, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      rw [hi, sq]
    linarith [pow_le_pow_left₀ (norm_nonneg _) hv 2]
  exact (Finset.sum_le_sum fun j _ ↦ hcol j).trans_eq (by simp)

/-- Every extended Schatten `p`-norm (`1 ≤ p ≤ ⊤`) is a coercive continuous matrix norm. -/
theorem isCoerciveMatrixNorm_schattenExtendedNorm [DecidableEq n] {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsCoerciveMatrixNorm (schattenExtendedNorm p (m := m) (n := n)) := by
  have hspec_le (X : Matrix m n ℝ) : Matrix.spectralNorm X ≤ schattenExtendedNorm p X := by
    by_cases htop : p = ⊤
    · simp [htop]
    · by_cases hone : p = 1
      · rw [hone, schattenExtendedNorm_one, Matrix.spectralNorm_eq_l2OpNorm]
        exact Matrix.l2_opNorm_le_nuclearNorm X
      · rw [schattenExtendedNorm_of_ne_top_ne_one htop hone, Matrix.spectralNorm_eq_l2OpNorm]
        exact Matrix.l2_opNorm_le_schattenNorm
          (ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' htop) X
  have hneg (X : Matrix m n ℝ) : schattenExtendedNorm p (-X) = schattenExtendedNorm p X := by
    by_cases htop : p = ⊤; · simp [htop]
    by_cases hone : p = 1; · simp [hone]
    rw [schattenExtendedNorm_of_ne_top_ne_one htop hone,
      schattenExtendedNorm_of_ne_top_ne_one htop hone, ← neg_one_smul ℝ X]
    simpa using Matrix.schattenNorm_smul
      (ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' htop) (-1 : ℝ) X
  have hadd (X Y : Matrix m n ℝ) :
      schattenExtendedNorm p (X + Y) ≤ schattenExtendedNorm p X + schattenExtendedNorm p Y := by
    by_cases htop : p = ⊤; · simpa [htop] using Matrix.spectralNorm_add_le X Y
    by_cases hone : p = 1; · simpa [hone] using Matrix.nuclearNorm_add_le X Y
    simp only [schattenExtendedNorm_of_ne_top_ne_one htop hone]
    exact Matrix.schattenNorm_add_le (by simpa using ENNReal.toReal_mono htop hp) X Y
  have hup (Z : Matrix m n ℝ) : schattenExtendedNorm p Z ≤ √(Fintype.card n : ℝ) * ‖Z‖ := by
    by_cases htop : p = ⊤
    · rw [htop, schattenExtendedNorm_top]
      rcases isEmpty_or_nonempty n with hn | hn
      · have hZ0 : Z = 0 := by ext i j; exact hn.elim j
        rw [hZ0]; simp
      · have h1 : (1 : ℝ) ≤ √(Fintype.card n : ℝ) :=
          Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr Fintype.card_pos)
        exact (Matrix.spectralNorm_le_frobenius_norm Z).trans (by nlinarith [norm_nonneg Z])
    · have hle_nuc : schattenExtendedNorm p Z ≤ Matrix.nuclearNorm Z := by
        by_cases hone : p = 1; · simp [hone]
        rw [schattenExtendedNorm_of_ne_top_ne_one htop hone]
        have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono htop hp
        exact (Matrix.schattenNorm_anti_left zero_lt_one hp1 Z).trans_eq
          (by rw [Matrix.schattenNorm_one, Matrix.nuclearNorm_eq_sum_singularValues])
      exact hle_nuc.trans ((Matrix.nuclearNorm_le_sqrt_rank_mul_frobenius Z).trans
        (by gcongr; exact_mod_cast Z.rank_le_card_width))
  refine ⟨fun X ↦ (Matrix.spectralNorm_nonneg X).trans (hspec_le X), ?_, hadd, ?_, ?_⟩
  · by_cases htop : p = ⊤; · simp [htop]
    by_cases hone : p = 1; · simp [hone]
    rw [schattenExtendedNorm_of_ne_top_ne_one htop hone]
    exact Matrix.schattenNorm_zero (ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' htop)
  · refine (LipschitzWith.of_dist_le_mul (K := ⟨√(Fintype.card n : ℝ), Real.sqrt_nonneg _⟩)
      fun X Y ↦ ?_).continuous
    rw [Real.dist_eq, dist_eq_norm]
    have h1 := hadd (X - Y) Y; rw [sub_add_cancel] at h1
    have h2 := hadd (Y - X) X; rw [sub_add_cancel, show Y - X = -(X - Y) by abel, hneg] at h2
    exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans (hup (X - Y))
  · rcases isEmpty_or_nonempty n with hn | hn
    · refine ⟨1, zero_lt_one, fun X ↦ ?_⟩
      have hX0 : X = 0 := by ext i j; exact hn.elim j
      rw [hX0, norm_zero, mul_zero]; exact (Matrix.spectralNorm_nonneg 0).trans (hspec_le 0)
    · have hpos : 0 < √(Fintype.card n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
      refine ⟨(√(Fintype.card n : ℝ))⁻¹, inv_pos.mpr hpos, fun X ↦ ?_⟩
      rw [inv_mul_le_iff₀ hpos]
      exact (frobenius_norm_le_sqrt_card_mul_spectralNorm X).trans
        (mul_le_mul_of_nonneg_left (hspec_le X) hpos.le)

end CoerciveNorm

section AttainmentHelpers

/-- Linear equivalence between `Matrix p q ℝ` and `EuclideanSpace ℝ (p × q)`. -/
def matVecEquiv (p q : Type*) : Matrix p q ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (p × q) where
  toFun X := WithLp.toLp 2 (fun ij : p × q ↦ X ij.1 ij.2)
  invFun v := Matrix.of fun i j ↦ v.ofLp (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The two-sided matrix multiplication linear map `X ↦ B * X * C`. -/
def mulRightLeftLin {m n p q : Type*} [Fintype p] [Fintype q]
    (B : Matrix m p ℝ) (C : Matrix q n ℝ) : Matrix p q ℝ →ₗ[ℝ] Matrix m n ℝ where
  toFun X := B * X * C
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' r X := by simp [Matrix.mul_smul, Matrix.smul_mul]

/-- The nullspace `{X | B * X * C = 0}` of `X ↦ B * X * C`. -/
def kernelSubspace {m n p q : Type*} [Fintype p] [Fintype q]
    (B : Matrix m p ℝ) (C : Matrix q n ℝ) : Submodule ℝ (Matrix p q ℝ) :=
  LinearMap.ker (mulRightLeftLin B C)

/-- Orthogonal projection onto `{X | B * X * C = 0}ᗮ` in Frobenius geometry. -/
noncomputable def orthProjKernelOrth {m n p q : Type*} [Fintype p] [Fintype q]
    (B : Matrix m p ℝ) (C : Matrix q n ℝ) : Matrix p q ℝ →ₗ[ℝ] Matrix p q ℝ :=
  let V := (kernelSubspace B C).map (matVecEquiv p q).toLinearMap
  (matVecEquiv p q).symm.toLinearMap ∘ₗ Vᗮ.starProjection.toLinearMap ∘ₗ
    (matVecEquiv p q).toLinearMap

private lemma orthProjKernelOrth_mem {m n p q : Type*} [Fintype p] [Fintype q]
    (B : Matrix m p ℝ) (C : Matrix q n ℝ) (X : Matrix p q ℝ) :
    orthProjKernelOrth B C X ∈
      ((kernelSubspace B C).map (matVecEquiv p q).toLinearMap)ᗮ.comap
        (matVecEquiv p q).toLinearMap :=
  Submodule.starProjection_apply_mem
    ((kernelSubspace B C).map (matVecEquiv p q).toLinearMap)ᗮ (matVecEquiv p q X)

private lemma mul_orthProjKernelOrth_mul {m n p q : Type*} [Fintype p] [Fintype q]
    (B : Matrix m p ℝ) (C : Matrix q n ℝ) (X : Matrix p q ℝ) :
    B * orthProjKernelOrth B C X * C = B * X * C := by
  let V := (kernelSubspace B C).map (matVecEquiv p q).toLinearMap
  have hmem : matVecEquiv p q X - Vᗮ.starProjection (matVecEquiv p q X) ∈ V := by
    have h := Vᗮ.sub_starProjection_mem_orthogonal (matVecEquiv p q X)
    rwa [Submodule.orthogonal_orthogonal] at h
  rcases Submodule.mem_map.mp hmem with ⟨Z, hZ, hZeq⟩
  have hdiff : X - orthProjKernelOrth B C X = Z :=
    (matVecEquiv p q).injective (by simpa [orthProjKernelOrth, V] using hZeq.symm)
  change B * Z * C = 0 at hZ
  exact (sub_eq_zero.mp (by rw [← Matrix.sub_mul, ← Matrix.mul_sub, hdiff, hZ])).symm

private lemma norm_matVecEquiv {p q : Type*} [Fintype p] [Fintype q] (Y : Matrix p q ℝ) :
    ‖matVecEquiv p q Y‖ = ‖Y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, ← Matrix.frobeniusBilin_self_eq_norm_sq,
    Matrix.frobeniusBilin_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change Y i j ^ 2 = Y i j * Y i j; ring

private lemma exists_coercive_bound_on_orth {m n p q : Type*}
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (B : Matrix m p ℝ) (C : Matrix q n ℝ) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ Y : Matrix p q ℝ,
      Y ∈ ((kernelSubspace B C).map (matVecEquiv p q).toLinearMap)ᗮ.comap
        (matVecEquiv p q).toLinearMap → ‖Y‖ ≤ M₀ * ‖B * Y * C‖ := by
  let V := (kernelSubspace B C).map (matVecEquiv p q).toLinearMap
  let W : Submodule ℝ (Matrix p q ℝ) := Vᗮ.comap (matVecEquiv p q).toLinearMap
  let S₁ : Set (Matrix p q ℝ) := Metric.sphere 0 1 ∩ (W : Set (Matrix p q ℝ))
  have hunit_mem {Y : Matrix p q ℝ} (hY : Y ∈ W) (hY0 : Y ≠ 0) : ‖Y‖⁻¹ • Y ∈ S₁ := by
    refine ⟨?_, W.smul_mem _ hY⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg Y)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hY0)]
  rcases S₁.eq_empty_or_nonempty with hS₁_empty | hS₁_ne
  · refine ⟨1, zero_lt_one, fun Y hY ↦ ?_⟩
    by_cases hY0 : Y = 0
    · simp [hY0]
    · exact absurd (hS₁_empty ▸ hunit_mem hY hY0) (Set.notMem_empty _)
  · have hS₁_comp : IsCompact S₁ :=
      (isCompact_sphere (0 : Matrix p q ℝ) 1).inter_right W.isClosed_of_finiteDimensional
    have hcont : Continuous (fun Y : Matrix p q ℝ ↦ ‖B * Y * C‖) :=
      continuous_norm.comp (mulRightLeftLin B C).continuous_of_finiteDimensional
    obtain ⟨Y₀, hY₀_mem, hY₀_min⟩ := hS₁_comp.exists_isMinOn hS₁_ne hcont.continuousOn
    have hpos : 0 < ‖B * Y₀ * C‖ := by
      refine norm_pos_iff.mpr fun h0 ↦ ?_
      have hvV : matVecEquiv p q Y₀ ∈ V := Submodule.mem_map_of_mem h0
      have hbot : matVecEquiv p q Y₀ ∈ V ⊓ Vᗮ := ⟨hvV, hY₀_mem.2⟩
      rw [Submodule.inf_orthogonal_eq_bot V] at hbot
      have hY₀_zero : Y₀ = 0 := (matVecEquiv p q).injective (hbot.trans (map_zero _).symm)
      have h1 : ‖Y₀‖ = 1 := mem_sphere_zero_iff_norm.mp hY₀_mem.1
      rw [hY₀_zero, norm_zero] at h1; exact zero_ne_one h1
    refine ⟨1 / ‖B * Y₀ * C‖, one_div_pos.mpr hpos, fun Y hY ↦ ?_⟩
    by_cases hY0 : Y = 0
    · simp [hY0]
    · have hle : ‖B * Y₀ * C‖ ≤ ‖B * (‖Y‖⁻¹ • Y) * C‖ := hY₀_min (hunit_mem hY hY0)
      rw [Matrix.mul_smul, Matrix.smul_mul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg Y))] at hle
      have hmul := (le_inv_mul_iff₀ (norm_pos_iff.mpr hY0)).mp hle
      calc ‖Y‖ = (‖Y‖ * ‖B * Y₀ * C‖) * (1 / ‖B * Y₀ * C‖) := by field_simp [hpos.ne']
        _ ≤ ‖B * Y * C‖ * (1 / ‖B * Y₀ * C‖) :=
            mul_le_mul_of_nonneg_right hmul (one_div_nonneg.mpr hpos.le)
        _ = (1 / ‖B * Y₀ * C‖) * ‖B * Y * C‖ := mul_comm _ _

/-- **General attainment lemma**: if `f` is a coercive continuous matrix
norm, `S` is nonempty, and `orthProjKernelOrth B C '' S` is closed, then `X ↦ f (A - B * X * C)`
attains its minimum on `S`. -/
theorem exists_isNearnessMinimizer_of_isClosed_proj {m n p q : Type*}
    [Fintype m] [Fintype n] [Fintype p] [Fintype q] {f : Matrix m n ℝ → ℝ}
    (hf : IsCoerciveMatrixNorm f) (A : Matrix m n ℝ) (B : Matrix m p ℝ) (C : Matrix q n ℝ)
    {S : Set (Matrix p q ℝ)} (hS_ne : S.Nonempty)
    (hS_proj : IsClosed (orthProjKernelOrth B C '' S)) :
    ∃ Xstar ∈ S, IsNearnessMinimizer f A B C S Xstar := by
  rcases hf with ⟨_, _, _, hf_cont, c, hc_pos, hc_bound⟩
  obtain ⟨M₀, hM₀_pos, hL_coerc⟩ := exists_coercive_bound_on_orth B C
  let π := orthProjKernelOrth B C; obtain ⟨X₀, hX₀⟩ := hS_ne
  let Y₀ := π X₀; let α := f (A - B * Y₀ * C)
  let K : Set (Matrix p q ℝ) := (π '' S) ∩ {Y | f (A - B * Y * C) ≤ α}
  have hcont_obj : Continuous (fun Y : Matrix p q ℝ ↦ f (A - B * Y * C)) :=
    hf_cont.comp (continuous_const.sub (mulRightLeftLin B C).continuous_of_finiteDimensional)
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Matrix p q ℝ)]
    refine ⟨M₀ * (‖A‖ + |α| / c), fun Y ⟨⟨X, _, hYX⟩, hYα⟩ ↦ ?_⟩
    subst hYX
    have h1 : ‖A - B * (π X) * C‖ ≤ |α| / c := by
      rw [le_div_iff₀ hc_pos]; linarith [(hc_bound _).trans hYα, le_abs_self α]
    have h2 : ‖B * (π X) * C‖ ≤ ‖A‖ + |α| / c := by
      rw [show B * (π X) * C = A - (A - B * (π X) * C) by abel]
      linarith [norm_sub_le A (A - B * (π X) * C)]
    rw [mem_closedBall_zero_iff]
    exact (hL_coerc (π X) (orthProjKernelOrth_mem B C X)).trans
      (mul_le_mul_of_nonneg_left h2 hM₀_pos.le)
  obtain ⟨Ystar, hYstarK, hYstar_min⟩ :=
    (Metric.isCompact_of_isClosed_isBounded
      (hS_proj.inter (isClosed_le hcont_obj continuous_const)) hK_bdd).exists_isMinOn
      ⟨Y₀, ⟨⟨X₀, hX₀, rfl⟩, le_rfl⟩⟩ (Continuous.continuousOn hcont_obj)
  obtain ⟨Xstar, hXstarS, rfl⟩ := hYstarK.1
  refine ⟨Xstar, hXstarS, hXstarS, fun X hX ↦ ?_⟩; dsimp only [Set.mem_ofPred_eq]
  rw [← mul_orthProjKernelOrth_mul B C Xstar, ← mul_orthProjKernelOrth_mul B C X]
  by_cases hle : f (A - B * (π X) * C) ≤ α
  · exact hYstar_min ⟨⟨X, hX, rfl⟩, hle⟩
  · push Not at hle; exact hYstarK.2.trans hle.le

/-- Attainment corollary for nonempty compact constraint sets `S`. -/
theorem exists_isNearnessMinimizer_of_isCompact {m n p q : Type*}
    [Fintype m] [Fintype n] [Fintype p] [Fintype q] {f : Matrix m n ℝ → ℝ}
    (hf : IsCoerciveMatrixNorm f) (A : Matrix m n ℝ) (B : Matrix m p ℝ) (C : Matrix q n ℝ)
    {S : Set (Matrix p q ℝ)} (hS_ne : S.Nonempty) (hS_comp : IsCompact S) :
    ∃ Xstar ∈ S, IsNearnessMinimizer f A B C S Xstar :=
  exists_isNearnessMinimizer_of_isClosed_proj hf A B C hS_ne
    (hS_comp.image (orthProjKernelOrth B C).continuous_of_finiteDimensional).isClosed

/-- Attainment corollary whenever `(fun X ↦ B * X * C) '' S` is closed. -/
theorem exists_isNearnessMinimizer_of_isClosed_image {m n p q : Type*}
    [Fintype m] [Fintype n] [Fintype p] [Fintype q] {f : Matrix m n ℝ → ℝ}
    (hf : IsCoerciveMatrixNorm f) (A : Matrix m n ℝ) (B : Matrix m p ℝ) (C : Matrix q n ℝ)
    {S : Set (Matrix p q ℝ)} (hS_ne : S.Nonempty)
    (hS_im : IsClosed ((fun X ↦ B * X * C) '' S)) :
    ∃ Xstar ∈ S, IsNearnessMinimizer f A B C S Xstar := by
  refine exists_isNearnessMinimizer_of_isClosed_proj hf A B C hS_ne ?_
  let V := (kernelSubspace B C).map (matVecEquiv p q).toLinearMap
  let W : Submodule ℝ (Matrix p q ℝ) := Vᗮ.comap (matVecEquiv p q).toLinearMap
  have heq : orthProjKernelOrth B C '' S = (W : Set (Matrix p q ℝ)) ∩
      ((fun X ↦ B * X * C) ⁻¹' ((fun X ↦ B * X * C) '' S)) := by
    ext Y; refine ⟨fun ⟨X, hX, hπX⟩ ↦ hπX ▸ ⟨orthProjKernelOrth_mem B C X,
      ⟨X, hX, (mul_orthProjKernelOrth_mul B C X).symm⟩⟩, ?_⟩
    rintro ⟨hYW, ⟨X, hX, hBX⟩⟩; refine ⟨X, hX, ?_⟩; dsimp only at hBX
    have hdiff : matVecEquiv p q Y - matVecEquiv p q X ∈ (Vᗮ)ᗮ := by
      rw [Submodule.orthogonal_orthogonal, ← map_sub]
      refine Submodule.mem_map_of_mem ?_; change B * (Y - X) * C = 0
      rw [Matrix.mul_sub B Y X, Matrix.sub_mul, hBX, sub_self]
    have hπ0 : Vᗮ.starProjection (matVecEquiv p q Y - matVecEquiv p q X) = 0 := by
      have hbot : Vᗮ.starProjection (matVecEquiv p q Y - matVecEquiv p q X) ∈ Vᗮ ⊓ (Vᗮ)ᗮ :=
        ⟨Vᗮ.starProjection_apply_mem _, by
          simpa using Submodule.sub_mem _ hdiff
            (Vᗮ.sub_starProjection_mem_orthogonal (matVecEquiv p q Y - matVecEquiv p q X))⟩
      rwa [Submodule.inf_orthogonal_eq_bot Vᗮ] at hbot
    have hYW' : Vᗮ.starProjection (matVecEquiv p q Y) = matVecEquiv p q Y :=
      Vᗮ.starProjection_eq_self_iff.mpr hYW
    rw [map_sub, sub_eq_zero, hYW'] at hπ0
    exact (matVecEquiv p q).injective (by simpa [orthProjKernelOrth] using hπ0.symm)
  rw [heq]; exact W.isClosed_of_finiteDimensional.inter
    (hS_im.preimage (mulRightLeftLin B C).continuous_of_finiteDimensional)

/-- Attainment corollary for affine subspaces `{X₀ + W | W ∈ M}` (`M : Submodule ℝ _`). -/
theorem exists_isNearnessMinimizer_of_shiftedSubmodule {m n p q : Type*}
    [Fintype m] [Fintype n] [Fintype p] [Fintype q] {f : Matrix m n ℝ → ℝ}
    (hf : IsCoerciveMatrixNorm f) (A : Matrix m n ℝ) (B : Matrix m p ℝ) (C : Matrix q n ℝ)
    (X₀ : Matrix p q ℝ) (M : Submodule ℝ (Matrix p q ℝ)) :
    let S : Set (Matrix p q ℝ) := {X | ∃ W ∈ M, X = X₀ + W}
    ∃ Xstar ∈ S, IsNearnessMinimizer f A B C S Xstar := by
  intro S; let π := orthProjKernelOrth B C
  refine exists_isNearnessMinimizer_of_isClosed_proj hf A B C ⟨X₀, 0, M.zero_mem, by simp⟩ ?_
  have him : π '' S = (fun Y ↦ Y - π X₀) ⁻¹' (M.map π : Set (Matrix p q ℝ)) := by
    ext Y; simp only [S, Set.mem_image, Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe,
      Submodule.mem_map]
    exact ⟨fun ⟨_, ⟨W, hW, rfl⟩, h⟩ ↦ ⟨W, hW, by rw [← h, map_add, add_sub_cancel_left]⟩,
      fun ⟨W, hW, hWY⟩ ↦ ⟨X₀ + W, ⟨W, hW, rfl⟩, by rw [map_add, hWY, add_sub_cancel]⟩⟩
  rw [him]
  exact (M.map π).isClosed_of_finiteDimensional.preimage (continuous_id.sub continuous_const)

private lemma exists_linearIndependent_nonneg_combo {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] (v : ι → E) {x : E}
    (hx : ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • v i) :
    ∃ (s : Finset ι) (c : s → ℝ), (∀ i, 0 ≤ c i) ∧
      LinearIndependent ℝ (fun i : s ↦ v i) ∧ x = ∑ i : s, c i • v i := by
  classical
  suffices h : ∀ (k : ℕ) (s : Finset ι) (c : ι → ℝ),
      s.card = k → (∀ i, 0 ≤ c i) → (∀ i ∉ s, c i = 0) → x = ∑ i ∈ s, c i • v i →
      ∃ (s' : Finset ι) (c' : s' → ℝ), (∀ i, 0 ≤ c' i) ∧
        LinearIndependent ℝ (fun i : s' ↦ v i) ∧ x = ∑ i : s', c' i • v i by
    rcases hx with ⟨c, hc_nn, hx_eq⟩
    exact h Finset.univ.card Finset.univ c rfl hc_nn (by simp) hx_eq
  intro k; refine Nat.strong_induction_on k fun k ih s c hcard hc_nn hc_supp hx_eq ↦ ?_
  by_cases hli : LinearIndependent ℝ (fun i : s ↦ v i)
  · exact ⟨s, fun i ↦ c i.1, fun i ↦ hc_nn i.1, hli,
      hx_eq.trans (Finset.sum_coe_sort s (fun j ↦ c j • v j)).symm⟩
  · rw [Fintype.not_linearIndependent_iff] at hli
    rcases hli with ⟨g₀, hg₀_sum, i₀, hg₀_ne⟩
    have hex_pos : ∃ (g : s → ℝ), (∑ i : s, g i • v i) = 0 ∧ ∃ i : s, 0 < g i := by
      rcases lt_or_gt_of_ne hg₀_ne with hlt | hgt
      · refine ⟨-g₀, ?_, i₀, neg_pos.mpr hlt⟩
        simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, neg_eq_zero]; exact hg₀_sum
      · exact ⟨g₀, hg₀_sum, i₀, hgt⟩
    rcases hex_pos with ⟨g, hg_sum, i₁, hi₁_pos⟩
    by_cases hex_zero : ∃ i : s, c i.1 = 0
    · rcases hex_zero with ⟨iz, hiz⟩
      refine ih (s.erase iz.1).card (by rw [← hcard]; exact Finset.card_erase_lt_of_mem iz.2)
        (s.erase iz.1) c rfl hc_nn ?_ ?_
      · intro j hj; by_cases hjs : j ∈ s
        · have hji : j = iz.1 := by by_contra h; exact hj (Finset.mem_erase.mpr ⟨h, hjs⟩)
          subst hji; exact hiz
        · exact hc_supp j hjs
      · rw [hx_eq, ← Finset.add_sum_erase s _ iz.2, hiz, zero_smul, zero_add]
    · push Not at hex_zero
      let posSet : Finset s := Finset.univ.filter fun i : s ↦ 0 < g i
      have hpos_ne : posSet.Nonempty := ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁_pos⟩⟩
      let t : ℝ := posSet.inf' hpos_ne fun i : s ↦ c i.1 / g i
      obtain ⟨imin, himin_mem, himin_eq⟩ :=
        Finset.exists_mem_eq_inf' hpos_ne fun i : s ↦ c i.1 / g i
      have himin_g : 0 < g imin := (Finset.mem_filter.mp himin_mem).2
      have ht_pos : 0 < t := by
        dsimp only [t]; rw [himin_eq]
        exact div_pos (lt_of_le_of_ne (hc_nn _) (Ne.symm (hex_zero imin))) himin_g
      let c' : ι → ℝ := fun j ↦ if hj : j ∈ s then c j - t * g ⟨j, hj⟩ else 0
      have hc'_nn : ∀ j, 0 ≤ c' j := by
        intro j; dsimp only [c']; split_ifs with hj
        · by_cases hgj : 0 < g ⟨j, hj⟩
          · have hle : t ≤ c j / g ⟨j, hj⟩ := Finset.inf'_le (fun i : s ↦ c i.1 / g i)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨j, hj⟩ : s), hgj⟩)
            linarith [(le_div_iff₀ hgj).mp hle]
          · push Not at hgj; linarith [hc_nn j, mul_nonpos_of_nonneg_of_nonpos ht_pos.le hgj]
        · exact le_rfl
      have hc'_zero : c' imin.1 = 0 := by
        simp only [c', imin.2, ↓reduceDIte]; change c imin.1 - t * g imin = 0
        dsimp only [t]; rw [himin_eq, div_mul_cancel₀ _ himin_g.ne', sub_self]
      refine ih (s.erase imin.1).card (by rw [← hcard]; exact Finset.card_erase_lt_of_mem imin.2)
        (s.erase imin.1) c' rfl hc'_nn ?_ ?_
      · intro j hj; by_cases hjs : j ∈ s
        · have hji : j = imin.1 := by by_contra h; exact hj (Finset.mem_erase.mpr ⟨h, hjs⟩)
          subst hji; exact hc'_zero
        · simp [c', hjs]
      · have hsum_s : ∑ j ∈ s, c' j • v j = x := by
          have h1 : ∑ j ∈ s, c' j • v j = ∑ j : s, (c j.1 - t * g j) • v j.1 := by
            rw [← Finset.sum_attach s]; exact Finset.sum_congr rfl fun j _ ↦ by simp [c', j.2]
          rw [h1]; simp_rw [sub_smul, mul_smul]
          rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hg_sum, smul_zero, sub_zero,
            Finset.sum_coe_sort s (fun j ↦ c j • v j), ← hx_eq]
        rw [← hsum_s, ← Finset.add_sum_erase s _ imin.2, hc'_zero, zero_smul, zero_add]

private lemma continuous_of_linear {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F)
    (hadd : ∀ x y, f (x + y) = f x + f y) (hsmul : ∀ (r : ℝ) x, f (r • x) = r • f x) :
    Continuous f :=
  LinearMap.continuous_of_finiteDimensional
    { toFun := f, map_add' := hadd, map_smul' := hsmul }

private lemma isClosed_image_of_injective_linear {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (φ : E₁ →ₗ[ℝ] E₂) (hinj : Function.Injective φ) {C : Set E₁} (hC : IsClosed C) :
    IsClosed (φ '' C) := by
  let e : E₁ ≃ₗ[ℝ] LinearMap.range φ := LinearEquiv.ofInjective φ hinj
  have him : φ '' C = (Subtype.val : LinearMap.range φ → E₂) '' (e '' C) := by
    ext x; simp only [Set.mem_image, Subtype.exists]
    exact ⟨fun ⟨c, hc, hx⟩ ↦ ⟨φ c, ⟨c, rfl⟩, ⟨c, hc, rfl⟩, hx⟩,
      fun ⟨_, ⟨c, rfl⟩, ⟨c', hc', hcc'⟩, hx⟩ ↦
        ⟨c', hc', (congrArg Subtype.val hcc' : φ c' = φ c).trans hx⟩⟩
  rw [him, e.image_eq_preimage_symm]
  exact (LinearMap.range φ).isClosed_of_finiteDimensional.isClosedMap_subtype_val _
    (hC.preimage e.symm.toLinearMap.continuous_of_finiteDimensional)

private lemma isClosed_finitelyGeneratedCone {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (v : ι → E) :
    IsClosed {x : E | ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • v i} := by
  classical
  have heq : {x : E | ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • v i} =
      ⋃ (s : Finset ι) (_ : LinearIndependent ℝ (fun i : s ↦ v i)),
        {x : E | ∃ c : s → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i : s, c i • v i} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨fun hx ↦ let ⟨s, c, hc, hli, he⟩ := exists_linearIndependent_nonneg_combo v hx
        ⟨s, hli, c, hc, he⟩,
      fun ⟨s, _, c, hc, he⟩ ↦ ⟨fun i ↦ if hi : i ∈ s then c ⟨i, hi⟩ else 0,
        fun i ↦ by dsimp only; split_ifs <;> simp [hc], ?_⟩⟩
    rw [he, ← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi ↦ by simp [hi]),
      ← Finset.sum_coe_sort s (fun i ↦ (if hi : i ∈ s then c ⟨i, hi⟩ else 0) • v i)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
  rw [heq]
  refine isClosed_iUnion_of_finite fun s : Finset ι ↦ ?_
  by_cases hs : LinearIndependent ℝ (fun i : s ↦ v i)
  · simp only [hs, Set.iUnion_true]
    let φ : (s → ℝ) →ₗ[ℝ] E :=
      { toFun := fun c ↦ ∑ i : s, c i • v i,
        map_add' := fun a b ↦ by simp [add_smul, Finset.sum_add_distrib],
        map_smul' := fun r a ↦ by simp [mul_smul, Finset.smul_sum] }
    have him : {x : E | ∃ c : s → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i : s, c i • v i} =
        φ '' {c : s → ℝ | ∀ i, 0 ≤ c i} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun ⟨c, h1, h2⟩ ↦ ⟨c, h1, h2.symm⟩, fun ⟨c, h1, h2⟩ ↦ ⟨c, h1, h2.symm⟩⟩
    have hnonneg : {c : s → ℝ | ∀ i, 0 ≤ c i} = ⋂ i : s, {c : s → ℝ | (0 : ℝ) ≤ c i} := by
      ext c; simp
    rw [him, hnonneg]; exact isClosed_image_of_injective_linear φ
      ((injective_iff_map_eq_zero φ).mpr fun g hg ↦ funext fun i ↦
        (Fintype.linearIndependent_iff.mp hs) g hg i)
      (isClosed_iInter fun i : s ↦ isClosed_le continuous_const
        (continuous_apply i : Continuous fun c : s → ℝ ↦ c i))
  · simp only [hs, Set.iUnion_false, isClosed_empty]

private lemma frobeniusNorm_le_card_mul_card_of_abs_le_one {p q : Type*} [Fintype p] [Fintype q]
    {X : Matrix p q ℝ} (hX : ∀ i j, |X i j| ≤ 1) :
    ‖X‖ ≤ (Fintype.card p : ℝ) * Fintype.card q := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← Matrix.frobeniusBilin_self_eq_norm_sq, Matrix.frobeniusBilin_apply]
  have hsum : ∑ i : p, ∑ j : q, X i j * X i j ≤ (Fintype.card p : ℝ) * Fintype.card q := by
    calc ∑ i : p, ∑ j : q, X i j * X i j
        ≤ ∑ _ : p, ∑ _ : q, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            abs_le_one_iff_mul_self_le_one.mp (hX i j)
      _ = (Fintype.card p : ℝ) * Fintype.card q := by simp [Finset.sum_const, nsmul_eq_mul]
  exact hsum.trans (by exact_mod_cast Nat.le_self_pow two_ne_zero (Fintype.card p * Fintype.card q))

private lemma isClosed_rankConstraintSet {p q : Type*} [Finite p] [Fintype q]
    (r : ℕ) : IsClosed (rankConstraintSet r : Set (Matrix p q ℝ)) := by
  classical
  cases nonempty_fintype p
  have heq : (rankConstraintSet r : Set (Matrix p q ℝ)) =
      (fun X : Matrix p q ℝ ↦ X.singularValue r) ⁻¹' {0} := by
    ext X; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    change X.rank ≤ r ↔ X.singularValue r = 0
    exact (Matrix.singularValue_eq_zero_iff X r).symm
  rw [heq]
  refine isClosed_singleton.preimage (LipschitzWith.of_dist_le_mul (K := 1) fun X Y ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
  exact Matrix.abs_singularValue_sub_le_frobenius_norm X Y r

end AttainmentHelpers

/-! ### 2. Proposition 5.4: Structured Constraint Sets -/

section Proposition54

variable {m n p q a b : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]

/-- Proposition 5.4(a), Frobenius norm ball `{X | ‖X‖ ≤ ρ}` (`0 ≤ ρ`). -/
theorem exists_isNearnessMinimizer_frobeniusBallSet {f : Matrix m n ℝ → ℝ}
    (hf : IsCoerciveMatrixNorm f) (A : Matrix m n ℝ) (B : Matrix m p ℝ) (C : Matrix q n ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ Xstar ∈ frobeniusBallSet ρ, IsNearnessMinimizer f A B C (frobeniusBallSet ρ) Xstar := by
  have heq :
      (frobeniusBallSet ρ : Set (Matrix p q ℝ)) = Metric.closedBall (0 : Matrix p q ℝ) ρ := by
    ext (X : Matrix p q ℝ); simp only [Metric.mem_closedBall, dist_zero_right]; rfl
  exact exists_isNearnessMinimizer_of_isCompact hf A B C
    ⟨0, by change ‖(0 : Matrix p q ℝ)‖ ≤ ρ; rw [norm_zero]; exact hρ⟩
    (heq ▸ isCompact_closedBall (0 : Matrix p q ℝ) ρ)

/-- Proposition 5.4(a), correlation matrices `{X | X.PosSemidef ∧ ∀ i, X i i = 1}`. -/
theorem exists_isNearnessMinimizer_correlationSet
    {f : Matrix m n ℝ → ℝ} (hf : IsCoerciveMatrixNorm f) (A : Matrix m n ℝ)
    (B : Matrix m p ℝ) (C : Matrix p n ℝ) :
    ∃ Xstar ∈ correlationSet, IsNearnessMinimizer f A B C correlationSet Xstar := by
  classical
  refine exists_isNearnessMinimizer_of_isCompact hf A B C
    ⟨1, Matrix.PosSemidef.one, fun i ↦ Matrix.one_apply_eq i⟩
    (Metric.isCompact_of_isClosed_isBounded ?_ ?_)
  · have hpsd : IsClosed {X : Matrix p p ℝ | X.PosSemidef} := by
      have heq : {X : Matrix p p ℝ | X.PosSemidef} =
          {X | X.IsHermitian} ∩ ⋂ v : p → ℝ, {X | 0 ≤ star v ⬝ᵥ (X *ᵥ v)} := by
        ext X; simp [Matrix.posSemidef_iff_dotProduct_mulVec]
      rw [heq]
      refine (isClosed_eq (continuous_of_linear Matrix.conjTranspose Matrix.conjTranspose_add
          fun r X ↦ by simp) continuous_id).inter
        (isClosed_iInter fun v ↦ isClosed_le continuous_const
          (continuous_of_linear (fun X : Matrix p p ℝ ↦ star v ⬝ᵥ (X *ᵥ v))
            (fun X Y ↦ by simp [Matrix.add_mulVec, dotProduct_add])
            (fun r X ↦ by simp [Matrix.smul_mulVec, dotProduct_smul])))
    have hset : (correlationSet : Set (Matrix p p ℝ)) =
        {X | X.PosSemidef} ∩ ⋂ i : p, {X | X i i = 1} := by
      ext X; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]; rfl
    rw [hset]; exact hpsd.inter (isClosed_iInter fun i ↦ isClosed_eq
      ((continuous_apply i).comp (continuous_apply i)) continuous_const)
  · rw [Metric.isBounded_iff_subset_closedBall (0 : Matrix p p ℝ)]
    refine ⟨(Fintype.card p : ℝ) * Fintype.card p, fun X ⟨hXpsd, hXdiag⟩ ↦ ?_⟩
    rw [mem_closedBall_zero_iff]; refine frobeniusNorm_le_card_mul_card_of_abs_le_one fun i j ↦ ?_
    let v : p → ℝ := Pi.single i 1 - Pi.single j (X i j)
    have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hXpsd).2 v
    have hsym : X j i = X i j := by simpa using congrFun (congrFun hXpsd.1 i) j
    have hv_eval : v ⬝ᵥ (X *ᵥ v) =
        X i i - X i j * X j i - X i j * X i j + X i j * X i j * X j j := by
      simp only [v, Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.single_apply,
        sub_mul, mul_sub, ite_mul, zero_mul, one_mul, mul_ite, mul_zero,
        Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    simp only [star_trivial] at hv; rw [hv_eval, hXdiag, hXdiag, hsym] at hv
    exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)

private lemma one_mem_stochasticSet [DecidableEq p] : (1 : Matrix p p ℝ) ∈ stochasticSet :=
  ⟨fun i j ↦ by by_cases h : i = j <;> simp [Matrix.one_apply, h],
    fun _ ↦ by simp [Matrix.one_apply]⟩

private lemma isCompact_stochasticSet : IsCompact (stochasticSet : Set (Matrix p p ℝ)) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have hset : (stochasticSet : Set (Matrix p p ℝ)) =
        (⋂ i : p, ⋂ j : p, {X | 0 ≤ X i j}) ∩ ⋂ i : p, {X | ∑ j : p, X i j = 1} := by
      ext X; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]; rfl
    rw [hset]; exact (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_le continuous_const ((continuous_apply j).comp (continuous_apply i))).inter
      (isClosed_iInter fun i ↦ isClosed_eq (continuous_of_linear (fun X : Matrix p p ℝ ↦ ∑ j, X i j)
        (fun X Y ↦ by simp [Finset.sum_add_distrib]) (fun r X ↦ by simp [Finset.mul_sum]))
        continuous_const)
  · rw [Metric.isBounded_iff_subset_closedBall (0 : Matrix p p ℝ)]
    refine ⟨(Fintype.card p : ℝ) * Fintype.card p, fun X ⟨hnn, hrow⟩ ↦ ?_⟩
    rw [mem_closedBall_zero_iff]; refine frobeniusNorm_le_card_mul_card_of_abs_le_one fun i j ↦ ?_
    rw [abs_of_nonneg (hnn i j)]
    exact (Finset.single_le_sum (fun j' _ ↦ hnn i j') (Finset.mem_univ j)).trans_eq (hrow i)

/-- Proposition 5.4(a), row-stochastic matrices `stochasticSet`. -/
theorem exists_isNearnessMinimizer_stochasticSet {f : Matrix m n ℝ → ℝ}
    (hf : IsCoerciveMatrixNorm f) (A : Matrix m n ℝ) (B : Matrix m p ℝ) (C : Matrix p n ℝ) :
    ∃ Xstar ∈ stochasticSet, IsNearnessMinimizer f A B C stochasticSet Xstar :=
  let _ := Classical.decEq p
  exists_isNearnessMinimizer_of_isCompact hf A B C ⟨1, one_mem_stochasticSet⟩
    isCompact_stochasticSet

/-- Proposition 5.4(a), doubly stochastic matrices `doublyStochasticSet` (Birkhoff polytope). -/
theorem exists_isNearnessMinimizer_doublyStochasticSet
    {f : Matrix m n ℝ → ℝ} (hf : IsCoerciveMatrixNorm f) (A : Matrix m n ℝ)
    (B : Matrix m p ℝ) (C : Matrix p n ℝ) :
    ∃ Xstar ∈ doublyStochasticSet, IsNearnessMinimizer f A B C doublyStochasticSet Xstar := by
  classical
  have heq : (doublyStochasticSet : Set (Matrix p p ℝ)) =
      stochasticSet ∩ ⋂ j : p, {X | ∑ i : p, X i j = 1} := by
    ext X; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    change ((∀ i j, 0 ≤ X i j) ∧ (∀ i, ∑ j, X i j = 1) ∧ ∀ j, ∑ i, X i j = 1) ↔
      ((∀ i j, 0 ≤ X i j) ∧ ∀ i, ∑ j, X i j = 1) ∧ _; tauto
  refine exists_isNearnessMinimizer_of_isCompact hf A B C
    ⟨1, one_mem_stochasticSet.1, one_mem_stochasticSet.2, fun j ↦ by simp [Matrix.one_apply]⟩ ?_
  rw [heq]; exact isCompact_stochasticSet.inter_right (isClosed_iInter fun j ↦
    isClosed_eq (continuous_of_linear (fun X : Matrix p p ℝ ↦ ∑ i, X i j)
      (fun X Y ↦ by simp [Finset.sum_add_distrib]) (fun r X ↦ by simp [Finset.mul_sum]))
      continuous_const)

private lemma exists_isNearnessMinimizer_of_linearEq {r s : Type*} [Fintype r] [Fintype s]
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    {f : Matrix m n ℝ → ℝ} (hf : IsCoerciveMatrixNorm f) (A : Matrix m n ℝ)
    (B : Matrix m r ℝ) (C : Matrix s n ℝ) (L : Matrix r s ℝ →ₗ[ℝ] W) (y₀ : W)
    {S : Set (Matrix r s ℝ)} (hS : ∀ X, X ∈ S ↔ L X = y₀) (hS_ne : S.Nonempty) :
    ∃ Xstar ∈ S, IsNearnessMinimizer f A B C S Xstar := by
  obtain ⟨X₀, hX₀⟩ := hS_ne; rw [hS] at hX₀
  have hS_eq : S = {X | ∃ K ∈ LinearMap.ker L, X = X₀ + K} := by
    ext X; rw [hS]; simp only [Set.mem_ofPred_eq, LinearMap.mem_ker]
    exact ⟨fun hX ↦ ⟨X - X₀, by rw [map_sub, hX, hX₀, sub_self], by abel⟩,
      fun ⟨K, hK, h⟩ ↦ h ▸ by rw [map_add, hK, hX₀, add_zero]⟩
  rw [hS_eq]; exact exists_isNearnessMinimizer_of_shiftedSubmodule hf A B C X₀ (LinearMap.ker L)

/-- Proposition 5.4(a), two-sided linear matrix equations `{X | F * X * G = H}` (when nonempty). -/
theorem exists_isNearnessMinimizer_productConstraintSet
    {f : Matrix m n ℝ → ℝ} (hf : IsCoerciveMatrixNorm f) (A : Matrix m n ℝ)
    (B : Matrix m p ℝ) (C : Matrix q n ℝ) (F : Matrix a p ℝ) (G : Matrix q b ℝ)
    (H : Matrix a b ℝ) (hS : (productConstraintSet F G H).Nonempty) :
    ∃ Xstar ∈ productConstraintSet F G H,
      IsNearnessMinimizer f A B C (productConstraintSet F G H) Xstar :=
  exists_isNearnessMinimizer_of_linearEq hf A B C (mulRightLeftLin F G) H (fun _ ↦ Iff.rfl) hS

/-- Proposition 5.4(a), prescribed eigenvector constraint `{X | X *ᵥ v = lam • v}`. -/
theorem exists_isNearnessMinimizer_eigenvectorConstraintSet {f : Matrix m n ℝ → ℝ}
    (hf : IsCoerciveMatrixNorm f) (A : Matrix m n ℝ) (B : Matrix m p ℝ) (C : Matrix p n ℝ)
    (v : p → ℝ) (lam : ℝ) :
    ∃ Xstar ∈ eigenvectorConstraintSet v lam,
      IsNearnessMinimizer f A B C (eigenvectorConstraintSet v lam) Xstar :=
  let _ := Classical.decEq p
  exists_isNearnessMinimizer_of_linearEq hf A B C
    ⟨⟨fun X : Matrix p p ℝ ↦ X *ᵥ v, fun X Y ↦ Matrix.add_mulVec X Y v⟩,
      fun r X ↦ Matrix.smul_mulVec r X v⟩ (lam • v) (fun _ ↦ Iff.rfl)
    ⟨lam • 1, by change (lam • 1) *ᵥ v = lam • v; rw [Matrix.smul_mulVec, Matrix.one_mulVec]⟩

private lemma exists_isNearnessMinimizer_of_linearSet {r s : Type*} [Fintype r] [Fintype s]
    {f : Matrix m n ℝ → ℝ} (hf : IsCoerciveMatrixNorm f) (A : Matrix m n ℝ)
    (B : Matrix m r ℝ) (C : Matrix s n ℝ) (S : Set (Matrix r s ℝ))
    (h0 : (0 : Matrix r s ℝ) ∈ S) (hadd : ∀ {X Y}, X ∈ S → Y ∈ S → X + Y ∈ S)
    (hsmul : ∀ (c : ℝ) {X}, X ∈ S → c • X ∈ S) :
    ∃ Xstar ∈ S, IsNearnessMinimizer f A B C S Xstar := by
  let M : Submodule ℝ (Matrix r s ℝ) :=
    { carrier := S, zero_mem' := h0, add_mem' := hadd, smul_mem' := hsmul }
  have hS_eq : S = {X | ∃ W ∈ M, X = 0 + W} := by ext X; simp [M]
  rw [hS_eq]; exact exists_isNearnessMinimizer_of_shiftedSubmodule hf A B C 0 M

/-- Proposition 5.4(a), symmetric matrices `symmetricSet`. -/
theorem exists_isNearnessMinimizer_symmetricSet {f : Matrix m n ℝ → ℝ}
    (hf : IsCoerciveMatrixNorm f) (A : Matrix m n ℝ) (B : Matrix m p ℝ) (C : Matrix p n ℝ) :
    ∃ Xstar ∈ symmetricSet, IsNearnessMinimizer f A B C symmetricSet Xstar :=
  exists_isNearnessMinimizer_of_linearSet hf A B C symmetricSet Matrix.isSymm_zero
    (fun h₁ h₂ ↦ h₁.add h₂) (fun r _ h ↦ h.smul r)

/-- Proposition 5.4(a), skew-symmetric matrices `skewSymmetricSet`. -/
theorem exists_isNearnessMinimizer_skewSymmetricSet {f : Matrix m n ℝ → ℝ}
    (hf : IsCoerciveMatrixNorm f) (A : Matrix m n ℝ) (B : Matrix m p ℝ) (C : Matrix p n ℝ) :
    ∃ Xstar ∈ skewSymmetricSet, IsNearnessMinimizer f A B C skewSymmetricSet Xstar :=
  exists_isNearnessMinimizer_of_linearSet hf A B C skewSymmetricSet
    (by change (0 : Matrix p p ℝ)ᵀ = -0; simp)
    (fun h₁ h₂ ↦ by change (_ + _)ᵀ = -(_ + _); rw [Matrix.transpose_add, h₁, h₂, neg_add])
    (fun r _ h ↦ by change (r • _)ᵀ = -(r • _); rw [Matrix.transpose_smul, h, smul_neg])

/-- Proposition 5.4(a), Toeplitz matrices `toeplitzSet r s`. -/
theorem exists_isNearnessMinimizer_toeplitzSet (r s : ℕ) {f : Matrix m n ℝ → ℝ}
    (hf : IsCoerciveMatrixNorm f) (A : Matrix m n ℝ) (B : Matrix m (Fin r) ℝ)
    (C : Matrix (Fin s) n ℝ) :
    ∃ Xstar ∈ toeplitzSet r s, IsNearnessMinimizer f A B C (toeplitzSet r s) Xstar :=
  exists_isNearnessMinimizer_of_linearSet hf A B C (toeplitzSet r s) (fun _ _ _ _ _ ↦ rfl)
    (fun h₁ h₂ a b c d h ↦ by simp [h₁ a b c d h, h₂ a b c d h])
    (fun t _ hW a b c d h ↦ by simp [hW a b c d h])

/-- Proposition 5.4(a), Hankel matrices `hankelSet r s`. -/
theorem exists_isNearnessMinimizer_hankelSet (r s : ℕ) {f : Matrix m n ℝ → ℝ}
    (hf : IsCoerciveMatrixNorm f) (A : Matrix m n ℝ) (B : Matrix m (Fin r) ℝ)
    (C : Matrix (Fin s) n ℝ) :
    ∃ Xstar ∈ hankelSet r s, IsNearnessMinimizer f A B C (hankelSet r s) Xstar :=
  exists_isNearnessMinimizer_of_linearSet hf A B C (hankelSet r s) (fun _ _ _ _ _ ↦ rfl)
    (fun h₁ h₂ a b c d h ↦ by simp [h₁ a b c d h, h₂ a b c d h])
    (fun t _ hW a b c d h ↦ by simp [hW a b c d h])

/-- Proposition 5.4(a), circulant matrices `circulantSet k`. -/
theorem exists_isNearnessMinimizer_circulantSet (k : ℕ) {f : Matrix m n ℝ → ℝ}
    (hf : IsCoerciveMatrixNorm f) (A : Matrix m n ℝ) (B : Matrix m (Fin k) ℝ)
    (C : Matrix (Fin k) n ℝ) :
    ∃ Xstar ∈ circulantSet k, IsNearnessMinimizer f A B C (circulantSet k) Xstar :=
  exists_isNearnessMinimizer_of_linearSet hf A B C (circulantSet k) (fun _ _ ↦ rfl)
    (fun h₁ h₂ i j ↦ by simp [h₁ i j, h₂ i j]) (fun r _ hW i j ↦ by simp [hW i j])

/-- Proposition 5.4(a), entrywise nonnegative cone `nonnegEntrySet`. -/
theorem exists_isNearnessMinimizer_nonnegEntrySet
    {f : Matrix m n ℝ → ℝ} (hf : IsCoerciveMatrixNorm f) (A : Matrix m n ℝ)
    (B : Matrix m p ℝ) (C : Matrix q n ℝ) :
    ∃ Xstar ∈ nonnegEntrySet, IsNearnessMinimizer f A B C nonnegEntrySet Xstar := by
  classical
  let π := orthProjKernelOrth B C
  refine exists_isNearnessMinimizer_of_isClosed_proj hf A B C ⟨0, fun _ _ ↦ le_rfl⟩ ?_
  let v : p × q → Matrix p q ℝ := fun ij ↦ π (Matrix.single ij.1 ij.2 (1 : ℝ))
  have hsum (c : p × q → ℝ) :
      Matrix.of (fun i j ↦ c (i, j)) = ∑ ij : p × q, c ij • Matrix.single ij.1 ij.2 (1 : ℝ) := by
    ext i j; simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single (i, j) (fun ij' _ hij' ↦ by
      have : ¬ (ij'.1 = i ∧ ij'.2 = j) := fun h ↦ hij' (Prod.ext h.1 h.2); simp [this]) (by simp)]
    simp
  have him : π '' (nonnegEntrySet : Set (Matrix p q ℝ)) =
      {Y | ∃ c : p × q → ℝ, (∀ ij, 0 ≤ c ij) ∧ Y = ∑ ij, c ij • v ij} := by
    ext Y; simp only [Set.mem_image, Set.mem_ofPred_eq]; refine ⟨?_, ?_⟩
    · rintro ⟨X, hX, rfl⟩; refine ⟨fun ij ↦ X ij.1 ij.2, fun ij ↦ hX ij.1 ij.2, ?_⟩
      have hXsum : X = ∑ ij : p × q, X ij.1 ij.2 • Matrix.single ij.1 ij.2 (1 : ℝ) :=
        hsum (fun ij : p × q ↦ X ij.1 ij.2)
      conv_lhs => rw [hXsum, map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ map_smul π _ _
    · rintro ⟨c, hc, rfl⟩; refine ⟨Matrix.of fun i j ↦ c (i, j), fun i j ↦ hc (i, j), ?_⟩
      rw [hsum, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ map_smul π _ _
  rw [him]; exact isClosed_finitelyGeneratedCone v

/-- Proposition 5.4(a), rank constraint `{X | X.rank ≤ r}`. -/
theorem exists_isNearnessMinimizer_rankConstraintSet {f : Matrix m n ℝ → ℝ}
    (hf : IsCoerciveMatrixNorm f) (A : Matrix m n ℝ) (B : Matrix m p ℝ) (C : Matrix q n ℝ)
    (r : ℕ) :
    ∃ Xstar ∈ rankConstraintSet r, IsNearnessMinimizer f A B C (rankConstraintSet r) Xstar := by
  classical
  refine exists_isNearnessMinimizer_of_isClosed_image hf A B C
    ⟨0, by change (0 : Matrix p q ℝ).rank ≤ r; simp⟩ ?_
  obtain ⟨U_B, V_B, σ_B, hU_B, hV_B, hσ_B, hB⟩ := Matrix.exists_compactSVD_pos B
  obtain ⟨U_C, V_C, σ_C, hU_C, hV_C, hσ_C, hC⟩ := Matrix.exists_compactSVD_pos C
  let s := B.rank; let t := C.rank
  let Ψ : Matrix (Fin s) (Fin t) ℝ →ₗ[ℝ] Matrix m n ℝ :=
    { toFun := fun Z ↦ U_B * (Matrix.diagonal σ_B * Z * Matrix.diagonal σ_C) * V_Cᵀ,
      map_add' := fun Z₁ Z₂ ↦ by simp [Matrix.mul_add, Matrix.add_mul],
      map_smul' := fun c Z ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }
  have hΨ_inj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro Z hZ
    have hmul : U_Bᵀ * Ψ Z * V_C = Matrix.diagonal σ_B * Z * Matrix.diagonal σ_C := by
      change U_Bᵀ * (U_B * (Matrix.diagonal σ_B * Z * Matrix.diagonal σ_C) * V_Cᵀ) * V_C = _
      calc U_Bᵀ * (U_B * (Matrix.diagonal σ_B * Z * Matrix.diagonal σ_C) * V_Cᵀ) * V_C
          = (U_Bᵀ * U_B) * (Matrix.diagonal σ_B * Z * Matrix.diagonal σ_C) * (V_Cᵀ * V_C) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal σ_B * Z * Matrix.diagonal σ_C := by
              rw [hU_B, hV_C, Matrix.one_mul, Matrix.mul_one]
    rw [hZ, Matrix.mul_zero, Matrix.zero_mul] at hmul; ext i j
    have hij := congrFun (congrFun hmul i) j
    simp only [Matrix.zero_apply, Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
    have h1 : σ_B i * Z i j * σ_C j = 0 := by simpa using hij.symm
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (hσ_C j).ne')).resolve_left
      (hσ_B i).ne'
  have him : (fun X ↦ B * X * C) '' (rankConstraintSet r : Set (Matrix p q ℝ)) =
      Ψ '' (rankConstraintSet r : Set (Matrix (Fin s) (Fin t) ℝ)) := by
    ext M; simp only [Set.mem_image]; refine ⟨?_, ?_⟩
    · rintro ⟨X, hXr, rfl⟩; change X.rank ≤ r at hXr
      refine ⟨V_Bᵀ * X * U_C,
        ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans hXr, ?_⟩
      change U_B * (Matrix.diagonal σ_B * (V_Bᵀ * X * U_C) * Matrix.diagonal σ_C) * V_Cᵀ = B * X * C
      rw [congrArg₂ (fun M₁ M₂ ↦ M₁ * X * M₂) hB hC]; simp only [Matrix.mul_assoc]
    · rintro ⟨Z, hZr, rfl⟩; change Z.rank ≤ r at hZr
      refine ⟨V_B * Z * U_Cᵀ,
        ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans hZr, ?_⟩
      change B * (V_B * Z * U_Cᵀ) * C =
        U_B * (Matrix.diagonal σ_B * Z * Matrix.diagonal σ_C) * V_Cᵀ
      rw [congrArg₂ (fun M₁ M₂ ↦ M₁ * (V_B * Z * U_Cᵀ) * M₂) hB hC]
      calc (U_B * Matrix.diagonal σ_B * V_Bᵀ) * (V_B * Z * U_Cᵀ) *
            (U_C * Matrix.diagonal σ_C * V_Cᵀ)
          = U_B * (Matrix.diagonal σ_B * ((V_Bᵀ * V_B) * Z * (U_Cᵀ * U_C)) *
              Matrix.diagonal σ_C) * V_Cᵀ := by simp only [Matrix.mul_assoc]
        _ = U_B * (Matrix.diagonal σ_B * Z * Matrix.diagonal σ_C) * V_Cᵀ := by
              rw [hV_B, hU_C, Matrix.one_mul, Matrix.mul_one]
  rw [him]; exact isClosed_image_of_injective_linear Ψ hΨ_inj (isClosed_rankConstraintSet r)

/-- Proposition 5.4(a), prescribed eigenvalue constraint `eigenvalueConstraintSet lam`. -/
theorem exists_isNearnessMinimizer_eigenvalueConstraintSet [Nonempty p]
    {f : Matrix m n ℝ → ℝ} (hf : IsCoerciveMatrixNorm f) (A : Matrix m n ℝ)
    (B : Matrix m p ℝ) (C : Matrix p n ℝ) (lam : ℝ) :
    ∃ Xstar ∈ eigenvalueConstraintSet lam,
      IsNearnessMinimizer f A B C (eigenvalueConstraintSet lam) Xstar := by
  classical
  have heig_iff (X : Matrix p p ℝ) :
      X ∈ eigenvalueConstraintSet lam ↔
        X - lam • (1 : Matrix p p ℝ) ∈ rankConstraintSet (Fintype.card p - 1) := by
    let D := X - lam • (1 : Matrix p p ℝ)
    change (∃ v : p → ℝ, v ≠ 0 ∧ X *ᵥ v = lam • v) ↔ D.rank ≤ Fintype.card p - 1
    have hcard_pos : 0 < Fintype.card p := Fintype.card_pos
    have hrank_le : D.rank ≤ Fintype.card p := D.rank_le_card_width
    have hrank_def : D.rank = Module.finrank ℝ (LinearMap.range D.mulVecLin) := rfl
    have hker := LinearMap.finrank_range_add_finrank_ker D.mulVecLin
    rw [Module.finrank_pi, add_comm] at hker
    have hinj : Function.Injective D.mulVecLin ↔ D.rank = Fintype.card p := by
      rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]; omega
    rw [← not_iff_not, show ¬ D.rank ≤ Fintype.card p - 1 ↔ D.rank = Fintype.card p by omega,
      ← hinj, injective_iff_map_eq_zero]
    simp only [Matrix.mulVecLin_apply, D, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      sub_eq_zero]
    exact ⟨fun h v hv ↦ by by_contra hv0; exact h ⟨v, hv0, hv⟩,
      fun h ⟨v, hv0, hv⟩ ↦ hv0 (h v hv)⟩
  obtain ⟨Ystar, hYstar, hYmin⟩ := exists_isNearnessMinimizer_rankConstraintSet hf
    (A - lam • (B * C)) B C (Fintype.card p - 1)
  have hXstar_mem : Ystar + lam • (1 : Matrix p p ℝ) ∈ eigenvalueConstraintSet lam := by
    rw [heig_iff]; simpa using hYstar
  refine ⟨Ystar + lam • (1 : Matrix p p ℝ), hXstar_mem, hXstar_mem, fun X hX ↦ ?_⟩
  dsimp only [Set.mem_ofPred_eq]
  have hobj (Z : Matrix p p ℝ) :
      A - B * Z * C = (A - lam • (B * C)) - B * (Z - lam • (1 : Matrix p p ℝ)) * C := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]; abel
  rw [hobj (Ystar + lam • 1), hobj X, add_sub_cancel_right]; exact hYmin.2 ((heig_iff X).mp hX)

private lemma exists_isNearnessMinimizer_of_kroneckerRearrange
    {m₁ m₂ n₁ n₂ p₁ p₂ q₁ q₂ : Type*}
    [Fintype p₁] [Fintype p₂] [Fintype q₁] [Fintype q₂]
    {f : Matrix (m₁ × m₂) (n₁ × n₂) ℝ → ℝ}
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (B₁ : Matrix m₁ p₁ ℝ) (B₂ : Matrix m₂ p₂ ℝ)
    (C₁ : Matrix q₁ n₁ ℝ) (C₂ : Matrix q₂ n₂ ℝ) (C' : Matrix (q₁ × p₁) (n₁ × m₁) ℝ)
    {S : Set (Matrix (p₁ × p₂) (q₁ × q₂) ℝ)} {S' : Set (Matrix (q₂ × p₂) (q₁ × p₁) ℝ)}
    (φ : Matrix (p₁ × p₂) (q₁ × q₂) ℝ ≃ Matrix (q₂ × p₂) (q₁ × p₁) ℝ)
    (hφ_mem : ∀ X, X ∈ S ↔ φ X ∈ S')
    (hφ_mul : ∀ X, Matrix.kroneckerRearrange ℝ m₁ m₂ n₁ n₂
      ((B₁ ⊗ₖ B₂) * X * (C₁ ⊗ₖ C₂)) = (C₂ᵀ ⊗ₖ B₂) * φ X * C')
    (hex : ∃ Ystar ∈ S', IsNearnessMinimizer
      (fun M' ↦ f ((Matrix.kroneckerRearrange ℝ m₁ m₂ n₁ n₂).symm M'))
      (Matrix.kroneckerRearrange ℝ m₁ m₂ n₁ n₂ A) (C₂ᵀ ⊗ₖ B₂) C' S' Ystar) :
    ∃ Xstar ∈ S, IsNearnessMinimizer f A (B₁ ⊗ₖ B₂) (C₁ ⊗ₖ C₂) S Xstar := by
  let R_out := Matrix.kroneckerRearrange ℝ m₁ m₂ n₁ n₂
  obtain ⟨Ystar, hYstar, hYmin⟩ := hex
  have hXstar_mem : φ.symm Ystar ∈ S := (hφ_mem _).mpr (by simpa using hYstar)
  refine ⟨φ.symm Ystar, hXstar_mem, hXstar_mem, fun X hX ↦ ?_⟩
  dsimp only [Set.mem_ofPred_eq]
  have hobj (Z : Matrix (p₁ × p₂) (q₁ × q₂) ℝ) : f (A - (B₁ ⊗ₖ B₂) * Z * (C₁ ⊗ₖ C₂)) =
      f (R_out.symm (R_out A - (C₂ᵀ ⊗ₖ B₂) * (φ Z) * C')) := by
    congr 1; apply R_out.injective; rw [LinearEquiv.apply_symm_apply, map_sub, hφ_mul]
  rw [hobj (φ.symm Ystar), hobj X]; simpa using hYmin.2 ((hφ_mem X).mp hX)

private lemma isCoerciveMatrixNorm_kroneckerRearrange_symm
    {m₁ m₂ n₁ n₂ : Type*} [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    {f : Matrix (m₁ × m₂) (n₁ × n₂) ℝ → ℝ} (hf : IsCoerciveMatrixNorm f) :
    IsCoerciveMatrixNorm
      (fun M' : Matrix (n₂ × m₂) (n₁ × m₁) ℝ ↦
        f ((Matrix.kroneckerRearrange ℝ m₁ m₂ n₁ n₂).symm M')) := by
  rcases hf with ⟨hf_nn, hf_zero, hf_add, hf_cont, c, hc_pos, hc_bound⟩
  let R_out := Matrix.kroneckerRearrange ℝ m₁ m₂ n₁ n₂
  refine ⟨fun _ ↦ hf_nn _, by simp [hf_zero],
    fun _ _ ↦ by dsimp only; rw [map_add]; exact hf_add _ _,
    hf_cont.comp R_out.symm.toLinearMap.continuous_of_finiteDimensional, c, hc_pos, fun M' ↦ ?_⟩
  have hnorm : ‖R_out.symm M'‖ = ‖M'‖ := by
    simpa [R_out] using (Matrix.frobeniusNorm_kroneckerRearrange (R_out.symm M')).symm
  rw [← hnorm]; exact hc_bound _

/-- Proposition 5.4(b), Kronecker rank constraint `kroneckerRankConstraintSet r`. -/
theorem exists_isNearnessMinimizer_kroneckerRankConstraintSet
    {m₁ m₂ n₁ n₂ p₁ p₂ q₁ q₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    [Fintype p₁] [Fintype p₂] [Fintype q₁] [Fintype q₂]
    {f : Matrix (m₁ × m₂) (n₁ × n₂) ℝ → ℝ} (hf : IsCoerciveMatrixNorm f)
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (B₁ : Matrix m₁ p₁ ℝ) (B₂ : Matrix m₂ p₂ ℝ)
    (C₁ : Matrix q₁ n₁ ℝ) (C₂ : Matrix q₂ n₂ ℝ) (r : ℕ) :
    ∃ Xstar ∈ kroneckerRankConstraintSet r,
      IsNearnessMinimizer f A (B₁ ⊗ₖ B₂) (C₁ ⊗ₖ C₂) (kroneckerRankConstraintSet r) Xstar :=
  exists_isNearnessMinimizer_of_kroneckerRearrange A B₁ B₂ C₁ C₂ (C₁ ⊗ₖ B₁ᵀ)
    (Matrix.kroneckerRearrange ℝ p₁ p₂ q₁ q₂).toEquiv
    (fun X ↦ by
      change X.kroneckerRank ≤ r ↔ (Matrix.kroneckerRearrange ℝ p₁ p₂ q₁ q₂ X).rank ≤ r
      rw [Matrix.kroneckerRank_eq_rank_kroneckerRearrange])
    (fun X ↦ Matrix.kroneckerRearrange_mul_kronecker B₁ B₂ X C₁ C₂)
    (exists_isNearnessMinimizer_rankConstraintSet
      (isCoerciveMatrixNorm_kroneckerRearrange_symm hf)
      (Matrix.kroneckerRearrange ℝ m₁ m₂ n₁ n₂ A) (C₂ᵀ ⊗ₖ B₂) (C₁ ⊗ₖ B₁ᵀ) r)

/-- Proposition 5.4(b), prescribed left partial-trace eigenmatrix constraint
`partialTraceConstraintSet lam` (`Nonempty p`). -/
theorem exists_isNearnessMinimizer_partialTraceConstraintSet
    {m₁ m₂ n₁ n₂ : Type*} [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    [Nonempty p] [DecidableEq p]
    {f : Matrix (m₁ × m₂) (n₁ × n₂) ℝ → ℝ} (hf : IsCoerciveMatrixNorm f)
    (A : Matrix (m₁ × m₂) (n₁ × n₂) ℝ) (B₁ : Matrix m₁ p ℝ) (B₂ : Matrix m₂ p ℝ)
    (C₁ : Matrix p n₁ ℝ) (C₂ : Matrix p n₂ ℝ) (lam : ℝ) :
    ∃ Xstar ∈ partialTraceConstraintSet lam,
      IsNearnessMinimizer f A (B₁ ⊗ₖ B₂) (C₁ ⊗ₖ C₂) (partialTraceConstraintSet lam) Xstar := by
  let R_out := Matrix.kroneckerRearrange ℝ m₁ m₂ n₁ n₂
  let R_in := Matrix.kroneckerRearrange ℝ p p p p
  let K := Matrix.kroneckerComm ℝ p p
  let φ : Matrix (p × p) (p × p) ℝ ≃ Matrix (p × p) (p × p) ℝ :=
    { toFun := fun X ↦ R_in X * K, invFun := fun Y ↦ R_in.symm (Y * K),
      left_inv := fun X ↦ by
        simp [Matrix.mul_assoc, Matrix.kroneckerComm_mul_self_swap, K],
      right_inv := fun Y ↦ by
        simp [Matrix.mul_assoc, Matrix.kroneckerComm_mul_self_swap, K] }
  refine exists_isNearnessMinimizer_of_kroneckerRearrange A B₁ B₂ C₁ C₂ (K * (C₁ ⊗ₖ B₁ᵀ)) φ
    (fun X ↦ by
      change (∃ W : Matrix p p ℝ, W ≠ 0 ∧
        Matrix.partialTraceLeft (X * (W ⊗ₖ (1 : Matrix p p ℝ))) = lam • W) ↔
        ∃ v : p × p → ℝ, v ≠ 0 ∧ (R_in X * K) *ᵥ v = lam • v
      exact Matrix.exists_partialTraceLeft_eigenvector_iff_exists_eigenvector X lam)
    (fun X ↦ by
      rw [Matrix.kroneckerRearrange_mul_kronecker B₁ B₂ X C₁ C₂]
      calc (C₂ᵀ ⊗ₖ B₂) * R_in X * (C₁ ⊗ₖ B₁ᵀ)
          = (C₂ᵀ ⊗ₖ B₂) * (R_in X * (K * K)) * (C₁ ⊗ₖ B₁ᵀ) := by
            rw [Matrix.kroneckerComm_mul_self_swap, Matrix.mul_one]
        _ = (C₂ᵀ ⊗ₖ B₂) * (R_in X * K) * (K * (C₁ ⊗ₖ B₁ᵀ)) := by simp only [Matrix.mul_assoc])
    (exists_isNearnessMinimizer_eigenvalueConstraintSet
      (isCoerciveMatrixNorm_kroneckerRearrange_symm hf) (R_out A) (C₂ᵀ ⊗ₖ B₂) (K * (C₁ ⊗ₖ B₁ᵀ)) lam)

end Proposition54

/-! ### 3. Nuclear-Norm Proximal Update (Lemma 5.5) -/

section Lemma55

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Singular value soft-thresholding at `1 / μ`:
`σ_* i = if σ i > 1 / μ then σ i - 1 / μ else 0`. -/
@[expose] noncomputable def nuclearProxSingularValues (μ : ℝ) {r : Type*} (σ : r → ℝ) : r → ℝ :=
  fun i ↦ if σ i > 1 / μ then σ i - 1 / μ else 0

/-- Definitional expansion of `nuclearProxSingularValues`. -/
theorem nuclearProxSingularValues_def (μ : ℝ) {r : Type*} (σ : r → ℝ) :
    nuclearProxSingularValues μ σ = fun i ↦ if σ i > 1 / μ then σ i - 1 / μ else 0 := rfl

/-- **Lemma 5.5**: Given `μ > 0` and an SVD `M = U * diagonal σ * Vᵀ`,
`Y_* = U * diagonal (nuclearProxSingularValues μ σ) * Vᵀ` minimizes
`Y ↦ ‖Y‖_{S,1} + (μ / 2) * ‖Y - M‖_F ^ 2` over all `Y : Matrix m n ℝ`. -/
theorem isMinOn_nuclearProx_svd {r : Type*} [Fintype r] [DecidableEq r]
    {μ : ℝ} (hμ : 0 < μ) {U : Matrix m r ℝ} {V : Matrix n r ℝ} {σ : r → ℝ} {M : Matrix m n ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hM : M = U * Matrix.diagonal σ * Vᵀ) :
    IsMinOn (fun Y : Matrix m n ℝ ↦ Matrix.nuclearNorm Y + (μ / 2) * ‖Y - M‖ ^ 2) Set.univ
      (U * Matrix.diagonal (nuclearProxSingularValues μ σ) * Vᵀ) := by
  have hν : 0 ≤ 1 / μ := one_div_nonneg.mpr hμ.le
  have hthresh : Matrix.singularValueThreshold (1 / μ) M =
      U * Matrix.diagonal (nuclearProxSingularValues μ σ) * Vᵀ := by
    rw [Matrix.singularValueThreshold_eq_of_svd hU hV hσ hM hν]
    congr 2; ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.nonnegVecShrinkage_apply,
        nuclearProxSingularValues]
      split_ifs with hgt
      · exact max_eq_left (sub_nonneg.mpr hgt.le)
      · exact max_eq_right (sub_nonpos.mpr (le_of_not_gt hgt))
    · simp [hij]
  rw [← hthresh, isMinOn_univ_iff]; intro Y
  have hscaled := mul_le_mul_of_nonneg_left
    (Matrix.isMin_nuclearProxObj_singularValueThreshold hν M Y) hμ.le
  simp only [Matrix.nuclearProxObj_def] at hscaled
  have hne : μ ≠ 0 := hμ.ne'
  have heq (Z : Matrix m n ℝ) : Matrix.nuclearNorm Z + (μ / 2) * ‖Z - M‖ ^ 2 =
      μ * (1 / μ * Matrix.nuclearNorm Z + 1 / 2 * ‖Z - M‖ ^ 2) := by field_simp [hne]
  rw [heq, heq]; exact hscaled

end Lemma55

/-! ### 4. Shared SVD Norm & Quadratic Expansion Helpers -/

section SVDHelpers

private lemma norm_toEuclideanLin_mul_of_isometry {m p r : Type*}
    [Fintype m] [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r]
    {U : Matrix m p ℝ} (hU : Uᵀ * U = 1) (A : Matrix p r ℝ) (x : EuclideanSpace ℝ r) :
    ‖(U * A).toEuclideanLin x‖ = ‖A.toEuclideanLin x‖ := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul (q := 2) (r := 2), LinearMap.comp_apply]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  set y := Matrix.toEuclideanLin A x
  have hdot : y.ofLp ⬝ᵥ ((Uᵀ * U) *ᵥ y.ofLp) = y.ofLp ⬝ᵥ y.ofLp := by rw [hU, Matrix.one_mulVec]
  have hlhs : ∑ i : m, (U.toEuclideanLin y).ofLp i ^ 2 = y.ofLp ⬝ᵥ ((Uᵀ * U) *ᵥ y.ofLp) := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, sq,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.sum_comm]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ac_rfl
  linarith [show ∑ a : p, y.ofLp a ^ 2 = y.ofLp ⬝ᵥ y.ofLp by simp [dotProduct, sq]]

private lemma singularValues_svd_eq_diagonal {m n r : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {U : Matrix m r ℝ} {V : Matrix n r ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (d : r → ℝ) :
    (Matrix.toEuclideanLin (U * Matrix.diagonal d * Vᵀ)).singularValues =
      (Matrix.toEuclideanLin (Matrix.diagonal d)).singularValues := by
  rw [Matrix.mul_assoc, LinearMap.singularValues_eq_of_norm_apply_eq
    (norm_toEuclideanLin_mul_of_isometry hU (Matrix.diagonal d * Vᵀ)),
    ← LinearMap.singularValues_adjoint, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_transpose,
    LinearMap.singularValues_eq_of_norm_apply_eq
      (norm_toEuclideanLin_mul_of_isometry hV (Matrix.diagonal d)ᵀ),
    ← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]

private lemma singularValues_svd_eq_ite {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {s : ℕ} {U : Matrix m (Fin s) ℝ} {V : Matrix n (Fin s) ℝ} {d : Fin s → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hd : ∀ i, 0 ≤ d i) (hanti : Antitone d) (k : ℕ) :
    (Matrix.toEuclideanLin (U * Matrix.diagonal d * Vᵀ)).singularValues k =
      if hk : k < s then d ⟨k, hk⟩ else 0 := by
  rw [singularValues_svd_eq_diagonal hU hV d]; split_ifs with hk
  · rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    simpa [Real.norm_of_nonneg (hd ⟨k, hk⟩)] using Matrix.singularValues_toLin_diagonal
      (EuclideanSpace.basisFun (Fin s) ℝ) d (Equiv.refl _)
      (by simpa only [Equiv.refl_apply, Real.norm_of_nonneg (hd _)] using hanti) ⟨k, hk⟩
  · refine (Matrix.toEuclideanLin (Matrix.diagonal d)).singularValues_of_finrank_le ?_
    rw [finrank_euclideanSpace, Fintype.card_fin]; omega

private lemma quad_prox_expansion {m n : Type*} [Fintype m] [Fintype n]
    (μ : ℝ) (M Y Ystar G : Matrix m n ℝ) (hG : G = μ • (M - Ystar)) :
    (μ / 2) * ‖Y - M‖ ^ 2 =
      (μ / 2) * ‖Ystar - M‖ ^ 2 + (μ / 2) * ‖Y - Ystar‖ ^ 2 - (Gᵀ * (Y - Ystar)).trace := by
  have hpol : ‖Y - M‖ ^ 2 =
      ‖Y - Ystar‖ ^ 2 + ‖Ystar - M‖ ^ 2 + 2 * ((Ystar - M)ᵀ * (Y - Ystar)).trace := by
    rw [← Matrix.frobeniusBilin_self_eq_norm_sq, show Y - M = (Y - Ystar) + (Ystar - M) by abel]
    simp only [map_add, LinearMap.add_apply, Matrix.frobeniusBilin_symm (Y - Ystar) (Ystar - M),
      Matrix.frobeniusBilin_self_eq_norm_sq, Matrix.frobeniusBilin_eq_trace_transpose_mul]; ring
  have hGtr : (Gᵀ * (Y - Ystar)).trace = -μ * ((Ystar - M)ᵀ * (Y - Ystar)).trace := by
    rw [hG, show M - Ystar = -(Ystar - M) by abel, smul_neg, Matrix.transpose_neg,
      Matrix.transpose_smul, Matrix.neg_mul, Matrix.smul_mul, Matrix.trace_neg,
      Matrix.trace_smul, smul_eq_mul]; ring
  rw [hpol, hGtr]; ring

private lemma sum_min_singularValues_le_nuclearNorm {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (G : Matrix m n ℝ) :
    (∑ k : Fin (min (Fintype.card m) (Fintype.card n)),
      (Matrix.toEuclideanLin G).singularValues k) ≤ Matrix.nuclearNorm G := by
  have hcard_le : min (Fintype.card m) (Fintype.card n) ≤ Fintype.card n := min_le_right _ _
  have himg : (∑ k : Fin (min (Fintype.card m) (Fintype.card n)),
      (Matrix.toEuclideanLin G).singularValues (Fin.castLE hcard_le k)) =
      ∑ x ∈ Finset.univ.image (Fin.castLE hcard_le),
        (Matrix.toEuclideanLin G).singularValues x := by
    rw [Finset.sum_image]
    intro _ _ _ _ h; exact Fin.castLE_injective hcard_le h
  rw [Matrix.nuclearNorm_eq_sum_singularValues,
    show (∑ k : Fin (min (Fintype.card m) (Fintype.card n)),
      (Matrix.toEuclideanLin G).singularValues k) =
      ∑ k : Fin (min (Fintype.card m) (Fintype.card n)),
        (Matrix.toEuclideanLin G).singularValues (Fin.castLE hcard_le k) from rfl, himg]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun k _ _ ↦ (Matrix.toEuclideanLin G).singularValues_nonneg k)

private lemma svd_diagonal_eq_smul_sub {m n r : Type*} [Finite m] [Finite n] [Fintype r]
    [DecidableEq r] (U : Matrix m r ℝ) (V : Matrix n r ℝ) (μ : ℝ) (σ σstar g : r → ℝ)
    (hg : ∀ i, g i = μ * (σ i - σstar i)) :
    U * Matrix.diagonal g * Vᵀ =
      μ • (U * Matrix.diagonal σ * Vᵀ - U * Matrix.diagonal σstar * Vᵀ) := by
  classical
  cases nonempty_fintype m; cases nonempty_fintype n
  have hdiag : Matrix.diagonal g = μ • (Matrix.diagonal σ - Matrix.diagonal σstar) := by
    ext i j; simp [Matrix.diagonal_apply, hg]
  rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]

end SVDHelpers

/-! ### 5. Spectral-Norm Proximal Update — Repaired (Lemma 5.6) -/

section Lemma56

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Prefix average `(∑_{j < k} σ_j - 1 / μ) / k` used in Lemma 5.6. -/
@[expose] noncomputable def spectralPrefixAvg (μ : ℝ) {r : ℕ} (σ : Fin r → ℝ) (k : ℕ) : ℝ :=
  (1 / (k : ℝ)) * ((∑ j : Fin k, if hj : j.1 < r then σ ⟨j.1, hj⟩ else 0) - 1 / μ)

/-- Candidate active index set `{k ∈ {1, ..., r} | spectralPrefixAvg μ σ k ≤ σ_{k-1}}`. -/
@[expose] noncomputable def spectralIndexSet (μ : ℝ) {r : ℕ} (σ : Fin r → ℝ) : Finset ℕ :=
  (Finset.Icc 1 r).filter fun k ↦
    if hk : 0 < k ∧ k ≤ r then spectralPrefixAvg μ σ k ≤ σ ⟨k - 1, by omega⟩ else False

private lemma one_mem_spectralIndexSet {μ : ℝ} (hμ : 0 < μ) {r : ℕ} (hr : 0 < r)
    (σ : Fin r → ℝ) : 1 ∈ spectralIndexSet μ σ := by
  simp only [spectralIndexSet, Finset.mem_filter, Finset.mem_Icc, le_refl, true_and,
    Nat.succ_le_of_lt hr, zero_lt_one, and_self, ↓reduceDIte, spectralPrefixAvg, Nat.cast_one,
    one_div, inv_one, one_mul, Fin.sum_univ_one, Fin.val_zero, hr, Nat.sub_self]
  linarith [inv_nonneg.mpr hμ.le]

/-- Active truncation index `l ∈ {1, ..., r}` (or `0` when `r = 0`) for the spectral-norm proximal
operator. -/
@[expose] noncomputable def spectralProxIndex (μ : ℝ) {r : ℕ} (σ : Fin r → ℝ) : ℕ :=
  if h : 0 < r ∧ (spectralIndexSet μ σ).Nonempty then (spectralIndexSet μ σ).max' h.2 else 0

/-- Repaired nonnegatively clipped threshold
`τ = max 0 ((1 / l) * (∑_{j < l} σ_j - 1 / μ))`. -/
@[expose] noncomputable def spectralProxThreshold (μ : ℝ) {r : ℕ} (σ : Fin r → ℝ) : ℝ :=
  max 0 (spectralPrefixAvg μ σ (spectralProxIndex μ σ))

/-- Repaired spectral-norm proximal singular values:
`σ_* i = if i < l then max 0 ((1 / l) * (∑_{j < l} σ_j - 1 / μ)) else σ i`. -/
@[expose] noncomputable def spectralProxSingularValues
    (μ : ℝ) {r : ℕ} (σ : Fin r → ℝ) : Fin r → ℝ :=
  fun i ↦ if i.1 < spectralProxIndex μ σ then spectralProxThreshold μ σ else σ i

private lemma spectralProx_properties {μ : ℝ} (hμ : 0 < μ) {r : ℕ} (hr : 0 < r)
    {σ : Fin r → ℝ} (hσ : ∀ i, 0 ≤ σ i) (hanti : Antitone σ) :
    1 ≤ spectralProxIndex μ σ ∧ spectralProxIndex μ σ ≤ r ∧
      (∀ i : Fin r, 0 ≤ spectralProxSingularValues μ σ i) ∧
      Antitone (spectralProxSingularValues μ σ) ∧
      (∀ i : Fin r, 0 ≤ μ * (σ i - spectralProxSingularValues μ σ i)) ∧
      (∑ i : Fin r, μ * (σ i - spectralProxSingularValues μ σ i)) ≤ 1 ∧
      (∑ i : Fin r, μ * (σ i - spectralProxSingularValues μ σ i)) *
        spectralProxThreshold μ σ = spectralProxThreshold μ σ := by
  have hne : (spectralIndexSet μ σ).Nonempty := ⟨1, one_mem_spectralIndexSet hμ hr σ⟩
  have hl_eq : spectralProxIndex μ σ = (spectralIndexSet μ σ).max' hne := by
    simp [spectralProxIndex, hr, hne]
  have hl_mem : spectralProxIndex μ σ ∈ spectralIndexSet μ σ :=
    hl_eq ▸ Finset.max'_mem (spectralIndexSet μ σ) hne
  simp only [spectralIndexSet, Finset.mem_filter, Finset.mem_Icc] at hl_mem
  rcases hl_mem with ⟨⟨hl1, hlr⟩, havg_le⟩
  have hlpos : 0 < spectralProxIndex μ σ := by omega
  have havg_le' : spectralPrefixAvg μ σ (spectralProxIndex μ σ) ≤
      σ ⟨spectralProxIndex μ σ - 1, by omega⟩ := by simpa [hlpos, hlr] using havg_le
  have hlt_l (i : Fin r) (hi : i.1 < spectralProxIndex μ σ) :
      spectralProxThreshold μ σ ≤ σ i :=
    max_le (hσ i) (havg_le'.trans (hanti (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hi))))
  have hge_l (i : Fin r) (hi : spectralProxIndex μ σ ≤ i.1) :
      σ i ≤ spectralProxThreshold μ σ := by
    have hlr_strict : spectralProxIndex μ σ < r := lt_of_le_of_lt hi i.2
    have hnot_mem : spectralProxIndex μ σ + 1 ∉ spectralIndexSet μ σ := fun hmem ↦ by
      have hle := Finset.le_max' (spectralIndexSet μ σ) (spectralProxIndex μ σ + 1) hmem
      rw [← hl_eq] at hle; omega
    simp only [spectralIndexSet, Finset.mem_filter, Finset.mem_Icc, not_and] at hnot_mem
    have hnot_avg := hnot_mem ⟨by omega, by omega⟩
    simp only [show 0 < spectralProxIndex μ σ + 1 ∧ spectralProxIndex μ σ + 1 ≤ r from
      ⟨by omega, by omega⟩, and_self, ↓reduceDIte, Nat.add_sub_cancel, not_le] at hnot_avg
    have hl1_pos : (0 : ℝ) < (spectralProxIndex μ σ + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hmul1 := mul_lt_mul_of_pos_left hnot_avg hl1_pos
    dsimp only [spectralPrefixAvg] at hmul1
    rw [← mul_assoc, mul_one_div_cancel hl1_pos.ne', one_mul, Fin.sum_univ_castSucc] at hmul1
    simp [hlr_strict] at hmul1
    have hl_real_pos : (0 : ℝ) < (spectralProxIndex μ σ : ℝ) := Nat.cast_pos.mpr hlpos
    have hlt_avg : σ ⟨spectralProxIndex μ σ, hlr_strict⟩ <
        spectralPrefixAvg μ σ (spectralProxIndex μ σ) := by
      dsimp only [spectralPrefixAvg]; rw [one_div, lt_inv_mul_iff₀ hl_real_pos, one_div]; linarith
    exact (hanti (Fin.mk_le_mk.mpr hi)).trans (hlt_avg.le.trans (le_max_right _ _))
  have hsum_split : ∑ i : Fin r, μ * (σ i - spectralProxSingularValues μ σ i) =
      μ * ((∑ j : Fin (spectralProxIndex μ σ), σ ⟨j.1, lt_of_lt_of_le j.2 hlr⟩) -
        (spectralProxIndex μ σ : ℝ) * spectralProxThreshold μ σ) := by
    have hterm (i : Fin r) : μ * (σ i - spectralProxSingularValues μ σ i) =
        if i.1 < spectralProxIndex μ σ then μ * σ i - μ * spectralProxThreshold μ σ else 0 := by
      dsimp only [spectralProxSingularValues]; split_ifs <;> ring
    have hbij : (Finset.univ.filter fun i : Fin r ↦ i.1 < spectralProxIndex μ σ).card =
        spectralProxIndex μ σ :=
      (Finset.card_bij
        (fun i hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin (spectralProxIndex μ σ)))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun j _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hlr⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)).trans
        (Fintype.card_fin _)
    simp only [hterm, ← Finset.sum_filter, Finset.sum_sub_distrib, Finset.sum_const,
      hbij, nsmul_eq_mul, ← Finset.mul_sum, ← mul_sub]
    congr 2
    exact Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hlr⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩) (fun _ _ ↦ rfl)
  refine ⟨hl1, hlr, fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_, ?_⟩
  · dsimp only [spectralProxSingularValues]; split_ifs
    · exact le_max_left _ _
    · exact hσ i
  · by_cases hi : i.1 < spectralProxIndex μ σ <;> by_cases hj : j.1 < spectralProxIndex μ σ <;>
      simp only [spectralProxSingularValues, hi, hj, ↓reduceIte]
    · exact le_rfl
    · exact hge_l j (Nat.not_lt.mp hj)
    · have hij_nat : i.1 ≤ j.1 := hij; exact absurd (lt_of_le_of_lt hij_nat hj) hi
    · exact hanti hij
  · dsimp only [spectralProxSingularValues]; split_ifs with hi
    · exact mul_nonneg hμ.le (sub_nonneg.mpr (hlt_l i hi))
    · simp
  · rw [hsum_split]
    have hl_real_pos : (0 : ℝ) < (spectralProxIndex μ σ : ℝ) := Nat.cast_pos.mpr hlpos
    have havg_sum : (∑ j : Fin (spectralProxIndex μ σ), if hj : j.1 < r then σ ⟨j.1, hj⟩ else 0) =
        ∑ j : Fin (spectralProxIndex μ σ), σ ⟨j.1, lt_of_lt_of_le j.2 hlr⟩ :=
      Finset.sum_congr rfl fun j _ ↦ by simp [lt_of_lt_of_le j.2 hlr]
    rcases le_total (spectralPrefixAvg μ σ (spectralProxIndex μ σ)) 0 with hnonpos | hnonneg
    · have hτ0 : spectralProxThreshold μ σ = 0 := max_eq_left hnonpos
      rw [hτ0, mul_zero, sub_zero, mul_zero]
      dsimp only [spectralPrefixAvg] at hnonpos; rw [havg_sum] at hnonpos
      have hpos1 : 0 < 1 / (spectralProxIndex μ σ : ℝ) := one_div_pos.mpr hl_real_pos
      have hle_inv :
          ∑ j : Fin (spectralProxIndex μ σ), σ ⟨j.1, lt_of_lt_of_le j.2 hlr⟩ ≤ 1 / μ := by
        rcases mul_nonpos_iff.mp hnonpos with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
      exact ⟨(mul_le_mul_of_nonneg_left hle_inv hμ.le).trans_eq (mul_one_div_cancel hμ.ne'), rfl⟩
    · have hlτ : (spectralProxIndex μ σ : ℝ) * spectralProxThreshold μ σ =
          (∑ j : Fin (spectralProxIndex μ σ), σ ⟨j.1, lt_of_lt_of_le j.2 hlr⟩) - 1 / μ := by
        dsimp only [spectralProxThreshold]; rw [max_eq_right hnonneg]
        dsimp only [spectralPrefixAvg]
        rw [havg_sum, ← mul_assoc, mul_one_div_cancel hl_real_pos.ne', one_mul]
      rw [hlτ, sub_sub_cancel, mul_one_div_cancel hμ.ne', one_mul]; exact ⟨le_rfl, rfl⟩

/-- **Lemma 5.6 (repaired)**: Given `μ > 0` and an ordered SVD
`M = U * diagonal σ * Vᵀ` (`σ_0 ≥ σ_1 ≥ ... ≥ σ_{r-1} ≥ 0`), the clipped simplex-projected
singular values `σ_* = spectralProxSingularValues μ σ` yield a global minimizer
`Y_* = U * diagonal σ_* * Vᵀ` of `Y ↦ ‖Y‖_{S,∞} + (μ / 2) * ‖Y - M‖_F ^ 2`. -/
theorem isMinOn_spectralProx_svd {r : ℕ}
    {μ : ℝ} (hμ : 0 < μ) {U : Matrix m (Fin r) ℝ} {V : Matrix n (Fin r) ℝ} {σ : Fin r → ℝ}
    {M : Matrix m n ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hanti : Antitone σ) (hM : M = U * Matrix.diagonal σ * Vᵀ) :
    IsMinOn (fun Y : Matrix m n ℝ ↦ Matrix.spectralNorm Y + (μ / 2) * ‖Y - M‖ ^ 2) Set.univ
      (U * Matrix.diagonal (spectralProxSingularValues μ σ) * Vᵀ) := by
  rw [isMinOn_univ_iff]; intro Y
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hM0 : M = 0 := by rw [hM]; ext i j; simp
    have hY0 : U * Matrix.diagonal (spectralProxSingularValues μ σ) * Vᵀ = 0 := by ext i j; simp
    rw [hM0, hY0, sub_zero, sub_zero, Matrix.spectralNorm_zero, norm_zero]
    linarith [add_nonneg (Matrix.spectralNorm_nonneg Y) (by positivity : 0 ≤ (μ / 2) * ‖Y‖ ^ 2)]
  · obtain ⟨hl1, _, hσstar_nn, hσstar_anti, hg_nn, hg_sum_le, hg_sum_τ⟩ :=
      spectralProx_properties hμ hr hσ hanti
    let σstar := spectralProxSingularValues μ σ
    let Ystar := U * Matrix.diagonal σstar * Vᵀ
    let g : Fin r → ℝ := fun i ↦ μ * (σ i - σstar i)
    let G := U * Matrix.diagonal g * Vᵀ
    have hG_eq : G = μ • (M - Ystar) := by
      rw [hM]; exact svd_diagonal_eq_smul_sub U V μ σ σstar g fun _ ↦ rfl
    have hlpos : 0 < spectralProxIndex μ σ := by omega
    have hYstar_norm : Matrix.spectralNorm Ystar = spectralProxThreshold μ σ := by
      rw [← Matrix.singularValue_zero_eq_spectralNorm, Matrix.singularValue_def,
        singularValues_svd_eq_ite hU hV hσstar_nn hσstar_anti 0]
      simp [hr, spectralProxSingularValues, hlpos]
    have hG_Ystar : (Gᵀ * Ystar).trace = Matrix.spectralNorm Ystar := by
      rw [Matrix.trace_transpose_mul_eq_of_simultaneous_svd hU hV g σstar, hYstar_norm]
      have hterm : ∑ i : Fin r, g i * σstar i = (∑ i : Fin r, g i) * spectralProxThreshold μ σ := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [g, σstar, spectralProxSingularValues]; split_ifs <;> simp
      rw [hterm, hg_sum_τ]
    have hG_Y : (Gᵀ * Y).trace ≤ Matrix.spectralNorm Y := by
      have hsv_le (k : Fin (min (Fintype.card m) (Fintype.card n))) :
          (Matrix.toEuclideanLin Y).singularValues k ≤ Matrix.spectralNorm Y := by
        rw [← Matrix.singularValue_zero_eq_spectralNorm Y, Matrix.singularValue_def]
        exact (Matrix.toEuclideanLin Y).singularValues_antitone (Nat.zero_le _)
      have hsum_G : (∑ k : Fin (min (Fintype.card m) (Fintype.card n)),
          (Matrix.toEuclideanLin G).singularValues k) ≤ 1 :=
        (sum_min_singularValues_le_nuclearNorm G).trans
          ((Matrix.nuclearNorm_of_svd hU hV hg_nn).trans_le hg_sum_le)
      have hle1 := (Matrix.trace_transpose_mul_le_sum_mul_singularValues G Y).trans
        (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hsv_le k)
          ((Matrix.toEuclideanLin G).singularValues_nonneg k))
      rw [← Finset.sum_mul] at hle1
      exact (hle1.trans (mul_le_mul_of_nonneg_right hsum_G
        (Matrix.spectralNorm_nonneg Y))).trans_eq (one_mul _)
    have hquad := quad_prox_expansion μ M Y Ystar G hG_eq
    have htr_sub : (Gᵀ * (Y - Ystar)).trace = (Gᵀ * Y).trace - (Gᵀ * Ystar).trace := by
      rw [Matrix.mul_sub, Matrix.trace_sub]
    linarith [show 0 ≤ (μ / 2) * ‖Y - Ystar‖ ^ 2 by positivity]

end Lemma56

/-! ### 6. Schatten `p`-Norm Proximal Update for `p ∈ (1, ∞)` (Lemma 5.7) -/

section Lemma57

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- **Existence and uniqueness of the scalar proximal root**: for `1 < p`,
`0 < μ`, and `0 ≤ s`, there exists a unique `x ≥ 0` solving `p * x ^ (p - 1) + μ * (x - s) = 0`. -/
theorem existsUnique_schattenProxRoot {p μ s : ℝ} (hp : 1 < p) (hμ : 0 < μ) (hs : 0 ≤ s) :
    ∃! x : ℝ, 0 ≤ x ∧ p * x ^ (p - 1) + μ * (x - s) = 0 := by
  let φ : ℝ → ℝ := fun x ↦ p * x ^ (p - 1) + μ * (x - s)
  have hp1 : 0 < p - 1 := by linarith
  have hcont : ContinuousOn φ (Set.Icc 0 (s + 1)) := ((continuous_const.mul
    (Real.continuous_rpow_const hp1.le)).add (continuous_const.mul (continuous_id.sub
    continuous_const))).continuousOn
  have h0 : (0 : ℝ) ∈ Set.Icc (φ 0) (φ (s + 1)) :=
    ⟨by simp only [φ, Real.zero_rpow hp1.ne']; nlinarith,
     by dsimp only [φ]; nlinarith [show 0 ≤ p * (s + 1) ^ (p - 1) by positivity]⟩
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc (by linarith : 0 ≤ s + 1) hcont h0
  have hstrict : StrictMonoOn φ (Set.Ici 0) := fun a ha b hb hab ↦ by
    dsimp only [φ]; nlinarith [Real.rpow_lt_rpow ha hab hp1]
  exact ⟨x₀, ⟨hx₀_mem.1, hx₀_eq⟩, fun y ⟨hy_nn, hy_eq⟩ ↦
    hstrict.injOn hy_nn hx₀_mem.1 (hy_eq.trans hx₀_eq.symm)⟩

/-- The unique nonnegative root `x ≥ 0` of `p * x ^ (p - 1) + μ * (x - s) = 0`. -/
@[expose] noncomputable def schattenProxRoot (p μ s : ℝ) : ℝ :=
  if h : 1 < p ∧ 0 < μ ∧ 0 ≤ s then (existsUnique_schattenProxRoot h.1 h.2.1 h.2.2).choose else 0

theorem schattenProxRoot_nonneg {p μ s : ℝ} (hp : 1 < p) (hμ : 0 < μ) (hs : 0 ≤ s) :
    0 ≤ schattenProxRoot p μ s := by
  simpa [schattenProxRoot, hp, hμ, hs] using
    (existsUnique_schattenProxRoot hp hμ hs).choose_spec.1.1

theorem schattenProxRoot_spec {p μ s : ℝ} (hp : 1 < p) (hμ : 0 < μ) (hs : 0 ≤ s) :
    p * (schattenProxRoot p μ s) ^ (p - 1) + μ * (schattenProxRoot p μ s - s) = 0 := by
  simpa [schattenProxRoot, hp, hμ, hs] using
    (existsUnique_schattenProxRoot hp hμ hs).choose_spec.1.2

/-- Coordinatewise Schatten `p`-proximal singular value mapping. -/
@[expose] noncomputable def schattenProxSingularValues
    (p μ : ℝ) {r : Type*} (σ : r → ℝ) : r → ℝ :=
  fun i ↦ schattenProxRoot p μ (σ i)

private lemma rpow_tangent_ineq {p a b : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ p + p * a ^ (p - 1) * (b - a) ≤ b ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp [Real.zero_rpow hp0.ne', Real.zero_rpow hp1.ne', Real.rpow_nonneg hb p]
  · rcases hb.eq_or_lt with rfl | hb_pos
    · have hmul : a ^ (p - 1) * a = a ^ p := by rw [← Real.rpow_add_one ha_pos.ne', sub_add_cancel]
      rw [Real.zero_rpow hp0.ne']; nlinarith [Real.rpow_pos_of_pos ha_pos p]
    · let g : ℝ → ℝ := fun t ↦ t ^ p - p * a ^ (p - 1) * t
      have hg_cont : Continuous g :=
        (Real.continuous_rpow_const hp0.le).sub (continuous_const.mul continuous_id)
      have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g (p * t ^ (p - 1) - p * a ^ (p - 1)) t :=
        fun t ht ↦ ((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).congr_deriv (by ring)).sub
          ((hasDerivAt_id t).const_mul _ |>.congr_deriv (by ring))
      have hdiff {x y : ℝ} (hx : 0 < x) : DifferentiableOn ℝ g (interior (Set.Icc x y)) :=
        fun t ht ↦ (hderiv t
          (lt_of_lt_of_le hx (interior_subset ht).1)).differentiableAt.differentiableWithinAt
      rcases le_total a b with hab | hba
      · have := monotoneOn_of_deriv_nonneg (convex_Icc a b) hg_cont.continuousOn (hdiff ha_pos)
          (fun t ht ↦ by rw [(hderiv t (lt_of_lt_of_le ha_pos (interior_subset ht).1)).deriv]
                         nlinarith [Real.rpow_le_rpow ha_pos.le (interior_subset ht).1 hp1.le])
          ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
        dsimp only [g] at this; linarith
      · have := antitoneOn_of_deriv_nonpos (convex_Icc b a) hg_cont.continuousOn (hdiff hb_pos)
          (fun t ht ↦ by have ht_pos : 0 < t := lt_of_lt_of_le hb_pos (interior_subset ht).1
                         rw [(hderiv t ht_pos).deriv]
                         nlinarith [Real.rpow_le_rpow ht_pos.le (interior_subset ht).2 hp1.le])
          ⟨le_rfl, hba⟩ ⟨hba, le_rfl⟩ hba
        dsimp only [g] at this; linarith

private lemma sum_fin_castLE_eq {a b : ℕ} (hab : a ≤ b) (f : Fin b → ℝ)
    (hf : ∀ k : Fin b, a ≤ k.1 → f k = 0) :
    (∑ k : Fin a, f (Fin.castLE hab k)) = ∑ k : Fin b, f k := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hab)))]
  · exact (Finset.sum_image (f := f) fun _ _ _ _ h ↦ Fin.castLE_injective hab h).symm
  · intro k _ hk; refine hf k (by by_contra hlt; exact hk (Finset.mem_image.mpr
      ⟨⟨k.1, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩))

private lemma schattenNorm_rpow_eq_sum_min {p : ℝ} (hp : 0 < p) (Y : Matrix m n ℝ) :
    (Matrix.schattenNorm p Y) ^ p = ∑ k : Fin (min (Fintype.card m) (Fintype.card n)),
      ((Matrix.toEuclideanLin Y).singularValues k) ^ p := by
  have hsum_nn : 0 ≤ ∑ i : Fin (Fintype.card n), ((Matrix.toEuclideanLin Y).singularValues i) ^ p :=
    Finset.sum_nonneg fun i _ ↦
      Real.rpow_nonneg ((Matrix.toEuclideanLin Y).singularValues_nonneg i) p
  change ((∑ i : Fin (Fintype.card n),
      ((Matrix.toEuclideanLin Y).singularValues i) ^ p) ^ (1 / p)) ^ p = _
  rw [← Real.rpow_mul hsum_nn, one_div_mul_cancel hp.ne', Real.rpow_one]
  refine (sum_fin_castLE_eq (min_le_right _ _) _ fun k hge ↦ ?_).symm
  have hzero : (Matrix.toEuclideanLin Y).singularValues k = 0 := by
    rcases le_total (Fintype.card m) (Fintype.card n) with hmn | hnm
    · rw [min_eq_left hmn] at hge; rw [← LinearMap.singularValues_adjoint]
      exact (Matrix.toEuclideanLin Y).adjoint.singularValues_of_finrank_le
        (by simpa [finrank_euclideanSpace] using hge)
    · rw [min_eq_right hnm] at hge
      exact (Matrix.toEuclideanLin Y).singularValues_of_finrank_le
        (by simpa [finrank_euclideanSpace] using hge)
  simp [hzero, Real.zero_rpow hp.ne']

private lemma transpose_submatrix_perm_mul_self {k r s : Type*} [Fintype k]
    [DecidableEq r] [DecidableEq s] (π : s ≃ r) (W : Matrix k r ℝ) (hW : Wᵀ * W = 1) :
    (W.submatrix id π)ᵀ * W.submatrix id π = 1 := by
  ext a b; simpa [Matrix.mul_apply, Matrix.one_apply, π.injective.eq_iff] using
    congrFun (congrFun hW (π a)) (π b)

/-- **Lemma 5.7**: Given `1 < p`, `0 < μ`, and an SVD
`M = U * diagonal σ * Vᵀ` (`∀ i, 0 ≤ σ i`),
`Y_* = U * diagonal (schattenProxSingularValues p μ σ) * Vᵀ` minimizes
`Y ↦ ‖Y‖_{S,p}^p + (μ / 2) * ‖Y - M‖_F ^ 2` over all `Y : Matrix m n ℝ`. -/
theorem isMinOn_schattenProx_svd {r : Type*} [Fintype r] [DecidableEq r]
    {p μ : ℝ} (hp : 1 < p) (hμ : 0 < μ) {U : Matrix m r ℝ} {V : Matrix n r ℝ} {σ : r → ℝ}
    {M : Matrix m n ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hM : M = U * Matrix.diagonal σ * Vᵀ) :
    IsMinOn (fun Y : Matrix m n ℝ ↦ (Matrix.schattenNorm p Y) ^ p + (μ / 2) * ‖Y - M‖ ^ 2)
      Set.univ (U * Matrix.diagonal (schattenProxSingularValues p μ σ) * Vᵀ) := by
  rw [isMinOn_univ_iff]; intro Y
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  let σstar := schattenProxSingularValues p μ σ; let Ystar := U * Matrix.diagonal σstar * Vᵀ
  let g : r → ℝ := fun i ↦ p * (σstar i) ^ (p - 1); let G := U * Matrix.diagonal g * Vᵀ
  have hσstar_nn (i : r) : 0 ≤ σstar i := schattenProxRoot_nonneg hp hμ (hσ i)
  have hg_nn (i : r) : 0 ≤ g i := by dsimp only [g]; positivity [hσstar_nn i]
  have hG_eq : G = μ • (M - Ystar) := by
    rw [hM]; refine svd_diagonal_eq_smul_sub U V μ σ σstar g fun i ↦ ?_
    dsimp only [g, σstar, schattenProxSingularValues]; linarith [schattenProxRoot_spec hp hμ (hσ i)]
  let π : Fin (Fintype.card r) ≃ r :=
    (Fin.revPerm.trans (Tuple.sort (σstar ∘ (Fintype.equivFin r).symm))).trans
      (Fintype.equivFin r).symm
  have hσstar_anti : Antitone (σstar ∘ π) := fun _ _ hab ↦
    Tuple.monotone_sort (σstar ∘ (Fintype.equivFin r).symm) (Fin.rev_le_rev.mpr hab)
  have hg_anti : Antitone (g ∘ π) := fun a b hab ↦
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hσstar_nn _) (hσstar_anti hab) hp1.le) hp0.le
  let U' := U.submatrix id π; let V' := V.submatrix id π
  have hU' := transpose_submatrix_perm_mul_self π U hU
  have hV' := transpose_submatrix_perm_mul_self π V hV
  have hreidx (d : r → ℝ) : U * Matrix.diagonal d * Vᵀ = U' * Matrix.diagonal (d ∘ π) * V'ᵀ := by
    ext i j; simp only [U', V', Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply, id_eq, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    exact (Fintype.sum_equiv π (fun k ↦ U i (π k) * d (π k) * V j (π k))
      (fun a ↦ U i a * d a * V j a) fun _ ↦ rfl).symm
  have hsv_svd (d : r → ℝ) (hd : ∀ i, 0 ≤ d i) (hanti : Antitone (d ∘ π)) (k : ℕ) :
      (Matrix.toEuclideanLin (U * Matrix.diagonal d * Vᵀ)).singularValues k =
        if hk : k < Fintype.card r then (d ∘ π) ⟨k, hk⟩ else 0 := by
    rw [hreidx d]; exact singularValues_svd_eq_ite hU' hV' (fun j ↦ hd (π j)) hanti k
  let f : Fin (min (Fintype.card m) (Fintype.card n)) → ℝ := fun k ↦
    (Matrix.toEuclideanLin G).singularValues k * (Matrix.toEuclideanLin Ystar).singularValues k
  have hG_Ystar_eq : (Gᵀ * Ystar).trace = ∑ k, f k := by
    dsimp only [G, Ystar]
    rw [hreidx g, hreidx σstar, Matrix.trace_transpose_mul_eq_of_simultaneous_svd hU' hV']
    have hcard_le : Fintype.card r ≤ min (Fintype.card m) (Fintype.card n) := le_min
      ((by simpa using (Matrix.isOrthonormalCols_iff.mpr hU').rank_eq_card.symm :
          Fintype.card r = U'.rank) ▸ U'.rank_le_card_height)
      ((by simpa using (Matrix.isOrthonormalCols_iff.mpr hV').rank_eq_card.symm :
          Fintype.card r = V'.rank) ▸ V'.rank_le_card_height)
    simp_rw [show ∀ i : Fin (Fintype.card r),
        (g ∘ π) i * (σstar ∘ π) i = f (Fin.castLE hcard_le i) from fun i ↦ by
      dsimp only [f]; rw [Fin.val_castLE, hsv_svd g hg_nn hg_anti i.1,
        hsv_svd σstar hσstar_nn hσstar_anti i.1]; simp [i.2]]
    exact sum_fin_castLE_eq hcard_le f fun k hge ↦ by
      dsimp only [f]; rw [hsv_svd g hg_nn hg_anti k.1, hsv_svd σstar hσstar_nn hσstar_anti k.1]
      simp [hge]
  have hsum_tang : (Matrix.schattenNorm p Ystar) ^ p + (Gᵀ * (Y - Ystar)).trace ≤
      (Matrix.schattenNorm p Y) ^ p := by
    rw [schattenNorm_rpow_eq_sum_min hp0 Ystar, schattenNorm_rpow_eq_sum_min hp0 Y,
      Matrix.mul_sub, Matrix.trace_sub, hG_Ystar_eq]
    refine (add_le_add_right
      (sub_le_sub_right (Matrix.trace_transpose_mul_le_sum_mul_singularValues G Y) (∑ k, f k))
      (∑ k : Fin (min (Fintype.card m) (Fintype.card n)),
        ((Matrix.toEuclideanLin Ystar).singularValues k) ^ p)).trans ?_
    dsimp only [f]; rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hgk : (Matrix.toEuclideanLin G).singularValues k =
        p * ((Matrix.toEuclideanLin Ystar).singularValues k) ^ (p - 1) := by
      rw [hsv_svd g hg_nn hg_anti k.1, hsv_svd σstar hσstar_nn hσstar_anti k.1]
      split_ifs <;> simp [g, Real.zero_rpow hp1.ne']
    rw [← mul_sub, hgk]
    exact rpow_tangent_ineq hp ((Matrix.toEuclideanLin Ystar).singularValues_nonneg k)
      ((Matrix.toEuclideanLin Y).singularValues_nonneg k)
  linarith [quad_prox_expansion μ M Y Ystar G hG_eq,
    show 0 ≤ (μ / 2) * ‖Y - Ystar‖ ^ 2 by positivity]

end Lemma57

/-! ### 7. Unified Schatten Proximal Operator and Algorithm 3 -/

section Algorithm3
variable {m n p q : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Fintype p] [Fintype q]

/-- The Schatten `p`-proximal loss term: `‖Y‖_{S,∞}` for `p = ⊤`,
`‖Y‖_{S,1}` for `p = 1`, and `‖Y‖_{S,p}^p` for `1 < p < ⊤`. -/
@[expose] noncomputable def schattenProxLoss (p : ℝ≥0∞) (Y : Matrix m n ℝ) : ℝ :=
  if p = ⊤ then Matrix.spectralNorm Y else if p = 1 then Matrix.nuclearNorm Y
  else (Matrix.schattenNorm p.toReal Y) ^ p.toReal

/-- Explicit Schatten `p`-proximal update operator `schattenProxUpdate p μ M`
(Algorithm 3, lines 3–13). -/
@[expose] noncomputable def schattenProxUpdate
    (p : ℝ≥0∞) (μ : ℝ) (M : Matrix m n ℝ) : Matrix m n ℝ :=
  let em := Fintype.equivFin m; let en := Fintype.equivFin n
  let D := Matrix.canonicalThinSVD (M.submatrix em.symm en.symm)
  (D.U.submatrix em id) * Matrix.diagonal (if p = ⊤ then spectralProxSingularValues μ D.s
    else if p = 1 then nuclearProxSingularValues μ D.s
    else schattenProxSingularValues p.toReal μ D.s) * (D.V.submatrix en id)ᵀ

private lemma submatrix_equiv_isOrthonormalCols {k : Type*} [Fintype k] {s : ℕ}
    (ek : k ≃ Fin (Fintype.card k)) (W : Matrix (Fin (Fintype.card k)) (Fin s) ℝ)
    (hW : W.IsOrthonormalCols) : (W.submatrix ek id)ᵀ * W.submatrix ek id = 1 := by
  ext a b; simpa [Matrix.mul_apply, Matrix.one_apply] using (Fintype.sum_equiv ek
    (fun i ↦ W (ek i) a * W (ek i) b) (fun i ↦ W i a * W i b) fun _ ↦ rfl).trans
    (congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hW) a) b)

/-- Optimality of `schattenProxUpdate p μ M` for every `1 ≤ p ≤ ⊤` and `0 < μ`. -/
theorem isMinOn_schattenProxUpdate {p : ℝ≥0∞} (hp : 1 ≤ p) {μ : ℝ} (hμ : 0 < μ) (M : Matrix m n ℝ) :
    IsMinOn (fun Y : Matrix m n ℝ ↦ schattenProxLoss p Y + (μ / 2) * ‖Y - M‖ ^ 2) Set.univ
      (schattenProxUpdate p μ M) := by
  let em := Fintype.equivFin m; let en := Fintype.equivFin n
  let D := Matrix.canonicalThinSVD (M.submatrix em.symm en.symm)
  have hD := Matrix.isOrderedThinSVD_canonicalThinSVD (M.submatrix em.symm en.symm)
  have hM : M = (D.U.submatrix em id) * Matrix.diagonal D.s * (D.V.submatrix en id)ᵀ := by
    ext i j; simpa [Matrix.CompactSVD.eval_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using
      congrFun (congrFun hD.1.2.2.2 (em i)) (en j)
  by_cases htop : p = ⊤
  · simp only [schattenProxLoss, schattenProxUpdate, htop, ↓reduceIte]
    exact isMinOn_spectralProx_svd hμ (submatrix_equiv_isOrthonormalCols em D.U hD.1.1)
      (submatrix_equiv_isOrthonormalCols en D.V hD.1.2.1) hD.1.2.2.1 hD.2 hM
  by_cases hone : p = 1
  · simp only [schattenProxLoss, schattenProxUpdate, hone, ↓reduceIte]
    exact isMinOn_nuclearProx_svd hμ (submatrix_equiv_isOrthonormalCols em D.U hD.1.1)
      (submatrix_equiv_isOrthonormalCols en D.V hD.1.2.1) hD.1.2.2.1 hM
  have hp1 : 1 < p.toReal := by simpa using
    (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).mpr (lt_of_le_of_ne hp (Ne.symm hone))
  simp only [schattenProxLoss, schattenProxUpdate, htop, hone, ↓reduceIte]
  exact isMinOn_schattenProx_svd hp1 hμ (submatrix_equiv_isOrthonormalCols em D.U hD.1.1)
    (submatrix_equiv_isOrthonormalCols en D.V hD.1.2.1) hD.1.2.2.1 hM

/-- **Algorithm 3**: Any sequence `(X, Y, Δ)` generated with
`Y (k + 1) = schattenProxUpdate p μ (A + Δ k - B * X (k + 1) * C)` satisfies the Dykstra
recurrence `IsDykstraSequence (schattenProxLoss p) A B C S μ X Y Δ`. -/
theorem isDykstraSequence_of_schattenProxUpdate {r : ℝ≥0∞} (hr : 1 ≤ r) {μ : ℝ} (hμ : 0 < μ)
    (A : Matrix m n ℝ) (B : Matrix m p ℝ) (C : Matrix q n ℝ) (S : Set (Matrix p q ℝ))
    (X : ℕ → Matrix p q ℝ) (Y : ℕ → Matrix m n ℝ) (Δ : ℕ → Matrix m n ℝ)
    (hX : ∀ k : ℕ, X (k + 1) ∈ S ∧
      IsMinOn (fun X' ↦ ‖Y k - A + B * X' * C - Δ k‖ ^ 2) S (X (k + 1)))
    (hY : ∀ k : ℕ, Y (k + 1) = schattenProxUpdate r μ (A + Δ k - B * X (k + 1) * C))
    (hΔ : ∀ k : ℕ, Δ (k + 1) = Δ k - Y (k + 1) + A - B * X (k + 1) * C) :
    IsDykstraSequence (schattenProxLoss r) A B C S μ X Y Δ :=
  ⟨hX, fun k ↦ by
    rw [hY k]; convert isMinOn_schattenProxUpdate hr hμ (A + Δ k - B * X (k + 1) * C) using 2
    congr 2; abel_nf, hΔ⟩

end Algorithm3
end Papers.arxiv_2605_30181
