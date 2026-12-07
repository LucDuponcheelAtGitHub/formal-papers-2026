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

public import PaperLib.Optimization.Conic.SymmetricKronecker
public import Mathlib.Data.Sym.Card
public import Papers.arxiv_2608_24709.DataDrivenLP

/-!
# Polynomial Feature Space, Vectorization Isomorphism, and Matrix Moment Condition

This module formalizes the first part of Section IV.B of Martinelli et al. (`arXiv:2608.24709v1`):

1. **Multivariate monomial basis and `vec`/`mat` isomorphism** (Section IV.B, lines 295–310):
   the complete vector of monomials $p(z)$ of degree at most $d$ on $\mathbb{R}^{n+m}$ of dimension
   $\rho = \binom{n+m+d}{d}$, the symmetric matrix parameter count $r = \rho(\rho+1)/2$, the
   vectorization isomorphism $\mathrm{vec} / \mathrm{mat}$ (both in the reduced $r = \rho(\rho+1)/2$
   symmetric parameterization via `Matrix.svec` / `Matrix.svecInv` and in the ambient $\rho^2$
   matrix representation), and the quadratic-form identity
   $p(z)^\top Q p(z) = (\mathrm{vec} Q)^\top \mathrm{vec}(p(z) p(z)^\top)$.
2. **Proposition 1 (lines 312–320)**: for polynomial features
   $\phi(z) = \mathrm{vec}(p(z) p(z)^\top)$, the data-driven LP Eq. (6) has a
   finite optimal value if and only if there exists $\lambda \in \mathbb{R}^N_+$ satisfying the
   matrix moment equation $\int_{\mathbf{Z}} p(z) p(z)^\top c(dz) = \mathrm{mat}(\mathbf{\Phi}
   \lambda)$, proved for both the reduced $r = \rho(\rho+1)/2$ symmetric parameterization
   (`polySymmDataLP_bounded_iff_exists_nonneg_mat`) and the full $\rho^2$ vectorization
   (`polyDataLP_bounded_iff_exists_nonneg_mat`), along with their equivalence.

## Main declarations

- `MonomialIdx`, `card_monomialIdx`, `card_symmMatrixParams`, `monomialVec`, `monomialVecFin`,
  `matVec`, `unvecMat`, `dotProduct_matVec_eq_quadForm`, `dotProduct_svec_eq_quadForm`,
  `polySymmFeatureMap`, `polySymmFeatureMapFin`, `card_polySymmFeatureMapFin`,
  `polyFeatureMap`, `polyFeatureMapFin`.
- `svecInv_polySymmDataMatrix_mulVec`, `polySymmDataLP_bounded_iff_exists_nonneg_mat`,
  `polySymmDataLP_bounded_iff_polyDataLP_bounded`, `unvecMat_polyDataMatrix_mulVec`,
  `polyDataLP_bounded_iff_exists_nonneg_mat`.

## Source correspondence

In `L-CSS_Final_Version.tex`:
- Section IV.B (lines 295–310): `MonomialIdx`, `card_monomialIdx`, `card_symmMatrixParams`,
  `monomialVec`, `monomialVecFin`, `dotProduct_svec_eq_quadForm`, `polySymmFeatureMap`,
  `polySymmFeatureMapFin`, `card_polySymmFeatureMapFin`, `matVec`, `unvecMat`,
  `dotProduct_matVec_eq_quadForm`, `polyFeatureMap`, `polyFeatureMapFin`.
- Section IV.B, Proposition 1 (Eq. (9), lines 312–320):
  `svecInv_polySymmDataMatrix_mulVec`, `polySymmDataLP_bounded_iff_exists_nonneg_mat`,
  `polySymmDataLP_bounded_iff_polyDataLP_bounded`, `unvecMat_polyDataMatrix_mulVec`,
  `polyDataLP_bounded_iff_exists_nonneg_mat`.
-/

public section

open MeasureTheory
open scoped Matrix

namespace Papers.arxiv_2608_24709

section MonomialBasisAndVec

/-- Index type for multivariate monomials of total degree at most `d` in `k` variables,
represented via homogeneous degree-`d` multisets `Sym (Fin (k + 1)) d` where coordinate `0`
records the slack degree `d - deg`. -/
abbrev MonomialIdx (k d : ℕ) : Type :=
  Sym (Fin (k + 1)) d

/-- Dimension `ρ = Nat.choose (k + d) d` of the complete monomial basis of degree at most `d` in
`k` variables (Section IV.B, line 308). -/
theorem card_monomialIdx (k d : ℕ) :
    Fintype.card (MonomialIdx k d) = Nat.choose (k + d) d := by
  rw [Sym.card_sym_eq_choose, Fintype.card_fin]
  congr 1
  omega

/-- Number of free parameters `r = ρ * (ρ + 1) / 2` in a symmetric `ρ × ρ` matrix
(Section IV.B, line 308). -/
theorem card_symmMatrixParams (ρ : ℕ) :
    Fintype.card (Matrix.UpperTriIdx ρ) = ρ * (ρ + 1) / 2 :=
  Matrix.card_upperTriIdx ρ

/-- Complete vector `p(z)` of monomials in `z : Fin k → ℝ` of total degree at most `d`
(Section IV.B, line 300). -/
@[expose] def monomialVec {k : ℕ} (d : ℕ) (z : Fin k → ℝ) : MonomialIdx k d → ℝ :=
  fun s ↦ ∏ j : Fin k, z j ^ s.1.count j.succ

/-- Definitional entry formula for `monomialVec`. -/
lemma monomialVec_def {k : ℕ} (d : ℕ) (z : Fin k → ℝ) (s : MonomialIdx k d) :
    monomialVec d z s = ∏ j : Fin k, z j ^ s.1.count j.succ := rfl

/-- Column-wise matrix vectorization `vec : ℝ^{ρ × ρ} → ℝ^{ρ × ρ}` (Section IV.B, line 300). -/
@[expose] def matVec {ρ : Type*} (M : Matrix ρ ρ ℝ) : ρ × ρ → ℝ :=
  fun p ↦ M p.1 p.2

/-- Inverse matricization `mat : ℝ^{ρ × ρ} → ℝ^{ρ × ρ}` (Section IV.B, line 318). -/
@[expose] def unvecMat {ρ : Type*} (v : ρ × ρ → ℝ) : Matrix ρ ρ ℝ :=
  Matrix.of fun a b ↦ v (a, b)

@[simp, grind =]
lemma matVec_apply {ρ : Type*} (M : Matrix ρ ρ ℝ) (p : ρ × ρ) :
    matVec M p = M p.1 p.2 := rfl

@[simp, grind =]
lemma unvecMat_apply {ρ : Type*} (v : ρ × ρ → ℝ) (a b : ρ) :
    unvecMat v a b = v (a, b) := rfl

@[simp]
lemma matVec_unvecMat {ρ : Type*} (v : ρ × ρ → ℝ) :
    matVec (unvecMat v) = v := rfl

@[simp]
lemma unvecMat_matVec {ρ : Type*} (M : Matrix ρ ρ ℝ) :
    unvecMat (matVec M) = M := by
  ext a b
  rfl

lemma unvecMat_add {ρ : Type*} (u v : ρ × ρ → ℝ) :
    unvecMat (u + v) = unvecMat u + unvecMat v := by
  ext a b
  rfl

lemma unvecMat_sub {ρ : Type*} (u v : ρ × ρ → ℝ) :
    unvecMat (u - v) = unvecMat u - unvecMat v := by
  ext a b
  rfl

lemma unvecMat_smul {ρ : Type*} (c : ℝ) (v : ρ × ρ → ℝ) :
    unvecMat (c • v) = c • unvecMat v := by
  ext a b
  rfl

lemma unvecMat_sum {ι ρ : Type*} (s : Finset ι) (f : ι → (ρ × ρ → ℝ)) :
    unvecMat (∑ i ∈ s, f i) = ∑ i ∈ s, unvecMat (f i) := by
  ext a b
  simp [Matrix.sum_apply]

/-- Quadratic-form vectorization identity `pᵀ Q p = (vec Q)ᵀ vec(p pᵀ)` (Section IV.B, line 300). -/
theorem dotProduct_matVec_eq_quadForm {ρ : Type*} [Fintype ρ]
    (Q : Matrix ρ ρ ℝ) (p : ρ → ℝ) :
    matVec Q ⬝ᵥ matVec (Matrix.vecMulVec p p) = p ⬝ᵥ (Q *ᵥ p) := by
  simp only [dotProduct, matVec_apply, Matrix.vecMulVec_apply, Matrix.mulVec, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- Polynomial feature map `φ(z) = vec(p(z) p(z)ᵀ)` indexed by `MonomialIdx k d × MonomialIdx k d`
(Section IV.B, line 304). -/
@[expose] def polyFeatureMap {k : ℕ} (d : ℕ) (z : Fin k → ℝ) :
    MonomialIdx k d × MonomialIdx k d → ℝ :=
  matVec (Matrix.vecMulVec (monomialVec d z) (monomialVec d z))

@[simp, grind =]
lemma polyFeatureMap_apply {k : ℕ} (d : ℕ) (z : Fin k → ℝ)
    (ab : MonomialIdx k d × MonomialIdx k d) :
    polyFeatureMap d z ab = monomialVec d z ab.1 * monomialVec d z ab.2 := rfl

/-- Equivalently indexed polynomial feature map `φ(z) : Fin r → ℝ` with
`r = Fintype.card (MonomialIdx k d × MonomialIdx k d) = (Nat.choose (k + d) d)^2`. -/
@[expose] noncomputable def polyFeatureMapFin {k : ℕ} (d : ℕ) (z : Fin k → ℝ) :
    Fin (Fintype.card (MonomialIdx k d × MonomialIdx k d)) → ℝ :=
  polyFeatureMap d z ∘ (Fintype.equivFin (MonomialIdx k d × MonomialIdx k d)).symm

@[simp, grind =]
lemma polyFeatureMapFin_apply {k : ℕ} (d : ℕ) (z : Fin k → ℝ)
    (p : Fin (Fintype.card (MonomialIdx k d × MonomialIdx k d))) :
    polyFeatureMapFin d z p =
      polyFeatureMap d z ((Fintype.equivFin (MonomialIdx k d × MonomialIdx k d)).symm p) := rfl

/-- Monomial vector `p(z) : Fin ρ → ℝ` indexed by `Fin (Fintype.card (MonomialIdx k d))`,
where `ρ = Nat.choose (k + d) d`. -/
@[expose] noncomputable def monomialVecFin {k : ℕ} (d : ℕ) (z : Fin k → ℝ) :
    Fin (Fintype.card (MonomialIdx k d)) → ℝ :=
  monomialVec d z ∘ (Fintype.equivFin (MonomialIdx k d)).symm

@[simp, grind =]
lemma monomialVecFin_apply {k : ℕ} (d : ℕ) (z : Fin k → ℝ)
    (a : Fin (Fintype.card (MonomialIdx k d))) :
    monomialVecFin d z a = monomialVec d z ((Fintype.equivFin (MonomialIdx k d)).symm a) := rfl

/-- Symmetric quadratic-form vectorization identity
`pᵀ Q p = svec(Q)ᵀ svec(p pᵀ)` for any symmetric matrix `Q` (Section IV.B, lines 300–308). -/
theorem dotProduct_svec_eq_quadForm {ρ : ℕ} {Q : Matrix (Fin ρ) (Fin ρ) ℝ}
    (hQ : Q.IsSymm) (p : Fin ρ → ℝ) :
    Q.svec ⬝ᵥ (Matrix.vecMulVec p p).svec = p ⬝ᵥ (Q *ᵥ p) := by
  have hpp : (Matrix.vecMulVec p p).IsSymm := by
    ext i j
    simp [Matrix.vecMulVec_apply, mul_comm]
  rw [Matrix.dotProduct_svec_eq_trace_mul hQ hpp]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hQ.apply j i]
  ring

/-- Reduced symmetric polynomial feature map `φ(z) = svec(p(z) p(z)ᵀ)` indexed by
`Matrix.UpperTriIdx (Fintype.card (MonomialIdx k d))` of dimension `r = ρ(ρ+1)/2`
(Section IV.B, lines 304–308). -/
@[expose] noncomputable def polySymmFeatureMap {k : ℕ} (d : ℕ) (z : Fin k → ℝ) :
    Matrix.UpperTriIdx (Fintype.card (MonomialIdx k d)) → ℝ :=
  (Matrix.vecMulVec (monomialVecFin d z) (monomialVecFin d z)).svec

@[simp, grind =]
lemma polySymmFeatureMap_apply {k : ℕ} (d : ℕ) (z : Fin k → ℝ)
    (u : Matrix.UpperTriIdx (Fintype.card (MonomialIdx k d))) :
    polySymmFeatureMap d z u =
      if u.1.1 = u.1.2 then monomialVecFin d z u.1.1 * monomialVecFin d z u.1.2
      else √2 * (monomialVecFin d z u.1.1 * monomialVecFin d z u.1.2) := rfl

/-- Reduced `r = ρ(ρ+1)/2`-dimensional symmetric polynomial feature map
`φ(z) : Fin (Fintype.card (Matrix.UpperTriIdx (Fintype.card (MonomialIdx k d)))) → ℝ`
(Section IV.B, lines 304–308). -/
@[expose] noncomputable def polySymmFeatureMapFin {k : ℕ} (d : ℕ) (z : Fin k → ℝ) :
    Fin (Fintype.card (Matrix.UpperTriIdx (Fintype.card (MonomialIdx k d)))) → ℝ :=
  polySymmFeatureMap d z ∘
    (Fintype.equivFin (Matrix.UpperTriIdx (Fintype.card (MonomialIdx k d)))).symm

@[simp, grind =]
lemma polySymmFeatureMapFin_apply {k : ℕ} (d : ℕ) (z : Fin k → ℝ)
    (p : Fin (Fintype.card (Matrix.UpperTriIdx (Fintype.card (MonomialIdx k d))))) :
    polySymmFeatureMapFin d z p =
      polySymmFeatureMap d z
        ((Fintype.equivFin (Matrix.UpperTriIdx (Fintype.card (MonomialIdx k d)))).symm p) := rfl

/-- Dimension `r = ρ(ρ+1)/2` of `polySymmFeatureMapFin` with `ρ = Nat.choose (k + d) d`
(Section IV.B, line 308). -/
theorem card_polySymmFeatureMapFin (k d : ℕ) :
    Fintype.card (Matrix.UpperTriIdx (Fintype.card (MonomialIdx k d))) =
      Nat.choose (k + d) d * (Nat.choose (k + d) d + 1) / 2 := by
  rw [Matrix.card_upperTriIdx, card_monomialIdx]

end MonomialBasisAndVec

section Proposition1

variable {k N : ℕ}

/-- Explicit matrix formula `mat(Φ λ) = ∑_{i=1}^N λ_i (p(z_i) p(z_i)ᵀ - γ p(z_i^+) p(z_i^+)ᵀ)`
for the full `ρ^2` vectorization (Proposition 1, Eq. (9), line 318). -/
theorem unvecMat_polyDataMatrix_mulVec (d : ℕ) (γ : ℝ)
    (z zPlus : Fin N → (Fin k → ℝ)) (lam : Fin N → ℝ) :
    unvecMat
        ((dataMatrix (polyFeatureMapFin d) γ z zPlus *ᵥ lam) ∘
          Fintype.equivFin (MonomialIdx k d × MonomialIdx k d)) =
      ∑ i : Fin N, lam i •
        (Matrix.vecMulVec (monomialVec d (z i)) (monomialVec d (z i)) -
          γ • Matrix.vecMulVec (monomialVec d (zPlus i)) (monomialVec d (zPlus i))) := by
  ext a b
  simp only [unvecMat_apply, Function.comp_apply, Matrix.mulVec, dotProduct,
    dataMatrix_apply, polyFeatureMapFin_apply, Equiv.symm_apply_apply, polyFeatureMap_apply,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Explicit matrix formula `svecInv(Φ λ) = ∑_{i=1}^N λ_i (p(z_i) p(z_i)ᵀ - γ p(z_i^+) p(z_i^+)ᵀ)`
for the reduced `r = ρ(ρ+1)/2` symmetric parameterization (Proposition 1, Eq. (9),
lines 308–318). -/
theorem svecInv_polySymmDataMatrix_mulVec (d : ℕ) (γ : ℝ)
    (z zPlus : Fin N → (Fin k → ℝ)) (lam : Fin N → ℝ) :
    Matrix.svecInv
        ((dataMatrix (polySymmFeatureMapFin d) γ z zPlus *ᵥ lam) ∘
          Fintype.equivFin (Matrix.UpperTriIdx (Fintype.card (MonomialIdx k d)))) =
      ∑ i : Fin N, lam i •
        (Matrix.vecMulVec (monomialVecFin d (z i)) (monomialVecFin d (z i)) -
          γ • Matrix.vecMulVec (monomialVecFin d (zPlus i)) (monomialVecFin d (zPlus i))) := by
  have hvec :
      ((dataMatrix (polySymmFeatureMapFin d) γ z zPlus *ᵥ lam) ∘
          Fintype.equivFin (Matrix.UpperTriIdx (Fintype.card (MonomialIdx k d)))) =
        (∑ i : Fin N, lam i •
          (Matrix.vecMulVec (monomialVecFin d (z i)) (monomialVecFin d (z i)) -
            γ • Matrix.vecMulVec (monomialVecFin d (zPlus i))
              (monomialVecFin d (zPlus i)))).svec := by
    ext u
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, dataMatrix_apply,
      polySymmFeatureMapFin_apply, Equiv.symm_apply_apply, Matrix.svec_sum, Matrix.svec_smul,
      Matrix.svec_sub, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (polySymmFeatureMap d (z i) u - γ * polySymmFeatureMap d (zPlus i) u) * lam i =
      lam i * (polySymmFeatureMap d (z i) u - γ * polySymmFeatureMap d (zPlus i) u)
    ring
  rw [hvec, Matrix.svecInv_svec]
  ext a b
  simp only [Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Proposition 1 (reduced `r = ρ(ρ+1)/2` symmetric parameterization)** of Martinelli et al.
(`arXiv:2608.24709v1`, lines 308–320): for polynomial features
`φ(z) = svec(p(z) p(z)ᵀ) ∈ ℝ^r` (`r = ρ(ρ+1)/2`), the data-driven LP Eq. (6)
has a finite optimal value if and only if there exists `λ ∈ ℝ^N_+` such that
`∫ p(z) p(z)ᵀ c(dz) = mat(Φ λ)` (Eq. (9)). -/
theorem polySymmDataLP_bounded_iff_exists_nonneg_mat
    (c : Measure (Fin k → ℝ)) (d : ℕ) (γ : ℝ)
    (z zPlus : Fin N → (Fin k → ℝ)) (ℓVec : Fin N → ℝ) (hℓ : ∀ i : Fin N, 0 ≤ ℓVec i) :
    IsDataLPBounded (dataMatrix (polySymmFeatureMapFin d) γ z zPlus) ℓVec
        (featureMomentVec c (polySymmFeatureMapFin d)) ↔
      ∃ lam : Fin N → ℝ, (∀ i : Fin N, 0 ≤ lam i) ∧
        (Matrix.of fun a b : Fin (Fintype.card (MonomialIdx k d)) ↦
          ∫ w, monomialVecFin d w a * monomialVecFin d w b ∂c) =
          ∑ i : Fin N, lam i •
            (Matrix.vecMulVec (monomialVecFin d (z i)) (monomialVecFin d (z i)) -
              γ • Matrix.vecMulVec (monomialVecFin d (zPlus i)) (monomialVecFin d (zPlus i))) := by
  rw [dataLP_bounded_iff_exists_nonneg_mulVec hℓ]
  refine exists_congr fun lam ↦ and_congr_right fun _ ↦ ?_
  let e := Fintype.equivFin (Matrix.UpperTriIdx (Fintype.card (MonomialIdx k d)))
  let M : Matrix (Fin (Fintype.card (MonomialIdx k d)))
      (Fin (Fintype.card (MonomialIdx k d))) ℝ :=
    Matrix.of fun a b ↦ ∫ w, monomialVecFin d w a * monomialVecFin d w b ∂c
  let R : Matrix (Fin (Fintype.card (MonomialIdx k d)))
      (Fin (Fintype.card (MonomialIdx k d))) ℝ :=
    ∑ i : Fin N, lam i •
      (Matrix.vecMulVec (monomialVecFin d (z i)) (monomialVecFin d (z i)) -
        γ • Matrix.vecMulVec (monomialVecFin d (zPlus i)) (monomialVecFin d (zPlus i)))
  have hM_symm : M.IsSymm := by
    ext a b
    simp only [M, Matrix.transpose_apply, Matrix.of_apply]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ mul_comm _ _)
  have hR_symm : R.IsSymm := by
    ext a b
    simp only [R, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hM_svec : (featureMomentVec c (polySymmFeatureMapFin d)) ∘ e = M.svec := by
    ext u
    dsimp only [e, M]
    simp only [Function.comp_apply, featureMomentVec_def, polySymmFeatureMapFin_apply,
      Equiv.symm_apply_apply, polySymmFeatureMap_apply, Matrix.svec_apply, Matrix.of_apply]
    split_ifs with h
    · rfl
    · rw [integral_const_mul]
  have hR_svec :
      ((dataMatrix (polySymmFeatureMapFin d) γ z zPlus *ᵥ lam) ∘ e) = R.svec := by
    dsimp only [e, R]
    rw [← svecInv_polySymmDataMatrix_mulVec d γ z zPlus lam, Matrix.svec_svecInv]
  constructor
  · intro hmul
    apply Matrix.svec_injective_of_isSymm hM_symm hR_symm
    rw [← hM_svec, ← hR_svec, hmul]
  · intro hmat
    have hsvec : M.svec = R.svec := by
      dsimp only [M, R]
      rw [hmat]
    rw [← hM_svec, ← hR_svec] at hsvec
    ext j
    obtain ⟨u, rfl⟩ := e.surjective j
    exact congrFun hsvec.symm u

/-- **Proposition 1** of Martinelli et al. (`arXiv:2608.24709v1`, lines 312–320):
for polynomial features `φ(z) = vec(p(z) p(z)ᵀ)`, the data-driven LP Eq. (6) has
a finite optimal value if and only if there exists `λ ∈ ℝ^N_+` such that
`∫ p(z) p(z)ᵀ c(dz) = mat(Φ λ)` (Eq. (9)). -/
theorem polyDataLP_bounded_iff_exists_nonneg_mat
    (c : Measure (Fin k → ℝ)) (d : ℕ) (γ : ℝ)
    (z zPlus : Fin N → (Fin k → ℝ)) (ℓVec : Fin N → ℝ) (hℓ : ∀ i : Fin N, 0 ≤ ℓVec i) :
    IsDataLPBounded (dataMatrix (polyFeatureMapFin d) γ z zPlus) ℓVec
        (featureMomentVec c (polyFeatureMapFin d)) ↔
      ∃ lam : Fin N → ℝ, (∀ i : Fin N, 0 ≤ lam i) ∧
        (Matrix.of fun a b : MonomialIdx k d ↦
          ∫ w, monomialVec d w a * monomialVec d w b ∂c) =
          ∑ i : Fin N, lam i •
            (Matrix.vecMulVec (monomialVec d (z i)) (monomialVec d (z i)) -
              γ • Matrix.vecMulVec (monomialVec d (zPlus i)) (monomialVec d (zPlus i))) := by
  rw [dataLP_bounded_iff_exists_nonneg_mulVec hℓ]
  refine exists_congr fun lam ↦ and_congr_right fun _ ↦ ?_
  let e := Fintype.equivFin (MonomialIdx k d × MonomialIdx k d)
  rw [← unvecMat_polyDataMatrix_mulVec d γ z zPlus lam]
  constructor
  · intro hmul
    ext a b
    have hj := congrFun hmul (e (a, b))
    dsimp only [e] at hj
    simpa [featureMomentVec_def, polyFeatureMapFin_apply, Equiv.symm_apply_apply,
      polyFeatureMap_apply, matVec_apply, Matrix.vecMulVec_apply] using hj.symm
  · intro hmat
    ext j
    obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective j
    have hab := congrFun (congrFun hmat a) b
    dsimp only [e]
    simpa [featureMomentVec_def, polyFeatureMapFin_apply, Equiv.symm_apply_apply,
      polyFeatureMap_apply, matVec_apply, Matrix.vecMulVec_apply] using hab.symm

/-- Equivalence of LP boundedness between the reduced `r = ρ(ρ+1)/2` symmetric parameterization
(`polySymmFeatureMapFin`) and the full `ρ^2` vectorization (`polyFeatureMapFin`). -/
theorem polySymmDataLP_bounded_iff_polyDataLP_bounded
    (c : Measure (Fin k → ℝ)) (d : ℕ) (γ : ℝ)
    (z zPlus : Fin N → (Fin k → ℝ)) (ℓVec : Fin N → ℝ) (hℓ : ∀ i : Fin N, 0 ≤ ℓVec i) :
    IsDataLPBounded (dataMatrix (polySymmFeatureMapFin d) γ z zPlus) ℓVec
        (featureMomentVec c (polySymmFeatureMapFin d)) ↔
      IsDataLPBounded (dataMatrix (polyFeatureMapFin d) γ z zPlus) ℓVec
        (featureMomentVec c (polyFeatureMapFin d)) := by
  rw [polySymmDataLP_bounded_iff_exists_nonneg_mat c d γ z zPlus ℓVec hℓ,
    polyDataLP_bounded_iff_exists_nonneg_mat c d γ z zPlus ℓVec hℓ]
  refine exists_congr fun lam ↦ and_congr_right fun _ ↦ ?_
  let e := Fintype.equivFin (MonomialIdx k d)
  constructor
  · intro hmat
    ext a b
    have hab := congrFun (congrFun hmat (e a)) (e b)
    simpa [e, monomialVecFin_apply, Equiv.symm_apply_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.vecMulVec_apply, smul_eq_mul] using hab
  · intro hmat
    ext a b
    obtain ⟨sa, rfl⟩ := e.surjective a
    obtain ⟨sb, rfl⟩ := e.surjective b
    have hab := congrFun (congrFun hmat sa) sb
    simpa [e, monomialVecFin_apply, Equiv.symm_apply_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.vecMulVec_apply, smul_eq_mul] using hab

end Proposition1

end Papers.arxiv_2608_24709
