module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghislain Fourier, "Makhlin polytopes are
   Demazure string polytopes", arXiv:2608.23431v1 (2026-08-24), https://arxiv.org/abs/2608.23431v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePolytope.MakhlinLatticeSplitting
public import PaperLib.Combinatorics.LatticePolytope.Unimodular
public import PaperLib.RepresentationTheory.Crystal.SymplecticDemazureWord
public import PaperLib.RepresentationTheory.Crystal.SymplecticStringPolytope

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Definitions for "Makhlin polytopes are Demazure string polytopes"

Core definitions for Ghislain Fourier, *"Makhlin polytopes are Demazure string polytopes"*
(`arXiv:2608.23431v1`, Sections 1–5):

- Rank `m = 2n - 1` and ambient dimension `N = n^2` (`rankM`, `dimN`).
- Diagonal rescaling maps `D_n` and `(1/2) D_n` (`makhlinDiagEquiv`, `makhlinHalfDiagEquiv`) and
  the `B/C` similarity `Γ_n` in FFLV coordinates (`gammaFFLVEquiv`).
- Fundamental weight translation `λ ↦ μ` (`cWeightOfBWeight`, `cWeightOfBWeightR`), odd-indexed
  weight lift `λ ↦ \widetilde{λ}` (`bLiftWeight`), and orthonormal `ε`-coordinates
  (`epsCoordOfBWeight`, `epsCoordOfCWeight`).
- Explicit `Prop` hypothesis for the type-`C` FFLV–Demazure string polytope equivalence
  (`FflvDemazureStringEquivHypothesis`, Theorem 2.1).
- Composite integer matrix `U_n` (`compositeIntMatrix`, `compositeLinearGL`), translation vector
  `c_λ` (`compositeFundTranslation`, `compositeTranslation`), and affine maps `Φ_{n,λ}`
  (`phiFFLVEquiv`, `phiStringEquiv`).
- Homogeneous lattice-point sets and multigraded semigroups `Σ_Mak` and `Σ_Str`
  (`makhlinLatticePts`, `stringLatticePts`, `makhlinSemigroup`, `stringSemigroup`).
-/

public section

open scoped Matrix
open TauCeti TauCeti.DynkinType LatticePolytope DemazureString
open PaperLib.DemazureString PaperLib.LSPath

namespace Papers.arxiv_2608_23431

section Ranks

/-- Higher rank `m = 2 * n - 1` for the Demazure ambient Lie algebra `B_m` / `C_m`. -/
def rankM (n : ℕ) : ℕ := 2 * n - 1

/-- Definitional formula for `rankM`. -/
theorem rankM_def (n : ℕ) : rankM n = 2 * n - 1 := (rfl)

/-- Ambient dimension `N = n ^ 2` of the FFLV / Makhlin / Demazure string polytopes. -/
def dimN (n : ℕ) : ℕ := n ^ 2

/-- Definitional formula for `dimN`. -/
theorem dimN_def (n : ℕ) : dimN n = n ^ 2 := (rfl)

end Ranks

section DiagonalAndSimilarity

/-- Diagonal linear automorphism `D_n` on FFLV coordinates, multiplying short-diagonal coordinates
`c.isShortDiag` by `2` and keeping all other coordinates unchanged. -/
noncomputable def makhlinDiagEquiv (n : ℕ) : (FFLVIdx n → ℝ) ≃ₗ[ℝ] (FFLVIdx n → ℝ) where
  toFun x c := if c.isShortDiag then 2 * x c else x c
  map_add' x y := by
    ext c
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' r x := by
    ext c
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring
  invFun y c := if c.isShortDiag then y c / 2 else y c
  left_inv x := by
    ext c
    dsimp only
    split_ifs <;> ring
  right_inv y := by
    ext c
    dsimp only
    split_ifs <;> ring

/-- Coordinate evaluation of `makhlinDiagEquiv`. -/
@[simp, grind =] theorem makhlinDiagEquiv_apply (n : ℕ) (x : FFLVIdx n → ℝ) (c : FFLVIdx n) :
    makhlinDiagEquiv n x c = if c.isShortDiag then 2 * x c else x c := (rfl)

/-- Coordinate evaluation of `(makhlinDiagEquiv n).symm`. -/
@[simp, grind =] theorem makhlinDiagEquiv_symm_apply (n : ℕ) (y : FFLVIdx n → ℝ)
    (c : FFLVIdx n) :
    (makhlinDiagEquiv n).symm y c = if c.isShortDiag then y c / 2 else y c := (rfl)

/-- Rescaled diagonal linear automorphism `(1 / 2) D_n`, keeping short-diagonal coordinates
unchanged and halving all other coordinates; its inverse is `2 D_n⁻¹`. -/
noncomputable def makhlinHalfDiagEquiv (n : ℕ) :
    (FFLVIdx n → ℝ) ≃ₗ[ℝ] (FFLVIdx n → ℝ) where
  toFun x c := if c.isShortDiag then x c else x c / 2
  map_add' x y := by
    ext c
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' r x := by
    ext c
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring
  invFun y c := if c.isShortDiag then y c else 2 * y c
  left_inv x := by
    ext c
    dsimp only
    split_ifs <;> ring
  right_inv y := by
    ext c
    dsimp only
    split_ifs <;> ring

/-- Coordinate evaluation of `makhlinHalfDiagEquiv`. -/
@[simp, grind =] theorem makhlinHalfDiagEquiv_apply (n : ℕ) (x : FFLVIdx n → ℝ)
    (c : FFLVIdx n) :
    makhlinHalfDiagEquiv n x c = if c.isShortDiag then x c else x c / 2 := (rfl)

/-- Coordinate evaluation of `(makhlinHalfDiagEquiv n).symm` (`2 D_n⁻¹`). -/
@[simp, grind =] theorem makhlinHalfDiagEquiv_symm_apply (n : ℕ) (y : FFLVIdx n → ℝ)
    (c : FFLVIdx n) :
    (makhlinHalfDiagEquiv n).symm y c = if c.isShortDiag then y c else 2 * y c := (rfl)

/-- Relation `makhlinHalfDiagEquiv n x = (1 / 2) • makhlinDiagEquiv n x`. -/
theorem makhlinHalfDiagEquiv_eq_half_smul (n : ℕ) (x : FFLVIdx n → ℝ) :
    makhlinHalfDiagEquiv n x = (1 / 2 : ℝ) • makhlinDiagEquiv n x := by
  ext c
  simp only [makhlinHalfDiagEquiv_apply, Pi.smul_apply, smul_eq_mul, makhlinDiagEquiv_apply]
  split_ifs <;> ring

/-- The `B/C` string-cone similarity map `Γ_n` transported to FFLV coordinates `FFLVIdx n → ℝ`
via `DemazureString.cflWordSpaceEquiv n`. -/
noncomputable def gammaFFLVEquiv (n : ℕ) : (FFLVIdx n → ℝ) ≃ₗ[ℝ] (FFLVIdx n → ℝ) :=
  (cflWordSpaceEquiv n).trans
    ((bcSimilarityMap (2 * n - 1) (cflDemazureWord n)).trans (cflWordSpaceEquiv n).symm)

/-- Definitional formula for `gammaFFLVEquiv`. -/
theorem gammaFFLVEquiv_def (n : ℕ) :
    gammaFFLVEquiv n =
      (cflWordSpaceEquiv n).trans
        ((bcSimilarityMap (2 * n - 1) (cflDemazureWord n)).trans (cflWordSpaceEquiv n).symm) :=
  (rfl)

/-- Coordinate evaluation of `gammaFFLVEquiv`. -/
@[simp, grind =] theorem gammaFFLVEquiv_apply (n : ℕ) (x : FFLVIdx n → ℝ) (c : FFLVIdx n) :
    gammaFFLVEquiv n x c =
      (bcSimilarityFactor (2 * n - 1)
        ((cflDemazureWord n)[(cflWordIdxEquiv n c : ℕ)]'(cflWordIdxEquiv n c).2) : ℝ) * x c := by
  simp only [gammaFFLVEquiv, LinearEquiv.trans_apply, cflWordSpaceEquiv_symm_apply,
    bcSimilarityMap_apply, cflWordSpaceEquiv_apply, Equiv.symm_apply_apply]

/-- Coordinate evaluation of `(gammaFFLVEquiv n).symm`. -/
@[simp, grind =] theorem gammaFFLVEquiv_symm_apply (n : ℕ) (y : FFLVIdx n → ℝ) (c : FFLVIdx n) :
    (gammaFFLVEquiv n).symm y c =
      y c / (bcSimilarityFactor (2 * n - 1)
        ((cflDemazureWord n)[(cflWordIdxEquiv n c : ℕ)]'(cflWordIdxEquiv n c).2) : ℝ) := by
  simp only [gammaFFLVEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
    cflWordSpaceEquiv_symm_apply, bcSimilarityMap_symm_apply, cflWordSpaceEquiv_apply,
    Equiv.symm_apply_apply]

end DiagonalAndSimilarity

section Weights

/-- Type-`C_n` fundamental weight coordinates `μ = 2 ∑_{i<n} a_i ω_i + a_n ω_n` associated to
type-`B_n` fundamental weight coordinates `λ = ∑ a_i ω_i`. -/
def cWeightOfBWeight (n : ℕ) : (Fin n → ℤ) →+ (Fin n → ℤ) where
  toFun lam i := if i.1 + 1 < n then 2 * lam i else lam i
  map_zero' := by ext i; split_ifs <;> rfl
  map_add' lam₁ lam₂ := by
    ext i
    by_cases h : i.1 + 1 < n <;> simp [h, mul_add]

/-- Definitional formula for `cWeightOfBWeight`. -/
theorem cWeightOfBWeight_def (n : ℕ) (lam : Fin n → ℤ) :
    cWeightOfBWeight n lam = fun i ↦ if i.1 + 1 < n then 2 * lam i else lam i := (rfl)

/-- Coordinate evaluation of `cWeightOfBWeight`. -/
@[simp, grind =] theorem cWeightOfBWeight_apply (n : ℕ) (lam : Fin n → ℤ) (i : Fin n) :
    cWeightOfBWeight n lam i = if i.1 + 1 < n then 2 * lam i else lam i := (rfl)

/-- Real-valued version of `λ ↦ μ` as a linear map `(Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)`. -/
noncomputable def cWeightOfBWeightR (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun lam i := if i.1 + 1 < n then 2 * lam i else lam i
  map_add' lam₁ lam₂ := by
    ext i
    by_cases h : i.1 + 1 < n <;> simp [h, mul_add]
  map_smul' r lam := by
    ext i
    by_cases h : i.1 + 1 < n <;> simp [h]; ring

/-- Coordinate evaluation of `cWeightOfBWeightR`. -/
@[simp, grind =] theorem cWeightOfBWeightR_apply (n : ℕ) (lam : Fin n → ℝ) (i : Fin n) :
    cWeightOfBWeightR n lam i = if i.1 + 1 < n then 2 * lam i else lam i := (rfl)

/-- Compatibility between `cWeightOfBWeight` and `cWeightOfBWeightR` under `Int.cast`. -/
theorem cWeightOfBWeightR_intCast (n : ℕ) (lam : Fin n → ℤ) (i : Fin n) :
    cWeightOfBWeightR n (fun j ↦ (lam j : ℝ)) i = (cWeightOfBWeight n lam i : ℝ) := by
  by_cases h : i.1 + 1 < n <;> simp [h]

/-- Odd-indexed weight lift `λ ↦ \widetilde{λ}` into rank `2 * n - 1` (`ω_i ↦ ω_{2i}`). -/
def bLiftWeight (n : ℕ) : (Fin n → ℤ) →+ (Fin (2 * n - 1) → ℤ) :=
  cflLiftWeight n

/-- Definitional formula for `bLiftWeight`. -/
theorem bLiftWeight_def (n : ℕ) : bLiftWeight n = cflLiftWeight n := (rfl)

/-- Evaluation of `bLiftWeight`. -/
@[simp, grind =] theorem bLiftWeight_apply (n : ℕ) (lam : Fin n → ℤ) :
    bLiftWeight n lam = cflLiftWeight n lam := (rfl)

/-- Orthonormal `ε`-coordinates of a type-`B_n` weight `λ = ∑_{j=1}^n a_j ω_j^{B_n}`:
`λ_i = ∑_{j=i}^{n-1} a_j + a_n / 2`. -/
noncomputable def epsCoordOfBWeight (n : ℕ) (lam : Fin n → ℝ) (i : Fin n) : ℝ :=
  (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 ≤ j.1 ∧ j.1 + 1 < n), lam j) +
    if h : 0 < n then lam ⟨n - 1, Nat.sub_lt h one_pos⟩ / 2 else 0

/-- Definitional formula for `epsCoordOfBWeight`. -/
theorem epsCoordOfBWeight_def (n : ℕ) (lam : Fin n → ℝ) (i : Fin n) :
    epsCoordOfBWeight n lam i =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 ≤ j.1 ∧ j.1 + 1 < n), lam j) +
        if h : 0 < n then lam ⟨n - 1, Nat.sub_lt h one_pos⟩ / 2 else 0 := (rfl)

/-- Orthonormal `ε`-coordinates of a type-`C_n` weight `μ = ∑_{j=1}^n b_j ω_j^{C_n}`:
`μ_i = ∑_{j=i}^n b_j`. -/
def epsCoordOfCWeight (n : ℕ) (μ : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 ≤ j.1), μ j

/-- Definitional formula for `epsCoordOfCWeight`. -/
theorem epsCoordOfCWeight_def (n : ℕ) (μ : Fin n → ℝ) (i : Fin n) :
    epsCoordOfCWeight n μ i =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 ≤ j.1), μ j := (rfl)

end Weights

section CflHypothesis

/-- Explicit `Prop` hypothesis for Theorem 2.1 (recalling Cleusters--Fourier--Lerner,
`arXiv:2402.01492`, Theorem 3.1): for every `n ≥ 2`, every dominant integral weight `μ` of type
`C_n`, and every reduced longest-element extension `w_n ++ tail` in type `C_{2n-1}`, the unimodular
affine map `T_{n, μ}` (`cflAffineEquiv n μ`) maps the symplectic FFLV polytope
`P_{\mathrm{FFLV}}^{C_n}(\mu)` onto the Demazure string polytope
`Q_{\mathbf{w}_n}^{C_{2n-1}}(\widetilde{\mu})` transported to FFLV coordinates. -/
def FflvDemazureStringEquivHypothesis : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (μ : Fin n → ℤ), (∀ i, 0 ≤ μ i) →
    ∀ (tail : List (Fin (2 * n - 1))),
      (weylCoxeterSystem (typeCSimplyConnectedRootDatum (2 * n - 1))
        (typeCSimplyConnectedBase (2 * n - 1))).IsReduced
          (typeCWord (2 * n - 1) (cflDemazureWord n ++ tail)) →
      (weylCoxeterSystem (typeCSimplyConnectedRootDatum (2 * n - 1))
        (typeCSimplyConnectedBase (2 * n - 1))).wordProd
          (typeCWord (2 * n - 1) (cflDemazureWord n ++ tail)) =
            longestWeyl (typeCSimplyConnectedRootDatum (2 * n - 1))
              (typeCSimplyConnectedBase (2 * n - 1)) →
      cflAffineEquiv n μ '' fflvPolytope n (fun i ↦ (μ i : ℝ)) =
        (cflWordSpaceEquiv n).symm ''
          ((typeCWordCast (2 * n - 1) (cflDemazureWord n)).symm ''
            demazureStringPolytope (typeCSimplyConnectedRootDatum (2 * n - 1))
              (typeCSimplyConnectedBase (2 * n - 1))
              (typeCWord (2 * n - 1) (cflDemazureWord n))
              (typeCWord (2 * n - 1) tail) (cflLiftWeight n μ))

/-- Definitional unfolding of `FflvDemazureStringEquivHypothesis` (Theorem 2.1). -/
theorem fflvDemazureStringEquivHypothesis_iff :
    FflvDemazureStringEquivHypothesis ↔
      ∀ (n : ℕ), 2 ≤ n → ∀ (μ : Fin n → ℤ), (∀ i, 0 ≤ μ i) →
        ∀ (tail : List (Fin (2 * n - 1))),
          (weylCoxeterSystem (typeCSimplyConnectedRootDatum (2 * n - 1))
            (typeCSimplyConnectedBase (2 * n - 1))).IsReduced
              (typeCWord (2 * n - 1) (cflDemazureWord n ++ tail)) →
          (weylCoxeterSystem (typeCSimplyConnectedRootDatum (2 * n - 1))
            (typeCSimplyConnectedBase (2 * n - 1))).wordProd
              (typeCWord (2 * n - 1) (cflDemazureWord n ++ tail)) =
                longestWeyl (typeCSimplyConnectedRootDatum (2 * n - 1))
                  (typeCSimplyConnectedBase (2 * n - 1)) →
          cflAffineEquiv n μ '' fflvPolytope n (fun i ↦ (μ i : ℝ)) =
            (cflWordSpaceEquiv n).symm ''
              ((typeCWordCast (2 * n - 1) (cflDemazureWord n)).symm ''
                demazureStringPolytope (typeCSimplyConnectedRootDatum (2 * n - 1))
                  (typeCSimplyConnectedBase (2 * n - 1))
                  (typeCWord (2 * n - 1) (cflDemazureWord n))
                  (typeCWord (2 * n - 1) tail) (cflLiftWeight n μ)) :=
  Iff.rfl

end CflHypothesis

section CompositeAffineMap

/-- Composite integer matrix `U_n = D_n X_n D_n⁻¹ : Matrix (FFLVIdx n) (FFLVIdx n) ℤ`. -/
def compositeIntMatrix (n : ℕ) : Matrix (FFLVIdx n) (FFLVIdx n) ℤ :=
  Matrix.of fun c₁ c₂ ↦
    if c₂.isShortDiag then
      if c₁.col = c₂.col ∧ c₁.row.1 ≤ c₂.row.1 then -1 else 0
    else
      (if c₁.isShortDiag then 2 else 1) * cflLinearMatrix n c₁ c₂

/-- Coordinate entry formula for `compositeIntMatrix`. -/
theorem compositeIntMatrix_apply (n : ℕ) (c₁ c₂ : FFLVIdx n) :
    compositeIntMatrix n c₁ c₂ =
      if c₂.isShortDiag then
        if c₁.col = c₂.col ∧ c₁.row.1 ≤ c₂.row.1 then -1 else 0
      else
        (if c₁.isShortDiag then 2 else 1) * cflLinearMatrix n c₁ c₂ := (rfl)

/-- Every diagonal entry of `compositeIntMatrix n` equals `-1`. -/
theorem compositeIntMatrix_diag (n : ℕ) (c : FFLVIdx n) :
    compositeIntMatrix n c c = -1 := by
  dsimp only [compositeIntMatrix, Matrix.of_apply]
  by_cases hs : c.isShortDiag
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h),
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, le_rfl⟩ h)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hs), cflLinearMatrix_diag, one_mul]

/-- `compositeIntMatrix n` is upper triangular in the linear order on `FFLVIdx n`. -/
theorem isUpperTriangular_compositeIntMatrix (n : ℕ) :
    (compositeIntMatrix n).IsUpperTriangular := by
  intro c₁ c₂ hlt
  have hlt' : c₂ < c₁ := hlt
  dsimp only [compositeIntMatrix, Matrix.of_apply]
  by_cases hs : c₂.isShortDiag
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h)]
    rw [fflvIdx_lt_iff] at hlt'
    have hnot : ¬ (c₁.col = c₂.col ∧ c₁.row.1 ≤ c₂.row.1) := by
      rcases hlt' with hcol | ⟨hcol, hrow⟩
      · intro ⟨heq, _⟩
        exact absurd (congrArg Fin.val heq) (Fin.lt_def.mp hcol).ne
      · intro ⟨_, hle⟩
        exact absurd (Fin.lt_def.mp hrow) (not_lt.mpr hle)
    exact ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs),
      isUpperTriangular_cflLinearMatrix n hlt, mul_zero]

/-- Determinant of `compositeIntMatrix n` equals `(-1) ^ (n ^ 2)`. -/
theorem det_compositeIntMatrix (n : ℕ) :
    (compositeIntMatrix n).det = (-1 : ℤ) ^ (n ^ 2) := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_compositeIntMatrix n)]
  simp_rw [compositeIntMatrix_diag]
  rw [Finset.prod_const, Finset.card_univ, card_fflvIdx]

/-- Determinant of `compositeIntMatrix n` is `1` or `-1`. -/
theorem det_compositeIntMatrix_abs_one (n : ℕ) :
    (compositeIntMatrix n).det = 1 ∨ (compositeIntMatrix n).det = -1 := by
  rw [det_compositeIntMatrix]
  exact neg_one_pow_eq_or ℤ (n ^ 2)

/-- Composite integer matrix `U_n` packaged as an element of `GL(FFLVIdx n, ℤ)`. -/
noncomputable def compositeLinearGL (n : ℕ) : Matrix.GeneralLinearGroup (FFLVIdx n) ℤ :=
  Matrix.GeneralLinearGroup.mk'' (compositeIntMatrix n)
    (Int.isUnit_iff.mpr (det_compositeIntMatrix_abs_one n))

/-- Matrix coercion of `compositeLinearGL`. -/
@[simp, grind =] theorem coe_compositeLinearGL (n : ℕ) :
    (compositeLinearGL n : Matrix (FFLVIdx n) (FFLVIdx n) ℤ) = compositeIntMatrix n := by
  simp [compositeLinearGL]

/-- Fundamental translation vector `c_{ω_i} : FFLVIdx n → ℤ`:
`D_n t_{n, ω_i}` for `i + 1 < n`, and `(1/2) D_n t_{n, ω_n}` for `i + 1 = n`. -/
def compositeFundTranslation (n : ℕ) (i : Fin n) (c : FFLVIdx n) : ℤ :=
  if i.1 + 1 < n then
    (if c.isShortDiag then 2 else 1) * cflFundamentalTranslation n i c
  else if c.isShortDiag then
    cflFundamentalTranslation n i c
  else
    cflFundamentalTranslation n i c / 2

/-- Definitional formula for `compositeFundTranslation`. -/
theorem compositeFundTranslation_def (n : ℕ) (i : Fin n) (c : FFLVIdx n) :
    compositeFundTranslation n i c =
      if i.1 + 1 < n then
        (if c.isShortDiag then 2 else 1) * cflFundamentalTranslation n i c
      else if c.isShortDiag then
        cflFundamentalTranslation n i c
      else
        cflFundamentalTranslation n i c / 2 := (rfl)

/-- Additive composite translation vector `λ ↦ c_λ` as `(Fin n → ℤ) →+ (FFLVIdx n → ℤ)`. -/
def compositeTranslation (n : ℕ) : (Fin n → ℤ) →+ (FFLVIdx n → ℤ) where
  toFun lam c := ∑ i : Fin n, lam i * compositeFundTranslation n i c
  map_zero' := by ext c; simp
  map_add' lam₁ lam₂ := by
    ext c
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Coordinate evaluation of `compositeTranslation`. -/
theorem compositeTranslation_apply (n : ℕ) (lam : Fin n → ℤ) (c : FFLVIdx n) :
    compositeTranslation n lam c = ∑ i : Fin n, lam i * compositeFundTranslation n i c := (rfl)

/-- Composite unimodular affine equivalence `Φ_{n,λ}(q) = U_n q + c_λ` on FFLV coordinates. -/
noncomputable def phiFFLVEquiv (n : ℕ) (lam : Fin n → ℤ) :
    (FFLVIdx n → ℝ) ≃ᵃ[ℝ] (FFLVIdx n → ℝ) :=
  matrixAffineEquiv (compositeLinearGL n) (compositeTranslation n lam)

/-- Definitional formula for `phiFFLVEquiv`. -/
theorem phiFFLVEquiv_def (n : ℕ) (lam : Fin n → ℤ) :
    phiFFLVEquiv n lam = matrixAffineEquiv (compositeLinearGL n) (compositeTranslation n lam) :=
  (rfl)

/-- Evaluation of `phiFFLVEquiv`. -/
@[simp, grind =] theorem phiFFLVEquiv_apply (n : ℕ) (lam : Fin n → ℤ) (x : FFLVIdx n → ℝ) :
    phiFFLVEquiv n lam x =
      ((compositeIntMatrix n).map (Int.cast : ℤ → ℝ)) *ᵥ x +
        intCast (compositeTranslation n lam) := by
  rw [phiFFLVEquiv_def, matrixAffineEquiv_apply, coe_compositeLinearGL]

/-- Inverse evaluation of `phiFFLVEquiv`. -/
theorem phiFFLVEquiv_symm_apply (n : ℕ) (lam : Fin n → ℤ) (y : FFLVIdx n → ℝ) :
    (phiFFLVEquiv n lam).symm y =
      ((((compositeLinearGL n)⁻¹ : Matrix.GeneralLinearGroup (FFLVIdx n) ℤ) :
          Matrix (FFLVIdx n) (FFLVIdx n) ℤ).map (Int.cast : ℤ → ℝ)) *ᵥ
        (y - intCast (compositeTranslation n lam)) := by
  rw [phiFFLVEquiv_def, matrixAffineEquiv_symm_apply]

/-- Integer-vector evaluation of `phiFFLVEquiv`. -/
@[grind =] theorem phiFFLVEquiv_intCast (n : ℕ) (lam : Fin n → ℤ) (z : FFLVIdx n → ℤ) :
    phiFFLVEquiv n lam (intCast z) =
      intCast ((compositeIntMatrix n) *ᵥ z + compositeTranslation n lam) := by
  rw [phiFFLVEquiv_def, matrixAffineEquiv_intCast, coe_compositeLinearGL]

/-- Composite unimodular affine equivalence from Makhlin coordinates `FFLVIdx n → ℝ` onto type
`B_{2n-1}` string coordinates `Fin (typeBWord (2 * n - 1) (cflDemazureWord n)).length → ℝ`. -/
noncomputable def phiStringEquiv (n : ℕ) (lam : Fin n → ℤ) :
    (FFLVIdx n → ℝ) ≃ᵃ[ℝ]
      (Fin (typeBWord (2 * n - 1) (cflDemazureWord n)).length → ℝ) :=
  (phiFFLVEquiv n lam).trans
    ((cflWordSpaceEquiv n).trans (typeBWordCast (2 * n - 1) (cflDemazureWord n))).toAffineEquiv

/-- Definitional formula for `phiStringEquiv`. -/
theorem phiStringEquiv_def (n : ℕ) (lam : Fin n → ℤ) :
    phiStringEquiv n lam =
      (phiFFLVEquiv n lam).trans
        ((cflWordSpaceEquiv n).trans
          (typeBWordCast (2 * n - 1) (cflDemazureWord n))).toAffineEquiv := (rfl)

/-- Evaluation of `phiStringEquiv`. -/
@[simp, grind =] theorem phiStringEquiv_apply (n : ℕ) (lam : Fin n → ℤ) (x : FFLVIdx n → ℝ) :
    phiStringEquiv n lam x =
      typeBWordCast (2 * n - 1) (cflDemazureWord n)
        (cflWordSpaceEquiv n (phiFFLVEquiv n lam x)) := (rfl)

/-- Inverse evaluation of `phiStringEquiv`. -/
@[simp, grind =] theorem phiStringEquiv_symm_apply (n : ℕ) (lam : Fin n → ℤ)
    (y : Fin (typeBWord (2 * n - 1) (cflDemazureWord n)).length → ℝ) :
    (phiStringEquiv n lam).symm y =
      (phiFFLVEquiv n lam).symm
        ((cflWordSpaceEquiv n).symm
          ((typeBWordCast (2 * n - 1) (cflDemazureWord n)).symm y)) := (rfl)

end CompositeAffineMap

section Semigroups

/-- Lattice points `S_Mak(λ) = P_Mak^{B_n}(λ) ∩ ℤ^N`. -/
def makhlinLatticePts (n : ℕ) (lam : Fin n → ℤ) : Set (FFLVIdx n → ℤ) :=
  latticeSet (makhlinPolytope n (fun i ↦ (lam i : ℝ))) 1

/-- Membership characterization for `makhlinLatticePts`. -/
@[simp, grind =] theorem mem_makhlinLatticePts_iff {n : ℕ} {lam : Fin n → ℤ}
    {z : FFLVIdx n → ℤ} :
    z ∈ makhlinLatticePts n lam ↔ intCast z ∈ makhlinPolytope n (fun i ↦ (lam i : ℝ)) := by
  simp only [makhlinLatticePts, mem_latticeSet, Nat.cast_one, Set.mem_smul_set, one_smul,
    exists_eq_right, intCast_def]

/-- Lattice points `S_Str(\widetilde{λ}) = Q_{w_n}^{B_{2n-1}}(\widetilde{λ}) ∩ ℤ^N`. -/
def stringLatticePts (n : ℕ)
    (tail : List (typeBSimplyConnectedBase (2 * n - 1)).support) (lam : Fin n → ℤ) :
    Set (Fin (typeBWord (2 * n - 1) (cflDemazureWord n)).length → ℤ) :=
  latticeSet
    (demazureStringPolytope (typeBSimplyConnectedRootDatum (2 * n - 1))
      (typeBSimplyConnectedBase (2 * n - 1))
      (typeBWord (2 * n - 1) (cflDemazureWord n)) tail (bLiftWeight n lam)) 1

/-- Membership characterization for `stringLatticePts`. -/
@[simp, grind =] theorem mem_stringLatticePts_iff {n : ℕ}
    {tail : List (typeBSimplyConnectedBase (2 * n - 1)).support} {lam : Fin n → ℤ}
    {w : Fin (typeBWord (2 * n - 1) (cflDemazureWord n)).length → ℤ} :
    w ∈ stringLatticePts n tail lam ↔
      intCast w ∈
        demazureStringPolytope (typeBSimplyConnectedRootDatum (2 * n - 1))
          (typeBSimplyConnectedBase (2 * n - 1))
          (typeBWord (2 * n - 1) (cflDemazureWord n)) tail (bLiftWeight n lam) := by
  simp only [stringLatticePts, mem_latticeSet, Nat.cast_one, Set.mem_smul_set, one_smul,
    exists_eq_right, intCast_def]

/-- Multigraded Makhlin lattice-point semigroup `Σ_Mak`. -/
def makhlinSemigroup (n : ℕ) : AddSubmonoid ((Fin n → ℤ) × (FFLVIdx n → ℤ)) where
  carrier := {p | (∀ i, 0 ≤ p.1 i) ∧ p.2 ∈ makhlinLatticePts n p.1}
  zero_mem' := by
    refine ⟨fun _ ↦ le_rfl, ?_⟩
    rw [mem_makhlinLatticePts_iff]
    dsimp only [Prod.fst_zero, Prod.snd_zero]
    rw [intCast_zero]
    exact zero_mem_makhlinPolytope (fun _ ↦ by simp)
  add_mem' := by
    rintro ⟨lam₁, z₁⟩ ⟨lam₂, z₂⟩ ⟨hlam₁, hz₁⟩ ⟨hlam₂, hz₂⟩
    refine ⟨fun i ↦ add_nonneg (hlam₁ i) (hlam₂ i), ?_⟩
    rw [mem_makhlinLatticePts_iff] at hz₁ hz₂ ⊢
    dsimp only [Prod.fst_add, Prod.snd_add]
    rw [intCast_add]
    have hfun : (fun i : Fin n ↦ ((lam₁ + lam₂) i : ℝ)) =
        (fun i ↦ (lam₁ i : ℝ)) + (fun i ↦ (lam₂ i : ℝ)) := by
      ext i; simp
    rw [hfun]
    exact makhlinPolytope_add_mem hz₁ hz₂

/-- Membership characterization for `makhlinSemigroup`. -/
@[simp, grind =] theorem mem_makhlinSemigroup_iff {n : ℕ}
    {p : (Fin n → ℤ) × (FFLVIdx n → ℤ)} :
    p ∈ makhlinSemigroup n ↔ (∀ i, 0 ≤ p.1 i) ∧ p.2 ∈ makhlinLatticePts n p.1 := Iff.rfl

/-- Multigraded Demazure string lattice-point semigroup `Σ_Str`. -/
def stringSemigroup (n : ℕ)
    (tail : List (typeBSimplyConnectedBase (2 * n - 1)).support) :
    AddSubmonoid
      ((Fin n → ℤ) × (Fin (typeBWord (2 * n - 1) (cflDemazureWord n)).length → ℤ)) where
  carrier := {p | (∀ i, 0 ≤ p.1 i) ∧ p.2 ∈ stringLatticePts n tail p.1}
  zero_mem' := by
    refine ⟨fun _ ↦ le_rfl, ?_⟩
    rw [mem_stringLatticePts_iff]
    dsimp only [Prod.fst_zero, Prod.snd_zero]
    rw [intCast_zero, bLiftWeight_def, map_zero]
    have h0 := cflLiftWeight_mem_typeBDominantChamber (n := n) (fun _ ↦ le_rfl)
    rw [show (fun _ : Fin n ↦ (0 : ℤ)) = 0 from rfl, map_zero] at h0
    exact zero_mem_demazureStringPolytope _ _ h0
  add_mem' := by
    rintro ⟨lam₁, w₁⟩ ⟨lam₂, w₂⟩ ⟨hlam₁, hw₁⟩ ⟨hlam₂, hw₂⟩
    refine ⟨fun i ↦ add_nonneg (hlam₁ i) (hlam₂ i), ?_⟩
    rw [mem_stringLatticePts_iff] at hw₁ hw₂ ⊢
    dsimp only [Prod.fst_add, Prod.snd_add]
    rw [intCast_add, map_add]
    exact add_mem_demazureStringPolytope _ _ hw₁ hw₂

/-- Membership characterization for `stringSemigroup`. -/
@[simp, grind =] theorem mem_stringSemigroup_iff {n : ℕ}
    {tail : List (typeBSimplyConnectedBase (2 * n - 1)).support}
    {p : (Fin n → ℤ) × (Fin (typeBWord (2 * n - 1) (cflDemazureWord n)).length → ℤ)} :
    p ∈ stringSemigroup n tail ↔ (∀ i, 0 ≤ p.1 i) ∧ p.2 ∈ stringLatticePts n tail p.1 :=
  Iff.rfl

end Semigroups

end Papers.arxiv_2608_23431
