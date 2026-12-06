module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aishwarya P. Das, Durgesh Kumar, "A Quantum
   Latin Square of Order Six with Cardinality 29", arXiv:2608.12607,
   https://arxiv.org/abs/2608.12607. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12607.SeedBases
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Orthogonal Completions, Compatibility Condition, and the Off-Diagonal Array

Explicit construction of all remaining vectors of the order-six off-diagonal array `V₂₉` in `ℝ⁵`
via sequential orthogonal rotations, 3-dimensional cross product, orthogonal completions, and the
compatibility identity `Δ = 0`.

## Main declarations

- `v12`, `v42`, `v15`, `v45`: first two orthogonal rotations in `span {W, e₄}` and `span {U, e₁}`,
  with explicit coordinate formulas, unit norms, and mutual orthogonalities.
- `r13`, `r43`, `v13`, `v10`, `v43`, `TVec`: second rotations, cancellation of `e₀`- and
  `e₂`-coordinates via `key_WU`, explicit `vec5` formulas, and orthonormality.
- `v53`: column-3 completion via `cross134 v13 v43` and `v13_v43_v53_orthonormal`.
- `qVal`, `sVal`, `pVal`, `rVal`, `rho20`, `rho30`, `v20`, `v21`, `v30`, `v31`: row-2 and row-3
  orthogonal completions via `completionPair`, exact formulas, and positivity of radii.
- `tauVal`, `r40`, `v40`, `v41`: row-4 completion in `span {Y, T}` with `⟨e₀, v₄₁⟩ = 0`.
- `a1`, `a2`, `b1`, `b2`, `DeltaConst`, `compatibility_factor_general`, `compatibility_factor`,
  `compatibility_eq_zero`, `r50`, `v50`, `v51`: projection coordinates onto
  `span {v₁₃, v₄₃}`, the symbolic compatibility factorization (Eq. (24)), its instantiation
  `a₁ b₂ - a₂ b₁ = 0` (`DeltaConst = 0`), and row-5 completion.
- `V29Entry`: the 30 off-diagonal entries of the order-six array `V₂₉`.

## Source correspondence

From `QLS6_cardinality_29.tex` (`arXiv:2608.12607`), Section 3:
- Eq. (1): `V29Entry`.
- Eqs. (10)–(11): `v12`, `v42`, `v15`, `v45`.
- Eqs. (12)–(16): `r13`, `r43`, `v13`, `v10`, `v43`, `TVec`.
- Eq. (17): `v53`.
- Eqs. (18)–(19): `v20`, `v21`, `v30`, `v31`, `rho20`, `rho30`.
- Eq. (20): `tauVal`, `r40`, `v40`, `v41`.
- Eqs. (21)–(25): `a1`, `a2`, `b1`, `b2`, `DeltaConst`, `compatibility_factor_general`,
  `compatibility_eq_zero`, `compatibility_factor`, `r50`, `v50`, `v51`.

## Formalization Notes

Eq. (24) (`QLS6_cardinality_29.tex:405-408`) is proved symbolically for arbitrary unit-circle
parameters with nonzero denominators (`compatibility_factor_general`) and instantiated at the
rational parameters of Eq. (2) (`compatibility_factor`).
-/

public section

namespace Papers.arxiv_2608_12607

/-! ### First two rotations -/

/-- First rotated vector `v₁₂ = μ W + ν e₄` in `span {W, e₄}`. -/
@[nolint defsWithUnderscore]
noncomputable def v12 : EuclideanSpace ℝ (Fin 5) := muParam • WVec + nuParam • stdBasis 4

/-- Second rotated vector `v₄₂ = ν W - μ e₄` in `span {W, e₄}`. -/
@[nolint defsWithUnderscore]
noncomputable def v42 : EuclideanSpace ℝ (Fin 5) := nuParam • WVec - muParam • stdBasis 4

/-- First rotated vector `v₁₅ = ξ U - η e₁` in `span {U, e₁}`. -/
@[nolint defsWithUnderscore]
noncomputable def v15 : EuclideanSpace ℝ (Fin 5) := xiParam • UVec - etaParam • stdBasis 1

/-- Second rotated vector `v₄₅ = η U + ξ e₁` in `span {U, e₁}`. -/
@[nolint defsWithUnderscore]
noncomputable def v45 : EuclideanSpace ℝ (Fin 5) := etaParam • UVec + xiParam • stdBasis 1

theorem v12_def : v12 = muParam • WVec + nuParam • stdBasis 4 := by rfl
theorem v42_def : v42 = nuParam • WVec - muParam • stdBasis 4 := by rfl
theorem v15_def : v15 = xiParam • UVec - etaParam • stdBasis 1 := by rfl
theorem v45_def : v45 = etaParam • UVec + xiParam • stdBasis 1 := by rfl

theorem v12_eq_vec5 :
    v12 = vec5
      (-(muParam * alphaParam * betaParam * epsParam) / NConst) 0
      (muParam * alphaParam ^ 2 * epsParam / NConst)
      (muParam * phiParam / NConst) nuParam := by
  rw [v12_def, WVec_eq_smul_vec5, stdBasis_four]
  simp only [vec5_smul, vec5_add]
  ext i; fin_cases i <;> simp <;> ring

theorem v42_eq_vec5 :
    v42 = vec5
      (-(nuParam * alphaParam * betaParam * epsParam) / NConst) 0
      (nuParam * alphaParam ^ 2 * epsParam / NConst)
      (nuParam * phiParam / NConst) (-muParam) := by
  rw [v42_def, WVec_eq_smul_vec5, stdBasis_four]
  simp only [vec5_smul, vec5_sub]
  ext i; fin_cases i <;> simp <;> ring

theorem v15_eq_vec5 :
    v15 = vec5
      (xiParam * betaParam * phiParam / NConst) (-etaParam)
      (-(xiParam * alphaParam * phiParam) / NConst)
      (xiParam * alphaParam * epsParam / NConst) 0 := by
  rw [v15_def, UVec_eq_smul_vec5, stdBasis_one]
  simp only [vec5_smul, vec5_sub]
  ext i; fin_cases i <;> simp <;> ring

theorem v45_eq_vec5 :
    v45 = vec5
      (etaParam * betaParam * phiParam / NConst) xiParam
      (-(etaParam * alphaParam * phiParam) / NConst)
      (etaParam * alphaParam * epsParam / NConst) 0 := by
  rw [v45_def, UVec_eq_smul_vec5, stdBasis_one]
  simp only [vec5_smul, vec5_add]
  ext i; fin_cases i <;> simp <;> ring

private theorem norm_sq_lincomb_orth {a b : ℝ} {x y : EuclideanSpace ℝ (Fin 5)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : inner ℝ x y = 0) :
    ‖a • x + b • y‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have hyx : inner ℝ y x = 0 := by rw [real_inner_comm]; exact hxy
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx, hy, hxy, hyx]
  ring

theorem norm_v12 : ‖v12‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, v12_def,
    norm_sq_lincomb_orth norm_WVec (norm_stdBasis 4) inner_WVec_stdBasis_four]
  exact mu_sq_add_nu_sq

theorem norm_v42 : ‖v42‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, v42_def, sub_eq_add_neg, ← neg_smul,
    norm_sq_lincomb_orth norm_WVec (norm_stdBasis 4) inner_WVec_stdBasis_four]
  nlinarith [mu_sq_add_nu_sq]

theorem norm_v15 : ‖v15‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, v15_def, sub_eq_add_neg, ← neg_smul,
    norm_sq_lincomb_orth norm_UVec (norm_stdBasis 1) inner_UVec_stdBasis_one]
  nlinarith [xi_sq_add_eta_sq]

theorem norm_v45 : ‖v45‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, v45_def,
    norm_sq_lincomb_orth norm_UVec (norm_stdBasis 1) inner_UVec_stdBasis_one]
  nlinarith [xi_sq_add_eta_sq]

theorem inner_v12_v42 : inner ℝ v12 v42 = 0 := by
  have h4W : inner ℝ (stdBasis 4) WVec = 0 := by
    rw [real_inner_comm]; exact inner_WVec_stdBasis_four
  rw [v12_def, v42_def, inner_add_left, inner_sub_right, inner_sub_right]
  simp only [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_WVec, norm_stdBasis, inner_WVec_stdBasis_four, h4W]
  ring

theorem inner_v15_v45 : inner ℝ v15 v45 = 0 := by
  have h1U : inner ℝ (stdBasis 1) UVec = 0 := by
    rw [real_inner_comm]; exact inner_UVec_stdBasis_one
  rw [v15_def, v45_def, inner_sub_left, inner_add_right, inner_add_right]
  simp only [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_UVec, norm_stdBasis, inner_UVec_stdBasis_one, h1U]
  ring

private theorem inner_lincomb_W4_U1 (a b c d : ℝ) :
    inner ℝ (a • WVec + b • stdBasis 4) (c • UVec + d • stdBasis 1) = 0 := by
  have hWU : inner ℝ WVec UVec = 0 := by rw [real_inner_comm]; exact inner_UVec_WVec
  have h4U : inner ℝ (stdBasis 4) UVec = 0 := by
    rw [real_inner_comm]; exact inner_UVec_stdBasis_four
  have h41 : inner ℝ (stdBasis 4) (stdBasis 1) = 0 :=
    stdBasis_orthonormal.inner_eq_zero (by decide)
  rw [inner_add_left, inner_add_right, inner_add_right]
  simp only [real_inner_smul_left, real_inner_smul_right, hWU, inner_WVec_stdBasis_one, h4U, h41]
  ring

theorem inner_v12_v15 : inner ℝ v12 v15 = 0 := by
  rw [v12_def, v15_def, sub_eq_add_neg, ← neg_smul]
  exact inner_lincomb_W4_U1 _ _ _ _

theorem inner_v12_v45 : inner ℝ v12 v45 = 0 := by
  rw [v12_def, v45_def]
  exact inner_lincomb_W4_U1 _ _ _ _

theorem inner_v42_v15 : inner ℝ v42 v15 = 0 := by
  rw [v42_def, v15_def, sub_eq_add_neg, ← neg_smul, sub_eq_add_neg, ← neg_smul]
  exact inner_lincomb_W4_U1 _ _ _ _

theorem inner_v42_v45 : inner ℝ v42 v45 = 0 := by
  rw [v42_def, v45_def, sub_eq_add_neg, ← neg_smul]
  exact inner_lincomb_W4_U1 _ _ _ _

theorem inner_YVec_v12 : inner ℝ YVec v12 = 0 := by
  rw [v12_def, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_YVec_WVec, inner_YVec_stdBasis_four]; ring

theorem inner_YVec_v42 : inner ℝ YVec v42 = 0 := by
  rw [v42_def, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    inner_YVec_WVec, inner_YVec_stdBasis_four]; ring

theorem inner_YVec_v15 : inner ℝ YVec v15 = 0 := by
  rw [v15_def, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    inner_YVec_UVec, inner_YVec_stdBasis_one]; ring

theorem inner_YVec_v45 : inner ℝ YVec v45 = 0 := by
  rw [v45_def, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_YVec_UVec, inner_YVec_stdBasis_one]; ring

theorem inner_stdBasis_one_v12 : inner ℝ (stdBasis 1) v12 = 0 := by
  rw [inner_stdBasis_left, v12_eq_vec5, vec5_one]

theorem inner_stdBasis_one_v42 : inner ℝ (stdBasis 1) v42 = 0 := by
  rw [inner_stdBasis_left, v42_eq_vec5, vec5_one]

theorem inner_UVec_v12 : inner ℝ UVec v12 = 0 := by
  rw [v12_def, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_UVec_WVec, inner_UVec_stdBasis_four]; ring

theorem inner_UVec_v42 : inner ℝ UVec v42 = 0 := by
  rw [v42_def, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    inner_UVec_WVec, inner_UVec_stdBasis_four]; ring

theorem inner_stdBasis_four_v15 : inner ℝ (stdBasis 4) v15 = 0 := by
  rw [inner_stdBasis_left, v15_eq_vec5, vec5_four]

theorem inner_stdBasis_four_v45 : inner ℝ (stdBasis 4) v45 = 0 := by
  rw [inner_stdBasis_left, v45_eq_vec5, vec5_four]

theorem inner_RVec_v15 : inner ℝ RVec v15 = 0 := by
  rw [v15_def, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    inner_RVec_UVec, inner_RVec_stdBasis_one]; ring

theorem inner_RVec_v45 : inner ℝ RVec v45 = 0 := by
  rw [v45_def, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_RVec_UVec, inner_RVec_stdBasis_one]; ring

theorem inner_HVec_v15 : inner ℝ HVec v15 = 0 := by
  have hHU : inner ℝ HVec UVec = 0 := by rw [real_inner_comm]; exact inner_UVec_HVec
  rw [v15_def, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    hHU, inner_HVec_stdBasis_one]; ring

theorem inner_HVec_v45 : inner ℝ HVec v45 = 0 := by
  have hHU : inner ℝ HVec UVec = 0 := by rw [real_inner_comm]; exact inner_UVec_HVec
  rw [v45_def, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    hHU, inner_HVec_stdBasis_one]; ring

theorem v12_v42_orthonormal : Orthonormal ℝ (pairVec v12 v42) :=
  orthonormal_pair_iff.mpr ⟨norm_v12, norm_v42, inner_v12_v42⟩

theorem v15_v45_orthonormal : Orthonormal ℝ (pairVec v15 v45) :=
  orthonormal_pair_iff.mpr ⟨norm_v15, norm_v45, inner_v15_v45⟩

/-! ### Second rotations -/

/-- Normalizing radius `r₁₃ = √(η² + (κ ν)²)`. -/
@[nolint defsWithUnderscore]
noncomputable def r13 : ℝ := Real.sqrt (etaParam ^ 2 + (kappaParam * nuParam) ^ 2)

/-- Normalizing radius `r₄₃ = √(ξ² + (κ μ)²)`. -/
@[nolint defsWithUnderscore]
noncomputable def r43 : ℝ := Real.sqrt (xiParam ^ 2 + (kappaParam * muParam) ^ 2)

theorem r13_def : r13 = Real.sqrt (etaParam ^ 2 + (kappaParam * nuParam) ^ 2) := by rfl
theorem r43_def : r43 = Real.sqrt (xiParam ^ 2 + (kappaParam * muParam) ^ 2) := by rfl

theorem r13_sq : r13 ^ 2 = 71337841 / 515063025 := by
  rw [r13_def, etaParam_eq, kappaParam_eq, nuParam_eq, Real.sq_sqrt (by norm_num)]; norm_num

theorem r43_sq : r43 ^ 2 = 57330576 / 57229225 := by
  rw [r43_def, xiParam_eq, kappaParam_eq, muParam_eq, Real.sq_sqrt (by norm_num)]; norm_num

theorem r13_pos : 0 < r13 := by
  rw [r13_def, etaParam_eq, kappaParam_eq, nuParam_eq]; positivity

theorem r43_pos : 0 < r43 := by
  rw [r43_def, xiParam_eq, kappaParam_eq, muParam_eq]; positivity

theorem r13_ne_zero : r13 ≠ 0 := r13_pos.ne'
theorem r43_ne_zero : r43 ≠ 0 := r43_pos.ne'

theorem r13_sq_eq : r13 ^ 2 = etaParam ^ 2 + kappaParam ^ 2 * nuParam ^ 2 := by
  rw [r13_sq, etaParam_eq, kappaParam_eq, nuParam_eq]; norm_num

theorem r43_sq_eq : r43 ^ 2 = xiParam ^ 2 + kappaParam ^ 2 * muParam ^ 2 := by
  rw [r43_sq, xiParam_eq, kappaParam_eq, muParam_eq]; norm_num

/-- Rotated vector `v₁₃ = (η v₄₂ + κ ν v₄₅) / r₁₃`. -/
@[nolint defsWithUnderscore]
noncomputable def v13 : EuclideanSpace ℝ (Fin 5) :=
  rotNormVec1 etaParam (kappaParam * nuParam) v42 v45

/-- Rotated vector `v₁₀ = (κ ν v₄₂ - η v₄₅) / r₁₃`. -/
@[nolint defsWithUnderscore]
noncomputable def v10 : EuclideanSpace ℝ (Fin 5) :=
  rotNormVec2 etaParam (kappaParam * nuParam) v42 v45

/-- Rotated vector `v₄₃ = (ξ v₁₂ + κ μ v₁₅) / r₄₃`. -/
@[nolint defsWithUnderscore]
noncomputable def v43 : EuclideanSpace ℝ (Fin 5) :=
  rotNormVec1 xiParam (kappaParam * muParam) v12 v15

/-- Rotated vector `T = (κ μ v₁₂ - ξ v₁₅) / r₄₃`. -/
@[nolint defsWithUnderscore]
noncomputable def TVec : EuclideanSpace ℝ (Fin 5) :=
  rotNormVec2 xiParam (kappaParam * muParam) v12 v15

theorem v13_def : v13 = (1 / r13) • (etaParam • v42 + (kappaParam * nuParam) • v45) :=
  rotNormVec1_eq etaParam (kappaParam * nuParam) v42 v45

theorem v10_def : v10 = (1 / r13) • ((kappaParam * nuParam) • v42 - etaParam • v45) :=
  rotNormVec2_eq etaParam (kappaParam * nuParam) v42 v45

theorem v43_def : v43 = (1 / r43) • (xiParam • v12 + (kappaParam * muParam) • v15) :=
  rotNormVec1_eq xiParam (kappaParam * muParam) v12 v15

theorem TVec_def : TVec = (1 / r43) • ((kappaParam * muParam) • v12 - xiParam • v15) :=
  rotNormVec2_eq xiParam (kappaParam * muParam) v12 v15

/-- Cancellation of `e₀`- and `e₂`-coordinates in the numerator of `v₁₃` via `key_WU`. -/
theorem v13_num_eq :
    etaParam • v42 + (kappaParam * nuParam) • v45 =
      (kappaParam * nuParam * xiParam) • stdBasis 1 +
        ((NConst / phiParam) * nuParam * etaParam) • stdBasis 3 -
        (etaParam * muParam) • stdBasis 4 := by
  have hcomb :
      etaParam • v42 + (kappaParam * nuParam) • v45 =
        (nuParam * etaParam) • (WVec + kappaParam • UVec) +
          (kappaParam * nuParam * xiParam) • stdBasis 1 -
          (etaParam * muParam) • stdBasis 4 := by
    rw [v42_def, v45_def]; module
  rw [hcomb, key_WU, smul_smul]
  have hc : (nuParam * etaParam) * (NConst / phiParam) =
      (NConst / phiParam) * nuParam * etaParam := by ring
  rw [hc]; abel

/-- Cancellation of `e₀`- and `e₂`-coordinates in the numerator of `v₄₃` via `key_WU`. -/
theorem v43_num_eq :
    xiParam • v12 + (kappaParam * muParam) • v15 =
      -(kappaParam * muParam * etaParam) • stdBasis 1 +
        ((NConst / phiParam) * muParam * xiParam) • stdBasis 3 +
        (xiParam * nuParam) • stdBasis 4 := by
  have hcomb :
      xiParam • v12 + (kappaParam * muParam) • v15 =
        (muParam * xiParam) • (WVec + kappaParam • UVec) -
          (kappaParam * muParam * etaParam) • stdBasis 1 +
          (xiParam * nuParam) • stdBasis 4 := by
    rw [v12_def, v15_def]; module
  rw [hcomb, key_WU, smul_smul]
  have hc : (muParam * xiParam) * (NConst / phiParam) =
      (NConst / phiParam) * muParam * xiParam := by ring
  rw [hc, neg_smul]; abel

theorem v13_eq_smul_vec5 :
    v13 = (1 / r13) • vec5 0 (kappaParam * nuParam * xiParam) 0
      ((NConst / phiParam) * nuParam * etaParam) (-(etaParam * muParam)) := by
  rw [v13_def, v13_num_eq, stdBasis_one, stdBasis_three, stdBasis_four]
  simp only [vec5_smul, vec5_add, vec5_sub]
  ext i; fin_cases i <;> simp

theorem v43_eq_smul_vec5 :
    v43 = (1 / r43) • vec5 0 (-(kappaParam * muParam * etaParam)) 0
      ((NConst / phiParam) * muParam * xiParam) (xiParam * nuParam) := by
  rw [v43_def, v43_num_eq, stdBasis_one, stdBasis_three, stdBasis_four]
  simp only [vec5_smul, vec5_add]
  ext i; fin_cases i <;> simp

theorem v13_zero : v13 0 = 0 := by rw [v13_eq_smul_vec5, vec5_smul, vec5_zero, mul_zero]
theorem v13_two : v13 2 = 0 := by rw [v13_eq_smul_vec5, vec5_smul, vec5_two, mul_zero]
theorem v43_zero : v43 0 = 0 := by rw [v43_eq_smul_vec5, vec5_smul, vec5_zero, mul_zero]
theorem v43_two : v43 2 = 0 := by rw [v43_eq_smul_vec5, vec5_smul, vec5_two, mul_zero]

theorem v13_v10_orthonormal : Orthonormal ℝ (pairVec v13 v10) := by
  refine rotNormPair_orthonormal ?_ norm_v42 norm_v45 inner_v42_v45
  rw [etaParam_eq, kappaParam_eq, nuParam_eq]; norm_num

theorem v43_TVec_orthonormal : Orthonormal ℝ (pairVec v43 TVec) := by
  refine rotNormPair_orthonormal ?_ norm_v12 norm_v15 inner_v12_v15
  rw [xiParam_eq, kappaParam_eq, muParam_eq]; norm_num

theorem norm_v13 : ‖v13‖ = 1 := (orthonormal_pair_iff.mp v13_v10_orthonormal).1
theorem norm_v10 : ‖v10‖ = 1 := (orthonormal_pair_iff.mp v13_v10_orthonormal).2.1
theorem norm_v43 : ‖v43‖ = 1 := (orthonormal_pair_iff.mp v43_TVec_orthonormal).1
theorem norm_TVec : ‖TVec‖ = 1 := (orthonormal_pair_iff.mp v43_TVec_orthonormal).2.1
theorem inner_v13_v10 : inner ℝ v13 v10 = 0 := (orthonormal_pair_iff.mp v13_v10_orthonormal).2.2
theorem inner_v43_TVec : inner ℝ v43 TVec = 0 := (orthonormal_pair_iff.mp v43_TVec_orthonormal).2.2

theorem inner_v13_v43 : inner ℝ v13 v43 = 0 := by
  rw [v13_eq_smul_vec5, v43_eq_smul_vec5, vec5_smul, vec5_smul, inner_vec5]
  have hkey : (NConst / phiParam) ^ 2 = 1 + kappaParam ^ 2 := NConst_div_phi_sq
  calc
    1 / r13 * 0 * (1 / r43 * 0) +
        1 / r13 * (kappaParam * nuParam * xiParam) *
          (1 / r43 * -(kappaParam * muParam * etaParam)) +
        1 / r13 * 0 * (1 / r43 * 0) +
        1 / r13 * (NConst / phiParam * nuParam * etaParam) *
          (1 / r43 * (NConst / phiParam * muParam * xiParam)) +
        1 / r13 * -(etaParam * muParam) * (1 / r43 * (xiParam * nuParam))
      = (1 / r13) * (1 / r43) * muParam * nuParam * xiParam * etaParam *
          ((NConst / phiParam) ^ 2 - (1 + kappaParam ^ 2)) := by ring
    _ = 0 := by rw [hkey, sub_self, mul_zero]

theorem inner_YVec_v13 : inner ℝ YVec v13 = 0 := by
  rw [real_inner_comm]
  exact (rotNormPair_inner_eq_zero
    (by rw [real_inner_comm]; exact inner_YVec_v42)
    (by rw [real_inner_comm]; exact inner_YVec_v45)).1

theorem inner_YVec_v10 : inner ℝ YVec v10 = 0 := by
  rw [real_inner_comm]
  exact (rotNormPair_inner_eq_zero
    (by rw [real_inner_comm]; exact inner_YVec_v42)
    (by rw [real_inner_comm]; exact inner_YVec_v45)).2

theorem inner_YVec_v43 : inner ℝ YVec v43 = 0 := by
  rw [real_inner_comm]
  exact (rotNormPair_inner_eq_zero
    (by rw [real_inner_comm]; exact inner_YVec_v12)
    (by rw [real_inner_comm]; exact inner_YVec_v15)).1

theorem inner_YVec_TVec : inner ℝ YVec TVec = 0 := by
  rw [real_inner_comm]
  exact (rotNormPair_inner_eq_zero
    (by rw [real_inner_comm]; exact inner_YVec_v12)
    (by rw [real_inner_comm]; exact inner_YVec_v15)).2

theorem v10_eq_smul_vec5 :
    v10 = (1 / (1073563031775 * r13)) •
      vec5 (-2782175799 * Real.sqrt 481) (-162260322588)
        (5707027280 * Real.sqrt 481) (13687488000 * Real.sqrt 481) (-154266512400) := by
  have hr13 : r13 ≠ 0 := r13_ne_zero
  have hs481 : Real.sqrt 481 ^ 2 = 481 := Real.sq_sqrt (by norm_num)
  have hs481_ne : Real.sqrt 481 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [v10_def, v42_eq_vec5, v45_eq_vec5]
  simp only [vec5_smul, vec5_sub, alphaParam_eq, betaParam_eq, epsParam_eq, phiParam_eq,
    muParam_eq, nuParam_eq, xiParam_eq, etaParam_eq, kappaParam_eq, NConst_eq]
  congr 1 <;> (field_simp; nlinarith [hs481])

theorem TVec_eq_smul_vec5 :
    TVec = (12 / (357854343925 * r43)) •
      vec5 (-558973116 * Real.sqrt 481) (4507231183)
        (1146611520 * Real.sqrt 481) (-380208000 * Real.sqrt 481) (4285180900) := by
  have hr43 : r43 ≠ 0 := r43_ne_zero
  have hs481 : Real.sqrt 481 ^ 2 = 481 := Real.sq_sqrt (by norm_num)
  have hs481_ne : Real.sqrt 481 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [TVec_def, v12_eq_vec5, v15_eq_vec5]
  simp only [vec5_smul, vec5_sub, alphaParam_eq, betaParam_eq, epsParam_eq, phiParam_eq,
    muParam_eq, nuParam_eq, xiParam_eq, etaParam_eq, kappaParam_eq, NConst_eq]
  congr 1 <;> (field_simp; nlinarith [hs481])

/-! ### Column 3 completion -/

/-- Column-3 completion vector `v₅₃ = v₁₃ × v₄₃` in `span {e₁, e₃, e₄}`. -/
@[nolint defsWithUnderscore]
noncomputable def v53 : EuclideanSpace ℝ (Fin 5) := cross134 v13 v43

theorem v53_def : v53 = cross134 v13 v43 := by rfl

theorem v13_v43_v53_orthonormal : Orthonormal ℝ (tripleVec v13 v43 v53) :=
  cross134_triple_orthonormal v13_zero v13_two v43_zero v43_two norm_v13 norm_v43 inner_v13_v43

theorem norm_v53 : ‖v53‖ = 1 :=
  (orthonormal_triple_iff.mp v13_v43_v53_orthonormal).2.2.1

theorem v53_zero : v53 0 = 0 := cross134_zero v13 v43
theorem v53_two : v53 2 = 0 := cross134_two v13 v43

theorem inner_v13_v53 : inner ℝ v13 v53 = 0 :=
  (orthonormal_triple_iff.mp v13_v43_v53_orthonormal).2.2.2.2.1

theorem inner_v43_v53 : inner ℝ v43 v53 = 0 :=
  (orthonormal_triple_iff.mp v13_v43_v53_orthonormal).2.2.2.2.2

/-! ### Completions for rows 2 and 3 -/

/-- Inner product `⟨v₁₀, Q⟩` used in the row-2 completion. -/
@[nolint defsWithUnderscore]
noncomputable def qVal : ℝ := inner ℝ v10 QVec

/-- Inner product `⟨v₁₀, S⟩` used in the row-2 completion. -/
@[nolint defsWithUnderscore]
noncomputable def sVal : ℝ := inner ℝ v10 SVec

/-- Inner product `⟨v₁₀, P⟩` used in the row-3 completion. -/
@[nolint defsWithUnderscore]
noncomputable def pVal : ℝ := inner ℝ v10 PVec

/-- Inner product `⟨v₁₀, R⟩` used in the row-3 completion. -/
@[nolint defsWithUnderscore]
noncomputable def rVal : ℝ := inner ℝ v10 RVec

/-- Normalizing radius `ρ₂₀ = √(⟨v₁₀, Q⟩² + ⟨v₁₀, S⟩²)` for row 2. -/
@[nolint defsWithUnderscore]
noncomputable def rho20 : ℝ := Real.sqrt (qVal ^ 2 + sVal ^ 2)

/-- Normalizing radius `ρ₃₀ = √(⟨v₁₀, P⟩² + ⟨v₁₀, R⟩²)` for row 3. -/
@[nolint defsWithUnderscore]
noncomputable def rho30 : ℝ := Real.sqrt (pVal ^ 2 + rVal ^ 2)

/-- Row-2 completion first vector `v₂₀ = (𝒞_{v₁₀}(Q, S))₁`. -/
@[nolint defsWithUnderscore]
noncomputable def v20 : EuclideanSpace ℝ (Fin 5) := (completionPair v10 QVec SVec).1

/-- Row-2 completion second vector `v₂₁ = (𝒞_{v₁₀}(Q, S))₂`. -/
@[nolint defsWithUnderscore]
noncomputable def v21 : EuclideanSpace ℝ (Fin 5) := (completionPair v10 QVec SVec).2

/-- Row-3 completion first vector `v₃₀ = (𝒞_{v₁₀}(P, R))₁`. -/
@[nolint defsWithUnderscore]
noncomputable def v30 : EuclideanSpace ℝ (Fin 5) := (completionPair v10 PVec RVec).1

/-- Row-3 completion second vector `v₃₁ = (𝒞_{v₁₀}(P, R))₂`. -/
@[nolint defsWithUnderscore]
noncomputable def v31 : EuclideanSpace ℝ (Fin 5) := (completionPair v10 PVec RVec).2

theorem qVal_def : qVal = inner ℝ v10 QVec := by rfl
theorem sVal_def : sVal = inner ℝ v10 SVec := by rfl
theorem pVal_def : pVal = inner ℝ v10 PVec := by rfl
theorem rVal_def : rVal = inner ℝ v10 RVec := by rfl
theorem rho20_def : rho20 = Real.sqrt (qVal ^ 2 + sVal ^ 2) := by rfl
theorem rho30_def : rho30 = Real.sqrt (pVal ^ 2 + rVal ^ 2) := by rfl
theorem v20_def : v20 = (completionPair v10 QVec SVec).1 := by rfl
theorem v21_def : v21 = (completionPair v10 QVec SVec).2 := by rfl
theorem v30_def : v30 = (completionPair v10 PVec RVec).1 := by rfl
theorem v31_def : v31 = (completionPair v10 PVec RVec).2 := by rfl

theorem v20_eq : v20 = (1 / rho20) • (sVal • QVec - qVal • SVec) :=
  completionPair_fst_eq v10 QVec SVec

theorem v21_eq : v21 = (1 / rho20) • (qVal • QVec + sVal • SVec) :=
  completionPair_snd_eq v10 QVec SVec

theorem v30_eq : v30 = (1 / rho30) • (rVal • PVec - pVal • RVec) :=
  completionPair_fst_eq v10 PVec RVec

theorem v31_eq : v31 = (1 / rho30) • (pVal • PVec + rVal • RVec) :=
  completionPair_snd_eq v10 PVec RVec

theorem qVal_eq : qVal = 336 / (37825 * r13) := by
  have hr13 : r13 ≠ 0 := r13_ne_zero
  rw [qVal_def, v10_eq_smul_vec5, QVec_eq_vec5, vec5_smul, inner_vec5,
    gammaParam_eq, deltaParam_eq]
  field_simp; ring

theorem sVal_eq : sVal = 64 * Real.sqrt 481 / (19050005 * r13) := by
  have hr13 : r13 ≠ 0 := r13_ne_zero
  rw [sVal_def, v10_eq_smul_vec5, SVec_eq_vec5, vec5_smul, inner_vec5, epsParam_eq, phiParam_eq]
  field_simp; ring

theorem pVal_eq : pVal = -26796 / (128605 * r13) := by
  have hr13 : r13 ≠ 0 := r13_ne_zero
  rw [pVal_def, v10_eq_smul_vec5, PVec_eq_vec5, vec5_smul, inner_vec5,
    gammaParam_eq, deltaParam_eq]
  field_simp; ring

theorem rVal_eq : rVal = 94864 * Real.sqrt 481 / (6867507 * r13) := by
  have hr13 : r13 ≠ 0 := r13_ne_zero
  rw [rVal_def, v10_eq_smul_vec5, RVec_eq_vec5, vec5_smul, inner_vec5, epsParam_eq, phiParam_eq]
  field_simp; ring

theorem rho20_sq : rho20 ^ 2 = 430163466496 / (5451085111980625 * r13 ^ 2) := by
  have hr13 : r13 ≠ 0 := r13_ne_zero
  have hs481 : Real.sqrt 481 ^ 2 = 481 := Real.sq_sqrt (by norm_num)
  rw [rho20_def, Real.sq_sqrt (by positivity), qVal_eq, sVal_eq]
  field_simp; nlinarith [hs481]

theorem rho30_sq : rho30 ^ 2 = 159402449553424 / (1179066309876225 * r13 ^ 2) := by
  have hr13 : r13 ≠ 0 := r13_ne_zero
  have hs481 : Real.sqrt 481 ^ 2 = 481 := Real.sq_sqrt (by norm_num)
  rw [rho30_def, Real.sq_sqrt (by positivity), pVal_eq, rVal_eq]
  field_simp; nlinarith [hs481]

theorem rho20_pos : 0 < rho20 := by
  rw [rho20_def, Real.sqrt_pos, qVal_eq, sVal_eq]
  have hr13 : 0 < r13 := r13_pos
  positivity

theorem rho30_pos : 0 < rho30 := by
  rw [rho30_def, Real.sqrt_pos, pVal_eq, rVal_eq]
  have hr13 : 0 < r13 := r13_pos
  have h1 : 0 < (-26796 / (128605 * r13)) ^ 2 := by positivity
  have h2 : 0 ≤ (94864 * Real.sqrt 481 / (6867507 * r13)) ^ 2 := sq_nonneg _
  linarith

theorem rho20_ne_zero : rho20 ≠ 0 := rho20_pos.ne'
theorem rho30_ne_zero : rho30 ≠ 0 := rho30_pos.ne'

theorem v20_v21_orthonormal : Orthonormal ℝ (pairVec v20 v21) := by
  refine completionPair_orthonormal ?_ norm_QVec norm_SVec inner_QVec_SVec
  have h := rho20_pos
  rw [rho20_def, Real.sqrt_pos] at h
  exact h

theorem v30_v31_orthonormal : Orthonormal ℝ (pairVec v30 v31) := by
  refine completionPair_orthonormal ?_ norm_PVec norm_RVec inner_PVec_RVec
  have h := rho30_pos
  rw [rho30_def, Real.sqrt_pos] at h
  exact h

theorem norm_v20 : ‖v20‖ = 1 := (orthonormal_pair_iff.mp v20_v21_orthonormal).1
theorem norm_v21 : ‖v21‖ = 1 := (orthonormal_pair_iff.mp v20_v21_orthonormal).2.1
theorem norm_v30 : ‖v30‖ = 1 := (orthonormal_pair_iff.mp v30_v31_orthonormal).1
theorem norm_v31 : ‖v31‖ = 1 := (orthonormal_pair_iff.mp v30_v31_orthonormal).2.1
theorem inner_v20_v21 : inner ℝ v20 v21 = 0 := (orthonormal_pair_iff.mp v20_v21_orthonormal).2.2
theorem inner_v30_v31 : inner ℝ v30 v31 = 0 := (orthonormal_pair_iff.mp v30_v31_orthonormal).2.2

theorem inner_v10_v20 : inner ℝ v10 v20 = 0 := completionPair_fst_inner_self v10 QVec SVec
theorem inner_v10_v30 : inner ℝ v10 v30 = 0 := completionPair_fst_inner_self v10 PVec RVec

/-! ### Row 4 completion -/

/-- Projection coordinate `τ = ⟨e₀, T⟩` used in the row-4 completion. -/
@[nolint defsWithUnderscore]
noncomputable def tauVal : ℝ := inner ℝ (stdBasis 0) TVec

/-- Normalizing radius `r₄₀ = √(α² + τ²)` for row 4. -/
@[nolint defsWithUnderscore]
noncomputable def r40 : ℝ := Real.sqrt (alphaParam ^ 2 + tauVal ^ 2)

/-- Row-4 completion first vector `v₄₀ = (α Y + τ T) / r₄₀`. -/
@[nolint defsWithUnderscore]
noncomputable def v40 : EuclideanSpace ℝ (Fin 5) := rotNormVec1 alphaParam tauVal YVec TVec

/-- Row-4 completion second vector `v₄₁ = (τ Y - α T) / r₄₀`. -/
@[nolint defsWithUnderscore]
noncomputable def v41 : EuclideanSpace ℝ (Fin 5) := rotNormVec2 alphaParam tauVal YVec TVec

theorem tauVal_def : tauVal = inner ℝ (stdBasis 0) TVec := by rfl
theorem r40_def : r40 = Real.sqrt (alphaParam ^ 2 + tauVal ^ 2) := by rfl
theorem v40_def : v40 = (1 / r40) • (alphaParam • YVec + tauVal • TVec) :=
  rotNormVec1_eq alphaParam tauVal YVec TVec
theorem v41_def : v41 = (1 / r40) • (tauVal • YVec - alphaParam • TVec) :=
  rotNormVec2_eq alphaParam tauVal YVec TVec

theorem tauVal_eq_sqrt481 :
    tauVal = -515975184 * Real.sqrt 481 / (27527257225 * r43) := by
  have hr43 : r43 ≠ 0 := r43_ne_zero
  rw [tauVal_def, inner_stdBasis_left, TVec_eq_smul_vec5, vec5_smul, vec5_zero]
  field_simp; ring

theorem tauVal_eq : tauVal = -(betaParam * phiParam * r43) / NConst := by
  have hr43 : r43 ≠ 0 := r43_ne_zero
  have hr43_sq : r43 ^ 2 = 57330576 / 57229225 := r43_sq
  have hs481 : Real.sqrt 481 ^ 2 = 481 := Real.sq_sqrt (by norm_num)
  have hs481_ne : Real.sqrt 481 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [tauVal_eq_sqrt481, betaParam_eq, phiParam_eq, NConst_eq]
  field_simp; nlinarith [hs481, hr43_sq]

theorem r40_pos : 0 < r40 := by
  rw [r40_def, Real.sqrt_pos, alphaParam_eq]
  have h : 0 ≤ tauVal ^ 2 := sq_nonneg _
  linarith

theorem r40_ne_zero : r40 ≠ 0 := r40_pos.ne'

theorem v40_v41_orthonormal : Orthonormal ℝ (pairVec v40 v41) := by
  refine rotNormPair_orthonormal ?_ norm_YVec norm_TVec inner_YVec_TVec
  rw [alphaParam_eq]
  have h : 0 ≤ tauVal ^ 2 := sq_nonneg _
  linarith

theorem norm_v40 : ‖v40‖ = 1 := (orthonormal_pair_iff.mp v40_v41_orthonormal).1
theorem norm_v41 : ‖v41‖ = 1 := (orthonormal_pair_iff.mp v40_v41_orthonormal).2.1
theorem inner_v40_v41 : inner ℝ v40 v41 = 0 := (orthonormal_pair_iff.mp v40_v41_orthonormal).2.2

theorem inner_stdBasis_zero_v41 : inner ℝ (stdBasis 0) v41 = 0 := by
  have hY0 : inner ℝ YVec (stdBasis 0) = alphaParam := by
    rw [inner_stdBasis_right, YVec_eq_vec5, vec5_zero]
  have hT0 : inner ℝ TVec (stdBasis 0) = tauVal := by
    rw [real_inner_comm]; exact tauVal_def.symm
  rw [real_inner_comm, v41, rotNormVec2_inner_left, hY0, hT0]
  ring

/-! ### Compatibility condition and row 5 completion -/

/-- Projection coordinate `a₁ = ⟨v₂₀, v₁₃⟩` onto `span {v₁₃, v₄₃}`. -/
@[nolint defsWithUnderscore]
noncomputable def a1 : ℝ := inner ℝ v20 v13

/-- Projection coordinate `a₂ = ⟨v₂₀, v₄₃⟩` onto `span {v₁₃, v₄₃}`. -/
@[nolint defsWithUnderscore]
noncomputable def a2 : ℝ := inner ℝ v20 v43

/-- Projection coordinate `b₁ = ⟨v₃₀, v₁₃⟩` onto `span {v₁₃, v₄₃}`. -/
@[nolint defsWithUnderscore]
noncomputable def b1 : ℝ := inner ℝ v30 v13

/-- Projection coordinate `b₂ = ⟨v₃₀, v₄₃⟩` onto `span {v₁₃, v₄₃}`. -/
@[nolint defsWithUnderscore]
noncomputable def b2 : ℝ := inner ℝ v30 v43

/-- Polynomial compatibility invariant `Δ` whose vanishing ensures linear dependence of the
projections of `v₂₀` and `v₃₀` onto `span {v₁₃, v₄₃}`. -/
@[nolint defsWithUnderscore]
noncomputable def DeltaConst : ℝ :=
  phiParam ^ 2 * gammaParam ^ 2 * xiParam ^ 2 * etaParam ^ 2 +
    2 * alphaParam * muParam * deltaParam * epsParam * phiParam * gammaParam *
      nuParam * xiParam * etaParam -
    alphaParam ^ 2 * epsParam ^ 2 * gammaParam ^ 2 * muParam ^ 2 * nuParam ^ 2 -
    betaParam ^ 2 * epsParam ^ 2 * phiParam ^ 2 * nuParam ^ 2 * xiParam ^ 2

theorem a1_def : a1 = inner ℝ v20 v13 := by rfl
theorem a2_def : a2 = inner ℝ v20 v43 := by rfl
theorem b1_def : b1 = inner ℝ v30 v13 := by rfl
theorem b2_def : b2 = inner ℝ v30 v43 := by rfl

theorem DeltaConst_def :
    DeltaConst =
      phiParam ^ 2 * gammaParam ^ 2 * xiParam ^ 2 * etaParam ^ 2 +
        2 * alphaParam * muParam * deltaParam * epsParam * phiParam * gammaParam *
          nuParam * xiParam * etaParam -
        alphaParam ^ 2 * epsParam ^ 2 * gammaParam ^ 2 * muParam ^ 2 * nuParam ^ 2 -
        betaParam ^ 2 * epsParam ^ 2 * phiParam ^ 2 * nuParam ^ 2 * xiParam ^ 2 := by
  rfl

theorem a1_eq :
    a1 = 364108340464 * Real.sqrt 481 / (15201790166220125 * r13 ^ 2 * rho20) := by
  have hr13 : r13 ≠ 0 := r13_ne_zero
  have hrho20 : rho20 ≠ 0 := rho20_ne_zero
  have hs481 : Real.sqrt 481 ^ 2 = 481 := Real.sq_sqrt (by norm_num)
  rw [a1_def, v20_eq, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, QVec_eq_vec5, SVec_eq_vec5, v13_eq_smul_vec5, vec5_smul,
    inner_vec5, inner_vec5, qVal_eq, sVal_eq, gammaParam_eq, deltaParam_eq, epsParam_eq,
    phiParam_eq, muParam_eq, nuParam_eq, xiParam_eq, etaParam_eq, kappaParam_eq, NConst_eq]
  field_simp; nlinarith [hs481]

theorem a2_eq :
    a2 = 1023157595136 * Real.sqrt 481 / (15201790166220125 * r13 * r43 * rho20) := by
  have hr13 : r13 ≠ 0 := r13_ne_zero
  have hr43 : r43 ≠ 0 := r43_ne_zero
  have hrho20 : rho20 ≠ 0 := rho20_ne_zero
  have hs481 : Real.sqrt 481 ^ 2 = 481 := Real.sq_sqrt (by norm_num)
  rw [a2_def, v20_eq, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, QVec_eq_vec5, SVec_eq_vec5, v43_eq_smul_vec5, vec5_smul,
    inner_vec5, inner_vec5, qVal_eq, sVal_eq, gammaParam_eq, deltaParam_eq, epsParam_eq,
    phiParam_eq, muParam_eq, nuParam_eq, xiParam_eq, etaParam_eq, kappaParam_eq, NConst_eq]
  field_simp; nlinarith [hs481]

theorem b1_eq :
    b1 = 6767392948624 * Real.sqrt 481 / (1611832221366375 * r13 ^ 2 * rho30) := by
  have hr13 : r13 ≠ 0 := r13_ne_zero
  have hrho30 : rho30 ≠ 0 := rho30_ne_zero
  have hs481 : Real.sqrt 481 ^ 2 = 481 := Real.sq_sqrt (by norm_num)
  rw [b1_def, v30_eq, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, PVec_eq_vec5, RVec_eq_vec5, v13_eq_smul_vec5, vec5_smul,
    inner_vec5, inner_vec5, pVal_eq, rVal_eq, gammaParam_eq, deltaParam_eq, epsParam_eq,
    phiParam_eq, muParam_eq, nuParam_eq, xiParam_eq, etaParam_eq, kappaParam_eq, NConst_eq]
  field_simp; nlinarith [hs481]

theorem b2_eq :
    b2 = 6338872916992 * Real.sqrt 481 / (537277407122125 * r13 * r43 * rho30) := by
  have hr13 : r13 ≠ 0 := r13_ne_zero
  have hr43 : r43 ≠ 0 := r43_ne_zero
  have hrho30 : rho30 ≠ 0 := rho30_ne_zero
  have hs481 : Real.sqrt 481 ^ 2 = 481 := Real.sq_sqrt (by norm_num)
  rw [b2_def, v30_eq, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, PVec_eq_vec5, RVec_eq_vec5, v43_eq_smul_vec5, vec5_smul,
    inner_vec5, inner_vec5, pVal_eq, rVal_eq, gammaParam_eq, deltaParam_eq, epsParam_eq,
    phiParam_eq, muParam_eq, nuParam_eq, xiParam_eq, etaParam_eq, kappaParam_eq, NConst_eq]
  field_simp; nlinarith [hs481]

/-! ### Symbolic compatibility factorization (Eq. (24)) -/

/-- Symbolic normalization constant `N = √(φ² + α² ε²)` for arbitrary parameters. -/
@[nolint defsWithUnderscore]
noncomputable def paramN (α ε φ : ℝ) : ℝ :=
  Real.sqrt (φ ^ 2 + α ^ 2 * ε ^ 2)

/-- Symbolic ratio constant `κ = α ε / φ` for arbitrary parameters. -/
@[nolint defsWithUnderscore]
noncomputable def paramKappa (α ε φ : ℝ) : ℝ :=
  α * ε / φ

/-- Symbolic seed vector `P(γ, δ) = γ e₁ + δ e₄`. -/
@[nolint defsWithUnderscore]
noncomputable def paramP (γ δ : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  γ • stdBasis 1 + δ • stdBasis 4

/-- Symbolic seed vector `Q(γ, δ) = δ e₁ - γ e₄`. -/
@[nolint defsWithUnderscore]
noncomputable def paramQ (γ δ : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  δ • stdBasis 1 - γ • stdBasis 4

/-- Symbolic seed vector `R(ε, φ) = ε e₂ + φ e₃`. -/
@[nolint defsWithUnderscore]
noncomputable def paramR (ε φ : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  ε • stdBasis 2 + φ • stdBasis 3

/-- Symbolic seed vector `S(ε, φ) = φ e₂ - ε e₃`. -/
@[nolint defsWithUnderscore]
noncomputable def paramS (ε φ : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  φ • stdBasis 2 - ε • stdBasis 3

/-- Symbolic seed vector `U(α, β, ε, φ)`. -/
@[nolint defsWithUnderscore]
noncomputable def paramU (α β ε φ : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  (1 / paramN α ε φ) •
    ((β * φ) • stdBasis 0 - (α * φ) • stdBasis 2 + (α * ε) • stdBasis 3)

/-- Symbolic seed vector `W(α, β, ε, φ)`. -/
@[nolint defsWithUnderscore]
noncomputable def paramW (α β ε φ : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  (1 / paramN α ε φ) •
    (-(α * β * ε) • stdBasis 0 + (α ^ 2 * ε) • stdBasis 2 + φ • stdBasis 3)

/-- Symbolic rotated vector `v₁₂ = μ W + ν e₄`. -/
@[nolint defsWithUnderscore]
noncomputable def paramV12 (α β ε φ μ ν : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  μ • paramW α β ε φ + ν • stdBasis 4

/-- Symbolic rotated vector `v₄₂ = ν W - μ e₄`. -/
@[nolint defsWithUnderscore]
noncomputable def paramV42 (α β ε φ μ ν : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  ν • paramW α β ε φ - μ • stdBasis 4

/-- Symbolic rotated vector `v₁₅ = ξ U - η e₁`. -/
@[nolint defsWithUnderscore]
noncomputable def paramV15 (α β ε φ ξ η : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  ξ • paramU α β ε φ - η • stdBasis 1

/-- Symbolic rotated vector `v₄₅ = η U + ξ e₁`. -/
@[nolint defsWithUnderscore]
noncomputable def paramV45 (α β ε φ ξ η : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  η • paramU α β ε φ + ξ • stdBasis 1

/-- Symbolic normalizing radius `r₁₃ = √(η² + (κ ν)²)`. -/
@[nolint defsWithUnderscore]
noncomputable def paramR13 (α ε φ ν η : ℝ) : ℝ :=
  Real.sqrt (η ^ 2 + (paramKappa α ε φ * ν) ^ 2)

/-- Symbolic normalizing radius `r₄₃ = √(ξ² + (κ μ)²)`. -/
@[nolint defsWithUnderscore]
noncomputable def paramR43 (α ε φ μ ξ : ℝ) : ℝ :=
  Real.sqrt (ξ ^ 2 + (paramKappa α ε φ * μ) ^ 2)

/-- Symbolic rotated vector `v₁₃ = (η v₄₂ + κ ν v₄₅) / r₁₃`. -/
@[nolint defsWithUnderscore]
noncomputable def paramV13 (α β ε φ μ ν ξ η : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  rotNormVec1 η (paramKappa α ε φ * ν) (paramV42 α β ε φ μ ν) (paramV45 α β ε φ ξ η)

/-- Symbolic rotated vector `v₁₀ = (κ ν v₄₂ - η v₄₅) / r₁₃`. -/
@[nolint defsWithUnderscore]
noncomputable def paramV10 (α β ε φ μ ν ξ η : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  rotNormVec2 η (paramKappa α ε φ * ν) (paramV42 α β ε φ μ ν) (paramV45 α β ε φ ξ η)

/-- Symbolic rotated vector `v₄₃ = (ξ v₁₂ + κ μ v₁₅) / r₄₃`. -/
@[nolint defsWithUnderscore]
noncomputable def paramV43 (α β ε φ μ ν ξ η : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  rotNormVec1 ξ (paramKappa α ε φ * μ) (paramV12 α β ε φ μ ν) (paramV15 α β ε φ ξ η)

/-- Symbolic normalizing radius `ρ₂₀ = √(⟨v₁₀, Q⟩² + ⟨v₁₀, S⟩²)`. -/
@[nolint defsWithUnderscore]
noncomputable def paramRho20 (α β ε φ γ δ μ ν ξ η : ℝ) : ℝ :=
  Real.sqrt
    (inner ℝ (paramV10 α β ε φ μ ν ξ η) (paramQ γ δ) ^ 2 +
      inner ℝ (paramV10 α β ε φ μ ν ξ η) (paramS ε φ) ^ 2)

/-- Symbolic normalizing radius `ρ₃₀ = √(⟨v₁₀, P⟩² + ⟨v₁₀, R⟩²)`. -/
@[nolint defsWithUnderscore]
noncomputable def paramRho30 (α β ε φ γ δ μ ν ξ η : ℝ) : ℝ :=
  Real.sqrt
    (inner ℝ (paramV10 α β ε φ μ ν ξ η) (paramP γ δ) ^ 2 +
      inner ℝ (paramV10 α β ε φ μ ν ξ η) (paramR ε φ) ^ 2)

/-- Symbolic completion vector `v₂₀ = (𝒞_{v₁₀}(Q, S))₁`. -/
@[nolint defsWithUnderscore]
noncomputable def paramV20 (α β ε φ γ δ μ ν ξ η : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  (completionPair (paramV10 α β ε φ μ ν ξ η) (paramQ γ δ) (paramS ε φ)).1

/-- Symbolic completion vector `v₃₀ = (𝒞_{v₁₀}(P, R))₁`. -/
@[nolint defsWithUnderscore]
noncomputable def paramV30 (α β ε φ γ δ μ ν ξ η : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  (completionPair (paramV10 α β ε φ μ ν ξ η) (paramP γ δ) (paramR ε φ)).1

/-- Symbolic projection coordinate `a₁ = ⟨v₂₀, v₁₃⟩`. -/
@[nolint defsWithUnderscore]
noncomputable def paramA1 (α β ε φ γ δ μ ν ξ η : ℝ) : ℝ :=
  inner ℝ (paramV20 α β ε φ γ δ μ ν ξ η) (paramV13 α β ε φ μ ν ξ η)

/-- Symbolic projection coordinate `a₂ = ⟨v₂₀, v₄₃⟩`. -/
@[nolint defsWithUnderscore]
noncomputable def paramA2 (α β ε φ γ δ μ ν ξ η : ℝ) : ℝ :=
  inner ℝ (paramV20 α β ε φ γ δ μ ν ξ η) (paramV43 α β ε φ μ ν ξ η)

/-- Symbolic projection coordinate `b₁ = ⟨v₃₀, v₁₃⟩`. -/
@[nolint defsWithUnderscore]
noncomputable def paramB1 (α β ε φ γ δ μ ν ξ η : ℝ) : ℝ :=
  inner ℝ (paramV30 α β ε φ γ δ μ ν ξ η) (paramV13 α β ε φ μ ν ξ η)

/-- Symbolic projection coordinate `b₂ = ⟨v₃₀, v₄₃⟩`. -/
@[nolint defsWithUnderscore]
noncomputable def paramB2 (α β ε φ γ δ μ ν ξ η : ℝ) : ℝ :=
  inner ℝ (paramV30 α β ε φ γ δ μ ν ξ η) (paramV43 α β ε φ μ ν ξ η)

/-- Symbolic compatibility polynomial `Δ(α, β, ε, φ, γ, δ, μ, ν, ξ, η)` (Eq. (23)). -/
@[nolint defsWithUnderscore]
noncomputable def paramDelta (α β ε φ γ δ μ ν ξ η : ℝ) : ℝ :=
  φ ^ 2 * γ ^ 2 * ξ ^ 2 * η ^ 2 +
    2 * α * μ * δ * ε * φ * γ * ν * ξ * η -
    α ^ 2 * ε ^ 2 * γ ^ 2 * μ ^ 2 * ν ^ 2 -
    β ^ 2 * ε ^ 2 * φ ^ 2 * ν ^ 2 * ξ ^ 2

theorem paramN_def (α ε φ : ℝ) : paramN α ε φ = Real.sqrt (φ ^ 2 + α ^ 2 * ε ^ 2) := by rfl

theorem paramKappa_def (α ε φ : ℝ) : paramKappa α ε φ = α * ε / φ := by rfl

theorem paramP_def (γ δ : ℝ) : paramP γ δ = γ • stdBasis 1 + δ • stdBasis 4 := by rfl

theorem paramQ_def (γ δ : ℝ) : paramQ γ δ = δ • stdBasis 1 - γ • stdBasis 4 := by rfl

theorem paramR_def (ε φ : ℝ) : paramR ε φ = ε • stdBasis 2 + φ • stdBasis 3 := by rfl

theorem paramS_def (ε φ : ℝ) : paramS ε φ = φ • stdBasis 2 - ε • stdBasis 3 := by rfl

theorem paramU_def (α β ε φ : ℝ) :
    paramU α β ε φ =
      (1 / paramN α ε φ) •
        ((β * φ) • stdBasis 0 - (α * φ) • stdBasis 2 + (α * ε) • stdBasis 3) := by
  rfl

theorem paramW_def (α β ε φ : ℝ) :
    paramW α β ε φ =
      (1 / paramN α ε φ) •
        (-(α * β * ε) • stdBasis 0 + (α ^ 2 * ε) • stdBasis 2 + φ • stdBasis 3) := by
  rfl

theorem paramV12_def (α β ε φ μ ν : ℝ) :
    paramV12 α β ε φ μ ν = μ • paramW α β ε φ + ν • stdBasis 4 := by
  rfl

theorem paramV42_def (α β ε φ μ ν : ℝ) :
    paramV42 α β ε φ μ ν = ν • paramW α β ε φ - μ • stdBasis 4 := by
  rfl

theorem paramV15_def (α β ε φ ξ η : ℝ) :
    paramV15 α β ε φ ξ η = ξ • paramU α β ε φ - η • stdBasis 1 := by
  rfl

theorem paramV45_def (α β ε φ ξ η : ℝ) :
    paramV45 α β ε φ ξ η = η • paramU α β ε φ + ξ • stdBasis 1 := by
  rfl

theorem paramR13_def (α ε φ ν η : ℝ) :
    paramR13 α ε φ ν η = Real.sqrt (η ^ 2 + (paramKappa α ε φ * ν) ^ 2) := by
  rfl

theorem paramR43_def (α ε φ μ ξ : ℝ) :
    paramR43 α ε φ μ ξ = Real.sqrt (ξ ^ 2 + (paramKappa α ε φ * μ) ^ 2) := by
  rfl

theorem paramV13_def (α β ε φ μ ν ξ η : ℝ) :
    paramV13 α β ε φ μ ν ξ η =
      rotNormVec1 η (paramKappa α ε φ * ν) (paramV42 α β ε φ μ ν) (paramV45 α β ε φ ξ η) := by
  rfl

theorem paramV10_def (α β ε φ μ ν ξ η : ℝ) :
    paramV10 α β ε φ μ ν ξ η =
      rotNormVec2 η (paramKappa α ε φ * ν) (paramV42 α β ε φ μ ν) (paramV45 α β ε φ ξ η) := by
  rfl

theorem paramV43_def (α β ε φ μ ν ξ η : ℝ) :
    paramV43 α β ε φ μ ν ξ η =
      rotNormVec1 ξ (paramKappa α ε φ * μ) (paramV12 α β ε φ μ ν) (paramV15 α β ε φ ξ η) := by
  rfl

theorem paramRho20_def (α β ε φ γ δ μ ν ξ η : ℝ) :
    paramRho20 α β ε φ γ δ μ ν ξ η =
      Real.sqrt
        (inner ℝ (paramV10 α β ε φ μ ν ξ η) (paramQ γ δ) ^ 2 +
          inner ℝ (paramV10 α β ε φ μ ν ξ η) (paramS ε φ) ^ 2) := by
  rfl

theorem paramRho30_def (α β ε φ γ δ μ ν ξ η : ℝ) :
    paramRho30 α β ε φ γ δ μ ν ξ η =
      Real.sqrt
        (inner ℝ (paramV10 α β ε φ μ ν ξ η) (paramP γ δ) ^ 2 +
          inner ℝ (paramV10 α β ε φ μ ν ξ η) (paramR ε φ) ^ 2) := by
  rfl

theorem paramV20_def (α β ε φ γ δ μ ν ξ η : ℝ) :
    paramV20 α β ε φ γ δ μ ν ξ η =
      (completionPair (paramV10 α β ε φ μ ν ξ η) (paramQ γ δ) (paramS ε φ)).1 := by
  rfl

theorem paramV30_def (α β ε φ γ δ μ ν ξ η : ℝ) :
    paramV30 α β ε φ γ δ μ ν ξ η =
      (completionPair (paramV10 α β ε φ μ ν ξ η) (paramP γ δ) (paramR ε φ)).1 := by
  rfl

theorem paramA1_def (α β ε φ γ δ μ ν ξ η : ℝ) :
    paramA1 α β ε φ γ δ μ ν ξ η =
      inner ℝ (paramV20 α β ε φ γ δ μ ν ξ η) (paramV13 α β ε φ μ ν ξ η) := by
  rfl

theorem paramA2_def (α β ε φ γ δ μ ν ξ η : ℝ) :
    paramA2 α β ε φ γ δ μ ν ξ η =
      inner ℝ (paramV20 α β ε φ γ δ μ ν ξ η) (paramV43 α β ε φ μ ν ξ η) := by
  rfl

theorem paramB1_def (α β ε φ γ δ μ ν ξ η : ℝ) :
    paramB1 α β ε φ γ δ μ ν ξ η =
      inner ℝ (paramV30 α β ε φ γ δ μ ν ξ η) (paramV13 α β ε φ μ ν ξ η) := by
  rfl

theorem paramB2_def (α β ε φ γ δ μ ν ξ η : ℝ) :
    paramB2 α β ε φ γ δ μ ν ξ η =
      inner ℝ (paramV30 α β ε φ γ δ μ ν ξ η) (paramV43 α β ε φ μ ν ξ η) := by
  rfl

theorem paramDelta_def (α β ε φ γ δ μ ν ξ η : ℝ) :
    paramDelta α β ε φ γ δ μ ν ξ η =
      φ ^ 2 * γ ^ 2 * ξ ^ 2 * η ^ 2 +
        2 * α * μ * δ * ε * φ * γ * ν * ξ * η -
        α ^ 2 * ε ^ 2 * γ ^ 2 * μ ^ 2 * ν ^ 2 -
        β ^ 2 * ε ^ 2 * φ ^ 2 * ν ^ 2 * ξ ^ 2 := by
  rfl

private theorem paramN_pos {α ε φ : ℝ} (hφ : φ ≠ 0) : 0 < paramN α ε φ := by
  rw [paramN]
  exact Real.sqrt_pos.mpr (by positivity)

private theorem paramN_sq {α ε φ : ℝ} : paramN α ε φ ^ 2 = φ ^ 2 + α ^ 2 * ε ^ 2 := by
  rw [paramN, Real.sq_sqrt (by positivity)]

private theorem paramR13_sq {α ε φ ν η : ℝ} :
    paramR13 α ε φ ν η ^ 2 = η ^ 2 + (paramKappa α ε φ * ν) ^ 2 := by
  rw [paramR13, Real.sq_sqrt (by positivity)]

private theorem paramV13_eq_smul_vec5 {α β ε φ μ ν ξ η : ℝ} (hφ : φ ≠ 0) :
    paramV13 α β ε φ μ ν ξ η =
      (1 / paramR13 α ε φ ν η) •
        vec5 0 (paramKappa α ε φ * ν * ξ) 0
          ((paramN α ε φ / φ) * ν * η) (-(η * μ)) := by
  have hN : paramN α ε φ ≠ 0 := (paramN_pos hφ).ne'
  have hN2 : paramN α ε φ ^ 2 = φ ^ 2 + α ^ 2 * ε ^ 2 := paramN_sq
  have hvec : η • paramV42 α β ε φ μ ν + (paramKappa α ε φ * ν) • paramV45 α β ε φ ξ η =
      vec5 0 (paramKappa α ε φ * ν * ξ) 0 ((paramN α ε φ / φ) * ν * η) (-(η * μ)) := by
    ext i
    fin_cases i <;>
      simp [paramV42, paramV45, paramW, paramU, paramKappa, div_eq_inv_mul]
    · field_simp; ring
    · field_simp; ring
    · field_simp; rw [hN2]
  rw [paramV13, rotNormVec1_eq]
  change (1 / paramR13 α ε φ ν η) • _ = _
  rw [hvec]

private theorem paramV43_eq_smul_vec5 {α β ε φ μ ν ξ η : ℝ} (hφ : φ ≠ 0) :
    paramV43 α β ε φ μ ν ξ η =
      (1 / paramR43 α ε φ μ ξ) •
        vec5 0 (-(paramKappa α ε φ * μ * η)) 0
          ((paramN α ε φ / φ) * μ * ξ) (ξ * ν) := by
  have hN : paramN α ε φ ≠ 0 := (paramN_pos hφ).ne'
  have hN2 : paramN α ε φ ^ 2 = φ ^ 2 + α ^ 2 * ε ^ 2 := paramN_sq
  have hvec : ξ • paramV12 α β ε φ μ ν + (paramKappa α ε φ * μ) • paramV15 α β ε φ ξ η =
      vec5 0 (-(paramKappa α ε φ * μ * η)) 0 ((paramN α ε φ / φ) * μ * ξ) (ξ * ν) := by
    ext i
    fin_cases i <;>
      simp [paramV12, paramV15, paramW, paramU, paramKappa, div_eq_inv_mul]
    · field_simp; ring
    · field_simp; ring
    · field_simp; rw [hN2]
  rw [paramV43, rotNormVec1_eq]
  change (1 / paramR43 α ε φ μ ξ) • _ = _
  rw [hvec]

private theorem paramV10_eq_smul_vec5 {α β ε φ μ ν ξ η : ℝ} (hφ : φ ≠ 0) :
    paramV10 α β ε φ μ ν ξ η =
      (1 / (paramR13 α ε φ ν η * paramN α ε φ)) •
        vec5 (-(paramKappa α ε φ * ν ^ 2 * α * β * ε) - η ^ 2 * β * φ)
          (-(paramN α ε φ * η * ξ))
          (paramKappa α ε φ * ν ^ 2 * α ^ 2 * ε + η ^ 2 * α * φ)
          (paramKappa α ε φ * ν ^ 2 * φ - η ^ 2 * α * ε)
          (-(paramN α ε φ * paramKappa α ε φ * μ * ν)) := by
  have hN : paramN α ε φ ≠ 0 := (paramN_pos hφ).ne'
  have hvec : (paramKappa α ε φ * ν) • paramV42 α β ε φ μ ν - η • paramV45 α β ε φ ξ η =
      (1 / paramN α ε φ) •
        vec5 (-(paramKappa α ε φ * ν ^ 2 * α * β * ε) - η ^ 2 * β * φ)
          (-(paramN α ε φ * η * ξ))
          (paramKappa α ε φ * ν ^ 2 * α ^ 2 * ε + η ^ 2 * α * φ)
          (paramKappa α ε φ * ν ^ 2 * φ - η ^ 2 * α * ε)
          (-(paramN α ε φ * paramKappa α ε φ * μ * ν)) := by
    ext i
    fin_cases i <;>
      simp [paramV42, paramV45, paramW, paramU, paramKappa, div_eq_inv_mul] <;>
      field_simp
  rw [paramV10, rotNormVec2_eq]
  change (1 / paramR13 α ε φ ν η) • _ = _
  rw [hvec, smul_smul, div_mul_div_comm, one_mul]

/-- Symbolic compatibility factorization (Eq. (24), `QLS6_cardinality_29.tex:405-408`) for
arbitrary parameters satisfying the five unit-circle identities and nonzero denominators. -/
theorem compatibility_factor_general (α β ε φ γ δ μ ν ξ η : ℝ)
    (hαβ : α ^ 2 + β ^ 2 = 1) (hεφ : ε ^ 2 + φ ^ 2 = 1)
    (hγδ : γ ^ 2 + δ ^ 2 = 1) (hμν : μ ^ 2 + ν ^ 2 = 1)
    (hξη : ξ ^ 2 + η ^ 2 = 1)
    (hφ : φ ≠ 0)
    (hr13 : paramR13 α ε φ ν η ≠ 0) (hr43 : paramR43 α ε φ μ ξ ≠ 0)
    (hρ20 : paramRho20 α β ε φ γ δ μ ν ξ η ≠ 0)
    (hρ30 : paramRho30 α β ε φ γ δ μ ν ξ η ≠ 0) :
    paramA1 α β ε φ γ δ μ ν ξ η * paramB2 α β ε φ γ δ μ ν ξ η -
      paramA2 α β ε φ γ δ μ ν ξ η * paramB1 α β ε φ γ δ μ ν ξ η =
      α * paramDelta α β ε φ γ δ μ ν ξ η /
        (φ ^ 2 * paramR13 α ε φ ν η * paramR43 α ε φ μ ξ *
          paramRho20 α β ε φ γ δ μ ν ξ η * paramRho30 α β ε φ γ δ μ ν ξ η) := by
  have hN : paramN α ε φ ≠ 0 := (paramN_pos hφ).ne'
  have hN2 : paramN α ε φ ^ 2 = φ ^ 2 + α ^ 2 * ε ^ 2 := paramN_sq
  have hr13_2 : paramR13 α ε φ ν η ^ 2 = η ^ 2 + (paramKappa α ε φ * ν) ^ 2 := paramR13_sq
  set N := paramN α ε φ
  set κ := paramKappa α ε φ
  set r₁₃ := paramR13 α ε φ ν η
  set r₄₃ := paramR43 α ε φ μ ξ
  set ρ₂₀ := paramRho20 α β ε φ γ δ μ ν ξ η
  set ρ₃₀ := paramRho30 α β ε φ γ δ μ ν ξ η
  have hQ : paramQ γ δ = vec5 0 δ 0 0 (-γ) := by
    ext i; fin_cases i <;> simp [paramQ]
  have hS : paramS ε φ = vec5 0 0 φ (-ε) 0 := by
    ext i; fin_cases i <;> simp [paramS]
  have hP : paramP γ δ = vec5 0 γ 0 0 δ := by
    ext i; fin_cases i <;> simp [paramP]
  have hR : paramR ε φ = vec5 0 0 ε φ 0 := by
    ext i; fin_cases i <;> simp [paramR]
  have hv10 : paramV10 α β ε φ μ ν ξ η =
      (1 / (r₁₃ * N)) •
        vec5 (-(κ * ν ^ 2 * α * β * ε) - η ^ 2 * β * φ)
          (-(N * η * ξ))
          (κ * ν ^ 2 * α ^ 2 * ε + η ^ 2 * α * φ)
          (κ * ν ^ 2 * φ - η ^ 2 * α * ε)
          (-(N * κ * μ * ν)) :=
    paramV10_eq_smul_vec5 hφ
  have hv13 : paramV13 α β ε φ μ ν ξ η =
      (1 / r₁₃) • vec5 0 (κ * ν * ξ) 0 ((N / φ) * ν * η) (-(η * μ)) :=
    paramV13_eq_smul_vec5 hφ
  have hv43 : paramV43 α β ε φ μ ν ξ η =
      (1 / r₄₃) • vec5 0 (-(κ * μ * η)) 0 ((N / φ) * μ * ξ) (ξ * ν) :=
    paramV43_eq_smul_vec5 hφ
  have hq : inner ℝ (paramV10 α β ε φ μ ν ξ η) (paramQ γ δ) =
      (-(δ * η * ξ) + γ * κ * μ * ν) / r₁₃ := by
    rw [hv10, hQ, real_inner_smul_left, inner_vec5]
    field_simp; ring
  have hs : inner ℝ (paramV10 α β ε φ μ ν ξ η) (paramS ε φ) =
      (α * η ^ 2 - β ^ 2 * ε * φ * κ * ν ^ 2) / (r₁₃ * N) := by
    rw [hv10, hS, real_inner_smul_left, inner_vec5]
    field_simp
    linear_combination α * η ^ 2 * hεφ + κ * ν ^ 2 * ε * φ * hαβ
  have hp : inner ℝ (paramV10 α β ε φ μ ν ξ η) (paramP γ δ) =
      (-(γ * η * ξ) - δ * κ * μ * ν) / r₁₃ := by
    rw [hv10, hP, real_inner_smul_left, inner_vec5]
    field_simp; ring
  have hr : inner ℝ (paramV10 α β ε φ μ ν ξ η) (paramR ε φ) =
      κ * ν ^ 2 * N / r₁₃ := by
    rw [hv10, hR, real_inner_smul_left, inner_vec5]
    field_simp
    rw [hN2]; ring
  have hρ20_eq :
      Real.sqrt (inner ℝ (paramV10 α β ε φ μ ν ξ η) (paramQ γ δ) ^ 2 +
        inner ℝ (paramV10 α β ε φ μ ν ξ η) (paramS ε φ) ^ 2) = ρ₂₀ := rfl
  have hρ30_eq :
      Real.sqrt (inner ℝ (paramV10 α β ε φ μ ν ξ η) (paramP γ δ) ^ 2 +
        inner ℝ (paramV10 α β ε φ μ ν ξ η) (paramR ε φ) ^ 2) = ρ₃₀ := rfl
  have ha1 : paramA1 α β ε φ γ δ μ ν ξ η =
      ((α * η ^ 2 - β ^ 2 * ε * φ * κ * ν ^ 2) / (r₁₃ * N) * (δ * κ * ν * ξ + γ * η * μ) -
        (-(δ * η * ξ) + γ * κ * μ * ν) / r₁₃ * (-(ε * (N / φ) * ν * η))) / (ρ₂₀ * r₁₃) := by
    rw [paramA1, paramV20, completionPair_fst_eq, hρ20_eq, hq, hs, real_inner_smul_left,
      inner_sub_left, real_inner_smul_left, real_inner_smul_left, hv13, hQ, hS,
      real_inner_smul_right, real_inner_smul_right, inner_vec5, inner_vec5]
    field_simp; ring
  have ha2 : paramA2 α β ε φ γ δ μ ν ξ η =
      ((α * η ^ 2 - β ^ 2 * ε * φ * κ * ν ^ 2) / (r₁₃ * N) *
          (-(δ * κ * μ * η) - γ * ξ * ν) -
        (-(δ * η * ξ) + γ * κ * μ * ν) / r₁₃ * (-(ε * (N / φ) * μ * ξ))) / (ρ₂₀ * r₄₃) := by
    rw [paramA2, paramV20, completionPair_fst_eq, hρ20_eq, hq, hs, real_inner_smul_left,
      inner_sub_left, real_inner_smul_left, real_inner_smul_left, hv43, hQ, hS,
      real_inner_smul_right, real_inner_smul_right, inner_vec5, inner_vec5]
    field_simp; ring
  have hb1 : paramB1 α β ε φ γ δ μ ν ξ η =
      (κ * ν ^ 2 * N / r₁₃ * (γ * κ * ν * ξ - δ * η * μ) -
        (-(γ * η * ξ) - δ * κ * μ * ν) / r₁₃ * (N * ν * η)) / (ρ₃₀ * r₁₃) := by
    rw [paramB1, paramV30, completionPair_fst_eq, hρ30_eq, hp, hr, real_inner_smul_left,
      inner_sub_left, real_inner_smul_left, real_inner_smul_left, hv13, hP, hR,
      real_inner_smul_right, real_inner_smul_right, inner_vec5, inner_vec5]
    field_simp; ring
  have hb2 : paramB2 α β ε φ γ δ μ ν ξ η =
      (κ * ν ^ 2 * N / r₁₃ * (-(γ * κ * μ * η) + δ * ξ * ν) -
        (-(γ * η * ξ) - δ * κ * μ * ν) / r₁₃ * (N * μ * ξ)) / (ρ₃₀ * r₄₃) := by
    rw [paramB2, paramV30, completionPair_fst_eq, hρ30_eq, hp, hr, real_inner_smul_left,
      inner_sub_left, real_inner_smul_left, real_inner_smul_left, hv43, hP, hR,
      real_inner_smul_right, real_inner_smul_right, inner_vec5, inner_vec5]
    field_simp; ring
  rw [ha1, ha2, hb1, hb2, paramDelta]
  field_simp
  rw [hr13_2, hN2]
  simp only [κ, paramKappa]
  field_simp
  have hβ2 : β ^ 2 = 1 - α ^ 2 := by linarith
  have hε2 : ε ^ 2 = 1 - φ ^ 2 := by linarith
  have hδ2 : δ ^ 2 = 1 - γ ^ 2 := by linarith
  have hν2 : ν ^ 2 = 1 - μ ^ 2 := by linarith
  have hη2 : η ^ 2 = 1 - ξ ^ 2 := by linarith
  have hpow : ∀ {x y : ℝ}, x ^ 2 = y →
      x ^ 3 = x * y ∧ x ^ 4 = y ^ 2 ∧ x ^ 5 = x * y ^ 2 ∧ x ^ 6 = y ^ 3 := fun {x y} h ↦
    ⟨by linear_combination x * h, by linear_combination (x ^ 2 + y) * h,
     by linear_combination (x ^ 3 + x * y) * h,
     by linear_combination (x ^ 4 + x ^ 2 * y + y ^ 2) * h⟩
  ring_nf
  rw [hβ2, hε2, hδ2, hν2, hη2,
    (hpow hε2).1, (hpow hν2).1, (hpow hη2).1,
    (hpow hε2).2.1, (hpow hν2).2.1, (hpow hη2).2.1,
    (hpow hε2).2.2.1, (hpow hν2).2.2.1, (hpow hη2).2.2.1,
    (hpow hε2).2.2.2, (hpow hν2).2.2.2]
  ring

private theorem paramN_inst : paramN alphaParam epsParam phiParam = NConst := by
  rw [paramN, NConst_def]

private theorem paramKappa_inst : paramKappa alphaParam epsParam phiParam = kappaParam := by
  rw [paramKappa, kappaParam_def]

private theorem paramP_inst : paramP gammaParam deltaParam = PVec := by
  rw [paramP, PVec_eq_vec5]; ext i; fin_cases i <;> simp

private theorem paramQ_inst : paramQ gammaParam deltaParam = QVec := by
  rw [paramQ, QVec_eq_vec5]; ext i; fin_cases i <;> simp

private theorem paramR_inst : paramR epsParam phiParam = RVec := by
  rw [paramR, RVec_eq_vec5]; ext i; fin_cases i <;> simp

private theorem paramS_inst : paramS epsParam phiParam = SVec := by
  rw [paramS, SVec_eq_vec5]; ext i; fin_cases i <;> simp

private theorem paramU_inst : paramU alphaParam betaParam epsParam phiParam = UVec := by
  rw [paramU, paramN_inst, UVec_eq_smul_vec5]; ext i; fin_cases i <;> simp [div_eq_inv_mul]

private theorem paramW_inst : paramW alphaParam betaParam epsParam phiParam = WVec := by
  rw [paramW, paramN_inst, WVec_eq_smul_vec5]; ext i; fin_cases i <;> simp [div_eq_inv_mul]

private theorem paramV12_inst :
    paramV12 alphaParam betaParam epsParam phiParam muParam nuParam = v12 := by
  rw [paramV12, paramW_inst, v12_def]

private theorem paramV42_inst :
    paramV42 alphaParam betaParam epsParam phiParam muParam nuParam = v42 := by
  rw [paramV42, paramW_inst, v42_def]

private theorem paramV15_inst :
    paramV15 alphaParam betaParam epsParam phiParam xiParam etaParam = v15 := by
  rw [paramV15, paramU_inst, v15_def]

private theorem paramV45_inst :
    paramV45 alphaParam betaParam epsParam phiParam xiParam etaParam = v45 := by
  rw [paramV45, paramU_inst, v45_def]

private theorem paramR13_inst : paramR13 alphaParam epsParam phiParam nuParam etaParam = r13 := by
  rw [paramR13, paramKappa_inst, r13_def]

private theorem paramR43_inst : paramR43 alphaParam epsParam phiParam muParam xiParam = r43 := by
  rw [paramR43, paramKappa_inst, r43_def]

private theorem paramV13_inst :
    paramV13 alphaParam betaParam epsParam phiParam muParam nuParam xiParam etaParam = v13 := by
  rw [paramV13, paramKappa_inst, paramV42_inst, paramV45_inst]; rfl

private theorem paramV10_inst :
    paramV10 alphaParam betaParam epsParam phiParam muParam nuParam xiParam etaParam = v10 := by
  rw [paramV10, paramKappa_inst, paramV42_inst, paramV45_inst]; rfl

private theorem paramV43_inst :
    paramV43 alphaParam betaParam epsParam phiParam muParam nuParam xiParam etaParam = v43 := by
  rw [paramV43, paramKappa_inst, paramV12_inst, paramV15_inst]; rfl

private theorem paramRho20_inst :
    paramRho20 alphaParam betaParam epsParam phiParam gammaParam deltaParam
      muParam nuParam xiParam etaParam = rho20 := by
  rw [paramRho20, paramV10_inst, paramQ_inst, paramS_inst, rho20_def, qVal_def, sVal_def]

private theorem paramRho30_inst :
    paramRho30 alphaParam betaParam epsParam phiParam gammaParam deltaParam
      muParam nuParam xiParam etaParam = rho30 := by
  rw [paramRho30, paramV10_inst, paramP_inst, paramR_inst, rho30_def, pVal_def, rVal_def]

private theorem paramV20_inst :
    paramV20 alphaParam betaParam epsParam phiParam gammaParam deltaParam
      muParam nuParam xiParam etaParam = v20 := by
  rw [paramV20, paramV10_inst, paramQ_inst, paramS_inst, v20_def]

private theorem paramV30_inst :
    paramV30 alphaParam betaParam epsParam phiParam gammaParam deltaParam
      muParam nuParam xiParam etaParam = v30 := by
  rw [paramV30, paramV10_inst, paramP_inst, paramR_inst, v30_def]

private theorem paramA1_inst :
    paramA1 alphaParam betaParam epsParam phiParam gammaParam deltaParam
      muParam nuParam xiParam etaParam = a1 := by
  rw [paramA1, paramV20_inst, paramV13_inst, a1_def]

private theorem paramA2_inst :
    paramA2 alphaParam betaParam epsParam phiParam gammaParam deltaParam
      muParam nuParam xiParam etaParam = a2 := by
  rw [paramA2, paramV20_inst, paramV43_inst, a2_def]

private theorem paramB1_inst :
    paramB1 alphaParam betaParam epsParam phiParam gammaParam deltaParam
      muParam nuParam xiParam etaParam = b1 := by
  rw [paramB1, paramV30_inst, paramV13_inst, b1_def]

private theorem paramB2_inst :
    paramB2 alphaParam betaParam epsParam phiParam gammaParam deltaParam
      muParam nuParam xiParam etaParam = b2 := by
  rw [paramB2, paramV30_inst, paramV43_inst, b2_def]

private theorem paramDelta_inst :
    paramDelta alphaParam betaParam epsParam phiParam gammaParam deltaParam
      muParam nuParam xiParam etaParam = DeltaConst := by
  rw [paramDelta, DeltaConst_def]

theorem DeltaConst_eq_zero : DeltaConst = 0 := by
  rw [DeltaConst_def, alphaParam_eq, betaParam_eq, epsParam_eq, phiParam_eq,
    gammaParam_eq, deltaParam_eq, muParam_eq, nuParam_eq, xiParam_eq, etaParam_eq]
  norm_num

theorem compatibility_factor :
    a1 * b2 - a2 * b1 = alphaParam * DeltaConst / (phiParam ^ 2 * r13 * r43 * rho20 * rho30) := by
  have hphi : phiParam ≠ 0 := by rw [phiParam_eq]; norm_num
  have hgen := compatibility_factor_general alphaParam betaParam epsParam phiParam gammaParam
    deltaParam muParam nuParam xiParam etaParam
    alpha_sq_add_beta_sq eps_sq_add_phi_sq gamma_sq_add_delta_sq mu_sq_add_nu_sq
    xi_sq_add_eta_sq hphi
    (paramR13_inst.symm ▸ r13_ne_zero)
    (paramR43_inst.symm ▸ r43_ne_zero)
    (paramRho20_inst.symm ▸ rho20_ne_zero)
    (paramRho30_inst.symm ▸ rho30_ne_zero)
  simpa only [paramA1_inst, paramA2_inst, paramB1_inst, paramB2_inst, paramDelta_inst,
    paramR13_inst, paramR43_inst, paramRho20_inst, paramRho30_inst] using hgen

theorem compatibility_eq_zero : a1 * b2 - a2 * b1 = 0 := by
  rw [compatibility_factor, DeltaConst_eq_zero, mul_zero, zero_div]

/-- Normalizing radius `r₅₀ = √(a₁² + a₂²)` for row 5. -/
@[nolint defsWithUnderscore]
noncomputable def r50 : ℝ := Real.sqrt (a1 ^ 2 + a2 ^ 2)

theorem r50_def : r50 = Real.sqrt (a1 ^ 2 + a2 ^ 2) := by rfl

theorem a1_sq_add_a2_sq : a1 ^ 2 + a2 ^ 2 = 21025 / 398129 := by
  have hr13 : r13 ≠ 0 := r13_ne_zero
  have hr43 : r43 ≠ 0 := r43_ne_zero
  have hrho20 : rho20 ≠ 0 := rho20_ne_zero
  have hr13_sq : r13 ^ 2 = 71337841 / 515063025 := r13_sq
  have hr43_sq : r43 ^ 2 = 57330576 / 57229225 := r43_sq
  have hrho20_sq : rho20 ^ 2 = 430163466496 / (5451085111980625 * r13 ^ 2) := rho20_sq
  have hs481 : Real.sqrt 481 ^ 2 = 481 := Real.sq_sqrt (by norm_num)
  have hsimp : a1 ^ 2 + a2 ^ 2 =
      ((364108340464 ^ 2 * Real.sqrt 481 ^ 2) * r43 ^ 2 +
        (1023157595136 ^ 2 * Real.sqrt 481 ^ 2) * r13 ^ 2) /
      (15201790166220125 ^ 2 * (r13 ^ 2) ^ 2 * r43 ^ 2 * rho20 ^ 2) := by
    rw [a1_eq, a2_eq]; field_simp
  rw [hsimp, hs481, hrho20_sq, hr13_sq, hr43_sq]
  norm_num

theorem r50_sq : r50 ^ 2 = 21025 / 398129 := by
  rw [r50_def, a1_sq_add_a2_sq, Real.sq_sqrt (by norm_num)]

theorem r50_pos : 0 < r50 := by rw [r50_def, a1_sq_add_a2_sq]; positivity
theorem r50_ne_zero : r50 ≠ 0 := r50_pos.ne'

/-- Row-5 completion first vector `v₅₀ = (a₂ v₁₃ - a₁ v₄₃) / r₅₀`. -/
@[nolint defsWithUnderscore]
noncomputable def v50 : EuclideanSpace ℝ (Fin 5) := rotNormVec2 a1 a2 v13 v43

/-- Row-5 completion second vector `v₅₁ = (a₁ v₁₃ + a₂ v₄₃) / r₅₀`. -/
@[nolint defsWithUnderscore]
noncomputable def v51 : EuclideanSpace ℝ (Fin 5) := rotNormVec1 a1 a2 v13 v43

theorem v50_def : v50 = (1 / r50) • (a2 • v13 - a1 • v43) := rotNormVec2_eq a1 a2 v13 v43
theorem v51_def : v51 = (1 / r50) • (a1 • v13 + a2 • v43) := rotNormVec1_eq a1 a2 v13 v43

theorem v50_v51_orthonormal : Orthonormal ℝ (pairVec v50 v51) := by
  have hpos : 0 < a1 ^ 2 + a2 ^ 2 := by rw [a1_sq_add_a2_sq]; norm_num
  have horth := rotNormPair_orthonormal hpos norm_v13 norm_v43 inner_v13_v43
  rw [orthonormal_pair_iff] at horth ⊢
  rcases horth with ⟨h1, h2, h12⟩
  exact ⟨h2, h1, by rw [real_inner_comm]; exact h12⟩

theorem norm_v50 : ‖v50‖ = 1 := (orthonormal_pair_iff.mp v50_v51_orthonormal).1
theorem norm_v51 : ‖v51‖ = 1 := (orthonormal_pair_iff.mp v50_v51_orthonormal).2.1
theorem inner_v50_v51 : inner ℝ v50 v51 = 0 := (orthonormal_pair_iff.mp v50_v51_orthonormal).2.2

theorem inner_v20_v50 : inner ℝ v20 v50 = 0 := by
  have h1 : inner ℝ v13 v20 = a1 := by rw [real_inner_comm]; exact a1_def.symm
  have h2 : inner ℝ v43 v20 = a2 := by rw [real_inner_comm]; exact a2_def.symm
  rw [real_inner_comm, v50, rotNormVec2_inner_left, h1, h2]
  ring

theorem inner_v30_v50 : inner ℝ v30 v50 = 0 := by
  have h1 : inner ℝ v13 v30 = b1 := by rw [real_inner_comm]; exact b1_def.symm
  have h2 : inner ℝ v43 v30 = b2 := by rw [real_inner_comm]; exact b2_def.symm
  rw [real_inner_comm, v50, rotNormVec2_inner_left, h1, h2]
  have hc : a2 * b1 - a1 * b2 = 0 := by linarith [compatibility_eq_zero]
  rw [hc, zero_div]

/-! ### Off-diagonal array `V₂₉` -/

/-- Off-diagonal entry `(i, j)` (`i ≠ j`) of the order-six array `V₂₉` in `ℝ⁵`. -/
@[nolint defsWithUnderscore]
noncomputable def V29Entry (i j : Fin 6) (hij : i ≠ j) : EuclideanSpace ℝ (Fin 5) :=
  match i, j with
  | 0, 0 => absurd rfl hij
  | 0, 1 => stdBasis 0
  | 0, 2 => stdBasis 1
  | 0, 3 => stdBasis 2
  | 0, 4 => stdBasis 3
  | 0, 5 => stdBasis 4
  | 1, 0 => v10
  | 1, 1 => absurd rfl hij
  | 1, 2 => v12
  | 1, 3 => v13
  | 1, 4 => YVec
  | 1, 5 => v15
  | 2, 0 => v20
  | 2, 1 => v21
  | 2, 2 => absurd rfl hij
  | 2, 3 => stdBasis 0
  | 2, 4 => PVec
  | 2, 5 => RVec
  | 3, 0 => v30
  | 3, 1 => v31
  | 3, 2 => UVec
  | 3, 3 => absurd rfl hij
  | 3, 4 => QVec
  | 3, 5 => HVec
  | 4, 0 => v40
  | 4, 1 => v41
  | 4, 2 => v42
  | 4, 3 => v43
  | 4, 4 => absurd rfl hij
  | 4, 5 => v45
  | 5, 0 => v50
  | 5, 1 => v51
  | 5, 2 => YVec
  | 5, 3 => v53
  | 5, 4 => ZVec
  | 5, 5 => absurd rfl hij

@[simp] theorem V29Entry_0_1 (h : (0 : Fin 6) ≠ 1) : V29Entry 0 1 h = stdBasis 0 := by rfl
@[simp] theorem V29Entry_0_2 (h : (0 : Fin 6) ≠ 2) : V29Entry 0 2 h = stdBasis 1 := by rfl
@[simp] theorem V29Entry_0_3 (h : (0 : Fin 6) ≠ 3) : V29Entry 0 3 h = stdBasis 2 := by rfl
@[simp] theorem V29Entry_0_4 (h : (0 : Fin 6) ≠ 4) : V29Entry 0 4 h = stdBasis 3 := by rfl
@[simp] theorem V29Entry_0_5 (h : (0 : Fin 6) ≠ 5) : V29Entry 0 5 h = stdBasis 4 := by rfl

@[simp] theorem V29Entry_1_0 (h : (1 : Fin 6) ≠ 0) : V29Entry 1 0 h = v10 := by rfl
@[simp] theorem V29Entry_1_2 (h : (1 : Fin 6) ≠ 2) : V29Entry 1 2 h = v12 := by rfl
@[simp] theorem V29Entry_1_3 (h : (1 : Fin 6) ≠ 3) : V29Entry 1 3 h = v13 := by rfl
@[simp] theorem V29Entry_1_4 (h : (1 : Fin 6) ≠ 4) : V29Entry 1 4 h = YVec := by rfl
@[simp] theorem V29Entry_1_5 (h : (1 : Fin 6) ≠ 5) : V29Entry 1 5 h = v15 := by rfl

@[simp] theorem V29Entry_2_0 (h : (2 : Fin 6) ≠ 0) : V29Entry 2 0 h = v20 := by rfl
@[simp] theorem V29Entry_2_1 (h : (2 : Fin 6) ≠ 1) : V29Entry 2 1 h = v21 := by rfl
@[simp] theorem V29Entry_2_3 (h : (2 : Fin 6) ≠ 3) : V29Entry 2 3 h = stdBasis 0 := by rfl
@[simp] theorem V29Entry_2_4 (h : (2 : Fin 6) ≠ 4) : V29Entry 2 4 h = PVec := by rfl
@[simp] theorem V29Entry_2_5 (h : (2 : Fin 6) ≠ 5) : V29Entry 2 5 h = RVec := by rfl

@[simp] theorem V29Entry_3_0 (h : (3 : Fin 6) ≠ 0) : V29Entry 3 0 h = v30 := by rfl
@[simp] theorem V29Entry_3_1 (h : (3 : Fin 6) ≠ 1) : V29Entry 3 1 h = v31 := by rfl
@[simp] theorem V29Entry_3_2 (h : (3 : Fin 6) ≠ 2) : V29Entry 3 2 h = UVec := by rfl
@[simp] theorem V29Entry_3_4 (h : (3 : Fin 6) ≠ 4) : V29Entry 3 4 h = QVec := by rfl
@[simp] theorem V29Entry_3_5 (h : (3 : Fin 6) ≠ 5) : V29Entry 3 5 h = HVec := by rfl

@[simp] theorem V29Entry_4_0 (h : (4 : Fin 6) ≠ 0) : V29Entry 4 0 h = v40 := by rfl
@[simp] theorem V29Entry_4_1 (h : (4 : Fin 6) ≠ 1) : V29Entry 4 1 h = v41 := by rfl
@[simp] theorem V29Entry_4_2 (h : (4 : Fin 6) ≠ 2) : V29Entry 4 2 h = v42 := by rfl
@[simp] theorem V29Entry_4_3 (h : (4 : Fin 6) ≠ 3) : V29Entry 4 3 h = v43 := by rfl
@[simp] theorem V29Entry_4_5 (h : (4 : Fin 6) ≠ 5) : V29Entry 4 5 h = v45 := by rfl

@[simp] theorem V29Entry_5_0 (h : (5 : Fin 6) ≠ 0) : V29Entry 5 0 h = v50 := by rfl
@[simp] theorem V29Entry_5_1 (h : (5 : Fin 6) ≠ 1) : V29Entry 5 1 h = v51 := by rfl
@[simp] theorem V29Entry_5_2 (h : (5 : Fin 6) ≠ 2) : V29Entry 5 2 h = YVec := by rfl
@[simp] theorem V29Entry_5_3 (h : (5 : Fin 6) ≠ 3) : V29Entry 5 3 h = v53 := by rfl
@[simp] theorem V29Entry_5_4 (h : (5 : Fin 6) ≠ 4) : V29Entry 5 4 h = ZVec := by rfl

end Papers.arxiv_2608_12607
