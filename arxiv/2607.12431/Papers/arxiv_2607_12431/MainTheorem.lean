module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dian Jin, "Local Maxima of the Entrywise
   $\ell_4$ Norm on the Orthogonal Group", arXiv:2607.12431 (v2),
   https://arxiv.org/abs/2607.12431. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2607_12431.Calculus
public import Papers.arxiv_2607_12431.Pivot
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Complete Local-Maximum Classification and Edge-Case Checks for $\ell_4^4$ on $\mathrm{O}(r)$

This module assembles the complete local-maximum classification for the entrywise fourth-power
objective $f_r(Q) = \sum_{i,j=1}^r q_{ij}^4$ on the real orthogonal group $\mathrm{O}(r)$,
together with the explicit rank-two ascent certificates and the Section 7 edge-case and
non-vacuity checks, formalized under standard Lean axioms.

## Main declarations

* `isLocalMaxOn_l4FourthPower_iff_isSignedPermutation`,
  `isStrictLocalMaxOn_l4FourthPower_iff_isSignedPermutation`: the signed permutation matrices are
  precisely the (strict) local maximizers of $f_r$ on $\mathrm{O}(r)$.
* `escapingDirection_secondDeriv_pos`, `escapingDirection_iteratedDeriv_two_pos`,
  `escapingDirection_strict_ascent`, `complete_local_maximum_classification`: the full
  three-part classification combining global optimality, strict local maximality of signed
  permutations, and strict positive curvature and local strict ascent along `escapingDirection Q`
  for every non-permutation stationary orthogonal matrix.
* `fin_one_classification`: verification of the $r = 1$ case ($\mathrm{O}(1) = \{1, -1\}$, value
  $1$, no non-permutation stationary points).
* `rot2`, `exists_signedPerm_mul_rot2_of_mem_orthogonalGroup`, `isLocalMaxOn_rot2_iff`,
  `rot2_pi_div_four_ascent`: direct $r = 2$ planar-rotation characterization $f_2(R_\theta) =
  2(\cos^4\theta + \sin^4\theta)$, local maxima at $\theta \in (\pi/2)\mathbb{Z}$, and the
  $45^\circ$ ascent witness.
* `normalizedHadamard`, `normalizedHadamard_mem_orthogonalGroup`,
  `normalizedHadamard_isStationary`, `normalizedHadamard_riemannianHessian`,
  `normalizedHadamard_not_isLocalMaxOn`: normalized real Hadamard points $Q = r^{-1/2} H$ for
  $r > 1$, with $\mathcal{H}_Q(\Omega) = 4/r > 0$.
* `hadamard2`, `hadamard4`, `peelWitness3`, `pairwiseStableWitness8`: concrete intended-domain
  witnesses inhabiting the $m \ge 1/3$ regime ($r = 2$), the $m \le 1/3$ regime ($r = 4$),
  singleton block peeling with zero entries ($r = 3$), and pairwise Givens-stable yet
  mixed-direction-unstable stationary points ($r = 8$).

## Source correspondence

* Section 1 (Table) and Section 3 (Theorem 1): `complete_local_maximum_classification`,
  `isLocalMaxOn_l4FourthPower_iff_isSignedPermutation`, `escapingDirection_strict_ascent`.
* Section 7(a): `fin_one_classification`.
* Section 7(b): `rot2`, `exists_signedPerm_mul_rot2_of_mem_orthogonalGroup`,
  `isSignedPermutation_rot2_iff`, `isLocalMaxOn_rot2_iff`, `rot2_pi_div_four_ascent`.
* Section 7(f): `normalizedHadamard` and its orthogonality, stationarity, and Hessian lemmas.
* Sections 6.2–6.3 and 7(c)–(g): `hadamard2`, `hadamard4`, `peelWitness3`,
  `pairwiseStableWitness8`.
-/

@[expose] public section

namespace Papers.arxiv_2607_12431

open scoped Matrix Kronecker

/-! ### Complete local-maximum classification -/

/-- For any orthogonal matrix $Q \in \mathrm{O}(r)$, $Q$ is a local maximizer of `l4FourthPower`
on $\mathrm{O}(r)$ if and only if $Q$ is a signed permutation matrix. -/
theorem isLocalMaxOn_l4FourthPower_iff_isSignedPermutation {r : ℕ}
    {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) :
    IsLocalMaxOn l4FourthPower (Matrix.orthogonalGroup (Fin r) ℝ) Q ↔
      IsSignedPermutation Q := by
  constructor
  · intro hmax
    by_contra hnot
    have hstat : IsStationary Q := isLocalMaxOn_imp_isStationary hQ hmax
    have hA : (stationarityMatrix Q).IsSymm := (isStationary_iff_isSymm Q).mp hstat
    obtain ⟨Ω, hΩ, _, _, hH⟩ :=
      exists_escaping_direction_of_not_isSignedPermutation hQ hA hnot
    exact not_isLocalMaxOn_of_isStationary_of_riemannianHessian_pos hQ hstat hΩ hH hmax
  · intro hsp
    exact (isStrictLocalMaxOn_l4FourthPower_of_isSignedPermutation hsp).isLocalMaxOn

/-- A matrix $Q$ is a strict local maximizer of `l4FourthPower` on $\mathrm{O}(r)$ if and only if
$Q$ is a signed permutation matrix. -/
theorem isStrictLocalMaxOn_l4FourthPower_iff_isSignedPermutation {r : ℕ}
    (Q : Matrix (Fin r) (Fin r) ℝ) :
    IsStrictLocalMaxOn l4FourthPower (Matrix.orthogonalGroup (Fin r) ℝ) Q ↔
      IsSignedPermutation Q := by
  constructor
  · intro h
    exact (isLocalMaxOn_l4FourthPower_iff_isSignedPermutation h.1).mp h.isLocalMaxOn
  · exact isStrictLocalMaxOn_l4FourthPower_of_isSignedPermutation

/-- At any non-signed-permutation stationary matrix $Q \in \mathrm{O}(r)$, the second derivative of
$t \mapsto f_r(Q \exp(t \Omega))$ at $t = 0$ along $\Omega = \mathrm{escapingDirection}(Q)$ is
strictly positive. -/
theorem escapingDirection_secondDeriv_pos {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) (hstat : IsStationary Q)
    (hnot : ¬ IsSignedPermutation Q) :
    0 < deriv (deriv (fun t : ℝ ↦
      l4FourthPower (Q * NormedSpace.exp (t • escapingDirection Q)))) 0 := by
  have hA : (stationarityMatrix Q).IsSymm := (isStationary_iff_isSymm Q).mp hstat
  have hH : 0 < riemannianHessian Q (escapingDirection Q) :=
    riemannianHessian_escapingDirection_pos hQ hA hnot
  rw [secondDeriv_l4FourthPower_curve_zero hstat (isSkewSymm_escapingDirection Q)]
  linarith

/-- Iterated second derivative form of `escapingDirection_secondDeriv_pos`. -/
theorem escapingDirection_iteratedDeriv_two_pos {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) (hstat : IsStationary Q)
    (hnot : ¬ IsSignedPermutation Q) :
    0 < iteratedDeriv 2 (fun t : ℝ ↦
      l4FourthPower (Q * NormedSpace.exp (t • escapingDirection Q))) 0 := by
  rw [iteratedDeriv_eq_iterate]
  exact escapingDirection_secondDeriv_pos hQ hstat hnot

/-- At any non-signed-permutation stationary matrix $Q \in \mathrm{O}(r)$, the exponential curve
along $\Omega = \mathrm{escapingDirection}(Q)$ remains in $\mathrm{O}(r)$ and strictly increases
`l4FourthPower` for all sufficiently small nonzero $t$. -/
theorem escapingDirection_strict_ascent {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) (hstat : IsStationary Q)
    (hnot : ¬ IsSignedPermutation Q) :
    ∃ δ > 0, ∀ t : ℝ, t ≠ 0 → |t| < δ →
      Q * NormedSpace.exp (t • escapingDirection Q) ∈ Matrix.orthogonalGroup (Fin r) ℝ ∧
        l4FourthPower Q < l4FourthPower (Q * NormedSpace.exp (t • escapingDirection Q)) := by
  have hA : (stationarityMatrix Q).IsSymm := (isStationary_iff_isSymm Q).mp hstat
  have hH : 0 < riemannianHessian Q (escapingDirection Q) :=
    riemannianHessian_escapingDirection_pos hQ hA hnot
  obtain ⟨δ, hδpos, hgt⟩ := exists_pos_nhds_l4FourthPower_curve_gt_of_riemannianHessian_pos
    hstat (isSkewSymm_escapingDirection Q) hH
  refine ⟨δ, hδpos, fun t ht0 htδ ↦ ?_⟩
  exact ⟨mul_exp_smul_mem_orthogonalGroup hQ (isSkewSymm_escapingDirection Q) t,
    hgt t ht0 htδ⟩

/-- Complete local-maximum classification for the entrywise fourth-power objective $f_r$ on
$\mathrm{O}(r)$ (holding for every $r : \mathbb{N}$, generalizing $r \ge 1$):
(i) $f_r(Q) \le r$, with equality iff $Q$ is a signed permutation;
(ii) every signed permutation is a strict local maximizer on $\mathrm{O}(r)$;
(iii) every non-signed-permutation stationary point admits the explicit nonzero rank-two
skew-symmetric direction `escapingDirection Q` with strictly positive second variation at $t = 0$
and strict local ascent along the feasible curve $t \mapsto Q \exp(t \Omega)$;
and consequently the signed permutations are exactly the local maximizers of $f_r$ on
$\mathrm{O}(r)$. -/
theorem complete_local_maximum_classification (r : ℕ) :
    (∀ Q ∈ Matrix.orthogonalGroup (Fin r) ℝ,
      l4FourthPower Q ≤ r ∧ (l4FourthPower Q = r ↔ IsSignedPermutation Q)) ∧
    (∀ Q : Matrix (Fin r) (Fin r) ℝ, IsSignedPermutation Q →
      IsStrictLocalMaxOn l4FourthPower (Matrix.orthogonalGroup (Fin r) ℝ) Q) ∧
    (∀ Q ∈ Matrix.orthogonalGroup (Fin r) ℝ, IsStationary Q → ¬ IsSignedPermutation Q →
      IsSkewSymm (escapingDirection Q) ∧
        escapingDirection Q ≠ 0 ∧
        (escapingDirection Q).rank = 2 ∧
        0 < iteratedDeriv 2 (fun t : ℝ ↦
          l4FourthPower (Q * NormedSpace.exp (t • escapingDirection Q))) 0 ∧
        (∃ δ > 0, ∀ t : ℝ, t ≠ 0 → |t| < δ →
          Q * NormedSpace.exp (t • escapingDirection Q) ∈ Matrix.orthogonalGroup (Fin r) ℝ ∧
            l4FourthPower Q < l4FourthPower (Q * NormedSpace.exp (t • escapingDirection Q)))) ∧
    (∀ Q ∈ Matrix.orthogonalGroup (Fin r) ℝ,
      IsLocalMaxOn l4FourthPower (Matrix.orthogonalGroup (Fin r) ℝ) Q ↔
        IsSignedPermutation Q) := by
  refine ⟨fun Q hQ ↦ ⟨l4FourthPower_le_card hQ, l4FourthPower_eq_card_iff hQ⟩,
    fun _ hQ ↦ isStrictLocalMaxOn_l4FourthPower_of_isSignedPermutation hQ,
    fun Q hQ hstat hnot ↦ ?_, fun _ hQ ↦ isLocalMaxOn_l4FourthPower_iff_isSignedPermutation hQ⟩
  exact ⟨isSkewSymm_escapingDirection Q, escapingDirection_ne_zero hQ hnot,
    rank_escapingDirection_eq_two hQ hnot,
    escapingDirection_iteratedDeriv_two_pos hQ hstat hnot,
    escapingDirection_strict_ascent hQ hstat hnot⟩

/-! ### Section 7(a): Dimension $r = 1$ -/

/-- Direct check for $r = 1$: $\mathrm{O}(1)$ consists of the two distinct points $1$ and $-1$,
both of which are signed permutations, stationary, strict local maximizers, and attain objective
value $1$, leaving no non-permutation stationary points. -/
theorem fin_one_classification :
    (1 : Matrix (Fin 1) (Fin 1) ℝ) ≠ -1 ∧
    (1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ Matrix.orthogonalGroup (Fin 1) ℝ ∧
    (-1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ Matrix.orthogonalGroup (Fin 1) ℝ ∧
    ∀ Q ∈ Matrix.orthogonalGroup (Fin 1) ℝ,
      (Q = 1 ∨ Q = -1) ∧ IsSignedPermutation Q ∧ IsStationary Q ∧
        l4FourthPower Q = 1 ∧
        IsStrictLocalMaxOn l4FourthPower (Matrix.orthogonalGroup (Fin 1) ℝ) Q := by
  refine ⟨?_, ?_, ?_, fun Q hQ ↦ ?_⟩
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) h
    norm_num at h00
  · exact mem_orthogonalGroup_fin_one_iff.mpr (Or.inl rfl)
  · exact mem_orthogonalGroup_fin_one_iff.mpr (Or.inr rfl)
  · have hsp : IsSignedPermutation Q := isSignedPermutation_of_mem_orthogonalGroup_fin_one hQ
    have hmax := isStrictLocalMaxOn_l4FourthPower_of_isSignedPermutation hsp
    have hval : l4FourthPower Q = 1 := by
      simpa using l4FourthPower_of_isSignedPermutation hsp
    exact ⟨mem_orthogonalGroup_fin_one_iff.mp hQ, hsp,
      isLocalMaxOn_imp_isStationary hQ hmax.isLocalMaxOn, hval, hmax⟩

/-! ### Section 7(b): Dimension $r = 2$ planar rotations -/

/-- Planar rotation matrix $R_\theta \in \mathrm{O}(2)$ with first column $(\cos\theta, \sin\theta)$
and second column $(-\sin\theta, \cos\theta)$. -/
noncomputable def rot2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.cos θ
    | 0, 1 => -Real.sin θ
    | 1, 0 => Real.sin θ
    | 1, 1 => Real.cos θ

/-- Unfolding identity for `rot2`. -/
theorem rot2_def (θ : ℝ) :
    rot2 θ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => Real.cos θ
      | 0, 1 => -Real.sin θ
      | 1, 0 => Real.sin θ
      | 1, 1 => Real.cos θ :=
  rfl

/-- Top-left entry of `rot2 θ`. -/
@[simp, grind =]
theorem rot2_apply_zero_zero (θ : ℝ) : rot2 θ 0 0 = Real.cos θ :=
  rfl

/-- Top-right entry of `rot2 θ`. -/
@[simp, grind =]
theorem rot2_apply_zero_one (θ : ℝ) : rot2 θ 0 1 = -Real.sin θ :=
  rfl

/-- Bottom-left entry of `rot2 θ`. -/
@[simp, grind =]
theorem rot2_apply_one_zero (θ : ℝ) : rot2 θ 1 0 = Real.sin θ :=
  rfl

/-- Bottom-right entry of `rot2 θ`. -/
@[simp, grind =]
theorem rot2_apply_one_one (θ : ℝ) : rot2 θ 1 1 = Real.cos θ :=
  rfl

/-- The planar rotation `rot2 θ` coincides with the Givens rotation `givensRot 0 1 θ`. -/
theorem rot2_eq_givensRot (θ : ℝ) : rot2 θ = givensRot (0 : Fin 2) 1 θ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot2]

/-- Every planar rotation `rot2 θ` belongs to $\mathrm{O}(2)$. -/
theorem rot2_mem_orthogonalGroup (θ : ℝ) :
    rot2 θ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [rot2_eq_givensRot]
  exact givensRot_mem_orthogonalGroup (by decide : (0 : Fin 2) ≠ 1) θ

/-- Explicit fourth-power objective value $f_2(R_\theta) = 2(\cos^4\theta + \sin^4\theta)$. -/
theorem l4FourthPower_rot2 (θ : ℝ) :
    l4FourthPower (rot2 θ) = 2 * (Real.cos θ ^ 4 + Real.sin θ ^ 4) := by
  rw [l4FourthPower_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [rot2_apply_zero_zero, rot2_apply_zero_one, rot2_apply_one_zero, rot2_apply_one_one]
  ring

private theorem exists_cos_sin_eq_of_sq_add_sq_eq_one {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = x ∧ Real.sin θ = y := by
  have hx1 : -1 ≤ x := by nlinarith [sq_nonneg y]
  have hx2 : x ≤ 1 := by nlinarith [sq_nonneg y]
  have hy2 : 1 - x ^ 2 = y ^ 2 := by linarith
  by_cases hy : 0 ≤ y
  · refine ⟨Real.arccos x, Real.cos_arccos hx1 hx2, ?_⟩
    rw [Real.sin_arccos, hy2, Real.sqrt_sq hy]
  · refine ⟨-Real.arccos x, ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos hx1 hx2]
    · rw [Real.sin_neg, Real.sin_arccos, hy2, Real.sqrt_sq_eq_abs,
        abs_of_neg (lt_of_not_ge hy), neg_neg]

/-- Up to left multiplication by a signed permutation matrix, every $Q \in \mathrm{O}(2)$ is a
planar rotation `rot2 θ`, and hence has objective $f_2(Q) = 2(\cos^4\theta + \sin^4\theta)$. -/
theorem exists_signedPerm_mul_rot2_of_mem_orthogonalGroup {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, ∃ θ : ℝ,
      IsSignedPermutation P ∧ Q = P * rot2 θ ∧
        l4FourthPower Q = 2 * (Real.cos θ ^ 4 + Real.sin θ ^ 4) := by
  have hQQT : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp hQ
  have hdet_sq : Q.det ^ 2 = 1 := by
    have h1 := congrArg Matrix.det hQQT
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    simpa [sq] using h1
  let s : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal s
  have hJsp : IsSignedPermutation J :=
    ⟨s, 1, fun i ↦ by fin_cases i <;> simp [s], by simp [J]⟩
  have hJJ : J * J = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, s, Matrix.mul_apply]
  have hJdet : J.det = -1 := by
    rw [Matrix.det_fin_two]
    simp [J, s]
  let P : Matrix (Fin 2) (Fin 2) ℝ := if Q.det = 1 then 1 else J
  have hPsp : IsSignedPermutation P := by
    by_cases hd : Q.det = 1
    · simpa [P, hd] using isSignedPermutation_one (r := 2)
    · simpa [P, hd] using hJsp
  have hPP : P * P = 1 := by
    by_cases hd : Q.det = 1 <;> simp [P, hd, hJJ]
  let R : Matrix (Fin 2) (Fin 2) ℝ := P * Q
  have hRorth : R ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
    Submonoid.mul_mem _ (isSignedPermutation_mem_orthogonalGroup hPsp) hQ
  have hRdet : R.det = 1 := by
    rcases sq_eq_one_iff.mp hdet_sq with hd | hd
    · simp [R, P, hd]
    · have hne : Q.det ≠ 1 := by linarith
      have hPeq : P = J := by simp [P, hne]
      calc
        R.det = (P * Q).det := rfl
        _ = P.det * Q.det := Matrix.det_mul P Q
        _ = J.det * Q.det := by rw [hPeq]
        _ = 1 := by rw [hJdet, hd]; norm_num
  have hRQT : R * Rᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp hRorth
  have hrow0 : R 0 0 ^ 2 + R 0 1 ^ 2 = 1 := by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hRQT
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, sq] using h00
  have hcol0 : R 0 0 ^ 2 + R 1 0 ^ 2 = 1 := by
    have hRtR : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hRorth
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hRtR
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, sq] using h00
  have hdot : R 0 0 * R 1 0 + R 0 1 * R 1 1 = 0 := by
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hRQT
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] using h01
  have hdetR : R 0 0 * R 1 1 - R 0 1 * R 1 0 = 1 := by
    rw [← Matrix.det_fin_two R, hRdet]
  have h11 : R 1 1 = R 0 0 := by
    calc
      R 1 1 = (R 0 0 ^ 2 + R 0 1 ^ 2) * R 1 1 := by rw [hrow0, one_mul]
      _ = R 0 0 * (R 0 0 * R 1 1 - R 0 1 * R 1 0) + R 0 1 * (R 0 0 * R 1 0 + R 0 1 * R 1 1) := by
        ring
      _ = R 0 0 := by rw [hdetR, hdot]; ring
  have h01 : R 0 1 = -R 1 0 := by
    calc
      R 0 1 = R 0 1 * (R 0 0 * R 1 1 - R 0 1 * R 1 0) -
          R 0 0 * (R 0 0 * R 1 0 + R 0 1 * R 1 1) := by
        rw [hdetR, hdot]; ring
      _ = -(R 0 0 ^ 2 + R 0 1 ^ 2) * R 1 0 := by ring
      _ = -R 1 0 := by rw [hrow0]; ring
  obtain ⟨θ, hcos, hsin⟩ := exists_cos_sin_eq_of_sq_add_sq_eq_one hcol0
  have hRrot : R = rot2 θ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hcos, hsin, h11, h01]
  have hQeq : Q = P * rot2 θ := by
    calc
      Q = 1 * Q := (Matrix.one_mul Q).symm
      _ = (P * P) * Q := by rw [hPP]
      _ = P * R := by simp [R, Matrix.mul_assoc]
      _ = P * rot2 θ := by rw [hRrot]
  refine ⟨P, θ, hPsp, hQeq, ?_⟩
  rw [hQeq, l4FourthPower_signedPerm_mul hPsp (rot2 θ), l4FourthPower_rot2]

private theorem cos_sq_zero_or_one_iff (θ : ℝ) :
    (Real.cos θ ^ 2 = 0 ∨ Real.cos θ ^ 2 = 1) ↔ ∃ k : ℤ, θ = k * (Real.pi / 2) := by
  have hcos_zero : Real.cos θ = 0 ↔ ∃ n : ℤ, θ = (2 * n + 1 : ℤ) * (Real.pi / 2) := by
    rw [← neg_eq_zero, ← Real.sin_sub_pi_div_two, Real.sin_eq_zero_iff]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      push_cast
      linarith
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      push_cast at hn
      linarith
  have hsin_zero : Real.sin θ = 0 ↔ ∃ n : ℤ, θ = (2 * n : ℤ) * (Real.pi / 2) := by
    rw [Real.sin_eq_zero_iff]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      push_cast
      linarith
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      push_cast at hn
      linarith
  have hcos_one : Real.cos θ ^ 2 = 1 ↔ Real.sin θ = 0 := by
    have hpy : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    constructor
    · intro h
      have hsq : Real.sin θ ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hsq
    · intro h
      rw [h] at hpy
      linarith
  rw [sq_eq_zero_iff, hcos_one, hcos_zero, hsin_zero]
  constructor
  · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · exact ⟨2 * n + 1, rfl⟩
    · exact ⟨2 * n, rfl⟩
  · rintro ⟨k, rfl⟩
    rcases Int.even_or_odd k with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · right
      refine ⟨n, ?_⟩
      push_cast
      ring
    · left
      refine ⟨n, ?_⟩
      push_cast
      ring

/-- A planar rotation `rot2 θ` is a signed permutation matrix if and only if
$\theta \in (\pi / 2) \mathbb{Z}$. -/
theorem isSignedPermutation_rot2_iff (θ : ℝ) :
    IsSignedPermutation (rot2 θ) ↔ ∃ k : ℤ, θ = k * (Real.pi / 2) := by
  rw [isSignedPermutation_iff_sq_eq_zero_or_one (rot2_mem_orthogonalGroup θ)]
  have hpy : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  constructor
  · intro h
    exact (cos_sq_zero_or_one_iff θ).mp (by simpa using h 0 0)
  · intro h i j
    have hcos := (cos_sq_zero_or_one_iff θ).mpr h
    have hsin : Real.sin θ ^ 2 = 0 ∨ Real.sin θ ^ 2 = 1 := by
      rcases hcos with h0 | h1
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    fin_cases i <;> fin_cases j
    · simpa [rot2_apply_zero_zero] using hcos
    · change (-Real.sin θ) ^ 2 = 0 ∨ (-Real.sin θ) ^ 2 = 1
      simpa [neg_sq] using hsin
    · simpa [rot2_apply_one_zero] using hsin
    · simpa [rot2_apply_one_one] using hcos

/-- A planar rotation `rot2 θ` is a local maximizer of `l4FourthPower` on $\mathrm{O}(2)$ if and
only if $\theta \in (\pi / 2)\mathbb{Z}$. -/
theorem isLocalMaxOn_rot2_iff (θ : ℝ) :
    IsLocalMaxOn l4FourthPower (Matrix.orthogonalGroup (Fin 2) ℝ) (rot2 θ) ↔
      ∃ k : ℤ, θ = k * (Real.pi / 2) :=
  (isLocalMaxOn_l4FourthPower_iff_isSignedPermutation (rot2_mem_orthogonalGroup θ)).trans
    (isSignedPermutation_rot2_iff θ)

/-- Direct check at $45^\circ$ ($\theta = \pi / 4$): `rot2 (π / 4)` is a stationary orthogonal
matrix in $\mathrm{O}(2)$ that is not a signed permutation, has objective value $1$, has
Riemannian Hessian $2 > 0$ along `pivotDirection (rot2 (π / 4)) 0 0`, has strictly positive
second variation along `escapingDirection`, and is not a local maximizer on $\mathrm{O}(2)$. -/
theorem rot2_pi_div_four_ascent :
    rot2 (Real.pi / 4) ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
    IsStationary (rot2 (Real.pi / 4)) ∧
    ¬ IsSignedPermutation (rot2 (Real.pi / 4)) ∧
    l4FourthPower (rot2 (Real.pi / 4)) = 1 ∧
    riemannianHessian (rot2 (Real.pi / 4)) (pivotDirection (rot2 (Real.pi / 4)) 0 0) = 2 ∧
    0 < riemannianHessian (rot2 (Real.pi / 4)) (escapingDirection (rot2 (Real.pi / 4))) ∧
    ¬ IsLocalMaxOn l4FourthPower (Matrix.orthogonalGroup (Fin 2) ℝ) (rot2 (Real.pi / 4)) := by
  let Q := rot2 (Real.pi / 4)
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ := rot2_mem_orthogonalGroup (Real.pi / 4)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcos2 : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.cos_pi_div_four, div_pow, hsq2]
    norm_num
  have hsin2 : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four, div_pow, hsq2]
    norm_num
  have hA : (stationarityMatrix Q).IsSymm := by
    rw [Matrix.IsSymm.ext_iff]
    intro i j
    have h01 : stationarityMatrix Q 0 1 = 0 := by
      rw [stationarityMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Q, Matrix.transpose_apply, entrywiseCube_apply, rot2_apply_zero_zero,
        rot2_apply_zero_one, rot2_apply_one_zero, rot2_apply_one_one, Real.cos_pi_div_four,
        Real.sin_pi_div_four]
      ring
    have h10 : stationarityMatrix Q 1 0 = 0 := by
      rw [stationarityMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Q, Matrix.transpose_apply, entrywiseCube_apply, rot2_apply_zero_zero,
        rot2_apply_zero_one, rot2_apply_one_zero, rot2_apply_one_one, Real.cos_pi_div_four,
        Real.sin_pi_div_four]
      ring
    fin_cases i <;> fin_cases j <;> simp [h01, h10]
  have hstat : IsStationary Q := (isStationary_iff_isSymm Q).mpr hA
  have hq00 : (Q 0 0) ^ 2 = 1 / 2 := by
    rw [show Q 0 0 = Real.cos (Real.pi / 4) from rfl, hcos2]
  have hnot : ¬ IsSignedPermutation Q := by
    rw [isSignedPermutation_iff_sq_eq_zero_or_one hQ]
    push Not
    refine ⟨0, 0, ?_, ?_⟩ <;> [rw [hq00]; rw [hq00]] <;> norm_num
  have hval : l4FourthPower Q = 1 := by
    rw [l4FourthPower_rot2]
    have hcos4 : Real.cos (Real.pi / 4) ^ 4 = 1 / 4 := by
      calc
        Real.cos (Real.pi / 4) ^ 4 = (Real.cos (Real.pi / 4) ^ 2) ^ 2 := by ring
        _ = (1 / 2) ^ 2 := by rw [hcos2]
        _ = 1 / 4 := by norm_num
    have hsin4 : Real.sin (Real.pi / 4) ^ 4 = 1 / 4 := by
      calc
        Real.sin (Real.pi / 4) ^ 4 = (Real.sin (Real.pi / 4) ^ 2) ^ 2 := by ring
        _ = (1 / 2) ^ 2 := by rw [hsin2]
        _ = 1 / 4 := by norm_num
    rw [hcos4, hsin4]
    norm_num
  have hp00 : (Q 0 0) ^ 2 < 1 := by
    rw [hq00]
    norm_num
  have hM : ∀ i j : Fin 2, entrywiseSq Q i j = 1 / 2 := by
    intro i j
    fin_cases i <;> fin_cases j
    · change Real.cos (Real.pi / 4) ^ 2 = 1 / 2
      exact hcos2
    · change (-Real.sin (Real.pi / 4)) ^ 2 = 1 / 2
      rw [neg_sq, hsin2]
    · change Real.sin (Real.pi / 4) ^ 2 = 1 / 2
      exact hsin2
    · change Real.cos (Real.pi / 4) ^ 2 = 1 / 2
      exact hcos2
  have hHess : riemannianHessian Q (pivotDirection Q 0 0) = 2 := by
    rw [riemannianHessian_pivotDirection hQ hA hp00, pivotNumerator_def, cubeGram_apply,
      rowSqNorm_def, colSqNorm_def]
    simp only [hM, Fin.sum_univ_two]
    rw [hq00]
    norm_num
  have hesc : 0 < riemannianHessian Q (escapingDirection Q) :=
    riemannianHessian_escapingDirection_pos hQ hA hnot
  have hnmax : ¬ IsLocalMaxOn l4FourthPower (Matrix.orthogonalGroup (Fin 2) ℝ) Q := by
    rw [isLocalMaxOn_l4FourthPower_iff_isSignedPermutation hQ]
    exact hnot
  exact ⟨hQ, hstat, hnot, hval, hHess, hesc, hnmax⟩

/-! ### Section 7(f): Normalized real Hadamard matrices -/

/-- Normalized real Hadamard matrix $Q = r^{-1/2} H$ associated with an $r \times r$ real matrix
$H$. -/
noncomputable def normalizedHadamard {r : ℕ} (H : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  (Real.sqrt r)⁻¹ • H

/-- Unfolding identity for `normalizedHadamard`. -/
theorem normalizedHadamard_def {r : ℕ} (H : Matrix (Fin r) (Fin r) ℝ) :
    normalizedHadamard H = (Real.sqrt r)⁻¹ • H :=
  rfl

/-- Entrywise evaluation of `normalizedHadamard`. -/
@[simp, grind =]
theorem normalizedHadamard_apply {r : ℕ} (H : Matrix (Fin r) (Fin r) ℝ) (i j : Fin r) :
    normalizedHadamard H i j = (Real.sqrt r)⁻¹ * H i j :=
  rfl

private theorem hadamard_entry_pm_one {r : ℕ} {H : Matrix (Fin r) (Fin r) ℝ} (hH : H.IsHadamard)
    (i j : Fin r) : H i j = 1 ∨ H i j = -1 :=
  Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem i j)

private theorem hadamard_entry_sq_eq_one {r : ℕ} {H : Matrix (Fin r) (Fin r) ℝ} (hH : H.IsHadamard)
    (i j : Fin r) : (H i j) ^ 2 = 1 := by
  rcases hadamard_entry_pm_one hH i j with h | h <;> rw [h] <;> norm_num

private theorem hadamard_entry_cube_eq_self {r : ℕ} {H : Matrix (Fin r) (Fin r) ℝ}
    (hH : H.IsHadamard) (i j : Fin r) : (H i j) ^ 3 = H i j := by
  rcases hadamard_entry_pm_one hH i j with h | h <;> rw [h] <;> norm_num

/-- For every real Hadamard matrix $H$ of order $r > 0$, the normalized matrix
`normalizedHadamard H` lies in $\mathrm{O}(r)$. -/
theorem normalizedHadamard_mem_orthogonalGroup {r : ℕ} (hr : 0 < r)
    {H : Matrix (Fin r) (Fin r) ℝ} (hH : H.IsHadamard) :
    normalizedHadamard H ∈ Matrix.orthogonalGroup (Fin r) ℝ := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hs_sq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr_pos.le
  rw [Matrix.mem_orthogonalGroup_iff, normalizedHadamard_def, Matrix.transpose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hHHt : H * Hᵀ = (r : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ) := by
    simpa using hH.mul_conjTranspose
  rw [hHHt, smul_smul]
  have hc : (Real.sqrt r)⁻¹ * (Real.sqrt r)⁻¹ * r = 1 := by
    calc
      (Real.sqrt r)⁻¹ * (Real.sqrt r)⁻¹ * r = ((Real.sqrt r) ^ 2)⁻¹ * r := by ring
      _ = (r : ℝ)⁻¹ * r := by rw [hs_sq]
      _ = 1 := inv_mul_cancel₀ hr_pos.ne'
  rw [hc, one_smul]

/-- For a real Hadamard matrix $H$ of order $r > 0$, the entrywise square of
`normalizedHadamard H` is constant with every entry equal to $1 / r$. -/
theorem normalizedHadamard_entrywiseSq {r : ℕ} (hr : 0 < r)
    {H : Matrix (Fin r) (Fin r) ℝ} (hH : H.IsHadamard) (i j : Fin r) :
    entrywiseSq (normalizedHadamard H) i j = (r : ℝ)⁻¹ := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  rw [entrywiseSq_apply, normalizedHadamard_apply, mul_pow, hadamard_entry_sq_eq_one hH i j,
    mul_one, inv_pow, Real.sq_sqrt hr_pos.le]

/-- Every row squared norm of `entrywiseSq (normalizedHadamard H)` equals $1 / r$. -/
theorem normalizedHadamard_rowSqNorm {r : ℕ} (hr : 0 < r)
    {H : Matrix (Fin r) (Fin r) ℝ} (hH : H.IsHadamard) (i : Fin r) :
    rowSqNorm (entrywiseSq (normalizedHadamard H)) i = (r : ℝ)⁻¹ := by
  have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
  rw [rowSqNorm_def]
  simp only [normalizedHadamard_entrywiseSq hr hH, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Every column squared norm of `entrywiseSq (normalizedHadamard H)` equals $1 / r$. -/
theorem normalizedHadamard_colSqNorm {r : ℕ} (hr : 0 < r)
    {H : Matrix (Fin r) (Fin r) ℝ} (hH : H.IsHadamard) (j : Fin r) :
    colSqNorm (entrywiseSq (normalizedHadamard H)) j = (r : ℝ)⁻¹ := by
  have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
  rw [colSqNorm_def]
  simp only [normalizedHadamard_entrywiseSq hr hH, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The cubic Gram matrix $C = M M^\top M$ of `M = entrywiseSq (normalizedHadamard H)` equals
$M$. -/
theorem normalizedHadamard_cubeGram {r : ℕ} (hr : 0 < r)
    {H : Matrix (Fin r) (Fin r) ℝ} (hH : H.IsHadamard) :
    cubeGram (entrywiseSq (normalizedHadamard H)) = entrywiseSq (normalizedHadamard H) := by
  have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
  ext i j
  rw [cubeGram_apply, normalizedHadamard_entrywiseSq hr hH]
  simp only [normalizedHadamard_entrywiseSq hr hH, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The stationarity matrix of `normalizedHadamard H` is $r^{-1} I_r$. -/
theorem normalizedHadamard_stationarityMatrix {r : ℕ} (hr : 0 < r)
    {H : Matrix (Fin r) (Fin r) ℝ} (hH : H.IsHadamard) :
    stationarityMatrix (normalizedHadamard H) =
      (r : ℝ)⁻¹ • (1 : Matrix (Fin r) (Fin r) ℝ) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
  have hs_sq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr_pos.le
  have hHtH : Hᵀ * H = (r : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ) := by
    simpa using hH.conjTranspose_mul
  have hc : (Real.sqrt r)⁻¹ * ((Real.sqrt r)⁻¹) ^ 3 * r = (r : ℝ)⁻¹ := by
    calc
      (Real.sqrt r)⁻¹ * ((Real.sqrt r)⁻¹) ^ 3 * r =
          ((Real.sqrt r) ^ 2)⁻¹ * ((Real.sqrt r) ^ 2)⁻¹ * r := by ring
      _ = (r : ℝ)⁻¹ * (r : ℝ)⁻¹ * r := by rw [hs_sq]
      _ = (r : ℝ)⁻¹ := by field_simp
  ext i j
  rw [stationarityMatrix_def, Matrix.mul_apply]
  have hterm : ∀ k : Fin r,
      (normalizedHadamard H)ᵀ i k * entrywiseCube (normalizedHadamard H) k j =
        (Real.sqrt r)⁻¹ * ((Real.sqrt r)⁻¹) ^ 3 * (Hᵀ i k * H k j) := by
    intro k
    rw [Matrix.transpose_apply, entrywiseCube_apply, normalizedHadamard_apply,
      normalizedHadamard_apply, mul_pow, hadamard_entry_cube_eq_self hH k j, Matrix.transpose_apply]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum : ∑ k : Fin r, Hᵀ i k * H k j =
      ((r : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ)) i j := by
    rw [← Matrix.mul_apply, hHtH]
  rw [hsum]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte, mul_one]
    exact hc
  · simp only [hij, ↓reduceIte, mul_zero]

/-- Every normalized real Hadamard matrix of order $r > 0$ is first-order stationary. -/
theorem normalizedHadamard_isStationary {r : ℕ} (hr : 0 < r)
    {H : Matrix (Fin r) (Fin r) ℝ} (hH : H.IsHadamard) :
    IsStationary (normalizedHadamard H) := by
  rw [isStationary_iff_isSymm, normalizedHadamard_stationarityMatrix hr hH]
  rw [Matrix.IsSymm.ext_iff]
  intro i j
  simp [Matrix.one_apply, eq_comm]

/-- No normalized real Hadamard matrix of order $r > 1$ is a signed permutation matrix. -/
theorem normalizedHadamard_not_isSignedPermutation {r : ℕ} (hr : 1 < r)
    {H : Matrix (Fin r) (Fin r) ℝ} (hH : H.IsHadamard) :
    ¬ IsSignedPermutation (normalizedHadamard H) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hQ : normalizedHadamard H ∈ Matrix.orthogonalGroup (Fin r) ℝ :=
    normalizedHadamard_mem_orthogonalGroup hr0 hH
  rw [isSignedPermutation_iff_sq_eq_zero_or_one hQ]
  push Not
  let i0 : Fin r := ⟨0, hr0⟩
  have hsq : (normalizedHadamard H i0 i0) ^ 2 = (r : ℝ)⁻¹ := by
    rw [← entrywiseSq_apply]
    exact normalizedHadamard_entrywiseSq hr0 hH i0 i0
  refine ⟨i0, i0, ?_, ?_⟩
  · rw [hsq]
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr0
    exact (inv_pos.mpr hr_pos).ne'
  · rw [hsq]
    have hr_gt : (1 : ℝ) < r := by exact_mod_cast hr
    exact (inv_lt_one_of_one_lt₀ hr_gt).ne

/-- For any real Hadamard matrix $H$ of order $r > 1$ and any pivot indices $(i, j)$, the
Riemannian Hessian of $Q = r^{-1/2} H$ along `pivotDirection Q i j` equals $4 / r > 0$. -/
theorem normalizedHadamard_riemannianHessian {r : ℕ} (hr : 1 < r)
    {H : Matrix (Fin r) (Fin r) ℝ} (hH : H.IsHadamard) (i j : Fin r) :
    riemannianHessian (normalizedHadamard H) (pivotDirection (normalizedHadamard H) i j) =
        4 / (r : ℝ) ∧
      0 < riemannianHessian (normalizedHadamard H) (pivotDirection (normalizedHadamard H) i j) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr0
  have hr_gt : (1 : ℝ) < r := by exact_mod_cast hr
  have hQ := normalizedHadamard_mem_orthogonalGroup hr0 hH
  have hA := (isStationary_iff_isSymm (normalizedHadamard H)).mp
    (normalizedHadamard_isStationary hr0 hH)
  have hMij : entrywiseSq (normalizedHadamard H) i j = (r : ℝ)⁻¹ :=
    normalizedHadamard_entrywiseSq hr0 hH i j
  have hq2 : (normalizedHadamard H i j) ^ 2 = (r : ℝ)⁻¹ := by
    rw [← entrywiseSq_apply, hMij]
  have hp : (normalizedHadamard H i j) ^ 2 < 1 := by
    rw [hq2]
    exact inv_lt_one_of_one_lt₀ hr_gt
  have hval : riemannianHessian (normalizedHadamard H)
      (pivotDirection (normalizedHadamard H) i j) = 4 / (r : ℝ) := by
    rw [riemannianHessian_pivotDirection hQ hA hp, pivotNumerator_def,
      normalizedHadamard_cubeGram hr0 hH, normalizedHadamard_rowSqNorm hr0 hH i,
      normalizedHadamard_colSqNorm hr0 hH j, hMij, hq2]
    have h1mr : 1 - (r : ℝ)⁻¹ ≠ 0 := (sub_pos.mpr (inv_lt_one_of_one_lt₀ hr_gt)).ne'
    have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
    field_simp
    ring
  refine ⟨hval, ?_⟩
  rw [hval]
  positivity

/-- No normalized real Hadamard matrix of order $r > 1$ is a local maximizer on $\mathrm{O}(r)$. -/
theorem normalizedHadamard_not_isLocalMaxOn {r : ℕ} (hr : 1 < r)
    {H : Matrix (Fin r) (Fin r) ℝ} (hH : H.IsHadamard) :
    ¬ IsLocalMaxOn l4FourthPower (Matrix.orthogonalGroup (Fin r) ℝ) (normalizedHadamard H) := by
  have hQ := normalizedHadamard_mem_orthogonalGroup (zero_lt_one.trans hr) hH
  rw [isLocalMaxOn_l4FourthPower_iff_isSignedPermutation hQ]
  exact normalizedHadamard_not_isSignedPermutation hr hH

/-! ### Non-vacuity and Section 7(c)–(g) concrete witnesses -/

/-- Canonical $2 \times 2$ real Hadamard (Sylvester) matrix $\begin{pmatrix} 1 & 1 \\ 1 & -1
\end{pmatrix}$. -/
def hadamard2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1

/-- `hadamard2` is a real Hadamard matrix. -/
theorem hadamard2_isHadamard : hadamard2.IsHadamard := by
  refine ⟨fun i j ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [hadamard2, Unitary.mem_iff]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hadamard2, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hadamard2, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]; norm_num

/-- Concrete $r = 2$ non-vacuity witness in the $m \ge 1/3$ regime: `normalizedHadamard hadamard2`
satisfies $m = 1/2 \ge 1/3$, is orthogonal and stationary, is not a signed permutation, and has
Riemannian Hessian $2$ along `pivotDirection Q 0 0`. -/
theorem normalizedHadamard_hadamard2_props :
    let Q := normalizedHadamard hadamard2
    Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
    IsStationary Q ∧
    ¬ IsSignedPermutation Q ∧
    (1 / 3 ≤ entrywiseSq Q 0 0 ∧ entrywiseSq Q 0 0 < 1) ∧
    riemannianHessian Q (pivotDirection Q 0 0) = 2 ∧
    0 < iteratedDeriv 2 (fun t : ℝ ↦
      l4FourthPower (Q * NormedSpace.exp (t • escapingDirection Q))) 0 ∧
    ¬ IsLocalMaxOn l4FourthPower (Matrix.orthogonalGroup (Fin 2) ℝ) Q := by
  intro Q
  have hQ := normalizedHadamard_mem_orthogonalGroup (by decide : 0 < 2) hadamard2_isHadamard
  have hstat := normalizedHadamard_isStationary (by decide : 0 < 2) hadamard2_isHadamard
  have hnot := normalizedHadamard_not_isSignedPermutation (by decide : 1 < 2) hadamard2_isHadamard
  have hm : entrywiseSq Q 0 0 = 1 / 2 := by
    simpa [Q] using normalizedHadamard_entrywiseSq (by decide : 0 < 2) hadamard2_isHadamard 0 0
  have hH := (normalizedHadamard_riemannianHessian (by decide : 1 < 2) hadamard2_isHadamard 0 0).1
  have hHval : riemannianHessian Q (pivotDirection Q 0 0) = 2 := by
    rw [hH]
    norm_num
  exact ⟨hQ, hstat, hnot, ⟨by linarith, by linarith⟩, hHval,
    escapingDirection_iteratedDeriv_two_pos hQ hstat hnot,
    normalizedHadamard_not_isLocalMaxOn (by decide : 1 < 2) hadamard2_isHadamard⟩

/-- Canonical $4 \times 4$ real Hadamard (Sylvester) matrix $H_2 \otimes H_2$. -/
def hadamard4 : Matrix (Fin 4) (Fin 4) ℝ :=
  (hadamard2 ⊗ₖ hadamard2).reindex finProdFinEquiv finProdFinEquiv

/-- `hadamard4` is a real Hadamard matrix. -/
theorem hadamard4_isHadamard : hadamard4.IsHadamard :=
  (hadamard2_isHadamard.kronecker hadamard2_isHadamard).reindex finProdFinEquiv finProdFinEquiv

/-- Concrete $r = 4$ non-vacuity witness in the $m \le 1/3$ regime: `normalizedHadamard hadamard4`
satisfies $m = 1/4 \le 1/3$, is orthogonal and stationary, is not a signed permutation, and has
Riemannian Hessian $1$ along `pivotDirection Q 0 0`. -/
theorem normalizedHadamard_hadamard4_props :
    let Q := normalizedHadamard hadamard4
    Q ∈ Matrix.orthogonalGroup (Fin 4) ℝ ∧
    IsStationary Q ∧
    ¬ IsSignedPermutation Q ∧
    (entrywiseSq Q 0 0 = 1 / 4 ∧ entrywiseSq Q 0 0 ≤ 1 / 3) ∧
    riemannianHessian Q (pivotDirection Q 0 0) = 1 ∧
    0 < iteratedDeriv 2 (fun t : ℝ ↦
      l4FourthPower (Q * NormedSpace.exp (t • escapingDirection Q))) 0 ∧
    ¬ IsLocalMaxOn l4FourthPower (Matrix.orthogonalGroup (Fin 4) ℝ) Q := by
  intro Q
  have hQ := normalizedHadamard_mem_orthogonalGroup (by decide : 0 < 4) hadamard4_isHadamard
  have hstat := normalizedHadamard_isStationary (by decide : 0 < 4) hadamard4_isHadamard
  have hnot := normalizedHadamard_not_isSignedPermutation (by decide : 1 < 4) hadamard4_isHadamard
  have hm : entrywiseSq Q 0 0 = 1 / 4 := by
    simpa [Q] using normalizedHadamard_entrywiseSq (by decide : 0 < 4) hadamard4_isHadamard 0 0
  have hH := (normalizedHadamard_riemannianHessian (by decide : 1 < 4) hadamard4_isHadamard 0 0).1
  have hHval : riemannianHessian Q (pivotDirection Q 0 0) = 1 := by
    rw [hH]
    norm_num
  exact ⟨hQ, hstat, hnot, ⟨hm, by linarith⟩, hHval,
    escapingDirection_iteratedDeriv_two_pos hQ hstat hnot,
    normalizedHadamard_not_isLocalMaxOn (by decide : 1 < 4) hadamard4_isHadamard⟩

/-- Block-diagonal $3 \times 3$ stationary orthogonal matrix $(1) \oplus (2^{-1/2} H_2)$, exercising
singleton block peeling, zero entries, repeated magnitudes, and disconnected support. -/
noncomputable def peelWitness3 : Matrix (Fin 3) (Fin 3) ℝ :=
  (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (normalizedHadamard hadamard2)).reindex
    (finSumFinEquiv (m := 1) (n := 2)) (finSumFinEquiv (m := 1) (n := 2))

/-- Properties of `peelWitness3`: orthogonal, stationary, has a unit entry $(Q_{00})^2 = 1$ and
zero entries $Q_{01} = 0$, is not a signed permutation, and escapes along `escapingDirection`. -/
theorem peelWitness3_props :
    peelWitness3 ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
    IsStationary peelWitness3 ∧
    (peelWitness3 0 0) ^ 2 = 1 ∧
    peelWitness3 0 1 = 0 ∧
    ¬ IsSignedPermutation peelWitness3 ∧
    0 < riemannianHessian peelWitness3 (escapingDirection peelWitness3) ∧
    0 < iteratedDeriv 2 (fun t : ℝ ↦
      l4FourthPower (peelWitness3 * NormedSpace.exp (t • escapingDirection peelWitness3))) 0 ∧
    ¬ IsLocalMaxOn l4FourthPower (Matrix.orthogonalGroup (Fin 3) ℝ) peelWitness3 := by
  let Q₂ := normalizedHadamard hadamard2
  have hQ₂ : Q₂ ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
    normalizedHadamard_mem_orthogonalGroup (by decide : 0 < 2) hadamard2_isHadamard
  have hQ₂Q₂t : Q₂ * Q₂ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp hQ₂
  let B : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ := Matrix.fromBlocks 1 0 0 Q₂
  have hBBt : B * Bᵀ = 1 := by
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.fromBlocks_multiply]
    simp [hQ₂Q₂t, Matrix.fromBlocks_one]
  let e : Fin 1 ⊕ Fin 2 ≃ Fin 3 := finSumFinEquiv (m := 1) (n := 2)
  have hQ₃ : peelWitness3 ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    change B.submatrix e.symm e.symm * (B.submatrix e.symm e.symm)ᵀ = 1
    rw [show (B.submatrix e.symm e.symm)ᵀ = Bᵀ.submatrix e.symm e.symm from rfl,
      Matrix.submatrix_mul_equiv, hBBt, Matrix.submatrix_one_equiv]
  have hQ₂00 : (Q₂ 0 0) ^ 2 = 1 / 2 := by
    simpa [Q₂, entrywiseSq_apply] using
      normalizedHadamard_entrywiseSq (by decide : 0 < 2) hadamard2_isHadamard 0 0
  have hA₂ : stationarityMatrix Q₂ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simpa [Q₂] using normalizedHadamard_stationarityMatrix (by decide : 0 < 2) hadamard2_isHadamard
  have h0 : e.symm (0 : Fin 3) = Sum.inl 0 := rfl
  have h1 : e.symm (1 : Fin 3) = Sum.inr 0 := rfl
  have hpeel00 : peelWitness3 0 0 = 1 := by
    change B (e.symm 0) (e.symm 0) = 1
    simp [B, h0]
  have hpeel01 : peelWitness3 0 1 = 0 := by
    change B (e.symm 0) (e.symm 1) = 0
    simp [B, h0, h1]
  have hpeel11 : peelWitness3 1 1 = Q₂ 0 0 := by
    change B (e.symm 1) (e.symm 1) = Q₂ 0 0
    simp [B, h1]
  have hnot : ¬ IsSignedPermutation peelWitness3 := by
    rw [isSignedPermutation_iff_sq_eq_zero_or_one hQ₃]
    push Not
    refine ⟨1, 1, ?_, ?_⟩ <;> simp [hpeel11, hQ₂00]
  have hstat : IsStationary peelWitness3 := by
    rw [isStationary_iff_isSymm, Matrix.IsSymm.ext_iff]
    intro i j
    have hpeel_eq : ∀ a b : Fin 3, peelWitness3 a b = B (e.symm a) (e.symm b) := fun a b ↦ rfl
    have hcube : entrywiseCube peelWitness3 =
        (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (entrywiseCube Q₂)).reindex e e := by
      ext a b
      rw [entrywiseCube_apply, hpeel_eq a b]
      rcases ha : e.symm a with a1 | a2 <;> rcases hb : e.symm b with b1 | b2
      · simp [B, Matrix.reindex_apply, ha, hb, Matrix.one_apply]
      · simp [B, Matrix.reindex_apply, ha, hb]
      · simp [B, Matrix.reindex_apply, ha, hb]
      · simp [B, Matrix.reindex_apply, ha, hb, entrywiseCube_apply]
    have hBt_cube : Bᵀ * Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (entrywiseCube Q₂) =
        Matrix.fromBlocks 1 0 0 (stationarityMatrix Q₂) := by
      rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
        Matrix.fromBlocks_multiply]
      simp [stationarityMatrix_def]
    have hA₃ : stationarityMatrix peelWitness3 =
        (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (stationarityMatrix Q₂)).reindex
          e e := by
      rw [stationarityMatrix_def, hcube]
      change (B.submatrix e.symm e.symm)ᵀ *
          ((Matrix.fromBlocks 1 0 0 (entrywiseCube Q₂)).submatrix e.symm e.symm) = _
      rw [show (B.submatrix e.symm e.symm)ᵀ = Bᵀ.submatrix e.symm e.symm from rfl,
        Matrix.reindex_apply, Matrix.submatrix_mul_equiv, hBt_cube]
    rw [hA₃]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hA₂]
    rcases e.symm i with i1 | i2 <;> rcases e.symm j with j1 | j2 <;>
      simp [Matrix.one_apply, eq_comm]
  have hA₃sym : (stationarityMatrix peelWitness3).IsSymm := (isStationary_iff_isSymm _).mp hstat
  have hnmax : ¬ IsLocalMaxOn l4FourthPower (Matrix.orthogonalGroup (Fin 3) ℝ) peelWitness3 := by
    rw [isLocalMaxOn_l4FourthPower_iff_isSignedPermutation hQ₃]
    exact hnot
  exact ⟨hQ₃, hstat, by simp [hpeel00], hpeel01, hnot,
    riemannianHessian_escapingDirection_pos hQ₃ hA₃sym hnot,
    escapingDirection_iteratedDeriv_two_pos hQ₃ hstat hnot, hnmax⟩

/-- Concrete $8 \times 8$ Householder reflection $Q_8 = I_8 - \frac{1}{4} J_8$, a stationary
non-permutation orthogonal matrix whose coordinate Givens second derivatives are all strictly
negative ($-1/2 < 0$) while the mixed direction `escapingDirection Q₈` has strictly positive
second variation. -/
noncomputable def pairwiseStableWitness8 : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j ↦ if i = j then 3 / 4 else -1 / 4

private theorem pairwiseStableWitness8_apply (i j : Fin 8) :
    pairwiseStableWitness8 i j = if i = j then 3 / 4 else -1 / 4 :=
  rfl

private theorem pairwiseStableWitness8_transpose :
    pairwiseStableWitness8ᵀ = pairwiseStableWitness8 := by
  ext i j
  simp only [Matrix.transpose_apply, pairwiseStableWitness8_apply, eq_comm]

private theorem sum_fin8_const_erase {a : Fin 8} (c : ℝ) :
    ∑ _ ∈ Finset.univ.erase a, c = 7 * c := by
  have hcard : (Finset.univ.erase a).card = 7 := by
    simp [Finset.card_erase_of_mem (Finset.mem_univ a)]
  rw [Finset.sum_const, hcard, nsmul_eq_mul]
  norm_num

private theorem sum_fin8_const_erase_erase {a b : Fin 8} (hab : a ≠ b) (c : ℝ) :
    ∑ _ ∈ (Finset.univ.erase a).erase b, c = 6 * c := by
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have hcard : ((Finset.univ.erase a).erase b).card = 6 := by
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a)]
    decide
  rw [Finset.sum_const, hcard, nsmul_eq_mul]
  norm_num

/-- Properties of `pairwiseStableWitness8` (Section 7(g)): orthogonal, stationary, not a signed
permutation, every coordinate Givens rotation has zero first derivative and strictly negative second
derivative $-1/2 < 0$, yet `escapingDirection` has strictly positive Riemannian Hessian and second
variation, so $Q_8$ is not a local maximizer on $\mathrm{O}(8)$. -/
theorem pairwiseStableWitness8_props :
    pairwiseStableWitness8 ∈ Matrix.orthogonalGroup (Fin 8) ℝ ∧
    IsStationary pairwiseStableWitness8 ∧
    ¬ IsSignedPermutation pairwiseStableWitness8 ∧
    (∀ a b : Fin 8, a ≠ b →
      deriv (fun t : ℝ ↦ l4FourthPower (pairwiseStableWitness8 * givensRot a b t)) 0 = 0 ∧
      deriv (deriv (fun t : ℝ ↦
        l4FourthPower (pairwiseStableWitness8 * givensRot a b t))) 0 = -1 / 2 ∧
      deriv (deriv (fun t : ℝ ↦
        l4FourthPower (pairwiseStableWitness8 * givensRot a b t))) 0 < 0) ∧
    0 < riemannianHessian pairwiseStableWitness8 (escapingDirection pairwiseStableWitness8) ∧
    0 < iteratedDeriv 2 (fun t : ℝ ↦
      l4FourthPower (pairwiseStableWitness8 *
        NormedSpace.exp (t • escapingDirection pairwiseStableWitness8))) 0 ∧
    ¬ IsLocalMaxOn l4FourthPower (Matrix.orthogonalGroup (Fin 8) ℝ) pairwiseStableWitness8 := by
  have hQorth : pairwiseStableWitness8 ∈ Matrix.orthogonalGroup (Fin 8) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply, pairwiseStableWitness8_transpose]
    by_cases hab : a = b
    · subst hab
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      have hrest : ∑ k ∈ Finset.univ.erase a,
            pairwiseStableWitness8 a k * pairwiseStableWitness8 k a =
          7 * ((-1 / 4 : ℝ) * (-1 / 4)) := by
        rw [← sum_fin8_const_erase (a := a) ((-1 / 4 : ℝ) * (-1 / 4))]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hka : k ≠ a := (Finset.mem_erase.mp hk).1
        simp [pairwiseStableWitness8_apply, hka, hka.symm]
      rw [hrest]
      simp only [pairwiseStableWitness8_apply, ↓reduceIte]
      norm_num
    · have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ hb]
      have hrest : ∑ k ∈ (Finset.univ.erase a).erase b,
            pairwiseStableWitness8 a k * pairwiseStableWitness8 k b =
          6 * ((-1 / 4 : ℝ) * (-1 / 4)) := by
        rw [← sum_fin8_const_erase_erase hab ((-1 / 4 : ℝ) * (-1 / 4))]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkb : k ≠ b := (Finset.mem_erase.mp hk).1
        have hka : k ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [pairwiseStableWitness8_apply, hka.symm, hkb]
      rw [hrest]
      simp only [pairwiseStableWitness8_apply, ↓reduceIte, hab]
      norm_num
  have hA_eq : ∀ a b : Fin 8,
      stationarityMatrix pairwiseStableWitness8 a b = if a = b then 11 / 32 else -3 / 32 := by
    intro a b
    rw [stationarityMatrix_def, Matrix.mul_apply, pairwiseStableWitness8_transpose]
    by_cases hab : a = b
    · subst hab
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      have hrest : ∑ k ∈ Finset.univ.erase a,
            pairwiseStableWitness8 a k * entrywiseCube pairwiseStableWitness8 k a =
          7 * ((-1 / 4 : ℝ) * (-1 / 4) ^ 3) := by
        rw [← sum_fin8_const_erase (a := a) ((-1 / 4 : ℝ) * (-1 / 4) ^ 3)]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hka : k ≠ a := (Finset.mem_erase.mp hk).1
        simp [entrywiseCube_apply, pairwiseStableWitness8_apply, hka, hka.symm]
      rw [hrest]
      simp only [entrywiseCube_apply, pairwiseStableWitness8_apply, ↓reduceIte]
      norm_num
    · have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ hb]
      have hrest : ∑ k ∈ (Finset.univ.erase a).erase b,
            pairwiseStableWitness8 a k * entrywiseCube pairwiseStableWitness8 k b =
          6 * ((-1 / 4 : ℝ) * (-1 / 4) ^ 3) := by
        rw [← sum_fin8_const_erase_erase hab ((-1 / 4 : ℝ) * (-1 / 4) ^ 3)]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkb : k ≠ b := (Finset.mem_erase.mp hk).1
        have hka : k ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [entrywiseCube_apply, pairwiseStableWitness8_apply, hka.symm, hkb]
      rw [hrest]
      simp only [entrywiseCube_apply, pairwiseStableWitness8_apply, ↓reduceIte, hab]
      norm_num
  have hAsym : (stationarityMatrix pairwiseStableWitness8).IsSymm := by
    rw [Matrix.IsSymm.ext_iff]
    intro a b
    rw [hA_eq a b, hA_eq b a]
    by_cases h : a = b <;> simp [h, eq_comm]
  have hstat : IsStationary pairwiseStableWitness8 := (isStationary_iff_isSymm _).mpr hAsym
  have hnot : ¬ IsSignedPermutation pairwiseStableWitness8 := by
    rw [isSignedPermutation_iff_sq_eq_zero_or_one hQorth]
    push Not
    refine ⟨0, 0, ?_, ?_⟩ <;> simp [pairwiseStableWitness8_apply]; norm_num
  have hgivens : ∀ a b : Fin 8, a ≠ b →
      deriv (fun t : ℝ ↦ l4FourthPower (pairwiseStableWitness8 * givensRot a b t)) 0 = 0 ∧
      deriv (deriv (fun t : ℝ ↦
        l4FourthPower (pairwiseStableWitness8 * givensRot a b t))) 0 = -1 / 2 ∧
      deriv (deriv (fun t : ℝ ↦
        l4FourthPower (pairwiseStableWitness8 * givensRot a b t))) 0 < 0 := by
    intro a b hab
    have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    have h1 : deriv (fun t : ℝ ↦
        l4FourthPower (pairwiseStableWitness8 * givensRot a b t)) 0 = 0 := by
      rw [givens_first_deriv hab pairwiseStableWitness8,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ hb]
      have hrest : ∑ i ∈ (Finset.univ.erase a).erase b,
          pairwiseStableWitness8 i a * pairwiseStableWitness8 i b *
            ((pairwiseStableWitness8 i a) ^ 2 - (pairwiseStableWitness8 i b) ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hib : i ≠ b := (Finset.mem_erase.mp hi).1
        have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [pairwiseStableWitness8_apply, hia, hib]
      rw [hrest]
      simp only [pairwiseStableWitness8_apply, ↓reduceIte, hab, Ne.symm hab]
      norm_num
    have h2 : deriv (deriv (fun t : ℝ ↦
        l4FourthPower (pairwiseStableWitness8 * givensRot a b t))) 0 = -1 / 2 := by
      rw [givens_second_deriv hab pairwiseStableWitness8,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ hb]
      have hrest : ∑ i ∈ (Finset.univ.erase a).erase b,
          (6 * (pairwiseStableWitness8 i a) ^ 2 * (pairwiseStableWitness8 i b) ^ 2 -
            (pairwiseStableWitness8 i a) ^ 4 - (pairwiseStableWitness8 i b) ^ 4) =
            6 * (6 * (-1 / 4 : ℝ) ^ 2 * (-1 / 4) ^ 2 - (-1 / 4) ^ 4 - (-1 / 4) ^ 4) := by
        rw [← sum_fin8_const_erase_erase hab
          (6 * (-1 / 4 : ℝ) ^ 2 * (-1 / 4) ^ 2 - (-1 / 4) ^ 4 - (-1 / 4) ^ 4)]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hib : i ≠ b := (Finset.mem_erase.mp hi).1
        have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [pairwiseStableWitness8_apply, hia, hib]
      rw [hrest]
      simp only [pairwiseStableWitness8_apply, ↓reduceIte, hab, Ne.symm hab]
      norm_num
    exact ⟨h1, h2, by linarith⟩
  have hnmax : ¬ IsLocalMaxOn l4FourthPower (Matrix.orthogonalGroup (Fin 8) ℝ)
      pairwiseStableWitness8 := by
    rw [isLocalMaxOn_l4FourthPower_iff_isSignedPermutation hQorth]
    exact hnot
  exact ⟨hQorth, hstat, hnot, hgivens,
    riemannianHessian_escapingDirection_pos hQorth hAsym hnot,
    escapingDirection_iteratedDeriv_two_pos hQorth hstat hnot, hnmax⟩

end Papers.arxiv_2607_12431
