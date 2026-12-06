module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Talamucci, "On the commutation of
   variation and differentiation in nonholonomic Systems: A Chetaev-based approach",
   arXiv:2602.03869 (v1), https://arxiv.org/abs/2602.03869. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03869.FrobeniusComparison

/-!
# Worked Nonholonomic Examples and Examples 1 & 4 Erratum Counterexamples

Formalization of all six worked physical examples in Sections 3.1.3 and 4.1 of Federico Talamucci,
*"On the commutation of variation and differentiation in nonholonomic Systems: A Chetaev-based
approach"* (`arXiv:2602.03869v1`), including the explicit Lagrangian-derivative pairing
`\eqref{derlagrex6}` of Example 6 and the compiling counterexamples and sharp repairs for Examples
1 and 4.

## Main declarations

- **Example 1 (`n = 4, κ = 1`, magnetic-like coupling)**:
  `Papers.arxiv_2602_03869.example1Covector`,
  `Papers.arxiv_2602_03869.example1_obstruction_entries`,
  `Papers.arxiv_2602_03869.example1_sign_discrepancy_counterexample`,
  `Papers.arxiv_2602_03869.example1_not_chetaev_orthogonal`.
- **Example 2 (`n = 6, κ = 2`, two points in `ℝ³` with velocities orthogonal to `P₁ - P₂`)**:
  `Papers.arxiv_2602_03869.example2Covector`,
  `Papers.arxiv_2602_03869.example2_leadMinor`,
  `Papers.arxiv_2602_03869.example2_obstruction_entries`,
  `Papers.arxiv_2602_03869.example2_obstruction_eq_zero_iff`,
  `Papers.arxiv_2602_03869.example2_maximal_zeros_iff`.
- **Example 3 (`n = 4, κ = 2`, two points at fixed distance with parallel midpoint velocity)**:
  `Papers.arxiv_2602_03869.example3Covector`,
  `Papers.arxiv_2602_03869.example3_leadMinor`,
  `Papers.arxiv_2602_03869.example3_obstruction_entries`,
  `Papers.arxiv_2602_03869.example3_implies_equal_speeds`.
- **Example 4 (`n = 4, κ = 2`, normal/longitudinal planar velocities & erratum disproof)**:
  `Papers.arxiv_2602_03869.example4Covector`,
  `Papers.arxiv_2602_03869.example4_leadMinor`,
  `Papers.arxiv_2602_03869.example4_obstruction_entries`,
  `Papers.arxiv_2602_03869.example4_swapped_assignment_counterexample`,
  `Papers.arxiv_2602_03869.example4_implies_orthogonal_velocities`.
- **Example 5 (`n = 2, κ = 1`, direct planar verification)**:
  `Papers.arxiv_2602_03869.example5_n2_k1_direct`.
- **Example 6 (`n = 3`, wheeled vehicle no-skidding and no-slipping)**:
  `Papers.arxiv_2602_03869.skateNoSkidCovector`,
  `Papers.arxiv_2602_03869.skateCoupledCovector`,
  `Papers.arxiv_2602_03869.example6_no_skid_curl3D`,
  `Papers.arxiv_2602_03869.example6_no_skid_helicity`,
  `Papers.arxiv_2602_03869.example6_no_skid_not_orthogonal`,
  `Papers.arxiv_2602_03869.example6_no_skid_lagrangian_pairing`,
  `Papers.arxiv_2602_03869.example6_coupled_with_any_second_constraint`,
  `Papers.arxiv_2602_03869.skateNoSkidNoSlipCovector`,
  `Papers.arxiv_2602_03869.example6_no_skid_no_slip`.

## Source correspondence

* `derlagrarxiv.tex` (`arXiv:2602.03869v1`):
  - Section 3.1.3, Examples 1–5 (L527–547, L631–702, L718–729): `example1Covector` through
    `example5_n2_k1_direct`.
  - Section 4.1, Example 6 (`\label{noskid}`, L796–847):
    `skateNoSkidCovector` through `example6_no_skid_no_slip`.

## Formalization Notes

* Section 3.1.3, Example 1 (L535–540): under definition `\eqref{ela}`
  (`A^(ν)_{i, j} = ∂a_{ν, i}/∂q_j - ∂a_{ν, j}/∂q_i`), for `a₁ = (-y, x, z, 1)` one has
  `A_{1, 2} = ∂(-y)/∂y - ∂x/∂x = -2` rather than `∂a_{1, 2}/∂q_1 - ∂a_{1, 1}/∂q_2 = 2`, so
  `\eqref{muk1}` gives `μ_{1, 2} = 2 z` and `μ_{1, 3} = 2` rather than `-2 z` and `-2` (while the
  qualitative conclusion of nonholonomicity is unchanged); see `example1_obstruction_entries` and
  `example1_sign_discrepancy_counterexample`.
* Section 3.1.3, Example 4 (L700): the values of `μ^(1)_{1, 2}` and `μ^(2)_{1, 2}` are swapped in
  the text. For the first constraint `(q₁ - q₂) q̇₁ + (q₃ - q₄) q̇₃ = 0` (which is non-exact with
  `A^(1)_{1, 2} = A^(1)_{3, 4} = -1`, yet experiences minor cancellation `-A^(1)_{3, 4} D_{1, 2} -`
  `A^(1)_{1, 2} D_{3, 4} = 0` when coupled with `g₂`), one has `μ^(1)_{1, 2} = 0`; for the second
  constraint `(q₃ - q₄) q̇₂ - (q₁ - q₂) q̇₄ = 0`, one has `μ^(2)_{1, 2} = (q₁ - q₂)² + (q₃ - q₄)²`.
  See `example4_obstruction_entries`, `example4_swapped_assignment_counterexample`, and
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2602_03869

open Matrix

section Helpers

private theorem coordDeriv_proj {n : ℕ} (i j : Fin n) (q : TauCeti.CoordinateSpace n) :
    TauCeti.coordinateDeriv [j] (fun x : TauCeti.CoordinateSpace n ↦ x i) q =
      if i = j then 1 else 0 := by
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  have hfd : HasFDerivAt (fun x : TauCeti.CoordinateSpace n ↦ x i)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i) q :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i).hasFDerivAt
  rw [hfd.fderiv]; simp

private theorem coordDeriv_const {n : ℕ} (c : ℝ) (j : Fin n) (q : TauCeti.CoordinateSpace n) :
    TauCeti.coordinateDeriv [j] (fun _ : TauCeti.CoordinateSpace n ↦ c) q = 0 := by
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
    (hasFDerivAt_const c q).fderiv]; rfl

private theorem coordDeriv_neg_proj {n : ℕ} (i j : Fin n) (q : TauCeti.CoordinateSpace n) :
    TauCeti.coordinateDeriv [j] (fun x : TauCeti.CoordinateSpace n ↦ -x i) q =
      if i = j then -1 else 0 := by
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  have hfd : HasFDerivAt (fun x : TauCeti.CoordinateSpace n ↦ -x i)
      (-(PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i)) q :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i).hasFDerivAt.neg
  rw [hfd.fderiv]
  by_cases hij : i = j <;> simp [hij]

private theorem coordDeriv_sub_proj {n : ℕ} (i₁ i₂ j : Fin n) (q : TauCeti.CoordinateSpace n) :
    TauCeti.coordinateDeriv [j] (fun x : TauCeti.CoordinateSpace n ↦ x i₁ - x i₂) q =
      (if i₁ = j then 1 else 0) - (if i₂ = j then 1 else 0) := by
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  have hfd : HasFDerivAt (fun x : TauCeti.CoordinateSpace n ↦ x i₁ - x i₂)
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i₁) -
       (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i₂)) q :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i₁).hasFDerivAt.sub
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i₂).hasFDerivAt
  rw [hfd.fderiv]; simp

end Helpers

/-! ### Section 3.1.3, Example 1: Magnetic-Like Coupling (`n = 4, κ = 1`) -/

section Example1Section

/-- Covector field for Example 1 (`n = 4, κ = 1`): `-y ẋ + x ẏ + z ż + ẇ = 0` on
`q = (x, y, z, w)`. -/
def example1Covector : Fin 1 → TauCeti.CoordinateSpace 4 → TauCeti.CoordinateSpace 4 :=
  fun _ q ↦ WithLp.toLp 2 ![-q 1, q 0, q 2, 1]

/-- Definitional formula for `example1Covector`. -/
theorem example1Covector_def :
    example1Covector = fun _ q ↦ WithLp.toLp 2 ![-q 1, q 0, q 2, 1] := by rfl

/-- Evaluation of `example1Covector`. -/
@[simp, grind =]
theorem example1Covector_apply (ν : Fin 1) (q : TauCeti.CoordinateSpace 4) :
    example1Covector ν q = WithLp.toLp 2 ![-q 1, q 0, q 2, 1] := by rfl

private theorem example1_curl_eq (q : TauCeti.CoordinateSpace 4) (i j : Fin 4) :
    curlTensor example1Covector 0 q i j =
      if i = 0 ∧ j = 1 then -2 else if i = 1 ∧ j = 0 then 2 else 0 := by
  rw [curlTensor_apply]
  fin_cases i <;> fin_cases j <;>
    simp [example1Covector_apply, coordDeriv_neg_proj, coordDeriv_proj, coordDeriv_const] <;>
    norm_num

/-- **Example 1 (repaired sign under `\eqref{ela}`)**: for `-y ẋ + x ẏ + z ż + ẇ = 0`,
`A_{1, 2} = ∂(-y)/∂y - ∂x/∂x = -2`, so `\eqref{muk1}` yields `μ_{1, 2} = 2 z`,
`μ_{1, 3} = 2`, and `μ_{2, 3} = 0` (0-indexed `(0, 1), (0, 2), (1, 2)`). -/
theorem example1_obstruction_entries (q : TauCeti.CoordinateSpace 4) :
    chetaevObstruction example1Covector (by omega) q 0 0 1 = 2 * q 2 ∧
    chetaevObstruction example1Covector (by omega) q 0 0 2 = 2 ∧
    chetaevObstruction example1Covector (by omega) q 0 1 2 = 0 := by
  have hi0 : indIdx (by omega : 1 ≤ 4) 0 = 1 := Fin.ext (by simp [indIdx_apply])
  have hi1 : indIdx (by omega : 1 ≤ 4) 1 = 2 := Fin.ext (by simp [indIdx_apply])
  have hi2 : indIdx (by omega : 1 ≤ 4) 2 = 3 := Fin.ext (by simp [indIdx_apply])
  have h04 : (⟨0, by omega⟩ : Fin 4) = 0 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [obstruction_k1_formula, hi0, hi1, h04]
    simp_rw [example1_curl_eq]; simp [example1Covector_apply]
  · rw [obstruction_k1_formula, hi0, hi2, h04]
    simp_rw [example1_curl_eq]; simp [example1Covector_apply]
  · rw [obstruction_k1_formula, hi1, hi2, h04]
    simp_rw [example1_curl_eq]; simp [example1Covector_apply]

/-- **Example 1 (counterexample to the reversed-derivative sign in `arXiv:2602.03869v1` §3.1.3)**:
at `q₀ = (1, -1, 1, 0)`, both `D(q₀) = a_{1, 1}(q₀) = 1 ≠ 0` and `a_{1, 4}(q₀) = 1 ≠ 0` hold, yet
`A_{1, 2}(q₀) = -2 ≠ 2`, `μ_{1, 2}(q₀) = 2 ≠ -2 z`, and `μ_{1, 3}(q₀) = 2 ≠ -2`. -/
theorem example1_sign_discrepancy_counterexample :
    let q₀ : TauCeti.CoordinateSpace 4 := WithLp.toLp 2 ![1, -1, 1, 0]
    (constraintMatrix example1Covector q₀).leadMinor (by omega) ≠ 0 ∧
    example1Covector 0 q₀ 3 ≠ 0 ∧
    curlTensor example1Covector 0 q₀ 0 1 ≠ 2 ∧
    chetaevObstruction example1Covector (by omega) q₀ 0 0 1 ≠ -2 * q₀ 2 ∧
    chetaevObstruction example1Covector (by omega) q₀ 0 0 2 ≠ -2 := by
  intro q₀
  obtain ⟨h01, h02, _⟩ := example1_obstruction_entries q₀
  have hD : (constraintMatrix example1Covector q₀).leadMinor (by omega) = 1 := by
    rw [leadMinor_apply, pluckerMinor_def, pluckerSubmatrix_def, Matrix.det_fin_one]
    simp [constraintMatrix_apply, example1Covector_apply, q₀]
  have hc : curlTensor example1Covector 0 q₀ 0 1 = -2 := by
    rw [example1_curl_eq]; simp
  rw [hD, hc, h01, h02]
  simp [example1Covector_apply, q₀]
  norm_num

/-- **Example 1**: for every configuration `q ∈ ℝ⁴`, there exists an admissible velocity `v`
(`v = (1, 0, 0, y)`) for which Chetaev orthogonality fails (`2 ≠ 0`). -/
theorem example1_not_chetaev_orthogonal (q : TauCeti.CoordinateSpace 4) :
    ∃ v : TauCeti.CoordinateSpace 4,
      IsAdmissibleVelocity example1Covector q v ∧
      ¬IsPfaffianChetaevOrthogonal example1Covector q v 0 := by
  refine ⟨WithLp.toLp 2 ![1, 0, 0, q 1], ?_, ?_⟩
  · rw [isAdmissibleVelocity_iff]
    intro μ; fin_cases μ
    rw [linearConstraint_apply, Fin.sum_univ_four]
    simp [example1Covector_apply]
  · rw [isPfaffianChetaevOrthogonal_iff]
    intro h
    have hδq : IsAdmissibleVelocity example1Covector q (WithLp.toLp 2 ![0, 1, 0, -q 0]) := by
      rw [isAdmissibleVelocity_iff]
      intro μ; fin_cases μ
      rw [linearConstraint_apply, Fin.sum_univ_four]
      simp [example1Covector_apply]
    have h0 := h (WithLp.toLp 2 ![0, 1, 0, -q 0]) hδq
    rw [Fin.sum_univ_four] at h0
    simp_rw [Fin.sum_univ_four, example1_curl_eq] at h0
    simp at h0

end Example1Section

/-! ### Section 3.1.3, Example 2: Two Points in `ℝ³` Orthogonal to `P₁ - P₂` (`n = 6, κ = 2`) -/

section Example2Section

/-- Covector fields for Example 2 (`n = 6, κ = 2`): `Ṗᵢ · (P₁ - P₂) = 0` for `i = 1, 2` with
`q = (x₁, x₂, y₁, y₂, z₁, z₂)`. -/
def example2Covector : Fin 2 → TauCeti.CoordinateSpace 6 → TauCeti.CoordinateSpace 6
  | 0 => fun q ↦ WithLp.toLp 2 ![q 0 - q 1, 0, q 2 - q 3, 0, q 4 - q 5, 0]
  | 1 => fun q ↦ WithLp.toLp 2 ![0, q 0 - q 1, 0, q 2 - q 3, 0, q 4 - q 5]

/-- Definitional formula for `example2Covector`. -/
theorem example2Covector_def :
    example2Covector = fun ν q ↦
      match ν with
      | 0 => WithLp.toLp 2 ![q 0 - q 1, 0, q 2 - q 3, 0, q 4 - q 5, 0]
      | 1 => WithLp.toLp 2 ![0, q 0 - q 1, 0, q 2 - q 3, 0, q 4 - q 5] := by
  ext ν q i; fin_cases ν <;> rfl

private theorem example2_curl_eq (ν : Fin 2) (q : TauCeti.CoordinateSpace 6) (i j : Fin 6) :
    curlTensor example2Covector ν q i j =
      if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 4 ∧ j = 5) then -1
      else if (i = 1 ∧ j = 0) ∨ (i = 3 ∧ j = 2) ∨ (i = 5 ∧ j = 4) then 1
      else 0 := by
  rw [curlTensor_apply]
  fin_cases ν <;> fin_cases i <;> fin_cases j <;>
    simp [example2Covector, coordDeriv_sub_proj, coordDeriv_const]

/-- Leading `2 × 2` minor for Example 2: `D_{1, 2}(q) = (q₀ - q₁)²`. -/
theorem example2_leadMinor (q : TauCeti.CoordinateSpace 6) :
    (constraintMatrix example2Covector q).leadMinor (by omega) = (q 0 - q 1) ^ 2 := by
  rw [leadMinor_apply, pluckerMinor_def, pluckerSubmatrix_def, Matrix.det_fin_two]
  simp [constraintMatrix_apply, example2Covector]
  ring

/-- **Example 2**: exact upper-triangular `3 × 3` obstruction entries `μ^(ν)_{i, j}` (`i < j` in
`Fin 4`) for both `ν = 0, 1`. -/
theorem example2_obstruction_entries (q : TauCeti.CoordinateSpace 6) (ν : Fin 2) :
    chetaevObstruction example2Covector (by omega) q ν 0 1 =
      (q 0 - q 1) ^ 2 + (q 2 - q 3) ^ 2 ∧
    chetaevObstruction example2Covector (by omega) q ν 0 2 = 0 ∧
    chetaevObstruction example2Covector (by omega) q ν 0 3 = (q 2 - q 3) * (q 4 - q 5) ∧
    chetaevObstruction example2Covector (by omega) q ν 1 2 =
      -((q 2 - q 3) * (q 4 - q 5)) ∧
    chetaevObstruction example2Covector (by omega) q ν 1 3 = 0 ∧
    chetaevObstruction example2Covector (by omega) q ν 2 3 =
      (q 0 - q 1) ^ 2 + (q 4 - q 5) ^ 2 := by
  have hi0 : indIdx (by omega : 2 ≤ 6) 0 = 2 := Fin.ext (by simp [indIdx_apply])
  have hi1 : indIdx (by omega : 2 ≤ 6) 1 = 3 := Fin.ext (by simp [indIdx_apply])
  have hi2 : indIdx (by omega : 2 ≤ 6) 2 = 4 := Fin.ext (by simp [indIdx_apply])
  have hi3 : indIdx (by omega : 2 ≤ 6) 3 = 5 := Fin.ext (by simp [indIdx_apply])
  have h06 : (⟨0, by omega⟩ : Fin 6) = 0 := rfl
  have h16 : (⟨1, by omega⟩ : Fin 6) = 1 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [obstruction_k2_formula, hi0, hi1, h06, h16]
    fin_cases ν <;> simp_rw [example2_curl_eq] <;>
      simp [Matrix.pairMinor_eq, example2Covector] <;> ring
  · rw [obstruction_k2_formula, hi0, hi2, h06, h16]
    fin_cases ν <;> simp_rw [example2_curl_eq] <;> simp [Matrix.pairMinor_eq, example2Covector]
  · rw [obstruction_k2_formula, hi0, hi3, h06, h16]
    fin_cases ν <;> simp_rw [example2_curl_eq] <;> simp [Matrix.pairMinor_eq, example2Covector]
  · rw [obstruction_k2_formula, hi1, hi2, h06, h16]
    fin_cases ν <;> simp_rw [example2_curl_eq] <;>
      simp [Matrix.pairMinor_eq, example2Covector] <;> ring
  · rw [obstruction_k2_formula, hi1, hi3, h06, h16]
    fin_cases ν <;> simp_rw [example2_curl_eq] <;> simp [Matrix.pairMinor_eq, example2Covector]
  · rw [obstruction_k2_formula, hi2, hi3, h06, h16]
    fin_cases ν <;> simp_rw [example2_curl_eq] <;>
      simp [Matrix.pairMinor_eq, example2Covector] <;> ring

/-- **Example 2**: the obstruction matrix vanishes completely if and only if the two points
coincide (`x₁ = x₂`, `y₁ = y₂`, `z₁ = z₂`). -/
theorem example2_obstruction_eq_zero_iff (q : TauCeti.CoordinateSpace 6) :
    (∀ (ν : Fin 2) (i j : Fin 4),
        chetaevObstruction example2Covector (by omega) q ν i j = 0) ↔
      q 0 = q 1 ∧ q 2 = q 3 ∧ q 4 = q 5 := by
  obtain ⟨h01, _, _, _, _, h23⟩ := example2_obstruction_entries q 0
  refine ⟨fun h ↦ ?_, fun ⟨hx, hy, hz⟩ ν i j ↦ ?_⟩
  · have e01 := h 0 0 1
    have e23 := h 0 2 3
    rw [h01] at e01; rw [h23] at e23
    have hx : q 0 - q 1 = 0 := by nlinarith [sq_nonneg (q 0 - q 1), sq_nonneg (q 2 - q 3)]
    have hy : q 2 - q 3 = 0 := by nlinarith [sq_nonneg (q 0 - q 1), sq_nonneg (q 2 - q 3)]
    have hz : q 4 - q 5 = 0 := by nlinarith [sq_nonneg (q 0 - q 1), sq_nonneg (q 4 - q 5)]
    exact ⟨sub_eq_zero.mp hx, sub_eq_zero.mp hy, sub_eq_zero.mp hz⟩
  · have hent := example2_obstruction_entries q ν
    rw [hx, hy, hz] at hent
    obtain ⟨g01, g02, g03, g12, g13, g23⟩ := hent
    have hlt : ∀ a b : Fin 4, a < b →
        chetaevObstruction example2Covector (by omega) q ν a b = 0 := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> dsimp at hab ⊢
      · exact absurd hab (lt_irrefl _)
      · linear_combination g01
      · exact g02
      · linear_combination g03
      · omega
      · exact absurd hab (lt_irrefl _)
      · linear_combination g12
      · exact g13
      · omega
      · omega
      · exact absurd hab (lt_irrefl _)
      · linear_combination g23
      · omega
      · omega
      · omega
      · exact absurd hab (lt_irrefl _)
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hlt i j hij
    · exact obstruction_diag example2Covector (by omega) q ν i
    · rw [obstruction_skew, hlt j i hji, neg_zero]

/-- **Example 2**: among the six upper-triangular entries (`i < j`), the four non-diagonal entries
`(0, 2), (0, 3), (1, 2), (1, 3)` all vanish if and only if `y₁ = y₂` or `z₁ = z₂`. -/
theorem example2_maximal_zeros_iff (q : TauCeti.CoordinateSpace 6) (ν : Fin 2) :
    (chetaevObstruction example2Covector (by omega) q ν 0 2 = 0 ∧
     chetaevObstruction example2Covector (by omega) q ν 0 3 = 0 ∧
     chetaevObstruction example2Covector (by omega) q ν 1 2 = 0 ∧
     chetaevObstruction example2Covector (by omega) q ν 1 3 = 0) ↔
      q 2 = q 3 ∨ q 4 = q 5 := by
  obtain ⟨_, h02, h03, h12, h13, _⟩ := example2_obstruction_entries q ν
  rw [h02, h03, h12, h13]
  simp [mul_eq_zero, sub_eq_zero]

end Example2Section

/-! ### Section 3.1.3, Example 3: Fixed Distance & Parallel Midpoint Velocity (`n = 4, κ = 2`) -/

section Example3Section

/-- Covector fields for Example 3 (`n = 4, κ = 2`): two planar points `P₁ = (q₀, q₁)`,
`P₂ = (q₂, q₃)` at fixed distance with midpoint velocity parallel to `P₁ P₂`. -/
def example3Covector : Fin 2 → TauCeti.CoordinateSpace 4 → TauCeti.CoordinateSpace 4
  | 0 => fun q ↦ WithLp.toLp 2 ![q 0 - q 2, q 1 - q 3, -(q 0 - q 2), -(q 1 - q 3)]
  | 1 => fun q ↦ WithLp.toLp 2 ![-(q 1 - q 3), q 0 - q 2, -(q 1 - q 3), q 0 - q 2]

/-- Definitional formula for `example3Covector`. -/
theorem example3Covector_def :
    example3Covector = fun ν q ↦
      match ν with
      | 0 => WithLp.toLp 2 ![q 0 - q 2, q 1 - q 3, -(q 0 - q 2), -(q 1 - q 3)]
      | 1 => WithLp.toLp 2 ![-(q 1 - q 3), q 0 - q 2, -(q 1 - q 3), q 0 - q 2] := by
  ext ν q i; fin_cases ν <;> rfl

private theorem example3_curl_eq (ν : Fin 2) (q : TauCeti.CoordinateSpace 4) (i j : Fin 4) :
    curlTensor example3Covector ν q i j =
      match ν with
      | 0 => 0
      | 1 =>
        if (i = 0 ∧ j = 1) ∨ (i = 3 ∧ j = 2) then -2
        else if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) then 2
        else 0 := by
  rw [curlTensor_apply]
  fin_cases ν <;> fin_cases i <;> fin_cases j <;>
    simp [example3Covector, coordDeriv_sub_proj] <;>
    norm_num

/-- Leading `2 × 2` minor for Example 3: `D_{1, 2}(q) = (q₀ - q₂)² + (q₁ - q₃)²`. -/
theorem example3_leadMinor (q : TauCeti.CoordinateSpace 4) :
    (constraintMatrix example3Covector q).leadMinor (by omega) =
      (q 0 - q 2) ^ 2 + (q 1 - q 3) ^ 2 := by
  rw [leadMinor_apply, pluckerMinor_def, pluckerSubmatrix_def, Matrix.det_fin_two]
  simp [constraintMatrix_apply, example3Covector]
  ring

/-- **Example 3**: `μ^(1)_{1, 2} = 0` (the first constraint is holonomic) and
`μ^(2)_{1, 2} = -4 ((q₀ - q₂)² + (q₁ - q₃)²)` (nonzero whenever the points are distinct). -/
theorem example3_obstruction_entries (q : TauCeti.CoordinateSpace 4) :
    chetaevObstruction example3Covector (by omega) q 0 0 1 = 0 ∧
    chetaevObstruction example3Covector (by omega) q 1 0 1 =
      -4 * ((q 0 - q 2) ^ 2 + (q 1 - q 3) ^ 2) := by
  have hi0 : indIdx (by omega : 2 ≤ 4) 0 = 2 := Fin.ext (by simp [indIdx_apply])
  have hi1 : indIdx (by omega : 2 ≤ 4) 1 = 3 := Fin.ext (by simp [indIdx_apply])
  have h04 : (⟨0, by omega⟩ : Fin 4) = 0 := rfl
  have h14 : (⟨1, by omega⟩ : Fin 4) = 1 := rfl
  refine ⟨?_, ?_⟩
  · rw [obstruction_k2_formula, hi0, hi1, h04, h14]
    simp_rw [example3_curl_eq]
    simp
  · rw [obstruction_k2_formula, hi0, hi1, h04, h14]
    simp_rw [example3_curl_eq]
    simp [Matrix.pairMinor_eq, example3Covector]
    ring

/-- **Example 3 (nonlinear equal-speed consequence)**: whenever `D_{1, 2}(q) = (q₀ - q₂)² +`
`(q₁ - q₃)² ≠ 0` (`L > 0`), every admissible velocity `v` satisfies `v₀² + v₁² = v₂² + v₃²`
(`|Ṗ₁| = |Ṗ₂|`). -/
theorem example3_implies_equal_speeds (q v : TauCeti.CoordinateSpace 4)
    (hD : (q 0 - q 2) ^ 2 + (q 1 - q 3) ^ 2 ≠ 0)
    (hv : IsAdmissibleVelocity example3Covector q v) :
    v 0 ^ 2 + v 1 ^ 2 = v 2 ^ 2 + v 3 ^ 2 := by
  have h0 := (isAdmissibleVelocity_iff example3Covector q v).mp hv 0
  have h1 := (isAdmissibleVelocity_iff example3Covector q v).mp hv 1
  rw [linearConstraint_apply, Fin.sum_univ_four] at h0 h1
  have h0' : (q 0 - q 2) * v 0 + (q 1 - q 3) * v 1 +
      (-(q 0 - q 2) * v 2) + (-(q 1 - q 3) * v 3) = 0 := by
    simpa [example3Covector] using h0
  have h1' : -(q 1 - q 3) * v 0 + (q 0 - q 2) * v 1 +
      (-(q 1 - q 3) * v 2) + (q 0 - q 2) * v 3 = 0 := by
    simpa [example3Covector] using h1
  have hmul : ((q 0 - q 2) ^ 2 + (q 1 - q 3) ^ 2) *
      (v 0 ^ 2 + v 1 ^ 2 - (v 2 ^ 2 + v 3 ^ 2)) = 0 := by
    linear_combination
      (q 0 - q 2) * (v 0 + v 2) * h0' + (q 0 - q 2) * (v 1 - v 3) * h1' +
      (q 1 - q 3) * (v 1 + v 3) * h0' - (q 1 - q 3) * (v 0 - v 2) * h1'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hD)

end Example3Section

/-! ### Section 3.1.3, Example 4: Normal/Longitudinal Planar Velocities (`n = 4, κ = 2`) -/

section Example4Section

/-- Covector fields for Example 4 (`n = 4, κ = 2`): `Ṗ₁ ⊥ P₁P₂` and `Ṗ₂ ∥ P₁P₂` with
`q = (x₁, x₂, y₁, y₂)`. -/
def example4Covector : Fin 2 → TauCeti.CoordinateSpace 4 → TauCeti.CoordinateSpace 4
  | 0 => fun q ↦ WithLp.toLp 2 ![q 0 - q 1, 0, q 2 - q 3, 0]
  | 1 => fun q ↦ WithLp.toLp 2 ![0, q 2 - q 3, 0, -(q 0 - q 1)]

/-- Definitional formula for `example4Covector`. -/
theorem example4Covector_def :
    example4Covector = fun ν q ↦
      match ν with
      | 0 => WithLp.toLp 2 ![q 0 - q 1, 0, q 2 - q 3, 0]
      | 1 => WithLp.toLp 2 ![0, q 2 - q 3, 0, -(q 0 - q 1)] := by
  ext ν q i; fin_cases ν <;> rfl

private theorem example4_curl_eq (ν : Fin 2) (q : TauCeti.CoordinateSpace 4) (i j : Fin 4) :
    curlTensor example4Covector ν q i j =
      match ν with
      | 0 =>
        if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then -1
        else if (i = 1 ∧ j = 0) ∨ (i = 3 ∧ j = 2) then 1
        else 0
      | 1 =>
        if (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) then 1
        else if (i = 3 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then -1
        else if i = 1 ∧ j = 3 then -2
        else if i = 3 ∧ j = 1 then 2
        else 0 := by
  rw [curlTensor_apply]
  fin_cases ν <;> fin_cases i <;> fin_cases j <;>
    simp [example4Covector, coordDeriv_sub_proj, coordDeriv_const] <;>
    norm_num

/-- Leading `2 × 2` minor for Example 4: `D_{1, 2}(q) = (q₀ - q₁)(q₂ - q₃)`. -/
theorem example4_leadMinor (q : TauCeti.CoordinateSpace 4) :
    (constraintMatrix example4Covector q).leadMinor (by omega) = (q 0 - q 1) * (q 2 - q 3) := by
  rw [leadMinor_apply, pluckerMinor_def, pluckerSubmatrix_def, Matrix.det_fin_two]
  simp [constraintMatrix_apply, example4Covector]

/-- **Example 4 (sharp repaired statement)**: for the first constraint (`ν = 0`, where
`A^(0)_{0, 1} = A^(0)_{2, 3} = -1` and `D_{2, 3} = -D_{0, 1}` cancel in `\eqref{mu_final_k2}`),
`μ^(0)_{0, 1}(q) = 0`, whereas for the second constraint (`ν = 1`),
`μ^(1)_{0, 1}(q) = (q₀ - q₁)² + (q₂ - q₃)²`. -/
theorem example4_obstruction_entries (q : TauCeti.CoordinateSpace 4) :
    chetaevObstruction example4Covector (by omega) q 0 0 1 = 0 ∧
    chetaevObstruction example4Covector (by omega) q 1 0 1 =
      (q 0 - q 1) ^ 2 + (q 2 - q 3) ^ 2 := by
  have hi0 : indIdx (by omega : 2 ≤ 4) 0 = 2 := Fin.ext (by simp [indIdx_apply])
  have hi1 : indIdx (by omega : 2 ≤ 4) 1 = 3 := Fin.ext (by simp [indIdx_apply])
  have h04 : (⟨0, by omega⟩ : Fin 4) = 0 := rfl
  have h14 : (⟨1, by omega⟩ : Fin 4) = 1 := rfl
  refine ⟨?_, ?_⟩
  · rw [obstruction_k2_formula, hi0, hi1, h04, h14]
    simp_rw [example4_curl_eq]
    simp [Matrix.pairMinor_eq, example4Covector]
    ring
  · rw [obstruction_k2_formula, hi0, hi1, h04, h14]
    simp_rw [example4_curl_eq]
    simp [Matrix.pairMinor_eq, example4Covector]
    ring

/-- **Example 4 (counterexample to the swapped index assignment in `arXiv:2602.03869v1` §3.1.3)**:
at `q₀ = (1, 0, 1, 0)`, `D_{1, 2}(q₀) = 1 ≠ 0`, yet `μ^(0)_{0, 1}(q₀) = 0 ≠ 2` and
`μ^(1)_{0, 1}(q₀) = 2 ≠ 0`. -/
theorem example4_swapped_assignment_counterexample :
    let q₀ : TauCeti.CoordinateSpace 4 := WithLp.toLp 2 ![1, 0, 1, 0]
    (constraintMatrix example4Covector q₀).leadMinor (by omega) ≠ 0 ∧
    chetaevObstruction example4Covector (by omega) q₀ 0 0 1 ≠
      (q₀ 0 - q₀ 1) ^ 2 + (q₀ 2 - q₀ 3) ^ 2 ∧
    chetaevObstruction example4Covector (by omega) q₀ 1 0 1 ≠ 0 := by
  intro q₀
  obtain ⟨h0, h1⟩ := example4_obstruction_entries q₀
  have hD : (constraintMatrix example4Covector q₀).leadMinor (by omega) = 1 := by
    rw [example4_leadMinor]; simp [q₀]
  have hval : (q₀ 0 - q₀ 1) ^ 2 + (q₀ 2 - q₀ 3) ^ 2 = 2 := by
    simp [q₀]; norm_num
  rw [hD, h0, h1, hval]
  norm_num

/-- **Example 4 (orthogonality of velocities)**: whenever `(q₀ - q₁)(q₂ - q₃) ≠ 0`, every
admissible velocity `v` satisfies `v₀ v₁ + v₂ v₃ = 0` (`Ṗ₁ · Ṗ₂ = 0`). -/
theorem example4_implies_orthogonal_velocities (q v : TauCeti.CoordinateSpace 4)
    (hD : (q 0 - q 1) * (q 2 - q 3) ≠ 0)
    (hv : IsAdmissibleVelocity example4Covector q v) :
    v 0 * v 1 + v 2 * v 3 = 0 := by
  have h0 := (isAdmissibleVelocity_iff example4Covector q v).mp hv 0
  have h1 := (isAdmissibleVelocity_iff example4Covector q v).mp hv 1
  rw [linearConstraint_apply, Fin.sum_univ_four] at h0 h1
  have h0' : (q 0 - q 1) * v 0 + (q 2 - q 3) * v 2 = 0 := by
    simpa [example4Covector] using h0
  have h1' : (q 2 - q 3) * v 1 + (-(q 0 - q 1) * v 3) = 0 := by
    simpa [example4Covector] using h1
  have hx : q 0 - q 1 ≠ 0 := left_ne_zero_of_mul hD
  have hmul : (q 0 - q 1) * (v 0 * v 1 + v 2 * v 3) = 0 := by
    linear_combination v 1 * h0' - v 2 * h1'
  exact (mul_eq_zero.mp hmul).resolve_left hx

end Example4Section

/-! ### Section 3.1.3, Example 5: Direct Planar Verification (`n = 2, κ = 1`) -/

section Example5Section

/-- **Example 5 (`n = 2, κ = 1`)**: direct verification that for any nondegenerate planar linear
constraint `a_{0, 0} v₀ + a_{0, 1} v₁ = 0` (`a 0 q ≠ 0`), every admissible `v` and `δq` are
parallel and therefore satisfy `∑_{i, j} A^(0)_{i, j} v_j δq_i = 0`. -/
theorem example5_n2_k1_direct
    (a : Fin 1 → TauCeti.CoordinateSpace 2 → TauCeti.CoordinateSpace 2)
    (q v : TauCeti.CoordinateSpace 2) (ha : a 0 q ≠ 0)
    (hv : IsAdmissibleVelocity a q v) :
    IsPfaffianChetaevOrthogonal a q v 0 := by
  rw [isPfaffianChetaevOrthogonal_iff]
  intro δq hδq
  have hv0 := (isAdmissibleVelocity_iff a q v).mp hv 0
  have hδq0 := (isAdmissibleVelocity_iff a q δq).mp hδq 0
  rw [linearConstraint_apply, Fin.sum_univ_two] at hv0 hδq0
  rw [Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, curlTensor_self, zero_mul, add_zero, zero_add]
  rw [curlTensor_skew a 0 q 0 1]
  have hdet : a 0 q 0 * (v 1 * δq 0 - v 0 * δq 1) = 0 := by
    linear_combination v 1 * hδq0 - δq 1 * hv0
  have hdet2 : a 0 q 1 * (v 1 * δq 0 - v 0 * δq 1) = 0 := by
    linear_combination δq 0 * hv0 - v 0 * hδq0
  by_cases ha0 : a 0 q 0 = 0
  · have ha1 : a 0 q 1 ≠ 0 := fun h1 ↦ ha (by ext i; fin_cases i <;> simp [ha0, h1])
    have h0 := (mul_eq_zero.mp hdet2).resolve_left ha1
    linear_combination curlTensor a 0 q 0 1 * h0
  · have h0 := (mul_eq_zero.mp hdet).resolve_left ha0
    linear_combination curlTensor a 0 q 0 1 * h0

end Example5Section

/-! ### Section 4.1, Example 6: Wheeled Vehicle No-Skidding & No-Slipping (`n = 3`) -/

section Example6Section

/-- Single no-skidding constraint for a planar wheeled vehicle (`n = 3, κ = 1`):
`q̇₁ sin q₃ - q̇₂ cos q₃ = 0`. -/
noncomputable def skateNoSkidCovector :
    Fin 1 → TauCeti.CoordinateSpace 3 → TauCeti.CoordinateSpace 3 :=
  fun _ q ↦ WithLp.toLp 2 ![Real.sin (q 2), -Real.cos (q 2), 0]

/-- Definitional formula for `skateNoSkidCovector`. -/
theorem skateNoSkidCovector_def :
    skateNoSkidCovector = fun _ q ↦ WithLp.toLp 2 ![Real.sin (q 2), -Real.cos (q 2), 0] := by rfl

/-- Evaluation of `skateNoSkidCovector`. -/
@[simp, grind =]
theorem skateNoSkidCovector_apply (ν : Fin 1) (q : TauCeti.CoordinateSpace 3) :
    skateNoSkidCovector ν q = WithLp.toLp 2 ![Real.sin (q 2), -Real.cos (q 2), 0] := by rfl

private theorem skateNoSkid_coordDeriv_sin (q : TauCeti.CoordinateSpace 3) (m : Fin 3) :
    TauCeti.coordinateDeriv [m] (fun x : TauCeti.CoordinateSpace 3 ↦ Real.sin (x 2)) q =
      if m = 2 then Real.cos (q 2) else 0 := by
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  have hproj : HasFDerivAt (fun x : TauCeti.CoordinateSpace 3 ↦ x 2)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2) q :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2).hasFDerivAt
  have hcomp : HasFDerivAt (fun x : TauCeti.CoordinateSpace 3 ↦ Real.sin (x 2))
      (Real.cos (q 2) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2) q :=
    HasDerivAt.comp_hasFDerivAt (h₂ := Real.sin) q (Real.hasDerivAt_sin (q 2)) hproj
  rw [hcomp.fderiv]
  fin_cases m <;> simp

private theorem skateNoSkid_coordDeriv_negcos (q : TauCeti.CoordinateSpace 3) (m : Fin 3) :
    TauCeti.coordinateDeriv [m] (fun x : TauCeti.CoordinateSpace 3 ↦ -Real.cos (x 2)) q =
      if m = 2 then Real.sin (q 2) else 0 := by
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  have hproj : HasFDerivAt (fun x : TauCeti.CoordinateSpace 3 ↦ x 2)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2) q :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2).hasFDerivAt
  have hcomp_cos : HasFDerivAt (fun x : TauCeti.CoordinateSpace 3 ↦ Real.cos (x 2))
      ((-Real.sin (q 2)) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2) q :=
    HasDerivAt.comp_hasFDerivAt (h₂ := Real.cos) q (Real.hasDerivAt_cos (q 2)) hproj
  have hcomp_neg : HasFDerivAt (fun x : TauCeti.CoordinateSpace 3 ↦ -Real.cos (x 2))
      (-((-Real.sin (q 2)) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2)) q :=
    hcomp_cos.neg
  rw [hcomp_neg.fderiv]
  fin_cases m <;> simp

private theorem skateNoSkid_curl_eq (q : TauCeti.CoordinateSpace 3) (i j : Fin 3) :
    curlTensor skateNoSkidCovector 0 q i j =
      if i = 0 ∧ j = 2 then Real.cos (q 2)
      else if i = 2 ∧ j = 0 then -Real.cos (q 2)
      else if i = 1 ∧ j = 2 then Real.sin (q 2)
      else if i = 2 ∧ j = 1 then -Real.sin (q 2)
      else 0 := by
  rw [curlTensor_apply]
  fin_cases i <;> fin_cases j <;>
    simp [skateNoSkidCovector_apply, skateNoSkid_coordDeriv_sin, skateNoSkid_coordDeriv_negcos,
      coordDeriv_const]

/-- **Example 6 (3D curl formula)**: `∇ ∧ a₁(q) = (-sin q₃, cos q₃, 0)` for
`a₁(q) = (sin q₃, -cos q₃, 0)`. -/
theorem example6_no_skid_curl3D (q : TauCeti.CoordinateSpace 3) :
    curl3D (skateNoSkidCovector 0) q =
      WithLp.toLp 2 ![-Real.sin (q 2), Real.cos (q 2), 0] := by
  ext i
  rw [curl3D_apply]
  fin_cases i <;>
    simp [skateNoSkidCovector_apply, skateNoSkid_coordDeriv_sin, skateNoSkid_coordDeriv_negcos,
      coordDeriv_const]

/-- **Example 6 (`κ = 1` helicity)**: `a₁(q) · (∇ ∧ a₁(q)) = -1 ≠ 0`. -/
theorem example6_no_skid_helicity (q : TauCeti.CoordinateSpace 3) :
    inner ℝ (skateNoSkidCovector 0 q) (curl3D (skateNoSkidCovector 0) q) = -1 := by
  rw [example6_no_skid_curl3D, PiLp.inner_apply, Fin.sum_univ_three]
  simp [skateNoSkidCovector_apply, RCLike.inner_apply]
  linarith [Real.sin_sq_add_cos_sq (q 2)]

/-- **Example 6 (`κ = 1` failure of Chetaev orthogonality)**: at every configuration `q ∈ ℝ³`,
the forward velocity `v = (cos q₃, sin q₃, 0)` is admissible yet violates Chetaev orthogonality. -/
theorem example6_no_skid_not_orthogonal (q : TauCeti.CoordinateSpace 3) :
    ∃ v : TauCeti.CoordinateSpace 3,
      IsAdmissibleVelocity skateNoSkidCovector q v ∧
      ¬IsPfaffianChetaevOrthogonal skateNoSkidCovector q v 0 := by
  refine ⟨WithLp.toLp 2 ![Real.cos (q 2), Real.sin (q 2), 0], ?_, ?_⟩
  · rw [isAdmissibleVelocity_iff]
    intro μ; fin_cases μ
    rw [linearConstraint_apply, Fin.sum_univ_three]
    simp [skateNoSkidCovector_apply]; ring
  · rw [isPfaffianChetaevOrthogonal_iff]
    intro h
    have hδq : IsAdmissibleVelocity skateNoSkidCovector q (WithLp.toLp 2 ![0, 0, 1]) := by
      rw [isAdmissibleVelocity_iff]
      intro μ; fin_cases μ
      rw [linearConstraint_apply, Fin.sum_univ_three]
      simp [skateNoSkidCovector_apply]
    have h0 := h (WithLp.toLp 2 ![0, 0, 1]) hδq
    rw [Fin.sum_univ_three] at h0
    simp_rw [Fin.sum_univ_three, skateNoSkid_curl_eq] at h0
    simp at h0
    linarith [Real.sin_sq_add_cos_sq (q 2)]

/-- **Example 6 (`\label{derlagrex6}`, explicit Lagrangian-derivative pairing)**: along any curve
`q` with `q'(t) = v(t)`, `∑_{i=1}^3 𝒟ᵢ g₁(t) δqᵢ = v₃ cos q₃ δq₁ + v₃ sin q₃ δq₂ -`
`(v₁ cos q₃ + v₂ sin q₃) δq₃`. -/
theorem example6_no_skid_lagrangian_pairing
    (q v : ℝ → TauCeti.CoordinateSpace 3) (t : ℝ)
    (hq : HasDerivAt q (v t) t) (δq : TauCeti.CoordinateSpace 3) :
    ∑ i : Fin 3,
        lagrangianDeriv (fun _ p ↦ linearConstraint skateNoSkidCovector 0 p.1 p.2) q v t i *
          δq i =
      v t 2 * Real.cos (q t 2) * δq 0 + v t 2 * Real.sin (q t 2) * δq 1 -
        (v t 0 * Real.cos (q t 2) + v t 1 * Real.sin (q t 2)) * δq 2 := by
  have ha : ∀ j : Fin 3, Differentiable ℝ (fun x ↦ skateNoSkidCovector 0 x j) := by
    intro j
    have hp2 : Differentiable ℝ (fun x : TauCeti.CoordinateSpace 3 ↦ x 2) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2).differentiable
    fin_cases j
    · change Differentiable ℝ (fun x : TauCeti.CoordinateSpace 3 ↦ Real.sin (x 2))
      exact hp2.sin
    · change Differentiable ℝ (fun x : TauCeti.CoordinateSpace 3 ↦ -Real.cos (x 2))
      exact hp2.cos.neg
    · change Differentiable ℝ (fun _ : TauCeti.CoordinateSpace 3 ↦ (0 : ℝ))
      exact differentiable_const (0 : ℝ)
  simp_rw [linear_constraint_lagrangian_deriv skateNoSkidCovector q v t 0 ha hq]
  rw [Fin.sum_univ_three]
  simp_rw [Fin.sum_univ_three, skateNoSkid_curl_eq]
  norm_num
  ring

/-- Coupling of the no-skidding covector `a₁(q) = (sin q₃, -cos q₃, 0)` with an arbitrary second
linear constraint covector `a₂(q)` on `ℝ³` (`n = 3, κ = 2`). -/
noncomputable def skateCoupledCovector
    (a₂ : TauCeti.CoordinateSpace 3 → TauCeti.CoordinateSpace 3) :
    Fin 2 → TauCeti.CoordinateSpace 3 → TauCeti.CoordinateSpace 3
  | 0 => skateNoSkidCovector 0
  | 1 => a₂

/-- Definitional formula for `skateCoupledCovector`. -/
theorem skateCoupledCovector_def (a₂ : TauCeti.CoordinateSpace 3 → TauCeti.CoordinateSpace 3) :
    skateCoupledCovector a₂ = fun ν ↦
      match ν with
      | 0 => skateNoSkidCovector 0
      | 1 => a₂ := by
  ext ν q i; fin_cases ν <;> rfl

/-- **Example 6 (`κ = 2` coupling with any linearly independent second constraint)**: adjoining
any second linear constraint `a₂` on `ℝ³` linearly independent from `a₁(q) = (sin q₃, -cos q₃, 0)`
places the system in `n = 3, κ = 2`, so `μ^(ν)_{1, 2} = 0` and Chetaev orthogonality holds
unconditionally for every admissible velocity. -/
theorem example6_coupled_with_any_second_constraint
    (a₂ : TauCeti.CoordinateSpace 3 → TauCeti.CoordinateSpace 3)
    (q v : TauCeti.CoordinateSpace 3)
    (hlin : LinearIndependent ℝ (fun μ : Fin 2 ↦ skateCoupledCovector a₂ μ q))
    (ν : Fin 2) :
    chetaevObstruction (skateCoupledCovector a₂) (by omega) q ν 0 0 = 0 ∧
    (IsAdmissibleVelocity (skateCoupledCovector a₂) q v →
      IsPfaffianChetaevOrthogonal (skateCoupledCovector a₂) q v ν) :=
  ⟨obstruction_codim_one_zero (skateCoupledCovector a₂) (by omega) rfl q ν 0 0,
    fun hv ↦ n3_k2_unconditional_span_return (skateCoupledCovector a₂) q hlin v hv ν⟩

/-- Coupled no-skidding and no-longitudinal-slipping constraints (`n = 3, κ = 2`) for a wheeled
vehicle of wheel radius `r`: `g₁ = q̇₁ sin q₃ - q̇₂ cos q₃ = 0` and
`g₂ = q̇₁ cos q₃ + q̇₂ sin q₃ - r q̇₃ = 0`. -/
noncomputable def skateNoSkidNoSlipCovector (r : ℝ) :
    Fin 2 → TauCeti.CoordinateSpace 3 → TauCeti.CoordinateSpace 3
  | 0 => fun q ↦ WithLp.toLp 2 ![Real.sin (q 2), -Real.cos (q 2), 0]
  | 1 => fun q ↦ WithLp.toLp 2 ![Real.cos (q 2), Real.sin (q 2), -r]

/-- Definitional formula for `skateNoSkidNoSlipCovector`. -/
theorem skateNoSkidNoSlipCovector_def (r : ℝ) :
    skateNoSkidNoSlipCovector r = fun ν q ↦
      match ν with
      | 0 => WithLp.toLp 2 ![Real.sin (q 2), -Real.cos (q 2), 0]
      | 1 => WithLp.toLp 2 ![Real.cos (q 2), Real.sin (q 2), -r] := by
  ext ν q i; fin_cases ν <;> rfl

/-- **Example 6 (coupled no-skidding and no-slipping system)**: for every wheel radius `r ∈ ℝ`
and configuration `q ∈ ℝ³`, `D_{1, 2}(q) = 1 ≠ 0`, `μ^(ν)_{1, 2}(q) = 0`, and Chetaev
orthogonality holds for every admissible velocity `v`. -/
theorem example6_no_skid_no_slip (r : ℝ) (q v : TauCeti.CoordinateSpace 3) (ν : Fin 2) :
    (constraintMatrix (skateNoSkidNoSlipCovector r) q).leadMinor (by omega) = 1 ∧
    chetaevObstruction (skateNoSkidNoSlipCovector r) (by omega) q ν 0 0 = 0 ∧
    (IsAdmissibleVelocity (skateNoSkidNoSlipCovector r) q v →
      IsPfaffianChetaevOrthogonal (skateNoSkidNoSlipCovector r) q v ν) := by
  have hl0 : Fin.castLE (by omega : 2 ≤ 3) 0 = 0 := rfl
  have hl1 : Fin.castLE (by omega : 2 ≤ 3) 1 = 1 := rfl
  have hD : (constraintMatrix (skateNoSkidNoSlipCovector r) q).leadMinor (by omega) = 1 := by
    rw [leadMinor_apply, pluckerMinor_def, pluckerSubmatrix_def, Matrix.det_fin_two]
    simp only [submatrix_apply, id_eq, constraintMatrix_apply, hl0, hl1, skateNoSkidNoSlipCovector,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [Real.sin_sq_add_cos_sq (q 2)]
  have hobs : ∀ (μ : Fin 2) (i j : Fin 1),
      chetaevObstruction (skateNoSkidNoSlipCovector r) (by omega) q μ i j = 0 :=
    fun μ i j ↦ obstruction_codim_one_zero (skateNoSkidNoSlipCovector r) (by omega) rfl q μ i j
  refine ⟨hD, hobs ν 0 0, fun hv ↦ ?_⟩
  exact (theorem1_chetaev_obstruction_iff (skateNoSkidNoSlipCovector r) (by omega) q
    (by rw [hD]; exact one_ne_zero)).2 hobs v hv ν

end Example6Section

end Papers.arxiv_2602_03869
