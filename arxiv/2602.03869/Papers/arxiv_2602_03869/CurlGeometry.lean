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

public import Papers.arxiv_2602_03869.SpecialCases
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Geometric Interpretation in `ℝⁿ` and Three-Dimensional Curl Criterion

Formalization of Section 4 and Section 4.1 (including Figures 1 and 2, `n3k12.pdf` and `nk.pdf`)
of Federico Talamucci, *"On the commutation of variation and differentiation in nonholonomic
Systems: A Chetaev-based approach"* (`arXiv:2602.03869v1`).

## Main declarations

- **General geometric interpretation in `ℝⁿ` (Section 4, Remark 2 & Figure 2)**:
  `Papers.arxiv_2602_03869.admissible_vel_mem_orthogonal_span`,
  `Papers.arxiv_2602_03869.curl_tensor_mulVec_orthogonal_self`,
  `Papers.arxiv_2602_03869.pfaffian_chetaev_orth_iff_curl_mulVec_mem_span`,
  `Papers.arxiv_2602_03869.codim_one_span_return_by_dimension`.
- **Three-dimensional curl representation and helicity criterion (Section 4.1 & Figure 1)**:
  `Papers.arxiv_2602_03869.cross3D`,
  `Papers.arxiv_2602_03869.curl3D`,
  `Papers.arxiv_2602_03869.curl_tensor_eq_curl3D_cross`,
  `Papers.arxiv_2602_03869.curl_mulVec_orthogonal_curl3D`,
  `Papers.arxiv_2602_03869.zero_curl3D_implies_span_return`,
  `Papers.arxiv_2602_03869.n3_k1_chetaev_orth_iff_helicity_zero`,
  `Papers.arxiv_2602_03869.n3_k1_obstruction_eq_helicity`,
  `Papers.arxiv_2602_03869.n3_k2_unconditional_span_return`.

## Source correspondence

* `derlagrarxiv.tex` (`arXiv:2602.03869v1`):
  - Section 4 (`\label{inf1}`–`\label{inf3}`, `Remark 2`, Figure 2 `nk.pdf`):
    `admissible_vel_mem_orthogonal_span`, `curl_tensor_mulVec_orthogonal_self`,
    `pfaffian_chetaev_orth_iff_curl_mulVec_mem_span`, `codim_one_span_return_by_dimension`.
  - Section 4.1 (`\label{anabla}`–`\label{a1wedge}`, `Remark 3`, Figure 1 `n3k12.pdf`):
    `cross3D`, `curl3D`, `curl_tensor_eq_curl3D_cross`, `curl_mulVec_orthogonal_curl3D`,
    `zero_curl3D_implies_span_return`, `n3_k1_chetaev_orth_iff_helicity_zero`,
    `n3_k1_obstruction_eq_helicity`, `n3_k2_unconditional_span_return`.
-/

public section

namespace Papers.arxiv_2602_03869

open Finset Matrix

/-! ### Section 4 & Figure 2: General Geometric Interpretation in `ℝⁿ` -/

section GeneralGeometrySection

variable {κ n : ℕ}

/-- **Section 4**: kinematic admissibility `IsAdmissibleVelocity a q v` is
equivalent to orthogonality of `v` to the constraint subspace `span {a₁(q), …, a_κ(q)}`. -/
theorem admissible_vel_mem_orthogonal_span
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (q v : TauCeti.CoordinateSpace n) :
    IsAdmissibleVelocity a q v ↔ v ∈ (Submodule.span ℝ (Set.range fun μ ↦ a μ q))ᗮ :=
  isAdmissibleVelocity_iff_mem_orthogonal a q v

/-- **Section 4**: because `A^(ν)(q)` is skew-symmetric, the vector `A^(ν)(q) v`
is orthogonal to `v` for every `v ∈ ℝⁿ`. -/
theorem curl_tensor_mulVec_orthogonal_self
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (ν : Fin κ) (q v : TauCeti.CoordinateSpace n) :
    inner ℝ v (WithLp.toLp 2 (fun i : Fin n ↦ ∑ j : Fin n, curlTensor a ν q i j * v j)) = 0 := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  have hsum : (∑ i : Fin n, (∑ j : Fin n, curlTensor a ν q i j * v j) * v i) =
      ∑ i : Fin n, ∑ j : Fin n, curlTensor a ν q i j * v j * v i :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul _ _ _
  rw [hsum]
  have hswap : (∑ i : Fin n, ∑ j : Fin n, curlTensor a ν q i j * v j * v i) =
      -∑ i : Fin n, ∑ j : Fin n, curlTensor a ν q i j * v j * v i := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [curlTensor_skew a ν q i j]; ring
  linarith

/-- **Section 4 (`\label{inf3}`, Figure 2 `nk.pdf`)**: `IsPfaffianChetaevOrthogonal a q v ν` holds
if and only if `A^(ν)(q) v` returns to the constraint subspace `span {a₁(q), …, a_κ(q)}`. -/
theorem pfaffian_chetaev_orth_iff_curl_mulVec_mem_span
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (q v : TauCeti.CoordinateSpace n) (ν : Fin κ) :
    IsPfaffianChetaevOrthogonal a q v ν ↔
      WithLp.toLp 2 (fun i : Fin n ↦ ∑ j : Fin n, curlTensor a ν q i j * v j) ∈
        Submodule.span ℝ (Set.range fun μ ↦ a μ q) := by
  rw [linear_main_problem_iff_curl_in_span, Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr fun ρ ↦ ?_
  rw [PiLp.ext_iff]
  simp [eq_comm]

/-- **Section 4, Remark 2 (dimensional codimension-one span-return)**: when `n = κ + 1` and
`a₁(q), …, a_κ(q)` are linearly independent, `dim (span {a_μ(q)})ᗮ = 1`, so for every admissible
velocity `v`, the vector `A^(ν)(q) v` (being orthogonal to `v`) automatically belongs to
`span {a_μ(q)}`. -/
theorem codim_one_span_return_by_dimension
    (a : Fin κ → TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (hcodim : n = κ + 1) (q : TauCeti.CoordinateSpace n)
    (hlin : LinearIndependent ℝ (fun μ : Fin κ ↦ a μ q))
    (v : TauCeti.CoordinateSpace n) (hv : IsAdmissibleVelocity a q v) (ν : Fin κ) :
    IsPfaffianChetaevOrthogonal a q v ν := by
  rw [pfaffian_chetaev_orth_iff_curl_mulVec_mem_span]
  set V : Submodule ℝ (TauCeti.CoordinateSpace n) := Submodule.span ℝ (Set.range fun μ ↦ a μ q)
  set w : TauCeti.CoordinateSpace n :=
    WithLp.toLp 2 (fun i : Fin n ↦ ∑ j : Fin n, curlTensor a ν q i j * v j)
  by_cases hv0 : v = 0
  · have hw0 : w = 0 := PiLp.ext fun i ↦ by simp [w, hv0]
    rw [hw0]; exact V.zero_mem
  · have hv_orth : v ∈ Vᗮ := (admissible_vel_mem_orthogonal_span a q v).1 hv
    have hV_dim : Module.finrank ℝ V = κ := by
      rw [finrank_span_eq_card hlin, Fintype.card_fin]
    have htot_dim : Module.finrank ℝ V + Module.finrank ℝ Vᗮ = n := by
      simpa using Submodule.finrank_add_finrank_orthogonal V
    have hVorth_dim : Module.finrank ℝ Vᗮ = 1 := by omega
    have hspan_le : Submodule.span ℝ ({v} : Set (TauCeti.CoordinateSpace n)) ≤ Vᗮ :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_orth)
    have hspan_dim :
        Module.finrank ℝ (Submodule.span ℝ ({v} : Set (TauCeti.CoordinateSpace n))) = 1 :=
      finrank_span_singleton hv0
    have hspan_eq : Submodule.span ℝ ({v} : Set (TauCeti.CoordinateSpace n)) = Vᗮ :=
      Submodule.eq_of_le_of_finrank_eq hspan_le (hspan_dim.trans hVorth_dim.symm)
    have hw_orth_v : w ∈ (Submodule.span ℝ ({v} : Set (TauCeti.CoordinateSpace n)))ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]
      exact curl_tensor_mulVec_orthogonal_self a ν q v
    rw [hspan_eq] at hw_orth_v
    exact V.orthogonal_orthogonal.le hw_orth_v

end GeneralGeometrySection

/-! ### Section 4.1 & Figure 1: Three-Dimensional Curl and Helicity Criterion -/

section ThreeDimSection

/-- Cross product `u ∧ w` on `TauCeti.CoordinateSpace 3`, lifted from Mathlib's `crossProduct`. -/
def cross3D (u w : TauCeti.CoordinateSpace 3) : TauCeti.CoordinateSpace 3 :=
  WithLp.toLp 2 (crossProduct u.ofLp w.ofLp)

/-- Definitional formula for `cross3D` in terms of `crossProduct`. -/
theorem cross3D_def (u w : TauCeti.CoordinateSpace 3) :
    cross3D u w = WithLp.toLp 2 (crossProduct u.ofLp w.ofLp) := by rfl

/-- Explicit coordinate formula for `cross3D`. -/
@[simp, grind =]
theorem cross3D_apply (u w : TauCeti.CoordinateSpace 3) :
    cross3D u w =
      WithLp.toLp 2 ![u 1 * w 2 - u 2 * w 1, u 2 * w 0 - u 0 * w 2, u 0 * w 1 - u 1 * w 0] := by
  rw [cross3D_def, cross_apply]

/-- Three-dimensional curl `∇ ∧ f(q)` of a vector field `f : ℝ³ → ℝ³`. -/
noncomputable def curl3D (f : TauCeti.CoordinateSpace 3 → TauCeti.CoordinateSpace 3)
    (q : TauCeti.CoordinateSpace 3) : TauCeti.CoordinateSpace 3 :=
  WithLp.toLp 2
    ![TauCeti.coordinateDeriv [1] (fun x ↦ f x 2) q -
        TauCeti.coordinateDeriv [2] (fun x ↦ f x 1) q,
      TauCeti.coordinateDeriv [2] (fun x ↦ f x 0) q -
        TauCeti.coordinateDeriv [0] (fun x ↦ f x 2) q,
      TauCeti.coordinateDeriv [0] (fun x ↦ f x 1) q -
        TauCeti.coordinateDeriv [1] (fun x ↦ f x 0) q]

/-- Definitional formula for `curl3D`. -/
theorem curl3D_def (f : TauCeti.CoordinateSpace 3 → TauCeti.CoordinateSpace 3)
    (q : TauCeti.CoordinateSpace 3) :
    curl3D f q = WithLp.toLp 2
      ![TauCeti.coordinateDeriv [1] (fun x ↦ f x 2) q -
          TauCeti.coordinateDeriv [2] (fun x ↦ f x 1) q,
        TauCeti.coordinateDeriv [2] (fun x ↦ f x 0) q -
          TauCeti.coordinateDeriv [0] (fun x ↦ f x 2) q,
        TauCeti.coordinateDeriv [0] (fun x ↦ f x 1) q -
          TauCeti.coordinateDeriv [1] (fun x ↦ f x 0) q] := by rfl

/-- Coordinate evaluation of `curl3D`. -/
@[simp, grind =]
theorem curl3D_apply (f : TauCeti.CoordinateSpace 3 → TauCeti.CoordinateSpace 3)
    (q : TauCeti.CoordinateSpace 3) :
    curl3D f q = WithLp.toLp 2
      ![TauCeti.coordinateDeriv [1] (fun x ↦ f x 2) q -
          TauCeti.coordinateDeriv [2] (fun x ↦ f x 1) q,
        TauCeti.coordinateDeriv [2] (fun x ↦ f x 0) q -
          TauCeti.coordinateDeriv [0] (fun x ↦ f x 2) q,
        TauCeti.coordinateDeriv [0] (fun x ↦ f x 1) q -
          TauCeti.coordinateDeriv [1] (fun x ↦ f x 0) q] := by rfl

/-- **Section 4.1**: in `ℝ³`, `A^(ν)(q) v = (∇ ∧ a_ν(q)) ∧ v`. -/
theorem curl_tensor_eq_curl3D_cross {κ : ℕ}
    (a : Fin κ → TauCeti.CoordinateSpace 3 → TauCeti.CoordinateSpace 3)
    (ν : Fin κ) (q v : TauCeti.CoordinateSpace 3) (i : Fin 3) :
    ∑ j : Fin 3, curlTensor a ν q i j * v j = cross3D (curl3D (a ν) q) v i := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> simp [curlTensor_apply, curl3D_apply, cross3D_apply] <;> ring

/-- **Figure 1 (`n3k12.pdf` upper caption)**: in `ℝ³`, `A^(ν)(q) v = (∇ ∧ a_ν(q)) ∧ v` is
orthogonal to the curl vector `∇ ∧ a_ν(q)`. -/
theorem curl_mulVec_orthogonal_curl3D {κ : ℕ}
    (a : Fin κ → TauCeti.CoordinateSpace 3 → TauCeti.CoordinateSpace 3)
    (ν : Fin κ) (q v : TauCeti.CoordinateSpace 3) :
    inner ℝ (curl3D (a ν) q)
      (WithLp.toLp 2 (fun i : Fin 3 ↦ ∑ j : Fin 3, curlTensor a ν q i j * v j)) = 0 := by
  have hvec : WithLp.toLp 2 (fun i : Fin 3 ↦ ∑ j : Fin 3, curlTensor a ν q i j * v j) =
      cross3D (curl3D (a ν) q) v :=
    PiLp.ext fun i ↦ curl_tensor_eq_curl3D_cross a ν q v i
  rw [hvec, cross3D_def, PiLp.inner_apply]
  simpa [dotProduct, RCLike.inner_apply, conj_trivial, mul_comm] using
    dot_self_cross (curl3D (a ν) q).ofLp v.ofLp

/-- **Section 4.1, Remark 3**: if `∇ ∧ a_ν(q) = 0`, then `A^(ν)(q) v = 0`, so Chetaev
orthogonality holds for every velocity `v`. -/
theorem zero_curl3D_implies_span_return {κ : ℕ}
    (a : Fin κ → TauCeti.CoordinateSpace 3 → TauCeti.CoordinateSpace 3)
    (ν : Fin κ) (q v : TauCeti.CoordinateSpace 3) (hcurl : curl3D (a ν) q = 0) :
    IsPfaffianChetaevOrthogonal a q v ν := by
  rw [pfaffian_chetaev_orth_iff_curl_mulVec_mem_span]
  have hw : WithLp.toLp 2 (fun i : Fin 3 ↦ ∑ j : Fin 3, curlTensor a ν q i j * v j) = 0 := by
    ext i
    change ∑ j : Fin 3, curlTensor a ν q i j * v j = 0
    rw [curl_tensor_eq_curl3D_cross, hcurl]
    fin_cases i <;> simp [cross3D_apply]
  rw [hw]
  exact Submodule.zero_mem _

/-- **Section 4.1 (`\label{nablak1}`, Figure 1 `n3k12.pdf` upper)**: for
`n = 3, κ = 1` with `a₀(q) ≠ 0`, Chetaev orthogonality holds for all admissible velocities
`v ∈ a₀(q)ᗮ` if and only if `⟨a₀(q), ∇ ∧ a₀(q)⟩ = 0`. -/
theorem n3_k1_chetaev_orth_iff_helicity_zero
    (a : Fin 1 → TauCeti.CoordinateSpace 3 → TauCeti.CoordinateSpace 3)
    (q : TauCeti.CoordinateSpace 3) (ha : a 0 q ≠ 0) :
    (∀ v : TauCeti.CoordinateSpace 3, IsAdmissibleVelocity a q v →
      IsPfaffianChetaevOrthogonal a q v 0) ↔
      inner ℝ (a 0 q) (curl3D (a 0) q) = 0 := by
  let u := a 0 q
  let c := curl3D (a 0) q
  have hinner_uc : inner ℝ u c = u 0 * c 0 + u 1 * c 1 + u 2 * c 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]; ring
  refine ⟨fun h ↦ ?_, fun hhel v hv ↦ ?_⟩
  · have hadm_cross : ∀ w : TauCeti.CoordinateSpace 3, IsAdmissibleVelocity a q (cross3D u w) := by
      intro w
      rw [isAdmissibleVelocity_iff]
      intro μ; fin_cases μ
      rw [linearConstraint_apply, Fin.sum_univ_three]
      simp only [cross3D_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      change u 0 * (u 1 * w 2 - u 2 * w 1) + u 1 * (u 2 * w 0 - u 0 * w 2) +
        u 2 * (u 0 * w 1 - u 1 * w 0) = 0
      ring
    have horth_cross : ∀ w : TauCeti.CoordinateSpace 3,
        inner ℝ (cross3D c (cross3D u w)) (cross3D u (cross3D u w)) = 0 := by
      intro w
      obtain ⟨ρ, hρ⟩ := (linear_main_problem_iff_curl_in_span a q (cross3D u w) 0).1
        (h (cross3D u w) (hadm_cross w))
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial]
      have h0 := hρ 0; have h1 := hρ 1; have h2 := hρ 2
      rw [curl_tensor_eq_curl3D_cross, Fin.sum_univ_one] at h0 h1 h2
      rw [h0, h1, h2]
      simp only [cross3D_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      change (u 1 * (u 0 * w 1 - u 1 * w 0) - u 2 * (u 2 * w 0 - u 0 * w 2)) * (ρ 0 * u 0) +
        (u 2 * (u 1 * w 2 - u 2 * w 1) - u 0 * (u 0 * w 1 - u 1 * w 0)) * (ρ 0 * u 1) +
        (u 0 * (u 2 * w 0 - u 0 * w 2) - u 1 * (u 1 * w 2 - u 2 * w 1)) * (ρ 0 * u 2) = 0
      ring
    have he0 := horth_cross (WithLp.toLp 2 ![1, 0, 0])
    have he1 := horth_cross (WithLp.toLp 2 ![0, 1, 0])
    have he2 := horth_cross (WithLp.toLp 2 ![0, 0, 1])
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
      cross3D_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at he0 he1 he2
    have hsum_sq :
        (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * (u 0 * c 0 + u 1 * c 1 + u 2 * c 2) = 0 := by
      linear_combination (1 / 2 : ℝ) * (he0 + he1 + he2)
    have hu_sq_ne : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 ≠ 0 := by
      intro hz1
      have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
      have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
      have h2 : u 2 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
      apply ha; ext i; fin_cases i <;> simp [u, h0, h1, h2]
    rw [hinner_uc]
    exact (mul_eq_zero.mp hsum_sq).resolve_left hu_sq_ne
  · rw [linear_main_problem_iff_curl_in_span]
    have hv0 : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = 0 := by
      have h := (isAdmissibleVelocity_iff a q v).mp hv 0
      rwa [linearConstraint_apply, Fin.sum_univ_three] at h
    rw [hinner_uc] at hhel
    have h01 : u 0 * (c 2 * v 0 - c 0 * v 2) = (c 1 * v 2 - c 2 * v 1) * u 1 := by
      linear_combination c 2 * hv0 - v 2 * hhel
    have h02 : u 0 * (c 0 * v 1 - c 1 * v 0) = (c 1 * v 2 - c 2 * v 1) * u 2 := by
      linear_combination v 1 * hhel - c 1 * hv0
    have h12 : u 1 * (c 0 * v 1 - c 1 * v 0) = (c 2 * v 0 - c 0 * v 2) * u 2 := by
      linear_combination c 0 * hv0 - v 0 * hhel
    have hdiv {x y z d : ℝ} (hd : d ≠ 0) (heq : d * x = y * z) : x = y / d * z := by
      calc x = d⁻¹ * (d * x) := by rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]
        _ = d⁻¹ * (y * z) := by rw [heq]
        _ = y / d * z := by ring
    have hcross0 : cross3D c v 0 = c 1 * v 2 - c 2 * v 1 := by simp [cross3D_apply]
    have hcross1 : cross3D c v 1 = c 2 * v 0 - c 0 * v 2 := by simp [cross3D_apply]
    have hcross2 : cross3D c v 2 = c 0 * v 1 - c 1 * v 0 := by simp [cross3D_apply]
    by_cases hu0 : u 0 = 0
    · by_cases hu1 : u 1 = 0
      · have hu2 : u 2 ≠ 0 := fun h2 ↦ ha (by ext i; fin_cases i <;> simp [u, hu0, hu1, h2])
        refine ⟨fun _ ↦ (c 0 * v 1 - c 1 * v 0) / u 2, fun i ↦ ?_⟩
        rw [curl_tensor_eq_curl3D_cross, Fin.sum_univ_one]
        fin_cases i
        · change cross3D c v 0 = (c 0 * v 1 - c 1 * v 0) / u 2 * u 0
          rw [hcross0]; exact hdiv hu2 (by linear_combination -h02)
        · change cross3D c v 1 = (c 0 * v 1 - c 1 * v 0) / u 2 * u 1
          rw [hcross1]; exact hdiv hu2 (by linear_combination -h12)
        · change cross3D c v 2 = (c 0 * v 1 - c 1 * v 0) / u 2 * u 2
          rw [hcross2]; exact hdiv hu2 (mul_comm _ _)
      · refine ⟨fun _ ↦ (c 2 * v 0 - c 0 * v 2) / u 1, fun i ↦ ?_⟩
        rw [curl_tensor_eq_curl3D_cross, Fin.sum_univ_one]
        fin_cases i
        · change cross3D c v 0 = (c 2 * v 0 - c 0 * v 2) / u 1 * u 0
          rw [hcross0]; exact hdiv hu1 (by linear_combination -h01)
        · change cross3D c v 1 = (c 2 * v 0 - c 0 * v 2) / u 1 * u 1
          rw [hcross1]; exact hdiv hu1 (mul_comm _ _)
        · change cross3D c v 2 = (c 2 * v 0 - c 0 * v 2) / u 1 * u 2
          rw [hcross2]; exact hdiv hu1 h12
    · refine ⟨fun _ ↦ (c 1 * v 2 - c 2 * v 1) / u 0, fun i ↦ ?_⟩
      rw [curl_tensor_eq_curl3D_cross, Fin.sum_univ_one]
      fin_cases i
      · change cross3D c v 0 = (c 1 * v 2 - c 2 * v 1) / u 0 * u 0
        rw [hcross0]; exact hdiv hu0 (mul_comm _ _)
      · change cross3D c v 1 = (c 1 * v 2 - c 2 * v 1) / u 0 * u 1
        rw [hcross1]; exact hdiv hu0 h01
      · change cross3D c v 2 = (c 1 * v 2 - c 2 * v 1) / u 0 * u 2
        rw [hcross2]; exact hdiv hu0 h02

/-- **Section 4.1 (`\label{a1wedge}` vs `\label{muk1}`)**: for `n = 3, κ = 1`, the single
obstruction component `μ^(0)_{0, 1}(q)` coincides with the helicity inner product
`⟨a₀(q), ∇ ∧ a₀(q)⟩`. -/
theorem n3_k1_obstruction_eq_helicity
    (a : Fin 1 → TauCeti.CoordinateSpace 3 → TauCeti.CoordinateSpace 3)
    (q : TauCeti.CoordinateSpace 3) :
    chetaevObstruction a (by omega) q 0 0 1 = inner ℝ (a 0 q) (curl3D (a 0) q) := by
  rw [obstruction_k1_formula, PiLp.inner_apply, Fin.sum_univ_three]
  have hi0 : indIdx (by omega : 1 ≤ 3) 0 = 1 := Fin.ext (by simp [indIdx_apply])
  have hi1 : indIdx (by omega : 1 ≤ 3) 1 = 2 := Fin.ext (by simp [indIdx_apply])
  have h0 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
  rw [hi0, hi1, h0]
  simp only [RCLike.inner_apply, conj_trivial, curlTensor_apply, curl3D_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- **Section 4.1 (`n = 3, κ = 2`, Figure 1 `n3k12.pdf` lower)**: for two linearly independent
covector fields `a₀(q), a₁(q)` in `ℝ³`, Chetaev orthogonality holds unconditionally for every
admissible velocity `v`. -/
theorem n3_k2_unconditional_span_return
    (a : Fin 2 → TauCeti.CoordinateSpace 3 → TauCeti.CoordinateSpace 3)
    (q : TauCeti.CoordinateSpace 3) (hlin : LinearIndependent ℝ (fun μ : Fin 2 ↦ a μ q))
    (v : TauCeti.CoordinateSpace 3) (hv : IsAdmissibleVelocity a q v) (ν : Fin 2) :
    IsPfaffianChetaevOrthogonal a q v ν :=
  codim_one_span_return_by_dimension a rfl q hlin v hv ν

end ThreeDimSection

end Papers.arxiv_2602_03869
