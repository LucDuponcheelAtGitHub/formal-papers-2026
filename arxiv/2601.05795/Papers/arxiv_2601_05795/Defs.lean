module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Kurnosenko, "Apollonius problem in
   terms of oriented circles", arXiv:2601.05795, https://arxiv.org/abs/2601.05795. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.OrientedCircle.Basic
public import PaperLib.Geometry.Euclidean.OrientedCircle.CurvatureElement
public import PaperLib.Geometry.Euclidean.OrientedCircle.Inversion
public import PaperLib.Geometry.Euclidean.OrientedCircle.InversiveInvariant
public import Papers.arxiv_2601_05795.Prerequisites.Geometry.Euclidean.OrientedCircle.Pencil
public import PaperLib.Geometry.Euclidean.OrientedCircle.RigidMotion

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Core Definitions, Determinants, and Triple Invariants for the Oriented Apollonius Problem

Core predicates, matrix determinants, cyclic triple invariants, and exact polynomial identities
for Alexey Kurnosenko, *"Apollonius problem in terms of oriented circles"* (`arXiv:2601.05795v1`),
stated over the canonical `EuclideanGeometry.OrientedCircle` and `CurvatureElement` carriers.

## Main declarations

* `Papers.arxiv_2601_05795.IsTangent`, `Papers.arxiv_2601_05795.IsCounterTangent` and their
  geometric point-tangent characterizations (`isTangent_iff_geometric`,
  `isTangent_iff_curvatureElement`, `isCounterTangent_iff_geometric`).
* Triple matrix determinants `delta4`, `delta1`, `delta2`, `delta3`, `deltaBC`, `deltaAB`,
  `deltaBD`, `deltaAC`, `deltaCD`, cyclic invariants `tripleU`, `tripleV`, `tripleVb`,
  `tripleVc`, `tripleVd`, `tripleW`, `tripleG`, `triplePPerp`, `isoWPrime`, `isoDisc`, and
  geometric centers/axes `radicalCenter`, `similarityCenter`, `similarityAxisEval`.
* Fundamental polynomial and Minkowski identities (`four_mul_tripleU_eq_deltas`,
  `four_mul_tripleU_eq_cos`, `tripleV_sq_sub_tripleU_mul_tripleW`, `tripleBV_b`, `tripleBV_c`,
  `tripleBV_d`, `tripleV_norm_eq`, `tripleV_lorentz_delta`, `tripleG_eq_deltas`,
  `four_mul_triplePPerp_eq_delta4_sq`, `isoWPrime_eq_tripleG`, `isoDisc_identity`,
  `eval_radicalCenter`), invariance under reversal/inversion/rigid motions, and rank-deficiency
  (`rank < 3`) lemmas.

## Source correspondence

* `ApolRE.tex` (`arXiv:2601.05795v1`):
  - Tangency vs counter-tangency (`Q = 0` vs `Q = 1`): lines 619–622, 941–950.
  - Cyclic triple notation `Q₁, Q₂, Q₃`, matrix `\mathcal{M}`, determinants `\Delta_1,\dots,
    \Delta_4`, and invariant `U`: Eqs. `\eqref{ijk}`, `\eqref{ApolMX}`, `\eqref{defU}`
    (lines 995–1064).
  - Radical center `\eqref{RadC}` and circle reversal: lines 1124–1160, 1533–1542.
  - Auxiliary determinants `\Delta_{bc},\dots,\Delta_{cd}` and quadratic coefficients `V, W` with
    `\eqref{BV}`: lines 1296–1332, Eqs. `\eqref{eqUVW}` (lines 1440–1496).
  - Similarity center, similarity axis, `G`, `W'`, and `D`: lines 1890–2009.
  - Perpendicularity invariant `P_\perp` and `4 P_\perp = \Delta_4^2`: Eqs. `\eqref{P123}`,
    line 2750.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Real InnerProductSpace EuclideanSpace

namespace Papers.arxiv_2601_05795

open EuclideanGeometry OrientedCircle

/-! ### Section 1: Tangency and Counter-Tangency -/

section Tangency

/-- Oriented tangency: two oriented circles satisfy `inversiveInvariant C₁ C₂ = 0`. -/
def IsTangent (C₁ C₂ : OrientedCircle) : Prop :=
  inversiveInvariant C₁ C₂ = 0

/-- Definitional unfolding of `IsTangent`. -/
theorem isTangent_def (C₁ C₂ : OrientedCircle) :
    IsTangent C₁ C₂ = (inversiveInvariant C₁ C₂ = 0) := by rfl

@[simp, grind =]
theorem isTangent_iff {C₁ C₂ : OrientedCircle} :
    IsTangent C₁ C₂ ↔ inversiveInvariant C₁ C₂ = 0 := by rfl

/-- Oriented counter-tangency: two oriented circles satisfy `inversiveInvariant C₁ C₂ = 1`. -/
def IsCounterTangent (C₁ C₂ : OrientedCircle) : Prop :=
  inversiveInvariant C₁ C₂ = 1

/-- Definitional unfolding of `IsCounterTangent`. -/
theorem isCounterTangent_def (C₁ C₂ : OrientedCircle) :
    IsCounterTangent C₁ C₂ = (inversiveInvariant C₁ C₂ = 1) := by rfl

@[simp, grind =]
theorem isCounterTangent_iff {C₁ C₂ : OrientedCircle} :
    IsCounterTangent C₁ C₂ ↔ inversiveInvariant C₁ C₂ = 1 := by rfl

theorem isTangent_comm (C₁ C₂ : OrientedCircle) : IsTangent C₁ C₂ ↔ IsTangent C₂ C₁ := by
  simp [inversiveInvariant_comm]

theorem isCounterTangent_comm (C₁ C₂ : OrientedCircle) :
    IsCounterTangent C₁ C₂ ↔ IsCounterTangent C₂ C₁ := by
  simp [inversiveInvariant_comm]

theorem isCounterTangent_iff_isTangent_neg_left (C₁ C₂ : OrientedCircle) :
    IsCounterTangent C₁ C₂ ↔ IsTangent (-C₁) C₂ := by
  simp only [isCounterTangent_iff, isTangent_iff, inversiveInvariant_neg_left]
  constructor <;> intro h <;> linarith

theorem isCounterTangent_iff_isTangent_neg_right (C₁ C₂ : OrientedCircle) :
    IsCounterTangent C₁ C₂ ↔ IsTangent C₁ (-C₂) := by
  simp only [isCounterTangent_iff, isTangent_iff, inversiveInvariant_neg_right]
  constructor <;> intro h <;> linarith

theorem isTangent_self (C : OrientedCircle) : IsTangent C C := by
  simp

theorem not_isCounterTangent_self (C : OrientedCircle) : ¬ IsCounterTangent C C := by
  simp

theorem isCounterTangent_self_neg (C : OrientedCircle) : IsCounterTangent C (-C) := by
  simp

private lemma isTangent_of_ne_a {C₁ C₂ : OrientedCircle} (hQ : inversiveInvariant C₁ C₂ = 0)
    (hne : C₁.a ≠ C₂.a) :
    ∃ p : EuclideanSpace ℝ (Fin 2), p ∈ C₁ ∧ p ∈ C₂ ∧
      C₁.a * p 0 + C₁.b = C₂.a * p 0 + C₂.b ∧
      C₁.a * p 1 + C₁.c = C₂.a * p 1 + C₂.c := by
  have hdiff : C₂.a - C₁.a ≠ 0 := sub_ne_zero.mpr hne.symm
  let p : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![(C₁.b - C₂.b) / (C₂.a - C₁.a), (C₁.c - C₂.c) / (C₂.a - C₁.a)]
  have hx : C₁.a * p 0 + C₁.b = C₂.a * p 0 + C₂.b := by
    simp only [p, Matrix.cons_val_zero]; field_simp [hdiff]; ring
  have hy : C₁.a * p 1 + C₁.c = C₂.a * p 1 + C₂.c := by
    simp only [p, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [hdiff]; ring
  have hux : C₁.a * p 0 + C₁.b = (C₂.a * C₁.b - C₁.a * C₂.b) / (C₂.a - C₁.a) := by
    simp only [p, Matrix.cons_val_zero]; field_simp [hdiff]; ring
  have huy : C₁.a * p 1 + C₁.c = (C₂.a * C₁.c - C₁.a * C₂.c) / (C₂.a - C₁.a) := by
    simp only [p, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [hdiff]; ring
  have hn₁ := C₁.norm_eq
  have hn₂ := C₂.norm_eq
  rw [inversiveInvariant_def] at hQ
  have hdot : 2 * (C₁.b * C₂.b + C₁.c * C₂.c) = 2 + C₁.a * C₂.d + C₂.a * C₁.d := by linarith
  have hunit : (C₁.a * p 0 + C₁.b) ^ 2 + (C₁.a * p 1 + C₁.c) ^ 2 = 1 := by
    rw [hux, huy]
    field_simp [hdiff]
    linear_combination C₂.a ^ 2 * hn₁ + C₁.a ^ 2 * hn₂ - C₁.a * C₂.a * hdot
  have hp₁ : p ∈ C₁ := by
    rw [mem_iff_eval_eq_zero]
    by_cases ha₁ : C₁.a = 0
    · rw [eval_def, ha₁, zero_mul, zero_add]
      simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hdiff]
      linear_combination 2 * hn₁ - hdot + (C₁.d - C₂.d) * ha₁
    · have h1 := C₁.one_add_mul_eval_eq p
      rw [hunit] at h1
      exact (mul_eq_zero.mp (by linarith)).resolve_left ha₁
  have hp₂ : p ∈ C₂ := by
    rw [mem_iff_eval_eq_zero]
    by_cases ha₂ : C₂.a = 0
    · rw [eval_def, ha₂, zero_mul, zero_add]
      simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hdiff]
      linear_combination hdot - 2 * hn₂ + (C₁.d - C₂.d) * ha₂
    · have h2 := C₂.one_add_mul_eval_eq p
      rw [← hx, ← hy, hunit] at h2
      exact (mul_eq_zero.mp (by linarith)).resolve_left ha₂
  exact ⟨p, hp₁, hp₂, hx, hy⟩

/-- Geometric characterization of oriented tangency `Q(C₁, C₂) = 0`: either both are parallel and
equally directed lines (meeting at infinity), or they share a point `p` with matching unit normals
`(a₁ x + b₁, a₁ y + c₁) = (a₂ x + b₂, a₂ y + c₂)` (hence matching tangent vectors). -/
theorem isTangent_iff_geometric (C₁ C₂ : OrientedCircle) :
    IsTangent C₁ C₂ ↔
      (C₁.a = 0 ∧ C₂.a = 0 ∧ C₁.b = C₂.b ∧ C₁.c = C₂.c) ∨
      (∃ p : EuclideanSpace ℝ (Fin 2), p ∈ C₁ ∧ p ∈ C₂ ∧
        C₁.a * p 0 + C₁.b = C₂.a * p 0 + C₂.b ∧
        C₁.a * p 1 + C₁.c = C₂.a * p 1 + C₂.c) := by
  constructor
  · intro hT
    rw [isTangent_iff] at hT
    by_cases heq : C₁.a = C₂.a
    · have hn₁ := C₁.norm_eq; have hn₂ := C₂.norm_eq
      rw [inversiveInvariant_def] at hT
      have hdot : 2 * (C₁.b * C₂.b + C₁.c * C₂.c) = 2 + C₁.a * C₂.d + C₂.a * C₁.d := by linarith
      have hsq : (C₁.b - C₂.b) ^ 2 + (C₁.c - C₂.c) ^ 2 = 0 := by
        linear_combination hn₁ + hn₂ - hdot + (C₁.d - C₂.d) * heq
      have hb : C₁.b = C₂.b := by
        nlinarith [sq_nonneg (C₁.b - C₂.b), sq_nonneg (C₁.c - C₂.c)]
      have hc : C₁.c = C₂.c := by
        nlinarith [sq_nonneg (C₁.b - C₂.b), sq_nonneg (C₁.c - C₂.c)]
      by_cases ha : C₁.a = 0
      · exact Or.inl ⟨ha, heq.symm.trans ha, hb, hc⟩
      · have hd : C₁.d = C₂.d := by
          apply mul_left_cancel₀ ha
          linear_combination -hn₁ + hn₂ + (C₁.b + C₂.b) * hb +
            (C₁.c + C₂.c) * hc - C₂.d * heq
        have hC : C₁ = C₂ := ext_coeffs heq hb hc hd
        subst hC
        obtain ⟨γ, hγ⟩ := exists_curvatureElement_toOrientedCircle C₁
        refine Or.inr ⟨γ.base, ?_, ?_, rfl, rfl⟩
        · rw [← hγ]; exact CurvatureElement.base_mem_toOrientedCircle γ
        · rw [← hγ]; exact CurvatureElement.base_mem_toOrientedCircle γ
    · exact Or.inr (isTangent_of_ne_a hT heq)
  · rintro (⟨ha₁, ha₂, hb, hc⟩ | ⟨p, hp₁, hp₂, hx, hy⟩)
    · rw [isTangent_iff, inversiveInvariant_def, ha₁, ha₂, ← hb, ← hc]
      have hn₁ := C₁.norm_eq; rw [ha₁, zero_mul, sub_zero] at hn₁
      linarith
    · rw [isTangent_iff]
      rw [mem_iff_eval_eq_zero] at hp₁ hp₂
      have h1 := C₁.one_add_mul_eval_eq p
      rw [hp₁, mul_zero, add_zero] at h1
      have hpnorm : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, Fin.sum_univ_two]; ring
      rw [eval_def, hpnorm] at hp₁ hp₂
      rw [inversiveInvariant_def]
      have hdot : (C₁.a * p 0 + C₁.b) * (C₂.a * p 0 + C₂.b) +
          (C₁.a * p 1 + C₁.c) * (C₂.a * p 1 + C₂.c) = 1 := by
        rw [← hx, ← hy]; linear_combination -h1
      linear_combination -hdot / 2 + (C₂.a * hp₁ + C₁.a * hp₂) / 4

/-- Equivalent curvature-element characterization of `IsTangent C₁ C₂`. -/
theorem isTangent_iff_curvatureElement (C₁ C₂ : OrientedCircle) :
    IsTangent C₁ C₂ ↔
      (C₁.a = 0 ∧ C₂.a = 0 ∧ C₁.b = C₂.b ∧ C₁.c = C₂.c) ∨
      (∃ γ₁ γ₂ : CurvatureElement, γ₁.base = γ₂.base ∧ γ₁.angle = γ₂.angle ∧
        γ₁.toOrientedCircle = C₁ ∧ γ₂.toOrientedCircle = C₂) := by
  constructor
  · intro hT
    rcases (isTangent_iff_geometric C₁ C₂).mp hT with hpar | ⟨p, hp₁, hp₂, hx, hy⟩
    · exact Or.inl hpar
    · right
      rw [mem_iff_eval_eq_zero] at hp₁ hp₂
      have h1 := C₁.one_add_mul_eval_eq p
      rw [hp₁, mul_zero, add_zero] at h1
      let z : ℂ := ⟨-(C₁.a * p 1 + C₁.c), C₁.a * p 0 + C₁.b⟩
      have hz : ‖z‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg z) zero_le_one, one_pow, Complex.sq_norm, Complex.normSq_apply]
        simp only [z]
        linear_combination -h1
      let τ := Complex.arg z
      have hcos : Real.cos τ = -(C₁.a * p 1 + C₁.c) := by
        have h := Complex.norm_mul_cos_arg z
        rw [hz, one_mul] at h
        simpa [z, τ] using h
      have hsin : Real.sin τ = C₁.a * p 0 + C₁.b := by
        have h := Complex.norm_mul_sin_arg z
        rw [hz, one_mul] at h
        simpa [z, τ] using h
      let γ₁ : CurvatureElement := ⟨p, τ, C₁.a⟩
      let γ₂ : CurvatureElement := ⟨p, τ, C₂.a⟩
      refine ⟨γ₁, γ₂, rfl, rfl, ?_, ?_⟩
      · apply ext_coeffs (CurvatureElement.toOrientedCircle_a γ₁)
        · rw [CurvatureElement.toOrientedCircle_b]; simp [γ₁, hsin]
        · rw [CurvatureElement.toOrientedCircle_c]; simp [γ₁, hcos]
        · rw [CurvatureElement.toOrientedCircle_d]
          have hpnorm : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
            simp [dotProduct, Fin.sum_univ_two]; ring
          rw [eval_def, hpnorm] at hp₁
          simp only [γ₁]
          rw [hsin, hcos]
          linear_combination -hp₁
      · apply ext_coeffs (CurvatureElement.toOrientedCircle_a γ₂)
        · rw [CurvatureElement.toOrientedCircle_b]; simp [γ₂, hsin, hx]
        · rw [CurvatureElement.toOrientedCircle_c]; simp [γ₂, hcos, hy]
        · rw [CurvatureElement.toOrientedCircle_d]
          have hpnorm : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
            simp [dotProduct, Fin.sum_univ_two]; ring
          rw [eval_def, hpnorm] at hp₂
          simp only [γ₂]
          rw [hsin, hcos, hx, hy]
          linear_combination -hp₂
  · rintro (hpar | ⟨γ₁, γ₂, hbase, hang, rfl, rfl⟩)
    · exact (isTangent_iff_geometric C₁ C₂).mpr (Or.inl hpar)
    · rw [isTangent_iff, inversiveInvariant_eq_sin_sq_half_of_same_base hbase, hang, sub_self,
        zero_div, Real.sin_zero, sq, mul_zero]

/-- Geometric characterization of oriented counter-tangency `Q(C₁, C₂) = 1`. -/
theorem isCounterTangent_iff_geometric (C₁ C₂ : OrientedCircle) :
    IsCounterTangent C₁ C₂ ↔
      (C₁.a = 0 ∧ C₂.a = 0 ∧ C₁.b = -C₂.b ∧ C₁.c = -C₂.c) ∨
      (∃ p : EuclideanSpace ℝ (Fin 2), p ∈ C₁ ∧ p ∈ C₂ ∧
        C₁.a * p 0 + C₁.b = -(C₂.a * p 0 + C₂.b) ∧
        C₁.a * p 1 + C₁.c = -(C₂.a * p 1 + C₂.c)) := by
  rw [isCounterTangent_iff_isTangent_neg_left, isTangent_iff_geometric]
  simp only [neg_a, neg_b, neg_c, neg_eq_zero, mem_neg_iff]
  constructor
  · rintro (⟨ha₁, ha₂, hb, hc⟩ | ⟨p, hp₁, hp₂, hx, hy⟩)
    · exact Or.inl ⟨ha₁, ha₂, by linarith, by linarith⟩
    · exact Or.inr ⟨p, hp₁, hp₂, by linarith, by linarith⟩
  · rintro (⟨ha₁, ha₂, hb, hc⟩ | ⟨p, hp₁, hp₂, hx, hy⟩)
    · exact Or.inl ⟨ha₁, ha₂, by linarith, by linarith⟩
    · exact Or.inr ⟨p, hp₁, hp₂, by linarith, by linarith⟩

end Tangency

/-! ### Section 2: Matrix M, Determinants, and Cyclic Triple Invariants -/

section TripleInvariants

/-- Coefficient matrix `ℳ` of three oriented circles `(C₁, C₂, C₃)`. -/
def apolloniusMatrix (C₁ C₂ C₃ : OrientedCircle) : Matrix (Fin 3) (Fin 4) ℝ :=
  ![![C₁.a, C₁.b, C₁.c, C₁.d],
    ![C₂.a, C₂.b, C₂.c, C₂.d],
    ![C₃.a, C₃.b, C₃.c, C₃.d]]

theorem apolloniusMatrix_def (C₁ C₂ C₃ : OrientedCircle) :
    apolloniusMatrix C₁ C₂ C₃ =
      ![![C₁.a, C₁.b, C₁.c, C₁.d],
        ![C₂.a, C₂.b, C₂.c, C₂.d],
        ![C₃.a, C₃.b, C₃.c, C₃.d]] := by rfl

/-- Determinant `Δ₄ = det [aᵢ, bᵢ, cᵢ]`. -/
def delta4 (C₁ C₂ C₃ : OrientedCircle) : ℝ :=
  Matrix.det (Matrix.of ![![C₁.a, C₁.b, C₁.c], ![C₂.a, C₂.b, C₂.c], ![C₃.a, C₃.b, C₃.c]])

/-- Determinant `Δ₁ = -det [bᵢ, cᵢ, dᵢ]`. -/
def delta1 (C₁ C₂ C₃ : OrientedCircle) : ℝ :=
  -Matrix.det (Matrix.of ![![C₁.b, C₁.c, C₁.d], ![C₂.b, C₂.c, C₂.d], ![C₃.b, C₃.c, C₃.d]])

/-- Determinant `Δ₂ = -det [aᵢ, cᵢ, dᵢ] / 2`. -/
def delta2 (C₁ C₂ C₃ : OrientedCircle) : ℝ :=
  -Matrix.det (Matrix.of ![![C₁.a, C₁.c, C₁.d], ![C₂.a, C₂.c, C₂.d], ![C₃.a, C₃.c, C₃.d]]) / 2

/-- Determinant `Δ₃ = det [aᵢ, bᵢ, dᵢ] / 2`. -/
def delta3 (C₁ C₂ C₃ : OrientedCircle) : ℝ :=
  Matrix.det (Matrix.of ![![C₁.a, C₁.b, C₁.d], ![C₂.a, C₂.b, C₂.d], ![C₃.a, C₃.b, C₃.d]]) / 2

/-- Determinant `Δ_{bc} = det [bᵢ, cᵢ, 1]`. -/
def deltaBC (C₁ C₂ C₃ : OrientedCircle) : ℝ :=
  Matrix.det (Matrix.of ![![C₁.b, C₁.c, 1], ![C₂.b, C₂.c, 1], ![C₃.b, C₃.c, 1]])

/-- Determinant `Δ_{ab} = det [aᵢ, bᵢ, 1]`. -/
def deltaAB (C₁ C₂ C₃ : OrientedCircle) : ℝ :=
  Matrix.det (Matrix.of ![![C₁.a, C₁.b, 1], ![C₂.a, C₂.b, 1], ![C₃.a, C₃.b, 1]])

/-- Determinant `Δ_{bd} = det [bᵢ, dᵢ, 1]`. -/
def deltaBD (C₁ C₂ C₃ : OrientedCircle) : ℝ :=
  Matrix.det (Matrix.of ![![C₁.b, C₁.d, 1], ![C₂.b, C₂.d, 1], ![C₃.b, C₃.d, 1]])

/-- Determinant `Δ_{ac} = det [aᵢ, cᵢ, 1]`. -/
def deltaAC (C₁ C₂ C₃ : OrientedCircle) : ℝ :=
  Matrix.det (Matrix.of ![![C₁.a, C₁.c, 1], ![C₂.a, C₂.c, 1], ![C₃.a, C₃.c, 1]])

/-- Determinant `Δ_{cd} = det [cᵢ, dᵢ, 1]`. -/
def deltaCD (C₁ C₂ C₃ : OrientedCircle) : ℝ :=
  Matrix.det (Matrix.of ![![C₁.c, C₁.d, 1], ![C₂.c, C₂.d, 1], ![C₃.c, C₃.d, 1]])

theorem delta4_eq (C₁ C₂ C₃ : OrientedCircle) :
    delta4 C₁ C₂ C₃ =
      C₁.a * (C₂.b * C₃.c - C₃.b * C₂.c) -
      C₂.a * (C₁.b * C₃.c - C₃.b * C₁.c) +
      C₃.a * (C₁.b * C₂.c - C₂.b * C₁.c) := by
  rw [delta4, Matrix.det_fin_three]; simp; ring

theorem delta1_eq (C₁ C₂ C₃ : OrientedCircle) :
    delta1 C₁ C₂ C₃ =
      -(C₁.b * (C₂.c * C₃.d - C₃.c * C₂.d) -
        C₂.b * (C₁.c * C₃.d - C₃.c * C₁.d) +
        C₃.b * (C₁.c * C₂.d - C₂.c * C₁.d)) := by
  rw [delta1, Matrix.det_fin_three]; simp; ring

theorem delta2_eq (C₁ C₂ C₃ : OrientedCircle) :
    delta2 C₁ C₂ C₃ =
      -(C₁.a * (C₂.c * C₃.d - C₃.c * C₂.d) -
        C₂.a * (C₁.c * C₃.d - C₃.c * C₁.d) +
        C₃.a * (C₁.c * C₂.d - C₂.c * C₁.d)) / 2 := by
  rw [delta2, Matrix.det_fin_three]; simp; ring

theorem delta3_eq (C₁ C₂ C₃ : OrientedCircle) :
    delta3 C₁ C₂ C₃ =
      (C₁.a * (C₂.b * C₃.d - C₃.b * C₂.d) -
        C₂.a * (C₁.b * C₃.d - C₃.b * C₁.d) +
        C₃.a * (C₁.b * C₂.d - C₂.b * C₁.d)) / 2 := by
  rw [delta3, Matrix.det_fin_three]; simp; ring

theorem deltaBC_eq (C₁ C₂ C₃ : OrientedCircle) :
    deltaBC C₁ C₂ C₃ =
      (C₁.b * C₂.c - C₂.b * C₁.c) + (C₂.b * C₃.c - C₃.b * C₂.c) +
      (C₃.b * C₁.c - C₁.b * C₃.c) := by
  rw [deltaBC, Matrix.det_fin_three]; simp; ring

theorem deltaAB_eq (C₁ C₂ C₃ : OrientedCircle) :
    deltaAB C₁ C₂ C₃ =
      (C₁.a * C₂.b - C₂.a * C₁.b) + (C₂.a * C₃.b - C₃.a * C₂.b) +
      (C₃.a * C₁.b - C₁.a * C₃.b) := by
  rw [deltaAB, Matrix.det_fin_three]; simp; ring

theorem deltaBD_eq (C₁ C₂ C₃ : OrientedCircle) :
    deltaBD C₁ C₂ C₃ =
      (C₁.b * C₂.d - C₂.b * C₁.d) + (C₂.b * C₃.d - C₃.b * C₂.d) +
      (C₃.b * C₁.d - C₁.b * C₃.d) := by
  rw [deltaBD, Matrix.det_fin_three]; simp; ring

theorem deltaAC_eq (C₁ C₂ C₃ : OrientedCircle) :
    deltaAC C₁ C₂ C₃ =
      (C₁.a * C₂.c - C₂.a * C₁.c) + (C₂.a * C₃.c - C₃.a * C₂.c) +
      (C₃.a * C₁.c - C₁.a * C₃.c) := by
  rw [deltaAC, Matrix.det_fin_three]; simp; ring

theorem deltaCD_eq (C₁ C₂ C₃ : OrientedCircle) :
    deltaCD C₁ C₂ C₃ =
      (C₁.c * C₂.d - C₂.c * C₁.d) + (C₂.c * C₃.d - C₃.c * C₂.d) +
      (C₃.c * C₁.d - C₁.c * C₃.d) := by
  rw [deltaCD, Matrix.det_fin_three]; simp; ring

@[simp] theorem delta4_neg_fst (C₁ C₂ C₃ : OrientedCircle) :
    delta4 (-C₁) C₂ C₃ = -delta4 C₁ C₂ C₃ := by rw [delta4_eq, delta4_eq]; simp; ring
@[simp] theorem delta4_neg_snd (C₁ C₂ C₃ : OrientedCircle) :
    delta4 C₁ (-C₂) C₃ = -delta4 C₁ C₂ C₃ := by rw [delta4_eq, delta4_eq]; simp; ring
@[simp] theorem delta4_neg_thd (C₁ C₂ C₃ : OrientedCircle) :
    delta4 C₁ C₂ (-C₃) = -delta4 C₁ C₂ C₃ := by rw [delta4_eq, delta4_eq]; simp; ring
@[simp] theorem delta1_neg_fst (C₁ C₂ C₃ : OrientedCircle) :
    delta1 (-C₁) C₂ C₃ = -delta1 C₁ C₂ C₃ := by rw [delta1_eq, delta1_eq]; simp; ring
@[simp] theorem delta1_neg_snd (C₁ C₂ C₃ : OrientedCircle) :
    delta1 C₁ (-C₂) C₃ = -delta1 C₁ C₂ C₃ := by rw [delta1_eq, delta1_eq]; simp; ring
@[simp] theorem delta1_neg_thd (C₁ C₂ C₃ : OrientedCircle) :
    delta1 C₁ C₂ (-C₃) = -delta1 C₁ C₂ C₃ := by rw [delta1_eq, delta1_eq]; simp; ring
@[simp] theorem delta2_neg_fst (C₁ C₂ C₃ : OrientedCircle) :
    delta2 (-C₁) C₂ C₃ = -delta2 C₁ C₂ C₃ := by rw [delta2_eq, delta2_eq]; simp; ring
@[simp] theorem delta2_neg_snd (C₁ C₂ C₃ : OrientedCircle) :
    delta2 C₁ (-C₂) C₃ = -delta2 C₁ C₂ C₃ := by rw [delta2_eq, delta2_eq]; simp; ring
@[simp] theorem delta2_neg_thd (C₁ C₂ C₃ : OrientedCircle) :
    delta2 C₁ C₂ (-C₃) = -delta2 C₁ C₂ C₃ := by rw [delta2_eq, delta2_eq]; simp; ring
@[simp] theorem delta3_neg_fst (C₁ C₂ C₃ : OrientedCircle) :
    delta3 (-C₁) C₂ C₃ = -delta3 C₁ C₂ C₃ := by rw [delta3_eq, delta3_eq]; simp; ring
@[simp] theorem delta3_neg_snd (C₁ C₂ C₃ : OrientedCircle) :
    delta3 C₁ (-C₂) C₃ = -delta3 C₁ C₂ C₃ := by rw [delta3_eq, delta3_eq]; simp; ring
@[simp] theorem delta3_neg_thd (C₁ C₂ C₃ : OrientedCircle) :
    delta3 C₁ C₂ (-C₃) = -delta3 C₁ C₂ C₃ := by rw [delta3_eq, delta3_eq]; simp; ring

theorem delta4_cycle (C₁ C₂ C₃ : OrientedCircle) :
    delta4 C₂ C₃ C₁ = delta4 C₁ C₂ C₃ := by rw [delta4_eq, delta4_eq]; ring
theorem delta1_cycle (C₁ C₂ C₃ : OrientedCircle) :
    delta1 C₂ C₃ C₁ = delta1 C₁ C₂ C₃ := by rw [delta1_eq, delta1_eq]; ring
theorem delta2_cycle (C₁ C₂ C₃ : OrientedCircle) :
    delta2 C₂ C₃ C₁ = delta2 C₁ C₂ C₃ := by rw [delta2_eq, delta2_eq]; ring
theorem delta3_cycle (C₁ C₂ C₃ : OrientedCircle) :
    delta3 C₂ C₃ C₁ = delta3 C₁ C₂ C₃ := by rw [delta3_eq, delta3_eq]; ring
theorem deltaBC_cycle (C₁ C₂ C₃ : OrientedCircle) :
    deltaBC C₂ C₃ C₁ = deltaBC C₁ C₂ C₃ := by rw [deltaBC_eq, deltaBC_eq]; ring
theorem deltaAB_cycle (C₁ C₂ C₃ : OrientedCircle) :
    deltaAB C₂ C₃ C₁ = deltaAB C₁ C₂ C₃ := by rw [deltaAB_eq, deltaAB_eq]; ring
theorem deltaBD_cycle (C₁ C₂ C₃ : OrientedCircle) :
    deltaBD C₂ C₃ C₁ = deltaBD C₁ C₂ C₃ := by rw [deltaBD_eq, deltaBD_eq]; ring
theorem deltaAC_cycle (C₁ C₂ C₃ : OrientedCircle) :
    deltaAC C₂ C₃ C₁ = deltaAC C₁ C₂ C₃ := by rw [deltaAC_eq, deltaAC_eq]; ring
theorem deltaCD_cycle (C₁ C₂ C₃ : OrientedCircle) :
    deltaCD C₂ C₃ C₁ = deltaCD C₁ C₂ C₃ := by rw [deltaCD_eq, deltaCD_eq]; ring

theorem delta4_swap12 (C₁ C₂ C₃ : OrientedCircle) :
    delta4 C₂ C₁ C₃ = -delta4 C₁ C₂ C₃ := by rw [delta4_eq, delta4_eq]; ring
theorem delta1_swap12 (C₁ C₂ C₃ : OrientedCircle) :
    delta1 C₂ C₁ C₃ = -delta1 C₁ C₂ C₃ := by rw [delta1_eq, delta1_eq]; ring
theorem delta2_swap12 (C₁ C₂ C₃ : OrientedCircle) :
    delta2 C₂ C₁ C₃ = -delta2 C₁ C₂ C₃ := by rw [delta2_eq, delta2_eq]; ring
theorem delta3_swap12 (C₁ C₂ C₃ : OrientedCircle) :
    delta3 C₂ C₁ C₃ = -delta3 C₁ C₂ C₃ := by rw [delta3_eq, delta3_eq]; ring

/-- Fundamental `4×4` Laplace syzygy: repeating row 1 in `(Δ₁, -2Δ₂, -2Δ₃, Δ₄)` gives zero. -/
theorem delta_row_syzygy_fst (C₁ C₂ C₃ : OrientedCircle) :
    C₁.a * delta1 C₁ C₂ C₃ - 2 * C₁.b * delta2 C₁ C₂ C₃ -
      2 * C₁.c * delta3 C₁ C₂ C₃ + C₁.d * delta4 C₁ C₂ C₃ = 0 := by
  rw [delta1_eq, delta2_eq, delta3_eq, delta4_eq]; ring

theorem delta_row_syzygy_snd (C₁ C₂ C₃ : OrientedCircle) :
    C₂.a * delta1 C₁ C₂ C₃ - 2 * C₂.b * delta2 C₁ C₂ C₃ -
      2 * C₂.c * delta3 C₁ C₂ C₃ + C₂.d * delta4 C₁ C₂ C₃ = 0 := by
  rw [delta1_eq, delta2_eq, delta3_eq, delta4_eq]; ring

theorem delta_row_syzygy_thd (C₁ C₂ C₃ : OrientedCircle) :
    C₃.a * delta1 C₁ C₂ C₃ - 2 * C₃.b * delta2 C₁ C₂ C₃ -
      2 * C₃.c * delta3 C₁ C₂ C₃ + C₃.d * delta4 C₁ C₂ C₃ = 0 := by
  rw [delta1_eq, delta2_eq, delta3_eq, delta4_eq]; ring

/-- If `(C₁.a, C₂.a, C₃.a) ≠ (0, 0, 0)` and `Δ₄ = Δ₂ = Δ₃ = 0`, then `Δ₁ = 0`. -/
theorem delta1_eq_zero_of_deltas_eq_zero {C₁ C₂ C₃ : OrientedCircle}
    (ha : C₁.a ≠ 0 ∨ C₂.a ≠ 0 ∨ C₃.a ≠ 0) (hd4 : delta4 C₁ C₂ C₃ = 0)
    (hd2 : delta2 C₁ C₂ C₃ = 0) (hd3 : delta3 C₁ C₂ C₃ = 0) :
    delta1 C₁ C₂ C₃ = 0 := by
  rcases ha with h1 | h2 | h3
  · have hs := delta_row_syzygy_fst C₁ C₂ C₃
    rw [hd4, hd2, hd3] at hs
    exact (mul_eq_zero.mp (by linarith)).resolve_left h1
  · have hs := delta_row_syzygy_snd C₁ C₂ C₃
    rw [hd4, hd2, hd3] at hs
    exact (mul_eq_zero.mp (by linarith)).resolve_left h2
  · have hs := delta_row_syzygy_thd C₁ C₂ C₃
    rw [hd4, hd2, hd3] at hs
    exact (mul_eq_zero.mp (by linarith)).resolve_left h3

/-- Configuration invariant `U = ∑ Qᵢ(Qᵢ - 2 Qⱼ) + 4 Q₁ Q₂ Q₃` for `(C₁, C₂, C₃)`. -/
def tripleU (C₁ C₂ C₃ : OrientedCircle) : ℝ :=
  inversiveInvariant C₁ C₂ * (inversiveInvariant C₁ C₂ - 2 * inversiveInvariant C₂ C₃) +
    inversiveInvariant C₂ C₃ * (inversiveInvariant C₂ C₃ - 2 * inversiveInvariant C₃ C₁) +
    inversiveInvariant C₃ C₁ * (inversiveInvariant C₃ C₁ - 2 * inversiveInvariant C₁ C₂) +
    4 * inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁

theorem tripleU_def (C₁ C₂ C₃ : OrientedCircle) :
    tripleU C₁ C₂ C₃ =
      inversiveInvariant C₁ C₂ * (inversiveInvariant C₁ C₂ - 2 * inversiveInvariant C₂ C₃) +
        inversiveInvariant C₂ C₃ * (inversiveInvariant C₂ C₃ - 2 * inversiveInvariant C₃ C₁) +
        inversiveInvariant C₃ C₁ * (inversiveInvariant C₃ C₁ - 2 * inversiveInvariant C₁ C₂) +
        4 * inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁ := by
  rfl

theorem tripleU_cycle (C₁ C₂ C₃ : OrientedCircle) :
    tripleU C₂ C₃ C₁ = tripleU C₁ C₂ C₃ := by
  rw [tripleU_def, tripleU_def]; ring

theorem tripleU_swap12 (C₁ C₂ C₃ : OrientedCircle) :
    tripleU C₂ C₁ C₃ = tripleU C₁ C₂ C₃ := by
  rw [tripleU_def, tripleU_def]
  simp only [inversiveInvariant_comm C₂ C₁, inversiveInvariant_comm C₁ C₃,
    inversiveInvariant_comm C₃ C₂]
  ring

@[simp]
theorem tripleU_neg_fst (C₁ C₂ C₃ : OrientedCircle) :
    tripleU (-C₁) C₂ C₃ = tripleU C₁ C₂ C₃ := by
  rw [tripleU_def, tripleU_def]
  simp only [inversiveInvariant_neg_left, inversiveInvariant_neg_right]
  ring

@[simp]
theorem tripleU_neg_snd (C₁ C₂ C₃ : OrientedCircle) :
    tripleU C₁ (-C₂) C₃ = tripleU C₁ C₂ C₃ := by
  rw [← tripleU_cycle, tripleU_neg_fst, tripleU_cycle]

@[simp]
theorem tripleU_neg_thd (C₁ C₂ C₃ : OrientedCircle) :
    tripleU C₁ C₂ (-C₃) = tripleU C₁ C₂ C₃ := by
  rw [tripleU_cycle, tripleU_neg_fst, ← tripleU_cycle]

@[simp]
theorem tripleU_invertIn (Cstar C₁ C₂ C₃ : OrientedCircle) :
    tripleU (invertIn Cstar C₁) (invertIn Cstar C₂) (invertIn Cstar C₃) = tripleU C₁ C₂ C₃ := by
  simp only [tripleU_def, inversiveInvariant_invertIn]

@[simp]
theorem tripleU_rigidMotion (t : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (C₁ C₂ C₃ : OrientedCircle) :
    tripleU (rigidMotion t θ C₁) (rigidMotion t θ C₂) (rigidMotion t θ C₃) =
      tripleU C₁ C₂ C₃ := by
  simp only [tripleU_def, inversiveInvariant_rigidMotion]

/-- Cosine form `4 U = c₁² + c₂² + c₃² - 2 c₁ c₂ c₃ - 1` with `cᵢ = 1 - 2 Qᵢ`. -/
theorem four_mul_tripleU_eq_cos (C₁ C₂ C₃ : OrientedCircle) :
    4 * tripleU C₁ C₂ C₃ =
      (1 - 2 * inversiveInvariant C₁ C₂) ^ 2 +
        (1 - 2 * inversiveInvariant C₂ C₃) ^ 2 +
        (1 - 2 * inversiveInvariant C₃ C₁) ^ 2 -
        2 * (1 - 2 * inversiveInvariant C₁ C₂) *
          (1 - 2 * inversiveInvariant C₂ C₃) *
          (1 - 2 * inversiveInvariant C₃ C₁) - 1 := by
  rw [tripleU_def]; ring

private def lorentzDot (X Y : OrientedCircle) : ℝ :=
  X.b * Y.b + X.c * Y.c - (X.a * Y.d + Y.a * X.d) / 2

private lemma minkowski_gram_three_det (C₁ C₂ C₃ : OrientedCircle) :
    -(Matrix.of ![![lorentzDot C₁ C₁, lorentzDot C₁ C₂, lorentzDot C₁ C₃],
        ![lorentzDot C₂ C₁, lorentzDot C₂ C₂, lorentzDot C₂ C₃],
        ![lorentzDot C₃ C₁, lorentzDot C₃ C₂, lorentzDot C₃ C₃]]).det =
      delta2 C₁ C₂ C₃ ^ 2 + delta3 C₁ C₂ C₃ ^ 2 - delta1 C₁ C₂ C₃ * delta4 C₁ C₂ C₃ := by
  rw [Matrix.det_fin_three, delta1_eq, delta2_eq, delta3_eq, delta4_eq]
  simp [lorentzDot]
  ring

/-- Determinant identity `4 U = Δ₂² + Δ₃² - Δ₁ Δ₄`. -/
theorem four_mul_tripleU_eq_deltas (C₁ C₂ C₃ : OrientedCircle) :
    4 * tripleU C₁ C₂ C₃ =
      delta2 C₁ C₂ C₃ ^ 2 + delta3 C₁ C₂ C₃ ^ 2 - delta1 C₁ C₂ C₃ * delta4 C₁ C₂ C₃ := by
  rw [← minkowski_gram_three_det C₁ C₂ C₃, four_mul_tripleU_eq_cos]
  have h11 : lorentzDot C₁ C₁ = 1 := by simp only [lorentzDot]; linarith [C₁.norm_eq]
  have h22 : lorentzDot C₂ C₂ = 1 := by simp only [lorentzDot]; linarith [C₂.norm_eq]
  have h33 : lorentzDot C₃ C₃ = 1 := by simp only [lorentzDot]; linarith [C₃.norm_eq]
  have h12 : lorentzDot C₁ C₂ = 1 - 2 * inversiveInvariant C₁ C₂ := by
    simp only [lorentzDot, inversiveInvariant_def]; ring
  have h21 : lorentzDot C₂ C₁ = 1 - 2 * inversiveInvariant C₁ C₂ := by
    simp only [lorentzDot, inversiveInvariant_def]; ring
  have h23 : lorentzDot C₂ C₃ = 1 - 2 * inversiveInvariant C₂ C₃ := by
    simp only [lorentzDot, inversiveInvariant_def]; ring
  have h32 : lorentzDot C₃ C₂ = 1 - 2 * inversiveInvariant C₂ C₃ := by
    simp only [lorentzDot, inversiveInvariant_def]; ring
  have h31 : lorentzDot C₃ C₁ = 1 - 2 * inversiveInvariant C₃ C₁ := by
    simp only [lorentzDot, inversiveInvariant_def]; ring
  have h13 : lorentzDot C₁ C₃ = 1 - 2 * inversiveInvariant C₃ C₁ := by
    simp only [lorentzDot, inversiveInvariant_def]; ring
  rw [Matrix.det_fin_three]
  simp [h11, h22, h33, h12, h21, h23, h32, h31, h13]
  ring

/-- Cyclic weight `vᵢ = Qᵢ(Qᵢ - Qⱼ - Qₖ)`. -/
def tripleWeight (q₁ q₂ q₃ : ℝ) : ℝ :=
  q₁ * (q₁ - q₂ - q₃)

theorem tripleWeight_def (q₁ q₂ q₃ : ℝ) :
    tripleWeight q₁ q₂ q₃ = q₁ * (q₁ - q₂ - q₃) := by rfl

/-- Coefficient `V = ∑ aᵢ vⱼ = a₁ v₂ + a₂ v₃ + a₃ v₁`. -/
def tripleV (C₁ C₂ C₃ : OrientedCircle) : ℝ :=
  C₁.a * tripleWeight (inversiveInvariant C₂ C₃) (inversiveInvariant C₃ C₁)
      (inversiveInvariant C₁ C₂) +
    C₂.a * tripleWeight (inversiveInvariant C₃ C₁) (inversiveInvariant C₁ C₂)
      (inversiveInvariant C₂ C₃) +
    C₃.a * tripleWeight (inversiveInvariant C₁ C₂) (inversiveInvariant C₂ C₃)
      (inversiveInvariant C₃ C₁)

/-- Linear combination `V_b = ∑ bᵢ vⱼ = b₁ v₂ + b₂ v₃ + b₃ v₁`. -/
def tripleVb (C₁ C₂ C₃ : OrientedCircle) : ℝ :=
  C₁.b * tripleWeight (inversiveInvariant C₂ C₃) (inversiveInvariant C₃ C₁)
      (inversiveInvariant C₁ C₂) +
    C₂.b * tripleWeight (inversiveInvariant C₃ C₁) (inversiveInvariant C₁ C₂)
      (inversiveInvariant C₂ C₃) +
    C₃.b * tripleWeight (inversiveInvariant C₁ C₂) (inversiveInvariant C₂ C₃)
      (inversiveInvariant C₃ C₁)

/-- Linear combination `V_c = ∑ cᵢ vⱼ = c₁ v₂ + c₂ v₃ + c₃ v₁`. -/
def tripleVc (C₁ C₂ C₃ : OrientedCircle) : ℝ :=
  C₁.c * tripleWeight (inversiveInvariant C₂ C₃) (inversiveInvariant C₃ C₁)
      (inversiveInvariant C₁ C₂) +
    C₂.c * tripleWeight (inversiveInvariant C₃ C₁) (inversiveInvariant C₁ C₂)
      (inversiveInvariant C₂ C₃) +
    C₃.c * tripleWeight (inversiveInvariant C₁ C₂) (inversiveInvariant C₂ C₃)
      (inversiveInvariant C₃ C₁)

/-- Linear combination `V_d = ∑ dᵢ vⱼ = d₁ v₂ + d₂ v₃ + d₃ v₁`. -/
def tripleVd (C₁ C₂ C₃ : OrientedCircle) : ℝ :=
  C₁.d * tripleWeight (inversiveInvariant C₂ C₃) (inversiveInvariant C₃ C₁)
      (inversiveInvariant C₁ C₂) +
    C₂.d * tripleWeight (inversiveInvariant C₃ C₁) (inversiveInvariant C₁ C₂)
      (inversiveInvariant C₂ C₃) +
    C₃.d * tripleWeight (inversiveInvariant C₁ C₂) (inversiveInvariant C₂ C₃)
      (inversiveInvariant C₃ C₁)

/-- Constant coefficient `W = ∑ aᵢ Qⱼ (aᵢ Qⱼ - 2 aⱼ Qₖ)`. -/
def tripleW (C₁ C₂ C₃ : OrientedCircle) : ℝ :=
  C₁.a * inversiveInvariant C₂ C₃ *
      (C₁.a * inversiveInvariant C₂ C₃ - 2 * C₂.a * inversiveInvariant C₃ C₁) +
    C₂.a * inversiveInvariant C₃ C₁ *
      (C₂.a * inversiveInvariant C₃ C₁ - 2 * C₃.a * inversiveInvariant C₁ C₂) +
    C₃.a * inversiveInvariant C₁ C₂ *
      (C₃.a * inversiveInvariant C₁ C₂ - 2 * C₁.a * inversiveInvariant C₂ C₃)

theorem tripleV_def (C₁ C₂ C₃ : OrientedCircle) :
    tripleV C₁ C₂ C₃ =
      C₁.a * tripleWeight (inversiveInvariant C₂ C₃) (inversiveInvariant C₃ C₁)
          (inversiveInvariant C₁ C₂) +
        C₂.a * tripleWeight (inversiveInvariant C₃ C₁) (inversiveInvariant C₁ C₂)
          (inversiveInvariant C₂ C₃) +
        C₃.a * tripleWeight (inversiveInvariant C₁ C₂) (inversiveInvariant C₂ C₃)
          (inversiveInvariant C₃ C₁) := by rfl

theorem tripleVb_def (C₁ C₂ C₃ : OrientedCircle) :
    tripleVb C₁ C₂ C₃ =
      C₁.b * tripleWeight (inversiveInvariant C₂ C₃) (inversiveInvariant C₃ C₁)
          (inversiveInvariant C₁ C₂) +
        C₂.b * tripleWeight (inversiveInvariant C₃ C₁) (inversiveInvariant C₁ C₂)
          (inversiveInvariant C₂ C₃) +
        C₃.b * tripleWeight (inversiveInvariant C₁ C₂) (inversiveInvariant C₂ C₃)
          (inversiveInvariant C₃ C₁) := by rfl

theorem tripleVc_def (C₁ C₂ C₃ : OrientedCircle) :
    tripleVc C₁ C₂ C₃ =
      C₁.c * tripleWeight (inversiveInvariant C₂ C₃) (inversiveInvariant C₃ C₁)
          (inversiveInvariant C₁ C₂) +
        C₂.c * tripleWeight (inversiveInvariant C₃ C₁) (inversiveInvariant C₁ C₂)
          (inversiveInvariant C₂ C₃) +
        C₃.c * tripleWeight (inversiveInvariant C₁ C₂) (inversiveInvariant C₂ C₃)
          (inversiveInvariant C₃ C₁) := by rfl

theorem tripleVd_def (C₁ C₂ C₃ : OrientedCircle) :
    tripleVd C₁ C₂ C₃ =
      C₁.d * tripleWeight (inversiveInvariant C₂ C₃) (inversiveInvariant C₃ C₁)
          (inversiveInvariant C₁ C₂) +
        C₂.d * tripleWeight (inversiveInvariant C₃ C₁) (inversiveInvariant C₁ C₂)
          (inversiveInvariant C₂ C₃) +
        C₃.d * tripleWeight (inversiveInvariant C₁ C₂) (inversiveInvariant C₂ C₃)
          (inversiveInvariant C₃ C₁) := by rfl

theorem tripleW_def (C₁ C₂ C₃ : OrientedCircle) :
    tripleW C₁ C₂ C₃ =
      C₁.a * inversiveInvariant C₂ C₃ *
          (C₁.a * inversiveInvariant C₂ C₃ - 2 * C₂.a * inversiveInvariant C₃ C₁) +
        C₂.a * inversiveInvariant C₃ C₁ *
          (C₂.a * inversiveInvariant C₃ C₁ - 2 * C₃.a * inversiveInvariant C₁ C₂) +
        C₃.a * inversiveInvariant C₁ C₂ *
          (C₃.a * inversiveInvariant C₁ C₂ - 2 * C₁.a * inversiveInvariant C₂ C₃) := by rfl

theorem tripleV_cycle (C₁ C₂ C₃ : OrientedCircle) :
    tripleV C₂ C₃ C₁ = tripleV C₁ C₂ C₃ := by rw [tripleV_def, tripleV_def]; ring
theorem tripleVb_cycle (C₁ C₂ C₃ : OrientedCircle) :
    tripleVb C₂ C₃ C₁ = tripleVb C₁ C₂ C₃ := by rw [tripleVb_def, tripleVb_def]; ring
theorem tripleVc_cycle (C₁ C₂ C₃ : OrientedCircle) :
    tripleVc C₂ C₃ C₁ = tripleVc C₁ C₂ C₃ := by rw [tripleVc_def, tripleVc_def]; ring
theorem tripleVd_cycle (C₁ C₂ C₃ : OrientedCircle) :
    tripleVd C₂ C₃ C₁ = tripleVd C₁ C₂ C₃ := by rw [tripleVd_def, tripleVd_def]; ring
theorem tripleW_cycle (C₁ C₂ C₃ : OrientedCircle) :
    tripleW C₂ C₃ C₁ = tripleW C₁ C₂ C₃ := by rw [tripleW_def, tripleW_def]; ring

@[simp]
theorem tripleV_neg_all (C₁ C₂ C₃ : OrientedCircle) :
    tripleV (-C₁) (-C₂) (-C₃) = -tripleV C₁ C₂ C₃ := by
  rw [tripleV_def, tripleV_def]; simp; ring
@[simp]
theorem tripleVb_neg_all (C₁ C₂ C₃ : OrientedCircle) :
    tripleVb (-C₁) (-C₂) (-C₃) = -tripleVb C₁ C₂ C₃ := by
  rw [tripleVb_def, tripleVb_def]; simp; ring
@[simp]
theorem tripleVc_neg_all (C₁ C₂ C₃ : OrientedCircle) :
    tripleVc (-C₁) (-C₂) (-C₃) = -tripleVc C₁ C₂ C₃ := by
  rw [tripleVc_def, tripleVc_def]; simp; ring
@[simp]
theorem tripleVd_neg_all (C₁ C₂ C₃ : OrientedCircle) :
    tripleVd (-C₁) (-C₂) (-C₃) = -tripleVd C₁ C₂ C₃ := by
  rw [tripleVd_def, tripleVd_def]; simp; ring
@[simp]
theorem tripleW_neg_all (C₁ C₂ C₃ : OrientedCircle) :
    tripleW (-C₁) (-C₂) (-C₃) = tripleW C₁ C₂ C₃ := by
  rw [tripleW_def, tripleW_def]; simp; ring

/-- Key Minkowski inner-product pairing `2 bᵢ V_b + 2 cᵢ V_c - aᵢ V_d - dᵢ V_a = 2 U`. -/
theorem tripleV_pairing_fst (C₁ C₂ C₃ : OrientedCircle) :
    2 * C₁.b * tripleVb C₁ C₂ C₃ + 2 * C₁.c * tripleVc C₁ C₂ C₃ -
      C₁.a * tripleVd C₁ C₂ C₃ - C₁.d * tripleV C₁ C₂ C₃ = 2 * tripleU C₁ C₂ C₃ := by
  simp only [tripleV_def, tripleVb_def, tripleVc_def, tripleVd_def, tripleU_def, tripleWeight_def]
  have hn₁ := C₁.norm_eq
  have h12 : 2 * (C₁.b * C₂.b + C₁.c * C₂.c) - C₁.a * C₂.d - C₁.d * C₂.a =
      2 * (1 - 2 * inversiveInvariant C₁ C₂) := by
    rw [inversiveInvariant_def]; ring
  have h13 : 2 * (C₁.b * C₃.b + C₁.c * C₃.c) - C₁.a * C₃.d - C₁.d * C₃.a =
      2 * (1 - 2 * inversiveInvariant C₃ C₁) := by
    rw [inversiveInvariant_def]; ring
  set Q₁ := inversiveInvariant C₁ C₂
  set Q₂ := inversiveInvariant C₂ C₃
  set Q₃ := inversiveInvariant C₃ C₁
  set w₂ := Q₂ * (Q₂ - Q₃ - Q₁)
  set w₃ := Q₃ * (Q₃ - Q₁ - Q₂)
  set w₁ := Q₁ * (Q₁ - Q₂ - Q₃)
  linear_combination 2 * w₂ * hn₁ + w₃ * h12 + w₁ * h13

theorem tripleV_pairing_snd (C₁ C₂ C₃ : OrientedCircle) :
    2 * C₂.b * tripleVb C₁ C₂ C₃ + 2 * C₂.c * tripleVc C₁ C₂ C₃ -
      C₂.a * tripleVd C₁ C₂ C₃ - C₂.d * tripleV C₁ C₂ C₃ = 2 * tripleU C₁ C₂ C₃ := by
  have h := tripleV_pairing_fst C₂ C₃ C₁
  rwa [tripleV_cycle, tripleVb_cycle, tripleVc_cycle, tripleVd_cycle, tripleU_cycle] at h

theorem tripleV_pairing_thd (C₁ C₂ C₃ : OrientedCircle) :
    2 * C₃.b * tripleVb C₁ C₂ C₃ + 2 * C₃.c * tripleVc C₁ C₂ C₃ -
      C₃.a * tripleVd C₁ C₂ C₃ - C₃.d * tripleV C₁ C₂ C₃ = 2 * tripleU C₁ C₂ C₃ := by
  have h := tripleV_pairing_snd C₂ C₃ C₁
  rwa [tripleV_cycle, tripleVb_cycle, tripleVc_cycle, tripleVd_cycle, tripleU_cycle] at h

private lemma tripleV_cramer_comb (C₁ C₂ C₃ : OrientedCircle) (α₁ α₂ α₃ : ℝ) :
    α₁ * (2 * C₁.b * tripleVb C₁ C₂ C₃ + 2 * C₁.c * tripleVc C₁ C₂ C₃ -
      C₁.a * tripleVd C₁ C₂ C₃ - C₁.d * tripleV C₁ C₂ C₃ - 2 * tripleU C₁ C₂ C₃) +
    α₂ * (2 * C₂.b * tripleVb C₁ C₂ C₃ + 2 * C₂.c * tripleVc C₁ C₂ C₃ -
      C₂.a * tripleVd C₁ C₂ C₃ - C₂.d * tripleV C₁ C₂ C₃ - 2 * tripleU C₁ C₂ C₃) +
    α₃ * (2 * C₃.b * tripleVb C₁ C₂ C₃ + 2 * C₃.c * tripleVc C₁ C₂ C₃ -
      C₃.a * tripleVd C₁ C₂ C₃ - C₃.d * tripleV C₁ C₂ C₃ - 2 * tripleU C₁ C₂ C₃) = 0 := by
  have h1 := sub_eq_zero.mpr (tripleV_pairing_fst C₁ C₂ C₃)
  have h2 := sub_eq_zero.mpr (tripleV_pairing_snd C₁ C₂ C₃)
  have h3 := sub_eq_zero.mpr (tripleV_pairing_thd C₁ C₂ C₃)
  rw [h1, h2, h3]
  ring

/-- Cramer identity for `V_b`: `V Δ₂ - U Δ_{ac} = Δ₄ V_b`. -/
theorem tripleBV_b (C₁ C₂ C₃ : OrientedCircle) :
    tripleV C₁ C₂ C₃ * delta2 C₁ C₂ C₃ - tripleU C₁ C₂ C₃ * deltaAC C₁ C₂ C₃ =
      delta4 C₁ C₂ C₃ * tripleVb C₁ C₂ C₃ := by
  have h := tripleV_cramer_comb C₁ C₂ C₃
    ((C₂.a * C₃.c - C₃.a * C₂.c) / 2)
    (-(C₁.a * C₃.c - C₃.a * C₁.c) / 2)
    ((C₁.a * C₂.c - C₂.a * C₁.c) / 2)
  rw [delta2_eq, deltaAC_eq, delta4_eq]
  linear_combination h

/-- Cramer identity for `V_c`: `V Δ₃ + U Δ_{ab} = Δ₄ V_c`. -/
theorem tripleBV_c (C₁ C₂ C₃ : OrientedCircle) :
    tripleV C₁ C₂ C₃ * delta3 C₁ C₂ C₃ + tripleU C₁ C₂ C₃ * deltaAB C₁ C₂ C₃ =
      delta4 C₁ C₂ C₃ * tripleVc C₁ C₂ C₃ := by
  have h := tripleV_cramer_comb C₁ C₂ C₃
    (-(C₂.a * C₃.b - C₃.a * C₂.b) / 2)
    ((C₁.a * C₃.b - C₃.a * C₁.b) / 2)
    (-(C₁.a * C₂.b - C₂.a * C₁.b) / 2)
  rw [delta3_eq, deltaAB_eq, delta4_eq]
  linear_combination h

/-- Cramer identity for `V_d`: `V Δ₁ - 2 U Δ_{bc} = Δ₄ V_d`. -/
theorem tripleBV_d (C₁ C₂ C₃ : OrientedCircle) :
    tripleV C₁ C₂ C₃ * delta1 C₁ C₂ C₃ - 2 * tripleU C₁ C₂ C₃ * deltaBC C₁ C₂ C₃ =
      delta4 C₁ C₂ C₃ * tripleVd C₁ C₂ C₃ := by
  have h := tripleV_cramer_comb C₁ C₂ C₃
    (C₂.b * C₃.c - C₃.b * C₂.c)
    (-(C₁.b * C₃.c - C₃.b * C₁.c))
    (C₁.b * C₂.c - C₂.b * C₁.c)
  rw [delta1_eq, deltaBC_eq, delta4_eq]
  linear_combination h

/-- Lorentz norm squared of `(V, V_b, V_c, V_d)`: `V_b² + V_c² - V V_d = U (U - 4 Q₁ Q₂ Q₃)`. -/
theorem tripleV_norm_eq (C₁ C₂ C₃ : OrientedCircle) :
    tripleVb C₁ C₂ C₃ ^ 2 + tripleVc C₁ C₂ C₃ ^ 2 -
      tripleV C₁ C₂ C₃ * tripleVd C₁ C₂ C₃ =
      tripleU C₁ C₂ C₃ * (tripleU C₁ C₂ C₃ -
        4 * inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁) := by
  have h1 := tripleV_pairing_fst C₁ C₂ C₃
  have h2 := tripleV_pairing_snd C₁ C₂ C₃
  have h3 := tripleV_pairing_thd C₁ C₂ C₃
  simp only [tripleV_def, tripleVb_def, tripleVc_def, tripleVd_def, tripleWeight_def] at *
  set Q₁ := inversiveInvariant C₁ C₂
  set Q₂ := inversiveInvariant C₂ C₃
  set Q₃ := inversiveInvariant C₃ C₁
  set w₂ := Q₂ * (Q₂ - Q₃ - Q₁)
  set w₃ := Q₃ * (Q₃ - Q₁ - Q₂)
  set w₁ := Q₁ * (Q₁ - Q₂ - Q₃)
  have hcomb : 2 * (C₁.b * w₂ + C₂.b * w₃ + C₃.b * w₁) ^ 2 +
      2 * (C₁.c * w₂ + C₂.c * w₃ + C₃.c * w₁) ^ 2 -
      2 * (C₁.a * w₂ + C₂.a * w₃ + C₃.a * w₁) * (C₁.d * w₂ + C₂.d * w₃ + C₃.d * w₁) =
      w₂ * (2 * C₁.b * (C₁.b * w₂ + C₂.b * w₃ + C₃.b * w₁) +
        2 * C₁.c * (C₁.c * w₂ + C₂.c * w₃ + C₃.c * w₁) -
        C₁.a * (C₁.d * w₂ + C₂.d * w₃ + C₃.d * w₁) -
        C₁.d * (C₁.a * w₂ + C₂.a * w₃ + C₃.a * w₁)) +
      w₃ * (2 * C₂.b * (C₁.b * w₂ + C₂.b * w₃ + C₃.b * w₁) +
        2 * C₂.c * (C₁.c * w₂ + C₂.c * w₃ + C₃.c * w₁) -
        C₂.a * (C₁.d * w₂ + C₂.d * w₃ + C₃.d * w₁) -
        C₂.d * (C₁.a * w₂ + C₂.a * w₃ + C₃.a * w₁)) +
      w₁ * (2 * C₃.b * (C₁.b * w₂ + C₂.b * w₃ + C₃.b * w₁) +
        2 * C₃.c * (C₁.c * w₂ + C₂.c * w₃ + C₃.c * w₁) -
        C₃.a * (C₁.d * w₂ + C₂.d * w₃ + C₃.d * w₁) -
        C₃.d * (C₁.a * w₂ + C₂.a * w₃ + C₃.a * w₁)) := by ring
  rw [h1, h2, h3] at hcomb
  have hw : w₂ + w₃ + w₁ = tripleU C₁ C₂ C₃ - 4 * Q₁ * Q₂ * Q₃ := by
    dsimp only [w₂, w₃, w₁]
    rw [tripleU_def]
    ring
  linear_combination hcomb / 2 + tripleU C₁ C₂ C₃ * hw

/-- Minkowski orthogonality between `(V, V_b, V_c, V_d)` and `(Δ₄, Δ₂, Δ₃, Δ₁)`. -/
theorem tripleV_lorentz_delta (C₁ C₂ C₃ : OrientedCircle) :
    tripleVb C₁ C₂ C₃ * delta2 C₁ C₂ C₃ + tripleVc C₁ C₂ C₃ * delta3 C₁ C₂ C₃ -
      (tripleV C₁ C₂ C₃ * delta1 C₁ C₂ C₃ + tripleVd C₁ C₂ C₃ * delta4 C₁ C₂ C₃) / 2 = 0 := by
  simp only [tripleV_def, tripleVb_def, tripleVc_def, tripleVd_def]
  linear_combination
    -(tripleWeight (inversiveInvariant C₂ C₃) (inversiveInvariant C₃ C₁)
        (inversiveInvariant C₁ C₂)) / 2 * delta_row_syzygy_fst C₁ C₂ C₃ -
    (tripleWeight (inversiveInvariant C₃ C₁) (inversiveInvariant C₁ C₂)
        (inversiveInvariant C₂ C₃)) / 2 * delta_row_syzygy_snd C₁ C₂ C₃ -
    (tripleWeight (inversiveInvariant C₁ C₂) (inversiveInvariant C₂ C₃)
        (inversiveInvariant C₃ C₁)) / 2 * delta_row_syzygy_thd C₁ C₂ C₃

private lemma det_fin_four (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  have hs00 : (0 : Fin 4).succAbove 0 = 1 := rfl
  have hs01 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have hs02 : (0 : Fin 4).succAbove 2 = 3 := rfl
  have hs10 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have hs11 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have hs12 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have hs20 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have hs21 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have hs22 : (2 : Fin 4).succAbove 2 = 3 := rfl
  have hs30 : (3 : Fin 4).succAbove 0 = 0 := rfl
  have hs31 : (3 : Fin 4).succAbove 1 = 1 := rfl
  have hs32 : (3 : Fin 4).succAbove 2 = 2 := rfl
  have hv0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have hv1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have hv2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [Matrix.det_succ_row M 0]
  simp only [Fin.sum_univ_four, Fin.isValue, Matrix.det_fin_three, Matrix.submatrix_apply,
    hs00, hs01, hs02, hs10, hs11, hs12, hs20, hs21, hs22, hs30, hs31, hs32, hv0, hv1, hv2, hv3]
  norm_num
  ring

private lemma det_of_fin_four
    (r00 r01 r02 r03 r10 r11 r12 r13 r20 r21 r22 r23 r30 r31 r32 r33 : ℝ) :
    (Matrix.of ![![r00, r01, r02, r03], ![r10, r11, r12, r13],
                 ![r20, r21, r22, r23], ![r30, r31, r32, r33]]).det =
      r00 * (r11 * (r22 * r33 - r23 * r32) -
             r12 * (r21 * r33 - r23 * r31) +
             r13 * (r21 * r32 - r22 * r31)) -
      r01 * (r10 * (r22 * r33 - r23 * r32) -
             r12 * (r20 * r33 - r23 * r30) +
             r13 * (r20 * r32 - r22 * r30)) +
      r02 * (r10 * (r21 * r33 - r23 * r31) -
             r11 * (r20 * r33 - r23 * r30) +
             r13 * (r20 * r31 - r21 * r30)) -
      r03 * (r10 * (r21 * r32 - r22 * r31) -
             r11 * (r20 * r32 - r22 * r30) +
             r12 * (r20 * r31 - r21 * r30)) := by
  rw [det_fin_four]
  simp

private lemma four_by_four_minkowski_det (C₁ C₂ C₃ : OrientedCircle) :
    (Matrix.of
      ![![lorentzDot C₁ C₁, lorentzDot C₁ C₂, lorentzDot C₁ C₃, C₁.a],
        ![lorentzDot C₂ C₁, lorentzDot C₂ C₂, lorentzDot C₂ C₃, C₂.a],
        ![lorentzDot C₃ C₁, lorentzDot C₃ C₂, lorentzDot C₃ C₃, C₃.a],
        ![C₁.a,             C₂.a,             C₃.a,             0]]).det =
      -delta4 C₁ C₂ C₃ ^ 2 := by
  let V : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![(C₁.a + C₁.d) / 2, C₁.b, C₁.c, (C₁.a - C₁.d) / 2],
                ![(C₂.a + C₂.d) / 2, C₂.b, C₂.c, (C₂.a - C₂.d) / 2],
                ![(C₃.a + C₃.d) / 2, C₃.b, C₃.c, (C₃.a - C₃.d) / 2],
                ![-1,                0,    0,    1]]
  let J : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![-1, 1, 1, 1]
  let G4 : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of
      ![![lorentzDot C₁ C₁, lorentzDot C₁ C₂, lorentzDot C₁ C₃, C₁.a],
        ![lorentzDot C₂ C₁, lorentzDot C₂ C₂, lorentzDot C₂ C₃, C₂.a],
        ![lorentzDot C₃ C₁, lorentzDot C₃ C₂, lorentzDot C₃ C₃, C₃.a],
        ![C₁.a,             C₂.a,             C₃.a,             0]]
  have hprod : G4 = V * J * V.transpose := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G4, lorentzDot, V, J, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_four] <;> ring
  have hdetJ : J.det = -1 := by
    rw [Matrix.det_diagonal]
    simp [Fin.prod_univ_four]
  have hdetV : V.det = delta4 C₁ C₂ C₃ := by
    rw [delta4_eq]
    let E : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 1]]
    have hE : E.det = 1 := by
      dsimp only [E]
      rw [det_of_fin_four]
      ring
    have hVE : (V * E).det = V.det := by rw [Matrix.det_mul, hE, mul_one]
    rw [← hVE]
    let VE : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![C₁.a, C₁.b, C₁.c, (C₁.a - C₁.d) / 2],
                  ![C₂.a, C₂.b, C₂.c, (C₂.a - C₂.d) / 2],
                  ![C₃.a, C₃.b, C₃.c, (C₃.a - C₃.d) / 2],
                  ![0,    0,    0,    1]]
    have hVE_eq : V * E = VE := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [V, E, VE, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
    rw [hVE_eq]
    dsimp only [VE]
    rw [det_of_fin_four]
    ring
  change G4.det = -delta4 C₁ C₂ C₃ ^ 2
  rw [hprod, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetJ, hdetV]
  ring

private lemma delta4_sq_eq_det4 (C₁ C₂ C₃ : OrientedCircle) :
    delta4 C₁ C₂ C₃ ^ 2 =
      -(Matrix.of
        ![![1, 1 - 2 * inversiveInvariant C₁ C₂, 1 - 2 * inversiveInvariant C₃ C₁, C₁.a],
          ![1 - 2 * inversiveInvariant C₁ C₂, 1, 1 - 2 * inversiveInvariant C₂ C₃, C₂.a],
          ![1 - 2 * inversiveInvariant C₃ C₁, 1 - 2 * inversiveInvariant C₂ C₃, 1, C₃.a],
          ![C₁.a, C₂.a, C₃.a, 0]]).det := by
  have h4 := four_by_four_minkowski_det C₁ C₂ C₃
  have h11 : lorentzDot C₁ C₁ = 1 := by simp only [lorentzDot]; linarith [C₁.norm_eq]
  have h22 : lorentzDot C₂ C₂ = 1 := by simp only [lorentzDot]; linarith [C₂.norm_eq]
  have h33 : lorentzDot C₃ C₃ = 1 := by simp only [lorentzDot]; linarith [C₃.norm_eq]
  have h12 : lorentzDot C₁ C₂ = 1 - 2 * inversiveInvariant C₁ C₂ := by
    simp only [lorentzDot, inversiveInvariant_def]; ring
  have h21 : lorentzDot C₂ C₁ = 1 - 2 * inversiveInvariant C₁ C₂ := by
    simp only [lorentzDot, inversiveInvariant_def]; ring
  have h23 : lorentzDot C₂ C₃ = 1 - 2 * inversiveInvariant C₂ C₃ := by
    simp only [lorentzDot, inversiveInvariant_def]; ring
  have h32 : lorentzDot C₃ C₂ = 1 - 2 * inversiveInvariant C₂ C₃ := by
    simp only [lorentzDot, inversiveInvariant_def]; ring
  have h31 : lorentzDot C₃ C₁ = 1 - 2 * inversiveInvariant C₃ C₁ := by
    simp only [lorentzDot, inversiveInvariant_def]; ring
  have h13 : lorentzDot C₁ C₃ = 1 - 2 * inversiveInvariant C₃ C₁ := by
    simp only [lorentzDot, inversiveInvariant_def]; ring
  have h4eq : Matrix.of
      ![![1, 1 - 2 * inversiveInvariant C₁ C₂, 1 - 2 * inversiveInvariant C₃ C₁, C₁.a],
        ![1 - 2 * inversiveInvariant C₁ C₂, 1, 1 - 2 * inversiveInvariant C₂ C₃, C₂.a],
        ![1 - 2 * inversiveInvariant C₃ C₁, 1 - 2 * inversiveInvariant C₂ C₃, 1, C₃.a],
        ![C₁.a, C₂.a, C₃.a, 0]] =
      Matrix.of
        ![![lorentzDot C₁ C₁, lorentzDot C₁ C₂, lorentzDot C₁ C₃, C₁.a],
          ![lorentzDot C₂ C₁, lorentzDot C₂ C₂, lorentzDot C₂ C₃, C₂.a],
          ![lorentzDot C₃ C₁, lorentzDot C₃ C₂, lorentzDot C₃ C₃, C₃.a],
          ![C₁.a,             C₂.a,             C₃.a,             0]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [h11, h22, h33, h12, h21, h23, h32, h31, h13]
  rw [h4eq, h4]
  ring

/-- Discriminant identity `V² - U W = Δ₄² Q₁ Q₂ Q₃`. -/
theorem tripleV_sq_sub_tripleU_mul_tripleW (C₁ C₂ C₃ : OrientedCircle) :
    tripleV C₁ C₂ C₃ ^ 2 - tripleU C₁ C₂ C₃ * tripleW C₁ C₂ C₃ =
      delta4 C₁ C₂ C₃ ^ 2 *
        (inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁) := by
  rw [delta4_sq_eq_det4, tripleV_def, tripleU_def, tripleW_def, det_of_fin_four]
  simp only [tripleWeight_def]
  ring

/-- Similarity-axis invariant `G = ∑ Q₁ (a₁ - a₃)(a₂ - a₃)`. -/
def tripleG (C₁ C₂ C₃ : OrientedCircle) : ℝ :=
  inversiveInvariant C₁ C₂ * (C₁.a - C₃.a) * (C₂.a - C₃.a) +
    inversiveInvariant C₂ C₃ * (C₂.a - C₁.a) * (C₃.a - C₁.a) +
    inversiveInvariant C₃ C₁ * (C₃.a - C₂.a) * (C₁.a - C₂.a)

theorem tripleG_def (C₁ C₂ C₃ : OrientedCircle) :
    tripleG C₁ C₂ C₃ =
      inversiveInvariant C₁ C₂ * (C₁.a - C₃.a) * (C₂.a - C₃.a) +
        inversiveInvariant C₂ C₃ * (C₂.a - C₁.a) * (C₃.a - C₁.a) +
        inversiveInvariant C₃ C₁ * (C₃.a - C₂.a) * (C₁.a - C₂.a) := by rfl

/-- Identity `G = (Δ_{ab}² + Δ_{ac}²) / 4`. -/
theorem tripleG_eq_deltas (C₁ C₂ C₃ : OrientedCircle) :
    tripleG C₁ C₂ C₃ = (deltaAB C₁ C₂ C₃ ^ 2 + deltaAC C₁ C₂ C₃ ^ 2) / 4 := by
  have hn₁ := C₁.norm_eq; have hn₂ := C₂.norm_eq; have hn₃ := C₃.norm_eq
  rw [tripleG_def, inversiveInvariant_def, inversiveInvariant_def, inversiveInvariant_def,
    deltaAB_eq, deltaAC_eq]
  linear_combination
    -(C₂.a - C₃.a) ^ 2 * hn₁ / 4 -
    (C₃.a - C₁.a) ^ 2 * hn₂ / 4 -
    (C₁.a - C₂.a) ^ 2 * hn₃ / 4

theorem tripleG_nonneg (C₁ C₂ C₃ : OrientedCircle) : 0 ≤ tripleG C₁ C₂ C₃ := by
  rw [tripleG_eq_deltas]; positivity

/-- Perpendicularity invariant `P_⊥` of three oriented circles. -/
def triplePPerp (C₁ C₂ C₃ : OrientedCircle) : ℝ :=
  C₁.a ^ 2 * (1 - inversiveInvariant C₂ C₃) * inversiveInvariant C₂ C₃ +
    C₂.a ^ 2 * (1 - inversiveInvariant C₃ C₁) * inversiveInvariant C₃ C₁ +
    C₃.a ^ 2 * (1 - inversiveInvariant C₁ C₂) * inversiveInvariant C₁ C₂ +
    C₁.a * C₂.a * (inversiveInvariant C₁ C₂ - inversiveInvariant C₃ C₁ -
      inversiveInvariant C₂ C₃ + 2 * inversiveInvariant C₃ C₁ * inversiveInvariant C₂ C₃) +
    C₂.a * C₃.a * (inversiveInvariant C₂ C₃ - inversiveInvariant C₁ C₂ -
      inversiveInvariant C₃ C₁ + 2 * inversiveInvariant C₁ C₂ * inversiveInvariant C₃ C₁) +
    C₃.a * C₁.a * (inversiveInvariant C₃ C₁ - inversiveInvariant C₂ C₃ -
      inversiveInvariant C₁ C₂ + 2 * inversiveInvariant C₂ C₃ * inversiveInvariant C₁ C₂)

theorem triplePPerp_def (C₁ C₂ C₃ : OrientedCircle) :
    triplePPerp C₁ C₂ C₃ =
      C₁.a ^ 2 * (1 - inversiveInvariant C₂ C₃) * inversiveInvariant C₂ C₃ +
        C₂.a ^ 2 * (1 - inversiveInvariant C₃ C₁) * inversiveInvariant C₃ C₁ +
        C₃.a ^ 2 * (1 - inversiveInvariant C₁ C₂) * inversiveInvariant C₁ C₂ +
        C₁.a * C₂.a * (inversiveInvariant C₁ C₂ - inversiveInvariant C₃ C₁ -
          inversiveInvariant C₂ C₃ + 2 * inversiveInvariant C₃ C₁ * inversiveInvariant C₂ C₃) +
        C₂.a * C₃.a * (inversiveInvariant C₂ C₃ - inversiveInvariant C₁ C₂ -
          inversiveInvariant C₃ C₁ + 2 * inversiveInvariant C₁ C₂ * inversiveInvariant C₃ C₁) +
        C₃.a * C₁.a * (inversiveInvariant C₃ C₁ - inversiveInvariant C₂ C₃ -
          inversiveInvariant C₁ C₂ + 2 * inversiveInvariant C₂ C₃ * inversiveInvariant C₁ C₂) := by
  rfl

/-- Identity `4 P_⊥ = Δ₄²`. -/
theorem four_mul_triplePPerp_eq_delta4_sq (C₁ C₂ C₃ : OrientedCircle) :
    4 * triplePPerp C₁ C₂ C₃ = delta4 C₁ C₂ C₃ ^ 2 := by
  rw [delta4_sq_eq_det4, triplePPerp_def, det_of_fin_four]
  ring

theorem triplePPerp_nonneg (C₁ C₂ C₃ : OrientedCircle) : 0 ≤ triplePPerp C₁ C₂ C₃ := by
  linarith [four_mul_triplePPerp_eq_delta4_sq C₁ C₂ C₃, sq_nonneg (delta4 C₁ C₂ C₃)]

/-- Isogonal constant term `W' = W c₀² - Δ₄² (1 - c₀²) / 4`. -/
def isoWPrime (C₁ C₂ C₃ : OrientedCircle) (c₀ : ℝ) : ℝ :=
  tripleW C₁ C₂ C₃ * c₀ ^ 2 - delta4 C₁ C₂ C₃ ^ 2 * (1 - c₀ ^ 2) / 4

theorem isoWPrime_def (C₁ C₂ C₃ : OrientedCircle) (c₀ : ℝ) :
    isoWPrime C₁ C₂ C₃ c₀ =
      tripleW C₁ C₂ C₃ * c₀ ^ 2 - delta4 C₁ C₂ C₃ ^ 2 * (1 - c₀ ^ 2) / 4 := by rfl

/-- Identity `W' = G c₀² - Δ₄² / 4`. -/
theorem isoWPrime_eq_tripleG (C₁ C₂ C₃ : OrientedCircle) (c₀ : ℝ) :
    isoWPrime C₁ C₂ C₃ c₀ = tripleG C₁ C₂ C₃ * c₀ ^ 2 - delta4 C₁ C₂ C₃ ^ 2 / 4 := by
  rw [isoWPrime_def, ← four_mul_triplePPerp_eq_delta4_sq]
  have hWG : tripleW C₁ C₂ C₃ + triplePPerp C₁ C₂ C₃ = tripleG C₁ C₂ C₃ := by
    rw [tripleW_def, triplePPerp_def, tripleG_def]; ring
  linear_combination c₀ ^ 2 * hWG

/-- Isogonal discriminant `D = U (1 - c₀²) / 4 + Q₁ Q₂ Q₃ c₀²`. -/
def isoDisc (C₁ C₂ C₃ : OrientedCircle) (c₀ : ℝ) : ℝ :=
  tripleU C₁ C₂ C₃ * (1 - c₀ ^ 2) / 4 +
    inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁ * c₀ ^ 2

theorem isoDisc_def (C₁ C₂ C₃ : OrientedCircle) (c₀ : ℝ) :
    isoDisc C₁ C₂ C₃ c₀ =
      tripleU C₁ C₂ C₃ * (1 - c₀ ^ 2) / 4 +
        inversiveInvariant C₁ C₂ * inversiveInvariant C₂ C₃ * inversiveInvariant C₃ C₁ * c₀ ^ 2 :=
  by rfl

/-- Discriminant identity `(V c₀)² - U W' = Δ₄² D`. -/
theorem isoDisc_identity (C₁ C₂ C₃ : OrientedCircle) (c₀ : ℝ) :
    (tripleV C₁ C₂ C₃ * c₀) ^ 2 - tripleU C₁ C₂ C₃ * isoWPrime C₁ C₂ C₃ c₀ =
      delta4 C₁ C₂ C₃ ^ 2 * isoDisc C₁ C₂ C₃ c₀ := by
  rw [isoWPrime_def, isoDisc_def]
  have hVW := tripleV_sq_sub_tripleU_mul_tripleW C₁ C₂ C₃
  linear_combination c₀ ^ 2 * hVW

/-- Radical center `(-Δ₂/Δ₄, -Δ₃/Δ₄)` of three oriented circles (defined for `Δ₄ ≠ 0`). -/
def radicalCenter (C₁ C₂ C₃ : OrientedCircle) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(delta2 C₁ C₂ C₃ / delta4 C₁ C₂ C₃), -(delta3 C₁ C₂ C₃ / delta4 C₁ C₂ C₃)]

theorem radicalCenter_def (C₁ C₂ C₃ : OrientedCircle) :
    radicalCenter C₁ C₂ C₃ =
      WithLp.toLp 2 ![-(delta2 C₁ C₂ C₃ / delta4 C₁ C₂ C₃),
        -(delta3 C₁ C₂ C₃ / delta4 C₁ C₂ C₃)] := by rfl

@[simp, grind =]
theorem radicalCenter_apply_zero (C₁ C₂ C₃ : OrientedCircle) :
    radicalCenter C₁ C₂ C₃ 0 = -(delta2 C₁ C₂ C₃ / delta4 C₁ C₂ C₃) := by rfl

@[simp, grind =]
theorem radicalCenter_apply_one (C₁ C₂ C₃ : OrientedCircle) :
    radicalCenter C₁ C₂ C₃ 1 = -(delta3 C₁ C₂ C₃ / delta4 C₁ C₂ C₃) := by rfl

/-- Value of `Cᵢ.eval` at `radicalCenter C₁ C₂ C₃`: equals `4 Cᵢ.a U / Δ₄²` when `Δ₄ ≠ 0`. -/
theorem eval_radicalCenter_fst {C₁ C₂ C₃ : OrientedCircle} (hd4 : delta4 C₁ C₂ C₃ ≠ 0) :
    C₁.eval (radicalCenter C₁ C₂ C₃) =
      4 * C₁.a * tripleU C₁ C₂ C₃ / delta4 C₁ C₂ C₃ ^ 2 := by
  have hnorm : ‖radicalCenter C₁ C₂ C₃‖ ^ 2 =
      (-(delta2 C₁ C₂ C₃ / delta4 C₁ C₂ C₃)) ^ 2 + (-(delta3 C₁ C₂ C₃ / delta4 C₁ C₂ C₃)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two]; ring
  rw [eval_def, hnorm, radicalCenter_apply_zero, radicalCenter_apply_one]
  have h4U := four_mul_tripleU_eq_deltas C₁ C₂ C₃
  have hsyz := delta_row_syzygy_fst C₁ C₂ C₃
  field_simp [hd4]
  linear_combination -C₁.a * h4U + delta4 C₁ C₂ C₃ * hsyz

theorem eval_radicalCenter_snd {C₁ C₂ C₃ : OrientedCircle} (hd4 : delta4 C₁ C₂ C₃ ≠ 0) :
    C₂.eval (radicalCenter C₁ C₂ C₃) =
      4 * C₂.a * tripleU C₁ C₂ C₃ / delta4 C₁ C₂ C₃ ^ 2 := by
  have h := eval_radicalCenter_fst (C₁ := C₂) (C₂ := C₃) (C₃ := C₁)
    (by rwa [delta4_cycle])
  have hrc : radicalCenter C₂ C₃ C₁ = radicalCenter C₁ C₂ C₃ := by
    ext i; fin_cases i <;> simp [delta2_cycle, delta3_cycle, delta4_cycle]
  rw [hrc, tripleU_cycle, delta4_cycle] at h
  exact h

theorem eval_radicalCenter_thd {C₁ C₂ C₃ : OrientedCircle} (hd4 : delta4 C₁ C₂ C₃ ≠ 0) :
    C₃.eval (radicalCenter C₁ C₂ C₃) =
      4 * C₃.a * tripleU C₁ C₂ C₃ / delta4 C₁ C₂ C₃ ^ 2 := by
  have h := eval_radicalCenter_snd (C₁ := C₂) (C₂ := C₃) (C₃ := C₁)
    (by rwa [delta4_cycle])
  have hrc : radicalCenter C₂ C₃ C₁ = radicalCenter C₁ C₂ C₃ := by
    ext i; fin_cases i <;> simp [delta2_cycle, delta3_cycle, delta4_cycle]
  rw [hrc, tripleU_cycle, delta4_cycle] at h
  exact h

/-- Similarity center `M₁₂ = (-(b₁ - b₂)/(a₁ - a₂), -(c₁ - c₂)/(a₁ - a₂))` (for `a₁ ≠ a₂`). -/
def similarityCenter (C₁ C₂ : OrientedCircle) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-((C₁.b - C₂.b) / (C₁.a - C₂.a)), -((C₁.c - C₂.c) / (C₁.a - C₂.a))]

theorem similarityCenter_def (C₁ C₂ : OrientedCircle) :
    similarityCenter C₁ C₂ =
      WithLp.toLp 2 ![-((C₁.b - C₂.b) / (C₁.a - C₂.a)), -((C₁.c - C₂.c) / (C₁.a - C₂.a))] :=
  by rfl

@[simp, grind =]
theorem similarityCenter_apply_zero (C₁ C₂ : OrientedCircle) :
    similarityCenter C₁ C₂ 0 = -((C₁.b - C₂.b) / (C₁.a - C₂.a)) := by rfl

@[simp, grind =]
theorem similarityCenter_apply_one (C₁ C₂ : OrientedCircle) :
    similarityCenter C₁ C₂ 1 = -((C₁.c - C₂.c) / (C₁.a - C₂.a)) := by rfl

/-- Similarity-axis affine form `x Δ_{ac} - y Δ_{ab} + Δ_{bc}` of `(C₁, C₂, C₃)`. -/
def similarityAxisEval (C₁ C₂ C₃ : OrientedCircle) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  p 0 * deltaAC C₁ C₂ C₃ - p 1 * deltaAB C₁ C₂ C₃ + deltaBC C₁ C₂ C₃

theorem similarityAxisEval_def (C₁ C₂ C₃ : OrientedCircle) (p : EuclideanSpace ℝ (Fin 2)) :
    similarityAxisEval C₁ C₂ C₃ p =
      p 0 * deltaAC C₁ C₂ C₃ - p 1 * deltaAB C₁ C₂ C₃ + deltaBC C₁ C₂ C₃ := by rfl

/-- When `C₃` is a linear combination of `C₁` and `C₂` in `(a, b, c, d)`-space (e.g. belongs to
the coaxal pencil spanned by `C₁, C₂`), all four `3×3` minors of `ℳ` and `U, V, V_b, V_c, V_d, W`
vanish. -/
theorem deltas_zero_of_linear_comb {C₁ C₂ C₃ : OrientedCircle} {w₁ w₂ : ℝ}
    (ha : C₃.a = w₁ * C₁.a + w₂ * C₂.a) (hb : C₃.b = w₁ * C₁.b + w₂ * C₂.b)
    (hc : C₃.c = w₁ * C₁.c + w₂ * C₂.c) (hd : C₃.d = w₁ * C₁.d + w₂ * C₂.d) :
    delta1 C₁ C₂ C₃ = 0 ∧ delta2 C₁ C₂ C₃ = 0 ∧ delta3 C₁ C₂ C₃ = 0 ∧ delta4 C₁ C₂ C₃ = 0 ∧
      tripleU C₁ C₂ C₃ = 0 := by
  have hd1 : delta1 C₁ C₂ C₃ = 0 := by rw [delta1_eq, hb, hc, hd]; ring
  have hd2 : delta2 C₁ C₂ C₃ = 0 := by rw [delta2_eq, ha, hc, hd]; ring
  have hd3 : delta3 C₁ C₂ C₃ = 0 := by rw [delta3_eq, ha, hb, hd]; ring
  have hd4 : delta4 C₁ C₂ C₃ = 0 := by rw [delta4_eq, ha, hb, hc]; ring
  have hU : tripleU C₁ C₂ C₃ = 0 := by
    have h4 := four_mul_tripleU_eq_deltas C₁ C₂ C₃
    rw [hd1, hd2, hd3, hd4] at h4
    linarith
  exact ⟨hd1, hd2, hd3, hd4, hU⟩

theorem deltas_zero_of_linComb (C₁ C₂ : OrientedCircle) (w₁ w₂ : ℝ)
    (hw : w₁ ^ 2 + w₂ ^ 2 + 2 * w₁ * w₂ * (1 - 2 * inversiveInvariant C₁ C₂) = 1) :
    let C₃ := linComb C₁ C₂ w₁ w₂ hw
    delta1 C₁ C₂ C₃ = 0 ∧ delta2 C₁ C₂ C₃ = 0 ∧ delta3 C₁ C₂ C₃ = 0 ∧ delta4 C₁ C₂ C₃ = 0 ∧
      tripleU C₁ C₂ C₃ = 0 :=
  deltas_zero_of_linear_comb (linComb_a ..) (linComb_b ..) (linComb_c ..) (linComb_d ..)

end TripleInvariants

end Papers.arxiv_2601_05795
