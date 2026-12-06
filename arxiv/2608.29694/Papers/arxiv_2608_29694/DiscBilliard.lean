module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, "First integrals of dense
   hard-ball gases", arXiv:2608.29694v1, https://arxiv.org/abs/2608.29694v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Formal Disc Billiard Dynamics Coupled with Free Flight

Formalizes the auxiliary disc billiard on $\{x \in \mathbb{R}^d : \|x\| \le a\}$ ($d \ge 2$,
$a > 0$) coupled with free linear motion $(y, w) \mapsto (y + t w, w)$ in a real vector space
`Y`, as used in the pair-exchange symmetry step of Gleb Smirnov's *First integrals of dense
hard-ball gases* (`arXiv:2608.29694`). All results are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2608.29694».sphereReflect`: elastic reflection across the sphere of radius
  `‖x‖`, matching $r_x v = v - 2 (\langle v, x \rangle / a^2) x$ when `‖x‖ = a`.
- `Papers.«arxiv-2608.29694».IsDiscBilliardInvariant`: invariance of a phase-space observable
  under coupled free flight `(x + t • v, y + t • w, v, w)` and spherical reflection at `‖x‖ = a`.
- `Papers.«arxiv-2608.29694».discBdryPt`, `Papers.«arxiv-2608.29694».discBdryVel`,
  `Papers.«arxiv-2608.29694».discChordTime`,
  `Papers.«arxiv-2608.29694».discBilliard_iterate`: closed-form planar chord parametrization and
  $k$-bounce invariance recurrence.
- `Papers.«arxiv-2608.29694».dense_periodic_discBilliard`,
  `Papers.«arxiv-2608.29694».dense_antipodal_discBilliard`: density of periodic and
  antipodal-return states in the interior phase space `{(x, v) | ‖x‖ < a}`.
- `Papers.«arxiv-2608.29694».eval_add_smul_eq_of_norm_le_of_discBilliardInvariant`,
  `Papers.«arxiv-2608.29694».eval_neg_of_norm_le_of_discBilliardInvariant`,
  `Papers.«arxiv-2608.29694».eval_add_smul_eq_of_discBilliardInvariant`,
  `Papers.«arxiv-2608.29694».eval_neg_of_discBilliardInvariant`: translation invariance in `y`
  along `w` and antipodal symmetry `F (-x) y (-v) w = F x y v w`, both on `‖x‖ ≤ a` for
  continuous invariants and globally when `(x, v) ↦ F x y v w` is multivariate polynomial.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.29694`), Section 4,
Eq. (4.1) and Eq. (4.2) inside Lemma 4:
- `sphereReflect`, `IsDiscBilliardInvariant`: formal disc-billiard dynamics in `‖x‖ ≤ a`
  coupled with free `(y, w)` motion.
- `discBilliard_iterate`, `dense_periodic_discBilliard`, `dense_antipodal_discBilliard`: planar
  disc-billiard reduction and density of periodic and antipodal-return trajectories.
- `eval_add_smul_eq_of_norm_le_of_discBilliardInvariant`,
  `eval_neg_of_norm_le_of_discBilliardInvariant`,
  `eval_add_smul_eq_of_discBilliardInvariant`, `eval_neg_of_discBilliardInvariant`: derivation
  of Eq. (4.2) and $F(-x, y, -v, w) = F(x, y, v, w)$.
-/

public section

namespace Papers.arxiv_2608_29694

open scoped InnerProductSpace

/-! ### Sphere reflection and formal disc-billiard invariance -/

section Reflection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Elastic reflection of a velocity vector `v` across the tangent hyperplane to the origin-centered
sphere through `x`, given by `v - (2 * ⟪v, x⟫_ℝ / ‖x‖ ^ 2) • x`. -/
@[expose]
noncomputable def sphereReflect (x v : E) : E :=
  v - (2 * ⟪v, x⟫_ℝ / ‖x‖ ^ 2) • x

/-- Definitional formula for `sphereReflect`. -/
lemma sphereReflect_def (x v : E) :
    sphereReflect x v = v - (2 * ⟪v, x⟫_ℝ / ‖x‖ ^ 2) • x := rfl

/-- When `‖x‖ = a`, `sphereReflect x v` agrees with `v - (2 * ⟪v, x⟫_ℝ / a ^ 2) • x`. -/
lemma sphereReflect_eq_of_norm_eq {a : ℝ} (x v : E) (hx : ‖x‖ = a) :
    sphereReflect x v = v - (2 * ⟪v, x⟫_ℝ / a ^ 2) • x := by
  rw [sphereReflect_def, hx]

/-- `sphereReflect` is odd in the reflected velocity vector. -/
@[simp]
lemma sphereReflect_neg_right (x v : E) :
    sphereReflect x (-v) = -sphereReflect x v := by
  simp only [sphereReflect_def, inner_neg_left, mul_neg, neg_div, neg_smul]
  abel

/-- `sphereReflect` is invariant under negating the normal vector `x`. -/
@[simp]
lemma sphereReflect_neg_left (x v : E) :
    sphereReflect (-x) v = sphereReflect x v := by
  simp only [sphereReflect_def, inner_neg_right, norm_neg, mul_neg, neg_div, neg_smul, smul_neg,
    neg_neg]

/-- `sphereReflect x` is an involution on `E`. -/
@[simp]
theorem sphereReflect_sphereReflect (x v : E) :
    sphereReflect x (sphereReflect x v) = v := by
  by_cases hx : x = 0
  · subst hx
    simp [sphereReflect_def]
  have hnx : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hinner : ⟪sphereReflect x v, x⟫_ℝ = -⟪v, x⟫_ℝ := by
    rw [sphereReflect_def, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq,
      conj_trivial, div_mul_cancel₀ _ hnx]
    ring
  rw [sphereReflect_def, hinner, sphereReflect_def]
  simp only [mul_neg, neg_div, neg_smul]
  abel

/-- `sphereReflect x` preserves Euclidean norm. -/
@[simp]
theorem norm_sphereReflect (x v : E) : ‖sphereReflect x v‖ = ‖v‖ := by
  by_cases hx : x = 0
  · subst hx
    simp [sphereReflect_def]
  have hnx : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sphereReflect_def, norm_sub_sq_real,
    norm_smul, Real.norm_eq_abs, inner_smul_right, real_inner_comm x v, mul_pow, sq_abs]
  field_simp [hnx]
  ring

end Reflection

section Invariance

/-- A real-valued function `F x y v w` is invariant under the formal disc billiard of radius `a`
coupled with free motion `(y, w) ↦ (y + t • w, w)` if it is constant along coupled free flights
and invariant under spherical velocity reflection `sphereReflect x v` whenever `‖x‖ = a`. -/
@[expose]
def IsDiscBilliardInvariant {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup Y] [Module ℝ Y] (a : ℝ) (F : E → Y → E → Y → ℝ) : Prop :=
  (∀ x v : E, ∀ y w : Y, ∀ t : ℝ, F (x + t • v) (y + t • w) v w = F x y v w) ∧
    (∀ x v : E, ∀ y w : Y, ‖x‖ = a → F x y (sphereReflect x v) w = F x y v w)

/-- Definitional characterization of `IsDiscBilliardInvariant`. -/
lemma isDiscBilliardInvariant_iff {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup Y] [Module ℝ Y] (a : ℝ) (F : E → Y → E → Y → ℝ) :
    IsDiscBilliardInvariant a F ↔
      (∀ x v : E, ∀ y w : Y, ∀ t : ℝ, F (x + t • v) (y + t • w) v w = F x y v w) ∧
        (∀ x v : E, ∀ y w : Y, ‖x‖ = a → F x y (sphereReflect x v) w = F x y v w) :=
  Iff.rfl

/-- Free-flight invariance extracted from `IsDiscBilliardInvariant`. -/
lemma IsDiscBilliardInvariant.free_flight {E Y : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [AddCommGroup Y] [Module ℝ Y] {a : ℝ} {F : E → Y → E → Y → ℝ}
    (hF : IsDiscBilliardInvariant a F) (x v : E) (y w : Y) (t : ℝ) :
    F (x + t • v) (y + t • w) v w = F x y v w :=
  hF.1 x v y w t

/-- Boundary reflection invariance extracted from `IsDiscBilliardInvariant`. -/
lemma IsDiscBilliardInvariant.reflect {E Y : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [AddCommGroup Y] [Module ℝ Y] {a : ℝ} {F : E → Y → E → Y → ℝ}
    (hF : IsDiscBilliardInvariant a F) {x : E} (hx : ‖x‖ = a) (v : E) (y w : Y) :
    F x y (sphereReflect x v) w = F x y v w :=
  hF.2 x v y w hx

end Invariance

/-! ### Closed-form planar chord recurrence -/

section PlanarChord

/-- Point on the circle of radius `a` in the orthonormal plane spanned by `e₁` and `e₂` at
polar angle `φ`. -/
@[expose]
noncomputable def discBdryPt {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : ℝ) (e₁ e₂ : E) (φ : ℝ) : E :=
  a • (Real.cos φ • e₁ + Real.sin φ • e₂)

/-- Definitional unfolding of `discBdryPt`. -/
theorem discBdryPt_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : ℝ) (e₁ e₂ : E) (φ : ℝ) :
    discBdryPt a e₁ e₂ φ = a • (Real.cos φ • e₁ + Real.sin φ • e₂) :=
  rfl

/-- Incoming/outgoing billiard velocity of speed `s` at boundary angle `φ` and incidence angle `θ`
measured from the inward normal in the orthonormal plane `(e₁, e₂)`. -/
@[expose]
noncomputable def discBdryVel {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℝ) (e₁ e₂ : E) (φ θ : ℝ) : E :=
  s • (Real.cos (φ + Real.pi - θ) • e₁ + Real.sin (φ + Real.pi - θ) • e₂)

/-- Definitional unfolding of `discBdryVel`. -/
theorem discBdryVel_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℝ) (e₁ e₂ : E) (φ θ : ℝ) :
    discBdryVel s e₁ e₂ φ θ =
      s • (Real.cos (φ + Real.pi - θ) • e₁ + Real.sin (φ + Real.pi - θ) • e₂) :=
  rfl

/-- Chord flight time `2 * a * cos θ / s` between consecutive reflections in a disc of radius `a`
at speed `s` and incidence angle `θ`. -/
@[expose]
noncomputable def discChordTime (a s θ : ℝ) : ℝ :=
  2 * a * Real.cos θ / s

/-- Definitional unfolding of `discChordTime`. -/
theorem discChordTime_def (a s θ : ℝ) :
    discChordTime a s θ = 2 * a * Real.cos θ / s :=
  rfl

/-- Adding an integer multiple of `2 * π` to `φ` preserves `discBdryPt`. -/
lemma discBdryPt_add_int_mul_two_pi {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : ℝ) (e₁ e₂ : E) (φ : ℝ) (n : ℤ) :
    discBdryPt a e₁ e₂ (φ + n * (2 * Real.pi)) = discBdryPt a e₁ e₂ φ := by
  simp [discBdryPt, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- Adding an integer multiple of `2 * π` to `φ` preserves `discBdryVel`. -/
lemma discBdryVel_add_int_mul_two_pi {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℝ) (e₁ e₂ : E) (φ θ : ℝ) (n : ℤ) :
    discBdryVel s e₁ e₂ (φ + n * (2 * Real.pi)) θ = discBdryVel s e₁ e₂ φ θ := by
  have harg : φ + n * (2 * Real.pi) + Real.pi - θ =
      (φ + Real.pi - θ) + n * (2 * Real.pi) := by ring
  simp [discBdryVel, harg, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- Shifting `φ` by `π + 2 * n * π` negates `discBdryPt`. -/
lemma discBdryPt_add_pi_add_int_mul_two_pi {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : ℝ) (e₁ e₂ : E) (φ : ℝ) (n : ℤ) :
    discBdryPt a e₁ e₂ (φ + Real.pi + n * (2 * Real.pi)) = -discBdryPt a e₁ e₂ φ := by
  simp only [discBdryPt, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
    Real.cos_add_pi, Real.sin_add_pi, neg_smul]
  module

/-- Shifting `φ` by `π + 2 * n * π` negates `discBdryVel`. -/
lemma discBdryVel_add_pi_add_int_mul_two_pi {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℝ) (e₁ e₂ : E) (φ θ : ℝ) (n : ℤ) :
    discBdryVel s e₁ e₂ (φ + Real.pi + n * (2 * Real.pi)) θ = -discBdryVel s e₁ e₂ φ θ := by
  have harg : φ + Real.pi + n * (2 * Real.pi) + Real.pi - θ =
      (φ + Real.pi - θ) + Real.pi + n * (2 * Real.pi) := by ring
  simp only [discBdryVel, harg, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
    Real.cos_add_pi, Real.sin_add_pi, neg_smul]
  module

/-- Positivity of the chord flight time `discChordTime a s θ` for `a > 0`, `s > 0`, and
`0 < θ < π / 2`. -/
lemma discChordTime_pos {a s θ : ℝ} (ha : 0 < a) (hs : 0 < s) (hθ₀ : 0 < θ)
    (hθ₁ : θ < Real.pi / 2) : 0 < discChordTime a s θ := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₁⟩
  unfold discChordTime
  positivity

/-- For orthonormal `e₁, e₂` and `0 ≤ a`, `discBdryPt a e₁ e₂ φ` lies on the sphere
of radius `a`. -/
theorem norm_discBdryPt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : ℝ} (ha : 0 ≤ a) {e₁ e₂ : E} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (h12 : ⟪e₁, e₂⟫_ℝ = 0) (φ : ℝ) :
    ‖discBdryPt a e₁ e₂ φ‖ = a := by
  rw [discBdryPt, norm_smul, Real.norm_of_nonneg ha]
  have hunit : ‖Real.cos φ • e₁ + Real.sin φ • e₂‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_add_sq_real, norm_smul,
      norm_smul, he₁, he₂, mul_one, mul_one, inner_smul_left, inner_smul_right, h12]
    simp only [Real.norm_eq_abs, sq_abs, mul_zero, add_zero]
    exact Real.cos_sq_add_sin_sq φ
  rw [hunit, mul_one]

/-- Exact one-step chord flight identity: advancing `discBdryPt a e₁ e₂ φ` along
`discBdryVel s e₁ e₂ φ θ` for time `discChordTime a s θ` lands at
`discBdryPt a e₁ e₂ (φ + (Real.pi - 2 * θ))`. -/
theorem discBdryPt_add_discChordTime_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : ℝ) {s : ℝ} (hs : s ≠ 0) (e₁ e₂ : E) (φ θ : ℝ) :
    discBdryPt a e₁ e₂ φ + discChordTime a s θ • discBdryVel s e₁ e₂ φ θ =
      discBdryPt a e₁ e₂ (φ + (Real.pi - 2 * θ)) := by
  have htime : discChordTime a s θ * s = 2 * a * Real.cos θ := by
    unfold discChordTime
    field_simp [hs]
  have hcos : a * Real.cos φ + 2 * a * Real.cos θ * Real.cos (φ + Real.pi - θ) =
      a * Real.cos (φ + (Real.pi - 2 * θ)) := by
    have h1 : Real.cos φ = Real.cos (φ - θ) * Real.cos θ - Real.sin (φ - θ) * Real.sin θ := by
      rw [← Real.cos_add]; ring_nf
    have h2 : Real.cos (φ + Real.pi - θ) = -Real.cos (φ - θ) := by
      rw [show φ + Real.pi - θ = (φ - θ) + Real.pi by ring, Real.cos_add_pi]
    have h3 : Real.cos (φ + (Real.pi - 2 * θ)) =
        -(Real.cos (φ - θ) * Real.cos θ + Real.sin (φ - θ) * Real.sin θ) := by
      rw [show φ + (Real.pi - 2 * θ) = ((φ - θ) - θ) + Real.pi by ring,
        Real.cos_add_pi, Real.cos_sub]
    rw [h1, h2, h3]; ring
  have hsin : a * Real.sin φ + 2 * a * Real.cos θ * Real.sin (φ + Real.pi - θ) =
      a * Real.sin (φ + (Real.pi - 2 * θ)) := by
    have h1 : Real.sin φ = Real.sin (φ - θ) * Real.cos θ + Real.cos (φ - θ) * Real.sin θ := by
      rw [← Real.sin_add]; ring_nf
    have h2 : Real.sin (φ + Real.pi - θ) = -Real.sin (φ - θ) := by
      rw [show φ + Real.pi - θ = (φ - θ) + Real.pi by ring, Real.sin_add_pi]
    have h3 : Real.sin (φ + (Real.pi - 2 * θ)) =
        -(Real.sin (φ - θ) * Real.cos θ - Real.cos (φ - θ) * Real.sin θ) := by
      rw [show φ + (Real.pi - 2 * θ) = ((φ - θ) - θ) + Real.pi by ring,
        Real.sin_add_pi, Real.sin_sub]
    rw [h1, h2, h3]; ring
  simp only [discBdryPt, discBdryVel, smul_smul, ← mul_assoc, htime, smul_add]
  rw [← hcos, ← hsin]
  module

/-- Exact one-step spherical reflection identity for the planar disc billiard. -/
theorem sphereReflect_discBdryPt_discBdryVel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a : ℝ} (ha : a ≠ 0) (s : ℝ) {e₁ e₂ : E}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫_ℝ = 0) (φ θ : ℝ) :
    sphereReflect (discBdryPt a e₁ e₂ (φ + (Real.pi - 2 * θ)))
        (discBdryVel s e₁ e₂ φ θ) =
      discBdryVel s e₁ e₂ (φ + (Real.pi - 2 * θ)) θ := by
  set φ' := φ + (Real.pi - 2 * θ)
  have he11 : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₁]; norm_num
  have he22 : ⟪e₂, e₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₂]; norm_num
  have h21 : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm, h12]
  have hnorm_sq : ‖discBdryPt a e₁ e₂ φ'‖ ^ 2 = a ^ 2 := by
    rw [discBdryPt, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_add_sq_real,
      norm_smul, norm_smul, he₁, he₂, mul_one, mul_one, inner_smul_left, inner_smul_right, h12]
    simp only [Real.norm_eq_abs, sq_abs, mul_zero, add_zero]
    rw [Real.cos_sq_add_sin_sq, mul_one]
  have harg : φ + Real.pi - θ = φ' + θ := by dsimp [φ']; ring
  have hdot : ⟪discBdryVel s e₁ e₂ φ θ, discBdryPt a e₁ e₂ φ'⟫_ℝ = s * a * Real.cos θ := by
    simp only [discBdryVel, discBdryPt, inner_smul_left, inner_smul_right, inner_add_left,
      inner_add_right, he11, he22, h12, h21, conj_trivial, harg, Real.cos_add, Real.sin_add]
    linear_combination (s * a * Real.cos θ) * Real.cos_sq_add_sin_sq φ'
  have hcoeff : 2 * ⟪discBdryVel s e₁ e₂ φ θ, discBdryPt a e₁ e₂ φ'⟫_ℝ /
      ‖discBdryPt a e₁ e₂ φ'‖ ^ 2 = 2 * s * Real.cos θ / a := by
    rw [hdot, hnorm_sq]; field_simp [ha]
  have hcos : s * Real.cos (φ' + θ) - 2 * s * Real.cos θ * Real.cos φ' =
      s * Real.cos (φ' + Real.pi - θ) := by
    rw [show φ' + Real.pi - θ = (φ' - θ) + Real.pi by ring,
      Real.cos_add_pi, Real.cos_add, Real.cos_sub]
    ring
  have hsin : s * Real.sin (φ' + θ) - 2 * s * Real.cos θ * Real.sin φ' =
      s * Real.sin (φ' + Real.pi - θ) := by
    rw [show φ' + Real.pi - θ = (φ' - θ) + Real.pi by ring,
      Real.sin_add_pi, Real.sin_add, Real.sin_sub]
    ring
  rw [sphereReflect_def, hcoeff, discBdryPt, smul_smul,
    show (2 * s * Real.cos θ / a) * a = 2 * s * Real.cos θ by field_simp [ha]]
  simp only [discBdryVel, harg, smul_add, smul_smul]
  rw [show s * Real.cos (φ' + Real.pi - θ) =
      s * Real.cos (φ' + θ) - 2 * s * Real.cos θ * Real.cos φ' from hcos.symm,
    show s * Real.sin (φ' + Real.pi - θ) =
      s * Real.sin (φ' + θ) - 2 * s * Real.cos θ * Real.sin φ' from hsin.symm]
  module

/-- `k`-step disc-billiard invariance along a planar chord sequence starting at `discBdryPt`. -/
theorem discBilliard_iterate {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup Y] [Module ℝ Y] {a s : ℝ} (ha : 0 < a) (hs : s ≠ 0) {e₁ e₂ : E}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫_ℝ = 0)
    {F : E → Y → E → Y → ℝ} (hF : IsDiscBilliardInvariant a F)
    (φ θ : ℝ) (y₀ w : Y) (k : ℕ) :
    F (discBdryPt a e₁ e₂ (φ + k * (Real.pi - 2 * θ)))
        (y₀ + (k * discChordTime a s θ) • w)
        (discBdryVel s e₁ e₂ (φ + k * (Real.pi - 2 * θ)) θ) w =
      F (discBdryPt a e₁ e₂ φ) y₀ (discBdryVel s e₁ e₂ φ θ) w := by
  induction k with
  | zero => simp
  | succ k ih =>
    set φ_k := φ + (k : ℝ) * (Real.pi - 2 * θ)
    set T_k := (k : ℝ) * discChordTime a s θ
    have hφ : φ + ((k + 1 : ℕ) : ℝ) * (Real.pi - 2 * θ) = φ_k + (Real.pi - 2 * θ) := by
      push_cast; ring
    have hT : ((k + 1 : ℕ) : ℝ) * discChordTime a s θ = T_k + discChordTime a s θ := by
      push_cast; ring
    rw [hφ, hT, ← sphereReflect_discBdryPt_discBdryVel ha.ne' s he₁ he₂ h12 φ_k θ,
      hF.reflect (norm_discBdryPt ha.le he₁ he₂ h12 _),
      ← discBdryPt_add_discChordTime_smul a hs e₁ e₂ φ_k θ, add_smul, ← add_assoc,
      hF.free_flight, ih]

private lemma discBilliard_interior_iterate {E Y : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [AddCommGroup Y] [Module ℝ Y] {a s : ℝ} (ha : 0 < a) (hs : s ≠ 0)
    {e₁ e₂ : E} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫_ℝ = 0)
    {F : E → Y → E → Y → ℝ} (hF : IsDiscBilliardInvariant a F)
    (φ θ t₀ : ℝ) (y w : Y) (k : ℕ) :
    F (discBdryPt a e₁ e₂ (φ + k * (Real.pi - 2 * θ)) +
          t₀ • discBdryVel s e₁ e₂ (φ + k * (Real.pi - 2 * θ)) θ)
        (y + (k * discChordTime a s θ) • w)
        (discBdryVel s e₁ e₂ (φ + k * (Real.pi - 2 * θ)) θ) w =
      F (discBdryPt a e₁ e₂ φ + t₀ • discBdryVel s e₁ e₂ φ θ)
        y (discBdryVel s e₁ e₂ φ θ) w := by
  have hy : y + (k * discChordTime a s θ) • w =
      (y - t₀ • w) + (k * discChordTime a s θ) • w + t₀ • w := by module
  rw [hy, hF.free_flight, discBilliard_iterate ha hs he₁ he₂ h12 hF φ θ (y - t₀ • w) w k,
    ← hF.free_flight (discBdryPt a e₁ e₂ φ) (discBdryVel s e₁ e₂ φ θ) (y - t₀ • w) w t₀,
    sub_add_cancel]

end PlanarChord

/-! ### Density of periodic and antipodal-return interior states -/

section Density

private lemma exists_unit_orth {d : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d))
    (hx : x ≠ 0) : ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 ∧ ⟪u, x⟫_ℝ = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨1, by omega⟩ 1
  have hnot : ∃ w : EuclideanSpace ℝ (Fin d), ∀ c : ℝ, w ≠ c • x := by
    by_cases h0 : ∃ c₀ : ℝ, e₀ = c₀ • x
    · rcases h0 with ⟨c₀, hc₀⟩
      refine ⟨e₁, fun c₁ hc₁ ↦ ?_⟩
      have horth : Orthonormal ℝ (fun i : Fin d ↦ EuclideanSpace.single i (1 : ℝ)) :=
        EuclideanSpace.orthonormal_single
      have he₀_norm : ‖e₀‖ = 1 := horth.1 ⟨0, by omega⟩
      have he₁_norm : ‖e₁‖ = 1 := horth.1 ⟨1, by omega⟩
      have h10 : ⟪e₁, e₀⟫_ℝ = 0 := horth.2 (by simp : (⟨1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩)
      have hcomb : c₁ • e₀ = c₀ • e₁ := by rw [hc₀, hc₁]; module
      have hdot := congrArg (fun z ↦ ⟪z, e₀⟫_ℝ) hcomb
      simp only [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, he₀_norm, one_pow,
        mul_one, h10, mul_zero] at hdot
      rw [hdot, zero_smul] at hc₁
      rw [hc₁, norm_zero] at he₁_norm
      norm_num at he₁_norm
    · exact ⟨e₀, fun c h ↦ h0 ⟨c, h⟩⟩
  rcases hnot with ⟨w, hw⟩
  let u₀ : EuclideanSpace ℝ (Fin d) := w - (⟪w, x⟫_ℝ / ‖x‖ ^ 2) • x
  have hu₀_ne : u₀ ≠ 0 := fun hz ↦ hw (⟪w, x⟫_ℝ / ‖x‖ ^ 2) (sub_eq_zero.mp hz)
  have hnx : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hu₀_orth : ⟪u₀, x⟫_ℝ = 0 := by
    simp only [u₀, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial]
    rw [div_mul_cancel₀ _ hnx, sub_self]
  have hnu₀ : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀_ne
  refine ⟨‖u₀‖⁻¹ • u₀, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnu₀.le), inv_mul_cancel₀ hnu₀.ne']
  · rw [inner_smul_left, conj_trivial, hu₀_orth, mul_zero]

private lemma exists_indep_near {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a)
    (x v : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ < a) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x₁ v₁ : EuclideanSpace ℝ (Fin d),
      dist (x₁, v₁) (x, v) < δ ∧ ‖x₁‖ < a ∧ x₁ ≠ 0 ∧ ∀ c : ℝ, v₁ ≠ c • x₁ := by
  have hx₁ : ∃ x₁ : EuclideanSpace ℝ (Fin d), dist x₁ x < δ ∧ ‖x₁‖ < a ∧ x₁ ≠ 0 := by
    by_cases hx0 : x = 0
    · subst hx0
      let r : ℝ := min (a / 2) (δ / 2)
      have hr : 0 < r := lt_min (half_pos ha) (half_pos hδ)
      let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
      have he₀ : ‖e₀‖ = 1 := by simp [e₀]
      refine ⟨r • e₀, ?_, ?_, ?_⟩
      · rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le, he₀, mul_one]
        exact (min_le_right _ _).trans_lt (half_lt_self hδ)
      · rw [norm_smul, Real.norm_of_nonneg hr.le, he₀, mul_one]
        exact (min_le_left _ _).trans_lt (half_lt_self ha)
      · rw [← norm_pos_iff, norm_smul, Real.norm_of_nonneg hr.le, he₀, mul_one]
        exact hr
    · exact ⟨x, by simpa using hδ, hx, hx0⟩
  rcases hx₁ with ⟨x₁, hdx₁, hnx₁, hx₁_ne⟩
  rcases exists_unit_orth hd x₁ hx₁_ne with ⟨u, hu_norm, hu_orth⟩
  have hv₁ : ∃ v₁ : EuclideanSpace ℝ (Fin d), dist v₁ v < δ ∧ ∀ c : ℝ, v₁ ≠ c • x₁ := by
    by_cases hdep : ∃ c : ℝ, v = c • x₁
    · rcases hdep with ⟨c₀, hc₀⟩
      refine ⟨v + (δ / 2) • u, ?_, fun c h ↦ ?_⟩
      · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (half_pos hδ).le,
          hu_norm, mul_one]
        exact half_lt_self hδ
      · have hdiff : (δ / 2) • u = (c - c₀) • x₁ := by
          rw [sub_smul, ← h, hc₀]
          abel
        have hdot := congrArg (fun z ↦ ⟪z, u⟫_ℝ) hdiff
        simp only [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, hu_norm,
          one_pow, mul_one] at hdot
        have hx₁u : ⟪x₁, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact hu_orth
        rw [hx₁u, mul_zero] at hdot
        linarith
    · exact ⟨v, by simpa using hδ, fun c h ↦ hdep ⟨c, h⟩⟩
  rcases hv₁ with ⟨v₁, hdv₁, hindep⟩
  refine ⟨x₁, v₁, ?_, hnx₁, hx₁_ne, hindep⟩
  rw [Prod.dist_eq]
  exact max_lt hdx₁ hdv₁

private lemma disc_chord_param_of_indep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : ℝ} (ha : 0 < a) (x₁ v₁ : E) (hx₁_norm : ‖x₁‖ < a) (hx₁_ne : x₁ ≠ 0)
    (hindep : ∀ c : ℝ, v₁ ≠ c • x₁) :
    ∃ e₁ e₂ : E, ∃ s t₀ θ₀ : ℝ,
      ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫_ℝ = 0 ∧
      0 < s ∧ 0 < θ₀ ∧ θ₀ < Real.pi / 2 ∧ 0 < t₀ ∧ t₀ < discChordTime a s θ₀ ∧
      v₁ = discBdryVel s e₁ e₂ 0 θ₀ ∧
      x₁ = discBdryPt a e₁ e₂ 0 + t₀ • discBdryVel s e₁ e₂ 0 θ₀ := by
  have hv₁_ne : v₁ ≠ 0 := by simpa using hindep 0
  set s : ℝ := ‖v₁‖
  have hs : 0 < s := norm_pos_iff.mpr hv₁_ne
  set b : ℝ := ⟪x₁, v₁⟫_ℝ
  set D : ℝ := b ^ 2 + s ^ 2 * (a ^ 2 - ‖x₁‖ ^ 2)
  have hnorm_sq_lt : ‖x₁‖ ^ 2 < a ^ 2 := by nlinarith [norm_nonneg x₁]
  have hD_gt : b ^ 2 < D := by
    have hpos : 0 < s ^ 2 * (a ^ 2 - ‖x₁‖ ^ 2) :=
      mul_pos (sq_pos_of_pos hs) (sub_pos.mpr hnorm_sq_lt)
    dsimp [D]; linarith
  have hD_pos : 0 < D := lt_of_le_of_lt (sq_nonneg b) hD_gt
  have hr_gt_abs : |b| < Real.sqrt D := by
    rw [← Real.sqrt_sq_eq_abs b]
    exact Real.sqrt_lt_sqrt (sq_nonneg b) hD_gt
  have hbr_pos : 0 < b + Real.sqrt D := by linarith [abs_lt.mp hr_gt_abs]
  set t₀ : ℝ := (b + Real.sqrt D) / s ^ 2
  have ht₀_pos : 0 < t₀ := div_pos hbr_pos (sq_pos_of_pos hs)
  set x₀ : E := x₁ - t₀ • v₁
  have hx₀_sq : ‖x₀‖ ^ 2 = a ^ 2 := by
    have hsqD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht₀_pos.le, inner_smul_right]
    change ‖x₁‖ ^ 2 - 2 * (t₀ * b) + (t₀ * s) ^ 2 = a ^ 2
    have hs2 : s ^ 2 ≠ 0 := (sq_pos_of_pos hs).ne'
    dsimp [t₀]
    field_simp [hs2]
    nlinarith [hsqD]
  have hx₀_norm : ‖x₀‖ = a := by rw [← sq_eq_sq₀ (norm_nonneg _) ha.le, hx₀_sq]
  set e₁ : E := a⁻¹ • x₀
  have he₁ : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), hx₀_norm, inv_mul_cancel₀ ha.ne']
  have hv₁e₁ : ⟪v₁, e₁⟫_ℝ = -Real.sqrt D / a := by
    have hvx₀ : ⟪v₁, x₀⟫_ℝ = -Real.sqrt D := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm]
      change b - t₀ * s ^ 2 = -Real.sqrt D
      dsimp [t₀]; rw [div_mul_cancel₀ _ (sq_pos_of_pos hs).ne']; ring
    rw [inner_smul_right, hvx₀]; ring
  have hcs_strict : b ^ 2 < s ^ 2 * ‖x₁‖ ^ 2 := by
    set z : E := x₁ - (b / s ^ 2) • v₁
    have hz_ne : z ≠ 0 := fun hz ↦ by
      have h1 : x₁ = (b / s ^ 2) • v₁ := sub_eq_zero.mp hz
      have hcoef : b / s ^ 2 ≠ 0 := fun hc ↦ by rw [hc, zero_smul] at h1; exact hx₁_ne h1
      exact hindep (b / s ^ 2)⁻¹ (by rw [h1, smul_smul, inv_mul_cancel₀ hcoef, one_smul])
    have hz_sq : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz_ne)
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right,
      show ⟪x₁, v₁⟫_ℝ = b from rfl] at hz_sq
    have hz_eval : ‖x₁‖ ^ 2 - 2 * (b / s ^ 2 * b) + (|b / s ^ 2| * s) ^ 2 =
        (s ^ 2 * ‖x₁‖ ^ 2 - b ^ 2) / s ^ 2 := by
      rw [mul_pow, sq_abs]; field_simp [(sq_pos_of_pos hs).ne']; ring
    rw [hz_eval] at hz_sq
    have hnum : 0 < s ^ 2 * ‖x₁‖ ^ 2 - b ^ 2 :=
      (div_pos_iff_of_pos_right (sq_pos_of_pos hs)).mp hz_sq
    linarith
  have hD_lt : D < (a * s) ^ 2 := by dsimp [D]; linarith
  have hr_lt : Real.sqrt D < a * s := by
    rw [← Real.sqrt_sq (mul_nonneg ha.le hs.le)]
    exact Real.sqrt_lt_sqrt hD_pos.le hD_lt
  set c := -⟪v₁, e₁⟫_ℝ / s
  have hc_eq : c = Real.sqrt D / (a * s) := by
    dsimp [c]; rw [hv₁e₁]; field_simp [ha.ne', hs.ne']
  have hc_pos : 0 < c := by rw [hc_eq]; exact div_pos (Real.sqrt_pos.mpr hD_pos) (mul_pos ha hs)
  have hc_lt : c < 1 := by rw [hc_eq]; exact (div_lt_one (mul_pos ha hs)).mpr hr_lt
  set u : E := v₁ - ⟪v₁, e₁⟫_ℝ • e₁
  have hu_orth : ⟪e₁, u⟫_ℝ = 0 := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he₁, one_pow, mul_one,
      real_inner_comm, sub_self]
  have hu_sq : ‖u‖ ^ 2 = s ^ 2 - ⟪v₁, e₁⟫_ℝ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, he₁, mul_one, sq_abs, inner_smul_right]
    ring
  have hu_pos : 0 < ‖u‖ := by
    have hc_sq : ⟪v₁, e₁⟫_ℝ ^ 2 = c ^ 2 * s ^ 2 := by dsimp [c]; field_simp [hs.ne']
    have h2 : c ^ 2 < 1 := by nlinarith
    have hu_sq_pos : 0 < ‖u‖ ^ 2 := by rw [hu_sq, hc_sq]; nlinarith [sq_pos_of_pos hs]
    exact lt_of_not_ge fun hle ↦ by nlinarith [norm_nonneg u]
  set e₂ : E := ‖u‖⁻¹ • u
  have he₂ : ‖e₂‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
  have h12 : ⟪e₁, e₂⟫_ℝ = 0 := by rw [inner_smul_right, hu_orth, mul_zero]
  set θ₀ : ℝ := Real.arccos c
  have hθ₀_pos : 0 < θ₀ := Real.arccos_pos.mpr hc_lt
  have hθ₀_lt : θ₀ < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hc_pos
  have hcosθ₀ : Real.cos θ₀ = c := Real.cos_arccos (by linarith) hc_lt.le
  have hsinθ₀ : Real.sin θ₀ = ‖u‖ / s := by
    rw [Real.sin_arccos, Real.sqrt_eq_iff_eq_sq _ (div_nonneg hu_pos.le hs.le)]
    · rw [div_pow, div_pow, hu_sq]; field_simp [hs.ne']
    · have hc2 : c ^ 2 ≤ 1 := by nlinarith
      linarith
  have hv₁_eq : v₁ = discBdryVel s e₁ e₂ 0 θ₀ := by
    simp only [discBdryVel, zero_add, Real.cos_pi_sub, Real.sin_pi_sub, hcosθ₀, hsinθ₀]
    have h1 : s • ((-c) • e₁) = ⟪v₁, e₁⟫_ℝ • e₁ := by
      rw [smul_smul]; congr 1; dsimp [c]; field_simp [hs.ne']
    have h2 : s • ((‖u‖ / s) • e₂) = u := by
      rw [smul_smul, mul_div_cancel₀ _ hs.ne']
      dsimp [e₂]
      rw [smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
    rw [smul_add, h1, h2]
    dsimp [u]
    abel
  have hx₁_eq : x₁ = discBdryPt a e₁ e₂ 0 + t₀ • discBdryVel s e₁ e₂ 0 θ₀ := by
    rw [← hv₁_eq, discBdryPt, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero,
      show a • e₁ = x₀ by dsimp [e₁]; rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]]
    dsimp [x₀]; abel
  have ht₀_lt : t₀ < discChordTime a s θ₀ := by
    rw [discChordTime, hcosθ₀, hc_eq]
    have hrhs : 2 * a * (Real.sqrt D / (a * s)) / s = (2 * Real.sqrt D) / s ^ 2 := by
      field_simp [ha.ne', hs.ne']
    rw [hrhs]
    refine div_lt_div_of_pos_right ?_ (sq_pos_of_pos hs)
    linarith [le_abs_self b, hr_gt_abs]
  exact ⟨e₁, e₂, s, t₀, θ₀, he₁, he₂, h12, hs, hθ₀_pos, hθ₀_lt, ht₀_pos, ht₀_lt, hv₁_eq, hx₁_eq⟩

private lemma exists_odd_nat_ratio_pi_near {θ₀ η : ℝ} (hθ₀_pos : 0 < θ₀)
    (hθ₀_lt : θ₀ < Real.pi / 2) (hη : 0 < η) :
    ∃ p m : ℕ, 1 ≤ p ∧ p ≤ m ∧
      |(p : ℝ) / (2 * (m : ℝ) + 1) * Real.pi - θ₀| < η := by
  let δ : ℝ := min η (min θ₀ (Real.pi / 2 - θ₀))
  have hδ_pos : 0 < δ := lt_min hη (lt_min hθ₀_pos (sub_pos.mpr hθ₀_lt))
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.pi / δ)
  have hm_pos : 0 < 2 * (m : ℝ) + 1 := by positivity
  have hstep_lt : Real.pi / (2 * (m : ℝ) + 1) < δ := by
    rw [div_lt_iff₀ hm_pos]
    have h1 : Real.pi / δ < 2 * (m : ℝ) + 1 := lt_of_lt_of_le hm (by linarith)
    have := (div_lt_iff₀ hδ_pos).mp h1
    linarith
  let k_real : ℝ := (2 * (m : ℝ) + 1) * (θ₀ / Real.pi)
  have hk_gt_one : 1 < k_real := by
    have h1 : Real.pi / (2 * (m : ℝ) + 1) < θ₀ :=
      lt_of_lt_of_le hstep_lt ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : Real.pi < θ₀ * (2 * (m : ℝ) + 1) := (div_lt_iff₀ hm_pos).mp h1
    dsimp [k_real]; rw [← mul_div_assoc, lt_div_iff₀ Real.pi_pos]; linarith
  have hk_lt_m : k_real < m := by
    have h1 : Real.pi / (2 * (m : ℝ) + 1) < Real.pi / 2 - θ₀ :=
      lt_of_lt_of_le hstep_lt ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : Real.pi < (Real.pi / 2 - θ₀) * (2 * (m : ℝ) + 1) := (div_lt_iff₀ hm_pos).mp h1
    have h3 : (2 * (m : ℝ) + 1) * (Real.pi / 2 - θ₀) / Real.pi = m + 1 / 2 - k_real := by
      dsimp [k_real]; field_simp [Real.pi_ne_zero]
    have h4 : 1 < m + 1 / 2 - k_real := by rw [← h3, lt_div_iff₀ Real.pi_pos]; linarith
    linarith
  let p : ℕ := Nat.floor k_real
  have hp_ge : 1 ≤ p := (Nat.one_le_floor_iff k_real).mpr hk_gt_one.le
  have hp_le : p ≤ m := by
    have h1 : (p : ℝ) ≤ k_real := Nat.floor_le (by linarith)
    exact_mod_cast (h1.trans hk_lt_m.le)
  have hk_lt_p1 : k_real < (p : ℝ) + 1 := Nat.lt_floor_add_one k_real
  have hp_le_k : (p : ℝ) ≤ k_real := Nat.floor_le (by linarith)
  have hdiff_k : |(p : ℝ) - k_real| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  refine ⟨p, m, hp_ge, hp_le, ?_⟩
  have heq : (p : ℝ) / (2 * (m : ℝ) + 1) * Real.pi - θ₀ =
      (Real.pi / (2 * (m : ℝ) + 1)) * ((p : ℝ) - k_real) := by
    dsimp [k_real]; field_simp [hm_pos.ne', Real.pi_ne_zero]
  rw [heq, abs_mul, abs_of_pos (div_pos Real.pi_pos hm_pos)]
  calc
    (Real.pi / (2 * (m : ℝ) + 1)) * |(p : ℝ) - k_real|
      < (Real.pi / (2 * (m : ℝ) + 1)) * 1 :=
        mul_lt_mul_of_pos_left hdiff_k (div_pos Real.pi_pos hm_pos)
    _ = Real.pi / (2 * (m : ℝ) + 1) := mul_one _
    _ < δ := hstep_lt
    _ ≤ η := min_le_left _ _

private lemma norm_discBdryPt_add_smul_discBdryVel_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a s t₀ θ : ℝ} (ha : 0 < a) (hs : 0 < s)
    (ht₀ : 0 < t₀) (hchord : t₀ < discChordTime a s θ) {e₁ e₂ : E}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫_ℝ = 0) :
    ‖discBdryPt a e₁ e₂ 0 + t₀ • discBdryVel s e₁ e₂ 0 θ‖ < a := by
  have hvec : discBdryPt a e₁ e₂ 0 + t₀ • discBdryVel s e₁ e₂ 0 θ =
      (a - t₀ * s * Real.cos θ) • e₁ + (t₀ * s * Real.sin θ) • e₂ := by
    simp only [discBdryPt, discBdryVel, Real.cos_zero, Real.sin_zero, one_smul, zero_smul,
      add_zero, zero_add, Real.cos_pi_sub, Real.sin_pi_sub, smul_add, smul_smul]
    module
  have hsq : ‖discBdryPt a e₁ e₂ 0 + t₀ • discBdryVel s e₁ e₂ 0 θ‖ ^ 2 =
      a ^ 2 + t₀ * s ^ 2 * (t₀ - discChordTime a s θ) := by
    rw [hvec, norm_add_sq_real, norm_smul, norm_smul, he₁, he₂, mul_one, mul_one,
      inner_smul_left, inner_smul_right, h12]
    simp only [Real.norm_eq_abs, sq_abs, mul_zero, add_zero]
    have hid : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have htime : discChordTime a s θ * s = 2 * a * Real.cos θ := by
      unfold discChordTime; field_simp [hs.ne']
    calc
      (a - t₀ * s * Real.cos θ) ^ 2 + (t₀ * s * Real.sin θ) ^ 2
        = a ^ 2 - 2 * a * t₀ * s * Real.cos θ +
            t₀ ^ 2 * s ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = a ^ 2 + t₀ * s ^ 2 * t₀ - t₀ * s * (2 * a * Real.cos θ) := by
          rw [hid, mul_one]; ring
      _ = a ^ 2 + t₀ * s ^ 2 * (t₀ - discChordTime a s θ) := by rw [← htime]; ring
  have hlt_sq : ‖discBdryPt a e₁ e₂ 0 + t₀ • discBdryVel s e₁ e₂ 0 θ‖ ^ 2 < a ^ 2 := by
    rw [hsq]
    have hneg : t₀ * s ^ 2 * (t₀ - discChordTime a s θ) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos ht₀ (sq_pos_of_pos hs)) (sub_neg.mpr hchord)
    linarith
  nlinarith [norm_nonneg (discBdryPt a e₁ e₂ 0 + t₀ • discBdryVel s e₁ e₂ 0 θ), ha]

private lemma norm_discBdryVel_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : ℝ} (hs : 0 < s) {e₁ e₂ : E} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (θ' θ₀ : ℝ) :
    ‖discBdryVel s e₁ e₂ 0 θ' - discBdryVel s e₁ e₂ 0 θ₀‖ ≤ 2 * s * |θ' - θ₀| := by
  have hdiff : discBdryVel s e₁ e₂ 0 θ' - discBdryVel s e₁ e₂ 0 θ₀ =
      (s * (Real.cos (0 + Real.pi - θ') - Real.cos (0 + Real.pi - θ₀))) • e₁ +
        (s * (Real.sin (0 + Real.pi - θ') - Real.sin (0 + Real.pi - θ₀))) • e₂ := by
    simp only [discBdryVel, smul_add, smul_smul, zero_add]
    module
  rw [hdiff]
  have htri := norm_add_le
    ((s * (Real.cos (0 + Real.pi - θ') - Real.cos (0 + Real.pi - θ₀))) • e₁)
    ((s * (Real.sin (0 + Real.pi - θ') - Real.sin (0 + Real.pi - θ₀))) • e₂)
  rw [norm_smul, norm_smul, he₁, he₂, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul, abs_mul, abs_of_pos hs] at htri
  have hc_le : |Real.cos (0 + Real.pi - θ') - Real.cos (0 + Real.pi - θ₀)| ≤ |θ' - θ₀| := by
    simpa [sub_sub_sub_cancel_left, abs_neg, abs_sub_comm θ₀ θ'] using
      Real.abs_cos_sub_cos_le (0 + Real.pi - θ') (0 + Real.pi - θ₀)
  have hs_le : |Real.sin (0 + Real.pi - θ') - Real.sin (0 + Real.pi - θ₀)| ≤ |θ' - θ₀| := by
    simpa [sub_sub_sub_cancel_left, abs_neg, abs_sub_comm θ₀ θ'] using
      Real.abs_sin_sub_sin_le (0 + Real.pi - θ') (0 + Real.pi - θ₀)
  nlinarith

private lemma odd_ratio_pi_mem_Ioo {p m : ℕ} (hp_ge : 1 ≤ p) (hp_le : p ≤ m) :
    0 < (p : ℝ) / (2 * (m : ℝ) + 1) * Real.pi ∧
      (p : ℝ) / (2 * (m : ℝ) + 1) * Real.pi < Real.pi / 2 := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp_lt : 2 * (p : ℝ) < 2 * (m : ℝ) + 1 := by exact_mod_cast (by omega : 2 * p < 2 * m + 1)
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  refine ⟨mul_pos (div_pos hp_pos hm_pos) Real.pi_pos, ?_⟩
  rw [div_mul_eq_mul_div, div_lt_div_iff₀ hm_pos two_pos]
  nlinarith [Real.pi_pos]

private lemma disc_approx_state {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a)
    (x v : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ e₁ e₂ : EuclideanSpace ℝ (Fin d), ∃ s t₀ : ℝ, ∃ p m : ℕ,
      ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫_ℝ = 0 ∧ 0 < s ∧ 0 < t₀ ∧
      1 ≤ p ∧ p ≤ m ∧
      t₀ < discChordTime a s ((p : ℝ) / (2 * (m : ℝ) + 1) * Real.pi) ∧
      dist (discBdryPt a e₁ e₂ 0 + t₀ • discBdryVel s e₁ e₂ 0
          ((p : ℝ) / (2 * (m : ℝ) + 1) * Real.pi),
        discBdryVel s e₁ e₂ 0 ((p : ℝ) / (2 * (m : ℝ) + 1) * Real.pi)) (x, v) < ε ∧
      ‖discBdryPt a e₁ e₂ 0 + t₀ • discBdryVel s e₁ e₂ 0
        ((p : ℝ) / (2 * (m : ℝ) + 1) * Real.pi)‖ < a := by
  obtain ⟨x₁, v₁, hdist1, hnx1, hx1_ne, hindep⟩ :=
    exists_indep_near hd ha x v hx (half_pos hε)
  obtain ⟨e₁, e₂, s, t₀, θ₀, he₁, he₂, h12, hs, hθ₀_pos, hθ₀_lt, ht₀_pos, hchord₀,
      hv₁_eq, hx₁_eq⟩ := disc_chord_param_of_indep ha x₁ v₁ hnx1 hx1_ne hindep
  let denom : ℝ := 2 * s * max 1 t₀ + 1
  have hdenom : 0 < denom := by positivity
  let η₁ : ℝ := (discChordTime a s θ₀ - t₀) * s / (2 * a)
  let η₂ : ℝ := (ε / 2) / denom
  have hη : 0 < min η₁ η₂ := lt_min
    (div_pos (mul_pos (sub_pos.mpr hchord₀) hs) (mul_pos two_pos ha))
    (div_pos (half_pos hε) hdenom)
  obtain ⟨p, m, hp_ge, hp_le, hθ_near⟩ := exists_odd_nat_ratio_pi_near hθ₀_pos hθ₀_lt hη
  set θ' : ℝ := (p : ℝ) / (2 * (m : ℝ) + 1) * Real.pi
  set v' : EuclideanSpace ℝ (Fin d) := discBdryVel s e₁ e₂ 0 θ'
  set x' : EuclideanSpace ℝ (Fin d) := discBdryPt a e₁ e₂ 0 + t₀ • v'
  have hθ_η₁ : |θ' - θ₀| < η₁ := lt_of_lt_of_le hθ_near (min_le_left _ _)
  have hθ_η₂ : |θ' - θ₀| < η₂ := lt_of_lt_of_le hθ_near (min_le_right _ _)
  have htime_lt : |discChordTime a s θ' - discChordTime a s θ₀| < discChordTime a s θ₀ - t₀ := by
    have heq : discChordTime a s θ' - discChordTime a s θ₀ =
        (2 * a / s) * (Real.cos θ' - Real.cos θ₀) := by unfold discChordTime; ring
    have hdiff : |discChordTime a s θ' - discChordTime a s θ₀| ≤ (2 * a / s) * |θ' - θ₀| := by
      rw [heq, abs_mul, abs_of_pos (div_pos (mul_pos two_pos ha) hs)]
      exact mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le θ' θ₀)
        (div_nonneg (mul_nonneg two_pos.le ha.le) hs.le)
    calc
      |discChordTime a s θ' - discChordTime a s θ₀| ≤ (2 * a / s) * |θ' - θ₀| := hdiff
      _ < (2 * a / s) * η₁ := mul_lt_mul_of_pos_left hθ_η₁ (div_pos (mul_pos two_pos ha) hs)
      _ = discChordTime a s θ₀ - t₀ := by dsimp [η₁]; field_simp [ha.ne', hs.ne']
  have hchord' : t₀ < discChordTime a s θ' := by linarith [(abs_lt.mp htime_lt).1]
  have hv_bound : ‖v' - v₁‖ ≤ 2 * s * |θ' - θ₀| := by
    rw [hv₁_eq]
    exact norm_discBdryVel_sub_le hs he₁ he₂ θ' θ₀
  have hv_dist : dist v' v₁ < ε / 2 := by
    rw [dist_eq_norm]
    calc
      ‖v' - v₁‖ ≤ 2 * s * |θ' - θ₀| := hv_bound
      _ ≤ denom * |θ' - θ₀| := by
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        nlinarith [le_max_left 1 t₀]
      _ < denom * η₂ := mul_lt_mul_of_pos_left hθ_η₂ hdenom
      _ = ε / 2 := by dsimp [η₂]; field_simp [hdenom.ne']
  have hx_dist : dist x' x₁ < ε / 2 := by
    rw [dist_eq_norm, hx₁_eq, ← hv₁_eq]
    have hdiff : x' - (discBdryPt a e₁ e₂ 0 + t₀ • v₁) = t₀ • (v' - v₁) := by
      dsimp [x']; rw [smul_sub]; abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg ht₀_pos.le]
    calc
      t₀ * ‖v' - v₁‖ ≤ t₀ * (2 * s * |θ' - θ₀|) := mul_le_mul_of_nonneg_left hv_bound ht₀_pos.le
      _ ≤ (2 * s * t₀) * η₂ := by
        rw [mul_left_comm, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hθ_η₂.le (by positivity)
      _ = (2 * s * t₀ / denom) * (ε / 2) := by dsimp [η₂]; ring
      _ < 1 * (ε / 2) := by
        refine mul_lt_mul_of_pos_right ?_ (half_pos hε)
        rw [div_lt_one hdenom]
        nlinarith [le_max_right 1 t₀]
      _ = ε / 2 := one_mul _
  have hdist : dist (x', v') (x, v) < ε := by
    calc
      dist (x', v') (x, v) ≤ dist (x', v') (x₁, v₁) + dist (x₁, v₁) (x, v) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (by rw [Prod.dist_eq]; exact max_lt hx_dist hv_dist) hdist1
      _ = ε := add_halves ε
  exact ⟨e₁, e₂, s, t₀, p, m, he₁, he₂, h12, hs, ht₀_pos, hp_ge, hp_le, hchord', hdist,
    norm_discBdryPt_add_smul_discBdryVel_lt ha hs ht₀_pos hchord' he₁ he₂ h12⟩

/-- Periodic states of the formal disc billiard are dense in `{(x, v) | ‖x‖ < a}` for `d ≥ 2`
and `a > 0`: near any interior `(x, v)` there exist `(x', v')` with `‖x'‖ < a` and a period
`T > 0` such that every disc-billiard invariant satisfies
`F x' (y + T • w) v' w = F x' y v' w`. -/
theorem dense_periodic_discBilliard {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a)
    (x v : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ x' v' : EuclideanSpace ℝ (Fin d),
      dist (x', v') (x, v) < ε ∧ ‖x'‖ < a ∧
      ∃ T : ℝ, 0 < T ∧
        ∀ {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
          (F : EuclideanSpace ℝ (Fin d) → Y → EuclideanSpace ℝ (Fin d) → Y → ℝ),
          IsDiscBilliardInvariant a F →
          ∀ y w : Y, F x' (y + T • w) v' w = F x' y v' w := by
  obtain ⟨e₁, e₂, s, t₀, p, m, he₁, he₂, h12, hs, ht₀_pos, hp_ge, hp_le, hchord',
      hdist, hnorm⟩ := disc_approx_state hd ha x v hx hε
  set θ' : ℝ := (p : ℝ) / (2 * (m : ℝ) + 1) * Real.pi
  set v' : EuclideanSpace ℝ (Fin d) := discBdryVel s e₁ e₂ 0 θ'
  set x' : EuclideanSpace ℝ (Fin d) := discBdryPt a e₁ e₂ 0 + t₀ • v'
  let k : ℕ := 2 * (2 * m + 1)
  obtain ⟨hθ'_pos, hθ'_lt⟩ := odd_ratio_pi_mem_Ioo hp_ge hp_le
  have hT_pos : 0 < (k : ℝ) * discChordTime a s θ' :=
    mul_pos (by positivity) (discChordTime_pos ha hs hθ'_pos hθ'_lt)
  refine ⟨x', v', hdist, hnorm, (k : ℝ) * discChordTime a s θ', hT_pos, ?_⟩
  intro Y _ _ F hF y w
  have hang : (0 : ℝ) + (k : ℝ) * (Real.pi - 2 * θ') =
      0 + ((2 * m + 1 : ℤ) - 2 * (p : ℤ) : ℤ) * (2 * Real.pi) := by
    dsimp [k, θ']
    have hm_ne : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hm_ne]
  have hiter := discBilliard_interior_iterate ha hs.ne' he₁ he₂ h12 hF 0 θ' t₀ y w k
  rw [hang, discBdryPt_add_int_mul_two_pi, discBdryVel_add_int_mul_two_pi] at hiter
  exact hiter

/-- Antipodal-return states of the formal disc billiard are dense in `{(x, v) | ‖x‖ < a}` for
`d ≥ 2` and `a > 0`: near any interior `(x, v)` there exist `(x', v')` with `‖x'‖ < a` and a
time `T > 0` such that every disc-billiard invariant satisfies
`F (-x') (y + T • w) (-v') w = F x' y v' w`. -/
theorem dense_antipodal_discBilliard {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a)
    (x v : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ x' v' : EuclideanSpace ℝ (Fin d),
      dist (x', v') (x, v) < ε ∧ ‖x'‖ < a ∧
      ∃ T : ℝ, 0 < T ∧
        ∀ {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
          (F : EuclideanSpace ℝ (Fin d) → Y → EuclideanSpace ℝ (Fin d) → Y → ℝ),
          IsDiscBilliardInvariant a F →
          ∀ y w : Y, F (-x') (y + T • w) (-v') w = F x' y v' w := by
  obtain ⟨e₁, e₂, s, t₀, p, m, he₁, he₂, h12, hs, ht₀_pos, hp_ge, hp_le, hchord',
      hdist, hnorm⟩ := disc_approx_state hd ha x v hx hε
  set θ' : ℝ := (p : ℝ) / (2 * (m : ℝ) + 1) * Real.pi
  set v' : EuclideanSpace ℝ (Fin d) := discBdryVel s e₁ e₂ 0 θ'
  set x' : EuclideanSpace ℝ (Fin d) := discBdryPt a e₁ e₂ 0 + t₀ • v'
  let k : ℕ := 2 * m + 1
  obtain ⟨hθ'_pos, hθ'_lt⟩ := odd_ratio_pi_mem_Ioo hp_ge hp_le
  have hT_pos : 0 < (k : ℝ) * discChordTime a s θ' :=
    mul_pos (by positivity) (discChordTime_pos ha hs hθ'_pos hθ'_lt)
  refine ⟨x', v', hdist, hnorm, (k : ℝ) * discChordTime a s θ', hT_pos, ?_⟩
  intro Y _ _ F hF y w
  have hang : (0 : ℝ) + (k : ℝ) * (Real.pi - 2 * θ') =
      0 + Real.pi + ((m : ℤ) - (p : ℤ) : ℤ) * (2 * Real.pi) := by
    dsimp [k, θ']
    have hm_ne : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hm_ne]; ring
  have hiter := discBilliard_interior_iterate ha hs.ne' he₁ he₂ h12 hF 0 θ' t₀ y w k
  rw [hang, discBdryPt_add_pi_add_int_mul_two_pi, discBdryVel_add_pi_add_int_mul_two_pi] at hiter
  have hx_neg : -discBdryPt a e₁ e₂ 0 + t₀ • -v' = -x' := by
    dsimp [x', v']; rw [smul_neg, ← neg_add]
  rw [hx_neg] at hiter
  exact hiter

end Density

/-! ### Consequences for continuous and polynomial invariants -/

section Consequences

private lemma poly_const_of_period {P : Polynomial ℝ} {T : ℝ} (hT : 0 < T)
    (hper : ∀ n : ℕ, P.eval ((n : ℝ) * T) = P.eval 0) (s : ℝ) :
    P.eval s = P.eval 0 := by
  let Q : Polynomial ℝ := P - Polynomial.C (P.eval 0)
  have hinj : Function.Injective (fun n : ℕ ↦ (n : ℝ) * T) := fun m n h ↦
    Nat.cast_injective (mul_right_cancel₀ hT.ne' h)
  have hinf : (Set.range (fun n : ℕ ↦ (n : ℝ) * T)).Infinite := Set.infinite_range_of_injective hinj
  have hsub : Set.range (fun n : ℕ ↦ (n : ℝ) * T) ⊆ {x : ℝ | Q.IsRoot x} := by
    rintro _ ⟨n, rfl⟩; simp [Q, hper n]
  have hQ : Q = 0 := Polynomial.eq_zero_of_infinite_isRoot Q (hinf.mono hsub)
  have h0 : Q.eval s = 0 := by rw [hQ, Polynomial.eval_zero]
  simpa [Q, sub_eq_zero] using h0

private lemma eq_zero_on_ball_of_dense {d : ℕ} {a : ℝ} (g : EuclideanSpace ℝ (Fin d) ×
    EuclideanSpace ℝ (Fin d) → ℝ) (hg : Continuous g)
    (hdense : ∀ x v : EuclideanSpace ℝ (Fin d), ‖x‖ < a → ∀ ε > 0,
      ∃ q' : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        dist q' (x, v) < ε ∧ ‖q'.1‖ < a ∧ g q' = 0)
    (x v : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ < a) : g (x, v) = 0 := by
  by_contra hne
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hg.continuousAt |g (x, v)| (abs_pos.mpr hne)
  obtain ⟨q', hq'_dist, _, hq'_zero⟩ := hdense x v hx δ hδ
  have hlt := hball hq'_dist
  rw [hq'_zero, dist_zero_left, Real.norm_eq_abs] at hlt
  exact lt_irrefl _ hlt

private lemma eq_zero_on_closedBall_of_ball {d : ℕ} {a : ℝ} (ha : 0 < a)
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (hg : Continuous g)
    (hball : ∀ x v : EuclideanSpace ℝ (Fin d), ‖x‖ < a → g (x, v) = 0)
    (x v : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ ≤ a) : g (x, v) = 0 := by
  rcases lt_or_eq_of_le hx with hlt | heq
  · exact hball x v hlt
  let seq : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    fun n ↦ ((1 - 1 / ((n : ℝ) + 2)) • x, v)
  have hseq_zero : ∀ n : ℕ, g (seq n) = 0 := fun n ↦ by
    refine hball _ v ?_
    have hn1 : 0 < 1 - 1 / ((n : ℝ) + 2) := by
      have : 1 / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith
    have hn2 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      have : 0 < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    rw [norm_smul, Real.norm_of_nonneg hn1.le, heq]
    nlinarith
  have ht_lim : Filter.Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 1) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.sub hinv
  have hseq_lim : Filter.Tendsto seq Filter.atTop (nhds (x, v)) := by
    have hx_lim : Filter.Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) • x)
        Filter.atTop (nhds ((1 : ℝ) • x)) := ht_lim.smul_const x
    rw [one_smul] at hx_lim
    rw [nhds_prod_eq]
    exact hx_lim.prodMk (tendsto_const_nhds (x := v))
  have hlim0 : Filter.Tendsto (fun n : ℕ ↦ g (seq n)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.congr fun n ↦ (hseq_zero n).symm
  exact (tendsto_nhds_unique hlim0 (hg.continuousAt.tendsto.comp hseq_lim)).symm

private lemma eval_add_smul_eq_of_sliceCont {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a)
    {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    {F : EuclideanSpace ℝ (Fin d) → Y → EuclideanSpace ℝ (Fin d) → Y → ℝ}
    (hinv : IsDiscBilliardInvariant a F)
    (hcont : ∀ y w : Y, Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      F q.1 y q.2 w))
    (hpoly : ∀ x v : EuclideanSpace ℝ (Fin d), ∀ y w : Y,
      ∃ P : Polynomial ℝ, ∀ s : ℝ, F x (y + s • w) v w = P.eval s)
    (x v : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ < a) (y w : Y) (s : ℝ) :
    F x (y + s • w) v w = F x y v w := by
  let g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ F q.1 (y + s • w) q.2 w - F q.1 y q.2 w
  have hg_cont : Continuous g := (hcont (y + s • w) w).sub (hcont y w)
  have hdense : ∀ x₀ v₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ < a → ∀ ε > 0,
      ∃ q' : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        dist q' (x₀, v₀) < ε ∧ ‖q'.1‖ < a ∧ g q' = 0 := by
    intro x₀ v₀ hx₀ ε hε
    obtain ⟨x', v', hdist, hnorm, T, hT, hper⟩ :=
      dense_periodic_discBilliard hd ha x₀ v₀ hx₀ hε
    obtain ⟨P, hP⟩ := hpoly x' v' y w
    have hper_nat : ∀ n : ℕ, P.eval ((n : ℝ) * T) = P.eval 0 := fun n ↦ by
      rw [← hP ((n : ℝ) * T), ← hP 0, zero_smul, add_zero]
      induction n with
      | zero => simp
      | succ n ih =>
        have hinc : y + (((n + 1 : ℕ) : ℝ) * T) • w = (y + ((n : ℝ) * T) • w) + T • w := by
          push_cast; rw [add_mul, one_mul, add_smul, add_assoc]
        rw [hinc, hper F hinv (y + ((n : ℝ) * T) • w) w, ih]
    have hs_eq : F x' (y + s • w) v' w = F x' y v' w := by
      rw [hP s, poly_const_of_period hT hper_nat s, ← hP 0, zero_smul, add_zero]
    exact ⟨(x', v'), hdist, hnorm, sub_eq_zero.mpr hs_eq⟩
  exact sub_eq_zero.mp (eq_zero_on_ball_of_dense g hg_cont hdense x v hx)

private lemma sliceCont_of_jointCont {d : ℕ} {Y : Type*} [TopologicalSpace Y]
    {F : EuclideanSpace ℝ (Fin d) → Y → EuclideanSpace ℝ (Fin d) → Y → ℝ}
    (hcont : Continuous (fun p : (EuclideanSpace ℝ (Fin d) × Y) ×
      (EuclideanSpace ℝ (Fin d) × Y) ↦ F p.1.1 p.1.2 p.2.1 p.2.2))
    (y w : Y) :
    Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ F q.1 y q.2 w) :=
  hcont.comp ((continuous_fst.prodMk continuous_const).prodMk
    (continuous_snd.prodMk continuous_const))

/-- For any continuous observable `F` invariant under the formal disc billiard on `‖x‖ ≤ a`
(`d ≥ 2`, `a > 0`) that is polynomial along `s ↦ F x (y + s • w) v w`, we have
`F x (y + s • w) v w = F x y v w` on the closed ball `‖x‖ ≤ a`. -/
theorem eval_add_smul_eq_of_norm_le_of_discBilliardInvariant {d : ℕ} (hd : 2 ≤ d)
    {a : ℝ} (ha : 0 < a) {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    {F : EuclideanSpace ℝ (Fin d) → Y → EuclideanSpace ℝ (Fin d) → Y → ℝ}
    (hinv : IsDiscBilliardInvariant a F)
    (hcont : Continuous (fun p : (EuclideanSpace ℝ (Fin d) × Y) ×
      (EuclideanSpace ℝ (Fin d) × Y) ↦ F p.1.1 p.1.2 p.2.1 p.2.2))
    (hpoly : ∀ x v : EuclideanSpace ℝ (Fin d), ∀ y w : Y,
      ∃ P : Polynomial ℝ, ∀ s : ℝ, F x (y + s • w) v w = P.eval s)
    (x v : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ ≤ a) (y w : Y) (s : ℝ) :
    F x (y + s • w) v w = F x y v w := by
  have hslice := sliceCont_of_jointCont hcont
  let g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ F q.1 (y + s • w) q.2 w - F q.1 y q.2 w
  exact sub_eq_zero.mp (eq_zero_on_closedBall_of_ball ha g
    ((hslice (y + s • w) w).sub (hslice y w))
    (fun x₀ v₀ hx₀ ↦ sub_eq_zero.mpr
      (eval_add_smul_eq_of_sliceCont hd ha hinv hslice hpoly x₀ v₀ hx₀ y w s)) x v hx)

/-- For any continuous observable `F` invariant under the formal disc billiard on `‖x‖ ≤ a`
(`d ≥ 2`, `a > 0`) that is polynomial along `s ↦ F x (y + s • w) v w`, we have
`F (-x) y (-v) w = F x y v w` on the closed ball `‖x‖ ≤ a`. -/
theorem eval_neg_of_norm_le_of_discBilliardInvariant {d : ℕ} (hd : 2 ≤ d)
    {a : ℝ} (ha : 0 < a) {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    {F : EuclideanSpace ℝ (Fin d) → Y → EuclideanSpace ℝ (Fin d) → Y → ℝ}
    (hinv : IsDiscBilliardInvariant a F)
    (hcont : Continuous (fun p : (EuclideanSpace ℝ (Fin d) × Y) ×
      (EuclideanSpace ℝ (Fin d) × Y) ↦ F p.1.1 p.1.2 p.2.1 p.2.2))
    (hpoly : ∀ x v : EuclideanSpace ℝ (Fin d), ∀ y w : Y,
      ∃ P : Polynomial ℝ, ∀ s : ℝ, F x (y + s • w) v w = P.eval s)
    (x v : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ ≤ a) (y w : Y) :
    F (-x) y (-v) w = F x y v w := by
  have hslice := sliceCont_of_jointCont hcont
  let g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ F (-q.1) y (-q.2) w - F q.1 y q.2 w
  have hg_cont : Continuous g :=
    ((hslice y w).comp (continuous_fst.neg.prodMk continuous_snd.neg)).sub (hslice y w)
  have hball : ∀ x₀ v₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ < a → g (x₀, v₀) = 0 := fun x₀ v₀ hx₀ ↦
    eq_zero_on_ball_of_dense g hg_cont (fun x₁ v₁ hx₁ ε hε ↦ by
      obtain ⟨x', v', hdist, hnorm, T, _, hant⟩ := dense_antipodal_discBilliard hd ha x₁ v₁ hx₁ hε
      have hneg_norm : ‖-x'‖ < a := by simpa [norm_neg] using hnorm
      have hper := eval_add_smul_eq_of_sliceCont hd ha hinv hslice hpoly (-x') (-v') hneg_norm y w T
      exact ⟨(x', v'), hdist, hnorm, sub_eq_zero.mpr (hper.symm.trans (hant F hinv y w))⟩) x₀ v₀ hx₀
  exact sub_eq_zero.mp (eq_zero_on_closedBall_of_ball ha g hg_cont hball x v hx)

private lemma continuous_mvPolynomial_eval_sum_elim {d : ℕ}
    (P : MvPolynomial (Fin d ⊕ Fin d) ℝ) :
    Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      MvPolynomial.eval (Sum.elim (fun i ↦ q.1 i) (fun i ↦ q.2 i)) P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa using continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p s hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    refine hp.mul ?_
    cases s with
    | inl i => exact (EuclideanSpace.proj i).continuous.comp continuous_fst
    | inr i => exact (EuclideanSpace.proj i).continuous.comp continuous_snd

private lemma sliceCont_of_poly {d : ℕ} {Y : Type*}
    {F : EuclideanSpace ℝ (Fin d) → Y → EuclideanSpace ℝ (Fin d) → Y → ℝ}
    (hpoly_xv : ∀ y w : Y, ∃ P : MvPolynomial (Fin d ⊕ Fin d) ℝ,
      ∀ x v : EuclideanSpace ℝ (Fin d),
        F x y v w = MvPolynomial.eval (Sum.elim (fun i ↦ x i) (fun i ↦ v i)) P)
    (y w : Y) :
    Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ F q.1 y q.2 w) := by
  obtain ⟨P, hP⟩ := hpoly_xv y w
  have hfun : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ F q.1 y q.2 w) =
      fun q ↦ MvPolynomial.eval (Sum.elim (fun i ↦ q.1 i) (fun i ↦ q.2 i)) P := by
    ext q; exact hP q.1 q.2
  rw [hfun]
  exact continuous_mvPolynomial_eval_sum_elim P

private lemma mvPolynomial_eq_zero_of_eval_ball {d : ℕ} {a : ℝ} (ha : 0 < a)
    (P : MvPolynomial (Fin d ⊕ Fin d) ℝ)
    (hball : ∀ x v : EuclideanSpace ℝ (Fin d), ‖x‖ < a →
      MvPolynomial.eval (Sum.elim (fun i ↦ x i) (fun i ↦ v i)) P = 0) :
    P = 0 := by
  let r : ℝ := a / (2 * (d : ℝ) + 1)
  have hr : 0 < r := div_pos ha (by positivity)
  let s : Fin d ⊕ Fin d → Set ℝ := Sum.elim (fun _ ↦ Set.Ioo (-r) r) (fun _ ↦ Set.univ)
  have hs : ∀ i : Fin d ⊕ Fin d, (s i).Infinite := fun i ↦ by
    cases i with
    | inl _ => exact Set.Ioo_infinite (by linarith)
    | inr _ => exact Set.infinite_univ
  refine MvPolynomial.funext_set s hs fun z hz ↦ ?_
  rw [map_zero]
  let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ z (Sum.inl i))
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ z (Sum.inr i))
  have hx : ‖x‖ < a := by
    have hsum : ∑ i : Fin d, (x i) ^ 2 ≤ (d : ℝ) * r ^ 2 := by
      have hterm : ∀ i : Fin d, (x i) ^ 2 ≤ r ^ 2 := fun i ↦ by
        have habs : |z (Sum.inl i)| ≤ r := (abs_lt.mpr (hz (Sum.inl i) trivial)).le
        have hsq : z (Sum.inl i) ^ 2 ≤ r ^ 2 := by nlinarith [abs_le.mp habs]
        simpa [x] using hsq
      calc
        ∑ i : Fin d, (x i) ^ 2 ≤ ∑ _i : Fin d, r ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (d : ℝ) * r ^ 2 := by simp
    have hlt_sq : ‖x‖ ^ 2 < a ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hdm : (d : ℝ) < (2 * (d : ℝ) + 1) ^ 2 := by
        have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d; nlinarith
      calc
        ∑ i : Fin d, (x i) ^ 2 ≤ (d : ℝ) * r ^ 2 := hsum
        _ < (2 * (d : ℝ) + 1) ^ 2 * r ^ 2 := mul_lt_mul_of_pos_right hdm (sq_pos_of_pos hr)
        _ = a ^ 2 := by dsimp [r]; field_simp [show (2 * (d : ℝ) + 1) ≠ 0 by positivity]
    nlinarith [norm_nonneg x, ha]
  have hzelim : Sum.elim (fun i ↦ x i) (fun i ↦ v i) = z := by ext k; cases k <;> rfl
  rw [← hzelim]
  exact hball x v hx

private lemma mvPolynomial_eval_neg {σ : Type*} (P : MvPolynomial σ ℝ) (z : σ → ℝ) :
    MvPolynomial.eval (fun k ↦ -(z k)) P =
      MvPolynomial.eval z (MvPolynomial.eval₂ MvPolynomial.C (fun k ↦ -MvPolynomial.X k) P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp => simp [hp]

/-- Global `w`-translation invariance of a formal disc-billiard invariant `F` (`d ≥ 2`, `a > 0`)
when `(x, v) ↦ F x y v w` is multivariate polynomial for each `(y, w)` and
`s ↦ F x (y + s • w) v w` is univariate polynomial. -/
theorem eval_add_smul_eq_of_discBilliardInvariant {d : ℕ} (hd : 2 ≤ d)
    {a : ℝ} (ha : 0 < a) {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    {F : EuclideanSpace ℝ (Fin d) → Y → EuclideanSpace ℝ (Fin d) → Y → ℝ}
    (hinv : IsDiscBilliardInvariant a F)
    (hpoly_xv : ∀ y w : Y, ∃ P : MvPolynomial (Fin d ⊕ Fin d) ℝ,
      ∀ x v : EuclideanSpace ℝ (Fin d),
        F x y v w = MvPolynomial.eval (Sum.elim (fun i ↦ x i) (fun i ↦ v i)) P)
    (hpoly_s : ∀ x v : EuclideanSpace ℝ (Fin d), ∀ y w : Y,
      ∃ P : Polynomial ℝ, ∀ s : ℝ, F x (y + s • w) v w = P.eval s)
    (x v : EuclideanSpace ℝ (Fin d)) (y w : Y) (s : ℝ) :
    F x (y + s • w) v w = F x y v w := by
  have hslice := sliceCont_of_poly hpoly_xv
  obtain ⟨P₁, hP₁⟩ := hpoly_xv (y + s • w) w
  obtain ⟨P₂, hP₂⟩ := hpoly_xv y w
  have hdiff_zero : P₁ - P₂ = 0 := by
    refine mvPolynomial_eq_zero_of_eval_ball ha (P₁ - P₂) fun x₀ v₀ hx₀ ↦ ?_
    rw [map_sub, ← hP₁ x₀ v₀, ← hP₂ x₀ v₀, sub_eq_zero]
    exact eval_add_smul_eq_of_sliceCont hd ha hinv hslice hpoly_s x₀ v₀ hx₀ y w s
  rw [hP₁ x v, hP₂ x v, sub_eq_zero.mp hdiff_zero]

/-- Global antipodal symmetry `F (-x) y (-v) w = F x y v w` of a formal disc-billiard invariant
`F` (`d ≥ 2`, `a > 0`) when `(x, v) ↦ F x y v w` is multivariate polynomial for each `(y, w)` and
`s ↦ F x (y + s • w) v w` is univariate polynomial. -/
theorem eval_neg_of_discBilliardInvariant {d : ℕ} (hd : 2 ≤ d)
    {a : ℝ} (ha : 0 < a) {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    {F : EuclideanSpace ℝ (Fin d) → Y → EuclideanSpace ℝ (Fin d) → Y → ℝ}
    (hinv : IsDiscBilliardInvariant a F)
    (hpoly_xv : ∀ y w : Y, ∃ P : MvPolynomial (Fin d ⊕ Fin d) ℝ,
      ∀ x v : EuclideanSpace ℝ (Fin d),
        F x y v w = MvPolynomial.eval (Sum.elim (fun i ↦ x i) (fun i ↦ v i)) P)
    (hpoly_s : ∀ x v : EuclideanSpace ℝ (Fin d), ∀ y w : Y,
      ∃ P : Polynomial ℝ, ∀ s : ℝ, F x (y + s • w) v w = P.eval s)
    (x v : EuclideanSpace ℝ (Fin d)) (y w : Y) :
    F (-x) y (-v) w = F x y v w := by
  have hslice := sliceCont_of_poly hpoly_xv
  obtain ⟨P, hP⟩ := hpoly_xv y w
  let P_neg : MvPolynomial (Fin d ⊕ Fin d) ℝ :=
    MvPolynomial.eval₂ MvPolynomial.C (fun k ↦ -MvPolynomial.X k) P
  have hP_neg : ∀ x₀ v₀ : EuclideanSpace ℝ (Fin d),
      F (-x₀) y (-v₀) w =
        MvPolynomial.eval (Sum.elim (fun i ↦ x₀ i) (fun i ↦ v₀ i)) P_neg := fun x₀ v₀ ↦ by
    rw [hP (-x₀) (-v₀)]
    have hneg_elim : Sum.elim (fun i ↦ (-x₀) i) (fun i ↦ (-v₀) i) =
        fun k ↦ -(Sum.elim (fun i ↦ x₀ i) (fun i ↦ v₀ i) k) := by
      ext k; cases k <;> simp
    rw [hneg_elim]
    exact mvPolynomial_eval_neg P _
  have hdiff_zero : P_neg - P = 0 := by
    refine mvPolynomial_eq_zero_of_eval_ball ha (P_neg - P) fun x₀ v₀ hx₀ ↦ ?_
    rw [map_sub, ← hP_neg x₀ v₀, ← hP x₀ v₀, sub_eq_zero]
    let g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun q ↦ F (-q.1) y (-q.2) w - F q.1 y q.2 w
    have hg_cont : Continuous g :=
      ((hslice y w).comp (continuous_fst.neg.prodMk continuous_snd.neg)).sub (hslice y w)
    refine sub_eq_zero.mp (eq_zero_on_ball_of_dense g hg_cont (fun x₁ v₁ hx₁ ε hε ↦ ?_) x₀ v₀ hx₀)
    obtain ⟨x', v', hdist, hnorm, T, _, hant⟩ :=
      dense_antipodal_discBilliard hd ha x₁ v₁ hx₁ hε
    have hper := eval_add_smul_eq_of_discBilliardInvariant hd ha hinv hpoly_xv hpoly_s
      (-x') (-v') y w T
    exact ⟨(x', v'), hdist, hnorm, sub_eq_zero.mpr (hper.symm.trans (hant F hinv y w))⟩
  rw [hP_neg x v, hP x v, sub_eq_zero.mp hdiff_zero]

end Consequences

end Papers.arxiv_2608_29694
