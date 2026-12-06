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

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Seed Bases, Rational Parameters, and Completion Operators

Foundational 5-dimensional Euclidean vector helpers, orthonormal pair rotations and orthogonal
completions, rational parameters, and seed orthonormal systems for the cardinality-29 order-six
quantum Latin square construction:

## Main declarations

- `vec5`, `stdBasis`, `inner_eq_sum_fin5`, `norm_sq_eq_fin5`: 5-coordinate vector constructor in
  `EuclideanSpace ℝ (Fin 5)` and standard orthonormal basis vectors `e₀, …, e₄`, with coordinate,
  algebraic, inner-product, and norm API.
- `pairVec`, `tripleVec`, `quadVec`, `quintVec`, `orthonormal_pair_iff`,
  `orthonormal_triple_iff`, `orthonormal_quint_iff`: small finite tuple builders and explicit
  orthonormality equivalences.
- `rotNormVec1`, `rotNormVec2`, `completionPair`, `cross134`: normalized two-dimensional orthogonal
  rotations, orthogonal projection completion `𝒞_z(x, y)`, and oriented 3D cross product on
  `span {e₁, e₃, e₄}`.
- `alphaParam`, `betaParam`, `epsParam`, `phiParam`, `gammaParam`, `deltaParam`, `muParam`,
  `nuParam`, `xiParam`, `etaParam`, `NConst`, `kappaParam`: exact rational parameters, unit-circle
  identities, and normalization constants.
- `YVec`, `ZVec`, `PVec`, `QVec`, `RVec`, `SVec`, `UVec`, `WVec`, `HVec`, `key_WU`: seed vectors,
  explicit coordinate formulas, the linking identity `W + κ U = (N / φ) e₃`, and pairwise/basis
  orthonormality lemmas.

## Source correspondence

From `QLS6_cardinality_29.tex` (`arXiv:2608.12607`), Section 3:
- Eq. (2): `alphaParam` through `etaParam`, `NConst`, `kappaParam`.
- Eqs. (3), (4), (5): `YVec`, `ZVec`, `PVec`, `QVec`, `RVec`, `SVec`.
- Eqs. (6), (7), (8), (9): `UVec`, `WVec`, `HVec`, `key_WU`.
- Section 3.3 (`QLS6_cardinality_29.tex:326-335`): `cross134` and `cross134_orthonormal`.
- Eq. (18): `completionPair` and its orthonormality/scaling lemmas.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_12607

/-! ### 5-dimensional Euclidean vector helpers and standard basis -/

/-- Construct a vector in `EuclideanSpace ℝ (Fin 5)` from its five coordinates. -/
@[nolint defsWithUnderscore]
def vec5 (x₀ x₁ x₂ x₃ x₄ : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 (fun i : Fin 5 ↦
    match i with
    | 0 => x₀
    | 1 => x₁
    | 2 => x₂
    | 3 => x₃
    | 4 => x₄)

/-- Coordinate evaluation of `vec5` at an arbitrary index `i : Fin 5`. -/
theorem vec5_apply (x₀ x₁ x₂ x₃ x₄ : ℝ) (i : Fin 5) :
    vec5 x₀ x₁ x₂ x₃ x₄ i =
      match i with
      | 0 => x₀
      | 1 => x₁
      | 2 => x₂
      | 3 => x₃
      | 4 => x₄ := by
  rfl

@[simp]
theorem vec5_zero (x₀ x₁ x₂ x₃ x₄ : ℝ) : vec5 x₀ x₁ x₂ x₃ x₄ 0 = x₀ := by rfl

@[simp]
theorem vec5_one (x₀ x₁ x₂ x₃ x₄ : ℝ) : vec5 x₀ x₁ x₂ x₃ x₄ 1 = x₁ := by rfl

@[simp]
theorem vec5_two (x₀ x₁ x₂ x₃ x₄ : ℝ) : vec5 x₀ x₁ x₂ x₃ x₄ 2 = x₂ := by rfl

@[simp]
theorem vec5_three (x₀ x₁ x₂ x₃ x₄ : ℝ) : vec5 x₀ x₁ x₂ x₃ x₄ 3 = x₃ := by rfl

@[simp]
theorem vec5_four (x₀ x₁ x₂ x₃ x₄ : ℝ) : vec5 x₀ x₁ x₂ x₃ x₄ 4 = x₄ := by rfl

/-- Any vector in `EuclideanSpace ℝ (Fin 5)` equals `vec5` of its coordinates. -/
theorem eq_vec5 (u : EuclideanSpace ℝ (Fin 5)) :
    u = vec5 (u 0) (u 1) (u 2) (u 3) (u 4) := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem vec5_add (x₀ x₁ x₂ x₃ x₄ y₀ y₁ y₂ y₃ y₄ : ℝ) :
    vec5 x₀ x₁ x₂ x₃ x₄ + vec5 y₀ y₁ y₂ y₃ y₄ =
      vec5 (x₀ + y₀) (x₁ + y₁) (x₂ + y₂) (x₃ + y₃) (x₄ + y₄) := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem vec5_sub (x₀ x₁ x₂ x₃ x₄ y₀ y₁ y₂ y₃ y₄ : ℝ) :
    vec5 x₀ x₁ x₂ x₃ x₄ - vec5 y₀ y₁ y₂ y₃ y₄ =
      vec5 (x₀ - y₀) (x₁ - y₁) (x₂ - y₂) (x₃ - y₃) (x₄ - y₄) := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem vec5_smul (c x₀ x₁ x₂ x₃ x₄ : ℝ) :
    c • vec5 x₀ x₁ x₂ x₃ x₄ =
      vec5 (c * x₀) (c * x₁) (c * x₂) (c * x₃) (c * x₄) := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem vec5_neg (x₀ x₁ x₂ x₃ x₄ : ℝ) :
    -vec5 x₀ x₁ x₂ x₃ x₄ = vec5 (-x₀) (-x₁) (-x₂) (-x₃) (-x₄) := by
  ext i
  fin_cases i <;> rfl

/-- Inner product of two vectors in `EuclideanSpace ℝ (Fin 5)` expanded by coordinates. -/
theorem inner_eq_sum_fin5 (u v : EuclideanSpace ℝ (Fin 5)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_five]
  ring

/-- Squared norm of a vector in `EuclideanSpace ℝ (Fin 5)` expanded by coordinates. -/
theorem norm_sq_eq_fin5 (u : EuclideanSpace ℝ (Fin 5)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 + u 4 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_five]

/-- Inner product of two explicit `vec5` vectors. -/
theorem inner_vec5 (x₀ x₁ x₂ x₃ x₄ y₀ y₁ y₂ y₃ y₄ : ℝ) :
    inner ℝ (vec5 x₀ x₁ x₂ x₃ x₄) (vec5 y₀ y₁ y₂ y₃ y₄) =
      x₀ * y₀ + x₁ * y₁ + x₂ * y₂ + x₃ * y₃ + x₄ * y₄ := by
  rw [inner_eq_sum_fin5]
  simp

/-- Squared norm of an explicit `vec5` vector. -/
theorem norm_sq_vec5 (x₀ x₁ x₂ x₃ x₄ : ℝ) :
    ‖vec5 x₀ x₁ x₂ x₃ x₄‖ ^ 2 = x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2 := by
  rw [norm_sq_eq_fin5]
  simp

/-- Standard basis vector `e_k` in `EuclideanSpace ℝ (Fin 5)`. -/
@[nolint defsWithUnderscore]
noncomputable def stdBasis (k : Fin 5) : EuclideanSpace ℝ (Fin 5) :=
  EuclideanSpace.single k (1 : ℝ)

@[simp]
theorem stdBasis_apply (k i : Fin 5) : stdBasis k i = if i = k then 1 else 0 := by
  simp [stdBasis, PiLp.single_apply]

theorem stdBasis_zero : stdBasis 0 = vec5 1 0 0 0 0 := by
  ext i; fin_cases i <;> simp

theorem stdBasis_one : stdBasis 1 = vec5 0 1 0 0 0 := by
  ext i; fin_cases i <;> simp

theorem stdBasis_two : stdBasis 2 = vec5 0 0 1 0 0 := by
  ext i; fin_cases i <;> simp

theorem stdBasis_three : stdBasis 3 = vec5 0 0 0 1 0 := by
  ext i; fin_cases i <;> simp

theorem stdBasis_four : stdBasis 4 = vec5 0 0 0 0 1 := by
  ext i; fin_cases i <;> simp

/-- The standard basis `stdBasis` is orthonormal in `EuclideanSpace ℝ (Fin 5)`. -/
theorem stdBasis_orthonormal : Orthonormal ℝ stdBasis :=
  EuclideanSpace.orthonormal_single

@[simp]
theorem norm_stdBasis (k : Fin 5) : ‖stdBasis k‖ = 1 :=
  stdBasis_orthonormal.norm_eq_one k

@[simp]
theorem inner_stdBasis_left (k : Fin 5) (u : EuclideanSpace ℝ (Fin 5)) :
    inner ℝ (stdBasis k) u = u k := by
  simp [stdBasis, EuclideanSpace.inner_single_left]

@[simp]
theorem inner_stdBasis_right (u : EuclideanSpace ℝ (Fin 5)) (k : Fin 5) :
    inner ℝ u (stdBasis k) = u k := by
  simp [stdBasis, EuclideanSpace.inner_single_right]

/-! ### Tuple constructors and orthonormality characterizations -/

/-- Two-element family indexed by `Fin 2`. -/
@[nolint defsWithUnderscore]
def pairVec {α : Type*} (x y : α) : Fin 2 → α := fun i ↦
  match i with
  | 0 => x
  | 1 => y

@[simp] theorem pairVec_zero {α : Type*} (x y : α) : pairVec x y 0 = x := by rfl
@[simp] theorem pairVec_one {α : Type*} (x y : α) : pairVec x y 1 = y := by rfl

/-- Three-element family indexed by `Fin 3`. -/
@[nolint defsWithUnderscore]
def tripleVec {α : Type*} (x y z : α) : Fin 3 → α := fun i ↦
  match i with
  | 0 => x
  | 1 => y
  | 2 => z

@[simp] theorem tripleVec_zero {α : Type*} (x y z : α) : tripleVec x y z 0 = x := by rfl
@[simp] theorem tripleVec_one {α : Type*} (x y z : α) : tripleVec x y z 1 = y := by rfl
@[simp] theorem tripleVec_two {α : Type*} (x y z : α) : tripleVec x y z 2 = z := by rfl

/-- Four-element family indexed by `Fin 4`. -/
@[nolint defsWithUnderscore]
def quadVec {α : Type*} (w x y z : α) : Fin 4 → α := fun i ↦
  match i with
  | 0 => w
  | 1 => x
  | 2 => y
  | 3 => z

@[simp] theorem quadVec_zero {α : Type*} (w x y z : α) : quadVec w x y z 0 = w := by rfl
@[simp] theorem quadVec_one {α : Type*} (w x y z : α) : quadVec w x y z 1 = x := by rfl
@[simp] theorem quadVec_two {α : Type*} (w x y z : α) : quadVec w x y z 2 = y := by rfl
@[simp] theorem quadVec_three {α : Type*} (w x y z : α) : quadVec w x y z 3 = z := by rfl

/-- Five-element family indexed by `Fin 5`. -/
@[nolint defsWithUnderscore]
def quintVec {α : Type*} (v w x y z : α) : Fin 5 → α := fun i ↦
  match i with
  | 0 => v
  | 1 => w
  | 2 => x
  | 3 => y
  | 4 => z

@[simp] theorem quintVec_zero {α : Type*} (v w x y z : α) : quintVec v w x y z 0 = v := by rfl
@[simp] theorem quintVec_one {α : Type*} (v w x y z : α) : quintVec v w x y z 1 = w := by rfl
@[simp] theorem quintVec_two {α : Type*} (v w x y z : α) : quintVec v w x y z 2 = x := by rfl
@[simp] theorem quintVec_three {α : Type*} (v w x y z : α) : quintVec v w x y z 3 = y := by rfl
@[simp] theorem quintVec_four {α : Type*} (v w x y z : α) : quintVec v w x y z 4 = z := by rfl

/-- Characterization of an orthonormal pair in `EuclideanSpace ℝ (Fin 5)`. -/
theorem orthonormal_pair_iff {x y : EuclideanSpace ℝ (Fin 5)} :
    Orthonormal ℝ (pairVec x y) ↔ ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ inner ℝ x y = 0 := by
  constructor
  · intro h
    exact ⟨h.norm_eq_one 0, h.norm_eq_one 1,
      h.inner_eq_zero (show (0 : Fin 2) ≠ 1 by decide)⟩
  · rintro ⟨hx, hy, hxy⟩
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> simpa using ‹_›
    · fin_cases i <;> fin_cases j <;> simp_all [real_inner_comm]

/-- Characterization of an orthonormal triple in `EuclideanSpace ℝ (Fin 5)`. -/
theorem orthonormal_triple_iff {x y z : EuclideanSpace ℝ (Fin 5)} :
    Orthonormal ℝ (tripleVec x y z) ↔
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖z‖ = 1 ∧
        inner ℝ x y = 0 ∧ inner ℝ x z = 0 ∧ inner ℝ y z = 0 := by
  constructor
  · intro h
    exact ⟨h.norm_eq_one 0, h.norm_eq_one 1, h.norm_eq_one 2,
      h.inner_eq_zero (show (0 : Fin 3) ≠ 1 by decide),
      h.inner_eq_zero (show (0 : Fin 3) ≠ 2 by decide),
      h.inner_eq_zero (show (1 : Fin 3) ≠ 2 by decide)⟩
  · rintro ⟨hx, hy, hz, hxy, hxz, hyz⟩
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> simpa using ‹_›
    · fin_cases i <;> fin_cases j <;> simp_all [real_inner_comm]

/-- Sufficient condition for a 5-element family in `EuclideanSpace ℝ (Fin 5)` to be orthonormal. -/
theorem orthonormal_quint_iff {v₀ v₁ v₂ v₃ v₄ : EuclideanSpace ℝ (Fin 5)} :
    Orthonormal ℝ (quintVec v₀ v₁ v₂ v₃ v₄) ↔
      (‖v₀‖ = 1 ∧ ‖v₁‖ = 1 ∧ ‖v₂‖ = 1 ∧ ‖v₃‖ = 1 ∧ ‖v₄‖ = 1) ∧
        (inner ℝ v₀ v₁ = 0 ∧ inner ℝ v₀ v₂ = 0 ∧ inner ℝ v₀ v₃ = 0 ∧ inner ℝ v₀ v₄ = 0 ∧
         inner ℝ v₁ v₂ = 0 ∧ inner ℝ v₁ v₃ = 0 ∧ inner ℝ v₁ v₄ = 0 ∧
         inner ℝ v₂ v₃ = 0 ∧ inner ℝ v₂ v₄ = 0 ∧ inner ℝ v₃ v₄ = 0) := by
  constructor
  · intro h
    refine ⟨⟨h.norm_eq_one 0, h.norm_eq_one 1, h.norm_eq_one 2, h.norm_eq_one 3,
      h.norm_eq_one 4⟩,
      ⟨h.inner_eq_zero (show (0 : Fin 5) ≠ 1 by decide),
       h.inner_eq_zero (show (0 : Fin 5) ≠ 2 by decide),
       h.inner_eq_zero (show (0 : Fin 5) ≠ 3 by decide),
       h.inner_eq_zero (show (0 : Fin 5) ≠ 4 by decide),
       h.inner_eq_zero (show (1 : Fin 5) ≠ 2 by decide),
       h.inner_eq_zero (show (1 : Fin 5) ≠ 3 by decide),
       h.inner_eq_zero (show (1 : Fin 5) ≠ 4 by decide),
       h.inner_eq_zero (show (2 : Fin 5) ≠ 3 by decide),
       h.inner_eq_zero (show (2 : Fin 5) ≠ 4 by decide),
       h.inner_eq_zero (show (3 : Fin 5) ≠ 4 by decide)⟩⟩
  · rintro ⟨⟨h0, h1, h2, h3, h4⟩, ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩⟩
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> simpa using ‹_›
    · fin_cases i <;> fin_cases j <;> simp_all [real_inner_comm]

/-! ### Normalized rotations, orthogonal completions, and `cross134` -/

/-- First vector of the normalized orthogonal rotation `(a x + b y) / √(a² + b²)`. -/
@[nolint defsWithUnderscore]
noncomputable def rotNormVec1 (a b : ℝ) (x y : EuclideanSpace ℝ (Fin 5)) :
    EuclideanSpace ℝ (Fin 5) :=
  (1 / Real.sqrt (a ^ 2 + b ^ 2)) • (a • x + b • y)

/-- Second vector of the normalized orthogonal rotation `(b x - a y) / √(a² + b²)`. -/
@[nolint defsWithUnderscore]
noncomputable def rotNormVec2 (a b : ℝ) (x y : EuclideanSpace ℝ (Fin 5)) :
    EuclideanSpace ℝ (Fin 5) :=
  (1 / Real.sqrt (a ^ 2 + b ^ 2)) • (b • x - a • y)

theorem rotNormVec1_eq (a b : ℝ) (x y : EuclideanSpace ℝ (Fin 5)) :
    rotNormVec1 a b x y = (1 / Real.sqrt (a ^ 2 + b ^ 2)) • (a • x + b • y) := by
  rfl

theorem rotNormVec2_eq (a b : ℝ) (x y : EuclideanSpace ℝ (Fin 5)) :
    rotNormVec2 a b x y = (1 / Real.sqrt (a ^ 2 + b ^ 2)) • (b • x - a • y) := by
  rfl

@[simp]
theorem rotNormVec1_apply (a b : ℝ) (x y : EuclideanSpace ℝ (Fin 5)) (i : Fin 5) :
    rotNormVec1 a b x y i = (a * x i + b * y i) / Real.sqrt (a ^ 2 + b ^ 2) := by
  simp [rotNormVec1, div_eq_inv_mul]
  ring

@[simp]
theorem rotNormVec2_apply (a b : ℝ) (x y : EuclideanSpace ℝ (Fin 5)) (i : Fin 5) :
    rotNormVec2 a b x y i = (b * x i - a * y i) / Real.sqrt (a ^ 2 + b ^ 2) := by
  simp [rotNormVec2, div_eq_inv_mul]

theorem rotNormVec1_inner_left (a b : ℝ) (x y w : EuclideanSpace ℝ (Fin 5)) :
    inner ℝ (rotNormVec1 a b x y) w =
      (a * inner ℝ x w + b * inner ℝ y w) / Real.sqrt (a ^ 2 + b ^ 2) := by
  simp only [rotNormVec1, real_inner_smul_left, inner_add_left]
  ring

theorem rotNormVec2_inner_left (a b : ℝ) (x y w : EuclideanSpace ℝ (Fin 5)) :
    inner ℝ (rotNormVec2 a b x y) w =
      (b * inner ℝ x w - a * inner ℝ y w) / Real.sqrt (a ^ 2 + b ^ 2) := by
  simp only [rotNormVec2, real_inner_smul_left, inner_sub_left]
  ring

/-- Normalized orthogonal rotation of an orthonormal pair with `a² + b² > 0` is orthonormal. -/
theorem rotNormPair_orthonormal {a b : ℝ} {x y : EuclideanSpace ℝ (Fin 5)}
    (hab : 0 < a ^ 2 + b ^ 2) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : inner ℝ x y = 0) :
    Orthonormal ℝ (pairVec (rotNormVec1 a b x y) (rotNormVec2 a b x y)) := by
  have hsq : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hab.le
  have hpos : 0 < Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_pos.mpr hab
  have hne : Real.sqrt (a ^ 2 + b ^ 2) ≠ 0 := hpos.ne'
  have hx2 : inner ℝ x x = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have hy2 : inner ℝ y y = 1 := by rw [real_inner_self_eq_norm_sq, hy, one_pow]
  have hyx : inner ℝ y x = 0 := by rw [real_inner_comm, hxy]
  rw [orthonormal_pair_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq,
      rotNormVec1_inner_left]
    simp only [real_inner_smul_right, inner_add_right, rotNormVec1]
    rw [hx2, hy2, hxy, hyx]
    field_simp
    nlinarith [hsq]
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq,
      rotNormVec2_inner_left]
    simp only [real_inner_smul_right, inner_sub_right, rotNormVec2]
    rw [hx2, hy2, hxy, hyx]
    field_simp
    nlinarith [hsq]
  · rw [rotNormVec1_inner_left]
    simp only [real_inner_smul_right, inner_sub_right, rotNormVec2]
    rw [hx2, hy2, hxy, hyx]
    ring

/-- If `w` is orthogonal to both `x` and `y`, it is orthogonal to both rotated vectors. -/
theorem rotNormPair_inner_eq_zero {a b : ℝ} {x y w : EuclideanSpace ℝ (Fin 5)}
    (hxw : inner ℝ x w = 0) (hyw : inner ℝ y w = 0) :
    inner ℝ (rotNormVec1 a b x y) w = 0 ∧ inner ℝ (rotNormVec2 a b x y) w = 0 := by
  simp [rotNormVec1_inner_left, rotNormVec2_inner_left, hxw, hyw]

/-- Orthogonal completion operator `𝒞_z(x, y)` in Eq. (18). -/
@[nolint defsWithUnderscore]
noncomputable def completionPair (z x y : EuclideanSpace ℝ (Fin 5)) :
    EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 5) :=
  (rotNormVec2 (inner ℝ z x) (inner ℝ z y) x y,
   rotNormVec1 (inner ℝ z x) (inner ℝ z y) x y)

theorem completionPair_fst_eq (z x y : EuclideanSpace ℝ (Fin 5)) :
    (completionPair z x y).1 =
      (1 / Real.sqrt (inner ℝ z x ^ 2 + inner ℝ z y ^ 2)) •
        (inner ℝ z y • x - inner ℝ z x • y) := by
  rfl

theorem completionPair_snd_eq (z x y : EuclideanSpace ℝ (Fin 5)) :
    (completionPair z x y).2 =
      (1 / Real.sqrt (inner ℝ z x ^ 2 + inner ℝ z y ^ 2)) •
        (inner ℝ z x • x + inner ℝ z y • y) := by
  rfl

theorem completionPair_fst_inner_left (z x y w : EuclideanSpace ℝ (Fin 5)) :
    inner ℝ (completionPair z x y).1 w =
      (inner ℝ z y * inner ℝ x w - inner ℝ z x * inner ℝ y w) /
        Real.sqrt (inner ℝ z x ^ 2 + inner ℝ z y ^ 2) :=
  rotNormVec2_inner_left _ _ _ _ _

theorem completionPair_snd_inner_left (z x y w : EuclideanSpace ℝ (Fin 5)) :
    inner ℝ (completionPair z x y).2 w =
      (inner ℝ z x * inner ℝ x w + inner ℝ z y * inner ℝ y w) /
        Real.sqrt (inner ℝ z x ^ 2 + inner ℝ z y ^ 2) :=
  rotNormVec1_inner_left _ _ _ _ _

/-- `completionPair z x y` yields an orthonormal pair when `z` has nonzero projection onto
`span {x, y}` and `(x, y)` is orthonormal. -/
theorem completionPair_orthonormal {z x y : EuclideanSpace ℝ (Fin 5)}
    (hpos : 0 < inner ℝ z x ^ 2 + inner ℝ z y ^ 2)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : inner ℝ x y = 0) :
    Orthonormal ℝ (pairVec (completionPair z x y).1 (completionPair z x y).2) := by
  have horth := rotNormPair_orthonormal hpos hx hy hxy
  rw [orthonormal_pair_iff] at horth ⊢
  rcases horth with ⟨h1, h2, h12⟩
  refine ⟨h2, h1, ?_⟩
  rw [real_inner_comm]
  exact h12

/-- The first vector of `completionPair z x y` is orthogonal to `z`. -/
theorem completionPair_fst_inner_self (z x y : EuclideanSpace ℝ (Fin 5)) :
    inner ℝ z (completionPair z x y).1 = 0 := by
  rw [real_inner_comm, completionPair_fst_inner_left, real_inner_comm x z, real_inner_comm y z]
  ring

/-- Any vector orthogonal to `x` and `y` is orthogonal to `(completionPair z x y).1`. -/
theorem completionPair_fst_inner_eq_zero {z x y w : EuclideanSpace ℝ (Fin 5)}
    (hxw : inner ℝ x w = 0) (hyw : inner ℝ y w = 0) :
    inner ℝ (completionPair z x y).1 w = 0 :=
  (rotNormPair_inner_eq_zero (a := inner ℝ z x) (b := inner ℝ z y) hxw hyw).2

/-- Any vector orthogonal to `x` and `y` is orthogonal to `(completionPair z x y).2`. -/
theorem completionPair_snd_inner_eq_zero {z x y w : EuclideanSpace ℝ (Fin 5)}
    (hxw : inner ℝ x w = 0) (hyw : inner ℝ y w = 0) :
    inner ℝ (completionPair z x y).2 w = 0 :=
  (rotNormPair_inner_eq_zero (a := inner ℝ z x) (b := inner ℝ z y) hxw hyw).1

/-- Positive scaling of `z` leaves `completionPair z x y` invariant. -/
theorem completionPair_smul_left {s : ℝ} (hs : 0 < s) (z x y : EuclideanSpace ℝ (Fin 5)) :
    completionPair (s • z) x y = completionPair z x y := by
  have h1 : inner ℝ (s • z) x = s * inner ℝ z x := real_inner_smul_left z x s
  have h2 : inner ℝ (s • z) y = s * inner ℝ z y := real_inner_smul_left z y s
  have hsq : Real.sqrt ((s * inner ℝ z x) ^ 2 + (s * inner ℝ z y) ^ 2) =
      s * Real.sqrt (inner ℝ z x ^ 2 + inner ℝ z y ^ 2) := by
    have heq : (s * inner ℝ z x) ^ 2 + (s * inner ℝ z y) ^ 2 =
        s ^ 2 * (inner ℝ z x ^ 2 + inner ℝ z y ^ 2) := by ring
    rw [heq, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  have hs0 : s ≠ 0 := hs.ne'
  ext i
  · simp only [completionPair, rotNormVec2_apply, h1, h2, hsq]
    field_simp
  · simp only [completionPair, rotNormVec1_apply, h1, h2, hsq]
    field_simp

/-- Oriented 3-dimensional cross product on `span {e₁, e₃, e₄}`. -/
@[nolint defsWithUnderscore]
def cross134 (u v : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  vec5 0 (u 3 * v 4 - u 4 * v 3) 0 (u 4 * v 1 - u 1 * v 4) (u 1 * v 3 - u 3 * v 1)

theorem cross134_eq_vec5 (u v : EuclideanSpace ℝ (Fin 5)) :
    cross134 u v =
      vec5 0 (u 3 * v 4 - u 4 * v 3) 0 (u 4 * v 1 - u 1 * v 4) (u 1 * v 3 - u 3 * v 1) := by
  rfl

@[simp] theorem cross134_zero (u v : EuclideanSpace ℝ (Fin 5)) : cross134 u v 0 = 0 := by rfl

@[simp]
theorem cross134_one (u v : EuclideanSpace ℝ (Fin 5)) :
    cross134 u v 1 = u 3 * v 4 - u 4 * v 3 := by rfl

@[simp] theorem cross134_two (u v : EuclideanSpace ℝ (Fin 5)) : cross134 u v 2 = 0 := by rfl

@[simp]
theorem cross134_three (u v : EuclideanSpace ℝ (Fin 5)) :
    cross134 u v 3 = u 4 * v 1 - u 1 * v 4 := by rfl

@[simp]
theorem cross134_four (u v : EuclideanSpace ℝ (Fin 5)) :
    cross134 u v 4 = u 1 * v 3 - u 3 * v 1 := by rfl

/-- If `u` and `v` are orthonormal vectors in `span {e₁, e₃, e₄}`, then `cross134 u v` is a
unit vector orthogonal to both `u` and `v`. -/
theorem cross134_orthonormal {u v : EuclideanSpace ℝ (Fin 5)}
    (hu0 : u 0 = 0) (hu2 : u 2 = 0) (hv0 : v 0 = 0) (hv2 : v 2 = 0)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) :
    ‖cross134 u v‖ = 1 ∧ inner ℝ u (cross134 u v) = 0 ∧ inner ℝ v (cross134 u v) = 0 := by
  have hu2' : u 1 ^ 2 + u 3 ^ 2 + u 4 ^ 2 = 1 := by
    have h := norm_sq_eq_fin5 u
    rw [hu, one_pow, hu0, hu2] at h
    linarith
  have hv2' : v 1 ^ 2 + v 3 ^ 2 + v 4 ^ 2 = 1 := by
    have h := norm_sq_eq_fin5 v
    rw [hv, one_pow, hv0, hv2] at h
    linarith
  have huv' : u 1 * v 1 + u 3 * v 3 + u 4 * v 4 = 0 := by
    have h := inner_eq_sum_fin5 u v
    rw [huv, hu0, hu2, hv0, hv2] at h
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, cross134_eq_vec5, norm_sq_vec5]
    nlinarith [sq (u 1 * v 1 + u 3 * v 3 + u 4 * v 4)]
  · rw [inner_eq_sum_fin5, hu0, hu2]
    simp only [cross134_zero, cross134_one, cross134_two, cross134_three, cross134_four]
    ring
  · rw [inner_eq_sum_fin5, hv0, hv2]
    simp only [cross134_zero, cross134_one, cross134_two, cross134_three, cross134_four]
    ring

/-- Triple `(u, v, cross134 u v)` is orthonormal for orthonormal `u, v ∈ span {e₁, e₃, e₄}`. -/
theorem cross134_triple_orthonormal {u v : EuclideanSpace ℝ (Fin 5)}
    (hu0 : u 0 = 0) (hu2 : u 2 = 0) (hv0 : v 0 = 0) (hv2 : v 2 = 0)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) :
    Orthonormal ℝ (tripleVec u v (cross134 u v)) := by
  obtain ⟨hc, huc, hvc⟩ := cross134_orthonormal hu0 hu2 hv0 hv2 hu hv huv
  exact orthonormal_triple_iff.mpr ⟨hu, hv, hc, huv, huc, hvc⟩

/-! ### Rational parameters and normalization constants -/

/-- Rational parameter `α = 80 / 89` from Eq. (2). -/
@[nolint defsWithUnderscore]
noncomputable def alphaParam : ℝ := 80 / 89
/-- Rational parameter `β = 39 / 89` from Eq. (2). -/
@[nolint defsWithUnderscore]
noncomputable def betaParam : ℝ := 39 / 89
/-- Rational parameter `ε = 5 / 13` from Eq. (2). -/
@[nolint defsWithUnderscore]
noncomputable def epsParam : ℝ := 5 / 13
/-- Rational parameter `φ = 12 / 13` from Eq. (2). -/
@[nolint defsWithUnderscore]
noncomputable def phiParam : ℝ := 12 / 13
/-- Rational parameter `γ = 55 / 73` from Eq. (2). -/
@[nolint defsWithUnderscore]
noncomputable def gammaParam : ℝ := 55 / 73
/-- Rational parameter `δ = 48 / 73` from Eq. (2). -/
@[nolint defsWithUnderscore]
noncomputable def deltaParam : ℝ := 48 / 73
/-- Rational parameter `μ = 36 / 85` from Eq. (2). -/
@[nolint defsWithUnderscore]
noncomputable def muParam : ℝ := 36 / 85
/-- Rational parameter `ν = 77 / 85` from Eq. (2). -/
@[nolint defsWithUnderscore]
noncomputable def nuParam : ℝ := 77 / 85
/-- Rational parameter `ξ = 84 / 85` from Eq. (2). -/
@[nolint defsWithUnderscore]
noncomputable def xiParam : ℝ := 84 / 85
/-- Rational parameter `η = 13 / 85` from Eq. (2). -/
@[nolint defsWithUnderscore]
noncomputable def etaParam : ℝ := 13 / 85

/-- Normalization constant `N = √(φ² + α² ε²) = 4√481 / 89`. -/
@[nolint defsWithUnderscore]
noncomputable def NConst : ℝ := Real.sqrt (phiParam ^ 2 + alphaParam ^ 2 * epsParam ^ 2)
/-- Ratio constant `κ = α ε / φ = 100 / 267`. -/
@[nolint defsWithUnderscore]
noncomputable def kappaParam : ℝ := alphaParam * epsParam / phiParam

theorem alphaParam_eq : alphaParam = 80 / 89 := by rfl
theorem betaParam_eq : betaParam = 39 / 89 := by rfl
theorem epsParam_eq : epsParam = 5 / 13 := by rfl
theorem phiParam_eq : phiParam = 12 / 13 := by rfl
theorem gammaParam_eq : gammaParam = 55 / 73 := by rfl
theorem deltaParam_eq : deltaParam = 48 / 73 := by rfl
theorem muParam_eq : muParam = 36 / 85 := by rfl
theorem nuParam_eq : nuParam = 77 / 85 := by rfl
theorem xiParam_eq : xiParam = 84 / 85 := by rfl
theorem etaParam_eq : etaParam = 13 / 85 := by rfl

theorem NConst_def :
    NConst = Real.sqrt (phiParam ^ 2 + alphaParam ^ 2 * epsParam ^ 2) := by rfl

theorem kappaParam_def : kappaParam = alphaParam * epsParam / phiParam := by rfl

theorem kappaParam_eq : kappaParam = 100 / 267 := by
  rw [kappaParam_def, alphaParam_eq, epsParam_eq, phiParam_eq]
  norm_num

theorem alpha_sq_add_beta_sq : alphaParam ^ 2 + betaParam ^ 2 = 1 := by
  rw [alphaParam_eq, betaParam_eq]; norm_num

theorem eps_sq_add_phi_sq : epsParam ^ 2 + phiParam ^ 2 = 1 := by
  rw [epsParam_eq, phiParam_eq]; norm_num

theorem gamma_sq_add_delta_sq : gammaParam ^ 2 + deltaParam ^ 2 = 1 := by
  rw [gammaParam_eq, deltaParam_eq]; norm_num

theorem mu_sq_add_nu_sq : muParam ^ 2 + nuParam ^ 2 = 1 := by
  rw [muParam_eq, nuParam_eq]; norm_num

theorem xi_sq_add_eta_sq : xiParam ^ 2 + etaParam ^ 2 = 1 := by
  rw [xiParam_eq, etaParam_eq]; norm_num

theorem NConst_sq : NConst ^ 2 = 7696 / 7921 := by
  rw [NConst_def, phiParam_eq, alphaParam_eq, epsParam_eq]
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

theorem NConst_pos : 0 < NConst := by
  rw [NConst_def, phiParam_eq, alphaParam_eq, epsParam_eq]
  positivity

theorem NConst_ne_zero : NConst ≠ 0 := NConst_pos.ne'

theorem NConst_eq : NConst = 4 * Real.sqrt 481 / 89 := by
  rw [← sq_eq_sq₀ NConst_pos.le (by positivity), NConst_sq]
  have h481 : Real.sqrt 481 ^ 2 = 481 := Real.sq_sqrt (by norm_num)
  nlinarith [h481]

theorem NConst_sq_eq_one_sub : NConst ^ 2 = 1 - betaParam ^ 2 * epsParam ^ 2 := by
  rw [NConst_sq, betaParam_eq, epsParam_eq]
  norm_num

theorem NConst_div_phi_sq : (NConst / phiParam) ^ 2 = 1 + kappaParam ^ 2 := by
  rw [div_pow, NConst_sq, phiParam_eq, kappaParam_eq]
  norm_num

/-! ### Seed vectors and orthonormal systems -/

/-- Seed unit vector `Y = α e₀ + β e₂`. -/
@[nolint defsWithUnderscore]
noncomputable def YVec : EuclideanSpace ℝ (Fin 5) :=
  alphaParam • stdBasis 0 + betaParam • stdBasis 2

/-- Seed unit vector `Z = β e₀ - α e₂`. -/
@[nolint defsWithUnderscore]
noncomputable def ZVec : EuclideanSpace ℝ (Fin 5) :=
  betaParam • stdBasis 0 - alphaParam • stdBasis 2

/-- Seed unit vector `P = γ e₁ + δ e₄`. -/
@[nolint defsWithUnderscore]
noncomputable def PVec : EuclideanSpace ℝ (Fin 5) :=
  gammaParam • stdBasis 1 + deltaParam • stdBasis 4

/-- Seed unit vector `Q = δ e₁ - γ e₄`. -/
@[nolint defsWithUnderscore]
noncomputable def QVec : EuclideanSpace ℝ (Fin 5) :=
  deltaParam • stdBasis 1 - gammaParam • stdBasis 4

/-- Seed unit vector `R = ε e₂ + φ e₃`. -/
@[nolint defsWithUnderscore]
noncomputable def RVec : EuclideanSpace ℝ (Fin 5) :=
  epsParam • stdBasis 2 + phiParam • stdBasis 3

/-- Seed unit vector `S = φ e₂ - ε e₃`. -/
@[nolint defsWithUnderscore]
noncomputable def SVec : EuclideanSpace ℝ (Fin 5) :=
  phiParam • stdBasis 2 - epsParam • stdBasis 3

/-- Seed unit vector `U = (β φ e₀ - α φ e₂ + α ε e₃) / N`. -/
@[nolint defsWithUnderscore]
noncomputable def UVec : EuclideanSpace ℝ (Fin 5) :=
  (1 / NConst) •
    ((betaParam * phiParam) • stdBasis 0 - (alphaParam * phiParam) • stdBasis 2 +
      (alphaParam * epsParam) • stdBasis 3)

/-- Seed unit vector `W = (-α β ε e₀ + α² ε e₂ + φ e₃) / N`. -/
@[nolint defsWithUnderscore]
noncomputable def WVec : EuclideanSpace ℝ (Fin 5) :=
  (1 / NConst) •
    (-(alphaParam * betaParam * epsParam) • stdBasis 0 +
      (alphaParam ^ 2 * epsParam) • stdBasis 2 + phiParam • stdBasis 3)

/-- Seed unit vector `H = (α e₀ + β φ² e₂ - β ε φ e₃) / N`. -/
@[nolint defsWithUnderscore]
noncomputable def HVec : EuclideanSpace ℝ (Fin 5) :=
  (1 / NConst) •
    (alphaParam • stdBasis 0 + (betaParam * phiParam ^ 2) • stdBasis 2 -
      (betaParam * epsParam * phiParam) • stdBasis 3)

theorem YVec_eq_vec5 : YVec = vec5 alphaParam 0 betaParam 0 0 := by
  ext i; fin_cases i <;> simp [YVec]

theorem ZVec_eq_vec5 : ZVec = vec5 betaParam 0 (-alphaParam) 0 0 := by
  ext i; fin_cases i <;> simp [ZVec]

theorem PVec_eq_vec5 : PVec = vec5 0 gammaParam 0 0 deltaParam := by
  ext i; fin_cases i <;> simp [PVec]

theorem QVec_eq_vec5 : QVec = vec5 0 deltaParam 0 0 (-gammaParam) := by
  ext i; fin_cases i <;> simp [QVec]

theorem RVec_eq_vec5 : RVec = vec5 0 0 epsParam phiParam 0 := by
  ext i; fin_cases i <;> simp [RVec]

theorem SVec_eq_vec5 : SVec = vec5 0 0 phiParam (-epsParam) 0 := by
  ext i; fin_cases i <;> simp [SVec]

theorem UVec_eq_smul_vec5 :
    UVec = (1 / NConst) •
      vec5 (betaParam * phiParam) 0 (-(alphaParam * phiParam)) (alphaParam * epsParam) 0 := by
  ext i; fin_cases i <;> simp [UVec, div_eq_inv_mul]

theorem WVec_eq_smul_vec5 :
    WVec = (1 / NConst) •
      vec5 (-(alphaParam * betaParam * epsParam)) 0
        (alphaParam ^ 2 * epsParam) phiParam 0 := by
  ext i; fin_cases i <;> simp [WVec, div_eq_inv_mul]

theorem HVec_eq_smul_vec5 :
    HVec = (1 / NConst) •
      vec5 alphaParam 0 (betaParam * phiParam ^ 2)
        (-(betaParam * epsParam * phiParam)) 0 := by
  ext i; fin_cases i <;> simp [HVec, div_eq_inv_mul]

/-- Key linking identity `W + κ U = (N / φ) e₃`. -/
theorem key_WU : WVec + kappaParam • UVec = (NConst / phiParam) • stdBasis 3 := by
  rw [WVec_eq_smul_vec5, UVec_eq_smul_vec5, stdBasis_three]
  simp only [vec5_smul, vec5_add]
  have hN : NConst ≠ 0 := NConst_ne_zero
  have hphi : phiParam ≠ 0 := by rw [phiParam_eq]; norm_num
  have hN2 : NConst ^ 2 = phiParam ^ 2 + alphaParam ^ 2 * epsParam ^ 2 := by
    rw [NConst_sq, phiParam_eq, alphaParam_eq, epsParam_eq]; norm_num
  ext i
  fin_cases i
  · simp [kappaParam_def]; field_simp; ring
  · simp
  · simp [kappaParam_def]; field_simp; ring
  · simp [kappaParam_def]; field_simp; linarith [hN2]
  · simp

theorem norm_YVec : ‖YVec‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, YVec_eq_vec5, norm_sq_vec5]
  nlinarith [alpha_sq_add_beta_sq]

theorem norm_ZVec : ‖ZVec‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ZVec_eq_vec5, norm_sq_vec5]
  nlinarith [alpha_sq_add_beta_sq]

theorem norm_PVec : ‖PVec‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, PVec_eq_vec5, norm_sq_vec5]
  nlinarith [gamma_sq_add_delta_sq]

theorem norm_QVec : ‖QVec‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, QVec_eq_vec5, norm_sq_vec5]
  nlinarith [gamma_sq_add_delta_sq]

theorem norm_RVec : ‖RVec‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, RVec_eq_vec5, norm_sq_vec5]
  nlinarith [eps_sq_add_phi_sq]

theorem norm_SVec : ‖SVec‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, SVec_eq_vec5, norm_sq_vec5]
  nlinarith [eps_sq_add_phi_sq]

theorem norm_UVec : ‖UVec‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, UVec_eq_smul_vec5, vec5_smul,
    norm_sq_vec5]
  simp only [mul_pow, div_pow, one_pow, NConst_sq, alphaParam_eq, betaParam_eq,
    epsParam_eq, phiParam_eq]
  norm_num

theorem norm_WVec : ‖WVec‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, WVec_eq_smul_vec5, vec5_smul,
    norm_sq_vec5]
  simp only [mul_pow, div_pow, one_pow, NConst_sq, alphaParam_eq, betaParam_eq,
    epsParam_eq, phiParam_eq]
  norm_num

theorem norm_HVec : ‖HVec‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, HVec_eq_smul_vec5, vec5_smul,
    norm_sq_vec5]
  simp only [mul_pow, div_pow, one_pow, NConst_sq, alphaParam_eq, betaParam_eq,
    epsParam_eq, phiParam_eq]
  norm_num

theorem inner_YVec_ZVec : inner ℝ YVec ZVec = 0 := by
  rw [YVec_eq_vec5, ZVec_eq_vec5, inner_vec5]; ring

theorem inner_PVec_QVec : inner ℝ PVec QVec = 0 := by
  rw [PVec_eq_vec5, QVec_eq_vec5, inner_vec5]; ring

theorem inner_RVec_SVec : inner ℝ RVec SVec = 0 := by
  rw [RVec_eq_vec5, SVec_eq_vec5, inner_vec5]; ring

theorem inner_YVec_UVec : inner ℝ YVec UVec = 0 := by
  rw [YVec_eq_vec5, UVec_eq_smul_vec5, vec5_smul, inner_vec5]
  ring

theorem inner_YVec_WVec : inner ℝ YVec WVec = 0 := by
  rw [YVec_eq_vec5, WVec_eq_smul_vec5, vec5_smul, inner_vec5]
  ring

theorem inner_UVec_WVec : inner ℝ UVec WVec = 0 := by
  rw [UVec_eq_smul_vec5, WVec_eq_smul_vec5, vec5_smul, vec5_smul, inner_vec5,
    alphaParam_eq, betaParam_eq, epsParam_eq, phiParam_eq]
  ring_nf

theorem inner_RVec_UVec : inner ℝ RVec UVec = 0 := by
  rw [RVec_eq_vec5, UVec_eq_smul_vec5, vec5_smul, inner_vec5]
  ring

theorem inner_RVec_HVec : inner ℝ RVec HVec = 0 := by
  rw [RVec_eq_vec5, HVec_eq_smul_vec5, vec5_smul, inner_vec5]
  ring

theorem inner_UVec_HVec : inner ℝ UVec HVec = 0 := by
  rw [UVec_eq_smul_vec5, HVec_eq_smul_vec5, vec5_smul, vec5_smul, inner_vec5,
    alphaParam_eq, betaParam_eq, epsParam_eq, phiParam_eq]
  ring_nf

theorem YZ_orthonormal : Orthonormal ℝ (pairVec YVec ZVec) :=
  orthonormal_pair_iff.mpr ⟨norm_YVec, norm_ZVec, inner_YVec_ZVec⟩

theorem PQ_orthonormal : Orthonormal ℝ (pairVec PVec QVec) :=
  orthonormal_pair_iff.mpr ⟨norm_PVec, norm_QVec, inner_PVec_QVec⟩

theorem RS_orthonormal : Orthonormal ℝ (pairVec RVec SVec) :=
  orthonormal_pair_iff.mpr ⟨norm_RVec, norm_SVec, inner_RVec_SVec⟩

theorem YUW_orthonormal : Orthonormal ℝ (tripleVec YVec UVec WVec) :=
  orthonormal_triple_iff.mpr
    ⟨norm_YVec, norm_UVec, norm_WVec, inner_YVec_UVec, inner_YVec_WVec, inner_UVec_WVec⟩

theorem RUH_orthonormal : Orthonormal ℝ (tripleVec RVec UVec HVec) :=
  orthonormal_triple_iff.mpr
    ⟨norm_RVec, norm_UVec, norm_HVec, inner_RVec_UVec, inner_RVec_HVec, inner_UVec_HVec⟩

/-! ### Orthogonality across coordinate subspaces -/

theorem inner_YVec_stdBasis_one : inner ℝ YVec (stdBasis 1) = 0 := by
  rw [inner_stdBasis_right, YVec_eq_vec5, vec5_one]

theorem inner_YVec_stdBasis_three : inner ℝ YVec (stdBasis 3) = 0 := by
  rw [inner_stdBasis_right, YVec_eq_vec5, vec5_three]

theorem inner_YVec_stdBasis_four : inner ℝ YVec (stdBasis 4) = 0 := by
  rw [inner_stdBasis_right, YVec_eq_vec5, vec5_four]

theorem inner_ZVec_stdBasis_one : inner ℝ ZVec (stdBasis 1) = 0 := by
  rw [inner_stdBasis_right, ZVec_eq_vec5, vec5_one]

theorem inner_ZVec_stdBasis_three : inner ℝ ZVec (stdBasis 3) = 0 := by
  rw [inner_stdBasis_right, ZVec_eq_vec5, vec5_three]

theorem inner_ZVec_stdBasis_four : inner ℝ ZVec (stdBasis 4) = 0 := by
  rw [inner_stdBasis_right, ZVec_eq_vec5, vec5_four]

theorem inner_RVec_stdBasis_zero : inner ℝ RVec (stdBasis 0) = 0 := by
  rw [inner_stdBasis_right, RVec_eq_vec5, vec5_zero]

theorem inner_RVec_stdBasis_one : inner ℝ RVec (stdBasis 1) = 0 := by
  rw [inner_stdBasis_right, RVec_eq_vec5, vec5_one]

theorem inner_RVec_stdBasis_four : inner ℝ RVec (stdBasis 4) = 0 := by
  rw [inner_stdBasis_right, RVec_eq_vec5, vec5_four]

theorem inner_SVec_stdBasis_zero : inner ℝ SVec (stdBasis 0) = 0 := by
  rw [inner_stdBasis_right, SVec_eq_vec5, vec5_zero]

theorem inner_SVec_stdBasis_one : inner ℝ SVec (stdBasis 1) = 0 := by
  rw [inner_stdBasis_right, SVec_eq_vec5, vec5_one]

theorem inner_SVec_stdBasis_four : inner ℝ SVec (stdBasis 4) = 0 := by
  rw [inner_stdBasis_right, SVec_eq_vec5, vec5_four]

theorem inner_UVec_stdBasis_one : inner ℝ UVec (stdBasis 1) = 0 := by
  rw [inner_stdBasis_right, UVec_eq_smul_vec5, vec5_smul, vec5_one, mul_zero]

theorem inner_UVec_stdBasis_four : inner ℝ UVec (stdBasis 4) = 0 := by
  rw [inner_stdBasis_right, UVec_eq_smul_vec5, vec5_smul, vec5_four, mul_zero]

theorem inner_WVec_stdBasis_one : inner ℝ WVec (stdBasis 1) = 0 := by
  rw [inner_stdBasis_right, WVec_eq_smul_vec5, vec5_smul, vec5_one, mul_zero]

theorem inner_WVec_stdBasis_four : inner ℝ WVec (stdBasis 4) = 0 := by
  rw [inner_stdBasis_right, WVec_eq_smul_vec5, vec5_smul, vec5_four, mul_zero]

theorem inner_HVec_stdBasis_one : inner ℝ HVec (stdBasis 1) = 0 := by
  rw [inner_stdBasis_right, HVec_eq_smul_vec5, vec5_smul, vec5_one, mul_zero]

theorem inner_HVec_stdBasis_four : inner ℝ HVec (stdBasis 4) = 0 := by
  rw [inner_stdBasis_right, HVec_eq_smul_vec5, vec5_smul, vec5_four, mul_zero]

theorem inner_PVec_stdBasis_zero : inner ℝ PVec (stdBasis 0) = 0 := by
  rw [inner_stdBasis_right, PVec_eq_vec5, vec5_zero]

theorem inner_PVec_stdBasis_two : inner ℝ PVec (stdBasis 2) = 0 := by
  rw [inner_stdBasis_right, PVec_eq_vec5, vec5_two]

theorem inner_PVec_stdBasis_three : inner ℝ PVec (stdBasis 3) = 0 := by
  rw [inner_stdBasis_right, PVec_eq_vec5, vec5_three]

theorem inner_QVec_stdBasis_zero : inner ℝ QVec (stdBasis 0) = 0 := by
  rw [inner_stdBasis_right, QVec_eq_vec5, vec5_zero]

theorem inner_QVec_stdBasis_two : inner ℝ QVec (stdBasis 2) = 0 := by
  rw [inner_stdBasis_right, QVec_eq_vec5, vec5_two]

theorem inner_QVec_stdBasis_three : inner ℝ QVec (stdBasis 3) = 0 := by
  rw [inner_stdBasis_right, QVec_eq_vec5, vec5_three]

theorem inner_PVec_YVec : inner ℝ PVec YVec = 0 := by
  rw [PVec_eq_vec5, YVec_eq_vec5, inner_vec5]; ring

theorem inner_PVec_ZVec : inner ℝ PVec ZVec = 0 := by
  rw [PVec_eq_vec5, ZVec_eq_vec5, inner_vec5]; ring

theorem inner_QVec_YVec : inner ℝ QVec YVec = 0 := by
  rw [QVec_eq_vec5, YVec_eq_vec5, inner_vec5]; ring

theorem inner_QVec_ZVec : inner ℝ QVec ZVec = 0 := by
  rw [QVec_eq_vec5, ZVec_eq_vec5, inner_vec5]; ring

theorem inner_PVec_RVec : inner ℝ PVec RVec = 0 := by
  rw [PVec_eq_vec5, RVec_eq_vec5, inner_vec5]; ring

theorem inner_PVec_SVec : inner ℝ PVec SVec = 0 := by
  rw [PVec_eq_vec5, SVec_eq_vec5, inner_vec5]; ring

theorem inner_QVec_RVec : inner ℝ QVec RVec = 0 := by
  rw [QVec_eq_vec5, RVec_eq_vec5, inner_vec5]; ring

theorem inner_QVec_SVec : inner ℝ QVec SVec = 0 := by
  rw [QVec_eq_vec5, SVec_eq_vec5, inner_vec5]; ring

theorem inner_PVec_UVec : inner ℝ PVec UVec = 0 := by
  rw [PVec_eq_vec5, UVec_eq_smul_vec5, vec5_smul, inner_vec5]; ring

theorem inner_PVec_WVec : inner ℝ PVec WVec = 0 := by
  rw [PVec_eq_vec5, WVec_eq_smul_vec5, vec5_smul, inner_vec5]; ring

theorem inner_PVec_HVec : inner ℝ PVec HVec = 0 := by
  rw [PVec_eq_vec5, HVec_eq_smul_vec5, vec5_smul, inner_vec5]; ring

theorem inner_QVec_UVec : inner ℝ QVec UVec = 0 := by
  rw [QVec_eq_vec5, UVec_eq_smul_vec5, vec5_smul, inner_vec5]; ring

theorem inner_QVec_WVec : inner ℝ QVec WVec = 0 := by
  rw [QVec_eq_vec5, WVec_eq_smul_vec5, vec5_smul, inner_vec5]; ring

theorem inner_QVec_HVec : inner ℝ QVec HVec = 0 := by
  rw [QVec_eq_vec5, HVec_eq_smul_vec5, vec5_smul, inner_vec5]; ring

/-- Orthonormal 5-basis `(Y, U, W, e₁, e₄)`. -/
theorem YUW_e1_e4_orthonormal :
    Orthonormal ℝ (quintVec YVec UVec WVec (stdBasis 1) (stdBasis 4)) := by
  rw [orthonormal_quint_iff]
  refine ⟨⟨norm_YVec, norm_UVec, norm_WVec, norm_stdBasis 1, norm_stdBasis 4⟩,
    ⟨inner_YVec_UVec, inner_YVec_WVec, inner_YVec_stdBasis_one, inner_YVec_stdBasis_four,
     inner_UVec_WVec, inner_UVec_stdBasis_one, inner_UVec_stdBasis_four,
     inner_WVec_stdBasis_one, inner_WVec_stdBasis_four,
     stdBasis_orthonormal.inner_eq_zero (by decide)⟩⟩

/-- Orthonormal 5-basis `(R, U, H, e₁, e₄)`. -/
theorem RUH_e1_e4_orthonormal :
    Orthonormal ℝ (quintVec RVec UVec HVec (stdBasis 1) (stdBasis 4)) := by
  rw [orthonormal_quint_iff]
  refine ⟨⟨norm_RVec, norm_UVec, norm_HVec, norm_stdBasis 1, norm_stdBasis 4⟩,
    ⟨inner_RVec_UVec, inner_RVec_HVec, inner_RVec_stdBasis_one, inner_RVec_stdBasis_four,
     inner_UVec_HVec, inner_UVec_stdBasis_one, inner_UVec_stdBasis_four,
     inner_HVec_stdBasis_one, inner_HVec_stdBasis_four,
     stdBasis_orthonormal.inner_eq_zero (by decide)⟩⟩

/-- Orthonormal 5-basis `(e₀, P, R, Q, S)` used before row-2 completion. -/
theorem e0_PRQS_orthonormal :
    Orthonormal ℝ (quintVec (stdBasis 0) PVec RVec QVec SVec) := by
  rw [orthonormal_quint_iff]
  refine ⟨⟨norm_stdBasis 0, norm_PVec, norm_RVec, norm_QVec, norm_SVec⟩,
    ⟨by rw [real_inner_comm]; exact inner_PVec_stdBasis_zero,
     by rw [real_inner_comm]; exact inner_RVec_stdBasis_zero,
     by rw [real_inner_comm]; exact inner_QVec_stdBasis_zero,
     by rw [real_inner_comm]; exact inner_SVec_stdBasis_zero,
     inner_PVec_RVec, inner_PVec_QVec, inner_PVec_SVec,
     by rw [real_inner_comm]; exact inner_QVec_RVec,
     inner_RVec_SVec, inner_QVec_SVec⟩⟩

/-- Orthonormal 5-basis `(P, R, U, Q, H)` used before row-3 completion. -/
theorem PQ_RUH_orthonormal :
    Orthonormal ℝ (quintVec PVec RVec UVec QVec HVec) := by
  rw [orthonormal_quint_iff]
  refine ⟨⟨norm_PVec, norm_RVec, norm_UVec, norm_QVec, norm_HVec⟩,
    ⟨inner_PVec_RVec, inner_PVec_UVec, inner_PVec_QVec, inner_PVec_HVec,
     inner_RVec_UVec, by rw [real_inner_comm]; exact inner_QVec_RVec,
     inner_RVec_HVec, by rw [real_inner_comm]; exact inner_QVec_UVec,
     inner_UVec_HVec, inner_QVec_HVec⟩⟩

/-- Orthonormal 5-basis `(e₃, Y, P, Q, Z)` forming column 4 of `V₂₉`. -/
theorem e3_YPQZ_orthonormal :
    Orthonormal ℝ (quintVec (stdBasis 3) YVec PVec QVec ZVec) := by
  rw [orthonormal_quint_iff]
  refine ⟨⟨norm_stdBasis 3, norm_YVec, norm_PVec, norm_QVec, norm_ZVec⟩,
    ⟨by rw [real_inner_comm]; exact inner_YVec_stdBasis_three,
     by rw [real_inner_comm]; exact inner_PVec_stdBasis_three,
     by rw [real_inner_comm]; exact inner_QVec_stdBasis_three,
     by rw [real_inner_comm]; exact inner_ZVec_stdBasis_three,
     by rw [real_inner_comm]; exact inner_PVec_YVec,
     by rw [real_inner_comm]; exact inner_QVec_YVec,
     inner_YVec_ZVec, inner_PVec_QVec, inner_PVec_ZVec, inner_QVec_ZVec⟩⟩

end Papers.arxiv_2608_12607
