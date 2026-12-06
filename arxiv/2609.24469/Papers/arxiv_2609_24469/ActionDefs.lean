module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragomir Grozev, Navid Safaei, "Weighted
   Generalizations of Zagier's Phenomenon", arXiv:2609.24469, https://arxiv.org/abs/2609.24469.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Setup, PGL₂(ℤ) Action, Stabilizer Cosets, and Weight Conditions

Formalizes the foundational setup of Section 2 (`sec:setup`) of
Grozev and Safaei, *Weighted Generalizations of Zagier's Phenomenon* (`arXiv:2609.24469`):
piecewise polynomial functions with two irrational roots and negative leading asymptotic,
the right action `P^γ` of `PGL(2, ℤ)` extended across poles by continuity, sign normalization
`ε_γ`, the stabilizer subgroup `Γ_P`, right cosets `Γ_P \ Γ`, generator compatibility, and
Properties (1), (2), (3) (non-aggregated) and (1'), (3') (aggregated).

## Main declarations

- `IsPiecewisePolyDegLe`, `IsTwoRootPiecewisePoly`, `IsTwoRootPiecewisePoly.asympLimit`.
- `PGL2Z`, `genT`, `genV`, `genU`, `pglAction`, `pglAsymp`, `epsSign`, `normTransform`.
- `stabSubgroup`, `RightCoset`, `cosetNormTransform`, `cosetMul`.
- `IsCompatibleWeight`, `HasProp1`, `HasProp2`, `HasProp3`,
  `IsCompatibleCosetWeight`, `HasCosetProp1`, `HasCosetProp3`.

## Source correspondence

`Weighted_Generalizations_Zagier_Phenomenon.tex` (`sec:setup`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_24469

open Filter Matrix Topology
open scoped MatrixGroups

/-! ### Piecewise Polynomials with Two Irrational Roots -/

/-- A function `P : ℝ → ℝ` is piecewise polynomial of degree at most `d` if a finite set of
breakpoints partitions `ℝ` into pieces on every preconnected subset of whose complement `P` agrees
with a polynomial of degree at most `d`. -/
def IsPiecewisePolyDegLe (d : ℕ) (P : ℝ → ℝ) : Prop :=
  ∃ s : Finset ℝ, ∀ I : Set ℝ, IsPreconnected I → Disjoint I (s : Set ℝ) →
    ∃ q : Polynomial ℝ, q.natDegree ≤ d ∧ Set.EqOn P (fun x ↦ q.eval x) I

theorem isPiecewisePolyDegLe_def (d : ℕ) (P : ℝ → ℝ) :
    IsPiecewisePolyDegLe d P ↔
      ∃ s : Finset ℝ, ∀ I : Set ℝ, IsPreconnected I → Disjoint I (s : Set ℝ) →
        ∃ q : Polynomial ℝ, q.natDegree ≤ d ∧ Set.EqOn P (fun x ↦ q.eval x) I :=
  Iff.rfl

/-- Standing assumptions on `P : ℝ → ℝ` and integer `r ≥ 1` in Section 2 (`sec:setup`). -/
structure IsTwoRootPiecewisePoly (r : ℕ) (P : ℝ → ℝ) : Prop where
  r_pos : 1 ≤ r
  continuous : Continuous P
  piecewisePoly : IsPiecewisePolyDegLe (2 * r) P
  roots_exists : ∃ α β : ℝ, α < β ∧ Irrational α ∧ Irrational β ∧
    (∀ x, x ∈ Set.Ioo α β → 0 < P x) ∧
    (∀ x, x ∉ Set.Icc α β → P x < 0) ∧ P α = 0 ∧ P β = 0
  asymp_exists : ∃ L < 0,
    Tendsto (fun x ↦ P x / x ^ (2 * r)) atTop (𝓝 L) ∧
    Tendsto (fun x ↦ P x / x ^ (2 * r)) atBot (𝓝 L)

namespace IsTwoRootPiecewisePoly

/-- The smaller irrational root `α` of `P`. -/
noncomputable def alpha {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) : ℝ :=
  Classical.choose hP.roots_exists

/-- The larger irrational root `β` of `P`. -/
noncomputable def beta {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) : ℝ :=
  Classical.choose (Classical.choose_spec hP.roots_exists)

private lemma roots_spec {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) :
    hP.alpha < hP.beta ∧ Irrational hP.alpha ∧ Irrational hP.beta ∧
      (∀ x, x ∈ Set.Ioo hP.alpha hP.beta → 0 < P x) ∧
      (∀ x, x ∉ Set.Icc hP.alpha hP.beta → P x < 0) ∧
      P hP.alpha = 0 ∧ P hP.beta = 0 :=
  Classical.choose_spec (Classical.choose_spec hP.roots_exists)

theorem alpha_lt_beta {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) :
    hP.alpha < hP.beta := hP.roots_spec.1

theorem irrational_alpha {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) :
    Irrational hP.alpha := hP.roots_spec.2.1

theorem irrational_beta {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) :
    Irrational hP.beta := hP.roots_spec.2.2.1

theorem pos_between {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (x : ℝ) (hx : x ∈ Set.Ioo hP.alpha hP.beta) : 0 < P x :=
  hP.roots_spec.2.2.2.1 x hx

theorem neg_outside {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (x : ℝ) (hx : x ∉ Set.Icc hP.alpha hP.beta) : P x < 0 :=
  hP.roots_spec.2.2.2.2.1 x hx

theorem zero_alpha {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) :
    P hP.alpha = 0 := hP.roots_spec.2.2.2.2.2.1

theorem zero_beta {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) :
    P hP.beta = 0 := hP.roots_spec.2.2.2.2.2.2

/-- The negative leading asymptotic `L = lim_{x → ±∞} P(x) / x^{2r}`. -/
noncomputable def asympLimit {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) : ℝ :=
  Classical.choose hP.asymp_exists

theorem asympLimit_neg {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) :
    hP.asympLimit < 0 :=
  (Classical.choose_spec hP.asymp_exists).1

theorem tendsto_div_pow_atTop {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) :
    Tendsto (fun x ↦ P x / x ^ (2 * r)) atTop (𝓝 hP.asympLimit) :=
  (Classical.choose_spec hP.asymp_exists).2.1

theorem tendsto_div_pow_atBot {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) :
    Tendsto (fun x ↦ P x / x ^ (2 * r)) atBot (𝓝 hP.asympLimit) :=
  (Classical.choose_spec hP.asymp_exists).2.2

theorem asympLimit_eq_of_tendsto {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {L : ℝ} (hL : Tendsto (fun x ↦ P x / x ^ (2 * r)) atTop (𝓝 L)) :
    hP.asympLimit = L :=
  tendsto_nhds_unique hP.tendsto_div_pow_atTop hL

theorem ne_zero_of_rat {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) (q : ℚ) :
    P q ≠ 0 := by
  by_cases hlt : (q : ℝ) < hP.alpha
  · exact (hP.neg_outside q (fun h ↦ by linarith [h.1])).ne
  · by_cases hgt : hP.beta < (q : ℝ)
    · exact (hP.neg_outside q (fun h ↦ by linarith [h.2])).ne
    · have ha : (q : ℝ) ≠ hP.alpha := fun h ↦ hP.irrational_alpha.ne_rat q h.symm
      have hb : (q : ℝ) ≠ hP.beta := fun h ↦ hP.irrational_beta.ne_rat q h.symm
      exact (hP.pos_between q ⟨lt_of_le_of_ne (not_lt.mp hlt) ha.symm,
        lt_of_le_of_ne (not_lt.mp hgt) hb⟩).ne'

theorem eq_zero_iff {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) (x : ℝ) :
    P x = 0 ↔ x = hP.alpha ∨ x = hP.beta := by
  constructor
  · intro hx
    by_contra hne
    push Not at hne
    by_cases hmem : x ∈ Set.Icc hP.alpha hP.beta
    · have hpos := hP.pos_between x ⟨lt_of_le_of_ne hmem.1 hne.1.symm,
        lt_of_le_of_ne hmem.2 hne.2⟩
      linarith
    · have hneg := hP.neg_outside x hmem
      linarith
  · rintro (rfl | rfl)
    · exact hP.zero_alpha
    · exact hP.zero_beta

theorem roots_unique {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    {α' β' : ℝ} (hlt : α' < β') (hα' : P α' = 0) (hβ' : P β' = 0) :
    α' = hP.alpha ∧ β' = hP.beta := by
  rcases (hP.eq_zero_iff α').mp hα' with h1 | h1 <;>
    rcases (hP.eq_zero_iff β').mp hβ' with h2 | h2 <;>
    first | exact ⟨h1, h2⟩ | linarith [hP.alpha_lt_beta]

theorem pos_iff {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) (x : ℝ) :
    0 < P x ↔ x ∈ Set.Ioo hP.alpha hP.beta := by
  refine ⟨fun hx ↦ ?_, hP.pos_between x⟩
  by_contra hnot
  by_cases hmem : x ∈ Set.Icc hP.alpha hP.beta
  · have : x = hP.alpha ∨ x = hP.beta := by
      by_contra hne
      push Not at hne
      exact hnot ⟨lt_of_le_of_ne hmem.1 hne.1.symm, lt_of_le_of_ne hmem.2 hne.2⟩
    rcases this with rfl | rfl <;> linarith [hP.zero_alpha, hP.zero_beta]
  · linarith [hP.neg_outside x hmem]

end IsTwoRootPiecewisePoly

/-! ### `PGL₂(ℤ)` and Its Generators `T, V, U` -/

/-- The projective general linear group `PGL(2, ℤ)`. -/
abbrev PGL2Z := PGL(2, ℤ)

/-- Construct an element of `GL (Fin 2) ℤ` from integer entries `a, b, c, d` with
`a * d - b * c = ± 1`. -/
def glOfMat (a b c d : ℤ) (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) : GL (Fin 2) ℤ :=
  let e : ℤ := a * d - b * c
  let m : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d
  let n : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => e * d | 0, 1 => -(e * b) | 1, 0 => -(e * c) | 1, 1 => e * a
  { val := m
    inv := n
    val_inv := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        (dsimp only [m, n, e]
         rw [Matrix.mul_apply, Fin.sum_univ_two]
         simp only [Matrix.of_apply, Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
           one_ne_zero, zero_ne_one, ↓reduceIte]
         rcases hdet with h | h <;> rw [h] <;> linarith)
    inv_val := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        (dsimp only [m, n, e]
         rw [Matrix.mul_apply, Fin.sum_univ_two]
         simp only [Matrix.of_apply, Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
           one_ne_zero, zero_ne_one, ↓reduceIte]
         rcases hdet with h | h <;> rw [h] <;> linarith) }

@[simp]
theorem glOfMat_zero_zero (a b c d : ℤ) (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    ((glOfMat a b c d hdet : Matrix (Fin 2) (Fin 2) ℤ) 0 0) = a := by rfl

@[simp]
theorem glOfMat_zero_one (a b c d : ℤ) (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    ((glOfMat a b c d hdet : Matrix (Fin 2) (Fin 2) ℤ) 0 1) = b := by rfl

@[simp]
theorem glOfMat_one_zero (a b c d : ℤ) (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    ((glOfMat a b c d hdet : Matrix (Fin 2) (Fin 2) ℤ) 1 0) = c := by rfl

@[simp]
theorem glOfMat_one_one (a b c d : ℤ) (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    ((glOfMat a b c d hdet : Matrix (Fin 2) (Fin 2) ℤ) 1 1) = d := by rfl

/-- Translation generator `T(x) = x + 1` in `PGL₂(ℤ)`. -/
def genT : PGL2Z := Matrix.SpecialLinearGroup.toPGL ModularGroup.T

/-- Reflection generator `V(x) = -x` in `PGL₂(ℤ)`. -/
def genV : PGL2Z := Matrix.ProjGenLinGroup.mk (glOfMat (-1) 0 0 1 (by decide))

/-- Inversion generator `U(x) = 1 / x` in `PGL₂(ℤ)`. -/
def genU : PGL2Z := Matrix.ProjGenLinGroup.mk (glOfMat 0 1 1 0 (by decide))

theorem genT_def : genT = Matrix.SpecialLinearGroup.toPGL ModularGroup.T := by rfl

theorem genV_def : genV = Matrix.ProjGenLinGroup.mk (glOfMat (-1) 0 0 1 (by decide)) := by rfl

theorem genU_def : genU = Matrix.ProjGenLinGroup.mk (glOfMat 0 1 1 0 (by decide)) := by rfl

theorem genT_eq_mk : genT = Matrix.ProjGenLinGroup.mk (glOfMat 1 1 0 1 (by decide)) := by
  rw [genT_def, Matrix.SpecialLinearGroup.toPGL, MonoidHom.comp_apply]
  congr 1
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem genT_inv_eq_mk : genT⁻¹ = Matrix.ProjGenLinGroup.mk (glOfMat 1 (-1) 0 1 (by decide)) := by
  apply inv_eq_of_mul_eq_one_left
  rw [genT_eq_mk, ← map_mul, ← Matrix.ProjGenLinGroup.mk_one]
  congr 1
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

@[simp]
theorem genV_mul_self : genV * genV = 1 := by
  rw [genV_def, ← map_mul, ← Matrix.ProjGenLinGroup.mk_one]
  congr 1
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

@[simp]
theorem genV_inv : genV⁻¹ = genV :=
  inv_eq_of_mul_eq_one_left genV_mul_self

@[simp]
theorem genU_mul_self : genU * genU = 1 := by
  rw [genU_def, ← map_mul, ← Matrix.ProjGenLinGroup.mk_one]
  congr 1
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

@[simp]
theorem genU_inv : genU⁻¹ = genU :=
  inv_eq_of_mul_eq_one_left genU_mul_self

/-! ### Action `P^γ`, Asymptotics, `ε_γ`, and Stabilizer `Γ_P` -/

private lemma gl_det_sq (g : GL (Fin 2) ℤ) :
    ((g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 -
      (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0) ^ 2 = 1 := by
  have hu : IsUnit ((g : Matrix (Fin 2) (Fin 2) ℤ).det) := by simp
  rcases Int.isUnit_iff.mp hu with h | h <;>
    rw [Matrix.det_fin_two] at h <;> rw [h] <;> norm_num

private lemma gl_row1_ne_zero (g : GL (Fin 2) ℤ) :
    (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 ≠ 0 ∨ (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 ≠ 0 := by
  by_contra h
  push Not at h
  have hsq := gl_det_sq g
  simp [h.1, h.2] at hsq

/-- Action of `GL₂(ℤ)` on `P : ℝ → ℝ` with asymptotic `L` at `±∞`, extended to poles by
continuity. -/
noncomputable def glAction (r : ℕ) (P : ℝ → ℝ) (L : ℝ) (g : GL (Fin 2) ℤ) (x : ℝ) : ℝ :=
  let a : ℝ := ((g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ)
  let b : ℝ := ((g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℤ)
  let c : ℝ := ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ)
  let d : ℝ := ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ)
  if c * x + d = 0 then L / c ^ (2 * r)
  else (c * x + d) ^ (2 * r) * P ((a * x + b) / (c * x + d))

theorem glAction_def (r : ℕ) (P : ℝ → ℝ) (L : ℝ) (g : GL (Fin 2) ℤ) (x : ℝ) :
    glAction r P L g x =
      let a : ℝ := ((g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ)
      let b : ℝ := ((g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℤ)
      let c : ℝ := ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ)
      let d : ℝ := ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ)
      if c * x + d = 0 then L / c ^ (2 * r)
      else (c * x + d) ^ (2 * r) * P ((a * x + b) / (c * x + d)) := by rfl

private lemma glAction_scalar (r : ℕ) (P : ℝ → ℝ) (L : ℝ) (g : GL (Fin 2) ℤ) (u : ℤˣ) (x : ℝ) :
    glAction r P L (g * Matrix.GeneralLinearGroup.scalar (Fin 2) u) x = glAction r P L g x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · have hc : ∀ i j : Fin 2,
        ((g * Matrix.GeneralLinearGroup.scalar (Fin 2) (-1) : GL (Fin 2) ℤ) :
          Matrix (Fin 2) (Fin 2) ℤ) i j =
          -((g : Matrix (Fin 2) (Fin 2) ℤ) i j) := by
      intro i j
      simp [Matrix.GeneralLinearGroup.coe_scalar]
    simp only [glAction, hc, Int.cast_neg]
    have hcond : (-(((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ℝ) * x +
        -(((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ℝ) = 0) ↔
        ((((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ℝ) * x +
          (((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ℝ) = 0) := by
      constructor <;> intro h <;> linarith
    have heven : ∀ z : ℝ, (-z) ^ (2 * r) = z ^ (2 * r) := fun z ↦ by
      rw [pow_mul, pow_mul, neg_sq]
    have hcx : -(((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ℝ) * x +
        -(((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ℝ) =
        -((((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ℝ) * x +
          (((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ℝ)) := by ring
    have hax : -(((g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ℝ) * x +
        -(((g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℤ) : ℝ) =
        -((((g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ℝ) * x +
          (((g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℤ) : ℝ)) := by ring
    split_ifs with h1 h2 h2
    · rw [heven]
    · exact absurd (hcond.mp h1) h2
    · exact absurd (hcond.mpr h2) h1
    · rw [hcx, hax, neg_div_neg_eq, heven]

/-- The right action `P^γ(x) = (c x + d)^{2r} P((a x + b)/(c x + d))` of `γ ∈ PGL₂(ℤ)` on `P`,
extended at a pole `c x + d = 0` by `L / c^{2r}`. -/
noncomputable def pglAction (r : ℕ) (P : ℝ → ℝ) (L : ℝ) (γ : PGL2Z) (x : ℝ) : ℝ :=
  Quotient.liftOn γ (fun g ↦ glAction r P L g x) fun g₁ g₂ h ↦ by
    have hmk : Matrix.ProjGenLinGroup.mk g₁ = Matrix.ProjGenLinGroup.mk g₂ :=
      Quotient.sound h
    obtain ⟨u, rfl⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hmk
    exact (glAction_scalar r P L g₁ u x).symm

@[simp]
theorem pglAction_mk (r : ℕ) (P : ℝ → ℝ) (L : ℝ) (g : GL (Fin 2) ℤ) (x : ℝ) :
    pglAction r P L (Matrix.ProjGenLinGroup.mk g) x = glAction r P L g x := by rfl

theorem pglAction_mk_of_ne (r : ℕ) (P : ℝ → ℝ) (L : ℝ) (g : GL (Fin 2) ℤ) {x : ℝ}
    (hx : ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) * x +
      ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ) ≠ 0) :
    pglAction r P L (Matrix.ProjGenLinGroup.mk g) x =
      (((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) * x +
        ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ)) ^ (2 * r) *
        P ((((g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℝ) * x +
            ((g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℝ)) /
          (((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) * x +
            ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ))) := by
  simp [glAction, hx]

theorem pglAction_mk_of_eq (r : ℕ) (P : ℝ → ℝ) (L : ℝ) (g : GL (Fin 2) ℤ) {x : ℝ}
    (hx : ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) * x +
      ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ) = 0) :
    pglAction r P L (Matrix.ProjGenLinGroup.mk g) x =
      L / ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) ^ (2 * r) := by
  simp [glAction, hx]

@[simp]
theorem pglAction_one (r : ℕ) (P : ℝ → ℝ) (L : ℝ) (x : ℝ) :
    pglAction r P L 1 x = P x := by
  rw [← Matrix.ProjGenLinGroup.mk_one, pglAction_mk]
  simp [glAction]

@[simp]
theorem pglAction_genT (r : ℕ) (P : ℝ → ℝ) (L : ℝ) (x : ℝ) :
    pglAction r P L genT x = P (x + 1) := by
  rw [genT_eq_mk, pglAction_mk]
  simp [glAction]

@[simp]
theorem pglAction_genT_inv (r : ℕ) (P : ℝ → ℝ) (L : ℝ) (x : ℝ) :
    pglAction r P L genT⁻¹ x = P (x - 1) := by
  rw [genT_inv_eq_mk, pglAction_mk]
  simp [glAction, sub_eq_add_neg]

@[simp]
theorem pglAction_genV (r : ℕ) (P : ℝ → ℝ) (L : ℝ) (x : ℝ) :
    pglAction r P L genV x = P (-x) := by
  rw [genV_def, pglAction_mk]
  simp [glAction]

theorem pglAction_genU (r : ℕ) (P : ℝ → ℝ) (L : ℝ) (x : ℝ) :
    pglAction r P L genU x = if x = 0 then L else x ^ (2 * r) * P (1 / x) := by
  rw [genU_def, pglAction_mk]
  simp [glAction]

@[simp]
theorem pglAction_genU_zero (r : ℕ) (P : ℝ → ℝ) (L : ℝ) :
    pglAction r P L genU 0 = L := by
  simp [pglAction_genU]

@[simp]
theorem pglAction_genU_ne_zero (r : ℕ) (P : ℝ → ℝ) (L : ℝ) {x : ℝ} (hx : x ≠ 0) :
    pglAction r P L genU x = x ^ (2 * r) * P (1 / x) := by
  simp [pglAction_genU, hx]

theorem pglAction_smul_fun (r : ℕ) (P : ℝ → ℝ) (L s : ℝ) (γ : PGL2Z) (x : ℝ) :
    pglAction r (fun t ↦ s * P t) (s * L) γ x = s * pglAction r P L γ x := by
  induction γ using Matrix.ProjGenLinGroup.induction_on with | mk g =>
  simp only [pglAction_mk, glAction]
  split_ifs <;> ring

/-- Asymptotic coefficient `lim_{x → ±∞} P^γ(x) / x^{2r}` for `g ∈ GL₂(ℤ)`. -/
noncomputable def glAsymp (r : ℕ) (P : ℝ → ℝ) (L : ℝ) (g : GL (Fin 2) ℤ) : ℝ :=
  let a : ℤ := (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0
  let c : ℤ := (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  if c = 0 then L else (c : ℝ) ^ (2 * r) * P ((a : ℝ) / (c : ℝ))

theorem glAsymp_def (r : ℕ) (P : ℝ → ℝ) (L : ℝ) (g : GL (Fin 2) ℤ) :
    glAsymp r P L g =
      let a : ℤ := (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0
      let c : ℤ := (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0
      if c = 0 then L else (c : ℝ) ^ (2 * r) * P ((a : ℝ) / (c : ℝ)) := by rfl

private lemma glAsymp_scalar (r : ℕ) (P : ℝ → ℝ) (L : ℝ) (g : GL (Fin 2) ℤ) (u : ℤˣ) :
    glAsymp r P L (g * Matrix.GeneralLinearGroup.scalar (Fin 2) u) = glAsymp r P L g := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · have hc : ∀ i j : Fin 2,
        ((g * Matrix.GeneralLinearGroup.scalar (Fin 2) (-1) : GL (Fin 2) ℤ) :
          Matrix (Fin 2) (Fin 2) ℤ) i j =
          -((g : Matrix (Fin 2) (Fin 2) ℤ) i j) := by
      intro i j
      simp [Matrix.GeneralLinearGroup.coe_scalar]
    simp only [glAsymp, hc, neg_eq_zero, Int.cast_neg]
    split_ifs with h
    · rfl
    · rw [neg_div_neg_eq, pow_mul (-_), neg_sq, ← pow_mul]

/-- Asymptotic coefficient `lim_{x → ±∞} P^γ(x) / x^{2r}` for `γ ∈ PGL₂(ℤ)`. -/
noncomputable def pglAsymp (r : ℕ) (P : ℝ → ℝ) (L : ℝ) (γ : PGL2Z) : ℝ :=
  Quotient.liftOn γ (glAsymp r P L) fun g₁ g₂ h ↦ by
    have hmk : Matrix.ProjGenLinGroup.mk g₁ = Matrix.ProjGenLinGroup.mk g₂ :=
      Quotient.sound h
    obtain ⟨u, rfl⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hmk
    exact (glAsymp_scalar r P L g₁ u).symm

@[simp]
theorem pglAsymp_mk (r : ℕ) (P : ℝ → ℝ) (L : ℝ) (g : GL (Fin 2) ℤ) :
    pglAsymp r P L (Matrix.ProjGenLinGroup.mk g) = glAsymp r P L g := by rfl

@[simp]
theorem pglAsymp_one (r : ℕ) (P : ℝ → ℝ) (L : ℝ) :
    pglAsymp r P L 1 = L := by
  rw [← Matrix.ProjGenLinGroup.mk_one, pglAsymp_mk]
  simp [glAsymp]

theorem pglAsymp_smul_fun (r : ℕ) (P : ℝ → ℝ) (L s : ℝ) (γ : PGL2Z) :
    pglAsymp r (fun t ↦ s * P t) (s * L) γ = s * pglAsymp r P L γ := by
  induction γ using Matrix.ProjGenLinGroup.induction_on with | mk g =>
  simp only [pglAsymp_mk, glAsymp]
  split_ifs <;> ring

theorem pglAsymp_ne_zero {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) (γ : PGL2Z) :
    pglAsymp r P hP.asympLimit γ ≠ 0 := by
  induction γ using Matrix.ProjGenLinGroup.induction_on with | mk g =>
  simp only [pglAsymp_mk, glAsymp]
  split_ifs with hc
  · exact hP.asympLimit_neg.ne
  · have hc0 : ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
    have hne : P (((((g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ℚ) /
        ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ℚ)) ≠ 0 :=
      hP.ne_zero_of_rat _
    push_cast at hne
    exact mul_ne_zero (pow_ne_zero _ hc0) hne

/-- Continuity of `P^γ` on all of `ℝ` whenever `P` is continuous and `P(x)/x^{2r} → L` as
`x → ±∞`. -/
theorem continuous_pglAction_of_tendsto (r : ℕ) {P : ℝ → ℝ} {L : ℝ}
    (hcontP : Continuous P)
    (hTop : Tendsto (fun x ↦ P x / x ^ (2 * r)) atTop (𝓝 L))
    (hBot : Tendsto (fun x ↦ P x / x ^ (2 * r)) atBot (𝓝 L))
    (γ : PGL2Z) :
    Continuous (pglAction r P L γ) := by
  induction γ using Matrix.ProjGenLinGroup.induction_on with | mk g =>
  rw [continuous_iff_continuousAt]
  intro x₀
  set a : ℝ := (((g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ℝ)
  set b : ℝ := (((g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℤ) : ℝ)
  set c : ℝ := (((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ℝ)
  set d : ℝ := (((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ℝ)
  have hfn : pglAction r P L (Matrix.ProjGenLinGroup.mk g) =
      fun x ↦ if c * x + d = 0 then L / c ^ (2 * r)
        else (c * x + d) ^ (2 * r) * P ((a * x + b) / (c * x + d)) := by
    funext x; rw [pglAction_mk, glAction_def]
  rw [hfn]
  by_cases hden : c * x₀ + d = 0
  · have hc0 : c ≠ 0 := by
      intro hc
      have hd : d = 0 := by rw [hc, zero_mul, zero_add] at hden; exact hden
      have hsq := gl_det_sq g
      have hcZ : (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := Int.cast_eq_zero.mp hc
      have hdZ : (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 0 := Int.cast_eq_zero.mp hd
      simp [hcZ, hdZ] at hsq
    have hdet : (a * d - b * c) ^ 2 = 1 := by
      simp only [a, b, c, d]
      exact_mod_cast gl_det_sq g
    have hnum_eq : c * (a * x₀ + b) = b * c - a * d := by
      have : c * x₀ = -d := by linarith
      calc c * (a * x₀ + b) = a * (c * x₀) + b * c := by ring
        _ = a * (-d) + b * c := by rw [this]
        _ = b * c - a * d := by ring
    have hnum_sq : (a * x₀ + b) ^ 2 = 1 / c ^ 2 := by
      have h1 : (c * (a * x₀ + b)) ^ 2 = 1 := by
        rw [hnum_eq]
        linarith [show (b * c - a * d) ^ 2 = (a * d - b * c) ^ 2 by ring]
      field_simp [hc0]
      linarith
    have hnum_ne : a * x₀ + b ≠ 0 := by
      intro hz
      rw [hz, zero_pow two_ne_zero] at hnum_sq
      exact one_div_ne_zero (pow_ne_zero 2 hc0) hnum_sq.symm
    have hnum_pow : (a * x₀ + b) ^ (2 * r) = 1 / c ^ (2 * r) := by
      rw [pow_mul, hnum_sq, one_div_pow, ← pow_mul]
    have htend : Tendsto (fun x ↦ (a * x + b) ^ (2 * r) * (P ((a * x + b) / (c * x + d)) /
        ((a * x + b) / (c * x + d)) ^ (2 * r))) (𝓝[≠] x₀)
        (𝓝 (L / c ^ (2 * r))) := by
      have h1 : Tendsto (fun x ↦ (a * x + b) ^ (2 * r)) (𝓝[≠] x₀) (𝓝 (1 / c ^ (2 * r))) := by
        rw [← hnum_pow]
        exact (((continuous_const.mul continuous_id).add continuous_const).pow
          (2 * r)).continuousAt.continuousWithinAt
      have h2 : Tendsto (fun x ↦ P ((a * x + b) / (c * x + d)) /
          ((a * x + b) / (c * x + d)) ^ (2 * r)) (𝓝[≠] x₀) (𝓝 L) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp hTop) ε hε
        obtain ⟨M₂, hM₂⟩ := eventually_atBot.mp (hBot (Metric.ball_mem_nhds L hε))
        set M : ℝ := max (max M₁ (-M₂)) 1
        have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        have hinv_tend : Tendsto (fun x ↦ (c * x + d) / (a * x + b)) (𝓝[≠] x₀) (𝓝 0) := by
          have hcont : ContinuousAt (fun x ↦ (c * x + d) / (a * x + b)) x₀ :=
            ((continuous_const.mul continuous_id).add continuous_const).continuousAt.div
              ((continuous_const.mul continuous_id).add continuous_const).continuousAt hnum_ne
          have hlim0 : Tendsto (fun x ↦ (c * x + d) / (a * x + b)) (𝓝 x₀) (𝓝 0) := by
            simpa [hden] using hcont.tendsto
          exact hlim0.mono_left nhdsWithin_le_nhds
        have hsmall : ∀ᶠ x in 𝓝[≠] x₀, |(c * x + d) / (a * x + b)| < M⁻¹ :=
          ((Metric.tendsto_nhds.mp hinv_tend) M⁻¹ (inv_pos.mpr hM_pos)).mono fun x hx ↦ by
            simpa only [Real.dist_eq, sub_zero] using hx
        have hcx_ne : ∀ᶠ x in 𝓝[≠] x₀, c * x + d ≠ 0 := by
          filter_upwards [self_mem_nhdsWithin] with x hx
          intro hzero
          exact hx (mul_left_cancel₀ hc0 (by linarith))
        have hax_ne : ∀ᶠ x in 𝓝[≠] x₀, a * x + b ≠ 0 := by
          have : ContinuousAt (fun x ↦ a * x + b) x₀ :=
            ((continuous_const.mul continuous_id).add continuous_const).continuousAt
          exact (this.eventually_ne hnum_ne).filter_mono nhdsWithin_le_nhds
        filter_upwards [hsmall, hcx_ne, hax_ne] with x hs hcx hax
        have hlt : M < |(a * x + b) / (c * x + d)| := by
          have hpos : 0 < |(c * x + d) / (a * x + b)| :=
            abs_pos.mpr (div_ne_zero hcx hax)
          have := one_div_lt_one_div_of_lt hpos hs
          rw [one_div, inv_inv, abs_div, one_div, inv_div, ← abs_div] at this
          exact this
        rcases le_or_gt 0 ((a * x + b) / (c * x + d)) with hnonneg | hneg
        · rw [abs_of_nonneg hnonneg] at hlt
          exact hM₁ _ (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hlt.le))
        · rw [abs_of_neg hneg] at hlt
          have hM₂_le : -M₂ ≤ M := le_trans (le_max_right M₁ (-M₂)) (le_max_left _ _)
          exact hM₂ _ (by linarith)
      simpa [mul_comm, div_eq_mul_inv] using h1.mul h2
    have heq : (fun x ↦ if c * x + d = 0 then L / c ^ (2 * r)
        else (c * x + d) ^ (2 * r) * P ((a * x + b) / (c * x + d))) =ᶠ[𝓝[≠] x₀]
        (fun x ↦ (a * x + b) ^ (2 * r) * (P ((a * x + b) / (c * x + d)) /
          ((a * x + b) / (c * x + d)) ^ (2 * r))) := by
      have hcx_ne : ∀ᶠ x in 𝓝[≠] x₀, c * x + d ≠ 0 := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        intro hzero; exact hx (mul_left_cancel₀ hc0 (by linarith))
      have hax_ne : ∀ᶠ x in 𝓝[≠] x₀, a * x + b ≠ 0 := by
        have : ContinuousAt (fun x ↦ a * x + b) x₀ :=
          ((continuous_const.mul continuous_id).add continuous_const).continuousAt
        exact (this.eventually_ne hnum_ne).filter_mono nhdsWithin_le_nhds
      filter_upwards [hcx_ne, hax_ne] with x hcx hax
      simp only [hcx, ↓reduceIte, div_pow, div_div_eq_mul_div]
      rw [← mul_div_assoc, mul_comm ((a * x + b) ^ (2 * r)),
        mul_div_cancel_right₀ _ (pow_ne_zero _ hax), mul_comm]
    have hlim : Tendsto (fun x ↦ if c * x + d = 0 then L / c ^ (2 * r)
        else (c * x + d) ^ (2 * r) * P ((a * x + b) / (c * x + d))) (𝓝[≠] x₀)
        (𝓝 (L / c ^ (2 * r))) := htend.congr' heq.symm
    rw [ContinuousAt, Filter.tendsto_def]
    intro s hs
    simp only [hden, ↓reduceIte] at hs
    have h1 : ∀ᶠ x in 𝓝[≠] x₀,
        (if c * x + d = 0 then L / c ^ (2 * r)
          else (c * x + d) ^ (2 * r) * P ((a * x + b) / (c * x + d))) ∈ s :=
      hlim hs
    rw [eventually_nhdsWithin_iff] at h1
    filter_upwards [h1] with x hx
    by_cases hxx₀ : x = x₀
    · subst hxx₀; simpa [hden] using mem_of_mem_nhds hs
    · exact hx hxx₀
  · have hnear : ∀ᶠ x in 𝓝 x₀, c * x + d ≠ 0 :=
      (((continuous_const.mul continuous_id).add continuous_const).continuousAt.eventually_ne
        hden)
    have hcont : ContinuousAt
        (fun x ↦ (c * x + d) ^ (2 * r) * P ((a * x + b) / (c * x + d))) x₀ := by
      refine (((continuous_const.mul continuous_id).add continuous_const).pow
        (2 * r)).continuousAt.mul ?_
      exact hcontP.continuousAt.comp
        ((((continuous_const.mul continuous_id).add continuous_const).continuousAt.div
          ((continuous_const.mul continuous_id).add continuous_const).continuousAt hden))
    exact hcont.congr_of_eventuallyEq (by filter_upwards [hnear] with x hx; simp [hx])

/-- Continuity of `P^γ` on all of `ℝ`, including at a pole. -/
theorem continuous_pglAction {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) (γ : PGL2Z) :
    Continuous (pglAction r P hP.asympLimit γ) :=
  continuous_pglAction_of_tendsto r hP.continuous hP.tendsto_div_pow_atTop
    hP.tendsto_div_pow_atBot γ

end Papers.arxiv_2609_24469
