module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Parrochia, "Descartes' Circle
   Theorem, Princess Elizabeth, and Spinors", arXiv:2609.22388 (v2),
   https://arxiv.org/abs/2609.22388. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.DescartesCircle.Basic
public import PaperLib.Geometry.Euclidean.DescartesCircle.Flower
public import PaperLib.NumberTheory.Modular.FordCircle

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic

/-!
# Ford Circles, Cartan Spinors, Kocik Tangency Spinors, and Mathews--Zymaris $n$-Flowers

This module formalizes Footnote 8 of Section 4 and Sections 5.2 and 5.3 of Daniel Parrochia's
*"Descartes' Circle Theorem, Princess Elizabeth, and Spinors"* (`arXiv:2609.22388v2`) under
standard Lean axioms:

1. **Ford circles and Gaussian-integer spinors** (Section 4, Footnote 8):
   - `Papers.«arxiv-2609.22388».fordCircle` (wrapping `ModularGroup.fordCenter` and
     `ModularGroup.fordRadius`) and `Papers.«arxiv-2609.22388».parrochia_fordCircle_properties`:
     real-axis tangency, equal size for equal denominators, Farey-neighbor external tangency
     criterion `(p₁ * q₂ - p₂ * q₁)^2 = 1`, and Gaussian-integer Kocik tangency spinors
     `(q₁ + q₂) + i (q₁ - q₂)`.

2. **Cartan two-component spinors and isotropic vectors in $\mathbb{C}^3$** (Section 5.2):
   - `Papers.«arxiv-2609.22388».cartan_orthogonal_vectors_isotropic`: orthogonal equal-norm
     vectors `X₁, X₂ ∈ ℝ³` induce an isotropic complex vector `X₁ + Complex.I * X₂ ∈ ℂ³` (Eq. (7)).
   - `Papers.«arxiv-2609.22388».cartanIsotropicVec`: Cartan spinor parameterization
     $(x, y, z) = (\psi^2 - \phi^2, i(\psi^2 + \phi^2), \varepsilon \cdot 2\psi\phi)$ with
     $\varepsilon = \pm 1$.
   - `Papers.«arxiv-2609.22388».cartan_linear_relations`,
     `Papers.«arxiv-2609.22388».cartan_vector_isotropic`, and
     `Papers.«arxiv-2609.22388».cartan_isotropic_iff_exists_spinor`: exact equivalence between
     isotropy $x^2 + y^2 + z^2 = 0$ and the two-component spinor parameterization.
   - `Papers.«arxiv-2609.22388».cartan_printed_sign_counterexample`: counterexample establishing
     that the printed formula $y_{\mathrm{print}} = i(\psi^2 - \phi^2)$ in Eq. (8) violates isotropy
     at $\psi = \phi = 1$.

3. **Kocik tangency spinors and Parrochia's Spinor Theorem** (Section 5.2):
   - `Papers.«arxiv-2609.22388».parrochia_rot_div_spinors`: simultaneous curl-free
     ($u_{01} + u_{12} + u_{20} = 0$) and divergence-free ($u_{03} + u_{13} + u_{23} = 0$)
     tangency spinor configuration for any four mutually externally tangent circles.
   - `Papers.«arxiv-2609.22388».parrochia_theorem_div_implies_descartes`,
     `Papers.«arxiv-2609.22388».parrochia_spinor_descartes`,
     `Papers.«arxiv-2609.22388».parrochia_kocik_scalar_product_repaired`,
     `Papers.«arxiv-2609.22388».parrochia_kocik_proof_printed_counterexample`, and
     `Papers.«arxiv-2609.22388».descartesWitnessCircles_spinors`: Parrochia's theorem deriving
     Descartes' circle theorem from divergence-free tangency spinors, exact `complexDot` and
     `complexCross` identities on Figure 7, counterexample to the printed squaring in
     `4*(A*B + B*C + C*A)^2 = (D - A - B - C)^2`, and a concrete 6-spinor witness on
     `EuclideanGeometry.descartesWitnessCircles`.

4. **Mathews--Zymaris $n$-flowers and generalized curvature polynomials** (Section 5.3):
   - `Papers.«arxiv-2609.22388».parrochia_nFlower_odd` and
     `Papers.«arxiv-2609.22388».parrochia_nFlower_even`: odd-$n$ and even-$n$ general flower
     curvature theorems in both complex product and elementary symmetric subset-sum forms.
   - `Papers.«arxiv-2609.22388».parrochia_eq12_cubed_curvature_counterexample`,
     `Papers.«arxiv-2609.22388».parrochia_eq14_odd_printed_counterexample`,
     `Papers.«arxiv-2609.22388».parrochia_eq15_even_printed_counterexample`, and
     `Papers.«arxiv-2609.22388».parrochia_nFlower_odd_printed_counterexample`: concrete
     counterexamples on `EuclideanGeometry.gaussianThreeFlower` and
     `EuclideanGeometry.rationalFourFlower` to the printed displays in Equations (12), (14), (15),
     and (16).
   - `Papers.«arxiv-2609.22388».parrochia_nFlower_three` and
     `Papers.«arxiv-2609.22388».parrochia_four_flower_quartic`: $n = 3$ reduction to Descartes'
     circle theorem and exact algebraic verification of Parrochia's expanded quartic polynomial
     for $4$-flowers, instantiated on `EuclideanGeometry.rationalFourFlower`.

## Source correspondence

- `Appolonius.tex` (`arXiv:2609.22388v2`), Section 4 Footnote 8
  (line 392), Section 5.2 (lines 494--604, `\label{fig: circle22}`, `\label{fig: circle33}`), and
  Section 5.3 (lines 605--664).
-/

@[expose] public section

namespace Papers.arxiv_2609_22388

open EuclideanGeometry

/-- **Ford Circle** associated to a fraction `p / q` (`p : ℤ`, `q : ℕ`): the Euclidean circle in
`ℂ` with center `ModularGroup.fordCenter p q` (`p / q + i / (2 * q^2)`) and radius
`ModularGroup.fordRadius q` (`1 / (2 * q^2)`). -/
noncomputable def fordCircle (p : ℤ) (q : ℕ) : Sphere ℂ :=
  ⟨ModularGroup.fordCenter p q, ModularGroup.fordRadius q⟩

lemma fordCircle_def (p : ℤ) (q : ℕ) :
    fordCircle p q = ⟨ModularGroup.fordCenter p q, ModularGroup.fordRadius q⟩ :=
  rfl

/-- **Ford Circles and Gaussian-Integer Tangency Spinors**:
1. Every Ford circle `fordCircle p q` (`0 < q`) is tangent to the real axis (`center.im = radius`)
   with strictly positive radius `1 / (2 * q^2)`;
2. Fractions with the same denominator have Ford circles of equal radius;
3. Two Ford circles `fordCircle p₁ q₁` and `fordCircle p₂ q₂` (`0 < q₁`, `0 < q₂`) are externally
   tangent if and only if `(p₁ * q₂ - p₂ * q₁)^2 = 1` (Farey neighbors);
4. Whenever `p₂ * q₁ - p₁ * q₂ = 1`, the Gaussian integer `(q₁ + q₂) + i * (q₁ - q₂)` is a Kocik
   tangency spinor for `(fordCircle p₁ q₁, fordCircle p₂ q₂)`. -/
theorem parrochia_fordCircle_properties (p₁ p₂ : ℤ) {q₁ q₂ : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    (0 < (fordCircle p₁ q₁).radius ∧ (fordCircle p₁ q₁).center.im = (fordCircle p₁ q₁).radius) ∧
    (fordCircle p₁ q₁).radius = (fordCircle p₂ q₁).radius ∧
    ((fordCircle p₁ q₁).IsExtTangent (fordCircle p₂ q₂) ↔
      (p₁ * (q₂ : ℤ) - p₂ * (q₁ : ℤ)) ^ 2 = 1) ∧
    (p₂ * (q₁ : ℤ) - p₁ * (q₂ : ℤ) = 1 →
      IsTangencySpinor (fordCircle p₁ q₁) (fordCircle p₂ q₂)
        (((q₁ : ℂ) + (q₂ : ℂ)) + Complex.I * ((q₁ : ℂ) - (q₂ : ℂ)))) := by
  have hq₁R : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁
  have hq₂R : (0 : ℝ) < (q₂ : ℝ) := Nat.cast_pos.mpr hq₂
  have hq₁0 : (q₁ : ℝ) ≠ 0 := hq₁R.ne'
  have hq₂0 : (q₂ : ℝ) ≠ 0 := hq₂R.ne'
  have hq₁C : (q₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq₁.ne'
  have hq₂C : (q₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq₂.ne'
  have hrad : ∀ (p : ℤ) (q : ℕ), (fordCircle p q).radius = 1 / (2 * (q : ℝ) ^ 2) := fun p q ↦ by
    dsimp only [fordCircle]; rw [ModularGroup.fordRadius_def]; push_cast; rfl
  have hcenterC : ∀ (p : ℤ) (q : ℕ), (fordCircle p q).center =
      (p : ℂ) / (q : ℂ) + Complex.I / (2 * (q : ℂ) ^ 2) := fun p q ↦ by
    dsimp only [fordCircle]; rw [ModularGroup.fordCenter_def]; push_cast; rfl
  have hcenter : ∀ (p : ℤ) (q : ℕ), (fordCircle p q).center =
      (((p : ℝ) / (q : ℝ) : ℝ) : ℂ) + (((1 / (2 * (q : ℝ) ^ 2) : ℝ) : ℂ) * Complex.I) :=
    fun p q ↦ by rw [hcenterC]; push_cast; ring
  have him : ∀ (p : ℤ) (q : ℕ), (fordCircle p q).center.im = 1 / (2 * (q : ℝ) ^ 2) := fun p q ↦ by
    rw [hcenter]; simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
  have hre : ∀ (p : ℤ) (q : ℕ), (fordCircle p q).center.re = (p : ℝ) / (q : ℝ) := fun p q ↦ by
    rw [hcenter]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  refine ⟨⟨by rw [hrad]; positivity, by rw [him, hrad]⟩, rfl, ?_, ?_⟩
  · rw [Sphere.isExtTangent_iff_dist_center]
    have hr1 : 0 ≤ (fordCircle p₁ q₁).radius := by rw [hrad]; positivity
    have hr2 : 0 ≤ (fordCircle p₂ q₂).radius := by rw [hrad]; positivity
    have hdist_iff : dist (fordCircle p₁ q₁).center (fordCircle p₂ q₂).center =
          (fordCircle p₁ q₁).radius + (fordCircle p₂ q₂).radius ↔
        dist (fordCircle p₁ q₁).center (fordCircle p₂ q₂).center ^ 2 =
          ((fordCircle p₁ q₁).radius + (fordCircle p₂ q₂).radius) ^ 2 :=
      (sq_eq_sq₀ dist_nonneg (add_nonneg hr1 hr2)).symm
    rw [and_iff_left ⟨hr1, hr2⟩, hdist_iff, Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, hre, hre, him, him, hrad, hrad]
    have hstep1 :
        (((p₁ : ℝ) / (q₁ : ℝ) - (p₂ : ℝ) / (q₂ : ℝ)) *
            ((p₁ : ℝ) / (q₁ : ℝ) - (p₂ : ℝ) / (q₂ : ℝ)) +
          (1 / (2 * (q₁ : ℝ) ^ 2) - 1 / (2 * (q₂ : ℝ) ^ 2)) *
            (1 / (2 * (q₁ : ℝ) ^ 2) - 1 / (2 * (q₂ : ℝ) ^ 2)) =
          (1 / (2 * (q₁ : ℝ) ^ 2) + 1 / (2 * (q₂ : ℝ) ^ 2)) ^ 2) ↔
        ((p₁ : ℝ) * (q₂ : ℝ) - (p₂ : ℝ) * (q₁ : ℝ)) ^ 2 = 1 := by
      have hq_pos : 0 < ((q₁ : ℝ) * (q₂ : ℝ)) ^ 2 := by positivity
      have hid : ∀ x r₁ r₂ : ℝ,
          (x * x + (r₁ - r₂) * (r₁ - r₂) = (r₁ + r₂) ^ 2) ↔ x ^ 2 = 4 * r₁ * r₂ :=
        fun x r₁ r₂ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      rw [hid]
      have hfrac1 : ((p₁ : ℝ) / (q₁ : ℝ) - (p₂ : ℝ) / (q₂ : ℝ)) ^ 2 =
          ((p₁ : ℝ) * (q₂ : ℝ) - (p₂ : ℝ) * (q₁ : ℝ)) ^ 2 / ((q₁ : ℝ) * (q₂ : ℝ)) ^ 2 := by
        field_simp [hq₁0, hq₂0]
      have hfrac2 : 4 * (1 / (2 * (q₁ : ℝ) ^ 2)) * (1 / (2 * (q₂ : ℝ) ^ 2)) =
          1 / ((q₁ : ℝ) * (q₂ : ℝ)) ^ 2 := by
        field_simp [hq₁0, hq₂0]; ring
      rw [hfrac1, hfrac2, div_left_inj₀ hq_pos.ne']
    rw [hstep1]
    exact_mod_cast Iff.rfl
  · intro hfarey
    have hfareyC : (p₂ : ℂ) * (q₁ : ℂ) - (p₁ : ℂ) * (q₂ : ℂ) = 1 := by exact_mod_cast hfarey
    rw [isTangencySpinor_iff]
    have hnum : (fordCircle p₂ q₂).center - (fordCircle p₁ q₁).center =
        (2 * (q₁ : ℂ) * (q₂ : ℂ) + Complex.I * ((q₁ : ℂ) ^ 2 - (q₂ : ℂ) ^ 2)) /
          (2 * (q₁ : ℂ) ^ 2 * (q₂ : ℂ) ^ 2) := by
      rw [hcenterC, hcenterC]
      field_simp [hq₁C, hq₂C]
      linear_combination 2 * (q₁ : ℂ) * (q₂ : ℂ) * hfareyC
    have hden : (((fordCircle p₁ q₁).radius * (fordCircle p₂ q₂).radius : ℝ) : ℂ) =
        1 / (4 * (q₁ : ℂ) ^ 2 * (q₂ : ℂ) ^ 2) := by
      rw [hrad, hrad]
      push_cast
      field_simp [hq₁C, hq₂C]
      ring
    rw [hnum, hden]
    have hdiv_eq :
        (2 * (q₁ : ℂ) * (q₂ : ℂ) + Complex.I * ((q₁ : ℂ) ^ 2 - (q₂ : ℂ) ^ 2)) /
          (2 * (q₁ : ℂ) ^ 2 * (q₂ : ℂ) ^ 2) / (1 / (4 * (q₁ : ℂ) ^ 2 * (q₂ : ℂ) ^ 2)) =
        4 * (q₁ : ℂ) * (q₂ : ℂ) + 2 * Complex.I * ((q₁ : ℂ) ^ 2 - (q₂ : ℂ) ^ 2) := by
      field_simp [hq₁C, hq₂C]
      ring
    rw [hdiv_eq]
    linear_combination ((q₁ : ℂ) - (q₂ : ℂ)) ^ 2 * Complex.I_sq

private lemma exists_complex_sq_eq (w : ℂ) : ∃ s : ℂ, s ^ 2 = w := by
  by_cases hw : w = 0
  · exact ⟨0, by simp [hw]⟩
  · refine ⟨Complex.exp (Complex.log w / 2), ?_⟩
    rw [← Complex.exp_nat_mul]
    simpa using (congrArg Complex.exp (by ring : (2 : ℂ) * (Complex.log w / 2) =
      Complex.log w)).trans (Complex.exp_log hw)

/-- Any two orthogonal vectors `X₁, X₂ : Fin 3 → ℝ` of equal Euclidean norm define an isotropic
complex vector `Z j = (X₁ j : ℂ) + Complex.I * (X₂ j : ℂ)` satisfying `Z 0^2 + Z 1^2 + Z 2^2 = 0`.
-/
theorem cartan_orthogonal_vectors_isotropic (X₁ X₂ : Fin 3 → ℝ)
    (hnorm : X₁ 0 ^ 2 + X₁ 1 ^ 2 + X₁ 2 ^ 2 = X₂ 0 ^ 2 + X₂ 1 ^ 2 + X₂ 2 ^ 2)
    (horth : X₁ 0 * X₂ 0 + X₁ 1 * X₂ 1 + X₁ 2 * X₂ 2 = 0) :
    let Z : Fin 3 → ℂ := fun j ↦ (X₁ j : ℂ) + Complex.I * (X₂ j : ℂ)
    Z 0 ^ 2 + Z 1 ^ 2 + Z 2 ^ 2 = 0 := by
  intro Z
  apply Complex.ext
  · norm_num [Z, sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    linarith
  · norm_num [Z, sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    linarith

/-- Cartan two-component spinor map `(ψ, φ) ↦ (x, y, z) ∈ ℂ³` with sign choice `ε = ±1`:
`x = ψ^2 - φ^2`, `y = Complex.I * (ψ^2 + φ^2)`, `z = ε * (2 * ψ * φ)`. -/
def cartanIsotropicVec (ψ φ ε : ℂ) : ℂ × ℂ × ℂ :=
  (ψ ^ 2 - φ ^ 2, Complex.I * (ψ ^ 2 + φ ^ 2), ε * (2 * ψ * φ))

lemma cartanIsotropicVec_def (ψ φ ε : ℂ) :
    cartanIsotropicVec ψ φ ε =
      (ψ ^ 2 - φ ^ 2, Complex.I * (ψ ^ 2 + φ ^ 2), ε * (2 * ψ * φ)) :=
  rfl

/-- Linear Cartan relations `x + Complex.I * y = -2 * φ ^ 2` and
`x - Complex.I * y = 2 * ψ ^ 2` for `(x, y, z) = cartanIsotropicVec ψ φ ε`. -/
theorem cartan_linear_relations (ψ φ ε : ℂ) :
    let (x, y, _) := cartanIsotropicVec ψ φ ε
    x + Complex.I * y = -2 * φ ^ 2 ∧ x - Complex.I * y = 2 * ψ ^ 2 := by
  dsimp only [cartanIsotropicVec]
  refine ⟨?_, ?_⟩
  · linear_combination (ψ ^ 2 + φ ^ 2) * Complex.I_sq
  · linear_combination -(ψ ^ 2 + φ ^ 2) * Complex.I_sq

/-- **Cartan Isotropy Theorem**: for any spinor pair `(ψ, φ) ∈ ℂ²` and sign `ε = 1 ∨ ε = -1`,
the vector `(x, y, z) = cartanIsotropicVec ψ φ ε` is null (`x^2 + y^2 + z^2 = 0`). -/
theorem cartan_vector_isotropic (ψ φ ε : ℂ) (hε : ε = 1 ∨ ε = -1) :
    let (x, y, z) := cartanIsotropicVec ψ φ ε
    x ^ 2 + y ^ 2 + z ^ 2 = 0 := by
  dsimp only [cartanIsotropicVec]
  rcases hε with rfl | rfl <;>
    linear_combination (ψ ^ 2 + φ ^ 2) ^ 2 * Complex.I_sq

/-- **Cartan Null-Cone Parameterization Equivalence**: a vector `(x, y, z) ∈ ℂ³` is isotropic
(`x^2 + y^2 + z^2 = 0`) if and only if there exists a two-component spinor `(ψ, φ) ∈ ℂ²` such that
`cartanIsotropicVec ψ φ (-1) = (x, y, z)` (`x = ψ^2 - φ^2`, `y = i * (ψ^2 + φ^2)`,
`z = -2 * ψ * φ`). -/
theorem cartan_isotropic_iff_exists_spinor (x y z : ℂ) :
    x ^ 2 + y ^ 2 + z ^ 2 = 0 ↔ ∃ ψ φ : ℂ, cartanIsotropicVec ψ φ (-1) = (x, y, z) := by
  constructor
  · intro hiso
    obtain ⟨ψ₀, hψ⟩ := exists_complex_sq_eq ((x - Complex.I * y) / 2)
    obtain ⟨φ₀, hφ⟩ := exists_complex_sq_eq (-(x + Complex.I * y) / 2)
    have hx : ψ₀ ^ 2 - φ₀ ^ 2 = x := by
      rw [hψ, hφ]; ring
    have hy : Complex.I * (ψ₀ ^ 2 + φ₀ ^ 2) = y := by
      rw [hψ, hφ]
      linear_combination -y * Complex.I_sq
    have hz_sq : ((-2 : ℂ) * ψ₀ * φ₀) ^ 2 = z ^ 2 := by
      calc ((-2 : ℂ) * ψ₀ * φ₀) ^ 2 = 4 * ψ₀ ^ 2 * φ₀ ^ 2 := by ring
        _ = 4 * ((x - Complex.I * y) / 2) * (-(x + Complex.I * y) / 2) := by rw [hψ, hφ]
        _ = z ^ 2 := by linear_combination -hiso + y ^ 2 * Complex.I_sq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz_sq with hz | hz
    · exact ⟨ψ₀, φ₀, by rw [cartanIsotropicVec_def, hx, hy]; congr 2; linear_combination hz⟩
    · refine ⟨ψ₀, -φ₀, ?_⟩
      rw [cartanIsotropicVec_def, neg_sq, hx, hy]
      congr 2
      linear_combination -hz
  · rintro ⟨ψ, φ, hvec⟩
    have hv := cartan_vector_isotropic ψ φ (-1) (Or.inr rfl)
    rw [hvec] at hv
    exact hv

/-- Counterexample showing that the printed formula `y = Complex.I * (ψ ^ 2 - φ ^ 2)` does not
produce an isotropic vector when `ψ = 1`, `φ = 1`, `ε = 1` (since `x = 0`, `y = 0`, `z = 2` gives
`x^2 + y^2 + z^2 = 4 ≠ 0`). -/
theorem cartan_printed_sign_counterexample :
    let ψ : ℂ := 1
    let φ : ℂ := 1
    let x := ψ ^ 2 - φ ^ 2
    let y_printed := Complex.I * (ψ ^ 2 - φ ^ 2)
    let z := 2 * ψ * φ
    x ^ 2 + y_printed ^ 2 + z ^ 2 ≠ 0 := by
  norm_num

/-- **Kocik Simultaneous Curl-Free and Divergence-Free Tangency Spinors**: for any four mutually
externally tangent circles `c : Fin 4 → Sphere ℂ` with positive radii, there exist tangency
spinors satisfying `u₀₁ + u₁₂ + u₂₀ = 0` (`rot u = 0`) and `u₀₃ + u₁₃ + u₂₃ = 0` (`div u = 0`).
-/
theorem parrochia_rot_div_spinors (c : Fin 4 → Sphere ℂ)
    (hr : ∀ j, 0 < (c j).radius)
    (htan : ∀ j k, j ≠ k → (c j).IsExtTangent (c k)) :
    ∃ u₀₁ u₁₂ u₂₀ u₀₃ u₁₃ u₂₃ : ℂ,
      IsTangencySpinor (c 0) (c 1) u₀₁ ∧ IsTangencySpinor (c 1) (c 2) u₁₂ ∧
      IsTangencySpinor (c 2) (c 0) u₂₀ ∧ IsTangencySpinor (c 0) (c 3) u₀₃ ∧
      IsTangencySpinor (c 1) (c 3) u₁₃ ∧ IsTangencySpinor (c 2) (c 3) u₂₃ ∧
      u₀₁ + u₁₂ + u₂₀ = 0 ∧ u₀₃ + u₁₃ + u₂₃ = 0 :=
  exists_coherent_tangencySpinors c hr htan

/-- **Parrochia's Spinor Theorem**: if tangency spinors `u₀₃, u₁₃, u₂₃` from three outer
mutually externally tangent circles to a fourth mutually externally tangent circle satisfy the
divergence-free condition `u₀₃ + u₁₃ + u₂₃ = 0`, then the four curvatures satisfy Descartes'
circle theorem. -/
theorem parrochia_theorem_div_implies_descartes (c : Fin 4 → Sphere ℂ)
    (hr : ∀ j, 0 < (c j).radius)
    (htan : ∀ j k, j ≠ k → (c j).IsExtTangent (c k))
    {u₀₃ u₁₃ u₂₃ : ℂ}
    (hu₀₃ : IsTangencySpinor (c 0) (c 3) u₀₃)
    (hu₁₃ : IsTangencySpinor (c 1) (c 3) u₁₃)
    (hu₂₃ : IsTangencySpinor (c 2) (c 3) u₂₃)
    (hdiv : u₀₃ + u₁₃ + u₂₃ = 0) :
    ((c 0).radius⁻¹ + (c 1).radius⁻¹ + (c 2).radius⁻¹ + (c 3).radius⁻¹) ^ 2 =
      2 * ((c 0).radius⁻¹ ^ 2 + (c 1).radius⁻¹ ^ 2 + (c 2).radius⁻¹ ^ 2 + (c 3).radius⁻¹ ^ 2) :=
  descartes_of_tangencySpinor_div_zero (hr 0) (hr 1) (hr 2) (hr 3)
    (htan 0 1 (by decide)) (htan 0 3 (by decide))
    (htan 1 2 (by decide)) (htan 1 3 (by decide)) (htan 2 3 (by decide))
    hu₀₃ hu₁₃ hu₂₃ hdiv

/-- **Kocik Spinor Inner-Product and Cross-Product Identities**: for four mutually externally
tangent circles `A = c 0, B = c 1, C = c 2, D = c 3` with curvatures `κ_A, κ_B, κ_C, κ_D` and
divergence-free tangency spinors `a = u₀₂` (between `A` and `C`), `b = u₁₂` (between `B` and `C`),
and `d = -u₃₂` (between `D` and `C`, so `a + b = d` and `u₀₂ + u₁₂ + u₃₂ = 0`):
1. `2 * complexDot a b = κ_D - κ_A - κ_B - κ_C`;
2. `complexCross a b ^ 2 = κ_C ^ 2`;
3. `complexDot a b ^ 2 = κ_A * κ_B + κ_B * κ_C + κ_C * κ_A`;
4. `4 * (κ_A * κ_B + κ_B * κ_C + κ_C * κ_A) = (κ_D - κ_A - κ_B - κ_C) ^ 2`. -/
theorem parrochia_kocik_scalar_product_repaired (c : Fin 4 → Sphere ℂ)
    (hr : ∀ j, 0 < (c j).radius)
    (htan : ∀ j k, j ≠ k → (c j).IsExtTangent (c k))
    {u₀₂ u₁₂ u₃₂ : ℂ}
    (hu₀₂ : IsTangencySpinor (c 0) (c 2) u₀₂)
    (hu₁₂ : IsTangencySpinor (c 1) (c 2) u₁₂)
    (hu₃₂ : IsTangencySpinor (c 3) (c 2) u₃₂)
    (hdiv : u₀₂ + u₁₂ + u₃₂ = 0) :
    let A := (c 0).radius⁻¹
    let B := (c 1).radius⁻¹
    let C := (c 2).radius⁻¹
    let D := (c 3).radius⁻¹
    2 * complexDot u₀₂ u₁₂ = D - A - B - C ∧
      complexCross u₀₂ u₁₂ ^ 2 = C ^ 2 ∧
      complexDot u₀₂ u₁₂ ^ 2 = A * B + B * C + C * A ∧
      4 * (A * B + B * C + C * A) = (D - A - B - C) ^ 2 := by
  intro A B C D
  have hnorm : Complex.normSq (u₀₂ + u₁₂) = Complex.normSq u₃₂ := by
    rw [eq_neg_of_add_eq_zero_left hdiv, Complex.normSq_neg]
  rw [complexNormSq_add_eq, normSq_of_isTangencySpinor (htan 0 2 (by decide)) (hr 0) (hr 2) hu₀₂,
    normSq_of_isTangencySpinor (htan 1 2 (by decide)) (hr 1) (hr 2) hu₁₂,
    normSq_of_isTangencySpinor (htan 3 2 (by decide)) (hr 3) (hr 2) hu₃₂] at hnorm
  have h1 : 2 * complexDot u₀₂ u₁₂ = D - A - B - C := by linarith
  have hcross : complexCross u₀₂ u₁₂ ^ 2 = C ^ 2 :=
    complexCross_sq_of_isTangencySpinor (htan 0 1 (by decide)) (htan 0 2 (by decide))
      (htan 1 2 (by decide)) (hr 0) (hr 1) (hr 2) hu₀₂ hu₁₂
  have h2 : complexDot u₀₂ u₁₂ ^ 2 = A * B + B * C + C * A := by
    have hlag := complexDot_sq_add_complexCross_sq u₀₂ u₁₂
    rw [normSq_of_isTangencySpinor (htan 0 2 (by decide)) (hr 0) (hr 2) hu₀₂,
      normSq_of_isTangencySpinor (htan 1 2 (by decide)) (hr 1) (hr 2) hu₁₂, hcross] at hlag
    change complexDot u₀₂ u₁₂ ^ 2 + C ^ 2 = (A + C) * (B + C) at hlag
    linarith
  have h3 : 4 * (A * B + B * C + C * A) = (D - A - B - C) ^ 2 := by
    calc 4 * (A * B + B * C + C * A) = (2 * complexDot u₀₂ u₁₂) ^ 2 := by rw [← h2]; ring
      _ = (D - A - B - C) ^ 2 := by rw [h1]
  exact ⟨h1, hcross, h2, h3⟩

/-- Counterexample showing that on `EuclideanGeometry.descartesWitnessCircles` (curvatures
`A = 1 / 3`, `B = 1 / 12`, `C = 1 / 12`, `D = 1`), squaring `A * B + B * C + C * A` on the
left-hand side fails (`4 * (1 / 16)^2 ≠ (1 / 2)^2`), whereas
`4 * (A * B + B * C + C * A) = (D - A - B - C) ^ 2` holds. -/
theorem parrochia_kocik_proof_printed_counterexample :
    let c := descartesWitnessCircles
    let A := (c 0).radius⁻¹
    let B := (c 1).radius⁻¹
    let C := (c 2).radius⁻¹
    let D := (c 3).radius⁻¹
    4 * (A * B + B * C + C * A) ^ 2 ≠ (D - A - B - C) ^ 2 ∧
      4 * (A * B + B * C + C * A) = (D - A - B - C) ^ 2 := by
  intro c A B C D
  have hA : A = 1 / 3 := by
    dsimp only [A, c]; rw [descartesWitnessCircles_radius, descartesWitnessRadii_def]; norm_num
  have hB : B = 1 / 12 := by
    dsimp only [B, c]; rw [descartesWitnessCircles_radius, descartesWitnessRadii_def]; norm_num
  have hC : C = 1 / 12 := by
    dsimp only [C, c]; rw [descartesWitnessCircles_radius, descartesWitnessRadii_def]; norm_num
  have hD : D = 1 := by
    dsimp only [D, c]; rw [descartesWitnessCircles_radius, descartesWitnessRadii_def]; norm_num
  rw [hA, hB, hC, hD]
  refine ⟨?_, ?_⟩ <;> norm_num

/-- **Unconditional Spinorial Descartes Circle Theorem**: combines `parrochia_rot_div_spinors`
and `parrochia_theorem_div_implies_descartes`. -/
theorem parrochia_spinor_descartes (c : Fin 4 → Sphere ℂ)
    (hr : ∀ j, 0 < (c j).radius)
    (htan : ∀ j k, j ≠ k → (c j).IsExtTangent (c k)) :
    ((c 0).radius⁻¹ + (c 1).radius⁻¹ + (c 2).radius⁻¹ + (c 3).radius⁻¹) ^ 2 =
      2 * ((c 0).radius⁻¹ ^ 2 + (c 1).radius⁻¹ ^ 2 + (c 2).radius⁻¹ ^ 2 + (c 3).radius⁻¹ ^ 2) := by
  obtain ⟨_, _, _, u₀₃, u₁₃, u₂₃, _, _, _, hu₀₃, hu₁₃, hu₂₃, _, hdiv⟩ :=
    parrochia_rot_div_spinors c hr htan
  exact parrochia_theorem_div_implies_descartes c hr htan hu₀₃ hu₁₃ hu₂₃ hdiv

/-- **Concrete 6-Spinor Witness** on `EuclideanGeometry.descartesWitnessCircles`: explicit tangency
spinors `u₀₁, u₁₂, u₂₀, u₀₃, u₁₃, u₂₃` satisfying all six `IsTangencySpinor` predicates,
`rot u = 0` (`u₀₁ + u₁₂ + u₂₀ = 0`), `div u = 0` (`u₀₃ + u₁₃ + u₂₃ = 0`), and the conclusions of
`parrochia_kocik_scalar_product_repaired` and `parrochia_theorem_div_implies_descartes`. -/
theorem descartesWitnessCircles_spinors :
    let c := descartesWitnessCircles
    let u₀₁ : ℂ := (1 + 2 * Complex.I) / (2 * Real.sqrt 3)
    let u₁₂ : ℂ := (1 - Complex.I) / (2 * Real.sqrt 3)
    let u₂₀ : ℂ := (-2 - Complex.I) / (2 * Real.sqrt 3)
    let u₀₃ : ℂ := (4 * Complex.I) / (2 * Real.sqrt 3)
    let u₁₃ : ℂ := (3 - 2 * Complex.I) / (2 * Real.sqrt 3)
    let u₂₃ : ℂ := (-3 - 2 * Complex.I) / (2 * Real.sqrt 3)
    IsTangencySpinor (c 0) (c 1) u₀₁ ∧ IsTangencySpinor (c 1) (c 2) u₁₂ ∧
      IsTangencySpinor (c 2) (c 0) u₂₀ ∧ IsTangencySpinor (c 0) (c 3) u₀₃ ∧
      IsTangencySpinor (c 1) (c 3) u₁₃ ∧ IsTangencySpinor (c 2) (c 3) u₂₃ ∧
      u₀₁ + u₁₂ + u₂₀ = 0 ∧ u₀₃ + u₁₃ + u₂₃ = 0 ∧
      ((let A := (c 0).radius⁻¹; let B := (c 1).radius⁻¹
        let C := (c 2).radius⁻¹; let D := (c 3).radius⁻¹
        2 * complexDot (Complex.I * u₂₀) u₁₂ = D - A - B - C ∧
          complexCross (Complex.I * u₂₀) u₁₂ ^ 2 = C ^ 2 ∧
          complexDot (Complex.I * u₂₀) u₁₂ ^ 2 = A * B + B * C + C * A ∧
          4 * (A * B + B * C + C * A) = (D - A - B - C) ^ 2) ∧
        ((c 0).radius⁻¹ + (c 1).radius⁻¹ + (c 2).radius⁻¹ + (c 3).radius⁻¹) ^ 2 =
          2 * ((c 0).radius⁻¹ ^ 2 + (c 1).radius⁻¹ ^ 2 + (c 2).radius⁻¹ ^ 2 +
            (c 3).radius⁻¹ ^ 2)) := by
  intro c u₀₁ u₁₂ u₂₀ u₀₃ u₁₃ u₂₃
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hden : ((2 : ℂ) * (Real.sqrt 3 : ℂ)) ^ 2 = 12 := by
    calc ((2 : ℂ) * (Real.sqrt 3 : ℂ)) ^ 2 = 4 * (Real.sqrt 3 : ℂ) ^ 2 := by ring
      _ = 12 := by rw [hsq3]; norm_num
  have hu₀₁ : IsTangencySpinor (c 0) (c 1) u₀₁ := by
    dsimp only [c, u₀₁]
    rw [isTangencySpinor_iff, descartesWitnessCircles_center, descartesWitnessCircles_center,
      descartesWitnessCircles_radius, descartesWitnessCircles_radius, descartesWitnessCenters_def,
      descartesWitnessRadii_def, div_pow, hden]
    apply Complex.ext <;> simp [sq] <;> norm_num
  have hu₁₂ : IsTangencySpinor (c 1) (c 2) u₁₂ := by
    dsimp only [c, u₁₂]
    rw [isTangencySpinor_iff, descartesWitnessCircles_center, descartesWitnessCircles_center,
      descartesWitnessCircles_radius, descartesWitnessCircles_radius, descartesWitnessCenters_def,
      descartesWitnessRadii_def, div_pow, hden]
    apply Complex.ext <;> simp [sq] <;> norm_num
  have hu₂₀ : IsTangencySpinor (c 2) (c 0) u₂₀ := by
    dsimp only [c, u₂₀]
    rw [isTangencySpinor_iff, descartesWitnessCircles_center, descartesWitnessCircles_center,
      descartesWitnessCircles_radius, descartesWitnessCircles_radius, descartesWitnessCenters_def,
      descartesWitnessRadii_def, div_pow, hden]
    apply Complex.ext <;> simp [sq] <;> norm_num
  have hu₀₃ : IsTangencySpinor (c 0) (c 3) u₀₃ := by
    dsimp only [c, u₀₃]
    rw [isTangencySpinor_iff, descartesWitnessCircles_center, descartesWitnessCircles_center,
      descartesWitnessCircles_radius, descartesWitnessCircles_radius, descartesWitnessCenters_def,
      descartesWitnessRadii_def, div_pow, hden]
    apply Complex.ext <;> simp [sq]; norm_num
  have hu₁₃ : IsTangencySpinor (c 1) (c 3) u₁₃ := by
    dsimp only [c, u₁₃]
    rw [isTangencySpinor_iff, descartesWitnessCircles_center, descartesWitnessCircles_center,
      descartesWitnessCircles_radius, descartesWitnessCircles_radius, descartesWitnessCenters_def,
      descartesWitnessRadii_def, div_pow, hden]
    apply Complex.ext <;> simp [sq] <;> norm_num
  have hu₂₃ : IsTangencySpinor (c 2) (c 3) u₂₃ := by
    dsimp only [c, u₂₃]
    rw [isTangencySpinor_iff, descartesWitnessCircles_center, descartesWitnessCircles_center,
      descartesWitnessCircles_radius, descartesWitnessCircles_radius, descartesWitnessCenters_def,
      descartesWitnessRadii_def, div_pow, hden]
    apply Complex.ext <;> simp [sq] <;> norm_num
  have hrot : u₀₁ + u₁₂ + u₂₀ = 0 := by dsimp only [u₀₁, u₁₂, u₂₀]; ring
  have hdiv : u₀₃ + u₁₃ + u₂₃ = 0 := by dsimp only [u₀₃, u₁₃, u₂₃]; ring
  have hdiv₂ : Complex.I * u₂₀ + u₁₂ + -(Complex.I * u₂₃) = 0 := by
    dsimp only [u₂₀, u₁₂, u₂₃]
    linear_combination (1 / (2 * (Real.sqrt 3 : ℂ))) * Complex.I_sq
  have hr : ∀ j, 0 < (c j).radius := fun j ↦ by
    dsimp only [c]
    rw [descartesWitnessCircles_radius, descartesWitnessRadii_def]
    fin_cases j <;> norm_num
  have hkocik := parrochia_kocik_scalar_product_repaired c hr descartesWitnessCircles_isExtTangent
    hu₂₀.I_mul_symm hu₁₂ hu₂₃.I_mul_symm.neg hdiv₂
  have hdesc := parrochia_theorem_div_implies_descartes c hr descartesWitnessCircles_isExtTangent
    hu₀₃ hu₁₃ hu₂₃ hdiv
  exact ⟨hu₀₁, hu₁₂, hu₂₀, hu₀₃, hu₁₃, hu₂₃, hrot, hdiv, hkocik, hdesc⟩

/-- **Mathews--Zymaris Odd-$n$ Flower Curvature Theorem** (both complex product and real
elementary symmetric subset-sum identities). -/
theorem parrochia_nFlower_odd {n : ℕ} (F : CircleFlower n) (hn : Odd n) :
    let m₀ := mathewsRootZero F.centerCurvature (F.petalCurvature ⟨0, by have := F.three_le; omega⟩)
    let m : Fin (n - 1) → ℝ := fun j ↦
      mathewsRoot F.centerCurvature
        (F.petalCurvature ⟨j.val, by have := F.three_le; omega⟩)
        (F.petalCurvature ⟨j.val + 1, by have := F.three_le; omega⟩)
    ((Complex.I * (m₀ ^ 2 : ℂ) / 2) *
        (∏ j : Fin (n - 1), ((m j : ℂ) - Complex.I) -
          ∏ j : Fin (n - 1), ((m j : ℂ) + Complex.I)) -
      ∏ j : Fin ((n - 1) / 2),
        ((m ⟨2 * j.val, by obtain ⟨_, _⟩ := hn; have := F.three_le; omega⟩ ^ 2 + 1 : ℝ) : ℂ) =
      0) ∧
    (m₀ ^ 2 *
        ∑ K ∈ (Finset.univ : Finset (Fin (n - 1))).powerset.filter
          (fun K ↦ (n - 1 - K.card) % 2 = 1),
          (-1 : ℝ) ^ ((n - 1 - K.card) / 2) * ∏ k ∈ K, m k =
      ∏ j : Fin ((n - 1) / 2),
        (m ⟨2 * j.val, by obtain ⟨_, _⟩ := hn; have := F.three_le; omega⟩ ^ 2 + 1)) :=
  ⟨F.mathews_odd hn, F.mathews_odd_subset_sum hn⟩

/-- Counterexample showing that in the odd-$n$ subset-sum relation on
`EuclideanGeometry.gaussianThreeFlower`, the product `m₀ ^ 2 * ∑_{K} (-1)^l ∏_{k ∈ K} m_k` equals
`∏_{j} (m_{2j}^2 + 1)`, whereas `m₀ ^ 2 ≠ ∏_{j} (m_{2j}^2 + 1)`. -/
theorem parrochia_nFlower_odd_printed_counterexample :
    let F := gaussianThreeFlower
    let m₀ := mathewsRootZero F.centerCurvature (F.petalCurvature ⟨0, by decide⟩)
    let m : Fin 2 → ℝ := fun j ↦
      mathewsRoot F.centerCurvature
        (F.petalCurvature ⟨j.val, by omega⟩) (F.petalCurvature ⟨j.val + 1, by omega⟩)
    m₀ ^ 2 ≠ ∏ j : Fin 1, (m ⟨2 * j.val, by omega⟩ ^ 2 + 1) := by
  intro F m₀ m
  simp only [Fin.prod_univ_one, Fin.val_zero, mul_zero]
  have hc : F.centerCurvature = 1 := gaussianThreeFlower_centerCurvature
  have hp0 : F.petalCurvature ⟨0, by decide⟩ = 1 / 3 := by
    dsimp only [F]; rw [gaussianThreeFlower_petalCurvature]; norm_num
  have hp1 : F.petalCurvature ⟨1, by decide⟩ = 1 / 12 := by
    dsimp only [F]; rw [gaussianThreeFlower_petalCurvature]; norm_num
  have hm0 : m₀ ^ 2 = (1 / 3 : ℝ) / 1 + 1 := by
    dsimp only [m₀]
    rw [sq_mathewsRootZero F.centerCurvature_pos (F.petalCurvature_pos _).le, hc, hp0]
  have hm1 : m 0 ^ 2 = ((1 / 12 : ℝ) / 1 + 1) * ((1 / 3 : ℝ) / 1 + 1) - 1 := by
    dsimp only [m]
    simp only [Fin.val_zero, zero_add]
    rw [sq_mathewsRoot F.centerCurvature_pos (F.petalCurvature_pos ⟨0, by decide⟩).le
      (F.petalCurvature_pos ⟨1, by decide⟩).le, hc, hp0, hp1]
  change m₀ ^ 2 ≠ m 0 ^ 2 + 1
  rw [hm0, hm1]
  norm_num

/-- Counterexample showing that on `EuclideanGeometry.gaussianThreeFlower`, cubing the second
petal curvature (`κ₁^3` in 0-based indexing) instead of squaring violates Descartes' curvature
identity. -/
theorem parrochia_eq12_cubed_curvature_counterexample :
    let F := gaussianThreeFlower
    let κInf := F.centerCurvature
    let κ₀ := F.petalCurvature 0
    let κ₁ := F.petalCurvature 1
    let κ₂ := F.petalCurvature 2
    (κInf + κ₀ + κ₁ + κ₂) ^ 2 ≠ 2 * (κInf ^ 2 + κ₀ ^ 2 + κ₁ ^ 3 + κ₂ ^ 2) := by
  intro F κInf κ₀ κ₁ κ₂
  have hc : κInf = 1 := gaussianThreeFlower_centerCurvature
  have hp0 : κ₀ = 1 / 3 := by
    dsimp only [κ₀, F]; rw [gaussianThreeFlower_petalCurvature]; norm_num
  have hp1 : κ₁ = 1 / 12 := by
    dsimp only [κ₁, F]; rw [gaussianThreeFlower_petalCurvature]; norm_num
  have hp2 : κ₂ = 1 / 12 := by
    dsimp only [κ₂, F]; rw [gaussianThreeFlower_petalCurvature]; norm_num
  rw [hc, hp0, hp1, hp2]
  norm_num

/-- Counterexample showing that on `EuclideanGeometry.gaussianThreeFlower` (`n = 3`), the odd-$n$
complex product difference fails to vanish both when the prefactor `(m₀^2 : ℂ) / 2` omits
`Complex.I` and (even with `Complex.I` included) when the right-hand product uses the even 1-based
index `m₂` (`m 1` in 0-based indexing) instead of the odd 1-based index `m₁` (`m 0` in 0-based
indexing). -/
theorem parrochia_eq14_odd_printed_counterexample :
    let F := gaussianThreeFlower
    let m₀ := mathewsRootZero F.centerCurvature (F.petalCurvature ⟨0, by decide⟩)
    let m : Fin 2 → ℝ := fun j ↦
      mathewsRoot F.centerCurvature
        (F.petalCurvature ⟨j.val, by omega⟩) (F.petalCurvature ⟨j.val + 1, by omega⟩)
    (((m₀ ^ 2 : ℂ) / 2) *
        (∏ j : Fin 2, ((m j : ℂ) - Complex.I) - ∏ j : Fin 2, ((m j : ℂ) + Complex.I)) -
      ((m 1 ^ 2 + 1 : ℝ) : ℂ) ≠ 0) ∧
    ((Complex.I * (m₀ ^ 2 : ℂ) / 2) *
        (∏ j : Fin 2, ((m j : ℂ) - Complex.I) - ∏ j : Fin 2, ((m j : ℂ) + Complex.I)) -
      ((m 1 ^ 2 + 1 : ℝ) : ℂ) ≠ 0) := by
  intro F m₀ m
  have hc : F.centerCurvature = 1 := gaussianThreeFlower_centerCurvature
  have hp0 : F.petalCurvature ⟨0, by decide⟩ = 1 / 3 := by
    dsimp only [F]; rw [gaussianThreeFlower_petalCurvature]; norm_num
  have hp1 : F.petalCurvature ⟨1, by decide⟩ = 1 / 12 := by
    dsimp only [F]; rw [gaussianThreeFlower_petalCurvature]; norm_num
  have hp2 : F.petalCurvature ⟨2, by decide⟩ = 1 / 12 := by
    dsimp only [F]; rw [gaussianThreeFlower_petalCurvature]; norm_num
  have hm0_sq : m₀ ^ 2 = 4 / 3 := by
    dsimp only [m₀]
    rw [sq_mathewsRootZero F.centerCurvature_pos (F.petalCurvature_pos _).le, hc, hp0]
    norm_num
  have hm1_sq : m 0 ^ 2 = 4 / 9 := by
    dsimp only [m]; simp only [Fin.val_zero, zero_add]
    rw [sq_mathewsRoot F.centerCurvature_pos (F.petalCurvature_pos ⟨0, by decide⟩).le
      (F.petalCurvature_pos ⟨1, by decide⟩).le, hc, hp0, hp1]
    norm_num
  have hm2_sq : m 1 ^ 2 = 25 / 144 := by
    dsimp only [m]; simp only [Fin.val_one]
    rw [sq_mathewsRoot F.centerCurvature_pos (F.petalCurvature_pos ⟨1, by decide⟩).le
      (F.petalCurvature_pos ⟨2, by decide⟩).le, hc, hp1, hp2]
    norm_num
  have hodd := (parrochia_nFlower_odd F (by decide : Odd 3)).1
  simp only [Nat.reduceSub, Nat.reduceDiv, Fin.prod_univ_one, Fin.val_zero, mul_zero] at hodd
  have hodd_val : (Complex.I * (m₀ ^ 2 : ℂ) / 2) *
      (∏ j : Fin 2, ((m j : ℂ) - Complex.I) - ∏ j : Fin 2, ((m j : ℂ) + Complex.I)) =
      ((13 / 9 : ℝ) : ℂ) := by
    have h1 : (m 0 ^ 2 + 1 : ℝ) = 13 / 9 := by linarith
    change (Complex.I * (m₀ ^ 2 : ℂ) / 2) *
      (∏ j : Fin 2, ((m j : ℂ) - Complex.I) - ∏ j : Fin 2, ((m j : ℂ) + Complex.I)) -
      ((m 0 ^ 2 + 1 : ℝ) : ℂ) = 0 at hodd
    rw [h1] at hodd
    exact sub_eq_zero.mp hodd
  have hrhs_val : ((m 1 ^ 2 + 1 : ℝ) : ℂ) = ((169 / 144 : ℝ) : ℂ) := by
    have h2 : (m 1 ^ 2 + 1 : ℝ) = 169 / 144 := by linarith
    rw [h2]
  refine ⟨?_, ?_⟩
  · intro hzero
    have hdiff_eq : (∏ j : Fin 2, ((m j : ℂ) - Complex.I) -
        ∏ j : Fin 2, ((m j : ℂ) + Complex.I)) =
        -2 * Complex.I * ((m 0 : ℂ) + (m 1 : ℂ)) := by
      rw [Fin.prod_univ_two, Fin.prod_univ_two]; ring
    rw [hdiff_eq] at hzero
    have hm01_pos : 0 < m 0 + m 1 := by
      have hm0_pos : 0 < m 0 := by
        dsimp only [m]; simp only [Fin.val_zero, zero_add]
        rw [mathewsRoot_def, Real.sqrt_pos, hc, hp0, hp1]; norm_num
      have hm1_pos : 0 < m 1 := by
        dsimp only [m]; simp only [Fin.val_one]
        rw [mathewsRoot_def, Real.sqrt_pos, hc, hp1, hp2]; norm_num
      linarith
    have him2 : Complex.im (((m₀ ^ 2 : ℂ) / 2) * (-2 * Complex.I * ((m 0 : ℂ) + (m 1 : ℂ))) -
        ((m 1 ^ 2 + 1 : ℝ) : ℂ)) = -(m₀ ^ 2 * (m 0 + m 1)) := by
      simp only [sq, Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.div_ofNat_re,
        Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
        Complex.neg_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im,
        Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [hzero, Complex.zero_im] at him2
    have hpos_prod : 0 < m₀ ^ 2 * (m 0 + m 1) := mul_pos (by linarith) hm01_pos
    linarith
  · rw [hodd_val, hrhs_val]
    intro hdiff
    have hre := congrArg Complex.re hdiff
    norm_num at hre

/-- **Mathews--Zymaris Even-$n$ Flower Curvature Theorem** (both complex product and real
elementary symmetric subset-sum identities). -/
theorem parrochia_nFlower_even {n : ℕ} (F : CircleFlower n) (hn : Even n) :
    let m : Fin (n - 1) → ℝ := fun j ↦
      mathewsRoot F.centerCurvature
        (F.petalCurvature ⟨j.val, by have := F.three_le; omega⟩)
        (F.petalCurvature ⟨j.val + 1, by have := F.three_le; omega⟩)
    ((Complex.I / 2) *
        (∏ j : Fin (n - 1), ((m j : ℂ) - Complex.I) -
          ∏ j : Fin (n - 1), ((m j : ℂ) + Complex.I)) -
      ∏ j : Fin (n / 2 - 1),
        ((m ⟨2 * j.val + 1, by obtain ⟨_, _⟩ := hn; have := F.three_le; omega⟩ ^ 2 + 1 : ℝ) :
          ℂ) = 0) ∧
    (∑ K ∈ (Finset.univ : Finset (Fin (n - 1))).powerset.filter
        (fun K ↦ (n - 1 - K.card) % 2 = 1),
        (-1 : ℝ) ^ ((n - 1 - K.card) / 2) * ∏ k ∈ K, m k =
      ∏ j : Fin (n / 2 - 1),
        (m ⟨2 * j.val + 1, by obtain ⟨_, _⟩ := hn; have := F.three_le; omega⟩ ^ 2 + 1)) :=
  ⟨F.mathews_even hn, F.mathews_even_subset_sum hn⟩

/-- Counterexample showing that on `EuclideanGeometry.rationalFourFlower` (`n = 4`), using the odd
1-based index `m₁` (`m 0` in 0-based indexing) on the right-hand side of the even-$n$ complex
product relation fails (`(13 / 4 : ℝ) ≠ 13 / 9`), whereas the even 1-based index `m₂` (`m 1` in
0-based indexing) holds. -/
theorem parrochia_eq15_even_printed_counterexample :
    let F := rationalFourFlower
    let m : Fin 3 → ℝ := fun j ↦
      mathewsRoot F.centerCurvature
        (F.petalCurvature ⟨j.val, by omega⟩) (F.petalCurvature ⟨j.val + 1, by omega⟩)
    (Complex.I / 2) *
        (∏ j : Fin 3, ((m j : ℂ) - Complex.I) - ∏ j : Fin 3, ((m j : ℂ) + Complex.I)) -
      ((m 0 ^ 2 + 1 : ℝ) : ℂ) ≠ 0 := by
  intro F m
  have hc : F.centerCurvature = 1 := rationalFourFlower_centerCurvature
  have hp0 : F.petalCurvature ⟨0, by decide⟩ = 1 / 3 := by
    dsimp only [F]; rw [rationalFourFlower_petalCurvature]; norm_num
  have hp1 : F.petalCurvature ⟨1, by decide⟩ = 1 / 12 := by
    dsimp only [F]; rw [rationalFourFlower_petalCurvature]; norm_num
  have hp2 : F.petalCurvature ⟨2, by decide⟩ = 2 := by
    dsimp only [F]; rw [rationalFourFlower_petalCurvature]; norm_num
  have hm0_sq : m 0 ^ 2 = 4 / 9 := by
    dsimp only [m]; simp only [Fin.val_zero, zero_add]
    rw [sq_mathewsRoot F.centerCurvature_pos (F.petalCurvature_pos ⟨0, by decide⟩).le
      (F.petalCurvature_pos ⟨1, by decide⟩).le, hc, hp0, hp1]
    norm_num
  have hm1_sq : m 1 ^ 2 = 9 / 4 := by
    dsimp only [m]; simp only [Fin.val_one]
    rw [sq_mathewsRoot F.centerCurvature_pos (F.petalCurvature_pos ⟨1, by decide⟩).le
      (F.petalCurvature_pos ⟨2, by decide⟩).le, hc, hp1, hp2]
    norm_num
  have heven := (parrochia_nFlower_even F (by decide : Even 4)).1
  simp only [Nat.reduceDiv, Nat.reduceSub, Fin.prod_univ_one, Fin.val_zero, mul_zero,
    zero_add] at heven
  have heven_val : (Complex.I / 2) *
      (∏ j : Fin 3, ((m j : ℂ) - Complex.I) - ∏ j : Fin 3, ((m j : ℂ) + Complex.I)) =
      ((13 / 4 : ℝ) : ℂ) := by
    have h2 : (m 1 ^ 2 + 1 : ℝ) = 13 / 4 := by linarith
    change (Complex.I / 2) *
      (∏ j : Fin 3, ((m j : ℂ) - Complex.I) - ∏ j : Fin 3, ((m j : ℂ) + Complex.I)) -
      ((m 1 ^ 2 + 1 : ℝ) : ℂ) = 0 at heven
    rw [h2] at heven
    exact sub_eq_zero.mp heven
  have hlhs_val : ((m 0 ^ 2 + 1 : ℝ) : ℂ) = ((13 / 9 : ℝ) : ℂ) := by
    have h1 : (m 0 ^ 2 + 1 : ℝ) = 13 / 9 := by linarith
    rw [h1]
  rw [heven_val, hlhs_val]
  intro hdiff
  have hre := congrArg Complex.re hdiff
  norm_num at hre

/-- Specialization of `parrochia_nFlower_odd` at `n = 3` recovering Descartes' circle theorem. -/
theorem parrochia_nFlower_three (F : CircleFlower 3) :
    let κInf := F.centerCurvature
    let κ₀ := F.petalCurvature 0
    let κ₁ := F.petalCurvature 1
    let κ₂ := F.petalCurvature 2
    (κInf + κ₀ + κ₁ + κ₂) ^ 2 = 2 * (κInf ^ 2 + κ₀ ^ 2 + κ₁ ^ 2 + κ₂ ^ 2) :=
  F.three_flower_descartes

/-- **Mathews--Zymaris $4$-Flower Curvature Polynomial**: exact algebraic equivalence proving that
any `F : CircleFlower 4` satisfies Parrochia's expanded degree-four curvature equation. -/
theorem parrochia_four_flower_quartic (F : CircleFlower 4) :
    let κInf := F.centerCurvature
    let κ₁ := F.petalCurvature 0
    let κ₂ := F.petalCurvature 1
    let κ₃ := F.petalCurvature 2
    let κ₄ := F.petalCurvature 3
    16 * κInf ^ 4 -
        8 * κInf ^ 2 *
          (κ₁ * κ₂ + κ₂ * κ₃ + κ₃ * κ₄ + κ₄ * κ₁ + 2 * κ₁ * κ₃ + 2 * κ₂ * κ₄) +
        (κ₁ ^ 2 + κ₃ ^ 2) * (κ₂ ^ 2 + κ₄ ^ 2) -
        16 * κInf * (κ₁ * κ₂ * κ₃ + κ₂ * κ₃ * κ₄ + κ₃ * κ₄ * κ₁ + κ₄ * κ₁ * κ₂) -
        12 * κ₁ * κ₂ * κ₃ * κ₄ -
        2 * (κ₁ * κ₂ + κ₃ * κ₄) * (κ₂ * κ₃ + κ₄ * κ₁) =
      0 := by
  have hq := F.four_flower_quartic
  dsimp only at hq ⊢
  linear_combination -hq

/-- Concrete non-degenerate instantiation of `parrochia_four_flower_quartic` on
`EuclideanGeometry.rationalFourFlower`. -/
theorem rationalFourFlower_satisfies_quartic :
    let F := rationalFourFlower
    let κInf := F.centerCurvature
    let κ₁ := F.petalCurvature 0
    let κ₂ := F.petalCurvature 1
    let κ₃ := F.petalCurvature 2
    let κ₄ := F.petalCurvature 3
    16 * κInf ^ 4 -
        8 * κInf ^ 2 *
          (κ₁ * κ₂ + κ₂ * κ₃ + κ₃ * κ₄ + κ₄ * κ₁ + 2 * κ₁ * κ₃ + 2 * κ₂ * κ₄) +
        (κ₁ ^ 2 + κ₃ ^ 2) * (κ₂ ^ 2 + κ₄ ^ 2) -
        16 * κInf * (κ₁ * κ₂ * κ₃ + κ₂ * κ₃ * κ₄ + κ₃ * κ₄ * κ₁ + κ₄ * κ₁ * κ₂) -
        12 * κ₁ * κ₂ * κ₃ * κ₄ -
        2 * (κ₁ * κ₂ + κ₃ * κ₄) * (κ₂ * κ₃ + κ₄ * κ₁) =
      0 :=
  parrochia_four_flower_quartic rationalFourFlower

end Papers.arxiv_2609_22388
