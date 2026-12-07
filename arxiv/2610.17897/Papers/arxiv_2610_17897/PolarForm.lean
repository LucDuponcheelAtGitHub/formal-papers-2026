module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueying Lou, Youle Xu, Qichun Wang, "The
   Maximum Nonlinearity of 8-variable Balanced Boolean Functions is 116", arXiv:2610.17897 (v2),
   https://arxiv.org/abs/2610.17897v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import Papers.arxiv_2610_17897.WalshCongruence

/-!
# Polar Forms, Polar Radicals, Polar Rank, and Walsh Spectrum of Quadratic Boolean Functions

This module formalizes the polar-form theory of quadratic Boolean functions and Lemma 2
(Proposition 55 of Carlet) from Subsection 3.2 of arXiv:2610.17897v2 under standard Lean axioms:

1. **Polar form and radical**: `polarForm`, `polarRadical`, `polarRadicalSubmodule`,
   `polarFormLinear`, and `apply_add_of_mem_polarRadical`.
2. **Polar rank, Walsh support affine subspace, and Lemma 2**: `polarRank`,
   `walshTransform_sq_eq_two_pow_mul_sum_polarRadical`, `card_polarRadical_eq_two_pow`,
   `card_walshTransform_ne_zero_of_isQuadraticBoolFun`, `finrank_polarRadicalSubmodule`,
   `finrank_euclideanDual_polarRadicalSubmodule`, `finrank_range_polarFormLinear`,
   `exists_affineSubspace_support_walshTransform_of_isQuadraticBoolFun`, `even_polarRank`,
   `abs_walshTransform_of_isQuadraticBoolFun`, `sum_abs_walshTransform_of_isQuadraticBoolFun`,
   `hammingNorm_mem_of_isQuadraticBoolFun`, and
   `hammingNorm_mem_of_isQuadraticBoolFun_of_polarRank_eq_zero`.
3. **Non-vacuity witnesses (`n = 6` and `n = 7` non-affine quadratic rank-6 functions)**:
   `quadSixWitness`, `polarRank_quadSixWitness`, `quadSevenWitness`, and
   `polarRank_quadSevenWitness`.

## Main declarations

* `Papers.arxiv_2610_17897.polarForm`, `Papers.arxiv_2610_17897.polarForm_def`,
  `Papers.arxiv_2610_17897.polarForm_comm`, `Papers.arxiv_2610_17897.polarForm_self`,
  `Papers.arxiv_2610_17897.polarForm_zero_left`,
  `Papers.arxiv_2610_17897.polarForm_zero_right`,
  `Papers.arxiv_2610_17897.polarForm_add_left`, `Papers.arxiv_2610_17897.polarForm_add_right`.
* `Papers.arxiv_2610_17897.polarRadical`, `Papers.arxiv_2610_17897.polarRadical_def`,
  `Papers.arxiv_2610_17897.mem_polarRadical_iff`,
  `Papers.arxiv_2610_17897.zero_mem_polarRadical`,
  `Papers.arxiv_2610_17897.add_mem_polarRadical`,
  `Papers.arxiv_2610_17897.polarRadicalSubmodule`,
  `Papers.arxiv_2610_17897.mem_polarRadicalSubmodule_iff`,
  `Papers.arxiv_2610_17897.polarFormLinear`,
  `Papers.arxiv_2610_17897.ker_polarFormLinear`,
  `Papers.arxiv_2610_17897.apply_add_of_mem_polarRadical`.
* `Papers.arxiv_2610_17897.polarRank`, `Papers.arxiv_2610_17897.polarRank_def`,
  `Papers.arxiv_2610_17897.polarRank_le`.
* `Papers.arxiv_2610_17897.walshTransform_sq_eq_two_pow_mul_sum_polarRadical`,
  `Papers.arxiv_2610_17897.card_polarRadical_eq_two_pow`,
  `Papers.arxiv_2610_17897.card_walshTransform_ne_zero_of_isQuadraticBoolFun`,
  `Papers.arxiv_2610_17897.finrank_polarRadicalSubmodule`,
  `Papers.arxiv_2610_17897.finrank_euclideanDual_polarRadicalSubmodule`,
  `Papers.arxiv_2610_17897.finrank_range_polarFormLinear`,
  `Papers.arxiv_2610_17897.exists_affineSubspace_support_walshTransform_of_isQuadraticBoolFun`,
  `Papers.arxiv_2610_17897.even_polarRank`,
  `Papers.arxiv_2610_17897.abs_walshTransform_of_isQuadraticBoolFun`,
  `Papers.arxiv_2610_17897.sum_abs_walshTransform_of_isQuadraticBoolFun`,
  `Papers.arxiv_2610_17897.hammingNorm_mem_of_isQuadraticBoolFun`,
  `Papers.arxiv_2610_17897.hammingNorm_mem_of_isQuadraticBoolFun_of_polarRank_eq_zero`.
* `Papers.arxiv_2610_17897.quadSixWitness`,
  `Papers.arxiv_2610_17897.isQuadraticBoolFun_quadSixWitness`,
  `Papers.arxiv_2610_17897.not_isAffineBoolFun_quadSixWitness`,
  `Papers.arxiv_2610_17897.polarRadical_quadSixWitness`,
  `Papers.arxiv_2610_17897.polarRank_quadSixWitness`,
  `Papers.arxiv_2610_17897.quadSevenWitness`,
  `Papers.arxiv_2610_17897.isQuadraticBoolFun_quadSevenWitness`,
  `Papers.arxiv_2610_17897.not_isAffineBoolFun_quadSevenWitness`,
  `Papers.arxiv_2610_17897.polarRadical_quadSevenWitness`,
  `Papers.arxiv_2610_17897.polarRank_quadSevenWitness`.

## Source correspondence

* Section 3.2 (lines 223–231, Lemma 2) of `arXiv:2610.17897`
  `The_Maximum_Nonlinearity_of_8-variable_Balanced_Boolean_Functions_is_116N.tex`.

## Formalization Notes

None.
-/

public section

open Finset Matrix
open scoped BigOperators

namespace Papers.arxiv_2610_17897

/-! ### 1. Polar form, polar radical, and polar rank -/

/-- The polar form $B_f(x, y) = f(x + y) + f(x) + f(y)$ of a Boolean function $f \in B_n$. -/
def polarForm {n : ℕ} (f : BoolFun n) (x y : Fin n → ZMod 2) : ZMod 2 :=
  f (x + y) + f x + f y

/-- Definitional formula for `polarForm`. -/
theorem polarForm_def {n : ℕ} (f : BoolFun n) (x y : Fin n → ZMod 2) :
    polarForm f x y = f (x + y) + f x + f y := by rfl

/-- The polar form is symmetric: $B_f(x, y) = B_f(y, x)$. -/
theorem polarForm_comm {n : ℕ} (f : BoolFun n) (x y : Fin n → ZMod 2) :
    polarForm f x y = polarForm f y x := by
  simp only [polarForm_def, add_comm x y]
  ring

/-- If $f(0) = 0$, then $B_f(x, x) = 0$ for all $x \in \mathbb{F}_2^n$. -/
@[simp] theorem polarForm_self {n : ℕ} {f : BoolFun n} (hf0 : f 0 = 0) (x : Fin n → ZMod 2) :
    polarForm f x x = 0 := by
  rw [polarForm_def, vec_add_self, hf0, zero_add, zmod2_add_self]

/-- If $f(0) = 0$, then $B_f(0, y) = 0$ for all $y \in \mathbb{F}_2^n$. -/
@[simp] theorem polarForm_zero_left {n : ℕ} {f : BoolFun n} (hf0 : f 0 = 0)
    (y : Fin n → ZMod 2) : polarForm f 0 y = 0 := by
  rw [polarForm_def, zero_add, hf0, add_zero, zmod2_add_self]

/-- If $f(0) = 0$, then $B_f(x, 0) = 0$ for all $x \in \mathbb{F}_2^n$. -/
@[simp] theorem polarForm_zero_right {n : ℕ} {f : BoolFun n} (hf0 : f 0 = 0)
    (x : Fin n → ZMod 2) : polarForm f x 0 = 0 := by
  rw [polarForm_comm, polarForm_zero_left hf0]

private lemma thirdDiff_zero_of_isQuadraticBoolFun {n : ℕ} {f : BoolFun n}
    (hf : IsQuadraticBoolFun f) (x y z : Fin n → ZMod 2) :
    f (x + y + z) + f (x + y) + f (x + z) + f (y + z) + f x + f y + f z + f 0 = 0 := by
  rw [isQuadraticBoolFun_iff_mem_reedMullerCode, TauCeti.reedMullerCode_def] at hf
  refine Submodule.span_induction ?_ (by simp)
    (fun g₁ g₂ _ _ h₁ h₂ ↦ by
      calc
        (g₁ + g₂) (x + y + z) + (g₁ + g₂) (x + y) + (g₁ + g₂) (x + z) + (g₁ + g₂) (y + z) +
            (g₁ + g₂) x + (g₁ + g₂) y + (g₁ + g₂) z + (g₁ + g₂) 0
          = (g₁ (x + y + z) + g₁ (x + y) + g₁ (x + z) + g₁ (y + z) + g₁ x + g₁ y + g₁ z + g₁ 0) +
              (g₂ (x + y + z) + g₂ (x + y) + g₂ (x + z) + g₂ (y + z) + g₂ x + g₂ y + g₂ z + g₂ 0) :=
          by simp only [Pi.add_apply]; ring
        _ = 0 := by rw [h₁, h₂, add_zero])
    (fun c g _ hg ↦ by
      calc
        (c • g) (x + y + z) + (c • g) (x + y) + (c • g) (x + z) + (c • g) (y + z) +
            (c • g) x + (c • g) y + (c • g) z + (c • g) 0
          = c * (g (x + y + z) + g (x + y) + g (x + z) + g (y + z) + g x + g y + g z + g 0) :=
          by simp only [Pi.smul_apply, smul_eq_mul]; ring
        _ = 0 := by rw [hg, mul_zero])
    hf
  rintro _ ⟨e, he, rfl⟩
  rcases TauCeti.mem_reducedExponentsLE_iff.mp he with ⟨he_le1, he_sum⟩
  rw [ZMod.card] at he_le1
  rw [← Nat.cast_sum] at he_sum
  have hsum_le : (∑ i : Fin n, e i) ≤ 2 := Int.ofNat_le.mp he_sum
  let S : Finset (Fin n) := Finset.univ.filter (fun i ↦ e i = 1)
  have hmon : ∀ u : Fin n → ZMod 2,
      TauCeti.monomialFun (ZMod 2) e u = ∏ i ∈ S, u i := by
    intro u
    rw [TauCeti.monomialFun_apply]
    have hsub : S ⊆ Finset.univ := Finset.subset_univ S
    rw [← Finset.prod_subset hsub]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.mp hi).2, pow_one]
    · intro i _ hi
      have h0 : e i = 0 := by
        have hle := he_le1 i
        have hne : e i ≠ 1 := fun h1 ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
        omega
      rw [h0, pow_zero]
  have hcard_eq : S.card = ∑ i : Fin n, e i := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hle := he_le1 i
    by_cases h1 : e i = 1
    · simp [h1]
    · have h0 : e i = 0 := by omega
      simp [h0]
  simp_rw [hmon]
  have hScard : S.card ≤ 2 := hcard_eq.trans_le hsum_le
  rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega) with h0 | h1 | h2
  · rw [Finset.card_eq_zero.mp h0]
    simp only [Finset.prod_empty]
    decide
  · obtain ⟨i, hSi⟩ := Finset.card_eq_one.mp h1
    rw [hSi]
    simp only [Finset.prod_singleton, Pi.add_apply, Pi.zero_apply]
    calc
      (x i + y i + z i) + (x i + y i) + (x i + z i) + (y i + z i) + x i + y i + z i + 0
        = (2 : ZMod 2) * (x i + x i + y i + y i + z i + z i) := by ring
      _ = 0 := by rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
  · obtain ⟨i, j, hij, hSij⟩ := Finset.card_eq_two.mp h2
    rw [hSij]
    simp only [Finset.prod_pair hij, Pi.add_apply, Pi.zero_apply]
    calc
      (x i + y i + z i) * (x j + y j + z j) + (x i + y i) * (x j + y j) +
          (x i + z i) * (x j + z j) + (y i + z i) * (y j + z j) +
          x i * x j + y i * y j + z i * z j + 0 * 0
        = (2 : ZMod 2) * (x i * x j + x i * x j + y i * y j + y i * y j + z i * z j + z i * z j +
            x i * y j + x i * z j + y i * x j + y i * z j + z i * x j + z i * y j) := by ring
      _ = 0 := by rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]

/-- For a quadratic Boolean function $f \in B_n$ with $f(0) = 0$, the polar form $B_f$ is
additive in its first argument. -/
theorem polarForm_add_left {n : ℕ} {f : BoolFun n} (hf : IsQuadraticBoolFun f) (hf0 : f 0 = 0)
    (x y z : Fin n → ZMod 2) :
    polarForm f (x + y) z = polarForm f x z + polarForm f y z := by
  have hdiff := thirdDiff_zero_of_isQuadraticBoolFun hf x y z
  rw [hf0, add_zero] at hdiff
  have hsum : polarForm f (x + y) z + (polarForm f x z + polarForm f y z) = 0 := by
    calc
      polarForm f (x + y) z + (polarForm f x z + polarForm f y z)
        = (f (x + y + z) + f (x + y) + f (x + z) + f (y + z) + f x + f y + f z) +
            (2 : ZMod 2) * f z := by simp only [polarForm_def]; ring
      _ = 0 := by rw [hdiff, show (2 : ZMod 2) = 0 from rfl, zero_mul, add_zero]
  calc
    polarForm f (x + y) z
      = (polarForm f (x + y) z + (polarForm f x z + polarForm f y z)) +
          (polarForm f x z + polarForm f y z) := by
        rw [add_assoc, zmod2_add_self, add_zero]
    _ = polarForm f x z + polarForm f y z := by rw [hsum, zero_add]

/-- For a quadratic Boolean function $f \in B_n$ with $f(0) = 0$, the polar form $B_f$ is
additive in its second argument. -/
theorem polarForm_add_right {n : ℕ} {f : BoolFun n} (hf : IsQuadraticBoolFun f) (hf0 : f 0 = 0)
    (x y z : Fin n → ZMod 2) :
    polarForm f x (y + z) = polarForm f x y + polarForm f x z := by
  rw [polarForm_comm f x (y + z), polarForm_add_left hf hf0 y z x,
    polarForm_comm f y x, polarForm_comm f z x]

/-- The radical $\mathrm{rad}(B_f) = \{y \in \mathbb{F}_2^n : \forall x \in \mathbb{F}_2^n,
B_f(x, y) = 0\}$ of the polar form of $f \in B_n$, as a `Finset`. -/
def polarRadical {n : ℕ} (f : BoolFun n) : Finset (Fin n → ZMod 2) :=
  Finset.univ.filter (fun y : Fin n → ZMod 2 ↦ ∀ x : Fin n → ZMod 2, polarForm f x y = 0)

/-- Definitional formula for `polarRadical`. -/
theorem polarRadical_def {n : ℕ} (f : BoolFun n) :
    polarRadical f =
      Finset.univ.filter (fun y : Fin n → ZMod 2 ↦
        ∀ x : Fin n → ZMod 2, polarForm f x y = 0) := by rfl

/-- Membership characterization for `polarRadical`. -/
@[simp, grind =] theorem mem_polarRadical_iff {n : ℕ} {f : BoolFun n} {y : Fin n → ZMod 2} :
    y ∈ polarRadical f ↔ ∀ x : Fin n → ZMod 2, polarForm f x y = 0 := by
  rw [polarRadical_def]
  simp

/-- If $f(0) = 0$, then $0 \in \mathrm{polarRadical}(f)$. -/
theorem zero_mem_polarRadical {n : ℕ} {f : BoolFun n} (hf0 : f 0 = 0) :
    (0 : Fin n → ZMod 2) ∈ polarRadical f :=
  mem_polarRadical_iff.mpr (polarForm_zero_right hf0)

/-- If $f \in B_n$ is quadratic with $f(0) = 0$, then $\mathrm{polarRadical}(f)$ is closed under
addition. -/
theorem add_mem_polarRadical {n : ℕ} {f : BoolFun n} (hf : IsQuadraticBoolFun f) (hf0 : f 0 = 0)
    {y₁ y₂ : Fin n → ZMod 2} (hy₁ : y₁ ∈ polarRadical f) (hy₂ : y₂ ∈ polarRadical f) :
    y₁ + y₂ ∈ polarRadical f := by
  rw [mem_polarRadical_iff] at hy₁ hy₂ ⊢
  intro x
  rw [polarForm_add_right hf hf0, hy₁ x, hy₂ x, add_zero]

/-- For a quadratic Boolean function $f \in B_n$ with $f(0) = 0$, the radical of its polar form
bundled as an $\mathbb{F}_2$-linear subspace of $\mathbb{F}_2^n$. -/
def polarRadicalSubmodule {n : ℕ} (f : BoolFun n) (hf : IsQuadraticBoolFun f) (hf0 : f 0 = 0) :
    Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := {y | y ∈ polarRadical f}
  zero_mem' := zero_mem_polarRadical hf0
  add_mem' := add_mem_polarRadical hf hf0
  smul_mem' := fun c y hy ↦ by
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · rw [zero_smul]; exact zero_mem_polarRadical hf0
    · rw [one_smul]; exact hy

/-- Membership in `polarRadicalSubmodule` coincides with membership in `polarRadical`. -/
@[simp, grind =] theorem mem_polarRadicalSubmodule_iff {n : ℕ} {f : BoolFun n}
    (hf : IsQuadraticBoolFun f) (hf0 : f 0 = 0) {y : Fin n → ZMod 2} :
    y ∈ polarRadicalSubmodule f hf hf0 ↔ y ∈ polarRadical f := Iff.rfl

/-- For a quadratic Boolean function $f \in B_n$ with $f(0) = 0$, the polar form $B_f$ bundled as
an $\mathbb{F}_2$-bilinear map `LinearMap`. -/
def polarFormLinear {n : ℕ} {f : BoolFun n} (hf : IsQuadraticBoolFun f) (hf0 : f 0 = 0) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] ((Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) where
  toFun x :=
    { toFun := fun y ↦ polarForm f x y
      map_add' := fun y₁ y₂ ↦ polarForm_add_right hf hf0 x y₁ y₂
      map_smul' := fun c y ↦ by
        rcases zmod2_eq_zero_or_one c with rfl | rfl
        · simp [polarForm_zero_right hf0]
        · simp }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ polarForm_add_left hf hf0 x₁ x₂ y
  map_smul' c x := LinearMap.ext fun y ↦ by
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp [polarForm_zero_left hf0]
    · simp

/-- The kernel of `polarFormLinear` coincides with `polarRadicalSubmodule`. -/
theorem ker_polarFormLinear {n : ℕ} {f : BoolFun n} (hf : IsQuadraticBoolFun f) (hf0 : f 0 = 0) :
    LinearMap.ker (polarFormLinear hf hf0) = polarRadicalSubmodule f hf hf0 := by
  ext y
  rw [LinearMap.mem_ker, mem_polarRadicalSubmodule_iff, mem_polarRadical_iff]
  constructor
  · intro hy x
    have hx := DFunLike.congr_fun hy x
    simpa [polarFormLinear, polarForm_comm] using hx
  · intro hy
    refine LinearMap.ext fun x ↦ ?_
    simpa [polarFormLinear, polarForm_comm] using hy x

/-- On $\mathrm{polarRadical}(f)$, a Boolean function $f$ is additive:
$f(y_1 + y_2) = f(y_1) + f(y_2)$. -/
theorem apply_add_of_mem_polarRadical {n : ℕ} {f : BoolFun n} {y₁ y₂ : Fin n → ZMod 2}
    (hy₂ : y₂ ∈ polarRadical f) :
    f (y₁ + y₂) = f y₁ + f y₂ := by
  have h0 : f (y₁ + y₂) + (f y₁ + f y₂) = 0 := by
    rw [← add_assoc, ← polarForm_def, mem_polarRadical_iff.mp hy₂ y₁]
  calc
    f (y₁ + y₂) = (f (y₁ + y₂) + (f y₁ + f y₂)) + (f y₁ + f y₂) := by
      rw [add_assoc, zmod2_add_self, add_zero]
    _ = f y₁ + f y₂ := by rw [h0, zero_add]

/-- The polar rank $n - \dim_{\mathbb{F}_2} \mathrm{rad}(B_f)$ of a Boolean function $f \in B_n$,
defined as $n - \lfloor \log_2 |\mathrm{polarRadical}(f)| \rfloor$. -/
def polarRank {n : ℕ} (f : BoolFun n) : ℕ :=
  n - Nat.log 2 (polarRadical f).card

/-- Definitional formula for `polarRank`. -/
theorem polarRank_def {n : ℕ} (f : BoolFun n) :
    polarRank f = n - Nat.log 2 (polarRadical f).card := by rfl

/-- The polar rank of an $n$-variable Boolean function is at most $n$. -/
theorem polarRank_le {n : ℕ} (f : BoolFun n) : polarRank f ≤ n :=
  Nat.sub_le _ _

/-! ### 2. Walsh spectrum, radical dimension, affine support, and Lemma 2 -/

private lemma sum_zmod2SignInt_polarForm_eq {n : ℕ} {f : BoolFun n} (hf : IsQuadraticBoolFun f)
    (hf0 : f 0 = 0) (y : Fin n → ZMod 2) :
    (∑ x : Fin n → ZMod 2, zmod2SignInt (polarForm f x y)) =
      if y ∈ polarRadical f then (2 : ℤ) ^ n else 0 := by
  by_cases hy : y ∈ polarRadical f
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hy hn)]
    have h0 : ∀ x : Fin n → ZMod 2, polarForm f x y = 0 := mem_polarRadical_iff.mp hy
    simp [h0, Finset.card_univ, ZMod.card]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hy h))]
    rw [mem_polarRadical_iff] at hy
    push Not at hy
    obtain ⟨x₀, hx₀⟩ := hy
    have hx₀1 : polarForm f x₀ y = 1 := by
      rcases zmod2_eq_zero_or_one (polarForm f x₀ y) with h0 | h1
      · exact False.elim (hx₀ h0)
      · exact h1
    have hneg : (∑ x : Fin n → ZMod 2, zmod2SignInt (polarForm f x y)) =
        -(∑ x : Fin n → ZMod 2, zmod2SignInt (polarForm f x y)) := by
      conv_lhs =>
        rw [← Equiv.sum_comp (Equiv.addRight x₀) (fun x ↦ zmod2SignInt (polarForm f x y))]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change zmod2SignInt (polarForm f (x + x₀) y) = -zmod2SignInt (polarForm f x y)
      rw [polarForm_add_left hf hf0, hx₀1, zmod2SignInt_add, zmod2SignInt_one, mul_neg_one]
    omega

/-- For a quadratic Boolean function $f \in B_n$ with $f(0) = 0$ and any
$\omega \in \mathbb{F}_2^n$,
$W_f(\omega)^2 = 2^n \sum_{y \in \mathrm{rad}(B_f)} (-1)^{f(y) + \omega \cdot y}$. -/
theorem walshTransform_sq_eq_two_pow_mul_sum_polarRadical {n : ℕ} {f : BoolFun n}
    (hf : IsQuadraticBoolFun f) (hf0 : f 0 = 0) (ω : Fin n → ZMod 2) :
    walshTransform f ω ^ 2 =
      (2 : ℤ) ^ n * ∑ y ∈ polarRadical f, zmod2SignInt (f y + dotProduct ω y) := by
  rw [sq, walshTransform_def, Finset.sum_mul]
  have hshift : ∀ x : Fin n → ZMod 2,
      (zmod2SignInt (f x + dotProduct ω x) *
        ∑ z : Fin n → ZMod 2, zmod2SignInt (f z + dotProduct ω z)) =
      ∑ y : Fin n → ZMod 2,
        zmod2SignInt (f y + dotProduct ω y) * zmod2SignInt (polarForm f x y) := by
    intro x
    rw [Finset.mul_sum,
      ← Equiv.sum_comp (Equiv.addLeft x)
        (fun z ↦ zmod2SignInt (f x + dotProduct ω x) * zmod2SignInt (f z + dotProduct ω z))]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    change zmod2SignInt (f x + dotProduct ω x) *
        zmod2SignInt (f (x + y) + dotProduct ω (x + y)) =
      zmod2SignInt (f y + dotProduct ω y) * zmod2SignInt (polarForm f x y)
    rw [← zmod2SignInt_add, ← zmod2SignInt_add, dotProduct_add, polarForm_def]
    congr 1
    calc
      (f x + dotProduct ω x) + (f (x + y) + (dotProduct ω x + dotProduct ω y))
        = (f x + dotProduct ω x) + (f (x + y) + (dotProduct ω x + dotProduct ω y)) +
            (2 : ZMod 2) * f y := by
          rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, add_zero]
      _ = (f y + dotProduct ω y) + (f (x + y) + f x + f y) +
            (2 : ZMod 2) * dotProduct ω x := by ring
      _ = (f y + dotProduct ω y) + (f (x + y) + f x + f y) := by
          rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, add_zero]
  simp_rw [hshift]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_zmod2SignInt_polarForm_eq hf hf0, mul_ite, mul_zero]
  rw [← Finset.sum_filter, Finset.mul_sum]
  have hfilt : Finset.univ.filter (fun y ↦ y ∈ polarRadical f) = polarRadical f := by
    ext y; simp
  rw [hfilt]
  exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _

private lemma sum_polarRadical_zmod2SignInt_eq {n : ℕ} {f : BoolFun n} (hf : IsQuadraticBoolFun f)
    (hf0 : f 0 = 0) (ω : Fin n → ZMod 2) :
    (∑ y ∈ polarRadical f, zmod2SignInt (f y + dotProduct ω y)) =
      if ∀ y ∈ polarRadical f, f y + dotProduct ω y = 0 then
        ((polarRadical f).card : ℤ)
      else 0 := by
  by_cases hω : ∀ y ∈ polarRadical f, f y + dotProduct ω y = 0
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hω hn)]
    have h1 : ∀ y ∈ polarRadical f, zmod2SignInt (f y + dotProduct ω y) = 1 :=
      fun y hy ↦ by rw [hω y hy, zmod2SignInt_zero]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hω h))]
    push Not at hω
    obtain ⟨y₀, hy₀, hy₀_ne⟩ := hω
    have hy₀1 : f y₀ + dotProduct ω y₀ = 1 := by
      rcases zmod2_eq_zero_or_one (f y₀ + dotProduct ω y₀) with h0 | h1
      · exact False.elim (hy₀_ne h0)
      · exact h1
    have hmap : (polarRadical f).map (Equiv.addRight y₀).toEmbedding = polarRadical f := by
      ext y
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      refine ⟨?_, fun hy ↦ ⟨y + y₀, add_mem_polarRadical hf hf0 hy hy₀, vec_add_cancel_right y y₀⟩⟩
      rintro ⟨z, hz, rfl⟩
      exact add_mem_polarRadical hf hf0 hz hy₀
    have hneg : (∑ y ∈ polarRadical f, zmod2SignInt (f y + dotProduct ω y)) =
        -(∑ y ∈ polarRadical f, zmod2SignInt (f y + dotProduct ω y)) := by
      conv_lhs =>
        rw [← hmap, Finset.sum_map]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      change zmod2SignInt (f (y + y₀) + dotProduct ω (y + y₀)) =
        -zmod2SignInt (f y + dotProduct ω y)
      rw [apply_add_of_mem_polarRadical hy₀, dotProduct_add]
      have hre : (f y + f y₀) + (dotProduct ω y + dotProduct ω y₀) =
          (f y + dotProduct ω y) + (f y₀ + dotProduct ω y₀) := by ring
      rw [hre, hy₀1, zmod2SignInt_add, zmod2SignInt_one, mul_neg_one]
    omega

private lemma walshTransform_sq_of_isQuadraticBoolFun_ite {n : ℕ} {f : BoolFun n}
    (hf : IsQuadraticBoolFun f) (hf0 : f 0 = 0) (ω : Fin n → ZMod 2) :
    walshTransform f ω ^ 2 =
      if ∀ y ∈ polarRadical f, f y + dotProduct ω y = 0 then
        (2 : ℤ) ^ n * ((polarRadical f).card : ℤ)
      else 0 := by
  rw [walshTransform_sq_eq_two_pow_mul_sum_polarRadical hf hf0,
    sum_polarRadical_zmod2SignInt_eq hf hf0, mul_ite, mul_zero]

private lemma walshTransform_ne_zero_iff_forall_polarRadical {n : ℕ} {f : BoolFun n}
    (hf : IsQuadraticBoolFun f) (hf0 : f 0 = 0) (ω : Fin n → ZMod 2) :
    walshTransform f ω ≠ 0 ↔ ∀ y ∈ polarRadical f, f y + dotProduct ω y = 0 := by
  have hpos_rad : 0 < (polarRadical f).card :=
    Finset.card_pos.mpr ⟨0, zero_mem_polarRadical hf0⟩
  have hsq := walshTransform_sq_of_isQuadraticBoolFun_ite hf hf0 ω
  by_cases hω : ∀ y ∈ polarRadical f, f y + dotProduct ω y = 0
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hω hn)] at hsq
    refine ⟨fun _ ↦ hω, fun _ h0 ↦ ?_⟩
    rw [h0, zero_pow (by omega)] at hsq
    have hpos : (0 : ℤ) < (2 : ℤ) ^ n * ((polarRadical f).card : ℤ) := by positivity
    omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hω h))] at hsq
    exact ⟨fun hne ↦ False.elim (hne (sq_eq_zero_iff.mp hsq)), fun h ↦ False.elim (hω h)⟩

private lemma card_walshTransform_ne_zero_mul_card_polarRadical {n : ℕ} {f : BoolFun n}
    (hf : IsQuadraticBoolFun f) (hf0 : f 0 = 0) :
    (Finset.univ.filter (fun ω : Fin n → ZMod 2 ↦ walshTransform f ω ≠ 0)).card *
      (polarRadical f).card = 2 ^ n := by
  have hfilt_eq : Finset.univ.filter (fun ω : Fin n → ZMod 2 ↦ walshTransform f ω ≠ 0) =
      Finset.univ.filter (fun ω : Fin n → ZMod 2 ↦
        ∀ y ∈ polarRadical f, f y + dotProduct ω y = 0) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact walshTransform_ne_zero_iff_forall_polarRadical hf hf0 ω
  have hparseval := sum_walshTransform_sq f
  simp_rw [walshTransform_sq_of_isQuadraticBoolFun_ite hf hf0] at hparseval
  rw [← Finset.sum_filter, Finset.sum_const, ← hfilt_eq, nsmul_eq_mul, ← mul_assoc,
    two_mul, pow_add] at hparseval
  have hnat : ((Finset.univ.filter (fun ω : Fin n → ZMod 2 ↦ walshTransform f ω ≠ 0)).card *
      2 ^ n * (polarRadical f).card : ℤ) = (2 ^ n * 2 ^ n : ℤ) := by
    simpa [mul_assoc] using hparseval
  have hnat' : (Finset.univ.filter (fun ω : Fin n → ZMod 2 ↦ walshTransform f ω ≠ 0)).card *
      (polarRadical f).card * 2 ^ n = 2 ^ n * 2 ^ n := by
    have : (Finset.univ.filter (fun ω : Fin n → ZMod 2 ↦ walshTransform f ω ≠ 0)).card *
        2 ^ n * (polarRadical f).card = 2 ^ n * 2 ^ n := by exact_mod_cast hnat
    linarith
  exact Nat.eq_of_mul_eq_mul_right (by positivity) hnat'

/-- For a quadratic Boolean function $f \in B_n$ with $f(0) = 0$, the cardinality of
$\mathrm{polarRadical}(f)$ is $2^{n - \mathrm{polarRank}(f)}$. -/
theorem card_polarRadical_eq_two_pow {n : ℕ} {f : BoolFun n} (hf : IsQuadraticBoolFun f)
    (hf0 : f 0 = 0) :
    (polarRadical f).card = 2 ^ (n - polarRank f) := by
  have hmul := card_walshTransform_ne_zero_mul_card_polarRadical hf hf0
  have hdvd : (polarRadical f).card ∣ 2 ^ n := ⟨_, by rw [mul_comm, hmul]⟩
  obtain ⟨d, hd_le, hd_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  have hlog : Nat.log 2 (polarRadical f).card = d := by
    rw [hd_eq, Nat.log_pow (by omega)]
  rw [polarRank_def, hlog, Nat.sub_sub_self hd_le, hd_eq]

private lemma even_of_sq_eq_two_pow_nat : ∀ (m a : ℕ), a ^ 2 = 2 ^ m → Even m
  | 0, _, _ => Even.zero
  | 1, a, h => by
    rw [pow_one] at h
    by_cases ha : a ≤ 1
    · have : a ^ 2 ≤ 1 := by nlinarith
      omega
    · have : 4 ≤ a ^ 2 := by nlinarith
      omega
  | m + 2, a, h => by
    have heven_sq : Even (a ^ 2) := by rw [h, pow_succ']; exact even_two_mul _
    obtain ⟨b, rfl⟩ := (Nat.even_pow.mp heven_sq).1
    have hb : b ^ 2 = 2 ^ m := by
      have h4 : 4 * b ^ 2 = 4 * 2 ^ m := by
        calc
          4 * b ^ 2 = (b + b) ^ 2 := by ring
          _ = 2 ^ (m + 2) := h
          _ = 4 * 2 ^ m := by ring
      omega
    exact (even_of_sq_eq_two_pow_nat m b hb).add (by decide : Even 2)

/-- For a quadratic Boolean function $f \in B_n$ with $f(0) = 0$, the number of vectors
$\omega \in \mathbb{F}_2^n$ with $W_f(\omega) \neq 0$ equals $2^{\mathrm{polarRank}(f)}$. -/
theorem card_walshTransform_ne_zero_of_isQuadraticBoolFun {n : ℕ} {f : BoolFun n}
    (hf : IsQuadraticBoolFun f) (hf0 : f 0 = 0) :
    (Finset.univ.filter (fun ω : Fin n → ZMod 2 ↦ walshTransform f ω ≠ 0)).card =
      2 ^ polarRank f := by
  have hmul := card_walshTransform_ne_zero_mul_card_polarRadical hf hf0
  rw [card_polarRadical_eq_two_pow hf hf0] at hmul
  have hpow : 2 ^ n = 2 ^ polarRank f * 2 ^ (n - polarRank f) := by
    rw [← pow_add, Nat.add_sub_of_le (polarRank_le f)]
  rw [hpow] at hmul
  exact Nat.eq_of_mul_eq_mul_right (by positivity) hmul

/-- For a quadratic Boolean function $f \in B_n$ with $f(0) = 0$, the $\mathbb{F}_2$-dimension of
$\mathrm{polarRadicalSubmodule}(f)$ is $n - \mathrm{polarRank}(f)$. -/
theorem finrank_polarRadicalSubmodule {n : ℕ} {f : BoolFun n} (hf : IsQuadraticBoolFun f)
    (hf0 : f 0 = 0) :
    Module.finrank (ZMod 2) (polarRadicalSubmodule f hf hf0) = n - polarRank f := by
  have hnatCard : Nat.card (polarRadicalSubmodule f hf hf0) =
      2 ^ Module.finrank (ZMod 2) (polarRadicalSubmodule f hf hf0) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := polarRadicalSubmodule f hf hf0),
      Nat.card_zmod]
  have hset : (polarRadicalSubmodule f hf hf0 : Set (Fin n → ZMod 2)) =
      (polarRadical f : Set (Fin n → ZMod 2)) := by
    ext y
    exact mem_polarRadicalSubmodule_iff hf hf0
  have hcard : Nat.card (polarRadicalSubmodule f hf hf0) = 2 ^ (n - polarRank f) := by
    rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, hset, Set.ncard_coe_finset,
      card_polarRadical_eq_two_pow hf hf0]
  rw [hcard] at hnatCard
  exact (Nat.pow_right_injective (by decide : 1 < 2) hnatCard).symm

/-- For a quadratic Boolean function $f \in B_n$ with $f(0) = 0$, the $\mathbb{F}_2$-dimension of
the Euclidean dual $\mathrm{rad}(B_f)^\perp$ is $\mathrm{polarRank}(f)$. -/
theorem finrank_euclideanDual_polarRadicalSubmodule {n : ℕ} {f : BoolFun n}
    (hf : IsQuadraticBoolFun f) (hf0 : f 0 = 0) :
    Module.finrank (ZMod 2) (polarRadicalSubmodule f hf hf0).euclideanDual = polarRank f := by
  have hsum := Submodule.finrank_add_finrank_euclideanDual (polarRadicalSubmodule f hf hf0)
  rw [Fintype.card_fin, finrank_polarRadicalSubmodule hf hf0] at hsum
  have hle := polarRank_le f
  omega

/-- For a quadratic Boolean function $f \in B_n$ with $f(0) = 0$, the Walsh support
$\{\omega \in \mathbb{F}_2^n : W_f(\omega) \neq 0\}$ is an affine subspace of $\mathbb{F}_2^n$
with direction $\mathrm{rad}(B_f)^\perp$, dimension $\mathrm{polarRank}(f)$, and cardinality
$2^{\mathrm{polarRank}(f)}$. -/
theorem exists_affineSubspace_support_walshTransform_of_isQuadraticBoolFun {n : ℕ}
    {f : BoolFun n} (hf : IsQuadraticBoolFun f) (hf0 : f 0 = 0) :
    ∃ A : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
      A.direction = (polarRadicalSubmodule f hf hf0).euclideanDual ∧
      (∀ ω : Fin n → ZMod 2, walshTransform f ω ≠ 0 ↔ ω ∈ A) ∧
      Module.finrank (ZMod 2) A.direction = polarRank f ∧
      Nat.card A = 2 ^ polarRank f := by
  have hpos :
      0 < (Finset.univ.filter (fun ω : Fin n → ZMod 2 ↦ walshTransform f ω ≠ 0)).card := by
    rw [card_walshTransform_ne_zero_of_isQuadraticBoolFun hf hf0]
    positivity
  obtain ⟨ω₀, hω₀⟩ := Finset.card_pos.mp hpos
  have hω₀_ne : walshTransform f ω₀ ≠ 0 := (Finset.mem_filter.mp hω₀).2
  have hω₀_rad : ∀ y ∈ polarRadical f, f y + dotProduct ω₀ y = 0 :=
    (walshTransform_ne_zero_iff_forall_polarRadical hf hf0 ω₀).mp hω₀_ne
  let A : AffineSubspace (ZMod 2) (Fin n → ZMod 2) :=
    AffineSubspace.mk' ω₀ (polarRadicalSubmodule f hf hf0).euclideanDual
  have hdir : A.direction = (polarRadicalSubmodule f hf hf0).euclideanDual :=
    AffineSubspace.direction_mk' _ _
  have hmem : ∀ ω : Fin n → ZMod 2, walshTransform f ω ≠ 0 ↔ ω ∈ A := by
    intro ω
    rw [walshTransform_ne_zero_iff_forall_polarRadical hf hf0 ω, AffineSubspace.mem_mk',
      Submodule.mem_euclideanDual']
    refine ⟨fun hω y hy ↦ ?_, fun hA y hy ↦ ?_⟩
    · have hy' : y ∈ polarRadical f := (mem_polarRadicalSubmodule_iff hf hf0).mp hy
      have h0 := hω₀_rad y hy'
      have h1 := hω y hy'
      have hsub : ω -ᵥ ω₀ = ω - ω₀ := rfl
      rw [hsub, sub_dotProduct, show dotProduct ω y = -f y from eq_neg_of_add_eq_zero_right h1,
        show dotProduct ω₀ y = -f y from eq_neg_of_add_eq_zero_right h0, sub_self]
    · have hy' : y ∈ polarRadicalSubmodule f hf hf0 := (mem_polarRadicalSubmodule_iff hf hf0).mpr hy
      have h0 := hω₀_rad y hy
      have hdot := hA y hy'
      have hsub : ω -ᵥ ω₀ = ω - ω₀ := rfl
      rw [hsub, sub_dotProduct, sub_eq_zero] at hdot
      rw [hdot, h0]
  have hfinrank : Module.finrank (ZMod 2) A.direction = polarRank f := by
    rw [hdir]
    exact finrank_euclideanDual_polarRadicalSubmodule hf hf0
  have hset : (A : Set (Fin n → ZMod 2)) =
      (Finset.univ.filter (fun ω : Fin n → ZMod 2 ↦ walshTransform f ω ≠ 0) :
        Set (Fin n → ZMod 2)) := by
    ext ω
    simp [SetLike.mem_coe, hmem ω]
  have hcard : Nat.card A = 2 ^ polarRank f := by
    rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, hset, Set.ncard_coe_finset,
      card_walshTransform_ne_zero_of_isQuadraticBoolFun hf hf0]
  exact ⟨A, hdir, hmem, hfinrank, hcard⟩

/-- For a quadratic Boolean function $f \in B_n$ with $f(0) = 0$, its polar rank is always even. -/
theorem even_polarRank {n : ℕ} {f : BoolFun n} (hf : IsQuadraticBoolFun f) (hf0 : f 0 = 0) :
    Even (polarRank f) := by
  have hcard := card_walshTransform_ne_zero_of_isQuadraticBoolFun hf hf0
  have hpos :
      0 < (Finset.univ.filter (fun ω : Fin n → ZMod 2 ↦ walshTransform f ω ≠ 0)).card := by
    rw [hcard]; positivity
  obtain ⟨ω₀, hω₀⟩ := Finset.card_pos.mp hpos
  have hne : walshTransform f ω₀ ≠ 0 := (Finset.mem_filter.mp hω₀).2
  have hsq := walshTransform_sq_of_isQuadraticBoolFun_ite hf hf0 ω₀
  have hcond : ∀ y ∈ polarRadical f, f y + dotProduct ω₀ y = 0 :=
    (walshTransform_ne_zero_iff_forall_polarRadical hf hf0 ω₀).mp hne
  rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hcond hn), card_polarRadical_eq_two_pow hf hf0,
    ← Int.natAbs_sq] at hsq
  have hnat : (walshTransform f ω₀).natAbs ^ 2 = 2 ^ (n + (n - polarRank f)) := by
    rw [pow_add]
    exact_mod_cast hsq
  have heven := even_of_sq_eq_two_pow_nat (n + (n - polarRank f)) (walshTransform f ω₀).natAbs hnat
  have hle : polarRank f ≤ n := polarRank_le f
  rcases heven with ⟨k, hk⟩
  refine ⟨n - k, ?_⟩
  omega

/-- For a quadratic Boolean function $f \in B_n$ with $f(0) = 0$ and polar rank $2r$, every
nonzero Walsh coefficient $W_f(\omega)$ has magnitude $|W_f(\omega)| = 2^{n - r}$. -/
theorem abs_walshTransform_of_isQuadraticBoolFun {n r : ℕ} {f : BoolFun n}
    (hf : IsQuadraticBoolFun f) (hf0 : f 0 = 0) (hr : polarRank f = 2 * r)
    {ω : Fin n → ZMod 2} (hω : walshTransform f ω ≠ 0) :
    |walshTransform f ω| = (2 : ℤ) ^ (n - r) := by
  have hle : 2 * r ≤ n := hr ▸ polarRank_le f
  have hsq := walshTransform_sq_of_isQuadraticBoolFun_ite hf hf0 ω
  have hcond : ∀ y ∈ polarRadical f, f y + dotProduct ω y = 0 :=
    (walshTransform_ne_zero_iff_forall_polarRadical hf hf0 ω).mp hω
  rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hcond hn), card_polarRadical_eq_two_pow hf hf0,
    hr] at hsq
  have hpow : (2 : ℤ) ^ n * ((2 ^ (n - 2 * r) : ℕ) : ℤ) = ((2 : ℤ) ^ (n - r)) ^ 2 := by
    push_cast
    rw [← pow_add, ← pow_mul]
    congr 1; omega
  have hnonneg : (0 : ℤ) ≤ (2 : ℤ) ^ (n - r) := by positivity
  rw [hpow, sq_eq_sq_iff_abs_eq_abs, abs_of_nonneg hnonneg] at hsq
  exact hsq

/-- For a quadratic Boolean function $f \in B_n$ with $f(0) = 0$ and polar rank $2r$, the sum of
all absolute Walsh coefficients is $\sum_{\omega \in \mathbb{F}_2^n} |W_f(\omega)| = 2^{n + r}$. -/
theorem sum_abs_walshTransform_of_isQuadraticBoolFun {n r : ℕ} {f : BoolFun n}
    (hf : IsQuadraticBoolFun f) (hf0 : f 0 = 0) (hr : polarRank f = 2 * r) :
    (∑ ω : Fin n → ZMod 2, |walshTransform f ω|) = (2 : ℤ) ^ (n + r) := by
  have hle : 2 * r ≤ n := hr ▸ polarRank_le f
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun ω : Fin n → ZMod 2 ↦ walshTransform f ω ≠ 0)]
  have hzero : (∑ ω ∈ Finset.univ.filter (fun ω : Fin n → ZMod 2 ↦ ¬ walshTransform f ω ≠ 0),
      |walshTransform f ω|) = 0 := by
    refine Finset.sum_eq_zero fun ω hω ↦ ?_
    have h0 : walshTransform f ω = 0 := not_not.mp (Finset.mem_filter.mp hω).2
    simp [h0]
  rw [hzero, add_zero]
  have hconst : ∀ ω ∈ Finset.univ.filter (fun ω : Fin n → ZMod 2 ↦ walshTransform f ω ≠ 0),
      |walshTransform f ω| = (2 : ℤ) ^ (n - r) := fun ω hω ↦
    abs_walshTransform_of_isQuadraticBoolFun hf hf0 hr (Finset.mem_filter.mp hω).2
  rw [Finset.sum_congr rfl hconst, Finset.sum_const,
    card_walshTransform_ne_zero_of_isQuadraticBoolFun hf hf0, hr, nsmul_eq_mul]
  push_cast
  rw [← pow_add]
  congr 1; omega

/-- For a quadratic Boolean function $f \in B_n$ ($n \ge 1$) with $f(0) = 0$ and polar rank $2r$,
its Hamming weight satisfies
$\mathrm{wt}(f) \in \{2^{n - 1}, 2^{n - 1} - 2^{n - r - 1}, 2^{n - 1} + 2^{n - r - 1}\}$. -/
theorem hammingNorm_mem_of_isQuadraticBoolFun {n r : ℕ} (hn : 1 ≤ n) {f : BoolFun n}
    (hf : IsQuadraticBoolFun f) (hf0 : f 0 = 0) (hr : polarRank f = 2 * r) :
    hammingNorm f ∈ ({2 ^ (n - 1), 2 ^ (n - 1) - 2 ^ (n - r - 1),
      2 ^ (n - 1) + 2 ^ (n - r - 1)} : Finset ℕ) := by
  have hle : 2 * r ≤ n := hr ▸ polarRank_le f
  have h0 := walshTransform_zero_eq f
  have hpow_n : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases hw0 : walshTransform f 0 = 0
  · left
    rw [hw0, hpow_n] at h0
    have hcast : (hammingNorm f : ℤ) = ((2 ^ (n - 1) : ℕ) : ℤ) := by push_cast; omega
    exact_mod_cast hcast
  · right
    have habs := abs_walshTransform_of_isQuadraticBoolFun hf hf0 hr hw0
    have hnr_pos : 1 ≤ n - r := by omega
    have hpow_nr : (2 : ℤ) ^ (n - r) = 2 * (2 : ℤ) ^ (n - r - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hnr_pos, pow_succ']
    have hge : 2 ^ (n - r - 1) ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    rcases eq_or_eq_neg_of_abs_eq habs with hpos | hneg
    · left
      rw [hpos, hpow_n, hpow_nr] at h0
      have hcast : (hammingNorm f : ℤ) = ((2 ^ (n - 1) - 2 ^ (n - r - 1) : ℕ) : ℤ) := by
        rw [Nat.cast_sub hge]; push_cast; omega
      exact_mod_cast hcast
    · right
      rw [hneg, hpow_n, hpow_nr] at h0
      have hcast : (hammingNorm f : ℤ) = ((2 ^ (n - 1) + 2 ^ (n - r - 1) : ℕ) : ℤ) := by
        push_cast; omega
      exact_mod_cast hcast

/-- If $f \in B_n$ ($n \ge 1$) is quadratic with $f(0) = 0$ and $\mathrm{polarRank}(f) = 0$, then
$\mathrm{wt}(f) \in \{0, 2^{n - 1}\}$. -/
theorem hammingNorm_mem_of_isQuadraticBoolFun_of_polarRank_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {f : BoolFun n} (hf : IsQuadraticBoolFun f) (hf0 : f 0 = 0) (hr : polarRank f = 0) :
    hammingNorm f ∈ ({0, 2 ^ (n - 1)} : Finset ℕ) := by
  have hmem := hammingNorm_mem_of_isQuadraticBoolFun hn hf hf0 (r := 0) (by simpa using hr)
  simp only [Nat.sub_zero, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
  rcases hmem with h1 | h2 | h3
  · exact Or.inr h1
  · rw [Nat.sub_self] at h2; exact Or.inl h2
  · exfalso
    have hlt : f 0 ≠ 1 := by rw [hf0]; decide
    have hnot : (0 : Fin n → ZMod 2) ∉ boolSupp f := by simp [hlt]
    have hcard_lt : (boolSupp f).card < (Finset.univ : Finset (Fin n → ZMod 2)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun h ↦ hnot (h ▸ Finset.mem_univ 0)⟩)
    rw [card_boolSupp_eq_hammingNorm, Finset.card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin] at hcard_lt
    have hpow : 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n := by
      conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ', two_mul]
    omega

/-- The rank of the polar bilinear map `polarFormLinear hf hf0` equals `polarRank f`. -/
theorem finrank_range_polarFormLinear {n : ℕ} {f : BoolFun n} (hf : IsQuadraticBoolFun f)
    (hf0 : f 0 = 0) :
    Module.finrank (ZMod 2) (LinearMap.range (polarFormLinear hf hf0)) = polarRank f := by
  have hsum := LinearMap.finrank_range_add_finrank_ker (polarFormLinear hf hf0)
  rw [ker_polarFormLinear hf hf0, finrank_polarRadicalSubmodule hf hf0,
    Module.finrank_fin_fun] at hsum
  have hle := polarRank_le f
  omega

/-! ### 3. Explicit non-vacuity witnesses for Lemma 2 and quadratic polar rank $6$ -/

private lemma not_isAffineBoolFun_of_polarForm_ne {n : ℕ} {f : BoolFun n} (hf0 : f 0 = 0)
    {x y : Fin n → ZMod 2} (hne : polarForm f x y ≠ 0) : ¬ IsAffineBoolFun f := by
  intro haff
  obtain ⟨ω, c, hωc⟩ := (isAffineBoolFun_iff_exists_dotProduct_add_const f).mp haff
  have hc0 : c = 0 := by simpa [hωc 0] using hf0
  apply hne
  rw [polarForm_def, hωc (x + y), hωc x, hωc y, hc0, dotProduct_add]
  ring_nf
  rw [show (2 : ZMod 2) = 0 from rfl]
  simp

private lemma isQuadraticBoolFun_threePairs {n : ℕ} (hn : 6 ≤ n) :
    IsQuadraticBoolFun (fun x : Fin n → ZMod 2 ↦
      x ⟨0, by omega⟩ * x ⟨1, by omega⟩ + x ⟨2, by omega⟩ * x ⟨3, by omega⟩ +
        x ⟨4, by omega⟩ * x ⟨5, by omega⟩) := by
  rw [isQuadraticBoolFun_iff]
  let P : MvPolynomial (Fin n) (ZMod 2) :=
    MvPolynomial.X ⟨0, by omega⟩ * MvPolynomial.X ⟨1, by omega⟩ +
      MvPolynomial.X ⟨2, by omega⟩ * MvPolynomial.X ⟨3, by omega⟩ +
      MvPolynomial.X ⟨4, by omega⟩ * MvPolynomial.X ⟨5, by omega⟩
  have heval : (fun x : Fin n → ZMod 2 ↦
      x ⟨0, by omega⟩ * x ⟨1, by omega⟩ + x ⟨2, by omega⟩ * x ⟨3, by omega⟩ +
        x ⟨4, by omega⟩ * x ⟨5, by omega⟩) = fun x ↦ MvPolynomial.eval x P := by
    ext x; simp [P]
  have hdeg : P.totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le
      ((MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
  rw [heval]
  exact (BooleanFunction.algebraicDegree_eval_le_totalDegree P).trans hdeg

/-- Non-affine $6$-variable quadratic Boolean function $x_0 x_1 + x_2 x_3 + x_4 x_5$ with
polar rank $6$ and zero radical, witnessing non-vacuity of Lemma 2 at $n = 6, r = 3$. -/
def quadSixWitness : BoolFun 6 :=
  fun x ↦ x 0 * x 1 + x 2 * x 3 + x 4 * x 5

/-- Definitional formula for `quadSixWitness`. -/
theorem quadSixWitness_def :
    quadSixWitness = (fun x : Fin 6 → ZMod 2 ↦ x 0 * x 1 + x 2 * x 3 + x 4 * x 5) := by rfl

/-- `quadSixWitness` vanishes at `0`. -/
theorem quadSixWitness_zero : quadSixWitness 0 = 0 := by
  simp [quadSixWitness]

/-- `quadSixWitness` is quadratic (`IsQuadraticBoolFun`). -/
theorem isQuadraticBoolFun_quadSixWitness : IsQuadraticBoolFun quadSixWitness :=
  isQuadraticBoolFun_threePairs (by decide)

/-- `quadSixWitness` is not affine. -/
theorem not_isAffineBoolFun_quadSixWitness : ¬ IsAffineBoolFun quadSixWitness := by
  refine not_isAffineBoolFun_of_polarForm_ne quadSixWitness_zero
    (x := Pi.single 0 1) (y := Pi.single 1 1) ?_
  decide

private lemma polarForm_quadSixWitness (x y : Fin 6 → ZMod 2) :
    polarForm quadSixWitness x y =
      x 0 * y 1 + x 1 * y 0 + (x 2 * y 3 + x 3 * y 2) + (x 4 * y 5 + x 5 * y 4) := by
  simp only [polarForm_def, quadSixWitness, Pi.add_apply]
  ring_nf
  rw [show (2 : ZMod 2) = 0 from rfl]
  simp

/-- The polar radical of `quadSixWitness` is trivial (`{0}`). -/
theorem polarRadical_quadSixWitness : polarRadical quadSixWitness = {0} := by
  ext y
  rw [mem_polarRadical_iff, Finset.mem_singleton]
  refine ⟨fun hy ↦ ?_, fun hy x ↦ by rw [hy, polarForm_zero_right quadSixWitness_zero]⟩
  have h0 := hy (Pi.single 0 1)
  have h1 := hy (Pi.single 1 1)
  have h2 := hy (Pi.single 2 1)
  have h3 := hy (Pi.single 3 1)
  have h4 := hy (Pi.single 4 1)
  have h5 := hy (Pi.single 5 1)
  simp only [polarForm_quadSixWitness, Pi.single_apply] at h0 h1 h2 h3 h4 h5
  ext i
  fin_cases i <;> simp_all

/-- `quadSixWitness` has exact polar rank `6` (`r = 3`). -/
theorem polarRank_quadSixWitness : polarRank quadSixWitness = 6 := by
  rw [polarRank_def, polarRadical_quadSixWitness, Finset.card_singleton]
  decide

/-- Non-affine $7$-variable quadratic Boolean function $x_0 x_1 + x_2 x_3 + x_4 x_5$ with
$1$-dimensional radical $\langle e_7 \rangle$ and polar rank $6$. -/
def quadSevenWitness : BoolFun 7 :=
  fun x ↦ x 0 * x 1 + x 2 * x 3 + x 4 * x 5

/-- Definitional formula for `quadSevenWitness`. -/
theorem quadSevenWitness_def :
    quadSevenWitness = (fun x : Fin 7 → ZMod 2 ↦ x 0 * x 1 + x 2 * x 3 + x 4 * x 5) := by rfl

/-- `quadSevenWitness` vanishes at `0`. -/
theorem quadSevenWitness_zero : quadSevenWitness 0 = 0 := by
  simp [quadSevenWitness]

/-- `quadSevenWitness` is quadratic (`IsQuadraticBoolFun`). -/
theorem isQuadraticBoolFun_quadSevenWitness : IsQuadraticBoolFun quadSevenWitness :=
  isQuadraticBoolFun_threePairs (by decide)

/-- `quadSevenWitness` is not affine. -/
theorem not_isAffineBoolFun_quadSevenWitness : ¬ IsAffineBoolFun quadSevenWitness := by
  refine not_isAffineBoolFun_of_polarForm_ne quadSevenWitness_zero
    (x := Pi.single 0 1) (y := Pi.single 1 1) ?_
  decide

private lemma polarForm_quadSevenWitness (x y : Fin 7 → ZMod 2) :
    polarForm quadSevenWitness x y =
      x 0 * y 1 + x 1 * y 0 + (x 2 * y 3 + x 3 * y 2) + (x 4 * y 5 + x 5 * y 4) := by
  simp only [polarForm_def, quadSevenWitness, Pi.add_apply]
  ring_nf
  rw [show (2 : ZMod 2) = 0 from rfl]
  simp

/-- The polar radical of `quadSevenWitness` is `{0, e_7}` of cardinality `2`. -/
theorem polarRadical_quadSevenWitness :
    polarRadical quadSevenWitness = {0, Pi.single (Fin.last 6) 1} := by
  ext y
  rw [mem_polarRadical_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hy
    have h0 := hy (Pi.single 0 1)
    have h1 := hy (Pi.single 1 1)
    have h2 := hy (Pi.single 2 1)
    have h3 := hy (Pi.single 3 1)
    have h4 := hy (Pi.single 4 1)
    have h5 := hy (Pi.single 5 1)
    simp only [polarForm_quadSevenWitness, Pi.single_apply] at h0 h1 h2 h3 h4 h5
    rcases zmod2_eq_zero_or_one (y 6) with hy6 | hy6
    · left; ext i; fin_cases i <;> simp_all
    · right; ext i; fin_cases i <;> simp_all
  · rintro (rfl | rfl) x
    · exact polarForm_zero_right quadSevenWitness_zero x
    · simp [polarForm_quadSevenWitness]

/-- `quadSevenWitness` has exact polar rank `6` (`r = 3`). -/
theorem polarRank_quadSevenWitness : polarRank quadSevenWitness = 6 := by
  rw [polarRank_def, polarRadical_quadSevenWitness]
  have hne : (0 : Fin 7 → ZMod 2) ≠ Pi.single (Fin.last 6) 1 := by
    intro h0
    have h := congrFun h0 (Fin.last 6)
    rw [Pi.zero_apply, Pi.single_eq_same] at h
    exact zero_ne_one h
  rw [Finset.card_pair hne]
  decide

end Papers.arxiv_2610_17897
