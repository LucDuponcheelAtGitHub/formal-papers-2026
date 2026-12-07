module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Yong Su, "Solutions to several
   problems on infinite sumset configurations", arXiv:2610.39637 (v1),
   https://arxiv.org/abs/2610.39637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2610_39637.Defs

import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Integer-Valued Polynomials, Modular Residue Images, and Subadditive Density Unions

This module formalizes the polynomial, modular residue, and natural-density preliminaries from
Subsection 8.1 (`sections/integers_A2.tex`,
lines 17–150) of Shisheng Li and Yong Su, *Solutions to several problems on infinite sumset
configurations* (`arXiv:2610.39637v1`), proved completely under standard Lean axioms:

* **Class `\mathcal{P}` and ordered polynomial sumsets (`IsNatValuedRatPoly`, `IsIntValuedRatPoly`,
  `intEval`, `natEval`, `orderedPolySumset`, `revOrderedPolySumset`, `restrictedPolySumset`)**:
  rational polynomials mapping `ℕ_{≥ 1}` into `ℕ`, integer-valued rational polynomials on `ℤ`,
  and ordered/restricted polynomial sumset configurations.
* **Structural properties of `\mathcal{P}` (`lem_P`)**: Newton forward-difference extension from
  `ℕ_{≥ 1}` to `f(ℤ) ⊆ ℤ`, common positive integer denominators `D • f` in `ℤ[X]` and modular
  congruence `n ≡ n' [ZMOD D * k] → intEval f n ≡ intEval f n' [ZMOD k]`, positivity of leading
  coefficients and exact degree additivity `(f + g).degree = max f.degree g.degree`, and
  characterization `f = C c + C m * X` (`m : ℕ`, `c : ℤ`) when `f.degree ≤ 1`.
* **Vanishing modular residue density for degree `≥ 2` (`polyResidueImage`, `lem_Rk`,
  `lem_Rk_sInf`)**: proved unconditionally under standard Lean axioms via Hermite's permutation
  criterion over `ZMod p`, divergence of `∑_{p ≡ 1 (mod d)} 1 / p` from Dirichlet `L`-series
  lower bounds, and the Chinese remainder theorem.
* **Asymptotic subadditivity of countable natural-density unions (`HasNaturalDensity`,
  `hasNaturalDensity_periodic`, `lem_subadd`)**: diagonal union `S ⊆ posNatSet` absorbing every
  `E_j` up to a finite set with `Dynamics.upperNaturalDensity S ≤ ∑' j, δ j`.

## Main declarations

* `Papers.arxiv_2610_39637.IsNatValuedRatPoly`,
  `Papers.arxiv_2610_39637.IsIntValuedRatPoly`,
  `Papers.arxiv_2610_39637.intEval`, `Papers.arxiv_2610_39637.natEval`:
  polynomial classes and integer/natural evaluations.
* `Papers.arxiv_2610_39637.orderedPolySumset`,
  `Papers.arxiv_2610_39637.orderedIntPolySumset`,
  `Papers.arxiv_2610_39637.orderedNatPolySumset`,
  `Papers.arxiv_2610_39637.revOrderedPolySumset`,
  `Papers.arxiv_2610_39637.restrictedPolySumset`: ordered and restricted polynomial sumsets.
* `Papers.arxiv_2610_39637.lem_P`: integer-valuedness, denominator congruence, leading
  coefficient positivity, degree of sums, and affine-linear form in `\mathcal{P}`.
* `Papers.arxiv_2610_39637.polyResidueImage`, `Papers.arxiv_2610_39637.lem_Rk`,
  `Papers.arxiv_2610_39637.lem_Rk_sInf`: modular image `R_k(h)` and vanishing residue ratio
  infimum over `k ≥ 1`.
* `Papers.arxiv_2610_39637.HasNaturalDensity`,
  `Papers.arxiv_2610_39637.hasNaturalDensity_periodic`,
  `Papers.arxiv_2610_39637.lem_subadd`: natural density predicate, periodic residue-union
  densities, and countable almost-union upper-density bound.

## Source correspondence

* `sections/integers_A2.tex` (Subsection 8.1, lines 17–150):
  * Ordered polynomial sumsets and class `\mathcal{P}` (lines 18–39, 70–71):
    `IsNatValuedRatPoly`, `orderedPolySumset`, `revOrderedPolySumset`, `restrictedPolySumset`.
  * Lemma 8.4 (lines 100–119): `IsNatValuedRatPoly.isIntValuedRatPoly`,
    `exists_pos_nat_smul_intPoly`, `intEval_modEq_of_smul_intPoly`,
    `IsNatValuedRatPoly.leadingCoeff_pos`, `IsNatValuedRatPoly.degree_add`,
    `IsNatValuedRatPoly.eq_linear`, `lem_P`.
  * Lemma 8.5 (lines 121–136): `polyResidueImage`, `lem_Rk`, `lem_Rk_sInf`.
  * Lemma 8.6 (lines 138–149): `HasNaturalDensity`, `lem_subadd`.

## Formalization Notes

None.
-/

public section

open Finset Filter Polynomial Set
open scoped Pointwise Topology

namespace Papers.arxiv_2610_39637

/-! ### 1. Class `\mathcal{P}`, Integer-Valued Rational Polynomials, and Ordered Sumsets -/

section Carriers

/-- Predicate expressing that `f ∈ ℚ[X]` maps every positive integer `n ≥ 1` into `ℕ`
(`\mathcal{P} = {f ∈ ℚ[x] : f(ℕ_{≥ 1}) ⊆ ℕ_0}`). -/
@[expose]
def IsNatValuedRatPoly (f : Polynomial ℚ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, f.eval (n : ℚ) = (m : ℚ)

theorem isNatValuedRatPoly_def (f : Polynomial ℚ) :
    IsNatValuedRatPoly f = (∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, f.eval (n : ℚ) = (m : ℚ)) := rfl

@[grind =]
lemma isNatValuedRatPoly_iff {f : Polynomial ℚ} :
    IsNatValuedRatPoly f ↔ ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, f.eval (n : ℚ) = (m : ℚ) := Iff.rfl

/-- Predicate expressing that `f ∈ ℚ[X]` takes integer values at all integers (`f(ℤ) ⊆ ℤ`). -/
@[expose]
def IsIntValuedRatPoly (f : Polynomial ℚ) : Prop :=
  ∀ z : ℤ, ∃ m : ℤ, f.eval (z : ℚ) = (m : ℚ)

theorem isIntValuedRatPoly_def (f : Polynomial ℚ) :
    IsIntValuedRatPoly f = (∀ z : ℤ, ∃ m : ℤ, f.eval (z : ℚ) = (m : ℚ)) := rfl

@[grind =]
lemma isIntValuedRatPoly_iff {f : Polynomial ℚ} :
    IsIntValuedRatPoly f ↔ ∀ z : ℤ, ∃ m : ℤ, f.eval (z : ℚ) = (m : ℚ) := Iff.rfl

/-- Integer evaluation `(f.eval (z : ℚ)).num` of a rational polynomial `f` at `z ∈ ℤ`; equals the
exact value `f(z)` whenever `f(z) ∈ ℤ`. -/
@[expose]
def intEval (f : Polynomial ℚ) (z : ℤ) : ℤ := (f.eval (z : ℚ)).num

theorem intEval_def (f : Polynomial ℚ) : intEval f = fun z : ℤ ↦ (f.eval (z : ℚ)).num := rfl

@[simp, grind =]
lemma intEval_apply (f : Polynomial ℚ) (z : ℤ) : intEval f z = (f.eval (z : ℚ)).num := rfl

/-- If `f.eval (z : ℚ) = (m : ℚ)` for `m : ℤ`, then `intEval f z = m`. -/
theorem intEval_eq_of_eval_eq {f : Polynomial ℚ} {z m : ℤ} (h : f.eval (z : ℚ) = (m : ℚ)) :
    intEval f z = m := by rw [intEval_apply, h, Rat.num_intCast]

/-- For an integer-valued polynomial `f`, `(intEval f z : ℚ) = f.eval (z : ℚ)` at every `z : ℤ`. -/
theorem intEval_coe_eq_eval {f : Polynomial ℚ} (hf : IsIntValuedRatPoly f) (z : ℤ) :
    (intEval f z : ℚ) = f.eval (z : ℚ) := by
  obtain ⟨m, hm⟩ := hf z; rw [intEval_eq_of_eval_eq hm, hm]

/-- Additivity of `intEval` on integer-valued rational polynomials. -/
theorem intEval_add {f g : Polynomial ℚ} (hf : IsIntValuedRatPoly f) (hg : IsIntValuedRatPoly g)
    (z : ℤ) : intEval (f + g) z = intEval f z + intEval g z :=
  intEval_eq_of_eval_eq (by
    rw [eval_add, ← intEval_coe_eq_eval hf z, ← intEval_coe_eq_eval hg z, Int.cast_add])

/-- Natural-number evaluation `(f.eval (n : ℚ)).num.toNat` of a rational polynomial `f` at
`n ∈ ℕ`; equals the exact value `f(n)` whenever `f(n) ∈ ℕ`. -/
@[expose]
def natEval (f : Polynomial ℚ) (n : ℕ) : ℕ := (f.eval (n : ℚ)).num.toNat

theorem natEval_def (f : Polynomial ℚ) : natEval f = fun n : ℕ ↦ (f.eval (n : ℚ)).num.toNat := rfl

@[simp, grind =]
lemma natEval_apply (f : Polynomial ℚ) (n : ℕ) : natEval f n = (f.eval (n : ℚ)).num.toNat := rfl

/-- If `f.eval (n : ℚ) = (m : ℚ)` for `m : ℕ`, then `natEval f n = m`. -/
theorem natEval_eq_of_eval_eq {f : Polynomial ℚ} {n m : ℕ} (h : f.eval (n : ℚ) = (m : ℚ)) :
    natEval f n = m := by rw [natEval_apply, h, Rat.num_natCast, Int.toNat_natCast]

/-- For `f ∈ \mathcal{P}` and `n ≥ 1`, `(natEval f n : ℚ) = f.eval (n : ℚ)`. -/
theorem natEval_coe_eq_eval {f : Polynomial ℚ} (hf : IsNatValuedRatPoly f) {n : ℕ}
    (hn : 1 ≤ n) : (natEval f n : ℚ) = f.eval (n : ℚ) := by
  obtain ⟨m, hm⟩ := hf n hn; rw [natEval_eq_of_eval_eq hm, hm]

/-- The zero polynomial belongs to `\mathcal{P}`. -/
theorem isNatValuedRatPoly_zero : IsNatValuedRatPoly 0 := fun _ _ ↦ ⟨0, by simp⟩

/-- Every nonnegative integer constant polynomial belongs to `\mathcal{P}`. -/
theorem isNatValuedRatPoly_C_natCast (c : ℕ) : IsNatValuedRatPoly (C (c : ℚ)) :=
  fun _ _ ↦ ⟨c, by simp⟩

/-- The identity polynomial `X` belongs to `\mathcal{P}`. -/
theorem isNatValuedRatPoly_X : IsNatValuedRatPoly X := fun n _ ↦ ⟨n, by simp⟩

/-- `\mathcal{P}` is closed under addition. -/
theorem IsNatValuedRatPoly.add {f g : Polynomial ℚ} (hf : IsNatValuedRatPoly f)
    (hg : IsNatValuedRatPoly g) : IsNatValuedRatPoly (f + g) := fun n hn ↦ by
  obtain ⟨a, ha⟩ := hf n hn; obtain ⟨b, hb⟩ := hg n hn
  exact ⟨a + b, by rw [eval_add, ha, hb, Nat.cast_add]⟩

/-- `\mathcal{P}` is closed under multiplication. -/
theorem IsNatValuedRatPoly.mul {f g : Polynomial ℚ} (hf : IsNatValuedRatPoly f)
    (hg : IsNatValuedRatPoly g) : IsNatValuedRatPoly (f * g) := fun n hn ↦ by
  obtain ⟨a, ha⟩ := hf n hn; obtain ⟨b, hb⟩ := hg n hn
  exact ⟨a * b, by rw [eval_mul, ha, hb, Nat.cast_mul]⟩

/-- `\mathcal{P}` is closed under natural powers. -/
theorem IsNatValuedRatPoly.pow {f : Polynomial ℚ} (hf : IsNatValuedRatPoly f) (k : ℕ) :
    IsNatValuedRatPoly (f ^ k) := by
  induction k with
  | zero => simpa using isNatValuedRatPoly_C_natCast 1
  | succ k ih => simpa [pow_succ] using ih.mul hf

/-- Every polynomial with coefficients in `ℕ` maps into `\mathcal{P}` under `ℕ →+* ℚ`. -/
theorem isNatValuedRatPoly_map_natCast (p : Polynomial ℕ) :
    IsNatValuedRatPoly (p.map (Nat.castRingHom ℚ)) := fun n _ ↦ ⟨p.eval n, by simp⟩

/-- The binomial polynomial `X * (X - 1) / 2` lies in `\mathcal{P}` despite having non-integer
rational coefficients. -/
theorem isNatValuedRatPoly_choose_two :
    IsNatValuedRatPoly (C (1 / 2 : ℚ) * X * (X - 1)) := by
  intro n _
  refine ⟨n * (n - 1) / 2, ?_⟩
  rcases Nat.even_or_odd (n * (n - 1)) with ⟨k, hk⟩ | hodd
  · rcases n with _ | m
    · simp
    · have hmul : (m + 1) * m = 2 * k := by simpa [two_mul] using hk
      have hdiv : (m + 1) * m / 2 = k := by omega
      simp only [Nat.add_sub_cancel, hdiv, eval_mul, eval_sub, eval_C, eval_X, eval_one]
      have hq : ((m : ℚ) + 1) * (m : ℚ) = 2 * (k : ℚ) := by exact_mod_cast hmul
      push_cast; linarith
  · exact False.elim (Nat.not_odd_iff_even.mpr (Nat.even_mul_pred_self n) hodd)

/-- `IsIntValuedRatPoly` is closed under addition. -/
theorem IsIntValuedRatPoly.add {f g : Polynomial ℚ} (hf : IsIntValuedRatPoly f)
    (hg : IsIntValuedRatPoly g) : IsIntValuedRatPoly (f + g) := fun z ↦ by
  obtain ⟨a, ha⟩ := hf z; obtain ⟨b, hb⟩ := hg z
  exact ⟨a + b, by rw [eval_add, ha, hb, Int.cast_add]⟩

/-- `IsIntValuedRatPoly` is closed under negation. -/
theorem IsIntValuedRatPoly.neg {f : Polynomial ℚ} (hf : IsIntValuedRatPoly f) :
    IsIntValuedRatPoly (-f) := fun z ↦ by
  obtain ⟨a, ha⟩ := hf z; exact ⟨-a, by rw [eval_neg, ha, Int.cast_neg]⟩

/-- Every integer constant polynomial is integer-valued on `ℤ`. -/
theorem isIntValuedRatPoly_C_intCast (c : ℤ) : IsIntValuedRatPoly (C (c : ℚ)) :=
  fun _ ↦ ⟨c, by simp⟩

/-- `X` is integer-valued on `ℤ`. -/
theorem isIntValuedRatPoly_X : IsIntValuedRatPoly X := fun z ↦ ⟨z, by simp⟩

/-- Ordered polynomial sumset
`f(B) ⊕_< g(B) = {f(b₁) + g(b₂) : b₁, b₂ ∈ B, b₁ < b₂} ⊆ ℚ`. -/
@[expose]
def orderedPolySumset (f g : Polynomial ℚ) (B : Set ℕ) : Set ℚ :=
  {x : ℚ | ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ < b₂ ∧ f.eval (b₁ : ℚ) + g.eval (b₂ : ℚ) = x}

theorem orderedPolySumset_def (f g : Polynomial ℚ) (B : Set ℕ) :
    orderedPolySumset f g B =
      {x : ℚ | ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ < b₂ ∧ f.eval (b₁ : ℚ) + g.eval (b₂ : ℚ) = x} := rfl

@[simp, grind =]
lemma mem_orderedPolySumset_iff {f g : Polynomial ℚ} {B : Set ℕ} {x : ℚ} :
    x ∈ orderedPolySumset f g B ↔
      ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ < b₂ ∧ f.eval (b₁ : ℚ) + g.eval (b₂ : ℚ) = x := Iff.rfl

/-- Monotonicity of `orderedPolySumset` in the base set `B`. -/
theorem orderedPolySumset_mono {f g : Polynomial ℚ} {B₁ B₂ : Set ℕ} (h : B₁ ⊆ B₂) :
    orderedPolySumset f g B₁ ⊆ orderedPolySumset f g B₂ :=
  fun _ ⟨b₁, hb₁, b₂, hb₂, hlt, hx⟩ ↦ ⟨b₁, h hb₁, b₂, h hb₂, hlt, hx⟩

/-- Integer-valued ordered polynomial sumset
`{intEval f b₁ + intEval g b₂ : b₁, b₂ ∈ B, b₁ < b₂} ⊆ ℤ`. -/
@[expose]
def orderedIntPolySumset (f g : Polynomial ℚ) (B : Set ℕ) : Set ℤ :=
  {x : ℤ | ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ < b₂ ∧ intEval f b₁ + intEval g b₂ = x}

theorem orderedIntPolySumset_def (f g : Polynomial ℚ) (B : Set ℕ) :
    orderedIntPolySumset f g B =
      {x : ℤ | ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ < b₂ ∧ intEval f b₁ + intEval g b₂ = x} := rfl

@[simp, grind =]
lemma mem_orderedIntPolySumset_iff {f g : Polynomial ℚ} {B : Set ℕ} {x : ℤ} :
    x ∈ orderedIntPolySumset f g B ↔
      ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ < b₂ ∧ intEval f b₁ + intEval g b₂ = x := Iff.rfl

/-- Casting `orderedIntPolySumset f g B` to `ℚ` recovers `orderedPolySumset f g B` when `f` and
`g` are integer-valued on `ℤ`. -/
theorem intCast_image_orderedIntPolySumset {f g : Polynomial ℚ} (hf : IsIntValuedRatPoly f)
    (hg : IsIntValuedRatPoly g) (B : Set ℕ) :
    (Int.cast : ℤ → ℚ) '' orderedIntPolySumset f g B = orderedPolySumset f g B := by
  ext x; constructor
  · rintro ⟨_, ⟨b₁, hb₁, b₂, hb₂, hlt, rfl⟩, rfl⟩
    refine ⟨b₁, hb₁, b₂, hb₂, hlt, ?_⟩
    rw [Int.cast_add, intEval_coe_eq_eval hf, intEval_coe_eq_eval hg]; simp
  · rintro ⟨b₁, hb₁, b₂, hb₂, hlt, rfl⟩
    refine ⟨intEval f b₁ + intEval g b₂, ⟨b₁, hb₁, b₂, hb₂, hlt, rfl⟩, ?_⟩
    rw [Int.cast_add, intEval_coe_eq_eval hf, intEval_coe_eq_eval hg]; simp

/-- Natural-valued ordered polynomial sumset
`{natEval f b₁ + natEval g b₂ : b₁, b₂ ∈ B, b₁ < b₂} ⊆ ℕ`. -/
@[expose]
def orderedNatPolySumset (f g : Polynomial ℚ) (B : Set ℕ) : Set ℕ :=
  {x : ℕ | ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ < b₂ ∧ natEval f b₁ + natEval g b₂ = x}

theorem orderedNatPolySumset_def (f g : Polynomial ℚ) (B : Set ℕ) :
    orderedNatPolySumset f g B =
      {x : ℕ | ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ < b₂ ∧ natEval f b₁ + natEval g b₂ = x} := rfl

@[simp, grind =]
lemma mem_orderedNatPolySumset_iff {f g : Polynomial ℚ} {B : Set ℕ} {x : ℕ} :
    x ∈ orderedNatPolySumset f g B ↔
      ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ < b₂ ∧ natEval f b₁ + natEval g b₂ = x := Iff.rfl

/-- Casting `orderedNatPolySumset f g B` to `ℚ` recovers `orderedPolySumset f g B` when
`f, g ∈ \mathcal{P}` and `B ⊆ posNatSet`. -/
theorem natCast_image_orderedNatPolySumset {f g : Polynomial ℚ} (hf : IsNatValuedRatPoly f)
    (hg : IsNatValuedRatPoly g) {B : Set ℕ} (hB : B ⊆ posNatSet) :
    (Nat.cast : ℕ → ℚ) '' orderedNatPolySumset f g B = orderedPolySumset f g B := by
  ext x; constructor
  · rintro ⟨_, ⟨b₁, hb₁, b₂, hb₂, hlt, rfl⟩, rfl⟩
    exact ⟨b₁, hb₁, b₂, hb₂, hlt, by
      rw [Nat.cast_add, natEval_coe_eq_eval hf (hB hb₁), natEval_coe_eq_eval hg (hB hb₂)]⟩
  · rintro ⟨b₁, hb₁, b₂, hb₂, hlt, rfl⟩
    exact ⟨natEval f b₁ + natEval g b₂, ⟨b₁, hb₁, b₂, hb₂, hlt, rfl⟩, by
      rw [Nat.cast_add, natEval_coe_eq_eval hf (hB hb₁), natEval_coe_eq_eval hg (hB hb₂)]⟩

/-- Reverse-ordered polynomial sumset `{f(b₁) + g(b₂) : b₁, b₂ ∈ B, b₁ > b₂} ⊆ ℚ`. -/
@[expose]
def revOrderedPolySumset (f g : Polynomial ℚ) (B : Set ℕ) : Set ℚ :=
  {x : ℚ | ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₂ < b₁ ∧ f.eval (b₁ : ℚ) + g.eval (b₂ : ℚ) = x}

theorem revOrderedPolySumset_def (f g : Polynomial ℚ) (B : Set ℕ) :
    revOrderedPolySumset f g B =
      {x : ℚ | ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₂ < b₁ ∧ f.eval (b₁ : ℚ) + g.eval (b₂ : ℚ) = x} := rfl

@[simp, grind =]
lemma mem_revOrderedPolySumset_iff {f g : Polynomial ℚ} {B : Set ℕ} {x : ℚ} :
    x ∈ revOrderedPolySumset f g B ↔
      ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₂ < b₁ ∧ f.eval (b₁ : ℚ) + g.eval (b₂ : ℚ) = x := Iff.rfl

/-- `{f(b₁) + g(b₂) : b₁ > b₂}` coincides with `orderedPolySumset g f B`. -/
theorem revOrderedPolySumset_eq_swap (f g : Polynomial ℚ) (B : Set ℕ) :
    revOrderedPolySumset f g B = orderedPolySumset g f B := by
  ext x; simp only [mem_revOrderedPolySumset_iff, mem_orderedPolySumset_iff]
  exact ⟨fun ⟨b₁, hb₁, b₂, hb₂, hlt, hx⟩ ↦ ⟨b₂, hb₂, b₁, hb₁, hlt, by linarith⟩,
    fun ⟨b₂, hb₂, b₁, hb₁, hlt, hx⟩ ↦ ⟨b₁, hb₁, b₂, hb₂, hlt, by linarith⟩⟩

/-- Restricted (off-diagonal) polynomial sumset `{f(b₁) + g(b₂) : b₁, b₂ ∈ B, b₁ ≠ b₂} ⊆ ℚ`. -/
@[expose]
def restrictedPolySumset (f g : Polynomial ℚ) (B : Set ℕ) : Set ℚ :=
  {x : ℚ | ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ ≠ b₂ ∧ f.eval (b₁ : ℚ) + g.eval (b₂ : ℚ) = x}

theorem restrictedPolySumset_def (f g : Polynomial ℚ) (B : Set ℕ) :
    restrictedPolySumset f g B =
      {x : ℚ | ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ ≠ b₂ ∧ f.eval (b₁ : ℚ) + g.eval (b₂ : ℚ) = x} := rfl

@[simp, grind =]
lemma mem_restrictedPolySumset_iff {f g : Polynomial ℚ} {B : Set ℕ} {x : ℚ} :
    x ∈ restrictedPolySumset f g B ↔
      ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ ≠ b₂ ∧ f.eval (b₁ : ℚ) + g.eval (b₂ : ℚ) = x := Iff.rfl

/-- `restrictedPolySumset f g B` decomposes into the `<` and `>` ordered sumsets. -/
theorem restrictedPolySumset_eq_union (f g : Polynomial ℚ) (B : Set ℕ) :
    restrictedPolySumset f g B = orderedPolySumset f g B ∪ revOrderedPolySumset f g B := by
  ext x; simp only [mem_restrictedPolySumset_iff, Set.mem_union, mem_orderedPolySumset_iff,
    mem_revOrderedPolySumset_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨b₁, hb₁, b₂, hb₂, hne, rfl⟩
    exact (lt_or_gt_of_ne hne).imp (fun h ↦ ⟨b₁, hb₁, b₂, hb₂, h, rfl⟩)
      (fun h ↦ ⟨b₁, hb₁, b₂, hb₂, h, rfl⟩)
  · rintro (⟨b₁, hb₁, b₂, hb₂, hlt, rfl⟩ | ⟨b₁, hb₁, b₂, hb₂, hgt, rfl⟩)
    · exact ⟨b₁, hb₁, b₂, hb₂, hlt.ne, rfl⟩
    · exact ⟨b₁, hb₁, b₂, hb₂, hgt.ne', rfl⟩

/-- Pointwise shift inclusion `S + {(t : ℚ)} ⊆ (Nat.cast : ℕ → ℚ) '' A` unfolded elementwise. -/
theorem add_singleton_subset_natCast_image_iff {S : Set ℚ} {t : ℚ} {A : Set ℕ} :
    S + {t} ⊆ (Nat.cast : ℕ → ℚ) '' A ↔ ∀ x ∈ S, ∃ a ∈ A, (a : ℚ) = x + t :=
  ⟨fun h x hx ↦ h (Set.add_mem_add hx (Set.mem_singleton t)),
   fun h _ hz ↦ by
     obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_add.mp hz
     exact (Set.mem_singleton_iff.mp hy) ▸ h x hx⟩

end Carriers

/-! ### 2. Structural Properties of `\mathcal{P}` -/

section ClassPLemmas

/-- Vanishing of the `(natDegree + 1)`-st forward difference propagates integer values of
`f ∈ ℚ[X]` one step downward from `{y + 1, …, y + natDegree + 1}` to `y`. -/
private lemma eval_mem_intRange_of_shifts (f : Polynomial ℚ) (y : ℤ)
    (hy : ∀ k ∈ Finset.range (f.natDegree + 1),
      f.eval ((y + ((k + 1 : ℕ) : ℤ) : ℤ) : ℚ) ∈ (Int.castRingHom ℚ).range) :
    f.eval (y : ℚ) ∈ (Int.castRingHom ℚ).range := by
  let Z := (Int.castRingHom ℚ).range
  have h0 := congr_fun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (P := f)
    (Nat.lt_succ_self f.natDegree)) (y : ℚ)
  rw [fwdDiff_iter_eq_sum_shift, Finset.sum_range_succ'] at h0
  simp only [Pi.zero_apply, Nat.choose_zero_right, Nat.cast_one, mul_one, zero_smul,
    add_zero, Nat.sub_zero, zsmul_eq_mul, nsmul_eq_mul] at h0
  push_cast at h0
  set S := ∑ k ∈ Finset.range (f.natDegree + 1),
    (-1 : ℚ) ^ (f.natDegree - k) * ((f.natDegree + 1).choose (k + 1) : ℚ) *
      f.eval ((y : ℚ) + ((k : ℚ) + 1))
  have hsum : S ∈ Z := by
    refine Subring.sum_mem Z fun k hk ↦ Subring.mul_mem Z (Subring.mul_mem Z
      (Subring.pow_mem Z (Subring.neg_mem Z (Subring.one_mem Z)) _) (natCast_mem Z _)) ?_
    have heq : (y : ℚ) + ((k : ℚ) + 1) = (((y + ((k + 1 : ℕ) : ℤ)) : ℤ) : ℚ) := by
      push_cast; ring
    rw [heq]; exact hy k hk
  have h1 : (-1 : ℚ) ^ (f.natDegree + 1) * f.eval (y : ℚ) = -S :=
    eq_neg_of_add_eq_zero_right h0
  have h2 : (-1 : ℚ) ^ (f.natDegree + 1) * (-1 : ℚ) ^ (f.natDegree + 1) = 1 := by
    rw [← mul_pow]; simp
  have heval : f.eval (y : ℚ) = (-1 : ℚ) ^ (f.natDegree + 1) * (-S) := by
    rw [← h1, ← mul_assoc, h2, one_mul]
  rw [heval]
  exact Subring.mul_mem Z (Subring.pow_mem Z (Subring.neg_mem Z (Subring.one_mem Z)) _)
    (Subring.neg_mem Z hsum)

/-- Every polynomial `f ∈ \mathcal{P}` maps `ℤ` into `ℤ`. -/
theorem IsNatValuedRatPoly.isIntValuedRatPoly {f : Polynomial ℚ} (hf : IsNatValuedRatPoly f) :
    IsIntValuedRatPoly f := by
  let Z := (Int.castRingHom ℚ).range
  have hstep : ∀ m : ℕ, ∀ y : ℤ, 1 - (m : ℤ) ≤ y → f.eval (y : ℚ) ∈ Z := by
    intro m
    induction m with
    | zero =>
      intro y hy
      obtain ⟨k, hk⟩ := hf y.toNat (by omega)
      have hycast : ((y.toNat : ℕ) : ℚ) = (y : ℚ) := by
        exact_mod_cast (show ((y.toNat : ℕ) : ℤ) = y by omega)
      rw [hycast] at hk
      exact ⟨k, by simp [hk]⟩
    | succ m ih =>
      intro y hy
      by_cases hle : 1 - (m : ℤ) ≤ y
      · exact ih y hle
      · exact eval_mem_intRange_of_shifts f y fun k _ ↦ ih _ (by push_cast; omega)
  intro z
  have hz : 1 - ((z.natAbs + 1 : ℕ) : ℤ) ≤ z := by push_cast; linarith [neg_abs_le z]
  obtain ⟨m, hm⟩ := hstep (z.natAbs + 1) z hz
  exact ⟨m, by simpa using hm.symm⟩

/-- Every rational polynomial `f ∈ ℚ[X]` admits a positive integer `D ≥ 1` such that `D • f` lifts
to `ℤ[X]`. -/
theorem exists_pos_nat_smul_intPoly (f : Polynomial ℚ) :
    ∃ D : ℕ, 1 ≤ D ∧ ∃ F : Polynomial ℤ, F.map (Int.castRingHom ℚ) = D • f := by
  set D : ℕ := ∏ i ∈ f.support, (f.coeff i).den
  refine ⟨D, Finset.prod_pos fun i _ ↦ Rat.den_pos _, ?_⟩
  have hsmul : D • f = C (D : ℚ) * f := by rw [nsmul_eq_mul, C_eq_natCast]
  rw [hsmul]
  refine (Polynomial.mem_lifts _).mp ((Polynomial.lifts_iff_coeff_lifts _).mpr fun n ↦ ?_)
  rw [Polynomial.coeff_C_mul]
  by_cases hn : n ∈ f.support
  · obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem (fun i ↦ (f.coeff i).den) hn
    refine ⟨e * (f.coeff n).num, ?_⟩
    have hmul : f.coeff n * (f.coeff n).den = (f.coeff n).num := Rat.mul_den_eq_num _
    simp only [eq_intCast, Int.cast_mul, Int.cast_natCast]
    dsimp only [D]; rw [he]; push_cast; rw [← hmul]; ring
  · rw [Polynomial.notMem_support_iff.mp hn, mul_zero]
    exact ⟨0, by simp⟩

/-- Evaluating `F ∈ ℤ[X]` with `F.map (Int.castRingHom ℚ) = D • f` at `z ∈ ℤ` yields
`D * intEval f z` whenever `f` is integer-valued on `ℤ`. -/
theorem eval_intPoly_eq_mul_intEval {f : Polynomial ℚ} (hf : IsIntValuedRatPoly f) {D : ℕ}
    {F : Polynomial ℤ} (hF : F.map (Int.castRingHom ℚ) = D • f) (z : ℤ) :
    F.eval z = (D : ℤ) * intEval f z := by
  have h1 : (F.map (Int.castRingHom ℚ)).eval (z : ℚ) = ((F.eval z : ℤ) : ℚ) := by simp
  have hsmul : D • f = C (D : ℚ) * f := by rw [nsmul_eq_mul, C_eq_natCast]
  rw [hF, hsmul, eval_mul, eval_C, ← intEval_coe_eq_eval hf z] at h1
  exact_mod_cast h1.symm

/-- If `f` is integer-valued on `ℤ` and `D • f` lifts to `ℤ[X]` with `1 ≤ D`, then
`n ≡ n' [ZMOD D * k]` implies `intEval f n ≡ intEval f n' [ZMOD k]`. -/
theorem intEval_modEq_of_smul_intPoly {f : Polynomial ℚ} (hf : IsIntValuedRatPoly f) {D : ℕ}
    (hD : 1 ≤ D) {F : Polynomial ℤ} (hF : F.map (Int.castRingHom ℚ) = D • f) {k n n' : ℤ}
    (hnn : n ≡ n' [ZMOD (D : ℤ) * k]) :
    intEval f n ≡ intEval f n' [ZMOD k] := by
  rw [Int.modEq_iff_dvd] at hnn ⊢
  have hdvd := Polynomial.sub_dvd_eval_sub n' n F
  rw [eval_intPoly_eq_mul_intEval hf hF n', eval_intPoly_eq_mul_intEval hf hF n] at hdvd
  obtain ⟨s, hs⟩ := hnn
  obtain ⟨Q, hQ⟩ := hdvd
  refine ⟨s * Q, mul_left_cancel₀ (by exact_mod_cast (Nat.pos_iff_ne_zero.mp hD) : (D : ℤ) ≠ 0) ?_⟩
  rw [mul_sub, hQ, hs]; ring

/-- Every nonzero polynomial `f ∈ \mathcal{P}` has strictly positive leading coefficient. -/
theorem IsNatValuedRatPoly.leadingCoeff_pos_of_ne_zero {f : Polynomial ℚ}
    (hf : IsNatValuedRatPoly f) (hf0 : f ≠ 0) : 0 < f.leadingCoeff := by
  rcases Nat.eq_zero_or_pos f.natDegree with hdeg0 | hdegpos
  · have heq := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    obtain ⟨m, hm⟩ := hf 1 le_rfl
    rw [heq, eval_C] at hm
    have hm0 : (m : ℚ) ≠ 0 := fun hz ↦ hf0 (by rw [heq, hm, hz, map_zero])
    rw [heq, leadingCoeff_C, hm]
    exact_mod_cast Nat.pos_of_ne_zero (by exact_mod_cast hm0)
  · by_contra hle
    push Not at hle
    have ht := (Polynomial.tendsto_atBot_of_leadingCoeff_nonpos
      (Polynomial.natDegree_pos_iff_degree_pos.mp hdegpos) hle).comp tendsto_natCast_atTop_atTop
    obtain ⟨n, hn1, hn2⟩ := ((eventually_ge_atTop 1).and
      (ht.eventually (eventually_lt_atBot 0))).exists
    obtain ⟨m, hm⟩ := hf n hn1
    exact not_lt_of_ge (by simp only [Function.comp_apply]; rw [hm]; positivity) hn2

/-- Every non-constant `f ∈ \mathcal{P}` (`1 ≤ f.degree`) has strictly positive leading
coefficient. -/
theorem IsNatValuedRatPoly.leadingCoeff_pos {f : Polynomial ℚ} (hf : IsNatValuedRatPoly f)
    (hdeg : (1 : WithBot ℕ) ≤ f.degree) : 0 < f.leadingCoeff :=
  hf.leadingCoeff_pos_of_ne_zero (by rintro rfl; simp at hdeg)

/-- `natDegree` form of leading-coefficient positivity for non-constant `f ∈ \mathcal{P}`. -/
theorem IsNatValuedRatPoly.leadingCoeff_pos_of_natDegree_pos {f : Polynomial ℚ}
    (hf : IsNatValuedRatPoly f) (hdeg : 1 ≤ f.natDegree) : 0 < f.leadingCoeff :=
  hf.leadingCoeff_pos_of_ne_zero (by rintro rfl; simp at hdeg)

/-- For all `f, g ∈ \mathcal{P}`, `(f + g).degree = max f.degree g.degree` (with `degree 0 = ⊥`
matching `\deg 0 = -\infty`). -/
theorem IsNatValuedRatPoly.degree_add {f g : Polynomial ℚ} (hf : IsNatValuedRatPoly f)
    (hg : IsNatValuedRatPoly g) : (f + g).degree = max f.degree g.degree := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  rcases eq_or_ne g 0 with rfl | hg0
  · simp
  rcases lt_trichotomy f.degree g.degree with hlt | heq | hgt
  · rw [Polynomial.degree_add_eq_right_of_degree_lt hlt, max_eq_right hlt.le]
  · exact Polynomial.degree_add_eq_of_leadingCoeff_add_ne_zero
      (add_pos (hf.leadingCoeff_pos_of_ne_zero hf0) (hg.leadingCoeff_pos_of_ne_zero hg0)).ne'
  · rw [Polynomial.degree_add_eq_left_of_degree_lt hgt, max_eq_left hgt.le]

/-- `natDegree` form of degree additivity in `\mathcal{P}`. -/
theorem IsNatValuedRatPoly.natDegree_add {f g : Polynomial ℚ} (hf : IsNatValuedRatPoly f)
    (hg : IsNatValuedRatPoly g) : (f + g).natDegree = max f.natDegree g.natDegree := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  rcases eq_or_ne g 0 with rfl | hg0
  · simp
  have hdeg := hf.degree_add hg
  have hfg0 : f + g ≠ 0 := fun h0 ↦ hf0 <| Polynomial.degree_eq_bot.mp <| le_bot_iff.mp <|
    (le_max_left f.degree g.degree).trans (by rw [← hdeg, h0, Polynomial.degree_zero])
  rw [Polynomial.degree_eq_natDegree hfg0, Polynomial.degree_eq_natDegree hf0,
    Polynomial.degree_eq_natDegree hg0] at hdeg
  rcases le_total f.natDegree g.natDegree with hle | hle
  · rw [max_eq_right hle]; rw [max_eq_right (Nat.cast_le.mpr hle)] at hdeg
    exact WithBot.coe_injective hdeg
  · rw [max_eq_left hle]; rw [max_eq_left (Nat.cast_le.mpr hle)] at hdeg
    exact WithBot.coe_injective hdeg

/-- Every `f ∈ \mathcal{P}` of `natDegree ≤ 1` has the form `C c + C m * X` with `m ∈ ℕ` and
`c ∈ ℤ`. -/
theorem IsNatValuedRatPoly.eq_linear_of_natDegree_le_one {f : Polynomial ℚ}
    (hf : IsNatValuedRatPoly f) (hdeg : f.natDegree ≤ 1) :
    ∃ (m : ℕ) (c : ℤ), f = C (c : ℚ) + C (m : ℚ) * X := by
  have heq := Polynomial.eq_X_add_C_of_natDegree_le_one hdeg
  let a := f.coeff 1
  let b := f.coeff 0
  have hev : ∀ x : ℚ, f.eval x = a * x + b := fun x ↦ by rw [heq]; simp [a, b]
  obtain ⟨m1, hm1⟩ := hf 1 le_rfl
  obtain ⟨m2, hm2⟩ := hf 2 (by norm_num)
  rw [hev] at hm1 hm2
  push_cast at hm1 hm2
  have ha : a = ((m2 : ℤ) - (m1 : ℤ) : ℤ) := by push_cast; linarith
  have hb : b = ((2 * (m1 : ℤ) - (m2 : ℤ) : ℤ) : ℚ) := by push_cast; linarith
  have hnn : 0 ≤ (m2 : ℤ) - (m1 : ℤ) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨m3, hm3⟩ := hf (3 * m1 + 1) (by omega)
    rw [hev, ha, hb] at hm3
    push_cast at hm3
    have hz : ((m2 : ℤ) - (m1 : ℤ)) * (3 * (m1 : ℤ) + 1) + (2 * (m1 : ℤ) - (m2 : ℤ)) = (m3 : ℤ) :=
      by exact_mod_cast hm3
    nlinarith
  refine ⟨((m2 : ℤ) - (m1 : ℤ)).toNat, 2 * (m1 : ℤ) - (m2 : ℤ), ?_⟩
  have hcast : (((m2 : ℤ) - (m1 : ℤ) : ℤ) : ℚ) = ((((m2 : ℤ) - (m1 : ℤ)).toNat : ℕ) : ℚ) := by
    exact_mod_cast (Int.toNat_of_nonneg hnn).symm
  rw [heq]; change C a * X + C b = _; rw [ha, hb, hcast, add_comm]

/-- Every `f ∈ \mathcal{P}` with `f.degree ≤ 1` has the form `C c + C m * X` with `m ∈ ℕ` and
`c ∈ ℤ`. -/
theorem IsNatValuedRatPoly.eq_linear {f : Polynomial ℚ} (hf : IsNatValuedRatPoly f)
    (hdeg : f.degree ≤ 1) :
    ∃ (m : ℕ) (c : ℤ), f = C (c : ℚ) + C (m : ℚ) * X :=
  hf.eq_linear_of_natDegree_le_one (Polynomial.natDegree_le_iff_degree_le.mpr hdeg)

/-- Combined structural lemma for `f, g ∈ \mathcal{P}`:
(i) `f(ℤ) ⊆ ℤ`, existence of `D ≥ 1` with `D • f` in `ℤ[X]`, and modular congruence modulo `k`
from congruence modulo `D * k`;
(ii) positivity of `f.leadingCoeff` for non-constant `f` and
`(f + g).degree = max f.degree g.degree`;
(iii) representation `f = C c + C m * X` (`m : ℕ`, `c : ℤ`) whenever `f.degree ≤ 1`. -/
theorem lem_P {f g : Polynomial ℚ} (hf : IsNatValuedRatPoly f) (hg : IsNatValuedRatPoly g) :
    (IsIntValuedRatPoly f ∧
      (∃ D : ℕ, 1 ≤ D ∧ ∃ F : Polynomial ℤ, F.map (Int.castRingHom ℚ) = D • f) ∧
      ∀ (D : ℕ) (F : Polynomial ℤ), 1 ≤ D → F.map (Int.castRingHom ℚ) = D • f →
        ∀ (k : ℕ), 1 ≤ k → ∀ n n' : ℤ,
          n ≡ n' [ZMOD (D : ℤ) * (k : ℤ)] → intEval f n ≡ intEval f n' [ZMOD (k : ℤ)]) ∧
    (((1 : WithBot ℕ) ≤ f.degree → 0 < f.leadingCoeff) ∧
      (f + g).degree = max f.degree g.degree) ∧
    (f.degree ≤ 1 → ∃ (m : ℕ) (c : ℤ), f = C (c : ℚ) + C (m : ℚ) * X) :=
  ⟨⟨hf.isIntValuedRatPoly, exists_pos_nat_smul_intPoly f,
    fun _ _ hD hF _ _ _ _ hnn ↦ intEval_modEq_of_smul_intPoly hf.isIntValuedRatPoly hD hF hnn⟩,
   ⟨hf.leadingCoeff_pos, hf.degree_add hg⟩,
   hf.eq_linear⟩

end ClassPLemmas

/-! ### 3. Modular Residue Images `R_k(h)` and Vanishing Infimum -/

section ResidueLemmas

/-- Modular residue image `R_k(h) = {h(z) mod k : z ∈ ℤ, h(z) ∈ ℤ} ⊆ ZMod k` of a rational
polynomial `h ∈ ℚ[X]`. -/
@[expose]
def polyResidueImage (h : Polynomial ℚ) (k : ℕ) : Set (ZMod k) :=
  {r : ZMod k | ∃ z : ℤ, ∃ m : ℤ, h.eval (z : ℚ) = (m : ℚ) ∧ (m : ZMod k) = r}

theorem polyResidueImage_def (h : Polynomial ℚ) (k : ℕ) :
    polyResidueImage h k =
      {r : ZMod k | ∃ z : ℤ, ∃ m : ℤ, h.eval (z : ℚ) = (m : ℚ) ∧ (m : ZMod k) = r} :=
  rfl

@[simp, grind =]
lemma mem_polyResidueImage_iff {h : Polynomial ℚ} {k : ℕ} {r : ZMod k} :
    r ∈ polyResidueImage h k ↔
      ∃ z : ℤ, ∃ m : ℤ, h.eval (z : ℚ) = (m : ℚ) ∧ (m : ZMod k) = r :=
  Iff.rfl

/-- When `h` is integer-valued on `ℤ`, `polyResidueImage h k` is the exact range of
`z ↦ (intEval h z : ZMod k)`. -/
theorem polyResidueImage_eq_range_intEval {h : Polynomial ℚ} (hh : IsIntValuedRatPoly h) (k : ℕ) :
    polyResidueImage h k = Set.range fun z : ℤ ↦ (intEval h z : ZMod k) := by
  ext r
  simp only [mem_polyResidueImage_iff, Set.mem_range]
  constructor
  · rintro ⟨z, m, hm, rfl⟩
    exact ⟨z, by rw [intEval_eq_of_eval_eq hm]⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, intEval h z, (intEval_coe_eq_eval hh z).symm, rfl⟩

/-- For `k ≥ 1`, `|R_k(0)| = 1`. -/
theorem polyResidueImage_zero_ncard {k : ℕ} (hk : 1 ≤ k) :
    (polyResidueImage 0 k).ncard = 1 := by
  have : NeZero k := ⟨Nat.pos_iff_ne_zero.mp hk⟩
  have heq : polyResidueImage 0 k = {(0 : ZMod k)} := by
    ext r
    simp only [mem_polyResidueImage_iff, eval_zero, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, m, hm, rfl⟩
      have hm0 : m = 0 := by exact_mod_cast hm.symm
      simp [hm0]
    · rintro rfl
      exact ⟨0, 0, by simp, by simp⟩
  rw [heq, Set.ncard_singleton]

private lemma polyResidueImage_ncard_le (h : Polynomial ℚ) (k : ℕ) [NeZero k] :
    (polyResidueImage h k).ncard ≤ k := by
  calc
    (polyResidueImage h k).ncard ≤ (Set.univ : Set (ZMod k)).ncard :=
      Set.ncard_le_ncard (Set.subset_univ _)
    _ = k := by rw [Set.ncard_univ, Nat.card_zmod]

/-- Submultiplicativity of `|R_k(h)|` across coprime moduli via the Chinese remainder theorem. -/
theorem polyResidueImage_ncard_mul_le (h : Polynomial ℚ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : m.Coprime n) :
    (polyResidueImage h (m * n)).ncard ≤
      (polyResidueImage h m).ncard * (polyResidueImage h n).ncard := by
  have : NeZero m := ⟨Nat.pos_iff_ne_zero.mp hm⟩
  have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
  rw [← Set.ncard_prod]
  refine Set.ncard_le_ncard_of_injOn (ZMod.chineseRemainder hmn) ?_
    (ZMod.chineseRemainder hmn).injective.injOn (Set.toFinite _)
  rintro r ⟨z, w, hw, rfl⟩
  rw [map_intCast]
  exact ⟨⟨z, w, hw, by simp⟩, ⟨z, w, hw, by simp⟩⟩

/-- Product bound `|R_{∏ p}(h)| ≤ ∏ (p - 1)` over any finite set of primes at which `R_p(h)`
omits at least one residue class. -/
private lemma polyResidueImage_ncard_prod_le (h : Polynomial ℚ) (F : Finset ℕ)
    (hF : ∀ p ∈ F, p.Prime ∧ polyResidueImage h p ≠ Set.univ) :
    (polyResidueImage h (∏ p ∈ F, p)).ncard ≤ ∏ p ∈ F, (p - 1) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact polyResidueImage_ncard_le h 1
  | insert a F haF ih =>
    rw [Finset.prod_insert haF, Finset.prod_insert haF]
    have ha := hF a (Finset.mem_insert_self a F)
    have hF' : ∀ p ∈ F, p.Prime ∧ polyResidueImage h p ≠ Set.univ := fun p hp ↦
      hF p (Finset.mem_insert_of_mem hp)
    have hpos : 1 ≤ ∏ p ∈ F, p := Finset.prod_pos fun p hp ↦ (hF' p hp).1.pos
    have hcop : a.Coprime (∏ p ∈ F, p) := Nat.Coprime.prod_right fun p hp ↦
      (Nat.coprime_primes ha.1 (hF' p hp).1).mpr (by rintro rfl; exact haF hp)
    refine (polyResidueImage_ncard_mul_le h ha.1.one_le hpos hcop).trans
      (Nat.mul_le_mul ?_ (ih hF'))
    have : NeZero a := ⟨ha.1.ne_zero⟩
    have hlt := Set.ncard_lt_card ha.2
    rw [Nat.card_zmod] at hlt
    omega

private lemma sum_pow_card_sub_one_zmod (p : ℕ) [Fact p.Prime] :
    ∑ x : ZMod p, x ^ (p - 1) = -1 := by
  classical
  have hp := (Fact.out : p.Prime)
  have h1 : ∀ x : ZMod p, x ^ (p - 1) = 1 - if x = 0 then 1 else 0 := by
    intro x
    split_ifs with hx
    · rw [hx, zero_pow (by have := hp.two_le; omega)]
      ring
    · rw [ZMod.pow_card_sub_one_eq_one hx]
      ring
  simp_rw [h1]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ (0 : ZMod p)]
  simp

private lemma sum_eval_eq_neg_coeff_zmod (p : ℕ) [Fact p.Prime] (Q : Polynomial (ZMod p))
    (hQ : Q.natDegree ≤ p - 1) :
    ∑ x : ZMod p, Q.eval x = -Q.coeff (p - 1) := by
  have hp := (Fact.out : p.Prime)
  have hlt : Q.natDegree < p := by
    have hp2 := hp.two_le
    omega
  simp_rw [Polynomial.eval_eq_sum_range' hlt]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_eq_single (p - 1)]
  · rw [sum_pow_card_sub_one_zmod]
    ring
  · intro i hi hne
    rw [FiniteField.sum_pow_lt_card_sub_one (ZMod p) i (by
      rw [ZMod.card]
      have hi' := Finset.mem_range.mp hi
      omega), mul_zero]
  · intro hmem
    exact False.elim (hmem (Finset.mem_range.mpr (by have := hp.two_le; omega)))

/-- Hermite's permutation criterion over `ZMod p`: a polynomial `P` of degree `d ≥ 2` dividing
`p - 1` is not surjective on `ZMod p`. -/
private theorem not_surjective_eval_zmod_of_natDegree_dvd (p : ℕ) [Fact p.Prime]
    (P : Polynomial (ZMod p)) (hd : 2 ≤ P.natDegree) (hdvd : P.natDegree ∣ p - 1) :
    ¬ Function.Surjective (fun x : ZMod p ↦ P.eval x) := by
  intro hsurj
  have hp := (Fact.out : p.Prime)
  have hbij : Function.Bijective (fun x : ZMod p ↦ P.eval x) :=
    ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  obtain ⟨t, ht⟩ := hdvd
  have hp2 := hp.two_le
  have ht1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · simp at ht
      omega
    · exact hpos
  have htlt : t < p - 1 := by
    rw [ht]
    nlinarith
  have hsum0 : ∑ x : ZMod p, (P.eval x) ^ t = 0 := by
    rw [Function.Bijective.sum_comp hbij (fun y : ZMod p ↦ y ^ t)]
    exact FiniteField.sum_pow_lt_card_sub_one (ZMod p) t (by rw [ZMod.card]; exact htlt)
  have hdeg : (P ^ t).natDegree = p - 1 := by
    rw [Polynomial.natDegree_pow, ht, mul_comm]
  have hsum_coeff := sum_eval_eq_neg_coeff_zmod p (P ^ t) hdeg.le
  simp_rw [Polynomial.eval_pow] at hsum_coeff
  rw [hsum0, ← hdeg, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_pow] at hsum_coeff
  have hP0 : P ≠ 0 := by rintro rfl; simp at hd
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  exact pow_ne_zero t hlc (neg_eq_zero.mp hsum_coeff.symm)

/-- Divergence of `∑_{p ≡ 1 (mod q)} 1 / p` derived from the pole at `s = 1` of the von Mangoldt
`L`-series restricted to `1 mod q`. -/
private theorem not_summable_one_div_primes_one_mod (q : ℕ) [NeZero q] :
    ¬ Summable (fun n : ℕ ↦ if n.Prime ∧ (n : ZMod q) = 1 then (1 / (n : ℝ)) else 0) := by
  classical
  open ArithmeticFunction ArithmeticFunction.vonMangoldt in
  intro hu
  let u : ℕ → ℝ := fun n ↦ if n.Prime ∧ (n : ZMod q) = 1 then (1 / (n : ℝ)) else 0
  have hu0 : ∀ n, 0 ≤ u n := fun n ↦ by
    dsimp only [u]
    split_ifs <;> positivity
  obtain ⟨C, hC⟩ := LSeries_residueClass_lower_bound (q := q) (a := 1) isUnit_one
  let c : ℝ := (q.totient : ℝ)⁻¹
  have hc : 0 < c := inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q))
  let v : ℕ → ℝ := fun n ↦ (if n.Prime then 0 else residueClass (1 : ZMod q) n) / (n : ℝ)
  have hv : Summable v := summable_residueClass_non_primes_div 1
  have hv0 : ∀ n, 0 ≤ v n := fun n ↦ by
    dsimp only [v]
    split_ifs
    · simp
    · exact div_nonneg (residueClass_nonneg _ _) (Nat.cast_nonneg _)
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ, ∑' k, u (k + Y) < c / 2 :=
    ((tendsto_sum_nat_add u).eventually (gt_mem_nhds (half_pos hc))).exists
  let T : ℕ → ℝ := fun n ↦ if Y ≤ n then u n else 0
  have hT0 : ∀ n, 0 ≤ T n := fun n ↦ by dsimp only [T]; split_ifs; exacts [hu0 n, le_rfl]
  have hTs : Summable T := Summable.of_nonneg_of_le hT0
    (fun n ↦ by dsimp only [T]; split_ifs; exacts [le_rfl, hu0 n] : ∀ n, T n ≤ u n) hu
  have hT : ∑' n, T n = ∑' k, u (k + Y) := by
    rw [← hTs.sum_add_tsum_nat_add Y, Finset.sum_eq_zero (fun i hi ↦ by
      dsimp only [T]
      exact ite_eq_right_iff.mpr fun hle ↦
        False.elim ((not_le.mpr (Finset.mem_range.mp hi)) hle)), zero_add]
    exact tsum_congr fun k ↦ by
      dsimp only [T]
      exact ite_eq_left_iff.mpr fun hlt ↦ False.elim (hlt (Nat.le_add_left Y k))
  have hlogY : 0 ≤ Real.log Y := Real.log_natCast_nonneg Y
  have hterm : ∀ x : ℝ, 1 < x → ∀ n : ℕ,
      residueClass (1 : ZMod q) n / (n : ℝ) ^ x ≤
        Real.log Y * u n + (1 / (x - 1)) * T n + v n := by
    intro x hx n
    have hx1 : 0 < x - 1 := by linarith
    have hR0 : 0 ≤ Real.log Y * u n + (1 / (x - 1)) * T n := by
      have := hu0 n; have := hT0 n; positivity
    by_cases hn : n.Prime
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.one_le
      have hnpos : (0 : ℝ) < n := by linarith
      rw [show v n = 0 by simp [v, hn], add_zero]
      by_cases hcl : (n : ZMod q) = 1
      · have hres : residueClass (1 : ZMod q) n = Real.log n := by
          simp only [residueClass, Set.indicator_apply, Set.mem_ofPred_eq, hcl, ↓reduceIte]
          exact vonMangoldt_apply_prime hn
        have hun : u n = 1 / (n : ℝ) := by simp [u, hn, hcl]
        rw [hres]
        have hnx : (n : ℝ) ≤ (n : ℝ) ^ x := Real.self_le_rpow_of_one_le hn1 hx.le
        by_cases hYn : Y ≤ n
        · have hTn : T n = 1 / (n : ℝ) := by simp [T, hYn, hun]
          have hlog := Real.log_le_rpow_div hnpos.le hx1
          have hsplit : (n : ℝ) ^ x = (n : ℝ) ^ (x - 1) * (n : ℝ) := by
            rw [Real.rpow_sub_one hnpos.ne']; field_simp
          have hpow : 0 < (n : ℝ) ^ (x - 1) := Real.rpow_pos_of_pos hnpos _
          have hmain : Real.log n / (n : ℝ) ^ x ≤ (1 / (x - 1)) * T n := by
            rw [hTn, hsplit, div_le_iff₀ (by positivity)]
            calc Real.log n ≤ (n : ℝ) ^ (x - 1) / (x - 1) := hlog
              _ = 1 / (x - 1) * (1 / (n : ℝ)) * ((n : ℝ) ^ (x - 1) * (n : ℝ)) := by field_simp
          have := hu0 n; nlinarith
        · have hnY : (n : ℝ) ≤ Y := by exact_mod_cast (not_le.mp hYn).le
          have hmain : Real.log n / (n : ℝ) ^ x ≤ Real.log Y * u n := by
            rw [hun]
            calc Real.log n / (n : ℝ) ^ x ≤ Real.log n / (n : ℝ) :=
                  div_le_div_of_nonneg_left (Real.log_nonneg hn1) hnpos hnx
              _ ≤ Real.log Y / (n : ℝ) :=
                  div_le_div_of_nonneg_right (Real.log_le_log hnpos hnY) hnpos.le
              _ = Real.log Y * (1 / (n : ℝ)) := by ring
          have := hT0 n; have : 0 ≤ 1 / (x - 1) * T n := by positivity
          linarith
      · rw [show residueClass (1 : ZMod q) n = 0 by simp [residueClass, hcl], zero_div]; exact hR0
    · rw [show v n = residueClass (1 : ZMod q) n / (n : ℝ) by simp [v, hn]]
      have h1 : residueClass (1 : ZMod q) n / (n : ℝ) ^ x ≤ residueClass (1 : ZMod q) n / (n : ℝ) :=
        by
          rcases Nat.eq_zero_or_pos n with rfl | h0
          · simp
          · exact div_le_div_of_nonneg_left (residueClass_nonneg _ _)
              (by exact_mod_cast h0) (Real.self_le_rpow_of_one_le (by exact_mod_cast h0) hx.le)
      linarith
  let K' : ℝ := C + Real.log Y * ∑' n, u n + ∑' n, v n
  let δ0 : ℝ := min 1 (c / (2 * (|K'| + 1)))
  have hδpos : 0 < δ0 := lt_min one_pos (by positivity)
  have hδle : δ0 ≤ c / (2 * (|K'| + 1)) := min_le_right _ _
  let x : ℝ := 1 + δ0
  have hx : x ∈ Set.Ioc 1 2 :=
    ⟨by linarith, by linarith [min_le_left 1 (c / (2 * (|K'| + 1)))]⟩
  have hlow := hC hx
  have hRs : Summable fun n ↦ Real.log Y * u n + (1 / (x - 1)) * T n + v n :=
    ((hu.mul_left _).add (hTs.mul_left _)).add hv
  have hLs : Summable fun n ↦ residueClass (1 : ZMod q) n / (n : ℝ) ^ x :=
    Summable.of_nonneg_of_le (fun n ↦ div_nonneg (residueClass_nonneg _ _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (hterm x hx.1) hRs
  have hup := hLs.tsum_le_tsum (hterm x hx.1) hRs
  rw [Summable.tsum_add ((hu.mul_left _).add (hTs.mul_left _)) hv,
    Summable.tsum_add (hu.mul_left _) (hTs.mul_left _), tsum_mul_left, tsum_mul_left, hT] at hup
  have hxδ : x - 1 = δ0 := by dsimp only [x]; ring
  rw [hxδ] at hlow hup
  have h3 : 1 / δ0 * ∑' k, u (k + Y) ≤ 1 / δ0 * (c / 2) :=
    mul_le_mul_of_nonneg_left hY.le (by positivity)
  have h4 : c / δ0 - C ≤ Real.log Y * ∑' n, u n + 1 / δ0 * (c / 2) + ∑' n, v n := by
    have htr := hlow.trans hup
    rw [div_eq_mul_one_div c δ0] at htr ⊢; linarith
  have h5 : c / (2 * δ0) ≤ K' := by
    have he : c / δ0 = c / (2 * δ0) + 1 / δ0 * (c / 2) := by field_simp; ring
    dsimp only [K']; linarith
  have h6 : |K'| + 1 ≤ c / (2 * δ0) := by
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hδle
    nlinarith [abs_nonneg K']
  linarith [le_abs_self K']

private lemma polyResidueImage_ne_univ_of_large_prime {h : Polynomial ℚ}
    (hh : IsIntValuedRatPoly h) (hdeg : 2 ≤ h.natDegree) {D : ℕ} (hD : 1 ≤ D)
    {F : Polynomial ℤ} (hF : F.map (Int.castRingHom ℚ) = D • h) {p : ℕ} (hp : p.Prime)
    (hp1 : (p : ZMod h.natDegree) = 1) (hpD : D < p) (hpc : F.leadingCoeff.natAbs < p) :
    polyResidueImage h p ≠ Set.univ := by
  intro hall
  have : Fact p.Prime := ⟨hp⟩
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hD)
  have hFdeg : F.natDegree = h.natDegree := by
    have hc := congrArg Polynomial.natDegree hF
    rwa [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)),
      nsmul_eq_mul, ← C_eq_natCast, Polynomial.natDegree_C_mul hD0] at hc
  have hF0 : F ≠ 0 := by rintro rfl; simp at hFdeg; omega
  let P := F.map (Int.castRingHom (ZMod p))
  have hlc : (Int.castRingHom (ZMod p)) F.leadingCoeff ≠ 0 := fun h0 ↦ by
    rw [eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    exact Polynomial.leadingCoeff_ne_zero.mpr hF0
      (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h0 (by simpa using hpc))
  have hPdeg : P.natDegree = h.natDegree := by
    dsimp only [P]; rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hlc, hFdeg]
  have hdvd : h.natDegree ∣ p - 1 := by
    have hmod : p % h.natDegree = 1 := by
      have hm := (ZMod.natCast_eq_natCast_iff' p 1 h.natDegree).mp (by simpa using hp1)
      rwa [Nat.mod_eq_of_lt (by omega : 1 < h.natDegree)] at hm
    exact hmod ▸ Nat.dvd_sub_mod (n := h.natDegree) p
  have hDp : (D : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd ↦ not_le.mpr hpD (Nat.le_of_dvd hD hd)
  apply not_surjective_eval_zmod_of_natDegree_dvd p P (hPdeg ▸ hdeg) (hPdeg ▸ hdvd)
  intro s
  obtain ⟨z, m, hzm, hm⟩ : s * (D : ZMod p)⁻¹ ∈ polyResidueImage h p := by rw [hall]; trivial
  refine ⟨z, ?_⟩
  dsimp only [P]
  rw [Polynomial.eval_intCast_map, Int.cast_id, eval_intPoly_eq_mul_intEval hh hF z,
    intEval_eq_of_eval_eq hzm, map_mul, eq_intCast, eq_intCast, Int.cast_natCast, hm,
    mul_comm, mul_assoc, inv_mul_cancel₀ hDp, mul_one]

/-- Divergence of `∑ 1 / p` over primes `p` at which `polyResidueImage h p ≠ Set.univ`, for any
integer-valued `h ∈ ℚ[X]` of degree at least `2`. -/
theorem not_summable_one_div_primes_polyResidueImage_ne_univ {h : Polynomial ℚ}
    (hh : IsIntValuedRatPoly h) (hdeg : 2 ≤ h.natDegree) :
    ¬ Summable (fun n : ℕ ↦
      if n.Prime ∧ polyResidueImage h n ≠ Set.univ then (1 / (n : ℝ)) else 0) := by
  classical
  intro hsum
  obtain ⟨D, hD, F, hF⟩ := exists_pos_nat_smul_intPoly h
  let d := h.natDegree
  have : NeZero d := ⟨by omega⟩
  let M := D + F.leadingCoeff.natAbs
  apply not_summable_one_div_primes_one_mod d
  have hfin : Summable fun n : ℕ ↦ if n ≤ M then (1 : ℝ) else 0 :=
    summable_of_ne_finset_zero (s := Finset.range (M + 1)) fun n hn ↦ by
      simp only [Finset.mem_range, not_lt] at hn
      exact ite_eq_right_iff.mpr fun hle ↦ False.elim (by omega)
  refine Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) (fun n ↦ ?_)
    (hsum.add hfin)
  by_cases hpn : n.Prime ∧ (n : ZMod d) = 1
  · rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hpn)]
    by_cases hnM : n ≤ M
    · have h1 : 1 / (n : ℝ) ≤ 1 := by
        rcases Nat.eq_zero_or_pos n with rfl | h0
        · simp
        · exact div_le_one_of_le₀ (by exact_mod_cast h0) (by positivity)
      have h2 : (0 : ℝ) ≤
          if n.Prime ∧ polyResidueImage h n ≠ Set.univ then (1 / (n : ℝ)) else 0 := by
        split_ifs <;> positivity
      have h3 : (if n ≤ M then (1 : ℝ) else 0) = 1 :=
        ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hnM)
      linarith
    · have hnh := polyResidueImage_ne_univ_of_large_prime hh hdeg hD hF hpn.1 hpn.2
        (by omega) (by omega)
      have h2 : (if n.Prime ∧ polyResidueImage h n ≠ Set.univ then (1 / (n : ℝ)) else 0) =
          1 / (n : ℝ) := ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨hpn.1, hnh⟩)
      have h3 : (if n ≤ M then (1 : ℝ) else 0) = 0 :=
        ite_eq_right_iff.mpr fun hle ↦ False.elim (hnM hle)
      linarith
  · rw [ite_eq_right_iff.mpr fun hyes ↦ False.elim (hpn hyes)]
    have h2 : (0 : ℝ) ≤
        if n.Prime ∧ polyResidueImage h n ≠ Set.univ then (1 / (n : ℝ)) else 0 := by
      split_ifs <;> positivity
    have h3 : (0 : ℝ) ≤ if n ≤ M then (1 : ℝ) else 0 := by split_ifs <;> positivity
    linarith

/-- `natDegree` form of vanishing modular residue density: for `h ∈ ℚ[X]` with `h(ℤ) ⊆ ℤ` and
`2 ≤ h.natDegree`, every `ε > 0` admits `k ≥ 1` with `|R_k(h)| / k < ε`. -/
theorem lem_Rk_natDegree {h : Polynomial ℚ} (hh : IsIntValuedRatPoly h) (hdeg : 2 ≤ h.natDegree)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, 1 ≤ k ∧ ((polyResidueImage h k).ncard : ℝ) / (k : ℝ) < ε := by
  classical
  let v : ℕ → ℝ := fun n ↦
    if n.Prime ∧ polyResidueImage h n ≠ Set.univ then (1 / (n : ℝ)) else 0
  have hv0 : ∀ n, 0 ≤ v n := fun n ↦ by dsimp only [v]; split_ifs <;> positivity
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg hv0).mp
    (not_summable_one_div_primes_polyResidueImage_ne_univ hh hdeg)
  obtain ⟨N, hN⟩ := (ht.eventually (eventually_gt_atTop (Real.log (1 / ε)))).exists
  let F := (Finset.range N).filter (fun n ↦ n.Prime ∧ polyResidueImage h n ≠ Set.univ)
  have hFp : ∀ p ∈ F, p.Prime ∧ polyResidueImage h p ≠ Set.univ :=
    fun p hp ↦ (Finset.mem_filter.mp hp).2
  have hsum : ∑ i ∈ Finset.range N, v i = ∑ p ∈ F, (1 / (p : ℝ)) := by
    dsimp only [F, v]; rw [Finset.sum_filter]
  rw [hsum] at hN
  have hpos : 1 ≤ ∏ p ∈ F, p := Finset.prod_pos fun p hp ↦ (hFp p hp).1.pos
  refine ⟨∏ p ∈ F, p, hpos, ?_⟩
  have hkpos : (0 : ℝ) < (∏ p ∈ F, p : ℕ) := by exact_mod_cast hpos
  rw [div_lt_iff₀ hkpos]
  have h1 : ((polyResidueImage h (∏ p ∈ F, p)).ncard : ℝ) ≤ ∏ p ∈ F, ((p : ℝ) - 1) := by
    have hp := polyResidueImage_ncard_prod_le h F hFp
    have he : ((∏ p ∈ F, (p - 1) : ℕ) : ℝ) = ∏ p ∈ F, ((p : ℝ) - 1) := by
      push_cast
      exact Finset.prod_congr rfl fun p hp ↦ by rw [Nat.cast_sub (hFp p hp).1.one_le, Nat.cast_one]
    rw [← he]; exact_mod_cast hp
  have h2 : ∏ p ∈ F, ((p : ℝ) - 1) = (∏ p ∈ F, (p : ℝ)) * ∏ p ∈ F, (1 - 1 / (p : ℝ)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hFp p hp).1.ne_zero
    field_simp
  have h3 : ∏ p ∈ F, (1 - 1 / (p : ℝ)) ≤ Real.exp (-∑ p ∈ F, (1 / (p : ℝ))) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    have hprod : ∀ G : Finset ℕ, (∀ p ∈ G, p.Prime) →
        ∏ p ∈ G, (1 - 1 / (p : ℝ)) ≤ ∏ p ∈ G, Real.exp (-(1 / (p : ℝ))) := by
      intro G hG
      induction G using Finset.induction_on with
      | empty => simp
      | insert a G haG ih =>
        rw [Finset.prod_insert haG, Finset.prod_insert haG]
        have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (hG a (Finset.mem_insert_self a G)).one_le
        have hle1 : 1 - 1 / (a : ℝ) ≤ Real.exp (-(1 / (a : ℝ))) := by
          linarith [Real.add_one_le_exp (-(1 / (a : ℝ)))]
        exact mul_le_mul hle1 (ih fun p hp ↦ hG p (Finset.mem_insert_of_mem hp))
          (Finset.prod_nonneg fun p hp ↦ sub_nonneg.mpr (div_le_one_of_le₀
            (by exact_mod_cast (hG p (Finset.mem_insert_of_mem hp)).one_le) (by positivity)))
          (Real.exp_pos _).le
    exact hprod F fun p hp ↦ (hFp p hp).1
  have h4 : Real.exp (-∑ p ∈ F, (1 / (p : ℝ))) < ε := by
    have hlt : Real.exp (-∑ p ∈ F, (1 / (p : ℝ))) < Real.exp (-Real.log (1 / ε)) :=
      Real.exp_lt_exp.mpr (by linarith)
    rwa [Real.log_div (by norm_num) hε.ne', Real.log_one, zero_sub, neg_neg,
      Real.exp_log hε] at hlt
  have hkcast : ((∏ p ∈ F, p : ℕ) : ℝ) = ∏ p ∈ F, (p : ℝ) := by push_cast; rfl
  rw [hkcast] at hkpos ⊢
  calc
    ((polyResidueImage h (∏ p ∈ F, p)).ncard : ℝ)
        ≤ (∏ p ∈ F, (p : ℝ)) * ∏ p ∈ F, (1 - 1 / (p : ℝ)) := h1.trans h2.le
    _ ≤ (∏ p ∈ F, (p : ℝ)) * Real.exp (-∑ p ∈ F, (1 / (p : ℝ))) :=
        mul_le_mul_of_nonneg_left h3 hkpos.le
    _ < (∏ p ∈ F, (p : ℝ)) * ε := mul_lt_mul_of_pos_left h4 hkpos
    _ = ε * ∏ p ∈ F, (p : ℝ) := mul_comm _ _

/-- For every `h ∈ ℚ[X]` of degree at least `2` with `h(ℤ) ⊆ ℤ` and every `ε > 0`, there exists
`k ≥ 1` with `|R_k(h)| / k < ε`. -/
theorem lem_Rk {h : Polynomial ℚ} (hh : IsIntValuedRatPoly h)
    (hdeg : (2 : WithBot ℕ) ≤ h.degree) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, 1 ≤ k ∧ ((polyResidueImage h k).ncard : ℝ) / (k : ℝ) < ε := by
  have hh0 : h ≠ 0 := by rintro rfl; simp at hdeg
  rw [Polynomial.degree_eq_natDegree hh0] at hdeg
  exact lem_Rk_natDegree hh (WithBot.coe_le_coe.mp hdeg) hε

/-- Infimum formulation `\inf_{k \ge 1} |R_k(h)| / k = 0` restricted to `Set.Ici 1` (guarding
away `k = 0`). -/
theorem lem_Rk_sInf {h : Polynomial ℚ} (hh : IsIntValuedRatPoly h)
    (hdeg : (2 : WithBot ℕ) ≤ h.degree) :
    sInf ((fun k : ℕ ↦ ((polyResidueImage h k).ncard : ℝ) / (k : ℝ)) '' Set.Ici 1) = 0 := by
  have hne : ((fun k : ℕ ↦ ((polyResidueImage h k).ncard : ℝ) / (k : ℝ)) '' Set.Ici 1).Nonempty :=
    ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩
  have hbdd : BddBelow
      ((fun k : ℕ ↦ ((polyResidueImage h k).ncard : ℝ) / (k : ℝ)) '' Set.Ici 1) :=
    ⟨0, by rintro _ ⟨k, _, rfl⟩; positivity⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (le_csInf hne ?_)
  · obtain ⟨k, hk, hlt⟩ := lem_Rk hh hdeg hε
    exact (csInf_le hbdd ⟨k, Set.mem_Ici.mpr hk, rfl⟩).trans (by linarith)
  · rintro _ ⟨k, _, rfl⟩; positivity

end ResidueLemmas

/-! ### 4. Natural Densities of Residue Unions and Subadditive Almost-Unions -/

section Subadditivity

/-- Predicate expressing that `E ⊆ ℕ` has natural density `δ`, i.e.,
`|E ∩ [1, N]| / N → δ` as `N → ∞`. -/
@[expose]
def HasNaturalDensity (E : Set ℕ) (δ : ℝ) : Prop :=
  Filter.Tendsto (fun N : ℕ ↦ (Dynamics.prefixCardIcc E N : ℝ) / (N : ℝ)) Filter.atTop (nhds δ)

theorem hasNaturalDensity_def (E : Set ℕ) (δ : ℝ) :
    HasNaturalDensity E δ =
      Filter.Tendsto (fun N : ℕ ↦ (Dynamics.prefixCardIcc E N : ℝ) / (N : ℝ))
        Filter.atTop (nhds δ) :=
  rfl

@[grind =]
lemma hasNaturalDensity_iff {E : Set ℕ} {δ : ℝ} :
    HasNaturalDensity E δ ↔
      Filter.Tendsto (fun N : ℕ ↦ (Dynamics.prefixCardIcc E N : ℝ) / (N : ℝ))
        Filter.atTop (nhds δ) :=
  Iff.rfl

/-- Natural density is nonnegative. -/
theorem HasNaturalDensity.nonneg {E : Set ℕ} {δ : ℝ} (h : HasNaturalDensity E δ) : 0 ≤ δ :=
  ge_of_tendsto' h fun N ↦ Dynamics.prefixCardIcc_div_nonneg E N

/-- If `E` has natural density `δ`, then `Dynamics.upperNaturalDensity E = δ`. -/
theorem HasNaturalDensity.upperNaturalDensity_eq {E : Set ℕ} {δ : ℝ}
    (h : HasNaturalDensity E δ) : Dynamics.upperNaturalDensity E = δ := by
  rw [Dynamics.upperNaturalDensity_def]
  exact h.limsup_eq

/-- Cardinality of a periodic residue-union `{x ≥ 1 : (x - t mod k) ∈ R}` on a single complete
period `[m + 1, m + k]` equals `R.ncard`. -/
private lemma card_filter_Icc_periodic_block {k : ℕ} (hk : 1 ≤ k) (R : Set (ZMod k)) (t : ℤ)
    (m : ℕ) :
    ({x : ℕ | 1 ≤ x ∧ (((x : ℤ) - t : ℤ) : ZMod k) ∈ R} ∩ Set.Icc (m + 1) (m + k)).ncard =
      R.ncard := by
  have : NeZero k := ⟨Nat.pos_iff_ne_zero.mp hk⟩
  let φ : ℕ → ZMod k := fun x ↦ (((x : ℤ) - t : ℤ) : ZMod k)
  let S := {x : ℕ | 1 ≤ x ∧ φ x ∈ R} ∩ Set.Icc (m + 1) (m + k)
  refine Set.ncard_congr (fun x _ ↦ φ x) ?_ ?_ ?_
  · rintro x ⟨⟨_, hxR⟩, _⟩
    exact hxR
  · rintro x y ⟨_, hxI⟩ ⟨_, hyI⟩ hxy
    dsimp only [φ] at hxy
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hxy
    have hdvd : (k : ℤ) ∣ (y : ℤ) - (x : ℤ) := by
      have heq : (y : ℤ) - t - ((x : ℤ) - t) = (y : ℤ) - (x : ℤ) := by ring
      rwa [heq] at hxy
    obtain ⟨q, hq⟩ := hdvd
    have hlt : |(y : ℤ) - (x : ℤ)| < (k : ℤ) := by
      rw [abs_lt]
      have hx1 := hxI.1
      have hx2 := hxI.2
      have hy1 := hyI.1
      have hy2 := hyI.2
      omega
    have hq0 : q = 0 := by
      rw [hq, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ k)] at hlt
      by_contra hne
      have h1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hne
      nlinarith
    rw [hq0, mul_zero] at hq
    omega
  · intro r hr
    let u : ℕ := (r + (t : ZMod k) - ((m + 1 : ℕ) : ZMod k)).val
    have hu_lt : u < k := ZMod.val_lt _
    have hphi : φ (m + 1 + u) = r := by
      dsimp only [φ]
      have hval : ((u : ℕ) : ZMod k) = r + (t : ZMod k) - ((m : ZMod k) + 1) := by
        dsimp only [u]; rw [ZMod.natCast_zmod_val]; push_cast; ring
      rw [Int.cast_sub, Int.cast_natCast]; push_cast; rw [hval]; ring
    have hmem : ((((m + 1 + u : ℕ) : ℤ) - t : ℤ) : ZMod k) ∈ R := by
      change φ (m + 1 + u) ∈ R; rwa [hphi]
    exact ⟨m + 1 + u, ⟨⟨by omega, hmem⟩, ⟨by omega, by omega⟩⟩, hphi⟩

/-- Exact prefix count bounds `(N / k) * R.ncard ≤ |E ∩ [1, N]| ≤ (N / k) * R.ncard + k` for a
union of residue classes modulo `k ≥ 1`. -/
private lemma prefixCardIcc_periodic_bounds {k : ℕ} (hk : 1 ≤ k) (R : Set (ZMod k)) (t : ℤ)
    (N : ℕ) :
    (N / k) * R.ncard ≤
        Dynamics.prefixCardIcc {x : ℕ | 1 ≤ x ∧ (((x : ℤ) - t : ℤ) : ZMod k) ∈ R} N ∧
      Dynamics.prefixCardIcc {x : ℕ | 1 ≤ x ∧ (((x : ℤ) - t : ℤ) : ZMod k) ∈ R} N ≤
        (N / k) * R.ncard + k := by
  let E := {x : ℕ | 1 ≤ x ∧ (((x : ℤ) - t : ℤ) : ZMod k) ∈ R}
  have hexact : ∀ q : ℕ, (E ∩ Set.Icc 1 (q * k)).ncard = q * R.ncard := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hunion : E ∩ Set.Icc 1 ((q + 1) * k) =
          (E ∩ Set.Icc 1 (q * k)) ∪ (E ∩ Set.Icc (q * k + 1) (q * k + k)) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_union, Nat.succ_mul]
        exact ⟨fun ⟨hxE, hx1, hx2⟩ ↦ if hle : x ≤ q * k then Or.inl ⟨hxE, hx1, hle⟩
            else Or.inr ⟨hxE, by omega, hx2⟩,
          fun h ↦ h.elim (fun ⟨hxE, hx1, hx2⟩ ↦ ⟨hxE, hx1, by omega⟩)
            (fun ⟨hxE, hx1, hx2⟩ ↦ ⟨hxE, by omega, hx2⟩)⟩
      have hdisj : Disjoint (E ∩ Set.Icc 1 (q * k)) (E ∩ Set.Icc (q * k + 1) (q * k + k)) := by
        rw [Set.disjoint_left]; rintro x ⟨_, _, hx1⟩ ⟨_, hx2, _⟩; omega
      rw [hunion, Set.ncard_union_eq hdisj ((Set.finite_Icc _ _).inter_of_right E)
        ((Set.finite_Icc _ _).inter_of_right E), ih, card_filter_Icc_periodic_block hk R t (q * k),
        Nat.succ_mul]
  rw [Dynamics.prefixCardIcc_def]
  set q := N / k
  have hqk : q * k ≤ N := Nat.div_mul_le_self N k
  have hNlt : N < q * k + k := by
    have h1 := Nat.lt_mul_div_succ N hk
    rw [mul_add, mul_one, mul_comm] at h1
    exact h1
  refine ⟨?_, ?_⟩
  · rw [← hexact q]
    exact Set.ncard_le_ncard (Set.inter_subset_inter_right E (Set.Icc_subset_Icc_right hqk))
      ((Set.finite_Icc _ _).inter_of_right E)
  · have hsub : E ∩ Set.Icc 1 N ⊆ (E ∩ Set.Icc 1 (q * k)) ∪ Set.Ioc (q * k) N :=
      fun x ⟨hxE, hx1, hxN⟩ ↦ if hle : x ≤ q * k then Or.inl ⟨hxE, hx1, hle⟩
        else Or.inr ⟨by omega, hxN⟩
    calc
      (E ∩ Set.Icc 1 N).ncard
          ≤ ((E ∩ Set.Icc 1 (q * k)) ∪ Set.Ioc (q * k) N).ncard :=
        Set.ncard_le_ncard hsub
          (((Set.finite_Icc _ _).inter_of_right E).union (Set.finite_Ioc _ _))
      _ ≤ (E ∩ Set.Icc 1 (q * k)).ncard + (Set.Ioc (q * k) N).ncard := Set.ncard_union_le _ _
      _ = q * R.ncard + (N - q * k) := by
        rw [hexact q, ← Finset.coe_Ioc, Set.ncard_coe_finset, Nat.card_Ioc]
      _ ≤ q * R.ncard + k := by omega

/-- Every shifted union of residue classes `{x ≥ 1 : (x - t mod k) ∈ R}` (`k ≥ 1`) has exact
natural density `R.ncard / k`. -/
theorem hasNaturalDensity_periodic {k : ℕ} (hk : 1 ≤ k) (R : Set (ZMod k)) (t : ℤ) :
    HasNaturalDensity {x : ℕ | 1 ≤ x ∧ (((x : ℤ) - t : ℤ) : ZMod k) ∈ R}
      ((R.ncard : ℝ) / (k : ℝ)) := by
  rw [hasNaturalDensity_iff, Metric.tendsto_atTop]
  intro ε hε
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have : NeZero k := ⟨Nat.pos_iff_ne_zero.mp hk⟩
  have hRle : (R.ncard : ℝ) ≤ k := by
    have hle : R.ncard ≤ k := (Set.ncard_le_ncard (Set.subset_univ R)).trans_eq
      (by rw [Set.ncard_univ, Nat.card_zmod])
    exact_mod_cast hle
  refine ⟨max 1 (⌈(k : ℝ) / ε⌉₊ + 1), fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNgt : (k : ℝ) / ε < N := by
    have hceil : ⌈(k : ℝ) / ε⌉₊ + 1 ≤ N := (le_max_right _ _).trans hN
    have h2 : (⌈(k : ℝ) / ε⌉₊ : ℝ) < N := by exact_mod_cast hceil
    linarith [Nat.le_ceil ((k : ℝ) / ε)]
  have hk_lt : (k : ℝ) < ε * (N : ℝ) := by rwa [← div_lt_iff₀' hε]
  obtain ⟨hlo, hhi⟩ := prefixCardIcc_periodic_bounds hk R t N
  have hdiv_lo : (N : ℝ) - k < ((N / k : ℕ) : ℝ) * k := by
    have hmod' : (N : ℝ) < k * (((N / k : ℕ) : ℝ) + 1) :=
      by exact_mod_cast Nat.lt_mul_div_succ N hk
    linarith
  have hdiv_hi : ((N / k : ℕ) : ℝ) * k ≤ N := by exact_mod_cast Nat.div_mul_le_self N k
  have hq_lo : (N : ℝ) / (k : ℝ) - 1 ≤ ((N / k : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hkpos]; linarith
  have hq_hi : ((N / k : ℕ) : ℝ) ≤ (N : ℝ) / (k : ℝ) := by rwa [le_div_iff₀ hkpos]
  have hc_lo : (((N / k : ℕ) : ℝ) * (R.ncard : ℝ)) ≤
      (Dynamics.prefixCardIcc {x : ℕ | 1 ≤ x ∧ (((x : ℤ) - t : ℤ) : ZMod k) ∈ R} N : ℝ) := by
    exact_mod_cast hlo
  have hc_hi :
      (Dynamics.prefixCardIcc {x : ℕ | 1 ≤ x ∧ (((x : ℤ) - t : ℤ) : ZMod k) ∈ R} N : ℝ) ≤
        ((N / k : ℕ) : ℝ) * (R.ncard : ℝ) + (k : ℝ) := by exact_mod_cast hhi
  have hm_lo := mul_le_mul_of_nonneg_right hq_lo (Nat.cast_nonneg R.ncard)
  have hm_hi := mul_le_mul_of_nonneg_right hq_hi (Nat.cast_nonneg R.ncard)
  have hid : ((N : ℝ) / (k : ℝ)) * (R.ncard : ℝ) = ((R.ncard : ℝ) / (k : ℝ)) * (N : ℝ) := by ring
  rw [Real.dist_eq, abs_lt]
  refine ⟨lt_sub_iff_add_lt.mpr ((lt_div_iff₀ hNpos).mpr (by linarith)),
    sub_lt_iff_lt_add.mpr ((div_lt_iff₀ hNpos).mpr (by linarith))⟩

/-- Asymptotic subadditivity of upper natural density over countable families: given `E : ℕ → Set ℕ`
and `δ : ℕ → ℝ` with `0 ≤ δ j`, `Summable δ`, and `Dynamics.upperNaturalDensity (E j) ≤ δ j` for
every `j`, there exists `S ⊆ posNatSet` such that `E j \ S` is finite for every `j` and
`Dynamics.upperNaturalDensity S ≤ ∑' j, δ j`. -/
theorem lem_subadd_of_upperNaturalDensity_le (E : ℕ → Set ℕ) (δ : ℕ → ℝ)
    (hδ0 : ∀ j : ℕ, 0 ≤ δ j) (hδ : Summable δ)
    (hE : ∀ j : ℕ, Dynamics.upperNaturalDensity (E j) ≤ δ j) :
    ∃ S : Set ℕ, S ⊆ posNatSet ∧ (∀ j : ℕ, (E j \ S).Finite) ∧
      Dynamics.upperNaturalDensity S ≤ ∑' j : ℕ, δ j := by
  have hev : ∀ i J : ℕ, ∃ M : ℕ, ∀ N ≥ M,
      (Dynamics.prefixCardIcc (E i) N : ℝ) ≤ (δ i + 1 / ((J : ℝ) + 1) ^ 2) * (N : ℝ) := by
    intro i J
    have hlt : Dynamics.upperNaturalDensity (E i) < δ i + 1 / ((J : ℝ) + 1) ^ 2 := by
      linarith [hE i, show (0 : ℝ) < 1 / ((J : ℝ) + 1) ^ 2 by positivity]
    rw [Dynamics.upperNaturalDensity_def] at hlt
    have hlim := Filter.eventually_lt_of_limsup_lt hlt (Dynamics.isBoundedUnder_prefixCardIcc_div _)
    refine eventually_atTop.mp ?_
    filter_upwards [hlim, eventually_ge_atTop 1] with N hN hN1
    exact ((div_lt_iff₀ (by exact_mod_cast hN1 : (0 : ℝ) < N)).mp hN).le
  choose Mf hMf using hev
  let m : ℕ → ℕ := fun J ↦ ∑ i ∈ Finset.range (J + 1), Mf i J
  let M : ℕ → ℕ := fun J ↦ J + ∑ J' ∈ Finset.range (J + 1), m J'
  have hMge : ∀ J : ℕ, J ≤ M J := fun J ↦ by dsimp only [M]; omega
  have hMf_le : ∀ i J : ℕ, i ≤ J → Mf i J ≤ M J := fun i J hiJ ↦
    (Finset.single_le_sum (f := fun i ↦ Mf i J) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))).trans
      ((Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_self J))).trans (Nat.le_add_left _ J))
  let S : Set ℕ := {x : ℕ | 1 ≤ x ∧ ∃ j : ℕ, x ∈ E j ∧ M j < x}
  refine ⟨S, fun x hx ↦ hx.1, fun j ↦ ?_, ?_⟩
  · refine (Set.finite_Iic (M j)).subset fun x hx ↦ ?_
    simp only [Set.mem_Iic]; by_contra hgt
    exact hx.2 ⟨by omega, j, hx.1, not_le.mp hgt⟩
  · refine le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨J0, hJ0⟩ := exists_nat_one_div_lt hη
    refine Dynamics.upperNaturalDensity_le_of_eventually_le_const_Icc ?_
    filter_upwards [eventually_ge_atTop (max 1 (M J0))] with N hN
    have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
    have hMJ0 : M J0 ≤ N := (le_max_right _ _).trans hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    rw [div_le_iff₀ hNpos]
    let J := Nat.findGreatest (fun J ↦ M J ≤ N) N
    have hJ0N : J0 ≤ N := (hMge J0).trans hMJ0
    have hMJ : M J ≤ N := Nat.findGreatest_spec (P := fun J ↦ M J ≤ N) hJ0N hMJ0
    have hJ0J : J0 ≤ J := Nat.le_findGreatest (P := fun J ↦ M J ≤ N) hJ0N hMJ0
    have hbig : ∀ j : ℕ, J < j → N < M j := fun j hj ↦
      if hjN : j ≤ N then not_le.mp (Nat.findGreatest_is_greatest (P := fun J ↦ M J ≤ N) hj hjN)
      else lt_of_lt_of_le (not_le.mp hjN) (hMge j)
    have hsub : S ∩ Set.Icc 1 N ⊆ ⋃ j ∈ Finset.range (J + 1), (E j ∩ Set.Icc 1 N) := by
      rintro x ⟨⟨_, j, hjE, hjx⟩, hxI⟩
      have hjJ : j ≤ J := by
        by_contra hcon; exact absurd hxI.2 (not_le.mpr ((hbig j (not_le.mp hcon)).trans hjx))
      exact Set.mem_biUnion (Finset.mem_range.mpr (by omega)) ⟨hjE, hxI⟩
    have hcnt_nat : Dynamics.prefixCardIcc S N ≤
        ∑ j ∈ Finset.range (J + 1), Dynamics.prefixCardIcc (E j) N := by
      classical
      simp only [Dynamics.prefixCardIcc_eq_card_filter]
      refine (Finset.card_le_card fun x hx ↦ ?_).trans Finset.card_biUnion_le
      simp only [Finset.mem_filter, Finset.mem_Icc] at hx
      have hmem := hsub ⟨hx.2, hx.1⟩
      simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hmem
      obtain ⟨j, hj, hjE, _⟩ := hmem
      exact Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_range.mpr hj, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hx.1, hjE⟩⟩
    have hcnt : (Dynamics.prefixCardIcc S N : ℝ) ≤
        ∑ j ∈ Finset.range (J + 1), (Dynamics.prefixCardIcc (E j) N : ℝ) := by
      exact_mod_cast hcnt_nat
    have hterm : ∀ j ∈ Finset.range (J + 1),
        (Dynamics.prefixCardIcc (E j) N : ℝ) ≤ (δ j + 1 / ((J : ℝ) + 1) ^ 2) * (N : ℝ) :=
      fun j hj ↦ hMf j J N ((hMf_le j J (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans hMJ)
    have hpart : ∑ j ∈ Finset.range (J + 1), δ j ≤ ∑' j : ℕ, δ j :=
      hδ.sum_le_tsum _ fun j _ ↦ hδ0 j
    have hJη : 1 / ((J : ℝ) + 1) ≤ η :=
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ hJ0J)).trans hJ0.le
    calc
      (Dynamics.prefixCardIcc S N : ℝ)
          ≤ ∑ j ∈ Finset.range (J + 1), (δ j + 1 / ((J : ℝ) + 1) ^ 2) * (N : ℝ) :=
        hcnt.trans (Finset.sum_le_sum hterm)
      _ = ((∑ j ∈ Finset.range (J + 1), δ j) + 1 / ((J : ℝ) + 1)) * (N : ℝ) := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]; congr 1; push_cast; field_simp
      _ ≤ ((∑' j : ℕ, δ j) + η) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hNpos.le

/-- Countable natural-density union lemma: if `E : ℕ → Set ℕ` have natural densities `δ : ℕ → ℝ`
with `Summable δ`, then there exists `S ⊆ posNatSet` such that `E j \ S` (and hence
`(E j ∩ posNatSet) \ S`) is finite for every `j` and
`Dynamics.upperNaturalDensity S ≤ ∑' j, δ j`. -/
theorem lem_subadd (E : ℕ → Set ℕ) (δ : ℕ → ℝ) (hE : ∀ j : ℕ, HasNaturalDensity (E j) (δ j))
    (hδ : Summable δ) :
    ∃ S : Set ℕ, S ⊆ posNatSet ∧ (∀ j : ℕ, (E j \ S).Finite) ∧
      (∀ j : ℕ, ((E j ∩ posNatSet) \ S).Finite) ∧
      Dynamics.upperNaturalDensity S ≤ ∑' j : ℕ, δ j := by
  obtain ⟨S, hSpos, hSfin, hSdens⟩ := lem_subadd_of_upperNaturalDensity_le E δ
    (fun j ↦ (hE j).nonneg) hδ (fun j ↦ (hE j).upperNaturalDensity_eq.le)
  exact ⟨S, hSpos, hSfin,
    fun j ↦ (hSfin j).subset (Set.sdiff_subset_sdiff_left Set.inter_subset_left), hSdens⟩

end Subadditivity

end Papers.arxiv_2610_39637
