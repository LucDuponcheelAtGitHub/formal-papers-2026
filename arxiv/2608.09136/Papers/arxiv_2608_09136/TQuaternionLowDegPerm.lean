module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Telveenus, "Permutation Polynomials over
   Z_n and T-quaternion Rings", arXiv:2608.09136 (v2), https://arxiv.org/abs/2608.09136.
   Original paper copyright (c) 2026 A. Telveenus, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5,
   Disclaimer of Warranties and Limitation of Liability). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   licensors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Squarefree
public import Papers.arxiv_2608_09136.QuaternionRings
public import Papers.arxiv_2608_09136.ZModPermPoly

/-!
# Quadratic and Cubic Permutation Polynomials over T-Quaternion Rings $\mathcal{S}_{\mathbb{Z}_n}$

This module formalizes the quadratic and cubic results of Section 4 (`T-quaternions.tex`, lines
250–326) of A. Telveenus, *"Permutation Polynomials over $\mathbb{Z}_n$ and T-quaternion Rings"*
(`arXiv:2608.09136v2`), together with complete repaired classifications and counterexamples where
the source coordinate formula for $A X^2 + B X$ omits imaginary cross-terms:

1. **Exact coordinate expansions on $\mathcal{S}_R$**: for any commutative ring $R$ and
   $A, B, C_0, q \in \mathcal{S}_R$, we establish the exact real and diagonal-imaginary coordinates
   of $(A X^2 + B X)(q)$ (`eval_quadratic_homog_re`, `eval_quadratic_homog_imDiag`), exhibiting the
   $-6 a_1 w a - 3 a_2 a$ and $2 w_1 w a + w_2 a$ terms, as well as the homogeneous cubic expansion
   of $(A X^3 + B X^2 + C_0 X)(q)$ (`eval_cubic_homog_re`, `eval_cubic_homog_imDiag`).
2. **Quadratic permutation polynomials over $\mathcal{S}_{\mathbb{Z}_2}$**: we prove that the two
   polynomials $(1, 0) X^2 + (1, 1) X$ and $(1, 0) X^2 + (0, 1) X$ fail to permute
   $\mathcal{S}_{\mathbb{Z}_2}$, classify the two constant-free quadratic permutation polynomials
   $(1, 1) X^2 + (1, 0) X$ and $(1, 1) X^2 + (0, 1) X$, and prove that
   $\mathcal{S}_{\mathbb{Z}_2}[X]$ has exactly $8$ quadratic permutation polynomials and $0$
   quadratic complete permutation polynomials.
3. **Complete classification of quadratic permutation polynomials over $\mathcal{S}_{\mathbb{Z}_n}$
   ($n > 0$)**: we construct explicit degree-$2$ permutation polynomials over
   $\mathcal{S}_{\mathbb{Z}_3}$, $\mathcal{S}_{\mathbb{Z}_4}$, and $\mathcal{S}_{\mathbb{Z}_{25}}$,
   and prove the sharp necessary and sufficient criterion: for $n > 0$ (and in particular $n > 1$ or
   $n > 2$), $\mathcal{S}_{\mathbb{Z}_n}[X]$ contains no quadratic permutation polynomial if and
   only if $n$ is squarefree and $\gcd(n, 6) = 1$.
4. **Cubic permutation polynomials over $\mathcal{S}_{\mathbb{Z}_2}$ and $n^2$-divisibility**: we
   classify the $4$ constant-free cubic permutation polynomials over $\mathcal{S}_{\mathbb{Z}_2}$,
   deduce that $\mathcal{S}_{\mathbb{Z}_2}[X]$ has $16$ cubic permutation polynomials and $0$ cubic
   complete permutation polynomials, prove that $n^2$ divides both cubic counts over
   $\mathcal{S}_{\mathbb{Z}_n}$ for every $n \in \mathbb{N}$, and exhibit an explicit cubic complete
   permutation polynomial over $\mathcal{S}_{\mathbb{Z}_3}$ ($n = 3 > 2$).

## Main declarations

- `TQuaternion.eval_quadratic_homog_re`, `TQuaternion.eval_quadratic_homog_imDiag`,
  `TQuaternion.eval_cubic_homog_re`, `TQuaternion.eval_cubic_homog_imDiag`: coordinate expansions of
  homogeneous quadratic and cubic polynomials over $\mathcal{S}_R$.
- `TQuaternion.not_isPermutation_paper_quad_one_zmod_two`,
  `TQuaternion.not_isPermutation_paper_quad_two_zmod_two`,
  `TQuaternion.isHomogQuadraticPerm_tQuaternion_zmod_two_iff`,
  `TQuaternion.natCard_quadratic_isPermutation_tQuaternion_zmod_two`,
  `TQuaternion.natCard_quadratic_isPermutation_tQuaternion_zmod_two_ne_24`,
  `TQuaternion.not_exists_quadratic_isCompletePermutation_tQuaternion_zmod_two`,
  `TQuaternion.natCard_quadratic_isCompletePermutation_tQuaternion_zmod_two`: counterexamples and
  sharp quadratic counts over $\mathcal{S}_{\mathbb{Z}_2}$.
- `TQuaternion.exists_quadratic_isPermutation_tQuaternion_zmod_three`,
  `TQuaternion.exists_quadratic_isPermutation_tQuaternion_zmod_four`,
  `TQuaternion.exists_quadratic_isPermutation_tQuaternion_zmod_25`,
  `TQuaternion.not_exists_quadratic_isPermutation_tQuaternion_zmod_iff_of_pos`,
  `TQuaternion.not_exists_quadratic_isPermutation_tQuaternion_zmod_iff`,
  `TQuaternion.not_exists_quadratic_isPermutation_tQuaternion_zmod_iff_of_two_lt`,
  `TQuaternion.natCard_quadratic_isPermutation_tQuaternion_zmod_eq_zero`: counterexamples for
  $n > 2$ and complete characterization over $\mathcal{S}_{\mathbb{Z}_n}$.
- `TQuaternion.isHomogCubicPerm_tQuaternion_zmod_two_iff`,
  `TQuaternion.natCard_cubic_isPermutation_tQuaternion_zmod_two`,
  `TQuaternion.not_exists_cubic_isCompletePermutation_tQuaternion_zmod_two`,
  `TQuaternion.natCard_cubic_isCompletePermutation_tQuaternion_zmod_two`: cubic classification and
  enumeration over $\mathcal{S}_{\mathbb{Z}_2}$.
- `TQuaternion.sq_dvd_natCard_cubic_isPermutation_tQuaternion_zmod`,
  `TQuaternion.sq_dvd_natCard_cubic_isCompletePermutation_tQuaternion_zmod`,
  `TQuaternion.exists_cubic_isCompletePermutation_tQuaternion_zmod_three`: $n^2$-divisibility of
  cubic permutation and complete permutation counts over $\mathcal{S}_{\mathbb{Z}_n}$ and positive
  inhabitation at $n = 3$.

## Source correspondence

- Section 4 (`T-quaternions.tex`, lines 250–326):
  - Coordinate expansions (lines 257, 270):
    `TQuaternion.eval_quadratic_homog_re`, `TQuaternion.eval_quadratic_homog_imDiag`,
    `TQuaternion.eval_cubic_homog_re`, `TQuaternion.eval_cubic_homog_imDiag`.
  - `\label{rd26}` (Proposition 20, lines 251–258):
    `TQuaternion.not_isPermutation_paper_quad_one_zmod_two`,
    `TQuaternion.not_isPermutation_paper_quad_two_zmod_two`,
    `TQuaternion.isHomogQuadraticPerm_tQuaternion_zmod_two_iff`,
    `TQuaternion.natCard_quadratic_isPermutation_tQuaternion_zmod_two`,
    `TQuaternion.not_exists_quadratic_isCompletePermutation_tQuaternion_zmod_two`,
    `TQuaternion.natCard_quadratic_isCompletePermutation_tQuaternion_zmod_two`.
  - Proposition 21 (lines 259–265):
    `TQuaternion.exists_quadratic_isPermutation_tQuaternion_zmod_three`,
    `TQuaternion.exists_quadratic_isPermutation_tQuaternion_zmod_four`,
    `TQuaternion.exists_quadratic_isPermutation_tQuaternion_zmod_25`,
    `TQuaternion.not_exists_quadratic_isPermutation_tQuaternion_zmod_iff`,
    `TQuaternion.not_exists_quadratic_isPermutation_tQuaternion_zmod_iff_of_two_lt`,
    `TQuaternion.natCard_quadratic_isPermutation_tQuaternion_zmod_eq_zero`.
  - `\label{rd27}` (Proposition 22, lines 266–322):
    `TQuaternion.isHomogCubicPerm_tQuaternion_zmod_two_iff`,
    `TQuaternion.natCard_cubic_isPermutation_tQuaternion_zmod_two`,
    `TQuaternion.not_exists_cubic_isCompletePermutation_tQuaternion_zmod_two`,
    `TQuaternion.natCard_cubic_isCompletePermutation_tQuaternion_zmod_two`.
  - Concluding $n^2$-proportionality observation (line 324):
    `TQuaternion.sq_dvd_natCard_cubic_isPermutation_tQuaternion_zmod`,
    `TQuaternion.sq_dvd_natCard_cubic_isCompletePermutation_tQuaternion_zmod`,
    `TQuaternion.exists_cubic_isCompletePermutation_tQuaternion_zmod_three`.
-/

@[expose] public section

open scoped Polynomial
open Polynomial

namespace Papers.«arxiv_2608_09136»

namespace TQuaternion

section CoordinateExpansions

variable {R : Type*} [CommRing R]

/-- Real coordinate of $(A X^2 + B X)(q)$ over `TQuaternion R`:
$w_1 (w^2 - 3a^2) - 6 a_1 w a + w_2 w - 3 a_2 a$. -/
theorem eval_quadratic_homog_re (A B q : TQuaternion R) :
    ((C A * X ^ 2 + C B * X : (TQuaternion R)[X]).eval q).re =
      A.re * (q.re ^ 2 - 3 * q.imDiag ^ 2) - 6 * A.imDiag * q.re * q.imDiag +
        B.re * q.re - 3 * B.imDiag * q.imDiag := by
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, re_add, re_mul, re_sq, imDiag_sq]
  ring

/-- Diagonal-imaginary coordinate of $(A X^2 + B X)(q)$ over `TQuaternion R`:
$a_1 (w^2 - 3a^2) + 2 w_1 w a + a_2 w + w_2 a$. -/
theorem eval_quadratic_homog_imDiag (A B q : TQuaternion R) :
    ((C A * X ^ 2 + C B * X : (TQuaternion R)[X]).eval q).imDiag =
      A.imDiag * (q.re ^ 2 - 3 * q.imDiag ^ 2) + 2 * A.re * q.re * q.imDiag +
        B.imDiag * q.re + B.re * q.imDiag := by
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, imDiag_add, imDiag_mul, re_sq, imDiag_sq]
  ring

/-- Real coordinate of $(A X^3 + B X^2 + C_0 X)(q)$ over `TQuaternion R`:
$w_1 w (w^2 - 9a^2) - 9 a a_1 (w^2 - a^2) + w_2 (w^2 - 3a^2) - 6 a_2 w a + w_3 w - 3 a_3 a$. -/
theorem eval_cubic_homog_re (A B C₀ q : TQuaternion R) :
    ((C A * X ^ 3 + C B * X ^ 2 + C C₀ * X : (TQuaternion R)[X]).eval q).re =
      A.re * q.re * (q.re ^ 2 - 9 * q.imDiag ^ 2) -
        9 * q.imDiag * A.imDiag * (q.re ^ 2 - q.imDiag ^ 2) +
        B.re * (q.re ^ 2 - 3 * q.imDiag ^ 2) - 6 * B.imDiag * q.re * q.imDiag +
        C₀.re * q.re - 3 * C₀.imDiag * q.imDiag := by
  simp only [eval_add, eval_mul, eval_C, eval_X, pow_succ, pow_zero, one_mul, re_add, re_mul,
    imDiag_mul]
  ring

/-- Diagonal-imaginary coordinate of $(A X^3 + B X^2 + C_0 X)(q)$ over `TQuaternion R`:
$3 w_1 a (w^2 - a^2) + a_1 w (w^2 - 9a^2) + 2 w_2 w a + a_2 (w^2 - 3a^2) + w_3 a + a_3 w$. -/
theorem eval_cubic_homog_imDiag (A B C₀ q : TQuaternion R) :
    ((C A * X ^ 3 + C B * X ^ 2 + C C₀ * X : (TQuaternion R)[X]).eval q).imDiag =
      3 * A.re * q.imDiag * (q.re ^ 2 - q.imDiag ^ 2) +
        A.imDiag * q.re * (q.re ^ 2 - 9 * q.imDiag ^ 2) +
        2 * B.re * q.re * q.imDiag + B.imDiag * (q.re ^ 2 - 3 * q.imDiag ^ 2) +
        C₀.re * q.imDiag + C₀.imDiag * q.re := by
  simp only [eval_add, eval_mul, eval_C, eval_X, pow_succ, pow_zero, one_mul, imDiag_add,
    imDiag_mul, re_mul]
  ring

end CoordinateExpansions

section ZModTwoPreliminaries

private def pairwiseDistinctFour {α : Type*} (y₀ y₁ y₂ y₃ : α) : Prop :=
  y₀ ≠ y₁ ∧ y₀ ≠ y₂ ∧ y₀ ≠ y₃ ∧ y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃

private instance instDecidablePairwiseDistinctFour {α : Type*} [DecidableEq α]
    (y₀ y₁ y₂ y₃ : α) : Decidable (pairwiseDistinctFour y₀ y₁ y₂ y₃) := by
  unfold pairwiseDistinctFour
  infer_instance

private lemma eq_mk_cases_zmod_two (q : TQuaternion (ZMod 2)) :
    q = mk 0 0 ∨ q = mk 0 1 ∨ q = mk 1 0 ∨ q = mk 1 1 := by
  have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rw [← mk_re_imDiag q]
  rcases h2 q.re with hr | hr <;> rcases h2 q.imDiag with hi | hi <;> simp [hr, hi]

private lemma injective_tQuaternion_zmod_two_iff
    {g : TQuaternion (ZMod 2) → TQuaternion (ZMod 2)} :
    Function.Injective g ↔
      pairwiseDistinctFour (g (mk 0 0)) (g (mk 0 1)) (g (mk 1 0)) (g (mk 1 1)) := by
  have hne01 : (mk 0 0 : TQuaternion (ZMod 2)) ≠ mk 0 1 := by decide
  have hne02 : (mk 0 0 : TQuaternion (ZMod 2)) ≠ mk 1 0 := by decide
  have hne03 : (mk 0 0 : TQuaternion (ZMod 2)) ≠ mk 1 1 := by decide
  have hne12 : (mk 0 1 : TQuaternion (ZMod 2)) ≠ mk 1 0 := by decide
  have hne13 : (mk 0 1 : TQuaternion (ZMod 2)) ≠ mk 1 1 := by decide
  have hne23 : (mk 1 0 : TQuaternion (ZMod 2)) ≠ mk 1 1 := by decide
  refine ⟨fun hinj ↦ ⟨fun h ↦ hne01 (hinj h), fun h ↦ hne02 (hinj h), fun h ↦ hne03 (hinj h),
      fun h ↦ hne12 (hinj h), fun h ↦ hne13 (hinj h), fun h ↦ hne23 (hinj h)⟩,
    fun ⟨h01, h02, h03, h12, h13, h23⟩ q₁ q₂ hq ↦ ?_⟩
  rcases eq_mk_cases_zmod_two q₁ with rfl | rfl | rfl | rfl <;>
    rcases eq_mk_cases_zmod_two q₂ with rfl | rfl | rfl | rfl
  · rfl
  · exact absurd hq h01
  · exact absurd hq h02
  · exact absurd hq h03
  · exact absurd hq.symm h01
  · rfl
  · exact absurd hq h12
  · exact absurd hq h13
  · exact absurd hq.symm h02
  · exact absurd hq.symm h12
  · rfl
  · exact absurd hq h23
  · exact absurd hq.symm h03
  · exact absurd hq.symm h13
  · exact absurd hq.symm h23
  · rfl

private lemma natCard_homog_quadratic_eq {R : Type*} [Semiring R] {P : R[X] → Prop}
    {Q : R × R → Prop} (hP : ∀ A B : R, P (C A * X ^ 2 + C B * X) ↔ Q (A, B)) :
    Nat.card {f : R[X] // f.natDegree = 2 ∧ f.coeff 0 = 0 ∧ P f} =
      Nat.card {p : R × R // p.1 ≠ 0 ∧ Q p} := by
  have hdecomp : ∀ (g : R[X]), g.natDegree = 2 → g.coeff 0 = 0 →
      g = C (g.coeff 2) * X ^ 2 + C (g.coeff 1) * X := fun g hg h0 ↦ by
    have h := congrArg Subtype.val ((quadraticPolyEquiv R).symm_apply_apply ⟨g, hg⟩).symm
    simpa [h0] using h
  let e : {f : R[X] // f.natDegree = 2 ∧ f.coeff 0 = 0 ∧ P f} ≃
      {p : R × R // p.1 ≠ 0 ∧ Q p} :=
    { toFun := fun f ↦
        ⟨(f.1.coeff 2, f.1.coeff 1), coeff_ne_zero_of_natDegree_eq (by omega) f.2.1,
          (hP _ _).mp (hdecomp f.1 f.2.1 f.2.2.1 ▸ f.2.2.2)⟩
      invFun := fun p ↦
        ⟨C p.1.1 * X ^ 2 + C p.1.2 * X,
          by simpa using natDegree_quadratic_eq_two p.2.1 p.1.2 0,
          by simp,
          (hP _ _).mpr p.2.2⟩
      left_inv := fun f ↦ Subtype.ext (hdecomp f.1 f.2.1 f.2.2.1).symm
      right_inv := fun ⟨⟨A, B⟩, _⟩ ↦ Subtype.ext (Prod.ext (by simp) (by simp)) }
  exact Nat.card_congr e

private lemma natCard_homog_cubic_eq {R : Type*} [Semiring R] {P : R[X] → Prop}
    {Q : R × R × R → Prop}
    (hP : ∀ A B C₀ : R, P (C A * X ^ 3 + C B * X ^ 2 + C C₀ * X) ↔ Q (A, B, C₀)) :
    Nat.card {f : R[X] // f.natDegree = 3 ∧ f.coeff 0 = 0 ∧ P f} =
      Nat.card {p : R × R × R // p.1 ≠ 0 ∧ Q p} := by
  have hdecomp : ∀ (g : R[X]), g.natDegree = 3 → g.coeff 0 = 0 →
      g = C (g.coeff 3) * X ^ 3 + C (g.coeff 2) * X ^ 2 + C (g.coeff 1) * X := fun g hg h0 ↦ by
    have h := congrArg Subtype.val ((cubicPolyEquiv R).symm_apply_apply ⟨g, hg⟩).symm
    simpa [h0] using h
  let e : {f : R[X] // f.natDegree = 3 ∧ f.coeff 0 = 0 ∧ P f} ≃
      {p : R × R × R // p.1 ≠ 0 ∧ Q p} :=
    { toFun := fun f ↦
        ⟨(f.1.coeff 3, f.1.coeff 2, f.1.coeff 1),
          coeff_ne_zero_of_natDegree_eq (by omega) f.2.1,
          (hP _ _ _).mp (hdecomp f.1 f.2.1 f.2.2.1 ▸ f.2.2.2)⟩
      invFun := fun p ↦
        ⟨C p.1.1 * X ^ 3 + C p.1.2.1 * X ^ 2 + C p.1.2.2 * X,
          by simpa using natDegree_cubic_eq_three p.2.1 p.1.2.1 p.1.2.2 0,
          by simp,
          (hP _ _ _).mpr p.2.2⟩
      left_inv := fun f ↦ Subtype.ext (hdecomp f.1 f.2.1 f.2.2.1).symm
      right_inv := fun ⟨⟨A, B, C₀⟩, _⟩ ↦
        Subtype.ext (Prod.ext (by simp) (Prod.ext (by simp) (by simp))) }
  exact Nat.card_congr e

end ZModTwoPreliminaries

section QuadraticZModTwo

/-- Counterexample over $\mathcal{S}_{\mathbb{Z}_2}$: the quadratic polynomial
$(1, 0) X^2 + (1, 1) X$ is not a permutation polynomial (and hence not a complete permutation
polynomial), since both $(0, 0)$ and $(1, 1)$ evaluate to $0$. -/
theorem not_isPermutation_paper_quad_one_zmod_two :
    ¬ (C (mk (1 : ZMod 2) 0) * X ^ 2 + C (mk 1 1) * X).IsPermutation := by
  intro hf
  have hinj := (isPermutation_iff.mp hf).1
  have heq :
      (C (mk (1 : ZMod 2) 0) * X ^ 2 + C (mk 1 1) * X).eval (mk 0 0) =
        (C (mk (1 : ZMod 2) 0) * X ^ 2 + C (mk 1 1) * X).eval (mk 1 1) := by
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    decide
  have h01 : (mk 0 0 : TQuaternion (ZMod 2)) = mk 1 1 := hinj heq
  exact absurd h01 (by decide)

/-- Counterexample over $\mathcal{S}_{\mathbb{Z}_2}$: the quadratic polynomial
$(1, 0) X^2 + (0, 1) X$ is not a permutation polynomial (and hence not a complete permutation
polynomial), since both $(0, 0)$ and $(0, 1)$ evaluate to $0$. -/
theorem not_isPermutation_paper_quad_two_zmod_two :
    ¬ (C (mk (1 : ZMod 2) 0) * X ^ 2 + C (mk 0 1) * X).IsPermutation := by
  intro hf
  have hinj := (isPermutation_iff.mp hf).1
  have heq :
      (C (mk (1 : ZMod 2) 0) * X ^ 2 + C (mk 0 1) * X).eval (mk 0 0) =
        (C (mk (1 : ZMod 2) 0) * X ^ 2 + C (mk 0 1) * X).eval (mk 0 1) := by
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    decide
  have h01 : (mk 0 0 : TQuaternion (ZMod 2)) = mk 0 1 := hinj heq
  exact absurd h01 (by decide)

/-- Over $\mathcal{S}_{\mathbb{Z}_2}$ with $A \ne 0$, the homogeneous quadratic polynomial
$A X^2 + B X$ is a permutation polynomial if and only if $A = (1, 1)$ and
$B \in \{(1, 0), (0, 1)\}$. -/
theorem isHomogQuadraticPerm_tQuaternion_zmod_two_iff {A B : TQuaternion (ZMod 2)} (hA : A ≠ 0) :
    (C A * X ^ 2 + C B * X : (TQuaternion (ZMod 2))[X]).IsPermutation ↔
      A = mk 1 1 ∧ (B = mk 1 0 ∨ B = mk 0 1) := by
  have heval : (fun q : TQuaternion (ZMod 2) ↦ (C A * X ^ 2 + C B * X).eval q) =
      fun q : TQuaternion (ZMod 2) ↦ A * q ^ 2 + B * q := by
    funext q
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  rw [isPermutation_iff_injective, heval, injective_tQuaternion_zmod_two_iff]
  clear heval
  revert A B
  decide

/-- The `Nat.card` of quadratic permutation polynomials ($\mathrm{natDegree} = 2$) over
$\mathcal{S}_{\mathbb{Z}_2}$ equals $8$. -/
theorem natCard_quadratic_isPermutation_tQuaternion_zmod_two :
    Nat.card {f : (TQuaternion (ZMod 2))[X] // f.natDegree = 2 ∧ f.IsPermutation} = 8 := by
  rw [natCard_natDegree_isPermutation_eq_mul (by omega), natCard_zmod 2]
  have hhomog :
      Nat.card {f : (TQuaternion (ZMod 2))[X] //
          f.natDegree = 2 ∧ f.coeff 0 = 0 ∧ f.IsPermutation} =
        Nat.card {p : TQuaternion (ZMod 2) × TQuaternion (ZMod 2) //
          p.1 ≠ 0 ∧ p.1 = mk 1 1 ∧ (p.2 = mk 1 0 ∨ p.2 = mk 0 1)} := by
    refine (natCard_homog_quadratic_eq (P := IsPermutation)
      (Q := fun p ↦ (C p.1 * X ^ 2 + C p.2 * X).IsPermutation) (fun _ _ ↦ Iff.rfl)).trans ?_
    refine Nat.card_congr (Equiv.subtypeEquivRight fun p ↦ ?_)
    exact and_congr_right fun hA ↦ isHomogQuadraticPerm_tQuaternion_zmod_two_iff hA
  rw [hhomog, Nat.card_eq_fintype_card]
  decide

/-- Over $\mathcal{S}_{\mathbb{Z}_2}$, the `Nat.card` of quadratic permutation polynomials is not
$24$. -/
theorem natCard_quadratic_isPermutation_tQuaternion_zmod_two_ne_24 :
    Nat.card {f : (TQuaternion (ZMod 2))[X] // f.natDegree = 2 ∧ f.IsPermutation} ≠ 24 := by
  rw [natCard_quadratic_isPermutation_tQuaternion_zmod_two]
  decide

/-- There does not exist a quadratic complete permutation polynomial over
$\mathcal{S}_{\mathbb{Z}_2}$. -/
theorem not_exists_quadratic_isCompletePermutation_tQuaternion_zmod_two :
    ¬ ∃ f : (TQuaternion (ZMod 2))[X], f.natDegree = 2 ∧ IsCompletePermutation f := by
  rintro ⟨f, hd, hf⟩
  have hA : f.coeff 2 ≠ 0 := coeff_ne_zero_of_natDegree_eq (by omega) hd
  have hf_eq : f = C (f.coeff 2) * X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) :=
    congrArg Subtype.val ((quadraticPolyEquiv (TQuaternion (ZMod 2))).symm_apply_apply ⟨f, hd⟩).symm
  have hhomog : IsCompletePermutation (C (f.coeff 2) * X ^ 2 + C (f.coeff 1) * X) := by
    rwa [← isCompletePermutation_add_C_iff (f.coeff 0), ← hf_eq]
  rw [isCompletePermutation_iff] at hhomog
  have hadd : (C (f.coeff 2) * X ^ 2 + C (f.coeff 1) * X + X : (TQuaternion (ZMod 2))[X]) =
      C (f.coeff 2) * X ^ 2 + C (f.coeff 1 + 1) * X := by
    simp only [C_add, C_1]
    ring
  rw [hadd, isHomogQuadraticPerm_tQuaternion_zmod_two_iff hA,
    isHomogQuadraticPerm_tQuaternion_zmod_two_iff hA] at hhomog
  have hB := hhomog.1.2
  have hB1 := hhomog.2.2
  revert hB hB1
  generalize f.coeff 1 = B
  revert B
  decide

/-- The `Nat.card` of quadratic complete permutation polynomials over $\mathcal{S}_{\mathbb{Z}_2}$
equals $0$. -/
theorem natCard_quadratic_isCompletePermutation_tQuaternion_zmod_two :
    Nat.card {f : (TQuaternion (ZMod 2))[X] // f.natDegree = 2 ∧ IsCompletePermutation f} = 0 :=
  Nat.card_eq_zero.mpr (.inl ⟨fun ⟨f, hd, hf⟩ ↦
    not_exists_quadratic_isCompletePermutation_tQuaternion_zmod_two ⟨f, hd, hf⟩⟩)

end QuadraticZModTwo

section QuadraticGeneralZMod

private lemma natDegree_eq_two_and_isPermutation_of_sq_eq_zero {R : Type*} [CommRing R] {η : R}
    (hη0 : η ≠ 0) (hη2 : η ^ 2 = 0) :
    (C η * X ^ 2 + X : R[X]).natDegree = 2 ∧ (C η * X ^ 2 + X : R[X]).IsPermutation :=
  ⟨by simpa using natDegree_quadratic_eq_two hη0 1 0,
    isPermutation_C_mul_X_sq_add_X_of_sq_eq_zero hη2⟩

/-- Counterexample at $n = 3 > 2$: $\mathcal{S}_{\mathbb{Z}_3}[X]$ admits a quadratic permutation
polynomial, witnessed explicitly by $(0, 1) X^2 + X$. -/
theorem exists_quadratic_isPermutation_tQuaternion_zmod_three :
    ∃ f : (TQuaternion (ZMod 3))[X], f.natDegree = 2 ∧ f.IsPermutation :=
  ⟨C (mk 0 1) * X ^ 2 + X,
    natDegree_eq_two_and_isPermutation_of_sq_eq_zero (by decide) (by decide)⟩

/-- Counterexample at $n = 4 > 2$: $\mathcal{S}_{\mathbb{Z}_4}[X]$ admits a quadratic permutation
polynomial, witnessed explicitly by $(2, 0) X^2 + X$. -/
theorem exists_quadratic_isPermutation_tQuaternion_zmod_four :
    ∃ f : (TQuaternion (ZMod 4))[X], f.natDegree = 2 ∧ f.IsPermutation :=
  ⟨C (mk 2 0) * X ^ 2 + X,
    natDegree_eq_two_and_isPermutation_of_sq_eq_zero (by decide) (by decide)⟩

/-- Counterexample at $n = 25 > 2$ ($\gcd(25, 6) = 1$, non-squarefree):
$\mathcal{S}_{\mathbb{Z}_{25}}[X]$ admits a quadratic permutation polynomial, witnessed explicitly
by $(5, 0) X^2 + X$. -/
theorem exists_quadratic_isPermutation_tQuaternion_zmod_25 :
    ∃ f : (TQuaternion (ZMod 25))[X], f.natDegree = 2 ∧ f.IsPermutation := by
  have hne : (mk (5 : ZMod 25) 0) ≠ 0 := by
    intro h
    have hre : (5 : ZMod 25) = 0 := by simpa using congrArg re h
    exact absurd hre (by decide)
  have hsq : (mk (5 : ZMod 25) 0) ^ 2 = 0 := by
    ext
    · simp only [re_sq, re_mk, imDiag_mk, re_zero]
      decide
    · simp
  exact ⟨C (mk 5 0) * X ^ 2 + X,
    natDegree_eq_two_and_isPermutation_of_sq_eq_zero hne hsq⟩

private lemma zmod_natCast_ne_zero {m n : ℕ} (hm : 0 < m) (hmn : m < n) :
    (m : ZMod n) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hm hmn

private lemma exists_sq_eq_zero_of_not_squarefree_or_not_coprime_six {n : ℕ} (hn : 0 < n)
    (h : ¬ (Squarefree n ∧ Nat.Coprime n 6)) :
    ∃ η : TQuaternion (ZMod n), η ≠ 0 ∧ η ^ 2 = 0 := by
  by_cases hsq : Squarefree n
  · have hncop : ¬ Nat.Coprime n 6 := fun hc ↦ h ⟨hsq, hc⟩
    have h23 : 2 ∣ n ∨ 3 ∣ n := by
      by_contra! hnd
      apply hncop
      rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.coprime_mul_iff_right,
        Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two,
        Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
      exact hnd
    rcases h23 with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm0 : 0 < m := by omega
      have hmn : m < 2 * m := by omega
      refine ⟨mk (m : ZMod (2 * m)) (m : ZMod (2 * m)), ?_, ?_⟩
      · intro h0
        exact zmod_natCast_ne_zero hm0 hmn (by simpa using congrArg re h0)
      · have h2m : (2 : ZMod (2 * m)) * (m : ZMod (2 * m)) = 0 := by
          have := ZMod.natCast_self (2 * m)
          rwa [Nat.cast_mul, Nat.cast_ofNat] at this
        ext
        · simp only [re_sq, re_mk, imDiag_mk, re_zero]
          linear_combination -(m : ZMod (2 * m)) * h2m
        · simp only [imDiag_sq, re_mk, imDiag_mk, imDiag_zero]
          linear_combination (m : ZMod (2 * m)) * h2m
    · have hm0 : 0 < m := by omega
      have hmn : m < 3 * m := by omega
      refine ⟨mk 0 (m : ZMod (3 * m)), ?_, ?_⟩
      · intro h0
        exact zmod_natCast_ne_zero hm0 hmn (by simpa using congrArg imDiag h0)
      · have h3m : (3 : ZMod (3 * m)) * (m : ZMod (3 * m)) = 0 := by
          have := ZMod.natCast_self (3 * m)
          rwa [Nat.cast_mul, Nat.cast_ofNat] at this
        ext
        · simp only [re_sq, re_mk, imDiag_mk, re_zero]
          linear_combination -(m : ZMod (3 * m)) * h3m
        · simp
  · rw [Nat.squarefree_iff_prime_squarefree] at hsq
    push Not at hsq
    obtain ⟨p, hp, k, hk⟩ := hsq
    have hk0 : 0 < k := by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp at hk
        omega
      · exact Nat.pos_of_ne_zero hk0
    let m : ℕ := p * k
    have hm0 : 0 < m := Nat.mul_pos hp.pos hk0
    have hmn : m < n := by
      rw [hk, show p * p * k = p * m by ring]
      exact lt_mul_of_one_lt_left hm0 hp.one_lt
    refine ⟨mk (m : ZMod n) 0, ?_, ?_⟩
    · intro h0
      exact zmod_natCast_ne_zero hm0 hmn (by simpa using congrArg re h0)
    · have hm2 : (m : ZMod n) ^ 2 = 0 := by
        have hmul : m ^ 2 = n * k := by
          dsimp only [m]
          rw [hk]
          ring
        rw [← Nat.cast_pow, hmul, Nat.cast_mul, ZMod.natCast_self, zero_mul]
      ext <;> simp [hm2]

private lemma not_isPermutation_of_natDegree_eq_two_of_isField {K : Type*} [CommRing K]
    (hK : IsField K) (h2 : (2 : K) ≠ 0) {f : K[X]} (hd : f.natDegree = 2) :
    ¬ f.IsPermutation := by
  let _ : Field K := hK.toField
  have ha : f.coeff 2 ≠ 0 := coeff_ne_zero_of_natDegree_eq (by omega) hd
  have hf_eq : f = C (f.coeff 2) * X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) :=
    congrArg Subtype.val ((quadraticPolyEquiv K).symm_apply_apply ⟨f, hd⟩).symm
  let s : K := -f.coeff 1 * (2 * f.coeff 2)⁻¹
  intro hf
  have hinj := (isPermutation_iff.mp hf).1
  have h2a : (2 : K) * f.coeff 2 ≠ 0 := mul_ne_zero h2 ha
  have heval : f.eval (s + 1) = f.eval (s - 1) := by
    rw [hf_eq]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, s]
    field_simp [h2a]
    ring
  exact h2 (by linear_combination hinj heval)

private lemma exists_quadratic_isPermutation_of_ringEquiv_prod {R S T : Type*} [Semiring R]
    [Semiring S] [Semiring T] (e : R ≃+* S × T) {f : R[X]} (hd : f.natDegree = 2)
    (hf : f.IsPermutation) :
    (∃ g : S[X], g.natDegree = 2 ∧ g.IsPermutation) ∨
      (∃ h : T[X], h.natDegree = 2 ∧ h.IsPermutation) := by
  have ha : f.coeff 2 ≠ 0 := coeff_ne_zero_of_natDegree_eq (by omega) hd
  have hf_eq : f = C (f.coeff 2) * X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) :=
    congrArg Subtype.val ((quadraticPolyEquiv R).symm_apply_apply ⟨f, hd⟩).symm
  have hf_map : (f.map (e : R →+* S × T)).IsPermutation :=
    (isPermutation_map_iff_of_ringEquiv e).mpr hf
  obtain ⟨hg_perm, hh_perm⟩ := isPermutation_prod_iff.mp hf_map
  have hg_eq : (f.map (e : R →+* S × T)).map (RingHom.fst S T) =
      C (e (f.coeff 2)).1 * X ^ 2 + C (e (f.coeff 1)).1 * X + C (e (f.coeff 0)).1 := by
    rw [hf_eq]
    simp
  have hh_eq : (f.map (e : R →+* S × T)).map (RingHom.snd S T) =
      C (e (f.coeff 2)).2 * X ^ 2 + C (e (f.coeff 1)).2 * X + C (e (f.coeff 0)).2 := by
    rw [hf_eq]
    simp
  have hne : (e (f.coeff 2)).1 ≠ 0 ∨ (e (f.coeff 2)).2 ≠ 0 := by
    by_contra! h0
    exact ha (e.injective ((Prod.ext h0.1 h0.2).trans (map_zero e).symm))
  rcases hne with ha1 | ha2
  · exact Or.inl ⟨_, hg_eq ▸ natDegree_quadratic_eq_two ha1 _ _, hg_perm⟩
  · exact Or.inr ⟨_, hh_eq ▸ natDegree_quadratic_eq_two ha2 _ _, hh_perm⟩

private lemma not_exists_quadratic_isPermutation_tQuaternion_zmod_prime {p : ℕ} (hp : p.Prime)
    (hp3 : 3 < p) :
    ¬ ∃ f : (TQuaternion (ZMod p))[X], f.natDegree = 2 ∧ f.IsPermutation := by
  rintro ⟨f, hd, hf⟩
  by_cases hsq : IsSquare ((p : ZMod p) - 3)
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨r, hr⟩ := hsq
    have hr' : r * r = -3 := by simpa [ZMod.natCast_self] using hr.symm
    rcases exists_quadratic_isPermutation_of_ringEquiv_prod
        (splitRingEquiv hp3 hr') hd hf with ⟨g, hgd, hgp⟩ | ⟨h, hhd, hhp⟩
    · exact not_isPermutation_of_natDegree_eq_two_zmod_prime hp (by omega) hgd hgp
    · exact not_isPermutation_of_natDegree_eq_two_zmod_prime hp (by omega) hhd hhp
  · have hfield : IsField (TQuaternion (ZMod p)) :=
      (isField_zmod_iff p).mpr ⟨hp3, hp, hsq⟩
    have h2 : (2 : TQuaternion (ZMod p)) ≠ 0 := by
      intro h0
      have h2z : ((2 : ℕ) : ZMod p) = 0 := by
        have hre := congrArg re h0
        rw [← Nat.cast_ofNat (n := 2), re_natCast, re_zero] at hre
        exact hre
      exact zmod_natCast_ne_zero (by omega : 0 < 2) (by omega : 2 < p) h2z
    exact not_isPermutation_of_natDegree_eq_two_of_isField hfield h2 hd hf

/-- For every positive integer $n > 0$, the T-quaternion polynomial ring
$\mathcal{S}_{\mathbb{Z}_n}[X]$ admits no quadratic permutation polynomial if and only if $n$ is
squarefree and $\gcd(n, 6) = 1$. -/
theorem not_exists_quadratic_isPermutation_tQuaternion_zmod_iff_of_pos {n : ℕ} (hn : 0 < n) :
    (¬ ∃ f : (TQuaternion (ZMod n))[X], f.natDegree = 2 ∧ f.IsPermutation) ↔
      Squarefree n ∧ Nat.Coprime n 6 := by
  refine ⟨fun hno ↦ ?_, fun ⟨hsq, hcop⟩ ↦ ?_⟩
  · by_contra hbad
    obtain ⟨η, hη0, hη2⟩ := exists_sq_eq_zero_of_not_squarefree_or_not_coprime_six hn hbad
    exact hno ⟨C η * X ^ 2 + X, natDegree_eq_two_and_isPermutation_of_sq_eq_zero hη0 hη2⟩
  · induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hn.ne') with rfl | hn1
      · rintro ⟨f, hd, _⟩
        have hsub : Subsingleton (TQuaternion (ZMod 1)) :=
          (equivProd (ZMod 1)).subsingleton
        exact coeff_ne_zero_of_natDegree_eq (by omega) hd (hsub.elim _ _)
      · rintro ⟨f, hd, hf⟩
        have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
        have hp_dvd : n.minFac ∣ n := Nat.minFac_dvd n
        have hp_cop6 : Nat.Coprime n.minFac 6 := hcop.coprime_dvd_left hp_dvd
        have hp3 : 3 < n.minFac := by
          have hp2 := hp.two_le
          by_contra! hle
          rcases (by omega : n.minFac = 2 ∨ n.minFac = 3) with h2 | h3
          · rw [h2] at hp_cop6
            exact absurd hp_cop6 (by decide)
          · rw [h3] at hp_cop6
            exact absurd hp_cop6 (by decide)
        obtain ⟨m, hm⟩ := hp_dvd
        have hm_pos : 0 < m := by
          rcases eq_or_ne m 0 with rfl | hm0
          · simp at hm
            omega
          · exact Nat.pos_of_ne_zero hm0
        have hm_lt : m < n := by
          rw [hm]
          exact lt_mul_of_one_lt_left hm_pos hp.one_lt
        obtain ⟨hcop_pm, _, hsq_m⟩ := Nat.squarefree_mul_iff.mp (hm ▸ hsq)
        have hcop_m6 : Nat.Coprime m 6 := hcop.coprime_dvd_left (hm ▸ dvd_mul_left m n.minFac)
        let e_eq : TQuaternion (ZMod n) ≃+* TQuaternion (ZMod (n.minFac * m)) :=
          ringEquivCongr (ZMod.ringEquivCongr hm)
        let e : TQuaternion (ZMod n) ≃+*
            TQuaternion (ZMod n.minFac) × TQuaternion (ZMod m) :=
          e_eq.trans (zmodMulRingEquiv hcop_pm)
        rcases exists_quadratic_isPermutation_of_ringEquiv_prod e hd hf with hexp | hexm
        · exact not_exists_quadratic_isPermutation_tQuaternion_zmod_prime hp hp3 hexp
        · exact ih m hm_lt hm_pos ⟨hsq_m, hcop_m6⟩ hsq_m hcop_m6 hexm

/-- For every integer $n > 1$, $\mathcal{S}_{\mathbb{Z}_n}[X]$ contains no quadratic permutation
polynomial if and only if $n$ is squarefree and $\gcd(n, 6) = 1$. -/
theorem not_exists_quadratic_isPermutation_tQuaternion_zmod_iff {n : ℕ} (hn : 1 < n) :
    (¬ ∃ f : (TQuaternion (ZMod n))[X], f.natDegree = 2 ∧ f.IsPermutation) ↔
      Squarefree n ∧ Nat.Coprime n 6 :=
  not_exists_quadratic_isPermutation_tQuaternion_zmod_iff_of_pos (Nat.zero_lt_of_lt hn)

/-- For every integer $n > 2$, $\mathcal{S}_{\mathbb{Z}_n}[X]$ contains no quadratic permutation
polynomial if and only if $n$ is squarefree and $\gcd(n, 6) = 1$. -/
theorem not_exists_quadratic_isPermutation_tQuaternion_zmod_iff_of_two_lt {n : ℕ} (hn : 2 < n) :
    (¬ ∃ f : (TQuaternion (ZMod n))[X], f.natDegree = 2 ∧ f.IsPermutation) ↔
      Squarefree n ∧ Nat.Coprime n 6 :=
  not_exists_quadratic_isPermutation_tQuaternion_zmod_iff_of_pos (Nat.zero_lt_of_lt hn)

/-- For every positive integer $n > 0$ that is squarefree and coprime to $6$, the `Nat.card` of
quadratic permutation polynomials over $\mathcal{S}_{\mathbb{Z}_n}$ equals $0$. -/
theorem natCard_quadratic_isPermutation_tQuaternion_zmod_eq_zero {n : ℕ}
    (hn : 0 < n) (hsq : Squarefree n) (hcop : Nat.Coprime n 6) :
    Nat.card {f : (TQuaternion (ZMod n))[X] // f.natDegree = 2 ∧ f.IsPermutation} = 0 := by
  have hno :=
    (not_exists_quadratic_isPermutation_tQuaternion_zmod_iff_of_pos hn).mpr ⟨hsq, hcop⟩
  exact Nat.card_eq_zero.mpr (.inl ⟨fun ⟨f, hd, hf⟩ ↦ hno ⟨f, hd, hf⟩⟩)

end QuadraticGeneralZMod

section CubicZModTwoAndDivisibility

/-- Over $\mathcal{S}_{\mathbb{Z}_2}$ with $A \ne 0$, the homogeneous cubic polynomial
$A X^3 + B X^2 + C_0 X$ is a permutation polynomial if and only if $(A, B, C_0)$ is one of the four
triples $((1, 1), (0, 0), (0, 1))$, $((1, 1), (1, 1), (1, 0))$, $((1, 1), (0, 0), (1, 0))$, or
$((1, 1), (1, 1), (0, 1))$. -/
theorem isHomogCubicPerm_tQuaternion_zmod_two_iff {A B C₀ : TQuaternion (ZMod 2)} (hA : A ≠ 0) :
    (C A * X ^ 3 + C B * X ^ 2 + C C₀ * X : (TQuaternion (ZMod 2))[X]).IsPermutation ↔
      (A = mk 1 1 ∧ B = mk 0 0 ∧ C₀ = mk 0 1) ∨
        (A = mk 1 1 ∧ B = mk 1 1 ∧ C₀ = mk 1 0) ∨
        (A = mk 1 1 ∧ B = mk 0 0 ∧ C₀ = mk 1 0) ∨
        (A = mk 1 1 ∧ B = mk 1 1 ∧ C₀ = mk 0 1) := by
  have heval : (fun q : TQuaternion (ZMod 2) ↦
        (C A * X ^ 3 + C B * X ^ 2 + C C₀ * X).eval q) =
      fun q : TQuaternion (ZMod 2) ↦ A * q ^ 3 + B * q ^ 2 + C₀ * q := by
    funext q
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  rw [isPermutation_iff_injective, heval, injective_tQuaternion_zmod_two_iff]
  clear heval
  revert A B C₀
  decide

/-- The `Nat.card` of cubic permutation polynomials ($\mathrm{natDegree} = 3$) over
$\mathcal{S}_{\mathbb{Z}_2}$ equals $16$. -/
theorem natCard_cubic_isPermutation_tQuaternion_zmod_two :
    Nat.card {f : (TQuaternion (ZMod 2))[X] // f.natDegree = 3 ∧ f.IsPermutation} = 16 := by
  rw [natCard_natDegree_isPermutation_eq_mul (by omega), natCard_zmod 2]
  have hhomog :
      Nat.card {f : (TQuaternion (ZMod 2))[X] //
          f.natDegree = 3 ∧ f.coeff 0 = 0 ∧ f.IsPermutation} =
        Nat.card {p : TQuaternion (ZMod 2) × TQuaternion (ZMod 2) × TQuaternion (ZMod 2) //
          p.1 ≠ 0 ∧
            ((p.1 = mk 1 1 ∧ p.2.1 = mk 0 0 ∧ p.2.2 = mk 0 1) ∨
              (p.1 = mk 1 1 ∧ p.2.1 = mk 1 1 ∧ p.2.2 = mk 1 0) ∨
              (p.1 = mk 1 1 ∧ p.2.1 = mk 0 0 ∧ p.2.2 = mk 1 0) ∨
              (p.1 = mk 1 1 ∧ p.2.1 = mk 1 1 ∧ p.2.2 = mk 0 1))} := by
    refine (natCard_homog_cubic_eq (P := IsPermutation)
      (Q := fun p ↦ (C p.1 * X ^ 3 + C p.2.1 * X ^ 2 + C p.2.2 * X).IsPermutation)
      (fun _ _ _ ↦ Iff.rfl)).trans ?_
    refine Nat.card_congr (Equiv.subtypeEquivRight fun p ↦ ?_)
    exact and_congr_right fun hA ↦ isHomogCubicPerm_tQuaternion_zmod_two_iff hA
  rw [hhomog, Nat.card_eq_fintype_card]
  decide

/-- There does not exist a cubic complete permutation polynomial over
$\mathcal{S}_{\mathbb{Z}_2}$. -/
theorem not_exists_cubic_isCompletePermutation_tQuaternion_zmod_two :
    ¬ ∃ f : (TQuaternion (ZMod 2))[X], f.natDegree = 3 ∧ IsCompletePermutation f := by
  rintro ⟨f, hd, hf⟩
  have hA : f.coeff 3 ≠ 0 := coeff_ne_zero_of_natDegree_eq (by omega) hd
  have hf_eq :
      f = C (f.coeff 3) * X ^ 3 + C (f.coeff 2) * X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) :=
    congrArg Subtype.val ((cubicPolyEquiv (TQuaternion (ZMod 2))).symm_apply_apply ⟨f, hd⟩).symm
  have hhomog :
      IsCompletePermutation
        (C (f.coeff 3) * X ^ 3 + C (f.coeff 2) * X ^ 2 + C (f.coeff 1) * X) := by
    rwa [← isCompletePermutation_add_C_iff (f.coeff 0), ← hf_eq]
  rw [isCompletePermutation_iff] at hhomog
  have hadd :
      (C (f.coeff 3) * X ^ 3 + C (f.coeff 2) * X ^ 2 + C (f.coeff 1) * X + X :
          (TQuaternion (ZMod 2))[X]) =
        C (f.coeff 3) * X ^ 3 + C (f.coeff 2) * X ^ 2 + C (f.coeff 1 + 1) * X := by
    simp only [C_add, C_1]
    ring
  rw [hadd, isHomogCubicPerm_tQuaternion_zmod_two_iff hA,
    isHomogCubicPerm_tQuaternion_zmod_two_iff hA] at hhomog
  have hC : f.coeff 1 = mk 0 1 ∨ f.coeff 1 = mk 1 0 := by
    rcases hhomog.1 with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp [h]
  have hC1 : f.coeff 1 + 1 = mk 0 1 ∨ f.coeff 1 + 1 = mk 1 0 := by
    rcases hhomog.2 with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp [h]
  rcases hC with h | h <;> rw [h] at hC1 <;> exact absurd hC1 (by decide)

/-- The `Nat.card` of cubic complete permutation polynomials over $\mathcal{S}_{\mathbb{Z}_2}$
equals $0$. -/
theorem natCard_cubic_isCompletePermutation_tQuaternion_zmod_two :
    Nat.card {f : (TQuaternion (ZMod 2))[X] // f.natDegree = 3 ∧ IsCompletePermutation f} = 0 :=
  Nat.card_eq_zero.mpr (.inl ⟨fun ⟨f, hd, hf⟩ ↦
    not_exists_cubic_isCompletePermutation_tQuaternion_zmod_two ⟨f, hd, hf⟩⟩)

/-- For every $n \in \mathbb{N}$, $n^2$ divides the `Nat.card` of cubic permutation polynomials
over $\mathcal{S}_{\mathbb{Z}_n}$. -/
theorem sq_dvd_natCard_cubic_isPermutation_tQuaternion_zmod (n : ℕ) :
    n ^ 2 ∣ Nat.card {f : (TQuaternion (ZMod n))[X] // f.natDegree = 3 ∧ f.IsPermutation} := by
  rw [← natCard_zmod n]
  exact natCard_dvd_natCard_natDegree_isPermutation (by omega)

/-- For every $n \in \mathbb{N}$, $n^2$ divides the `Nat.card` of cubic complete permutation
polynomials over $\mathcal{S}_{\mathbb{Z}_n}$. -/
theorem sq_dvd_natCard_cubic_isCompletePermutation_tQuaternion_zmod (n : ℕ) :
    n ^ 2 ∣
      Nat.card {f : (TQuaternion (ZMod n))[X] // f.natDegree = 3 ∧ IsCompletePermutation f} := by
  rw [← natCard_zmod n]
  exact natCard_dvd_natCard_natDegree_isCompletePermutation (by omega)

/-- Non-vacuity witness at $n = 3 > 2$: $\mathcal{S}_{\mathbb{Z}_3}[X]$ contains a cubic complete
permutation polynomial, witnessed explicitly by $(0, 1) X^3 + X$. -/
theorem exists_cubic_isCompletePermutation_tQuaternion_zmod_three :
    ∃ f : (TQuaternion (ZMod 3))[X], f.natDegree = 3 ∧ IsCompletePermutation f := by
  let η : TQuaternion (ZMod 3) := mk 0 1
  have hη0 : η ≠ 0 := by decide
  have hη2 : η ^ 2 = 0 := by decide
  have hdeg : (C η * X ^ 3 + X : (TQuaternion (ZMod 3))[X]).natDegree = 3 := by
    simpa using natDegree_cubic_eq_three hη0 0 1 0
  have hperm1 : (C η * X ^ 3 + X : (TQuaternion (ZMod 3))[X]).IsPermutation := by
    rw [isPermutation_iff]
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun y ↦ y - η * y ^ 3, fun x ↦ ?_, fun y ↦ ?_⟩
    · simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
      linear_combination (-3 * x ^ 5 - 3 * η * x ^ 7 - η ^ 2 * x ^ 9) * hη2
    · simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
      linear_combination (-3 * y ^ 5 + 3 * η * y ^ 7 - η ^ 2 * y ^ 9) * hη2
  have hperm2 : (C η * X ^ 3 + X + X : (TQuaternion (ZMod 3))[X]).IsPermutation := by
    have hthree : (3 : TQuaternion (ZMod 3)) = 0 := by decide
    rw [isPermutation_iff]
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun y ↦ 2 * y + 2 * η * y ^ 3, fun x ↦ ?_, fun y ↦ ?_⟩
    · simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
      linear_combination
        (24 * x ^ 5 + 12 * η * x ^ 7 + 2 * η ^ 2 * x ^ 9) * hη2 +
          (x + 6 * η * x ^ 3) * hthree
    · simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
      linear_combination
        (24 * y ^ 5 + 24 * η * y ^ 7 + 8 * η ^ 2 * y ^ 9) * hη2 +
          (y + 4 * η * y ^ 3) * hthree
  exact ⟨C η * X ^ 3 + X, hdeg, isCompletePermutation_iff.mpr ⟨hperm1, hperm2⟩⟩

end CubicZModTwoAndDivisibility

end TQuaternion

end Papers.«arxiv_2608_09136»
