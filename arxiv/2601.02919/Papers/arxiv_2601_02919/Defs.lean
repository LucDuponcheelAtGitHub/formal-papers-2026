module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajesh P. Singh, Dinesh Kumar, Jitendra
   Prakash, "Inverses of six classes of permutation polynomials of the form
   $x+γ\mathrm{Tr}_q^{q^2}(h(x))$ over finite fields of even characteristic", arXiv:2601.02919,
   https://arxiv.org/abs/2601.02919. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.PermutationPolynomial
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.FieldTheory.Finite.Basic

/-!
# Compositional Inverse Predicate and Polynomial Families for `arxiv-2601.02919`

This module defines the compositional-inverse predicate and the polynomial families studied by
Singh, Kumar, and Prakash (`arXiv:2601.02919v2`) under standard Lean axioms:

1. **Compositional inverse API**: `IsCompositionalInverse` and
   `existsUnique_compositionalInverse_degree_lt`, connecting two-sided pointwise inverse evaluation
   `f(g(x)) = g(f(x)) = x` (`inverse.tex:66-67`) to `Polynomial.IsPermutation`,
   `Polynomial.IsPermutation.toEquiv`, and canonical uniqueness modulo $X^{|F|} - X$.
2. **Trace polynomial and target polynomial families**: `tracePoly`, the linearized maps `tMap` and
   `tInvMap`, the six permutation polynomial families `permF1` through `permF6`, and their explicit
   compositional inverse polynomials `invG1` through `invG6` (including the piecewise families
   `invG3` and `invG4` together with their branches `invG3Base`, `invG3TraceOne`, `invG4Base`, and
   `invG4TraceOne`).

## Main declarations

* `Papers.arxiv_2601_02919.IsCompositionalInverse`: two-sided compositional inverse predicate.
* `Papers.arxiv_2601_02919.existsUnique_compositionalInverse_degree_lt`: existence and uniqueness
  of the compositional inverse polynomial of degree strictly below `Nat.card F`.
* `Papers.arxiv_2601_02919.tracePoly`: the relative trace polynomial `X + X ^ q`.
* `Papers.arxiv_2601_02919.tMap`, `Papers.arxiv_2601_02919.tInvMap`: the linearized
  polynomial $T(x) = \mathrm{Tr}(\beta x) + \alpha \mathrm{Tr}(\delta x)$ and its inverse.
* `Papers.arxiv_2601_02919.permF1` .. `Papers.arxiv_2601_02919.permF6`: the six permutation
  polynomial families.
* `Papers.arxiv_2601_02919.invG1` .. `Papers.arxiv_2601_02919.invG6`: the corresponding
  compositional inverse polynomials.

## Source correspondence

* `inverse.tex` (`arXiv:2601.02919v2`):
  * Section 1 (`inverse.tex:66-127`): compositional inverse definition and `permF1`..`permF6`.
  * Section 2 (`inverse.tex:155-156`): linearized polynomial `tMap` and inverse `tInvMap`.
  * Section 3 (`inverse.tex:234-820`): inverse polynomials `invG1`..`invG6`.

## Formalization Notes

None in this definitions module (see `README.md#formalization-notes` for paper-level items).
-/

public section

namespace Papers.arxiv_2601_02919

open Polynomial

/-! ### 1. Compositional Inverse Predicate and Polynomial Definitions -/

section CompositionalInverse

variable {R : Type*} [CommSemiring R]

/-- Two polynomials `f, g : R[X]` are compositional inverses over `R` if `f(g(x)) = x` and
`g(f(x)) = x` for every `x : R`. -/
def IsCompositionalInverse (f g : R[X]) : Prop :=
  ∀ x : R, f.eval (g.eval x) = x ∧ g.eval (f.eval x) = x

theorem isCompositionalInverse_def (f g : R[X]) :
    IsCompositionalInverse f g = ∀ x : R, f.eval (g.eval x) = x ∧ g.eval (f.eval x) = x := by
  rfl

@[simp, grind =]
theorem isCompositionalInverse_iff {f g : R[X]} :
    IsCompositionalInverse f g ↔ ∀ x : R, f.eval (g.eval x) = x ∧ g.eval (f.eval x) = x :=
  Iff.rfl

/-- Symmetry of `IsCompositionalInverse`. -/
theorem IsCompositionalInverse.symm {f g : R[X]} (h : IsCompositionalInverse f g) :
    IsCompositionalInverse g f :=
  fun x ↦ (h x).symm

/-- Right-inverse evaluation `f(g(x)) = x`. -/
theorem IsCompositionalInverse.eval_comp_right {f g : R[X]}
    (h : IsCompositionalInverse f g) (x : R) : f.eval (g.eval x) = x :=
  (h x).1

/-- Left-inverse evaluation `g(f(x)) = x`. -/
theorem IsCompositionalInverse.eval_comp_left {f g : R[X]}
    (h : IsCompositionalInverse f g) (x : R) : g.eval (f.eval x) = x :=
  (h x).2

/-- Polynomial-composition evaluation `(f.comp g).eval x = x`. -/
theorem IsCompositionalInverse.comp_eval_right {f g : R[X]}
    (h : IsCompositionalInverse f g) (x : R) : (f.comp g).eval x = x := by
  rw [Polynomial.eval_comp]
  exact (h x).1

/-- Polynomial-composition evaluation `(g.comp f).eval x = x`. -/
theorem IsCompositionalInverse.comp_eval_left {f g : R[X]}
    (h : IsCompositionalInverse f g) (x : R) : (g.comp f).eval x = x := by
  rw [Polynomial.eval_comp]
  exact (h x).2

/-- If `IsCompositionalInverse f g`, then `f` is a permutation polynomial of `R`. -/
theorem IsCompositionalInverse.isPermutation_left {f g : R[X]}
    (h : IsCompositionalInverse f g) : f.IsPermutation :=
  Polynomial.isPermutation_iff.mpr
    (Function.bijective_iff_has_inverse.mpr
      ⟨fun x ↦ g.eval x, fun x ↦ (h x).2, fun x ↦ (h x).1⟩)

/-- If `IsCompositionalInverse f g`, then `g` is a permutation polynomial of `R`. -/
theorem IsCompositionalInverse.isPermutation_right {f g : R[X]}
    (h : IsCompositionalInverse f g) : g.IsPermutation :=
  h.symm.isPermutation_left

/-- Agreement of `g.eval` with `(hf.toEquiv).symm`. -/
theorem IsCompositionalInverse.toEquiv_symm_apply {f g : R[X]}
    (h : IsCompositionalInverse f g) (hf : f.IsPermutation) (x : R) :
    hf.toEquiv.symm x = g.eval x := by
  apply hf.toEquiv.injective
  rw [Equiv.apply_symm_apply, Polynomial.IsPermutation.toEquiv_apply, (h x).1]

/-- Pointwise uniqueness of compositional inverses. -/
theorem IsCompositionalInverse.eval_eq {f g₁ g₂ : R[X]}
    (h₁ : IsCompositionalInverse f g₁) (h₂ : IsCompositionalInverse f g₂) (x : R) :
    g₁.eval x = g₂.eval x := by
  calc
    g₁.eval x = g₁.eval (f.eval (g₂.eval x)) := by rw [(h₂ x).1]
    _ = g₂.eval x := (h₁ (g₂.eval x)).2

/-- On a finite semiring, right-inverse evaluation `f(g(x)) = x` suffices for two-sided
`IsCompositionalInverse f g`. -/
theorem isCompositionalInverse_of_eval_right [Finite R] {f g : R[X]}
    (hr : ∀ x : R, f.eval (g.eval x) = x) : IsCompositionalInverse f g := by
  have hsurj : Function.Surjective (fun x : R ↦ f.eval x) := fun y ↦ ⟨g.eval y, hr y⟩
  have hinj : Function.Injective (fun x : R ↦ f.eval x) :=
    Finite.injective_iff_surjective.mpr hsurj
  exact fun x ↦ ⟨hr x, hinj (hr (f.eval x))⟩

/-- On a finite semiring, left-inverse evaluation `g(f(x)) = x` suffices for two-sided
`IsCompositionalInverse f g`. -/
theorem isCompositionalInverse_of_eval_left [Finite R] {f g : R[X]}
    (hl : ∀ x : R, g.eval (f.eval x) = x) : IsCompositionalInverse f g :=
  (isCompositionalInverse_of_eval_right hl).symm

end CompositionalInverse

section ReducedCompositionalInverse

variable {F : Type*} [Field F] [Finite F]

/-- Every permutation polynomial over a finite field `F` admits a unique compositional inverse
polynomial `g : F[X]` of degree strictly less than `Nat.card F` (equivalently of degree at most
`Nat.card F - 1`), and any compositional inverse reduces to `g` modulo `X ^ Nat.card F - X`. -/
theorem existsUnique_compositionalInverse_degree_lt {f : F[X]} (hf : f.IsPermutation) :
    ∃! g : F[X], g.degree < (Nat.card F : WithBot ℕ) ∧ IsCompositionalInverse f g := by
  classical
  have _ : Fintype F := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  have hmon : (X ^ Fintype.card F - X : F[X]).Monic :=
    monic_X_pow_sub (by simp [Fintype.one_lt_card])
  obtain ⟨q0, hq0⟩ := (FiniteField.quotientXPowCardSubXAlgEquiv F).surjective (⇑hf.toEquiv.symm)
  obtain ⟨p0, rfl⟩ := Ideal.Quotient.mk_surjective q0
  let g := p0 %ₘ (X ^ Fintype.card F - X)
  have hg_lt : g.degree < (X ^ Fintype.card F - X : F[X]).degree :=
    degree_modByMonic_lt p0 hmon
  have hg_mod : g %ₘ (X ^ Fintype.card F - X) = g :=
    (modByMonic_eq_self_iff hmon).mpr hg_lt
  have hg_eval : ∀ x : F, g.eval x = hf.toEquiv.symm x := by
    intro x
    have hp0 : p0.eval x = hf.toEquiv.symm x := by
      have hfun := congr_fun hq0 x
      rwa [FiniteField.quotientXPowCardSubXAlgEquiv_apply_mk] at hfun
    rw [(FiniteField.eval_eq_iff_modByMonic_eq.mpr hg_mod) x, hp0]
  have hg_deg : g.degree < (Fintype.card F : WithBot ℕ) := by
    rwa [degree_X_pow_sub_X Fintype.one_lt_card] at hg_lt
  have hg_inv : IsCompositionalInverse f g := fun x ↦ by
    rw [hg_eval x, Polynomial.IsPermutation.eval_toEquiv_symm,
      hg_eval (f.eval x), Polynomial.IsPermutation.toEquiv_symm_eval]
    exact ⟨rfl, rfl⟩
  refine ⟨g, ⟨hg_deg, hg_inv⟩, ?_⟩
  rintro g' ⟨hg'_deg, hg'_inv⟩
  have heval : ∀ x : F, g'.eval x = g.eval x := hg'_inv.eval_eq hg_inv
  have hmod_eq : g' %ₘ (X ^ Fintype.card F - X) = g %ₘ (X ^ Fintype.card F - X) :=
    FiniteField.eval_eq_iff_modByMonic_eq.mp heval
  have hg'_mod : g' %ₘ (X ^ Fintype.card F - X) = g' :=
    (modByMonic_eq_self_iff hmon).mpr
      (by rwa [degree_X_pow_sub_X Fintype.one_lt_card])
  rw [← hg'_mod, hmod_eq, hg_mod]

end ReducedCompositionalInverse

section Polynomials

variable (L : Type*) [CommSemiring L]

/-- The linearized relative-trace polynomial $X + X^q \in L[X]$ representing
$\mathrm{Tr}_q^{q^2}(x)$ in characteristic $2$. -/
noncomputable def tracePoly (q : ℕ) : L[X] :=
  X + X ^ q

theorem tracePoly_def (q : ℕ) : tracePoly L q = X + X ^ q := by
  rfl

/-- Evaluating `tracePoly L q` at `x` gives `x + x ^ q`. -/
theorem eval_tracePoly (q : ℕ) (x : L) : (tracePoly L q).eval x = x + x ^ q := by
  simp [tracePoly]

/-- Evaluating `tracePoly L (2 ^ m)` at `0` gives `0`. -/
@[simp, grind =]
theorem eval_tracePoly_two_pow_zero (m : ℕ) : (tracePoly L (2 ^ m)).eval 0 = 0 := by
  rw [eval_tracePoly, zero_pow (pow_ne_zero m two_ne_zero), add_zero]

variable {L}

/-- The linearized polynomial
$T(x) = \mathrm{Tr}_q^{q^2}(\beta x) + \alpha \mathrm{Tr}_q^{q^2}(\delta x)$. -/
noncomputable def tMap (q : ℕ) (α β δ : L) : L[X] :=
  (tracePoly L q).comp (C β * X) + C α * ((tracePoly L q).comp (C δ * X))

theorem tMap_def (q : ℕ) (α β δ : L) :
    tMap q α β δ = (tracePoly L q).comp (C β * X) + C α * ((tracePoly L q).comp (C δ * X)) := by
  rfl

@[simp, grind =]
theorem eval_tMap (q : ℕ) (α β δ x : L) :
    (tMap q α β δ).eval x =
      (tracePoly L q).eval (β * x) + α * (tracePoly L q).eval (δ * x) := by
  simp [tMap]

/-- The first polynomial family $f_1(x) = x + \gamma \mathrm{Tr}_q^{q^2}(x^3 + x^{q+2})$. -/
noncomputable def permF1 (q : ℕ) (γ : L) : L[X] :=
  X + C γ * ((tracePoly L q).comp (X ^ 3 + X ^ (q + 2)))

theorem permF1_def (q : ℕ) (γ : L) :
    permF1 q γ = X + C γ * ((tracePoly L q).comp (X ^ 3 + X ^ (q + 2))) := by
  rfl

@[simp, grind =]
theorem eval_permF1 (q : ℕ) (γ x : L) :
    (permF1 q γ).eval x = x + γ * (tracePoly L q).eval (x ^ 3 + x ^ (q + 2)) := by
  simp [permF1]

/-- The second polynomial family
$f_2(x) = x + \gamma \mathrm{Tr}_q^{q^2}(x + x^2 + x^3 + x^{q+2})$. -/
noncomputable def permF2 (q : ℕ) (γ : L) : L[X] :=
  X + C γ * ((tracePoly L q).comp (X + X ^ 2 + X ^ 3 + X ^ (q + 2)))

theorem permF2_def (q : ℕ) (γ : L) :
    permF2 q γ = X + C γ * ((tracePoly L q).comp (X + X ^ 2 + X ^ 3 + X ^ (q + 2))) := by
  rfl

@[simp, grind =]
theorem eval_permF2 (q : ℕ) (γ x : L) :
    (permF2 q γ).eval x =
      x + γ * (tracePoly L q).eval (x + x ^ 2 + x ^ 3 + x ^ (q + 2)) := by
  simp [permF2]

/-- The third polynomial family $f_3(x) = x + \gamma \mathrm{Tr}_q^{q^2}(x + x^3 + x^{q+2})$. -/
noncomputable def permF3 (q : ℕ) (γ : L) : L[X] :=
  X + C γ * ((tracePoly L q).comp (X + X ^ 3 + X ^ (q + 2)))

theorem permF3_def (q : ℕ) (γ : L) :
    permF3 q γ = X + C γ * ((tracePoly L q).comp (X + X ^ 3 + X ^ (q + 2))) := by
  rfl

@[simp, grind =]
theorem eval_permF3 (q : ℕ) (γ x : L) :
    (permF3 q γ).eval x = x + γ * (tracePoly L q).eval (x + x ^ 3 + x ^ (q + 2)) := by
  simp [permF3]

/-- The fourth polynomial family
$f_4(x) = x + \gamma \mathrm{Tr}_q^{q^2}(x^2 + x^3 + x^{q+2})$. -/
noncomputable def permF4 (q : ℕ) (γ : L) : L[X] :=
  X + C γ * ((tracePoly L q).comp (X ^ 2 + X ^ 3 + X ^ (q + 2)))

theorem permF4_def (q : ℕ) (γ : L) :
    permF4 q γ = X + C γ * ((tracePoly L q).comp (X ^ 2 + X ^ 3 + X ^ (q + 2))) := by
  rfl

@[simp, grind =]
theorem eval_permF4 (q : ℕ) (γ x : L) :
    (permF4 q γ).eval x = x + γ * (tracePoly L q).eval (x ^ 2 + x ^ 3 + x ^ (q + 2)) := by
  simp [permF4]

/-- The fifth polynomial family $f_5(x) = x + \gamma \mathrm{Tr}_q^{q^2}(x^2 + x^{q+2})$. -/
noncomputable def permF5 (q : ℕ) (γ : L) : L[X] :=
  X + C γ * ((tracePoly L q).comp (X ^ 2 + X ^ (q + 2)))

theorem permF5_def (q : ℕ) (γ : L) :
    permF5 q γ = X + C γ * ((tracePoly L q).comp (X ^ 2 + X ^ (q + 2))) := by
  rfl

@[simp, grind =]
theorem eval_permF5 (q : ℕ) (γ x : L) :
    (permF5 q γ).eval x = x + γ * (tracePoly L q).eval (x ^ 2 + x ^ (q + 2)) := by
  simp [permF5]

/-- The sixth polynomial family $f_6(x) = x + \gamma \mathrm{Tr}_q^{q^2}(x + x^{q+2})$. -/
noncomputable def permF6 (q : ℕ) (γ : L) : L[X] :=
  X + C γ * ((tracePoly L q).comp (X + X ^ (q + 2)))

theorem permF6_def (q : ℕ) (γ : L) :
    permF6 q γ = X + C γ * ((tracePoly L q).comp (X + X ^ (q + 2))) := by
  rfl

@[simp, grind =]
theorem eval_permF6 (q : ℕ) (γ x : L) :
    (permF6 q γ).eval x = x + γ * (tracePoly L q).eval (x + x ^ (q + 2)) := by
  simp [permF6]

/-- Inverse polynomial of `permF1` for $\gamma \in \mathbb{F}_q$:
$x + \gamma (\mathrm{Tr}_q^{q^2}(x))^3$. -/
noncomputable def invG1 (q : ℕ) (γ : L) : L[X] :=
  X + C γ * tracePoly L q ^ 3

theorem invG1_def (q : ℕ) (γ : L) : invG1 q γ = X + C γ * tracePoly L q ^ 3 := by
  rfl

@[simp, grind =]
theorem eval_invG1 (q : ℕ) (γ x : L) :
    (invG1 q γ).eval x = x + γ * ((tracePoly L q).eval x) ^ 3 := by
  simp [invG1]

/-- Inverse polynomial of `permF2` for $\gamma \in \mathbb{F}_q$:
$x + \gamma \mathrm{Tr}_q^{q^2}(x) + \gamma (\mathrm{Tr}_q^{q^2}(x))^2
  + \gamma (\mathrm{Tr}_q^{q^2}(x))^3$. -/
noncomputable def invG2 (q : ℕ) (γ : L) : L[X] :=
  X + C γ * tracePoly L q + C γ * tracePoly L q ^ 2 + C γ * tracePoly L q ^ 3

theorem invG2_def (q : ℕ) (γ : L) :
    invG2 q γ = X + C γ * tracePoly L q + C γ * tracePoly L q ^ 2 + C γ * tracePoly L q ^ 3 := by
  rfl

@[simp, grind =]
theorem eval_invG2 (q : ℕ) (γ x : L) :
    (invG2 q γ).eval x =
      x + γ * (tracePoly L q).eval x + γ * ((tracePoly L q).eval x) ^ 2 +
        γ * ((tracePoly L q).eval x) ^ 3 := by
  simp [invG2]

/-- Inverse polynomial of `permF3` in the case $\gamma \in \mathbb{F}_q$:
$x + \gamma \mathrm{Tr}_q^{q^2}(x) + \gamma (\mathrm{Tr}_q^{q^2}(x))^3$. -/
noncomputable def invG3Base (q : ℕ) (γ : L) : L[X] :=
  X + C γ * tracePoly L q + C γ * tracePoly L q ^ 3

theorem invG3Base_def (q : ℕ) (γ : L) :
    invG3Base q γ = X + C γ * tracePoly L q + C γ * tracePoly L q ^ 3 := by
  rfl

@[simp, grind =]
theorem eval_invG3Base (q : ℕ) (γ x : L) :
    (invG3Base q γ).eval x =
      x + γ * (tracePoly L q).eval x + γ * ((tracePoly L q).eval x) ^ 3 := by
  simp [invG3Base]

/-- Inverse polynomial of `permF3` in the case $\mathrm{Tr}_q^{q^2}(\gamma) = 1$, odd $m$:
$\mathrm{Tr}_q^{q^2}((1 + \gamma)x) + \gamma (\mathrm{Tr}_q^{q^2}(x))^t$. -/
noncomputable def invG3TraceOne (q t : ℕ) (γ : L) : L[X] :=
  (tracePoly L q).comp (C (1 + γ) * X) + C γ * tracePoly L q ^ t

theorem invG3TraceOne_def (q t : ℕ) (γ : L) :
    invG3TraceOne q t γ = (tracePoly L q).comp (C (1 + γ) * X) + C γ * tracePoly L q ^ t := by
  rfl

@[simp, grind =]
theorem eval_invG3TraceOne (q t : ℕ) (γ x : L) :
    (invG3TraceOne q t γ).eval x =
      (tracePoly L q).eval ((1 + γ) * x) + γ * ((tracePoly L q).eval x) ^ t := by
  simp [invG3TraceOne, add_mul]

/-- Inverse polynomial of `permF4` in the case $\gamma \in \mathbb{F}_q$:
$x + \gamma (\mathrm{Tr}_q^{q^2}(x))^2 + \gamma (\mathrm{Tr}_q^{q^2}(x))^3$. -/
noncomputable def invG4Base (q : ℕ) (γ : L) : L[X] :=
  X + C γ * tracePoly L q ^ 2 + C γ * tracePoly L q ^ 3

theorem invG4Base_def (q : ℕ) (γ : L) :
    invG4Base q γ = X + C γ * tracePoly L q ^ 2 + C γ * tracePoly L q ^ 3 := by
  rfl

@[simp, grind =]
theorem eval_invG4Base (q : ℕ) (γ x : L) :
    (invG4Base q γ).eval x =
      x + γ * ((tracePoly L q).eval x) ^ 2 + γ * ((tracePoly L q).eval x) ^ 3 := by
  simp [invG4Base]

/-- Inverse polynomial of `permF4` in the case $\mathrm{Tr}_q^{q^2}(\gamma) = 1$, odd $m$:
$\mathrm{Tr}_q^{q^2}((1 + \gamma)x) + \gamma [(\mathrm{Tr}_q^{q^2}(x) + 1)^t + 1]$. -/
noncomputable def invG4TraceOne (q t : ℕ) (γ : L) : L[X] :=
  (tracePoly L q).comp (C (1 + γ) * X) + C γ * ((tracePoly L q + 1) ^ t + 1)

theorem invG4TraceOne_def (q t : ℕ) (γ : L) :
    invG4TraceOne q t γ =
      (tracePoly L q).comp (C (1 + γ) * X) + C γ * ((tracePoly L q + 1) ^ t + 1) := by
  rfl

@[simp, grind =]
theorem eval_invG4TraceOne (q t : ℕ) (γ x : L) :
    (invG4TraceOne q t γ).eval x =
      (tracePoly L q).eval ((1 + γ) * x) + γ * (((tracePoly L q).eval x + 1) ^ t + 1) := by
  simp [invG4TraceOne, add_mul]

/-- Inverse polynomial of `permF5` for odd $m$ and
$\gamma \in \mathbb{F}_{2^2} \setminus \mathbb{F}_2$. -/
noncomputable def invG5 (q t : ℕ) (γ : L) : L[X] :=
  let a := (tracePoly L q).comp (C (1 + γ) * X)
  a + C γ * ((tracePoly L q + a ^ 3 + a ^ 2 + a + 1) ^ t + a + 1)

theorem invG5_def (q t : ℕ) (γ : L) :
    invG5 q t γ =
      (tracePoly L q).comp (C (1 + γ) * X) +
        C γ * ((tracePoly L q + (tracePoly L q).comp (C (1 + γ) * X) ^ 3 +
          (tracePoly L q).comp (C (1 + γ) * X) ^ 2 +
          (tracePoly L q).comp (C (1 + γ) * X) + 1) ^ t +
          (tracePoly L q).comp (C (1 + γ) * X) + 1) := by
  rfl

@[simp, grind =]
theorem eval_invG5 (q t : ℕ) (γ x : L) :
    (invG5 q t γ).eval x =
      let a := (tracePoly L q).eval ((1 + γ) * x)
      a + γ * (((tracePoly L q).eval x + a ^ 3 + a ^ 2 + a + 1) ^ t + a + 1) := by
  simp [invG5, add_mul]

/-- Inverse polynomial of `permF6` for odd $m$ and
$\gamma \in \mathbb{F}_{2^2} \setminus \mathbb{F}_2$. -/
noncomputable def invG6 (q t : ℕ) (γ : L) : L[X] :=
  let a := (tracePoly L q).comp (C (1 + γ) * X)
  a + C γ * (a + (tracePoly L q + a ^ 3) ^ t)

theorem invG6_def (q t : ℕ) (γ : L) :
    invG6 q t γ =
      (tracePoly L q).comp (C (1 + γ) * X) +
        C γ * ((tracePoly L q).comp (C (1 + γ) * X) +
          (tracePoly L q + (tracePoly L q).comp (C (1 + γ) * X) ^ 3) ^ t) := by
  rfl

@[simp, grind =]
theorem eval_invG6 (q t : ℕ) (γ x : L) :
    (invG6 q t γ).eval x =
      let a := (tracePoly L q).eval ((1 + γ) * x)
      a + γ * (a + ((tracePoly L q).eval x + a ^ 3) ^ t) := by
  simp [invG6, add_mul]

end Polynomials

section FieldPoly

variable {L : Type*} [Field L]

/-- Inverse linearized polynomial
$T^{-1}(x) = (\beta\delta^q + \delta\beta^q)^{-1}(\delta^q \mathrm{Tr}_q^{q^2}((1+\alpha)x)
  + \beta^q \mathrm{Tr}_q^{q^2}(x))$. -/
noncomputable def tInvMap (q : ℕ) (α β δ : L) : L[X] :=
  C ((β * δ ^ q + δ * β ^ q)⁻¹) *
    (C (δ ^ q) * ((tracePoly L q).comp (C (1 + α) * X)) + C (β ^ q) * tracePoly L q)

theorem tInvMap_def (q : ℕ) (α β δ : L) :
    tInvMap q α β δ =
      C ((β * δ ^ q + δ * β ^ q)⁻¹) *
        (C (δ ^ q) * ((tracePoly L q).comp (C (1 + α) * X)) + C (β ^ q) * tracePoly L q) := by
  rfl

@[simp, grind =]
theorem eval_tInvMap (q : ℕ) (α β δ x : L) :
    (tInvMap q α β δ).eval x =
      (β * δ ^ q + δ * β ^ q)⁻¹ *
        (δ ^ q * (tracePoly L q).eval ((1 + α) * x) + β ^ q * (tracePoly L q).eval x) := by
  simp [tInvMap, add_mul]

end FieldPoly

section PiecewiseInverses

variable (K : Type*) {L : Type*} [CommSemiring K] [CommSemiring L] [Algebra K L]

/-- Piecewise inverse polynomial $f_3^{-1}$ over an extension $L / K$, equal to `invG3Base q γ`
when `γ ∈ Set.range (algebraMap K L)` and `invG3TraceOne q t γ` otherwise. -/
noncomputable def invG3 (q t : ℕ) (γ : L) : L[X] :=
  have _ := Classical.propDecidable (γ ∈ Set.range (algebraMap K L))
  if γ ∈ Set.range (algebraMap K L) then invG3Base q γ else invG3TraceOne q t γ

variable {K}

@[simp, grind =]
theorem invG3_of_mem (q t : ℕ) {γ : L} (hγ : γ ∈ Set.range (algebraMap K L)) :
    invG3 K q t γ = invG3Base q γ := by
  classical
  simp [invG3, hγ]

@[simp, grind =]
theorem invG3_of_notMem (q t : ℕ) {γ : L} (hγ : γ ∉ Set.range (algebraMap K L)) :
    invG3 K q t γ = invG3TraceOne q t γ := by
  classical
  simp [invG3, hγ]

variable (K)

/-- Piecewise inverse polynomial $f_4^{-1}$ over an extension $L / K$, equal to `invG4Base q γ`
when `γ ∈ Set.range (algebraMap K L)` and `invG4TraceOne q t γ` otherwise. -/
noncomputable def invG4 (q t : ℕ) (γ : L) : L[X] :=
  have _ := Classical.propDecidable (γ ∈ Set.range (algebraMap K L))
  if γ ∈ Set.range (algebraMap K L) then invG4Base q γ else invG4TraceOne q t γ

variable {K}

@[simp, grind =]
theorem invG4_of_mem (q t : ℕ) {γ : L} (hγ : γ ∈ Set.range (algebraMap K L)) :
    invG4 K q t γ = invG4Base q γ := by
  classical
  simp [invG4, hγ]

@[simp, grind =]
theorem invG4_of_notMem (q t : ℕ) {γ : L} (hγ : γ ∉ Set.range (algebraMap K L)) :
    invG4 K q t γ = invG4TraceOne q t γ := by
  classical
  simp [invG4, hγ]

end PiecewiseInverses

end Papers.arxiv_2601_02919
