module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Demin and Fabrice Rouillier,
   "Fast Rational Univariate Representation via Gaussian Elimination", arXiv:2607.06397 (v2),
   https://arxiv.org/abs/2607.06397. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.IsAlgClosed.Nullstellensatz
public import PaperLib.FieldTheory.IsAlgClosed.ZeroDimElimination
public import PaperLib.RingTheory.Groebner.ZeroDimensional
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Artinian.Module
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Zero-Dimensional Bridges for Rational Univariate Representations

This module formalizes the core definitions and zero-dimensional ideal bridges needed for the
Rational Univariate Representation (RUR) of zero-dimensional polynomial ideals over a base field
`k` and an algebraically closed extension `K` (`arXiv:2607.06397v2`, Sections 1, 2.1, and 2.2),
proved under standard Lean axioms.

1. **Separating linear forms**: `linearFormPoly` ($t = \sum_{i \in \sigma} a_i x_i$) and its
   evaluation `linearFormEval` on `σ → K`, together with `aeval`, `eval`, and standard-basis
   `Pi.single` simplification lemmas.
2. **Rational Univariate Representation (`IsRationalUnivariateRepr`)**: the coordinate recovery
   map `rurPoint`, the six-field RUR predicate `IsRationalUnivariateRepr`, the smart constructor
   `IsRationalUnivariateRepr.of_parametrization`, the root-to-zero-locus bijection
   `IsRationalUnivariateRepr.rootEquivZeroLocus`, and radical invariance
   `isRationalUnivariateRepr_radical_iff`.
3. **Existence of separating linear forms over infinite fields**:
   `exists_injOn_linearFormEval_of_infinite` for arbitrary finite point sets in `σ → K`, and
   `exists_injOn_linearFormEval_zeroLocus_of_infinite` for zero-dimensional ideals.
4. **Zero-dimensional Nullstellensatz and multiplicity bridges**:
   `zeroLocus_nonempty_of_ne_top`, `finrank_quotient_eq_sum_pointMultiplicity`, the
   perfect-field multiplicity-one theorem `pointMultiplicity_eq_one_of_isRadical_perfectField`,
   and the exact radical point count `ncard_zeroLocus_eq_finrank_of_isRadical_perfectField`.

## Main declarations

* `Papers.arxiv_2607_06397.linearFormPoly`, `Papers.arxiv_2607_06397.linearFormEval`
* `Papers.arxiv_2607_06397.rurPoint`, `Papers.arxiv_2607_06397.IsRationalUnivariateRepr`,
  `Papers.arxiv_2607_06397.IsRationalUnivariateRepr.of_parametrization`,
  `Papers.arxiv_2607_06397.IsRationalUnivariateRepr.rootEquivZeroLocus`,
  `Papers.arxiv_2607_06397.isRationalUnivariateRepr_radical_iff`
* `Papers.arxiv_2607_06397.exists_injOn_linearFormEval_of_infinite`,
  `Papers.arxiv_2607_06397.exists_injOn_linearFormEval_zeroLocus_of_infinite`
* `Papers.arxiv_2607_06397.zeroLocus_nonempty_of_ne_top`,
  `Papers.arxiv_2607_06397.finrank_quotient_eq_sum_pointMultiplicity`,
  `Papers.arxiv_2607_06397.pointMultiplicity_eq_one_of_isRadical_perfectField`,
  `Papers.arxiv_2607_06397.ncard_zeroLocus_eq_finrank_of_isRadical_perfectField`

## Source correspondence

* Section 1 (`arXiv:2607.06397v2`): `linearFormPoly`, `linearFormEval`, `rurPoint`,
  `IsRationalUnivariateRepr`, `IsRationalUnivariateRepr.rootEquivZeroLocus`,
  `isRationalUnivariateRepr_radical_iff`.
* Section 2.1 (`arXiv:2607.06397v2`): `zeroLocus_nonempty_of_ne_top`,
  `finrank_quotient_eq_sum_pointMultiplicity`,
  `pointMultiplicity_eq_one_of_isRadical_perfectField`,
  `ncard_zeroLocus_eq_finrank_of_isRadical_perfectField`.
* Section 2.2 (`arXiv:2607.06397v2`): `exists_injOn_linearFormEval_of_infinite`,
  `exists_injOn_linearFormEval_zeroLocus_of_infinite`.
-/

public section

namespace Papers.arxiv_2607_06397

open MvPolynomial

/-! ### 1. Linear Form and Evaluation -/

section LinearForm

variable {σ k K : Type*} [Fintype σ]

/-- The multivariate linear-form polynomial $t = \sum_{i \in \sigma} a_i x_i \in k[x_\sigma]$
associated to a coefficient vector `a : σ → k`. -/
noncomputable def linearFormPoly [CommSemiring k] (a : σ → k) : MvPolynomial σ k :=
  ∑ i : σ, C (a i) * X i

/-- Definitional expansion of `linearFormPoly`. -/
theorem linearFormPoly_def [CommSemiring k] (a : σ → k) :
    linearFormPoly a = ∑ i : σ, C (a i) * X i := by rfl

variable (K) in
/-- Evaluation $\sum_{i \in \sigma} a_i x_i \in K$ of the linear form with coefficients
`a : σ → k` at a point `x : σ → K`. -/
def linearFormEval [CommSemiring k] [CommSemiring K] [Algebra k K]
    (a : σ → k) (x : σ → K) : K :=
  ∑ i : σ, algebraMap k K (a i) * x i

/-- Definitional expansion of `linearFormEval`. -/
theorem linearFormEval_def [CommSemiring k] [CommSemiring K] [Algebra k K] (a : σ → k) :
    linearFormEval K a = fun x : σ → K ↦ ∑ i : σ, algebraMap k K (a i) * x i := by rfl

/-- Evaluation formula for `linearFormEval` as a finite sum. -/
@[grind =]
theorem linearFormEval_apply [CommSemiring k] [CommSemiring K] [Algebra k K]
    (a : σ → k) (x : σ → K) :
    linearFormEval K a x = ∑ i : σ, algebraMap k K (a i) * x i := by rfl

/-- Evaluating `linearFormPoly a` at `x : σ → K` via `MvPolynomial.aeval` equals
`linearFormEval K a x`. -/
@[simp, grind =]
theorem aeval_linearFormPoly [CommSemiring k] [CommSemiring K] [Algebra k K]
    (a : σ → k) (x : σ → K) :
    aeval x (linearFormPoly a) = linearFormEval K a x := by
  simp [linearFormPoly_def, linearFormEval_apply]

/-- Evaluating `linearFormPoly a` at `x : σ → k` via `MvPolynomial.eval` equals
`linearFormEval k a x`. -/
@[simp, grind =]
theorem eval_linearFormPoly [CommSemiring k] (a : σ → k) (x : σ → k) :
    eval x (linearFormPoly a) = linearFormEval k a x := by
  simp [linearFormPoly_def, linearFormEval_apply]

/-- The linear-form polynomial of the `i`-th standard basis vector `Pi.single i 1` is `X i`. -/
@[simp]
theorem linearFormPoly_single [DecidableEq σ] [CommSemiring k] (i : σ) :
    linearFormPoly (Pi.single i (1 : k)) = (X i : MvPolynomial σ k) := by
  rw [linearFormPoly_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Evaluating the linear form of `Pi.single i 1` at `x` returns the `i`-th coordinate `x i`. -/
@[simp]
theorem linearFormEval_single [DecidableEq σ] [CommSemiring k] [CommSemiring K] [Algebra k K]
    (i : σ) (x : σ → K) :
    linearFormEval K (Pi.single i (1 : k)) x = x i := by
  rw [← aeval_linearFormPoly, linearFormPoly_single, aeval_X]

end LinearForm

/-! ### 2. Rational Univariate Representation Definition and API -/

section RUR

variable {σ k K : Type*}

variable (K) in
/-- The point in `σ → K` recovered from a root `β : K` of the univariate polynomial `f` and
coordinate numerator polynomials `f_coord : σ → Polynomial k` via the RUR formula
$x_i = f_i(\beta) / f'(\beta)$. -/
noncomputable def rurPoint [CommSemiring k] [Field K] [Algebra k K]
    (f : Polynomial k) (f_coord : σ → Polynomial k) (β : K) : σ → K :=
  fun i ↦ Polynomial.aeval β (f_coord i) / Polynomial.aeval β (Polynomial.derivative f)

/-- Definitional expansion of `rurPoint`. -/
theorem rurPoint_def [CommSemiring k] [Field K] [Algebra k K]
    (f : Polynomial k) (f_coord : σ → Polynomial k) (β : K) :
    rurPoint K f f_coord β =
      fun i ↦
        Polynomial.aeval β (f_coord i) / Polynomial.aeval β (Polynomial.derivative f) := by rfl

/-- Coordinate evaluation of `rurPoint`. -/
@[simp, grind =]
theorem rurPoint_apply [CommSemiring k] [Field K] [Algebra k K]
    (f : Polynomial k) (f_coord : σ → Polynomial k) (β : K) (i : σ) :
    rurPoint K f f_coord β i =
      Polynomial.aeval β (f_coord i) / Polynomial.aeval β (Polynomial.derivative f) := by rfl

variable [Field k] [Field K] [Algebra k K] [Fintype σ]

variable (K) in
/-- A Rational Univariate Representation (RUR) of `zeroLocus K I` with separating linear form
$t = \sum_i a_i x_i$, univariate polynomial $f \in k[T]$, and coordinate numerators
$f_i \in k[T]$:
1. `linearFormEval K a` is injective on `zeroLocus K I`;
2. every root `β ∈ K` of `f` satisfies `f'(β) ≠ 0`, `rurPoint K f f_coord β ∈ zeroLocus K I`, and
   `linearFormEval K a (rurPoint K f f_coord β) = β`;
3. every point `x ∈ zeroLocus K I` has `f(linearFormEval K a x) = 0` and is recovered via
   `x = rurPoint K f f_coord (linearFormEval K a x)`. -/
structure IsRationalUnivariateRepr (I : Ideal (MvPolynomial σ k)) (a : σ → k)
    (f : Polynomial k) (f_coord : σ → Polynomial k) : Prop where
  /-- The linear form is injective on `zeroLocus K I`. -/
  injOn_linearFormEval : Set.InjOn (linearFormEval K a) (zeroLocus K I)
  /-- At every root `β ∈ K` of `f`, the derivative `f'(β)` is nonzero. -/
  aeval_derivative_ne_zero :
    ∀ β : K, Polynomial.aeval β f = 0 → Polynomial.aeval β (Polynomial.derivative f) ≠ 0
  /-- For every root `β ∈ K` of `f`, `rurPoint K f f_coord β` lies in `zeroLocus K I`. -/
  rurPoint_mem_zeroLocus :
    ∀ β : K, Polynomial.aeval β f = 0 → rurPoint K f f_coord β ∈ zeroLocus K I
  /-- Evaluating the linear form at `rurPoint K f f_coord β` for a root `β` of `f` recovers
  `β`. -/
  linearFormEval_rurPoint :
    ∀ β : K, Polynomial.aeval β f = 0 → linearFormEval K a (rurPoint K f f_coord β) = β
  /-- For every point `x ∈ zeroLocus K I`, `linearFormEval K a x` is a root of `f`. -/
  aeval_linearFormEval_eq_zero :
    ∀ x ∈ zeroLocus K I, Polynomial.aeval (linearFormEval K a x) f = 0
  /-- Every point `x ∈ zeroLocus K I` is recovered from its linear-form value via `rurPoint`. -/
  eq_rurPoint_linearFormEval :
    ∀ x ∈ zeroLocus K I, x = rurPoint K f f_coord (linearFormEval K a x)

/-- Smart constructor for `IsRationalUnivariateRepr` deducing `injOn_linearFormEval` from the
point recovery equation `x = rurPoint K f f_coord (linearFormEval K a x)`. -/
theorem IsRationalUnivariateRepr.of_parametrization {I : Ideal (MvPolynomial σ k)} {a : σ → k}
    {f : Polynomial k} {f_coord : σ → Polynomial k}
    (hderiv : ∀ β : K, Polynomial.aeval β f = 0 →
      Polynomial.aeval β (Polynomial.derivative f) ≠ 0)
    (hmem : ∀ β : K, Polynomial.aeval β f = 0 → rurPoint K f f_coord β ∈ zeroLocus K I)
    (heval : ∀ β : K, Polynomial.aeval β f = 0 →
      linearFormEval K a (rurPoint K f f_coord β) = β)
    (hroot : ∀ x ∈ zeroLocus K I, Polynomial.aeval (linearFormEval K a x) f = 0)
    (hrec : ∀ x ∈ zeroLocus K I, x = rurPoint K f f_coord (linearFormEval K a x)) :
    IsRationalUnivariateRepr K I a f f_coord where
  injOn_linearFormEval x hx y hy hxy := by rw [hrec x hx, hrec y hy, hxy]
  aeval_derivative_ne_zero := hderiv
  rurPoint_mem_zeroLocus := hmem
  linearFormEval_rurPoint := heval
  aeval_linearFormEval_eq_zero := hroot
  eq_rurPoint_linearFormEval := hrec

/-- The explicit equivalence `{β : K // Polynomial.aeval β f = 0} ≃ zeroLocus K I` induced by a
Rational Univariate Representation, mapping a root `β` of `f` to `rurPoint K f f_coord β` with
inverse `x ↦ linearFormEval K a x`. -/
noncomputable def IsRationalUnivariateRepr.rootEquivZeroLocus
    {I : Ideal (MvPolynomial σ k)} {a : σ → k} {f : Polynomial k}
    {f_coord : σ → Polynomial k} (h : IsRationalUnivariateRepr K I a f f_coord) :
    {β : K // Polynomial.aeval β f = 0} ≃ zeroLocus K I where
  toFun β := ⟨rurPoint K f f_coord β.1, h.rurPoint_mem_zeroLocus β.1 β.2⟩
  invFun x := ⟨linearFormEval K a x.1, h.aeval_linearFormEval_eq_zero x.1 x.2⟩
  left_inv β := Subtype.ext (h.linearFormEval_rurPoint β.1 β.2)
  right_inv x := Subtype.ext (h.eq_rurPoint_linearFormEval x.1 x.2).symm

/-- Coercion formula for `IsRationalUnivariateRepr.rootEquivZeroLocus`. -/
@[simp, grind =]
theorem IsRationalUnivariateRepr.coe_rootEquivZeroLocus_apply
    {I : Ideal (MvPolynomial σ k)} {a : σ → k} {f : Polynomial k}
    {f_coord : σ → Polynomial k} (h : IsRationalUnivariateRepr K I a f f_coord)
    (β : {β : K // Polynomial.aeval β f = 0}) :
    (h.rootEquivZeroLocus β : σ → K) = rurPoint K f f_coord β.1 := by rfl

/-- Coercion formula for `(IsRationalUnivariateRepr.rootEquivZeroLocus).symm`. -/
@[simp, grind =]
theorem IsRationalUnivariateRepr.coe_rootEquivZeroLocus_symm_apply
    {I : Ideal (MvPolynomial σ k)} {a : σ → k} {f : Polynomial k}
    {f_coord : σ → Polynomial k} (h : IsRationalUnivariateRepr K I a f f_coord)
    (x : zeroLocus K I) :
    (h.rootEquivZeroLocus.symm x : K) = linearFormEval K a x.1 := by rfl

/-- Radical invariance of Rational Univariate Representations: `(a, f, f_coord)` is an RUR of
`I.radical` over `K` if and only if it is an RUR of `I` over `K`. -/
@[simp]
theorem isRationalUnivariateRepr_radical_iff (I : Ideal (MvPolynomial σ k)) (a : σ → k)
    (f : Polynomial k) (f_coord : σ → Polynomial k) :
    IsRationalUnivariateRepr K I.radical a f f_coord ↔
      IsRationalUnivariateRepr K I a f f_coord := by
  refine ⟨fun h ↦ ⟨?_, h.2, ?_, h.4, ?_, ?_⟩, fun h ↦ ⟨?_, h.2, ?_, h.4, ?_, ?_⟩⟩
  · simpa only [zeroLocus_radical] using h.1
  · intro β hβ; simpa only [zeroLocus_radical] using h.3 β hβ
  · intro x hx; exact h.5 x (by simpa only [zeroLocus_radical] using hx)
  · intro x hx; exact h.6 x (by simpa only [zeroLocus_radical] using hx)
  · simpa only [zeroLocus_radical] using h.1
  · intro β hβ; simpa only [zeroLocus_radical] using h.3 β hβ
  · intro x hx; exact h.5 x (by simpa only [zeroLocus_radical] using hx)
  · intro x hx; exact h.6 x (by simpa only [zeroLocus_radical] using hx)

end RUR

/-! ### 3. Separating Linear Forms over Infinite Fields -/

section SeparatingLinearForm

variable {σ k K : Type*} [Fintype σ] [Field k] [Field K] [Algebra k K]

private noncomputable def diffMomentPoly {n : ℕ} (e : σ ≃ Fin n) (x y : σ → K) :
    Polynomial K :=
  ∑ j : Fin n, Polynomial.monomial (j : ℕ) (x (e.symm j) - y (e.symm j))

private theorem eval_diffMomentPoly {n : ℕ} (e : σ ≃ Fin n) (c : k) (x y : σ → K) :
    Polynomial.eval (algebraMap k K c) (diffMomentPoly e x y) =
      linearFormEval K (fun i ↦ c ^ (e i : ℕ)) x -
        linearFormEval K (fun i ↦ c ^ (e i : ℕ)) y := by
  change Polynomial.aeval (algebraMap k K c) (diffMomentPoly e x y) = _
  rw [diffMomentPoly, map_sum, linearFormEval_apply, linearFormEval_apply,
    ← Finset.sum_sub_distrib, ← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial]
  simp
  ring

omit [Fintype σ] in
private theorem diffMomentPoly_ne_zero {n : ℕ} (e : σ ≃ Fin n) {x y : σ → K} (hxy : x ≠ y) :
    diffMomentPoly e x y ≠ 0 := by
  obtain ⟨i, hxi⟩ := Function.ne_iff.1 hxy
  intro h0
  have hcoeff := congrArg (Polynomial.lcoeff K (e i : ℕ)) h0
  rw [diffMomentPoly, map_sum, map_zero, Finset.sum_eq_single (e i)] at hcoeff
  · exact hxi (sub_eq_zero.1 (by simpa using hcoeff))
  · intro j _ hje
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
    split_ifs with h
    · exact (hje (by ext; omega)).elim
    · rfl
  · exact fun hnot ↦ (hnot (Finset.mem_univ (e i))).elim

/-- **Existence of a separating linear form over an infinite field**: if `k` is an infinite
field, `K` is a field extension of `k`, and `S : Finset (σ → K)` is a finite set of points in
`K^σ`, there exists a coefficient vector `a : σ → k` such that `linearFormEval K a` is
injective on `S`. -/
theorem exists_injOn_linearFormEval_of_infinite [Infinite k] (S : Finset (σ → K)) :
    ∃ a : σ → k, Set.InjOn (linearFormEval K a) (S : Set (σ → K)) := by
  classical
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let badK : Finset K := (S ×ˢ S).biUnion fun p ↦ (diffMomentPoly e p.1 p.2).roots.toFinset
  let bad_k : Finset k :=
    badK.preimage (algebraMap k K) (RingHom.injective (algebraMap k K)).injOn
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset bad_k
  have hcK : algebraMap k K c ∉ badK := by simpa [bad_k] using hc
  refine ⟨fun i ↦ c ^ (e i : ℕ), fun x hx y hy hxy ↦ ?_⟩
  by_contra hne
  have heval0 : Polynomial.eval (algebraMap k K c) (diffMomentPoly e x y) = 0 := by
    rw [eval_diffMomentPoly, hxy, sub_self]
  have hmem_roots : algebraMap k K c ∈ (diffMomentPoly e x y).roots :=
    (Polynomial.mem_roots (diffMomentPoly_ne_zero e hne)).2 heval0
  exact hcK (Finset.mem_biUnion.2 ⟨(x, y), Finset.mem_product.2 ⟨hx, hy⟩,
    Multiset.mem_toFinset.2 hmem_roots⟩)

/-- Over an infinite field `k`, every zero-dimensional ideal `I ⊆ MvPolynomial σ k` admits a
separating linear form `a : σ → k` injective on `zeroLocus K I`. -/
theorem exists_injOn_linearFormEval_zeroLocus_of_infinite [Infinite k]
    (I : Ideal (MvPolynomial σ k)) [FiniteDimensional k (MvPolynomial σ k ⧸ I)] :
    ∃ a : σ → k, Set.InjOn (linearFormEval K a) (zeroLocus K I) := by
  classical
  have hfin : (zeroLocus K I).Finite := finite_zeroLocus_of_finiteDimensional (K := K) I
  rw [← hfin.coe_toFinset]
  exact exists_injOn_linearFormEval_of_infinite (k := k) hfin.toFinset

end SeparatingLinearForm

/-! ### 4. Zero-Dimensional Nullstellensatz and Multiplicity Bridges -/

section ZeroDimBridges

private noncomputable def piAlgHomEquivSigma {k K ι : Type*} [Field k] [Field K] [Algebra k K]
    [Fintype ι] [DecidableEq ι] (A : ι → Type*) [∀ i, CommRing (A i)]
    [∀ i, Algebra k (A i)] :
    ((∀ i, A i) →ₐ[k] K) ≃ Σ i, (A i →ₐ[k] K) := by
  have hmul_s : ∀ (i : ι) (a b : A i),
      Pi.single (M := A) i a * Pi.single (M := A) i b = Pi.single i (a * b) := fun i a b ↦ by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have hmul_ne : ∀ {i j : ι}, i ≠ j →
      Pi.single (M := A) i 1 * Pi.single (M := A) j 1 = 0 := fun {i j} hij ↦ by
    ext m
    by_cases hm : m = i
    · subst hm; simp [hij]
    · simp [hm]
  have hex : ∀ φ : (∀ i, A i) →ₐ[k] K,
      ∃ i, φ (Pi.single i (1 : A i)) = 1 ∧ ∀ j ≠ i, φ (Pi.single j (1 : A j)) = 0 := by
    intro φ
    have hsum : ∑ i : ι, φ (Pi.single i (1 : A i)) = 1 := by
      rw [← map_sum, show (∑ i : ι, Pi.single i (1 : A i)) = (1 : ∀ i, A i) by
        ext j; simp [Finset.sum_apply], map_one]
    have hne : ∃ i, φ (Pi.single i (1 : A i)) ≠ 0 := by
      by_contra h0; push Not at h0
      rw [Finset.sum_eq_zero fun i _ ↦ h0 i] at hsum; exact zero_ne_one hsum
    obtain ⟨i, hi⟩ := hne
    have hi1 : φ (Pi.single i (1 : A i)) = 1 := by
      have hid : φ (Pi.single i (1 : A i)) * φ (Pi.single i (1 : A i)) =
          φ (Pi.single i (1 : A i)) := by rw [← map_mul, hmul_s, mul_one]
      exact mul_left_cancel₀ hi (hid.trans (mul_one _).symm)
    refine ⟨i, hi1, fun j hji ↦ ?_⟩
    have h0 : φ (Pi.single i (1 : A i)) * φ (Pi.single j (1 : A j)) = 0 := by
      rw [← map_mul, hmul_ne hji.symm, map_zero]
    rwa [hi1, one_mul] at h0
  refine
    { toFun := fun φ ↦
        let i := (hex φ).choose
        let hi := (hex φ).choose_spec.1
        ⟨i,
          { toFun := fun a ↦ φ (Pi.single i a)
            map_one' := hi
            map_mul' := fun a b ↦ by rw [← map_mul, hmul_s]
            map_zero' := by simp
            map_add' := fun a b ↦ by rw [← map_add, Pi.single_add]
            commutes' := fun c ↦ by
              have hsc : Pi.single (M := A) i (algebraMap k (A i) c) =
                  c • Pi.single (M := A) i 1 := by
                ext j
                by_cases hj : j = i
                · subst hj; simp [Algebra.algebraMap_eq_smul_one]
                · simp [hj]
              rw [hsc, map_smul, hi, Algebra.algebraMap_eq_smul_one] }⟩
      invFun := fun ⟨i, ψ⟩ ↦ ψ.comp (Pi.evalAlgHom k A i)
      left_inv := fun φ ↦ AlgHom.ext fun x ↦ by
        let i := (hex φ).choose
        let h0 := (hex φ).choose_spec.2
        have hx : x = ∑ j : ι, Pi.single j (x j) := by
          ext j; simp [Finset.sum_apply]
        change φ (Pi.single i (x i)) = φ x
        conv_rhs => rw [hx, map_sum]
        symm
        refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (by simp)
        rw [show Pi.single (M := A) j (x j) = Pi.single j (x j) * Pi.single j 1 by
          rw [hmul_s, mul_one], map_mul, h0 j hji, mul_zero]
      right_inv := fun ⟨i, ψ⟩ ↦ by
        let φ : (∀ m, A m) →ₐ[k] K := ψ.comp (Pi.evalAlgHom k A i)
        have hspec : (hex φ).choose = i := by
          by_contra hne
          have h1 := (hex φ).choose_spec.1
          change ψ (Pi.single (M := A) (hex φ).choose 1 i) = 1 at h1
          rw [Pi.single_eq_of_ne (Ne.symm hne), map_zero] at h1
          exact zero_ne_one h1
        have hmk : ∀ (m : ι) (hm : m = i) (h1 : φ (Pi.single m (1 : A m)) = 1),
            (⟨m,
              { toFun := fun a ↦ φ (Pi.single m a)
                map_one' := h1
                map_mul' := fun a b ↦ by rw [← map_mul, hmul_s]
                map_zero' := by simp
                map_add' := fun a b ↦ by rw [← map_add, Pi.single_add]
                commutes' := fun c ↦ by
                  have hsc : Pi.single (M := A) m (algebraMap k (A m) c) =
                      c • Pi.single (M := A) m 1 := by
                    ext r
                    by_cases hr : r = m
                    · subst hr; simp [Algebra.algebraMap_eq_smul_one]
                    · simp [hr]
                  rw [hsc, map_smul, h1, Algebra.algebraMap_eq_smul_one] }⟩ :
                Σ m, (A m →ₐ[k] K)) =
              ⟨i, ψ⟩ := by
          rintro _ rfl _
          congr 1
          ext a
          simp [φ]
        exact hmk _ hspec _ }

variable {σ k K : Type*} [Finite σ] [Field k] [Field K] [Algebra k K] [IsAlgClosed K]

/-- Weak Nullstellensatz nonemptiness: any proper ideal `I ≠ ⊤` in `MvPolynomial σ k` has a
nonempty zero locus in `σ → K` over an algebraically closed extension `K / k`. -/
theorem zeroLocus_nonempty_of_ne_top {I : Ideal (MvPolynomial σ k)} (hI : I ≠ ⊤) :
    (zeroLocus K I).Nonempty :=
  (zeroLocus_nonempty_iff (K := K) I).2 hI

/-- The `k`-vector space dimension of `MvPolynomial σ k ⧸ I` equals the sum of algebraic
point multiplicities over `zeroLocus K I` after base change to `K`. -/
theorem finrank_quotient_eq_sum_pointMultiplicity (I : Ideal (MvPolynomial σ k))
    [FiniteDimensional k (MvPolynomial σ k ⧸ I)] :
    Module.finrank k (MvPolynomial σ k ⧸ I) =
      ∑ z ∈ (finite_zeroLocus_of_finiteDimensional (K := K) I).toFinset,
        pointMultiplicity (I.map (MvPolynomial.map (algebraMap k K))) z := by
  classical
  let I_K := I.map (MvPolynomial.map (algebraMap k K))
  have _ : FiniteDimensional K (MvPolynomial σ K ⧸ I_K) :=
    finiteDimensional_quotient_map_algebraMap I
  have hfin_eq :
      (finite_zeroLocus_of_finiteDimensional (K := K) I_K).toFinset =
        (finite_zeroLocus_of_finiteDimensional (K := K) I).toFinset := by
    ext z; simp [I_K]
  rw [← finrank_quotient_map_algebraMap (Ω := K) I,
    ← sum_pointMultiplicity_eq_finrank I_K, hfin_eq]

/-- Over a perfect field `k`, every point of a finite-dimensional radical ideal
`I ⊆ MvPolynomial σ k` has algebraic multiplicity `1` after base change to `K`. -/
theorem pointMultiplicity_eq_one_of_isRadical_perfectField [PerfectField k]
    (I : Ideal (MvPolynomial σ k)) [FiniteDimensional k (MvPolynomial σ k ⧸ I)]
    (hI : I.IsRadical) {z : σ → K} (hz : z ∈ zeroLocus K I) :
    pointMultiplicity (I.map (MvPolynomial.map (algebraMap k K))) z = 1 := by
  classical
  let R := MvPolynomial σ k ⧸ I
  let I_K := I.map (MvPolynomial.map (algebraMap k K))
  have _ : FiniteDimensional K (MvPolynomial σ K ⧸ I_K) :=
    finiteDimensional_quotient_map_algebraMap I
  have _ : IsReduced R := ⟨fun x ⟨n, hn⟩ ↦ by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hn
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hI ⟨n, hn⟩)⟩
  have _ : IsArtinianRing R := IsArtinianRing.of_finite k R
  let ePi : R ≃ₐ[k] ∀ M : MaximalSpectrum R, R ⧸ M.asIdeal :=
    (IsArtinianRing.equivPi R).restrictScalars k
  let _ : Fintype (MaximalSpectrum R) := Fintype.ofFinite _
  let hfin := finite_zeroLocus_of_finiteDimensional (K := K) I
  have hcard_hom : Nat.card (R →ₐ[k] K) = Module.finrank k R := by
    have heq1 : (R →ₐ[k] K) ≃ ((∀ M : MaximalSpectrum R, R ⧸ M.asIdeal) →ₐ[k] K) :=
      { toFun := fun φ ↦ φ.comp ePi.symm.toAlgHom
        invFun := fun ψ ↦ ψ.comp ePi.toAlgHom
        left_inv := fun φ ↦ AlgHom.ext fun x ↦ by simp
        right_inv := fun ψ ↦ AlgHom.ext fun x ↦ by simp }
    rw [Nat.card_congr
        (heq1.trans (piAlgHomEquivSigma (fun M : MaximalSpectrum R ↦ R ⧸ M.asIdeal))),
      Nat.card_sigma, ePi.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    let _ : Field (R ⧸ M.asIdeal) := Ideal.Quotient.field M.asIdeal
    have _ : FiniteDimensional k (R ⧸ M.asIdeal) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ k M.asIdeal).toLinearMap
        Ideal.Quotient.mk_surjective
    have _ : Algebra.IsAlgebraic k (R ⧸ M.asIdeal) := Algebra.IsAlgebraic.of_finite k _
    have _ : Algebra.IsSeparable k (R ⧸ M.asIdeal) := inferInstance
    rw [Nat.card_eq_fintype_card, AlgHom.card k (R ⧸ M.asIdeal) K]
  have hcard_Z : hfin.toFinset.card = Module.finrank k R := by
    rw [← hcard_hom, Nat.card_congr (zeroLocusEquivAlgHom K I), Nat.card_coe_set_eq,
      ← Set.ncard_coe_finset, hfin.coe_toFinset]
  have hsum : ∑ w ∈ hfin.toFinset, pointMultiplicity I_K w = ∑ _w ∈ hfin.toFinset, 1 := by
    have hfin_eq :
        (finite_zeroLocus_of_finiteDimensional (K := K) I_K).toFinset = hfin.toFinset := by
      ext w; simp [I_K]
    rw [Finset.sum_const, smul_eq_mul, mul_one, hcard_Z,
      ← finrank_quotient_map_algebraMap (Ω := K) I,
      ← sum_pointMultiplicity_eq_finrank I_K, hfin_eq]
  have hge : ∀ w ∈ hfin.toFinset, 1 ≤ pointMultiplicity I_K w := fun w hw ↦
    pointMultiplicity_pos_of_mem I_K (by simpa [I_K, hfin] using hw)
  by_contra hne
  have hgt : 1 < pointMultiplicity I_K z :=
    lt_of_le_of_ne (hge z (hfin.mem_toFinset.mpr hz)) (Ne.symm hne)
  have hstrict := Finset.sum_lt_sum hge ⟨z, hfin.mem_toFinset.mpr hz, hgt⟩
  omega

/-- Over a perfect field `k` and an algebraically closed extension `K / k`, the cardinality of
`zeroLocus K I` for a finite-dimensional radical ideal `I ⊆ MvPolynomial σ k` equals
`Module.finrank k (MvPolynomial σ k ⧸ I)`. -/
theorem ncard_zeroLocus_eq_finrank_of_isRadical_perfectField [PerfectField k]
    (I : Ideal (MvPolynomial σ k)) [FiniteDimensional k (MvPolynomial σ k ⧸ I)]
    (hI : I.IsRadical) :
    (zeroLocus K I).ncard = Module.finrank k (MvPolynomial σ k ⧸ I) := by
  have hfin := finite_zeroLocus_of_finiteDimensional (K := K) I
  have hcard : (zeroLocus K I).ncard = hfin.toFinset.card :=
    (congrArg Set.ncard hfin.coe_toFinset.symm).trans (Set.ncard_coe_finset hfin.toFinset)
  rw [hcard, finrank_quotient_eq_sum_pointMultiplicity (K := K) I]
  symm
  calc ∑ z ∈ hfin.toFinset,
        pointMultiplicity (I.map (MvPolynomial.map (algebraMap k K))) z
      = ∑ _z ∈ hfin.toFinset, 1 :=
        Finset.sum_congr rfl fun z hz ↦
          pointMultiplicity_eq_one_of_isRadical_perfectField I hI (hfin.mem_toFinset.mp hz)
    _ = hfin.toFinset.card := by simp

end ZeroDimBridges

end Papers.arxiv_2607_06397
