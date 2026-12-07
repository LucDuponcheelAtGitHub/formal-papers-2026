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

public import PaperLib.Combinatorics.BooleanFunction.Vectorial
public import PaperLib.InformationTheory.Coding.ReedMuller.AlgebraicDegree
public import PaperLib.InformationTheory.Coding.ReedMuller.WeightEnumerator
public import PaperLib.InformationTheory.Coding.RelativeCoveringRadius

/-!
# Boolean Function Preliminaries, Affine/Quadratic Predicates, and Reed–Muller Bridges

This module bridges the paper's notation for $n$-variable Boolean functions ($B_n$, $\deg(f)$,
$\mathrm{supp}(f)$, $\mathrm{wt}(f)$, $d(f, g)$, $\mathrm{nl}(f)$, covering radius, relative
covering radius, and concatenation $f_1 \parallel f_2$) to the canonical shared definitions in
`Mathlib`, `TauCeti`, and `PaperLib`:

* `BooleanFunction.algebraicDegree`, `BooleanFunction.mem_reedMullerCode_iff_algebraicDegree_le`,
  `BooleanFunction.algebraicDegree_eval_le_totalDegree`,
  `BooleanFunction.two_pow_sub_le_hammingNorm_of_algebraicDegree_le`,
* `TauCeti.reedMullerCode`, `hammingNorm`, `hammingDist`, `TauCeti.hammingDistInf`,
* `ReedMuller.reedMullerNonlinearity`, `ReedMuller.reedMullerCoveringRadius`,
* `InformationTheory.relativeCoveringRadius`.

## Main declarations

* `Papers.arxiv_2610_17897.BoolFun`, `Papers.arxiv_2610_17897.boolSupp`,
  `Papers.arxiv_2610_17897.affineBoolFun`, `Papers.arxiv_2610_17897.concatBoolFun`,
  `Papers.arxiv_2610_17897.concatBoolFun_init_zero_one`,
  `Papers.arxiv_2610_17897.vec_add_cancel_left`,
  `Papers.arxiv_2610_17897.vec_add_cancel_right`,
  `Papers.arxiv_2610_17897.dotProduct_snoc`,
  `Papers.arxiv_2610_17897.sum_fin_succ_snoc`.
* `Papers.arxiv_2610_17897.IsAffineBoolFun`, `Papers.arxiv_2610_17897.IsQuadraticBoolFun`,
  `Papers.arxiv_2610_17897.isAffineBoolFun_iff_mem_reedMullerCode`,
  `Papers.arxiv_2610_17897.isAffineBoolFun_iff_exists_dotProduct_add_const`,
  `Papers.arxiv_2610_17897.isQuadraticBoolFun_iff_mem_reedMullerCode`.
* `Papers.arxiv_2610_17897.reedMullerNonlinearity_le_hammingDist_of_algebraicDegree_le`,
  `Papers.arxiv_2610_17897.exists_algebraicDegree_le_hammingDist_eq_reedMullerNonlinearity`,
  `Papers.arxiv_2610_17897.reedMullerNonlinearity_eq_inf_algebraicDegree_le`,
  `Papers.arxiv_2610_17897.reedMullerNonlinearity_one_eq_inf_affineBoolFun`,
  `Papers.arxiv_2610_17897.reedMullerCoveringRadius_eq_max_reedMullerNonlinearity`,
  `Papers.arxiv_2610_17897.reedMullerCoveringRadius_one_eq_max_reedMullerNonlinearity`,
  `Papers.arxiv_2610_17897.reedMullerCoveringRadius_eq_tauCeti_coveringRadius`,
  `Papers.arxiv_2610_17897.hammingMinDist_reedMullerCode_eq`,
  `Papers.arxiv_2610_17897.relativeCoveringRadius_reedMullerCode_one_eq_iff`.

## Source correspondence

* Section 1 (line 53) and Section 2 ("Preliminaries", lines 59–85, 117–120) of
  `arXiv:2610.17897`
  `The_Maximum_Nonlinearity_of_8-variable_Balanced_Boolean_Functions_is_116N.tex`.

## Formalization Notes

None in this module (see `Papers.arxiv_2610_17897.SpectralTransforms` and
`README.md#formalization-notes`).
-/

public section

open Finset Matrix MvPolynomial
open scoped BigOperators

namespace Papers.arxiv_2610_17897

/-! ### 1. Shared `ZMod 2` and `Fin` vector helpers -/

/-- Every element of `ZMod 2` equals `0` or `1`. -/
theorem zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- Addition of a `ZMod 2` element with itself is `0`. -/
theorem zmod2_add_self (z : ZMod 2) : z + z = 0 := by
  rcases zmod2_eq_zero_or_one z with rfl | rfl <;> decide

/-- Addition of an $\mathbb{F}_2$-vector with itself is `0`. -/
theorem vec_add_self {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  ext i; exact zmod2_add_self (x i)

/-- Left cancellation in $\mathbb{F}_2^n$: `x + (x + y) = y`. -/
theorem vec_add_cancel_left {n : ℕ} (x y : Fin n → ZMod 2) : x + (x + y) = y := by
  rw [← add_assoc, vec_add_self, zero_add]

/-- Right cancellation in $\mathbb{F}_2^n$: `(x + y) + y = x`. -/
theorem vec_add_cancel_right {n : ℕ} (x y : Fin n → ZMod 2) : (x + y) + y = x := by
  rw [add_assoc, vec_add_self, add_zero]

/-- Inner product of two `Fin.snoc` vectors in $\mathbb{F}_2^{n + 1}$. -/
theorem dotProduct_snoc {n : ℕ} (a s : Fin n → ZMod 2) (c t : ZMod 2) :
    dotProduct (Fin.snoc a c) (Fin.snoc s t) = dotProduct a s + c * t := by
  simp [dotProduct, Fin.sum_univ_castSucc]

/-- Split a sum over `Fin (n + 1) → ZMod 2` into `Fin.snoc · 0` and `Fin.snoc · 1`. -/
theorem sum_fin_succ_snoc {n : ℕ} {M : Type*} [AddCommMonoid M]
    (F : (Fin (n + 1) → ZMod 2) → M) :
    (∑ x : Fin (n + 1) → ZMod 2, F x) =
      (∑ y : Fin n → ZMod 2, F (Fin.snoc y 0)) +
        (∑ y : Fin n → ZMod 2, F (Fin.snoc y 1)) := by
  let e : (Fin n → ZMod 2) × ZMod 2 ≃ (Fin (n + 1) → ZMod 2) :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2
      invFun := fun ω ↦ (Fin.init ω, ω (Fin.last n))
      left_inv := fun p ↦ by
        apply Prod.ext
        · ext i; simp
        · simp
      right_inv := Fin.snoc_init_self }
  rw [← Equiv.sum_comp e F, Fintype.sum_prod_type_right]
  change (Finset.univ.sum fun c : ZMod 2 ↦ _) = _
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]
  rfl

/-! ### 2. Boolean functions, affine/quadratic predicates, and concatenation -/

/-- The type $B_n$ of $n$-variable Boolean functions $\mathbb{F}_2^n \to \mathbb{F}_2$. -/
abbrev BoolFun (n : ℕ) : Type := (Fin n → ZMod 2) → ZMod 2

/-- An $n$-variable Boolean function $f \in B_n$ is affine ($f \in A_n$) if $\deg(f) \le 1$. -/
def IsAffineBoolFun {n : ℕ} (f : BoolFun n) : Prop :=
  BooleanFunction.algebraicDegree f ≤ 1

/-- Definitional formula for `IsAffineBoolFun`. -/
theorem isAffineBoolFun_def {n : ℕ} (f : BoolFun n) :
    IsAffineBoolFun f = (BooleanFunction.algebraicDegree f ≤ 1) := by rfl

/-- Unfolding equivalence for `IsAffineBoolFun`. -/
@[simp, grind =] theorem isAffineBoolFun_iff {n : ℕ} (f : BoolFun n) :
    IsAffineBoolFun f ↔ BooleanFunction.algebraicDegree f ≤ 1 := by rfl

/-- A Boolean function $f \in B_n$ is affine if and only if it belongs to the first-order
Reed–Muller code $\mathrm{RM}(1, n)$. -/
theorem isAffineBoolFun_iff_mem_reedMullerCode {n : ℕ} (f : BoolFun n) :
    IsAffineBoolFun f ↔ f ∈ TauCeti.reedMullerCode (ZMod 2) 1 n := by
  simpa using (BooleanFunction.mem_reedMullerCode_iff_algebraicDegree_le (r := 1) f).symm

private lemma prod_X_eq_monomial_finset {n : ℕ} (S : Finset (Fin n)) :
    (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2))) =
      MvPolynomial.monomial (∑ i ∈ S, Finsupp.single i 1) 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

private lemma sum_single_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    (∑ j ∈ S, Finsupp.single j (1 : ℕ)) i = if i ∈ S then 1 else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, ih]
    by_cases hia : i = a <;> [(subst hia; simp [ha]); simp [hia]]

/-- A Boolean function $f \in B_n$ is affine if and only if there exist $\omega \in \mathbb{F}_2^n$
and $c \in \mathbb{F}_2$ such that $f(x) = \omega \cdot x + c$ for all $x \in \mathbb{F}_2^n$. -/
theorem isAffineBoolFun_iff_exists_dotProduct_add_const {n : ℕ} (f : BoolFun n) :
    IsAffineBoolFun f ↔
      ∃ (ω : Fin n → ZMod 2) (c : ZMod 2), ∀ x, f x = dotProduct ω x + c := by
  constructor
  · intro hf
    rw [isAffineBoolFun_iff, BooleanFunction.algebraicDegree_def] at hf
    refine ⟨fun i ↦ BooleanFunction.anfCoeff f {i}, BooleanFunction.anfCoeff f ∅, fun x ↦ ?_⟩
    rw [← BooleanFunction.eval_anfPoly f x, BooleanFunction.anfPoly_def, map_sum]
    simp only [map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
    have hsplit : (∑ S : Finset (Fin n), BooleanFunction.anfCoeff f S * ∏ i ∈ S, x i) =
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ 1),
          BooleanFunction.anfCoeff f S * ∏ i ∈ S, x i) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun S : Finset (Fin n) ↦ S.card ≤ 1)]
      have hzero : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ ¬ S.card ≤ 1),
          BooleanFunction.anfCoeff f S * ∏ i ∈ S, x i) = 0 := by
        refine Finset.sum_eq_zero fun S hS ↦ ?_
        have hlt : (BooleanFunction.anfPoly f).totalDegree < S.card := by
          have := (Finset.mem_filter.mp hS).2; omega
        have hc0 : BooleanFunction.anfCoeff f S = 0 := by
          by_contra hne
          have hmem : (∑ i ∈ S, Finsupp.single i (1 : ℕ)) ∈
              (BooleanFunction.anfPoly f).support := by
            rw [MvPolynomial.mem_support_iff, BooleanFunction.anfPoly_def, MvPolynomial.coeff_sum]
            simp_rw [prod_X_eq_monomial_finset, MvPolynomial.C_mul_monomial,
              MvPolynomial.coeff_monomial, mul_one]
            rw [Finset.sum_eq_single S (fun T _ hTS ↦ by
              rw [ite_eq_right]
              intro heq
              apply hTS
              ext i
              have hi := DFunLike.congr_fun heq i
              rw [sum_single_apply, sum_single_apply] at hi
              by_cases hiT : i ∈ T <;> by_cases hiS : i ∈ S <;> simp [hiT, hiS] at hi ⊢)
              (fun hS ↦ False.elim (hS (Finset.mem_univ S)))]
            simpa using hne
          have hle := MvPolynomial.le_totalDegree hmem
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hle
          simp only [sum_single_apply, ← Finset.card_filter,
            Finset.filter_mem_eq_inter, Finset.univ_inter] at hle
          omega
        rw [hc0, zero_mul]
      rw [hzero, add_zero]
    rw [hsplit]
    have hunion : Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ 1) =
        insert (∅ : Finset (Fin n))
          (Finset.univ.image fun i : Fin n ↦ ({i} : Finset (Fin n))) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_image]
      constructor
      · intro hle
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
        · exact Or.inl (Finset.card_eq_zero.mp h0)
        · rcases Finset.card_eq_one.mp h1 with ⟨i, rfl⟩
          exact Or.inr ⟨i, rfl⟩
      · rintro (rfl | ⟨i, rfl⟩) <;> simp
    have hnotMem : (∅ : Finset (Fin n)) ∉
        Finset.univ.image (fun i : Fin n ↦ ({i} : Finset (Fin n))) := by simp
    rw [hunion, Finset.sum_insert hnotMem, Finset.prod_empty, mul_one,
      Finset.sum_image (fun i _ j _ hij ↦ Finset.singleton_injective hij)]
    simp only [Finset.prod_singleton, dotProduct]
    rw [add_comm]
  · rintro ⟨ω, c, hωc⟩
    rw [isAffineBoolFun_iff]
    let P : MvPolynomial (Fin n) (ZMod 2) :=
      (∑ i : Fin n, MvPolynomial.C (ω i) * MvPolynomial.X i) + MvPolynomial.C c
    have heval : f = fun x : Fin n → ZMod 2 ↦ MvPolynomial.eval x P := by
      ext x; rw [hωc x]; simp [P, dotProduct]
    have hdeg : P.totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
      refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X]
    rw [heval]
    exact (BooleanFunction.algebraicDegree_eval_le_totalDegree P).trans hdeg

/-- An $n$-variable Boolean function $f \in B_n$ is quadratic (of degree at most $2$) if
$\deg(f) \le 2$. -/
def IsQuadraticBoolFun {n : ℕ} (f : BoolFun n) : Prop :=
  BooleanFunction.algebraicDegree f ≤ 2

/-- Definitional formula for `IsQuadraticBoolFun`. -/
theorem isQuadraticBoolFun_def {n : ℕ} (f : BoolFun n) :
    IsQuadraticBoolFun f = (BooleanFunction.algebraicDegree f ≤ 2) := by rfl

/-- Unfolding equivalence for `IsQuadraticBoolFun`. -/
@[simp, grind =] theorem isQuadraticBoolFun_iff {n : ℕ} (f : BoolFun n) :
    IsQuadraticBoolFun f ↔ BooleanFunction.algebraicDegree f ≤ 2 := by rfl

/-- A Boolean function $f \in B_n$ has algebraic degree at most $2$ if and only if it belongs to
the second-order Reed–Muller code $\mathrm{RM}(2, n)$. -/
theorem isQuadraticBoolFun_iff_mem_reedMullerCode {n : ℕ} (f : BoolFun n) :
    IsQuadraticBoolFun f ↔ f ∈ TauCeti.reedMullerCode (ZMod 2) 2 n := by
  simpa using (BooleanFunction.mem_reedMullerCode_iff_algebraicDegree_le (r := 2) f).symm

/-- The affine Boolean function $x \mapsto \omega \cdot x + c$ with linear coefficient vector
$\omega \in \mathbb{F}_2^n$ and constant term $c \in \mathbb{F}_2$. -/
def affineBoolFun {n : ℕ} (ω : Fin n → ZMod 2) (c : ZMod 2) : BoolFun n :=
  fun x ↦ dotProduct ω x + c

/-- Definitional formula for `affineBoolFun`. -/
theorem affineBoolFun_def {n : ℕ} (ω : Fin n → ZMod 2) (c : ZMod 2) :
    affineBoolFun ω c = fun x ↦ dotProduct ω x + c := by rfl

/-- Pointwise evaluation of `affineBoolFun`. -/
@[simp, grind =] theorem affineBoolFun_apply {n : ℕ} (ω : Fin n → ZMod 2) (c : ZMod 2)
    (x : Fin n → ZMod 2) : affineBoolFun ω c x = dotProduct ω x + c := by rfl

/-- Every `affineBoolFun ω c` is an affine Boolean function (`IsAffineBoolFun`). -/
theorem isAffineBoolFun_affineBoolFun {n : ℕ} (ω : Fin n → ZMod 2) (c : ZMod 2) :
    IsAffineBoolFun (affineBoolFun ω c) :=
  (isAffineBoolFun_iff_exists_dotProduct_add_const _).mpr ⟨ω, c, fun _ ↦ rfl⟩

/-- Concatenation $(f_1 \parallel f_2) \in B_{n + 1}$ of two $n$-variable Boolean functions
$f_1, f_2 \in B_n$, defined by
$(f_1 \parallel f_2)(x_1, \ldots, x_n, x_{n + 1}) =
(x_{n + 1} \oplus 1) f_1(x_1, \ldots, x_n) \oplus x_{n + 1} f_2(x_1, \ldots, x_n)$. -/
def concatBoolFun {n : ℕ} (f₁ f₂ : BoolFun n) (x : Fin (n + 1) → ZMod 2) : ZMod 2 :=
  (x (Fin.last n) + 1) * f₁ (x ∘ Fin.castSucc) + x (Fin.last n) * f₂ (x ∘ Fin.castSucc)

/-- Definitional formula for `concatBoolFun`. -/
theorem concatBoolFun_def {n : ℕ} (f₁ f₂ : BoolFun n) (x : Fin (n + 1) → ZMod 2) :
    concatBoolFun f₁ f₂ x =
      (x (Fin.last n) + 1) * f₁ (x ∘ Fin.castSucc) + x (Fin.last n) * f₂ (x ∘ Fin.castSucc) := by
  rfl

/-- Evaluating `concatBoolFun f₁ f₂` on `Fin.snoc x 0` yields `f₁ x`. -/
@[simp, grind =] theorem concatBoolFun_snoc_zero {n : ℕ} (f₁ f₂ : BoolFun n)
    (x : Fin n → ZMod 2) : concatBoolFun f₁ f₂ (Fin.snoc x 0) = f₁ x := by
  have hinit : (Fin.snoc x (0 : ZMod 2) ∘ Fin.castSucc) = x := by
    ext i; simp [Fin.snoc_castSucc]
  simp [concatBoolFun, hinit]

/-- Evaluating `concatBoolFun f₁ f₂` on `Fin.snoc x 1` yields `f₂ x`. -/
@[simp, grind =] theorem concatBoolFun_snoc_one {n : ℕ} (f₁ f₂ : BoolFun n)
    (x : Fin n → ZMod 2) : concatBoolFun f₁ f₂ (Fin.snoc x 1) = f₂ x := by
  have hinit : (Fin.snoc x (1 : ZMod 2) ∘ Fin.castSucc) = x := by
    ext i; simp [Fin.snoc_castSucc]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  simp [concatBoolFun, hinit, h11]

/-- Every `(n + 1)`-variable Boolean function `f` equals the concatenation of its `0`-slice and
`1`-slice along the last coordinate. -/
theorem concatBoolFun_init_zero_one {n : ℕ} (f : BoolFun (n + 1)) :
    concatBoolFun (fun y ↦ f (Fin.snoc y 0)) (fun y ↦ f (Fin.snoc y 1)) = f := by
  ext x
  have hx : x = Fin.snoc (Fin.init x) (x (Fin.last n)) := (Fin.snoc_init_self x).symm
  conv_rhs => rw [hx]
  conv_lhs => rw [hx]
  rcases zmod2_eq_zero_or_one (x (Fin.last n)) with h0 | h1
  · rw [h0, concatBoolFun_snoc_zero]
  · rw [h1, concatBoolFun_snoc_one]

/-! ### 3. Support, Hamming weight/distance, RM nonlinearity, and covering radius -/

/-- The support $\mathrm{supp}(f) = \{x \in \mathbb{F}_2^n : f(x) = 1\}$ of a Boolean function
$f \in B_n$. -/
def boolSupp {n : ℕ} (f : BoolFun n) : Finset (Fin n → ZMod 2) :=
  Finset.univ.filter (fun x ↦ f x = 1)

/-- Definitional formula for `boolSupp`. -/
theorem boolSupp_def {n : ℕ} (f : BoolFun n) :
    boolSupp f = Finset.univ.filter (fun x ↦ f x = 1) := by rfl

/-- Membership characterization for `boolSupp`. -/
@[simp, grind =] theorem mem_boolSupp_iff {n : ℕ} {f : BoolFun n} {x : Fin n → ZMod 2} :
    x ∈ boolSupp f ↔ f x = 1 := by simp [boolSupp]

/-- The cardinality of `boolSupp f` coincides with `hammingNorm f`. -/
theorem card_boolSupp_eq_hammingNorm {n : ℕ} (f : BoolFun n) :
    (boolSupp f).card = hammingNorm f := by
  rw [boolSupp_def, hammingNorm]
  congr 1; ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases zmod2_eq_zero_or_one (f x) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- The Hamming weight of any $n$-variable Boolean function is at most $2^n$. -/
theorem hammingNorm_le_two_pow {n : ℕ} (f : BoolFun n) : hammingNorm f ≤ 2 ^ n := by
  rw [← card_boolSupp_eq_hammingNorm]
  exact (Finset.card_le_univ (boolSupp f)).trans (by simp)

/-- Over $\mathbb{F}_2$, the Hamming distance $d(f, g)$ equals `hammingNorm (f + g)`. -/
theorem hammingDist_eq_hammingNorm_add {n : ℕ} (f g : BoolFun n) :
    hammingDist f g = hammingNorm (f + g) := by
  rw [hammingDist, hammingNorm]
  congr 1; ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply]
  rcases zmod2_eq_zero_or_one (f x) with hf | hf <;>
    rcases zmod2_eq_zero_or_one (g x) with hg | hg <;>
    · simp only [hf, hg]; decide

/-- The first-order Reed–Muller nonlinearity `ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f` is
at most `hammingDist f (affineBoolFun ω c)`. -/
theorem reedMullerNonlinearity_one_le_hammingDist_affineBoolFun {n : ℕ} (f : BoolFun n)
    (ω : Fin n → ZMod 2) (c : ZMod 2) :
    ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f ≤ hammingDist f (affineBoolFun ω c) := by
  rw [hammingDist_eq_hammingNorm_add]
  exact ReedMuller.reedMullerNonlinearity_le_of_mem (ZMod 2) 1 f
    ((isAffineBoolFun_iff_mem_reedMullerCode _).mp (isAffineBoolFun_affineBoolFun ω c))

/-- The first-order Reed–Muller nonlinearity of $f$ is at most the Hamming distance from $f$ to
any affine Boolean function $g \in A_n$. -/
theorem reedMullerNonlinearity_one_le_hammingDist_of_isAffineBoolFun {n : ℕ} (f : BoolFun n)
    {g : BoolFun n} (hg : IsAffineBoolFun g) :
    ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f ≤ hammingDist f g := by
  rw [hammingDist_eq_hammingNorm_add]
  exact ReedMuller.reedMullerNonlinearity_le_of_mem (ZMod 2) 1 f
    ((isAffineBoolFun_iff_mem_reedMullerCode g).mp hg)

/-- For any order $r \in \mathbb{N}$, the $r$-th order Reed–Muller nonlinearity
`ReedMuller.reedMullerNonlinearity (ZMod 2) r f` is at most `hammingDist f g` for every
$g \in B_n$ with $\deg(g) \le r$. -/
theorem reedMullerNonlinearity_le_hammingDist_of_algebraicDegree_le {n r : ℕ} (f : BoolFun n)
    {g : BoolFun n} (hg : BooleanFunction.algebraicDegree g ≤ r) :
    ReedMuller.reedMullerNonlinearity (ZMod 2) (r : ℤ) f ≤ hammingDist f g := by
  rw [hammingDist_eq_hammingNorm_add]
  exact ReedMuller.reedMullerNonlinearity_le_of_mem (ZMod 2) (r : ℤ) f
    ((BooleanFunction.mem_reedMullerCode_iff_algebraicDegree_le g).mpr hg)

/-- For any order $r \in \mathbb{N}$ and $f \in B_n$, there exists $g \in B_n$ with $\deg(g) \le r$
attaining $d(f, g) = d(f, \mathrm{RM}(r, n))$. -/
theorem exists_algebraicDegree_le_hammingDist_eq_reedMullerNonlinearity {n r : ℕ} (f : BoolFun n) :
    ∃ g : BoolFun n, BooleanFunction.algebraicDegree g ≤ r ∧
      hammingDist f g = ReedMuller.reedMullerNonlinearity (ZMod 2) (r : ℤ) f := by
  obtain ⟨q, hq, hnorm⟩ := ReedMuller.exists_mem_reedMullerCode_hammingNorm_eq (ZMod 2) (r : ℤ) f
  refine ⟨q, (BooleanFunction.mem_reedMullerCode_iff_algebraicDegree_le q).mp hq, ?_⟩
  rw [hammingDist_eq_hammingNorm_add, hnorm]

/-- For every order $r \in \mathbb{N}$ and $f \in B_n$, the $r$-th order Reed–Muller nonlinearity
equals $\min_{\deg(g) \le r} d(f, g)$ (Section 2, line 82). -/
theorem reedMullerNonlinearity_eq_inf_algebraicDegree_le {n r : ℕ} (f : BoolFun n) :
    ReedMuller.reedMullerNonlinearity (ZMod 2) (r : ℤ) f =
      Finset.inf'
        (Finset.univ.filter (fun g : BoolFun n ↦ BooleanFunction.algebraicDegree g ≤ r))
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
        (fun g ↦ hammingDist f g) := by
  refine le_antisymm ?_ ?_
  · exact Finset.le_inf' _ _ fun g hg ↦
      reedMullerNonlinearity_le_hammingDist_of_algebraicDegree_le f (Finset.mem_filter.mp hg).2
  · obtain ⟨g, hg, hdist⟩ := exists_algebraicDegree_le_hammingDist_eq_reedMullerNonlinearity f
    rw [← hdist]
    exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg⟩)

/-- For every $f \in B_n$, there exists an affine Boolean function $g \in A_n$ achieving
$d(f, g) = \mathrm{nl}(f)$. -/
theorem exists_isAffineBoolFun_hammingDist_eq_reedMullerNonlinearity_one {n : ℕ} (f : BoolFun n) :
    ∃ g : BoolFun n, IsAffineBoolFun g ∧
      hammingDist f g = ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f :=
  exists_algebraicDegree_le_hammingDist_eq_reedMullerNonlinearity (r := 1) f

/-- The first-order Reed–Muller nonlinearity equals the minimum Hamming distance from $f$ to all
affine functions `affineBoolFun ω c`. -/
theorem reedMullerNonlinearity_one_eq_inf_affineBoolFun {n : ℕ} (f : BoolFun n) :
    ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f =
      Finset.inf' Finset.univ Finset.univ_nonempty
        (fun p : (Fin n → ZMod 2) × ZMod 2 ↦ hammingDist f (affineBoolFun p.1 p.2)) := by
  refine le_antisymm ?_ ?_
  · exact Finset.le_inf' _ _ fun p _ ↦
      reedMullerNonlinearity_one_le_hammingDist_affineBoolFun f p.1 p.2
  · obtain ⟨g, hg, hdist⟩ := exists_isAffineBoolFun_hammingDist_eq_reedMullerNonlinearity_one f
    obtain ⟨ω, c, hωc⟩ := (isAffineBoolFun_iff_exists_dotProduct_add_const g).mp hg
    rw [← hdist, show g = affineBoolFun ω c from funext hωc]
    exact Finset.inf'_le _ (Finset.mem_univ (ω, c))

/-- For any order $r \in \mathbb{Z}$, the covering radius of $\mathrm{RM}(r, n)$ equals
$\max_{f \in B_n} d(f, \mathrm{RM}(r, n))$ (Section 2, lines 80–82). -/
theorem reedMullerCoveringRadius_eq_max_reedMullerNonlinearity (r : ℤ) (n : ℕ) :
    ReedMuller.reedMullerCoveringRadius (ZMod 2) r n =
      Finset.sup' Finset.univ Finset.univ_nonempty
        (fun f : BoolFun n ↦ ReedMuller.reedMullerNonlinearity (ZMod 2) r f) := by
  rw [ReedMuller.reedMullerCoveringRadius_def]
  refine le_antisymm (Finset.max'_le _ _ _ ?_) (Finset.sup'_le _ _ ?_)
  · rintro m hm
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.le_sup' (fun g : BoolFun n ↦ ReedMuller.reedMullerNonlinearity (ZMod 2) r g)
      (Finset.mem_univ f)
  · intro f _
    exact Finset.le_max' _ _
      (Finset.mem_image_of_mem _ (Finset.mem_univ f))

/-- The covering radius of $\mathrm{RM}(1, n)$ equals the maximum nonlinearity
$\max_{f \in B_n} \mathrm{nl}(f)$ of $n$-variable Boolean functions. -/
theorem reedMullerCoveringRadius_one_eq_max_reedMullerNonlinearity (n : ℕ) :
    ReedMuller.reedMullerCoveringRadius (ZMod 2) 1 n =
      Finset.sup' Finset.univ Finset.univ_nonempty
        (fun f : BoolFun n ↦ ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f) :=
  reedMullerCoveringRadius_eq_max_reedMullerNonlinearity 1 n

/-- Bridge between `ReedMuller.reedMullerCoveringRadius` and canonical `TauCeti.coveringRadius`
of `TauCeti.reedMullerCode (ZMod 2) r n`. -/
theorem reedMullerCoveringRadius_eq_tauCeti_coveringRadius (r : ℤ) (n : ℕ) :
    ReedMuller.reedMullerCoveringRadius (ZMod 2) r n =
      TauCeti.coveringRadius (TauCeti.reedMullerCode (ZMod 2) r n : Set (BoolFun n)) :=
  ReedMuller.reedMullerCoveringRadius_eq_coveringRadius (ZMod 2) r n

private lemma exists_mem_reedMullerCode_ne_zero_hammingNorm_eq {r m : ℕ} (hrm : r ≤ m) :
    ∃ f : BoolFun m, f ∈ TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m ∧ f ≠ 0 ∧
      hammingNorm f = 2 ^ (m - r) := by
  let f : BoolFun m := fun x ↦ ∏ i : Fin r, x ⟨i.1, Nat.lt_of_lt_of_le i.2 hrm⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [BooleanFunction.mem_reedMullerCode_iff_algebraicDegree_le]
    let P : MvPolynomial (Fin m) (ZMod 2) :=
      ∏ i : Fin r, MvPolynomial.X ⟨i.1, Nat.lt_of_lt_of_le i.2 hrm⟩
    have heval : f = fun x : Fin m → ZMod 2 ↦ MvPolynomial.eval x P := by
      ext x; simp [f, P]
    have hdeg_s : ∀ s : Finset (Fin r),
        (∏ i ∈ s, (MvPolynomial.X ⟨i.1, Nat.lt_of_lt_of_le i.2 hrm⟩ :
          MvPolynomial (Fin m) (ZMod 2))).totalDegree ≤ s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_X]
        omega
    have hPdeg : P.totalDegree ≤ r := by
      simpa [P] using hdeg_s Finset.univ
    rw [heval]
    exact (BooleanFunction.algebraicDegree_eval_le_totalDegree P).trans hPdeg
  · intro h0
    have h1 := congrFun h0 (fun _ ↦ 1)
    simp [f] at h1
  · rw [← card_boolSupp_eq_hammingNorm, boolSupp_def]
    have hiff : ∀ x : Fin m → ZMod 2,
        f x = 1 ↔ ∀ i : Fin r, x ⟨i.1, Nat.lt_of_lt_of_le i.2 hrm⟩ = 1 := by
      intro x
      constructor
      · intro hx i
        by_contra hne
        have h0 : x ⟨i.1, Nat.lt_of_lt_of_le i.2 hrm⟩ = 0 := by
          rcases zmod2_eq_zero_or_one (x ⟨i.1, Nat.lt_of_lt_of_le i.2 hrm⟩) with h0 | h1
          · exact h0
          · exact absurd h1 hne
        have hprod0 : f x = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
        rw [hprod0] at hx
        exact zero_ne_one hx
      · intro hx
        simp [f, hx]
    have hfilt :
        Finset.univ.filter (fun x : Fin m → ZMod 2 ↦ f x = 1) =
          Finset.univ.filter
            (fun x : Fin m → ZMod 2 ↦ ∀ i : Fin r, x ⟨i.1, Nat.lt_of_lt_of_le i.2 hrm⟩ = 1) := by
      ext x; simp [hiff]
    rw [hfilt, ← Fintype.card_subtype]
    let e : (Fin (m - r) → ZMod 2) ≃
        {x : Fin m → ZMod 2 // ∀ i : Fin r, x ⟨i.1, Nat.lt_of_lt_of_le i.2 hrm⟩ = 1} :=
      { toFun := fun y ↦
          ⟨fun k ↦ if hk : k.1 < r then 1 else y ⟨k.1 - r, by have := k.2; omega⟩,
            fun i ↦ by simp [i.2]⟩
        invFun := fun x j ↦ x.1 ⟨r + j.1, by have := j.2; omega⟩
        left_inv := fun y ↦ by
          ext j; dsimp
          split_ifs with h
          · omega
          · exact congrArg y (Fin.ext (by dsimp; omega))
        right_inv := fun x ↦ by
          ext k; dsimp
          split_ifs with hk
          · exact (x.2 ⟨k.1, hk⟩).symm
          · exact congrArg x.1 (Fin.ext (by dsimp; omega)) }
    rw [Fintype.card_congr e.symm]
    simp

/-- For $r \le m$, the binary Reed–Muller code $\mathrm{RM}(r, m)$ has minimum Hamming distance
$2^{m - r}$ (Section 2, line 84). -/
theorem hammingMinDist_reedMullerCode_eq {r m : ℕ} (hrm : r ≤ m) :
    Set.hammingMinDist (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m : Set (BoolFun m)) =
      2 ^ (m - r) := by
  obtain ⟨f, hf_mem, hf_ne, hf_norm⟩ := exists_mem_reedMullerCode_ne_zero_hammingNorm_eq hrm
  have h0_mem : (0 : BoolFun m) ∈ TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m :=
    (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m).zero_mem
  have hdist_f : hammingDist f 0 = 2 ^ (m - r) := by
    rw [hammingDist_eq_hammingNorm_add, add_zero, hf_norm]
  rw [Set.hammingMinDist_def]
  refine le_antisymm ?_ ?_
  · refine Nat.sInf_le ?_
    exact ⟨f, hf_mem, 0, h0_mem, hf_ne, hdist_f⟩
  · refine le_csInf ⟨2 ^ (m - r), f, hf_mem, 0, h0_mem, hf_ne, hdist_f⟩ ?_
    rintro d ⟨x, hx, y, hy, hxy, rfl⟩
    have hsub_mem : x - y ∈ TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m :=
      (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m).sub_mem hx hy
    have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hdeg : BooleanFunction.algebraicDegree (x - y) ≤ r :=
      (BooleanFunction.mem_reedMullerCode_iff_algebraicDegree_le _).mp hsub_mem
    have hle := BooleanFunction.two_pow_sub_le_hammingNorm_of_algebraicDegree_le hrm hdeg hsub_ne
    have hdist_eq : hammingDist x y = hammingNorm (x - y) := by
      rw [hammingDist_eq_hammingNorm_add]
      congr 1; ext i; simp only [Pi.add_apply, Pi.sub_apply]
      rcases zmod2_eq_zero_or_one (x i) with hxi | hxi <;>
        rcases zmod2_eq_zero_or_one (y i) with hyi | hyi <;>
        · simp only [hxi, hyi]; decide
    rw [hdist_eq]
    exact hle

/-- Equivalence characterizing `InformationTheory.relativeCoveringRadius` of $\mathrm{RM}(1, n)$
inside any nonempty set $S \subseteq B_n$ in terms of `ReedMuller.reedMullerNonlinearity`. -/
theorem relativeCoveringRadius_reedMullerCode_one_eq_iff {n : ℕ} {S : Set (BoolFun n)}
    (hS : S.Nonempty) {m : ℕ} :
    InformationTheory.relativeCoveringRadius
        (TauCeti.reedMullerCode (ZMod 2) 1 n : Set (BoolFun n)) S = m ↔
      (∀ f ∈ S, ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f ≤ m) ∧
        ∃ f ∈ S, ReedMuller.reedMullerNonlinearity (ZMod 2) 1 f = m := by
  simpa only [← ReedMuller.reedMullerNonlinearity_eq_hammingDistInf (ZMod 2) 1] using
    InformationTheory.relativeCoveringRadius_eq_iff
      (C := (TauCeti.reedMullerCode (ZMod 2) 1 n : Set (BoolFun n))) hS (m := m)

end Papers.arxiv_2610_17897
