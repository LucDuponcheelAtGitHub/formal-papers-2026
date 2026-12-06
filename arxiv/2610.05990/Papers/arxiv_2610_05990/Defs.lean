module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Goldbring, "Computable presentations
   of reduced group C*-algebras of groups with the rapid decay property", arXiv:2610.05990,
   https://arxiv.org/abs/2610.05990v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Category.StarAlgCat.Adjunction
public import PaperLib.Analysis.KasparovAssembly.GroupCStar
public import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
public import PaperLib.Computability.EffectiveAlgebra.Presentation
public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric
public import Mathlib.Computability.PartrecCode
public import Mathlib.GroupTheory.Finiteness
public import TauCeti.NumberTheory.NumberField.Quadratic.ComplexEmbedding

import TauCeti.Computability.RE

/-!
# Computable Group Presentations, Gaussian Rationals, and Formal Combinations

Foundational computability and algebraic definitions for reduced group $C^*$-algebras $C^*_r(G)$
(`RD.tex`, `arXiv:2610.05990v1`, lines 148–205):

1. **Gaussian rationals $\mathbb{Q}(i)$**: `GaussianRat`, canonical complex embedding
   `gaussianRatToComplex`, rational norm-squared `gaussianRatNormSq`, scoped `Primcodable` /
   `Denumerable` / `IsComputableRing` instances, and density in $\mathbb{C}$.
2. **Formal combinations $\mathbb{Q}(i)[S^*]$**: `FormalComb`, word evaluation `evalWord`,
   group-algebra evaluation `evalFormalComb`, formal algebraic operations, and their computability.
3. **Word problem and computable reduced norm**: `HasSolvableWordProblemOn`,
   `HasComputableReducedNormOn`, intrinsic group predicates `HasSolvableWordProblem` and
   `HasComputableReducedNorm`, invariance across finite symmetric generating valuations, and the
   `PresentedGroup` equivalence `hasSolvableWordProblem_presentedGroup_iff`.

## Main declarations

- `Papers.arxiv_2610_05990.GaussianRat`, `gaussianRatToComplex`, `gaussianRatNormSq`,
  `exists_gaussianRat_norm_sub_lt`.
- `Papers.arxiv_2610_05990.FormalComb`, `evalWord`, `evalFormalComb`, `oneFormalComb`,
  `ratFormalComb`, `addFormalComb`, `negFormalComb`, `subFormalComb`, `mulFormalComb`,
  `starFormalComb`, `substFormalComb`.
- `Papers.arxiv_2610_05990.HasSolvableWordProblemOn`, `HasComputableReducedNormOn`,
  `hasComputableReducedNormOn_iff_Ioo`, `hasComputableReducedNormOn_iff_partrec`,
  `computable_of_finite`, `hasSolvableWordProblemOn_iff_of_isSymmetricGeneratingSet`,
  `hasComputableReducedNormOn_iff_of_isSymmetricGeneratingSet`, `HasSolvableWordProblem`,
  `HasComputableReducedNorm`, `hasSolvableWordProblem_presentedGroup_iff`.

## Source correspondence

- `RD.tex` (`arXiv:2610.05990v1`, lines 148–205).

## Formalization Notes

None.
-/

public section

open scoped ENNReal GroupStarAlgebra Pointwise Topology

namespace Papers.arxiv_2610_05990

open Computability

/-! ### 1. Gaussian Rationals $\mathbb{Q}(i)$ -/

section GaussianRationals

/-- The Gaussian rationals $\mathbb{Q}(i)$ modeled as `QuadraticAlgebra ℚ (-1) 0`. -/
abbrev GaussianRat : Type := QuadraticAlgebra ℚ (-1) 0

/-- Canonical $\mathbb{Q}$-algebra embedding $\mathbb{Q}(i) \to \mathbb{C}$. -/
noncomputable def gaussianRatToComplex : GaussianRat →ₐ[ℚ] ℂ :=
  QuadraticAlgebra.complexEmbedding (by norm_num : (-1 : ℚ) ≤ 0)

/-- Definitional unfolding of `gaussianRatToComplex`. -/
theorem gaussianRatToComplex_def :
    gaussianRatToComplex = QuadraticAlgebra.complexEmbedding (by norm_num : (-1 : ℚ) ≤ 0) := by
  rw [gaussianRatToComplex]

/-- Explicit real-and-imaginary evaluation of `gaussianRatToComplex`. -/
theorem gaussianRatToComplex_apply (c : GaussianRat) :
    gaussianRatToComplex c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := by
  rw [gaussianRatToComplex_def, QuadraticAlgebra.complexEmbedding_apply]
  have hsqrt : Real.sqrt (-((-1 : ℚ) : ℝ)) = 1 := by norm_num
  rw [hsqrt, Complex.ofReal_one, one_mul]

@[simp, grind =] theorem re_gaussianRatToComplex (c : GaussianRat) :
    (gaussianRatToComplex c).re = (c.re : ℝ) := by rw [gaussianRatToComplex_apply]; simp

@[simp, grind =] theorem im_gaussianRatToComplex (c : GaussianRat) :
    (gaussianRatToComplex c).im = (c.im : ℝ) := by rw [gaussianRatToComplex_apply]; simp

/-- Injectivity of `gaussianRatToComplex : GaussianRat →ₐ[ℚ] ℂ`. -/
theorem gaussianRatToComplex_injective : Function.Injective gaussianRatToComplex := fun c d hcd ↦
  QuadraticAlgebra.ext
    (Rat.cast_injective (by simpa only [re_gaussianRatToComplex] using congrArg Complex.re hcd))
    (Rat.cast_injective (by simpa only [im_gaussianRatToComplex] using congrArg Complex.im hcd))

@[simp, grind =] theorem gaussianRatToComplex_star (c : GaussianRat) :
    gaussianRatToComplex (star c) = star (gaussianRatToComplex c) := by
  rw [gaussianRatToComplex_def, QuadraticAlgebra.complexEmbedding_star]; rfl

/-- Rational squared modulus $|a + bi|^2 = a^2 + b^2$ on `GaussianRat`. -/
def gaussianRatNormSq (c : GaussianRat) : ℚ := c.re ^ 2 + c.im ^ 2

/-- Definitional unfolding of `gaussianRatNormSq`. -/
theorem gaussianRatNormSq_def (c : GaussianRat) :
    gaussianRatNormSq c = c.re ^ 2 + c.im ^ 2 := by
  rw [gaussianRatNormSq]

/-- Nonnegativity of `gaussianRatNormSq`. -/
theorem gaussianRatNormSq_nonneg (c : GaussianRat) : 0 ≤ gaussianRatNormSq c := by
  rw [gaussianRatNormSq_def]; positivity

@[simp, grind =] theorem gaussianRatNormSq_eq_zero_iff (c : GaussianRat) :
    gaussianRatNormSq c = 0 ↔ c = 0 := by
  rw [gaussianRatNormSq_def, QuadraticAlgebra.ext_iff, QuadraticAlgebra.re_zero,
    QuadraticAlgebra.im_zero]
  exact ⟨fun h ↦ ⟨by nlinarith [sq_nonneg c.re, sq_nonneg c.im],
      by nlinarith [sq_nonneg c.re, sq_nonneg c.im]⟩, fun ⟨h1, h2⟩ ↦ by simp [h1, h2]⟩

/-- Real cast of `c.re ^ 2 + c.im ^ 2` equals `‖gaussianRatToComplex c‖ ^ 2`. -/
theorem norm_sq_gaussianRatToComplex (c : GaussianRat) :
    ‖gaussianRatToComplex c‖ ^ 2 = ((c.re ^ 2 + c.im ^ 2 : ℚ) : ℝ) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, re_gaussianRatToComplex,
    im_gaussianRatToComplex]; push_cast; ring

/-- Real cast of `gaussianRatNormSq c` equals `‖gaussianRatToComplex c‖ ^ 2`. -/
theorem cast_gaussianRatNormSq (c : GaussianRat) :
    (gaussianRatNormSq c : ℝ) = ‖gaussianRatToComplex c‖ ^ 2 :=
  (norm_sq_gaussianRatToComplex c).symm

/-- Canonical `Primcodable` instance on `GaussianRat`. -/
scoped instance instPrimcodableGaussianRat : Primcodable GaussianRat :=
  Primcodable.ofEquiv (ℚ × ℚ) (QuadraticAlgebra.equivProd (-1 : ℚ) 0)

/-- Canonical `Denumerable` instance on `GaussianRat`. -/
noncomputable scoped instance instDenumerableGaussianRat : Denumerable GaussianRat :=
  Denumerable.ofEquiv (ℚ × ℚ) (QuadraticAlgebra.equivProd (-1 : ℚ) 0)

/-- Computability of the real part projection on `GaussianRat`. -/
theorem computable_gaussianRat_re : Computable (QuadraticAlgebra.re : GaussianRat → ℚ) :=
  (Computable.fst.comp
    (Primrec.of_equiv (e := QuadraticAlgebra.equivProd (-1 : ℚ) 0)).to_comp).of_eq fun _ ↦ rfl

/-- Computability of the imaginary part projection on `GaussianRat`. -/
theorem computable_gaussianRat_im : Computable (QuadraticAlgebra.im : GaussianRat → ℚ) :=
  (Computable.snd.comp
    (Primrec.of_equiv (e := QuadraticAlgebra.equivProd (-1 : ℚ) 0)).to_comp).of_eq fun _ ↦ rfl

/-- Computability of `QuadraticAlgebra.mk` on `GaussianRat`. -/
theorem computable_gaussianRat_mk : Computable₂ (QuadraticAlgebra.mk : ℚ → ℚ → GaussianRat) :=
  Computable₂.mk <| ((Primrec.of_equiv_symm
    (e := QuadraticAlgebra.equivProd (-1 : ℚ) 0)).to_comp).of_eq fun _ ↦ rfl

/-- Computability of `algebraMap ℚ GaussianRat`. -/
theorem computable_gaussianRat_algebraMap : Computable (algebraMap ℚ GaussianRat) :=
  (computable_gaussianRat_mk.comp Computable.id (Computable.const (0 : ℚ))).of_eq fun q ↦ by
    ext <;> simp

/-- `GaussianRat` is a computable ring. -/
scoped instance instIsComputableRingGaussianRat : IsComputableRing GaussianRat := by
  refine isComputableRing_iff.mpr ⟨?_, ?_, ?_⟩
  · exact Computable₂.mk <| computable_gaussianRat_mk.comp
      (computable_rat_add.comp (computable_gaussianRat_re.comp (Computable.fst (α := GaussianRat)))
        (computable_gaussianRat_re.comp (Computable.snd (α := GaussianRat))))
      (computable_rat_add.comp (computable_gaussianRat_im.comp (Computable.fst (α := GaussianRat)))
        (computable_gaussianRat_im.comp (Computable.snd (α := GaussianRat))))
  · exact computable_gaussianRat_mk.comp (computable_rat_neg.comp computable_gaussianRat_re)
      (computable_rat_neg.comp computable_gaussianRat_im)
  · let f1 : GaussianRat × GaussianRat → GaussianRat := Prod.fst
    let f2 : GaussianRat × GaussianRat → GaussianRat := Prod.snd
    have hre1 := computable_gaussianRat_re.comp (Computable.fst : Computable f1)
    have hre2 := computable_gaussianRat_re.comp (Computable.snd : Computable f2)
    have him1 := computable_gaussianRat_im.comp (Computable.fst : Computable f1)
    have him2 := computable_gaussianRat_im.comp (Computable.snd : Computable f2)
    refine Computable₂.mk <| (computable_gaussianRat_mk.comp
      (computable_rat_sub.comp (computable_rat_mul.comp hre1 hre2)
        (computable_rat_mul.comp him1 him2))
      (computable_rat_add.comp (computable_rat_mul.comp hre1 him2)
        (computable_rat_mul.comp him1 hre2))).of_eq fun ⟨a, b⟩ ↦ ?_
    ext
    · simp; ring
    · simp

/-- Computability of conjugation `star : GaussianRat → GaussianRat`. -/
theorem computable_gaussianRat_star : Computable (star : GaussianRat → GaussianRat) :=
  (computable_gaussianRat_mk.comp computable_gaussianRat_re
    (computable_rat_neg.comp computable_gaussianRat_im)).of_eq fun c ↦ by ext <;> simp

/-- Computability of `gaussianRatNormSq`. -/
theorem computable_gaussianRatNormSq : Computable gaussianRatNormSq :=
  (computable_rat_add.comp
    (computable_rat_mul.comp computable_gaussianRat_re computable_gaussianRat_re)
    (computable_rat_mul.comp computable_gaussianRat_im computable_gaussianRat_im)).of_eq
    fun c ↦ by rw [gaussianRatNormSq_def, sq, sq]

/-- Density of `GaussianRat` inside `ℂ` under `gaussianRatToComplex`. -/
theorem exists_gaussianRat_norm_sub_lt (z : ℂ) {η : ℝ} (hη : 0 < η) :
    ∃ c : GaussianRat, ‖z - gaussianRatToComplex c‖ < η := by
  obtain ⟨x, _, _⟩ := exists_rat_btwn (show z.re - η / 2 < z.re + η / 2 by linarith)
  obtain ⟨y, _, _⟩ := exists_rat_btwn (show z.im - η / 2 < z.im + η / 2 by linarith)
  refine ⟨⟨x, y⟩, ?_⟩
  have hre : |z.re - (x : ℝ)| < η / 2 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have him : |z.im - (y : ℝ)| < η / 2 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have htri := Complex.norm_le_abs_re_add_abs_im (z - gaussianRatToComplex ⟨x, y⟩)
  simp only [Complex.sub_re, Complex.sub_im, re_gaussianRatToComplex,
    im_gaussianRatToComplex] at htri
  linarith

end GaussianRationals

/-! ### 2. Formal $\mathbb{Q}(i)$-Word Combinations $\mathbb{Q}(i)[S^*]$ -/

section FormalCombinations

/-- Formal $\mathbb{Q}(i)$-linear combinations of words over an alphabet $S$. -/
abbrev FormalComb (S : Type*) : Type _ := List (GaussianRat × List S)

/-- Evaluation of a word `w : List S` in a monoid `G` along `val : S → G`. -/
def evalWord {S G : Type*} [Monoid G] (val : S → G) (w : List S) : G := (w.map val).prod

/-- Definitional unfolding of `evalWord`. -/
theorem evalWord_def {S G : Type*} [Monoid G] (val : S → G) (w : List S) :
    evalWord val w = (w.map val).prod := by rw [evalWord]

@[simp, grind =] theorem evalWord_nil {S G : Type*} [Monoid G] (val : S → G) :
    evalWord val ([] : List S) = 1 := by simp [evalWord_def]

/-- Evaluation of a singleton word `[s]` along `val`. -/
@[grind =] theorem evalWord_singleton {S G : Type*} [Monoid G] (val : S → G) (s : S) :
    evalWord val [s] = val s := by simp [evalWord_def]

@[simp, grind =] theorem evalWord_cons {S G : Type*} [Monoid G] (val : S → G) (s : S)
    (w : List S) : evalWord val (s :: w) = val s * evalWord val w := by simp [evalWord_def]

@[simp, grind =] theorem evalWord_append {S G : Type*} [Monoid G] (val : S → G) (u v : List S) :
    evalWord val (u ++ v) = evalWord val u * evalWord val v := by simp [evalWord_def]

/-- Word evaluation commutes with `List.flatMap`. -/
theorem evalWord_flatMap {S₁ S₂ G : Type*} [Monoid G] (val : S₂ → G) (f : S₁ → List S₂)
    (w : List S₁) : evalWord val (w.flatMap f) = evalWord (fun s ↦ evalWord val (f s)) w := by
  induction w with | nil => simp | cons _ _ ih => simp [ih]

/-- Monoid homomorphisms commute with `evalWord`. -/
theorem map_evalWord {S G H : Type*} [Monoid G] [Monoid H] (φ : G →* H) (val : S → G)
    (w : List S) : φ (evalWord val w) = evalWord (φ ∘ val) w := by
  rw [evalWord_def, evalWord_def, map_list_prod, List.map_map]

/-- Evaluation of `x : FormalComb S` in `MonoidAlgebra ℂ G` along `val : S → G`. -/
noncomputable def evalFormalComb {S G : Type*} [Group G] (val : S → G)
    (x : FormalComb S) : MonoidAlgebra ℂ G :=
  (x.map fun p ↦ MonoidAlgebra.single (evalWord val p.2) (gaussianRatToComplex p.1)).sum

/-- Definitional unfolding of `evalFormalComb`. -/
theorem evalFormalComb_def {S G : Type*} [Group G] (val : S → G) (x : FormalComb S) :
    evalFormalComb val x = (x.map fun p ↦
      MonoidAlgebra.single (evalWord val p.2) (gaussianRatToComplex p.1)).sum := by
  rw [evalFormalComb]

@[simp, grind =] theorem evalFormalComb_nil {S G : Type*} [Group G] (val : S → G) :
    evalFormalComb val ([] : FormalComb S) = 0 := by simp [evalFormalComb_def]

@[simp, grind =] theorem evalFormalComb_cons {S G : Type*} [Group G] (val : S → G)
    (c : GaussianRat) (w : List S) (x : FormalComb S) : evalFormalComb val ((c, w) :: x) =
      MonoidAlgebra.single (evalWord val w) (gaussianRatToComplex c) + evalFormalComb val x := by
  simp [evalFormalComb_def]

@[simp, grind =] theorem evalFormalComb_append {S G : Type*} [Group G] (val : S → G)
    (x y : FormalComb S) :
    evalFormalComb val (x ++ y) = evalFormalComb val x + evalFormalComb val y := by
  simp [evalFormalComb_def]

/-- `MonoidAlgebra.mapDomain φ` commutes with `evalFormalComb`. -/
theorem mapDomain_evalFormalComb {S G H : Type*} [Group G] [Group H] (φ : G →* H)
    (val : S → G) (x : FormalComb S) :
    MonoidAlgebra.mapDomain φ (evalFormalComb val x) = evalFormalComb (φ ∘ val) x := by
  induction x with
  | nil => simp
  | cons p x ih =>
    rw [evalFormalComb_cons, MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_single,
      map_evalWord, ih, evalFormalComb_cons]

/-- Formal multiplicative unit `1` in `FormalComb S`. -/
def oneFormalComb {S : Type*} : FormalComb S := [(1, [])]

/-- Definitional unfolding of `oneFormalComb`. -/
theorem oneFormalComb_def {S : Type*} : (oneFormalComb : FormalComb S) = [(1, [])] := by
  rw [oneFormalComb]

@[simp, grind =] theorem evalFormalComb_oneFormalComb {S G : Type*} [Group G] (val : S → G) :
    evalFormalComb val (oneFormalComb : FormalComb S) = 1 := by
  simp [oneFormalComb_def, MonoidAlgebra.one_def]

/-- Formal scalar element `c • 1` in `FormalComb S`. -/
def ratFormalComb {S : Type*} (c : GaussianRat) : FormalComb S := [(c, [])]

/-- Definitional unfolding of `ratFormalComb`. -/
theorem ratFormalComb_def {S : Type*} (c : GaussianRat) :
    (ratFormalComb c : FormalComb S) = [(c, [])] := by
  rw [ratFormalComb]

@[simp, grind =] theorem evalFormalComb_ratFormalComb {S G : Type*} [Group G] (val : S → G)
    (c : GaussianRat) : evalFormalComb val (ratFormalComb c) =
      MonoidAlgebra.single (1 : G) (gaussianRatToComplex c) := by simp [ratFormalComb_def]

/-- Computability of `ratFormalComb : GaussianRat → FormalComb S`. -/
theorem computable_ratFormalComb {S : Type*} [Primcodable S] :
    Computable (ratFormalComb : GaussianRat → FormalComb S) :=
  (Computable.list_cons.comp (Computable.id.pair (Computable.const ([] : List S)))
    (Computable.const ([] : FormalComb S))).of_eq fun _ ↦ rfl

/-- Formal addition on `FormalComb S`. -/
def addFormalComb {S : Type*} (x y : FormalComb S) : FormalComb S := x ++ y

/-- Definitional unfolding of `addFormalComb`. -/
theorem addFormalComb_def {S : Type*} (x y : FormalComb S) :
    addFormalComb x y = x ++ y := by
  rw [addFormalComb]

@[simp, grind =] theorem evalFormalComb_addFormalComb {S G : Type*} [Group G] (val : S → G)
    (x y : FormalComb S) :
    evalFormalComb val (addFormalComb x y) = evalFormalComb val x + evalFormalComb val y :=
  evalFormalComb_append val x y

/-- Computability of `addFormalComb`. -/
theorem computable_addFormalComb {S : Type*} [Primcodable S] :
    Computable₂ (addFormalComb : FormalComb S → FormalComb S → FormalComb S) :=
  Computable₂.mk <| Primrec.list_append.to_comp.of_eq fun _ ↦ rfl

/-- Formal negation on `FormalComb S`. -/
def negFormalComb {S : Type*} (x : FormalComb S) : FormalComb S :=
  x.map fun p ↦ (-p.1, p.2)

/-- Definitional unfolding of `negFormalComb`. -/
theorem negFormalComb_def {S : Type*} (x : FormalComb S) :
    negFormalComb x = x.map fun p ↦ (-p.1, p.2) := by
  rw [negFormalComb]

@[simp, grind =] theorem evalFormalComb_negFormalComb {S G : Type*} [Group G] (val : S → G)
    (x : FormalComb S) : evalFormalComb val (negFormalComb x) = -evalFormalComb val x := by
  induction x with
  | nil => simp [negFormalComb_def]
  | cons p x ih =>
    rw [negFormalComb_def, List.map_cons, evalFormalComb_cons, map_neg, MonoidAlgebra.single_neg,
      ← negFormalComb_def, ih, evalFormalComb_cons, neg_add]

/-- Computability of `negFormalComb`. -/
theorem computable_negFormalComb {S : Type*} [Primcodable S] :
    Computable (negFormalComb : FormalComb S → FormalComb S) :=
  (Computable.list_map Computable.id ((computable_neg.comp
    (Computable.fst.comp Computable.snd)).pair
      (Computable.snd.comp Computable.snd)).to₂).of_eq fun _ ↦ rfl

/-- Formal subtraction on `FormalComb S`. -/
def subFormalComb {S : Type*} (x y : FormalComb S) : FormalComb S :=
  addFormalComb x (negFormalComb y)

/-- Definitional unfolding of `subFormalComb`. -/
theorem subFormalComb_def {S : Type*} (x y : FormalComb S) :
    subFormalComb x y = addFormalComb x (negFormalComb y) := by
  rw [subFormalComb]

@[simp, grind =] theorem evalFormalComb_subFormalComb {S G : Type*} [Group G] (val : S → G)
    (x y : FormalComb S) :
    evalFormalComb val (subFormalComb x y) = evalFormalComb val x - evalFormalComb val y := by
  rw [subFormalComb_def, evalFormalComb_addFormalComb, evalFormalComb_negFormalComb,
    sub_eq_add_neg]

/-- Computability of `subFormalComb`. -/
theorem computable_subFormalComb {S : Type*} [Primcodable S] :
    Computable₂ (subFormalComb : FormalComb S → FormalComb S → FormalComb S) :=
  Computable₂.mk <| (computable_addFormalComb.comp Computable.fst
    (computable_negFormalComb.comp Computable.snd)).of_eq fun _ ↦ rfl

/-- Formal multiplication on `FormalComb S`. -/
def mulFormalComb {S : Type*} (x y : FormalComb S) : FormalComb S :=
  x.flatMap fun p ↦ y.map fun q ↦ (p.1 * q.1, p.2 ++ q.2)

/-- Definitional unfolding of `mulFormalComb`. -/
theorem mulFormalComb_def {S : Type*} (x y : FormalComb S) :
    mulFormalComb x y = x.flatMap fun p ↦ y.map fun q ↦ (p.1 * q.1, p.2 ++ q.2) := by
  rw [mulFormalComb]

private lemma evalFormalComb_mul_row {S G : Type*} [Group G] (val : S → G)
    (p : GaussianRat × List S) (y : FormalComb S) :
    evalFormalComb val (y.map fun q ↦ (p.1 * q.1, p.2 ++ q.2)) =
      MonoidAlgebra.single (evalWord val p.2) (gaussianRatToComplex p.1) *
        evalFormalComb val y := by
  induction y with
  | nil => simp
  | cons q y ihy =>
    rw [List.map_cons, evalFormalComb_cons, ihy, evalFormalComb_cons, mul_add, map_mul,
      MonoidAlgebra.single_mul_single, evalWord_append]

@[simp, grind =] theorem evalFormalComb_mulFormalComb {S G : Type*} [Group G] (val : S → G)
    (x y : FormalComb S) :
    evalFormalComb val (mulFormalComb x y) = evalFormalComb val x * evalFormalComb val y := by
  induction x with
  | nil => simp [mulFormalComb_def]
  | cons p x ih =>
    rw [mulFormalComb_def, List.flatMap_cons, evalFormalComb_append, evalFormalComb_mul_row,
      evalFormalComb_cons, add_mul, ← mulFormalComb_def, ih]

/-- Computability of `mulFormalComb`. -/
theorem computable_mulFormalComb {S : Type*} [Primcodable S] :
    Computable₂ (mulFormalComb : FormalComb S → FormalComb S → FormalComb S) := by
  have hterm : Computable fun t : (GaussianRat × List S) × (GaussianRat × List S) ↦
      (t.1.1 * t.2.1, t.1.2 ++ t.2.2) :=
    (computable₂_mul.comp (Computable.fst.comp Computable.fst)
      (Computable.fst.comp Computable.snd)).pair
      (Primrec.list_append.to_comp.comp (Computable.snd.comp Computable.fst)
        (Computable.snd.comp Computable.snd))
  have hrow : Computable₂ fun (p : (FormalComb S × FormalComb S) × (GaussianRat × List S))
      (q : GaussianRat × List S) ↦ (p.2.1 * q.1, p.2.2 ++ q.2) :=
    (hterm.comp ((Computable.snd.comp Computable.fst).pair Computable.snd)).to₂
  have hrows : Computable fun p : FormalComb S × FormalComb S ↦
      p.1.map fun t ↦ p.2.map fun q ↦ (t.1 * q.1, t.2 ++ q.2) :=
    Computable.list_map Computable.fst
      (Computable.list_map (Computable.snd.comp Computable.fst) hrow).to₂
  exact Computable₂.mk <| (Primrec.list_flatten.to_comp.comp hrows).of_eq fun _ ↦ rfl

/-- Formal `*`-involution on `FormalComb S` given a letter-inversion map `invS : S → S`. -/
def starFormalComb {S : Type*} (invS : S → S) (x : FormalComb S) : FormalComb S :=
  x.map fun p ↦ (star p.1, p.2.reverse.map invS)

/-- Definitional unfolding of `starFormalComb`. -/
theorem starFormalComb_def {S : Type*} (invS : S → S) (x : FormalComb S) :
    starFormalComb invS x = x.map fun p ↦ (star p.1, p.2.reverse.map invS) := by
  rw [starFormalComb]

/-- `starFormalComb invS` evaluates to `star` whenever `∀ s, val (invS s) = (val s)⁻¹`. -/
theorem evalFormalComb_starFormalComb {S G : Type*} [Group G] {val : S → G} {invS : S → S}
    (hinv : ∀ s, val (invS s) = (val s)⁻¹) (x : FormalComb S) :
    evalFormalComb val (starFormalComb invS x) = star (evalFormalComb val x) := by
  induction x with
  | nil => simp [starFormalComb_def]
  | cons p x ih =>
    have hword : ∀ w : List S, evalWord val (w.reverse.map invS) = (evalWord val w)⁻¹ := by
      intro w; induction w with
      | nil => simp
      | cons s w ihw =>
        simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
          evalWord_append, evalWord_cons, evalWord_nil, mul_one, ihw, hinv s, mul_inv_rev]
    rw [starFormalComb_def, List.map_cons, evalFormalComb_cons, hword p.2,
      gaussianRatToComplex_star, ← MonoidAlgebra.star_single_of_group, ← starFormalComb_def, ih,
      evalFormalComb_cons, star_add]

/-- Parameterized computability of `starFormalComb` when `invS : α → S → S` is `Computable₂`. -/
theorem computable_starFormalComb_param {α S : Type*} [Primcodable α] [Primcodable S]
    {invS : α → S → S} (hinv : Computable₂ invS) :
    Computable₂ fun (a : α) (y : FormalComb S) ↦ starFormalComb (invS a) y := by
  have hrev : Computable fun q : (α × FormalComb S) × (GaussianRat × List S) ↦
      q.2.2.reverse.map (invS q.1.1) :=
    Computable.list_map (Primrec.list_reverse.to_comp.comp (Computable.snd.comp Computable.snd))
      (hinv.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)) Computable.snd).to₂
  exact Computable₂.mk <| (Computable.list_map Computable.snd
    ((computable_gaussianRat_star.comp (Computable.fst.comp Computable.snd)).pair hrev).to₂).of_eq
    fun _ ↦ rfl

/-- Computability of `starFormalComb invS` whenever `invS : S → S` is computable. -/
theorem computable_starFormalComb {S : Type*} [Primcodable S] {invS : S → S}
    (hinv : Computable invS) : Computable (starFormalComb invS) :=
  ((computable_starFormalComb_param (α := Unit) (hinv.comp Computable.snd).to₂).comp
    (Computable.const ()) Computable.id).of_eq fun _ ↦ rfl

/-- Formal substitution along a letter-rewriting map `f : S₁ → List S₂`. -/
def substFormalComb {S₁ S₂ : Type*} (f : S₁ → List S₂) (x : FormalComb S₁) :
    FormalComb S₂ := x.map fun p ↦ (p.1, p.2.flatMap f)

/-- Definitional unfolding of `substFormalComb`. -/
theorem substFormalComb_def {S₁ S₂ : Type*} (f : S₁ → List S₂) (x : FormalComb S₁) :
    substFormalComb f x = x.map fun p ↦ (p.1, p.2.flatMap f) := by
  rw [substFormalComb]

/-- Substitution `substFormalComb f` preserves `evalFormalComb` when `evalWord val₂ (f s) =
val₁ s`. -/
theorem evalFormalComb_substFormalComb {S₁ S₂ G : Type*} [Group G] {val₁ : S₁ → G}
    {val₂ : S₂ → G} {f : S₁ → List S₂} (hf : ∀ s, evalWord val₂ (f s) = val₁ s)
    (x : FormalComb S₁) :
    evalFormalComb val₂ (substFormalComb f x) = evalFormalComb val₁ x := by
  induction x with
  | nil => simp [substFormalComb_def]
  | cons p x ih =>
    have hw : evalWord val₂ (p.2.flatMap f) = evalWord val₁ p.2 := by
      rw [evalWord_flatMap]; simp_rw [hf]
    rw [substFormalComb_def, List.map_cons, evalFormalComb_cons, hw, evalFormalComb_cons,
      ← substFormalComb_def, ih]

/-- Computability of `substFormalComb f` whenever `f` is computable. -/
theorem computable_substFormalComb {S₁ S₂ : Type*} [Primcodable S₁] [Primcodable S₂]
    {f : S₁ → List S₂} (hf : Computable f) : Computable (substFormalComb f) :=
  (Computable.list_map Computable.id
    ((Computable.fst.comp Computable.snd).pair
      (Primrec.list_flatten.to_comp.comp
        (Computable.list_map (Computable.snd.comp Computable.snd)
          (hf.comp Computable.snd).to₂))).to₂).of_eq fun _ ↦ rfl

end FormalCombinations

/-! ### 3. Solvable Word Problem, Computable Norm, and Generating-Set Invariance -/

section WordProblemAndComputableNorm

/-- Solvability of the word problem for `G` relative to `val : S → G`. -/
def HasSolvableWordProblemOn {S G : Type*} [Group G] [Primcodable S] (val : S → G) :
    Prop := ComputablePred fun w : List S ↦ evalWord val w = 1

/-- Definitional unfolding of `HasSolvableWordProblemOn`. -/
theorem hasSolvableWordProblemOn_def {S G : Type*} [Group G] [Primcodable S] (val : S → G) :
    HasSolvableWordProblemOn val = (ComputablePred fun w : List S ↦ evalWord val w = 1) := by
  rw [HasSolvableWordProblemOn]

@[simp, grind =] theorem hasSolvableWordProblemOn_iff {S G : Type*} [Group G] [Primcodable S]
    {val : S → G} :
    HasSolvableWordProblemOn val ↔ ComputablePred fun w : List S ↦ evalWord val w = 1 := by
  rw [hasSolvableWordProblemOn_def]

/-- Computability of the reduced $C^*_r(G)$-norm relative to `val : S → G`. -/
def HasComputableReducedNormOn {S G : Type*} [Group G] [Primcodable S] (val : S → G) :
    Prop := ∃ approx : FormalComb S × ℚ → ℚ × ℚ, Computable approx ∧ ∀ x ε, 0 < ε →
  (approx (x, ε)).1 ≤ (approx (x, ε)).2 ∧ (approx (x, ε)).2 - (approx (x, ε)).1 < ε ∧
  ‖PaperLib.groupAlgebraToReducedGroupCStar G (evalFormalComb val x)‖ ∈
    Set.Icc ((approx (x, ε)).1 : ℝ) ((approx (x, ε)).2 : ℝ)

/-- Definitional unfolding of `HasComputableReducedNormOn`. -/
theorem hasComputableReducedNormOn_def {S G : Type*} [Group G] [Primcodable S] (val : S → G) :
    HasComputableReducedNormOn val = (∃ approx : FormalComb S × ℚ → ℚ × ℚ, Computable approx ∧
      ∀ x ε, 0 < ε → (approx (x, ε)).1 ≤ (approx (x, ε)).2 ∧
        (approx (x, ε)).2 - (approx (x, ε)).1 < ε ∧
        ‖PaperLib.groupAlgebraToReducedGroupCStar G (evalFormalComb val x)‖ ∈
          Set.Icc ((approx (x, ε)).1 : ℝ) ((approx (x, ε)).2 : ℝ)) := by
  rw [HasComputableReducedNormOn]

@[simp, grind =] theorem hasComputableReducedNormOn_iff {S G : Type*} [Group G] [Primcodable S]
    {val : S → G} : HasComputableReducedNormOn val ↔
      ∃ approx : FormalComb S × ℚ → ℚ × ℚ, Computable approx ∧ ∀ x ε, 0 < ε →
        (approx (x, ε)).1 ≤ (approx (x, ε)).2 ∧ (approx (x, ε)).2 - (approx (x, ε)).1 < ε ∧
        ‖PaperLib.groupAlgebraToReducedGroupCStar G (evalFormalComb val x)‖ ∈
          Set.Icc ((approx (x, ε)).1 : ℝ) ((approx (x, ε)).2 : ℝ) := by
  rw [hasComputableReducedNormOn_def]

/-- Equivalence of `HasComputableReducedNormOn` with open rational intervals `Set.Ioo`. -/
theorem hasComputableReducedNormOn_iff_Ioo {S G : Type*} [Group G] [Primcodable S]
    {val : S → G} :
    HasComputableReducedNormOn val ↔
      ∃ approx : FormalComb S × ℚ → ℚ × ℚ, Computable approx ∧
        ∀ (x : FormalComb S) (ε : ℚ), 0 < ε →
          (approx (x, ε)).1 < (approx (x, ε)).2 ∧ (approx (x, ε)).2 - (approx (x, ε)).1 < ε ∧
          ‖PaperLib.groupAlgebraToReducedGroupCStar G (evalFormalComb val x)‖ ∈
            Set.Ioo ((approx (x, ε)).1 : ℝ) ((approx (x, ε)).2 : ℝ) := by
  refine ⟨fun ⟨approx, hcomp, hspec⟩ ↦ ?_, fun ⟨approx, hcomp, hspec⟩ ↦
    ⟨approx, hcomp, fun x ε hε ↦ let ⟨h1, h2, h3⟩ := hspec x ε hε; ⟨h1.le, h2, h3.1.le, h3.2.le⟩⟩⟩
  let approx' : FormalComb S × ℚ → ℚ × ℚ := fun p ↦
    let ab := approx (p.1, p.2 / 2); (ab.1 - p.2 / 4, ab.2 + p.2 / 4)
  have hab : Computable fun p : FormalComb S × ℚ ↦ approx (p.1, p.2 / 2) :=
    hcomp.comp (Computable.fst.pair (computable_rat_div.comp Computable.snd (Computable.const 2)))
  have hq : Computable fun p : FormalComb S × ℚ ↦ p.2 / 4 :=
    computable_rat_div.comp Computable.snd (Computable.const 4)
  refine ⟨approx', (computable_rat_sub.comp (Computable.fst.comp hab) hq).pair
      (computable_rat_add.comp (Computable.snd.comp hab) hq), fun x ε hε ↦ ?_⟩
  obtain ⟨hle, hlen, hlo, hhi⟩ := hspec x (ε / 2) (by positivity)
  have hε_real : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  refine ⟨by dsimp only [approx']; linarith, by dsimp only [approx']; linarith, ?_, ?_⟩ <;>
    · dsimp only [approx']; push_cast; linarith

/-- Equivalence of `HasComputableReducedNormOn` with `Partrec` algorithms halting on `0 < ε`. -/
theorem hasComputableReducedNormOn_iff_partrec {S G : Type*} [Group G] [Primcodable S]
    {val : S → G} :
    HasComputableReducedNormOn val ↔
      ∃ approx : FormalComb S × ℚ →. ℚ × ℚ, Partrec approx ∧
        ∀ (x : FormalComb S) (ε : ℚ), 0 < ε →
          ∃ ab ∈ approx (x, ε), ab.1 ≤ ab.2 ∧ ab.2 - ab.1 < ε ∧
            ‖PaperLib.groupAlgebraToReducedGroupCStar G (evalFormalComb val x)‖ ∈
              Set.Icc (ab.1 : ℝ) (ab.2 : ℝ) := by
  refine ⟨fun ⟨approx, hcomp, hspec⟩ ↦ ⟨approx, hcomp.partrec, fun x ε hε ↦
    ⟨approx (x, ε), Part.mem_some _, hspec x ε hε⟩⟩, fun ⟨approx, hpart, hspec⟩ ↦ ?_⟩
  classical
  let tag : FormalComb S × ℚ → (FormalComb S × ℚ) ⊕ Unit := fun p ↦
    if 0 < p.2 then Sum.inl p else Sum.inr ()
  have htag : Computable tag :=
    (Computable.cond
      (computablePred_rat_lt.decide.comp ((Computable.const (0 : ℚ)).pair Computable.snd))
      (Primrec.sumInl.to_comp.comp Computable.id) (Computable.const (Sum.inr ()))).of_eq fun p ↦ by
      dsimp only [tag]; by_cases h : 0 < p.2 <;> simp [h]
  let branch : FormalComb S × ℚ →. ℚ × ℚ := fun p ↦
    Sum.casesOn (tag p) approx fun _ ↦ Part.some (0, 0)
  have hbranch : Partrec branch :=
    Partrec.sumCasesOn_left htag (hpart.comp Computable.snd).to₂ (Computable.const (0, 0)).to₂
  have hdom : ∀ p, (branch p).Dom := fun p ↦ by
    dsimp only [branch, tag]; split_ifs with h
    · exact let ⟨ab, hab, _⟩ := hspec p.1 p.2 h; Part.dom_iff_mem.mpr ⟨ab, hab⟩
    · exact Part.some_dom (0, 0)
  refine ⟨fun p ↦ (branch p).get (hdom p), hbranch.of_eq_tot fun p ↦ Part.get_mem (hdom p),
    fun x ε hε ↦ ?_⟩
  obtain ⟨ab, hab, h1, h2, h3⟩ := hspec x ε hε
  have hsub : ∀ y, y ∈ branch (x, ε) → y ∈ approx (x, ε) := fun y hy ↦ by
    simpa [branch, tag, hε] using hy
  have heq : (branch (x, ε)).get (hdom (x, ε)) = ab :=
    Part.mem_unique (hsub _ (Part.get_mem (hdom (x, ε)))) hab
  dsimp only; rw [heq]; exact ⟨h1, h2, h3⟩

/-- Every function out of a finite `Primcodable` domain is computable. -/
theorem computable_of_finite {α β : Type*} [Finite α] [Primcodable α] [Primcodable β]
    (f : α → β) : Computable f := (Primrec.dom_finite f).to_comp

/-- Group word length is at most word length for any `evalWord` realization. -/
theorem wordLength_le_length_of_evalWord_eq {S G : Type*} [Group G] {val : S → G}
    {u : List S} {g : G} (hu : evalWord val u = g) :
    Group.wordLength (Set.range val) g ≤ u.length := by
  have hw : Monoid.IsWordOver (Group.symmUnit (Set.range val)) (u.map val) g :=
    ⟨fun x hx ↦ let ⟨s, _, hs⟩ := List.mem_map.mp hx
        hs ▸ Group.subset_symmUnit (Set.range val) ⟨s, rfl⟩,
      by simpa [evalWord_def] using hu⟩
  exact (Monoid.setWordLength_le_length hw).trans (by simp)

private lemma exists_list_evalWord_eq_of_isWordOver {S G : Type*} [Group G] {val : S → G}
    {w : List G} {g : G} (hw : Monoid.IsWordOver (Set.range val) w g) :
    ∃ u : List S, evalWord val u = g ∧ u.length = w.length := by
  rcases hw with ⟨hwmem, rfl⟩; induction w with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons a w ih =>
    obtain ⟨s, rfl⟩ := hwmem a List.mem_cons_self
    obtain ⟨u, hu, hl⟩ := ih (fun x hx ↦ hwmem x (List.mem_cons_of_mem (val s) hx))
    exact ⟨s :: u, by simp [hu], by simp [hl]⟩

/-- For a symmetric generating map `val : S → G`, every `g : G` admits a word `u : List S`
evaluating to `g` of exact length `Group.wordLength (Set.range val) g`. -/
theorem exists_list_evalWord_eq_length_eq_wordLength {S G : Type*} [Group G] {val : S → G}
    (hS : Group.IsSymmetricGeneratingSet (Set.range val)) (g : G) :
    ∃ u : List S, evalWord val u = g ∧ u.length = Group.wordLength (Set.range val) g := by
  classical
  have hcl : g ∈ Submonoid.closure (Group.symmUnit (Set.range val)) := by
    rw [← SetLike.mem_coe, Group.submonoid_closure_symmUnit_eq_subgroup_closure, hS.closure_eq_top]
    trivial
  obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hcl
  have hw' : Monoid.IsWordOver (Set.range val) (w.filter (· != 1)) g := by
    refine ⟨fun a ha ↦ ?_, (List.prod_filter_bne_one w).trans hw.2⟩
    obtain ⟨haw, hne⟩ := List.mem_filter.mp ha
    rcases Group.mem_symmUnit_iff.mp (hw.1 a haw) with hR | hinv | rfl
    · exact hR
    · have hm : a⁻¹⁻¹ ∈ (Set.range val)⁻¹ := Set.inv_mem_inv.mpr hinv
      rwa [inv_inv, hS.inv_eq] at hm
    · exact absurd rfl (bne_iff_ne.mp hne)
  obtain ⟨u, huprod, hulen⟩ := exists_list_evalWord_eq_of_isWordOver hw'
  exact ⟨u, huprod, le_antisymm
    (by rw [hulen, Group.wordLength_def, ← hlen]; exact List.length_filter_le _ w)
    (wordLength_le_length_of_evalWord_eq huprod)⟩

/-- Characterization of `Group.wordLength (Set.range val) g ≤ n` via `evalWord`. -/
theorem wordLength_le_iff_exists_evalWord_eq {S G : Type*} [Group G] {val : S → G}
    (hS : Group.IsSymmetricGeneratingSet (Set.range val)) {g : G} {n : ℕ} :
    Group.wordLength (Set.range val) g ≤ n ↔ ∃ u : List S, evalWord val u = g ∧ u.length ≤ n :=
  ⟨fun hle ↦ let ⟨u, hu, hl⟩ := exists_list_evalWord_eq_length_eq_wordLength hS g
      ⟨u, hu, hl.le.trans hle⟩,
    fun ⟨_, hu, hlen⟩ ↦ (wordLength_le_length_of_evalWord_eq hu).trans hlen⟩

private lemma exists_lift_word_map {S₁ S₂ G : Type*} [Group G]
    {val₁ : S₁ → G} {val₂ : S₂ → G} (hS₂ : Group.IsSymmetricGeneratingSet (Set.range val₂)) :
    ∃ f : S₁ → List S₂, ∀ s, evalWord val₂ (f s) = val₁ s :=
  ⟨fun s ↦ (exists_list_evalWord_eq_length_eq_wordLength hS₂ (val₁ s)).choose,
    fun s ↦ (exists_list_evalWord_eq_length_eq_wordLength hS₂ (val₁ s)).choose_spec.1⟩

private lemma hasSolvableWordProblemOn_of_symmGen {A B G : Type*} [Group G]
    [Finite A] [Primcodable A] [Primcodable B] {vA : A → G} {vB : B → G}
    (hB : Group.IsSymmetricGeneratingSet (Set.range vB))
    (hwB : HasSolvableWordProblemOn vB) : HasSolvableWordProblemOn vA := by
  obtain ⟨f, hf⟩ := exists_lift_word_map (val₁ := vA) hB
  have hcomp_f : Computable (fun w : List A ↦ w.flatMap f) :=
    (Primrec.list_flatten.to_comp.comp
      (Computable.list_map Computable.id
        ((computable_of_finite f).comp Computable.snd).to₂)).of_eq fun _ ↦ rfl
  refine ComputablePred.computable_of_manyOneReducible ⟨_, hcomp_f, fun w ↦ ?_⟩ hwB
  rw [evalWord_flatMap]; simp_rw [hf]

/-- Invariance of `HasSolvableWordProblemOn` across finite symmetric generating valuations. -/
theorem hasSolvableWordProblemOn_iff_of_isSymmetricGeneratingSet {S₁ S₂ G : Type*} [Group G]
    [Finite S₁] [Primcodable S₁] [Finite S₂] [Primcodable S₂] {val₁ : S₁ → G} {val₂ : S₂ → G}
    (hS₁ : Group.IsSymmetricGeneratingSet (Set.range val₁))
    (hS₂ : Group.IsSymmetricGeneratingSet (Set.range val₂)) :
    HasSolvableWordProblemOn val₁ ↔ HasSolvableWordProblemOn val₂ :=
  ⟨hasSolvableWordProblemOn_of_symmGen hS₁, hasSolvableWordProblemOn_of_symmGen hS₂⟩

private lemma hasComputableReducedNormOn_of_symmGen {A B G : Type*} [Group G]
    [Finite A] [Primcodable A] [Primcodable B] {vA : A → G} {vB : B → G}
    (hB : Group.IsSymmetricGeneratingSet (Set.range vB))
    (hnB : HasComputableReducedNormOn vB) : HasComputableReducedNormOn vA := by
  obtain ⟨approx, hcomp, hspec⟩ := hnB
  obtain ⟨f, hf⟩ := exists_lift_word_map (val₁ := vA) hB
  refine ⟨fun p ↦ approx (substFormalComb f p.1, p.2),
    hcomp.comp (((computable_substFormalComb (computable_of_finite f)).comp
      Computable.fst).pair Computable.snd), fun x ε hε ↦ ?_⟩
  simpa [evalFormalComb_substFormalComb hf x] using hspec (substFormalComb f x) ε hε

/-- Invariance of `HasComputableReducedNormOn` across finite symmetric generating valuations. -/
theorem hasComputableReducedNormOn_iff_of_isSymmetricGeneratingSet {S₁ S₂ G : Type*} [Group G]
    [Finite S₁] [Primcodable S₁] [Finite S₂] [Primcodable S₂] {val₁ : S₁ → G} {val₂ : S₂ → G}
    (hS₁ : Group.IsSymmetricGeneratingSet (Set.range val₁))
    (hS₂ : Group.IsSymmetricGeneratingSet (Set.range val₂)) :
    HasComputableReducedNormOn val₁ ↔ HasComputableReducedNormOn val₂ :=
  ⟨hasComputableReducedNormOn_of_symmGen hS₁, hasComputableReducedNormOn_of_symmGen hS₂⟩

/-- Intrinsic solvability of the word problem for a finitely generated group `G`. -/
def HasSolvableWordProblem (G : Type*) [Group G] : Prop := ∃ (k : ℕ) (val : Fin k → G),
  Group.IsSymmetricGeneratingSet (Set.range val) ∧ HasSolvableWordProblemOn val

/-- Definitional unfolding of `HasSolvableWordProblem`. -/
theorem hasSolvableWordProblem_def (G : Type*) [Group G] : HasSolvableWordProblem G =
    (∃ (k : ℕ) (val : Fin k → G),
      Group.IsSymmetricGeneratingSet (Set.range val) ∧ HasSolvableWordProblemOn val) := by
  rw [HasSolvableWordProblem]

@[simp, grind =] theorem hasSolvableWordProblem_iff {G : Type*} [Group G] :
    HasSolvableWordProblem G ↔ ∃ (k : ℕ) (val : Fin k → G),
      Group.IsSymmetricGeneratingSet (Set.range val) ∧ HasSolvableWordProblemOn val := by
  rw [hasSolvableWordProblem_def]

/-- Intrinsic computability of the reduced group $C^*$-norm for a finitely generated group `G`. -/
def HasComputableReducedNorm (G : Type*) [Group G] : Prop := ∃ (k : ℕ) (val : Fin k → G),
  Group.IsSymmetricGeneratingSet (Set.range val) ∧ HasComputableReducedNormOn val

/-- Definitional unfolding of `HasComputableReducedNorm`. -/
theorem hasComputableReducedNorm_def (G : Type*) [Group G] : HasComputableReducedNorm G =
    (∃ (k : ℕ) (val : Fin k → G),
      Group.IsSymmetricGeneratingSet (Set.range val) ∧ HasComputableReducedNormOn val) := by
  rw [HasComputableReducedNorm]

@[simp, grind =] theorem hasComputableReducedNorm_iff {G : Type*} [Group G] :
    HasComputableReducedNorm G ↔ ∃ (k : ℕ) (val : Fin k → G),
      Group.IsSymmetricGeneratingSet (Set.range val) ∧ HasComputableReducedNormOn val := by
  rw [hasComputableReducedNorm_def]

/-- Reindexing any finite symmetric generating valuation `val : S → G` onto `Fin k`. -/
theorem exists_fin_isSymmetricGeneratingSet {S G : Type*} [Group G] [Finite S]
    {val : S → G} (hS : Group.IsSymmetricGeneratingSet (Set.range val)) :
    ∃ (k : ℕ) (val' : Fin k → G) (e : S ≃ Fin k), val' = val ∘ e.symm ∧
      Set.range val' = Set.range val ∧ Group.IsSymmetricGeneratingSet (Set.range val') := by
  cases nonempty_fintype S; let e := Fintype.equivFin S
  have hr : Set.range (val ∘ e.symm) = Set.range val := by
    ext g; simp [e.symm.surjective.range_comp]
  exact ⟨Fintype.card S, val ∘ e.symm, e, rfl, hr, hr ▸ hS⟩

/-- Equivalence of `HasSolvableWordProblem G` with `HasSolvableWordProblemOn val` for any finite
symmetric generating valuation `val`. -/
theorem hasSolvableWordProblem_iff_of_isSymmetricGeneratingSet {S G : Type*} [Group G]
    [Finite S] [Primcodable S] {val : S → G}
    (hS : Group.IsSymmetricGeneratingSet (Set.range val)) :
    HasSolvableWordProblem G ↔ HasSolvableWordProblemOn val := by
  refine ⟨fun ⟨_, _, hS₀, hw₀⟩ ↦
      (hasSolvableWordProblemOn_iff_of_isSymmetricGeneratingSet hS hS₀).mpr hw₀, fun hw ↦ ?_⟩
  obtain ⟨k, val', _, _, -, hS'⟩ := exists_fin_isSymmetricGeneratingSet hS
  exact ⟨k, val', hS', (hasSolvableWordProblemOn_iff_of_isSymmetricGeneratingSet hS' hS).mpr hw⟩

/-- Equivalence of `HasComputableReducedNorm G` with `HasComputableReducedNormOn val` for any
finite symmetric generating valuation `val`. -/
theorem hasComputableReducedNorm_iff_of_isSymmetricGeneratingSet {S G : Type*} [Group G]
    [Finite S] [Primcodable S] {val : S → G}
    (hS : Group.IsSymmetricGeneratingSet (Set.range val)) :
    HasComputableReducedNorm G ↔ HasComputableReducedNormOn val := by
  refine ⟨fun ⟨_, _, hS₀, hn₀⟩ ↦
      (hasComputableReducedNormOn_iff_of_isSymmetricGeneratingSet hS hS₀).mpr hn₀, fun hn ↦ ?_⟩
  obtain ⟨k, val', _, _, -, hS'⟩ := exists_fin_isSymmetricGeneratingSet hS
  exact ⟨k, val', hS', (hasComputableReducedNormOn_iff_of_isSymmetricGeneratingSet hS' hS).mpr hn⟩

private lemma exists_fin_isSymmetricGeneratingSet_of_fg {G : Type*} [Group G] [Group.FG G] :
    ∃ (k : ℕ) (val : Fin k → G), Group.IsSymmetricGeneratingSet (Set.range val) := by
  obtain ⟨A, hAtop, hAfin⟩ := Group.fg_iff.mp ‹Group.FG G›
  have hSfin : (A ∪ A⁻¹).Finite := hAfin.union hAfin.inv
  have hSsymm : Group.IsSymmetricGeneratingSet (A ∪ A⁻¹) :=
    Group.isSymmetricGeneratingSet_iff.mpr ⟨by rw [Set.union_inv, inv_inv, Set.union_comm],
      eq_top_iff.mpr (hAtop ▸ Subgroup.closure_mono Set.subset_union_left)⟩
  cases hSfin.fintype
  let val : Fin hSfin.toFinset.card → G := fun i ↦ (hSfin.toFinset.equivFin.symm i).1
  have hrange : Set.range val = A ∪ A⁻¹ := by
    ext g; refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ hSfin.mem_toFinset.mp (hSfin.toFinset.equivFin.symm i).2,
      fun hg ↦ ⟨hSfin.toFinset.equivFin ⟨g, hSfin.mem_toFinset.mpr hg⟩, by simp [val]⟩⟩
  rw [← hrange] at hSsymm; exact ⟨_, val, hSsymm⟩

/-- Universal valuation characterization of `HasSolvableWordProblem G` for finitely generated `G`.
-/
theorem hasSolvableWordProblem_iff_forall {G : Type*} [Group G] [Group.FG G] :
    HasSolvableWordProblem G ↔
      ∀ {S : Type} [Finite S] [Primcodable S] (val : S → G),
        Group.IsSymmetricGeneratingSet (Set.range val) → HasSolvableWordProblemOn val :=
  ⟨fun h _ _ _ _ hS ↦ (hasSolvableWordProblem_iff_of_isSymmetricGeneratingSet hS).mp h,
    fun h ↦ let ⟨k, val, hS⟩ := exists_fin_isSymmetricGeneratingSet_of_fg (G := G)
      ⟨k, val, hS, h val hS⟩⟩

/-- Universal valuation characterization of `HasComputableReducedNorm G` for finitely generated `G`.
-/
theorem hasComputableReducedNorm_iff_forall {G : Type*} [Group G] [Group.FG G] :
    HasComputableReducedNorm G ↔
      ∀ {S : Type} [Finite S] [Primcodable S] (val : S → G),
        Group.IsSymmetricGeneratingSet (Set.range val) → HasComputableReducedNormOn val :=
  ⟨fun h _ _ _ _ hS ↦ (hasComputableReducedNorm_iff_of_isSymmetricGeneratingSet hS).mp h,
    fun h ↦ let ⟨k, val, hS⟩ := exists_fin_isSymmetricGeneratingSet_of_fg (G := G)
      ⟨k, val, hS, h val hS⟩⟩

/-- Equivalence of `HasSolvableWordProblem (PresentedGroup rels)` with
`PresentedGroup.HasSolvableWordProblem rels` for finite `Primcodable` generators `α`. -/
theorem hasSolvableWordProblem_presentedGroup_iff {α : Type*} [Finite α] [Primcodable α]
    (rels : Set (FreeGroup α)) :
    HasSolvableWordProblem (PresentedGroup rels) ↔ PresentedGroup.HasSolvableWordProblem rels := by
  classical
  let val : α × Bool → PresentedGroup rels := fun p ↦ PresentedGroup.mk rels (FreeGroup.mk [p])
  have heval : ∀ L : List (α × Bool), evalWord val L = PresentedGroup.mk rels (FreeGroup.mk L) := by
    intro L; induction L with
    | nil => simp [evalWord_nil]; rfl
    | cons p L ih =>
      rw [evalWord_cons, ih, ← map_mul, FreeGroup.mul_mk, List.singleton_append]
  have hS : Group.IsSymmetricGeneratingSet (Set.range val) := by
    rw [Group.isSymmetricGeneratingSet_iff]
    refine ⟨?_, eq_top_iff.mpr fun x _ ↦ ?_⟩
    · ext x; simp only [Set.mem_inv, Set.mem_range]
      have hinv : ∀ p : α × Bool, (val p)⁻¹ = val (p.1, !p.2) := fun p ↦ by
        simp only [val, ← map_inv, FreeGroup.inv_mk, FreeGroup.invRev]; rfl
      exact ⟨fun ⟨p, hp⟩ ↦ ⟨(p.1, !p.2), by rw [← hinv, hp, inv_inv]⟩,
        fun ⟨p, hp⟩ ↦ ⟨(p.1, !p.2), by rw [← hinv, hp]⟩⟩
    · obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective x
      change PresentedGroup.mk rels w ∈ _
      rw [← FreeGroup.mk_toWord (x := w), ← heval w.toWord]
      induction w.toWord with
      | nil => simp [evalWord_nil]
      | cons p L ih =>
        rw [evalWord_cons]; exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨p, rfl⟩) ih
  rw [hasSolvableWordProblem_iff_of_isSymmetricGeneratingSet hS, hasSolvableWordProblemOn_iff,
    PresentedGroup.hasSolvableWordProblem_iff]
  exact ⟨fun hL ↦ ComputablePred.computable_of_manyOneReducible
      ⟨FreeGroup.primToWord, FreeGroup.computable_primToWord, fun w ↦ by
        dsimp only; rw [heval, FreeGroup.mk_primToWord]⟩ hL,
    fun hw ↦ ComputablePred.computable_of_manyOneReducible
      ⟨FreeGroup.mk, FreeGroup.computable_mk, fun L ↦ by dsimp only; rw [heval]⟩ hw⟩

end WordProblemAndComputableNorm

end Papers.arxiv_2610_05990

end
