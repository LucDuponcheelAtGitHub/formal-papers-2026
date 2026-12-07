module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa Bednarczuk, The Hung Tran, "Primal-Dual
   algorithms for Abstract convex functions with respect to quadratic functions",
   arXiv:2601.07076, https://arxiv.org/abs/2601.07076. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Quadratic Abstract Convexity, Conjugates, and Subdifferentials

Abstract convexity with respect to `\Phi_{lsc}^\mathbb{R}` on a real inner product space `X`,
formalizing Section 2.1 of Bednarczuk and Tran, *Primal-Dual algorithms for Abstract convex
functions with respect to quadratic functions* (`arXiv:2601.07076v1`, lines 173–291).
Each `φ : WithLp 2 (ℝ × X)` representing `(a, u)` acts as
`quadEval φ x = -a * ‖x‖ ^ 2 + ⟪u, x⟫_ℝ = ⟪φ, quadLift x⟫_ℝ` (`quadLift x = (-‖x‖ ^ 2, x)`).

## Main declarations

* `Papers.arxiv_2601_07076.quadLift`, `Papers.arxiv_2601_07076.quadEval`,
  `Papers.arxiv_2601_07076.quadEval_eq_inner`, `Papers.arxiv_2601_07076.quadEval_convex_combo`,
  `Papers.arxiv_2601_07076.quadMajorantSet`, `Papers.arxiv_2601_07076.IsQuadConvex`,
  `Papers.arxiv_2601_07076.IsQuadConvex.le_of_mem`,
  `Papers.arxiv_2601_07076.IsQuadConvex.ne_bot_of_nonempty`,
  `Papers.arxiv_2601_07076.convex_setOf_ne_top_of_isQuadConvex`,
  `Papers.arxiv_2601_07076.convex_setOf_ne_top_of_eq_iSup_bddAbove`.
* `Papers.arxiv_2601_07076.quadConjugate`, `Papers.arxiv_2601_07076.quadBiconjugate`,
  `Papers.arxiv_2601_07076.IsShiftedQuadConvex`,
  `Papers.arxiv_2601_07076.sub_le_quadConjugate`,
  `Papers.arxiv_2601_07076.le_add_quadConjugate`,
  `Papers.arxiv_2601_07076.le_toReal_add_toReal_quadConjugate`,
  `Papers.arxiv_2601_07076.convex_epigraph_quadConjugate`,
  `Papers.arxiv_2601_07076.lowerSemicontinuous_quadConjugate`,
  `Papers.arxiv_2601_07076.quadBiconjugate_le`,
  `Papers.arxiv_2601_07076.coe_add_le_quadBiconjugate`,
  `Papers.arxiv_2601_07076.IsQuadConvex.quadBiconjugate_eq`,
  `Papers.arxiv_2601_07076.isShiftedQuadConvex_quadBiconjugate`,
  `Papers.arxiv_2601_07076.isShiftedQuadConvex_iff_quadBiconjugate_eq`,
  `Papers.arxiv_2601_07076.quadConjugate_mul_norm_sq`.
* `Papers.arxiv_2601_07076.quadSubdifferential`,
  `Papers.arxiv_2601_07076.primalSubdifferential`,
  `Papers.arxiv_2601_07076.mem_quadSubdifferential_iff_forall_toReal_add_le`,
  `Papers.arxiv_2601_07076.mem_quadSubdifferential_iff_add_quadConjugate_eq`,
  `Papers.arxiv_2601_07076.mem_quadSubdifferential_add_quadEval_iff`,
  `Papers.arxiv_2601_07076.mem_quadSubdifferential_add_inner_iff`,
  `Papers.arxiv_2601_07076.quadBiconjugate_eq_of_nonempty_quadSubdifferential`,
  `Papers.arxiv_2601_07076.eqOn_quadBiconjugate_of_forall_nonempty_quadSubdifferential`,
  `Papers.arxiv_2601_07076.add_quadConjugate_eq_of_mem_quadSubdifferential`,
  `Papers.arxiv_2601_07076.zero_mem_quadSubdifferential_iff_isMinOn`,
  `Papers.arxiv_2601_07076.mem_quadSubdifferential_iff_mem_primalSubdifferential`.
* `Papers.arxiv_2601_07076.mem_quadSubdifferential_half_inv_mul_norm_sq_of_eq`,
  `Papers.arxiv_2601_07076.mem_quadSubdifferential_half_inv_mul_norm_sq_iff`,
  `Papers.arxiv_2601_07076.quadSubdifferential_neg_abs_rpow_three_halves_empty`,
  `Papers.arxiv_2601_07076.isQuadConvex_norm_sq`.

## Source correspondence

Read against `main_v2.tex` (`\label{sec: preli}`, lines 173–291):
* `\label{def: lsc class}` (180–184): `quadEval`, `quadLift`, `quadEval_eq_inner`.
* Definition (185–190): `quadMajorantSet`, `IsQuadConvex`, `IsQuadConvex.le_of_mem`,
  `IsQuadConvex.ne_bot_of_nonempty`.
* `\label{def:lsc-conj}` (195–214): `quadConjugate`, `quadBiconjugate`,
  `IsQuadConvex.quadBiconjugate_eq`, `isShiftedQuadConvex_quadBiconjugate`,
  `isShiftedQuadConvex_iff_quadBiconjugate_eq`.
* Example 2.2 (228–238): `quadConjugate_mul_norm_sq`.
* Remark (240–252): `convex_setOf_ne_top_of_isQuadConvex`,
  `convex_setOf_ne_top_of_eq_iSup_bddAbove`, `not_bddAbove_fst_quadMajorantSet`.
* `\label{def:lsc-subdiff}` (254–268): `quadSubdifferential`, `primalSubdifferential`.
* `\label{prop: lsc subgrad prop}` (271–280): `quadBiconjugate_eq_of_nonempty_quadSubdifferential`,
  `eqOn_quadBiconjugate_of_forall_nonempty_quadSubdifferential`,
  `add_quadConjugate_eq_of_mem_quadSubdifferential`, `zero_mem_quadSubdifferential_iff_isMinOn`,
  `mem_quadSubdifferential_iff_mem_primalSubdifferential`.
* `\label{ex:1 J function}` (282–289): `mem_quadSubdifferential_half_inv_mul_norm_sq_of_eq`,
  `mem_quadSubdifferential_half_inv_mul_norm_sq_iff`.
* Line 290 & positive witness: `quadSubdifferential_neg_abs_rpow_three_halves_empty`,
  `isQuadConvex_norm_sq`.

## Formalization Notes

Two statement discrepancies occur in `main_v2.tex`
(`arXiv:2601.07076v1`) Section 2.1:

1. **Omitted additive constant in `\Phi_{lsc}^\mathbb{R}`** (lines 183–192, 214, 275):
   Every `φ` satisfies `quadEval φ 0 = 0`, whereas `quadBiconjugate f` ranges over shifted
   minorants `quadEval φ · - quadConjugate f φ`. Hence `IsQuadConvex (quadBiconjugate f)` and
   `quadBiconjugate f = f → IsQuadConvex f` fail on `f ≡ 1` (`not_isQuadConvex_const_one`,
   `not_isQuadConvex_quadBiconjugate_const_one`) and `x ↦ max 0 (|x| - 1)`
   (`not_isQuadConvex_max_zero_abs_sub_one`); the biconjugate equivalence holds for
   `IsShiftedQuadConvex` (`isShiftedQuadConvex_iff_quadBiconjugate_eq`), and Prop. 2.4(i) gives
   `EqOn (quadBiconjugate f) f {x | f x ≠ ⊤}`.
2. **Unbounded curvature parameter over all minorants** (lines 243–250):
   Whenever `(a₀, u₀) ∈ quadMajorantSet f`, every `(a, u₀)` with `a ≥ a₀` lies in
   `quadMajorantSet f`, so `(fun φ ↦ (WithLp.ofLp φ).1) '' quadMajorantSet f` is unbounded above
   (`not_bddAbove_fst_quadMajorantSet`). Both `convex_setOf_ne_top_of_isQuadConvex` and the
   non-vacuous subfamily version `convex_setOf_ne_top_of_eq_iSup_bddAbove` hold.
-/

@[expose] public section

noncomputable section

open Set
open scoped InnerProductSpace

namespace Papers.arxiv_2601_07076

/-! ### Canonical lifting and quadratic elementary functions -/

section QuadLift

variable {X : Type*} [NormedAddCommGroup X]

/-- Canonical embedding `x ↦ (-‖x‖ ^ 2, x)` of `X` into `WithLp 2 (ℝ × X)`. -/
def quadLift (x : X) : WithLp 2 (ℝ × X) := WithLp.toLp 2 (-‖x‖ ^ 2, x)
theorem quadLift_def : (quadLift (X := X)) = fun x ↦ WithLp.toLp 2 (-‖x‖ ^ 2, x) := rfl
@[simp, grind =]
theorem quadLift_apply (x : X) : quadLift x = WithLp.toLp 2 (-‖x‖ ^ 2, x) := rfl

/-- `quadLift` is injective on `X`. -/
theorem quadLift_injective : Function.Injective (quadLift (X := X)) := fun _ _ h ↦
  congrArg (fun z ↦ (WithLp.ofLp z).2) h

end QuadLift

section QuadEval

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Quadratic elementary function `φ(x) = -a * ‖x‖ ^ 2 + ⟪u, x⟫_ℝ` on `X`. -/
def quadEval (φ : WithLp 2 (ℝ × X)) (x : X) : ℝ :=
  -(WithLp.ofLp φ).1 * ‖x‖ ^ 2 + ⟪(WithLp.ofLp φ).2, x⟫_ℝ
theorem quadEval_def :
    (quadEval (X := X)) = fun φ x ↦ -(WithLp.ofLp φ).1 * ‖x‖ ^ 2 + ⟪(WithLp.ofLp φ).2, x⟫_ℝ :=
  rfl
@[simp, grind =]
theorem quadEval_apply (φ : WithLp 2 (ℝ × X)) (x : X) :
    quadEval φ x = -(WithLp.ofLp φ).1 * ‖x‖ ^ 2 + ⟪(WithLp.ofLp φ).2, x⟫_ℝ := rfl

/-- Evaluation of `quadEval φ x` as the Hilbert inner product `⟪φ, quadLift x⟫_ℝ`. -/
theorem quadEval_eq_inner (φ : WithLp 2 (ℝ × X)) (x : X) :
    quadEval φ x = ⟪φ, quadLift x⟫_ℝ := by
  simp only [quadEval_apply, quadLift_apply, WithLp.prod_inner_apply, RCLike.inner_apply,
    conj_trivial]; ring
theorem quadEval_add (φ ψ : WithLp 2 (ℝ × X)) (x : X) :
    quadEval (φ + ψ) x = quadEval φ x + quadEval ψ x := by
  simp only [quadEval_apply, WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, inner_add_left]; ring
theorem quadEval_smul (c : ℝ) (φ : WithLp 2 (ℝ × X)) (x : X) :
    quadEval (c • φ) x = c * quadEval φ x := by
  simp only [quadEval_apply, WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    real_inner_smul_left]; ring
theorem quadEval_neg (φ : WithLp 2 (ℝ × X)) (x : X) : quadEval (-φ) x = -quadEval φ x := by
  simp only [quadEval_apply, WithLp.ofLp_neg, Prod.fst_neg, Prod.snd_neg, inner_neg_left]; ring
theorem quadEval_sub (φ ψ : WithLp 2 (ℝ × X)) (x : X) :
    quadEval (φ - ψ) x = quadEval φ x - quadEval ψ x := by
  rw [sub_eq_add_neg, quadEval_add, quadEval_neg, sub_eq_add_neg]
theorem quadEval_zero (x : X) : quadEval (0 : WithLp 2 (ℝ × X)) x = 0 := by simp [quadEval_apply]
theorem quadEval_apply_zero (φ : WithLp 2 (ℝ × X)) : quadEval φ 0 = 0 := by simp [quadEval_apply]
@[simp]
theorem quadEval_toLp (a : ℝ) (u x : X) :
    quadEval (WithLp.toLp 2 (a, u)) x = -a * ‖x‖ ^ 2 + ⟪u, x⟫_ℝ := rfl
theorem quadEval_toLp_zero (v x : X) : quadEval (WithLp.toLp 2 (0, v)) x = ⟪v, x⟫_ℝ := by simp
/-- Each `quadEval φ` is continuous on `X`. -/
theorem continuous_quadEval (φ : WithLp 2 (ℝ × X)) : Continuous (quadEval φ) := by
  rw [quadEval_def]
  exact (continuous_const.mul (continuous_norm.pow 2)).add (continuous_const.inner continuous_id')
/-- For fixed `x : X`, the evaluation map `φ ↦ quadEval φ x` is continuous. -/
theorem continuous_quadEval_flip (x : X) :
    Continuous (fun φ : WithLp 2 (ℝ × X) ↦ quadEval φ x) := by
  simpa only [quadEval_eq_inner] using
    (continuous_id' (X := WithLp 2 (ℝ × X))).inner continuous_const
/-- Exact affine-combination identity for `quadEval φ` when `s + t = 1`. -/
theorem quadEval_convex_combo (φ : WithLp 2 (ℝ × X)) (x y : X) {s t : ℝ} (hst : s + t = 1) :
    quadEval φ (s • x + t • y) =
      s * quadEval φ x + t * quadEval φ y + s * t * (WithLp.ofLp φ).1 * ‖x - y‖ ^ 2 := by
  have hs : s ^ 2 = s - s * t := by linear_combination s * hst
  have ht : t ^ 2 = t - s * t := by linear_combination t * hst
  simp only [quadEval_apply, norm_add_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    sq_abs, mul_pow, real_inner_smul_left, real_inner_smul_right, inner_add_right]
  rw [hs, ht]; ring
end QuadEval

/-! ### Minorant sets, quadratic convexity, and effective-domain convexity -/

section IsQuadConvex

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The set of quadratic minorants `φ : WithLp 2 (ℝ × X)` satisfying `φ ≤ f` everywhere on `X`. -/
def quadMajorantSet (f : X → EReal) : Set (WithLp 2 (ℝ × X)) :=
  {φ | ∀ x : X, (quadEval φ x : EReal) ≤ f x}
theorem quadMajorantSet_def (f : X → EReal) :
    quadMajorantSet f = {φ | ∀ x : X, (quadEval φ x : EReal) ≤ f x} := rfl
@[simp, grind =]
theorem mem_quadMajorantSet_iff {f : X → EReal} {φ : WithLp 2 (ℝ × X)} :
    φ ∈ quadMajorantSet f ↔ ∀ x : X, (quadEval φ x : EReal) ≤ f x := Iff.rfl

/-- `f : X → EReal` is `Φ_{lsc}^ℝ`-convex (`IsQuadConvex`) if `f` is the pointwise supremum of all
quadratic minorants `φ ∈ quadMajorantSet f`. -/
def IsQuadConvex (f : X → EReal) : Prop :=
  ∀ x : X, f x = ⨆ φ ∈ quadMajorantSet f, (quadEval φ x : EReal)
theorem isQuadConvex_def (f : X → EReal) :
    IsQuadConvex f ↔ ∀ x : X, f x = ⨆ φ ∈ quadMajorantSet f, (quadEval φ x : EReal) := Iff.rfl
@[simp, grind =]
theorem isQuadConvex_iff {f : X → EReal} :
    IsQuadConvex f ↔ ∀ x : X, f x = ⨆ φ ∈ quadMajorantSet f, (quadEval φ x : EReal) := Iff.rfl

/-- Any member of `quadMajorantSet f` lies below an `IsQuadConvex` function `f` pointwise. -/
theorem IsQuadConvex.le_of_mem {f : X → EReal} (hf : IsQuadConvex f)
    {φ : WithLp 2 (ℝ × X)} (hφ : φ ∈ quadMajorantSet f) (x : X) :
    (quadEval φ x : EReal) ≤ f x := by
  rw [hf x]; exact le_iSup₂ (f := fun ψ _ ↦ (quadEval ψ x : EReal)) φ hφ

/-- If `f` is `IsQuadConvex` and `quadMajorantSet f` is nonempty, then `f` never takes `⊥`. -/
theorem IsQuadConvex.ne_bot_of_nonempty {f : X → EReal} (hf : IsQuadConvex f)
    (hne : (quadMajorantSet f).Nonempty) (x : X) : f x ≠ ⊥ :=
  let ⟨_, hφ⟩ := hne; ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hf.le_of_mem hφ x)

/-- Whenever `quadMajorantSet f` is nonempty, its first-coordinate image is unbounded above. -/
theorem not_bddAbove_fst_quadMajorantSet {f : X → EReal} (hne : (quadMajorantSet f).Nonempty) :
    ¬ BddAbove ((fun φ : WithLp 2 (ℝ × X) ↦ (WithLp.ofLp φ).1) '' quadMajorantSet f) := by
  obtain ⟨⟨a₀, u₀⟩, hφ₀⟩ := hne; intro ⟨M, hM⟩
  have hmem : WithLp.toLp 2 (max a₀ (M + 1), u₀) ∈ quadMajorantSet f := fun y ↦
    le_trans (EReal.coe_le_coe_iff.2 (by
      simp only [quadEval_toLp]; nlinarith [sq_nonneg ‖y‖, le_max_left a₀ (M + 1)])) (hφ₀ y)
  linarith [hM ⟨WithLp.toLp 2 (max a₀ (M + 1), u₀), hmem, rfl⟩, le_max_right a₀ (M + 1)]

/-- Non-vacuous domain convexity under bounded quadratic curvature on a generating minorant
subfamily `S ⊆ quadMajorantSet f`. -/
theorem convex_setOf_ne_top_of_eq_iSup_bddAbove {f : X → EReal} (hproper : TauCeti.IsProper f)
    {S : Set (WithLp 2 (ℝ × X))} (hS_sub : S ⊆ quadMajorantSet f)
    (hS_eq : ∀ x : X, f x = ⨆ φ ∈ S, (quadEval φ x : EReal))
    (hbdd : BddAbove ((fun φ : WithLp 2 (ℝ × X) ↦ (WithLp.ofLp φ).1) '' S)) :
    Convex ℝ {x : X | f x ≠ ⊤} := by
  obtain ⟨M, hM⟩ := hbdd; intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq] at hx hy ⊢
  refine ne_top_of_le_ne_top (EReal.coe_ne_top
    (a * (f x).toReal + b * (f y).toReal + a * b * M * ‖x - y‖ ^ 2)) ?_
  rw [hS_eq (a • x + b • y)]; refine iSup₂_le fun φ hφ ↦ EReal.coe_le_coe_iff.2 ?_
  rw [quadEval_convex_combo φ x y hab]
  have hxφ : quadEval φ x ≤ (f x).toReal :=
    EReal.coe_le_coe_iff.1 (by rw [EReal.coe_toReal hx (hproper.ne_bot x)]; exact hS_sub hφ x)
  have hyφ : quadEval φ y ≤ (f y).toReal :=
    EReal.coe_le_coe_iff.1 (by rw [EReal.coe_toReal hy (hproper.ne_bot y)]; exact hS_sub hφ y)
  have h1 := mul_le_mul_of_nonneg_left hxφ ha; have h2 := mul_le_mul_of_nonneg_left hyφ hb
  have h3 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hM ⟨φ, hφ, rfl⟩) (mul_nonneg ha hb)) (sq_nonneg ‖x - y‖)
  linarith

/-- Effective-domain convexity as stated in the remark for a proper `IsQuadConvex` function with
bounded first coordinate on `quadMajorantSet f`. -/
theorem convex_setOf_ne_top_of_isQuadConvex {f : X → EReal} (hproper : TauCeti.IsProper f)
    (hqc : IsQuadConvex f)
    (hbdd : BddAbove ((fun φ : WithLp 2 (ℝ × X) ↦ (WithLp.ofLp φ).1) '' quadMajorantSet f)) :
    Convex ℝ {x : X | f x ≠ ⊤} :=
  convex_setOf_ne_top_of_eq_iSup_bddAbove hproper Subset.rfl hqc hbdd

end IsQuadConvex

/-! ### Quadratic conjugate, biconjugate, and shifted quadratic convexity -/

section QuadConjugate

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The `Φ_{lsc}^ℝ`-conjugate `f^*_Φ(φ) = ⨆ x, (quadEval φ x - f x)` on `WithLp 2 (ℝ × X)`. -/
def quadConjugate (f : X → EReal) (φ : WithLp 2 (ℝ × X)) : EReal :=
  ⨆ x : X, ((quadEval φ x : EReal) - f x)
theorem quadConjugate_def (f : X → EReal) :
    quadConjugate f = fun φ ↦ ⨆ x : X, ((quadEval φ x : EReal) - f x) := rfl
@[simp, grind =]
theorem quadConjugate_apply (f : X → EReal) (φ : WithLp 2 (ℝ × X)) :
    quadConjugate f φ = ⨆ x : X, ((quadEval φ x : EReal) - f x) := rfl
/-- The `Φ_{lsc}^ℝ`-biconjugate `f^{**}_Φ(x) = ⨆ φ, (quadEval φ x - quadConjugate f φ)`. -/
def quadBiconjugate (f : X → EReal) (x : X) : EReal :=
  ⨆ φ : WithLp 2 (ℝ × X), ((quadEval φ x : EReal) - quadConjugate f φ)
theorem quadBiconjugate_def (f : X → EReal) : quadBiconjugate f =
    fun x ↦ ⨆ φ : WithLp 2 (ℝ × X), ((quadEval φ x : EReal) - quadConjugate f φ) := rfl
@[simp, grind =]
theorem quadBiconjugate_apply (f : X → EReal) (x : X) : quadBiconjugate f x =
    ⨆ φ : WithLp 2 (ℝ × X), ((quadEval φ x : EReal) - quadConjugate f φ) := rfl

/-- **Fenchel–Young inequality** for `quadConjugate` in subtraction form. -/
theorem sub_le_quadConjugate (f : X → EReal) (x : X) (φ : WithLp 2 (ℝ × X)) :
    (quadEval φ x : EReal) - f x ≤ quadConjugate f φ :=
  le_iSup (fun y ↦ (quadEval φ y : EReal) - f y) x

theorem quadConjugate_le_iff {f : X → EReal} {φ : WithLp 2 (ℝ × X)} {a : EReal} :
    quadConjugate f φ ≤ a ↔ ∀ x : X, (quadEval φ x : EReal) - f x ≤ a := iSup_le_iff
theorem quadConjugate_le {f : X → EReal} {φ : WithLp 2 (ℝ × X)} {a : EReal}
    (h : ∀ x : X, (quadEval φ x : EReal) - f x ≤ a) : quadConjugate f φ ≤ a := iSup_le h

/-- `quadConjugate f` is identically `⊤` if `f` takes the value `⊥` somewhere. -/
theorem quadConjugate_eq_top_of_eq_bot {f : X → EReal} {x : X} (hx : f x = ⊥)
    (φ : WithLp 2 (ℝ × X)) : quadConjugate f φ = ⊤ :=
  top_le_iff.1 <| by have h := sub_le_quadConjugate f x φ; rwa [hx, EReal.coe_sub_bot] at h
theorem quadConjugate_eq_bot_iff {f : X → EReal} {φ : WithLp 2 (ℝ × X)} :
    quadConjugate f φ = ⊥ ↔ ∀ x : X, f x = ⊤ := by
  simp only [quadConjugate_apply, iSup_eq_bot, sub_eq_add_neg, EReal.add_eq_bot_iff,
    EReal.coe_ne_bot, false_or, EReal.neg_eq_bot_iff]
/-- `quadConjugate f φ` is not `⊥` as soon as `f` is not `⊤` at some point. -/
theorem quadConjugate_ne_bot {f : X → EReal} {x : X} (hx : f x ≠ ⊤)
    (φ : WithLp 2 (ℝ × X)) : quadConjugate f φ ≠ ⊥ :=
  fun h ↦ hx (quadConjugate_eq_bot_iff.1 h x)
/-- **Fenchel–Young inequality** in additive form. -/
theorem le_add_quadConjugate {f : X → EReal} {x : X} {φ : WithLp 2 (ℝ × X)}
    (hx : f x ≠ ⊥) (hφ : quadConjugate f φ ≠ ⊥) :
    (quadEval φ x : EReal) ≤ f x + quadConjugate f φ := by
  rcases eq_or_ne (f x) ⊤ with hx' | hx'
  · rw [hx', EReal.top_add_of_ne_bot hφ]; exact le_top
  · rw [add_comm]
    exact (EReal.sub_le_iff_le_add (.inl hx) (.inl hx')).1 (sub_le_quadConjugate f x φ)

/-- **Fenchel–Young inequality** between real representatives. -/
theorem le_toReal_add_toReal_quadConjugate {f : X → EReal} {x : X} {φ : WithLp 2 (ℝ × X)}
    (hx : f x ≠ ⊤) (hφ : quadConjugate f φ ≠ ⊤) :
    quadEval φ x ≤ (f x).toReal + (quadConjugate f φ).toReal := by
  have hbot : f x ≠ ⊥ := fun h ↦ hφ (quadConjugate_eq_top_of_eq_bot h φ)
  have h := le_add_quadConjugate hbot (quadConjugate_ne_bot hx φ)
  rwa [← EReal.coe_toReal hx hbot, ← EReal.coe_toReal hφ (quadConjugate_ne_bot hx φ),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at h

private def quadLiftExtend (f : X → EReal) (z : WithLp 2 (ℝ × X)) : EReal := by
  classical exact if z = quadLift (WithLp.ofLp z).2 then f (WithLp.ofLp z).2 else ⊤

private lemma quadConjugate_eq_fenchelConjugate (f : X → EReal) :
    quadConjugate f = TauCeti.fenchelConjugate (innerₗ (WithLp 2 (ℝ × X))) (quadLiftExtend f) := by
  classical
  ext φ; rw [quadConjugate_apply, TauCeti.fenchelConjugate_apply]
  refine le_antisymm (iSup_le fun x ↦ ?_) (iSup_le fun z ↦ ?_)
  · refine le_trans ?_ (le_iSup (fun z ↦ (innerₗ (WithLp 2 (ℝ × X)) z φ : EReal) -
      quadLiftExtend f z) (quadLift x))
    rw [innerₗ_apply_apply, real_inner_comm, ← quadEval_eq_inner]
    dsimp only [quadLiftExtend]
    rw [ite_eq_left_iff.2 fun hne ↦ absurd (by simp [quadLift_apply]) hne]; simp [quadLift_apply]
  · by_cases hz : z = quadLift (WithLp.ofLp z).2
    · refine le_trans ?_ (le_iSup (fun x ↦ (quadEval φ x : EReal) - f x) (WithLp.ofLp z).2)
      rw [show (innerₗ (WithLp 2 (ℝ × X)) z φ : ℝ) = quadEval φ (WithLp.ofLp z).2 by
        conv_lhs => rw [hz, innerₗ_apply_apply, real_inner_comm, ← quadEval_eq_inner],
        show quadLiftExtend f z = f (WithLp.ofLp z).2 by
        dsimp only [quadLiftExtend]; exact ite_eq_left_iff.2 fun hne ↦ absurd hz hne]
    · rw [show quadLiftExtend f z = ⊤ by
        dsimp only [quadLiftExtend]; exact ite_eq_right_iff.2 fun h ↦ absurd h hz, EReal.sub_top]
      exact bot_le

/-- The real epigraph `{(φ, r) | quadConjugate f φ ≤ r}` is convex on `WithLp 2 (ℝ × X) × ℝ`. -/
theorem convex_epigraph_quadConjugate (f : X → EReal) :
    Convex ℝ {p : WithLp 2 (ℝ × X) × ℝ | quadConjugate f p.1 ≤ (p.2 : EReal)} := by
  simpa only [quadConjugate_eq_fenchelConjugate] using
    TauCeti.convex_epigraph_fenchelConjugate (innerₗ (WithLp 2 (ℝ × X))) (quadLiftExtend f)
/-- `quadConjugate f` is lower semicontinuous on `WithLp 2 (ℝ × X)`. -/
theorem lowerSemicontinuous_quadConjugate (f : X → EReal) :
    LowerSemicontinuous (quadConjugate f) := by
  simpa only [quadConjugate_eq_fenchelConjugate] using
    TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ (quadLiftExtend f)
/-- **Biconjugate inequality**: `quadBiconjugate f ≤ f` everywhere on `X`. -/
theorem quadBiconjugate_le (f : X → EReal) : quadBiconjugate f ≤ f := fun x ↦
  iSup_le fun φ ↦ EReal.coe_sub_le_comm.1 (sub_le_quadConjugate f x φ)
/-- Every shifted quadratic minorant `x ↦ quadEval φ x + c` lies below `quadBiconjugate f`. -/
theorem coe_add_le_quadBiconjugate {f : X → EReal} {φ : WithLp 2 (ℝ × X)} {c : ℝ}
    (h : ∀ y : X, ((quadEval φ y + c : ℝ) : EReal) ≤ f y) (x : X) :
    ((quadEval φ x + c : ℝ) : EReal) ≤ quadBiconjugate f x := by
  have hconj : quadConjugate f φ ≤ ((-c : ℝ) : EReal) := quadConjugate_le fun y ↦ by
    rw [EReal.coe_sub_le_comm, ← EReal.coe_sub, sub_neg_eq_add]; exact h y
  refine le_trans ?_ (le_iSup (fun ψ ↦ (quadEval ψ x : EReal) - quadConjugate f ψ) φ)
  rw [← sub_neg_eq_add, EReal.coe_sub]; exact EReal.sub_le_sub le_rfl hconj
/-- Every `IsQuadConvex` function agrees with its `quadBiconjugate`. -/
theorem IsQuadConvex.quadBiconjugate_eq {f : X → EReal} (hf : IsQuadConvex f) :
    quadBiconjugate f = f := by
  refine le_antisymm (quadBiconjugate_le f) fun x ↦ ?_
  conv_lhs => rw [hf x]
  exact iSup₂_le fun φ hφ ↦ by
    simpa only [add_zero] using
      coe_add_le_quadBiconjugate (c := 0) (fun y ↦ by simpa only [add_zero] using hφ y) x
/-- `quadConjugate (quadBiconjugate f) = quadConjugate f`. -/
theorem quadConjugate_quadBiconjugate (f : X → EReal) :
    quadConjugate (quadBiconjugate f) = quadConjugate f := by
  ext φ; refine le_antisymm (quadConjugate_le fun x ↦ ?_) (quadConjugate_le fun x ↦ ?_)
  · rw [EReal.coe_sub_le_comm]
    exact le_iSup (fun ψ ↦ (quadEval ψ x : EReal) - quadConjugate f ψ) φ
  · exact (EReal.sub_le_sub le_rfl (quadBiconjugate_le f x)).trans
      (sub_le_quadConjugate (quadBiconjugate f) x φ)
/-- `quadBiconjugate` is idempotent: `quadBiconjugate (quadBiconjugate f) = quadBiconjugate f`. -/
theorem quadBiconjugate_quadBiconjugate (f : X → EReal) :
    quadBiconjugate (quadBiconjugate f) = quadBiconjugate f := by
  ext x; simp only [quadBiconjugate_apply, quadConjugate_quadBiconjugate]
/-- Constant-shifted quadratic convexity (`Φ_{lsc}^ℝ + ℝ`-convexity). -/
def IsShiftedQuadConvex (f : X → EReal) : Prop := ∀ x : X, f x =
  ⨆ p ∈ {p : WithLp 2 (ℝ × X) × ℝ | ∀ y : X, ((quadEval p.1 y + p.2 : ℝ) : EReal) ≤ f y},
    ((quadEval p.1 x + p.2 : ℝ) : EReal)
theorem isShiftedQuadConvex_def (f : X → EReal) : IsShiftedQuadConvex f ↔ ∀ x : X, f x =
    ⨆ p ∈ {p : WithLp 2 (ℝ × X) × ℝ | ∀ y : X, ((quadEval p.1 y + p.2 : ℝ) : EReal) ≤ f y},
      ((quadEval p.1 x + p.2 : ℝ) : EReal) := Iff.rfl
@[simp, grind =]
theorem isShiftedQuadConvex_iff {f : X → EReal} : IsShiftedQuadConvex f ↔ ∀ x : X, f x =
    ⨆ p ∈ {p : WithLp 2 (ℝ × X) × ℝ | ∀ y : X, ((quadEval p.1 y + p.2 : ℝ) : EReal) ≤ f y},
      ((quadEval p.1 x + p.2 : ℝ) : EReal) := Iff.rfl

/-- Any `IsQuadConvex` function is `IsShiftedQuadConvex`. -/
theorem IsQuadConvex.isShiftedQuadConvex {f : X → EReal} (hf : IsQuadConvex f) :
    IsShiftedQuadConvex f := by
  intro x; refine le_antisymm ?_ (iSup₂_le fun p hp ↦ hp x)
  conv_lhs => rw [hf x]
  refine iSup₂_le fun φ hφ ↦ le_trans (by simp)
    (le_biSup (fun p : WithLp 2 (ℝ × X) × ℝ ↦ ((quadEval p.1 x + p.2 : ℝ) : EReal))
      (i := (φ, (0 : ℝ))) fun y ↦ by simpa using hφ y)

private lemma quadBiconjugate_eq_iSup_shifted (f : X → EReal) (x : X) :
    quadBiconjugate f x =
      ⨆ p ∈ {p : WithLp 2 (ℝ × X) × ℝ | ∀ y : X, ((quadEval p.1 y + p.2 : ℝ) : EReal) ≤ f y},
        ((quadEval p.1 x + p.2 : ℝ) : EReal) := by
  let S : Set (WithLp 2 (ℝ × X) × ℝ) :=
    {p | ∀ y : X, ((quadEval p.1 y + p.2 : ℝ) : EReal) ≤ f y}
  refine le_antisymm ?_ (iSup₂_le fun p hp ↦ coe_add_le_quadBiconjugate hp x)
  rw [quadBiconjugate_apply]; refine iSup_le fun φ ↦ ?_
  generalize hq : quadConjugate f φ = z
  induction z with
  | top => simp
  | bot =>
    rw [EReal.coe_sub_bot]
    refine le_of_le_of_eq le_top ((EReal.eq_top_iff_forall_lt _).2 fun M ↦ ?_).symm
    have hmem : (φ, M - quadEval φ x + 1) ∈ S := fun y ↦ by
      simp [quadConjugate_eq_bot_iff.1 hq y]
    exact (EReal.coe_lt_coe_iff.2 (show M < quadEval φ x + (M - quadEval φ x + 1) by linarith))
      |>.trans_le (le_biSup (fun p : WithLp 2 (ℝ × X) × ℝ ↦ ((quadEval p.1 x + p.2 : ℝ) : EReal))
        hmem)
  | coe r =>
    have hmem : (φ, -r) ∈ S := fun y ↦ by
      have hsub := sub_le_quadConjugate f y φ
      rw [hq, EReal.coe_sub_le_comm, ← EReal.coe_sub] at hsub; simpa [sub_eq_add_neg] using hsub
    have hle :=
      le_biSup (fun p : WithLp 2 (ℝ × X) × ℝ ↦ ((quadEval p.1 x + p.2 : ℝ) : EReal)) hmem
    dsimp only at hle; rwa [← sub_eq_add_neg, EReal.coe_sub] at hle

/-- Every biconjugate `quadBiconjugate f` is `IsShiftedQuadConvex`. -/
theorem isShiftedQuadConvex_quadBiconjugate (f : X → EReal) :
    IsShiftedQuadConvex (quadBiconjugate f) := fun x ↦ by
  rw [← quadBiconjugate_eq_iSup_shifted, quadBiconjugate_quadBiconjugate]

/-- A function is `IsShiftedQuadConvex` if and only if it equals its `quadBiconjugate`. -/
theorem isShiftedQuadConvex_iff_quadBiconjugate_eq (f : X → EReal) :
    IsShiftedQuadConvex f ↔ quadBiconjugate f = f := by
  refine ⟨fun hf ↦ funext fun x ↦ ?_, fun h ↦ ?_⟩
  · rw [quadBiconjugate_eq_iSup_shifted, ← hf x]
  · rw [← h]; exact isShiftedQuadConvex_quadBiconjugate f

end QuadConjugate

/-! ### Example 2.2: Quadratic conjugate of `c * ‖x‖ ^ 2` -/

section Example2_2

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Explicit conjugate of `c * ‖x‖ ^ 2` when `a > -c`. -/
theorem quadConjugate_mul_norm_sq_of_lt {c : ℝ} {φ : WithLp 2 (ℝ × X)}
    (ha : -c < (WithLp.ofLp φ).1) :
    quadConjugate (fun x : X ↦ ((c * ‖x‖ ^ 2 : ℝ) : EReal)) φ =
      ((‖(WithLp.ofLp φ).2‖ ^ 2 / (4 * ((WithLp.ofLp φ).1 + c)) : ℝ) : EReal) := by
  set a := (WithLp.ofLp φ).1; set u := (WithLp.ofLp φ).2
  have hac : 0 < a + c := by linarith
  have hid (x : X) : quadEval φ x - c * ‖x‖ ^ 2 =
      ‖u‖ ^ 2 / (4 * (a + c)) - (a + c) * ‖x - (2 * (a + c))⁻¹ • u‖ ^ 2 := by
    have hne : (WithLp.ofLp φ).1 + c ≠ 0 := hac.ne'
    simp only [quadEval_apply, norm_sub_sq_real, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, sq_abs, mul_pow]
    rw [real_inner_comm x u]; dsimp only [a, u]; field_simp [hne]; ring
  refine le_antisymm (quadConjugate_le fun x ↦ ?_) ?_
  · rw [← EReal.coe_sub, EReal.coe_le_coe_iff, hid x]
    linarith [(by positivity : 0 ≤ (a + c) * ‖x - (2 * (a + c))⁻¹ • u‖ ^ 2)]
  · refine le_trans ?_
      (sub_le_quadConjugate (fun x : X ↦ ((c * ‖x‖ ^ 2 : ℝ) : EReal)) ((2 * (a + c))⁻¹ • u) φ)
    rw [← EReal.coe_sub, hid, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero]

/-- Explicit conjugate of `c * ‖x‖ ^ 2` when `a = -c` and `u = 0`. -/
theorem quadConjugate_mul_norm_sq_of_eq_zero {c : ℝ} {φ : WithLp 2 (ℝ × X)}
    (ha : (WithLp.ofLp φ).1 = -c) (hu : (WithLp.ofLp φ).2 = 0) :
    quadConjugate (fun x : X ↦ ((c * ‖x‖ ^ 2 : ℝ) : EReal)) φ = 0 := by
  have hterm (x : X) : (quadEval φ x : EReal) - ((c * ‖x‖ ^ 2 : ℝ) : EReal) = 0 := by
    rw [← EReal.coe_sub, quadEval_apply, ha, hu, inner_zero_left]; simp
  simp only [quadConjugate_apply, hterm, iSup_const]

/-- Explicit conjugate of `c * ‖x‖ ^ 2` when `a = -c` and `u ≠ 0`. -/
theorem quadConjugate_mul_norm_sq_of_eq_ne {c : ℝ} {φ : WithLp 2 (ℝ × X)}
    (ha : (WithLp.ofLp φ).1 = -c) (hu : (WithLp.ofLp φ).2 ≠ 0) :
    quadConjugate (fun x : X ↦ ((c * ‖x‖ ^ 2 : ℝ) : EReal)) φ = ⊤ := by
  refine (EReal.eq_top_iff_forall_lt _).2 fun M ↦ ?_
  set u := (WithLp.ofLp φ).2; set t : ℝ := (|M| + 1) / ‖u‖ ^ 2
  have hu2 : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hu)
  have hval : quadEval φ (t • u) - c * ‖t • u‖ ^ 2 = |M| + 1 := by
    simp only [quadEval_apply, ha, real_inner_smul_right]
    change -(-c) * ‖t • u‖ ^ 2 + t * ⟪u, u⟫_ℝ - c * ‖t • u‖ ^ 2 = |M| + 1
    rw [real_inner_self_eq_norm_sq, show t * ‖u‖ ^ 2 = |M| + 1 from div_mul_cancel₀ _ hu2.ne']
    linarith
  have hlt : M < quadEval φ (t • u) - c * ‖t • u‖ ^ 2 := by rw [hval]; linarith [le_abs_self M]
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 hlt) ?_
  rw [EReal.coe_sub]; exact sub_le_quadConjugate (fun x : X ↦ ((c * ‖x‖ ^ 2 : ℝ) : EReal)) (t • u) φ

/-- Explicit conjugate of `c * ‖x‖ ^ 2` when `a < -c` on a nontrivial space. -/
theorem quadConjugate_mul_norm_sq_of_gt [Nontrivial X] {c : ℝ} {φ : WithLp 2 (ℝ × X)}
    (ha : (WithLp.ofLp φ).1 < -c) :
    quadConjugate (fun x : X ↦ ((c * ‖x‖ ^ 2 : ℝ) : EReal)) φ = ⊤ := by
  refine (EReal.eq_top_iff_forall_lt _).2 fun M ↦ ?_
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  set a := (WithLp.ofLp φ).1; set u := (WithLp.ofLp φ).2
  set A : ℝ := -(a + c) * ‖v‖ ^ 2; set B : ℝ := ⟪u, v⟫_ℝ
  have hA : 0 < A := mul_pos (by linarith) (sq_pos_of_pos (norm_pos_iff.2 hv))
  set t : ℝ := max 1 ((|M| + |B| + 1) / A)
  have htA : |M| + |B| + 1 ≤ A * t := (div_le_iff₀' hA).1 (le_max_right _ _)
  have hval : quadEval φ (t • v) - c * ‖t • v‖ ^ 2 = A * t ^ 2 + B * t := by
    simp only [quadEval_apply, real_inner_smul_right, norm_smul, Real.norm_eq_abs, sq_abs, mul_pow]
    dsimp only [a, u, A, B]; ring
  have hlt : M < quadEval φ (t • v) - c * ‖t • v‖ ^ 2 := by
    rw [hval]
    have h1 : |M| + 1 ≤ A * t + B := by linarith [neg_le_abs B]
    have h2 : |M| + 1 ≤ (A * t + B) * t := by
      simpa only [mul_one] using
        mul_le_mul h1 (le_max_left _ _) zero_le_one (by linarith [abs_nonneg M])
    nlinarith [le_abs_self M]
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 hlt) ?_; rw [EReal.coe_sub]
  exact sub_le_quadConjugate (fun x : X ↦ ((c * ‖x‖ ^ 2 : ℝ) : EReal)) (t • v) φ

/-- **Example 2.2**: explicit case-split formula for the quadratic conjugate of `x ↦ c * ‖x‖ ^ 2`
on any nontrivial real inner product space. -/
theorem quadConjugate_mul_norm_sq [Nontrivial X] (c : ℝ) (φ : WithLp 2 (ℝ × X)) :
    (-c < (WithLp.ofLp φ).1 →
      quadConjugate (fun x : X ↦ ((c * ‖x‖ ^ 2 : ℝ) : EReal)) φ =
        ((‖(WithLp.ofLp φ).2‖ ^ 2 / (4 * ((WithLp.ofLp φ).1 + c)) : ℝ) : EReal)) ∧
    ((WithLp.ofLp φ).1 = -c ∧ (WithLp.ofLp φ).2 = 0 →
      quadConjugate (fun x : X ↦ ((c * ‖x‖ ^ 2 : ℝ) : EReal)) φ = 0) ∧
    ((WithLp.ofLp φ).1 = -c ∧ (WithLp.ofLp φ).2 ≠ 0 →
      quadConjugate (fun x : X ↦ ((c * ‖x‖ ^ 2 : ℝ) : EReal)) φ = ⊤) ∧
    ((WithLp.ofLp φ).1 < -c →
      quadConjugate (fun x : X ↦ ((c * ‖x‖ ^ 2 : ℝ) : EReal)) φ = ⊤) :=
  ⟨quadConjugate_mul_norm_sq_of_lt, fun h ↦ quadConjugate_mul_norm_sq_of_eq_zero h.1 h.2,
    fun h ↦ quadConjugate_mul_norm_sq_of_eq_ne h.1 h.2, quadConjugate_mul_norm_sq_of_gt⟩

end Example2_2

/-! ### Quadratic and primal subdifferentials -/

section Subdifferential

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The `Φ_{lsc}^ℝ`-subdifferential `∂_{lsc}^ℝ f(x₀)`. -/
def quadSubdifferential (f : X → EReal) (x₀ : X) : Set (WithLp 2 (ℝ × X)) :=
  {φ | f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤ ∧ ∀ y : X, f x₀ + ((quadEval φ y - quadEval φ x₀ : ℝ) : EReal) ≤ f y}
theorem quadSubdifferential_def (f : X → EReal) (x₀ : X) : quadSubdifferential f x₀ =
    {φ | f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤ ∧
      ∀ y : X, f x₀ + ((quadEval φ y - quadEval φ x₀ : ℝ) : EReal) ≤ f y} := rfl
@[simp, grind =]
theorem mem_quadSubdifferential_iff {f : X → EReal} {x₀ : X} {φ : WithLp 2 (ℝ × X)} :
    φ ∈ quadSubdifferential f x₀ ↔ f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤ ∧
      ∀ y : X, f x₀ + ((quadEval φ y - quadEval φ x₀ : ℝ) : EReal) ≤ f y := Iff.rfl
/-- The `X`-subdifferential `∂_X h(φ₀)`. -/
def primalSubdifferential (h : WithLp 2 (ℝ × X) → EReal) (φ₀ : WithLp 2 (ℝ × X)) : Set X :=
  {x | h φ₀ ≠ ⊥ ∧ h φ₀ ≠ ⊤ ∧
    ∀ φ : WithLp 2 (ℝ × X), h φ₀ + ((quadEval φ x - quadEval φ₀ x : ℝ) : EReal) ≤ h φ}
theorem primalSubdifferential_def (h : WithLp 2 (ℝ × X) → EReal) (φ₀ : WithLp 2 (ℝ × X)) :
    primalSubdifferential h φ₀ = {x | h φ₀ ≠ ⊥ ∧ h φ₀ ≠ ⊤ ∧
      ∀ φ : WithLp 2 (ℝ × X), h φ₀ + ((quadEval φ x - quadEval φ₀ x : ℝ) : EReal) ≤ h φ} := rfl
@[simp, grind =]
theorem mem_primalSubdifferential_iff {h : WithLp 2 (ℝ × X) → EReal} {φ₀ : WithLp 2 (ℝ × X)}
    {x : X} : x ∈ primalSubdifferential h φ₀ ↔ h φ₀ ≠ ⊥ ∧ h φ₀ ≠ ⊤ ∧
      ∀ φ : WithLp 2 (ℝ × X), h φ₀ + ((quadEval φ x - quadEval φ₀ x : ℝ) : EReal) ≤ h φ := Iff.rfl

/-- `x ∈ primalSubdifferential h φ₀` iff `quadLift x ∈ TauCeti.subdifferential` of `h` at `φ₀`. -/
theorem mem_primalSubdifferential_iff_quadLift_mem_subdifferential
    {h : WithLp 2 (ℝ × X) → EReal} {φ₀ : WithLp 2 (ℝ × X)} {x : X} :
    x ∈ primalSubdifferential h φ₀ ↔
      quadLift x ∈ TauCeti.subdifferential (innerₗ (WithLp 2 (ℝ × X))) h φ₀ := by
  simp only [mem_primalSubdifferential_iff, TauCeti.mem_subdifferential_iff, innerₗ_apply_apply,
    ← quadEval_eq_inner, quadEval_sub]

/-- Real-representative characterization of `quadSubdifferential`. -/
theorem mem_quadSubdifferential_iff_forall_toReal_add_le {f : X → EReal} (hbot : ∀ y, f y ≠ ⊥)
    {x₀ : X} (hx₀ : f x₀ ≠ ⊤) {φ : WithLp 2 (ℝ × X)} :
    φ ∈ quadSubdifferential f x₀ ↔
      ∀ y : X, f y ≠ ⊤ → (f x₀).toReal + (quadEval φ y - quadEval φ x₀) ≤ (f y).toReal := by
  have key (y) (hy : f y ≠ ⊤) : (f x₀ + ((quadEval φ y - quadEval φ x₀ : ℝ) : EReal) ≤ f y ↔
      (f x₀).toReal + (quadEval φ y - quadEval φ x₀) ≤ (f y).toReal) := by
    conv_lhs => rw [← EReal.coe_toReal hx₀ (hbot x₀), ← EReal.coe_toReal hy (hbot y)]
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  rw [mem_quadSubdifferential_iff]
  refine ⟨fun h y hy ↦ (key y hy).1 (h.2.2 y), fun h ↦ ⟨hbot x₀, hx₀, fun y ↦ ?_⟩⟩
  rcases eq_or_ne (f y) ⊤ with hy | hy
  · rw [hy]; exact le_top
  · exact (key y hy).2 (h y hy)

private lemma mem_quadSubdifferential_iff_forall_sub_le {f : X → EReal} {x₀ : X} {r : ℝ}
    (hr : f x₀ = r) {φ : WithLp 2 (ℝ × X)} : φ ∈ quadSubdifferential f x₀ ↔
      ∀ y : X, (quadEval φ y : EReal) - f y ≤ ((quadEval φ x₀ - r : ℝ) : EReal) := by
  rw [mem_quadSubdifferential_iff, hr]
  simp only [ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top, not_false_eq_true, true_and]
  refine forall_congr' fun y ↦ ?_
  rw [EReal.coe_sub_le_comm, ← EReal.coe_add, ← EReal.coe_sub,
    show r + (quadEval φ y - quadEval φ x₀) = quadEval φ y - (quadEval φ x₀ - r) by ring]
/-- **Fenchel–Young equality characterization of `quadSubdifferential`**. -/
theorem mem_quadSubdifferential_iff_add_quadConjugate_eq {f : X → EReal} {x : X}
    {φ : WithLp 2 (ℝ × X)} :
    φ ∈ quadSubdifferential f x ↔ f x + quadConjugate f φ = (quadEval φ x : EReal) := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r := ⟨(f x).toReal, (EReal.coe_toReal h.2.1 h.1).symm⟩
    have hconj : quadConjugate f φ = ((quadEval φ x - r : ℝ) : EReal) :=
      le_antisymm (quadConjugate_le ((mem_quadSubdifferential_iff_forall_sub_le hr).1 h))
        (by rw [EReal.coe_sub, ← hr]; exact sub_le_quadConjugate f x φ)
    rw [hconj, hr, ← EReal.coe_add, add_sub_cancel]
  · intro h
    have hbot : f x ≠ ⊥ := fun hx ↦ by rw [hx, EReal.bot_add] at h; exact EReal.coe_ne_bot _ h.symm
    have htop : f x ≠ ⊤ := fun hx ↦ by
      rw [hx] at h; rcases eq_or_ne (quadConjugate f φ) ⊥ with hφ | hφ
      · rw [hφ, EReal.add_bot] at h; exact EReal.coe_ne_bot _ h.symm
      · rw [EReal.top_add_of_ne_bot hφ] at h; exact EReal.coe_ne_top _ h.symm
    obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r := ⟨(f x).toReal, (EReal.coe_toReal htop hbot).symm⟩
    have hconj : quadConjugate f φ = ((quadEval φ x - r : ℝ) : EReal) := by
      rw [hr] at h; rw [EReal.coe_sub, ← h, EReal.add_sub_cancel_left]
    exact (mem_quadSubdifferential_iff_forall_sub_le hr).2 fun y ↦
      hconj ▸ sub_le_quadConjugate f y φ
/-- Adding `quadEval ψ` to `f` translates `quadSubdifferential` by `ψ`. -/
theorem mem_quadSubdifferential_add_quadEval_iff {f : X → EReal} (ψ : WithLp 2 (ℝ × X))
    {x : X} {φ : WithLp 2 (ℝ × X)} :
    φ ∈ quadSubdifferential (fun z ↦ f z + (quadEval ψ z : EReal)) x ↔
      φ - ψ ∈ quadSubdifferential f x := by
  rcases eq_or_ne (f x) ⊥ with hbot | hbot
  · exact iff_of_false (fun h ↦ by
      have h1 := h.1; dsimp only at h1; rw [hbot, EReal.bot_add] at h1; exact h1 rfl) (·.1 hbot)
  rcases eq_or_ne (f x) ⊤ with htop | htop
  · exact iff_of_false (fun h ↦ by
      have h2 := h.2.1; dsimp only at h2; rw [htop, EReal.top_add_coe] at h2; exact h2 rfl)
      (·.2.1 htop)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r := ⟨(f x).toReal, (EReal.coe_toReal htop hbot).symm⟩
  simp only [mem_quadSubdifferential_iff, hr, ← EReal.coe_add, ne_eq, EReal.coe_ne_bot,
    EReal.coe_ne_top, not_false_eq_true, true_and]
  refine forall_congr' fun y ↦ ?_; generalize f y = z
  induction z with
  | bot => simp only [EReal.bot_add, le_bot_iff, EReal.coe_ne_bot]
  | top => simp only [EReal.top_add_coe, le_top]
  | coe s =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, quadEval_sub, quadEval_sub]
    constructor <;> intro h <;> linarith
/-- Adding a linear tilt `⟪v, ·⟫_ℝ` to `f` translates `quadSubdifferential` by
`WithLp.toLp 2 (0, v)`. -/
theorem mem_quadSubdifferential_add_inner_iff {f : X → EReal} (v : X) {x : X}
    {φ : WithLp 2 (ℝ × X)} :
    φ ∈ quadSubdifferential (fun z ↦ f z + (⟪v, z⟫_ℝ : EReal)) x ↔
      φ - WithLp.toLp 2 (0, v) ∈ quadSubdifferential f x := by
  simpa only [quadEval_toLp_zero] using
    mem_quadSubdifferential_add_quadEval_iff (f := f) (WithLp.toLp 2 (0, v)) (x := x) (φ := φ)
end Subdifferential

/-! ### Proposition 2.4: Subgradient properties and conjugate reciprocity -/

section Proposition2_4

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- **Proposition 2.4(i), pointwise**: if `quadSubdifferential f x` is nonempty, then
`quadBiconjugate f x = f x`. -/
theorem quadBiconjugate_eq_of_nonempty_quadSubdifferential {f : X → EReal} {x : X}
    (hne : (quadSubdifferential f x).Nonempty) : quadBiconjugate f x = f x := by
  obtain ⟨φ, hφ⟩ := hne; have heq := mem_quadSubdifferential_iff_add_quadConjugate_eq.1 hφ
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r := ⟨(f x).toReal, (EReal.coe_toReal hφ.2.1 hφ.1).symm⟩
  have hconj : quadConjugate f φ = ((quadEval φ x - r : ℝ) : EReal) := by
    rw [hr] at heq; rw [EReal.coe_sub, ← heq, EReal.add_sub_cancel_left]
  refine le_antisymm (quadBiconjugate_le f x)
    (le_trans ?_ (le_iSup (fun ψ ↦ (quadEval ψ x : EReal) - quadConjugate f ψ) φ))
  rw [hconj, hr, ← EReal.coe_sub]; simp
/-- **Proposition 2.4(i), domain**: if `quadSubdifferential f x` is nonempty on `{x | f x ≠ ⊤}`,
then `quadBiconjugate f` agrees with `f` on `{x | f x ≠ ⊤}`. -/
theorem eqOn_quadBiconjugate_of_forall_nonempty_quadSubdifferential {f : X → EReal}
    (h : ∀ x : X, f x ≠ ⊤ → (quadSubdifferential f x).Nonempty) :
    Set.EqOn (quadBiconjugate f) f {x : X | f x ≠ ⊤} := fun x hx ↦
  quadBiconjugate_eq_of_nonempty_quadSubdifferential (h x hx)
/-- **Proposition 2.4(ii)**: for every `φ ∈ quadSubdifferential f x`,
`f x + quadConjugate f φ = quadEval φ x`. -/
theorem add_quadConjugate_eq_of_mem_quadSubdifferential {f : X → EReal} {x : X}
    {φ : WithLp 2 (ℝ × X)} (h : φ ∈ quadSubdifferential f x) :
    f x + quadConjugate f φ = (quadEval φ x : EReal) :=
  mem_quadSubdifferential_iff_add_quadConjugate_eq.1 h
/-- **Proposition 2.4(iii)**: for proper `f`, `0 ∈ quadSubdifferential f x` iff
`IsMinOn f Set.univ x`. -/
theorem zero_mem_quadSubdifferential_iff_isMinOn {f : X → EReal} (hproper : TauCeti.IsProper f)
    (x : X) : (0 : WithLp 2 (ℝ × X)) ∈ quadSubdifferential f x ↔ IsMinOn f Set.univ x := by
  rw [mem_quadSubdifferential_iff, isMinOn_univ_iff]
  simp only [quadEval_zero, sub_self, EReal.coe_zero, add_zero]
  exact ⟨(·.2.2), fun h ↦
    ⟨hproper.ne_bot x, let ⟨x₀, hx₀⟩ := hproper.exists_ne_top; ne_top_of_le_ne_top hx₀ (h x₀), h⟩⟩
/-- **Conjugate-subgradient reciprocity** at any point where `quadBiconjugate f x = f x`. -/
theorem mem_quadSubdifferential_iff_mem_primalSubdifferential_of_eq {f : X → EReal} {x : X}
    {φ : WithLp 2 (ℝ × X)} (hx : quadBiconjugate f x = f x) :
    φ ∈ quadSubdifferential f x ↔ x ∈ primalSubdifferential (quadConjugate f) φ := by
  constructor
  · intro hφ; have hfy := add_quadConjugate_eq_of_mem_quadSubdifferential hφ
    obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r := ⟨(f x).toReal, (EReal.coe_toReal hφ.2.1 hφ.1).symm⟩
    have hconj : quadConjugate f φ = ((quadEval φ x - r : ℝ) : EReal) := by
      rw [hr] at hfy; rw [EReal.coe_sub, ← hfy, EReal.add_sub_cancel_left]
    refine ⟨by rw [hconj]; exact EReal.coe_ne_bot _, by rw [hconj]; exact EReal.coe_ne_top _,
      fun ψ ↦ ?_⟩
    rw [hconj, ← EReal.coe_add]; have hsub := sub_le_quadConjugate f x ψ
    rw [hr, ← EReal.coe_sub] at hsub
    exact le_trans (EReal.coe_le_coe_iff.2 (by ring_nf; exact le_rfl)) hsub
  · intro hx'
    obtain ⟨s, hs⟩ : ∃ s : ℝ, quadConjugate f φ = s :=
      ⟨(quadConjugate f φ).toReal, (EReal.coe_toReal hx'.2.1 hx'.1).symm⟩
    have hle : f x ≤ ((quadEval φ x - s : ℝ) : EReal) := by
      rw [← hx, quadBiconjugate_apply]; refine iSup_le fun ψ ↦ ?_
      have hψ := hx'.2.2 ψ; rw [hs] at hψ
      rcases eq_or_ne (quadConjugate f ψ) ⊥ with hq | hq
      · rw [hq, le_bot_iff, EReal.add_eq_bot_iff] at hψ
        exact absurd hψ (not_or.2 ⟨EReal.coe_ne_bot _, EReal.coe_ne_bot _⟩)
      · rcases eq_or_ne (quadConjugate f ψ) ⊤ with hq' | hq'
        · rw [hq', EReal.sub_top]; exact bot_le
        · obtain ⟨t, ht⟩ : ∃ t : ℝ, quadConjugate f ψ = t :=
            ⟨(quadConjugate f ψ).toReal, (EReal.coe_toReal hq' hq).symm⟩
          rw [ht, ← EReal.coe_add, EReal.coe_le_coe_iff] at hψ
          rw [ht, ← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith
    have hge := le_add_quadConjugate (x := x)
      (fun hfx ↦ hx'.2.1 (quadConjugate_eq_top_of_eq_bot hfx φ)) hx'.1
    rw [hs] at hge; rw [mem_quadSubdifferential_iff_add_quadConjugate_eq, hs]
    exact le_antisymm ((add_le_add hle le_rfl).trans_eq (by rw [← EReal.coe_add, sub_add_cancel]))
      hge
/-- **Proposition 2.4(iv)**: if `f` is `IsQuadConvex`, then
`φ ∈ quadSubdifferential f x ↔ x ∈ primalSubdifferential (quadConjugate f) φ`. -/
theorem mem_quadSubdifferential_iff_mem_primalSubdifferential {f : X → EReal}
    (hf : IsQuadConvex f) {x : X} {φ : WithLp 2 (ℝ × X)} :
    φ ∈ quadSubdifferential f x ↔ x ∈ primalSubdifferential (quadConjugate f) φ :=
  mem_quadSubdifferential_iff_mem_primalSubdifferential_of_eq (congrFun hf.quadBiconjugate_eq x)

end Proposition2_4

/-! ### Example 2.5: Duality-map subdifferential of `(2 * γ)⁻¹ * ‖x‖ ^ 2` -/

section Example2_5

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private lemma quadSubdifferential_half_inv_mul_norm_sq_expand {γ : ℝ} (hγ : 0 < γ) (x₀ y : X)
    (φ : WithLp 2 (ℝ × X)) :
    (2 * γ)⁻¹ * ‖y‖ ^ 2 - ((2 * γ)⁻¹ * ‖x₀‖ ^ 2 + (quadEval φ y - quadEval φ x₀)) =
      ((2 * γ)⁻¹ + (WithLp.ofLp φ).1) * ‖y - x₀‖ ^ 2 +
        ⟪(γ⁻¹ + 2 * (WithLp.ofLp φ).1) • x₀ - (WithLp.ofLp φ).2, y - x₀⟫_ℝ := by
  have hnorm : ‖y‖ ^ 2 - ‖x₀‖ ^ 2 = 2 * ⟪x₀, y - x₀⟫_ℝ + ‖y - x₀‖ ^ 2 := by
    (conv_lhs => rw [show y = x₀ + (y - x₀) by abel, norm_add_sq_real]); ring
  simp only [quadEval_apply, inner_sub_left, real_inner_smul_left, inner_sub_right]
  have hdiff : (2 * γ)⁻¹ * ‖y‖ ^ 2 - ((2 * γ)⁻¹ * ‖x₀‖ ^ 2 + (-(WithLp.ofLp φ).1 * ‖y‖ ^ 2 +
      ⟪(WithLp.ofLp φ).2, y⟫_ℝ - (-(WithLp.ofLp φ).1 * ‖x₀‖ ^ 2 +
      ⟪(WithLp.ofLp φ).2, x₀⟫_ℝ))) = ((2 * γ)⁻¹ + (WithLp.ofLp φ).1) * (‖y‖ ^ 2 - ‖x₀‖ ^ 2) -
      (⟪(WithLp.ofLp φ).2, y⟫_ℝ - ⟪(WithLp.ofLp φ).2, x₀⟫_ℝ) := by ring
  rw [hdiff, hnorm, inner_sub_right]; have hγne : γ ≠ 0 := hγ.ne'; field_simp; ring
/-- Reverse inclusion of **Example 2.5** (valid without `[Nontrivial X]`). -/
theorem mem_quadSubdifferential_half_inv_mul_norm_sq_of_eq {γ : ℝ} (hγ : 0 < γ) {x₀ : X}
    {φ : WithLp 2 (ℝ × X)} (hu : (WithLp.ofLp φ).2 = (γ⁻¹ + 2 * (WithLp.ofLp φ).1) • x₀)
    (ha : -1 ≤ 2 * γ * (WithLp.ofLp φ).1) :
    φ ∈ quadSubdifferential (fun x : X ↦ (((2 * γ)⁻¹ * ‖x‖ ^ 2 : ℝ) : EReal)) x₀ := by
  simp only [mem_quadSubdifferential_iff, ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top,
    not_false_eq_true, true_and, ← EReal.coe_add, EReal.coe_le_coe_iff]
  intro y
  have hnonneg : 0 ≤ (2 * γ)⁻¹ + (WithLp.ofLp φ).1 := by
    rw [show (2 * γ)⁻¹ + (WithLp.ofLp φ).1 = (1 + 2 * γ * (WithLp.ofLp φ).1) / (2 * γ) by
      field_simp [hγ.ne']]; exact div_nonneg (by linarith) (by positivity)
  have hexp := quadSubdifferential_half_inv_mul_norm_sq_expand hγ x₀ y φ
  rw [hu, sub_self, inner_zero_left, add_zero] at hexp
  linarith [mul_nonneg hnonneg (sq_nonneg ‖y - x₀‖)]
/-- **Example 2.5**: explicit characterization of `∂_{lsc}^ℝ ((2γ)⁻¹‖·‖²)(x₀)` for `γ > 0`. -/
theorem mem_quadSubdifferential_half_inv_mul_norm_sq_iff [Nontrivial X] {γ : ℝ} (hγ : 0 < γ)
    (x₀ : X) (φ : WithLp 2 (ℝ × X)) :
    φ ∈ quadSubdifferential (fun x : X ↦ (((2 * γ)⁻¹ * ‖x‖ ^ 2 : ℝ) : EReal)) x₀ ↔
      (WithLp.ofLp φ).2 = (γ⁻¹ + 2 * (WithLp.ofLp φ).1) • x₀ ∧
        -1 ≤ 2 * γ * (WithLp.ofLp φ).1 := by
  refine ⟨fun h ↦ ?_, fun ⟨hu, ha⟩ ↦ mem_quadSubdifferential_half_inv_mul_norm_sq_of_eq hγ hu ha⟩
  simp only [mem_quadSubdifferential_iff, ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top,
    not_false_eq_true, true_and, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  have hquad (z : X) : 0 ≤ ((2 * γ)⁻¹ + (WithLp.ofLp φ).1) * ‖z‖ ^ 2 +
      ⟪(γ⁻¹ + 2 * (WithLp.ofLp φ).1) • x₀ - (WithLp.ofLp φ).2, z⟫_ℝ := by
    have hexp := quadSubdifferential_half_inv_mul_norm_sq_expand hγ x₀ (x₀ + z) φ
    simp only [add_sub_cancel_left] at hexp; linarith [h (x₀ + z)]
  set c := (2 * γ)⁻¹ + (WithLp.ofLp φ).1
  set w := (γ⁻¹ + 2 * (WithLp.ofLp φ).1) • x₀ - (WithLp.ofLp φ).2
  have hc : 0 ≤ c := by
    obtain ⟨v, hv⟩ := exists_ne (0 : X); have hp := hquad v; have hm := hquad (-v)
    rw [norm_neg, inner_neg_right] at hm; nlinarith [sq_pos_of_pos (norm_pos_iff.2 hv)]
  have hw : w = 0 := by
    set t := (2 * (c + 1))⁻¹; have ht_pos : 0 < t := by positivity
    have htw := hquad (-t • w)
    rw [norm_smul, norm_neg, Real.norm_of_nonneg ht_pos.le, mul_pow,
      real_inner_smul_right, real_inner_self_eq_norm_sq] at htw
    have hdiv : 0 ≤ (c * t - 1) * ‖w‖ ^ 2 := by
      rw [show c * (t ^ 2 * ‖w‖ ^ 2) + -t * ‖w‖ ^ 2 = t * ((c * t - 1) * ‖w‖ ^ 2) by ring] at htw
      exact nonneg_of_mul_nonneg_right htw ht_pos
    have hct : c * t < 1 := by
      rw [show c * t = c / (2 * (c + 1)) by simp [t, div_eq_mul_inv], div_lt_one (by positivity)]
      linarith
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 (by nlinarith [sq_nonneg ‖w‖]))
  refine ⟨(sub_eq_zero.1 hw).symm, ?_⟩
  have h1 : 0 ≤ (1 + 2 * γ * (WithLp.ofLp φ).1) / (2 * γ) := by
    rwa [← show c = (1 + 2 * γ * (WithLp.ofLp φ).1) / (2 * γ) by simp only [c]; field_simp [hγ.ne']]
  linarith [(div_nonneg_iff.1 h1).elim (·.1) (fun h ↦ by linarith)]
end Example2_5

/-! ### Non-vacuity and errata witnesses -/

section Witnesses

/-- Negative witness (line 290): `f(x) = -|x| ^ (3 / 2)` on `ℝ` has empty quadratic
subdifferential at `0`. -/
theorem quadSubdifferential_neg_abs_rpow_three_halves_empty :
    quadSubdifferential (fun x : ℝ ↦ ((-(|x| ^ (3 / 2 : ℝ)) : ℝ) : EReal)) (0 : ℝ) = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro φ hφ
  simp only [mem_quadSubdifferential_iff, ne_eq, abs_zero,
    Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), neg_zero, EReal.coe_zero, zero_add,
    quadEval_apply_zero, sub_zero, EReal.coe_le_coe_iff] at hφ
  set a := (WithLp.ofLp φ).1; set s := (|a| + 1)⁻¹; have hs : 0 < s := by positivity
  have hle : (s ^ 2) ^ (3 / 2 : ℝ) ≤ a * (s ^ 2) ^ 2 := by
    have hp := hφ.2.2 (s ^ 2); have hm := hφ.2.2 (-(s ^ 2))
    simp only [quadEval_apply, Real.norm_eq_abs, abs_neg, abs_of_pos (sq_pos_of_pos hs),
      RCLike.inner_apply, conj_trivial] at hp hm; linarith
  rw [show (s ^ 2) ^ (3 / 2 : ℝ) = s ^ 3 by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le]; norm_num] at hle
  have has : 1 ≤ a * s := le_of_mul_le_mul_left
    (by calc s ^ 3 * 1 ≤ a * (s ^ 2) ^ 2 := by simpa using hle
      _ = s ^ 3 * (a * s) := by ring) (pow_pos hs 3)
  have hlt : |a| * s < 1 := by
    rw [show |a| * s = |a| / (|a| + 1) by simp [s, div_eq_mul_inv], div_lt_one (by positivity)]
    linarith
  linarith [mul_le_mul_of_nonneg_right (le_abs_self a) hs.le]
/-- Positive witness: `x ↦ ‖x‖ ^ 2` is `IsQuadConvex` on any real inner product space `X`. -/
theorem isQuadConvex_norm_sq {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    IsQuadConvex (fun x : X ↦ ((‖x‖ ^ 2 : ℝ) : EReal)) := fun x ↦ by
  have hmem : WithLp.toLp 2 ((-1 : ℝ), (0 : X)) ∈
      quadMajorantSet (fun y : X ↦ ((‖y‖ ^ 2 : ℝ) : EReal)) := fun y ↦ by simp
  refine le_antisymm ?_ (iSup₂_le fun φ hφ ↦ hφ x)
  dsimp only; rw [show ((‖x‖ ^ 2 : ℝ) : EReal) =
    (quadEval (WithLp.toLp 2 ((-1 : ℝ), (0 : X))) x : EReal) by simp]
  exact le_iSup₂ (f := fun φ _ ↦ (quadEval φ x : EReal)) (WithLp.toLp 2 ((-1 : ℝ), (0 : X))) hmem
/-- Erratum 1 witness: the constant function `1` is not `IsQuadConvex`. -/
theorem not_isQuadConvex_const_one {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    ¬ IsQuadConvex (fun _ : X ↦ (1 : EReal)) := fun h ↦ by
  have hsup : (⨆ φ ∈ quadMajorantSet (fun _ : X ↦ (1 : EReal)),
      (quadEval φ (0 : X) : EReal)) ≤ 0 := iSup₂_le fun φ _ ↦ by simp
  rw [← h 0] at hsup; exact not_le_of_gt (EReal.coe_lt_coe_iff.2 zero_lt_one) hsup
/-- The biconjugate of the constant function `1` is itself `1`. -/
theorem quadBiconjugate_const_one {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    quadBiconjugate (fun _ : X ↦ (1 : EReal)) = fun _ ↦ (1 : EReal) := by
  ext x; refine le_antisymm (quadBiconjugate_le _ x) ?_
  simpa using coe_add_le_quadBiconjugate (f := fun _ : X ↦ (1 : EReal))
    (φ := (0 : WithLp 2 (ℝ × X))) (c := 1) (fun y ↦ by simp) x
/-- Erratum 1 witness (line 214): `quadBiconjugate (fun _ ↦ 1)` fails `IsQuadConvex`. -/
theorem not_isQuadConvex_quadBiconjugate_const_one {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] : ¬ IsQuadConvex (quadBiconjugate (fun _ : X ↦ (1 : EReal))) := by
  rw [quadBiconjugate_const_one]; exact not_isQuadConvex_const_one
/-- Erratum 1 sharp witness: `f(x) = max 0 (|x| - 1)` on `ℝ` is proper, convex, nonnegative,
satisfies `f 0 = 0` and `quadBiconjugate f = f`, yet fails `IsQuadConvex`. -/
theorem not_isQuadConvex_max_zero_abs_sub_one :
    let f : ℝ → EReal := fun x ↦ ((max (0 : ℝ) (|x| - 1) : ℝ) : EReal)
    TauCeti.IsProper f ∧ Convex ℝ {p : ℝ × ℝ | f p.1 ≤ (p.2 : EReal)} ∧
      f 0 = 0 ∧ (∀ x : ℝ, 0 ≤ f x) ∧ quadBiconjugate f = f ∧ ¬ IsQuadConvex f := by
  intro f; refine ⟨TauCeti.isProper_coe _, ?_, by simp [f], fun x ↦ by simp [f], ?_, ?_⟩
  · intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, EReal.coe_le_coe_iff, f] at hp₁ hp₂ ⊢
    have htri : |a * p₁.1 + b * p₂.1| ≤ a * |p₁.1| + b * |p₂.1| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    exact max_le (by nlinarith [le_max_left 0 (|p₁.1| - 1), le_max_left 0 (|p₂.1| - 1)])
      (by nlinarith [le_max_right 0 (|p₁.1| - 1), le_max_right 0 (|p₂.1| - 1)])
  · ext x; refine le_antisymm (quadBiconjugate_le f x) ?_
    rcases le_or_gt |x| 1 with hx | hx
    · rw [show f x = 0 by simp [f, hx]]
      simpa using coe_add_le_quadBiconjugate (f := f) (φ := (0 : WithLp 2 (ℝ × ℝ))) (c := 0)
        (fun y ↦ by simp [f]) x
    · have step (s : ℝ) (hs : s = 1 ∨ s = -1) (hxs : 1 < s * x) : f x ≤ quadBiconjugate f x := by
        rw [show f x = ((s * x - 1 : ℝ) : EReal) by
          have habs : |x| = s * x := by
            rcases hs with rfl | rfl <;> first
              | rw [one_mul, abs_of_pos (by linarith)] | rw [neg_one_mul, abs_of_neg (by linarith)]
          simp [f, habs, hxs.le]]
        simpa [quadEval_toLp, sub_eq_add_neg, mul_comm s x] using
          coe_add_le_quadBiconjugate (f := f) (φ := WithLp.toLp 2 ((0 : ℝ), s)) (c := -1)
            (fun y ↦ by
              simp only [quadEval_toLp, neg_zero, zero_mul, zero_add, RCLike.inner_apply,
                conj_trivial, EReal.coe_le_coe_iff, f]
              have hsy : y * s ≤ |y| := by
                rcases hs with rfl | rfl <;>
                  first | simpa using le_abs_self y | simpa using neg_le_abs y
              linarith [le_max_right 0 (|y| - 1)]) x
      rcases le_or_gt 0 x with hx0 | hx0
      · exact step 1 (Or.inl rfl) (by rw [one_mul]; rwa [abs_of_nonneg hx0] at hx)
      · exact step (-1) (Or.inr rfl) (by rw [neg_one_mul]; rwa [abs_of_neg hx0] at hx)
  · intro hqc; have h2 : f 2 = (1 : EReal) := by norm_num [f]
    have hsup : (⨆ φ ∈ quadMajorantSet f, (quadEval φ (2 : ℝ) : EReal)) ≤ 0 := by
      refine iSup₂_le fun φ hφ ↦ EReal.coe_le_coe_iff.2 ?_
      have hp : -(WithLp.ofLp φ).1 + (WithLp.ofLp φ).2 ≤ 0 := by
        simpa [quadEval_apply, f] using EReal.coe_le_coe_iff.1 (hφ 1)
      have hm : -(WithLp.ofLp φ).1 - (WithLp.ofLp φ).2 ≤ 0 := by
        simpa [quadEval_apply, f] using EReal.coe_le_coe_iff.1 (hφ (-1))
      have h2' : quadEval φ (2 : ℝ) = -(WithLp.ofLp φ).1 * 4 + 2 * (WithLp.ofLp φ).2 := by
        rw [quadEval_apply]; norm_num
      linarith
    rw [← hqc 2, h2] at hsup; exact not_le_of_gt (EReal.coe_lt_coe_iff.2 zero_lt_one) hsup
end Witnesses

end Papers.arxiv_2601_07076

end
