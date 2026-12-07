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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2601_07076.ErgodicRate

/-!
# Analytical Examples and Closed-Form Proximal and Subdifferential Formulas

Formalization of the exact analytical statements in Section 5 (`\label{sec: lsc-pd numerical}`,
lines 1146–1316) and Appendix B (`\label{apendix: numerical 1}`, lines 1475–1585) of Bednarczuk
and Tran, *Primal-Dual algorithms for Abstract convex functions with respect to quadratic
functions* (`arXiv:2601.07076v1`).

## Main declarations

* **Example 5.1 (`\label{ex1}`, lines 1153–1196)**:
  `Papers.arxiv_2601_07076.ex1_isMinOn_zero`,
  `Papers.arxiv_2601_07076.ex1_convex_saddle`,
  `Papers.arxiv_2601_07076.ex1_quadConjugate_sq`,
  `Papers.arxiv_2601_07076.ex1_fullQuad_saddle`.
* **Example 5.2 (`\label{ex2: nonconvex example}`, lines 1199–1234)**:
  `Papers.arxiv_2601_07076.ex2_isMinOn_iff`,
  `Papers.arxiv_2601_07076.ex2_quadConjugate_neg_sq`,
  `Papers.arxiv_2601_07076.ex2_fullQuad_saddle`.
* **Example 5.3: Binary Tomography (`\label{subsec: example 3}`, lines 1238–1316)**:
  `Papers.arxiv_2601_07076.binaryPenalty`,
  `Papers.arxiv_2601_07076.isWeaklyConvex_binaryPenalty`,
  `Papers.arxiv_2601_07076.isMinOn_binaryPenalty_iff`,
  `Papers.arxiv_2601_07076.fenchelConjugate_half_norm_sq_sub`,
  `Papers.arxiv_2601_07076.binaryTomography_dual_prox_isMinOn`,
  `Papers.arxiv_2601_07076.abs_sq_sub_one_prox_isMinOn_of_gt`,
  `Papers.arxiv_2601_07076.abs_sq_sub_one_prox_isMinOn_of_lt`,
  `Papers.arxiv_2601_07076.abs_sq_sub_one_prox_isMinOn_of_mem_Icc`,
  `Papers.arxiv_2601_07076.abs_sq_sub_one_prox_isMinOn_zero`.
* **Appendix B (`\label{apendix: numerical 1}`, lines 1475–1585)**:
  `Papers.arxiv_2601_07076.mem_quadSubdifferential_pow_four_iff`,
  `Papers.arxiv_2601_07076.ex1_dual_prox_isMinOn`,
  `Papers.arxiv_2601_07076.mem_subdifferential_quadConjugate_mul_sq_iff`,
  `Papers.arxiv_2601_07076.subdifferential_quadConjugate_mul_sq_eq_empty_of_lt`,
  `Papers.arxiv_2601_07076.mem_primalSubdifferential_quadConjugate_mul_sq_of_eq`,
  `Papers.arxiv_2601_07076.mem_primalSubdifferential_quadConjugate_mul_sq_of_gt`,
  `Papers.arxiv_2601_07076.primalSubdifferential_quadConjugate_mul_sq_eq_empty`,
  `Papers.arxiv_2601_07076.primalSubdifferential_quadConjugate_mul_sq_sub_linear_eq_empty`.

## Source correspondence

Read against `main_v2.tex` (lines 1146–1316 and 1475–1585):
* `\label{ex1}` (1153–1184): `ex1_isMinOn_zero`, `ex1_convex_saddle`, `ex1_quadConjugate_sq`,
  `ex1_fullQuad_saddle`.
* `\label{ex2: nonconvex example}` (1199–1220): `ex2_isMinOn_iff`, `ex2_quadConjugate_neg_sq`,
  `ex2_fullQuad_saddle`.
* `\label{eq:binaryfunction}` (1250–1253), line 1267, line 1271, `\label{eq:prox_of_f}`
  (1274–1281): `binaryPenalty`, `isWeaklyConvex_binaryPenalty`, `isMinOn_binaryPenalty_iff`,
  `fenchelConjugate_half_norm_sq_sub`, `binaryTomography_dual_prox_isMinOn`,
  `abs_sq_sub_one_prox_isMinOn_of_gt`, `abs_sq_sub_one_prox_isMinOn_of_lt`,
  `abs_sq_sub_one_prox_isMinOn_of_mem_Icc`, `abs_sq_sub_one_prox_isMinOn_zero`.
* `\label{ex1: phi subgrad f}` (1481–1484): `mem_quadSubdifferential_pow_four_iff`.
* Line 1502: `ex1_dual_prox_isMinOn`.
* `\label{ex1: g* convex subgrad}` (1516–1523):
  `mem_subdifferential_quadConjugate_mul_sq_iff`,
  `subdifferential_quadConjugate_mul_sq_eq_empty_of_lt`.
* `\label{ex1: g* lsc subgrad}` (1538–1546):
  `mem_primalSubdifferential_quadConjugate_mul_sq_of_eq`,
  `mem_primalSubdifferential_quadConjugate_mul_sq_of_gt`,
  `primalSubdifferential_quadConjugate_mul_sq_eq_empty`.
* Line 1563: `primalSubdifferential_quadConjugate_mul_sq_sub_linear_eq_empty`.

## Formalization Notes

1. **Boundary `y = 0` in `\label{eq:prox_of_f}` (lines 1274–1281)**:
   For `y = 0` and `α ≥ 1 / 2`, `|y| = 0` falls into the `"otherwise"` branch `y / |y|`, which
   evaluates to `0 / 0`, whereas the global minimizers of `|x^2 - 1| + (2α)⁻¹ x^2` are `±1`
   (`abs_sq_sub_one_prox_isMinOn_zero`).
2. **Perturbed `\Phi_{lsc}^\mathbb{R}`-subdifferential
   `\partial_{lsc}^\mathbb{R}(g^*_\Phi - k)(\phi_0)` (line 1563)**:
   For `h(x) = c x^2` and `k(a, u) = a d^2` with `d ≠ 0`, testing `(a, 2(a + c)x)` as `a → +∞`
   gives asymptotic slope `x^2 - d^2 < x^2`, so `\partial_X (h^*_\Phi - k)(a₀, u₀) = ∅` rather
   than `{x | (u₀ - 2(a₀ + c)x)^2 = 8(a₀ + c)^2 d^2}`
   (`primalSubdifferential_quadConjugate_mul_sq_sub_linear_eq_empty`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2601_07076

open Set
open scoped BigOperators ENNReal InnerProductSpace NNReal

/-! ### Example 5.1 and Example 5.2: One-dimensional quartic-quadratic problems -/

section QuarticExamples

private lemma fenchelConjugate_sq_one_dim (w : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun y : ℝ ↦ ((y ^ 2 : ℝ) : EReal)) w =
      ((w ^ 2 / 4 : ℝ) : EReal) := by
  refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ ℝ) fun y ↦ by
    rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg (y - w / 2)]) ?_
  have h := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (fun y : ℝ ↦ ((y ^ 2 : ℝ) : EReal)) (w / 2) w
  rwa [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub,
    show w * (w / 2) - (w / 2) ^ 2 = w ^ 2 / 4 by ring] at h

/-- **Example 5.1 (primal problem)**: `x = 0` is the unique global minimizer of `x ↦ x^4 + x^2`
on `ℝ`. -/
theorem ex1_isMinOn_zero :
    IsMinOn (fun x : ℝ ↦ x ^ 4 + x ^ 2) Set.univ 0 ∧
      ∀ x : ℝ, x ^ 4 + x ^ 2 ≤ 0 → x = 0 := by
  refine ⟨isMinOn_univ_iff.2 fun x ↦ by norm_num; positivity, fun x hx ↦ ?_⟩
  have h1 : x ^ 2 ≤ 0 := by nlinarith [sq_nonneg (x ^ 2)]
  exact sq_eq_zero_iff.1 (le_antisymm h1 (sq_nonneg x))

/-- **Example 5.1 (convex saddle point)**: `(0, 0)` is a saddle point of
`x^4 + x * y - (y^2)^*(y)`. -/
theorem ex1_convex_saddle :
    IsLagrangianSaddle (fun x : ℝ ↦ ((x ^ 4 : ℝ) : EReal))
      (fun y : ℝ ↦ ((y ^ 2 : ℝ) : EReal)) (ContinuousLinearMap.id ℝ ℝ) 0 0 := by
  refine ⟨EReal.coe_ne_top _, by rw [fenchelConjugate_sq_one_dim]; exact EReal.coe_ne_top _,
    fun u v ↦ ?_⟩
  simp only [lagrangian_apply, ContinuousLinearMap.id_apply, RCLike.inner_apply, conj_trivial,
    fenchelConjugate_sq_one_dim]
  exact ⟨EReal.coe_le_coe_iff.2 (by nlinarith [sq_nonneg v]),
    EReal.coe_le_coe_iff.2 (by nlinarith [sq_nonneg (u ^ 2), sq_nonneg u])⟩

/-- **Example 5.1 (`Φ_{lsc}^ℝ`-conjugate of `g(x) = x^2`)**: explicit formula for `g^*_Φ(a, u)`
on `WithLp 2 (ℝ × ℝ)`. -/
theorem ex1_quadConjugate_sq (φ : WithLp 2 (ℝ × ℝ)) :
    (-1 < (WithLp.ofLp φ).1 →
      quadConjugate (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) φ =
        (((WithLp.ofLp φ).2 ^ 2 / (4 * ((WithLp.ofLp φ).1 + 1)) : ℝ) : EReal)) ∧
    ((WithLp.ofLp φ).1 = -1 ∧ (WithLp.ofLp φ).2 = 0 →
      quadConjugate (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) φ = 0) ∧
    ((WithLp.ofLp φ).1 = -1 ∧ (WithLp.ofLp φ).2 ≠ 0 →
      quadConjugate (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) φ = ⊤) ∧
    ((WithLp.ofLp φ).1 < -1 →
      quadConjugate (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) φ = ⊤) := by
  have heq : (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) =
      fun x : ℝ ↦ (((1 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal) := by
    ext x; simp [Real.norm_eq_abs, sq_abs]
  rw [heq]
  simpa [Real.norm_eq_abs, sq_abs] using quadConjugate_mul_norm_sq (X := ℝ) 1 φ

/-- **Example 5.1 (`Φ_{lsc}^ℝ`-saddle point)**: `(0, (-1, 0))` is a saddle point of
`(x, φ) ↦ x^4 + φ(x) - g^*_Φ(φ)` for `g(x) = x^2`. -/
theorem ex1_fullQuad_saddle :
    let f : ℝ → EReal := fun x ↦ ((x ^ 4 : ℝ) : EReal)
    let g : ℝ → EReal := fun x ↦ ((x ^ 2 : ℝ) : EReal)
    let φStar : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (-1, 0)
    ∀ (x : ℝ) (φ : WithLp 2 (ℝ × ℝ)),
      f 0 + (quadEval φ 0 : EReal) - quadConjugate g φ ≤
        f 0 + (quadEval φStar 0 : EReal) - quadConjugate g φStar ∧
      f 0 + (quadEval φStar 0 : EReal) - quadConjugate g φStar ≤
        f x + (quadEval φStar x : EReal) - quadConjugate g φStar := by
  intro f g φStar x φ
  have hgStar : quadConjugate g φStar = 0 :=
    (ex1_quadConjugate_sq φStar).2.1 ⟨rfl, rfl⟩
  have hnonneg : ∀ ψ : WithLp 2 (ℝ × ℝ), (0 : EReal) ≤ quadConjugate g ψ := fun ψ ↦ by
    have hle := sub_le_quadConjugate g 0 ψ; rw [quadEval_apply_zero] at hle; simpa [g] using hle
  refine ⟨?_, ?_⟩
  · simp only [f, quadEval_apply_zero, EReal.coe_zero, zero_pow (by decide : 4 ≠ 0), add_zero,
      hgStar, sub_zero]
    induction hq : quadConjugate g φ with
    | bot => exact absurd hq (quadConjugate_ne_bot (x := 0) (by simp [g]) φ)
    | top => simp
    | coe r =>
      have hr : 0 ≤ r := by
        have h0 := hnonneg φ; rw [hq, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h0; exact h0
      rw [← EReal.coe_zero, ← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith
  · simp only [f, φStar, quadEval_apply_zero, quadEval_toLp, EReal.coe_zero,
      zero_pow (by decide : 4 ≠ 0), add_zero, hgStar, sub_zero, neg_neg, one_mul,
      RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs, mul_zero, ← EReal.coe_add]
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg (x ^ 2), sq_nonneg x]

/-- **Example 5.2 (nonconvex global minimizers)**: `x ↦ x^4 - x^2` attains its global minimum
`-1 / 4` on `ℝ` if and only if `x = ±(√2)⁻¹`. -/
theorem ex2_isMinOn_iff (x : ℝ) :
    IsMinOn (fun z : ℝ ↦ z ^ 4 - z ^ 2) Set.univ x ↔
      x = (Real.sqrt 2)⁻¹ ∨ x = -(Real.sqrt 2)⁻¹ := by
  have hsq2 : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hval : ((Real.sqrt 2)⁻¹) ^ 4 - ((Real.sqrt 2)⁻¹) ^ 2 = -1 / 4 := by
    rw [show ((Real.sqrt 2)⁻¹) ^ 4 = (((Real.sqrt 2)⁻¹) ^ 2) ^ 2 by ring, hsq2]; norm_num
  rw [isMinOn_univ_iff]
  constructor
  · intro hmin
    have hle := hmin ((Real.sqrt 2)⁻¹)
    rw [hval] at hle
    have hsq_eq : (x ^ 2 - 1 / 2) ^ 2 = 0 :=
      le_antisymm (by linarith) (sq_nonneg _)
    have hx2 : x ^ 2 = ((Real.sqrt 2)⁻¹) ^ 2 := by
      rw [hsq2]; linarith [sq_eq_zero_iff.1 hsq_eq]
    exact sq_eq_sq_iff_eq_or_eq_neg.1 hx2
  · rintro (rfl | rfl) z
    · rw [hval]; nlinarith [sq_nonneg (z ^ 2 - 1 / 2)]
    · rw [even_two.neg_pow, (by decide : Even 4).neg_pow, hval]
      nlinarith [sq_nonneg (z ^ 2 - 1 / 2)]

/-- **Example 5.2 (`Φ_{lsc}^ℝ`-conjugate of `g(x) = -x^2`)**: explicit formula for `g^*_Φ(a, u)`
on `WithLp 2 (ℝ × ℝ)`. -/
theorem ex2_quadConjugate_neg_sq (φ : WithLp 2 (ℝ × ℝ)) :
    (1 < (WithLp.ofLp φ).1 →
      quadConjugate (fun x : ℝ ↦ ((-(x ^ 2) : ℝ) : EReal)) φ =
        (((WithLp.ofLp φ).2 ^ 2 / (4 * ((WithLp.ofLp φ).1 - 1)) : ℝ) : EReal)) ∧
    ((WithLp.ofLp φ).1 = 1 ∧ (WithLp.ofLp φ).2 = 0 →
      quadConjugate (fun x : ℝ ↦ ((-(x ^ 2) : ℝ) : EReal)) φ = 0) ∧
    ((WithLp.ofLp φ).1 = 1 ∧ (WithLp.ofLp φ).2 ≠ 0 →
      quadConjugate (fun x : ℝ ↦ ((-(x ^ 2) : ℝ) : EReal)) φ = ⊤) ∧
    ((WithLp.ofLp φ).1 < 1 →
      quadConjugate (fun x : ℝ ↦ ((-(x ^ 2) : ℝ) : EReal)) φ = ⊤) := by
  have heq : (fun x : ℝ ↦ ((-(x ^ 2) : ℝ) : EReal)) =
      fun x : ℝ ↦ (((-1 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal) := by
    ext x; simp [Real.norm_eq_abs, sq_abs]
  rw [heq]
  simpa [Real.norm_eq_abs, sq_abs, sub_eq_add_neg] using
    quadConjugate_mul_norm_sq (X := ℝ) (-1) φ

/-- **Example 5.2 (`Φ_{lsc}^ℝ`-saddle points)**: both `((√2)⁻¹, (1, 0))` and `(-(√2)⁻¹, (1, 0))`
are saddle points of `(x, φ) ↦ x^4 + φ(x) - g^*_Φ(φ)` for `g(x) = -x^2`. -/
theorem ex2_fullQuad_saddle {s : ℝ} (hs : s = (Real.sqrt 2)⁻¹ ∨ s = -(Real.sqrt 2)⁻¹) :
    let f : ℝ → EReal := fun x ↦ ((x ^ 4 : ℝ) : EReal)
    let g : ℝ → EReal := fun x ↦ ((-(x ^ 2) : ℝ) : EReal)
    let φStar : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 0)
    ∀ (x : ℝ) (φ : WithLp 2 (ℝ × ℝ)),
      f s + (quadEval φ s : EReal) - quadConjugate g φ ≤
        f s + (quadEval φStar s : EReal) - quadConjugate g φStar ∧
      f s + (quadEval φStar s : EReal) - quadConjugate g φStar ≤
        f x + (quadEval φStar x : EReal) - quadConjugate g φStar := by
  intro f g φStar x φ
  have hgStar : quadConjugate g φStar = 0 :=
    (ex2_quadConjugate_neg_sq φStar).2.1 ⟨rfl, rfl⟩
  have hmin_s := isMinOn_univ_iff.1 ((ex2_isMinOn_iff s).2 hs)
  have hsub_s := sub_le_quadConjugate g s φ
  have hge_s : (-(s ^ 2) : EReal) + quadConjugate g φ ≥ (quadEval φ s : EReal) := by
    have h1 := le_add_quadConjugate (f := g) (x := s) (φ := φ)
      (EReal.coe_ne_bot _) (quadConjugate_ne_bot (f := g) (x := s) (EReal.coe_ne_top _) φ)
    simpa [g] using h1
  refine ⟨?_, ?_⟩
  · simp only [f, φStar, quadEval_toLp, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs,
      mul_zero, add_zero, hgStar, sub_zero, ← EReal.coe_add]
    induction hq : quadConjugate g φ with
    | bot => exact absurd hq (quadConjugate_ne_bot (f := g) (x := s) (EReal.coe_ne_top _) φ)
    | top => simp
    | coe r =>
      rw [hq, show (-(s ^ 2) : EReal) = ((-(s ^ 2) : ℝ) : EReal) from rfl,
        ← EReal.coe_add] at hge_s
      have hge_s' := EReal.coe_le_coe_iff.1 hge_s
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith
  · simp only [f, φStar, quadEval_toLp, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs,
      mul_zero, add_zero, hgStar, sub_zero, ← EReal.coe_add, EReal.coe_le_coe_iff]
    simpa [sub_eq_add_neg] using hmin_s x

end QuarticExamples

/-! ### Example 5.3: Binary tomography penalty, dual proximal step, and `prox_{α |·^2 - 1|}` -/

section BinaryTomography

/-- The separable binary-promotion penalty `F(x) = ∑ i, |x_i^2 - 1|` on `EuclideanSpace ℝ (Fin n)`
(`\eqref{eq:binaryfunction}`). -/
def binaryPenalty {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((∑ i : Fin n, |x i ^ 2 - 1| : ℝ) : EReal)

/-- Defining formula of `Papers.arxiv_2601_07076.binaryPenalty`. -/
theorem binaryPenalty_def (n : ℕ) :
    (binaryPenalty (n := n)) = fun x ↦ ((∑ i : Fin n, |x i ^ 2 - 1| : ℝ) : EReal) := rfl

/-- `simp`-normal evaluation of `Papers.arxiv_2601_07076.binaryPenalty`. -/
@[simp, grind =]
theorem binaryPenalty_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    binaryPenalty x = ((∑ i : Fin n, |x i ^ 2 - 1| : ℝ) : EReal) := rfl

private lemma abs_sq_sub_one_add_sq_convex :
    Convex ℝ {p : ℝ × ℝ | |p.1 ^ 2 - 1| + p.1 ^ 2 ≤ p.2} := by
  have hmax : ∀ t : ℝ, |t ^ 2 - 1| + t ^ 2 = max (2 * t ^ 2 - 1) 1 := fun t ↦ by
    rcases le_or_gt 1 (t ^ 2) with ht | ht
    · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]; ring
    · rw [abs_of_neg (by linarith), max_eq_right (by linarith)]; ring
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, hmax] at hp₁ hp₂ ⊢
  have hconv_sq : (a * p₁.1 + b * p₂.1) ^ 2 ≤ a * p₁.1 ^ 2 + b * p₂.1 ^ 2 := by
    have hdiff : a * p₁.1 ^ 2 + b * p₂.1 ^ 2 - (a * p₁.1 + b * p₂.1) ^ 2 =
        (a + b) * (a * p₁.1 ^ 2 + b * p₂.1 ^ 2) - (a * p₁.1 + b * p₂.1) ^ 2 := by
      rw [hab, one_mul]
    nlinarith [sq_nonneg (p₁.1 - p₂.1), mul_nonneg ha hb,
      show (a + b) * (a * p₁.1 ^ 2 + b * p₂.1 ^ 2) - (a * p₁.1 + b * p₂.1) ^ 2 =
        a * b * (p₁.1 - p₂.1) ^ 2 by ring]
  refine max_le ?_ ?_
  · nlinarith [le_max_left (2 * p₁.1 ^ 2 - 1) 1, le_max_left (2 * p₂.1 ^ 2 - 1) 1]
  · nlinarith [le_max_right (2 * p₁.1 ^ 2 - 1) 1, le_max_right (2 * p₂.1 ^ 2 - 1) 1]

/-- `binaryPenalty` is `2`-weakly convex on `EuclideanSpace ℝ (Fin n)`. -/
theorem isWeaklyConvex_binaryPenalty {n : ℕ} : IsWeaklyConvex 2 (binaryPenalty (n := n)) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, binaryPenalty_apply, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
    Prod.smul_snd, smul_eq_mul, ← EReal.coe_add, EReal.coe_le_coe_iff,
    EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] at hp₁ hp₂ ⊢
  rw [show (2 : ℝ) / 2 = 1 by norm_num, one_mul, ← Finset.sum_add_distrib] at hp₁ hp₂ ⊢
  have hcoord : ∀ i : Fin n,
      |(a • p₁.1 + b • p₂.1) i ^ 2 - 1| + (a • p₁.1 + b • p₂.1) i ^ 2 ≤
        a * (|p₁.1 i ^ 2 - 1| + p₁.1 i ^ 2) + b * (|p₂.1 i ^ 2 - 1| + p₂.1 i ^ 2) := fun i ↦ by
    have hmem := abs_sq_sub_one_add_sq_convex
      (x := (p₁.1 i, |p₁.1 i ^ 2 - 1| + p₁.1 i ^ 2)) (by simp)
      (y := (p₂.1 i, |p₂.1 i ^ 2 - 1| + p₂.1 i ^ 2)) (by simp) ha hb hab
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hmem
  calc ∑ i : Fin n, (|(a • p₁.1 + b • p₂.1) i ^ 2 - 1| + (a • p₁.1 + b • p₂.1) i ^ 2)
      ≤ ∑ i : Fin n, (a * (|p₁.1 i ^ 2 - 1| + p₁.1 i ^ 2) +
          b * (|p₂.1 i ^ 2 - 1| + p₂.1 i ^ 2)) := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = a * ∑ i : Fin n, (|p₁.1 i ^ 2 - 1| + p₁.1 i ^ 2) +
          b * ∑ i : Fin n, (|p₂.1 i ^ 2 - 1| + p₂.1 i ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ a * p₁.2 + b * p₂.2 :=
        add_le_add (mul_le_mul_of_nonneg_left hp₁ ha) (mul_le_mul_of_nonneg_left hp₂ hb)

/-- The global minimizers of `binaryPenalty` on `EuclideanSpace ℝ (Fin n)` are precisely the binary
vectors in `{-1, 1}^n` (with minimum value `0`). -/
theorem isMinOn_binaryPenalty_iff {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (binaryPenalty (n := n)) Set.univ x ↔ ∀ i : Fin n, x i = 1 ∨ x i = -1 := by
  rw [isMinOn_univ_iff]
  constructor
  · intro hmin i
    have hle := hmin (WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)))
    simp only [binaryPenalty_apply, EReal.coe_le_coe_iff, one_pow, sub_self,
      abs_zero, Finset.sum_const_zero] at hle
    have hzero : |x i ^ 2 - 1| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ abs_nonneg _).1
        (le_antisymm hle (Finset.sum_nonneg fun j _ ↦ abs_nonneg _)) i (Finset.mem_univ i)
    have hsq : x i ^ 2 = 1 ^ 2 := by linarith [abs_eq_zero.1 hzero]
    exact sq_eq_sq_iff_eq_or_eq_neg.1 hsq
  · intro hbin z
    have hx0 : ∑ i : Fin n, |x i ^ 2 - 1| = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rcases hbin i with hi | hi <;> simp [hi]
    simp only [binaryPenalty_apply, hx0, EReal.coe_le_coe_iff]
    exact Finset.sum_nonneg fun i _ ↦ abs_nonneg _

/-- Convex conjugate of `G(z) = (1 / 2) * ‖z - y‖ ^ 2` on `EuclideanSpace ℝ (Fin m)` (line 1267):
`G^*(v) = (1 / 2) * ‖v‖ ^ 2 + ⟪v, y⟫_ℝ`. -/
theorem fenchelConjugate_half_norm_sq_sub {m : ℕ} (y v : EuclideanSpace ℝ (Fin m)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m)))
      (fun z : EuclideanSpace ℝ (Fin m) ↦ (((1 / 2 : ℝ) * ‖z - y‖ ^ 2 : ℝ) : EReal)) v =
      (((1 / 2 : ℝ) * ‖v‖ ^ 2 + ⟪v, y⟫_ℝ : ℝ) : EReal) := by
  have hid (z : EuclideanSpace ℝ (Fin m)) :
      ⟪z, v⟫_ℝ - (1 / 2 : ℝ) * ‖z - y‖ ^ 2 =
        ((1 / 2 : ℝ) * ‖v‖ ^ 2 + ⟪v, y⟫_ℝ) - (1 / 2 : ℝ) * ‖z - (y + v)‖ ^ 2 := by
    have h1 : ‖z - y‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪z, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real z y
    have h2 : ‖z - (y + v)‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪z, y + v⟫_ℝ + ‖y + v‖ ^ 2 :=
      norm_sub_sq_real z (y + v)
    have h3 : ‖y + v‖ ^ 2 = ‖y‖ ^ 2 + 2 * ⟪y, v⟫_ℝ + ‖v‖ ^ 2 := norm_add_sq_real y v
    rw [h1, h2, h3, inner_add_right, real_inner_comm v y]; ring
  refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ _) fun z ↦ ?_) ?_
  · rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff, hid z]
    linarith [sq_nonneg ‖z - (y + v)‖]
  · have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m)))
      (fun z : EuclideanSpace ℝ (Fin m) ↦ (((1 / 2 : ℝ) * ‖z - y‖ ^ 2 : ℝ) : EReal)) (y + v) v
    rwa [innerₗ_apply_apply, ← EReal.coe_sub, hid (y + v), sub_self, norm_zero,
      zero_pow two_ne_zero, mul_zero, sub_zero] at hsub

/-- Closed-form dual proximal update for binary tomography (line 1271):
`v_{n+1} = (τ + 1)⁻¹ • (v_n + τ • (A xBar_n - y))` minimizes
`v ↦ (1 / 2) * ‖v‖ ^ 2 + ⟪v, y⟫_ℝ + (2 * τ)⁻¹ * ‖v - v_n - τ • (A xBar_n)‖ ^ 2`. -/
theorem binaryTomography_dual_prox_isMinOn {n m : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y v₀ : EuclideanSpace ℝ (Fin m)) (xBar : EuclideanSpace ℝ (Fin n))
    {τ : ℝ} (hτ : 0 < τ) :
    IsMinOn (fun v : EuclideanSpace ℝ (Fin m) ↦
      (((1 / 2 : ℝ) * ‖v‖ ^ 2 + ⟪v, y⟫_ℝ +
        (2 * τ)⁻¹ * ‖v - v₀ - τ • (A xBar)‖ ^ 2 : ℝ) : EReal)) Set.univ
      ((τ + 1)⁻¹ • (v₀ + τ • (A xBar - y))) := by
  let w : EuclideanSpace ℝ (Fin m) := v₀ + τ • (A xBar - y)
  let vStar : EuclideanSpace ℝ (Fin m) := (τ + 1)⁻¹ • w
  have hτ1 : 0 < τ + 1 := by linarith
  have hw_eq : v₀ + τ • (A xBar) - τ • y = w := by simp only [w, smul_sub]; module
  refine isMinOn_univ_iff.2 fun v ↦ EReal.coe_le_coe_iff.2 ?_
  have hid (z : EuclideanSpace ℝ (Fin m)) :
      (1 / 2 : ℝ) * ‖z‖ ^ 2 + ⟪z, y⟫_ℝ + (2 * τ)⁻¹ * ‖z - v₀ - τ • (A xBar)‖ ^ 2 =
        (1 / 2 : ℝ) * ‖vStar‖ ^ 2 + ⟪vStar, y⟫_ℝ +
          (2 * τ)⁻¹ * ‖vStar - v₀ - τ • (A xBar)‖ ^ 2 +
          ((τ + 1) / (2 * τ)) * ‖z - vStar‖ ^ 2 := by
    have hdiff : z - v₀ - τ • (A xBar) = (z - vStar) + (vStar - v₀ - τ • (A xBar)) := by abel
    have hnorm1 : ‖z‖ ^ 2 = ‖vStar‖ ^ 2 + 2 * ⟪vStar, z - vStar⟫_ℝ + ‖z - vStar‖ ^ 2 := by
      simpa using norm_add_sq_real vStar (z - vStar)
    have hnorm2 : ‖z - v₀ - τ • (A xBar)‖ ^ 2 =
        ‖vStar - v₀ - τ • (A xBar)‖ ^ 2 + 2 * ⟪vStar - v₀ - τ • (A xBar), z - vStar⟫_ℝ +
          ‖z - vStar‖ ^ 2 := by
      rw [hdiff, norm_add_sq_real, real_inner_comm (z - vStar)]; ring
    have hy_split : ⟪z, y⟫_ℝ = ⟪vStar, y⟫_ℝ + ⟪y, z - vStar⟫_ℝ := by
      calc ⟪z, y⟫_ℝ = ⟪vStar + (z - vStar), y⟫_ℝ := by congr 1; abel
        _ = ⟪vStar, y⟫_ℝ + ⟪y, z - vStar⟫_ℝ := by
          rw [inner_add_left, real_inner_comm (z - vStar) y]
    have hgrad : vStar + y + τ⁻¹ • (vStar - v₀ - τ • (A xBar)) = 0 := by
      have hsmul : (τ + 1) • vStar = w := smul_inv_smul₀ hτ1.ne' w
      have h1 : τ • (vStar + y + τ⁻¹ • (vStar - v₀ - τ • (A xBar))) = 0 := by
        rw [smul_add, smul_add, smul_inv_smul₀ hτ.ne']
        have h2 : (τ + 1) • vStar - w = 0 := sub_eq_zero.2 hsmul
        rw [add_smul, one_smul] at h2
        rw [← hw_eq] at h2
        have h3 : τ • vStar + vStar - (v₀ + τ • (A xBar) - τ • y) =
            τ • vStar + τ • y + (vStar - v₀ - τ • (A xBar)) := by module
        rwa [h3] at h2
      exact (smul_eq_zero.1 h1).resolve_left hτ.ne'
    have hinner_zero : ⟪vStar + y + τ⁻¹ • (vStar - v₀ - τ • (A xBar)), z - vStar⟫_ℝ = 0 := by
      rw [hgrad, inner_zero_left]
    simp only [inner_add_left, real_inner_smul_left] at hinner_zero
    rw [hnorm1, hnorm2, hy_split]
    have h1 : (2 * τ)⁻¹ * (2 * ⟪vStar - v₀ - τ • (A xBar), z - vStar⟫_ℝ) =
        τ⁻¹ * ⟪vStar - v₀ - τ • (A xBar), z - vStar⟫_ℝ := by field_simp [hτ.ne']
    have h2 : (1 / 2 : ℝ) * ‖z - vStar‖ ^ 2 + (2 * τ)⁻¹ * ‖z - vStar‖ ^ 2 =
        (τ + 1) / (2 * τ) * ‖z - vStar‖ ^ 2 := by field_simp [hτ.ne']
    linarith
  rw [hid v, hid vStar, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
  linarith [mul_nonneg (div_nonneg hτ1.le (by positivity : 0 ≤ 2 * τ)) (sq_nonneg ‖v - vStar‖)]

/-- **Closed-form `prox_{α |·^2 - 1|}(y)`, outer branch (`|y| > 1 + 2α`)** (`\eqref{eq:prox_of_f}`,
line 1277): `(1 + 2α)⁻¹ * y` is the unique global minimizer of
`x ↦ |x^2 - 1| + (2α)⁻¹ * (x - y)^2`. -/
theorem abs_sq_sub_one_prox_isMinOn_of_gt {α y : ℝ} (hα : 0 < α) (hy : 1 + 2 * α < |y|) :
    let xStar : ℝ := (1 + 2 * α)⁻¹ * y
    IsMinOn (fun x : ℝ ↦ ((|x ^ 2 - 1| + (2 * α)⁻¹ * (x - y) ^ 2 : ℝ) : EReal)) Set.univ xStar ∧
      ∀ x : ℝ, |x ^ 2 - 1| + (2 * α)⁻¹ * (x - y) ^ 2 ≤
        |xStar ^ 2 - 1| + (2 * α)⁻¹ * (xStar - y) ^ 2 → x = xStar := by
  intro xStar
  have h12 : 0 < 1 + 2 * α := by linarith
  have hx_abs : 1 < |xStar| := by
    dsimp only [xStar]; rw [abs_mul, abs_inv, abs_of_pos h12]
    exact (one_lt_inv_mul₀ h12).2 hy
  have hx_sq : 1 < xStar ^ 2 := by nlinarith [sq_abs xStar]
  have hx_val : |xStar ^ 2 - 1| + (2 * α)⁻¹ * (xStar - y) ^ 2 =
      (1 + 2 * α)⁻¹ * y ^ 2 - 1 := by
    rw [abs_of_pos (by linarith)]
    dsimp only [xStar]; field_simp [hα.ne', h12.ne']; ring
  have hbound : ∀ x : ℝ, (1 + 2 * α)⁻¹ * y ^ 2 - 1 +
      ((1 + 2 * α) / (2 * α)) * (x - xStar) ^ 2 ≤
      |x ^ 2 - 1| + (2 * α)⁻¹ * (x - y) ^ 2 := fun x ↦ by
    have hid : (x ^ 2 - 1) + (2 * α)⁻¹ * (x - y) ^ 2 =
        (1 + 2 * α)⁻¹ * y ^ 2 - 1 + ((1 + 2 * α) / (2 * α)) * (x - xStar) ^ 2 := by
      dsimp only [xStar]; field_simp [hα.ne', h12.ne']; ring
    linarith [le_abs_self (x ^ 2 - 1)]
  refine ⟨isMinOn_univ_iff.2 fun x ↦ EReal.coe_le_coe_iff.2 ?_, fun x hle ↦ ?_⟩
  · rw [hx_val]; linarith [hbound x,
      mul_nonneg (div_nonneg h12.le (by positivity : 0 ≤ 2 * α)) (sq_nonneg (x - xStar))]
  · rw [hx_val] at hle
    have hsq0 : (x - xStar) ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith [hbound x])
        (div_pos h12 (by positivity : 0 < 2 * α))
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _)))

/-- **Closed-form `prox_{α |·^2 - 1|}(y)`, inner branch (`|y| < 1 - 2α`)** (`\eqref{eq:prox_of_f}`,
line 1278): for `α < 1 / 2` and `|y| < 1 - 2α`, `(1 - 2α)⁻¹ * y` is the unique global minimizer
of `x ↦ |x^2 - 1| + (2α)⁻¹ * (x - y)^2`. -/
theorem abs_sq_sub_one_prox_isMinOn_of_lt {α y : ℝ} (hα : 0 < α) (hy : |y| < 1 - 2 * α) :
    let xStar : ℝ := (1 - 2 * α)⁻¹ * y
    IsMinOn (fun x : ℝ ↦ ((|x ^ 2 - 1| + (2 * α)⁻¹ * (x - y) ^ 2 : ℝ) : EReal)) Set.univ xStar ∧
      ∀ x : ℝ, |x ^ 2 - 1| + (2 * α)⁻¹ * (x - y) ^ 2 ≤
        |xStar ^ 2 - 1| + (2 * α)⁻¹ * (xStar - y) ^ 2 → x = xStar := by
  intro xStar
  have h12 : 0 < 1 - 2 * α := by linarith [abs_nonneg y]
  have hx_abs : |xStar| < 1 := by
    dsimp only [xStar]; rw [abs_mul, abs_inv, abs_of_pos h12]
    exact (inv_mul_lt_one₀ h12).2 hy
  have hx_sq : xStar ^ 2 < 1 := by nlinarith [sq_abs xStar, abs_nonneg xStar]
  have hx_val : |xStar ^ 2 - 1| + (2 * α)⁻¹ * (xStar - y) ^ 2 =
      1 - (1 - 2 * α)⁻¹ * y ^ 2 := by
    rw [abs_of_neg (by linarith)]
    dsimp only [xStar]; field_simp [hα.ne', h12.ne']; ring
  have hbound : ∀ x : ℝ, 1 - (1 - 2 * α)⁻¹ * y ^ 2 +
      ((1 - 2 * α) / (2 * α)) * (x - xStar) ^ 2 ≤
      |x ^ 2 - 1| + (2 * α)⁻¹ * (x - y) ^ 2 := fun x ↦ by
    have hid : (1 - x ^ 2) + (2 * α)⁻¹ * (x - y) ^ 2 =
        1 - (1 - 2 * α)⁻¹ * y ^ 2 + ((1 - 2 * α) / (2 * α)) * (x - xStar) ^ 2 := by
      dsimp only [xStar]; field_simp [hα.ne', h12.ne']; ring
    linarith [neg_le_abs (x ^ 2 - 1)]
  refine ⟨isMinOn_univ_iff.2 fun x ↦ EReal.coe_le_coe_iff.2 ?_, fun x hle ↦ ?_⟩
  · rw [hx_val]; linarith [hbound x,
      mul_nonneg (div_nonneg h12.le (by positivity : 0 ≤ 2 * α)) (sq_nonneg (x - xStar))]
  · rw [hx_val] at hle
    have hsq0 : (x - xStar) ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith [hbound x])
        (div_pos h12 (by positivity : 0 < 2 * α))
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _)))

/-- **Closed-form `prox_{α |·^2 - 1|}(y)`, middle branch (`y ≠ 0` and
`1 - 2α ≤ |y| ≤ 1 + 2α`)** (`\eqref{eq:prox_of_f}`, line 1279): `|y|⁻¹ * y` is a global
minimizer (and the unique global minimizer when `1 - 2α < |y| < 1 + 2α`). -/
theorem abs_sq_sub_one_prox_isMinOn_of_mem_Icc {α y : ℝ} (hα : 0 < α) (hy_ne : y ≠ 0)
    (hlo : 1 - 2 * α ≤ |y|) (hhi : |y| ≤ 1 + 2 * α) :
    let xStar : ℝ := |y|⁻¹ * y
    IsMinOn (fun x : ℝ ↦ ((|x ^ 2 - 1| + (2 * α)⁻¹ * (x - y) ^ 2 : ℝ) : EReal)) Set.univ xStar := by
  intro xStar
  have hy_pos : 0 < |y| := abs_pos.2 hy_ne
  have hx_sq : xStar ^ 2 = 1 := by
    dsimp only [xStar]
    rw [mul_pow, inv_pow, sq_abs, inv_mul_cancel₀ (sq_pos_of_ne_zero hy_ne).ne']
  have hxy : xStar * y = |y| := by
    dsimp only [xStar]
    rw [mul_assoc, ← sq, ← sq_abs y, sq, ← mul_assoc, inv_mul_cancel₀ hy_pos.ne', one_mul]
  have hx_val : |xStar ^ 2 - 1| + (2 * α)⁻¹ * (xStar - y) ^ 2 =
      (2 * α)⁻¹ * (|y| - 1) ^ 2 := by
    rw [hx_sq, sub_self, abs_zero, zero_add]; congr 1
    nlinarith [hx_sq, hxy, sq_abs y]
  refine isMinOn_univ_iff.2 fun x ↦ EReal.coe_le_coe_iff.2 ?_
  rw [hx_val]
  have hxy_le : x * y ≤ |x| * |y| := (le_abs_self (x * y)).trans_eq (abs_mul x y)
  have hmid : (2 * α)⁻¹ * (|y| - 1) ^ 2 ≤ |x ^ 2 - 1| + (2 * α)⁻¹ * (|x| - |y|) ^ 2 := by
    rcases le_or_gt 1 (|x|) with hx1 | hx1
    · have h1 : 1 ≤ x ^ 2 := by nlinarith [sq_abs x]
      rw [abs_of_nonneg (sub_nonneg.2 h1)]
      have hdiff : (x ^ 2 - 1) + (2 * α)⁻¹ * (|x| - |y|) ^ 2 - (2 * α)⁻¹ * (|y| - 1) ^ 2 =
          (2 * α)⁻¹ * (|x| - 1) * ((1 + 2 * α) * (|x| + 1) - 2 * |y|) := by
        rw [← sq_abs x]; field_simp [hα.ne']; ring
      have hf2 : 0 ≤ (1 + 2 * α) * (|x| + 1) - 2 * |y| := by nlinarith
      linarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ (2 * α)⁻¹) (sub_nonneg.2 hx1)) hf2]
    · have h1 : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
      rw [abs_of_nonpos (sub_nonpos.2 h1)]
      have hdiff : -(x ^ 2 - 1) + (2 * α)⁻¹ * (|x| - |y|) ^ 2 - (2 * α)⁻¹ * (|y| - 1) ^ 2 =
          (2 * α)⁻¹ * (1 - |x|) * (2 * |y| - (1 - 2 * α) * (1 + |x|)) := by
        rw [← sq_abs x]; field_simp [hα.ne']; ring
      have hf2 : 0 ≤ 2 * |y| - (1 - 2 * α) * (1 + |x|) := by
        rcases le_or_gt 0 (1 - 2 * α) with ha | ha
        · nlinarith [abs_nonneg x]
        · nlinarith [abs_nonneg x, abs_nonneg y]
      linarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ (2 * α)⁻¹) (sub_nonneg.2 hx1.le)) hf2]
  have hsq_le : (|x| - |y|) ^ 2 ≤ (x - y) ^ 2 := by
    nlinarith [sq_abs x, sq_abs y, hxy_le]
  linarith [mul_le_mul_of_nonneg_left hsq_le (by positivity : 0 ≤ (2 * α)⁻¹)]

/-- **Boundary case `y = 0`, `1 / 2 ≤ α` for `prox_{α |·^2 - 1|}(0)`**: both `1` and `-1` are
global minimizers of `x ↦ |x^2 - 1| + (2α)⁻¹ * x^2`. -/
theorem abs_sq_sub_one_prox_isMinOn_zero {α : ℝ} (hα : 1 / 2 ≤ α) :
    IsMinOn (fun x : ℝ ↦ ((|x ^ 2 - 1| + (2 * α)⁻¹ * (x - 0) ^ 2 : ℝ) : EReal)) Set.univ 1 ∧
      IsMinOn (fun x : ℝ ↦ ((|x ^ 2 - 1| + (2 * α)⁻¹ * (x - 0) ^ 2 : ℝ) : EReal))
        Set.univ (-1) := by
  have hα_pos : 0 < α := by linarith
  have hmin1 : IsMinOn (fun x : ℝ ↦ ((|x ^ 2 - 1| + (2 * α)⁻¹ * (x - 0) ^ 2 : ℝ) : EReal))
      Set.univ 1 := isMinOn_univ_iff.2 fun x ↦ EReal.coe_le_coe_iff.2 <| by
    simp only [one_pow, sub_self, abs_zero, sub_zero, zero_add]
    rcases le_or_gt 1 (x ^ 2) with hx | hx
    · rw [abs_of_nonneg (sub_nonneg.2 hx)]
      have hmul : (2 * α)⁻¹ * 1 ≤ (2 * α)⁻¹ * x ^ 2 :=
        mul_le_mul_of_nonneg_left hx (by positivity)
      linarith [sub_nonneg.2 hx]
    · rw [abs_of_neg (sub_neg.2 hx)]
      have hinv : (2 * α)⁻¹ ≤ 1 := by rw [inv_le_one₀ (by linarith)]; linarith
      nlinarith [sq_nonneg x]
  refine ⟨hmin1, isMinOn_univ_iff.2 fun x ↦ ?_⟩
  have h1 := isMinOn_univ_iff.1 hmin1 x
  simp only [even_two.neg_pow, one_pow, sub_self, sub_zero, abs_zero, zero_add] at h1 ⊢
  exact h1

end BinaryTomography

/-! ### Appendix B: Explicit subdifferentials and updates for `x^4` and `c x^2` -/

section AppendixB

/-- **Appendix B (`\label{ex1: phi subgrad f}`, line 1483)**: exact characterization of
`∂_{lsc}^ℝ (x ↦ x^4)(x₀)` on `ℝ`: `(a, u) ∈ ∂_{lsc}^ℝ (·^4)(x₀)` iff `-2 * x₀ ^ 2 ≤ a` and
`u = 4 * x₀ ^ 3 + 2 * a * x₀`. -/
theorem mem_quadSubdifferential_pow_four_iff (x₀ : ℝ) (φ : WithLp 2 (ℝ × ℝ)) :
    φ ∈ quadSubdifferential (fun x : ℝ ↦ ((x ^ 4 : ℝ) : EReal)) x₀ ↔
      -2 * x₀ ^ 2 ≤ (WithLp.ofLp φ).1 ∧
        (WithLp.ofLp φ).2 = 4 * x₀ ^ 3 + 2 * (WithLp.ofLp φ).1 * x₀ := by
  set a := (WithLp.ofLp φ).1; set u := (WithLp.ofLp φ).2
  simp only [mem_quadSubdifferential_iff, ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top,
    not_false_eq_true, true_and, quadEval_apply, Real.norm_eq_abs, sq_abs, RCLike.inner_apply,
    conj_trivial, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hid (z : ℝ) : z ^ 4 - (x₀ ^ 4 + (-a * z ^ 2 + z * u - (-a * x₀ ^ 2 + x₀ * u))) =
      (z - x₀) * ((z - x₀) * ((z + x₀) ^ 2 + (a + 2 * x₀ ^ 2)) +
        (4 * x₀ ^ 3 + 2 * a * x₀ - u)) := by ring
  constructor
  · intro h
    have hpoly (z : ℝ) : 0 ≤ (z - x₀) * ((z - x₀) * ((z + x₀) ^ 2 + (a + 2 * x₀ ^ 2)) +
        (4 * x₀ ^ 3 + 2 * a * x₀ - u)) := by
      linarith [h z, hid z]
    set d : ℝ := 4 * x₀ ^ 3 + 2 * a * x₀ - u
    have hd : d = 0 := by
      by_contra hd_ne
      set K : ℝ := (|x₀| + 1 + |x₀|) ^ 2 + |a + 2 * x₀ ^ 2| + 1
      have hK : 0 < K := by positivity
      set t : ℝ := min (1 / 2) (|d| / (2 * K))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (abs_pos.2 hd_ne) (by positivity))
      have ht_le1 : t ≤ 1 / 2 := min_le_left _ _
      have ht_le2 : t * K ≤ |d| / 2 := by
        have h2K :=
          (le_div_iff₀ (by positivity : 0 < 2 * K)).1 (min_le_right (1 / 2) (|d| / (2 * K)))
        linarith
      rcases lt_or_gt_of_ne hd_ne with hd_neg | hd_pos
      · have hp := hpoly (x₀ + t)
        rw [add_sub_cancel_left] at hp
        have hq_le : (x₀ + t + x₀) ^ 2 + (a + 2 * x₀ ^ 2) ≤ K := by
          have habs : |x₀ + t + x₀| ≤ |x₀| + 1 + |x₀| := by
            linarith [abs_add_le (x₀ + t) x₀, abs_add_le x₀ t, abs_of_pos ht_pos]
          have hsq : (x₀ + t + x₀) ^ 2 ≤ (|x₀| + 1 + |x₀|) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
          dsimp only [K]; linarith [le_abs_self (a + 2 * x₀ ^ 2)]
        have hneg_in : t * ((x₀ + t + x₀) ^ 2 + (a + 2 * x₀ ^ 2)) + d < 0 := by
          rw [abs_of_neg hd_neg] at ht_le2
          nlinarith [mul_le_mul_of_nonneg_left hq_le ht_pos.le]
        nlinarith
      · have hm := hpoly (x₀ - t)
        rw [sub_sub_cancel_left] at hm
        have hq_le : (x₀ - t + x₀) ^ 2 + (a + 2 * x₀ ^ 2) ≤ K := by
          have habs : |x₀ - t + x₀| ≤ |x₀| + 1 + |x₀| := by
            have h1 := abs_add_le (x₀ - t) x₀
            have h2 := abs_sub x₀ t
            rw [abs_of_pos ht_pos] at h2; linarith
          have hsq : (x₀ - t + x₀) ^ 2 ≤ (|x₀| + 1 + |x₀|) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
          dsimp only [K]; linarith [le_abs_self (a + 2 * x₀ ^ 2)]
        have hpos_in : 0 < -t * ((x₀ - t + x₀) ^ 2 + (a + 2 * x₀ ^ 2)) + d := by
          rw [abs_of_pos hd_pos] at ht_le2
          nlinarith [mul_le_mul_of_nonneg_left hq_le ht_pos.le]
        nlinarith
    have hu : u = 4 * x₀ ^ 3 + 2 * a * x₀ := by dsimp only [d] at hd; linarith
    refine ⟨?_, hu⟩
    have h1 : 0 ≤ 1 + a + 2 * x₀ ^ 2 := by
      rcases eq_or_ne x₀ (-1 / 2) with rfl | hne
      · have hm0 := hpoly 0
        rw [hd, add_zero] at hm0
        linarith
      · have hm := hpoly (-x₀ - 1)
        rw [show -x₀ - 1 - x₀ = -(2 * x₀ + 1) by ring, show -x₀ - 1 + x₀ = -1 by ring, hd, add_zero,
          show -(2 * x₀ + 1) * (-(2 * x₀ + 1) * ((-1) ^ 2 + (a + 2 * x₀ ^ 2))) =
            (2 * x₀ + 1) ^ 2 * (1 + a + 2 * x₀ ^ 2) by ring] at hm
        exact nonneg_of_mul_nonneg_right hm
          (sq_pos_of_ne_zero (by intro h0; apply hne; linarith))
    by_contra hlt; push Not at hlt
    by_cases hx0 : x₀ = 0
    · rw [hx0] at hlt; norm_num at hlt
      have hz := hpoly (Real.sqrt (-a / 2))
      rw [hx0, sub_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero, hd, add_zero,
        ← mul_assoc, ← sq, Real.sq_sqrt (by linarith)] at hz
      nlinarith [sq_pos_of_ne_zero (by linarith : a ≠ 0)]
    · have hm2 := hpoly (-x₀)
      have h2 : 0 < (-x₀ - x₀) ^ 2 := sq_pos_of_ne_zero (by intro h0; apply hx0; linarith)
      rw [show -x₀ + x₀ = 0 by ring, hd, add_zero, zero_pow two_ne_zero, zero_add,
        show (-x₀ - x₀) * ((-x₀ - x₀) * (a + 2 * x₀ ^ 2)) =
          (-x₀ - x₀) ^ 2 * (a + 2 * x₀ ^ 2) by ring] at hm2
      nlinarith
  · rintro ⟨ha, hu⟩ z
    have h1 : 0 ≤ (z - x₀) ^ 2 * ((z + x₀) ^ 2 + (a + 2 * x₀ ^ 2)) :=
      mul_nonneg (sq_nonneg _) (by linarith [sq_nonneg (z + x₀)])
    linarith [hid z, show (z - x₀) * ((z - x₀) * ((z + x₀) ^ 2 + (a + 2 * x₀ ^ 2)) +
      (4 * x₀ ^ 3 + 2 * a * x₀ - u)) =
      (z - x₀) ^ 2 * ((z + x₀) ^ 2 + (a + 2 * x₀ ^ 2)) by rw [hu]; ring]

/-- **Appendix B (line 1502)**: closed-form dual proximal update for `g(x) = x^2` on `ℝ`:
`y_{n+1} = 2 * (y_n + τ * xBar_n) / (τ + 2)`. -/
theorem ex1_dual_prox_isMinOn {τ : ℝ} (hτ : 0 < τ) (y₀ xBar : ℝ) :
    IsMinOn (fun y : ℝ ↦ ((y ^ 2 / 4 - xBar * y + (2 * τ)⁻¹ * (y - y₀) ^ 2 : ℝ) : EReal))
      Set.univ (2 * (y₀ + τ * xBar) / (τ + 2)) := by
  let yStar : ℝ := 2 * (y₀ + τ * xBar) / (τ + 2)
  have hτ2 : 0 < τ + 2 := by linarith
  refine isMinOn_univ_iff.2 fun y ↦ EReal.coe_le_coe_iff.2 ?_
  have hid : y ^ 2 / 4 - xBar * y + (2 * τ)⁻¹ * (y - y₀) ^ 2 -
      (yStar ^ 2 / 4 - xBar * yStar + (2 * τ)⁻¹ * (yStar - y₀) ^ 2) =
      ((τ + 2) / (4 * τ)) * (y - yStar) ^ 2 := by
    dsimp only [yStar]; field_simp [hτ.ne', hτ2.ne']; ring
  linarith [hid, mul_nonneg (div_nonneg hτ2.le (by positivity : 0 ≤ 4 * τ)) (sq_nonneg (y - yStar))]

private lemma quadConjugate_mul_sq_of_gt {c a u : ℝ} (ha : -c < a) :
    quadConjugate (fun x : ℝ ↦ ((c * x ^ 2 : ℝ) : EReal)) (WithLp.toLp 2 (a, u)) =
      ((u ^ 2 / (4 * (a + c)) : ℝ) : EReal) := by
  have heq : (fun x : ℝ ↦ ((c * x ^ 2 : ℝ) : EReal)) =
      fun x : ℝ ↦ ((c * ‖x‖ ^ 2 : ℝ) : EReal) := by
    ext x; simp [Real.norm_eq_abs, sq_abs]
  rw [heq]
  simpa [Real.norm_eq_abs, sq_abs] using
    (quadConjugate_mul_norm_sq (X := ℝ) c (WithLp.toLp 2 (a, u))).1 (by simpa using ha)

/-- **Appendix B (`\label{ex1: g* convex subgrad}`, line 1519)**: for `h(x) = c * x^2` on `ℝ` and
`a₀ > -c`, `(aBar, uBar)` belongs to the convex subdifferential `∂ h^*_Φ(a₀, u₀)` if and only if
`uBar = u₀ / (2 * (a₀ + c))` and `aBar = -(uBar ^ 2)`. -/
theorem mem_subdifferential_quadConjugate_mul_sq_iff {c a₀ : ℝ} (ha₀ : -c < a₀) (u₀ : ℝ)
    (ψ : WithLp 2 (ℝ × ℝ)) :
    ψ ∈ TauCeti.subdifferential (innerₗ (WithLp 2 (ℝ × ℝ)))
      (quadConjugate (fun x : ℝ ↦ ((c * x ^ 2 : ℝ) : EReal))) (WithLp.toLp 2 (a₀, u₀)) ↔
      (WithLp.ofLp ψ).2 = u₀ / (2 * (a₀ + c)) ∧
        (WithLp.ofLp ψ).1 = -((WithLp.ofLp ψ).2 ^ 2) := by
  let h : ℝ → EReal := fun x ↦ ((c * x ^ 2 : ℝ) : EReal)
  have hh_eq : h = fun x : ℝ ↦ ((c * ‖x‖ ^ 2 : ℝ) : EReal) := by
    ext x; simp [h, Real.norm_eq_abs, sq_abs]
  have hconj₀ := quadConjugate_mul_sq_of_gt ha₀ (u := u₀)
  have hac : 0 < a₀ + c := by linarith
  set aBar := (WithLp.ofLp ψ).1; set uBar := (WithLp.ofLp ψ).2
  rw [TauCeti.mem_subdifferential_iff, hconj₀]
  simp only [ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top, not_false_eq_true, true_and,
    innerₗ_apply_apply, WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial]
  constructor
  · intro hsub
    set uStar : ℝ := u₀ / (2 * (a₀ + c))
    have hu₀_eq : u₀ = 2 * (a₀ + c) * uStar := by
      dsimp only [uStar]; field_simp [hac.ne']
    have hu_eq : uBar = uStar := by
      have hp := hsub (WithLp.toLp 2 (a₀, u₀ + 2 * (a₀ + c) * (uBar - uStar)))
      rw [quadConjugate_mul_sq_of_gt ha₀, ← EReal.coe_add, EReal.coe_le_coe_iff] at hp
      simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub] at hp
      change u₀ ^ 2 / (4 * (a₀ + c)) +
        (aBar * (a₀ - a₀) + uBar * (u₀ + 2 * (a₀ + c) * (uBar - uStar) - u₀)) ≤
        (u₀ + 2 * (a₀ + c) * (uBar - uStar)) ^ 2 / (4 * (a₀ + c)) at hp
      have hp' := (le_div_iff₀ (by positivity : 0 < 4 * (a₀ + c))).1 hp
      have hdiv : u₀ ^ 2 / (4 * (a₀ + c)) * (4 * (a₀ + c)) = u₀ ^ 2 :=
        div_mul_cancel₀ _ (by positivity)
      have hid : -((2 * (a₀ + c) * (uBar - uStar)) ^ 2) =
          (u₀ + 2 * (a₀ + c) * (uBar - uStar)) ^ 2 -
            (u₀ ^ 2 + (aBar * (a₀ - a₀) + uBar * (u₀ + 2 * (a₀ + c) * (uBar - uStar) - u₀)) *
              (4 * (a₀ + c))) := by rw [hu₀_eq]; ring
      have hsq0 : (2 * (a₀ + c) * (uBar - uStar)) ^ 2 ≤ 0 := by
        linarith [show (u₀ ^ 2 / (4 * (a₀ + c)) +
          (aBar * (a₀ - a₀) + uBar * (u₀ + 2 * (a₀ + c) * (uBar - uStar) - u₀))) *
          (4 * (a₀ + c)) =
          u₀ ^ 2 + (aBar * (a₀ - a₀) + uBar * (u₀ + 2 * (a₀ + c) * (uBar - uStar) - u₀)) *
            (4 * (a₀ + c)) by linear_combination hdiv]
      have hprod0 : 2 * (a₀ + c) * (uBar - uStar) = 0 :=
        sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _))
      exact sub_eq_zero.1 ((mul_eq_zero.1 hprod0).resolve_left (by positivity))
    have ha_le : aBar ≤ -(uStar ^ 2) := by
      have hp := hsub (WithLp.toLp 2 (a₀ + 1, u₀ + 2 * uStar))
      rw [quadConjugate_mul_sq_of_gt (by linarith), ← EReal.coe_add, EReal.coe_le_coe_iff] at hp
      simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub] at hp
      change u₀ ^ 2 / (4 * (a₀ + c)) + (aBar * (a₀ + 1 - a₀) + uBar * (u₀ + 2 * uStar - u₀)) ≤
        (u₀ + 2 * uStar) ^ 2 / (4 * (a₀ + 1 + c)) at hp
      rw [hu_eq, hu₀_eq] at hp
      have h1 : (2 * (a₀ + c) * uStar) ^ 2 / (4 * (a₀ + c)) = (a₀ + c) * uStar ^ 2 := by
        field_simp [hac.ne']; ring
      have h2 : (2 * (a₀ + c) * uStar + 2 * uStar) ^ 2 / (4 * (a₀ + 1 + c)) =
          (a₀ + c + 1) * uStar ^ 2 := by
        field_simp [(by linarith : a₀ + 1 + c ≠ 0)]; ring
      rw [h1, h2] at hp
      linarith
    have ha_ge : -(uStar ^ 2) ≤ aBar := by
      set δ : ℝ := (a₀ + c) / 2
      have hδ : 0 < δ := by dsimp only [δ]; linarith
      have hm := hsub (WithLp.toLp 2 (a₀ - δ, u₀ - 2 * δ * uStar))
      rw [quadConjugate_mul_sq_of_gt (by dsimp only [δ]; linarith), ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hm
      simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub] at hm
      change u₀ ^ 2 / (4 * (a₀ + c)) +
        (aBar * (a₀ - δ - a₀) + uBar * (u₀ - 2 * δ * uStar - u₀)) ≤
        (u₀ - 2 * δ * uStar) ^ 2 / (4 * (a₀ - δ + c)) at hm
      rw [hu_eq, hu₀_eq] at hm
      have h1 : (2 * (a₀ + c) * uStar) ^ 2 / (4 * (a₀ + c)) = (a₀ + c) * uStar ^ 2 := by
        field_simp [hac.ne']; ring
      have h2 : (2 * (a₀ + c) * uStar - 2 * δ * uStar) ^ 2 / (4 * (a₀ - δ + c)) =
          (a₀ + c - δ) * uStar ^ 2 := by
        have hne : a₀ - δ + c ≠ 0 := by dsimp only [δ]; linarith
        field_simp [hne]; dsimp only [δ]; ring
      rw [h1, h2] at hm
      nlinarith
    exact ⟨hu_eq, by rw [hu_eq]; exact le_antisymm ha_le ha_ge⟩
  · rintro ⟨hu, ha⟩ φ
    set a := (WithLp.ofLp φ).1; set u := (WithLp.ofLp φ).2
    rcases lt_trichotomy (-c) a with ha_gt | ha_eq | ha_lt
    · rw [show φ = WithLp.toLp 2 (a, u) from rfl, quadConjugate_mul_sq_of_gt ha_gt,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub]
      change u₀ ^ 2 / (4 * (a₀ + c)) + (aBar * (a - a₀) + uBar * (u - u₀)) ≤
        u ^ 2 / (4 * (a + c))
      have hid : u ^ 2 / (4 * (a + c)) - (u₀ ^ 2 / (4 * (a₀ + c)) +
          ((a - a₀) * aBar + (u - u₀) * uBar)) =
          (u - 2 * (a + c) * uBar) ^ 2 / (4 * (a + c)) := by
        rw [ha, hu]; field_simp [hac.ne', (by linarith : a + c ≠ 0)]; ring
      linarith [div_nonneg (sq_nonneg (u - 2 * (a + c) * uBar)) (by linarith : 0 ≤ 4 * (a + c))]
    · rw [show φ = WithLp.toLp 2 (a, u) from rfl, ← ha_eq]; by_cases hu0 : u = 0
      · rw [hu0, show quadConjugate (fun x : ℝ ↦ ((c * x ^ 2 : ℝ) : EReal))
            (WithLp.toLp 2 ((-c), (0 : ℝ))) = 0 by
          change quadConjugate h _ = 0
          rw [hh_eq]; exact (quadConjugate_mul_norm_sq (X := ℝ) c _).2.1 ⟨by simp, by simp⟩,
          ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff]
        simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub]
        change u₀ ^ 2 / (4 * (a₀ + c)) + (aBar * (-c - a₀) + uBar * (0 - u₀)) ≤ 0
        have hid : -(u₀ ^ 2 / (4 * (a₀ + c)) + ((-c - a₀) * aBar + (0 - u₀) * uBar)) = 0 := by
          rw [ha, hu]; field_simp [hac.ne']; ring
        linarith
      · change _ ≤ quadConjugate h _
        rw [hh_eq, (quadConjugate_mul_norm_sq (X := ℝ) c (WithLp.toLp 2 ((-c), u))).2.2.1
            ⟨by simp, by simpa using hu0⟩]
        exact le_top
    · rw [show φ = WithLp.toLp 2 (a, u) from rfl]
      change _ ≤ quadConjugate h _
      rw [hh_eq,
        (quadConjugate_mul_norm_sq (X := ℝ) c (WithLp.toLp 2 (a, u))).2.2.2 (by simpa using ha_lt)]
      exact le_top

/-- **Appendix B (`\label{ex1: g* convex subgrad}`, line 1520)**: for `h(x) = c * x^2` on `ℝ` and
`a₀ < -c`, the convex subdifferential `∂ h^*_Φ(a₀, u₀)` is empty. -/
theorem subdifferential_quadConjugate_mul_sq_eq_empty_of_lt {c a₀ : ℝ} (ha₀ : a₀ < -c) (u₀ : ℝ) :
    TauCeti.subdifferential (innerₗ (WithLp 2 (ℝ × ℝ)))
      (quadConjugate (fun x : ℝ ↦ ((c * x ^ 2 : ℝ) : EReal))) (WithLp.toLp 2 (a₀, u₀)) = ∅ := by
  have heq : (fun x : ℝ ↦ ((c * x ^ 2 : ℝ) : EReal)) =
      fun x : ℝ ↦ ((c * ‖x‖ ^ 2 : ℝ) : EReal) := by
    ext x; simp [Real.norm_eq_abs, sq_abs]
  have htop : quadConjugate (fun x : ℝ ↦ ((c * x ^ 2 : ℝ) : EReal)) (WithLp.toLp 2 (a₀, u₀)) =
      ⊤ := by
    rw [heq]; exact (quadConjugate_mul_norm_sq (X := ℝ) c (WithLp.toLp 2 (a₀, u₀))).2.2.2
      (by simpa using ha₀)
  ext ψ
  rw [TauCeti.mem_subdifferential_iff, htop]
  simp

/-- **Appendix B (`\label{ex1: g* lsc subgrad}`, line 1541)**: at `φ₀ = (-c, 0)`, every `w : ℝ`
belongs to `∂_X h^*_Φ(-c, 0)` for `h(x) = c * x^2`. -/
theorem mem_primalSubdifferential_quadConjugate_mul_sq_of_eq (c w : ℝ) :
    w ∈ primalSubdifferential (quadConjugate (fun x : ℝ ↦ ((c * x ^ 2 : ℝ) : EReal)))
      (WithLp.toLp 2 (-c, 0)) := by
  let h : ℝ → EReal := fun x ↦ ((c * x ^ 2 : ℝ) : EReal)
  have hh_eq : h = fun x : ℝ ↦ ((c * ‖x‖ ^ 2 : ℝ) : EReal) := by
    ext x; simp [h, Real.norm_eq_abs, sq_abs]
  have h0 : quadConjugate h (WithLp.toLp 2 (-c, 0)) = 0 := by
    rw [hh_eq]; exact (quadConjugate_mul_norm_sq (X := ℝ) c _).2.1 ⟨by simp, by simp⟩
  rw [mem_primalSubdifferential_iff, h0]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun φ ↦ ?_⟩
  rw [zero_add]
  have hle := sub_le_quadConjugate h w φ
  have heval : (quadEval φ w : EReal) - h w =
      ((quadEval φ w - quadEval (WithLp.toLp 2 (-c, 0)) w : ℝ) : EReal) := by
    simp only [h, quadEval_toLp, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs,
      mul_zero, add_zero, ← EReal.coe_sub]
    congr 1; ring
  rwa [heval] at hle

/-- **Appendix B (`\label{ex1: g* lsc subgrad}`, line 1542)**: for `h(x) = c * x^2` on `ℝ` and
`-c < a₀`, `w ∈ ∂_X h^*_Φ(a₀, u₀)` if and only if `w = u₀ / (2 * (a₀ + c))`. -/
theorem mem_primalSubdifferential_quadConjugate_mul_sq_of_gt {c a₀ : ℝ} (ha₀ : -c < a₀)
    (u₀ w : ℝ) :
    w ∈ primalSubdifferential (quadConjugate (fun x : ℝ ↦ ((c * x ^ 2 : ℝ) : EReal)))
      (WithLp.toLp 2 (a₀, u₀)) ↔ w = u₀ / (2 * (a₀ + c)) := by
  let h : ℝ → EReal := fun x ↦ ((c * x ^ 2 : ℝ) : EReal)
  have hh_eq : h = fun x : ℝ ↦ ((c * ‖x‖ ^ 2 : ℝ) : EReal) := by
    ext x; simp [h, Real.norm_eq_abs, sq_abs]
  have hac : 0 < a₀ + c := by linarith
  rw [mem_primalSubdifferential_iff, quadConjugate_mul_sq_of_gt ha₀]
  simp only [ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top, not_false_eq_true, true_and]
  constructor
  · intro hsub
    have hp := hsub (WithLp.toLp 2 (a₀, 2 * (a₀ + c) * w))
    rw [quadConjugate_mul_sq_of_gt ha₀, ← EReal.coe_add, EReal.coe_le_coe_iff] at hp
    simp only [quadEval_toLp, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs] at hp
    have hD : 4 * (a₀ + c) ≠ 0 := by positivity
    field_simp [hD] at hp
    have hlin : 2 * (a₀ + c) * w = u₀ :=
      sub_eq_zero.1 (sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (2 * (a₀ + c) * w - u₀)]))
    rw [← hlin]; field_simp [hac.ne']
  · rintro rfl φ
    set a := (WithLp.ofLp φ).1; set u := (WithLp.ofLp φ).2
    rcases lt_trichotomy (-c) a with ha_gt | ha_eq | ha_lt
    · rw [show φ = WithLp.toLp 2 (a, u) from rfl, quadConjugate_mul_sq_of_gt ha_gt,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      simp only [quadEval_toLp, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
      set wStar : ℝ := u₀ / (2 * (a₀ + c))
      have hid : u ^ 2 / (4 * (a + c)) - (u₀ ^ 2 / (4 * (a₀ + c)) +
          ((-a * wStar ^ 2 + u * wStar) - (-a₀ * wStar ^ 2 + u₀ * wStar))) =
          (u - 2 * (a + c) * wStar) ^ 2 / (4 * (a + c)) := by
        dsimp only [wStar]; field_simp [hac.ne', (by linarith : a + c ≠ 0)]; ring
      linarith [div_nonneg (sq_nonneg (u - 2 * (a + c) * wStar)) (by linarith : 0 ≤ 4 * (a + c))]
    · rw [show φ = WithLp.toLp 2 (a, u) from rfl, ← ha_eq]; by_cases hu0 : u = 0
      · rw [hu0, show quadConjugate (fun x : ℝ ↦ ((c * x ^ 2 : ℝ) : EReal))
            (WithLp.toLp 2 ((-c), (0 : ℝ))) = 0 by
          change quadConjugate h _ = 0
          rw [hh_eq]; exact (quadConjugate_mul_norm_sq (X := ℝ) c _).2.1 ⟨by simp, by simp⟩,
          ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff]
        simp only [quadEval_toLp, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
        have hid : -(u₀ ^ 2 / (4 * (a₀ + c)) + ((-(-c) * (u₀ / (2 * (a₀ + c))) ^ 2 +
            0 * (u₀ / (2 * (a₀ + c)))) - (-a₀ * (u₀ / (2 * (a₀ + c))) ^ 2 +
            u₀ * (u₀ / (2 * (a₀ + c)))))) = 0 := by field_simp [hac.ne']; ring
        linarith
      · change _ ≤ quadConjugate h _
        rw [hh_eq, (quadConjugate_mul_norm_sq (X := ℝ) c (WithLp.toLp 2 ((-c), u))).2.2.1
            ⟨by simp, by simpa using hu0⟩]
        exact le_top
    · rw [show φ = WithLp.toLp 2 (a, u) from rfl]
      change _ ≤ quadConjugate h _
      rw [hh_eq,
        (quadConjugate_mul_norm_sq (X := ℝ) c (WithLp.toLp 2 (a, u))).2.2.2 (by simpa using ha_lt)]
      exact le_top

/-- **Appendix B (`\label{ex1: g* lsc subgrad}`, line 1543)**: when `a₀ < -c` or
`(a₀ = -c ∧ u₀ ≠ 0)`, `∂_X h^*_Φ(a₀, u₀) = ∅`. -/
theorem primalSubdifferential_quadConjugate_mul_sq_eq_empty {c : ℝ} {φ₀ : WithLp 2 (ℝ × ℝ)}
    (h : (WithLp.ofLp φ₀).1 < -c ∨ ((WithLp.ofLp φ₀).1 = -c ∧ (WithLp.ofLp φ₀).2 ≠ 0)) :
    primalSubdifferential (quadConjugate (fun x : ℝ ↦ ((c * x ^ 2 : ℝ) : EReal))) φ₀ = ∅ := by
  have heq : (fun x : ℝ ↦ ((c * x ^ 2 : ℝ) : EReal)) =
      fun x : ℝ ↦ ((c * ‖x‖ ^ 2 : ℝ) : EReal) := by
    ext x; simp [Real.norm_eq_abs, sq_abs]
  have htop : quadConjugate (fun x : ℝ ↦ ((c * x ^ 2 : ℝ) : EReal)) φ₀ = ⊤ := by
    rw [heq]; rcases h with hlt | heq'
    · exact (quadConjugate_mul_norm_sq (X := ℝ) c φ₀).2.2.2 (by simpa using hlt)
    · exact (quadConjugate_mul_norm_sq (X := ℝ) c φ₀).2.2.1 ⟨by simpa using heq'.1, heq'.2⟩
  ext w
  rw [mem_primalSubdifferential_iff, htop]
  simp only [Set.mem_empty_iff_false, iff_false, not_and, EReal.top_add_coe, top_le_iff,
    not_forall]
  intro _ hne
  refine ⟨WithLp.toLp 2 (|c| + 1, 0), ?_⟩
  rw [heq, (quadConjugate_mul_norm_sq (X := ℝ) c (WithLp.toLp 2 (|c| + 1, 0))).1
    (by simp; linarith [neg_abs_le c])]
  exact EReal.coe_ne_top _

/-- **Appendix B (perturbed subdifferential counterexample, line 1563)**: for `h(x) = c * x^2`,
`k(a, u) = a * d^2` with `d ≠ 0`, and `-c < a₀`, `∂_X (h^*_Φ - k)(a₀, u₀) = ∅` (testing
`φ = (a, 2(a + c)x)` as `a → +∞` gives asymptotic slope `x^2 - d^2 < x^2`, contradicting the
formula `{x | (u₀ - 2(a₀ + c)x)^2 = 8(a₀ + c)^2 d^2}` in line 1563). -/
theorem primalSubdifferential_quadConjugate_mul_sq_sub_linear_eq_empty {c a₀ : ℝ}
    (ha₀ : -c < a₀) (u₀ : ℝ) {d : ℝ} (hd : d ≠ 0) :
    primalSubdifferential
      (fun φ : WithLp 2 (ℝ × ℝ) ↦
        quadConjugate (fun z : ℝ ↦ ((c * z ^ 2 : ℝ) : EReal)) φ -
          (((WithLp.ofLp φ).1 * d ^ 2 : ℝ) : EReal))
      (WithLp.toLp 2 (a₀, u₀)) = ∅ := by
  let h : ℝ → EReal := fun z ↦ ((c * z ^ 2 : ℝ) : EReal)
  have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero hd
  ext x
  rw [mem_primalSubdifferential_iff]
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hsub
  obtain ⟨_, _, hsub'⟩ := hsub
  let B : ℝ := u₀ ^ 2 / (4 * (a₀ + c)) - a₀ * d ^ 2 + a₀ * x ^ 2 - u₀ * x + c * x ^ 2
  let a : ℝ := max (a₀ + 1) ((|B| + 1) / d ^ 2)
  have ha_gt_a₀ : a₀ < a := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have ha_gt_c : -c < a := lt_trans ha₀ ha_gt_a₀
  have ha_bd : |B| + 1 ≤ a * d ^ 2 :=
    (div_le_iff₀ hd2).1 (le_max_right _ _)
  have htest := hsub' (WithLp.toLp 2 (a, 2 * (a + c) * x))
  change (quadConjugate h (WithLp.toLp 2 (a₀, u₀)) - (((WithLp.ofLp (WithLp.toLp 2 (a₀, u₀))).1 *
    d ^ 2 : ℝ) : EReal)) + ((quadEval (WithLp.toLp 2 (a, 2 * (a + c) * x)) x -
    quadEval (WithLp.toLp 2 (a₀, u₀)) x : ℝ) : EReal) ≤
    quadConjugate h (WithLp.toLp 2 (a, 2 * (a + c) * x)) -
    (((WithLp.ofLp (WithLp.toLp 2 (a, 2 * (a + c) * x))).1 * d ^ 2 : ℝ) : EReal) at htest
  rw [quadConjugate_mul_sq_of_gt ha₀, quadConjugate_mul_sq_of_gt ha_gt_c] at htest
  simp only [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff,
    quadEval_toLp, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs] at htest
  have hval : (2 * (a + c) * x) ^ 2 / (4 * (a + c)) = (a + c) * x ^ 2 := by
    field_simp [(by linarith : a + c ≠ 0)]; ring
  rw [hval] at htest
  have hlin : B + a * d ^ 2 ≤ 0 := by
    dsimp only [B]
    linarith [show -a * x ^ 2 + x * (2 * (a + c) * x) - (-a₀ * x ^ 2 + x * u₀) -
      (a + c) * x ^ 2 = a₀ * x ^ 2 - u₀ * x + c * x ^ 2 by ring]
  linarith [neg_abs_le B]

end AppendixB

end Papers.arxiv_2601_07076

end
