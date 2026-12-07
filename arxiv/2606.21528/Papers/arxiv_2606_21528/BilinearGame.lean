module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Motahareh Sohrabi, Jianxin You, Simon
   Lacoste-Julien, Eduard Gorbunov, Gauthier Gidel, "Accelerated and Stable Convergence with
   Anchored Generalized Optimistic Method", arXiv:2606.21528v2, https://arxiv.org/abs/2606.21528.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.Cohypomonotone
public import Papers.arxiv_2606_21528.Deterministic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm

/-!
# Bilinear Game Asymptotics and Negative-Comonotone Benchmark (`arXiv:2606.21528v2`)

Formalization of the bilinear asymptotic analysis and negative-comonotonicity benchmark from
Sohrabi, You, Lacoste-Julien, Gorbunov, and Gidel (`arXiv:2606.21528v2`):

1. **Bilinear game asymptotic analysis (Appendix A.5, `app:bilinear`, `eq:bilinear-rate`)**:
   - Exact divergence counterexample at `\theta = 1` (`L = 1`, `a = 1`, `b = 2`, `x_0 = (0, 1)`),
     where `\lambda^2 - (1 + 2i)\lambda + i = 0` has an unstable root
     `|\lambda_+|^2 = 2 + \sqrt{3} > 1`, so `‖G(x_k)‖^2 \to +\infty` and `eq:bilinear-rate` fails
     when `\theta \le \sqrt{3}`.
   - Sharp repaired asymptotic convergence theorem: for all `L > 0`, `0 < a < b`,
     `\theta > \sqrt{3}`, and every initialization `x_0 \in \mathbb{R}^2` (including the `(p, q)`
     parameterization `x_0 = \frac{a\theta}{b - a}(-q, p)`),
     $$((k + b - a))^2 \|G(x_k)\|^2 \;\longrightarrow\; (a\theta L)^2 \|x_0 - x^\star\|^2
       \qquad (k \to \infty).$$
2. **Negative comonotonicity benchmark (Section 6.1 & Appendix C.1, `ass:rho-comon`)**:
   - Definition of `\rho`-comonotonicity (`IsRhoComonotone`), equivalence with canonical set-valued
     co-hypomonotonicity (`MonotoneOperator.IsSetCohypomonotone (-ρ) (MonotoneOperator.ofFun G)`),
     and proof that `f(x, y) = -\frac{1}{6}x^2 + \frac{2\sqrt{2}}{3}xy + \frac{1}{6}y^2` has a
     `1`-Lipschitz, `(-1/3)`-comonotone, non-monotone saddle gradient operator.

## Main declarations

- `Papers.arxiv_2606_21528.bilinearGameFun`,
  `Papers.arxiv_2606_21528.bilinearGoma_theta_one_diverges`,
  `Papers.arxiv_2606_21528.bilinearGoma_rate_of_gt_sqrt_three`,
  `Papers.arxiv_2606_21528.bilinearGoma_rate_of_gt_sqrt_three_pq`: bilinear game counterexample
  at `\theta = 1` and repaired asymptotic rate for `\theta > \sqrt{3}` (`app:bilinear`).
- `Papers.arxiv_2606_21528.IsRhoComonotone`,
  `Papers.arxiv_2606_21528.isRhoComonotone_iff_isSetCohypomonotone`,
  `Papers.arxiv_2606_21528.negComonQuadFun`,
  `Papers.arxiv_2606_21528.negComonQuad_isLipschitz_one`,
  `Papers.arxiv_2606_21528.negComonQuad_isRhoComonotone`,
  `Papers.arxiv_2606_21528.negComonQuad_not_isMonotoneOperator`: negative-comonotone witness and
  canonical `MonotoneOperator.IsSetCohypomonotone` bridge (`ass:rho-comon`, Section 6.1 &
  Appendix C.1).

## Source correspondence

Anchored to the compiled LaTeX source of `arXiv:2606.21528v2`:

- Appendix A.5.
- Section 6.1 & Appendix C.1.

## Formalization Notes

In Appendix A.5, the asymptotic rate for
`f(x, y) = L x y` is stated for all `\theta > 0`, whereas the characteristic equation
`\lambda^2 - (1 + 2i/\theta)\lambda + i/\theta = 0` has spectral radius `< 1` if and only if
`\theta > \sqrt{3}`.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2606_21528

/-! ### Helper for One-Dimensional Real Derivatives -/

private lemma hasDerivAt_quad_linear (a b c x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ a * u ^ 2 + b * u + c) (2 * a * x + b) x := by
  have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have h2 : HasDerivAt (fun u : ℝ ↦ a * u ^ 2) (a * (2 * x)) x := h1.const_mul a
  have h3 : HasDerivAt (fun u : ℝ ↦ b * u) (b * 1) x := (hasDerivAt_id x).const_mul b
  convert (h2.add h3).add_const c using 1
  ring

private lemma gradient_quad_linear (a b c x : ℝ) :
    gradient (fun u : ℝ ↦ a * u ^ 2 + b * u + c) x = 2 * a * x + b :=
  (hasDerivAt_quad_linear a b c x).hasGradientAt.gradient

/-! ### Appendix A.5: Bilinear Game Counterexample & Repaired Rate -/

section BilinearGame

/-- Bilinear two-player saddle objective `f(x, y) = L x y`. -/
def bilinearGameFun (L : ℝ) (z : ℝ × ℝ) : ℝ := L * z.1 * z.2

/-- Definitional unfolding of `bilinearGameFun`. -/
theorem bilinearGameFun_def (L : ℝ) (z : ℝ × ℝ) : bilinearGameFun L z = L * z.1 * z.2 := rfl

/-- `(0, 0)` is a saddle point of `bilinearGameFun L`. -/
theorem isSaddlePoint_bilinearGameFun (L : ℝ) : IsSaddlePoint (bilinearGameFun L) (0, 0) :=
  fun _ _ ↦ by simp [bilinearGameFun]

/-- Explicit formula for the saddle gradient operator `G(x, y) = (L y, -L x)` of
`bilinearGameFun L` on `WithLp 2 (ℝ × ℝ)`. -/
theorem saddleGradOp_bilinearGameFun_eq (L : ℝ) (z : WithLp 2 (ℝ × ℝ)) :
    saddleGradOp (bilinearGameFun L) z =
      WithLp.toLp 2 (L * z.ofLp.2, -L * z.ofLp.1) := by
  rw [saddleGradOp_def]
  have hx : gradient (fun u : ℝ ↦ bilinearGameFun L (u, z.ofLp.2)) z.ofLp.1 = L * z.ofLp.2 := by
    have hfun : (fun u : ℝ ↦ bilinearGameFun L (u, z.ofLp.2)) =
        fun u : ℝ ↦ 0 * u ^ 2 + (L * z.ofLp.2) * u + 0 := by ext u; simp [bilinearGameFun]; ring
    rw [hfun, gradient_quad_linear]; ring
  have hy : gradient (fun v : ℝ ↦ bilinearGameFun L (z.ofLp.1, v)) z.ofLp.2 = L * z.ofLp.1 := by
    have hfun : (fun v : ℝ ↦ bilinearGameFun L (z.ofLp.1, v)) =
        fun v : ℝ ↦ 0 * v ^ 2 + (L * z.ofLp.1) * v + 0 := by ext v; simp [bilinearGameFun]
    rw [hfun, gradient_quad_linear]; ring
  rw [hx, hy]
  exact congrArg (WithLp.toLp 2) (Prod.ext rfl (by simp))

private lemma lp2_prod_norm_sq (a b : ℝ × ℝ) :
    ‖WithLp.toLp 2 a - WithLp.toLp 2 b‖ ^ 2 = (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]; simp only [Real.norm_eq_abs, sq_abs]; rfl

private lemma lp2_norm_sq (u : WithLp 2 (ℝ × ℝ)) : ‖u‖ ^ 2 = u.ofLp.1 ^ 2 + u.ofLp.2 ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]; simp only [Real.norm_eq_abs, sq_abs]; rfl

/-- The saddle gradient operator of `bilinearGameFun L` is monotone for every `L : ℝ`. -/
theorem isMonotoneOperator_bilinearGame (L : ℝ) :
    IsMonotoneOperator (saddleGradOp (bilinearGameFun L)) := by
  intro u v
  rw [saddleGradOp_bilinearGameFun_eq, saddleGradOp_bilinearGameFun_eq]
  have hinner :
      ⟪WithLp.toLp 2 (L * u.ofLp.2, -L * u.ofLp.1) -
          WithLp.toLp 2 (L * v.ofLp.2, -L * v.ofLp.1), u - v⟫_ℝ = 0 := by
    simp only [WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub,
      RCLike.inner_apply, conj_trivial]
    ring
  linarith

/-- The saddle gradient operator of `bilinearGameFun L` is `L`-Lipschitz for `0 ≤ L`. -/
theorem isLipschitzOperator_bilinearGame {L : ℝ} (hL : 0 ≤ L) :
    IsLipschitzOperator L (saddleGradOp (bilinearGameFun L)) := by
  intro u v
  rw [saddleGradOp_bilinearGameFun_eq, saddleGradOp_bilinearGameFun_eq]
  have hsq :
      ‖WithLp.toLp 2 (L * u.ofLp.2, -L * u.ofLp.1) -
          WithLp.toLp 2 (L * v.ofLp.2, -L * v.ofLp.1)‖ ^ 2 = (L * ‖u - v‖) ^ 2 := by
    rw [lp2_prod_norm_sq, mul_pow, lp2_norm_sq]
    simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub]
    ring
  exact le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg hL (norm_nonneg _)) hsq.le

private noncomputable def pairToComplex (z : WithLp 2 (ℝ × ℝ)) : ℂ := ⟨z.ofLp.1, z.ofLp.2⟩

private lemma pairToComplex_add (u v : WithLp 2 (ℝ × ℝ)) :
    pairToComplex (u + v) = pairToComplex u + pairToComplex v := by apply Complex.ext <;> rfl

private lemma pairToComplex_sub (u v : WithLp 2 (ℝ × ℝ)) :
    pairToComplex (u - v) = pairToComplex u - pairToComplex v := by apply Complex.ext <;> rfl

private lemma pairToComplex_smul (c : ℝ) (u : WithLp 2 (ℝ × ℝ)) :
    pairToComplex (c • u) = (c : ℂ) * pairToComplex u := by
  apply Complex.ext <;> simp [pairToComplex]

private lemma norm_sq_pairToComplex (z : WithLp 2 (ℝ × ℝ)) :
    ‖pairToComplex z‖ ^ 2 = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, WithLp.prod_norm_sq_eq_of_L2]
  simp [pairToComplex, Real.norm_eq_abs, sq]

private lemma pairToComplex_bilinearGrad (L : ℝ) (z : WithLp 2 (ℝ × ℝ)) :
    pairToComplex (saddleGradOp (bilinearGameFun L) z) =
      -(L : ℂ) * Complex.I * pairToComplex z := by
  rw [saddleGradOp_bilinearGameFun_eq]
  apply Complex.ext <;> simp [pairToComplex]

private lemma bilinear_rescaled_recurrences (L a b θ : ℝ)
    (hL : L ≠ 0) (ha : 0 < a) (hb : a < b) (hθ : θ ≠ 0) (x₀ : WithLp 2 (ℝ × ℝ)) :
    let G := saddleGradOp (bilinearGameFun L)
    let β : ℕ → ℝ := fun j ↦ a / ((j : ℝ) + b)
    let η : ℝ := 1 / (θ * L)
    let γ : ℕ → ℝ := fun j ↦ (1 - β j) * η
    let x := gomaX G x₀ β γ (fun _ ↦ η)
    let y := gomaY G x₀ β γ (fun _ ↦ η)
    let w : ℕ → ℂ := fun k ↦ (((k : ℝ) + b - a : ℝ) : ℂ) * pairToComplex (x k)
    let u : ℕ → ℂ := fun k ↦ (((k : ℝ) + b : ℝ) : ℂ) * pairToComplex (y k)
    let p : ℂ := Complex.I * ((1 / θ : ℝ) : ℂ)
    let z₀ : ℂ := pairToComplex x₀
    (u 0 = w 0 + (a : ℂ) * z₀ + p * w 0) ∧
    (∀ k : ℕ, u (k + 1) = w (k + 1) + (a : ℂ) * z₀ +
      (((((k + 1 : ℕ) : ℝ) + b - a) / (((k + 1 : ℕ) : ℝ) + b - 1) : ℝ) : ℂ) * p * u k) ∧
    (∀ k : ℕ, w (k + 1) =
      (((((k : ℝ) + b - a + 1) / ((k : ℝ) + b) : ℝ) : ℂ) * (w k + (a : ℂ) * z₀ + p * u k))) := by
  intro G β η γ x y w u p z₀
  have hkb_pos : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + b := fun k ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hy_eq : ∀ k : ℕ,
      u k = w k + (a : ℂ) * z₀ +
        ((((k : ℝ) + b - a : ℝ) : ℂ) * p) *
          pairToComplex (gomaYPrev G x₀ β γ (fun _ ↦ η) k) := by
    intro k
    have hkb : ((k : ℝ) + b) ≠ 0 := (hkb_pos k).ne'
    have hy_def : y k = β k • x₀ + (1 - β k) • x k -
        ((1 - β k) * η) • G (gomaYPrev G x₀ β γ (fun _ ↦ η) k) := by
      dsimp only [y, γ]; rw [gomaY_def]
    have hmap := congrArg pairToComplex hy_def
    rw [pairToComplex_sub, pairToComplex_add, pairToComplex_smul, pairToComplex_smul,
      pairToComplex_smul, pairToComplex_bilinearGrad] at hmap
    dsimp only [u, w, β, η, p, z₀]
    rw [hmap]; dsimp only [β, η]; push_cast
    have hkbC : ((k : ℂ) + (b : ℂ)) ≠ 0 := by exact_mod_cast hkb
    have hsub1 : (1 : ℂ) - (a : ℂ) / ((k : ℂ) + (b : ℂ)) =
        ((k : ℂ) + (b : ℂ) - (a : ℂ)) / ((k : ℂ) + (b : ℂ)) := by field_simp
    have hL_C : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
    have hθ_C : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
    rw [hsub1]; field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · have h0 := hy_eq 0
    have hyPrev0 : gomaYPrev G x₀ β γ (fun _ ↦ η) 0 = x₀ := rfl
    rw [hyPrev0] at h0
    dsimp only [w, z₀, x] at h0 ⊢; rw [gomaX_zero] at h0 ⊢; rw [h0]; ring
  · intro k
    have hk1 := hy_eq (k + 1)
    have hyPrev1 : gomaYPrev G x₀ β γ (fun _ ↦ η) (k + 1) = y k := rfl
    rw [hyPrev1] at hk1
    have hkb1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + b - 1 := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hkb1_ne : (((k + 1 : ℕ) : ℝ) + b - 1) ≠ 0 := hkb1_pos.ne'
    dsimp only [u] at hk1 ⊢
    rw [hk1]; push_cast
    have hneC : (((k : ℂ) + 1 + (b : ℂ) - 1)) ≠ 0 := by exact_mod_cast hkb1_ne
    have heqC : (((k : ℂ) + 1 + (b : ℂ) - 1)) = (k : ℂ) + (b : ℂ) := by ring
    rw [heqC]
    have hkbC : ((k : ℂ) + (b : ℂ)) ≠ 0 := by exact_mod_cast (hkb_pos k).ne'
    field_simp
  · intro k
    have hx_def : x (k + 1) = β k • x₀ + (1 - β k) • x k - η • G (y k) := by
      dsimp only [x]; rw [gomaX_succ]
    have hmap := congrArg pairToComplex hx_def
    rw [pairToComplex_sub, pairToComplex_add, pairToComplex_smul, pairToComplex_smul,
      pairToComplex_smul, pairToComplex_bilinearGrad] at hmap
    dsimp only [w, u, β, η, p, z₀]
    rw [hmap]; dsimp only [β, η]; push_cast
    have hL_C : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
    have hθ_C : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
    have hkbC : ((k : ℂ) + (b : ℂ)) ≠ 0 := by exact_mod_cast (hkb_pos k).ne'
    field_simp; ring

/-- **Divergence of Case I GOMA on the bilinear game at `\theta = 1`**:
For `L = 1`, `a = 1`, `b = 2`, `\theta = 1`, `\eta_\ast = 1 / (\theta L) = 1`, `\beta_k = 1/(k+2)`,
and `x_0 = (0, 1) \in \mathbb{R}^2` (`(p, q) = (1, 0)`), the Case I GOMA iterates satisfy
`‖G(x_k)‖^2 \to +\infty` as `k \to \infty` (growing exponentially at rate
`(2 + \sqrt{3})^k / (k+1)^2`), so `((k + 1))^2 ‖G(x_k)‖^2` does not converge to
`(a\theta L)^2 ‖x_0 - x^\star‖^2`. -/
theorem bilinearGoma_theta_one_diverges :
    let G := saddleGradOp (bilinearGameFun 1)
    let β : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 2)
    let η : ℝ := 1
    let γ : ℕ → ℝ := fun j ↦ (1 - β j) * η
    let x₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))
    let xStar : WithLp 2 (ℝ × ℝ) := 0
    let x := gomaX G x₀ β γ (fun _ ↦ η)
    Tendsto (fun k : ℕ ↦ ‖G (x k)‖ ^ 2) atTop atTop ∧
      ¬ Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2 * ‖G (x k)‖ ^ 2)
        atTop (𝓝 ((1 * 1 * 1 : ℝ) ^ 2 * ‖x₀ - xStar‖ ^ 2)) := by
  intro G β η γ x₀ xStar x
  have hrec := bilinear_rescaled_recurrences 1 1 2 1 one_ne_zero zero_lt_one (by norm_num)
    one_ne_zero x₀
  dsimp only at hrec
  let w : ℕ → ℂ := fun k ↦ (((k : ℝ) + 2 - 1 : ℝ) : ℂ) * pairToComplex (x k)
  let y := gomaY G x₀ β γ (fun _ ↦ η)
  let u : ℕ → ℂ := fun k ↦ (((k : ℝ) + 2 : ℝ) : ℂ) * pairToComplex (y k)
  let d : ℕ → ℂ := fun k ↦ w k + 1
  let e : ℕ → ℂ := fun k ↦ u k + 1
  have hz0 : pairToComplex x₀ = Complex.I := by
    apply Complex.ext <;> simp [pairToComplex, x₀]
  have hp : Complex.I * ((1 / (1 : ℝ) : ℝ) : ℂ) = Complex.I := by simp
  have hx_eq : x = gomaX (saddleGradOp (bilinearGameFun 1)) x₀
      (fun j : ℕ ↦ 1 / ((j : ℝ) + 2))
      (fun j : ℕ ↦ (1 - 1 / ((j : ℝ) + 2)) * (1 / (1 * 1)))
      (fun _ : ℕ ↦ 1 / (1 * 1)) := by
    dsimp only [x, G, β, γ, η]
    congr 1
    · ext j; ring
    · ext _; norm_num
  have hy_eq : y = gomaY (saddleGradOp (bilinearGameFun 1)) x₀
      (fun j : ℕ ↦ 1 / ((j : ℝ) + 2))
      (fun j : ℕ ↦ (1 - 1 / ((j : ℝ) + 2)) * (1 / (1 * 1)))
      (fun _ : ℕ ↦ 1 / (1 * 1)) := by
    dsimp only [y, G, β, γ, η]
    congr 1
    · ext j; ring
    · ext _; norm_num
  have he0 : e 0 = (1 + Complex.I) * d 0 := by
    have h0 := hrec.1
    dsimp only [e, d, w, u]
    rw [hx_eq, hy_eq, h0, hz0, hp]
    simp only [Complex.ofReal_one]
    ring
  have he_succ : ∀ k : ℕ, e (k + 1) = d (k + 1) + Complex.I * e k := by
    intro k
    have hk := hrec.2.1 k
    have hdiv : (((k + 1 : ℕ) : ℝ) + 2 - 1) / (((k + 1 : ℕ) : ℝ) + 2 - 1) = 1 := by
      have hne : (((k + 1 : ℕ) : ℝ) + 2 - 1) ≠ 0 := by
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        push_cast
        linarith
      exact div_self hne
    dsimp only [e, d, w, u]
    rw [hx_eq, hy_eq, hk, hz0, hp, hdiv]
    simp only [Complex.ofReal_one, Complex.ofReal_add, Complex.ofReal_natCast]
    ring
  have hd_succ : ∀ k : ℕ, d (k + 1) = d k + Complex.I * e k := by
    intro k
    have hk := hrec.2.2 k
    have hdiv : ((k : ℝ) + 2 - 1 + 1) / ((k : ℝ) + 2) = 1 := by
      have hne : ((k : ℝ) + 2) ≠ 0 := by positivity
      have heq : (k : ℝ) + 2 - 1 + 1 = (k : ℝ) + 2 := by ring
      rw [heq, div_self hne]
    dsimp only [e, d, w, u]
    rw [hx_eq, hy_eq, hk, hz0, hp, hdiv]
    simp only [Complex.ofReal_one, Complex.ofReal_add, Complex.ofReal_natCast]
    ring
  have hd0 : d 0 = 1 + Complex.I := by
    dsimp only [d, w, x]
    rw [gomaX_zero, hz0]
    norm_num
    ring
  have hd1 : d 1 = Complex.I * d 0 := by
    rw [hd_succ 0, he0]
    calc d 0 + Complex.I * ((1 + Complex.I) * d 0)
        = (1 + Complex.I + Complex.I ^ 2) * d 0 := by ring
      _ = Complex.I * d 0 := by rw [Complex.I_sq]; ring
  have hd_rec : ∀ k : ℕ, d (k + 2) = (1 + 2 * Complex.I) * d (k + 1) - Complex.I * d k := by
    intro k
    rw [hd_succ (k + 1), he_succ k, hd_succ k]
    ring
  let lam1 : ℂ := ⟨1 / 2, (2 + Real.sqrt 3) / 2⟩
  let lam2 : ℂ := ⟨1 / 2, (2 - Real.sqrt 3) / 2⟩
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hlam1_eq : lam1 ^ 2 = (1 + 2 * Complex.I) * lam1 - Complex.I := by
    apply Complex.ext <;> simp [lam1, sq] <;> nlinarith [hsq3]
  have hlam2_eq : lam2 ^ 2 = (1 + 2 * Complex.I) * lam2 - Complex.I := by
    apply Complex.ext <;> simp [lam2, sq] <;> nlinarith [hsq3]
  have hdiff_ne : lam1 - lam2 ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp [lam1, lam2] at him
    have hpos : (0 : ℝ) < Real.sqrt 3 := by positivity
    linarith
  let c1 : ℂ := (d 1 - lam2 * d 0) / (lam1 - lam2)
  let c2 : ℂ := (lam1 * d 0 - d 1) / (lam1 - lam2)
  have hd_closed : ∀ k : ℕ, d k = c1 * lam1 ^ k + c2 * lam2 ^ k := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero =>
      dsimp only [c1, c2]
      simp only [pow_zero, mul_one]
      field_simp
      ring
    | one =>
      dsimp only [c1, c2]
      simp only [pow_one]
      field_simp
      ring
    | more j ih0 ih1 =>
      rw [hd_rec j, ih1, ih0]
      have hp1 : lam1 ^ (j + 2) = lam1 ^ j * lam1 ^ 2 := by ring
      have hp2 : lam2 ^ (j + 2) = lam2 ^ j * lam2 ^ 2 := by ring
      rw [hp1, hp2, hlam1_eq, hlam2_eq]
      ring
  have hc1_ne : c1 ≠ 0 := by
    dsimp only [c1]
    rw [hd1, div_ne_zero_iff]
    refine ⟨?_, hdiff_ne⟩
    have hd0_ne : d 0 ≠ 0 := by
      rw [hd0]
      intro h
      have hre := congrArg Complex.re h
      simp at hre
    have hfac : Complex.I * d 0 - lam2 * d 0 = (Complex.I - lam2) * d 0 := by ring
    rw [hfac, mul_ne_zero_iff]
    refine ⟨?_, hd0_ne⟩
    intro h
    have hre := congrArg Complex.re h
    simp [lam2] at hre
  have hlam1_ge : (3 / 2 : ℝ) ≤ ‖lam1‖ := by
    have h1 : (9 / 4 : ℝ) ≤ ‖lam1‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [lam1]
      have hs3_ge : 1 ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
      nlinarith [hsq3]
    have h2 : ((3 / 2 : ℝ)) ^ 2 ≤ ‖lam1‖ ^ 2 := by linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) h2
  have hlam2_le : ‖lam2‖ ≤ 1 := by
    have h1 : ‖lam2‖ ^ 2 ≤ 1 ^ 2 := by
      have hre : lam2.re = 1 / 2 := rfl
      have him : lam2.im = (2 - Real.sqrt 3) / 2 := rfl
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      have hs3_ge : 1 ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
      nlinarith [hsq3]
    exact le_of_pow_le_pow_left₀ (by norm_num) zero_le_one h1
  have hc1_pos : 0 < ‖c1‖ := norm_pos_iff.mpr hc1_ne
  have hdiv_tendsto : Tendsto (fun k : ℕ ↦ ‖G (x k)‖ ^ 2) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨K, hK⟩ := exists_nat_gt
      ((8 / ‖c1‖) * (Real.sqrt (max B 0) + ‖c2‖ + 2) + 4)
    refine ⟨K, fun k hk ↦ ?_⟩
    have hk2 : 2 ≤ k := by
      have hK_ge : (4 : ℝ) < K := by
        have h1 : 0 ≤ (8 / ‖c1‖) * (Real.sqrt (max B 0) + ‖c2‖ + 2) := by positivity
        linarith
      have hK_nat : 4 ≤ K := by exact_mod_cast hK_ge.le
      omega
    have hpow1 : ((k * (k - 1) : ℕ) : ℝ) / 8 ≤ ‖lam1‖ ^ k := by
      have hpow_ge : (3 / 2 : ℝ) ^ k ≤ ‖lam1‖ ^ k :=
        pow_le_pow_left₀ (by norm_num) hlam1_ge k
      have hbin : ((k * (k - 1) : ℕ) : ℝ) / 8 ≤ (1 / 2 + 1 : ℝ) ^ k := by
        rw [add_pow]
        have hmem : 2 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
        have hterm := Finset.single_le_sum (f := fun j ↦ (1 / 2 : ℝ) ^ j * (1 : ℝ) ^ (k - j) *
            (Nat.choose k j : ℝ)) (fun j _ ↦ by positivity) hmem
        have hchoose : (Nat.choose k 2 : ℝ) = ((k * (k - 1) : ℕ) : ℝ) / 2 := by
          rw [Nat.choose_two_right]
          have hdvd : 2 ∣ k * (k - 1) := by
            rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
            · exact dvd_mul_of_dvd_left ⟨m, by ring⟩ _
            · refine dvd_mul_of_dvd_right ⟨m, ?_⟩ _
              omega
          rw [Nat.cast_div hdvd (by norm_num)]
          norm_num
        calc ((k * (k - 1) : ℕ) : ℝ) / 8
            = (1 / 2 : ℝ) ^ 2 * (1 : ℝ) ^ (k - 2) * (((k * (k - 1) : ℕ) : ℝ) / 2) := by ring
          _ = (1 / 2 : ℝ) ^ 2 * (1 : ℝ) ^ (k - 2) * (Nat.choose k 2 : ℝ) := by rw [hchoose]
          _ ≤ ∑ j ∈ Finset.range (k + 1),
                (1 / 2 : ℝ) ^ j * (1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ) := hterm
      have h32 : (1 / 2 + 1 : ℝ) ^ k = (3 / 2 : ℝ) ^ k := by norm_num
      linarith
    have hdk_ge : ‖c1‖ * (((k * (k - 1) : ℕ) : ℝ) / 8) - ‖c2‖ ≤ ‖d k‖ := by
      rw [hd_closed k]
      have hrev := norm_sub_norm_le (c1 * lam1 ^ k) (-(c2 * lam2 ^ k))
      rw [sub_neg_eq_add, norm_neg, norm_mul, norm_mul, norm_pow, norm_pow] at hrev
      have h1 : ‖c1‖ * (((k * (k - 1) : ℕ) : ℝ) / 8) ≤ ‖c1‖ * ‖lam1‖ ^ k :=
        mul_le_mul_of_nonneg_left hpow1 hc1_pos.le
      have h2 : ‖c2‖ * ‖lam2‖ ^ k ≤ ‖c2‖ * (1 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hlam2_le k) (norm_nonneg _)
      rw [one_pow, mul_one] at h2
      linarith
    have hwk_ge : ‖c1‖ * (((k * (k - 1) : ℕ) : ℝ) / 8) - ‖c2‖ - 1 ≤ ‖w k‖ := by
      have h1 : ‖d k‖ - ‖(1 : ℂ)‖ ≤ ‖d k - 1‖ := norm_sub_norm_le (d k) 1
      have hd_sub : d k - 1 = w k := by dsimp only [d]; ring
      rw [hd_sub, norm_one] at h1
      linarith
    have hk_real : (K : ℝ) ≤ k := Nat.cast_le.mpr hk
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hnorm_xk : (‖w k‖ / ((k : ℝ) + 1)) ≤ ‖x k‖ := by
      dsimp only [w]
      have hheq : (((k : ℝ) + 2 - 1 : ℝ) : ℂ) = (((k : ℝ) + 1 : ℝ) : ℂ) := by
        congr 1; ring
      rw [hheq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk_pos.le]
      have hdiv : ((k : ℝ) + 1) * ‖pairToComplex (x k)‖ / ((k : ℝ) + 1) =
          ‖pairToComplex (x k)‖ := by
        field_simp
      rw [hdiv]
      have hsq : ‖pairToComplex (x k)‖ ^ 2 ≤ ‖x k‖ ^ 2 := (norm_sq_pairToComplex (x k)).le
      exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) hsq
    have hR_le : Real.sqrt (max B 0) ≤ ‖x k‖ := by
      have h1 : Real.sqrt (max B 0) + ‖c2‖ + 2 ≤ (‖c1‖ / 8) * (k - 2) := by
        have h2 : (8 / ‖c1‖) * (Real.sqrt (max B 0) + ‖c2‖ + 2) < (k : ℝ) - 2 := by linarith
        have h3 := mul_lt_mul_of_pos_left h2 (by positivity : 0 < ‖c1‖ / 8)
        have hid : (‖c1‖ / 8) * ((8 / ‖c1‖) * (Real.sqrt (max B 0) + ‖c2‖ + 2)) =
            Real.sqrt (max B 0) + ‖c2‖ + 2 := by
          field_simp
        linarith
      have h2 : Real.sqrt (max B 0) * ((k : ℝ) + 1) ≤
          ‖c1‖ * (((k * (k - 1) : ℕ) : ℝ) / 8) - ‖c2‖ - 1 := by
        have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 :=
          (Nat.cast_sub (by omega)).trans (by norm_num)
        push_cast
        rw [hk_sub]
        have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hpoly_ge : ((k : ℝ) - 2) * ((k : ℝ) + 1) ≤ (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
        have hterm1_ge : (‖c1‖ / 8) * (((k : ℝ) - 2) * ((k : ℝ) + 1)) ≤
            ‖c1‖ * ((k : ℝ) * ((k : ℝ) - 1) / 8) := by
          have hmul := mul_le_mul_of_nonneg_left hpoly_ge (by positivity : 0 ≤ ‖c1‖ / 8)
          linarith
        have hk1_ge_one : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
        have hc2_le : ‖c2‖ + 1 ≤ (‖c2‖ + 1) * ((k : ℝ) + 1) :=
          le_mul_of_one_le_right (by positivity) hk1_ge_one
        have hsqrt_mul : Real.sqrt (max B 0) * ((k : ℝ) + 1) ≤
            ((‖c1‖ / 8) * ((k : ℝ) - 2) - (‖c2‖ + 1)) * ((k : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (by linarith) hk_pos.le
        have hid_expand : ((‖c1‖ / 8) * ((k : ℝ) - 2) - (‖c2‖ + 1)) * ((k : ℝ) + 1) =
            (‖c1‖ / 8) * (((k : ℝ) - 2) * ((k : ℝ) + 1)) - (‖c2‖ + 1) * ((k : ℝ) + 1) := by ring
        linarith
      have h2' : Real.sqrt (max B 0) ≤
          (‖c1‖ * (((k * (k - 1) : ℕ) : ℝ) / 8) - ‖c2‖ - 1) / ((k : ℝ) + 1) :=
        (le_div_iff₀ hk_pos).mpr h2
      have h3 : (‖c1‖ * (((k * (k - 1) : ℕ) : ℝ) / 8) - ‖c2‖ - 1) / ((k : ℝ) + 1) ≤
          ‖w k‖ / ((k : ℝ) + 1) :=
        div_le_div_of_nonneg_right hwk_ge hk_pos.le
      linarith
    have hGx_sq : ‖G (x k)‖ ^ 2 = ‖x k‖ ^ 2 := by
      have h1 := norm_sq_pairToComplex (G (x k))
      have h2 := pairToComplex_bilinearGrad 1 (x k)
      dsimp only [G]
      rw [← h1, h2, norm_mul, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg zero_le_one, Complex.norm_I, one_mul, one_mul, norm_sq_pairToComplex]
    rw [hGx_sq]
    calc B ≤ max B 0 := le_max_left B 0
      _ = (Real.sqrt (max B 0)) ^ 2 := (Real.sq_sqrt (le_max_right B 0)).symm
      _ ≤ ‖x k‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hR_le 2
  refine ⟨hdiv_tendsto, fun htend ↦ ?_⟩
  have hzero : Tendsto (fun k : ℕ ↦ ‖G (x k)‖ ^ 2) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num) |>.comp (tendsto_natCast_atTop_atTop.atTop_add
          tendsto_const_nhds)
      exact tendsto_const_nhds.div_atTop h1
    have hmul := htend.mul hinv
    rw [mul_zero] at hmul
    refine hmul.congr' (Eventually.of_forall fun k ↦ ?_)
    have hk_ne : ((k : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    field_simp
  obtain ⟨K₁, hK₁⟩ := tendsto_atTop_atTop.mp hdiv_tendsto 1
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hzero 1 zero_lt_one
  have hk1 := hK₁ (max K₁ K₂) (le_max_left _ _)
  have hk2 := hK₂ (max K₁ K₂) (le_max_right _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hk2
  linarith

private noncomputable def schurCohnEnergy (g : ℝ) (y₁ y₂ : ℂ) : ℝ :=
  let pw : ℂ := ⟨g ^ 2, g - 2 * g ^ 3⟩
  (1 - g ^ 2) * (Complex.normSq y₁ + g ^ 2 * Complex.normSq y₂) -
    2 * (star pw * y₁ * star y₂).re

private noncomputable def schurCohnMap (g : ℝ) (v : ℂ × ℂ) : WithLp 2 (ℂ × ℂ) :=
  let pw : ℂ := ⟨g ^ 2, g - 2 * g ^ 3⟩
  WithLp.toLp 2 (((1 - g ^ 2 : ℝ) : ℂ) * v.1 - pw * v.2,
    ((g ^ 2 * Real.sqrt (1 - 3 * g ^ 2) : ℝ) : ℂ) * v.2)

private lemma lp2_complex_prod_norm_sq (a b : ℂ) :
    ‖WithLp.toLp 2 (a, b)‖ ^ 2 = Complex.normSq a + Complex.normSq b := by
  rw [WithLp.prod_norm_sq_eq_of_L2, Complex.sq_norm, Complex.sq_norm]
  rfl

private lemma schurCohnMap_add (g : ℝ) (u v : ℂ × ℂ) :
    schurCohnMap g (u + v) = schurCohnMap g u + schurCohnMap g v := by
  refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_) <;> simp [schurCohnMap] <;> ring

private lemma schurCohnMap_norm_sq {g : ℝ} (hg3 : 3 * g ^ 2 < 1) (v : ℂ × ℂ) :
    ‖schurCohnMap g v‖ ^ 2 = (1 - g ^ 2) * schurCohnEnergy g v.1 v.2 := by
  have h1m3 : 0 ≤ 1 - 3 * g ^ 2 := by linarith
  have hsq : Real.sqrt (1 - 3 * g ^ 2) ^ 2 = 1 - 3 * g ^ 2 := Real.sq_sqrt h1m3
  rw [schurCohnMap, lp2_complex_prod_norm_sq]
  dsimp only [schurCohnEnergy]
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  nlinarith [hsq]

private lemma schurCohnEnergy_step (g : ℝ) (y₁ y₂ : ℂ) :
    let s : ℂ := ⟨1, 2 * g⟩
    let p : ℂ := ⟨0, g⟩
    schurCohnEnergy g (s * y₁ - p * y₂) y₁ =
      schurCohnEnergy g y₁ y₂ - g ^ 2 * (1 - 3 * g ^ 2) * Complex.normSq y₁ := by
  dsimp only [schurCohnEnergy]
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma schurCohnMap_smul (g : ℝ) (c : ℂ) (u : ℂ × ℂ) :
    schurCohnMap g (c * u.1, c * u.2) = c • schurCohnMap g u := by
  refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_) <;> simp [schurCohnMap] <;> ring

private lemma schurCohnEnergy_bounds {g : ℝ} (hg_pos : 0 < g) (hg3 : 3 * g ^ 2 < 1) :
    ∃ cLow cHigh : ℝ, 0 < cLow ∧
      ∀ v : ℂ × ℂ,
        cLow * (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) ≤ schurCohnEnergy g v.1 v.2 ∧
          schurCohnEnergy g v.1 v.2 ≤ cHigh * (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) := by
  have hg1 : 0 < 1 - g ^ 2 := by nlinarith
  have hg13 : 0 < 1 - 3 * g ^ 2 := by linarith
  have hsq : Real.sqrt (1 - 3 * g ^ 2) ^ 2 = 1 - 3 * g ^ 2 := Real.sq_sqrt hg13.le
  set pw : ℂ := ⟨g ^ 2, g - 2 * g ^ 3⟩
  set α₁ : ℝ := (1 - g ^ 2) ^ 2
  set α₂ : ℝ := g ^ 4 * (1 - 3 * g ^ 2)
  set Mpw : ℝ := Complex.normSq pw
  have hα₁_pos : 0 < α₁ := by positivity
  have hα₂_pos : 0 < α₂ := by positivity
  have hMpw_nonneg : 0 ≤ Mpw := Complex.normSq_nonneg pw
  set cLow : ℝ := min (α₂ * α₁) (α₂ ^ 2) / (2 * (α₂ + Mpw) * (1 - g ^ 2))
  set cHigh : ℝ := (2 * α₁ + 2 * Mpw + α₂) / (1 - g ^ 2)
  refine ⟨cLow, cHigh, by positivity, fun v ↦ ?_⟩
  have hnorm_eq := schurCohnMap_norm_sq hg3 v
  set a₁ : ℂ := ((1 - g ^ 2 : ℝ) : ℂ) * v.1 - pw * v.2
  have ha₁_sq : ‖a₁‖ ^ 2 = Complex.normSq a₁ := Complex.sq_norm a₁
  have ha₂_sq :
      ‖((g ^ 2 * Real.sqrt (1 - 3 * g ^ 2) : ℝ) : ℂ) * v.2‖ ^ 2 = α₂ * ‖v.2‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, ← pow_mul, hsq]
  have hmap_sq : ‖schurCohnMap g v‖ ^ 2 = Complex.normSq a₁ + α₂ * ‖v.2‖ ^ 2 := by
    rw [schurCohnMap, lp2_complex_prod_norm_sq]
    change Complex.normSq a₁ +
        Complex.normSq (((g ^ 2 * Real.sqrt (1 - 3 * g ^ 2) : ℝ) : ℂ) * v.2) =
      Complex.normSq a₁ + α₂ * ‖v.2‖ ^ 2
    rw [← Complex.sq_norm, ← Complex.sq_norm, ha₁_sq, ha₂_sq]
  have hpv1 : ‖((1 - g ^ 2 : ℝ) : ℂ) * v.1‖ ^ 2 = α₁ * ‖v.1‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hpv2 : ‖pw * v.2‖ ^ 2 = Mpw * ‖v.2‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.sq_norm, Complex.sq_norm]
  have hv1_upper : α₁ * ‖v.1‖ ^ 2 ≤ 2 * Complex.normSq a₁ + 2 * Mpw * ‖v.2‖ ^ 2 := by
    have hv1 : ((1 - g ^ 2 : ℝ) : ℂ) * v.1 = a₁ + pw * v.2 := by dsimp only [a₁]; ring
    have htri2 : ‖a₁ + pw * v.2‖ ^ 2 ≤ (‖a₁‖ + ‖pw * v.2‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    have h2 : ‖a₁ + pw * v.2‖ ^ 2 ≤ 2 * ‖a₁‖ ^ 2 + 2 * ‖pw * v.2‖ ^ 2 := by
      linarith [htri2, sq_nonneg (‖a₁‖ - ‖pw * v.2‖)]
    rw [← hv1, hpv1, ha₁_sq, hpv2] at h2
    linarith [h2]
  have ha₁_upper : Complex.normSq a₁ ≤ 2 * α₁ * ‖v.1‖ ^ 2 + 2 * Mpw * ‖v.2‖ ^ 2 := by
    have htri2 : ‖((1 - g ^ 2 : ℝ) : ℂ) * v.1 - pw * v.2‖ ^ 2 ≤
        (‖((1 - g ^ 2 : ℝ) : ℂ) * v.1‖ + ‖pw * v.2‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
    have h2 : ‖((1 - g ^ 2 : ℝ) : ℂ) * v.1 - pw * v.2‖ ^ 2 ≤
        2 * ‖((1 - g ^ 2 : ℝ) : ℂ) * v.1‖ ^ 2 + 2 * ‖pw * v.2‖ ^ 2 := by
      linarith [htri2, sq_nonneg (‖((1 - g ^ 2 : ℝ) : ℂ) * v.1‖ - ‖pw * v.2‖)]
    change ‖a₁‖ ^ 2 ≤ 2 * ‖((1 - g ^ 2 : ℝ) : ℂ) * v.1‖ ^ 2 + 2 * ‖pw * v.2‖ ^ 2 at h2
    rw [ha₁_sq, hpv1, hpv2] at h2
    linarith [h2]
  have hns_a₁ : 0 ≤ Complex.normSq a₁ := Complex.normSq_nonneg a₁
  have hv2_nonneg : 0 ≤ ‖v.2‖ ^ 2 := sq_nonneg _
  have hm1 : min (α₂ * α₁) (α₂ ^ 2) ≤ α₂ * α₁ := min_le_left _ _
  have hm2 : min (α₂ * α₁) (α₂ ^ 2) ≤ α₂ ^ 2 := min_le_right _ _
  have hlow_scaled : min (α₂ * α₁) (α₂ ^ 2) * (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) ≤
      2 * (α₂ + Mpw) * ‖schurCohnMap g v‖ ^ 2 := by
    rw [hmap_sq]
    nlinarith
  have hhigh_scaled :
      ‖schurCohnMap g v‖ ^ 2 ≤ (2 * α₁ + 2 * Mpw + α₂) * (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) := by
    rw [hmap_sq]
    nlinarith
  refine ⟨?_, ?_⟩
  · have hden : 0 < 2 * (α₂ + Mpw) * (1 - g ^ 2) := by positivity
    dsimp only [cLow]
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    nlinarith
  · dsimp only [cHigh]
    rw [div_mul_eq_mul_div, le_div_iff₀ hg1]
    nlinarith

private lemma schurCohn_two_step_contraction {g : ℝ} (hg_pos : 0 < g) (hg3 : 3 * g ^ 2 < 1) :
    let p : ℂ := ⟨0, g⟩
    let Φ : ℂ × ℂ → ℂ × ℂ := fun q ↦ (q.2, (q.2 - q.1) / p)
    let V : ℂ × ℂ → WithLp 2 (ℂ × ℂ) := fun q ↦ schurCohnMap g (Φ q)
    let Lmap : ℂ × ℂ → ℂ × ℂ := fun q ↦ (q.1 + p * q.2, q.1 + 2 * p * q.2)
    ∃ mLow r₂ : ℝ, 0 < mLow ∧ 0 ≤ r₂ ∧ r₂ < 1 ∧
      (∀ q : ℂ × ℂ, mLow * (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) ≤ ‖V q‖ ^ 2) ∧
      (∀ q₁ q₂ : ℂ × ℂ, V (q₁ + q₂) = V q₁ + V q₂) ∧
      (∀ (c : ℝ) (q : ℂ × ℂ), ‖V (((c : ℝ) : ℂ) * q.1, ((c : ℝ) : ℂ) * q.2)‖ = |c| * ‖V q‖) ∧
      (∀ q : ℂ × ℂ, ‖V (Lmap q)‖ ≤ ‖V q‖) ∧
      (∀ q : ℂ × ℂ, ‖V (Lmap (Lmap q))‖ ≤ r₂ * ‖V q‖) := by
  intro p Φ V Lmap
  have hg1 : 0 < 1 - g ^ 2 := by nlinarith
  have hg13 : 0 < 1 - 3 * g ^ 2 := by linarith
  have hp_ne : p ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp [p] at him
    linarith
  have hp_norm_sq : Complex.normSq p = g ^ 2 := by
    rw [Complex.normSq_apply]
    simp [p]
    ring
  have hp_norm : ‖p‖ = g := by
    have h1 : ‖p‖ ^ 2 = g ^ 2 := by rw [Complex.sq_norm, hp_norm_sq]
    exact le_antisymm
      (le_of_pow_le_pow_left₀ (by norm_num) hg_pos.le h1.le)
      (le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg p) h1.symm.le)
  set s : ℂ := ⟨1, 2 * g⟩
  have hV_add : ∀ q₁ q₂ : ℂ × ℂ, V (q₁ + q₂) = V q₁ + V q₂ := by
    intro q₁ q₂
    have hΦ : Φ (q₁ + q₂) = Φ q₁ + Φ q₂ := by
      refine Prod.ext ?_ ?_
      · simp [Φ]
      · simp [Φ]; ring
    dsimp only [V]
    rw [hΦ, schurCohnMap_add]
  have hV_smul : ∀ (c : ℂ) (q : ℂ × ℂ), V (c * q.1, c * q.2) = c • V q := by
    intro c q
    have hΦ : Φ (c * q.1, c * q.2) = (c * (Φ q).1, c * (Φ q).2) := by
      refine Prod.ext ?_ ?_
      · rfl
      · simp [Φ]; ring
    dsimp only [V]
    rw [hΦ, schurCohnMap_smul]
  have hV_norm_smul : ∀ (c : ℝ) (q : ℂ × ℂ),
      ‖V (((c : ℝ) : ℂ) * q.1, ((c : ℝ) : ℂ) * q.2)‖ = |c| * ‖V q‖ := by
    intro c q
    rw [hV_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨cLow, cHigh, hcLow_pos, hsc_bounds⟩ := schurCohnEnergy_bounds hg_pos hg3
  set mLow : ℝ := (1 - g ^ 2) * cLow / (3 + 2 * g ^ 2)
  set mHigh : ℝ := (1 - g ^ 2) * max cHigh 1 * (1 + 2 / g ^ 2)
  have hmLow_pos : 0 < mLow := by positivity
  have hmHigh_pos : 0 < mHigh := by positivity
  have hV_equiv : ∀ q : ℂ × ℂ,
      mLow * (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) ≤ ‖V q‖ ^ 2 ∧
        ‖V q‖ ^ 2 ≤ mHigh * (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) := by
    intro q
    have hsc := hsc_bounds (Φ q)
    have hV_eq : ‖V q‖ ^ 2 = (1 - g ^ 2) * schurCohnEnergy g (Φ q).1 (Φ q).2 :=
      schurCohnMap_norm_sq hg3 (Φ q)
    have hΦ2_sq : ‖(Φ q).2‖ ^ 2 ≤ (2 * ‖q.1‖ ^ 2 + 2 * ‖q.2‖ ^ 2) / g ^ 2 := by
      have h1 : ‖(Φ q).2‖ ^ 2 = ‖q.2 - q.1‖ ^ 2 / g ^ 2 := by
        dsimp only [Φ]
        rw [norm_div, div_pow, hp_norm]
      have htri2 : ‖q.2 - q.1‖ ^ 2 ≤ (‖q.2‖ + ‖q.1‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
      have h2 : ‖q.2 - q.1‖ ^ 2 ≤ 2 * ‖q.1‖ ^ 2 + 2 * ‖q.2‖ ^ 2 := by
        linarith [htri2, sq_nonneg (‖q.2‖ - ‖q.1‖)]
      rw [h1]
      exact div_le_div_of_nonneg_right h2 (sq_nonneg g)
    have hΦ_upper : ‖(Φ q).1‖ ^ 2 + ‖(Φ q).2‖ ^ 2 ≤ (1 + 2 / g ^ 2) * (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) := by
      have heq : (1 + 2 / g ^ 2) * (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) -
          ((2 * ‖q.1‖ ^ 2 + 2 * ‖q.2‖ ^ 2) / g ^ 2 + ‖q.2‖ ^ 2) = ‖q.1‖ ^ 2 := by
        field_simp
        ring
      have hΦ1 : ‖(Φ q).1‖ ^ 2 = ‖q.2‖ ^ 2 := rfl
      linarith [sq_nonneg ‖q.1‖]
    have hq_upper : ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 ≤ (3 + 2 * g ^ 2) * (‖(Φ q).1‖ ^ 2 + ‖(Φ q).2‖ ^ 2) := by
      have hq1_id : q.1 = (Φ q).1 - p * (Φ q).2 := by
        dsimp only [Φ]
        field_simp
        ring
      have hq1_sq : ‖q.1‖ ^ 2 ≤ 2 * ‖(Φ q).1‖ ^ 2 + 2 * g ^ 2 * ‖(Φ q).2‖ ^ 2 := by
        have htri2 : ‖(Φ q).1 - p * (Φ q).2‖ ^ 2 ≤ (‖(Φ q).1‖ + ‖p * (Φ q).2‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
        have h1 : ‖(Φ q).1 - p * (Φ q).2‖ ^ 2 ≤ 2 * ‖(Φ q).1‖ ^ 2 + 2 * ‖p * (Φ q).2‖ ^ 2 := by
          linarith [htri2, sq_nonneg (‖(Φ q).1‖ - ‖p * (Φ q).2‖)]
        rw [← hq1_id, norm_mul, mul_pow, hp_norm] at h1
        linarith
      have hns2 : 0 ≤ ‖(Φ q).2‖ ^ 2 := sq_nonneg _
      have hΦ1 : ‖(Φ q).1‖ ^ 2 = ‖q.2‖ ^ 2 := rfl
      nlinarith
    refine ⟨?_, ?_⟩
    · dsimp only [mLow]
      rw [hV_eq, div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 3 + 2 * g ^ 2)]
      have h1 : cLow * (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) ≤
          (3 + 2 * g ^ 2) * schurCohnEnergy g (Φ q).1 (Φ q).2 := by
        nlinarith [hsc.1, hq_upper, hcLow_pos]
      nlinarith [hg1]
    · have hcH : schurCohnEnergy g (Φ q).1 (Φ q).2 ≤
          max cHigh 1 * (‖(Φ q).1‖ ^ 2 + ‖(Φ q).2‖ ^ 2) :=
        hsc.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      rw [hV_eq]
      have hmax_pos : 0 < max cHigh 1 := by positivity
      calc (1 - g ^ 2) * schurCohnEnergy g (Φ q).1 (Φ q).2
          ≤ (1 - g ^ 2) * (max cHigh 1 * (‖(Φ q).1‖ ^ 2 + ‖(Φ q).2‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hcH hg1.le
        _ ≤ (1 - g ^ 2) * (max cHigh 1 * ((1 + 2 / g ^ 2) * (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΦ_upper hmax_pos.le) hg1.le
        _ = mHigh * (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) := by dsimp only [mHigh]; ring
  set cStep : ℝ := (1 - g ^ 2) * g ^ 2 * (1 - 3 * g ^ 2)
  have hcStep_pos : 0 < cStep := by positivity
  have hV_Lmap : ∀ q : ℂ × ℂ, ‖V (Lmap q)‖ ^ 2 = ‖V q‖ ^ 2 - cStep * ‖q.2‖ ^ 2 := by
    intro q
    have hΦ_step : Φ (Lmap q) = (s * (Φ q).1 - p * (Φ q).2, (Φ q).1) := by
      refine Prod.ext ?_ ?_
      · dsimp only [Φ, Lmap]
        have hs_eq : s = 1 + 2 * p := by apply Complex.ext <;> simp [s, p]
        rw [hs_eq]
        field_simp
        ring
      · dsimp only [Φ, Lmap]
        field_simp
        ring
    have hV1 : ‖V (Lmap q)‖ ^ 2 =
        (1 - g ^ 2) * schurCohnEnergy g (s * (Φ q).1 - p * (Φ q).2) (Φ q).1 := by
      dsimp only [V]
      rw [hΦ_step, schurCohnMap_norm_sq hg3]
    have hsc_step := schurCohnEnergy_step g (Φ q).1 (Φ q).2
    have hV0 : ‖V q‖ ^ 2 = (1 - g ^ 2) * schurCohnEnergy g (Φ q).1 (Φ q).2 :=
      schurCohnMap_norm_sq hg3 (Φ q)
    have hnormSq_q2 : Complex.normSq (Φ q).1 = ‖q.2‖ ^ 2 := (Complex.sq_norm q.2).symm
    dsimp only [s, p] at hsc_step
    rw [hV1, hsc_step, hnormSq_q2]
    nlinarith
  have hV_Lmap_le : ∀ q : ℂ × ℂ, ‖V (Lmap q)‖ ≤ ‖V q‖ := by
    intro q
    have h1 : ‖V (Lmap q)‖ ^ 2 ≤ ‖V q‖ ^ 2 := by
      rw [hV_Lmap]
      nlinarith [sq_nonneg ‖q.2‖]
    exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) h1
  set ρ₂ : ℝ := min (1 / 2) (cStep / ((2 + 8 * g ^ 2) * mHigh))
  have hρ₂_pos : 0 < ρ₂ := by positivity
  have hρ₂_le : ρ₂ ≤ 1 / 2 := min_le_left _ _
  set r₂ : ℝ := Real.sqrt (1 - ρ₂)
  have hr₂_nonneg : 0 ≤ r₂ := Real.sqrt_nonneg _
  have hr₂_lt : r₂ < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith
  have hV_Lmap2 : ∀ q : ℂ × ℂ, ‖V (Lmap (Lmap q))‖ ≤ r₂ * ‖V q‖ := by
    intro q
    have hstep1 := hV_Lmap q
    have hstep2 := hV_Lmap (Lmap q)
    have hq1_id : q.1 = (Lmap q).2 - 2 * p * q.2 := by
      dsimp only [Lmap]
      ring
    have hq1_sq : ‖q.1‖ ^ 2 ≤ 2 * ‖(Lmap q).2‖ ^ 2 + 8 * g ^ 2 * ‖q.2‖ ^ 2 := by
      have htri2 : ‖(Lmap q).2 - 2 * p * q.2‖ ^ 2 ≤ (‖(Lmap q).2‖ + ‖2 * p * q.2‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
      have h1 : ‖(Lmap q).2 - 2 * p * q.2‖ ^ 2 ≤
          2 * ‖(Lmap q).2‖ ^ 2 + 2 * ‖2 * p * q.2‖ ^ 2 := by
        linarith [htri2, sq_nonneg (‖(Lmap q).2‖ - ‖2 * p * q.2‖)]
      have h2 : ‖2 * p * q.2‖ ^ 2 = 4 * g ^ 2 * ‖q.2‖ ^ 2 := by
        rw [norm_mul, norm_mul, mul_pow, mul_pow, hp_norm]
        norm_num
      rw [← hq1_id, h2] at h1
      linarith
    have hsum_ge : ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 ≤
        (2 + 8 * g ^ 2) * (‖q.2‖ ^ 2 + ‖(Lmap q).2‖ ^ 2) := by
      nlinarith [sq_nonneg ‖(Lmap q).2‖, sq_nonneg ‖q.2‖]
    have hVq_le := (hV_equiv q).2
    have hdrop : ρ₂ * ‖V q‖ ^ 2 ≤ cStep * (‖q.2‖ ^ 2 + ‖(Lmap q).2‖ ^ 2) := by
      have hρ₂_bound : ρ₂ ≤ cStep / ((2 + 8 * g ^ 2) * mHigh) := min_le_right _ _
      have hden : 0 < (2 + 8 * g ^ 2) * mHigh := by positivity
      rw [le_div_iff₀ hden] at hρ₂_bound
      calc ρ₂ * ‖V q‖ ^ 2
          ≤ ρ₂ * (mHigh * (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hVq_le hρ₂_pos.le
        _ ≤ ρ₂ * (mHigh * ((2 + 8 * g ^ 2) * (‖q.2‖ ^ 2 + ‖(Lmap q).2‖ ^ 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_ge hmHigh_pos.le) hρ₂_pos.le
        _ = (ρ₂ * ((2 + 8 * g ^ 2) * mHigh)) * (‖q.2‖ ^ 2 + ‖(Lmap q).2‖ ^ 2) := by ring
        _ ≤ cStep * (‖q.2‖ ^ 2 + ‖(Lmap q).2‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hρ₂_bound (by positivity)
    have hsq_le : ‖V (Lmap (Lmap q))‖ ^ 2 ≤ (r₂ * ‖V q‖) ^ 2 := by
      have hr₂_sq : r₂ ^ 2 = 1 - ρ₂ := Real.sq_sqrt (by linarith)
      rw [mul_pow, hr₂_sq]
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq_le
  exact ⟨mLow, r₂, hmLow_pos, hr₂_nonneg, hr₂_lt, fun q ↦ (hV_equiv q).1, hV_add,
    hV_norm_smul, hV_Lmap_le, hV_Lmap2⟩

private lemma tendsto_zero_of_two_step_contraction
    {N ε : ℕ → ℝ} {r M : ℝ} (hN_nonneg : ∀ k, 0 ≤ N k)
    (hr_nonneg : 0 ≤ r) (hr_lt : r < 1) (hM : 0 ≤ M)
    (h1 : ∀ k, N (k + 1) ≤ (1 + |ε k|) * N k + |ε k| * M)
    (h2 : ∀ k, N (k + 2) ≤ r * N k + |ε k| * (N k + M) + |ε (k + 1)| * (N (k + 1) + M))
    (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto N atTop (𝓝 0) := by
  have hbound : ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, N k ≤ B := by
    have hδ₀ : 0 < min (1 : ℝ) ((1 - r) / 8) := by positivity
    obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hε _ hδ₀
    have hε₀ : ∀ k ≥ K₀, |ε k| < min (1 : ℝ) ((1 - r) / 8) := fun k hk ↦ by
      simpa [Real.dist_eq, sub_zero] using hK₀ k hk
    set q₀ : ℝ := (1 + r) / 2
    have hq₀_eq : q₀ = (1 + r) / 2 := rfl
    have hq₀_nonneg : 0 ≤ q₀ := by linarith
    have hq₀_lt : q₀ < 1 := by linarith
    have h1mq₀ : 0 < 1 - q₀ := sub_pos.mpr hq₀_lt
    set B₀ : ℝ := max (N K₀) (M / (1 - q₀))
    have hB₀_nonneg : 0 ≤ B₀ := le_trans (hN_nonneg K₀) (le_max_left _ _)
    have heven : ∀ m : ℕ, N (K₀ + 2 * m) ≤ B₀ := by
      intro m
      induction m with
      | zero => exact le_max_left _ _
      | succ j ih =>
        have hk_ge : K₀ ≤ K₀ + 2 * j := by omega
        have hk1_ge : K₀ ≤ K₀ + 2 * j + 1 := by omega
        have hεk1 : |ε (K₀ + 2 * j)| ≤ 1 := (hε₀ _ hk_ge).le.trans (min_le_left _ _)
        have hεk2 : |ε (K₀ + 2 * j)| ≤ (1 - r) / 8 := (hε₀ _ hk_ge).le.trans (min_le_right _ _)
        have hεk1' : |ε (K₀ + 2 * j + 1)| ≤ (1 - r) / 8 :=
          (hε₀ _ hk1_ge).le.trans (min_le_right _ _)
        have hstep1 : N (K₀ + 2 * j + 1) ≤ 2 * N (K₀ + 2 * j) + M := by
          have h1j := h1 (K₀ + 2 * j)
          nlinarith [hN_nonneg (K₀ + 2 * j)]
        have hstep2 : N (K₀ + 2 * (j + 1)) ≤ q₀ * N (K₀ + 2 * j) + M := by
          have h2j := h2 (K₀ + 2 * j)
          have hidx : K₀ + 2 * (j + 1) = K₀ + 2 * j + 2 := by ring
          rw [hidx]
          have hnm : 0 ≤ N (K₀ + 2 * j) + M := add_nonneg (hN_nonneg _) hM
          have hnm1 : 0 ≤ N (K₀ + 2 * j + 1) + M := add_nonneg (hN_nonneg _) hM
          have ht1 : |ε (K₀ + 2 * j)| * (N (K₀ + 2 * j) + M) ≤
              ((1 - r) / 8) * (N (K₀ + 2 * j) + M) :=
            mul_le_mul_of_nonneg_right hεk2 hnm
          have ht2 : |ε (K₀ + 2 * j + 1)| * (N (K₀ + 2 * j + 1) + M) ≤
              ((1 - r) / 8) * (2 * N (K₀ + 2 * j) + 2 * M) :=
            mul_le_mul hεk1' (by linarith) hnm1 (by linarith)
          nlinarith [hN_nonneg (K₀ + 2 * j)]
        have hMB₀ : M ≤ (1 - q₀) * B₀ := by
          rw [mul_comm, ← div_le_iff₀ h1mq₀]
          exact le_max_right _ _
        nlinarith
    set P : ℝ := (Finset.range (K₀ + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K₀)⟩ N
    have hP_nonneg : 0 ≤ P :=
      (hN_nonneg 0).trans (Finset.le_sup' N (Finset.mem_range.mpr (Nat.zero_lt_succ K₀)))
    refine ⟨P + (2 * B₀ + M), by positivity, fun k ↦ ?_⟩
    rcases le_or_gt k K₀ with hk | hk
    · have hleP : N k ≤ P :=
        Finset.le_sup' N (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      linarith
    · set m : ℕ := (k - K₀) / 2
      rcases Nat.mod_two_eq_zero_or_one (k - K₀) with hmod | hmod
      · have hk_eq : k = K₀ + 2 * m := by omega
        rw [hk_eq]
        linarith [heven m]
      · have hk_eq : k = K₀ + 2 * m + 1 := by omega
        rw [hk_eq]
        have hεm : |ε (K₀ + 2 * m)| ≤ 1 :=
          (hε₀ _ (by omega)).le.trans (min_le_left _ _)
        have hstep1 : N (K₀ + 2 * m + 1) ≤ 2 * N (K₀ + 2 * m) + M := by
          have h1m := h1 (K₀ + 2 * m)
          nlinarith [hN_nonneg (K₀ + 2 * m)]
        linarith [heven m]
  obtain ⟨B, hB_nonneg, hB⟩ := hbound
  rw [Metric.tendsto_atTop]
  intro η' hη'
  set c : ℝ := η' / 6
  have hc_eq : c = η' / 6 := rfl
  have hc_pos : 0 < c := by positivity
  set δ₁ : ℝ := min (1 : ℝ) (min (c / (B + M + 1)) ((1 - r) * c / (3 * (B + M + 1))))
  have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt
  have hδ₁_pos : 0 < δ₁ := by positivity
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hε δ₁ hδ₁_pos
  have hε₁ : ∀ k ≥ K₁, |ε k| < δ₁ := fun k hk ↦ by
    simpa [Real.dist_eq, sub_zero] using hK₁ k hk
  have hδ₁_le_one : δ₁ ≤ 1 := min_le_left _ _
  have hδ₁_c : δ₁ * (B + M) ≤ c := by
    have h1 : δ₁ ≤ c / (B + M + 1) := (min_le_right _ _).trans (min_le_left _ _)
    have hden : (0 : ℝ) < B + M + 1 := by positivity
    rw [le_div_iff₀ hden] at h1
    nlinarith
  have hδ₁_rc : 2 * δ₁ * (B + M) ≤ (1 - r) * c := by
    have h1 : δ₁ ≤ (1 - r) * c / (3 * (B + M + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hden : (0 : ℝ) < 3 * (B + M + 1) := by positivity
    rw [le_div_iff₀ hden] at h1
    nlinarith
  have heven₁ : ∀ m : ℕ, N (K₁ + 2 * m) ≤ r ^ m * N K₁ + c := by
    intro m
    induction m with
    | zero =>
      simp only [mul_zero, add_zero, pow_zero, one_mul]
      linarith
    | succ j ih =>
      have hk_ge : K₁ ≤ K₁ + 2 * j := by omega
      have hk1_ge : K₁ ≤ K₁ + 2 * j + 1 := by omega
      have hεa : |ε (K₁ + 2 * j)| ≤ δ₁ := (hε₁ _ hk_ge).le
      have hεb : |ε (K₁ + 2 * j + 1)| ≤ δ₁ := (hε₁ _ hk1_ge).le
      have h2j := h2 (K₁ + 2 * j)
      have hB1 : N (K₁ + 2 * j) + M ≤ B + M := by linarith [hB (K₁ + 2 * j)]
      have hB2 : N (K₁ + 2 * j + 1) + M ≤ B + M := by linarith [hB (K₁ + 2 * j + 1)]
      have hta : |ε (K₁ + 2 * j)| * (N (K₁ + 2 * j) + M) ≤ δ₁ * (B + M) :=
        mul_le_mul hεa hB1 (add_nonneg (hN_nonneg _) hM) hδ₁_pos.le
      have htb : |ε (K₁ + 2 * j + 1)| * (N (K₁ + 2 * j + 1) + M) ≤ δ₁ * (B + M) :=
        mul_le_mul hεb hB2 (add_nonneg (hN_nonneg _) hM) hδ₁_pos.le
      have hrec_step : N (K₁ + 2 * j + 2) ≤ r * N (K₁ + 2 * j) + (1 - r) * c := by linarith
      have hidx : K₁ + 2 * (j + 1) = K₁ + 2 * j + 2 := by ring
      rw [hidx]
      calc N (K₁ + 2 * j + 2)
          ≤ r * (r ^ j * N K₁ + c) + (1 - r) * c := by nlinarith
        _ = r ^ (j + 1) * N K₁ + c := by ring
  have hpow_tend : Tendsto (fun m : ℕ ↦ r ^ m * (N K₁ + 1)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt).mul_const (N K₁ + 1)
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp hpow_tend c hc_pos
  refine ⟨K₁ + 2 * M₁, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hN_nonneg n)]
  set m : ℕ := (n - K₁) / 2
  have hm_ge : M₁ ≤ m := by omega
  have hr_m : r ^ m * N K₁ ≤ c := by
    have hm1 := hM₁ m hm_ge
    have hnn : 0 ≤ r ^ m * (N K₁ + 1) :=
      mul_nonneg (pow_nonneg hr_nonneg m) (by linarith [hN_nonneg K₁])
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hm1
    have hpow_nonneg : 0 ≤ r ^ m := pow_nonneg hr_nonneg m
    nlinarith
  have heven_m : N (K₁ + 2 * m) ≤ 2 * c := by linarith [heven₁ m]
  rcases Nat.mod_two_eq_zero_or_one (n - K₁) with hmod | hmod
  · have hn_eq : n = K₁ + 2 * m := by omega
    rw [hn_eq]
    linarith
  · have hn_eq : n = K₁ + 2 * m + 1 := by omega
    rw [hn_eq]
    have hεm : |ε (K₁ + 2 * m)| ≤ δ₁ := (hε₁ _ (by omega)).le
    have h1m := h1 (K₁ + 2 * m)
    have hterm1 : (1 + |ε (K₁ + 2 * m)|) * N (K₁ + 2 * m) ≤ 2 * (2 * c) :=
      mul_le_mul (by linarith) heven_m (hN_nonneg _) (by positivity)
    have hterm2 : |ε (K₁ + 2 * m)| * M ≤ c := by
      have hM_le : M ≤ B + M := le_add_of_nonneg_left hB_nonneg
      have h1' : |ε (K₁ + 2 * m)| * M ≤ δ₁ * (B + M) :=
        mul_le_mul hεm hM_le hM hδ₁_pos.le
      exact h1'.trans hδ₁_c
    linarith

/-- **Asymptotic residual rate for Case I GOMA on the bilinear game (`\theta > \sqrt{3}`)**:
For `f(x, y) = L x y` (`L > 0`), anchoring `β_k = a / (k + b)` (`0 < a < b`), and constant step
size `η_⋆ = 1 / (θ L)` with `θ > \sqrt{3}`, for every initialization `x₀ : WithLp 2 (ℝ × ℝ)`
(`xStar = (0, 0)`),
$$((k + b - a))^2 \|G(x_k)\|^2 \;\longrightarrow\; (a\theta L)^2 \|x_0 - x^\star\|^2
  \qquad (k \to \infty).$$ -/
theorem bilinearGoma_rate_of_gt_sqrt_three {L a b θ : ℝ}
    (hL : 0 < L) (ha : 0 < a) (hb : a < b) (hθ : Real.sqrt 3 < θ)
    (x₀ : WithLp 2 (ℝ × ℝ)) :
    let G := saddleGradOp (bilinearGameFun L)
    let β : ℕ → ℝ := fun j ↦ a / ((j : ℝ) + b)
    let η : ℝ := 1 / (θ * L)
    let γ : ℕ → ℝ := fun j ↦ (1 - β j) * η
    let x := gomaX G x₀ β γ (fun _ ↦ η)
    let xStar : WithLp 2 (ℝ × ℝ) := 0
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + b - a) ^ 2 * ‖G (x k)‖ ^ 2)
      atTop (𝓝 ((a * θ * L) ^ 2 * ‖x₀ - xStar‖ ^ 2)) := by
  intro G β η γ x xStar
  have hs3_pos : 0 < Real.sqrt 3 := by positivity
  have hθ_pos : 0 < θ := hs3_pos.trans hθ
  set g : ℝ := 1 / θ
  have hg_pos : 0 < g := by positivity
  have hg3 : 3 * g ^ 2 < 1 := by
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hlt : Real.sqrt 3 ^ 2 < θ ^ 2 := pow_lt_pow_left₀ hθ hs3_pos.le (by norm_num)
    rw [hsq3] at hlt
    have hid : 1 - 3 * g ^ 2 = (θ ^ 2 - 3) / θ ^ 2 := by dsimp only [g]; field_simp
    have hpos : 0 < 1 - 3 * g ^ 2 := by
      rw [hid]; exact div_pos (sub_pos.mpr hlt) (sq_pos_of_pos hθ_pos)
    linarith
  set p : ℂ := ⟨0, g⟩
  have hp_ne : p ≠ 0 := fun h ↦ by have him := congrArg Complex.im h; simp [p] at him; linarith
  have hp_norm : ‖p‖ = g := by
    have h1 : ‖p‖ ^ 2 = g ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [p]; ring
    exact le_antisymm
      (le_of_pow_le_pow_left₀ (by norm_num) hg_pos.le h1.le)
      (le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg p) h1.symm.le)
  set z₀ : ℂ := pairToComplex x₀
  set zStar : ℂ := -((a : ℂ) * z₀) / p
  have hpz : p * zStar + (a : ℂ) * z₀ = 0 := by dsimp only [zStar]; field_simp; ring
  obtain ⟨mLow, r₂, hmLow_pos, hr₂_nonneg, hr₂_lt, hV_lower, hV_add, hV_norm_smul,
    hV_Lmap_le, hV_Lmap2⟩ := schurCohn_two_step_contraction hg_pos hg3
  set V : ℂ × ℂ → WithLp 2 (ℂ × ℂ) := fun q ↦ schurCohnMap g (q.2, (q.2 - q.1) / p)
  set Lmap : ℂ × ℂ → ℂ × ℂ := fun q ↦ (q.1 + p * q.2, q.1 + 2 * p * q.2)
  let c₀ : ℂ × ℂ := (zStar, (1 + p) * zStar)
  let ε : ℕ → ℝ := fun k ↦ (1 - a) / ((k : ℝ) + b)
  have hrec := bilinear_rescaled_recurrences L a b θ hL.ne' ha hb hθ_pos.ne' x₀
  let y := gomaY G x₀ β γ (fun _ ↦ η)
  let w : ℕ → ℂ := fun k ↦ (((k : ℝ) + b - a : ℝ) : ℂ) * pairToComplex (x k)
  let u : ℕ → ℂ := fun k ↦ (((k : ℝ) + b : ℝ) : ℂ) * pairToComplex (y k)
  let v : ℕ → ℂ × ℂ := fun k ↦ (w k - zStar, u k - zStar)
  have hp_eq : Complex.I * ((1 / θ : ℝ) : ℂ) = p := by apply Complex.ext <;> simp [p, g]
  have hv_succ : ∀ k : ℕ, v (k + 1) =
      (((1 + ε k : ℝ) : ℂ) * (Lmap (v k)).1 + ((ε k : ℝ) : ℂ) * c₀.1,
       ((1 + ε k : ℝ) : ℂ) * (Lmap (v k)).2 + ((ε k : ℝ) : ℂ) * c₀.2) := by
    intro k
    have hkb_pos : (0 : ℝ) < (k : ℝ) + b := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hkb_ne : (k : ℝ) + b ≠ 0 := hkb_pos.ne'
    have hw1 : w (k + 1) = (((((k : ℝ) + b - a + 1) / ((k : ℝ) + b) : ℝ) : ℂ) *
        (w k + (a : ℂ) * z₀ + p * u k)) := by
      have h := hrec.2.2 k; dsimp only at h; rwa [hp_eq] at h
    have hu1 : u (k + 1) = w (k + 1) + (a : ℂ) * z₀ +
        (((((k + 1 : ℕ) : ℝ) + b - a) / (((k + 1 : ℕ) : ℝ) + b - 1) : ℝ) : ℂ) * p * u k := by
      have h := hrec.2.1 k; dsimp only at h; rwa [hp_eq] at h
    have hfrac1 : (((k : ℝ) + b - a + 1) / ((k : ℝ) + b) : ℝ) = 1 + ε k := by
      dsimp only [ε]; field_simp; ring
    have hfrac2 : ((((k + 1 : ℕ) : ℝ) + b - a) / (((k + 1 : ℕ) : ℝ) + b - 1) : ℝ) = 1 + ε k := by
      dsimp only [ε]; push_cast
      have hne1 : (k : ℝ) + 1 + b - 1 ≠ 0 := by linarith
      field_simp; ring
    have haz : (a : ℂ) * z₀ = -p * zStar := by linear_combination hpz
    refine Prod.ext ?_ ?_
    · change w (k + 1) - zStar = ((1 + ε k : ℝ) : ℂ) * ((w k - zStar) + p * (u k - zStar)) +
        ((ε k : ℝ) : ℂ) * zStar
      rw [hw1, hfrac1, haz]; push_cast; ring
    · change u (k + 1) - zStar =
        ((1 + ε k : ℝ) : ℂ) * ((w k - zStar) + 2 * p * (u k - zStar)) +
          ((ε k : ℝ) : ℂ) * ((1 + p) * zStar)
      rw [hu1, hw1, hfrac1, hfrac2, haz]; push_cast; ring
  let err : ℕ → ℂ × ℂ := fun k ↦
    (((ε k : ℝ) : ℂ) * (Lmap (v k) + c₀).1, ((ε k : ℝ) : ℂ) * (Lmap (v k) + c₀).2)
  have hv_err : ∀ k : ℕ, v (k + 1) = Lmap (v k) + err k := by
    intro k; rw [hv_succ k]
    refine Prod.ext ?_ ?_
    · simp only [err, Prod.fst_add]; push_cast; ring
    · simp only [err, Prod.snd_add]; push_cast; ring
  have herr_bound : ∀ k : ℕ, ‖V (err k)‖ ≤ |ε k| * (‖V (v k)‖ + ‖V c₀‖) := by
    intro k; dsimp only [err]; rw [hV_norm_smul, hV_add]
    have h1 : ‖V (Lmap (v k)) + V c₀‖ ≤ ‖V (v k)‖ + ‖V c₀‖ := by
      linarith [norm_add_le (V (Lmap (v k))) (V c₀), hV_Lmap_le (v k)]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have hstep1 : ∀ k : ℕ, ‖V (v (k + 1))‖ ≤ (1 + |ε k|) * ‖V (v k)‖ + |ε k| * ‖V c₀‖ := by
    intro k; rw [hv_err k, hV_add]
    linarith [norm_add_le (V (Lmap (v k))) (V (err k)), hV_Lmap_le (v k), herr_bound k]
  have hstep2 : ∀ k : ℕ, ‖V (v (k + 2))‖ ≤
      r₂ * ‖V (v k)‖ + |ε k| * (‖V (v k)‖ + ‖V c₀‖) +
        |ε (k + 1)| * (‖V (v (k + 1))‖ + ‖V c₀‖) := by
    intro k
    have hL_add : ∀ q₁ q₂ : ℂ × ℂ, Lmap (q₁ + q₂) = Lmap q₁ + Lmap q₂ := fun q₁ q₂ ↦ by
      refine Prod.ext ?_ ?_ <;> simp [Lmap] <;> ring
    have hv2 : v (k + 2) = Lmap (Lmap (v k)) + Lmap (err k) + err (k + 1) := by
      rw [hv_err (k + 1), hv_err k, hL_add]
    rw [hv2, hV_add, hV_add]
    linarith [norm_add_le (V (Lmap (Lmap (v k))) + V (Lmap (err k))) (V (err (k + 1))),
      norm_add_le (V (Lmap (Lmap (v k)))) (V (Lmap (err k))),
      hV_Lmap2 (v k), hV_Lmap_le (err k), herr_bound k, herr_bound (k + 1)]
  have hε_tend : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hV_tend : Tendsto (fun k : ℕ ↦ ‖V (v k)‖) atTop (𝓝 0) :=
    tendsto_zero_of_two_step_contraction (fun _ ↦ norm_nonneg _) hr₂_nonneg hr₂_lt
      (norm_nonneg _) hstep1 hstep2 hε_tend
  have hw_tend : Tendsto w atTop (𝓝 zStar) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hV_tend (Real.sqrt mLow * δ) (by positivity)
    refine ⟨K, fun k hk ↦ ?_⟩
    have hk' := hK k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hk'
    have hlow := hV_lower (v k)
    have hdw_sq : ‖w k - zStar‖ ^ 2 ≤ ‖V (v k)‖ ^ 2 / mLow := by
      rw [le_div_iff₀ hmLow_pos]
      have h1 : mLow * ‖w k - zStar‖ ^ 2 ≤ mLow * (‖(v k).1‖ ^ 2 + ‖(v k).2‖ ^ 2) := by
        dsimp only [v]; nlinarith [sq_nonneg ‖u k - zStar‖]
      linarith
    have hsqrt_eq : ‖V (v k)‖ / Real.sqrt mLow = Real.sqrt (‖V (v k)‖ ^ 2 / mLow) := by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    have hdw_lt : ‖w k - zStar‖ < δ := by
      calc ‖w k - zStar‖
          = Real.sqrt (‖w k - zStar‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (‖V (v k)‖ ^ 2 / mLow) := Real.sqrt_le_sqrt hdw_sq
        _ = ‖V (v k)‖ / Real.sqrt mLow := hsqrt_eq.symm
        _ < (Real.sqrt mLow * δ) / Real.sqrt mLow :=
            div_lt_div_of_pos_right hk' (Real.sqrt_pos.mpr hmLow_pos)
        _ = δ := by field_simp
    simpa [Complex.dist_eq] using hdw_lt
  have hw_sq_tend : Tendsto (fun k : ℕ ↦ L ^ 2 * ‖w k‖ ^ 2) atTop (𝓝 (L ^ 2 * ‖zStar‖ ^ 2)) :=
    tendsto_const_nhds.mul ((hw_tend.norm).pow 2)
  have hzStar_sq : L ^ 2 * ‖zStar‖ ^ 2 = (a * θ * L) ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
    have hzStar_norm : ‖zStar‖ = a * θ * ‖z₀‖ := by
      dsimp only [zStar]
      rw [norm_div, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, hp_norm]
      dsimp only [g]; field_simp
    have hx₀_norm : ‖z₀‖ ^ 2 = ‖x₀ - xStar‖ ^ 2 := by
      dsimp only [xStar, z₀]; rw [sub_zero, norm_sq_pairToComplex]
    calc L ^ 2 * ‖zStar‖ ^ 2
        = L ^ 2 * (a * θ * ‖z₀‖) ^ 2 := by rw [hzStar_norm]
      _ = (a * θ * L) ^ 2 * ‖z₀‖ ^ 2 := by ring
      _ = (a * θ * L) ^ 2 * ‖x₀ - xStar‖ ^ 2 := by rw [hx₀_norm]
  rw [hzStar_sq] at hw_sq_tend
  refine hw_sq_tend.congr' (Eventually.of_forall fun k ↦ ?_)
  have hGx_sq : ‖G (x k)‖ ^ 2 = L ^ 2 * ‖x k‖ ^ 2 := by
    have h1 := norm_sq_pairToComplex (G (x k))
    have h2 := pairToComplex_bilinearGrad L (x k)
    dsimp only [G]
    rw [← h1, h2, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hL.le,
      Complex.norm_I, mul_one, mul_pow, norm_sq_pairToComplex]
  have hw_sq : ‖w k‖ ^ 2 = ((k : ℝ) + b - a) ^ 2 * ‖x k‖ ^ 2 := by
    dsimp only [w]
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_sq_pairToComplex]
  dsimp only; rw [hGx_sq, hw_sq]; ring

/-- **Asymptotic residual rate on the bilinear game in the `(p, q)` parameterization**:
Under `θ > \sqrt{3}` and initialization `x₀ = \frac{a\theta}{b - a}(-q, p)` for any
`(p, q) \in \mathbb{R}^2`, the Case I GOMA iterates satisfy
`((k + b - a))^2 ‖G(x_k)‖^2 \to (a\theta L)^2 ‖x_0 - x^\star‖^2` as `k \to \infty`. -/
theorem bilinearGoma_rate_of_gt_sqrt_three_pq {L a b θ : ℝ}
    (hL : 0 < L) (ha : 0 < a) (hb : a < b) (hθ : Real.sqrt 3 < θ) (pq : ℝ × ℝ) :
    let G := saddleGradOp (bilinearGameFun L)
    let β : ℕ → ℝ := fun j ↦ a / ((j : ℝ) + b)
    let η : ℝ := 1 / (θ * L)
    let γ : ℕ → ℝ := fun j ↦ (1 - β j) * η
    let x₀ : WithLp 2 (ℝ × ℝ) :=
      WithLp.toLp 2 ((a * θ / (b - a)) * (-pq.2), (a * θ / (b - a)) * pq.1)
    let x := gomaX G x₀ β γ (fun _ ↦ η)
    let xStar : WithLp 2 (ℝ × ℝ) := 0
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + b - a) ^ 2 * ‖G (x k)‖ ^ 2)
      atTop (𝓝 ((a * θ * L) ^ 2 * ‖x₀ - xStar‖ ^ 2)) :=
  bilinearGoma_rate_of_gt_sqrt_three hL ha hb hθ _

/-- **Explicit `(p, q) = (1, 0)` divergence witness on the bilinear game**: At `L = 1`, `a = 1`,
`b = 2`, `\theta = 1`, `(p, q) = (1, 0)` yields `x₀ = (a\theta / (b - a))(-q, p) = (0, 1)`, for
which Case I GOMA diverges (`‖G(x_k)‖^2 \to +\infty`). -/
theorem bilinearGoma_pq_counterexample :
    let G := saddleGradOp (bilinearGameFun 1)
    let β : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 2)
    let η : ℝ := 1 / (1 * 1)
    let γ : ℕ → ℝ := fun j ↦ (1 - β j) * η
    let pq : ℝ × ℝ := (1, 0)
    let x₀ : WithLp 2 (ℝ × ℝ) :=
      WithLp.toLp 2 ((1 * 1 / (2 - 1)) * (-pq.2), (1 * 1 / (2 - 1)) * pq.1)
    let xStar : WithLp 2 (ℝ × ℝ) := 0
    let x := gomaX G x₀ β γ (fun _ ↦ η)
    Tendsto (fun k : ℕ ↦ ‖G (x k)‖ ^ 2) atTop atTop ∧
      ¬ Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2 - 1) ^ 2 * ‖G (x k)‖ ^ 2)
        atTop (𝓝 ((1 * 1 * 1 : ℝ) ^ 2 * ‖x₀ - xStar‖ ^ 2)) := by
  have hx0 : WithLp.toLp 2 ((1 * 1 / (2 - 1) : ℝ) * -(1, 0).2,
      (1 * 1 / (2 - 1) : ℝ) * (1, 0).1) = WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)) := by
    apply WithLp.ofLp_injective; norm_num
  have hγ : (fun j : ℕ ↦ (1 - 1 / ((j : ℝ) + 2)) * (1 / (1 * 1) : ℝ)) =
      fun j : ℕ ↦ (1 - 1 / ((j : ℝ) + 2)) * 1 := by ext j; ring
  have hη : (fun _ : ℕ ↦ (1 / (1 * 1) : ℝ)) = fun _ : ℕ ↦ 1 := by ext _; norm_num
  have h1 : (fun k : ℕ ↦ ((k : ℝ) + 2 - 1) ^ 2 * ‖saddleGradOp (bilinearGameFun 1)
      (gomaX (saddleGradOp (bilinearGameFun 1)) (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)))
        (fun j ↦ 1 / ((j : ℝ) + 2)) (fun j ↦ (1 - 1 / ((j : ℝ) + 2)) * 1)
          (fun _ ↦ 1) k)‖ ^ 2) =
      fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2 * ‖saddleGradOp (bilinearGameFun 1)
        (gomaX (saddleGradOp (bilinearGameFun 1)) (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)))
          (fun j ↦ 1 / ((j : ℝ) + 2)) (fun j ↦ (1 - 1 / ((j : ℝ) + 2)) * 1)
            (fun _ ↦ 1) k)‖ ^ 2 := by ext k; ring
  have h2 : ((1 * 1 * 1 : ℝ) ^ 2 *
      ‖WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)) - (0 : WithLp 2 (ℝ × ℝ))‖ ^ 2) =
      (1 * 1 * 1 : ℝ) ^ 2 * ‖WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)) - 0‖ ^ 2 := rfl
  dsimp only; rw [hx0, hγ, hη, h1, h2]
  exact bilinearGoma_theta_one_diverges

/-- **Rate-constant ratio on the bilinear game**: At `a = 2` and the largest admissible Case I step
parameter `\theta = 2\sqrt{3}`, the ratio `(16\theta^2 + 72) / (a\theta)^2` equals `11 / 2`. -/
theorem bilinear_comparison_ratio :
    let a : ℝ := 2
    let θ : ℝ := 2 * Real.sqrt 3
    (16 * θ ^ 2 + 72) / (a * θ) ^ 2 = 11 / 2 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  dsimp only; field_simp; rw [hsq]; ring

end BilinearGame

/-! ### Section 6.1 & Appendix C.1: Negative-Comonotone Benchmark -/

section NegativeComonotonicity

/-- **$\rho$-Comonotonicity**: An operator `G : E → E` is `\rho`-comonotone if
`\rho ‖G x - G y‖^2 \le ⟪G x - G y, x - y⟫_ℝ` for all `x, y : E`. Negative values `\rho < 0`
correspond to *negative comonotonicity*. -/
def IsRhoComonotone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : ℝ) (G : E → E) : Prop :=
  ∀ x y : E, ρ * ‖G x - G y‖ ^ 2 ≤ ⟪G x - G y, x - y⟫_ℝ

/-- Definitional unfolding of `IsRhoComonotone`. -/
theorem isRhoComonotone_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : ℝ) (G : E → E) :
    IsRhoComonotone ρ G = ∀ x y : E, ρ * ‖G x - G y‖ ^ 2 ≤ ⟪G x - G y, x - y⟫_ℝ :=
  rfl

/-- Logical equivalence unfolding `IsRhoComonotone`. -/
@[simp, grind =]
theorem isRhoComonotone_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : ℝ} {G : E → E} :
    IsRhoComonotone ρ G ↔ ∀ x y : E, ρ * ‖G x - G y‖ ^ 2 ≤ ⟪G x - G y, x - y⟫_ℝ :=
  Iff.rfl

/-- Equivalence between single-valued `\rho`-comonotonicity (`IsRhoComonotone ρ G`) and canonical
set-valued `(-\rho)`-co-hypomonotonicity (`MonotoneOperator.IsSetCohypomonotone (-ρ)`) of
`MonotoneOperator.ofFun G`. -/
theorem isRhoComonotone_iff_isSetCohypomonotone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ρ : ℝ} {G : E → E} :
    IsRhoComonotone ρ G ↔
      MonotoneOperator.IsSetCohypomonotone (-ρ) (MonotoneOperator.ofFun G) := by
  simp only [isRhoComonotone_iff, MonotoneOperator.isSetCohypomonotone_iff,
    MonotoneOperator.ofFun_def, Set.mem_singleton_iff, neg_neg]
  exact ⟨fun h x y _ _ hu hv ↦ hu ▸ hv ▸ h x y, fun h x y ↦ h rfl rfl⟩

/-- `0`-comonotonicity coincides with operator monotonicity (`IsMonotoneOperator`). -/
theorem isRhoComonotone_zero_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : E → E} :
    IsRhoComonotone 0 G ↔ IsMonotoneOperator G := by
  simp only [isRhoComonotone_iff, isMonotoneOperator_iff, zero_mul]

/-- General `(\rho, L)` quadratic saddle objective:
$$f_{\rho, L}(x, y) = \frac{\rho L^2}{2} x^2 + L \sqrt{1 - \rho^2 L^2}\, x y
  - \frac{\rho L^2}{2} y^2.$$ -/
noncomputable def negComonQuadFunGeneral (ρ L : ℝ) (p : ℝ × ℝ) : ℝ :=
  (ρ * L ^ 2 / 2) * p.1 ^ 2 + L * Real.sqrt (1 - ρ ^ 2 * L ^ 2) * p.1 * p.2 -
    (ρ * L ^ 2 / 2) * p.2 ^ 2

/-- Saddle gradient operator of `negComonQuadFunGeneral ρ L` on `WithLp 2 (ℝ × ℝ)`. -/
theorem saddleGradOp_negComonQuadFunGeneral_eq (ρ L : ℝ) (z : WithLp 2 (ℝ × ℝ)) :
    saddleGradOp (negComonQuadFunGeneral ρ L) z =
      WithLp.toLp 2
        (ρ * L ^ 2 * z.ofLp.1 + L * Real.sqrt (1 - ρ ^ 2 * L ^ 2) * z.ofLp.2,
         -(L * Real.sqrt (1 - ρ ^ 2 * L ^ 2) * z.ofLp.1) + ρ * L ^ 2 * z.ofLp.2) := by
  rw [saddleGradOp_def]
  have hx : gradient (fun u : ℝ ↦ negComonQuadFunGeneral ρ L (u, z.ofLp.2)) z.ofLp.1 =
      ρ * L ^ 2 * z.ofLp.1 + L * Real.sqrt (1 - ρ ^ 2 * L ^ 2) * z.ofLp.2 := by
    have hfun : (fun u : ℝ ↦ negComonQuadFunGeneral ρ L (u, z.ofLp.2)) =
        fun u : ℝ ↦ (ρ * L ^ 2 / 2) * u ^ 2 +
          (L * Real.sqrt (1 - ρ ^ 2 * L ^ 2) * z.ofLp.2) * u +
          (-(ρ * L ^ 2 / 2) * z.ofLp.2 ^ 2) := by ext u; simp [negComonQuadFunGeneral]; ring
    rw [hfun, gradient_quad_linear]; ring
  have hy : gradient (fun v : ℝ ↦ negComonQuadFunGeneral ρ L (z.ofLp.1, v)) z.ofLp.2 =
      L * Real.sqrt (1 - ρ ^ 2 * L ^ 2) * z.ofLp.1 - ρ * L ^ 2 * z.ofLp.2 := by
    have hfun : (fun v : ℝ ↦ negComonQuadFunGeneral ρ L (z.ofLp.1, v)) =
        fun v : ℝ ↦ -(ρ * L ^ 2 / 2) * v ^ 2 +
          (L * Real.sqrt (1 - ρ ^ 2 * L ^ 2) * z.ofLp.1) * v +
          ((ρ * L ^ 2 / 2) * z.ofLp.1 ^ 2) := by ext v; simp [negComonQuadFunGeneral]; ring
    rw [hfun, gradient_quad_linear]; ring
  rw [hx, hy]; congr 1
  exact Prod.ext rfl (by simp; ring)

/-- For `|ρ * L| ≤ 1` and `0 ≤ L`, `saddleGradOp (negComonQuadFunGeneral ρ L)` is `L`-Lipschitz
and `ρ`-comonotone. -/
theorem negComonQuadGeneral_lipschitz_comonotone {ρ L : ℝ} (hL : 0 ≤ L) (hρL : |ρ * L| ≤ 1) :
    IsLipschitzOperator L (saddleGradOp (negComonQuadFunGeneral ρ L)) ∧
      IsRhoComonotone ρ (saddleGradOp (negComonQuadFunGeneral ρ L)) := by
  have hsq_le : ρ ^ 2 * L ^ 2 ≤ 1 := by
    have h := sq_le_one_iff_abs_le_one (ρ * L) |>.mpr hρL
    linarith
  have hrad : Real.sqrt (1 - ρ ^ 2 * L ^ 2) ^ 2 = 1 - ρ ^ 2 * L ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr hsq_le)
  have hnorm_sq : ∀ u v : WithLp 2 (ℝ × ℝ),
      ‖saddleGradOp (negComonQuadFunGeneral ρ L) u -
        saddleGradOp (negComonQuadFunGeneral ρ L) v‖ ^ 2 =
        L ^ 2 * ‖u - v‖ ^ 2 := by
    intro u v
    rw [saddleGradOp_negComonQuadFunGeneral_eq, saddleGradOp_negComonQuadFunGeneral_eq,
      lp2_prod_norm_sq, lp2_norm_sq]
    simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub]
    set dx := u.ofLp.1 - v.ofLp.1
    set dy := u.ofLp.2 - v.ofLp.2
    set s := Real.sqrt (1 - ρ ^ 2 * L ^ 2)
    have hpol :
        (ρ * L ^ 2 * u.ofLp.1 + L * s * u.ofLp.2 -
          (ρ * L ^ 2 * v.ofLp.1 + L * s * v.ofLp.2)) ^ 2 +
        (-(L * s * u.ofLp.1) + ρ * L ^ 2 * u.ofLp.2 -
          (-(L * s * v.ofLp.1) + ρ * L ^ 2 * v.ofLp.2)) ^ 2 =
        (ρ ^ 2 * L ^ 4 + L ^ 2 * s ^ 2) * (dx ^ 2 + dy ^ 2) := by dsimp only [dx, dy]; ring
    rw [hpol, hrad]; ring
  refine ⟨fun u v ↦ ?_, fun u v ↦ ?_⟩
  · have h := hnorm_sq u v
    rw [← mul_pow] at h
    exact le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg hL (norm_nonneg _)) h.le
  · rw [hnorm_sq u v, saddleGradOp_negComonQuadFunGeneral_eq,
      saddleGradOp_negComonQuadFunGeneral_eq]
    simp only [WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub,
      RCLike.inner_apply, conj_trivial]
    rw [lp2_norm_sq]
    simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub]
    ring_nf; exact le_rfl

/-- Negative-comonotone quadratic saddle objective with `\rho = -1/3` and `L = 1`:
$$f(x, y) = -\frac{1}{6}x^2 + \frac{2\sqrt{2}}{3}xy + \frac{1}{6}y^2.$$ -/
noncomputable def negComonQuadFun (p : ℝ × ℝ) : ℝ :=
  -(1 / 6 : ℝ) * p.1 ^ 2 + (2 * Real.sqrt 2 / 3) * p.1 * p.2 + (1 / 6 : ℝ) * p.2 ^ 2

/-- Definitional unfolding of `negComonQuadFun`. -/
theorem negComonQuadFun_def (p : ℝ × ℝ) :
    negComonQuadFun p =
      -(1 / 6 : ℝ) * p.1 ^ 2 + (2 * Real.sqrt 2 / 3) * p.1 * p.2 + (1 / 6 : ℝ) * p.2 ^ 2 :=
  rfl

private lemma negComonQuad_sqrt_eq :
    Real.sqrt ((1 : ℝ) - (-1 / 3 : ℝ) ^ 2 * (1 : ℝ) ^ 2) = 2 * Real.sqrt 2 / 3 := by
  have h8 : (1 : ℝ) - (-1 / 3 : ℝ) ^ 2 * (1 : ℝ) ^ 2 = 2 ^ 2 * 2 / 3 ^ 2 := by norm_num
  rw [h8, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]

private lemma negComonQuadFun_eq_general :
    negComonQuadFun = negComonQuadFunGeneral (-1 / 3) 1 := by
  ext p
  simp only [negComonQuadFun, negComonQuadFunGeneral, negComonQuad_sqrt_eq]
  ring

/-- Explicit formula for the saddle gradient operator of `negComonQuadFun` on
`WithLp 2 (ℝ × ℝ)`. -/
theorem saddleGradOp_negComonQuadFun_eq (z : WithLp 2 (ℝ × ℝ)) :
    saddleGradOp negComonQuadFun z =
      WithLp.toLp 2
        (-(1 / 3 : ℝ) * z.ofLp.1 + (2 * Real.sqrt 2 / 3) * z.ofLp.2,
         -(2 * Real.sqrt 2 / 3) * z.ofLp.1 - (1 / 3 : ℝ) * z.ofLp.2) := by
  rw [negComonQuadFun_eq_general, saddleGradOp_negComonQuadFunGeneral_eq, negComonQuad_sqrt_eq]
  congr 1
  refine Prod.ext (by ring) (by ring)

/-- The saddle gradient operator of `negComonQuadFun` is `1`-Lipschitz (`L = 1`). -/
theorem negComonQuad_isLipschitz_one :
    IsLipschitzOperator 1 (saddleGradOp negComonQuadFun) := by
  rw [negComonQuadFun_eq_general]
  exact (negComonQuadGeneral_lipschitz_comonotone zero_le_one (by norm_num)).1

/-- The saddle gradient operator of `negComonQuadFun` is `(-1/3)`-comonotone (`\rho = -1/3`). -/
theorem negComonQuad_isRhoComonotone :
    IsRhoComonotone (-1 / 3) (saddleGradOp negComonQuadFun) := by
  rw [negComonQuadFun_eq_general]
  exact (negComonQuadGeneral_lipschitz_comonotone zero_le_one (by norm_num)).2

/-- The saddle gradient operator of `negComonQuadFun` is not monotone (`\rho < 0`). -/
theorem negComonQuad_not_isMonotoneOperator :
    ¬ IsMonotoneOperator (saddleGradOp negComonQuadFun) := by
  intro hmono
  have h := hmono (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))) 0
  rw [saddleGradOp_negComonQuadFun_eq, saddleGradOp_negComonQuadFun_eq] at h
  simp only [WithLp.ofLp_zero, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, sub_zero,
    WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub,
    RCLike.inner_apply, conj_trivial] at h
  linarith

end NegativeComonotonicity

end Papers.arxiv_2606_21528
