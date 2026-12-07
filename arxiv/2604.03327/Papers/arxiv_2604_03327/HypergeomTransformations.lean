module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Le Lan, "Series for $1/\pi$ arising
   from Cauchy product", arXiv:2604.03327, https://arxiv.org/abs/2604.03327. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import PaperLib.Analysis.SpecialFunctions.EllipticIntegral.Period
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Hypergeometric Transformations and Legendre's Complete Elliptic Integral Relation

Classical analytic identities for Gauss's ordinary hypergeometric function ${}_2F_1$ used in the
evaluation of Guillera's Ramanujan-type series (Lemma 2, Eq. (2.2), Section 2 of Roman Le Lan,
*Series for $1/\pi$ arising from Cauchy product*, `arXiv:2604.03327`):

1. **Abel Wronskian uniqueness (`ode_ratio_const_of_integrating_factor`)**: if two $C^2$ functions
   $y_1, y_2$ on $[a_0, b_0)$ satisfy the same linear homogeneous second-order ODE
   $A y'' + B y' + C y = 0$ on $(a_0, b_0)$ with integrating factor $M$ satisfying $(AM)' = BM$,
   $AM(a_0) = 0$, $AM \neq 0$ on $(a_0, b_0)$, $y_2 > 0$ on $[a_0, b_0)$, and $y_1(a_0) = y_2(a_0)$,
   then $y_1(x) = y_2(x)$ on $[a_0, b_0)$.
2. **Gauss quadratic transformation (`gauss_quadratic_transform_one_sixth_one_third`)**:
   ${}_2F_1(\tfrac{1}{6}, \tfrac{1}{3}; 1; 4w(1-w)) = {}_2F_1(\tfrac{1}{3}, \tfrac{2}{3}; 1; w)$
   for $w \in [0, 1/2)$.
3. **Ramanujan cubic transformation (`ramanujan_cubic_transform`)**:
   ${}_2F_1(\tfrac{1}{3}, \tfrac{2}{3}; 1; \frac{27p^2(1+p)^2}{4(1+p+p^2)^3}) =
   \frac{1+p+p^2}{\sqrt{1+2p}} {}_2F_1(\tfrac{1}{2}, \tfrac{1}{2}; 1; \frac{p^3(2+p)}{1+2p})$
   for $p \in [0, 1)$.
4. **Landen quadratic transformation (`landen_quadratic_transform`)**:
   $(1 + t) {}_2F_1(\tfrac{1}{2}, \tfrac{1}{2}; 1; t^2) =
   {}_2F_1(\tfrac{1}{2}, \tfrac{1}{2}; 1; \frac{4t}{(1+t)^2})$ for $t \in [0, 1)$.

## Main declarations

* `Papers.arxiv_2604_03327.ode_ratio_const_of_integrating_factor`
* `Papers.arxiv_2604_03327.gauss_quadratic_transform_one_sixth_one_third`
* `Papers.arxiv_2604_03327.ramanujan_cubic_transform`
* `Papers.arxiv_2604_03327.landen_quadratic_transform`

## Source correspondence

Used to establish Lemma 2 (Eq. (2.2), Section 2 of `arXiv:2604.03327v2`) unconditionally
from standard Lean axioms without external axioms or unproved hypotheses.
-/

@[expose] public section

namespace Papers.arxiv_2604_03327

open Filter MeasureTheory Topology
open scoped Nat

noncomputable section

/-! ### Abel Wronskian Uniqueness for Second-Order Linear ODEs -/

/-- If `f` is continuous on `[a₀, b₀)` and has derivative `0` at every point of `(a₀, b₀)`,
then `f x = f a₀` for every `x ∈ [a₀, b₀)`. -/
private lemma eq_left_of_continuousOn_Ico_of_hasDerivAt_zero {a₀ b₀ : ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ico a₀ b₀))
    (hf_deriv : ∀ x ∈ Set.Ioo a₀ b₀, HasDerivAt f 0 x) {x : ℝ} (hx : x ∈ Set.Ico a₀ b₀) :
    f x = f a₀ := by
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · rfl
  · have hsub : Set.Icc a₀ x ⊆ Set.Ico a₀ b₀ := fun z hz ↦ ⟨hz.1, lt_of_le_of_lt hz.2 hx.2⟩
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hax (hf_cont.mono hsub)
      (fun z hz ↦ hf_deriv z ⟨hz.1, lt_trans hz.2 hx.2⟩)
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hax.ne'))

/-- **Abel Wronskian uniqueness** on `[a₀, b₀)`: if `y₁, y₂` are `C²` on `[a₀, b₀)` solving
`A(x) y''(x) + B(x) y'(x) + C(x) y(x) = 0` on `(a₀, b₀)` with integrating factor `M(x)` such that
`AM(x) = A(x) * M(x)` satisfies `AM(a₀) = 0`, `AM(x) ≠ 0` on `(a₀, b₀)`, and
`(AM)'(x) = B(x) * M(x)` on `(a₀, b₀)`, and if `y₂(x) > 0` on `[a₀, b₀)` with `y₁(a₀) = y₂(a₀)`,
then `y₁(x) = y₂(x)` for all `x ∈ [a₀, b₀)`. -/
theorem ode_ratio_const_of_integrating_factor {a₀ b₀ : ℝ}
    {y₁ y₁' y₁'' y₂ y₂' y₂'' A B C M AM : ℝ → ℝ}
    (hy₁_cont : ContinuousOn y₁ (Set.Ico a₀ b₀))
    (hy₁'_cont : ContinuousOn y₁' (Set.Ico a₀ b₀))
    (hy₂_cont : ContinuousOn y₂ (Set.Ico a₀ b₀))
    (hy₂'_cont : ContinuousOn y₂' (Set.Ico a₀ b₀))
    (hy₂_pos : ∀ x ∈ Set.Ico a₀ b₀, 0 < y₂ x)
    (hy_init : y₁ a₀ = y₂ a₀)
    (hy₁_d1 : ∀ x ∈ Set.Ioo a₀ b₀, HasDerivAt y₁ (y₁' x) x)
    (hy₁_d2 : ∀ x ∈ Set.Ioo a₀ b₀, HasDerivAt y₁' (y₁'' x) x)
    (hy₂_d1 : ∀ x ∈ Set.Ioo a₀ b₀, HasDerivAt y₂ (y₂' x) x)
    (hy₂_d2 : ∀ x ∈ Set.Ioo a₀ b₀, HasDerivAt y₂' (y₂'' x) x)
    (hAM_eq : ∀ x ∈ Set.Ico a₀ b₀, AM x = A x * M x)
    (hAM_cont : ContinuousOn AM (Set.Ico a₀ b₀))
    (hAM_zero : AM a₀ = 0)
    (hAM_ne : ∀ x ∈ Set.Ioo a₀ b₀, AM x ≠ 0)
    (hAM_deriv : ∀ x ∈ Set.Ioo a₀ b₀, HasDerivAt AM (B x * M x) x)
    (hode₁ : ∀ x ∈ Set.Ioo a₀ b₀, A x * y₁'' x + B x * y₁' x + C x * y₁ x = 0)
    (hode₂ : ∀ x ∈ Set.Ioo a₀ b₀, A x * y₂'' x + B x * y₂' x + C x * y₂ x = 0) :
    ∀ x ∈ Set.Ico a₀ b₀, y₁ x = y₂ x := by
  let W : ℝ → ℝ := fun x ↦ AM x * (y₁ x * y₂' x - y₂ x * y₁' x)
  have hW_cont : ContinuousOn W (Set.Ico a₀ b₀) :=
    hAM_cont.mul ((hy₁_cont.mul hy₂'_cont).sub (hy₂_cont.mul hy₁'_cont))
  have hW_deriv : ∀ x ∈ Set.Ioo a₀ b₀, HasDerivAt W 0 x := by
    intro x hx
    have hxIco : x ∈ Set.Ico a₀ b₀ := ⟨hx.1.le, hx.2⟩
    have hd := (hAM_deriv x hx).mul
      (((hy₁_d1 x hx).mul (hy₂_d2 x hx)).sub ((hy₂_d1 x hx).mul (hy₁_d2 x hx)))
    refine hd.congr_deriv ?_
    rw [hAM_eq x hxIco]
    have h1 := hode₁ x hx
    have h2 := hode₂ x hx
    simp only [Pi.sub_apply, Pi.mul_apply]
    linear_combination M x * y₁ x * h2 - M x * y₂ x * h1
  have hW_zero : ∀ x ∈ Set.Ico a₀ b₀, W x = 0 := by
    intro x hx
    rw [eq_left_of_continuousOn_Ico_of_hasDerivAt_zero hW_cont hW_deriv hx]
    simp [W, hAM_zero]
  let q : ℝ → ℝ := fun x ↦ y₁ x / y₂ x
  have hq_cont : ContinuousOn q (Set.Ico a₀ b₀) :=
    hy₁_cont.div hy₂_cont fun x hx ↦ (hy₂_pos x hx).ne'
  have hq_deriv : ∀ x ∈ Set.Ioo a₀ b₀, HasDerivAt q 0 x := by
    intro x hx
    have hxIco : x ∈ Set.Ico a₀ b₀ := ⟨hx.1.le, hx.2⟩
    have hd := (hy₁_d1 x hx).div (hy₂_d1 x hx) (hy₂_pos x hxIco).ne'
    refine hd.congr_deriv ?_
    have hWx := hW_zero x hxIco
    simp only [W, mul_eq_zero] at hWx
    have hwr : y₁ x * y₂' x - y₂ x * y₁' x = 0 := hWx.resolve_left (hAM_ne x hx)
    have hy₂_ne : y₂ x ≠ 0 := (hy₂_pos x hxIco).ne'
    field_simp [hy₂_ne]
    linarith
  intro x hx
  have hqx := eq_left_of_continuousOn_Ico_of_hasDerivAt_zero hq_cont hq_deriv hx
  have hy₂_a₀ : y₂ a₀ ≠ 0 := (hy₂_pos a₀ ⟨le_rfl, hx.1.trans_lt hx.2⟩).ne'
  have hy₂_x : y₂ x ≠ 0 := (hy₂_pos x hx).ne'
  dsimp only [q] at hqx
  rw [hy_init, div_self hy₂_a₀, div_eq_iff hy₂_x, one_mul] at hqx
  exact hqx

/-! ### Positivity, Continuity, and Chain-Rule Helpers for `${}_2F_1(a, b; c; x)` -/

private lemma ascPochhammer_pos_of_pos {a : ℝ} (ha : 0 < a) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    positivity

/-- For positive parameters `a, b, c > 0` and `x ∈ [0, 1)`, `0 < ordinaryHypergeometric a b c x`. -/
lemma ordinaryHypergeometric_pos_of_nonneg {a b c x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    0 < ordinaryHypergeometric a b c x := by
  have hx_norm : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hx0]; exact hx1
  have hsum := hasSum_ordinaryHypergeometric a b c hx_norm
  have hnonneg : ∀ n : ℕ, 0 ≤ ordinaryHypergeometricCoefficient a b c n * x ^ n := by
    intro n
    simp only [ordinaryHypergeometricCoefficient]
    have hpa : 0 < (ascPochhammer ℝ n).eval a := ascPochhammer_pos_of_pos ha n
    have hpb : 0 < (ascPochhammer ℝ n).eval b := ascPochhammer_pos_of_pos hb n
    have hpc : 0 < (ascPochhammer ℝ n).eval c := ascPochhammer_pos_of_pos hc n
    positivity
  have h0 : 0 < ordinaryHypergeometricCoefficient a b c 0 * x ^ 0 := by simp
  rw [← hsum.tsum_eq]
  exact h0.trans_le (hsum.summable.le_tsum 0 fun k _ ↦ hnonneg k)

private lemma continuousOn_ordinaryHypergeometric_ball (a b c : ℝ) (hc : ∀ n : ℕ, c + n ≠ 0) :
    ContinuousOn (ordinaryHypergeometric a b c) (Metric.ball (0 : ℝ) 1) := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  exact (hasDerivAt_ordinaryHypergeometric a b hc hz).continuousAt.continuousWithinAt

private lemma continuousOn_deriv_ordinaryHypergeometric_ball (a b c : ℝ) (hc : ∀ n : ℕ, c + n ≠ 0) :
    ContinuousOn (deriv (ordinaryHypergeometric a b c)) (Metric.ball (0 : ℝ) 1) := by
  have hc1 : ∀ n : ℕ, (c + 1) + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℝ)] using hc (n + 1)
  have heq : Set.EqOn (deriv (ordinaryHypergeometric a b c))
      (fun z ↦ a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) z)
      (Metric.ball (0 : ℝ) 1) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact deriv_ordinaryHypergeometric a b hc hz
  exact ((continuousOn_ordinaryHypergeometric_ball (a + 1) (b + 1) (c + 1) hc1).const_mul _).congr
    heq

private lemma hasDerivAt_deriv_ordinaryHypergeometric {a b c : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {z : ℝ} (hz : |z| < 1) :
    HasDerivAt (deriv (ordinaryHypergeometric a b c))
      (deriv (deriv (ordinaryHypergeometric a b c)) z) z := by
  have hc1 : ∀ n : ℕ, (c + 1) + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℝ)] using hc (n + 1)
  have hz' : ‖z‖ < 1 := by rw [Real.norm_eq_abs]; exact hz
  have hz_ball : z ∈ Metric.ball (0 : ℝ) 1 := by rw [Metric.mem_ball, dist_zero_right]; exact hz'
  have hderiv_eq : deriv (ordinaryHypergeometric a b c) =ᶠ[𝓝 z]
      fun t ↦ a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) t := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz_ball] with t ht
    rw [Metric.mem_ball, dist_zero_right] at ht
    exact deriv_ordinaryHypergeometric a b hc ht
  have hF1 := (hasDerivAt_ordinaryHypergeometric (a + 1) (b + 1) hc1 hz').const_mul (a * b / c)
  have hF2 := hF1.congr_of_eventuallyEq hderiv_eq
  exact hF2.congr_deriv hF2.deriv.symm

/-- Chain-rule first and second derivatives for `z ↦ ordinaryHypergeometric a b c (u z)`. -/
private lemma hasDerivAt_ordinaryHypergeometric_comp {a b c : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) {u u' u'' : ℝ → ℝ} {z : ℝ}
    (hu0 : |u z| < 1) (hu_d1 : HasDerivAt u (u' z) z) (hu_d2 : HasDerivAt u' (u'' z) z) :
    HasDerivAt (fun w ↦ ordinaryHypergeometric a b c (u w))
        (u' z * deriv (ordinaryHypergeometric a b c) (u z)) z ∧
      HasDerivAt (fun w ↦ u' w * deriv (ordinaryHypergeometric a b c) (u w))
        (u'' z * deriv (ordinaryHypergeometric a b c) (u z) +
          u' z ^ 2 * deriv (deriv (ordinaryHypergeometric a b c)) (u z)) z := by
  have hu0' : ‖u z‖ < 1 := by rw [Real.norm_eq_abs]; exact hu0
  have hd1 : HasDerivAt (fun w ↦ ordinaryHypergeometric a b c (u w))
      (deriv (ordinaryHypergeometric a b c) (u z) * u' z) z :=
    ((hasDerivAt_ordinaryHypergeometric a b hc hu0').congr_deriv
      (deriv_ordinaryHypergeometric a b hc hu0').symm).comp z hu_d1
  have hd2 := hu_d2.mul ((@hasDerivAt_deriv_ordinaryHypergeometric a b c hc (u z) hu0).comp z hu_d1)
  exact ⟨hd1.congr_deriv (mul_comm _ _), hd2.congr_deriv (by dsimp [Function.comp_def]; ring)⟩

/-! ### Gauss Quadratic Transformation on `[0, 1/2)` -/

/-- **Gauss's quadratic transformation**: for `w ∈ [0, 1/2)`,
`₂F₁(1/6, 1/3; 1; 4w(1 - w)) = ₂F₁(1/3, 2/3; 1; w)`. -/
theorem gauss_quadratic_transform_one_sixth_one_third {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1 / 2) :
    ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) 1 (4 * w * (1 - w)) =
      ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) 1 w := by
  have hc : ∀ n : ℕ, (1 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  let H : ℝ → ℝ := ordinaryHypergeometric (1 / 6 : ℝ) (1 / 3) 1
  let G : ℝ → ℝ := ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) 1
  let u : ℝ → ℝ := fun t ↦ 4 * t * (1 - t)
  let u' : ℝ → ℝ := fun t ↦ 4 * (1 - 2 * t)
  let u'' : ℝ → ℝ := fun _ ↦ -8
  have hu_abs : ∀ t ∈ Set.Ico (0 : ℝ) (1 / 2), |u t| < 1 := fun t ht ↦ by
    rw [abs_of_nonneg (by dsimp [u]; nlinarith [ht.1, ht.2])]
    dsimp [u]; nlinarith [ht.1, ht.2]
  have hu_maps : Set.MapsTo u (Set.Ico (0 : ℝ) (1 / 2)) (Metric.ball (0 : ℝ) 1) := fun t ht ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; exact hu_abs t ht
  have hid_maps : Set.MapsTo id (Set.Ico (0 : ℝ) (1 / 2)) (Metric.ball (0 : ℝ) 1) := fun t ht ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    dsimp; rw [abs_of_nonneg ht.1]; linarith [ht.2]
  have hu_d1 : ∀ t : ℝ, HasDerivAt u (u' t) t := fun t ↦
    (((hasDerivAt_id' t).const_mul (4 : ℝ)).mul
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t))).congr_deriv (by dsimp [u']; simp; ring)
  have hu_d2 : ∀ t : ℝ, HasDerivAt u' (u'' t) t := fun t ↦
    (((hasDerivAt_const t (1 : ℝ)).sub
      ((hasDerivAt_id' t).const_mul (2 : ℝ))).const_mul 4).congr_deriv
      (by dsimp [u'']; norm_num)
  refine ode_ratio_const_of_integrating_factor
    (a₀ := 0) (b₀ := 1 / 2)
    (y₁ := fun t ↦ H (u t))
    (y₁' := fun t ↦ u' t * deriv H (u t))
    (y₁'' := fun t ↦ u'' t * deriv H (u t) + u' t ^ 2 * deriv (deriv H) (u t))
    (y₂ := G) (y₂' := deriv G) (y₂'' := deriv (deriv G))
    (A := fun t ↦ t * (1 - t)) (B := fun t ↦ 1 - 2 * t) (C := fun _ ↦ -(2 / 9 : ℝ))
    (M := fun _ ↦ 1) (AM := fun t ↦ t * (1 - t))
    ((continuousOn_ordinaryHypergeometric_ball _ _ _ hc).comp (by fun_prop) hu_maps)
    ((by fun_prop : ContinuousOn u' _).mul
      ((continuousOn_deriv_ordinaryHypergeometric_ball _ _ _ hc).comp (by fun_prop) hu_maps))
    ((continuousOn_ordinaryHypergeometric_ball _ _ _ hc).comp continuousOn_id hid_maps)
    ((continuousOn_deriv_ordinaryHypergeometric_ball _ _ _ hc).comp continuousOn_id hid_maps)
    (fun t ht ↦ ordinaryHypergeometric_pos_of_nonneg (by norm_num) (by norm_num) (by norm_num)
      ht.1 (by linarith [ht.2]))
    (by simp [H, G, u])
    (fun t ht ↦ (hasDerivAt_ordinaryHypergeometric_comp hc (hu_abs t ⟨ht.1.le, ht.2⟩)
      (hu_d1 t) (hu_d2 t)).1)
    (fun t ht ↦ (hasDerivAt_ordinaryHypergeometric_comp hc (hu_abs t ⟨ht.1.le, ht.2⟩)
      (hu_d1 t) (hu_d2 t)).2)
    (fun t ht ↦ by
      have ht1 : ‖t‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos ht.1]; linarith [ht.2]
      exact (hasDerivAt_ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) hc ht1).congr_deriv
        (deriv_ordinaryHypergeometric _ _ hc ht1).symm)
    (fun t ht ↦ hasDerivAt_deriv_ordinaryHypergeometric hc (by
      rw [abs_of_pos ht.1]; linarith [ht.2]))
    (fun t _ ↦ by ring) (by fun_prop) (by norm_num)
    (fun t ht ↦ mul_ne_zero ht.1.ne' (by linarith [ht.2]))
    (fun t _ ↦ (((hasDerivAt_id' t).mul
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t))).congr_deriv
      (by simp; ring)))
    (fun t ht ↦ by
      have hu_norm : ‖u t‖ < 1 := by rw [Real.norm_eq_abs]; exact hu_abs t ⟨ht.1.le, ht.2⟩
      have hode := ordinaryHypergeometric_ode (1 / 6 : ℝ) (1 / 3) hc hu_norm
      have hden : 4 * (1 - 2 * t) ^ 2 ≠ 0 := by
        have : 0 < 1 - 2 * t := by linarith [ht.2]
        positivity
      dsimp only [H, u, u', u''] at hode ⊢
      field_simp [hden] at hode ⊢
      simp only [mul_zero, zero_mul] at hode ⊢
      linear_combination (2 : ℝ) * hode)
    (fun t ht ↦ by
      have ht_norm : ‖t‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos ht.1]; linarith [ht.2]
      have hode := ordinaryHypergeometric_ode (1 / 3 : ℝ) (2 / 3) hc ht_norm
      dsimp only [G] at hode ⊢
      linear_combination hode)
    w ⟨hw0, hw1⟩

/-! ### Ramanujan Cubic Transformation on `[0, 1)` -/

/-- **Ramanujan's cubic transformation**: for `p ∈ [0, 1)`,
`₂F₁(1/3, 2/3; 1; 27p²(1 + p)² / (4(1 + p + p²)³)) =`
`(1 + p + p²) / √(1 + 2p) * ₂F₁(1/2, 1/2; 1; p³(2 + p) / (1 + 2p))`. -/
theorem ramanujan_cubic_transform {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) 1
        (27 * p ^ 2 * (1 + p) ^ 2 / (4 * (1 + p + p ^ 2) ^ 3)) =
      (1 + p + p ^ 2) / Real.sqrt (1 + 2 * p) *
        ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 (p ^ 3 * (2 + p) / (1 + 2 * p)) := by
  have hc : ∀ n : ℕ, (1 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  let F : ℝ → ℝ := ordinaryHypergeometric (1 / 3 : ℝ) (2 / 3) 1
  let G : ℝ → ℝ := ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1
  let β : ℝ → ℝ := fun t ↦ 27 * t ^ 2 * (1 + t) ^ 2 / (4 * (1 + t + t ^ 2) ^ 3)
  let β' : ℝ → ℝ := fun t ↦
    27 * t * (1 + t) * (1 - t) * (2 + t) * (1 + 2 * t) / (4 * (1 + t + t ^ 2) ^ 4)
  let P₀ : ℝ → ℝ := fun t ↦ t * (1 - t ^ 2) * (1 + 2 * t) * (2 + t)
  let dP₀ : ℝ → ℝ := fun t ↦
    (1 - t ^ 2) * (1 + 2 * t) * (2 + t) - 2 * t ^ 2 * (1 + 2 * t) * (2 + t) +
      2 * t * (1 - t ^ 2) * (2 + t) + t * (1 - t ^ 2) * (1 + 2 * t)
  let β''_clean : ℝ → ℝ := fun t ↦
    27 / 4 * (dP₀ t * (1 + t + t ^ 2) - 4 * (1 + 2 * t) * P₀ t) / (1 + t + t ^ 2) ^ 5
  let α : ℝ → ℝ := fun t ↦ t ^ 3 * (2 + t) / (1 + 2 * t)
  let α' : ℝ → ℝ := fun t ↦ 6 * t ^ 2 * (1 + t) ^ 2 / (1 + 2 * t) ^ 2
  let α'' : ℝ → ℝ := fun t ↦ 12 * t * (1 + t) * (1 + 2 * t + 2 * t ^ 2) / (1 + 2 * t) ^ 3
  let s : ℝ → ℝ := fun t ↦ (1 + t + t ^ 2) / Real.sqrt (1 + 2 * t)
  let s' : ℝ → ℝ := fun t ↦ 3 * t * (1 + t) / ((1 + 2 * t) * Real.sqrt (1 + 2 * t))
  let s'' : ℝ → ℝ := fun t ↦ 3 * (1 + t + t ^ 2) / ((1 + 2 * t) ^ 2 * Real.sqrt (1 + 2 * t))
  have hq_pos : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < 1 + t + t ^ 2 := fun t ht ↦ by nlinarith [ht.1]
  have hr_pos : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < 1 + 2 * t := fun t ht ↦ by linarith [ht.1]
  have hβ_abs : ∀ t ∈ Set.Ico (0 : ℝ) 1, |β t| < 1 := by
    intro t ht
    have hq := hq_pos t ht
    have h0 : 0 ≤ β t := by dsimp [β]; positivity
    rw [abs_of_nonneg h0]
    dsimp [β]
    rw [div_lt_one (by positivity)]
    have hdiff : 4 * (1 + t + t ^ 2) ^ 3 - 27 * t ^ 2 * (1 + t) ^ 2 =
        ((1 - t) * (2 + t) * (1 + 2 * t)) ^ 2 := by ring
    have hpos_sq : 0 < ((1 - t) * (2 + t) * (1 + 2 * t)) ^ 2 := by
      have : 0 < (1 - t) * (2 + t) * (1 + 2 * t) := by nlinarith [ht.1, ht.2]
      positivity
    linarith
  have hα_abs : ∀ t ∈ Set.Ico (0 : ℝ) 1, |α t| < 1 := by
    intro t ht
    have hr := hr_pos t ht
    have h0 : 0 ≤ α t := by dsimp [α]; have := ht.1; positivity
    rw [abs_of_nonneg h0]
    dsimp [α]
    rw [div_lt_one hr]
    have hdiff : (1 + 2 * t) - t ^ 3 * (2 + t) = (1 - t) * (1 + t) ^ 3 := by ring
    have hpos_prod : 0 < (1 - t) * (1 + t) ^ 3 := by
      have h1 : 0 < 1 - t := by linarith [ht.2]
      have h2 : 0 < 1 + t := by linarith [ht.1]
      positivity
    linarith
  have hβ_maps : Set.MapsTo β (Set.Ico (0 : ℝ) 1) (Metric.ball (0 : ℝ) 1) := fun t ht ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; exact hβ_abs t ht
  have hα_maps : Set.MapsTo α (Set.Ico (0 : ℝ) 1) (Metric.ball (0 : ℝ) 1) := fun t ht ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; exact hα_abs t ht
  have hβ_d1 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt β (β' t) t := by
    intro t ht
    have hq : 1 + t + t ^ 2 ≠ 0 := by have := ht.1; positivity
    have hnum : HasDerivAt (fun x : ℝ ↦ 27 * x ^ 2 * (1 + x) ^ 2)
        (27 * (2 * t * (1 + t) ^ 2 + t ^ 2 * (2 * (1 + t)))) t := by
      have h1 := ((hasDerivAt_pow 2 t).const_mul (27 : ℝ)).mul
        (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).pow 2)
      exact h1.congr_deriv (by simp; ring)
    have hden : HasDerivAt (fun x : ℝ ↦ 4 * (1 + x + x ^ 2) ^ 3)
        (4 * (3 * (1 + t + t ^ 2) ^ 2 * (1 + 2 * t))) t := by
      have h1 :=
        (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).add (hasDerivAt_pow 2 t)).pow 3
      exact (h1.const_mul (4 : ℝ)).congr_deriv (by simp)
    refine (hnum.div hden (by positivity)).congr_deriv ?_
    dsimp [β']
    field_simp [hq]
    ring
  have hβ_d2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt β' (β''_clean t) t := by
    intro t ht
    have hq : 1 + t + t ^ 2 ≠ 0 := by have := ht.1; positivity
    have hP_d : HasDerivAt P₀ (dP₀ t) t := by
      dsimp only [P₀, dP₀]
      have hd := ((((hasDerivAt_id' t).mul
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t))).mul
        ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id' t).const_mul 2))).mul
        ((hasDerivAt_const t (2 : ℝ)).add (hasDerivAt_id' t)))
      exact hd.congr_deriv (by simp; ring)
    have hnum : HasDerivAt (fun x : ℝ ↦ 27 * P₀ x) (27 * dP₀ t) t := hP_d.const_mul 27
    have hden : HasDerivAt (fun x : ℝ ↦ 4 * (1 + x + x ^ 2) ^ 4)
        (4 * (4 * (1 + t + t ^ 2) ^ 3 * (1 + 2 * t))) t := by
      have h1 :=
        (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).add (hasDerivAt_pow 2 t)).pow 4
      exact (h1.const_mul (4 : ℝ)).congr_deriv (by simp)
    have hβ'_eq : β' = fun x : ℝ ↦ 27 * P₀ x / (4 * (1 + x + x ^ 2) ^ 4) := by
      ext x; dsimp [β', P₀]; ring
    rw [hβ'_eq]
    refine (hnum.div hden (by positivity)).congr_deriv ?_
    dsimp [β''_clean]
    field_simp [hq]
  have hα_d1 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt α (α' t) t := by
    intro t ht
    have hr : 1 + 2 * t ≠ 0 := by linarith [ht.1]
    have hnum : HasDerivAt (fun x : ℝ ↦ x ^ 3 * (2 + x))
        (3 * t ^ 2 * (2 + t) + t ^ 3) t := by
      convert (hasDerivAt_pow 3 t).mul ((hasDerivAt_const t (2 : ℝ)).add (hasDerivAt_id' t)) using 1
      simp
    have hden : HasDerivAt (fun x : ℝ ↦ 1 + 2 * x) 2 t := by
      convert (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id' t).const_mul 2) using 1
      simp
    refine (hnum.div hden hr).congr_deriv ?_
    dsimp [α']
    field_simp [hr]
    ring
  have hα_d2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt α' (α'' t) t := by
    intro t ht
    have hr : 1 + 2 * t ≠ 0 := by linarith [ht.1]
    have hnum : HasDerivAt (fun x : ℝ ↦ 6 * x ^ 2 * (1 + x) ^ 2)
        (6 * (2 * t * (1 + t) ^ 2 + t ^ 2 * (2 * (1 + t)))) t := by
      convert ((hasDerivAt_pow 2 t).const_mul (6 : ℝ)).mul
        (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).pow 2) using 1
      simp; ring
    have hden : HasDerivAt (fun x : ℝ ↦ (1 + 2 * x) ^ 2) (2 * (1 + 2 * t) * 2) t := by
      convert ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id' t).const_mul 2)).pow 2 using 1
      simp
    refine (hnum.div hden (by positivity)).congr_deriv ?_
    dsimp [α'']
    field_simp [hr]
    ring
  have hs_d1 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt s (s' t) t := by
    intro t ht
    have hr : 0 < 1 + 2 * t := by linarith [ht.1]
    have hq_d : HasDerivAt (fun x : ℝ ↦ 1 + x + x ^ 2) (1 + 2 * t) t := by
      convert ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).add (hasDerivAt_pow 2 t) using 1
      simp
    have hsq_d : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + 2 * x))
        (1 / Real.sqrt (1 + 2 * t)) t := by
      have hlin : HasDerivAt (fun x : ℝ ↦ 1 + 2 * x) 2 t := by
        convert (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id' t).const_mul 2) using 1
        simp
      exact ((Real.hasDerivAt_sqrt hr.ne').comp t hlin).congr_deriv
        (by field_simp [Real.sqrt_ne_zero'.mpr hr])
    refine (hq_d.div hsq_d (Real.sqrt_ne_zero'.mpr hr)).congr_deriv ?_
    dsimp [s']
    have hsq : Real.sqrt (1 + 2 * t) ^ 2 = 1 + 2 * t := Real.sq_sqrt hr.le
    field_simp [hr.ne', Real.sqrt_ne_zero'.mpr hr]
    linear_combination (1 + t + t ^ 2) * hsq
  have hs_d2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt s' (s'' t) t := by
    intro t ht
    have hr : 0 < 1 + 2 * t := by linarith [ht.1]
    have hnum_d : HasDerivAt (fun x : ℝ ↦ 3 * x * (1 + x)) (3 * (1 + 2 * t)) t := by
      convert ((hasDerivAt_id' t).const_mul 3).mul
        ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)) using 1
      simp; ring
    have hden_d : HasDerivAt (fun x : ℝ ↦ (1 + 2 * x) * Real.sqrt (1 + 2 * x))
        (3 * Real.sqrt (1 + 2 * t)) t := by
      have hlin : HasDerivAt (fun x : ℝ ↦ 1 + 2 * x) 2 t := by
        convert (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id' t).const_mul 2) using 1
        simp
      have hsq_d : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + 2 * x))
          (1 / Real.sqrt (1 + 2 * t)) t :=
        ((Real.hasDerivAt_sqrt hr.ne').comp t hlin).congr_deriv
          (by field_simp [Real.sqrt_ne_zero'.mpr hr])
      refine (hlin.mul hsq_d).congr_deriv ?_
      have hsq : Real.sqrt (1 + 2 * t) ^ 2 = 1 + 2 * t := Real.sq_sqrt hr.le
      field_simp [Real.sqrt_ne_zero'.mpr hr]
      linarith
    refine (hnum_d.div hden_d (mul_ne_zero hr.ne' (Real.sqrt_ne_zero'.mpr hr))).congr_deriv ?_
    dsimp [s'']
    field_simp [hr.ne', Real.sqrt_ne_zero'.mpr hr]
    ring
  let A : ℝ → ℝ := fun t ↦ P₀ t * (1 + t + t ^ 2) ^ 2
  let B : ℝ → ℝ := fun t ↦
    (4 * (1 + t + t ^ 2) ^ 3 - 54 * t ^ 2 * (1 + t) ^ 2) * (1 + t + t ^ 2) -
      (dP₀ t * (1 + t + t ^ 2) ^ 2 - 4 * (1 + 2 * t) * P₀ t * (1 + t + t ^ 2))
  let C : ℝ → ℝ := fun t ↦ -6 * P₀ t
  let M : ℝ → ℝ := fun t ↦ 1 / (1 + t + t ^ 2) ^ 4
  let AM : ℝ → ℝ := fun t ↦ P₀ t / (1 + t + t ^ 2) ^ 2
  have hβ_cont : ContinuousOn β (Set.Ico (0 : ℝ) 1) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    have := hq_pos t ht; positivity
  have hβ'_cont : ContinuousOn β' (Set.Ico (0 : ℝ) 1) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    have := hq_pos t ht; positivity
  have hα_cont : ContinuousOn α (Set.Ico (0 : ℝ) 1) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ (hr_pos t ht).ne'
  have hα'_cont : ContinuousOn α' (Set.Ico (0 : ℝ) 1) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    have := hr_pos t ht; positivity
  have hs_cont : ContinuousOn s (Set.Ico (0 : ℝ) 1) := by
    refine ContinuousOn.div (by fun_prop)
      (Real.continuous_sqrt.comp (by fun_prop)).continuousOn fun t ht ↦
        Real.sqrt_ne_zero'.mpr (hr_pos t ht)
  have hs'_cont : ContinuousOn s' (Set.Ico (0 : ℝ) 1) := by
    refine ContinuousOn.div (by fun_prop)
      ((by fun_prop : ContinuousOn (fun t : ℝ ↦ 1 + 2 * t) _).mul
        (Real.continuous_sqrt.comp (by fun_prop)).continuousOn) fun t ht ↦
        mul_ne_zero (hr_pos t ht).ne' (Real.sqrt_ne_zero'.mpr (hr_pos t ht))
  have hF_ball := continuousOn_ordinaryHypergeometric_ball (1 / 3 : ℝ) (2 / 3) 1 hc
  have hF'_ball := continuousOn_deriv_ordinaryHypergeometric_ball (1 / 3 : ℝ) (2 / 3) 1 hc
  have hG_ball := continuousOn_ordinaryHypergeometric_ball (1 / 2 : ℝ) (1 / 2) 1 hc
  have hG'_ball := continuousOn_deriv_ordinaryHypergeometric_ball (1 / 2 : ℝ) (1 / 2) 1 hc
  refine ode_ratio_const_of_integrating_factor
    (a₀ := 0) (b₀ := 1)
    (y₁ := fun t ↦ F (β t))
    (y₁' := fun t ↦ β' t * deriv F (β t))
    (y₁'' := fun t ↦ β''_clean t * deriv F (β t) + β' t ^ 2 * deriv (deriv F) (β t))
    (y₂ := fun t ↦ s t * G (α t))
    (y₂' := fun t ↦ s' t * G (α t) + s t * (α' t * deriv G (α t)))
    (y₂'' := fun t ↦ s'' t * G (α t) + (2 * s' t * α' t + s t * α'' t) * deriv G (α t) +
      s t * α' t ^ 2 * deriv (deriv G) (α t))
    (A := A) (B := B) (C := C) (M := M) (AM := AM)
    (hF_ball.comp hβ_cont hβ_maps)
    (hβ'_cont.mul (hF'_ball.comp hβ_cont hβ_maps))
    (hs_cont.mul (hG_ball.comp hα_cont hα_maps))
    ((hs'_cont.mul (hG_ball.comp hα_cont hα_maps)).add
      (hs_cont.mul (hα'_cont.mul (hG'_ball.comp hα_cont hα_maps))))
    (fun t ht ↦ mul_pos
      (div_pos (hq_pos t ht) (Real.sqrt_pos.mpr (hr_pos t ht)))
      (ordinaryHypergeometric_pos_of_nonneg (by norm_num) (by norm_num) (by norm_num)
        (by dsimp [α]; have := ht.1; have := hr_pos t ht; positivity)
        (by
          have hα0 : 0 ≤ α t := by dsimp [α]; have := ht.1; have := hr_pos t ht; positivity
          have := hα_abs t ht; rwa [abs_of_nonneg hα0] at this)))
    (by simp [F, G, β, α, s])
    (fun t ht ↦ (hasDerivAt_ordinaryHypergeometric_comp hc (hβ_abs t ⟨ht.1.le, ht.2⟩)
      (hβ_d1 t ht) (hβ_d2 t ht)).1)
    (fun t ht ↦ (hasDerivAt_ordinaryHypergeometric_comp hc (hβ_abs t ⟨ht.1.le, ht.2⟩)
      (hβ_d1 t ht) (hβ_d2 t ht)).2)
    (fun t ht ↦ by
      have hcG := (hasDerivAt_ordinaryHypergeometric_comp (a := 1 / 2) (b := 1 / 2) hc
        (hα_abs t ⟨ht.1.le, ht.2⟩) (hα_d1 t ht) (hα_d2 t ht)).1
      exact ((hs_d1 t ht).mul hcG).congr_deriv (by ring))
    (fun t ht ↦ by
      have hcG1 := (hasDerivAt_ordinaryHypergeometric_comp (a := 1 / 2) (b := 1 / 2) hc
        (hα_abs t ⟨ht.1.le, ht.2⟩) (hα_d1 t ht) (hα_d2 t ht)).1
      have hcG2 := (hasDerivAt_ordinaryHypergeometric_comp (a := 1 / 2) (b := 1 / 2) hc
        (hα_abs t ⟨ht.1.le, ht.2⟩) (hα_d1 t ht) (hα_d2 t ht)).2
      exact (((hs_d2 t ht).mul hcG1).add ((hs_d1 t ht).mul hcG2)).congr_deriv (by ring))
    (fun t ht ↦ by
      have hq := (hq_pos t ht).ne'
      dsimp [AM, A, M]; field_simp [hq])
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ by
      have := hq_pos t ht; positivity)
    (by simp [AM, P₀])
    (fun t ht ↦ by
      have hq := (hq_pos t ⟨ht.1.le, ht.2⟩).ne'
      have hP : P₀ t ≠ 0 := by
        dsimp [P₀]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero ht.1.ne' (by nlinarith [ht.1, ht.2]))
          (by linarith [ht.1])) (by linarith [ht.1])
      dsimp [AM]; positivity)
    (fun t ht ↦ by
      have hq := (hq_pos t ⟨ht.1.le, ht.2⟩).ne'
      have hP_d : HasDerivAt P₀ (dP₀ t) t := by
        dsimp only [P₀, dP₀]
        exact ((((hasDerivAt_id' t).mul
          ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t))).mul
          ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id' t).const_mul 2))).mul
          ((hasDerivAt_const t (2 : ℝ)).add (hasDerivAt_id' t))).congr_deriv (by dsimp; ring)
      have hq2_d : HasDerivAt (fun x : ℝ ↦ (1 + x + x ^ 2) ^ 2)
          (2 * (1 + t + t ^ 2) * (1 + 2 * t)) t := by
        refine ((((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).add
          (hasDerivAt_pow 2 t)).pow 2).congr_deriv ?_
        simp
      refine (hP_d.div hq2_d (by positivity)).congr_deriv ?_
      dsimp [B, M, P₀, dP₀]
      field_simp [hq]
      ring)
    (fun t ht ↦ by
      have hβ_norm : ‖β t‖ < 1 := by rw [Real.norm_eq_abs]; exact hβ_abs t ⟨ht.1.le, ht.2⟩
      have hode := ordinaryHypergeometric_ode (1 / 3 : ℝ) (2 / 3) hc hβ_norm
      have hq := (hq_pos t ⟨ht.1.le, ht.2⟩).ne'
      have hden : 4 * (1 + t + t ^ 2) ^ 6 ≠ 0 := by positivity
      apply mul_left_cancel₀ hden
      rw [mul_zero]
      have hcoeff2 :
          4 * (1 + t + t ^ 2) ^ 6 * (A t * β' t ^ 2) =
          (108 * P₀ t * (1 + t + t ^ 2) ^ 6) * (β t * (1 - β t)) := by
        dsimp only [A, β, β', P₀]; field_simp [hq]; ring
      have hcoeff1 :
          4 * (1 + t + t ^ 2) ^ 6 * (A t * β''_clean t + B t * β' t) =
          (108 * P₀ t * (1 + t + t ^ 2) ^ 6) * (1 - (1 / 3 + 2 / 3 + 1) * β t) := by
        dsimp only [A, B, β, β', β''_clean, P₀, dP₀]; field_simp [hq]; ring
      have hcoeff0 :
          4 * (1 + t + t ^ 2) ^ 6 * (C t) =
          (108 * P₀ t * (1 + t + t ^ 2) ^ 6) * (-(1 / 3 * (2 / 3))) := by
        dsimp only [C, P₀]; field_simp [hq]; ring
      have hstep :
          4 * (1 + t + t ^ 2) ^ 6 *
            (A t * (β''_clean t * deriv F (β t) + β' t ^ 2 * deriv (deriv F) (β t)) +
              B t * (β' t * deriv F (β t)) + C t * F (β t)) =
          (108 * P₀ t * (1 + t + t ^ 2) ^ 6) *
            (β t * (1 - β t) * deriv (deriv F) (β t) +
              (1 - (1 / 3 + 2 / 3 + 1) * β t) * deriv F (β t) - 1 / 3 * (2 / 3) * F (β t)) := by
        linear_combination deriv (deriv F) (β t) * hcoeff2 + deriv F (β t) * hcoeff1 +
          F (β t) * hcoeff0
      dsimp only [F] at hode ⊢
      rw [hstep, hode, mul_zero])
    (fun t ht ↦ by
      have hα_norm : ‖α t‖ < 1 := by rw [Real.norm_eq_abs]; exact hα_abs t ⟨ht.1.le, ht.2⟩
      have hode := ordinaryHypergeometric_ode (1 / 2 : ℝ) (1 / 2) hc hα_norm
      have hr := (hr_pos t ⟨ht.1.le, ht.2⟩).ne'
      have hsq_pos := Real.sqrt_pos.mpr (hr_pos t ⟨ht.1.le, ht.2⟩)
      have hsq_ne := hsq_pos.ne'
      have hsq : Real.sqrt (1 + 2 * t) ^ 2 = 1 + 2 * t := Real.sq_sqrt (hr_pos t ⟨ht.1.le, ht.2⟩).le
      have hden : (1 + 2 * t) ^ 3 * Real.sqrt (1 + 2 * t) ≠ 0 := by positivity
      apply mul_left_cancel₀ hden
      rw [mul_zero]
      have hcoeff2 :
          (1 + 2 * t) ^ 3 * Real.sqrt (1 + 2 * t) * (A t * (s t * α' t ^ 2)) =
          (36 * t ^ 2 * (1 + t) ^ 2 * (1 + 2 * t) ^ 2 * (1 + t + t ^ 2) ^ 3) *
            (α t * (1 - α t)) := by
        dsimp only [A, α, α', s, P₀]
        field_simp [hr, hsq_ne]
        ring
      have hcoeff1 :
          (1 + 2 * t) ^ 3 * Real.sqrt (1 + 2 * t) *
            (A t * (2 * s' t * α' t + s t * α'' t) + B t * (s t * α' t)) =
          (36 * t ^ 2 * (1 + t) ^ 2 * (1 + 2 * t) ^ 2 * (1 + t + t ^ 2) ^ 3) *
            (1 - (1 / 2 + 1 / 2 + 1) * α t) := by
        dsimp only [A, B, α, α', α'', s, s', P₀, dP₀]
        field_simp [hr, hsq_ne]
        ring
      have hcoeff0 :
          (1 + 2 * t) ^ 3 * Real.sqrt (1 + 2 * t) *
            (A t * s'' t + B t * s' t + C t * s t) =
          (36 * t ^ 2 * (1 + t) ^ 2 * (1 + 2 * t) ^ 2 * (1 + t + t ^ 2) ^ 3) *
            (-(1 / 2 * (1 / 2))) := by
        dsimp only [A, B, C, s, s', s'', P₀, dP₀]
        field_simp [hr, hsq_ne]
        ring
      have hstep :
          (1 + 2 * t) ^ 3 * Real.sqrt (1 + 2 * t) *
            (A t * (s'' t * G (α t) + (2 * s' t * α' t + s t * α'' t) * deriv G (α t) +
                s t * α' t ^ 2 * deriv (deriv G) (α t)) +
              B t * (s' t * G (α t) + s t * (α' t * deriv G (α t))) + C t * (s t * G (α t))) =
          (36 * t ^ 2 * (1 + t) ^ 2 * (1 + 2 * t) ^ 2 * (1 + t + t ^ 2) ^ 3) *
            (α t * (1 - α t) * deriv (deriv G) (α t) +
              (1 - (1 / 2 + 1 / 2 + 1) * α t) * deriv G (α t) - 1 / 2 * (1 / 2) * G (α t)) := by
        linear_combination deriv (deriv G) (α t) * hcoeff2 + deriv G (α t) * hcoeff1 +
          G (α t) * hcoeff0
      dsimp only [G] at hode ⊢
      rw [hstep, hode, mul_zero])
    p ⟨hp0, hp1⟩

/-! ### Landen Quadratic Transformation on `[0, 1)` -/

/-- **Landen's quadratic transformation**: for `t ∈ [0, 1)`,
`(1 + t) * ₂F₁(1/2, 1/2; 1; t²) = ₂F₁(1/2, 1/2; 1; 4t / (1 + t)²)`. -/
theorem landen_quadratic_transform {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (1 + t) * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 (t ^ 2) =
      ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 (4 * t / (1 + t) ^ 2) := by
  have hc : ∀ n : ℕ, (1 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  let G : ℝ → ℝ := ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1
  let v : ℝ → ℝ := fun x ↦ x ^ 2
  let v' : ℝ → ℝ := fun x ↦ 2 * x
  let v'' : ℝ → ℝ := fun _ ↦ 2
  let u : ℝ → ℝ := fun x ↦ 4 * x / (1 + x) ^ 2
  let u' : ℝ → ℝ := fun x ↦ 4 * (1 - x) / (1 + x) ^ 3
  let u'' : ℝ → ℝ := fun x ↦ -8 * (2 - x) / (1 + x) ^ 4
  have hv_abs : ∀ x ∈ Set.Ico (0 : ℝ) 1, |v x| < 1 := fun x hx ↦ by
    dsimp [v]; rw [abs_of_nonneg (sq_nonneg x)]; nlinarith [hx.1, hx.2]
  have hu_abs : ∀ x ∈ Set.Ico (0 : ℝ) 1, |u x| < 1 := fun x hx ↦ by
    dsimp [u]
    have h0 : 0 ≤ 4 * x / (1 + x) ^ 2 := by have := hx.1; positivity
    rw [abs_of_nonneg h0, div_lt_one (by have := hx.1; positivity)]
    nlinarith [hx.1, hx.2]
  have hv_maps : Set.MapsTo v (Set.Ico (0 : ℝ) 1) (Metric.ball (0 : ℝ) 1) := fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; exact hv_abs x hx
  have hu_maps : Set.MapsTo u (Set.Ico (0 : ℝ) 1) (Metric.ball (0 : ℝ) 1) := fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; exact hu_abs x hx
  have hv_d1 : ∀ x : ℝ, HasDerivAt v (v' x) x := fun x ↦
    (hasDerivAt_pow 2 x).congr_deriv (by dsimp [v']; ring)
  have hv_d2 : ∀ x : ℝ, HasDerivAt v' (v'' x) x := fun _ ↦
    ((hasDerivAt_id' _).const_mul 2).congr_deriv (by dsimp [v'']; ring)
  have hu_d1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt u (u' x) x := fun x hx ↦ by
    have h1x : 1 + x ≠ 0 := by linarith [hx.1]
    have hden : HasDerivAt (fun z : ℝ ↦ (1 + z) ^ 2) (2 * (1 + x)) x := by
      have h1 : HasDerivAt (fun z : ℝ ↦ 1 + z) 1 x :=
        ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id' x)).congr_deriv (by ring)
      exact (h1.pow 2).congr_deriv (by ring)
    refine (((hasDerivAt_id' x).const_mul 4).div hden (by positivity)).congr_deriv ?_
    dsimp [u']; field_simp [h1x]; ring
  have hu_d2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt u' (u'' x) x := fun x hx ↦ by
    have h1x : 1 + x ≠ 0 := by linarith [hx.1]
    have hnum : HasDerivAt (fun z : ℝ ↦ 4 * (1 - z)) (-4) x := by
      have h1 : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).congr_deriv (by ring)
      exact (h1.const_mul 4).congr_deriv (by ring)
    have hden : HasDerivAt (fun z : ℝ ↦ (1 + z) ^ 3) (3 * (1 + x) ^ 2) x := by
      have h1 : HasDerivAt (fun z : ℝ ↦ 1 + z) 1 x :=
        ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id' x)).congr_deriv (by ring)
      exact (h1.pow 3).congr_deriv (by ring)
    refine (hnum.div hden (by positivity)).congr_deriv ?_
    dsimp [u'']; field_simp [h1x]; ring
  have hu_cont : ContinuousOn u (Set.Ico (0 : ℝ) 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ by
      have : 0 < 1 + x := by linarith [hx.1]
      positivity
  have hu'_cont : ContinuousOn u' (Set.Ico (0 : ℝ) 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ by
      have : 0 < 1 + x := by linarith [hx.1]
      positivity
  have hG_ball := continuousOn_ordinaryHypergeometric_ball (1 / 2 : ℝ) (1 / 2) 1 hc
  have hG'_ball := continuousOn_deriv_ordinaryHypergeometric_ball (1 / 2 : ℝ) (1 / 2) 1 hc
  refine ode_ratio_const_of_integrating_factor
    (a₀ := 0) (b₀ := 1)
    (y₁ := fun x ↦ (1 + x) * G (v x))
    (y₁' := fun x ↦ G (v x) + (1 + x) * (v' x * deriv G (v x)))
    (y₁'' := fun x ↦ (2 * v' x + (1 + x) * v'' x) * deriv G (v x) +
      (1 + x) * v' x ^ 2 * deriv (deriv G) (v x))
    (y₂ := fun x ↦ G (u x))
    (y₂' := fun x ↦ u' x * deriv G (u x))
    (y₂'' := fun x ↦ u'' x * deriv G (u x) + u' x ^ 2 * deriv (deriv G) (u x))
    (A := fun x ↦ x * (1 - x ^ 2))
    (B := fun x ↦ 1 - 2 * x - x ^ 2)
    (C := fun x ↦ -(1 - x) / (1 + x))
    (M := fun x ↦ 1 / (1 + x) ^ 2)
    (AM := fun x ↦ x * (1 - x) / (1 + x))
    ((by fun_prop : ContinuousOn (fun x : ℝ ↦ 1 + x) _).mul (hG_ball.comp (by fun_prop) hv_maps))
    ((hG_ball.comp (by fun_prop) hv_maps).add
      ((by fun_prop : ContinuousOn (fun x : ℝ ↦ 1 + x) _).mul
        ((by fun_prop : ContinuousOn v' _).mul (hG'_ball.comp (by fun_prop) hv_maps))))
    (hG_ball.comp hu_cont hu_maps)
    (hu'_cont.mul (hG'_ball.comp hu_cont hu_maps))
    (fun x hx ↦ ordinaryHypergeometric_pos_of_nonneg (by norm_num) (by norm_num) (by norm_num)
      (by dsimp [u]; have := hx.1; positivity)
      (by
        have h0 : 0 ≤ u x := by dsimp [u]; have := hx.1; positivity
        have := hu_abs x hx; rwa [abs_of_nonneg h0] at this))
    (by simp [G, v, u])
    (fun x hx ↦ by
      have hcG := (hasDerivAt_ordinaryHypergeometric_comp (a := 1 / 2) (b := 1 / 2) hc
        (hv_abs x ⟨hx.1.le, hx.2⟩) (hv_d1 x) (hv_d2 x)).1
      have hlin : HasDerivAt (fun z : ℝ ↦ 1 + z) 1 x :=
        ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id' x)).congr_deriv (by ring)
      refine (hlin.mul hcG).congr_deriv ?_
      dsimp only [v, v']; ring)
    (fun x hx ↦ by
      have hcG := hasDerivAt_ordinaryHypergeometric_comp (a := 1 / 2) (b := 1 / 2) hc
        (hv_abs x ⟨hx.1.le, hx.2⟩) (hv_d1 x) (hv_d2 x)
      have hlin : HasDerivAt (fun z : ℝ ↦ 1 + z) 1 x :=
        ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id' x)).congr_deriv (by ring)
      refine (hcG.1.add (hlin.mul hcG.2)).congr_deriv ?_
      dsimp only [v, v', v'']; ring)
    (fun x hx ↦ (hasDerivAt_ordinaryHypergeometric_comp (a := 1 / 2) (b := 1 / 2) hc
      (hu_abs x ⟨hx.1.le, hx.2⟩) (hu_d1 x hx) (hu_d2 x hx)).1)
    (fun x hx ↦ (hasDerivAt_ordinaryHypergeometric_comp (a := 1 / 2) (b := 1 / 2) hc
      (hu_abs x ⟨hx.1.le, hx.2⟩) (hu_d1 x hx) (hu_d2 x hx)).2)
    (fun x hx ↦ by
      have h1x : 1 + x ≠ 0 := by linarith [hx.1]
      field_simp [h1x]; ring)
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ by linarith [hx.1])
    (by norm_num)
    (fun x hx ↦ by
      have h1x : 1 + x ≠ 0 := by linarith [hx.1]
      exact div_ne_zero (mul_ne_zero hx.1.ne' (by linarith [hx.2])) h1x)
    (fun x hx ↦ by
      have h1x : 1 + x ≠ 0 := by linarith [hx.1]
      have hnum : HasDerivAt (fun z : ℝ ↦ z * (1 - z)) (1 - 2 * x) x := by
        have h1 : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) x :=
          ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).congr_deriv (by ring)
        exact ((hasDerivAt_id' x).mul h1).congr_deriv (by ring)
      have hden : HasDerivAt (fun z : ℝ ↦ 1 + z) 1 x :=
        ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id' x)).congr_deriv (by ring)
      refine (hnum.div hden h1x).congr_deriv ?_
      field_simp [h1x]; ring)
    (fun x hx ↦ by
      have hv_norm : ‖v x‖ < 1 := by rw [Real.norm_eq_abs]; exact hv_abs x ⟨hx.1.le, hx.2⟩
      have hode := ordinaryHypergeometric_ode (1 / 2 : ℝ) (1 / 2) hc hv_norm
      have h1x : 1 + x ≠ 0 := by linarith [hx.1]
      dsimp only [G, v, v', v''] at hode ⊢
      field_simp [h1x] at hode ⊢
      have hmul := congr_arg (fun z : ℝ ↦ x * (1 + x) * z) hode
      simp only [mul_zero] at hmul
      linear_combination hmul)
    (fun x hx ↦ by
      have hu_norm : ‖u x‖ < 1 := by rw [Real.norm_eq_abs]; exact hu_abs x ⟨hx.1.le, hx.2⟩
      have hode := ordinaryHypergeometric_ode (1 / 2 : ℝ) (1 / 2) hc hu_norm
      have h1x : 1 + x ≠ 0 := by linarith [hx.1]
      have hden5 : (1 + x) ^ 5 ≠ 0 := pow_ne_zero 5 h1x
      apply mul_left_cancel₀ hden5
      rw [mul_zero]
      have hcoeff2 :
          (1 + x) ^ 5 * (x * (1 - x ^ 2) * u' x ^ 2) =
          (4 * (1 - x) * (1 + x) ^ 4) * (u x * (1 - u x)) := by
        dsimp only [u, u']; field_simp [h1x]; ring
      have hcoeff1 :
          (1 + x) ^ 5 * (x * (1 - x ^ 2) * u'' x + (1 - 2 * x - x ^ 2) * u' x) =
          (4 * (1 - x) * (1 + x) ^ 4) * (1 - (1 / 2 + 1 / 2 + 1) * u x) := by
        dsimp only [u, u', u'']; field_simp [h1x]; ring
      have hcoeff0 :
          (1 + x) ^ 5 * (-(1 - x) / (1 + x)) =
          (4 * (1 - x) * (1 + x) ^ 4) * (-(1 / 2 * (1 / 2))) := by
        field_simp [h1x]; ring
      have hstep :
          (1 + x) ^ 5 *
            (x * (1 - x ^ 2) * (u'' x * deriv G (u x) + u' x ^ 2 * deriv (deriv G) (u x)) +
              (1 - 2 * x - x ^ 2) * (u' x * deriv G (u x)) + -(1 - x) / (1 + x) * G (u x)) =
          (4 * (1 - x) * (1 + x) ^ 4) *
            (u x * (1 - u x) * deriv (deriv G) (u x) +
              (1 - (1 / 2 + 1 / 2 + 1) * u x) * deriv G (u x) - 1 / 2 * (1 / 2) * G (u x)) := by
        linear_combination deriv (deriv G) (u x) * hcoeff2 + deriv G (u x) * hcoeff1 +
          G (u x) * hcoeff0
      dsimp only [G] at hode ⊢
      rw [hstep, hode, mul_zero])
    t ⟨ht0, ht1⟩

end

end Papers.arxiv_2604_03327
