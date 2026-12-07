module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiyang Li, Fanheng Xu, "Interior gradient
   estimates for mean curvature equations on Riemannian manifolds", arXiv:2610.24745,
   https://arxiv.org/abs/2610.24745. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_24745.Defs
public import Papers.arxiv_2610_24745.DistanceCutoff

import Papers.arxiv_2610_24745.MasterInequality
import Papers.arxiv_2610_24745.StructuralCalculus

/-!
# Interior Gradient Estimates: Polynomial, Super-Logarithmic, and Log-Modulus Regimes

Proofs of parts (i), (ii), and (iii) of the main interior gradient estimate for prescribed mean
curvature equations on complete Riemannian manifolds in `arXiv:2610.24745v2` (*Interior gradient
estimates for mean curvature equations on Riemannian manifolds*, by Weiyang Li and Fanheng Xu),
formalized under standard Lean axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib`
Riemannian carriers.

## Main declarations

All declarations live in `Papers.«arxiv-2610.24745»`:
- `gradConstMainI`, `norm_mgradient_le_part_i`, `norm_mgradient_le_part_i_of_weak`:
  oscillation-free polynomial-coercivity interior gradient estimate `‖∇u(p)‖ ≤ C Λ^{1/(2θ)}`.
- `logConstMainII`, `gradConstMainII`, `log_one_add_gradNormSq_le_part_ii`,
  `gradNormSq_le_part_ii`, `gradNormSq_le_part_ii_of_weak`:
  oscillation-free super-logarithmic (`θ > 1`) interior gradient estimate.
- `auxConstMainIII`, `gradConstMainIII₁`, `gradConstMainIII₂`,
  `horizontalGradient_eq_zero_on_ball_of_part_iii`, `norm_mgradient_le_part_iii`,
  `norm_mgradient_le_part_iii_of_weak`, `enorm_mgradient_le_part_iii`,
  `enorm_mgradient_le_part_iii_of_weak`:
  prescribed log-modulus (`0 < θ ≤ 1`) horizontal rigidity and oscillation-dependent interior
  gradient estimates in both bounded `ℝ` and unconditional `ℝ≥0∞` forms.

## Source correspondence

- `mean_curvature_equation.tex` (`arXiv:2610.24745v2`):
  - Theorem 1.4(i) and Section 3.1 (L455–465, L2292–2408, L3480–3494).
  - Theorem 1.4(ii) and Section 3.2 (L467–480, L2409–2566, L3480–3494).
  - Theorem 1.4(iii) and Section 3.3 (L482–500, L2567–2903, L3480–3494).
-/

public noncomputable section

namespace Papers.arxiv_2610_24745

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Set TauCeti
  TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

/-! ### 1. Explicit closed-form constants and scalar analytic helpers -/

section ConstantsAndHelpers

/-- Explicit positive constant `C(n, m₁, m₂, θ)` in the polynomial-coercivity gradient bound. -/
def gradConstMainI (n : ℕ) (m₁ m₂ θ : ℝ) : ℝ :=
  ((n : ℝ) / m₂ * ((1 + (n : ℝ) / (4 * m₁) + (n : ℝ) / 2) * cutoffGradConst (max 2 (2 / θ)) +
    2 + 2 * cutoffOpConst n (max 2 (2 / θ)))) ^ (1 / (2 * θ))

theorem gradConstMainI_def : gradConstMainI = fun (n : ℕ) m₁ m₂ θ ↦
    ((n : ℝ) / m₂ * ((1 + (n : ℝ) / (4 * m₁) + (n : ℝ) / 2) * cutoffGradConst (max 2 (2 / θ)) +
      2 + 2 * cutoffOpConst n (max 2 (2 / θ)))) ^ (1 / (2 * θ)) := by rfl

@[simp, grind =] theorem gradConstMainI_apply (n : ℕ) (m₁ m₂ θ : ℝ) :
    gradConstMainI n m₁ m₂ θ =
      ((n : ℝ) / m₂ * ((1 + (n : ℝ) / (4 * m₁) + (n : ℝ) / 2) * cutoffGradConst (max 2 (2 / θ)) +
        2 + 2 * cutoffOpConst n (max 2 (2 / θ)))) ^ (1 / (2 * θ)) := by rfl

/-- Strict positivity of `gradConstMainI` for `2 ≤ n`, `0 < m₁`, and `0 < m₂`. -/
theorem gradConstMainI_pos {n : ℕ} (hn : 2 ≤ n) {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (θ : ℝ) : 0 < gradConstMainI n m₁ m₂ θ := by
  have : 0 < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_two hn
  have hα : 0 < max (2 : ℝ) (2 / θ) := lt_of_lt_of_le two_pos (le_max_left _ _)
  have := cutoffGradConst_pos hα; have := cutoffOpConst_pos n hα
  rw [gradConstMainI_apply]; exact Real.rpow_pos_of_pos (by positivity) _

/-- Explicit logarithmic constant `C₀(n, m₁, m₂, m₃, θ)` for `log(1 + ‖∇u‖²)` when `θ > 1`. -/
def logConstMainII (n : ℕ) (m₁ m₂ m₃ θ : ℝ) : ℝ :=
  let α := max 2 (max (2 / (2 * θ - 1)) (1 / (θ - 1)))
  max ((2 * (n : ℝ) * (((1 + (n : ℝ) / (4 * m₁)) * cutoffGradConst α + 2 +
    2 * cutoffOpConst n α) / m₂)) ^ (1 / (2 * θ - 1)))
    ((2 * (n : ℝ) * (2 * α * m₃) / m₂) ^ (1 / (θ - 1)))

theorem logConstMainII_def : logConstMainII = fun (n : ℕ) m₁ m₂ m₃ θ ↦
    let α := max 2 (max (2 / (2 * θ - 1)) (1 / (θ - 1)))
    max ((2 * (n : ℝ) * (((1 + (n : ℝ) / (4 * m₁)) * cutoffGradConst α + 2 +
      2 * cutoffOpConst n α) / m₂)) ^ (1 / (2 * θ - 1)))
      ((2 * (n : ℝ) * (2 * α * m₃) / m₂) ^ (1 / (θ - 1))) := by rfl

@[simp, grind =] theorem logConstMainII_apply (n : ℕ) (m₁ m₂ m₃ θ : ℝ) :
    logConstMainII n m₁ m₂ m₃ θ = let α := max 2 (max (2 / (2 * θ - 1)) (1 / (θ - 1)))
      max ((2 * (n : ℝ) * (((1 + (n : ℝ) / (4 * m₁)) * cutoffGradConst α + 2 +
        2 * cutoffOpConst n α) / m₂)) ^ (1 / (2 * θ - 1)))
        ((2 * (n : ℝ) * (2 * α * m₃) / m₂) ^ (1 / (θ - 1))) := by rfl

/-- Strict positivity of `logConstMainII` for `2 ≤ n`, `0 < m₂`, and `0 < m₃`. -/
theorem logConstMainII_pos {n : ℕ} (hn : 2 ≤ n) {m₁ m₂ m₃ : ℝ} (hm₂ : 0 < m₂) (hm₃ : 0 < m₃)
    (θ : ℝ) : 0 < logConstMainII n m₁ m₂ m₃ θ := by
  have : 0 < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_two hn
  have : 0 < max (2 : ℝ) (max (2 / (2 * θ - 1)) (1 / (θ - 1))) :=
    lt_of_lt_of_le two_pos (le_max_left _ _)
  rw [logConstMainII_apply]
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) _) (le_max_right _ _)

/-- Explicit positive constant `C(n, m₁, m₂, m₃, θ)` in the `θ > 1` squared gradient bound. -/
def gradConstMainII (n : ℕ) (m₁ m₂ m₃ θ : ℝ) : ℝ :=
  max 1 (logConstMainII n m₁ m₂ m₃ θ * Real.exp (logConstMainII n m₁ m₂ m₃ θ))

theorem gradConstMainII_def : gradConstMainII = fun (n : ℕ) m₁ m₂ m₃ θ ↦
    max 1 (logConstMainII n m₁ m₂ m₃ θ * Real.exp (logConstMainII n m₁ m₂ m₃ θ)) := by rfl

@[simp, grind =] theorem gradConstMainII_apply (n : ℕ) (m₁ m₂ m₃ θ : ℝ) :
    gradConstMainII n m₁ m₂ m₃ θ =
      max 1 (logConstMainII n m₁ m₂ m₃ θ * Real.exp (logConstMainII n m₁ m₂ m₃ θ)) := by rfl

/-- Strict positivity of `gradConstMainII`. -/
theorem gradConstMainII_pos (n : ℕ) (m₁ m₂ m₃ θ : ℝ) : 0 < gradConstMainII n m₁ m₂ m₃ θ := by
  rw [gradConstMainII_apply]; exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)

/-- Auxiliary positive factor entering `gradConstMainIII₁` and `gradConstMainIII₂`. -/
def auxConstMainIII (n : ℕ) (m₁ θ β : ℝ) : ℝ :=
  let α := max 2 (max (2 / θ) (4 / (1 - β)))
  ((3 + 3 * (n : ℝ) / 4) / (m₁ * θ)) *
    ((2 + 3 * (n : ℝ) * θ ^ 2 + 3 * (n : ℝ) / 4) * cutoffGradConst α + 2 + 2 * cutoffOpConst n α)

private lemma auxConstMainIII_pos {n : ℕ} {m₁ θ β : ℝ} (hm₁ : 0 < m₁) (hθ : 0 < θ) :
    0 < auxConstMainIII n m₁ θ β := by
  have hα : 0 < max (2 : ℝ) (max (2 / θ) (4 / (1 - β))) := lt_of_lt_of_le two_pos (le_max_left _ _)
  have := cutoffGradConst_pos hα; have := cutoffOpConst_pos n hα; rw [auxConstMainIII]; positivity

/-- First explicit constant `C₁(n, m₁, θ, β)` in the prescribed log-modulus gradient bound. -/
def gradConstMainIII₁ (n : ℕ) (m₁ θ β : ℝ) : ℝ :=
  2 ^ (1 / (2 * (3 + 3 * (n : ℝ) / 4))) * (Real.sqrt 2 * auxConstMainIII n m₁ θ β) ^ (1 / (2 * θ))

theorem gradConstMainIII₁_def : gradConstMainIII₁ = fun (n : ℕ) m₁ θ β ↦ 2 ^ (1 /
    (2 * (3 + 3 * (n : ℝ) / 4))) * (Real.sqrt 2 * auxConstMainIII n m₁ θ β) ^ (1 / (2 * θ)) := by
  rfl

@[simp, grind =] theorem gradConstMainIII₁_apply (n : ℕ) (m₁ θ β : ℝ) :
    gradConstMainIII₁ n m₁ θ β = 2 ^ (1 / (2 * (3 + 3 * (n : ℝ) / 4))) *
      (Real.sqrt 2 * auxConstMainIII n m₁ θ β) ^ (1 / (2 * θ)) := by rfl

/-- Strict positivity of `gradConstMainIII₁` for `0 < m₁` and `0 < θ`. -/
theorem gradConstMainIII₁_pos (n : ℕ) {m₁ θ : ℝ} (hm₁ : 0 < m₁) (hθ : 0 < θ) (β : ℝ) :
    0 < gradConstMainIII₁ n m₁ θ β := by
  have := auxConstMainIII_pos (n := n) (β := β) hm₁ hθ
  have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos; rw [gradConstMainIII₁_apply]; positivity

/-- Second explicit constant `C₂(n, m₁, θ, β)` in the prescribed log-modulus gradient bound. -/
def gradConstMainIII₂ (n : ℕ) (m₁ θ β : ℝ) : ℝ :=
  2 ^ (1 / (2 * (3 + 3 * (n : ℝ) / 4))) *
    (Real.sqrt 2 * (1 + 2 ^ (1 + β / 2) / β) * auxConstMainIII n m₁ θ β) ^ (1 / (1 - β))

theorem gradConstMainIII₂_def : gradConstMainIII₂ = fun (n : ℕ) m₁ θ β ↦
    2 ^ (1 / (2 * (3 + 3 * (n : ℝ) / 4))) * (Real.sqrt 2 * (1 + 2 ^ (1 + β / 2) / β) *
      auxConstMainIII n m₁ θ β) ^ (1 / (1 - β)) := by rfl

@[simp, grind =] theorem gradConstMainIII₂_apply (n : ℕ) (m₁ θ β : ℝ) :
    gradConstMainIII₂ n m₁ θ β = 2 ^ (1 / (2 * (3 + 3 * (n : ℝ) / 4))) * (Real.sqrt 2 *
      (1 + 2 ^ (1 + β / 2) / β) * auxConstMainIII n m₁ θ β) ^ (1 / (1 - β)) := by rfl

/-- Strict positivity of `gradConstMainIII₂` for `0 < m₁`, `0 < θ`, and `0 < β`. -/
theorem gradConstMainIII₂_pos (n : ℕ) {m₁ θ β : ℝ} (hm₁ : 0 < m₁) (hθ : 0 < θ) (hβ : 0 < β) :
    0 < gradConstMainIII₂ n m₁ θ β := by
  have := auxConstMainIII_pos (n := n) (β := β) hm₁ hθ
  have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have : 0 < 1 + 2 ^ (1 + β / 2) / β :=
    add_pos_of_pos_of_nonneg one_pos (div_pos (Real.rpow_pos_of_pos two_pos _) hβ).le
  rw [gradConstMainIII₂_apply]; positivity

private lemma young_mul_le {a b ε : ℝ} (hε : 0 < ε) : a * b ≤ ε * a ^ 2 + b ^ 2 / (4 * ε) := by
  linarith only [div_nonneg (sq_nonneg (2 * ε * a - b)) (by positivity : 0 ≤ 4 * ε),
    show (2 * ε * a - b) ^ 2 / (4 * ε) = ε * a ^ 2 - a * b + b ^ 2 / (4 * ε) by
      field_simp [hε.ne']; ring]

private lemma young_two_mul_le {a b ε : ℝ} (hε : 0 < ε) : 2 * a * b ≤ ε * a ^ 2 + b ^ 2 / ε := by
  linarith only [young_mul_le (a := a) (b := 2 * b) hε,
    show (2 * b) ^ 2 / (4 * ε) = b ^ 2 / ε by field_simp [hε.ne']; ring]

private lemma inner_div_le_abs_div_mul_norm {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {X Y : V} {a W : ℝ} (hW : 0 < W) :
    a / W * inner ℝ X Y ≤ (|a| / W) * (‖X‖ * ‖Y‖) := by
  simpa only [div_mul_eq_mul_div] using div_le_div_of_nonneg_right
    ((le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)))) hW.le

private lemma norm_neg_smul_sq {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {c : ℝ} (hc : 0 ≤ c) (v : V) : ‖(-c) • v‖ ^ 2 = c ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hc, mul_pow]

private lemma mul_le_rpow_of_rpow_le_mul_rpow_neg {z K Φ α γ p : ℝ} (hz : 0 < z) (hK : 0 ≤ K)
    (hΦ₀ : 0 < Φ) (hΦ₁ : Φ ≤ 1) (hα : 0 < α) (hγ : 0 < γ) (hp : p / γ ≤ α)
    (h : z ^ γ ≤ K * Φ ^ (-(p / α))) : z * Φ ≤ K ^ (1 / γ) := by
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg hz.le γ) h (one_div_pos.mpr hγ).le
  rw [← Real.rpow_mul hz.le, mul_one_div_cancel hγ.ne', Real.rpow_one, Real.mul_rpow hK
      (Real.rpow_nonneg hΦ₀.le _), ← Real.rpow_mul hΦ₀.le,
    show -(p / α) * (1 / γ) = -((p / α) / γ) by ring] at hr
  have h1 : Φ ^ (-((p / α) / γ)) * Φ ≤ 1 := by
    rw [← Real.rpow_add_one hΦ₀.ne', show -((p / α) / γ) + 1 = 1 - (p / α) / γ by ring]
    exact Real.rpow_le_one hΦ₀.le hΦ₁ (by
      have : (p / α) / γ ≤ 1 := by
        rw [div_div, div_le_one (mul_pos hα hγ)]; exact (div_le_iff₀ hγ).mp hp
      linarith)
  exact ((mul_le_mul_of_nonneg_right hr hΦ₀.le).trans_eq (by ring)).trans
    ((mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hK _)).trans_eq (mul_one _))

private lemma le_of_forall_radius_lt {n : ℕ} {R μ κ σh X : ℝ} (hR : 0 < R) {P : ℝ → ℝ}
    (hP : ContinuousAt P (geomAnalyticScale n R μ κ σh))
    (h : ∀ R₀ ∈ Ioo 0 R, X ≤ P (geomAnalyticScale n R₀ μ κ σh)) :
    X ≤ P (geomAnalyticScale n R μ κ σh) :=
  ge_of_tendsto (hP.tendsto.comp (tendsto_geomAnalyticScale_nhdsLT n hR μ κ σh))
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT hR) h)

private lemma absorb_into_geomAnalyticScale {n : ℕ} (hn : 1 ≤ n) {R₀ α μ κ σh cV nVsq Φq : ℝ}
    (hR₀ : 0 < R₀) (hα : 0 < α) (hμ : 0 ≤ μ) (hcV : 0 ≤ cV) (hΦ₀ : 0 < Φq) (hΦ₁ : Φq ≤ 1)
    (hV : nVsq ≤ cutoffGradConst α * cutoffScale R₀ μ * Φq ^ (-(2 / α))) :
    cV * nVsq + 2 * (((n : ℝ) - 1) * κ ^ 2 + (n : ℝ) * σh ^ 2) +
        2 * cutoffOpConst n α * cutoffScale R₀ μ * Φq ^ (-(2 / α)) ≤
      (cV * cutoffGradConst α + 2 + 2 * cutoffOpConst n α) *
        geomAnalyticScale n R₀ μ κ σh * Φq ^ (-(2 / α)) := by
  set Λ₀ := geomAnalyticScale n R₀ μ κ σh
  have hK := cutoffScale_le_geomAnalyticScale hn R₀ μ κ σh
  have hΛ₀_nn : 0 ≤ Λ₀ := (cutoffScale_pos hR₀ hμ).le.trans hK
  have hRK : ((n : ℝ) - 1) * κ ^ 2 + (n : ℝ) * σh ^ 2 ≤ Λ₀ := by
    dsimp only [Λ₀]; rw [geomAnalyticScale_def]; linarith [cutoffScale_pos hR₀ hμ]
  have hΦ_ge1 : 1 ≤ Φq ^ (-(2 / α)) := by
    rw [Real.rpow_neg hΦ₀.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hΦ₀ _)).mpr
      (Real.rpow_le_one hΦ₀.le hΦ₁ (by positivity))
  have h1 : cV * nVsq ≤ cV * cutoffGradConst α * Λ₀ * Φq ^ (-(2 / α)) :=
    (mul_le_mul_of_nonneg_left (hV.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hK (cutoffGradConst_nonneg α)) (by positivity))) hcV).trans_eq
      (by ring)
  have h2 : 2 * (((n : ℝ) - 1) * κ ^ 2 + (n : ℝ) * σh ^ 2) ≤ 2 * Λ₀ * Φq ^ (-(2 / α)) :=
    (by linarith only [hRK] : _ ≤ 2 * Λ₀).trans (le_mul_of_one_le_right (by positivity) hΦ_ge1)
  have h3 : 2 * cutoffOpConst n α * cutoffScale R₀ μ * Φq ^ (-(2 / α)) ≤
      2 * cutoffOpConst n α * Λ₀ * Φq ^ (-(2 / α)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK
      (mul_nonneg two_pos.le (cutoffOpConst_nonneg n hα.le))) (by positivity)
  linarith only [h1, h2, h3]

private lemma part_ii_of_sum {n : ℕ} (hn : 2 ≤ n) {m₁ m₂ m₃ θ α A₁ A₂ Λ₀ Lq Φq : ℝ}
    (hθ : 1 < θ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃)
    (hα_eq : α = max 2 (max (2 / (2 * θ - 1)) (1 / (θ - 1))))
    (hA₁ : A₁ = (1 + (n : ℝ) / (4 * m₁)) * cutoffGradConst α + 2 + 2 * cutoffOpConst n α)
    (hA₂ : A₂ = 2 * α * m₃) (hΛ₀ : 0 < Λ₀) (hL : 0 < Lq) (hΦ₀ : 0 < Φq) (hΦ₁ : Φq ≤ 1)
    (hsum : (m₂ / (n : ℝ)) * Lq ^ (2 * θ - 1) ≤
      A₁ * Λ₀ * Φq ^ (-(2 / α)) + A₂ * Lq ^ θ * Λ₀ ^ (1 / (2 : ℝ)) * Φq ^ (-(1 / α))) :
    Lq * Φq ≤ logConstMainII n m₁ m₂ m₃ θ *
      max (Λ₀ ^ (1 / (2 * (θ - 1)))) (Λ₀ ^ (1 / (2 * θ - 1))) := by
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_two hn
  have hα : 0 < α := hα_eq ▸ lt_of_lt_of_le two_pos (le_max_left _ _)
  have := cutoffGradConst_pos hα; have := cutoffOpConst_pos n hα
  have hA₁_pos : 0 < A₁ := by rw [hA₁]; positivity
  have hA₂_nn : 0 ≤ A₂ := by rw [hA₂]; positivity
  have hsplit : (m₂ / (2 * (n : ℝ))) * Lq ^ (2 * θ - 1) ≤ A₁ * Λ₀ * Φq ^ (-(2 / α)) ∨
      (m₂ / (2 * (n : ℝ))) * Lq ^ (2 * θ - 1) ≤
        A₂ * Lq ^ θ * Λ₀ ^ (1 / (2 : ℝ)) * Φq ^ (-(1 / α)) := by
    by_contra! h'; linarith only [h'.1, h'.2, hsum, show (m₂ / (2 * (n : ℝ))) * Lq ^ (2 * θ - 1) +
      (m₂ / (2 * (n : ℝ))) * Lq ^ (2 * θ - 1) = (m₂ / (n : ℝ)) * Lq ^ (2 * θ - 1) by ring]
  rcases hsplit with hc1 | hc2
  · have hLq_pow : Lq ^ (2 * θ - 1) ≤ (2 * (n : ℝ) * A₁ / m₂ * Λ₀) * Φq ^ (-(2 / α)) :=
      ((le_div_iff₀' (by positivity : 0 < m₂ / (2 * (n : ℝ)))).mpr hc1).trans_eq
        (by field_simp [hm₂.ne', hn_pos.ne'])
    have hb := mul_le_rpow_of_rpow_le_mul_rpow_neg hL (by positivity) hΦ₀ hΦ₁ hα (by linarith)
      (hα_eq ▸ (le_max_left _ _).trans (le_max_right _ _)) hLq_pow
    rw [Real.mul_rpow (by positivity) hΛ₀.le] at hb
    refine hb.trans (mul_le_mul ?_ (le_max_right _ _) (Real.rpow_nonneg hΛ₀.le _)
      (logConstMainII_pos hn hm₂ hm₃ θ).le)
    rw [logConstMainII_apply]; dsimp only
    rw [← hα_eq, show 2 * (n : ℝ) * A₁ / m₂ = 2 * (n : ℝ) * (((1 + (n : ℝ) / (4 * m₁)) *
      cutoffGradConst α + 2 + 2 * cutoffOpConst n α) / m₂) by rw [hA₁]; ring]
    exact le_max_left _ _
  · have hθ1 : 0 < θ - 1 := by linarith
    have hLθ_pos : 0 < Lq ^ θ := Real.rpow_pos_of_pos hL θ
    have hLq_pow :
        Lq ^ (θ - 1) ≤ (2 * (n : ℝ) * A₂ / m₂ * Λ₀ ^ (1 / (2 : ℝ))) * Φq ^ (-(1 / α)) := by
      have hstep : (m₂ * Lq ^ θ / (2 * (n : ℝ))) * Lq ^ (θ - 1) ≤
          A₂ * Lq ^ θ * Λ₀ ^ (1 / (2 : ℝ)) * Φq ^ (-(1 / α)) := by
        have hsp : Lq ^ (2 * θ - 1) = Lq ^ (θ - 1) * Lq ^ θ := by
          rw [← Real.rpow_add hL, show (θ - 1) + θ = 2 * θ - 1 by ring]
        linarith only [hc2, show (m₂ * Lq ^ θ / (2 * (n : ℝ))) * Lq ^ (θ - 1) =
          (m₂ / (2 * (n : ℝ))) * Lq ^ (2 * θ - 1) by rw [hsp]; ring]
      exact ((le_div_iff₀' (by positivity : 0 < m₂ * Lq ^ θ / (2 * (n : ℝ)))).mpr hstep).trans_eq
        (by field_simp [hm₂.ne', hn_pos.ne', hLθ_pos.ne'])
    have hb := mul_le_rpow_of_rpow_le_mul_rpow_neg hL (by positivity) hΦ₀ hΦ₁ hα hθ1
      (hα_eq ▸ (le_max_right _ _).trans (le_max_right _ _)) hLq_pow
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hΛ₀.le _), ← Real.rpow_mul hΛ₀.le,
      show (1 / (2 : ℝ)) * (1 / (θ - 1)) = 1 / (2 * (θ - 1)) by field_simp [hθ1.ne']] at hb
    refine hb.trans (mul_le_mul ?_ (le_max_left _ _) (Real.rpow_nonneg hΛ₀.le _)
      (logConstMainII_pos hn hm₂ hm₃ θ).le)
    rw [logConstMainII_apply]; dsimp only; rw [← hα_eq, hA₂]; exact le_max_right _ _

private lemma part_iii_of_key_bound {n : ℕ} {m₁ θ β L Λ₀ zq Φq ngradp b α : ℝ}
    (hm₁ : 0 < m₁) (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hA_nn : 0 ≤ L + 1)
    (hΛ₀_nn : 0 ≤ Λ₀) (hb_eq : b = 3 + 3 * (n : ℝ) / 4)
    (hα_eq : α = max 2 (max (2 / θ) (4 / (1 - β)))) (hzq : 0 < zq) (hΦ₀ : 0 < Φq)
    (hΦ₁ : Φq ≤ 1) (hng : 0 ≤ ngradp) (hzp_from_zq : ngradp ^ 2 ≤ 2 ^ (1 / b) * (zq * Φq))
    (hkey : (zq / Real.sqrt (1 + zq)) * Real.log (1 + zq) ^ (θ - 1) ≤
      auxConstMainIII n m₁ θ β * ((L + 1) * Λ₀) * Φq ^ (-(2 / α))) :
    ngradp ≤ max (gradConstMainIII₁ n m₁ θ β * ((L + 1) * Λ₀) ^ (1 / (2 * θ)))
      (gradConstMainIII₂ n m₁ θ β * ((L + 1) * Λ₀) ^ (1 / (1 - β))) := by
  have hα : 0 < α := hα_eq ▸ lt_of_lt_of_le two_pos (le_max_left _ _)
  have := auxConstMainIII_pos (n := n) (β := β) hm₁ hθ₀
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have finish_branch : ∀ {K γ : ℝ}, 0 ≤ K → 0 < γ → 2 / γ ≤ α →
      zq ^ γ ≤ (K * ((L + 1) * Λ₀)) * Φq ^ (-(2 / α)) →
      ngradp ≤ (2 ^ (1 / (2 * b)) * K ^ (1 / (2 * γ))) * ((L + 1) * Λ₀) ^ (1 / (2 * γ)) := by
    intro K γ hK hγ hγα hpow
    have hs := Real.sqrt_le_sqrt (hzp_from_zq.trans (mul_le_mul_of_nonneg_left
      (mul_le_rpow_of_rpow_le_mul_rpow_neg hzq (by positivity) hΦ₀ hΦ₁ hα hγ hγα hpow)
      (by positivity)))
    rw [Real.sqrt_sq hng, Real.sqrt_eq_rpow, Real.mul_rpow (by positivity)
        (Real.rpow_nonneg (mul_nonneg hK (mul_nonneg hA_nn hΛ₀_nn)) _),
      ← Real.rpow_mul two_pos.le, ← Real.rpow_mul (mul_nonneg hK (mul_nonneg hA_nn hΛ₀_nn)),
      Real.mul_rpow hK (mul_nonneg hA_nn hΛ₀_nn), show (1 / b) * (1 / 2) = 1 / (2 * b) by ring,
      show (1 / γ) * (1 / 2) = 1 / (2 * γ) by ring] at hs
    exact hs.trans_eq (mul_assoc _ _ _).symm
  by_cases hzq1 : zq ≤ 1
  · have hzq_pow : zq ^ θ ≤
        (Real.sqrt 2 * auxConstMainIII n m₁ θ β * ((L + 1) * Λ₀)) * Φq ^ (-(2 / α)) :=
      ((le_div_iff₀' (inv_pos.mpr hs2_pos)).mpr
        ((inv_sqrt_two_mul_rpow_le_div_sqrt_mul_log_rpow hzq hzq1 hθ₁).trans hkey)).trans_eq
        (by field_simp [hs2_pos.ne'])
    have hfin := finish_branch (by positivity) hθ₀ (hα_eq ▸ (le_max_left _ _).trans
      (le_max_right _ _)) hzq_pow
    rw [hb_eq, ← gradConstMainIII₁_apply] at hfin; exact hfin.trans (le_max_left _ _)
  · push Not at hzq1; set Kβ := 1 + 2 ^ (1 + β / 2) / β
    have hKβ_pos : 0 < Kβ :=
      add_pos_of_pos_of_nonneg one_pos (div_pos (Real.rpow_pos_of_pos two_pos _) hβ₀).le
    have hW_pos : 0 < Real.sqrt (1 + zq) := Real.sqrt_pos.mpr (by linarith)
    have hL_pos : 0 < Real.log (1 + zq) := Real.log_pos (by linarith)
    have hW_ub : Real.sqrt (1 + zq) ≤ Real.sqrt 2 * zq ^ (1 / (2 : ℝ)) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul two_pos.le]; exact Real.sqrt_le_sqrt (by linarith)
    have hlow : (Real.sqrt 2 * Kβ)⁻¹ * zq ^ ((1 - β) / 2) ≤
        (zq / Real.sqrt (1 + zq)) * Real.log (1 + zq) ^ (θ - 1) := by
      have h1 := div_le_div_of_nonneg_left hzq.le hW_pos hW_ub
      have h2 : (Kβ * zq ^ (β / 2))⁻¹ ≤ Real.log (1 + zq) ^ (θ - 1) := by
        simpa only [← Real.rpow_neg hL_pos.le, neg_sub] using inv_anti₀
          (Real.rpow_pos_of_pos hL_pos (1 - θ)) (rpow_log_one_add_one_sub_le hzq1.le hθ₀ hθ₁ hβ₀)
      refine le_trans ?_ (mul_le_mul h1 h2 (by positivity) (by positivity))
      have hpow_id : zq / (zq ^ (1 / (2 : ℝ)) * zq ^ (β / 2)) = zq ^ ((1 - β) / 2) := by
        rw [← Real.rpow_add hzq]; nth_rw 1 [← Real.rpow_one zq]
        rw [← Real.rpow_sub hzq]; congr 1; ring
      rw [show zq / (Real.sqrt 2 * zq ^ (1 / (2 : ℝ))) * (Kβ * zq ^ (β / 2))⁻¹ =
        (Real.sqrt 2 * Kβ)⁻¹ * (zq / (zq ^ (1 / (2 : ℝ)) * zq ^ (β / 2))) by
        field_simp [hKβ_pos.ne', hs2_pos.ne', (Real.rpow_pos_of_pos hzq _).ne'], hpow_id]
    have h1β : 0 < (1 - β) / 2 := by linarith
    have hzq_pow : zq ^ ((1 - β) / 2) ≤
        (Real.sqrt 2 * Kβ * auxConstMainIII n m₁ θ β * ((L + 1) * Λ₀)) * Φq ^ (-(2 / α)) :=
      ((le_div_iff₀' (inv_pos.mpr (mul_pos hs2_pos hKβ_pos))).mpr (hlow.trans hkey)).trans_eq
        (by field_simp [hs2_pos.ne', hKβ_pos.ne'])
    have hfin := finish_branch (by positivity) h1β
      (by rw [show 2 / ((1 - β) / 2) = 4 / (1 - β) by field_simp [(by linarith : 1 - β ≠ 0)]; ring]
          exact hα_eq ▸ (le_max_right _ _).trans (le_max_right _ _)) hzq_pow
    rw [show 2 * ((1 - β) / 2) = 1 - β by ring, hb_eq, show Kβ = 1 + 2 ^ (1 + β / 2) / β from rfl,
      ← gradConstMainIII₂_apply] at hfin; exact hfin.trans (le_max_right _ _)

end ConstantsAndHelpers

/-! ### 2. Shared master-term estimates and Theorem 1.4(i) (Section 3.1) -/

section MainTheoremPoly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

omit [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M] in
private lemma principalOp_of_classical_on_ball {u : M → ℝ} {f : TangentBundle I M → ℝ} {p : M}
    {R : ℝ} (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hsol : ∀ x ∈ nonvanishingGradSet I u (ball p R),
      divergence I (meanCurvatureFlux I u) x = f (TotalSpace.mk' E x (mgradient I u x))) :
    ∀ y ∈ nonvanishingGradSet I u (ball p R),
      principalOp I u u y = areaFactor I u y * f (TotalSpace.mk' E y (mgradient I u y)) :=
  fun y hy ↦ (divergence_meanCurvatureFlux_eq_iff (((hu3 y hy).contMDiffAt
    ((isOpen_nonvanishingGradSet isOpen_ball hu1).mem_nhds hy)).of_le (by norm_num))).mp (hsol y hy)

omit [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M] in
private lemma masterTerm1_ge_of_horiz_bound {u : M → ℝ} {f : TangentBundle I M → ℝ} {F : ℝ → ℝ}
    {q : M} {σh ε r : ℝ} (hε : 0 < ε) (hr_nn : 0 ≤ r)
    (hr_eq : deriv F (gradNormSq I u q) / F (gradNormSq I u q) = r) (hrz : r * gradNormSq I u q ≤ 1)
    (hfh : -σh * ‖mgradient I u q‖ * |f (TotalSpace.mk' E q (mgradient I u q))| ≤
      inner ℝ (horizontalGradient I f q (mgradient I u q)) (mgradient I u q)) :
    -(ε * r * areaFactor I u q ^ 2 * f (TotalSpace.mk' E q (mgradient I u q)) ^ 2 + σh ^ 2 / ε) ≤
      masterTerm1 I u f F q := by
  set ξq := mgradient I u q; set Wq := areaFactor I u q; set fq := f (TotalSpace.mk' E q ξq)
  change -σh * ‖ξq‖ * |fq| ≤ inner ℝ (horizontalGradient I f q ξq) ξq at hfh
  have h1 : -(r * (2 * (Wq * |fq|) * (σh * ‖ξq‖))) ≤
      2 * r * Wq * inner ℝ (horizontalGradient I f q ξq) ξq :=
    (mul_le_mul_of_nonneg_left hfh
      (mul_nonneg (mul_nonneg two_pos.le hr_nn) (areaFactor_pos u q).le)).trans_eq' (by ring)
  have hy := mul_le_mul_of_nonneg_left (young_two_mul_le (a := Wq * |fq|) (b := σh * ‖ξq‖) hε) hr_nn
  have hid2 : r * (ε * (Wq * |fq|) ^ 2 + (σh * ‖ξq‖) ^ 2 / ε) =
      ε * r * Wq ^ 2 * fq ^ 2 + (r * gradNormSq I u q) * (σh ^ 2 / ε) := by
    rw [mul_pow, mul_pow, sq_abs, gradNormSq_def]; ring
  rw [masterTerm1_apply, hr_eq]
  change -(ε * r * Wq ^ 2 * fq ^ 2 + σh ^ 2 / ε) ≤
    2 * r * Wq * inner ℝ (horizontalGradient I f q ξq) ξq
  linarith only [h1, hy, hid2, mul_le_of_le_one_left (by positivity : 0 ≤ σh ^ 2 / ε) hrz]

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] in
private lemma masterTerm2_const_T_ge {u : M → ℝ} {f : TangentBundle I M → ℝ} {F : ℝ → ℝ}
    {q : M} {Vq : TangentSpace I q} {m₁ : ℝ} (hn : 0 < (Module.finrank ℝ E : ℝ)) (hm₁ : 0 < m₁)
    (hF : 0 < F (gradNormSq I u q)) (hdF : 0 < deriv F (gradNormSq I u q))
    (hgz : mgradient I (gradNormSq I u) q =
      (-(F (gradNormSq I u q) / deriv F (gradNormSq I u q))) • Vq) :
    -(m₁ / (Module.finrank ℝ E : ℝ)) * areaFactor I u q ^ 2 *
        ‖verticalGradient I f q (mgradient I u q)‖ ^ 2 -
      ((Module.finrank ℝ E : ℝ) / (4 * m₁)) * ‖Vq‖ ^ 2 ≤ masterTerm2 I u f F q := by
  rw [masterTerm2_apply, hgz, real_inner_smul_right]
  set Wq := areaFactor I u q; have hW : 0 < Wq := areaFactor_pos u q
  have hid : (deriv F (gradNormSq I u q) / F (gradNormSq I u q)) * Wq *
      (-(F (gradNormSq I u q) / deriv F (gradNormSq I u q)) *
        inner ℝ (verticalGradient I f q (mgradient I u q)) Vq) =
      -Wq * inner ℝ (verticalGradient I f q (mgradient I u q)) Vq := by field_simp [hF.ne', hdF.ne']
  have hcs : -Wq * (‖verticalGradient I f q (mgradient I u q)‖ * ‖Vq‖) ≤
      -Wq * inner ℝ (verticalGradient I f q (mgradient I u q)) Vq := by
    linarith only [mul_le_mul_of_nonneg_left
      (le_of_abs_le (abs_real_inner_le_norm (verticalGradient I f q (mgradient I u q)) Vq)) hW.le]
  have hy := young_mul_le (a := Wq * ‖verticalGradient I f q (mgradient I u q)‖) (b := ‖Vq‖)
    (div_pos hm₁ hn)
  have halg :
      (m₁ / (Module.finrank ℝ E : ℝ)) * (Wq * ‖verticalGradient I f q (mgradient I u q)‖) ^ 2 +
        ‖Vq‖ ^ 2 / (4 * (m₁ / (Module.finrank ℝ E : ℝ))) =
      (m₁ / (Module.finrank ℝ E : ℝ)) * Wq ^ 2 * ‖verticalGradient I f q (mgradient I u q)‖ ^ 2 +
        ((Module.finrank ℝ E : ℝ) / (4 * m₁)) * ‖Vq‖ ^ 2 := by field_simp [hn.ne', hm₁.ne']
  linarith only [hid, hcs, hy, halg]

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] in
private lemma masterTerm8_id_le {u : M → ℝ} {f : TangentBundle I M → ℝ} {φLoc : M → ℝ}
    {q : M} {ε : ℝ} (hε : 0 < ε) (hzq : 0 < gradNormSq I u q) :
    masterTerm8 I u f φLoc q ≤
      ε * (areaFactor I u q ^ 2 / gradNormSq I u q) * f (TotalSpace.mk' E q (mgradient I u q)) ^ 2 +
        (1 / (4 * ε)) * ‖(φLoc q)⁻¹ • mgradient I φLoc q‖ ^ 2 := by
  set ξq := mgradient I u q; set zq := gradNormSq I u q; set Wq := areaFactor I u q
  set fq := f (TotalSpace.mk' E q ξq); set Vq := (φLoc q)⁻¹ • mgradient I φLoc q
  have hW_pos : 0 < Wq := areaFactor_pos u q; have hW2_eq : Wq ^ 2 = 1 + zq := areaFactor_sq u q
  have hξ_sq : ‖ξq‖ ^ 2 = zq := (gradNormSq_def I u q).symm
  have hξ_pos : 0 < ‖ξq‖ := norm_pos_iff.mpr (gradNormSq_pos_iff.mp hzq)
  rw [masterTerm8_apply]
  change fq / Wq * inner ℝ ξq Vq ≤ ε * (Wq ^ 2 / zq) * fq ^ 2 + (1 / (4 * ε)) * ‖Vq‖ ^ 2
  have hcs := inner_div_le_abs_div_mul_norm (a := fq) hW_pos (X := ξq) (Y := Vq)
  have hy := young_mul_le (a := (Wq / ‖ξq‖) * |fq|) (b := (zq / Wq ^ 2) * ‖Vq‖) hε
  have hprod : ((Wq / ‖ξq‖) * |fq|) * ((zq / Wq ^ 2) * ‖Vq‖) = (|fq| / Wq) * (‖ξq‖ * ‖Vq‖) := by
    rw [← hξ_sq]; field_simp [hξ_pos.ne', hW_pos.ne']
  have hsq1 : ε * ((Wq / ‖ξq‖) * |fq|) ^ 2 = ε * (Wq ^ 2 / zq) * fq ^ 2 := by
    rw [mul_pow, div_pow, sq_abs, hξ_sq]; ring
  have h1 : zq / Wq ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hW_pos)).mpr (by linarith only [hW2_eq])
  have hsq2 : ((zq / Wq ^ 2) * ‖Vq‖) ^ 2 / (4 * ε) ≤ (1 / (4 * ε)) * ‖Vq‖ ^ 2 := by
    rw [show ((zq / Wq ^ 2) * ‖Vq‖) ^ 2 / (4 * ε) =
      (zq / Wq ^ 2) ^ 2 * ((1 / (4 * ε)) * ‖Vq‖ ^ 2) by ring]
    exact mul_le_of_le_one_left (by positivity)
      (by simpa using pow_le_pow_left₀ (by positivity) h1 2)
  linarith only [hcs, hy, hprod, hsq1, hsq2]

/-- Oscillation-free interior gradient estimate under polynomial vertical coercivity:
`‖∇u(p)‖ ≤ C(n, m₁, m₂, θ) Λ(R, μ, κ, σ_h)^{1 / (2θ)}`. -/
theorem norm_mgradient_le_part_i (hn : 2 ≤ Module.finrank ℝ E) {u : M → ℝ}
    {f : TangentBundle I M → ℝ} {p : M} {R μ κ σh m₁ m₂ θ : ℝ} (hR : 0 < R) (hμ : 0 ≤ μ)
    (hcomp : DistanceHessianComparison I p R μ) (hric : ∀ x ∈ ball p R, ∀ X : TangentSpace I x,
      -(((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 * ‖X‖ ^ 2) ≤
        (leviCivitaConnection I M).ricciTensor x X X)
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hfh : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      -σh * ‖ξ‖ * |f (TotalSpace.mk' E x ξ)| ≤ inner ℝ (horizontalGradient I f x ξ) ξ)
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hsol : ∀ x ∈ nonvanishingGradSet I u (ball p R),
      divergence I (meanCurvatureFlux I u) x = f (TotalSpace.mk' E x (mgradient I u x)))
    (hθ : 0 < θ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hA1 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x,
      ξ ≠ 0 → m₂ * ‖ξ‖ ^ (2 * θ) ≤
        f (TotalSpace.mk' E x ξ) ^ 2 - m₁ * ‖ξ‖ ^ 2 * ‖verticalGradient I f x ξ‖ ^ 2) :
    ‖mgradient I u p‖ ≤ gradConstMainI (Module.finrank ℝ E) m₁ m₂ θ *
      geomAnalyticScale (Module.finrank ℝ E) R μ κ σh ^ (1 / (2 * θ)) := by
  have hΛR_pos := geomAnalyticScale_pos (κ := κ) (σh := σh) hn hR hμ
  by_cases hzp0 : gradNormSq I u p = 0
  · rw [gradNormSq_eq_zero_iff.mp hzp0, norm_zero]
    exact mul_nonneg (gradConstMainI_pos hn hm₁ hm₂ θ).le (Real.rpow_nonneg hΛR_pos.le _)
  refine le_of_forall_radius_lt hR
    (continuousAt_const.mul ((Real.contDiffAt_rpow_const_of_ne (n := 0) hΛR_pos.ne').continuousAt))
    fun R₀ ⟨hR₀, hR₀R⟩ ↦ ?_
  have hzp : 0 < gradNormSq I u p := lt_of_le_of_ne (gradNormSq_nonneg u p) (Ne.symm hzp0)
  set n : ℕ := Module.finrank ℝ E; have hn1 : 1 ≤ n := by omega
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_two hn
  let α : ℝ := max 2 (2 / θ); have hα : 0 < α := lt_of_lt_of_le two_pos (le_max_left _ _)
  obtain ⟨q, φLoc, hq, hΨ_le, hφ_eq, ⟨hφ_pos, hφ_le1⟩, hgrad_est, hgrad_z, hmaster⟩ :=
    exists_maximizer_satisfying_master_inequality hn1 hR₀ hR₀R hα hμ hcomp hric hf hu1 hu3
      (principalOp_of_classical_on_ball hu1 hu3 hsol) hzp continuousOn_const (fun _ _ ↦ one_pos)
      (fun _ _ ↦ contDiffAt_const) continuousOn_id rfl (fun _ hs ↦ hs)
      (fun s _ ↦ by rw [(hasDerivAt_id s).deriv]; exact one_pos) (fun _ _ ↦ contDiffAt_id)
  have hq_ballR := ball_subset_ball hR₀R.le (activeGradComponent_subset_ball u p R₀ hq)
  have hzq := gradNormSq_pos_of_mem_activeGradComponent hq
  set ξq := mgradient I u q; have hξ_ne : ξq ≠ 0 := gradNormSq_pos_iff.mp hzq
  set zq := gradNormSq I u q; set Wq := areaFactor I u q; set fq := f (TotalSpace.mk' E q ξq)
  set Φq := distanceCutoff p R₀ α q; set Vq := (φLoc q)⁻¹ • mgradient I φLoc q
  have hW2_eq : Wq ^ 2 = 1 + zq := areaFactor_sq u q
  have hξ_sq : ‖ξq‖ ^ 2 = zq := (gradNormSq_def I u q).symm
  have hΦ_pos : 0 < Φq := hφ_eq ▸ hφ_pos; have hΦ_le1 : Φq ≤ 1 := hφ_eq ▸ hφ_le1
  have hderiv_id : deriv (id : ℝ → ℝ) zq = 1 := (hasDerivAt_id zq).deriv
  have hgrad_z_raw : mgradient I (gradNormSq I u) q = (-(id zq / deriv (id : ℝ → ℝ) zq)) • Vq := by
    simpa only [deriv_const, zero_div, zero_smul, zero_add] using hgrad_z
  have hgrad_z' : mgradient I (gradNormSq I u) q = (-zq) • Vq := by
    simpa only [hderiv_id, id_eq, div_one] using hgrad_z_raw
  have hI1 : -(1 / (2 * (n : ℝ))) * (Wq ^ 2 * fq ^ 2 / zq) - 2 * (n : ℝ) * σh ^ 2 ≤
      masterTerm1 I u f id q := by
    have h1 := masterTerm1_ge_of_horiz_bound (F := id) (by positivity : 0 < 1 / (2 * (n : ℝ)))
      (by positivity : 0 ≤ 1 / zq) (by rw [hderiv_id, id_eq])
      (by rw [one_div_mul_cancel hzq.ne']) (hfh q hq_ballR ξq hξ_ne)
    linarith only [h1, show 1 / (2 * (n : ℝ)) * (1 / zq) * Wq ^ 2 * fq ^ 2 +
      σh ^ 2 / (1 / (2 * (n : ℝ))) = (1 / (2 * (n : ℝ))) * (Wq ^ 2 * fq ^ 2 / zq) +
      2 * (n : ℝ) * σh ^ 2 by field_simp [hn_pos.ne', hzq.ne']]
  have hI2 := masterTerm2_const_T_ge (f := f) hn_pos hm₁ hzq (by rw [hderiv_id]; exact one_pos)
    hgrad_z_raw
  have hI3 : masterTerm3 I u f id q = (2 / (n : ℝ)) * (Wq ^ 2 * fq ^ 2 / zq) := by
    rw [masterTerm3_apply, hderiv_id, id_eq]; ring
  have hI4 : masterTerm4 I u f (fun _ ↦ 1) q = 0 := by simp [masterTerm4_apply]
  have hI5 : masterTerm5 I u (fun _ ↦ 1) q = 0 := by simp [masterTerm5_apply]
  have hI6 : -‖Vq‖ ^ 2 ≤ masterTerm6 I u id q := by
    rw [masterTerm6_apply, masterCoeffP_id hzq.ne' (by linarith), hgrad_z',
      norm_neg_smul_sq hzq.le Vq, show -(2 + zq) / (2 * zq ^ 2 * (1 + zq) ^ 2) *
        (zq ^ 2 * ‖Vq‖ ^ 2) = -((2 + zq) / (2 * (1 + zq) ^ 2)) * ‖Vq‖ ^ 2 by
        field_simp [hzq.ne', (by linarith : 1 + zq ≠ 0)]]
    have hbd := two_add_div_two_one_add_sq_le_one hzq.le
    linarith only [mul_le_of_le_one_left (sq_nonneg ‖Vq‖) hbd]
  have hI7 : 0 ≤ masterTerm7 I u id q := by
    rw [masterTerm7_apply, masterCoeffQ_id hzq.ne' (by linarith)]; positivity
  have hI8 : masterTerm8 I u f φLoc q ≤
      (1 / (2 * (n : ℝ))) * (Wq ^ 2 * fq ^ 2 / zq) + ((n : ℝ) / 2) * ‖Vq‖ ^ 2 := by
    have h :=
      masterTerm8_id_le (u := u) (f := f) (φLoc := φLoc) (by positivity : 0 < 1 / (2 * (n : ℝ))) hzq
    rwa [show 1 / (2 * (n : ℝ)) * (Wq ^ 2 / zq) * fq ^ 2 =
        1 / (2 * (n : ℝ)) * (Wq ^ 2 * fq ^ 2 / zq) by ring,
      show 1 / (4 * (1 / (2 * (n : ℝ)))) = (n : ℝ) / 2 by field_simp [hn_pos.ne']; ring] at h
  have hI9 : masterTerm9 I u id κ q = 2 * ((n : ℝ) - 1) * κ ^ 2 := by
    rw [masterTerm9_apply, hderiv_id, id_eq, mul_assoc, mul_one_div_cancel hzq.ne', mul_one]
  have hA1_q := hA1 q hq_ballR ξq hξ_ne
  rw [show ‖ξq‖ ^ (2 * θ) = zq ^ θ by
    rw [show 2 * θ = (2 : ℝ) * θ by rfl, Real.rpow_mul (norm_nonneg _), Real.rpow_two, hξ_sq],
    hξ_sq] at hA1_q
  have hlhs_coerc : (m₂ / (n : ℝ)) * zq ^ θ ≤ (1 / (n : ℝ)) * (Wq ^ 2 * fq ^ 2 / zq) -
      (m₁ / (n : ℝ)) * Wq ^ 2 * ‖verticalGradient I f q ξq‖ ^ 2 := by
    rw [show (1 / (n : ℝ)) * (Wq ^ 2 * fq ^ 2 / zq) -
        (m₁ / (n : ℝ)) * Wq ^ 2 * ‖verticalGradient I f q ξq‖ ^ 2 =
        (Wq ^ 2 / ((n : ℝ) * zq)) * (fq ^ 2 - m₁ * zq * ‖verticalGradient I f q ξq‖ ^ 2) by
      field_simp [hn_pos.ne', hzq.ne']]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hA1_q (by positivity))
    rw [show (Wq ^ 2 / ((n : ℝ) * zq)) * (m₂ * zq ^ θ) =
        (Wq ^ 2 / zq) * ((m₂ / (n : ℝ)) * zq ^ θ) by field_simp [hn_pos.ne', hzq.ne']]
    exact le_mul_of_one_le_left (by positivity) ((one_le_div hzq).mpr (by linarith only [hW2_eq]))
  set B₁ := (1 + (n : ℝ) / (4 * m₁) + (n : ℝ) / 2) * cutoffGradConst α + 2 + 2 * cutoffOpConst n α
  set Λ₀ := geomAnalyticScale n R₀ μ κ σh
  have hΛ₀_pos := geomAnalyticScale_pos (κ := κ) (σh := σh) hn hR₀ hμ
  rw [masterTerm10_apply, show Module.finrank ℝ E = n from rfl,
    show distanceCutoff p R₀ α q = Φq from rfl] at hmaster
  have h_combined : (m₂ / (n : ℝ)) * zq ^ θ ≤ B₁ * Λ₀ * Φq ^ (-(2 / α)) := by
    have hcoeff_fq : (2 / (n : ℝ) - 1 / (2 * (n : ℝ)) - 1 / (2 * (n : ℝ))) *
        (Wq ^ 2 * fq ^ 2 / zq) = (1 / (n : ℝ)) * (Wq ^ 2 * fq ^ 2 / zq) := by
      field_simp [hn_pos.ne']; ring
    have h1 : (m₂ / (n : ℝ)) * zq ^ θ ≤ (1 + (n : ℝ) / (4 * m₁) + (n : ℝ) / 2) * ‖Vq‖ ^ 2 +
        2 * (((n : ℝ) - 1) * κ ^ 2 + (n : ℝ) * σh ^ 2) +
        2 * cutoffOpConst n α * cutoffScale R₀ μ * Φq ^ (-(2 / α)) := by
      linarith only [hmaster, hI1, hI2, hI3, hI4, hI5, hI6, hI7, hI8, hI9, hlhs_coerc, hcoeff_fq]
    exact h1.trans
      (absorb_into_geomAnalyticScale hn1 hR₀ hα hμ (by positivity) hΦ_pos hΦ_le1 hgrad_est)
  have hzq_θ : zq ^ θ ≤ ((n : ℝ) / m₂ * B₁ * Λ₀) * Φq ^ (-(2 / α)) :=
    ((le_div_iff₀' (div_pos hm₂ hn_pos)).mpr h_combined).trans_eq
      (by field_simp [hm₂.ne', hn_pos.ne'])
  have := cutoffGradConst_pos hα; have := cutoffOpConst_pos n hα
  have hzqΦ := mul_le_rpow_of_rpow_le_mul_rpow_neg hzq (by positivity) hΦ_pos hΦ_le1 hα hθ
    (le_max_right _ _) hzq_θ
  simp only [bernsteinTest_apply, one_mul, id_eq, distanceCutoff_self, mul_one] at hΨ_le
  have hsqrt :=
    Real.sqrt_le_sqrt ((hΨ_le.trans hzqΦ).trans_eq (Real.mul_rpow (by positivity) hΛ₀_pos.le))
  rw [gradNormSq_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_eq_rpow,
    Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hΛ₀_pos.le _),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul hΛ₀_pos.le,
    show (1 / θ) * (1 / 2) = 1 / (2 * θ) by ring] at hsqrt
  exact hsqrt

/-- Weak-solution corollary of `norm_mgradient_le_part_i`. -/
theorem norm_mgradient_le_part_i_of_weak [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hn : 2 ≤ Module.finrank ℝ E) {u : M → ℝ} {f : TangentBundle I M → ℝ} {p : M}
    {R μ κ σh m₁ m₂ θ : ℝ} (hR : 0 < R) (hμ : 0 ≤ μ) (hcomp : DistanceHessianComparison I p R μ)
    (hric : ∀ x ∈ ball p R, ∀ X : TangentSpace I x,
      -(((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 * ‖X‖ ^ 2) ≤
        (leviCivitaConnection I M).ricciTensor x X X)
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hfh : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      -σh * ‖ξ‖ * |f (TotalSpace.mk' E x ξ)| ≤ inner ℝ (horizontalGradient I f x ξ) ξ)
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hweak : IsWeakMeanCurvatureSol I u f (ball p R)) (hθ : 0 < θ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hA1 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 → m₂ * ‖ξ‖ ^ (2 * θ) ≤
      f (TotalSpace.mk' E x ξ) ^ 2 - m₁ * ‖ξ‖ ^ 2 * ‖verticalGradient I f x ξ‖ ^ 2) :
    ‖mgradient I u p‖ ≤ gradConstMainI (Module.finrank ℝ E) m₁ m₂ θ *
      geomAnalyticScale (Module.finrank ℝ E) R μ κ σh ^ (1 / (2 * θ)) :=
  norm_mgradient_le_part_i hn hR hμ hcomp hric hf hfh hu1 hu3
    (divergence_meanCurvatureFlux_eq_of_isWeakMeanCurvatureSol_contMDiffOn
      isOpen_ball hu1 hu3 hf hweak) hθ hm₁ hm₂ hA1

/-! ### 3. Super-logarithmic gradient estimate (Theorem 1.4(ii), Section 3.2) -/

/-- Intermediate logarithmic interior gradient estimate in the super-logarithmic (`θ > 1`) regime:
`log(1 + ‖∇u(p)‖²) ≤ C₀ max(Λ^{1 / (2(θ - 1))}, Λ^{1 / (2θ - 1)})`. -/
theorem log_one_add_gradNormSq_le_part_ii (hn : 2 ≤ Module.finrank ℝ E) {u : M → ℝ}
    {f : TangentBundle I M → ℝ} {p : M} {R μ κ σh m₁ m₂ m₃ θ : ℝ} (hR : 0 < R) (hμ : 0 ≤ μ)
    (hcomp : DistanceHessianComparison I p R μ) (hric : ∀ x ∈ ball p R, ∀ X : TangentSpace I x,
      -(((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 * ‖X‖ ^ 2) ≤
        (leviCivitaConnection I M).ricciTensor x X X)
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hfh : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      -σh * ‖ξ‖ * |f (TotalSpace.mk' E x ξ)| ≤ inner ℝ (horizontalGradient I f x ξ) ξ)
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hsol : ∀ x ∈ nonvanishingGradSet I u (ball p R),
      divergence I (meanCurvatureFlux I u) x = f (TotalSpace.mk' E x (mgradient I u x)))
    (hθ : 1 < θ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃)
    (hA2 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      m₂ * Real.log (1 + ‖ξ‖ ^ 2) ^ (2 * θ) ≤ f (TotalSpace.mk' E x ξ) ^ 2 -
        m₁ * (1 + ‖ξ‖ ^ 2) * Real.log (1 + ‖ξ‖ ^ 2) * ‖verticalGradient I f x ξ‖ ^ 2 ∧
      |f (TotalSpace.mk' E x ξ)| ≤ m₃ * Real.log (1 + ‖ξ‖ ^ 2) ^ θ) :
    Real.log (1 + gradNormSq I u p) ≤ logConstMainII (Module.finrank ℝ E) m₁ m₂ m₃ θ *
      max (geomAnalyticScale (Module.finrank ℝ E) R μ κ σh ^ (1 / (2 * (θ - 1))))
        (geomAnalyticScale (Module.finrank ℝ E) R μ κ σh ^ (1 / (2 * θ - 1))) := by
  have hΛR_pos := geomAnalyticScale_pos (κ := κ) (σh := σh) hn hR hμ
  by_cases hzp0 : gradNormSq I u p = 0
  · rw [hzp0, add_zero, Real.log_one]
    exact mul_nonneg (logConstMainII_pos hn hm₂ hm₃ θ).le
      (le_trans (Real.rpow_nonneg hΛR_pos.le _) (le_max_left _ _))
  have hcontP : ContinuousAt (fun Λ : ℝ ↦ logConstMainII (Module.finrank ℝ E) m₁ m₂ m₃ θ *
      max (Λ ^ (1 / (2 * (θ - 1)))) (Λ ^ (1 / (2 * θ - 1))))
      (geomAnalyticScale (Module.finrank ℝ E) R μ κ σh) :=
    continuousAt_const.mul
      (((Real.contDiffAt_rpow_const_of_ne (n := 0) hΛR_pos.ne').continuousAt).max
        ((Real.contDiffAt_rpow_const_of_ne (n := 0) hΛR_pos.ne').continuousAt))
  refine le_of_forall_radius_lt hR hcontP fun R₀ ⟨hR₀, hR₀R⟩ ↦ ?_
  have hzp : 0 < gradNormSq I u p := lt_of_le_of_ne (gradNormSq_nonneg u p) (Ne.symm hzp0)
  set n : ℕ := Module.finrank ℝ E; have hn1 : 1 ≤ n := by omega
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_two hn
  have hF_cont : ContinuousOn (fun s : ℝ ↦ Real.log (1 + s)) (Ici 0) := ContinuousOn.log
    (continuous_const.add continuous_id).continuousOn fun s hs ↦ by linarith [mem_Ici.mp hs]
  have hF'_pos : ∀ s > 0, 0 < deriv (fun t : ℝ ↦ Real.log (1 + t)) s := fun s hs ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 s := by simpa using (hasDerivAt_id s).const_add 1
    rw [(h1.log (by linarith)).deriv]; positivity
  have hF_c2 : ∀ s > 0, ContDiffAt ℝ 2 (fun t : ℝ ↦ Real.log (1 + t)) s := fun s hs ↦
    (Real.contDiffAt_log.mpr (by linarith : 1 + s ≠ 0)).comp s (contDiffAt_const.add contDiffAt_id)
  let α : ℝ := max 2 (max (2 / (2 * θ - 1)) (1 / (θ - 1)))
  have hα : 0 < α := lt_of_lt_of_le two_pos (le_max_left _ _)
  obtain ⟨q, φLoc, hq, hΨ_le, hφ_eq, ⟨hφ_pos, hφ_le1⟩, hgrad_est, hgrad_z, hmaster⟩ :=
    exists_maximizer_satisfying_master_inequality hn1 hR₀ hR₀R hα hμ hcomp hric hf hu1 hu3
      (principalOp_of_classical_on_ball hu1 hu3 hsol) hzp continuousOn_const (fun _ _ ↦ one_pos)
      (fun _ _ ↦ contDiffAt_const) hF_cont (by simp)
      (fun _ hs ↦ Real.log_pos (by linarith)) hF'_pos hF_c2
  have hq_ballR := ball_subset_ball hR₀R.le (activeGradComponent_subset_ball u p R₀ hq)
  have hzq := gradNormSq_pos_of_mem_activeGradComponent hq
  set ξq := mgradient I u q; have hξ_ne : ξq ≠ 0 := gradNormSq_pos_iff.mp hzq
  set zq := gradNormSq I u q; set Wq := areaFactor I u q; set Lq := Real.log (1 + zq)
  set fq := f (TotalSpace.mk' E q ξq); set Φq := distanceCutoff p R₀ α q
  set Vq := (φLoc q)⁻¹ • mgradient I φLoc q
  have hW_pos : 0 < Wq := areaFactor_pos u q; have hW2_eq : Wq ^ 2 = 1 + zq := areaFactor_sq u q
  have hξ_sq : ‖ξq‖ ^ 2 = zq := (gradNormSq_def I u q).symm
  have hL_pos : 0 < Lq := Real.log_pos (by linarith)
  have hΦ_pos : 0 < Φq := hφ_eq ▸ hφ_pos; have hΦ_le1 : Φq ≤ 1 := hφ_eq ▸ hφ_le1
  have hdf_ratio : deriv (fun t ↦ Real.log (1 + t)) zq / Real.log (1 + zq) = 1 / (Wq ^ 2 * Lq) := by
    rw [hW2_eq]; exact deriv_log_one_add_div_self hzq
  have hfd_ratio : Real.log (1 + zq) / deriv (fun t ↦ Real.log (1 + t)) zq = Wq ^ 2 * Lq := by
    simpa only [inv_div, div_one] using congrArg Inv.inv hdf_ratio
  have hgrad_z_raw : mgradient I (gradNormSq I u) q =
      (-(Real.log (1 + zq) / deriv (fun t ↦ Real.log (1 + t)) zq)) • Vq := by
    simpa only [deriv_const, zero_div, zero_smul, zero_add] using hgrad_z
  have hgrad_z' : mgradient I (gradNormSq I u) q = (-(Wq ^ 2 * Lq)) • Vq := by
    simpa only [hfd_ratio] using hgrad_z_raw
  have hzWL_le1 : zq / (Wq ^ 2 * Lq) ≤ 1 := by
    rw [hW2_eq, div_le_one (mul_pos (by linarith) hL_pos)]
    exact (div_le_iff₀' (by linarith : 0 < 1 + zq)).mp (div_one_add_le_log_one_add hzq.le)
  have hI1 : -(1 / (n : ℝ)) * (fq ^ 2 / Lq) - (n : ℝ) * σh ^ 2 ≤
      masterTerm1 I u f (fun s ↦ Real.log (1 + s)) q := by
    have h1 := masterTerm1_ge_of_horiz_bound (F := fun s ↦ Real.log (1 + s))
      (by positivity : 0 < 1 / (n : ℝ)) (by positivity : 0 ≤ 1 / (Wq ^ 2 * Lq)) hdf_ratio
      (by simpa only [one_div_mul_eq_div] using hzWL_le1) (hfh q hq_ballR ξq hξ_ne)
    linarith only [h1, show 1 / (n : ℝ) * (1 / (Wq ^ 2 * Lq)) * Wq ^ 2 * fq ^ 2 +
      σh ^ 2 / (1 / (n : ℝ)) = (1 / (n : ℝ)) * (fq ^ 2 / Lq) + (n : ℝ) * σh ^ 2 by
      field_simp [hn_pos.ne', hW_pos.ne', hL_pos.ne']]
  have hI2 := masterTerm2_const_T_ge (f := f) hn_pos hm₁ hL_pos (hF'_pos zq hzq) hgrad_z_raw
  have hI3 : masterTerm3 I u f (fun s ↦ Real.log (1 + s)) q = (2 / (n : ℝ)) * (fq ^ 2 / Lq) := by
    rw [masterTerm3_apply]
    change (2 / (n : ℝ)) * (deriv (fun s ↦ Real.log (1 + s)) zq / Lq) * Wq ^ 2 * fq ^ 2 = _
    rw [hdf_ratio]; field_simp [hW_pos.ne', hL_pos.ne']
  have hI4 : masterTerm4 I u f (fun _ ↦ 1) q = 0 := by simp [masterTerm4_apply]
  have hI5 : masterTerm5 I u (fun _ ↦ 1) q = 0 := by simp [masterTerm5_apply]
  have hI6 : -‖Vq‖ ^ 2 ≤ masterTerm6 I u (fun s ↦ Real.log (1 + s)) q := by
    rw [masterTerm6_apply, masterCoeffP_log_one_add hzq, hgrad_z', norm_neg_smul_sq (by positivity),
      show (Lq - 2 * (1 + zq)) / (2 * (1 + zq) ^ 3 * Lq ^ 2) * ((Wq ^ 2 * Lq) ^ 2 * ‖Vq‖ ^ 2) =
        -‖Vq‖ ^ 2 + (Lq / (2 * (1 + zq))) * ‖Vq‖ ^ 2 by
      rw [hW2_eq]; field_simp [(by linarith : 1 + zq ≠ 0), hL_pos.ne']; ring]
    linarith only [show 0 ≤ (Lq / (2 * (1 + zq))) * ‖Vq‖ ^ 2 by positivity]
  have hI7 : 0 ≤ masterTerm7 I u (fun s ↦ Real.log (1 + s)) q := by
    rw [masterTerm7_apply, masterCoeffQ_log_one_add hzq]; positivity
  obtain ⟨hA2_1, hA2_2⟩ := hA2 q hq_ballR ξq hξ_ne; rw [hξ_sq] at hA2_1 hA2_2
  have hI8 : masterTerm8 I u f φLoc q ≤ m₃ * Lq ^ θ * ‖Vq‖ := by
    rw [masterTerm8_apply]
    have hcs := inner_div_le_abs_div_mul_norm (a := fq) hW_pos (X := ξq) (Y := Vq)
    have hξ_le_W : ‖ξq‖ / Wq ≤ 1 := (div_le_one hW_pos).mpr <| by
      rw [← Real.sqrt_sq (norm_nonneg _), hξ_sq, ← Real.sqrt_sq hW_pos.le, hW2_eq]
      exact Real.sqrt_le_sqrt (by linarith)
    refine (hcs.trans ?_).trans (mul_le_mul_of_nonneg_right hA2_2 (norm_nonneg _))
    rw [show (|fq| / Wq) * (‖ξq‖ * ‖Vq‖) = (‖ξq‖ / Wq) * (|fq| * ‖Vq‖) by ring]
    exact mul_le_of_le_one_left (by positivity) hξ_le_W
  have hI9 : masterTerm9 I u (fun s ↦ Real.log (1 + s)) κ q ≤ 2 * ((n : ℝ) - 1) * κ ^ 2 := by
    rw [masterTerm9_apply, show Module.finrank ℝ E = n from rfl, mul_assoc _ zq, hdf_ratio,
      show 2 * ((n : ℝ) - 1) * κ ^ 2 * (zq * (1 / (Wq ^ 2 * Lq))) =
        (2 * ((n : ℝ) - 1) * κ ^ 2) * (zq / (Wq ^ 2 * Lq)) by ring]
    exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg two_pos.le
      (sub_nonneg.mpr (by exact_mod_cast hn1))) (sq_nonneg κ)) hzWL_le1
  have hlhs_coerc : (m₂ / (n : ℝ)) * Lq ^ (2 * θ - 1) ≤ (1 / (n : ℝ)) * (fq ^ 2 / Lq) -
      (m₁ / (n : ℝ)) * Wq ^ 2 * ‖verticalGradient I f q ξq‖ ^ 2 := by
    rw [show (1 / (n : ℝ)) * (fq ^ 2 / Lq) -
        (m₁ / (n : ℝ)) * Wq ^ 2 * ‖verticalGradient I f q ξq‖ ^ 2 =
        (fq ^ 2 - m₁ * (1 + zq) * Lq * ‖verticalGradient I f q ξq‖ ^ 2) / ((n : ℝ) * Lq) by
      rw [hW2_eq]; field_simp [hn_pos.ne', hL_pos.ne'], Real.rpow_sub_one hL_pos.ne' (2 * θ),
      show (m₂ / (n : ℝ)) * (Lq ^ (2 * θ) / Lq) = (m₂ * Lq ^ (2 * θ)) / ((n : ℝ) * Lq) by ring]
    exact div_le_div_of_nonneg_right hA2_1 (by positivity)
  set Λ₀ := geomAnalyticScale n R₀ μ κ σh
  have hΛ₀_pos := geomAnalyticScale_pos (κ := κ) (σh := σh) hn hR₀ hμ
  have hV_norm_le : ‖Vq‖ ≤ 2 * α * Λ₀ ^ (1 / (2 : ℝ)) * Φq ^ (-(1 / α)) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    refine (hgrad_est.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (cutoffScale_le_geomAnalyticScale hn1 R₀ μ κ σh) (cutoffGradConst_nonneg α))
      (by positivity))).trans_eq ?_
    rw [cutoffGradConst_apply, mul_pow, mul_pow, ← Real.rpow_natCast (Λ₀ ^ _),
      ← Real.rpow_natCast (Φq ^ _), Nat.cast_ofNat, ← Real.rpow_mul hΛ₀_pos.le,
      ← Real.rpow_mul hΦ_pos.le, show (1 / (2 : ℝ)) * 2 = 1 by norm_num, Real.rpow_one,
      show -(1 / α) * 2 = -(2 / α) by ring]; ring
  set A₁ := (1 + (n : ℝ) / (4 * m₁)) * cutoffGradConst α + 2 + 2 * cutoffOpConst n α
  set A₂ := 2 * α * m₃
  rw [masterTerm10_apply, show Module.finrank ℝ E = n from rfl,
    show distanceCutoff p R₀ α q = Φq from rfl] at hmaster
  have hsum : (m₂ / (n : ℝ)) * Lq ^ (2 * θ - 1) ≤
      A₁ * Λ₀ * Φq ^ (-(2 / α)) + A₂ * Lq ^ θ * Λ₀ ^ (1 / (2 : ℝ)) * Φq ^ (-(1 / α)) := by
    have hcoeff : (2 / (n : ℝ) - 1 / (n : ℝ)) * (fq ^ 2 / Lq) = (1 / (n : ℝ)) * (fq ^ 2 / Lq) := by
      field_simp [hn_pos.ne']; ring
    have h1 : (m₂ / (n : ℝ)) * Lq ^ (2 * θ - 1) ≤ ((1 + (n : ℝ) / (4 * m₁)) * ‖Vq‖ ^ 2 +
        2 * (((n : ℝ) - 1) * κ ^ 2 + (n : ℝ) * σh ^ 2) +
        2 * cutoffOpConst n α * cutoffScale R₀ μ * Φq ^ (-(2 / α))) + m₃ * Lq ^ θ * ‖Vq‖ := by
      linarith only [hmaster, hI1, hI2, hI3, hI4, hI5, hI6, hI7, hI8, hI9, hlhs_coerc, hcoeff,
        show 0 ≤ (n : ℝ) * σh ^ 2 by positivity]
    exact h1.trans (add_le_add (absorb_into_geomAnalyticScale hn1 hR₀ hα hμ (by positivity) hΦ_pos
      hΦ_le1 hgrad_est) ((mul_le_mul_of_nonneg_left hV_norm_le (by positivity)).trans_eq
        (by dsimp only [A₂]; ring)))
  simp only [bernsteinTest_apply, one_mul, distanceCutoff_self, mul_one] at hΨ_le
  exact hΨ_le.trans
    (part_ii_of_sum hn hθ hm₁ hm₂ hm₃ rfl rfl rfl hΛ₀_pos hL_pos hΦ_pos hΦ_le1 hsum)

/-- Oscillation-free squared gradient estimate in the super-logarithmic (`θ > 1`) regime:
`‖∇u(p)‖² ≤ C max(exp(C Λ^{1 / (2(θ - 1))}) - 1, Λ^{1 / (2θ - 1)})`. -/
theorem gradNormSq_le_part_ii (hn : 2 ≤ Module.finrank ℝ E) {u : M → ℝ}
    {f : TangentBundle I M → ℝ} {p : M} {R μ κ σh m₁ m₂ m₃ θ : ℝ} (hR : 0 < R) (hμ : 0 ≤ μ)
    (hcomp : DistanceHessianComparison I p R μ) (hric : ∀ x ∈ ball p R, ∀ X : TangentSpace I x,
      -(((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 * ‖X‖ ^ 2) ≤
        (leviCivitaConnection I M).ricciTensor x X X)
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hfh : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      -σh * ‖ξ‖ * |f (TotalSpace.mk' E x ξ)| ≤ inner ℝ (horizontalGradient I f x ξ) ξ)
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hsol : ∀ x ∈ nonvanishingGradSet I u (ball p R),
      divergence I (meanCurvatureFlux I u) x = f (TotalSpace.mk' E x (mgradient I u x)))
    (hθ : 1 < θ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃)
    (hA2 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      m₂ * Real.log (1 + ‖ξ‖ ^ 2) ^ (2 * θ) ≤ f (TotalSpace.mk' E x ξ) ^ 2 -
        m₁ * (1 + ‖ξ‖ ^ 2) * Real.log (1 + ‖ξ‖ ^ 2) * ‖verticalGradient I f x ξ‖ ^ 2 ∧
      |f (TotalSpace.mk' E x ξ)| ≤ m₃ * Real.log (1 + ‖ξ‖ ^ 2) ^ θ) :
    gradNormSq I u p ≤ gradConstMainII (Module.finrank ℝ E) m₁ m₂ m₃ θ *
      max (Real.exp (gradConstMainII (Module.finrank ℝ E) m₁ m₂ m₃ θ *
            geomAnalyticScale (Module.finrank ℝ E) R μ κ σh ^ (1 / (2 * (θ - 1)))) - 1)
        (geomAnalyticScale (Module.finrank ℝ E) R μ κ σh ^ (1 / (2 * θ - 1))) := by
  have hlog_est := log_one_add_gradNormSq_le_part_ii hn hR hμ hcomp hric hf hfh hu1 hu3 hsol
    hθ hm₁ hm₂ hm₃ hA2
  set n := Module.finrank ℝ E; set C₀ := logConstMainII n m₁ m₂ m₃ θ
  set C := gradConstMainII n m₁ m₂ m₃ θ; set Λ := geomAnalyticScale n R μ κ σh
  have hC₀_pos := logConstMainII_pos (m₁ := m₁) hn hm₂ hm₃ θ
  have hC_ge1 : 1 ≤ C := le_max_left _ _; have hC_ge_exp : C₀ * Real.exp C₀ ≤ C := le_max_right _ _
  have hC₀_le_C := (le_mul_of_one_le_right hC₀_pos.le (Real.one_le_exp hC₀_pos.le)).trans hC_ge_exp
  have hΛ_pos := geomAnalyticScale_pos (κ := κ) (σh := σh) hn hR hμ
  have hexp_le : 1 / (2 * θ - 1) ≤ 1 / (2 * (θ - 1)) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have hzp_eq : gradNormSq I u p = Real.exp (Real.log (1 + gradNormSq I u p)) - 1 := by
    rw [Real.exp_log (by linarith [gradNormSq_nonneg (I := I) u p])]; ring
  by_cases hΛ1 : Λ ≤ 1
  · rw [max_eq_right (Real.rpow_le_rpow_of_exponent_ge hΛ_pos hΛ1 hexp_le)] at hlog_est
    set t := Λ ^ (1 / (2 * θ - 1)); have ht₀ : 0 ≤ t := Real.rpow_nonneg hΛ_pos.le _
    have ht₁ : t ≤ 1 := Real.rpow_le_one hΛ_pos.le hΛ1 (one_div_nonneg.mpr (by linarith))
    have h1 : gradNormSq I u p ≤ Real.exp (C₀ * t) - 1 := by
      rw [hzp_eq]; linarith [Real.exp_le_exp.mpr hlog_est]
    exact (h1.trans ((exp_mul_sub_one_le_mul_exp_mul hC₀_pos.le ht₀ ht₁).trans
      (mul_le_mul_of_nonneg_right hC_ge_exp ht₀))).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
  · push Not at hΛ1
    rw [max_eq_left (Real.rpow_le_rpow_of_exponent_le hΛ1.le hexp_le)] at hlog_est
    have h1 : gradNormSq I u p ≤ Real.exp (C * Λ ^ (1 / (2 * (θ - 1)))) - 1 := by
      rw [hzp_eq]
      linarith [Real.exp_le_exp.mpr (hlog_est.trans
        (mul_le_mul_of_nonneg_right hC₀_le_C (Real.rpow_nonneg hΛ_pos.le _)))]
    have hC_nn : 0 ≤ C := by linarith
    have hexp_nn : 0 ≤ Real.exp (C * Λ ^ (1 / (2 * (θ - 1)))) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hC_nn (Real.rpow_nonneg hΛ_pos.le _)))
    exact (h1.trans (le_mul_of_one_le_left hexp_nn hC_ge1)).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hC_nn)

/-- Weak-solution corollary of `gradNormSq_le_part_ii`. -/
theorem gradNormSq_le_part_ii_of_weak [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hn : 2 ≤ Module.finrank ℝ E) {u : M → ℝ} {f : TangentBundle I M → ℝ} {p : M}
    {R μ κ σh m₁ m₂ m₃ θ : ℝ} (hR : 0 < R) (hμ : 0 ≤ μ) (hcomp : DistanceHessianComparison I p R μ)
    (hric : ∀ x ∈ ball p R, ∀ X : TangentSpace I x,
      -(((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 * ‖X‖ ^ 2) ≤
        (leviCivitaConnection I M).ricciTensor x X X)
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hfh : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      -σh * ‖ξ‖ * |f (TotalSpace.mk' E x ξ)| ≤ inner ℝ (horizontalGradient I f x ξ) ξ)
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hweak : IsWeakMeanCurvatureSol I u f (ball p R)) (hθ : 1 < θ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hm₃ : 0 < m₃) (hA2 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      m₂ * Real.log (1 + ‖ξ‖ ^ 2) ^ (2 * θ) ≤ f (TotalSpace.mk' E x ξ) ^ 2 -
        m₁ * (1 + ‖ξ‖ ^ 2) * Real.log (1 + ‖ξ‖ ^ 2) * ‖verticalGradient I f x ξ‖ ^ 2 ∧
      |f (TotalSpace.mk' E x ξ)| ≤ m₃ * Real.log (1 + ‖ξ‖ ^ 2) ^ θ) :
    gradNormSq I u p ≤ gradConstMainII (Module.finrank ℝ E) m₁ m₂ m₃ θ *
      max (Real.exp (gradConstMainII (Module.finrank ℝ E) m₁ m₂ m₃ θ *
            geomAnalyticScale (Module.finrank ℝ E) R μ κ σh ^ (1 / (2 * (θ - 1)))) - 1)
        (geomAnalyticScale (Module.finrank ℝ E) R μ κ σh ^ (1 / (2 * θ - 1))) :=
  gradNormSq_le_part_ii hn hR hμ hcomp hric hf hfh hu1 hu3
    (divergence_meanCurvatureFlux_eq_of_isWeakMeanCurvatureSol_contMDiffOn
      isOpen_ball hu1 hu3 hf hweak) hθ hm₁ hm₂ hm₃ hA2

/-! ### 4. Prescribed log-modulus gradient estimate (Theorem 1.4(iii), Section 3.3) -/

omit [IsRiemannianManifold I M] [CompleteSpace M] in
/-- Horizontal rigidity on `TB_R(p) \ 0_M` under `|f(x, ξ)| = m₁ log^θ(1 + ‖ξ‖²)`. -/
theorem horizontalGradient_eq_zero_on_ball_of_part_iii
    {f : TangentBundle I M → ℝ} (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    {p : M} {R m₁ θ : ℝ} (hm₁ : 0 < m₁) (hA3 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x,
      ξ ≠ 0 → |f (TotalSpace.mk' E x ξ)| = m₁ * Real.log (1 + ‖ξ‖ ^ 2) ^ θ)
    {x : M} (hx : x ∈ ball p R) {ξ : TangentSpace I x} (hξ : ξ ≠ 0) :
    horizontalGradient I f x ξ = 0 :=
  horizontalGradient_eq_zero_of_abs_eq_log_rpow hf isOpen_ball hm₁ hA3 hx hξ

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] in
private lemma part_iii_I567_ge {u : M → ℝ} {q : M} {Vq : TangentSpace I q} {A B δ b : ℝ}
    (hA : 0 < A) (hb : 0 < b) (hs : 0 ≤ δ * (u q - B)) (hzq : 0 < gradNormSq I u q)
    (hgz : mgradient I (gradNormSq I u) q = (-gradNormSq I u q) •
      ((deriv (oscShiftProfile A B δ b) (u q) / oscShiftProfile A B δ b (u q)) •
        mgradient I u q + Vq)) :
    (b - 2) * (deriv (oscShiftProfile A B δ b) (u q) / oscShiftProfile A B δ b (u q)) ^ 2 *
        (gradNormSq I u q / areaFactor I u q ^ 2) - 2 * ‖Vq‖ ^ 2 ≤
      masterTerm5 I u (oscShiftProfile A B δ b) q +
        masterTerm6 I u id q + masterTerm7 I u id q := by
  set ξq := mgradient I u q; set zq := gradNormSq I u q; set Wq := areaFactor I u q
  set τ := deriv (oscShiftProfile A B δ b) (u q) / oscShiftProfile A B δ b (u q)
  set inner_uV := inner ℝ ξq Vq
  have hW : 0 < Wq := areaFactor_pos u q; have hW2 : Wq ^ 2 = 1 + zq := areaFactor_sq u q
  have hξ_sq : ‖ξq‖ ^ 2 = zq := (gradNormSq_def I u q).symm
  have hI5 : masterTerm5 I u (oscShiftProfile A B δ b) q = b * τ ^ 2 * (zq / Wq ^ 2) := by
    rw [masterTerm5_apply, deriv_deriv_oscShiftProfile_div_self_sub_sq hA hb hs]
  have hI6 : masterTerm6 I u id q = -((2 + zq) / (2 * Wq ^ 4)) *
      (τ ^ 2 * zq + 2 * τ * inner_uV + ‖Vq‖ ^ 2) := by
    rw [masterTerm6_apply, masterCoeffP_id hzq.ne' (by linarith), hgz, norm_neg_smul_sq hzq.le,
      norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hξ_sq, real_inner_smul_left,
      ← hW2]
    change -(2 + zq) / (2 * zq ^ 2 * (Wq ^ 2) ^ 2) *
      (zq ^ 2 * (τ ^ 2 * zq + 2 * (τ * inner_uV) + ‖Vq‖ ^ 2)) = _; field_simp [hzq.ne', hW.ne']
  have hI7 : masterTerm7 I u id q = (1 / Wq ^ 4) * (τ * zq + inner_uV) ^ 2 := by
    rw [masterTerm7_apply, masterCoeffQ_id hzq.ne' (by linarith), hgz, real_inner_smul_left,
      inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hξ_sq, real_inner_comm]
    change 1 / (zq ^ 2 * (1 + zq)) * ((-zq * (τ * zq + inner_uV)) ^ 2 / Wq ^ 2) = _
    rw [← hW2]; field_simp [hzq.ne', hW.ne']
  have hcs : |inner_uV| ≤ Real.sqrt zq * ‖Vq‖ := by
    rw [← hξ_sq, Real.sqrt_sq (norm_nonneg _)]; exact abs_real_inner_le_norm _ _
  have halg : b * τ ^ 2 * (zq / Wq ^ 2) - ((2 + zq) / (2 * Wq ^ 4)) *
      (τ ^ 2 * zq + 2 * τ * inner_uV + ‖Vq‖ ^ 2) + (1 / Wq ^ 4) * (τ * zq + inner_uV) ^ 2 =
      τ ^ 2 * (zq / Wq ^ 2) * (b + (zq - 2) / (2 * Wq ^ 2)) + τ * ((zq - 2) / Wq ^ 4) * inner_uV -
        ((2 + zq) / (2 * Wq ^ 4)) * ‖Vq‖ ^ 2 + inner_uV ^ 2 / Wq ^ 4 := by
    field_simp [hW.ne']; ring
  have hb1 : (b - 1) * (τ ^ 2 * (zq / Wq ^ 2)) ≤
      τ ^ 2 * (zq / Wq ^ 2) * (b + (zq - 2) / (2 * Wq ^ 2)) := by
    have hge : b - 1 ≤ b + (zq - 2) / (2 * Wq ^ 2) := by
      rw [hW2]; linarith [sub_two_div_two_one_add_ge_neg_one hzq.le]
    exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left hge (by positivity))
  have hcubic : |zq - 2| ≤ 2 * Wq ^ 3 := by
    rw [show Wq = Real.sqrt (1 + zq) by rw [← Real.sqrt_sq hW.le, hW2]]
    exact abs_sub_two_le_two_sqrt_one_add_pow_three hzq.le
  have hmixed : -(τ ^ 2 * (zq / Wq ^ 2) + ‖Vq‖ ^ 2) ≤ τ * ((zq - 2) / Wq ^ 4) * inner_uV := by
    have habs : |τ * ((zq - 2) / Wq ^ 4) * inner_uV| ≤ 2 * (|τ| * (Real.sqrt zq / Wq)) * ‖Vq‖ := by
      rw [abs_mul, abs_mul, abs_div (zq - 2) (Wq ^ 4), abs_of_pos (pow_pos hW 4)]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hcubic (pow_nonneg hW.le 4)) (abs_nonneg τ)) hcs
        (abs_nonneg _) (by positivity)).trans_eq ?_; field_simp [hW.ne']
    have hy := young_two_mul_le (a := |τ| * (Real.sqrt zq / Wq)) (b := ‖Vq‖) one_pos
    have hsq :
        1 * (|τ| * (Real.sqrt zq / Wq)) ^ 2 + ‖Vq‖ ^ 2 / 1 = τ ^ 2 * (zq / Wq ^ 2) + ‖Vq‖ ^ 2 := by
      rw [one_mul, div_one, mul_pow, sq_abs, div_pow (Real.sqrt zq) Wq, Real.sq_sqrt hzq.le]
    linarith only [neg_le_of_abs_le habs, hy, hsq]
  have hquart : ((2 + zq) / (2 * Wq ^ 4)) * ‖Vq‖ ^ 2 ≤ ‖Vq‖ ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) (by
      rw [show Wq ^ 4 = (Wq ^ 2) ^ 2 by ring, hW2]; exact two_add_div_two_one_add_sq_le_one hzq.le)
  linarith only [hI5, hI6, hI7, halg, hb1, hmixed, hquart,
    show 0 ≤ inner_uV ^ 2 / Wq ^ 4 by positivity]

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] in
private lemma part_iii_I2_ge {u : M → ℝ} {f : TangentBundle I M → ℝ} {q : M}
    {Vq : TangentSpace I q} {δ m₁ θ τ ε : ℝ} (hδ : δ = 1 ∨ δ = -1) (hm₁ : 0 < m₁) (hθ₀ : 0 < θ)
    (hε_pos : 0 < ε) (hzq : 0 < gradNormSq I u q) (hτ_sign : -δ * τ = |τ|)
    (hgrad_z' : mgradient I (gradNormSq I u) q = (-gradNormSq I u q) • (τ • mgradient I u q + Vq))
    (hvg : verticalGradient I f q (mgradient I u q) =
      (2 * δ * m₁ * θ * Real.log (1 + gradNormSq I u q) ^ (θ - 1) / areaFactor I u q ^ 2) •
        mgradient I u q) :
    2 * m₁ * θ * |τ| * (gradNormSq I u q / areaFactor I u q) *
        Real.log (1 + gradNormSq I u q) ^ (θ - 1) -
      ε * (areaFactor I u q ^ 2 / gradNormSq I u q) * Real.log (1 + gradNormSq I u q) ^ (2 * θ) -
      (m₁ ^ 2 * θ ^ 2 / ε) * ‖Vq‖ ^ 2 ≤ masterTerm2 I u f id q := by
  set ξq := mgradient I u q; set zq := gradNormSq I u q; set Wq := areaFactor I u q
  set Lq := Real.log (1 + zq)
  have hW_pos : 0 < Wq := areaFactor_pos u q; have hW2_eq : Wq ^ 2 = 1 + zq := areaFactor_sq u q
  have hξ_sq : ‖ξq‖ ^ 2 = zq := (gradNormSq_def I u q).symm
  have hL_pos : 0 < Lq := Real.log_pos (by linarith)
  rw [masterTerm2_apply, (hasDerivAt_id zq).deriv, id_eq, hgrad_z', hvg, real_inner_smul_left,
    real_inner_smul_right, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hξ_sq]
  change _ ≤
    (1 / zq) * Wq * (2 * δ * m₁ * θ * Lq ^ (θ - 1) / Wq ^ 2 * (-zq * (τ * zq + inner ℝ ξq Vq)))
  rw [show (1 / zq) * Wq *
        (2 * δ * m₁ * θ * Lq ^ (θ - 1) / Wq ^ 2 * (-zq * (τ * zq + inner ℝ ξq Vq))) =
      2 * m₁ * θ * (-δ * τ) * (zq / Wq) * Lq ^ (θ - 1) -
        (2 * δ * m₁ * θ * Lq ^ (θ - 1) / Wq) * inner ℝ ξq Vq by
      field_simp [hzq.ne', hW_pos.ne']; ring,
    hτ_sign]
  have hδ_abs : |2 * δ * m₁ * θ * Lq ^ (θ - 1)| = 2 * m₁ * θ * Lq ^ (θ - 1) := by
    rcases hδ with rfl | rfl <;> rw [abs_mul, abs_mul, abs_mul, abs_mul] <;>
      simp [abs_of_pos hm₁, abs_of_pos hθ₀, abs_of_pos (Real.rpow_pos_of_pos hL_pos _)]
  have hcs : (2 * δ * m₁ * θ * Lq ^ (θ - 1) / Wq) * inner ℝ ξq Vq ≤
      2 * (Lq ^ (θ - 1) * ‖ξq‖ / Wq) * (m₁ * θ * ‖Vq‖) := by
    have h :=
      inner_div_le_abs_div_mul_norm (a := 2 * δ * m₁ * θ * Lq ^ (θ - 1)) hW_pos (X := ξq) (Y := Vq)
    rw [hδ_abs] at h; exact h.trans_eq (by ring)
  have hy := young_two_mul_le (a := Lq ^ (θ - 1) * ‖ξq‖ / Wq) (b := m₁ * θ * ‖Vq‖) hε_pos
  have hsq1 : ε * (Lq ^ (θ - 1) * ‖ξq‖ / Wq) ^ 2 ≤ ε * (Wq ^ 2 / zq) * Lq ^ (2 * θ) := by
    have hL_sq : (Lq ^ (θ - 1)) ^ 2 = Lq ^ (2 * θ - 2) := by
      rw [← Real.rpow_natCast (Lq ^ _), Nat.cast_ofNat, ← Real.rpow_mul hL_pos.le]; congr 1; ring
    have hLHS : ε * (Lq ^ (θ - 1) * ‖ξq‖ / Wq) ^ 2 =
        ε * ((Wq ^ 2 / zq) * ((zq / Wq ^ 2) ^ 2 * Lq ^ (2 * θ - 2))) := by
      rw [div_pow, mul_pow, hL_sq, hξ_sq]; field_simp [hzq.ne', hW_pos.ne']
    have h1 : zq / Wq ^ 2 ≤ Lq := by rw [hW2_eq]; exact div_one_add_le_log_one_add hzq.le
    have h3 : (zq / Wq ^ 2) ^ 2 * Lq ^ (2 * θ - 2) ≤ Lq ^ (2 * θ) := by
      refine (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) h1 2) (by positivity)).trans_eq ?_
      rw [← Real.rpow_natCast Lq, Nat.cast_ofNat, ← Real.rpow_add hL_pos]; congr 1; ring
    rw [hLHS]; exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity))
      hε_pos.le).trans_eq (by ring)
  linarith only [hcs, hy, hsq1,
    show (m₁ * θ * ‖Vq‖) ^ 2 / ε = (m₁ ^ 2 * θ ^ 2 / ε) * ‖Vq‖ ^ 2 by ring]

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] in
private lemma part_iii_I4_ge {u : M → ℝ} {f : TangentBundle I M → ℝ} {T : ℝ → ℝ} {q : M}
    {δ m₁ θ ε : ℝ} (hδ : δ = 1 ∨ δ = -1) (hε_pos : 0 < ε) (hzq : 0 < gradNormSq I u q)
    (hτ_sign : -δ * (deriv T (u q) / T (u q)) = |deriv T (u q) / T (u q)|)
    (hfq : f (TotalSpace.mk' E q (mgradient I u q)) =
      δ * m₁ * Real.log (1 + gradNormSq I u q) ^ θ) :
    -ε * (areaFactor I u q ^ 2 / gradNormSq I u q) * Real.log (1 + gradNormSq I u q) ^ (2 * θ) -
      (m₁ ^ 2 / (4 * ε)) * (deriv T (u q) / T (u q)) ^ 2 *
        (gradNormSq I u q / areaFactor I u q ^ 2) ≤ masterTerm4 I u f T q := by
  set ξq := mgradient I u q; set zq := gradNormSq I u q; set Wq := areaFactor I u q
  set Lq := Real.log (1 + zq); set τ := deriv T (u q) / T (u q)
  have hW_pos : 0 < Wq := areaFactor_pos u q; have hW_ge1 : 1 ≤ Wq := one_le_areaFactor u q
  have hξ_sq : ‖ξq‖ ^ 2 = zq := (gradNormSq_def I u q).symm
  have hξ_pos : 0 < ‖ξq‖ := norm_pos_iff.mpr (gradNormSq_pos_iff.mp hzq)
  have hL_pos : 0 < Lq := Real.log_pos (by linarith)
  have hL_2θ : (Lq ^ θ) ^ 2 = Lq ^ (2 * θ) := by
    rw [← Real.rpow_natCast (Lq ^ θ), Nat.cast_ofNat, ← Real.rpow_mul hL_pos.le, mul_comm θ 2]
  rw [masterTerm4_apply]; change _ ≤ τ * (f (TotalSpace.mk' E q ξq) / Wq)
  rw [show τ * (f (TotalSpace.mk' E q ξq) / Wq) = -(m₁ * |τ| * Lq ^ θ / Wq) by
    rw [hfq, ← hτ_sign]; rcases hδ with rfl | rfl <;> ring]
  have hy := young_mul_le (a := (Wq / ‖ξq‖) * Lq ^ θ) (b := m₁ * |τ| * (‖ξq‖ / Wq ^ 2)) hε_pos
  have hp1 : ((Wq / ‖ξq‖) * Lq ^ θ) * (m₁ * |τ| * (‖ξq‖ / Wq ^ 2)) =
      m₁ * |τ| * Lq ^ θ / Wq := by field_simp [hξ_pos.ne', hW_pos.ne']
  have hp2 : ε * ((Wq / ‖ξq‖) * Lq ^ θ) ^ 2 = ε * (Wq ^ 2 / zq) * Lq ^ (2 * θ) := by
    rw [mul_pow, div_pow, hξ_sq, hL_2θ]; ring
  have hp3 :
      (m₁ * |τ| * (‖ξq‖ / Wq ^ 2)) ^ 2 / (4 * ε) ≤ (m₁ ^ 2 / (4 * ε)) * τ ^ 2 * (zq / Wq ^ 2) := by
    rw [mul_pow, mul_pow, sq_abs, div_pow ‖ξq‖ (Wq ^ 2), hξ_sq, ← pow_mul, show m₁ ^ 2 * τ ^ 2 *
      (zq / Wq ^ 4) / (4 * ε) = (m₁ ^ 2 / (4 * ε)) * τ ^ 2 * (zq / Wq ^ 4) by ring]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hzq.le (sq_pos_of_pos hW_pos) ?_)
      (by positivity)
    have hW2_ge1 : 1 ≤ Wq ^ 2 := one_le_pow₀ hW_ge1; nlinarith only [hW2_ge1]
  linarith only [hy, hp1, hp2, hp3]

/-- Real-valued interior gradient estimate under the prescribed log-modulus law
`|f(x, ξ)| = m₁ log^θ(1 + ‖ξ‖²)` (`0 < θ ≤ 1`) when `u '' B_R(p)` is bounded. -/
theorem norm_mgradient_le_part_iii (hn : 2 ≤ Module.finrank ℝ E) {u : M → ℝ}
    {f : TangentBundle I M → ℝ} {p : M} {R μ κ m₁ θ β : ℝ} (hR : 0 < R) (hμ : 0 ≤ μ)
    (hcomp : DistanceHessianComparison I p R μ) (hric : ∀ x ∈ ball p R, ∀ X : TangentSpace I x,
      -(((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 * ‖X‖ ^ 2) ≤
        (leviCivitaConnection I M).ricciTensor x X X)
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hsol : ∀ x ∈ nonvanishingGradSet I u (ball p R),
      divergence I (meanCurvatureFlux I u) x = f (TotalSpace.mk' E x (mgradient I u x)))
    (hbdd : Bornology.IsBounded (u '' ball p R))
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) (hm₁ : 0 < m₁) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hA3 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      |f (TotalSpace.mk' E x ξ)| = m₁ * Real.log (1 + ‖ξ‖ ^ 2) ^ θ) :
    ‖mgradient I u p‖ ≤
      max (gradConstMainIII₁ (Module.finrank ℝ E) m₁ θ β *
            ((oscillationOn u (ball p R) + 1) *
              geomAnalyticScale (Module.finrank ℝ E) R μ κ 0) ^ (1 / (2 * θ)))
        (gradConstMainIII₂ (Module.finrank ℝ E) m₁ θ β *
          ((oscillationOn u (ball p R) + 1) *
            geomAnalyticScale (Module.finrank ℝ E) R μ κ 0) ^ (1 / (1 - β))) := by
  set n : ℕ := Module.finrank ℝ E; set L : ℝ := oscillationOn u (ball p R)
  have hA_pos : 0 < L + 1 := by linarith [oscillationOn_nonneg hbdd]
  have hΛR_pos := geomAnalyticScale_pos (κ := κ) (σh := 0) hn hR hμ
  by_cases hzp0 : gradNormSq I u p = 0
  · rw [gradNormSq_eq_zero_iff.mp hzp0, norm_zero]
    exact le_trans (mul_nonneg (gradConstMainIII₁_pos n hm₁ hθ₀ β).le
      (Real.rpow_nonneg (mul_nonneg hA_pos.le hΛR_pos.le) _)) (le_max_left _ _)
  have hLΛR_ne : (L + 1) * geomAnalyticScale n R μ κ 0 ≠ 0 := (mul_pos hA_pos hΛR_pos).ne'
  have hlin_cont : ContinuousAt (fun Λ : ℝ ↦ (L + 1) * Λ) (geomAnalyticScale n R μ κ 0) :=
    continuousAt_const.mul continuousAt_id
  have hcontP : ContinuousAt
      (fun Λ : ℝ ↦ max (gradConstMainIII₁ n m₁ θ β * ((L + 1) * Λ) ^ (1 / (2 * θ)))
        (gradConstMainIII₂ n m₁ θ β * ((L + 1) * Λ) ^ (1 / (1 - β))))
      (geomAnalyticScale n R μ κ 0) :=
    (continuousAt_const.mul (((Real.contDiffAt_rpow_const_of_ne (n := 0)
      hLΛR_ne).continuousAt).comp hlin_cont)).max
      (continuousAt_const.mul (((Real.contDiffAt_rpow_const_of_ne (n := 0)
        hLΛR_ne).continuousAt).comp hlin_cont))
  refine le_of_forall_radius_lt hR hcontP fun R₀ ⟨hR₀, hR₀R⟩ ↦ ?_
  have hzp : 0 < gradNormSq I u p := lt_of_le_of_ne (gradNormSq_nonneg u p) (Ne.symm hzp0)
  have hn1 : 1 ≤ n := by omega
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_two hn
  have hS_sub : activeGradComponent I u p R₀ ⊆ nonvanishingGradSet I u (ball p R) :=
    (activeGradComponent_subset_nonvanishingGradSet u p R₀).trans fun y hy ↦
      mem_nonvanishingGradSet_iff.mpr ⟨ball_subset_ball hR₀R.le
        (mem_nonvanishingGradSet_iff.mp hy).1, (mem_nonvanishingGradSet_iff.mp hy).2⟩
  obtain ⟨δ, hδ, hsign⟩ := exists_sign_on_isPreconnected_of_abs_eq_log_rpow hf.continuousOn
    isOpen_ball hu1 hm₁ hA3 hS_sub ⟨p, mem_activeGradComponent_self hR₀ hzp⟩
    (isPreconnected_activeGradComponent u p R₀)
  let B : ℝ := if δ = 1 then sInf (u '' ball p R) else sSup (u '' ball p R)
  let b : ℝ := 3 + 3 * (n : ℝ) / 4; have hb_pos : 0 < b := by positivity
  let T : ℝ → ℝ := oscShiftProfile (L + 1) B δ b
  have hshift_bounds : ∀ x ∈ ball p R, 0 ≤ δ * (u x - B) ∧ δ * (u x - B) ≤ L + 1 := by
    intro x hx; rcases hδ with rfl | rfl
    · simp only [B, ↓reduceIte, one_mul]
      exact ⟨sub_nonneg.mpr (csInf_le hbdd.bddBelow ⟨x, hx, rfl⟩),
        (sub_sInf_le_oscillationOn hbdd hx).trans (by linarith)⟩
    · simp only [B, (by norm_num : (-1 : ℝ) ≠ 1), ↓reduceIte]
      rw [show (-1 : ℝ) * (u x - sSup (u '' ball p R)) = sSup (u '' ball p R) - u x by ring]
      exact ⟨sub_nonneg.mpr (le_csSup hbdd.bddAbove ⟨x, hx, rfl⟩),
        (sSup_sub_le_oscillationOn hbdd hx).trans (by linarith)⟩
  have hcb_sub : closedBall p R₀ ⊆ ball p R := closedBall_subset_ball hR₀R
  let α : ℝ := max 2 (max (2 / θ) (4 / (1 - β)))
  have hα : 0 < α := lt_of_lt_of_le two_pos (le_max_left _ _)
  obtain ⟨q, φLoc, hq, hΨ_le, hφ_eq, ⟨hφ_pos, hφ_le1⟩, hgrad_est, hgrad_z, hmaster⟩ :=
    exists_maximizer_satisfying_master_inequality hn1 hR₀ hR₀R hα hμ hcomp hric hf hu1 hu3
      (principalOp_of_classical_on_ball hu1 hu3 hsol) hzp
      ((continuousOn_oscShiftProfile hA_pos).mono fun _ ⟨x, hx, hux⟩ ↦
        hux ▸ (hshift_bounds x (hcb_sub hx)).1)
      (fun x hx ↦ oscShiftProfile_pos hA_pos (hshift_bounds x (hcb_sub hx)).1)
      (fun y hy ↦ contDiffAt_oscShiftProfile hA_pos (hshift_bounds y
        (ball_subset_ball hR₀R.le (activeGradComponent_subset_ball u p R₀ hy))).1)
      continuousOn_id rfl (fun _ hs ↦ hs)
      (fun s _ ↦ by rw [(hasDerivAt_id s).deriv]; exact one_pos) (fun _ _ ↦ contDiffAt_id)
  have hq_nvR : q ∈ nonvanishingGradSet I u (ball p R) := hS_sub hq
  have hq_ballR : q ∈ ball p R := (mem_nonvanishingGradSet_iff.mp hq_nvR).1
  have hzq := gradNormSq_pos_of_mem_activeGradComponent hq
  set ξq := mgradient I u q; have hξ_ne : ξq ≠ 0 := gradNormSq_pos_iff.mp hzq
  set zq := gradNormSq I u q; set Wq := areaFactor I u q; set Lq := Real.log (1 + zq)
  set fq := f (TotalSpace.mk' E q ξq); set τ := deriv T (u q) / T (u q)
  set Φq := distanceCutoff p R₀ α q; set Vq := (φLoc q)⁻¹ • mgradient I φLoc q
  have hL_pos : 0 < Lq := Real.log_pos (by linarith)
  have hΦ_pos : 0 < Φq := hφ_eq ▸ hφ_pos; have hΦ_le1 : Φq ≤ 1 := hφ_eq ▸ hφ_le1
  obtain ⟨huq₀, huq₁⟩ := hshift_bounds q hq_ballR
  have hfq : fq = δ * m₁ * Lq ^ θ := hsign q hq
  have hδ_sq : δ ^ 2 = 1 := by rcases hδ with rfl | rfl <;> norm_num
  have hL_2θ : (Lq ^ θ) ^ 2 = Lq ^ (2 * θ) := by
    rw [← Real.rpow_natCast (Lq ^ θ), Nat.cast_ofNat, ← Real.rpow_mul hL_pos.le, mul_comm θ 2]
  have hfq_sq : fq ^ 2 = m₁ ^ 2 * Lq ^ (2 * θ) := by
    rw [hfq, mul_pow, mul_pow, hδ_sq, one_mul, hL_2θ]
  have hτ_sign : -δ * τ = |τ| := neg_sign_mul_deriv_oscShiftProfile_div_self hA_pos hb_pos hδ huq₀
  have hτ_lb : (2 * b * (L + 1))⁻¹ ≤ |τ| :=
    inv_two_mul_le_abs_deriv_oscShiftProfile_div_self hA_pos hb_pos hδ huq₀ huq₁
  have hderiv_id : deriv (id : ℝ → ℝ) zq = 1 := (hasDerivAt_id zq).deriv
  have hgrad_z' : mgradient I (gradNormSq I u) q = (-zq) • (τ • ξq + Vq) := by
    simpa only [hderiv_id, id_eq, div_one] using hgrad_z
  set ε : ℝ := m₁ ^ 2 / (3 * (n : ℝ)); have hε_pos : 0 < ε := by positivity
  have hI1 : masterTerm1 I u f id q = 0 := by
    rw [masterTerm1_apply, horizontalGradient_eq_zero_on_ball_of_part_iii hf hm₁ hA3 hq_ballR hξ_ne,
      inner_zero_left, mul_zero]
  have hI2 := part_iii_I2_ge hδ hm₁ hθ₀ hε_pos hzq hτ_sign hgrad_z'
    (verticalGradient_comp_mgradient_of_eq_sign_log_rpow hf hm₁ hA3 hq_nvR hfq)
  have hI3 : masterTerm3 I u f id q = (2 * m₁ ^ 2 / (n : ℝ)) * (Wq ^ 2 / zq) * Lq ^ (2 * θ) := by
    rw [masterTerm3_apply, hderiv_id, id_eq]; change _ * Wq ^ 2 * fq ^ 2 = _; rw [hfq_sq]; ring
  have hI4 := part_iii_I4_ge hδ hε_pos hzq hτ_sign hfq
  have hI567 := part_iii_I567_ge hA_pos hb_pos huq₀ hzq hgrad_z'
  have hI8 : masterTerm8 I u f φLoc q ≤
      ε * (Wq ^ 2 / zq) * Lq ^ (2 * θ) + (m₁ ^ 2 / (4 * ε)) * ‖Vq‖ ^ 2 := by
    have h :=
      masterTerm8_id_le (u := u) (f := f) (φLoc := φLoc) (by positivity : 0 < ε / m₁ ^ 2) hzq
    have hfq_sq' : f (TotalSpace.mk' E q (mgradient I u q)) ^ 2 = m₁ ^ 2 * Lq ^ (2 * θ) := by
      simpa only [fq] using hfq_sq
    rwa [hfq_sq', show ε / m₁ ^ 2 * (Wq ^ 2 / zq) * (m₁ ^ 2 * Lq ^ (2 * θ)) =
        ε * (Wq ^ 2 / zq) * Lq ^ (2 * θ) by field_simp [hm₁.ne'],
      show 1 / (4 * (ε / m₁ ^ 2)) = m₁ ^ 2 / (4 * ε) by field_simp [hm₁.ne', hε_pos.ne']] at h
  have hI9 : masterTerm9 I u id κ q = 2 * ((n : ℝ) - 1) * κ ^ 2 := by
    rw [masterTerm9_apply, hderiv_id, id_eq, mul_assoc, mul_one_div_cancel hzq.ne', mul_one]
  set Λ₀ := geomAnalyticScale n R₀ μ κ 0
  have hΛ₀_pos := geomAnalyticScale_pos (κ := κ) (σh := 0) hn hR₀ hμ
  rw [masterTerm10_apply, show Module.finrank ℝ E = n from rfl,
    show distanceCutoff p R₀ α q = Φq from rfl] at hmaster
  have hkey : (zq / Real.sqrt (1 + zq)) * Lq ^ (θ - 1) ≤
      auxConstMainIII n m₁ θ β * ((L + 1) * Λ₀) * Φq ^ (-(2 / α)) := by
    rw [show Real.sqrt (1 + zq) = Wq from (areaFactor_def I u q).symm]
    have hW_pos : 0 < Wq := areaFactor_pos u q
    have hτ_step : (m₁ * θ / (b * (L + 1))) * ((zq / Wq) * Lq ^ (θ - 1)) ≤
        2 * m₁ * θ * |τ| * (zq / Wq) * Lq ^ (θ - 1) := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hτ_lb (by positivity : 0 ≤ 2 * m₁ * θ))
        (mul_nonneg (div_nonneg hzq.le hW_pos.le) (Real.rpow_nonneg hL_pos.le (θ - 1)))
      exact (le_of_eq (by field_simp [hb_pos.ne', hA_pos.ne'])).trans (hm.trans_eq (by ring))
    have hsum_all : 2 * m₁ * θ * |τ| * (zq / Wq) * Lq ^ (θ - 1) +
        (2 * m₁ ^ 2 / (n : ℝ) - ε - ε - ε) * ((Wq ^ 2 / zq) * Lq ^ (2 * θ)) +
        (b - 2 - m₁ ^ 2 / (4 * ε)) * (τ ^ 2 * (zq / Wq ^ 2)) ≤
        (2 + m₁ ^ 2 * θ ^ 2 / ε + m₁ ^ 2 / (4 * ε)) * ‖Vq‖ ^ 2 +
          2 * (((n : ℝ) - 1) * κ ^ 2 + (n : ℝ) * (0 : ℝ) ^ 2) +
          2 * cutoffOpConst n α * cutoffScale R₀ μ * Φq ^ (-(2 / α)) := by
      linarith only [hmaster, hI1, hI2, hI3, hI4, hI567, hI8, hI9]
    rw [show 2 * m₁ ^ 2 / (n : ℝ) - ε - ε - ε = m₁ ^ 2 / (n : ℝ) by
        dsimp only [ε]; field_simp [hn_pos.ne']; ring,
      show b - 2 - m₁ ^ 2 / (4 * ε) = 1 by
        dsimp only [b, ε]; field_simp [hm₁.ne', hn_pos.ne']; ring,
      show 2 + m₁ ^ 2 * θ ^ 2 / ε + m₁ ^ 2 / (4 * ε) = 2 + 3 * (n : ℝ) * θ ^ 2 + 3 * (n : ℝ) / 4 by
        dsimp only [ε]; field_simp [hm₁.ne', hn_pos.ne']] at hsum_all
    have hmain0 : (m₁ * θ / (b * (L + 1))) * ((zq / Wq) * Lq ^ (θ - 1)) ≤
        (2 + 3 * (n : ℝ) * θ ^ 2 + 3 * (n : ℝ) / 4) * ‖Vq‖ ^ 2 +
          2 * (((n : ℝ) - 1) * κ ^ 2 + (n : ℝ) * (0 : ℝ) ^ 2) +
          2 * cutoffOpConst n α * cutoffScale R₀ μ * Φq ^ (-(2 / α)) := by
      linarith only [hτ_step, hsum_all,
        show 0 ≤ (m₁ ^ 2 / (n : ℝ)) * ((Wq ^ 2 / zq) * Lq ^ (2 * θ)) by positivity,
        show 0 ≤ 1 * (τ ^ 2 * (zq / Wq ^ 2)) by positivity]
    refine ((le_div_iff₀' (by positivity)).mpr (hmain0.trans (absorb_into_geomAnalyticScale hn1 hR₀
      hα hμ (by positivity) hΦ_pos hΦ_le1 hgrad_est))).trans_eq ?_
    rw [auxConstMainIII]; dsimp only [b, α]
    rw [show geomAnalyticScale n R₀ μ κ 0 = Λ₀ from rfl]
    field_simp [hm₁.ne', hθ₀.ne', hb_pos.ne', hA_pos.ne']
  have hzp_from_zq : ‖mgradient I u p‖ ^ 2 ≤ 2 ^ (1 / b) * (zq * Φq) := by
    rw [← gradNormSq_def]
    have hp_b := hshift_bounds p (mem_ball_self (hR₀.trans hR₀R))
    have hT_p : 0 < T (u p) := oscShiftProfile_pos hA_pos hp_b.1
    have hT_ratio := oscShiftProfile_div_le_two_rpow hA_pos hb_pos huq₀ hp_b.1 hp_b.2
    simp only [bernsteinTest_apply, id_eq, distanceCutoff_self, mul_one] at hΨ_le
    change T (u p) * gradNormSq I u p ≤ T (u q) * zq * Φq at hΨ_le
    exact ((le_div_iff₀' hT_p).mpr (by linarith only [hΨ_le])).trans
      ((by ring : (T (u q) * zq * Φq) / T (u p) = (T (u q) / T (u p)) * (zq * Φq)).trans_le
        (mul_le_mul_of_nonneg_right hT_ratio (by positivity)))
  exact part_iii_of_key_bound hm₁ hθ₀ hθ₁ hβ₀ hβ₁ hA_pos.le hΛ₀_pos.le rfl rfl hzq hΦ_pos hΦ_le1
    (norm_nonneg _) hzp_from_zq hkey

/-- Weak-solution corollary of `norm_mgradient_le_part_iii`. -/
theorem norm_mgradient_le_part_iii_of_weak [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hn : 2 ≤ Module.finrank ℝ E) {u : M → ℝ} {f : TangentBundle I M → ℝ} {p : M}
    {R μ κ m₁ θ β : ℝ} (hR : 0 < R) (hμ : 0 ≤ μ) (hcomp : DistanceHessianComparison I p R μ)
    (hric : ∀ x ∈ ball p R, ∀ X : TangentSpace I x,
      -(((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 * ‖X‖ ^ 2) ≤
        (leviCivitaConnection I M).ricciTensor x X X)
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hweak : IsWeakMeanCurvatureSol I u f (ball p R)) (hbdd : Bornology.IsBounded (u '' ball p R))
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) (hm₁ : 0 < m₁) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hA3 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      |f (TotalSpace.mk' E x ξ)| = m₁ * Real.log (1 + ‖ξ‖ ^ 2) ^ θ) :
    ‖mgradient I u p‖ ≤
      max (gradConstMainIII₁ (Module.finrank ℝ E) m₁ θ β *
            ((oscillationOn u (ball p R) + 1) *
              geomAnalyticScale (Module.finrank ℝ E) R μ κ 0) ^ (1 / (2 * θ)))
        (gradConstMainIII₂ (Module.finrank ℝ E) m₁ θ β *
          ((oscillationOn u (ball p R) + 1) *
            geomAnalyticScale (Module.finrank ℝ E) R μ κ 0) ^ (1 / (1 - β))) :=
  norm_mgradient_le_part_iii hn hR hμ hcomp hric hf hu1 hu3
    (divergence_meanCurvatureFlux_eq_of_isWeakMeanCurvatureSol_contMDiffOn
      isOpen_ball hu1 hu3 hf hweak) hbdd hθ₀ hθ₁ hm₁ hβ₀ hβ₁ hA3

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] in
private lemma ofReal_part_iii_branch {u : M → ℝ} {p : M} {R μ κ : ℝ} {n : ℕ} {C γ : ℝ}
    (hbdd : Bornology.IsBounded (u '' ball p R)) (hC : 0 ≤ C)
    (hΛ : 0 ≤ geomAnalyticScale n R μ κ 0) (hγ : 0 ≤ γ) :
    ENNReal.ofReal (C * ((oscillationOn u (ball p R) + 1) * geomAnalyticScale n R μ κ 0) ^ γ) =
      ENNReal.ofReal C * ((eoscillationOn u (ball p R) + 1) *
        ENNReal.ofReal (geomAnalyticScale n R μ κ 0)) ^ γ := by
  have hL := oscillationOn_nonneg hbdd; have hL1 : 0 ≤ oscillationOn u (ball p R) + 1 := by linarith
  rw [ENNReal.ofReal_mul hC, ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hL1 hΛ) hγ,
    ENNReal.ofReal_mul hL1, ENNReal.ofReal_add hL zero_le_one, ENNReal.ofReal_one,
    eoscillationOn_eq_ofReal_oscillationOn hbdd]

/-- Unconditional `ℝ≥0∞` interior gradient estimate under `|f(x, ξ)| = m₁ log^θ(1 + ‖ξ‖²)`
(`0 < θ ≤ 1`), expressed in terms of `eoscillationOn u (ball p R)` with no boundedness
assumption on `u`. -/
theorem enorm_mgradient_le_part_iii (hn : 2 ≤ Module.finrank ℝ E) {u : M → ℝ}
    {f : TangentBundle I M → ℝ} {p : M} {R μ κ m₁ θ β : ℝ} (hR : 0 < R) (hμ : 0 ≤ μ)
    (hcomp : DistanceHessianComparison I p R μ) (hric : ∀ x ∈ ball p R, ∀ X : TangentSpace I x,
      -(((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 * ‖X‖ ^ 2) ≤
        (leviCivitaConnection I M).ricciTensor x X X)
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hsol : ∀ x ∈ nonvanishingGradSet I u (ball p R),
      divergence I (meanCurvatureFlux I u) x = f (TotalSpace.mk' E x (mgradient I u x)))
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) (hm₁ : 0 < m₁) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hA3 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      |f (TotalSpace.mk' E x ξ)| = m₁ * Real.log (1 + ‖ξ‖ ^ 2) ^ θ) :
    ‖mgradient I u p‖ₑ ≤
      max (ENNReal.ofReal (gradConstMainIII₁ (Module.finrank ℝ E) m₁ θ β) *
            ((eoscillationOn u (ball p R) + 1) *
              ENNReal.ofReal (geomAnalyticScale (Module.finrank ℝ E) R μ κ 0)) ^ (1 / (2 * θ)))
        (ENNReal.ofReal (gradConstMainIII₂ (Module.finrank ℝ E) m₁ θ β) *
          ((eoscillationOn u (ball p R) + 1) *
            ENNReal.ofReal (geomAnalyticScale (Module.finrank ℝ E) R μ κ 0)) ^ (1 / (1 - β))) := by
  set n := Module.finrank ℝ E; have hΛ_pos := geomAnalyticScale_pos (κ := κ) (σh := 0) hn hR hμ
  have hC₁_pos := gradConstMainIII₁_pos n hm₁ hθ₀ β
  have hC₂_pos := gradConstMainIII₂_pos n hm₁ hθ₀ hβ₀
  by_cases heosc : eoscillationOn u (ball p R) = ⊤
  · rw [heosc, top_add, ENNReal.top_mul (ENNReal.ofReal_pos.mpr hΛ_pos).ne',
      ENNReal.top_rpow_of_pos (by positivity : 0 < 1 / (2 * θ)),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC₁_pos).ne']
    exact le_trans le_top (le_max_left _ _)
  · have hbdd := isBounded_image_of_eoscillationOn_ne_top heosc
    have hreal := norm_mgradient_le_part_iii hn hR hμ hcomp hric hf hu1 hu3 hsol hbdd
      hθ₀ hθ₁ hm₁ hβ₀ hβ₁ hA3
    rw [← ofReal_norm (mgradient I u p),
      ← ofReal_part_iii_branch hbdd hC₁_pos.le hΛ_pos.le (by positivity),
      ← ofReal_part_iii_branch hbdd hC₂_pos.le hΛ_pos.le (by positivity), ← ENNReal.ofReal_max]
    exact ENNReal.ofReal_le_ofReal hreal

/-- Weak-solution corollary of `enorm_mgradient_le_part_iii`. -/
theorem enorm_mgradient_le_part_iii_of_weak [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hn : 2 ≤ Module.finrank ℝ E) {u : M → ℝ} {f : TangentBundle I M → ℝ} {p : M}
    {R μ κ m₁ θ β : ℝ} (hR : 0 < R) (hμ : 0 ≤ μ) (hcomp : DistanceHessianComparison I p R μ)
    (hric : ∀ x ∈ ball p R, ∀ X : TangentSpace I x,
      -(((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2 * ‖X‖ ^ 2) ≤
        (leviCivitaConnection I M).ricciTensor x X X)
    (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u (ball p R))
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u (ball p R)))
    (hweak : IsWeakMeanCurvatureSol I u f (ball p R)) (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hm₁ : 0 < m₁) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hA3 : ∀ x ∈ ball p R, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      |f (TotalSpace.mk' E x ξ)| = m₁ * Real.log (1 + ‖ξ‖ ^ 2) ^ θ) :
    ‖mgradient I u p‖ₑ ≤
      max (ENNReal.ofReal (gradConstMainIII₁ (Module.finrank ℝ E) m₁ θ β) *
            ((eoscillationOn u (ball p R) + 1) *
              ENNReal.ofReal (geomAnalyticScale (Module.finrank ℝ E) R μ κ 0)) ^ (1 / (2 * θ)))
        (ENNReal.ofReal (gradConstMainIII₂ (Module.finrank ℝ E) m₁ θ β) *
          ((eoscillationOn u (ball p R) + 1) *
            ENNReal.ofReal (geomAnalyticScale (Module.finrank ℝ E) R μ κ 0)) ^ (1 / (1 - β))) :=
  enorm_mgradient_le_part_iii hn hR hμ hcomp hric hf hu1 hu3
    (divergence_meanCurvatureFlux_eq_of_isWeakMeanCurvatureSol_contMDiffOn
      isOpen_ball hu1 hu3 hf hweak) hθ₀ hθ₁ hm₁ hβ₀ hβ₁ hA3

end MainTheoremPoly

end Papers.arxiv_2610_24745
