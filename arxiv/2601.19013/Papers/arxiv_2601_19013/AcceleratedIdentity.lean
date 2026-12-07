module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zeyi Xu and Long Chen, "Adaptive Accelerated Gradient Descent Methods for Convex Optimization",
arXiv:2601.19013v2 (2026-02-08), https://arxiv.org/abs/2601.19013. Original paper copyright (c) 2026
Zeyi Xu and Long Chen, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Lyapunov Identities for Smooth and Composite Adaptive Accelerated Gradient Methods

Continuous-time and discrete-time Lyapunov identities and composite subgradient Lyapunov
inequalities for Hessian-based Nesterov accelerated gradient (HNAG) dynamics and their
implicit-explicit (IMEX) discretizations on arbitrary real inner product spaces, together with
their Hilbert-space proximal operator instantiation.

## Main declarations

- **HNAG Lyapunov function and continuous-time identity**: `hnagLyapunov`,
  `hnagLyapunov_def`, `hnagLyapunov_apply`,
  `hnagLyapunov_mono_mu`, `hnagLyapunov_nonneg_of_isMin`,
  `hnagVectorField`, `hnagVectorField_def`,
  `hnagVectorField_apply`, `hnagLyapunovGrad`,
  `hnagLyapunovGrad_def`, `hnagLyapunovGrad_apply`,
  `hasFDerivAt_hnagLyapunov`, `hnag_continuous_lyapunov_identity`.
- **Discrete IMEX HNAG scheme and Lyapunov identity**: `hnagStepX`,
  `hnagStepX_def`, `hnagStepX_apply`, `hnagStepY`,
  `hnagStepY_def`, `hnagStepY_apply`, `hnagStepX_iff_imex`,
  `hnagStepY_iff_imex`, `hnag_discrete_lyapunov_identity`,
  `hnag_discrete_lyapunov_identity_sqrt`.
- **Statement discrepancy witness**: `lemma31_missing_two_counterexample`.
- **Composite continuous and discrete proximal-HNAG inequalities**:
  `compositeLyapunov`, `compositeLyapunov_def`,
  `compositeLyapunov_apply`, `compositeLyapunov_eq_smooth_add`,
  `compositeLyapunov_mono_mu`, `compositeLyapunov_nonneg_of_isMin`,
  `compositeVectorField`, `compositeVectorField_def`,
  `compositeVectorField_apply`, `composite_continuous_lyapunov_identity`,
  `composite_continuous_lyapunov_le`, `compositePreProx`,
  `compositePreProx_def`, `compositePreProx_apply`,
  `compositeStepY`, `compositeStepY_def`,
  `compositeStepY_apply`, `eq_compositePreProx_sub_iff`,
  `eq_compositePreProx_sub_iff_imex`, `compositeStepY_iff_imex`,
  `composite_discrete_lyapunov_identity`,
  `composite_discrete_lyapunov_subgrad_le`,
  `composite_discrete_lyapunov_le`,
  `composite_discrete_lyapunov_le_sqrt`, `compositeStepX`,
  `compositeStepX_def`, `compositeStepX_apply`,
  `compositeSubgrad`, `compositeSubgrad_def`,
  `compositeSubgrad_apply`, `compositeStepX_eq_sub_smul_subgrad`,
  `compositeSubgrad_mem_hilbertSubdiff`,
  `composite_proximal_lyapunov_subgrad_le`,
  `composite_proximal_lyapunov_le`,
  `composite_proximal_lyapunov_le_sqrt`.

## Source correspondence

Anchored to `arXiv:2601.19013v2` (`arXiv:2601.19013v2`, 2026-02-08):

- `section_HNAG.tex`: Eq. (15) (`hnagVectorField`, `hnagLyapunov`,
  `hnagLyapunovGrad`, `hasFDerivAt_hnagLyapunov`), Eq. (16) and
  Algorithm 1 (`hnagStepX`, `hnagStepY`, `hnagStepX_iff_imex`,
  `hnagStepY_iff_imex`), Lemma 3.1 (`lemma31_missing_two_counterexample`).
- `appendix_AGD_identity.tex`: Eq. (25) (`hnag_continuous_lyapunov_identity`),
  Lemma 4.3 (`hnag_discrete_lyapunov_identity`,
  `hnag_discrete_lyapunov_identity_sqrt`), Lemma 4.5
  (`compositeLyapunov`, `compositeVectorField`, `composite_continuous_lyapunov_identity`,
  `composite_continuous_lyapunov_le`), Eq. (28) and Lemma 4.6
  (`compositePreProx`, `compositeStepY`, `composite_discrete_lyapunov_identity`,
  `composite_discrete_lyapunov_subgrad_le`, `composite_discrete_lyapunov_le`,
  `composite_discrete_lyapunov_le_sqrt`), and Algorithm 3
  (`compositeStepX`, `compositeSubgrad`, `compositeSubgrad_mem_hilbertSubdiff`,
  `composite_proximal_lyapunov_subgrad_le`, `composite_proximal_lyapunov_le`,
  `composite_proximal_lyapunov_le_sqrt`).

## Formalization Notes

- **Factor on `D_f(x^*, x_{k+1})` in Lemma 3.1 vs. Lemma 4.3**:
  In `section_HNAG.tex`, term `(III)` writes
  `(\alpha_k \mu_k / 2) (\|x_{k+1} - x^*\|^2 - (1 / \mu_k) D_f(x^*, x_{k+1}) - ...)`, whereas
  `appendix_AGD_identity.tex` writes `- (2 / \mu_k) D_f(x^*, x_{k+1})`
  inside the same factor `(\alpha_k \mu_k / 2)`. Expanding `-(\alpha_k \mu_k / 2) (2 / \mu_k) =
  -\alpha_k` matches the derivation in `appendix_AGD_identity.tex` and makes `(2 / \mu_k) D_f`
  upper-bound `\|x_{k+1} - x^*\|^2` under `\mu_k`-strong convexity. We formalize
  Lemma 4.3 as `hnag_discrete_lyapunov_identity` and record a one-dimensional
  quadratic witness (`lemma31_missing_two_counterexample`) showing that omitting the factor of `2`
  produces a `1 / 16` discrepancy at `\alpha_k = L_k = \mu_k = 1` and `x_0 = y_0 = e_0`.
-/

public section

namespace Papers.arxiv_2601_19013

open Set Optimization
open scoped InnerProductSpace NNReal

/-! ### 1. HNAG Lyapunov function and continuous-time phase-space identity -/

section LyapunovFunction

variable {E : Type*} [NormedAddCommGroup E]

/-- The HNAG Lyapunov functional `ℰ(x, y; μ) = f x - f xStar + (μ / 2) * ‖y - xStar‖ ^ 2`. -/
noncomputable def hnagLyapunov (f : E → ℝ) (xStar : E) (μ : ℝ) (x y : E) : ℝ :=
  f x - f xStar + (μ / 2) * ‖y - xStar‖ ^ 2

theorem hnagLyapunov_def (f : E → ℝ) (xStar : E) (μ : ℝ) (x y : E) :
    hnagLyapunov f xStar μ x y = f x - f xStar + (μ / 2) * ‖y - xStar‖ ^ 2 := by rfl

@[simp, grind =] theorem hnagLyapunov_apply (f : E → ℝ) (xStar : E) (μ : ℝ) (x y : E) :
    hnagLyapunov f xStar μ x y = f x - f xStar + (μ / 2) * ‖y - xStar‖ ^ 2 := by rfl

/-- Monotonicity of `hnagLyapunov` with respect to the parameter `μ`. -/
theorem hnagLyapunov_mono_mu (f : E → ℝ) (xStar : E) {μ₁ μ₂ : ℝ} (hμ : μ₁ ≤ μ₂) (x y : E) :
    hnagLyapunov f xStar μ₁ x y ≤ hnagLyapunov f xStar μ₂ x y := by
  simp only [hnagLyapunov_apply]; nlinarith [sq_nonneg ‖y - xStar‖]

/-- Nonnegativity of `hnagLyapunov` when `0 ≤ μ` and `xStar` globally minimizes `f` on
`Set.univ`. -/
theorem hnagLyapunov_nonneg_of_isMin {f : E → ℝ} {xStar : E} {μ : ℝ} (hμ : 0 ≤ μ)
    (hmin : IsMinOn f univ xStar) (x y : E) : 0 ≤ hnagLyapunov f xStar μ x y := by
  simp only [hnagLyapunov_apply]
  have hfx : f xStar ≤ f x := hmin (mem_univ x)
  have hsq : 0 ≤ (μ / 2) * ‖y - xStar‖ ^ 2 := by positivity
  linarith

end LyapunovFunction

section ContinuousPhaseSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Continuous-time HNAG vector field `𝒢(z) = (y - x - β • g x, x - y - (1 / μ) • g x)` on the
`L²` product phase space `WithLp 2 (E × E)`. -/
noncomputable def hnagVectorField (β μ : ℝ) (g : E → E)
    (z : WithLp 2 (E × E)) : WithLp 2 (E × E) :=
  WithLp.toLp 2 (z.ofLp.2 - z.ofLp.1 - β • g z.ofLp.1, z.ofLp.1 - z.ofLp.2 - (1 / μ) • g z.ofLp.1)

theorem hnagVectorField_def (β μ : ℝ) (g : E → E) (z : WithLp 2 (E × E)) :
    hnagVectorField β μ g z = WithLp.toLp 2
      (z.ofLp.2 - z.ofLp.1 - β • g z.ofLp.1, z.ofLp.1 - z.ofLp.2 - (1 / μ) • g z.ofLp.1) := by rfl

@[simp, grind =] theorem hnagVectorField_apply (β μ : ℝ) (g : E → E) (z : WithLp 2 (E × E)) :
    hnagVectorField β μ g z = WithLp.toLp 2
      (z.ofLp.2 - z.ofLp.1 - β • g z.ofLp.1, z.ofLp.1 - z.ofLp.2 - (1 / μ) • g z.ofLp.1) := by rfl

/-- Phase-space Riesz gradient `∇ℰ(z; μ) = (g x, μ • (y - xStar))` of `hnagLyapunov` on
`WithLp 2 (E × E)`. -/
noncomputable def hnagLyapunovGrad (μ : ℝ) (g : E → E) (xStar : E)
    (z : WithLp 2 (E × E)) : WithLp 2 (E × E) :=
  WithLp.toLp 2 (g z.ofLp.1, μ • (z.ofLp.2 - xStar))

theorem hnagLyapunovGrad_def (μ : ℝ) (g : E → E) (xStar : E) (z : WithLp 2 (E × E)) :
    hnagLyapunovGrad μ g xStar z = WithLp.toLp 2 (g z.ofLp.1, μ • (z.ofLp.2 - xStar)) := by rfl

@[simp, grind =] theorem hnagLyapunovGrad_apply (μ : ℝ) (g : E → E) (xStar : E)
    (z : WithLp 2 (E × E)) :
    hnagLyapunovGrad μ g xStar z = WithLp.toLp 2 (g z.ofLp.1, μ • (z.ofLp.2 - xStar)) := by rfl

/-- Genuine Fréchet derivative of `w ↦ hnagLyapunov f xStar μ w.ofLp.1 w.ofLp.2` on
`WithLp 2 (E × E)` when `f` has Fréchet derivative `innerSL ℝ (g z.ofLp.1)` at `z.ofLp.1`. -/
theorem hasFDerivAt_hnagLyapunov {f : E → ℝ} {g : E → E} (xStar : E) (μ : ℝ)
    {z : WithLp 2 (E × E)} (hf : HasFDerivAt f (innerSL ℝ (g z.ofLp.1)) z.ofLp.1) :
    HasFDerivAt (fun w : WithLp 2 (E × E) ↦ hnagLyapunov f xStar μ w.ofLp.1 w.ofLp.2)
      (innerSL ℝ (hnagLyapunovGrad μ g xStar z)) z := by
  have hfst : HasFDerivAt (fun w : WithLp 2 (E × E) ↦ w.ofLp.1) (WithLp.fstL 2 ℝ E E) z :=
    (WithLp.fstL 2 ℝ E E).hasFDerivAt
  have hsnd : HasFDerivAt (fun w : WithLp 2 (E × E) ↦ w.ofLp.2 - xStar)
      (WithLp.sndL 2 ℝ E E) z := (WithLp.sndL 2 ℝ E E).hasFDerivAt.sub_const xStar
  have h1 := (hf.comp z hfst).sub_const (f xStar)
  have h2 := (HasFDerivAt.comp z (hasFDerivAt_half_norm_sq (z.ofLp.2 - xStar)) hsnd).const_mul μ
  have hsum : HasFDerivAt (fun w : WithLp 2 (E × E) ↦
      (f w.ofLp.1 - f xStar) + μ * ((1 / 2 : ℝ) * ‖w.ofLp.2 - xStar‖ ^ 2))
      ((innerSL ℝ (g z.ofLp.1)).comp (WithLp.fstL 2 ℝ E E) +
        μ • ((innerSL ℝ (z.ofLp.2 - xStar)).comp (WithLp.sndL 2 ℝ E E))) z := h1.add h2
  have hfun : (fun w : WithLp 2 (E × E) ↦
      (f w.ofLp.1 - f xStar) + μ * ((1 / 2 : ℝ) * ‖w.ofLp.2 - xStar‖ ^ 2)) =
      fun w : WithLp 2 (E × E) ↦ hnagLyapunov f xStar μ w.ofLp.1 w.ofLp.2 := by
    ext w; simp only [hnagLyapunov_apply]; ring
  rw [hfun] at hsum
  refine hsum.congr_fderiv ?_
  ext v
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
    hnagLyapunovGrad_apply, WithLp.prod_inner_apply, inner_smul_left, RCLike.conj_to_real,
    smul_eq_mul]
  rfl

private lemma continuous_lyapunov_inner_algebra (x y xStar s : E) (β μ : ℝ) (hμ : μ ≠ 0) :
    -(⟪s, y - x - β • s⟫_ℝ + ⟪μ • (y - xStar), x - y - (1 / μ) • s⟫_ℝ) =
      ⟪s, x - xStar⟫_ℝ + β * ‖s‖ ^ 2 + (μ / 2) * ‖y - xStar‖ ^ 2 +
        (μ / 2) * ‖y - x‖ ^ 2 - (μ / 2) * ‖x - xStar‖ ^ 2 := by
  set u : E := x - xStar
  set v : E := y - xStar
  have hyx : y - x = v - u := by dsimp only [u, v]; abel
  have hxy : x - y = u - v := by dsimp only [u, v]; abel
  rw [hyx, hxy, norm_sub_sq_real v u]
  simp only [inner_sub_right, real_inner_smul_right, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, real_inner_comm v s]
  field_simp [hμ]; ring

/-- Continuous-time HNAG Lyapunov identity on `WithLp 2 (E × E)`: for `μ ≠ 0` and `f` having
Fréchet derivative `innerSL ℝ (g z.ofLp.1)` at `z.ofLp.1`,
`-⟪∇ℰ(z), 𝒢(z)⟫ = ℰ(z) + β ‖g x‖² + (μ / 2) ‖y - x‖² + D_f(xStar, x) - (μ / 2) ‖x - xStar‖²`. -/
theorem hnag_continuous_lyapunov_identity {f : E → ℝ} {g : E → E} (xStar : E) (β : ℝ)
    {μ : ℝ} {z : WithLp 2 (E × E)} (hμ : μ ≠ 0)
    (hf : HasFDerivAt f (innerSL ℝ (g z.ofLp.1)) z.ofLp.1) :
    -⟪hnagLyapunovGrad μ g xStar z, hnagVectorField β μ g z⟫_ℝ =
      hnagLyapunov f xStar μ z.ofLp.1 z.ofLp.2 + β * ‖g z.ofLp.1‖ ^ 2 +
        (μ / 2) * ‖z.ofLp.2 - z.ofLp.1‖ ^ 2 + bregmanDivergence f xStar z.ofLp.1 -
        (μ / 2) * ‖z.ofLp.1 - xStar‖ ^ 2 := by
  have hinner := continuous_lyapunov_inner_algebra z.ofLp.1 z.ofLp.2 xStar (g z.ofLp.1) β μ hμ
  have hbreg : bregmanDivergence f xStar z.ofLp.1 =
      f xStar - f z.ofLp.1 + ⟪g z.ofLp.1, z.ofLp.1 - xStar⟫_ℝ := by
    rw [hf.bregmanDivergence_eq xStar, innerSL_apply_apply,
      show xStar - z.ofLp.1 = -(z.ofLp.1 - xStar) by abel, inner_neg_right]; ring
  simp only [hnagLyapunovGrad_apply, hnagVectorField_apply, WithLp.prod_inner_apply,
    hnagLyapunov_apply]
  linarith

end ContinuousPhaseSpace

/-! ### 2. Discrete IMEX HNAG scheme and discrete Lyapunov identity -/

section DiscreteSmoothHNAG

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Explicit `x`-update of the discrete IMEX HNAG scheme:
`x_{k+1} = (1 / (α + 1)) • x + (α / (α + 1)) • y - (1 / (L_k * (α + 1))) • g x`. -/
noncomputable def hnagStepX (α L_k : ℝ) (g : E → E) (x y : E) : E :=
  (1 / (α + 1)) • x + (α / (α + 1)) • y - (1 / (L_k * (α + 1))) • g x

theorem hnagStepX_def (α L_k : ℝ) (g : E → E) (x y : E) :
    hnagStepX α L_k g x y =
      (1 / (α + 1)) • x + (α / (α + 1)) • y - (1 / (L_k * (α + 1))) • g x := by rfl

@[simp, grind =] theorem hnagStepX_apply (α L_k : ℝ) (g : E → E) (x y : E) :
    hnagStepX α L_k g x y =
      (1 / (α + 1)) • x + (α / (α + 1)) • y - (1 / (L_k * (α + 1))) • g x := by rfl

/-- Explicit `y`-update of the discrete IMEX HNAG scheme:
`y_{k+1} = (α / (α + 1)) • xNext + (1 / (α + 1)) • y - (α / (μ_k * (α + 1))) • g xNext`. -/
noncomputable def hnagStepY (α μ_k : ℝ) (g : E → E) (xNext y : E) : E :=
  (α / (α + 1)) • xNext + (1 / (α + 1)) • y - (α / (μ_k * (α + 1))) • g xNext

theorem hnagStepY_def (α μ_k : ℝ) (g : E → E) (xNext y : E) :
    hnagStepY α μ_k g xNext y =
      (α / (α + 1)) • xNext + (1 / (α + 1)) • y - (α / (μ_k * (α + 1))) • g xNext := by rfl

@[simp, grind =] theorem hnagStepY_apply (α μ_k : ℝ) (g : E → E) (xNext y : E) :
    hnagStepY α μ_k g xNext y =
      (α / (α + 1)) • xNext + (1 / (α + 1)) • y - (α / (μ_k * (α + 1))) • g xNext := by rfl

private lemma step_eq_iff_imex_core {α c : ℝ} {u v w d : E} (hα : α + 1 ≠ 0) (hc : c ≠ 0) :
    w = (1 / (α + 1)) • u + (α / (α + 1)) • v - (1 / (c * (α + 1))) • d ↔
      w - u = α • (v - w) - (1 / c) • d := by
  have hcα : c * (α + 1) ≠ 0 := mul_ne_zero hc hα
  have h1 : (α + 1) * (1 / (α + 1)) = 1 := by field_simp [hα]
  have h2 : (α + 1) * (α / (α + 1)) = α := by field_simp [hα]
  have h3 : (α + 1) * (1 / (c * (α + 1))) = 1 / c := by field_simp [hα, hc, hcα]
  rw [← smul_right_inj hα, smul_sub, smul_add, smul_smul, smul_smul, smul_smul, h1, h2, h3,
    one_smul]
  exact ⟨fun h ↦ by calc w - u = (α + 1) • w - u - α • w := by module
    _ = u + α • v - (1 / c) • d - u - α • w := by rw [h]
    _ = α • (v - w) - (1 / c) • d := by module,
    fun h ↦ by calc (α + 1) • w = (w - u) + u + α • w := by module
      _ = (α • (v - w) - (1 / c) • d) + u + α • w := by rw [h]
      _ = u + α • v - (1 / c) • d := by module⟩

/-- Equivalence between `hnagStepX` and `xNext - x = α • (y - xNext) - (1 / L_k) • g x`. -/
theorem hnagStepX_iff_imex {α L_k : ℝ} {g : E → E} {x y xNext : E}
    (hα : α + 1 ≠ 0) (hL : L_k ≠ 0) :
    xNext = hnagStepX α L_k g x y ↔ xNext - x = α • (y - xNext) - (1 / L_k) • g x :=
  step_eq_iff_imex_core hα hL

private lemma stepY_eq_iff_imex_core {α μ_k : ℝ} {xNext y yNext s : E}
    (hα : α + 1 ≠ 0) (hμ : μ_k ≠ 0) :
    yNext = (α / (α + 1)) • xNext + (1 / (α + 1)) • y - (α / (μ_k * (α + 1))) • s ↔
      yNext - y = -(α / μ_k) • s + α • (xNext - yNext) := by
  have hμα : μ_k * (α + 1) ≠ 0 := mul_ne_zero hμ hα
  have h1 : (α + 1) * (α / (α + 1)) = α := by field_simp [hα]
  have h2 : (α + 1) * (1 / (α + 1)) = 1 := by field_simp [hα]
  have h3 : (α + 1) * (α / (μ_k * (α + 1))) = α / μ_k := by field_simp [hα, hμ, hμα]
  rw [← smul_right_inj hα, smul_sub, smul_add, smul_smul, smul_smul, smul_smul, h1, h2, h3,
    one_smul]
  exact ⟨fun h ↦ by calc yNext - y = (α + 1) • yNext - α • yNext - y := by module
    _ = α • xNext + y - (α / μ_k) • s - α • yNext - y := by rw [h]
    _ = -(α / μ_k) • s + α • (xNext - yNext) := by module,
    fun h ↦ by calc (α + 1) • yNext = (yNext - y) + y + α • yNext := by module
      _ = (-(α / μ_k) • s + α • (xNext - yNext)) + y + α • yNext := by rw [h]
      _ = α • xNext + y - (α / μ_k) • s := by module⟩

/-- Equivalence between `hnagStepY` and `yNext - y = -(α / μ_k) • g xNext + α • (xNext - yNext)`. -/
theorem hnagStepY_iff_imex {α μ_k : ℝ} {g : E → E} {xNext y yNext : E}
    (hα : α + 1 ≠ 0) (hμ : μ_k ≠ 0) :
    yNext = hnagStepY α μ_k g xNext y ↔
      yNext - y = -(α / μ_k) • g xNext + α • (xNext - yNext) :=
  stepY_eq_iff_imex_core hα hμ

private lemma imex_discrete_lyapunov_algebra
    {x y xNext yNext xStar ghx ghxNext qNext : E}
    {α L_k μ_k vx vxNext vxStar dStep dStar : ℝ} (hL : L_k ≠ 0) (hμ : μ_k ≠ 0)
    (hx_imex : xNext - x = α • (y - xNext) - (1 / L_k) • (ghx + qNext))
    (hy_imex : yNext - y = -(α / μ_k) • (ghxNext + qNext) + α • (xNext - yNext))
    (hv_step : vxNext - vx = ⟪ghxNext + qNext, xNext - x⟫_ℝ - dStep)
    (hv_star : vxStar - vxNext = -⟪ghxNext + qNext, xNext - xStar⟫_ℝ + dStar) :
    (1 + α) * (vxNext - vxStar + (μ_k / 2) * ‖yNext - xStar‖ ^ 2) -
        (vx - vxStar + (μ_k / 2) * ‖y - xStar‖ ^ 2) =
      (1 / 2) * (α ^ 2 / μ_k - 1 / L_k) * ‖ghxNext + qNext‖ ^ 2 +
        ((1 / (2 * L_k)) * ‖ghxNext - ghx‖ ^ 2 - dStep) +
        (-(1 / (2 * L_k)) * ‖ghx + qNext‖ ^ 2 + (α * μ_k / 2) * (‖xNext - xStar‖ ^ 2 -
          (2 / μ_k) * dStar - (1 + α) * ‖xNext - yNext‖ ^ 2)) := by
  set s : E := ghxNext + qNext
  have hy_quad : (μ_k / 2) * ‖yNext - xStar‖ ^ 2 - (μ_k / 2) * ‖y - xStar‖ ^ 2 =
      μ_k * ⟪yNext - xStar, yNext - y⟫_ℝ - (μ_k / 2) * ‖y - yNext‖ ^ 2 := by
    have hysub : y - xStar = (yNext - xStar) - (yNext - y) := by abel
    have hnorm := norm_sub_sq_real (yNext - xStar) (yNext - y)
    rw [← hysub, norm_sub_rev yNext y] at hnorm; rw [hnorm]; ring
  have hx_split : xNext - x =
      (α • (yNext - xNext) - (1 / L_k) • s) + α • (y - yNext) + (1 / L_k) • (ghxNext - ghx) := by
    rw [hx_imex]; dsimp only [s]; module
  have hinner_x : ⟪s, xNext - x⟫_ℝ = α * ⟪s, yNext - xNext⟫_ℝ - (1 / L_k) * ‖s‖ ^ 2 +
      α * ⟪s, y - yNext⟫_ℝ + (1 / L_k) * ⟪s, ghxNext - ghx⟫_ℝ := by
    simp only [hx_split, inner_add_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
  have hgrad_pol : 2 * ⟪s, ghxNext - ghx⟫_ℝ =
      ‖s‖ ^ 2 + ‖ghxNext - ghx‖ ^ 2 - ‖ghx + qNext‖ ^ 2 := by
    have hsub : s - (ghxNext - ghx) = ghx + qNext := by dsimp only [s]; abel
    have hnorm := norm_sub_sq_real s (ghxNext - ghx); rw [hsub] at hnorm; linarith
  have hy_complete : α * ⟪s, y - yNext⟫_ℝ - (μ_k / 2) * ‖y - yNext‖ ^ 2 =
      (α ^ 2 / (2 * μ_k)) * ‖s‖ ^ 2 - (α ^ 2 * μ_k / 2) * ‖xNext - yNext‖ ^ 2 := by
    have hvec : (α / μ_k) • s - (y - yNext) = α • (xNext - yNext) := by
      calc (α / μ_k) • s - (y - yNext) = (yNext - y) + (α / μ_k) • s := by abel
        _ = (-(α / μ_k) • s + α • (xNext - yNext)) + (α / μ_k) • s := by rw [hy_imex]
        _ = α • (xNext - yNext) := by module
    have hsq_eq : ‖(α / μ_k) • s - (y - yNext)‖ ^ 2 = ‖α • (xNext - yNext)‖ ^ 2 :=
      congrArg (· ^ 2) (congrArg norm hvec)
    rw [norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, inner_smul_left, RCLike.conj_to_real] at hsq_eq
    have hmul : (μ_k / 2) * ((α / μ_k) ^ 2 * ‖s‖ ^ 2 - 2 * ((α / μ_k) * ⟪s, y - yNext⟫_ℝ) +
        ‖y - yNext‖ ^ 2) = (μ_k / 2) * (α ^ 2 * ‖xNext - yNext‖ ^ 2) :=
      congrArg ((μ_k / 2) * ·) hsq_eq
    field_simp [hμ] at hmul ⊢; linarith
  have hy_inner : μ_k * ⟪yNext - xStar, yNext - y⟫_ℝ =
      -α * ⟪s, yNext - xStar⟫_ℝ + α * μ_k * ⟪yNext - xStar, xNext - yNext⟫_ℝ := by
    rw [hy_imex, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (yNext - xStar) s]; field_simp [hμ]
  have hs_diff : ⟪s, yNext - xNext⟫_ℝ - ⟪s, yNext - xStar⟫_ℝ = -⟪s, xNext - xStar⟫_ℝ := by
    rw [← inner_sub_right, show (yNext - xNext) - (yNext - xStar) = -(xNext - xStar) by abel,
      inner_neg_right]
  have hxstar_pol : 2 * ⟪yNext - xStar, xNext - yNext⟫_ℝ =
      ‖xNext - xStar‖ ^ 2 - ‖yNext - xStar‖ ^ 2 - ‖xNext - yNext‖ ^ 2 := by
    have hadd : (yNext - xStar) + (xNext - yNext) = xNext - xStar := by abel
    have hnorm := norm_add_sq_real (yNext - xStar) (xNext - yNext); rw [hadd] at hnorm; linarith
  have hgrad_div : (1 / L_k) * ⟪s, ghxNext - ghx⟫_ℝ = (1 / (2 * L_k)) * ‖s‖ ^ 2 +
      (1 / (2 * L_k)) * ‖ghxNext - ghx‖ ^ 2 - (1 / (2 * L_k)) * ‖ghx + qNext‖ ^ 2 := by
    have hmul : (1 / (2 * L_k)) * (2 * ⟪s, ghxNext - ghx⟫_ℝ) =
        (1 / (2 * L_k)) * (‖s‖ ^ 2 + ‖ghxNext - ghx‖ ^ 2 - ‖ghx + qNext‖ ^ 2) :=
      congrArg ((1 / (2 * L_k)) * ·) hgrad_pol
    field_simp [hL] at hmul ⊢; linarith
  have hd_factor : (α * μ_k / 2) * ((2 / μ_k) * dStar) = α * dStar := by field_simp [hμ]
  have hI_factor : -(1 / L_k) * ‖s‖ ^ 2 + (1 / (2 * L_k)) * ‖s‖ ^ 2 +
      (α ^ 2 / (2 * μ_k)) * ‖s‖ ^ 2 = (1 / 2) * (α ^ 2 / μ_k - 1 / L_k) * ‖s‖ ^ 2 := by
    field_simp [hL, hμ]; ring
  dsimp only [s] at hv_step hv_star hinner_x hy_complete hy_inner hs_diff hgrad_div hI_factor ⊢
  linear_combination hv_step + hy_quad + hinner_x + hgrad_div + hy_complete + hy_inner +
    α * hs_diff + (α * μ_k / 2) * hxstar_pol - α * hv_star + hd_factor + hI_factor

/-- Discrete IMEX HNAG Lyapunov identity: for `α + 1 ≠ 0`, `L_k ≠ 0`, `μ_k ≠ 0`,
`xNext = hnagStepX α L_k g x y`, `yNext = hnagStepY α μ_k g xNext y`, and `f` having Fréchet
derivative `innerSL ℝ (g xNext)` at `xNext`, the weighted Lyapunov difference decomposes into
terms `(I)`, `(II)`, and `(III)` with `-(2 / μ_k) * bregmanDivergence f xStar xNext`. -/
theorem hnag_discrete_lyapunov_identity {f : E → ℝ} {g : E → E} (xStar : E)
    {x y xNext yNext : E} {α L_k μ_k : ℝ} (hα : α + 1 ≠ 0) (hL : L_k ≠ 0) (hμ : μ_k ≠ 0)
    (hx : xNext = hnagStepX α L_k g x y) (hy : yNext = hnagStepY α μ_k g xNext y)
    (hf : HasFDerivAt f (innerSL ℝ (g xNext)) xNext) :
    (1 + α) * hnagLyapunov f xStar μ_k xNext yNext - hnagLyapunov f xStar μ_k x y =
      (1 / 2) * (α ^ 2 / μ_k - 1 / L_k) * ‖g xNext‖ ^ 2 +
        ((1 / (2 * L_k)) * ‖g xNext - g x‖ ^ 2 - bregmanDivergence f x xNext) +
        (-(1 / (2 * L_k)) * ‖g x‖ ^ 2 + (α * μ_k / 2) * (‖xNext - xStar‖ ^ 2 -
          (2 / μ_k) * bregmanDivergence f xStar xNext - (1 + α) * ‖xNext - yNext‖ ^ 2)) := by
  have hx_imex : xNext - x = α • (y - xNext) - (1 / L_k) • (g x + 0) := by
    rw [add_zero]; exact (hnagStepX_iff_imex hα hL).mp hx
  have hy_imex : yNext - y = -(α / μ_k) • (g xNext + 0) + α • (xNext - yNext) := by
    rw [add_zero]; exact (hnagStepY_iff_imex hα hμ).mp hy
  have hf_step : f xNext - f x = ⟪g xNext + 0, xNext - x⟫_ℝ - bregmanDivergence f x xNext := by
    rw [add_zero, hf.bregmanDivergence_eq x, innerSL_apply_apply,
      show x - xNext = -(xNext - x) by abel, inner_neg_right]; ring
  have hf_star : f xStar - f xNext =
      -⟪g xNext + 0, xNext - xStar⟫_ℝ + bregmanDivergence f xStar xNext := by
    rw [add_zero, hf.bregmanDivergence_eq xStar, innerSL_apply_apply,
      show xStar - xNext = -(xNext - xStar) by abel, inner_neg_right]; ring
  simpa only [hnagLyapunov_apply, add_zero] using
    imex_discrete_lyapunov_algebra hL hμ hx_imex hy_imex hf_step hf_star

/-- Specialization of `hnag_discrete_lyapunov_identity` to `α = Real.sqrt (μ_k / L_k)`
(`0 < L_k`, `0 < μ_k`), where term `(I)` vanishes identically. -/
theorem hnag_discrete_lyapunov_identity_sqrt {f : E → ℝ} {g : E → E} (xStar : E)
    {x y xNext yNext : E} {α L_k μ_k : ℝ}
    (hL : 0 < L_k) (hμ : 0 < μ_k) (hα : α = Real.sqrt (μ_k / L_k))
    (hx : xNext = hnagStepX α L_k g x y) (hy : yNext = hnagStepY α μ_k g xNext y)
    (hf : HasFDerivAt f (innerSL ℝ (g xNext)) xNext) :
    (1 + α) * hnagLyapunov f xStar μ_k xNext yNext - hnagLyapunov f xStar μ_k x y =
      ((1 / (2 * L_k)) * ‖g xNext - g x‖ ^ 2 - bregmanDivergence f x xNext) +
        (-(1 / (2 * L_k)) * ‖g x‖ ^ 2 + (α * μ_k / 2) * (‖xNext - xStar‖ ^ 2 -
          (2 / μ_k) * bregmanDivergence f xStar xNext - (1 + α) * ‖xNext - yNext‖ ^ 2)) := by
  have hα_pos : 0 < α := hα ▸ Real.sqrt_pos.mpr (div_pos hμ hL)
  have hid := hnag_discrete_lyapunov_identity xStar (by linarith) hL.ne' hμ.ne' hx hy hf
  have hI : α ^ 2 / μ_k - 1 / L_k = 0 := by
    rw [hα, Real.sq_sqrt (div_nonneg hμ.le hL.le)]; field_simp [hL.ne', hμ.ne']; ring
  rw [hI] at hid; linarith

end DiscreteSmoothHNAG

/-! ### 3. Counterexample witness for omitting the factor of `2` on `D_f(xStar, xNext)` -/

section ErratumCounterexample

/-- Concrete counterexample on `EuclideanSpace ℝ (Fin 1)` with `f x = (1 / 2) * ‖x‖ ^ 2`,
`g x = x`, `xStar = 0`, `α = L_k = μ_k = 1`, and `x₀ = y₀ = EuclideanSpace.single 0 1`:
`f` is `1`-strongly convex, `1`-smooth with gradient `g`, and minimized at `0`, while replacing
`-(2 / μ_k) * bregmanDivergence f xStar xNext` by `-(1 / μ_k) * bregmanDivergence f xStar xNext`
in the discrete Lyapunov identity creates a discrepancy of `1 / 16 ≠ 0`. -/
theorem lemma31_missing_two_counterexample :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2) * ‖x‖ ^ 2
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ x
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let y₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let xNext : EuclideanSpace ℝ (Fin 1) := hnagStepX 1 1 g x₀ y₀
    let yNext : EuclideanSpace ℝ (Fin 1) := hnagStepY 1 1 g xNext y₀
    let lhs : ℝ := (1 + 1) * hnagLyapunov f xStar 1 xNext yNext - hnagLyapunov f xStar 1 x₀ y₀
    let rhsMissingTwo : ℝ :=
      (1 / 2) * (1 ^ 2 / 1 - 1 / 1) * ‖g xNext‖ ^ 2 +
        ((1 / (2 * 1)) * ‖g xNext - g x₀‖ ^ 2 - bregmanDivergence f x₀ xNext) +
        (-(1 / (2 * 1)) * ‖g x₀‖ ^ 2 + (1 * 1 / 2) * (‖xNext - xStar‖ ^ 2 -
          (1 / 1) * bregmanDivergence f xStar xNext - (1 + 1) * ‖xNext - yNext‖ ^ 2))
    StrongConvexOn univ 1 f ∧ TauCeti.HasLipschitzGrad 1 f g ∧ IsMinOn f univ xStar ∧
      rhsMissingTwo - lhs = 1 / 16 ∧ lhs ≠ rhsMissingTwo := by
  intro f g xStar x₀ y₀ xNext yNext lhs rhsMissingTwo
  have hsc : StrongConvexOn univ 1 f := by
    rw [strongConvexOn_iff_tangent_le_of_hasFDerivWithinAt convex_univ
      (fun x _ ↦ (hasFDerivAt_half_norm_sq x).hasFDerivWithinAt)]
    intro x _ y _
    have hbreg := bregmanDivergence_half_norm_sq x y
    rw [(hasFDerivAt_half_norm_sq y).bregmanDivergence_eq] at hbreg; linarith
  have hsm : TauCeti.HasLipschitzGrad 1 f g := by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨zero_le_one, fun x ↦ hasFDerivAt_half_norm_sq x, fun x y ↦ ?_⟩
    dsimp only [g]; linarith
  have hmin : IsMinOn f univ xStar := isMinOn_univ_iff.mpr fun x ↦ by
    rw [show f xStar = 0 by simp [f, xStar]]; exact mul_nonneg (by norm_num) (sq_nonneg ‖x‖)
  have hxNext_eq : xNext = (1 / 2 : ℝ) • x₀ := by
    dsimp only [xNext, y₀, g]; rw [hnagStepX_apply]; norm_num; module
  have hnorm_x₀ : ‖x₀‖ = 1 := by dsimp only [x₀]; simp
  have hbreg_val : bregmanDivergence f xStar xNext = 1 / 8 := by
    dsimp only [f, xStar]
    rw [bregmanDivergence_half_norm_sq, zero_sub, norm_neg, hxNext_eq, norm_smul, hnorm_x₀,
      Real.norm_eq_abs]; norm_num
  have hid := hnag_discrete_lyapunov_identity xStar (f := f) (g := g) (x := x₀) (y := y₀)
    (xNext := xNext) (yNext := yNext) (α := 1) (L_k := 1) (μ_k := 1)
    (by norm_num) (by norm_num) (by norm_num) rfl rfl (hasFDerivAt_half_norm_sq xNext)
  have hdiff : rhsMissingTwo - lhs = 1 / 16 := by
    dsimp only [lhs, rhsMissingTwo]; linarith [hid, hbreg_val]
  exact ⟨hsc, hsm, hmin, hdiff, by linarith⟩

end ErratumCounterexample

/-! ### 4. Composite continuous-time and discrete proximal-HNAG Lyapunov inequalities -/

section CompositeLyapunov

variable {E : Type*} [NormedAddCommGroup E]

/-- Composite HNAG Lyapunov functional
`ℰ(x, y; μ) = (h x + g x) - (h xStar + g xStar) + (μ / 2) * ‖y - xStar‖ ^ 2`. -/
noncomputable def compositeLyapunov (h g : E → ℝ) (xStar : E) (μ : ℝ) (x y : E) : ℝ :=
  hnagLyapunov (fun z ↦ h z + g z) xStar μ x y

theorem compositeLyapunov_def (h g : E → ℝ) (xStar : E) (μ : ℝ) (x y : E) :
    compositeLyapunov h g xStar μ x y = hnagLyapunov (fun z ↦ h z + g z) xStar μ x y := by rfl

@[simp, grind =] theorem compositeLyapunov_apply (h g : E → ℝ) (xStar : E) (μ : ℝ) (x y : E) :
    compositeLyapunov h g xStar μ x y =
      h x + g x - (h xStar + g xStar) + (μ / 2) * ‖y - xStar‖ ^ 2 := by rfl

/-- Additive splitting of `compositeLyapunov` into `hnagLyapunov h xStar μ x y` and
`g x - g xStar`. -/
theorem compositeLyapunov_eq_smooth_add (h g : E → ℝ) (xStar : E) (μ : ℝ) (x y : E) :
    compositeLyapunov h g xStar μ x y = hnagLyapunov h xStar μ x y + (g x - g xStar) := by
  simp only [compositeLyapunov_apply, hnagLyapunov_apply]; ring

/-- Monotonicity of `compositeLyapunov` in the parameter `μ`. -/
theorem compositeLyapunov_mono_mu (h g : E → ℝ) (xStar : E) {μ₁ μ₂ : ℝ} (hμ : μ₁ ≤ μ₂)
    (x y : E) : compositeLyapunov h g xStar μ₁ x y ≤ compositeLyapunov h g xStar μ₂ x y :=
  hnagLyapunov_mono_mu (fun z ↦ h z + g z) xStar hμ x y

/-- Nonnegativity of `compositeLyapunov` when `0 ≤ μ` and `xStar` globally minimizes `h + g` on
`Set.univ`. -/
theorem compositeLyapunov_nonneg_of_isMin {h g : E → ℝ} {xStar : E} {μ : ℝ} (hμ : 0 ≤ μ)
    (hmin : IsMinOn (fun z ↦ h z + g z) univ xStar) (x y : E) :
    0 ≤ compositeLyapunov h g xStar μ x y :=
  hnagLyapunov_nonneg_of_isMin hμ hmin x y

end CompositeLyapunov

section CompositeContinuousAndSemiImplicit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Composite continuous-time HNAG vector field
`𝒢(z) = (y - x - β • (gh x + q), x - y - (1 / μ) • (gh x + q))` on `WithLp 2 (E × E)`. -/
noncomputable def compositeVectorField (β μ : ℝ) (gh : E → E) (q : E)
    (z : WithLp 2 (E × E)) : WithLp 2 (E × E) :=
  WithLp.toLp 2 (z.ofLp.2 - z.ofLp.1 - β • (gh z.ofLp.1 + q),
    z.ofLp.1 - z.ofLp.2 - (1 / μ) • (gh z.ofLp.1 + q))

theorem compositeVectorField_def (β μ : ℝ) (gh : E → E) (q : E) (z : WithLp 2 (E × E)) :
    compositeVectorField β μ gh q z = WithLp.toLp 2
      (z.ofLp.2 - z.ofLp.1 - β • (gh z.ofLp.1 + q),
        z.ofLp.1 - z.ofLp.2 - (1 / μ) • (gh z.ofLp.1 + q)) := by rfl

@[simp, grind =] theorem compositeVectorField_apply (β μ : ℝ) (gh : E → E) (q : E)
    (z : WithLp 2 (E × E)) : compositeVectorField β μ gh q z = WithLp.toLp 2
      (z.ofLp.2 - z.ofLp.1 - β • (gh z.ofLp.1 + q),
        z.ofLp.1 - z.ofLp.2 - (1 / μ) • (gh z.ofLp.1 + q)) := by rfl

/-- Exact continuous-time composite HNAG Lyapunov identity retaining
`subgradBregmanDiv g q xStar z.ofLp.1`. -/
theorem composite_continuous_lyapunov_identity (g : E → ℝ) {h : E → ℝ} {gh : E → E}
    (xStar q : E) (β : ℝ) {μ : ℝ} {z : WithLp 2 (E × E)} (hμ : μ ≠ 0)
    (hh : HasFDerivAt h (innerSL ℝ (gh z.ofLp.1)) z.ofLp.1) :
    -⟪hnagLyapunovGrad μ gh xStar z + WithLp.toLp 2 (q, 0),
        compositeVectorField β μ gh q z⟫_ℝ =
      compositeLyapunov h g xStar μ z.ofLp.1 z.ofLp.2 + β * ‖gh z.ofLp.1 + q‖ ^ 2 +
        (μ / 2) * ‖z.ofLp.2 - z.ofLp.1‖ ^ 2 + bregmanDivergence h xStar z.ofLp.1 +
        subgradBregmanDiv g q xStar z.ofLp.1 - (μ / 2) * ‖z.ofLp.1 - xStar‖ ^ 2 := by
  have hinner := continuous_lyapunov_inner_algebra z.ofLp.1 z.ofLp.2 xStar (gh z.ofLp.1 + q) β μ hμ
  have hbreg_h : bregmanDivergence h xStar z.ofLp.1 =
      h xStar - h z.ofLp.1 + ⟪gh z.ofLp.1, z.ofLp.1 - xStar⟫_ℝ := by
    rw [hh.bregmanDivergence_eq xStar, innerSL_apply_apply,
      show xStar - z.ofLp.1 = -(z.ofLp.1 - xStar) by abel, inner_neg_right]; ring
  have hbreg_g : subgradBregmanDiv g q xStar z.ofLp.1 =
      g xStar - g z.ofLp.1 + ⟪q, z.ofLp.1 - xStar⟫_ℝ := by
    rw [subgradBregmanDiv_def, show xStar - z.ofLp.1 = -(z.ofLp.1 - xStar) by abel,
      inner_neg_right]; ring
  have hpair : ⟪gh z.ofLp.1 + q, z.ofLp.1 - xStar⟫_ℝ =
      ⟪gh z.ofLp.1, z.ofLp.1 - xStar⟫_ℝ + ⟪q, z.ofLp.1 - xStar⟫_ℝ := inner_add_left _ _ _
  rw [hnagLyapunovGrad_apply, ← WithLp.toLp_add, Prod.mk_add_mk, add_zero]
  simp only [compositeVectorField_apply, WithLp.prod_inner_apply, compositeLyapunov_apply]
  linarith

/-- Continuous-time composite HNAG Lyapunov inequality for `μ ≠ 0`, `h` with Fréchet derivative
`innerSL ℝ (gh z.ofLp.1)` at `z.ofLp.1`, and `q ∈ hilbertSubdiff g z.ofLp.1`. -/
theorem composite_continuous_lyapunov_le {h g : E → ℝ} {gh : E → E} (xStar : E) {q : E}
    (β : ℝ) {μ : ℝ} {z : WithLp 2 (E × E)} (hμ : μ ≠ 0)
    (hh : HasFDerivAt h (innerSL ℝ (gh z.ofLp.1)) z.ofLp.1)
    (hq : q ∈ hilbertSubdiff g z.ofLp.1) :
    compositeLyapunov h g xStar μ z.ofLp.1 z.ofLp.2 + β * ‖gh z.ofLp.1 + q‖ ^ 2 +
        (μ / 2) * ‖z.ofLp.2 - z.ofLp.1‖ ^ 2 + bregmanDivergence h xStar z.ofLp.1 -
        (μ / 2) * ‖z.ofLp.1 - xStar‖ ^ 2 ≤
      -⟪hnagLyapunovGrad μ gh xStar z + WithLp.toLp 2 (q, 0),
          compositeVectorField β μ gh q z⟫_ℝ := by
  rw [composite_continuous_lyapunov_identity g xStar q β hμ hh]
  linarith [subgradBregmanDiv_nonneg_of_mem_hilbertSubdiff (u := xStar) hq]

/-- Pre-proximal forward point
`w_{k+1} = (1 / (α + 1)) • x + (α / (α + 1)) • y - (1 / (L_k * (α + 1))) • gh x`. -/
noncomputable def compositePreProx (α L_k : ℝ) (gh : E → E) (x y : E) : E :=
  (1 / (α + 1)) • x + (α / (α + 1)) • y - (1 / (L_k * (α + 1))) • gh x

theorem compositePreProx_def (α L_k : ℝ) (gh : E → E) (x y : E) :
    compositePreProx α L_k gh x y =
      (1 / (α + 1)) • x + (α / (α + 1)) • y - (1 / (L_k * (α + 1))) • gh x := by rfl

@[simp, grind =] theorem compositePreProx_apply (α L_k : ℝ) (gh : E → E) (x y : E) :
    compositePreProx α L_k gh x y =
      (1 / (α + 1)) • x + (α / (α + 1)) • y - (1 / (L_k * (α + 1))) • gh x := by rfl

/-- Explicit `y`-update `y_{k+1}` of the composite IMEX HNAG scheme. -/
noncomputable def compositeStepY (α μ_k : ℝ) (gh : E → E) (qNext xNext y : E) : E :=
  (α / (α + 1)) • xNext + (1 / (α + 1)) • y - (α / (μ_k * (α + 1))) • (gh xNext + qNext)

theorem compositeStepY_def (α μ_k : ℝ) (gh : E → E) (qNext xNext y : E) :
    compositeStepY α μ_k gh qNext xNext y =
      (α / (α + 1)) • xNext + (1 / (α + 1)) • y - (α / (μ_k * (α + 1))) • (gh xNext + qNext) := by
  rfl

@[simp, grind =] theorem compositeStepY_apply (α μ_k : ℝ) (gh : E → E) (qNext xNext y : E) :
    compositeStepY α μ_k gh qNext xNext y =
      (α / (α + 1)) • xNext + (1 / (α + 1)) • y - (α / (μ_k * (α + 1))) • (gh xNext + qNext) := by
  rfl

/-- Equivalence between `xNext = compositePreProx α L_k gh x y - (1 / (L_k * (α + 1))) • qNext`
and `qNext = (L_k * (α + 1)) • (compositePreProx α L_k gh x y - xNext)`. -/
theorem eq_compositePreProx_sub_iff {α L_k : ℝ} {gh : E → E} {x y xNext qNext : E}
    (hα : α + 1 ≠ 0) (hL : L_k ≠ 0) :
    xNext = compositePreProx α L_k gh x y - (1 / (L_k * (α + 1))) • qNext ↔
      qNext = (L_k * (α + 1)) • (compositePreProx α L_k gh x y - xNext) := by
  have hLα : L_k * (α + 1) ≠ 0 := mul_ne_zero hL hα
  refine ⟨fun hx ↦ ?_, fun hq ↦ by rw [hq, smul_smul, one_div_mul_cancel hLα, one_smul]; abel⟩
  rw [show compositePreProx α L_k gh x y - xNext = (1 / (L_k * (α + 1))) • qNext by rw [hx]; abel,
    smul_smul, mul_one_div_cancel hLα, one_smul]

/-- Equivalence between the semi-implicit `x`-step and the composite IMEX difference equation. -/
theorem eq_compositePreProx_sub_iff_imex {α L_k : ℝ} {gh : E → E} {x y xNext qNext : E}
    (hα : α + 1 ≠ 0) (hL : L_k ≠ 0) :
    xNext = compositePreProx α L_k gh x y - (1 / (L_k * (α + 1))) • qNext ↔
      xNext - x = α • (y - xNext) - (1 / L_k) • (gh x + qNext) := by
  rw [compositePreProx_apply, sub_sub, ← smul_add]; exact step_eq_iff_imex_core hα hL

/-- Equivalence between `compositeStepY` and the composite IMEX `y`-difference equation. -/
theorem compositeStepY_iff_imex {α μ_k : ℝ} {gh : E → E} {qNext xNext y yNext : E}
    (hα : α + 1 ≠ 0) (hμ : μ_k ≠ 0) :
    yNext = compositeStepY α μ_k gh qNext xNext y ↔
      yNext - y = -(α / μ_k) • (gh xNext + qNext) + α • (xNext - yNext) :=
  stepY_eq_iff_imex_core hα hμ

/-- Exact composite discrete IMEX Lyapunov identity retaining both nonsmooth subgradient Bregman
divergences `subgradBregmanDiv g qNext x xNext` and `subgradBregmanDiv g qNext xStar xNext`. -/
theorem composite_discrete_lyapunov_identity (g : E → ℝ) {h : E → ℝ} {gh : E → E} (xStar : E)
    {x y xNext yNext qNext : E} {α L_k μ_k : ℝ} (hα : α + 1 ≠ 0) (hL : L_k ≠ 0) (hμ : μ_k ≠ 0)
    (hx : xNext = compositePreProx α L_k gh x y - (1 / (L_k * (α + 1))) • qNext)
    (hy : yNext = compositeStepY α μ_k gh qNext xNext y)
    (hh : HasFDerivAt h (innerSL ℝ (gh xNext)) xNext) :
    (1 + α) * compositeLyapunov h g xStar μ_k xNext yNext -
        compositeLyapunov h g xStar μ_k x y =
      (1 / 2) * (α ^ 2 / μ_k - 1 / L_k) * ‖gh xNext + qNext‖ ^ 2 +
        ((1 / (2 * L_k)) * ‖gh xNext - gh x‖ ^ 2 -
          (bregmanDivergence h x xNext + subgradBregmanDiv g qNext x xNext)) +
        (-(1 / (2 * L_k)) * ‖gh x + qNext‖ ^ 2 + (α * μ_k / 2) * (‖xNext - xStar‖ ^ 2 -
          (2 / μ_k) * (bregmanDivergence h xStar xNext +
            subgradBregmanDiv g qNext xStar xNext) - (1 + α) * ‖xNext - yNext‖ ^ 2)) := by
  have hv_step : (h xNext + g xNext) - (h x + g x) = ⟪gh xNext + qNext, xNext - x⟫_ℝ -
      (bregmanDivergence h x xNext + subgradBregmanDiv g qNext x xNext) := by
    rw [hh.bregmanDivergence_eq x, subgradBregmanDiv_def, innerSL_apply_apply, inner_add_left,
      show x - xNext = -(xNext - x) by abel, inner_neg_right, inner_neg_right]; ring
  have hv_star : (h xStar + g xStar) - (h xNext + g xNext) = -⟪gh xNext + qNext, xNext - xStar⟫_ℝ +
      (bregmanDivergence h xStar xNext + subgradBregmanDiv g qNext xStar xNext) := by
    rw [hh.bregmanDivergence_eq xStar, subgradBregmanDiv_def, innerSL_apply_apply, inner_add_left,
      show xStar - xNext = -(xNext - xStar) by abel, inner_neg_right, inner_neg_right]; ring
  simpa only [compositeLyapunov_apply] using imex_discrete_lyapunov_algebra hL hμ
    ((eq_compositePreProx_sub_iff_imex hα hL).mp hx) ((compositeStepY_iff_imex hα hμ).mp hy)
    hv_step hv_star

/-- Sharpened composite discrete IMEX Lyapunov inequality retaining
`-(2 / μ_k) * (bregmanDivergence h xStar xNext + subgradBregmanDiv g qNext xStar xNext)` inside
term `(III)` whenever `qNext ∈ hilbertSubdiff g xNext`. -/
theorem composite_discrete_lyapunov_subgrad_le {h g : E → ℝ} {gh : E → E} (xStar : E)
    {x y xNext yNext qNext : E} {α L_k μ_k : ℝ} (hα : 0 < α) (hL : 0 < L_k) (hμ : 0 < μ_k)
    (hx : xNext = compositePreProx α L_k gh x y - (1 / (L_k * (α + 1))) • qNext)
    (hy : yNext = compositeStepY α μ_k gh qNext xNext y)
    (hh : HasFDerivAt h (innerSL ℝ (gh xNext)) xNext) (hq : qNext ∈ hilbertSubdiff g xNext) :
    (1 + α) * compositeLyapunov h g xStar μ_k xNext yNext -
        compositeLyapunov h g xStar μ_k x y ≤
      (1 / 2) * (α ^ 2 / μ_k - 1 / L_k) * ‖gh xNext + qNext‖ ^ 2 +
        ((1 / (2 * L_k)) * ‖gh xNext - gh x‖ ^ 2 - bregmanDivergence h x xNext) +
        (-(1 / (2 * L_k)) * ‖gh x + qNext‖ ^ 2 + (α * μ_k / 2) * (‖xNext - xStar‖ ^ 2 -
          (2 / μ_k) * (bregmanDivergence h xStar xNext +
            subgradBregmanDiv g qNext xStar xNext) - (1 + α) * ‖xNext - yNext‖ ^ 2)) := by
  rw [composite_discrete_lyapunov_identity g xStar (by linarith) hL.ne' hμ.ne' hx hy hh]
  linarith [subgradBregmanDiv_nonneg_of_mem_hilbertSubdiff (u := x) hq]

/-- Composite discrete IMEX Lyapunov inequality dropping both nonnegative subgradient Bregman
divergences of `g` when `0 < α`, `0 < L_k`, `0 < μ_k`, and `qNext ∈ hilbertSubdiff g xNext`. -/
theorem composite_discrete_lyapunov_le {h g : E → ℝ} {gh : E → E} (xStar : E)
    {x y xNext yNext qNext : E} {α L_k μ_k : ℝ} (hα : 0 < α) (hL : 0 < L_k) (hμ : 0 < μ_k)
    (hx : xNext = compositePreProx α L_k gh x y - (1 / (L_k * (α + 1))) • qNext)
    (hy : yNext = compositeStepY α μ_k gh qNext xNext y)
    (hh : HasFDerivAt h (innerSL ℝ (gh xNext)) xNext) (hq : qNext ∈ hilbertSubdiff g xNext) :
    (1 + α) * compositeLyapunov h g xStar μ_k xNext yNext -
        compositeLyapunov h g xStar μ_k x y ≤
      (1 / 2) * (α ^ 2 / μ_k - 1 / L_k) * ‖gh xNext + qNext‖ ^ 2 +
        ((1 / (2 * L_k)) * ‖gh xNext - gh x‖ ^ 2 - bregmanDivergence h x xNext) +
        (-(1 / (2 * L_k)) * ‖gh x + qNext‖ ^ 2 + (α * μ_k / 2) * (‖xNext - xStar‖ ^ 2 -
          (2 / μ_k) * bregmanDivergence h xStar xNext - (1 + α) * ‖xNext - yNext‖ ^ 2)) := by
  have hsub := composite_discrete_lyapunov_subgrad_le xStar hα hL hμ hx hy hh hq
  have hd_nonneg : 0 ≤ subgradBregmanDiv g qNext xStar xNext :=
    subgradBregmanDiv_nonneg_of_mem_hilbertSubdiff hq
  have hcoef : (α * μ_k / 2) * ((2 / μ_k) * subgradBregmanDiv g qNext xStar xNext) =
      α * subgradBregmanDiv g qNext xStar xNext := by field_simp [hμ.ne']
  linarith [mul_nonneg hα.le hd_nonneg]

/-- Specialization of `composite_discrete_lyapunov_le` at `α = Real.sqrt (μ_k / L_k)`. -/
theorem composite_discrete_lyapunov_le_sqrt {h g : E → ℝ} {gh : E → E} (xStar : E)
    {x y xNext yNext qNext : E} {α L_k μ_k : ℝ}
    (hL : 0 < L_k) (hμ : 0 < μ_k) (hα : α = Real.sqrt (μ_k / L_k))
    (hx : xNext = compositePreProx α L_k gh x y - (1 / (L_k * (α + 1))) • qNext)
    (hy : yNext = compositeStepY α μ_k gh qNext xNext y)
    (hh : HasFDerivAt h (innerSL ℝ (gh xNext)) xNext) (hq : qNext ∈ hilbertSubdiff g xNext) :
    (1 + α) * compositeLyapunov h g xStar μ_k xNext yNext -
        compositeLyapunov h g xStar μ_k x y ≤
      ((1 / (2 * L_k)) * ‖gh xNext - gh x‖ ^ 2 - bregmanDivergence h x xNext) +
        (-(1 / (2 * L_k)) * ‖gh x + qNext‖ ^ 2 + (α * μ_k / 2) * (‖xNext - xStar‖ ^ 2 -
          (2 / μ_k) * bregmanDivergence h xStar xNext - (1 + α) * ‖xNext - yNext‖ ^ 2)) := by
  have hle := composite_discrete_lyapunov_le xStar
    (hα ▸ Real.sqrt_pos.mpr (div_pos hμ hL)) hL hμ hx hy hh hq
  have hI : α ^ 2 / μ_k - 1 / L_k = 0 := by
    rw [hα, Real.sq_sqrt (div_nonneg hμ.le hL.le)]; field_simp [hL.ne', hμ.ne']; ring
  rw [hI] at hle; linarith

/-- Proximal `x`-update `x_{k+1} = prox_{g / (L_k (α + 1))}(w_{k+1})` using
`VariationalAnalysis.proximalOp`. -/
noncomputable def compositeStepX (α L_k : ℝ) (gh : E → E) (g : E → ℝ) (x y : E) : E :=
  VariationalAnalysis.proximalOp (fun z ↦ (g z : EReal))
    (Real.toNNReal (1 / (L_k * (α + 1)))) (compositePreProx α L_k gh x y)

theorem compositeStepX_def (α L_k : ℝ) (gh : E → E) (g : E → ℝ) (x y : E) :
    compositeStepX α L_k gh g x y = VariationalAnalysis.proximalOp (fun z ↦ (g z : EReal))
      (Real.toNNReal (1 / (L_k * (α + 1)))) (compositePreProx α L_k gh x y) := by rfl

@[simp, grind =] theorem compositeStepX_apply (α L_k : ℝ) (gh : E → E) (g : E → ℝ) (x y : E) :
    compositeStepX α L_k gh g x y = VariationalAnalysis.proximalOp (fun z ↦ (g z : EReal))
      (Real.toNNReal (1 / (L_k * (α + 1)))) (compositePreProx α L_k gh x y) := by rfl

/-- Moreau-resolvent subgradient `q_{k+1} = (L_k * (α + 1)) • (w_{k+1} - x_{k+1})`. -/
noncomputable def compositeSubgrad (α L_k : ℝ) (gh : E → E) (g : E → ℝ) (x y : E) : E :=
  (L_k * (α + 1)) • (compositePreProx α L_k gh x y - compositeStepX α L_k gh g x y)

theorem compositeSubgrad_def (α L_k : ℝ) (gh : E → E) (g : E → ℝ) (x y : E) :
    compositeSubgrad α L_k gh g x y =
      (L_k * (α + 1)) • (compositePreProx α L_k gh x y - compositeStepX α L_k gh g x y) := by rfl

@[simp, grind =] theorem compositeSubgrad_apply (α L_k : ℝ) (gh : E → E) (g : E → ℝ) (x y : E) :
    compositeSubgrad α L_k gh g x y =
      (L_k * (α + 1)) • (compositePreProx α L_k gh x y - compositeStepX α L_k gh g x y) := by rfl

/-- Semi-implicit step relation for `compositeStepX` and `compositeSubgrad`. -/
theorem compositeStepX_eq_sub_smul_subgrad {α L_k : ℝ} (hα : α + 1 ≠ 0) (hL : L_k ≠ 0)
    (gh : E → E) (g : E → ℝ) (x y : E) :
    compositeStepX α L_k gh g x y = compositePreProx α L_k gh x y -
      (1 / (L_k * (α + 1))) • compositeSubgrad α L_k gh g x y :=
  (eq_compositePreProx_sub_iff hα hL).mpr rfl

end CompositeContinuousAndSemiImplicit

/-! ### 5. Hilbert-space proximal subgradient inclusion and Lyapunov inequalities -/

section CompositeProximalHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- On a real Hilbert space, for `0 ≤ α`, `0 < L_k`, and convex lower-semicontinuous `g : E → ℝ`,
`compositeSubgrad α L_k gh g x y ∈ hilbertSubdiff g (compositeStepX α L_k gh g x y)`. -/
theorem compositeSubgrad_mem_hilbertSubdiff {α L_k : ℝ} {gh : E → E} {g : E → ℝ}
    (hα : 0 ≤ α) (hL : 0 < L_k) (hg_conv : ConvexOn ℝ univ g) (hg_lsc : LowerSemicontinuous g)
    (x y : E) :
    compositeSubgrad α L_k gh g x y ∈ hilbertSubdiff g (compositeStepX α L_k gh g x y) := by
  have hτ_real : 0 < 1 / (L_k * (α + 1)) := one_div_pos.mpr (mul_pos hL (by linarith))
  set τ : ℝ≥0 := Real.toNNReal (1 / (L_k * (α + 1)))
  have hφ : VariationalAnalysis.IsProperPotential (fun z : E ↦ (g z : EReal)) :=
    VariationalAnalysis.isProperPotential_iff.mpr
      ⟨fun z ↦ EReal.coe_ne_bot (g z), 0, EReal.coe_ne_top (g 0)⟩
  have hconv : Convex ℝ {q : E × ℝ | (g q.1 : EReal) ≤ (q.2 : EReal)} := by
    intro p hp q hq a b ha hb hab
    have hp' : g p.1 ≤ p.2 := EReal.coe_le_coe_iff.mp hp
    have hq' : g q.1 ≤ q.2 := EReal.coe_le_coe_iff.mp hq
    have hgj := hg_conv.2 (mem_univ p.1) (mem_univ q.1) ha hb hab
    simp only [smul_eq_mul] at hgj
    change ((g (a • p.1 + b • q.1) : ℝ) : EReal) ≤ ((a * p.2 + b * q.2 : ℝ) : EReal)
    rw [EReal.coe_le_coe_iff]
    linarith [mul_le_mul_of_nonneg_left hp' ha, mul_le_mul_of_nonneg_left hq' hb]
  have hlsc : LowerSemicontinuous (fun z : E ↦ (g z : EReal)) := fun z b hb ↦ by
    induction b using EReal.rec with
    | bot => exact Filter.Eventually.of_forall fun w ↦ EReal.bot_lt_coe (g w)
    | coe r =>
      filter_upwards [hg_lsc z r (EReal.coe_lt_coe_iff.mp hb)] with w hw
      exact EReal.coe_lt_coe_iff.mpr hw
    | top => exact (not_top_lt hb).elim
  have hmem := VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential hφ hconv hlsc
    (Real.toNNReal_pos.mpr hτ_real) (compositePreProx α L_k gh x y)
  have hτ_inv : (τ : ℝ)⁻¹ = L_k * (α + 1) := by
    rw [Real.coe_toNNReal _ hτ_real.le, one_div, inv_inv]
  rw [hτ_inv] at hmem
  rwa [hilbertSubdiff_def, compositeSubgrad_apply, compositeStepX_apply]

/-- Sharpened discrete composite Lyapunov inequality instantiated directly on `compositeStepX` and
`compositeSubgrad`, retaining `subgradBregmanDiv g qNext xStar xNext`. -/
theorem composite_proximal_lyapunov_subgrad_le {h g : E → ℝ} {gh : E → E} (xStar : E)
    {x y yNext : E} {α L_k μ_k : ℝ} (hα : 0 < α) (hL : 0 < L_k) (hμ : 0 < μ_k)
    (hg_conv : ConvexOn ℝ univ g) (hg_lsc : LowerSemicontinuous g)
    (hy : yNext = compositeStepY α μ_k gh (compositeSubgrad α L_k gh g x y)
      (compositeStepX α L_k gh g x y) y)
    (hh : HasFDerivAt h (innerSL ℝ (gh (compositeStepX α L_k gh g x y)))
      (compositeStepX α L_k gh g x y)) :
    let xNext := compositeStepX α L_k gh g x y
    let qNext := compositeSubgrad α L_k gh g x y
    (1 + α) * compositeLyapunov h g xStar μ_k xNext yNext -
        compositeLyapunov h g xStar μ_k x y ≤
      (1 / 2) * (α ^ 2 / μ_k - 1 / L_k) * ‖gh xNext + qNext‖ ^ 2 +
        ((1 / (2 * L_k)) * ‖gh xNext - gh x‖ ^ 2 - bregmanDivergence h x xNext) +
        (-(1 / (2 * L_k)) * ‖gh x + qNext‖ ^ 2 + (α * μ_k / 2) * (‖xNext - xStar‖ ^ 2 -
          (2 / μ_k) * (bregmanDivergence h xStar xNext +
            subgradBregmanDiv g qNext xStar xNext) - (1 + α) * ‖xNext - yNext‖ ^ 2)) :=
  composite_discrete_lyapunov_subgrad_le xStar hα hL hμ
    (compositeStepX_eq_sub_smul_subgrad (by linarith) hL.ne' gh g x y) hy hh
    (compositeSubgrad_mem_hilbertSubdiff hα.le hL hg_conv hg_lsc x y)

/-- Discrete composite Lyapunov inequality instantiated directly on `compositeStepX` and
`compositeSubgrad`. -/
theorem composite_proximal_lyapunov_le {h g : E → ℝ} {gh : E → E} (xStar : E)
    {x y yNext : E} {α L_k μ_k : ℝ} (hα : 0 < α) (hL : 0 < L_k) (hμ : 0 < μ_k)
    (hg_conv : ConvexOn ℝ univ g) (hg_lsc : LowerSemicontinuous g)
    (hy : yNext = compositeStepY α μ_k gh (compositeSubgrad α L_k gh g x y)
      (compositeStepX α L_k gh g x y) y)
    (hh : HasFDerivAt h (innerSL ℝ (gh (compositeStepX α L_k gh g x y)))
      (compositeStepX α L_k gh g x y)) :
    let xNext := compositeStepX α L_k gh g x y
    let qNext := compositeSubgrad α L_k gh g x y
    (1 + α) * compositeLyapunov h g xStar μ_k xNext yNext -
        compositeLyapunov h g xStar μ_k x y ≤
      (1 / 2) * (α ^ 2 / μ_k - 1 / L_k) * ‖gh xNext + qNext‖ ^ 2 +
        ((1 / (2 * L_k)) * ‖gh xNext - gh x‖ ^ 2 - bregmanDivergence h x xNext) +
        (-(1 / (2 * L_k)) * ‖gh x + qNext‖ ^ 2 + (α * μ_k / 2) * (‖xNext - xStar‖ ^ 2 -
          (2 / μ_k) * bregmanDivergence h xStar xNext - (1 + α) * ‖xNext - yNext‖ ^ 2)) :=
  composite_discrete_lyapunov_le xStar hα hL hμ
    (compositeStepX_eq_sub_smul_subgrad (by linarith) hL.ne' gh g x y) hy hh
    (compositeSubgrad_mem_hilbertSubdiff hα.le hL hg_conv hg_lsc x y)

/-- Specialization of `composite_proximal_lyapunov_le` at `α = Real.sqrt (μ_k / L_k)`. -/
theorem composite_proximal_lyapunov_le_sqrt {h g : E → ℝ} {gh : E → E} (xStar : E)
    {x y yNext : E} {α L_k μ_k : ℝ}
    (hL : 0 < L_k) (hμ : 0 < μ_k) (hα : α = Real.sqrt (μ_k / L_k))
    (hg_conv : ConvexOn ℝ univ g) (hg_lsc : LowerSemicontinuous g)
    (hy : yNext = compositeStepY α μ_k gh (compositeSubgrad α L_k gh g x y)
      (compositeStepX α L_k gh g x y) y)
    (hh : HasFDerivAt h (innerSL ℝ (gh (compositeStepX α L_k gh g x y)))
      (compositeStepX α L_k gh g x y)) :
    let xNext := compositeStepX α L_k gh g x y
    let qNext := compositeSubgrad α L_k gh g x y
    (1 + α) * compositeLyapunov h g xStar μ_k xNext yNext -
        compositeLyapunov h g xStar μ_k x y ≤
      ((1 / (2 * L_k)) * ‖gh xNext - gh x‖ ^ 2 - bregmanDivergence h x xNext) +
        (-(1 / (2 * L_k)) * ‖gh x + qNext‖ ^ 2 + (α * μ_k / 2) * (‖xNext - xStar‖ ^ 2 -
          (2 / μ_k) * bregmanDivergence h xStar xNext - (1 + α) * ‖xNext - yNext‖ ^ 2)) := by
  have hα_pos : 0 < α := hα ▸ Real.sqrt_pos.mpr (div_pos hμ hL)
  exact composite_discrete_lyapunov_le_sqrt xStar hL hμ hα
    (compositeStepX_eq_sub_smul_subgrad (by linarith) hL.ne' gh g x y) hy hh
    (compositeSubgrad_mem_hilbertSubdiff hα_pos.le hL hg_conv hg_lsc x y)

end CompositeProximalHilbert

end Papers.arxiv_2601_19013
