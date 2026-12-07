module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdis Rabbani, Navid Mojahed, Shima
   Nazari, "Asymmetric Nash Seeking via Best Response Maps: Global Linear Convergence and
   Robustness to Inexact Reaction Models", arXiv:2603.17058 (v1),
   https://arxiv.org/abs/2603.17058v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2603_17058.ExistenceUniqueness
public import Papers.arxiv_2603_17058.LinearConvergence

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Inexact Best Response and Robustness of Projected Gradient--Best Response Dynamics

This module formalizes the robustness analysis of the asymmetric projected gradient--best response
algorithm under uniformly bounded reaction-model approximation errors from `arXiv:2603.17058v1`,
proved under standard Lean axioms:

- Asymptotic $O(\varepsilon)$ neighborhood radii (`inexactRadius₁`, `inexactRadius₂`) and
  one-step operator perturbation bounds (`norm_effectiveGradOp_approx_sub_le`,
  `norm_pgBrStep_sub_pgBrStep_le`, `norm_pgBrStep_approx_sub_le`).
- Affine-geometric error recursion (`norm_pgBrIter₁_approx_succ_sub_le`), closed-form finite-step
  bound (`norm_pgBrIter₁_approx_sub_le`), Player 2 error (`norm_pgBrIter₂_approx_sub_le`),
  explicit `Filter.IsBoundedUnder` and `Filter.IsCoboundedUnder` guards, and asymptotic `limsup`
  bounds (`limsup_norm_pgBrIter₁_approx_sub_le`, `limsup_norm_pgBrIter₂_approx_sub_le`).
- Main robustness theorems (`robust_inexact_of_margin_le`, `robust_inexact`), arbitrary superset
  codomain generalizations (`robust_inexact_superset_of_margin_le`, `robust_inexact_superset`),
  ambient cross-Lipschitz corollaries (`robust_inexact_univ`, `robust_inexact_add_const`), and
  linear convergence to the perturbed Nash equilibrium (`norm_perturbed_nash_fst_sub_le`,
  `norm_perturbed_nash_fst_sub_le_inexactRadius₁`, `perturbed_game_linear_convergence`).

## Main declarations

- `Papers.arxiv_2603_17058.inexactRadius₁`, `Papers.arxiv_2603_17058.inexactRadius₂`,
  `Papers.arxiv_2603_17058.norm_pgBrStep_approx_sub_le`.
- `Papers.arxiv_2603_17058.norm_pgBrIter₁_approx_succ_sub_le`,
  `Papers.arxiv_2603_17058.norm_pgBrIter₁_approx_sub_le`,
  `Papers.arxiv_2603_17058.norm_pgBrIter₂_approx_sub_le`,
  `Papers.arxiv_2603_17058.limsup_norm_pgBrIter₁_approx_sub_le`,
  `Papers.arxiv_2603_17058.limsup_norm_pgBrIter₂_approx_sub_le`.
- `Papers.arxiv_2603_17058.robust_inexact_of_margin_le`,
  `Papers.arxiv_2603_17058.robust_inexact`,
  `Papers.arxiv_2603_17058.robust_inexact_superset_of_margin_le`,
  `Papers.arxiv_2603_17058.robust_inexact_superset`,
  `Papers.arxiv_2603_17058.robust_inexact_univ`,
  `Papers.arxiv_2603_17058.perturbed_game_linear_convergence`.

## Source correspondence

Anchored to `root.tex` (`arXiv:2603.17058v1`, Section V):

- Eq. (15) and Eq. (21) (`root.tex:889–903, 1002–1009`):
  `nonneg_of_isUniformApproxBestResponseOn`, `norm_effectiveGradOp_approx_sub_le`,
  `norm_pgBrStep_sub_pgBrStep_le`, `norm_pgBrStep_approx_sub_le`.
- Eq. (17) and finite-horizon recursion (`root.tex:957–959, 1011–1043`):
  `norm_pgBrIter₁_approx_succ_sub_le`, `norm_pgBrIter₁_approx_sub_le`.
- Eq. (18) and Eq. (20) (`root.tex:965–985, 1044–1062, 1449–1451`): `inexactRadius₁`,
  `inexactRadius₁_def`, `inexactRadius₂`, `inexactRadius₂_def`, `inexactRadius₂_eq`,
  `norm_pgBrIter₂_approx_sub_le`, `isBoundedUnder_norm_pgBrIter₁_approx_sub`,
  `isCoboundedUnder_norm_pgBrIter₁_approx_sub`, `isCoboundedUnder_le_norm_pgBrIter₁_approx_sub`,
  `limsup_norm_pgBrIter₁_approx_sub_le`, `isBoundedUnder_norm_pgBrIter₂_approx_sub`,
  `isCoboundedUnder_norm_pgBrIter₂_approx_sub`, `isCoboundedUnder_le_norm_pgBrIter₂_approx_sub`,
  `limsup_norm_pgBrIter₂_approx_sub_le`.
- Theorem 4 and perturbed-game remark (`root.tex:947–985, 1064, 1443`):
  `robust_inexact_of_margin_le`, `robust_inexact`, `robust_inexact_superset_of_margin_le`,
  `robust_inexact_superset`, `robust_inexact_univ`, `robust_inexact_add_const`,
  `norm_perturbed_nash_fst_sub_le`, `norm_perturbed_nash_fst_sub_le_inexactRadius₁`,
  `perturbed_game_linear_convergence`.

## Formalization Notes

When $m = L_G$ and $\alpha = m / L_G^2$, $\rho(\alpha) = 0$, so $\rho(\alpha) \in [0, 1)$ in
general under $0 < m \le L_G$ (`contractionFactor_mem_Ico`), with $1 - \rho(\alpha) > 0$ and
$\sum_{i=0}^{k-1} \rho(\alpha)^i = (1 - \rho(\alpha)^k) / (1 - \rho(\alpha))$ remaining valid for
all $\rho(\alpha) \in [0, 1)$. See `README.md#formalization-notes`.
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2603_17058

/-! ### Asymptotic neighborhood radii -/

section AsymptoticRadii

/-- Asymptotic Player 1 error radius
$R_1(\varepsilon) = \frac{\alpha L_{12}}{1 - \rho(\alpha)} \varepsilon$ under uniform reaction
approximation error $\varepsilon$. -/
noncomputable def inexactRadius₁ (μ L₁ L₁₂ L₂ α ε : ℝ) : ℝ :=
  α * L₁₂ / (1 - contractionFactor μ L₁ L₁₂ L₂ α) * ε

/-- Definitional unfolding of `inexactRadius₁`. -/
lemma inexactRadius₁_def (μ L₁ L₁₂ L₂ α ε : ℝ) :
    inexactRadius₁ μ L₁ L₁₂ L₂ α ε =
      α * L₁₂ / (1 - contractionFactor μ L₁ L₁₂ L₂ α) * ε := by
  rfl

/-- Asymptotic Player 2 error radius
$R_2(\varepsilon) = \left(L_2 \frac{\alpha L_{12}}{1 - \rho(\alpha)} + 1\right) \varepsilon$ under
uniform reaction approximation error $\varepsilon$. -/
noncomputable def inexactRadius₂ (μ L₁ L₁₂ L₂ α ε : ℝ) : ℝ :=
  (L₂ * (α * L₁₂ / (1 - contractionFactor μ L₁ L₁₂ L₂ α)) + 1) * ε

/-- Definitional unfolding of `inexactRadius₂`. -/
lemma inexactRadius₂_def (μ L₁ L₁₂ L₂ α ε : ℝ) :
    inexactRadius₂ μ L₁ L₁₂ L₂ α ε =
      (L₂ * (α * L₁₂ / (1 - contractionFactor μ L₁ L₁₂ L₂ α)) + 1) * ε := by
  rfl

/-- Decomposition of Player 2's asymptotic error radius in terms of Player 1's error radius:
$R_2(\varepsilon) = L_2 R_1(\varepsilon) + \varepsilon$. -/
theorem inexactRadius₂_eq (μ L₁ L₁₂ L₂ α ε : ℝ) :
    inexactRadius₂ μ L₁ L₁₂ L₂ α ε = L₂ * inexactRadius₁ μ L₁ L₁₂ L₂ α ε + ε := by
  rw [inexactRadius₁_def, inexactRadius₂_def]; ring

/-- Strict positivity of $1 - \rho(\alpha)$ for admissible stepsizes
$\alpha \in (0, \alpha_{\max})$. -/
theorem one_sub_contractionFactor_pos {μ L₁ L₁₂ L₂ α : ℝ} (hdom : L₁₂ * L₂ < μ)
    (hmLG : monotonicityMargin μ L₁₂ L₂ ≤ effectiveLipschitzConst L₁ L₁₂ L₂)
    (hα : α ∈ Set.Ioo 0 (maxStepsize μ L₁ L₁₂ L₂)) :
    0 < 1 - contractionFactor μ L₁ L₁₂ L₂ α :=
  sub_pos.mpr (contractionFactor_mem_Ico hdom hmLG hα).2

end AsymptoticRadii

/-! ### Uniform approximation error and one-step perturbation bounds -/

section StepPerturbation

/-- On any nonempty feasible set $X_1$, a uniform reaction error bound
$\|\widehat{\mathrm{br}}_2(x_1) - \mathrm{br}_2(x_1)\| \le \varepsilon$ implies
$\varepsilon \ge 0$. -/
theorem nonneg_of_isUniformApproxBestResponseOn {E₁ E₂ : Type*} [SeminormedAddCommGroup E₂]
    {X₁ : Set E₁} {X₂ : Set E₂} {ε : ℝ} {br₂ approxBR₂ : E₁ → E₂}
    (hne : X₁.Nonempty) (happrox : IsUniformApproxBestResponseOn X₁ X₂ ε br₂ approxBR₂) :
    0 ≤ ε := by
  obtain ⟨x₁, hx₁⟩ := hne
  exact (norm_nonneg _).trans ((isUniformApproxBestResponseOn_iff.mp happrox).2 x₁ hx₁)

/-- Monotonicity of `IsCrossGradLipschitzOn` in the opponent domain $X_2$. -/
theorem IsCrossGradLipschitzOn.mono_right {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [CompleteSpace E₁] [SeminormedAddCommGroup E₂]
    {X₁ : Set E₁} {X₂ Y₂ : Set E₂} {L₁₂ : ℝ} {J₁ : E₁ → E₂ → ℝ} (hsub : X₂ ⊆ Y₂)
    (hcross : IsCrossGradLipschitzOn X₁ Y₂ L₁₂ J₁) :
    IsCrossGradLipschitzOn X₁ X₂ L₁₂ J₁ := by
  obtain ⟨hL₁₂, hlip⟩ := isCrossGradLipschitzOn_iff.mp hcross
  exact isCrossGradLipschitzOn_iff.mpr
    ⟨hL₁₂, fun x₁ hx₁ x₂ hx₂ y₂ hy₂ ↦ hlip x₁ hx₁ x₂ (hsub hx₂) y₂ (hsub hy₂)⟩

/-- Nonexpansiveness of the Hilbert projection bounds the discrepancy between two projected
gradient--best response steps at $x_1$ by $\alpha$ times the effective-gradient discrepancy. -/
theorem norm_pgBrStep_sub_pgBrStep_le {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [CompleteSpace E₁] {X₁ : Set E₁}
    (hne : X₁.Nonempty) (hcomp : IsComplete X₁) (hconv : Convex ℝ X₁)
    {J₁ : E₁ → E₂ → ℝ} {br₂ approxBR₂ : E₁ → E₂} {α : ℝ} (hα : 0 ≤ α) (x₁ : E₁) :
    ‖pgBrStep X₁ hne hcomp hconv J₁ approxBR₂ α x₁ -
        pgBrStep X₁ hne hcomp hconv J₁ br₂ α x₁‖ ≤
      α * ‖effectiveGradOp J₁ approxBR₂ x₁ - effectiveGradOp J₁ br₂ x₁‖ := by
  rw [pgBrStep_def, pgBrStep_def]
  have hproj := (GameTheory.lipschitzWith_one_hilbertProjection X₁ hne hcomp hconv).dist_le_mul
    (x₁ - α • effectiveGradOp J₁ approxBR₂ x₁) (x₁ - α • effectiveGradOp J₁ br₂ x₁)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hproj
  have hsub : (x₁ - α • effectiveGradOp J₁ approxBR₂ x₁) -
      (x₁ - α • effectiveGradOp J₁ br₂ x₁) =
      -(α • (effectiveGradOp J₁ approxBR₂ x₁ - effectiveGradOp J₁ br₂ x₁)) := by
    rw [smul_sub]; abel
  rwa [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hα] at hproj

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [SeminormedAddCommGroup E₂]

/-- Uniform perturbation bound between the inexact and exact effective gradient operators on
$X_1$: $\|\nabla_{x_1} J_1(x_1, \widehat{\mathrm{br}}_2(x_1)) -
\nabla_{x_1} J_1(x_1, \mathrm{br}_2(x_1))\| \le L_{12} \varepsilon$. -/
theorem norm_effectiveGradOp_approx_sub_le {X₁ : Set E₁} {X₂ : Set E₂} {L₁₂ ε : ℝ}
    {J₁ : E₁ → E₂ → ℝ} {br₂ approxBR₂ : E₁ → E₂}
    (hJ₁_cross : IsCrossGradLipschitzOn X₁ X₂ L₁₂ J₁) (hmaps : Set.MapsTo br₂ X₁ X₂)
    (happrox : IsUniformApproxBestResponseOn X₁ X₂ ε br₂ approxBR₂) {x₁ : E₁} (hx₁ : x₁ ∈ X₁) :
    ‖effectiveGradOp J₁ approxBR₂ x₁ - effectiveGradOp J₁ br₂ x₁‖ ≤ L₁₂ * ε := by
  obtain ⟨hL₁₂, hcross⟩ := isCrossGradLipschitzOn_iff.mp hJ₁_cross
  obtain ⟨hmaps_hat, herr⟩ := isUniformApproxBestResponseOn_iff.mp happrox
  rw [effectiveGradOp_apply, effectiveGradOp_apply]
  exact (hcross x₁ hx₁ _ (hmaps_hat hx₁) _ (hmaps hx₁)).trans
    (mul_le_mul_of_nonneg_left (herr x₁ hx₁) hL₁₂)

/-- Uniform one-step perturbation bound between the inexact projected step $\widehat{T}$ and the
exact step $T$ on $X_1$: $\|\widehat{T}(x_1) - T(x_1)\| \le \alpha L_{12} \varepsilon$. -/
theorem norm_pgBrStep_approx_sub_le {X₁ : Set E₁} {X₂ : Set E₂}
    (hne : X₁.Nonempty) (hcomp : IsComplete X₁) (hconv : Convex ℝ X₁)
    {L₁₂ α ε : ℝ} {J₁ : E₁ → E₂ → ℝ} {br₂ approxBR₂ : E₁ → E₂}
    (hJ₁_cross : IsCrossGradLipschitzOn X₁ X₂ L₁₂ J₁) (hmaps : Set.MapsTo br₂ X₁ X₂)
    (happrox : IsUniformApproxBestResponseOn X₁ X₂ ε br₂ approxBR₂)
    (hα : 0 ≤ α) {x₁ : E₁} (hx₁ : x₁ ∈ X₁) :
    ‖pgBrStep X₁ hne hcomp hconv J₁ approxBR₂ α x₁ -
        pgBrStep X₁ hne hcomp hconv J₁ br₂ α x₁‖ ≤ α * L₁₂ * ε := by
  calc ‖pgBrStep X₁ hne hcomp hconv J₁ approxBR₂ α x₁ -
          pgBrStep X₁ hne hcomp hconv J₁ br₂ α x₁‖
      ≤ α * ‖effectiveGradOp J₁ approxBR₂ x₁ - effectiveGradOp J₁ br₂ x₁‖ :=
        norm_pgBrStep_sub_pgBrStep_le hne hcomp hconv hα x₁
    _ ≤ α * (L₁₂ * ε) := mul_le_mul_of_nonneg_left
        (norm_effectiveGradOp_approx_sub_le hJ₁_cross hmaps happrox hx₁) hα
    _ = α * L₁₂ * ε := (mul_assoc α L₁₂ ε).symm

end StepPerturbation

/-! ### Error recursion, closed-form envelope, and guarded asymptotic `limsup` bounds -/

section RecursionAndLimsup

private lemma affine_geom_rec_closed_le {u : ℕ → ℝ} {ρ c : ℝ} (hρ : ρ ∈ Set.Ico 0 1)
    (hrec : ∀ k, u (k + 1) ≤ ρ * u k + c) (k : ℕ) :
    u k ≤ ρ ^ k * u 0 + (1 - ρ ^ k) / (1 - ρ) * c := by
  have hsum : u k ≤ ρ ^ k * u 0 + (∑ i ∈ Finset.range k, ρ ^ i) * c := by
    induction k with
    | zero => simp
    | succ n ih =>
        calc u (n + 1) ≤ ρ * u n + c := hrec n
          _ ≤ ρ * (ρ ^ n * u 0 + (∑ i ∈ Finset.range n, ρ ^ i) * c) + c :=
              add_le_add_left (mul_le_mul_of_nonneg_left ih hρ.1) c
          _ = ρ ^ (n + 1) * u 0 + (∑ i ∈ Finset.range n, ρ ^ (i + 1) + 1) * c := by
              rw [pow_succ', mul_add, ← mul_assoc, ← mul_assoc, Finset.mul_sum]
              simp only [pow_succ']; ring
          _ = ρ ^ (n + 1) * u 0 + (∑ i ∈ Finset.range (n + 1), ρ ^ i) * c := by
              rw [Finset.sum_range_succ', pow_zero]
  have hgeom : ∑ i ∈ Finset.range k, ρ ^ i = (1 - ρ ^ k) / (1 - ρ) := by
    rw [geom_sum_eq hρ.2.ne, ← neg_sub 1 (ρ ^ k), ← neg_sub 1 ρ, neg_div_neg_eq]
  rwa [hgeom] at hsum

private lemma tendsto_affine_geom_envelope {ρ u₀ α L₁₂ ε : ℝ} (hρ : ρ ∈ Set.Ico 0 1) :
    Tendsto (fun k : ℕ ↦ ρ ^ k * u₀ + (1 - ρ ^ k) / (1 - ρ) * (α * L₁₂ * ε)) atTop
      (𝓝 (α * L₁₂ / (1 - ρ) * ε)) := by
  have hpow : Tendsto (fun k : ℕ ↦ ρ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1 hρ.2
  have hlim_eq : 0 * u₀ + (1 - 0) / (1 - ρ) * (α * L₁₂ * ε) = α * L₁₂ / (1 - ρ) * ε := by ring
  simpa only [hlim_eq] using (hpow.mul_const u₀).add
    ((((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).div_const (1 - ρ)).mul_const (α * L₁₂ * ε))

private lemma isBoundedUnder_of_le_tendsto {u v : ℕ → ℝ} {L : ℝ}
    (hle : ∀ k, u k ≤ v k) (hv : Tendsto v atTop (𝓝 L)) : IsBoundedUnder (· ≤ ·) atTop u :=
  isBoundedUnder_of_eventually_le <|
    (hv.eventually (Iic_mem_nhds (lt_add_one L))).mono fun k hk ↦ (hle k).trans hk

private lemma limsup_le_of_le_tendsto {u v : ℕ → ℝ} {L : ℝ}
    (hu_nn : ∀ k, 0 ≤ u k) (hle : ∀ k, u k ≤ v k) (hv : Tendsto v atTop (𝓝 L)) :
    limsup u atTop ≤ L :=
  (limsup_le_limsup (Eventually.of_forall hle) (isCoboundedUnder_le_of_le atTop hu_nn)
    (isBoundedUnder_of_le_tendsto (fun _ ↦ le_rfl) hv)).trans_eq hv.limsup_eq

private lemma limsup_linear_le_of_pointwise {u₁ u₂ : ℕ → ℝ} {L₂ ε R₁ : ℝ}
    (hL₂ : 0 ≤ L₂) (hu₁_nn : ∀ k, 0 ≤ u₁ k) (hu₂_nn : ∀ k, 0 ≤ u₂ k)
    (hu₁_bdd : IsBoundedUnder (· ≤ ·) atTop u₁)
    (hpt : ∀ k, u₂ k ≤ L₂ * u₁ k + ε) (hlim₁ : limsup u₁ atTop ≤ R₁) :
    limsup u₂ atTop ≤ L₂ * R₁ + ε := by
  let g : ℝ → ℝ := fun t ↦ L₂ * t + ε
  have hg_mono : Monotone g := fun _ _ hab ↦ add_le_add_left (mul_le_mul_of_nonneg_left hab hL₂) ε
  have hg_cont : Continuous g := (continuous_const.mul continuous_id).add continuous_const
  calc limsup u₂ atTop
      ≤ limsup (g ∘ u₁) atTop := limsup_le_limsup (Eventually.of_forall hpt)
        (isCoboundedUnder_le_of_le atTop hu₂_nn) (hg_mono.isBoundedUnder_le_comp hu₁_bdd)
    _ = g (limsup u₁ atTop) := (hg_mono.map_limsup_of_continuousAt u₁ hg_cont.continuousAt
        hu₁_bdd (isCoboundedUnder_le_of_le atTop hu₁_nn)).symm
    _ ≤ g R₁ := hg_mono hlim₁

/-- Lower-coboundedness guard `Filter.IsCoboundedUnder (· ≤ ·)` for Player 1's iterate error
norms, ensuring the set of eventual upper bounds in `Filter.limsup` is bounded below by $0$. -/
theorem isCoboundedUnder_le_norm_pgBrIter₁_approx_sub {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [CompleteSpace E₁] {X₁ : Set E₁}
    (hne : X₁.Nonempty) (hcomp : IsComplete X₁) (hconv : Convex ℝ X₁)
    (J₁ : E₁ → E₂ → ℝ) (approxBR₂ : E₁ → E₂) (α : ℝ) (x₁₀ : E₁) (pStar : E₁ × E₂) :
    IsCoboundedUnder (· ≤ ·) atTop
      (fun k ↦ ‖pgBrIter₁ X₁ hne hcomp hconv J₁ approxBR₂ α x₁₀ k - pStar.1‖) :=
  isCoboundedUnder_le_of_le atTop fun _ ↦ norm_nonneg _

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [SeminormedAddCommGroup E₂] {X₁ : Set E₁} {X₂ : Set E₂}
  {μ L₁ L₁₂ L₂ α ε : ℝ} {J₁ : E₁ → E₂ → ℝ} {br₂ approxBR₂ : E₁ → E₂} {x₁₀ : E₁} {pStar : E₁ × E₂}

/-- Lower-coboundedness guard `Filter.IsCoboundedUnder (· ≤ ·)` for Player 2's inexact reaction
error norms. -/
theorem isCoboundedUnder_le_norm_pgBrIter₂_approx_sub
    (hne : X₁.Nonempty) (hcomp : IsComplete X₁) (hconv : Convex ℝ X₁)
    (J₁ : E₁ → E₂ → ℝ) (approxBR₂ : E₁ → E₂) (α : ℝ) (x₁₀ : E₁) (pStar : E₁ × E₂) :
    IsCoboundedUnder (· ≤ ·) atTop
      (fun k ↦ ‖pgBrIter₂ approxBR₂ (pgBrIter₁ X₁ hne hcomp hconv J₁ approxBR₂ α x₁₀) k -
        pStar.2‖) :=
  isCoboundedUnder_le_of_le atTop fun _ ↦ norm_nonneg _

/-- One-step affine contraction recursion for Player 1's inexact iterates: for every $k \in
\mathbb{N}$, $\|x_1^{k+1} - x_1^\star\| \le \rho(\alpha) \|x_1^k - x_1^\star\| +
\alpha L_{12} \varepsilon$. -/
theorem norm_pgBrIter₁_approx_succ_sub_le
    (hne : X₁.Nonempty) (hcomp : IsComplete X₁) (hconv : Convex ℝ X₁)
    (hJ₁ : IsStronglyConvexDiffCostOn X₁ X₂ μ J₁) (hcross : IsCrossGradLipschitzOn X₁ X₂ L₁₂ J₁)
    (hbr₂ : IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂) (hown : IsOwnGradLipschitzOn X₁ X₂ L₁ J₁)
    (hdom : L₁₂ * L₂ < μ) (hmLG : monotonicityMargin μ L₁₂ L₂ ≤ effectiveLipschitzConst L₁ L₁₂ L₂)
    (hα : α ∈ Set.Ioo 0 (maxStepsize μ L₁ L₁₂ L₂))
    (happrox : IsUniformApproxBestResponseOn X₁ X₂ ε br₂ approxBR₂) (hx₁₀ : x₁₀ ∈ X₁)
    (hpStar : IsNashEquilibrium X₁ X₂ J₁ (singletonCorrespondence br₂) pStar) (k : ℕ) :
    ‖pgBrIter₁ X₁ hne hcomp hconv J₁ approxBR₂ α x₁₀ (k + 1) - pStar.1‖ ≤
      contractionFactor μ L₁ L₁₂ L₂ α *
        ‖pgBrIter₁ X₁ hne hcomp hconv J₁ approxBR₂ α x₁₀ k - pStar.1‖ + α * L₁₂ * ε := by
  let x₁Seq := pgBrIter₁ X₁ hne hcomp hconv J₁ approxBR₂ α x₁₀
  have hmaps : Set.MapsTo br₂ X₁ X₂ := (isLipschitzBestResponseMapOn_iff.mp hbr₂).1
  have hp₁_mem : pStar.1 ∈ X₁ := (isNashEquilibrium_iff.mp hpStar).1
  have hxk_mem : x₁Seq k ∈ X₁ := pgBrIter₁_mem hne hcomp hconv J₁ approxBR₂ α hx₁₀ k
  have hfix := pgBrStep_fst_eq_of_isNashEquilibrium hne hcomp hconv hα.1 hJ₁ hmaps hpStar
  have hq := contractionSq_nonneg (monotonicityMargin_pos hdom) hmLG α
  calc ‖pgBrIter₁ X₁ hne hcomp hconv J₁ approxBR₂ α x₁₀ (k + 1) - pStar.1‖
      = ‖pgBrStep X₁ hne hcomp hconv J₁ approxBR₂ α (x₁Seq k) -
          pgBrStep X₁ hne hcomp hconv J₁ br₂ α pStar.1‖ := by rw [pgBrIter₁_succ, hfix]
    _ ≤ ‖pgBrStep X₁ hne hcomp hconv J₁ approxBR₂ α (x₁Seq k) -
          pgBrStep X₁ hne hcomp hconv J₁ br₂ α (x₁Seq k)‖ +
        ‖pgBrStep X₁ hne hcomp hconv J₁ br₂ α (x₁Seq k) -
          pgBrStep X₁ hne hcomp hconv J₁ br₂ α pStar.1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ α * L₁₂ * ε + contractionFactor μ L₁ L₁₂ L₂ α * ‖x₁Seq k - pStar.1‖ :=
        add_le_add
          (norm_pgBrStep_approx_sub_le hne hcomp hconv hcross hmaps happrox hα.1.le hxk_mem)
          (norm_pgBrStep_sub_le hne hcomp hconv hJ₁ hcross hbr₂ hown hα.1.le hq hxk_mem hp₁_mem)
    _ = contractionFactor μ L₁ L₁₂ L₂ α * ‖x₁Seq k - pStar.1‖ + α * L₁₂ * ε := add_comm _ _

/-- Finite-horizon closed-form error bound for Player 1's inexact iterates: for every
$k \in \mathbb{N}$, $\|x_1^k - x_1^\star\| \le \rho(\alpha)^k \|x_1^0 - x_1^\star\| +
\frac{1 - \rho(\alpha)^k}{1 - \rho(\alpha)} \alpha L_{12} \varepsilon$. -/
theorem norm_pgBrIter₁_approx_sub_le
    (hne : X₁.Nonempty) (hcomp : IsComplete X₁) (hconv : Convex ℝ X₁)
    (hJ₁ : IsStronglyConvexDiffCostOn X₁ X₂ μ J₁) (hcross : IsCrossGradLipschitzOn X₁ X₂ L₁₂ J₁)
    (hbr₂ : IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂) (hown : IsOwnGradLipschitzOn X₁ X₂ L₁ J₁)
    (hdom : L₁₂ * L₂ < μ) (hmLG : monotonicityMargin μ L₁₂ L₂ ≤ effectiveLipschitzConst L₁ L₁₂ L₂)
    (hα : α ∈ Set.Ioo 0 (maxStepsize μ L₁ L₁₂ L₂))
    (happrox : IsUniformApproxBestResponseOn X₁ X₂ ε br₂ approxBR₂) (hx₁₀ : x₁₀ ∈ X₁)
    (hpStar : IsNashEquilibrium X₁ X₂ J₁ (singletonCorrespondence br₂) pStar) (k : ℕ) :
    ‖pgBrIter₁ X₁ hne hcomp hconv J₁ approxBR₂ α x₁₀ k - pStar.1‖ ≤
      contractionFactor μ L₁ L₁₂ L₂ α ^ k * ‖x₁₀ - pStar.1‖ +
        (1 - contractionFactor μ L₁ L₁₂ L₂ α ^ k) /
          (1 - contractionFactor μ L₁ L₁₂ L₂ α) * (α * L₁₂ * ε) := by
  have hρ := contractionFactor_mem_Ico hdom hmLG hα
  have hrec := norm_pgBrIter₁_approx_succ_sub_le hne hcomp hconv hJ₁ hcross hbr₂ hown hdom
    hmLG hα happrox hx₁₀ hpStar
  simpa only [pgBrIter₁_zero] using affine_geom_rec_closed_le
    (u := fun n ↦ ‖pgBrIter₁ X₁ hne hcomp hconv J₁ approxBR₂ α x₁₀ n - pStar.1‖) hρ hrec k

/-- Pointwise error bound for Player 2's inexact reaction sequence $x_2^k =
\widehat{\mathrm{br}}_2(x_1^k)$: $\|x_2^k - x_2^\star\| \le L_2 \|x_1^k - x_1^\star\| +
\varepsilon$. -/
theorem norm_pgBrIter₂_approx_sub_le
    (hne : X₁.Nonempty) (hcomp : IsComplete X₁) (hconv : Convex ℝ X₁) (α : ℝ)
    (hbr₂ : IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂)
    (happrox : IsUniformApproxBestResponseOn X₁ X₂ ε br₂ approxBR₂) (hx₁₀ : x₁₀ ∈ X₁)
    (hpStar : IsNashEquilibrium X₁ X₂ J₁ (singletonCorrespondence br₂) pStar) (k : ℕ) :
    ‖pgBrIter₂ approxBR₂ (pgBrIter₁ X₁ hne hcomp hconv J₁ approxBR₂ α x₁₀) k - pStar.2‖ ≤
      L₂ * ‖pgBrIter₁ X₁ hne hcomp hconv J₁ approxBR₂ α x₁₀ k - pStar.1‖ + ε := by
  let x₁Seq := pgBrIter₁ X₁ hne hcomp hconv J₁ approxBR₂ α x₁₀
  obtain ⟨hmaps, _, hbr₂_lip⟩ := isLipschitzBestResponseMapOn_iff.mp hbr₂
  obtain ⟨_, herr⟩ := isUniformApproxBestResponseOn_iff.mp happrox
  obtain ⟨hp₁_mem, hp₂_eq, _⟩ := (isNashEquilibrium_singletonCorrespondence_iff hmaps).mp hpStar
  have hxk_mem : x₁Seq k ∈ X₁ := pgBrIter₁_mem hne hcomp hconv J₁ approxBR₂ α hx₁₀ k
  rw [pgBrIter₂_apply, hp₂_eq]
  calc ‖approxBR₂ (x₁Seq k) - br₂ pStar.1‖
      ≤ ‖approxBR₂ (x₁Seq k) - br₂ (x₁Seq k)‖ + ‖br₂ (x₁Seq k) - br₂ pStar.1‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε + L₂ * ‖x₁Seq k - pStar.1‖ :=
        add_le_add (herr (x₁Seq k) hxk_mem) (hbr₂_lip (x₁Seq k) hxk_mem pStar.1 hp₁_mem)
    _ = L₂ * ‖x₁Seq k - pStar.1‖ + ε := add_comm _ _

/-- Upper-boundedness guard `Filter.IsBoundedUnder (· ≤ ·)` for Player 1's inexact iterate error
norms, ensuring the set of eventual upper bounds in `Filter.limsup` is nonempty. -/
theorem isBoundedUnder_norm_pgBrIter₁_approx_sub
    (hne : X₁.Nonempty) (hcomp : IsComplete X₁) (hconv : Convex ℝ X₁)
    (hJ₁ : IsStronglyConvexDiffCostOn X₁ X₂ μ J₁) (hcross : IsCrossGradLipschitzOn X₁ X₂ L₁₂ J₁)
    (hbr₂ : IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂) (hown : IsOwnGradLipschitzOn X₁ X₂ L₁ J₁)
    (hdom : L₁₂ * L₂ < μ) (hmLG : monotonicityMargin μ L₁₂ L₂ ≤ effectiveLipschitzConst L₁ L₁₂ L₂)
    (hα : α ∈ Set.Ioo 0 (maxStepsize μ L₁ L₁₂ L₂))
    (happrox : IsUniformApproxBestResponseOn X₁ X₂ ε br₂ approxBR₂) (hx₁₀ : x₁₀ ∈ X₁)
    (hpStar : IsNashEquilibrium X₁ X₂ J₁ (singletonCorrespondence br₂) pStar) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun k ↦ ‖pgBrIter₁ X₁ hne hcomp hconv J₁ approxBR₂ α x₁₀ k - pStar.1‖) :=
  isBoundedUnder_of_le_tendsto
    (norm_pgBrIter₁_approx_sub_le hne hcomp hconv hJ₁ hcross hbr₂ hown hdom hmLG hα happrox hx₁₀
      hpStar)
    (tendsto_affine_geom_envelope (contractionFactor_mem_Ico hdom hmLG hα))

/-- Coboundedness guard `Filter.IsCoboundedUnder (· ≥ ·)` for Player 1's inexact iterate error
norms. -/
theorem isCoboundedUnder_norm_pgBrIter₁_approx_sub
    (hne : X₁.Nonempty) (hcomp : IsComplete X₁) (hconv : Convex ℝ X₁)
    (hJ₁ : IsStronglyConvexDiffCostOn X₁ X₂ μ J₁) (hcross : IsCrossGradLipschitzOn X₁ X₂ L₁₂ J₁)
    (hbr₂ : IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂) (hown : IsOwnGradLipschitzOn X₁ X₂ L₁ J₁)
    (hdom : L₁₂ * L₂ < μ) (hmLG : monotonicityMargin μ L₁₂ L₂ ≤ effectiveLipschitzConst L₁ L₁₂ L₂)
    (hα : α ∈ Set.Ioo 0 (maxStepsize μ L₁ L₁₂ L₂))
    (happrox : IsUniformApproxBestResponseOn X₁ X₂ ε br₂ approxBR₂) (hx₁₀ : x₁₀ ∈ X₁)
    (hpStar : IsNashEquilibrium X₁ X₂ J₁ (singletonCorrespondence br₂) pStar) :
    IsCoboundedUnder (· ≥ ·) atTop
      (fun k ↦ ‖pgBrIter₁ X₁ hne hcomp hconv J₁ approxBR₂ α x₁₀ k - pStar.1‖) :=
  (isBoundedUnder_norm_pgBrIter₁_approx_sub hne hcomp hconv hJ₁ hcross hbr₂ hown hdom hmLG hα
    happrox hx₁₀ hpStar).isCoboundedUnder_flip

/-- Asymptotic neighborhood bound for Player 1's inexact iterates:
$\limsup_{k \to \infty} \|x_1^k - x_1^\star\| \le \frac{\alpha L_{12}}{1 - \rho(\alpha)}
\varepsilon$. -/
theorem limsup_norm_pgBrIter₁_approx_sub_le
    (hne : X₁.Nonempty) (hcomp : IsComplete X₁) (hconv : Convex ℝ X₁)
    (hJ₁ : IsStronglyConvexDiffCostOn X₁ X₂ μ J₁) (hcross : IsCrossGradLipschitzOn X₁ X₂ L₁₂ J₁)
    (hbr₂ : IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂) (hown : IsOwnGradLipschitzOn X₁ X₂ L₁ J₁)
    (hdom : L₁₂ * L₂ < μ) (hmLG : monotonicityMargin μ L₁₂ L₂ ≤ effectiveLipschitzConst L₁ L₁₂ L₂)
    (hα : α ∈ Set.Ioo 0 (maxStepsize μ L₁ L₁₂ L₂))
    (happrox : IsUniformApproxBestResponseOn X₁ X₂ ε br₂ approxBR₂) (hx₁₀ : x₁₀ ∈ X₁)
    (hpStar : IsNashEquilibrium X₁ X₂ J₁ (singletonCorrespondence br₂) pStar) :
    limsup (fun k ↦ ‖pgBrIter₁ X₁ hne hcomp hconv J₁ approxBR₂ α x₁₀ k - pStar.1‖) atTop ≤
      α * L₁₂ / (1 - contractionFactor μ L₁ L₁₂ L₂ α) * ε :=
  limsup_le_of_le_tendsto (fun _ ↦ norm_nonneg _)
    (norm_pgBrIter₁_approx_sub_le hne hcomp hconv hJ₁ hcross hbr₂ hown hdom hmLG hα happrox hx₁₀
      hpStar)
    (tendsto_affine_geom_envelope (contractionFactor_mem_Ico hdom hmLG hα))

/-- Upper-boundedness guard `Filter.IsBoundedUnder (· ≤ ·)` for Player 2's inexact reaction error
norms. -/
theorem isBoundedUnder_norm_pgBrIter₂_approx_sub
    (hne : X₁.Nonempty) (hcomp : IsComplete X₁) (hconv : Convex ℝ X₁)
    (hJ₁ : IsStronglyConvexDiffCostOn X₁ X₂ μ J₁) (hcross : IsCrossGradLipschitzOn X₁ X₂ L₁₂ J₁)
    (hbr₂ : IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂) (hown : IsOwnGradLipschitzOn X₁ X₂ L₁ J₁)
    (hdom : L₁₂ * L₂ < μ) (hmLG : monotonicityMargin μ L₁₂ L₂ ≤ effectiveLipschitzConst L₁ L₁₂ L₂)
    (hα : α ∈ Set.Ioo 0 (maxStepsize μ L₁ L₁₂ L₂))
    (happrox : IsUniformApproxBestResponseOn X₁ X₂ ε br₂ approxBR₂) (hx₁₀ : x₁₀ ∈ X₁)
    (hpStar : IsNashEquilibrium X₁ X₂ J₁ (singletonCorrespondence br₂) pStar) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun k ↦ ‖pgBrIter₂ approxBR₂ (pgBrIter₁ X₁ hne hcomp hconv J₁ approxBR₂ α x₁₀) k -
        pStar.2‖) := by
  have hL₂ : 0 ≤ L₂ := (isLipschitzBestResponseMapOn_iff.mp hbr₂).2.1
  have hu₁_bdd := isBoundedUnder_norm_pgBrIter₁_approx_sub hne hcomp hconv hJ₁ hcross hbr₂ hown
    hdom hmLG hα happrox hx₁₀ hpStar
  have hg_mono : Monotone (fun t : ℝ ↦ L₂ * t + ε) :=
    fun _ _ hab ↦ add_le_add_left (mul_le_mul_of_nonneg_left hab hL₂) ε
  exact (hg_mono.isBoundedUnder_le_comp hu₁_bdd).mono_le <|
    Eventually.of_forall (norm_pgBrIter₂_approx_sub_le hne hcomp hconv α hbr₂ happrox hx₁₀ hpStar)

/-- Coboundedness guard `Filter.IsCoboundedUnder (· ≥ ·)` for Player 2's inexact reaction error
norms. -/
theorem isCoboundedUnder_norm_pgBrIter₂_approx_sub
    (hne : X₁.Nonempty) (hcomp : IsComplete X₁) (hconv : Convex ℝ X₁)
    (hJ₁ : IsStronglyConvexDiffCostOn X₁ X₂ μ J₁) (hcross : IsCrossGradLipschitzOn X₁ X₂ L₁₂ J₁)
    (hbr₂ : IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂) (hown : IsOwnGradLipschitzOn X₁ X₂ L₁ J₁)
    (hdom : L₁₂ * L₂ < μ) (hmLG : monotonicityMargin μ L₁₂ L₂ ≤ effectiveLipschitzConst L₁ L₁₂ L₂)
    (hα : α ∈ Set.Ioo 0 (maxStepsize μ L₁ L₁₂ L₂))
    (happrox : IsUniformApproxBestResponseOn X₁ X₂ ε br₂ approxBR₂) (hx₁₀ : x₁₀ ∈ X₁)
    (hpStar : IsNashEquilibrium X₁ X₂ J₁ (singletonCorrespondence br₂) pStar) :
    IsCoboundedUnder (· ≥ ·) atTop
      (fun k ↦ ‖pgBrIter₂ approxBR₂ (pgBrIter₁ X₁ hne hcomp hconv J₁ approxBR₂ α x₁₀) k -
        pStar.2‖) :=
  (isBoundedUnder_norm_pgBrIter₂_approx_sub hne hcomp hconv hJ₁ hcross hbr₂ hown hdom hmLG hα
    happrox hx₁₀ hpStar).isCoboundedUnder_flip

/-- Asymptotic neighborhood bound for Player 2's inexact reaction sequence:
$\limsup_{k \to \infty} \|x_2^k - x_2^\star\| \le
\left(L_2 \frac{\alpha L_{12}}{1 - \rho(\alpha)} + 1\right) \varepsilon$. -/
theorem limsup_norm_pgBrIter₂_approx_sub_le
    (hne : X₁.Nonempty) (hcomp : IsComplete X₁) (hconv : Convex ℝ X₁)
    (hJ₁ : IsStronglyConvexDiffCostOn X₁ X₂ μ J₁) (hcross : IsCrossGradLipschitzOn X₁ X₂ L₁₂ J₁)
    (hbr₂ : IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂) (hown : IsOwnGradLipschitzOn X₁ X₂ L₁ J₁)
    (hdom : L₁₂ * L₂ < μ) (hmLG : monotonicityMargin μ L₁₂ L₂ ≤ effectiveLipschitzConst L₁ L₁₂ L₂)
    (hα : α ∈ Set.Ioo 0 (maxStepsize μ L₁ L₁₂ L₂))
    (happrox : IsUniformApproxBestResponseOn X₁ X₂ ε br₂ approxBR₂) (hx₁₀ : x₁₀ ∈ X₁)
    (hpStar : IsNashEquilibrium X₁ X₂ J₁ (singletonCorrespondence br₂) pStar) :
    limsup (fun k ↦ ‖pgBrIter₂ approxBR₂ (pgBrIter₁ X₁ hne hcomp hconv J₁ approxBR₂ α x₁₀) k -
        pStar.2‖) atTop ≤
      (L₂ * (α * L₁₂ / (1 - contractionFactor μ L₁ L₁₂ L₂ α)) + 1) * ε := by
  have hL₂ : 0 ≤ L₂ := (isLipschitzBestResponseMapOn_iff.mp hbr₂).2.1
  have hu₁_bdd := isBoundedUnder_norm_pgBrIter₁_approx_sub hne hcomp hconv hJ₁ hcross hbr₂ hown
    hdom hmLG hα happrox hx₁₀ hpStar
  have hpt := norm_pgBrIter₂_approx_sub_le hne hcomp hconv α hbr₂ happrox hx₁₀ hpStar
  have hlim₁ := limsup_norm_pgBrIter₁_approx_sub_le hne hcomp hconv hJ₁ hcross hbr₂ hown hdom hmLG
    hα happrox hx₁₀ hpStar
  refine (limsup_linear_le_of_pointwise hL₂ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    hu₁_bdd hpt hlim₁).trans_eq ?_
  ring

end RecursionAndLimsup

/-! ### Main robustness theorems, ambient perturbations, and perturbed-game convergence -/

section MainRobustnessTheorems

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [SeminormedAddCommGroup E₂] {X₁ : Set E₁} {X₂ : Set E₂}
  {μ L₁ L₁₂ L₂ L₂Hat α ε : ℝ} {J₁ : E₁ → E₂ → ℝ} {br₂ approxBR₂ : E₁ → E₂}
  {x₁₀ : E₁} {pStar pHatStar : E₁ × E₂}

/-- Robustness to inexact best responses under the explicit margin inequality $m \le L_G$: for
every admissible stepsize $\alpha \in (0, \alpha_{\max})$ and uniform reaction approximation error
$\varepsilon$, the inexact iterates satisfy the one-step affine contraction recursion, pointwise
reaction error bound, `IsBoundedUnder`/`IsCoboundedUnder` guards, and asymptotic $O(\varepsilon)$
`limsup` bounds for both players. -/
theorem robust_inexact_of_margin_le
    (hX₁ : IsCompactConvexFeasible X₁) (hJ₁ : IsStronglyConvexDiffCostOn X₁ X₂ μ J₁)
    (hJ₁_cross : IsCrossGradLipschitzOn X₁ X₂ L₁₂ J₁)
    (hbr₂ : IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂)
    (hJ₁_own : IsOwnGradLipschitzOn X₁ X₂ L₁ J₁) (hdom : L₁₂ * L₂ < μ)
    (hmLG : monotonicityMargin μ L₁₂ L₂ ≤ effectiveLipschitzConst L₁ L₁₂ L₂)
    (hα : α ∈ Set.Ioo 0 (maxStepsize μ L₁ L₁₂ L₂))
    (happrox : IsUniformApproxBestResponseOn X₁ X₂ ε br₂ approxBR₂)
    (hx₁₀ : x₁₀ ∈ X₁) (hpStar : IsNashEquilibrium X₁ X₂ J₁ (singletonCorrespondence br₂) pStar) :
    let x₁Seq := pgBrIter₁ X₁ (isCompactConvexFeasible_iff.mp hX₁).1
      (isCompactConvexFeasible_iff.mp hX₁).2.2.isComplete
      (isCompactConvexFeasible_iff.mp hX₁).2.1 J₁ approxBR₂ α x₁₀
    contractionFactor μ L₁ L₁₂ L₂ α ∈ Set.Ico 0 1 ∧
      (∀ k, ‖x₁Seq (k + 1) - pStar.1‖ ≤
        contractionFactor μ L₁ L₁₂ L₂ α * ‖x₁Seq k - pStar.1‖ + α * L₁₂ * ε) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ‖x₁Seq k - pStar.1‖) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun k ↦ ‖x₁Seq k - pStar.1‖) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖x₁Seq k - pStar.1‖) ∧
      limsup (fun k ↦ ‖x₁Seq k - pStar.1‖) atTop ≤
        α * L₁₂ / (1 - contractionFactor μ L₁ L₁₂ L₂ α) * ε ∧
      (∀ k, ‖pgBrIter₂ approxBR₂ x₁Seq k - pStar.2‖ ≤ L₂ * ‖x₁Seq k - pStar.1‖ + ε) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ‖pgBrIter₂ approxBR₂ x₁Seq k - pStar.2‖) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun k ↦ ‖pgBrIter₂ approxBR₂ x₁Seq k - pStar.2‖) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖pgBrIter₂ approxBR₂ x₁Seq k - pStar.2‖) ∧
      limsup (fun k ↦ ‖pgBrIter₂ approxBR₂ x₁Seq k - pStar.2‖) atTop ≤
        (L₂ * (α * L₁₂ / (1 - contractionFactor μ L₁ L₁₂ L₂ α)) + 1) * ε := by
  have hne := (isCompactConvexFeasible_iff.mp hX₁).1
  have hcomp := (isCompactConvexFeasible_iff.mp hX₁).2.2.isComplete
  have hconv := (isCompactConvexFeasible_iff.mp hX₁).2.1
  exact ⟨contractionFactor_mem_Ico hdom hmLG hα,
    norm_pgBrIter₁_approx_succ_sub_le hne hcomp hconv hJ₁ hJ₁_cross hbr₂ hJ₁_own hdom hmLG hα
      happrox hx₁₀ hpStar,
    isBoundedUnder_norm_pgBrIter₁_approx_sub hne hcomp hconv hJ₁ hJ₁_cross hbr₂ hJ₁_own hdom hmLG
      hα happrox hx₁₀ hpStar,
    isCoboundedUnder_le_norm_pgBrIter₁_approx_sub hne hcomp hconv J₁ approxBR₂ α x₁₀ pStar,
    isCoboundedUnder_norm_pgBrIter₁_approx_sub hne hcomp hconv hJ₁ hJ₁_cross hbr₂ hJ₁_own hdom
      hmLG hα happrox hx₁₀ hpStar,
    limsup_norm_pgBrIter₁_approx_sub_le hne hcomp hconv hJ₁ hJ₁_cross hbr₂ hJ₁_own hdom hmLG hα
      happrox hx₁₀ hpStar,
    norm_pgBrIter₂_approx_sub_le hne hcomp hconv α hbr₂ happrox hx₁₀ hpStar,
    isBoundedUnder_norm_pgBrIter₂_approx_sub hne hcomp hconv hJ₁ hJ₁_cross hbr₂ hJ₁_own hdom hmLG
      hα happrox hx₁₀ hpStar,
    isCoboundedUnder_le_norm_pgBrIter₂_approx_sub hne hcomp hconv J₁ approxBR₂ α x₁₀ pStar,
    isCoboundedUnder_norm_pgBrIter₂_approx_sub hne hcomp hconv hJ₁ hJ₁_cross hbr₂ hJ₁_own hdom
      hmLG hα happrox hx₁₀ hpStar,
    limsup_norm_pgBrIter₂_approx_sub_le hne hcomp hconv hJ₁ hJ₁_cross hbr₂ hJ₁_own hdom hmLG hα
      happrox hx₁₀ hpStar⟩

/-- **Robustness to inexact best response** on a nontrivial compact convex feasible set $X_1$:
under strong convexity ($\mu > 0$), cross-gradient Lipschitzness ($L_{12} \ge 0$), single-valued
Lipschitz best responses ($L_2 \ge 0$), own-gradient $L_1$-smoothness, coupling dominance
$L_{12} L_2 < \mu$, $\alpha \in (0, \alpha_{\max})$, and uniform reaction error $\varepsilon$,
both players' iterates remain practically stable and asymptotically enter $O(\varepsilon)$
neighborhoods of the exact Nash equilibrium $p^\star$. -/
theorem robust_inexact [SMul ℝ E₂]
    (hX₁ : IsCompactConvexFeasible X₁) (hX₁_nt : X₁.Nontrivial) (hX₂ : IsCompactConvexFeasible X₂)
    (hJ₁ : IsStronglyConvexDiffCostOn X₁ X₂ μ J₁)
    (hJ₁_cross : IsCrossGradLipschitzOn X₁ X₂ L₁₂ J₁)
    (hbr₂ : IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂)
    (hJ₁_own : IsOwnGradLipschitzOn X₁ X₂ L₁ J₁) (hdom : L₁₂ * L₂ < μ)
    (hα : α ∈ Set.Ioo 0 (maxStepsize μ L₁ L₁₂ L₂))
    (happrox : IsUniformApproxBestResponseOn X₁ X₂ ε br₂ approxBR₂)
    (hx₁₀ : x₁₀ ∈ X₁) (hpStar : IsNashEquilibrium X₁ X₂ J₁ (singletonCorrespondence br₂) pStar) :
    let x₁Seq := pgBrIter₁ X₁ (isCompactConvexFeasible_iff.mp hX₁).1
      (isCompactConvexFeasible_iff.mp hX₁).2.2.isComplete
      (isCompactConvexFeasible_iff.mp hX₁).2.1 J₁ approxBR₂ α x₁₀
    contractionFactor μ L₁ L₁₂ L₂ α ∈ Set.Ico 0 1 ∧
      (∀ k, ‖x₁Seq (k + 1) - pStar.1‖ ≤
        contractionFactor μ L₁ L₁₂ L₂ α * ‖x₁Seq k - pStar.1‖ + α * L₁₂ * ε) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ‖x₁Seq k - pStar.1‖) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun k ↦ ‖x₁Seq k - pStar.1‖) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖x₁Seq k - pStar.1‖) ∧
      limsup (fun k ↦ ‖x₁Seq k - pStar.1‖) atTop ≤
        α * L₁₂ / (1 - contractionFactor μ L₁ L₁₂ L₂ α) * ε ∧
      (∀ k, ‖pgBrIter₂ approxBR₂ x₁Seq k - pStar.2‖ ≤ L₂ * ‖x₁Seq k - pStar.1‖ + ε) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ‖pgBrIter₂ approxBR₂ x₁Seq k - pStar.2‖) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun k ↦ ‖pgBrIter₂ approxBR₂ x₁Seq k - pStar.2‖) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖pgBrIter₂ approxBR₂ x₁Seq k - pStar.2‖) ∧
      limsup (fun k ↦ ‖pgBrIter₂ approxBR₂ x₁Seq k - pStar.2‖) atTop ≤
        (L₂ * (α * L₁₂ / (1 - contractionFactor μ L₁ L₁₂ L₂ α)) + 1) * ε := by
  have hμL₁ :=
    le_ownGradLipschitz_of_nontrivial hX₁_nt (isCompactConvexFeasible_iff.mp hX₂).1 hJ₁ hJ₁_own
  have hmLG := monotonicityMargin_le_effectiveLipschitzConst hμL₁
    (isCrossGradLipschitzOn_iff.mp hJ₁_cross).1 (isLipschitzBestResponseMapOn_iff.mp hbr₂).2.1
  exact robust_inexact_of_margin_le hX₁ hJ₁ hJ₁_cross hbr₂ hJ₁_own hdom hmLG hα happrox hx₁₀
    hpStar

private theorem robust_inexact_superset_aux
    (hne : X₁.Nonempty) (hcomp : IsComplete X₁) (hconv : Convex ℝ X₁) {X₂' : Set E₂}
    (hX₂_sub : X₂ ⊆ X₂') (hJ₁ : IsStronglyConvexDiffCostOn X₁ X₂ μ J₁)
    (hJ₁_cross : IsCrossGradLipschitzOn X₁ X₂' L₁₂ J₁)
    (hbr₂ : IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂)
    (hJ₁_own : IsOwnGradLipschitzOn X₁ X₂ L₁ J₁) (hdom : L₁₂ * L₂ < μ)
    (hmLG : monotonicityMargin μ L₁₂ L₂ ≤ effectiveLipschitzConst L₁ L₁₂ L₂)
    (hα : α ∈ Set.Ioo 0 (maxStepsize μ L₁ L₁₂ L₂))
    (happrox : IsUniformApproxBestResponseOn X₁ X₂' ε br₂ approxBR₂)
    (hx₁₀ : x₁₀ ∈ X₁) (hpStar : IsNashEquilibrium X₁ X₂ J₁ (singletonCorrespondence br₂) pStar) :
    let uSeq := pgBrIter₁ X₁ hne hcomp hconv J₁ approxBR₂ α x₁₀
    contractionFactor μ L₁ L₁₂ L₂ α ∈ Set.Ico 0 1 ∧
      (∀ k, ‖uSeq (k + 1) - pStar.1‖ ≤
        contractionFactor μ L₁ L₁₂ L₂ α * ‖uSeq k - pStar.1‖ + α * L₁₂ * ε) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ‖uSeq k - pStar.1‖) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun k ↦ ‖uSeq k - pStar.1‖) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖uSeq k - pStar.1‖) ∧
      limsup (fun k ↦ ‖uSeq k - pStar.1‖) atTop ≤ inexactRadius₁ μ L₁ L₁₂ L₂ α ε ∧
      (∀ k, ‖pgBrIter₂ approxBR₂ uSeq k - pStar.2‖ ≤ L₂ * ‖uSeq k - pStar.1‖ + ε) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ‖pgBrIter₂ approxBR₂ uSeq k - pStar.2‖) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun k ↦ ‖pgBrIter₂ approxBR₂ uSeq k - pStar.2‖) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖pgBrIter₂ approxBR₂ uSeq k - pStar.2‖) ∧
      limsup (fun k ↦ ‖pgBrIter₂ approxBR₂ uSeq k - pStar.2‖) atTop ≤
        inexactRadius₂ μ L₁ L₁₂ L₂ α ε := by
  let uSeq := pgBrIter₁ X₁ hne hcomp hconv J₁ approxBR₂ α x₁₀
  obtain ⟨hmaps, hL₂_nn, hbr₂_lip⟩ := isLipschitzBestResponseMapOn_iff.mp hbr₂
  have hJ₁_cross_X₂ := hJ₁_cross.mono_right hX₂_sub
  have hρ := contractionFactor_mem_Ico hdom hmLG hα
  have hq := contractionSq_nonneg (monotonicityMargin_pos hdom) hmLG α
  have hp₁_mem : pStar.1 ∈ X₁ := (isNashEquilibrium_iff.mp hpStar).1
  have hfix := pgBrStep_fst_eq_of_isNashEquilibrium hne hcomp hconv hα.1 hJ₁ hmaps hpStar
  have hmaps' : Set.MapsTo br₂ X₁ X₂' := hmaps.mono_right hX₂_sub
  have hrec : ∀ k, ‖uSeq (k + 1) - pStar.1‖ ≤
      contractionFactor μ L₁ L₁₂ L₂ α * ‖uSeq k - pStar.1‖ + α * L₁₂ * ε := fun k ↦ by
    have hxk_mem : uSeq k ∈ X₁ := pgBrIter₁_mem hne hcomp hconv J₁ approxBR₂ α hx₁₀ k
    calc ‖uSeq (k + 1) - pStar.1‖
        = ‖pgBrStep X₁ hne hcomp hconv J₁ approxBR₂ α (uSeq k) -
            pgBrStep X₁ hne hcomp hconv J₁ br₂ α pStar.1‖ := by
          change ‖pgBrIter₁ X₁ hne hcomp hconv J₁ approxBR₂ α x₁₀ (k + 1) - pStar.1‖ = _
          rw [pgBrIter₁_succ, hfix]
      _ ≤ ‖pgBrStep X₁ hne hcomp hconv J₁ approxBR₂ α (uSeq k) -
            pgBrStep X₁ hne hcomp hconv J₁ br₂ α (uSeq k)‖ +
          ‖pgBrStep X₁ hne hcomp hconv J₁ br₂ α (uSeq k) -
            pgBrStep X₁ hne hcomp hconv J₁ br₂ α pStar.1‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ α * L₁₂ * ε + contractionFactor μ L₁ L₁₂ L₂ α * ‖uSeq k - pStar.1‖ :=
          add_le_add
            (norm_pgBrStep_approx_sub_le hne hcomp hconv hJ₁_cross hmaps' happrox hα.1.le hxk_mem)
            (norm_pgBrStep_sub_le hne hcomp hconv hJ₁ hJ₁_cross_X₂ hbr₂ hJ₁_own hα.1.le hq hxk_mem
              hp₁_mem)
      _ = contractionFactor μ L₁ L₁₂ L₂ α * ‖uSeq k - pStar.1‖ + α * L₁₂ * ε := add_comm _ _
  have hclosed : ∀ k, ‖uSeq k - pStar.1‖ ≤
      contractionFactor μ L₁ L₁₂ L₂ α ^ k * ‖x₁₀ - pStar.1‖ +
        (1 - contractionFactor μ L₁ L₁₂ L₂ α ^ k) /
          (1 - contractionFactor μ L₁ L₁₂ L₂ α) * (α * L₁₂ * ε) := fun k ↦ by
    simpa only [uSeq, pgBrIter₁_zero] using
      affine_geom_rec_closed_le (u := fun n ↦ ‖uSeq n - pStar.1‖) hρ hrec k
  have htend_env := tendsto_affine_geom_envelope
    (u₀ := ‖x₁₀ - pStar.1‖) (α := α) (L₁₂ := L₁₂) (ε := ε) hρ
  have hu₁_bdd := isBoundedUnder_of_le_tendsto hclosed htend_env
  have hlim₁ : limsup (fun k ↦ ‖uSeq k - pStar.1‖) atTop ≤ inexactRadius₁ μ L₁ L₁₂ L₂ α ε := by
    rw [inexactRadius₁_def]
    exact limsup_le_of_le_tendsto (fun _ ↦ norm_nonneg _) hclosed htend_env
  have hbr₂' : IsLipschitzBestResponseMapOn X₁ X₂' L₂ br₂ :=
    isLipschitzBestResponseMapOn_iff.mpr ⟨hmaps', hL₂_nn, hbr₂_lip⟩
  obtain ⟨_, hp₂_eq, hmin⟩ := (isNashEquilibrium_singletonCorrespondence_iff hmaps).mp hpStar
  have hpStar' : IsNashEquilibrium X₁ X₂' J₁ (singletonCorrespondence br₂) pStar :=
    (isNashEquilibrium_singletonCorrespondence_iff hmaps').mpr ⟨hp₁_mem, hp₂_eq, hmin⟩
  have hx₂_bound := norm_pgBrIter₂_approx_sub_le hne hcomp hconv α hbr₂' happrox hx₁₀ hpStar'
  have hg_mono : Monotone (fun t : ℝ ↦ L₂ * t + ε) :=
    fun _ _ hab ↦ add_le_add_left (mul_le_mul_of_nonneg_left hab hL₂_nn) ε
  have hu₂_bdd :=
    (hg_mono.isBoundedUnder_le_comp hu₁_bdd).mono_le (Eventually.of_forall hx₂_bound)
  have hlim₂ : limsup (fun k ↦ ‖pgBrIter₂ approxBR₂ uSeq k - pStar.2‖) atTop ≤
      inexactRadius₂ μ L₁ L₁₂ L₂ α ε := by
    rw [inexactRadius₂_eq]
    exact limsup_linear_le_of_pointwise hL₂_nn (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      hu₁_bdd hx₂_bound hlim₁
  exact ⟨hρ, hrec, hu₁_bdd,
    isCoboundedUnder_le_norm_pgBrIter₁_approx_sub hne hcomp hconv J₁ approxBR₂ α x₁₀ pStar,
    hu₁_bdd.isCoboundedUnder_flip, hlim₁, hx₂_bound, hu₂_bdd,
    isCoboundedUnder_le_norm_pgBrIter₂_approx_sub hne hcomp hconv J₁ approxBR₂ α x₁₀ pStar,
    hu₂_bdd.isCoboundedUnder_flip, hlim₂⟩

/-- Robustness to inexact best responses with an arbitrary codomain superset $\widetilde{X}_2
\supseteq X_2$ under the explicit margin inequality $m \le L_G$, generalizing `robust_inexact` to
$\widehat{\mathrm{br}}_2 : X_1 \to \widetilde{X}_2$ whenever cross-gradient $L_{12}$-Lipschitzness
holds on $\widetilde{X}_2$. -/
theorem robust_inexact_superset_of_margin_le {X₂' : Set E₂}
    (hX₁ : IsCompactConvexFeasible X₁) (hX₂_sub : X₂ ⊆ X₂')
    (hJ₁ : IsStronglyConvexDiffCostOn X₁ X₂ μ J₁)
    (hJ₁_cross : IsCrossGradLipschitzOn X₁ X₂' L₁₂ J₁)
    (hbr₂ : IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂)
    (hJ₁_own : IsOwnGradLipschitzOn X₁ X₂ L₁ J₁) (hdom : L₁₂ * L₂ < μ)
    (hmLG : monotonicityMargin μ L₁₂ L₂ ≤ effectiveLipschitzConst L₁ L₁₂ L₂)
    (hα : α ∈ Set.Ioo 0 (maxStepsize μ L₁ L₁₂ L₂))
    (happrox : IsUniformApproxBestResponseOn X₁ X₂' ε br₂ approxBR₂)
    (hx₁₀ : x₁₀ ∈ X₁) (hpStar : IsNashEquilibrium X₁ X₂ J₁ (singletonCorrespondence br₂) pStar) :
    let seq₁ := pgBrIter₁ X₁ (isCompactConvexFeasible_iff.mp hX₁).1
      (isCompactConvexFeasible_iff.mp hX₁).2.2.isComplete
      (isCompactConvexFeasible_iff.mp hX₁).2.1 J₁ approxBR₂ α x₁₀
    contractionFactor μ L₁ L₁₂ L₂ α ∈ Set.Ico 0 1 ∧
      (∀ k, ‖seq₁ (k + 1) - pStar.1‖ ≤
        contractionFactor μ L₁ L₁₂ L₂ α * ‖seq₁ k - pStar.1‖ + α * L₁₂ * ε) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ‖seq₁ k - pStar.1‖) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun k ↦ ‖seq₁ k - pStar.1‖) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖seq₁ k - pStar.1‖) ∧
      limsup (fun k ↦ ‖seq₁ k - pStar.1‖) atTop ≤ inexactRadius₁ μ L₁ L₁₂ L₂ α ε ∧
      (∀ k, ‖pgBrIter₂ approxBR₂ seq₁ k - pStar.2‖ ≤ L₂ * ‖seq₁ k - pStar.1‖ + ε) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ‖pgBrIter₂ approxBR₂ seq₁ k - pStar.2‖) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun k ↦ ‖pgBrIter₂ approxBR₂ seq₁ k - pStar.2‖) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖pgBrIter₂ approxBR₂ seq₁ k - pStar.2‖) ∧
      limsup (fun k ↦ ‖pgBrIter₂ approxBR₂ seq₁ k - pStar.2‖) atTop ≤
        inexactRadius₂ μ L₁ L₁₂ L₂ α ε :=
  robust_inexact_superset_aux (isCompactConvexFeasible_iff.mp hX₁).1
    (isCompactConvexFeasible_iff.mp hX₁).2.2.isComplete
    (isCompactConvexFeasible_iff.mp hX₁).2.1 hX₂_sub hJ₁ hJ₁_cross hbr₂ hJ₁_own hdom hmLG hα
    happrox hx₁₀ hpStar

/-- **Robustness to inexact best response** with an arbitrary codomain superset
$\widetilde{X}_2 \supseteq X_2$ on a nontrivial compact convex feasible set $X_1$: extends
`robust_inexact` to $\widehat{\mathrm{br}}_2 : X_1 \to \widetilde{X}_2$ when
$\nabla_{x_1} J_1(x_1, \cdot)$ is $L_{12}$-Lipschitz on $\widetilde{X}_2$. -/
theorem robust_inexact_superset [SMul ℝ E₂] {X₂' : Set E₂}
    (hX₁ : IsCompactConvexFeasible X₁) (hX₁_nt : X₁.Nontrivial) (hX₂ : IsCompactConvexFeasible X₂)
    (hX₂_sub : X₂ ⊆ X₂') (hJ₁ : IsStronglyConvexDiffCostOn X₁ X₂ μ J₁)
    (hJ₁_cross : IsCrossGradLipschitzOn X₁ X₂' L₁₂ J₁)
    (hbr₂ : IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂)
    (hJ₁_own : IsOwnGradLipschitzOn X₁ X₂ L₁ J₁) (hdom : L₁₂ * L₂ < μ)
    (hα : α ∈ Set.Ioo 0 (maxStepsize μ L₁ L₁₂ L₂))
    (happrox : IsUniformApproxBestResponseOn X₁ X₂' ε br₂ approxBR₂)
    (hx₁₀ : x₁₀ ∈ X₁) (hpStar : IsNashEquilibrium X₁ X₂ J₁ (singletonCorrespondence br₂) pStar) :
    let seq₁ := pgBrIter₁ X₁ (isCompactConvexFeasible_iff.mp hX₁).1
      (isCompactConvexFeasible_iff.mp hX₁).2.2.isComplete
      (isCompactConvexFeasible_iff.mp hX₁).2.1 J₁ approxBR₂ α x₁₀
    contractionFactor μ L₁ L₁₂ L₂ α ∈ Set.Ico 0 1 ∧
      (∀ k, ‖seq₁ (k + 1) - pStar.1‖ ≤
        contractionFactor μ L₁ L₁₂ L₂ α * ‖seq₁ k - pStar.1‖ + α * L₁₂ * ε) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ‖seq₁ k - pStar.1‖) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun k ↦ ‖seq₁ k - pStar.1‖) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖seq₁ k - pStar.1‖) ∧
      limsup (fun k ↦ ‖seq₁ k - pStar.1‖) atTop ≤ inexactRadius₁ μ L₁ L₁₂ L₂ α ε ∧
      (∀ k, ‖pgBrIter₂ approxBR₂ seq₁ k - pStar.2‖ ≤ L₂ * ‖seq₁ k - pStar.1‖ + ε) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ‖pgBrIter₂ approxBR₂ seq₁ k - pStar.2‖) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun k ↦ ‖pgBrIter₂ approxBR₂ seq₁ k - pStar.2‖) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖pgBrIter₂ approxBR₂ seq₁ k - pStar.2‖) ∧
      limsup (fun k ↦ ‖pgBrIter₂ approxBR₂ seq₁ k - pStar.2‖) atTop ≤
        inexactRadius₂ μ L₁ L₁₂ L₂ α ε := by
  have hμL₁ :=
    le_ownGradLipschitz_of_nontrivial hX₁_nt (isCompactConvexFeasible_iff.mp hX₂).1 hJ₁ hJ₁_own
  have hmLG := monotonicityMargin_le_effectiveLipschitzConst hμL₁
    (isCrossGradLipschitzOn_iff.mp (hJ₁_cross.mono_right hX₂_sub)).1
    (isLipschitzBestResponseMapOn_iff.mp hbr₂).2.1
  exact robust_inexact_superset_of_margin_le hX₁ hX₂_sub hJ₁ hJ₁_cross hbr₂ hJ₁_own hdom hmLG hα
    happrox hx₁₀ hpStar

/-- Ambient cross-Lipschitz robustness on a nontrivial complete convex feasible set $X_1$ and
nonempty $X_2$, removing $\widehat{\mathrm{br}}_2(X_1) \subseteq X_2$ when $\nabla_{x_1} J_1$ is
$L_{12}$-Lipschitz in $x_2$ across all of $E_2$, with asymptotic error bounds expressed via
`inexactRadius₁` and `inexactRadius₂`. -/
theorem robust_inexact_univ
    (hne : X₁.Nonempty) (hcomp : IsComplete X₁) (hconv : Convex ℝ X₁)
    (hX₁_nt : X₁.Nontrivial) (hX₂_ne : X₂.Nonempty)
    (hJ₁ : IsStronglyConvexDiffCostOn X₁ X₂ μ J₁)
    (hJ₁_cross_univ : IsCrossGradLipschitzOn X₁ Set.univ L₁₂ J₁)
    (hbr₂ : IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂)
    (hJ₁_own : IsOwnGradLipschitzOn X₁ X₂ L₁ J₁) (hdom : L₁₂ * L₂ < μ)
    (hα : α ∈ Set.Ioo 0 (maxStepsize μ L₁ L₁₂ L₂))
    (herr : ∀ x₁ ∈ X₁, ‖approxBR₂ x₁ - br₂ x₁‖ ≤ ε)
    (hx₁₀ : x₁₀ ∈ X₁) (hpStar : IsNashEquilibrium X₁ X₂ J₁ (singletonCorrespondence br₂) pStar) :
    let uSeq := pgBrIter₁ X₁ hne hcomp hconv J₁ approxBR₂ α x₁₀
    contractionFactor μ L₁ L₁₂ L₂ α ∈ Set.Ico 0 1 ∧
      (∀ k, ‖uSeq (k + 1) - pStar.1‖ ≤
        contractionFactor μ L₁ L₁₂ L₂ α * ‖uSeq k - pStar.1‖ + α * L₁₂ * ε) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ‖uSeq k - pStar.1‖) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun k ↦ ‖uSeq k - pStar.1‖) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖uSeq k - pStar.1‖) ∧
      limsup (fun k ↦ ‖uSeq k - pStar.1‖) atTop ≤ inexactRadius₁ μ L₁ L₁₂ L₂ α ε ∧
      (∀ k, ‖pgBrIter₂ approxBR₂ uSeq k - pStar.2‖ ≤ L₂ * ‖uSeq k - pStar.1‖ + ε) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ‖pgBrIter₂ approxBR₂ uSeq k - pStar.2‖) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun k ↦ ‖pgBrIter₂ approxBR₂ uSeq k - pStar.2‖) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖pgBrIter₂ approxBR₂ uSeq k - pStar.2‖) ∧
      limsup (fun k ↦ ‖pgBrIter₂ approxBR₂ uSeq k - pStar.2‖) atTop ≤
        inexactRadius₂ μ L₁ L₁₂ L₂ α ε := by
  have hmLG := monotonicityMargin_le_effectiveLipschitzConst
    (le_ownGradLipschitz_of_nontrivial hX₁_nt hX₂_ne hJ₁ hJ₁_own)
    (isCrossGradLipschitzOn_iff.mp (hJ₁_cross_univ.mono_right (Set.subset_univ X₂))).1
    (isLipschitzBestResponseMapOn_iff.mp hbr₂).2.1
  have happrox_univ : IsUniformApproxBestResponseOn X₁ Set.univ ε br₂ approxBR₂ :=
    isUniformApproxBestResponseOn_iff.mpr ⟨Set.mapsTo_univ approxBR₂ X₁, herr⟩
  exact robust_inexact_superset_aux hne hcomp hconv (Set.subset_univ X₂) hJ₁ hJ₁_cross_univ hbr₂
    hJ₁_own hdom hmLG hα happrox_univ hx₁₀ hpStar

/-- Additive-perturbation corollary for an oracle perturbed by a constant bias $d \in E_2$ with
$\|d\| \le \varepsilon$ ($\widehat{\mathrm{br}}_2(x_1) = \mathrm{br}_2(x_1) + d$), establishing
guarded asymptotic neighborhood bounds `inexactRadius₁` and `inexactRadius₂`. -/
theorem robust_inexact_add_const [SMul ℝ E₂] {d : E₂}
    (hX₁ : IsCompactConvexFeasible X₁) (hX₁_nt : X₁.Nontrivial) (hX₂ : IsCompactConvexFeasible X₂)
    (hJ₁ : IsStronglyConvexDiffCostOn X₁ X₂ μ J₁)
    (hJ₁_cross_univ : IsCrossGradLipschitzOn X₁ Set.univ L₁₂ J₁)
    (hbr₂ : IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂)
    (hJ₁_own : IsOwnGradLipschitzOn X₁ X₂ L₁ J₁) (hdom : L₁₂ * L₂ < μ)
    (hα : α ∈ Set.Ioo 0 (maxStepsize μ L₁ L₁₂ L₂)) (hd : ‖d‖ ≤ ε)
    (hx₁₀ : x₁₀ ∈ X₁) (hpStar : IsNashEquilibrium X₁ X₂ J₁ (singletonCorrespondence br₂) pStar) :
    let uSeq := pgBrIter₁ X₁ (isCompactConvexFeasible_iff.mp hX₁).1
      (isCompactConvexFeasible_iff.mp hX₁).2.2.isComplete
      (isCompactConvexFeasible_iff.mp hX₁).2.1 J₁ (fun x₁ ↦ br₂ x₁ + d) α x₁₀
    IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ‖uSeq k - pStar.1‖) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun k ↦ ‖uSeq k - pStar.1‖) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖uSeq k - pStar.1‖) ∧
      limsup (fun k ↦ ‖uSeq k - pStar.1‖) atTop ≤ inexactRadius₁ μ L₁ L₁₂ L₂ α ε ∧
      IsBoundedUnder (· ≤ ·) atTop
        (fun k ↦ ‖pgBrIter₂ (fun x₁ ↦ br₂ x₁ + d) uSeq k - pStar.2‖) ∧
      IsCoboundedUnder (· ≤ ·) atTop
        (fun k ↦ ‖pgBrIter₂ (fun x₁ ↦ br₂ x₁ + d) uSeq k - pStar.2‖) ∧
      IsCoboundedUnder (· ≥ ·) atTop
        (fun k ↦ ‖pgBrIter₂ (fun x₁ ↦ br₂ x₁ + d) uSeq k - pStar.2‖) ∧
      limsup (fun k ↦ ‖pgBrIter₂ (fun x₁ ↦ br₂ x₁ + d) uSeq k - pStar.2‖) atTop ≤
        inexactRadius₂ μ L₁ L₁₂ L₂ α ε := by
  have h := robust_inexact_univ (approxBR₂ := fun x₁ ↦ br₂ x₁ + d)
    (isCompactConvexFeasible_iff.mp hX₁).1 (isCompactConvexFeasible_iff.mp hX₁).2.2.isComplete
    (isCompactConvexFeasible_iff.mp hX₁).2.1 hX₁_nt (isCompactConvexFeasible_iff.mp hX₂).1 hJ₁
    hJ₁_cross_univ hbr₂ hJ₁_own hdom hα (fun _ _ ↦ by simpa only [add_sub_cancel_left] using hd)
    hx₁₀ hpStar
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩

/-- Variational-inequality sensitivity bound between a Nash equilibrium $\hat{p}^\star$ of the
perturbed game induced by $\widehat{\mathrm{br}}_2$ and the exact Nash equilibrium $p^\star$:
$\|\hat{x}_1^\star - x_1^\star\| \le \frac{L_{12}}{\mu - L_{12} L_2} \varepsilon$. -/
theorem norm_perturbed_nash_fst_sub_le
    (hJ₁ : IsStronglyConvexDiffCostOn X₁ X₂ μ J₁) (hcross : IsCrossGradLipschitzOn X₁ X₂ L₁₂ J₁)
    (hbr₂ : IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂) (hdom : L₁₂ * L₂ < μ)
    (happrox : IsUniformApproxBestResponseOn X₁ X₂ ε br₂ approxBR₂)
    (hpStar : IsNashEquilibrium X₁ X₂ J₁ (singletonCorrespondence br₂) pStar)
    (hpHatStar : IsNashEquilibrium X₁ X₂ J₁ (singletonCorrespondence approxBR₂) pHatStar) :
    ‖pHatStar.1 - pStar.1‖ ≤ L₁₂ / monotonicityMargin μ L₁₂ L₂ * ε := by
  have hmaps : Set.MapsTo br₂ X₁ X₂ := (isLipschitzBestResponseMapOn_iff.mp hbr₂).1
  have hmaps_hat : Set.MapsTo approxBR₂ X₁ X₂ := (isUniformApproxBestResponseOn_iff.mp happrox).1
  obtain ⟨hp₁, _, hp_min⟩ := (isNashEquilibrium_singletonCorrespondence_iff hmaps).mp hpStar
  obtain ⟨hq₁, _, hq_min⟩ :=
    (isNashEquilibrium_singletonCorrespondence_iff hmaps_hat).mp hpHatStar
  have hconv := (isContConvexCostOn_iff.mp hJ₁.isContConvexCostOn).2
  have hdiff := (isStronglyConvexDiffCostOn_iff.mp hJ₁).2.2.1
  have hfoc_p := (mem_player1BestResponse_iff_inner_nonneg (hconv _ (hmaps hp₁)) hp₁
    (hdiff _ (hmaps hp₁) pStar.1 hp₁)).mp (mem_player1BestResponse_iff.mpr ⟨hp₁, hp_min⟩)
    pHatStar.1 hq₁
  have hfoc_q := (mem_player1BestResponse_iff_inner_nonneg (hconv _ (hmaps_hat hq₁)) hq₁
    (hdiff _ (hmaps_hat hq₁) pHatStar.1 hq₁)).mp (mem_player1BestResponse_iff.mpr ⟨hq₁, hq_min⟩)
    pStar.1 hp₁
  have hfoc_sum : inner ℝ (effectiveGradOp J₁ approxBR₂ pHatStar.1 -
      effectiveGradOp J₁ br₂ pStar.1) (pHatStar.1 - pStar.1) ≤ 0 := by
    rw [effectiveGradOp_apply, effectiveGradOp_apply, inner_sub_left]
    rw [show pStar.1 - pHatStar.1 = -(pHatStar.1 - pStar.1) by abel, inner_neg_right] at hfoc_q
    linarith
  have hsplit : effectiveGradOp J₁ approxBR₂ pHatStar.1 - effectiveGradOp J₁ br₂ pStar.1 =
      (effectiveGradOp J₁ approxBR₂ pHatStar.1 - effectiveGradOp J₁ br₂ pHatStar.1) +
        (effectiveGradOp J₁ br₂ pHatStar.1 - effectiveGradOp J₁ br₂ pStar.1) := by abel
  rw [hsplit, inner_add_left] at hfoc_sum
  have hmono := inner_effectiveGradOp_sub_ge hJ₁ hcross hbr₂ hq₁ hp₁
  set Δ := effectiveGradOp J₁ approxBR₂ pHatStar.1 - effectiveGradOp J₁ br₂ pHatStar.1
  have hΔ_le : ‖Δ‖ ≤ L₁₂ * ε := norm_effectiveGradOp_approx_sub_le hcross hmaps happrox hq₁
  have hcs : -inner ℝ Δ (pHatStar.1 - pStar.1) ≤ L₁₂ * ε * ‖pHatStar.1 - pStar.1‖ := by
    calc -inner ℝ Δ (pHatStar.1 - pStar.1)
        = inner ℝ (-Δ) (pHatStar.1 - pStar.1) := (inner_neg_left _ _).symm
      _ ≤ ‖-Δ‖ * ‖pHatStar.1 - pStar.1‖ := real_inner_le_norm _ _
      _ = ‖Δ‖ * ‖pHatStar.1 - pStar.1‖ := by rw [norm_neg]
      _ ≤ L₁₂ * ε * ‖pHatStar.1 - pStar.1‖ := mul_le_mul_of_nonneg_right hΔ_le (norm_nonneg _)
  have hquad : monotonicityMargin μ L₁₂ L₂ * ‖pHatStar.1 - pStar.1‖ ^ 2 ≤
      L₁₂ * ε * ‖pHatStar.1 - pStar.1‖ := by linarith
  have hm_pos : 0 < monotonicityMargin μ L₁₂ L₂ := monotonicityMargin_pos hdom
  have hε_nn : 0 ≤ ε := nonneg_of_isUniformApproxBestResponseOn ⟨pHatStar.1, hq₁⟩ happrox
  have hL₁₂_nn : 0 ≤ L₁₂ := (isCrossGradLipschitzOn_iff.mp hcross).1
  rcases eq_or_lt_of_le (norm_nonneg (pHatStar.1 - pStar.1)) with hzero | hpos
  · rw [← hzero]; positivity
  · have hlin : monotonicityMargin μ L₁₂ L₂ * ‖pHatStar.1 - pStar.1‖ ≤ L₁₂ * ε := by
      nlinarith [sq ‖pHatStar.1 - pStar.1‖]
    rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos, mul_comm]; exact hlin

/-- Stepsize-dependent fixed-point sensitivity bound between a perturbed Nash equilibrium
$\hat{p}^\star$ and the exact Nash equilibrium $p^\star$:
$\|\hat{x}_1^\star - x_1^\star\| \le \frac{\alpha L_{12}}{1 - \rho(\alpha)} \varepsilon$. -/
theorem norm_perturbed_nash_fst_sub_le_inexactRadius₁
    (hne : X₁.Nonempty) (hcomp : IsComplete X₁) (hconv : Convex ℝ X₁)
    (hJ₁ : IsStronglyConvexDiffCostOn X₁ X₂ μ J₁) (hcross : IsCrossGradLipschitzOn X₁ X₂ L₁₂ J₁)
    (hbr₂ : IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂) (hown : IsOwnGradLipschitzOn X₁ X₂ L₁ J₁)
    (hdom : L₁₂ * L₂ < μ) (hmLG : monotonicityMargin μ L₁₂ L₂ ≤ effectiveLipschitzConst L₁ L₁₂ L₂)
    (hα : α ∈ Set.Ioo 0 (maxStepsize μ L₁ L₁₂ L₂))
    (happrox : IsUniformApproxBestResponseOn X₁ X₂ ε br₂ approxBR₂)
    (hpStar : IsNashEquilibrium X₁ X₂ J₁ (singletonCorrespondence br₂) pStar)
    (hpHatStar : IsNashEquilibrium X₁ X₂ J₁ (singletonCorrespondence approxBR₂) pHatStar) :
    ‖pHatStar.1 - pStar.1‖ ≤ α * L₁₂ / (1 - contractionFactor μ L₁ L₁₂ L₂ α) * ε := by
  have hmaps_hat : Set.MapsTo approxBR₂ X₁ X₂ := (isUniformApproxBestResponseOn_iff.mp happrox).1
  have hq₁ : pHatStar.1 ∈ X₁ := (isNashEquilibrium_iff.mp hpHatStar).1
  have hfix_hat :=
    pgBrStep_fst_eq_of_isNashEquilibrium hne hcomp hconv hα.1 hJ₁ hmaps_hat hpHatStar
  have hstep := norm_pgBrIter₁_approx_succ_sub_le hne hcomp hconv hJ₁ hcross hbr₂ hown hdom hmLG
    hα happrox hq₁ hpStar 0
  rw [pgBrIter₁_succ, pgBrIter₁_zero, hfix_hat] at hstep
  rw [div_mul_eq_mul_div, le_div_iff₀ (one_sub_contractionFactor_pos hdom hmLG hα)]
  linarith

/-- **Linear convergence to the perturbed Nash equilibrium**: if $\widehat{\mathrm{br}}_2$
satisfies `IsUniformApproxBestResponseOn X₁ X₂ ε br₂ approxBR₂` and is itself
$\widehat{L}_2$-Lipschitz on $X_1$ with $L_{12} \widehat{L}_2 < \mu$, then the perturbed game
admits a unique Nash equilibrium $\hat{p}^\star$ satisfying both sensitivity bounds
$\|\hat{x}_1^\star - x_1^\star\| \le \frac{\alpha L_{12}}{1 - \rho(\alpha)} \varepsilon$ and
$\|\hat{x}_1^\star - x_1^\star\| \le \frac{L_{12}}{\mu - L_{12} L_2} \varepsilon$, and the inexact
iteration converges linearly to $\hat{p}^\star$ from every $x_1^0 \in X_1$. -/
theorem perturbed_game_linear_convergence [SMul ℝ E₂]
    (hX₁ : IsCompactConvexFeasible X₁) (hX₁_nt : X₁.Nontrivial) (hX₂ : IsCompactConvexFeasible X₂)
    (hJ₁ : IsStronglyConvexDiffCostOn X₁ X₂ μ J₁) (hcross : IsCrossGradLipschitzOn X₁ X₂ L₁₂ J₁)
    (hbr₂ : IsLipschitzBestResponseMapOn X₁ X₂ L₂ br₂) (hown : IsOwnGradLipschitzOn X₁ X₂ L₁ J₁)
    (hdom : L₁₂ * L₂ < μ) (happrox : IsUniformApproxBestResponseOn X₁ X₂ ε br₂ approxBR₂)
    (hbr₂_hat : IsLipschitzBestResponseMapOn X₁ X₂ L₂Hat approxBR₂) (hdom_hat : L₁₂ * L₂Hat < μ)
    (hα : α ∈ Set.Ioo 0 (maxStepsize μ L₁ L₁₂ L₂))
    (hα_hat : α ∈ Set.Ioo 0 (maxStepsize μ L₁ L₁₂ L₂Hat))
    (hpStar : IsNashEquilibrium X₁ X₂ J₁ (singletonCorrespondence br₂) pStar) :
    contractionFactor μ L₁ L₁₂ L₂Hat α ∈ Set.Ico 0 1 ∧
      ∃! pHatStar, IsNashEquilibrium X₁ X₂ J₁ (singletonCorrespondence approxBR₂) pHatStar ∧
        ‖pHatStar.1 - pStar.1‖ ≤ α * L₁₂ / (1 - contractionFactor μ L₁ L₁₂ L₂ α) * ε ∧
        ‖pHatStar.1 - pStar.1‖ ≤ L₁₂ / monotonicityMargin μ L₁₂ L₂ * ε ∧
        ∀ x₁₀ ∈ X₁,
          let x₁Seq := pgBrIter₁ X₁ (isCompactConvexFeasible_iff.mp hX₁).1
            (isCompactConvexFeasible_iff.mp hX₁).2.2.isComplete
            (isCompactConvexFeasible_iff.mp hX₁).2.1 J₁ approxBR₂ α x₁₀
          (∀ k, ‖x₁Seq k - pHatStar.1‖ ≤
            contractionFactor μ L₁ L₁₂ L₂Hat α ^ k * ‖x₁₀ - pHatStar.1‖) ∧
          (∀ k, ‖pgBrIter₂ approxBR₂ x₁Seq k - pHatStar.2‖ ≤
            L₂Hat * contractionFactor μ L₁ L₁₂ L₂Hat α ^ k * ‖x₁₀ - pHatStar.1‖) ∧
          Tendsto x₁Seq atTop (𝓝 pHatStar.1) ∧
          Tendsto (pgBrIter₂ approxBR₂ x₁Seq) atTop (𝓝 pHatStar.2) := by
  have hμL₁ :=
    le_ownGradLipschitz_of_nontrivial hX₁_nt (isCompactConvexFeasible_iff.mp hX₂).1 hJ₁ hown
  have hmLG := monotonicityMargin_le_effectiveLipschitzConst hμL₁
    (isCrossGradLipschitzOn_iff.mp hcross).1 (isLipschitzBestResponseMapOn_iff.mp hbr₂).2.1
  obtain ⟨hρ_hat, pHatStar, ⟨hpHatStar, hconv_hat⟩, huniq_hat⟩ :=
    existsUnique_nash_and_linear_convergence hX₁ hX₁_nt hX₂ hJ₁ hcross hbr₂_hat hown hdom_hat
      hα_hat
  have hrad₁ := norm_perturbed_nash_fst_sub_le_inexactRadius₁
    (isCompactConvexFeasible_iff.mp hX₁).1 (isCompactConvexFeasible_iff.mp hX₁).2.2.isComplete
    (isCompactConvexFeasible_iff.mp hX₁).2.1 hJ₁ hcross hbr₂ hown hdom hmLG hα happrox hpStar
    hpHatStar
  have hsharp := norm_perturbed_nash_fst_sub_le hJ₁ hcross hbr₂ hdom happrox hpStar hpHatStar
  refine ⟨hρ_hat, pHatStar, ⟨hpHatStar, hrad₁, hsharp, hconv_hat⟩, ?_⟩
  rintro q ⟨hq_nash, -, -, hq_conv⟩
  exact huniq_hat q ⟨hq_nash, hq_conv⟩

end MainRobustnessTheorems

end Papers.arxiv_2603_17058
end
