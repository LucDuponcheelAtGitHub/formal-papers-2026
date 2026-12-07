
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Newey, Jared P. Whitehead,
   "Asymptotic approximation of sensitivities in finite dimensional continuous data assimilation
   with application to parameter estimation", arXiv:2610.02686,
   https://arxiv.org/abs/2610.02686. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02686.AsymptoticSensitivity
public import PaperLib.Optimization.FirstOrder.CompositeError.Basic
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Optimization Guarantees with Asymptotic Gradients and In-Line Epochs

Proves the asymptotic loss gradient approximation error, the approximate Polyak–Łojasiewicz
inequality under observable identifiability, the one-step and asymptotic convergence bounds for
gradient descent driven by the asymptotic gradient, and the in-line epoch sensitivity transition
and Neumann-series inverse perturbation bounds from Section 5 of Newey and Whitehead
(`arXiv:2610.02686`).

## Main declarations

- `lossGrad`, `hasFDerivAt_assimilationLoss_eq_lossGrad`, `norm_lossGrad_sub_asympLossGrad_le`,
  `norm_lossGrad_sub_asympLossGrad_sq_le`: exact terminal loss gradient and its
  `O(1 / μ²)` deviation from `asympLossGrad`.
- `approx_polyak_lojasiewicz_of_asympBound`, `approx_polyak_lojasiewicz`,
  `isPolyakLojasiewicz_of_approxPL_zero`: Theorem 5.1 (`thm:PL_approx`), establishing the
  approximate Polyak–Łojasiewicz inequality and its connection to `TauCeti.IsPolyakLojasiewicz`.
- `asymp_grad_descent_one_step`, `asymp_grad_descent_one_step_of_hasLipschitzGrad`,
  `asymp_grad_descent_iterate_le`, `asymp_grad_descent_limsup`: Theorem 5.2
  (`thm:gradDescentConv`), proving linear contraction up to the `O(1 / μ²)` bias floor.
- `inline_epoch_sensitivity_transition`, `opNorm_inv_sub_id_le_of_opNorm_sub_id_lt_one`,
  `opNorm_epoch_param_inv_sub_id_le`: Section 5.3 (`sec:inline`) epoch sensitivity chain rule
  and Neumann-series inverse Jacobian bound.

## Source correspondence

Anchored to `main.tex` (`arXiv:2610.02686`, Section 5):
- Section 5 intro (`main.tex` lines 973–989): `lossGrad`, `norm_lossGrad_sub_asympLossGrad_le`,
  `norm_lossGrad_sub_asympLossGrad_sq_le`.
- Theorem 5.1 (`thm:PL_approx`): `approx_polyak_lojasiewicz_of_asympBound`,
  `approx_polyak_lojasiewicz`.
- Theorem 5.2 (`thm:gradDescentConv`):
  `asymp_grad_descent_one_step`, `asymp_grad_descent_iterate_le`, `asymp_grad_descent_limsup`.
- Section 5.3 (`sec:inline`, `main.tex` lines 1229, 1254–1260):
  `inline_epoch_sensitivity_transition`, `opNorm_inv_sub_id_le_of_opNorm_sub_id_lt_one`,
  `opNorm_epoch_param_inv_sub_id_le`.

## Formalization Notes

- `asymp_grad_descent_one_step`, `asymp_grad_descent_iterate_le`, and `asymp_grad_descent_limsup`
  allow `γ_k ≤ 1 / L_d` rather than strict `γ_k < 1 / L_d` (`main.tex` line 1129).
-/

public section

namespace Papers.arxiv_2610_02686

open scoped RealInnerProductSpace
open Filter PaperLib

section GradientApproximation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]

/-- Exact Riesz gradient `(I_h ∘ W_T)† (I_h (v(b, T) - u(T)))` of the terminal observable $L^2$
loss `assimilationLoss` with respect to the parameter `b`. -/
@[expose] noncomputable def lossGrad (I_h : E →L[ℝ] E) (u : ℝ → E) (v : Θ → ℝ → E) (T : ℝ)
    (W_T : Θ →L[ℝ] E) (b : Θ) : Θ :=
  (I_h.comp W_T).adjoint (I_h (v b T - u T))

/-- Fréchet differentiability of `assimilationLoss` expressed via `lossGrad`. -/
theorem hasFDerivAt_assimilationLoss_eq_lossGrad (I_h : E →L[ℝ] E) (u : ℝ → E)
    (v : Θ → ℝ → E) (T : ℝ) (b : Θ) {W_T : Θ →L[ℝ] E}
    (hv : HasFDerivAt (fun c ↦ v c T) W_T b) :
    HasFDerivAt (assimilationLoss I_h u v T)
      (innerSL ℝ (lossGrad I_h u v T W_T b)) b :=
  hasFDerivAt_assimilationLoss I_h u v T b hv

/-- Gradient approximation bound `‖∇E(b) - ∇_asymp E(b)‖ ≤ (C_ζ / μ²) ‖I_h (v(b, T) - u(T))‖`
induced by `‖I_h W_T - I_h W_asymp‖ ≤ C_ζ / μ²`. -/
theorem norm_lossGrad_sub_asympLossGrad_le {I_h : E →L[ℝ] E}
    {D_bF : E → Θ → Θ →L[ℝ] E} {μ C_ζ : ℝ} {u : ℝ → E} {v : Θ → ℝ → E} {T : ℝ}
    {W_T : Θ →L[ℝ] E} {b : Θ}
    (hW : ‖I_h.comp W_T - asympObsSensitivity I_h D_bF μ (v b T) b‖ ≤ C_ζ / μ ^ 2) :
    ‖lossGrad I_h u v T W_T b - asympLossGrad I_h D_bF μ u v T b‖ ≤
      (C_ζ / μ ^ 2) * ‖I_h (v b T - u T)‖ := by
  set r : E := I_h (v b T - u T)
  set ΔW : Θ →L[ℝ] E := I_h.comp W_T - asympObsSensitivity I_h D_bF μ (v b T) b
  have hdiff : lossGrad I_h u v T W_T b - asympLossGrad I_h D_bF μ u v T b = ΔW.adjoint r := by
    dsimp [lossGrad, ΔW, r]
    rw [asympLossGrad_def, asympObsSensitivity_def]
    change ((I_h.comp W_T).adjoint - (-(1 / μ) • I_h.comp (D_bF (v b T) b)).adjoint) r = _
    rw [← map_sub]
  rw [hdiff]
  calc
    ‖ΔW.adjoint r‖ ≤ ‖ΔW.adjoint‖ * ‖r‖ := ΔW.adjoint.le_opNorm r
    _ = ‖ΔW‖ * ‖r‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ (C_ζ / μ ^ 2) * ‖r‖ := mul_le_mul_of_nonneg_right hW (norm_nonneg r)

/-- Squared gradient approximation bound
`‖∇E(b) - ∇_asymp E(b)‖² ≤ (2 C_ζ² / μ⁴) E(b)`. -/
theorem norm_lossGrad_sub_asympLossGrad_sq_le {I_h : E →L[ℝ] E}
    {D_bF : E → Θ → Θ →L[ℝ] E} {μ C_ζ : ℝ} {u : ℝ → E} {v : Θ → ℝ → E} {T : ℝ}
    {W_T : Θ →L[ℝ] E} {b : Θ}
    (hCζ : 0 ≤ C_ζ)
    (hW : ‖I_h.comp W_T - asympObsSensitivity I_h D_bF μ (v b T) b‖ ≤ C_ζ / μ ^ 2) :
    ‖lossGrad I_h u v T W_T b - asympLossGrad I_h D_bF μ u v T b‖ ^ 2 ≤
      (2 * C_ζ ^ 2 / μ ^ 4) * assimilationLoss I_h u v T b := by
  have hlin := norm_lossGrad_sub_asympLossGrad_le (u := u) hW
  have hcoeff_nn : 0 ≤ C_ζ / μ ^ 2 := div_nonneg hCζ (sq_nonneg μ)
  have hsq : ‖lossGrad I_h u v T W_T b - asympLossGrad I_h D_bF μ u v T b‖ ^ 2 ≤
      ((C_ζ / μ ^ 2) * ‖I_h (v b T - u T)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hlin 2
  have hid : ((C_ζ / μ ^ 2) * ‖I_h (v b T - u T)‖) ^ 2 =
      (2 * C_ζ ^ 2 / μ ^ 4) * assimilationLoss I_h u v T b := by
    rw [assimilationLoss_def]
    ring
  linarith

end GradientApproximation

section ApproximatePL

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]

/-- **Theorem 5.1 (`thm:PL_approx`), modular core**: under the asymptotic sensitivity bound
`‖I_h W_T - I_h W_asymp‖ ≤ C_ζ / μ²` and the observable identifiability inequality
`‖(-I_h D_b F(v(b, T); b))† I_h (v(b, T) - u(T))‖² ≥ 2 χ (E(b) - E(b*))`, the true loss gradient
satisfies the approximate Polyak–Łojasiewicz inequality
`(χ / (2 μ²) - C_ζ² / μ⁴) (E(b) - E(b*)) ≤ (1 / 2) ‖∇E(b)‖² + (C_ζ² / μ⁴) E(b*)`. -/
theorem approx_polyak_lojasiewicz_of_asympBound {I_h : E →L[ℝ] E}
    {D_bF : E → Θ → Θ →L[ℝ] E} {μ C_ζ χ : ℝ} {u : ℝ → E} {v : Θ → ℝ → E} {T : ℝ}
    {W_T : Θ →L[ℝ] E} {b bStar : Θ}
    (hμ : 0 < μ) (hCζ : 0 ≤ C_ζ) (hχ : 0 < χ)
    (hW : ‖I_h.comp W_T - asympObsSensitivity I_h D_bF μ (v b T) b‖ ≤ C_ζ / μ ^ 2)
    (hident : 2 * χ * (assimilationLoss I_h u v T b - assimilationLoss I_h u v T bStar) ≤
      ‖((-I_h.comp (D_bF (v b T) b)).adjoint (I_h (v b T - u T)))‖ ^ 2) :
    (χ / (2 * μ ^ 2) - C_ζ ^ 2 / μ ^ 4) *
        (assimilationLoss I_h u v T b - assimilationLoss I_h u v T bStar) ≤
      (1 / 2 : ℝ) * ‖lossGrad I_h u v T W_T b‖ ^ 2 +
        (C_ζ ^ 2 / μ ^ 4) * assimilationLoss I_h u v T bStar := by
  set g : Θ := lossGrad I_h u v T W_T b
  set g_asymp : Θ := asympLossGrad I_h D_bF μ u v T b
  set ζ_g : Θ := g - g_asymp
  set r : E := I_h (v b T - u T)
  set G : Θ →L[ℝ] E := -I_h.comp (D_bF (v b T) b)
  have hg_asymp_eq : g_asymp = (1 / μ) • G.adjoint r := by
    dsimp [g_asymp, G, r]
    rw [asympLossGrad_def, asympObsSensitivity_def]
    have hsmul : -(1 / μ) • I_h.comp (D_bF (v b T) b) = (1 / μ) • (-I_h.comp (D_bF (v b T) b)) := by
      rw [neg_smul, smul_neg]
    rw [hsmul, map_smul, smul_apply]
  have hnorm_asymp_sq : ‖g_asymp‖ ^ 2 = (1 / μ ^ 2) * ‖G.adjoint r‖ ^ 2 := by
    rw [hg_asymp_eq, norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one hμ.le), mul_pow]
    ring
  have htri : ‖g_asymp‖ ^ 2 ≤ 2 * ‖g‖ ^ 2 + 2 * ‖ζ_g‖ ^ 2 := by
    have h1 : g_asymp = g - ζ_g := by dsimp [ζ_g]; abel
    have h2 : ‖g - ζ_g‖ ≤ ‖g‖ + ‖ζ_g‖ := norm_sub_le g ζ_g
    have h3 : ‖g - ζ_g‖ ^ 2 ≤ (‖g‖ + ‖ζ_g‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [h1]
    nlinarith [sq_nonneg (‖g‖ - ‖ζ_g‖)]
  have hζ_sq : ‖ζ_g‖ ^ 2 ≤ (2 * C_ζ ^ 2 / μ ^ 4) * assimilationLoss I_h u v T b :=
    norm_lossGrad_sub_asympLossGrad_sq_le hCζ hW
  have hident_scaled : (χ / (2 * μ ^ 2)) *
      (assimilationLoss I_h u v T b - assimilationLoss I_h u v T bStar) ≤
      (1 / 4 : ℝ) * ‖g_asymp‖ ^ 2 := by
    have h1 : (1 / (4 * μ ^ 2)) *
        (2 * χ * (assimilationLoss I_h u v T b - assimilationLoss I_h u v T bStar)) ≤
        (1 / (4 * μ ^ 2)) * ‖G.adjoint r‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hident (by positivity)
    have h2 : (1 / (4 * μ ^ 2)) *
        (2 * χ * (assimilationLoss I_h u v T b - assimilationLoss I_h u v T bStar)) =
        (χ / (2 * μ ^ 2)) *
          (assimilationLoss I_h u v T b - assimilationLoss I_h u v T bStar) := by
      field_simp [hμ.ne']
      ring
    have h3 : (1 / (4 * μ ^ 2)) * ‖G.adjoint r‖ ^ 2 = (1 / 4 : ℝ) * ‖g_asymp‖ ^ 2 := by
      rw [hnorm_asymp_sq]
      ring
    linarith
  have h1 : (1 / 4 : ℝ) * ‖g_asymp‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖g‖ ^ 2 + (1 / 2 : ℝ) * ‖ζ_g‖ ^ 2 := by
    linarith
  have h2 : (1 / 2 : ℝ) * ‖ζ_g‖ ^ 2 ≤ (C_ζ ^ 2 / μ ^ 4) * assimilationLoss I_h u v T b := by
    have hmul := mul_le_mul_of_nonneg_left hζ_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have heq : (1 / 2 : ℝ) * ((2 * C_ζ ^ 2 / μ ^ 4) * assimilationLoss I_h u v T b) =
        (C_ζ ^ 2 / μ ^ 4) * assimilationLoss I_h u v T b := by
      ring
    linarith
  have halg : (χ / (2 * μ ^ 2) - C_ζ ^ 2 / μ ^ 4) *
      (assimilationLoss I_h u v T b - assimilationLoss I_h u v T bStar) =
      (χ / (2 * μ ^ 2)) *
        (assimilationLoss I_h u v T b - assimilationLoss I_h u v T bStar) -
      (C_ζ ^ 2 / μ ^ 4) * assimilationLoss I_h u v T b +
      (C_ζ ^ 2 / μ ^ 4) * assimilationLoss I_h u v T bStar := by
    ring
  linarith

/-- **Theorem 5.1 (`thm:PL_approx`) — Coupled approximate Polyak–Łojasiewicz inequality**:
combining Assumptions 2.1–2.5 (`μ > max μ₀ 2`, `T > (2 / μ) ln μ`), `‖W(0)‖ ≤ C_0 / μ`, and the
observable identifiability condition at `b` yields the explicit approximate PL inequality with
`C_ζ = C_0 + C_F + L_F C_w + L_Fb (C_v + E_0)`. -/
theorem approx_polyak_lojasiewicz
    {F : E → Θ → E} {D_vF : E → Θ → E →L[ℝ] E}
    {D_bF : E → Θ → Θ →L[ℝ] E} {D_bvF : E → Θ → E →L[ℝ] (Θ →L[ℝ] E)}
    {I_h J_h P : E →L[ℝ] E} {B : Set Θ} {μ₀ R L_F C_F L_Fb α lamMin lamMax C_0 χ : ℝ}
    {u : ℝ → E} {v : Θ → ℝ → E} {a b bStar : Θ} {μ T : ℝ}
    {Φ : ℝ → ℝ → E →L[ℝ] E} {W : ℝ → Θ →L[ℝ] E}
    (ha : a ∈ B) (hb : b ∈ B) (hμ : max μ₀ 2 < μ) (hχ : 0 < χ)
    (hproj : IsOrthogonalObsProj I_h J_h)
    (hobs : IsObservableParam D_bF J_h (Metric.closedBall (0 : E) R) B)
    (hu_sol : IsDriveSolution F a u)
    (hv_sol : IsNudgedSolution F I_h μ u b (v b))
    (hball : HasAbsorbingBall u v B μ₀ R)
    (htech : HasTechnicalBounds F D_vF D_bF D_bvF (Metric.closedBall (0 : E) R) B L_F C_F L_Fb)
    (hdiss : HasJacobianDissipation D_vF I_h (Metric.closedBall (0 : E) R) B μ₀ α P lamMin lamMax)
    (hΦ : IsStateTransitionOp D_vF I_h μ (v b) b Φ)
    (hW : IsSensitivitySolution D_vF D_bF I_h μ (v b) b W)
    (hC0 : 0 ≤ C_0) (hW0 : ‖W 0‖ ≤ C_0 / μ)
    (hT : (2 / μ) * Real.log μ < T)
    (hident : 2 * χ * (assimilationLoss I_h u v T b - assimilationLoss I_h u v T bStar) ≤
      ‖((-I_h.comp (D_bF (v b T) b)).adjoint (I_h (v b T - u T)))‖ ^ 2) :
    let C_φ : ℝ := Real.sqrt (lamMax / lamMin)
    let γ_φ : ℝ := α / (2 * lamMax)
    let M_F : ℝ := ‖F 0 b‖ + L_F * R
    let E_0 : ℝ := ‖I_h (v b 0 - u 0)‖
    let C_v : ℝ := M_F + L_F * (2 * R) + C_F * ‖b - a‖
    let C_w : ℝ := C_φ * C_0 + (1 + C_φ) * C_F +
      C_φ * L_Fb * (C_v / γ_φ + E_0) + C_φ * L_F * C_F / γ_φ
    let C_ζ : ℝ := C_0 + C_F + L_F * C_w + L_Fb * (C_v + E_0)
    (χ / (2 * μ ^ 2) - C_ζ ^ 2 / μ ^ 4) *
        (assimilationLoss I_h u v T b - assimilationLoss I_h u v T bStar) ≤
      (1 / 2 : ℝ) * ‖lossGrad I_h u v T (W T) b‖ ^ 2 +
        (C_ζ ^ 2 / μ ^ 4) * assimilationLoss I_h u v T bStar := by
  intro C_φ γ_φ M_F E_0 C_v C_w C_ζ
  have hμ₀ : μ₀ ≤ μ := (le_max_left μ₀ 2).trans hμ.le
  have hμ_gt2 : 2 < μ := (le_max_right μ₀ 2).trans_lt hμ
  have hμ_pos : 0 < μ := by linarith
  have ⟨hCζ_nn, hWasymp⟩ :=
    opNorm_obs_sensitivity_sub_asymp_le ha hb hμ₀ hμ_gt2 hproj hobs hu_sol hv_sol
      hball htech hdiss hΦ hW hC0 hW0 hT
  exact approx_polyak_lojasiewicz_of_asympBound hμ_pos hCζ_nn hχ hWasymp hident

omit [CompleteSpace E] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] in
/-- Exact Polyak–Łojasiewicz specialization (`TauCeti.IsPolyakLojasiewicz`) when `C_ζ = 0` and
`bStar` is a global minimizer of `assimilationLoss`. -/
theorem isPolyakLojasiewicz_of_approxPL_zero {I_h : E →L[ℝ] E} {u : ℝ → E}
    {v : Θ → ℝ → E} {T μ χ : ℝ} {gradE : Θ → Θ} {bStar : Θ}
    (hμ : 0 < μ) (hχ : 0 < χ)
    (hmin : ∀ b : Θ, assimilationLoss I_h u v T bStar ≤ assimilationLoss I_h u v T b)
    (hpl : ∀ b : Θ,
      (χ / (2 * μ ^ 2) - (0 : ℝ) ^ 2 / μ ^ 4) *
          (assimilationLoss I_h u v T b - assimilationLoss I_h u v T bStar) ≤
        (1 / 2 : ℝ) * ‖gradE b‖ ^ 2 + ((0 : ℝ) ^ 2 / μ ^ 4) * assimilationLoss I_h u v T bStar) :
    TauCeti.IsPolyakLojasiewicz (χ / (2 * μ ^ 2)) (assimilationLoss I_h u v T bStar)
      (assimilationLoss I_h u v T) gradE := by
  refine ⟨by positivity, fun b ↦ ⟨hmin b, ?_⟩⟩
  have hb := hpl b
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
    zero_mul, add_zero] at hb
  linarith

end ApproximatePL

section GradientDescentConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]

/-- **Theorem 5.2 (`thm:gradDescentConv`), Part 1 — One-step asymptotic gradient descent**:
for an `L_d`-smooth terminal loss (`Optimization.HasQuadSmooth L_d`) satisfying the approximate PL
condition with `μ² > 4 C_ζ² / χ` and step size `0 < γ_k ≤ 1 / L_d`, one step of asymptotic
gradient descent `b_{k+1} = b_k - γ_k ∇_asymp E(b_k)` contracts the suboptimality gap
`E(b_k) - E(b*)` by `1 - γ_k (χ μ² - 4 C_ζ²) / (2 μ⁴)` up to the bias `γ_k (2 C_ζ² / μ⁴) E(b*)`. -/
theorem asymp_grad_descent_one_step {I_h : E →L[ℝ] E}
    {D_bF : E → Θ → Θ →L[ℝ] E} {μ C_ζ χ L_d γ_k : ℝ} {u : ℝ → E} {v : Θ → ℝ → E} {T : ℝ}
    {gradE : Θ → Θ} {b_k bStar : Θ}
    (hμ : 0 < μ) (hCζ : 0 ≤ C_ζ)
    (hμ_thresh : 4 * C_ζ ^ 2 < χ * μ ^ 2)
    (hsmooth : Optimization.HasQuadSmooth L_d (assimilationLoss I_h u v T) gradE)
    (hγ_pos : 0 < γ_k) (hγ_le : γ_k ≤ 1 / L_d)
    (hgrad_err : ‖gradE b_k - asympLossGrad I_h D_bF μ u v T b_k‖ ≤
      (C_ζ / μ ^ 2) * ‖I_h (v b_k T - u T)‖)
    (hpl : (χ / (2 * μ ^ 2) - C_ζ ^ 2 / μ ^ 4) *
        (assimilationLoss I_h u v T b_k - assimilationLoss I_h u v T bStar) ≤
      (1 / 2 : ℝ) * ‖gradE b_k‖ ^ 2 +
        (C_ζ ^ 2 / μ ^ 4) * assimilationLoss I_h u v T bStar) :
    let b_next := b_k - γ_k • asympLossGrad I_h D_bF μ u v T b_k
    assimilationLoss I_h u v T b_next - assimilationLoss I_h u v T bStar ≤
      (1 - γ_k * ((χ * μ ^ 2 - 4 * C_ζ ^ 2) / (2 * μ ^ 4))) *
        (assimilationLoss I_h u v T b_k - assimilationLoss I_h u v T bStar) +
      γ_k * (2 * C_ζ ^ 2 / μ ^ 4) * assimilationLoss I_h u v T bStar := by
  intro b_next
  have hLd : 0 < L_d := hsmooth.lip_pos
  have hLγ_le : L_d * γ_k ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hγ_le hLd.le
    rwa [mul_one_div_cancel hLd.ne'] at this
  have h1mLγ : 0 ≤ 1 - L_d * γ_k := sub_nonneg.2 hLγ_le
  set g : Θ := gradE b_k
  set g_asymp : Θ := asympLossGrad I_h D_bF μ u v T b_k
  set ζ : Θ := g_asymp - g
  have hg_asymp : g_asymp = g + ζ := by dsimp [ζ]; abel
  have hstep1 : b_next - b_k = -(γ_k • (g + ζ)) := by
    change b_k - γ_k • g_asymp - b_k = -(γ_k • (g + ζ))
    rw [hg_asymp]
    abel
  have hstep2 : b_k - b_next = γ_k • (g + ζ) := by
    change b_k - (b_k - γ_k • g_asymp) = γ_k • (g + ζ)
    rw [hg_asymp]
    abel
  have hquad := hsmooth.apply_le b_k b_next
  rw [hstep1, inner_neg_right, real_inner_smul_right, inner_add_right, hstep2, norm_smul,
    Real.norm_of_nonneg hγ_pos.le, mul_pow, norm_add_sq_real, real_inner_self_eq_norm_sq] at hquad
  have hyoung_cross : -⟪g, ζ⟫ ≤ (1 / 2 : ℝ) * ‖g‖ ^ 2 + (1 / 2 : ℝ) * ‖ζ‖ ^ 2 := by
    have hcs : -⟪g, ζ⟫ ≤ ‖g‖ * ‖ζ‖ := by
      simpa [inner_neg_left] using real_inner_le_norm (-g) ζ
    nlinarith [sq_nonneg (‖g‖ - ‖ζ‖)]
  have hcross_scaled : γ_k * (1 - L_d * γ_k) * (-⟪g, ζ⟫) ≤
      γ_k * (1 - L_d * γ_k) * ((1 / 2 : ℝ) * ‖g‖ ^ 2 + (1 / 2 : ℝ) * ‖ζ‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hyoung_cross (mul_nonneg hγ_pos.le h1mLγ)
  have hquad_rearr : -(γ_k * (‖g‖ ^ 2 + ⟪g, ζ⟫)) +
      L_d / 2 * (γ_k ^ 2 * (‖g‖ ^ 2 + 2 * ⟪g, ζ⟫ + ‖ζ‖ ^ 2)) =
      (-γ_k + L_d * γ_k ^ 2 / 2) * ‖g‖ ^ 2 +
        γ_k * (1 - L_d * γ_k) * (-⟪g, ζ⟫) +
        (L_d * γ_k ^ 2 / 2) * ‖ζ‖ ^ 2 := by
    ring
  have hcancel_alg : (-γ_k + L_d * γ_k ^ 2 / 2) * ‖g‖ ^ 2 +
      γ_k * (1 - L_d * γ_k) * ((1 / 2 : ℝ) * ‖g‖ ^ 2 + (1 / 2 : ℝ) * ‖ζ‖ ^ 2) +
      (L_d * γ_k ^ 2 / 2) * ‖ζ‖ ^ 2 =
      -(γ_k / 2) * ‖g‖ ^ 2 + (γ_k / 2) * ‖ζ‖ ^ 2 := by
    ring
  have hdesc1 : assimilationLoss I_h u v T b_next ≤
      assimilationLoss I_h u v T b_k - (γ_k / 2) * ‖g‖ ^ 2 + (γ_k / 2) * ‖ζ‖ ^ 2 := by
    linarith
  have hζ_norm : ‖ζ‖ ≤ (C_ζ / μ ^ 2) * ‖I_h (v b_k T - u T)‖ := by
    have : ζ = -(g - g_asymp) := by dsimp [ζ]; abel
    rw [this, norm_neg]
    exact hgrad_err
  have hζ_sq : ‖ζ‖ ^ 2 ≤ (2 * C_ζ ^ 2 / μ ^ 4) * assimilationLoss I_h u v T b_k := by
    have hcoeff_nn : 0 ≤ C_ζ / μ ^ 2 := div_nonneg hCζ (sq_nonneg μ)
    have h1 : ‖ζ‖ ^ 2 ≤ ((C_ζ / μ ^ 2) * ‖I_h (v b_k T - u T)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hζ_norm 2
    have h2 : ((C_ζ / μ ^ 2) * ‖I_h (v b_k T - u T)‖) ^ 2 =
        (2 * C_ζ ^ 2 / μ ^ 4) * assimilationLoss I_h u v T b_k := by
      rw [assimilationLoss_def]
      ring
    linarith
  have hdesc2 : assimilationLoss I_h u v T b_next ≤
      (1 + γ_k * C_ζ ^ 2 / μ ^ 4) * assimilationLoss I_h u v T b_k - (γ_k / 2) * ‖g‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hζ_sq (half_pos hγ_pos).le
    have h2 : (γ_k / 2) * ((2 * C_ζ ^ 2 / μ ^ 4) * assimilationLoss I_h u v T b_k) =
        (γ_k * C_ζ ^ 2 / μ ^ 4) * assimilationLoss I_h u v T b_k := by
      ring
    linarith
  have hpl_scaled : γ_k * ((χ / (2 * μ ^ 2) - C_ζ ^ 2 / μ ^ 4) *
      (assimilationLoss I_h u v T b_k - assimilationLoss I_h u v T bStar)) ≤
      γ_k * ((1 / 2 : ℝ) * ‖g‖ ^ 2 + (C_ζ ^ 2 / μ ^ 4) * assimilationLoss I_h u v T bStar) :=
    mul_le_mul_of_nonneg_left hpl hγ_pos.le
  have hfinal_alg : (1 + γ_k * C_ζ ^ 2 / μ ^ 4) * assimilationLoss I_h u v T b_k -
      assimilationLoss I_h u v T bStar -
      γ_k * ((χ / (2 * μ ^ 2) - C_ζ ^ 2 / μ ^ 4) *
        (assimilationLoss I_h u v T b_k - assimilationLoss I_h u v T bStar)) +
      γ_k * ((C_ζ ^ 2 / μ ^ 4) * assimilationLoss I_h u v T bStar) =
      (1 - γ_k * ((χ * μ ^ 2 - 4 * C_ζ ^ 2) / (2 * μ ^ 4))) *
        (assimilationLoss I_h u v T b_k - assimilationLoss I_h u v T bStar) +
      γ_k * (2 * C_ζ ^ 2 / μ ^ 4) * assimilationLoss I_h u v T bStar := by
    field_simp [hμ.ne']
    ring
  have _ := hμ_thresh
  linarith

/-- Corollary of `asymp_grad_descent_one_step` stated directly in terms of
`TauCeti.HasLipschitzGrad L_d`. -/
theorem asymp_grad_descent_one_step_of_hasLipschitzGrad {I_h : E →L[ℝ] E}
    {D_bF : E → Θ → Θ →L[ℝ] E} {μ C_ζ χ L_d γ_k : ℝ} {u : ℝ → E} {v : Θ → ℝ → E} {T : ℝ}
    {gradE : Θ → Θ} {b_k bStar : Θ}
    (hμ : 0 < μ) (hCζ : 0 ≤ C_ζ) (hLd : 0 < L_d)
    (hμ_thresh : 4 * C_ζ ^ 2 < χ * μ ^ 2)
    (hlip : TauCeti.HasLipschitzGrad L_d (assimilationLoss I_h u v T) gradE)
    (hγ_pos : 0 < γ_k) (hγ_le : γ_k ≤ 1 / L_d)
    (hgrad_err : ‖gradE b_k - asympLossGrad I_h D_bF μ u v T b_k‖ ≤
      (C_ζ / μ ^ 2) * ‖I_h (v b_k T - u T)‖)
    (hpl : (χ / (2 * μ ^ 2) - C_ζ ^ 2 / μ ^ 4) *
        (assimilationLoss I_h u v T b_k - assimilationLoss I_h u v T bStar) ≤
      (1 / 2 : ℝ) * ‖gradE b_k‖ ^ 2 +
        (C_ζ ^ 2 / μ ^ 4) * assimilationLoss I_h u v T bStar) :
    let b_next := b_k - γ_k • asympLossGrad I_h D_bF μ u v T b_k
    assimilationLoss I_h u v T b_next - assimilationLoss I_h u v T bStar ≤
      (1 - γ_k * ((χ * μ ^ 2 - 4 * C_ζ ^ 2) / (2 * μ ^ 4))) *
        (assimilationLoss I_h u v T b_k - assimilationLoss I_h u v T bStar) +
      γ_k * (2 * C_ζ ^ 2 / μ ^ 4) * assimilationLoss I_h u v T bStar :=
  asymp_grad_descent_one_step hμ hCζ hμ_thresh
    (Optimization.HasQuadSmooth.of_hasLipschitzGrad hLd hlip)
    hγ_pos hγ_le hgrad_err hpl

/-- Explicit geometric rate bound along an asymptotic gradient descent sequence
`b (k + 1) = b k - γ k • ∇_asymp E(b k)` with step sizes `0 < γ_min ≤ γ k ≤ γ_max < 1 / c`,
where `c = (χ μ² - 4 C_ζ²) / (2 μ⁴)` and `M = (4 C_ζ² / (χ μ² - 4 C_ζ²)) E(b*)`. -/
theorem asymp_grad_descent_iterate_le {I_h : E →L[ℝ] E}
    {D_bF : E → Θ → Θ →L[ℝ] E} {μ C_ζ χ L_d γ_min γ_max : ℝ} {u : ℝ → E}
    {v : Θ → ℝ → E} {T : ℝ} {gradE : Θ → Θ} {b : ℕ → Θ} {γ : ℕ → ℝ} {bStar : Θ}
    (hμ : 0 < μ) (hCζ : 0 ≤ C_ζ)
    (hμ_thresh : 4 * C_ζ ^ 2 < χ * μ ^ 2)
    (hsmooth : Optimization.HasQuadSmooth L_d (assimilationLoss I_h u v T) gradE)
    (hγ_min_pos : 0 < γ_min)
    (hγ_max_lt : γ_max < 2 * μ ^ 4 / (χ * μ ^ 2 - 4 * C_ζ ^ 2))
    (hγ_bounds : ∀ k : ℕ, γ_min ≤ γ k ∧ γ k ≤ γ_max ∧ γ k ≤ 1 / L_d)
    (hstep : ∀ k : ℕ, b (k + 1) = b k - γ k • asympLossGrad I_h D_bF μ u v T (b k))
    (hgrad_err : ∀ k : ℕ, ‖gradE (b k) - asympLossGrad I_h D_bF μ u v T (b k)‖ ≤
      (C_ζ / μ ^ 2) * ‖I_h (v (b k) T - u T)‖)
    (hpl : ∀ k : ℕ, (χ / (2 * μ ^ 2) - C_ζ ^ 2 / μ ^ 4) *
        (assimilationLoss I_h u v T (b k) - assimilationLoss I_h u v T bStar) ≤
      (1 / 2 : ℝ) * ‖gradE (b k)‖ ^ 2 +
        (C_ζ ^ 2 / μ ^ 4) * assimilationLoss I_h u v T bStar)
    (k : ℕ) :
    let c : ℝ := (χ * μ ^ 2 - 4 * C_ζ ^ 2) / (2 * μ ^ 4)
    let M : ℝ := (4 * C_ζ ^ 2 / (χ * μ ^ 2 - 4 * C_ζ ^ 2)) * assimilationLoss I_h u v T bStar
    assimilationLoss I_h u v T (b k) - assimilationLoss I_h u v T bStar ≤
      M + (1 - γ_min * c) ^ k *
        max (assimilationLoss I_h u v T (b 0) - assimilationLoss I_h u v T bStar - M) 0 := by
  intro c M
  have hnum_pos : 0 < χ * μ ^ 2 - 4 * C_ζ ^ 2 := sub_pos.2 hμ_thresh
  have hc_pos : 0 < c := by
    dsimp [c]
    positivity
  have hcM : c * M = (2 * C_ζ ^ 2 / μ ^ 4) * assimilationLoss I_h u v T bStar := by
    dsimp [c, M]
    field_simp [hμ.ne', hnum_pos.ne']
    ring
  have hr_lt_one : 1 - γ_min * c < 1 := by
    have : 0 < γ_min * c := mul_pos hγ_min_pos hc_pos
    linarith
  have hr_nonneg : 0 ≤ 1 - γ_min * c := by
    have hγ_min_le_max : γ_min ≤ γ_max := (hγ_bounds 0).1.trans (hγ_bounds 0).2.1
    have hγ_min_lt : γ_min < 2 * μ ^ 4 / (χ * μ ^ 2 - 4 * C_ζ ^ 2) :=
      lt_of_le_of_lt hγ_min_le_max hγ_max_lt
    have hmul : γ_min * c < 1 := by
      dsimp [c]
      rw [mul_div_assoc', div_lt_one (by positivity)]
      rw [lt_div_iff₀ hnum_pos] at hγ_min_lt
      linarith
    linarith
  set d : ℕ → ℝ := fun n ↦ assimilationLoss I_h u v T (b n) - assimilationLoss I_h u v T bStar
  set B₀ : ℝ := max (d 0 - M) 0
  have hB₀_nn : 0 ≤ B₀ := le_max_right _ _
  have hind : ∀ n : ℕ, d n - M ≤ (1 - γ_min * c) ^ n * B₀ := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero, one_mul]
      exact le_max_left _ _
    | succ n ih =>
      obtain ⟨hγ_lo, _, hγ_Ld⟩ := hγ_bounds n
      have hγn_pos : 0 < γ n := lt_of_lt_of_le hγ_min_pos hγ_lo
      have hone := asymp_grad_descent_one_step hμ hCζ hμ_thresh hsmooth hγn_pos hγ_Ld
        (hgrad_err n) (hpl n)
      dsimp only at hone
      rw [← hstep n] at hone
      have hcontr_le : 1 - γ n * c ≤ 1 - γ_min * c := by
        have : γ_min * c ≤ γ n * c := mul_le_mul_of_nonneg_right hγ_lo hc_pos.le
        linarith
      have hcontr_nn : 0 ≤ 1 - γ n * c := by
        have hγn_le_max : γ n ≤ γ_max := (hγ_bounds n).2.1
        have hγn_lt : γ n < 2 * μ ^ 4 / (χ * μ ^ 2 - 4 * C_ζ ^ 2) :=
          lt_of_le_of_lt hγn_le_max hγ_max_lt
        have hmul : γ n * c < 1 := by
          dsimp [c]
          rw [mul_div_assoc', div_lt_one (by positivity)]
          rw [lt_div_iff₀ hnum_pos] at hγn_lt
          linarith
        linarith
      have hstep_shift : d (n + 1) - M ≤ (1 - γ n * c) * (d n - M) := by
        have h1 : d (n + 1) ≤ (1 - γ n * c) * d n + γ n * (c * M) := by
          dsimp [d, c] at *
          rw [hcM]
          linarith
        linarith [show (1 - γ n * c) * d n + γ n * (c * M) - M =
          (1 - γ n * c) * (d n - M) by ring]
      have hpow_nn : 0 ≤ (1 - γ_min * c) ^ n * B₀ :=
        mul_nonneg (pow_nonneg hr_nonneg n) hB₀_nn
      calc
        d (n + 1) - M ≤ (1 - γ n * c) * (d n - M) := hstep_shift
        _ ≤ (1 - γ n * c) * ((1 - γ_min * c) ^ n * B₀) :=
            mul_le_mul_of_nonneg_left ih hcontr_nn
        _ ≤ (1 - γ_min * c) * ((1 - γ_min * c) ^ n * B₀) :=
            mul_le_mul_of_nonneg_right hcontr_le hpow_nn
        _ = (1 - γ_min * c) ^ (n + 1) * B₀ := by rw [pow_succ']; ring
  linarith [hind k]

/-- **Theorem 5.2 (`thm:gradDescentConv`), Part 2 — Asymptotic suboptimality limit**:
under uniform step-size bounds `0 < γ_min ≤ γ_k ≤ γ_max < 2 μ⁴ / (χ μ² - 4 C_ζ²)` and
`γ_k ≤ 1 / L_d`, the asymptotic gradient descent iterates satisfy
`limsup_{k → ∞} (E(b_k) - E(b*)) ≤ (4 C_ζ² / (χ μ² - 4 C_ζ²)) E(b*)`. -/
theorem asymp_grad_descent_limsup {I_h : E →L[ℝ] E}
    {D_bF : E → Θ → Θ →L[ℝ] E} {μ C_ζ χ L_d γ_min γ_max : ℝ} {u : ℝ → E}
    {v : Θ → ℝ → E} {T : ℝ} {gradE : Θ → Θ} {b : ℕ → Θ} {γ : ℕ → ℝ} {bStar : Θ}
    (hμ : 0 < μ) (hCζ : 0 ≤ C_ζ)
    (hμ_thresh : 4 * C_ζ ^ 2 < χ * μ ^ 2)
    (hsmooth : Optimization.HasQuadSmooth L_d (assimilationLoss I_h u v T) gradE)
    (hγ_min_pos : 0 < γ_min)
    (hγ_max_lt : γ_max < 2 * μ ^ 4 / (χ * μ ^ 2 - 4 * C_ζ ^ 2))
    (hγ_bounds : ∀ k : ℕ, γ_min ≤ γ k ∧ γ k ≤ γ_max ∧ γ k ≤ 1 / L_d)
    (hstep : ∀ k : ℕ, b (k + 1) = b k - γ k • asympLossGrad I_h D_bF μ u v T (b k))
    (hgrad_err : ∀ k : ℕ, ‖gradE (b k) - asympLossGrad I_h D_bF μ u v T (b k)‖ ≤
      (C_ζ / μ ^ 2) * ‖I_h (v (b k) T - u T)‖)
    (hpl : ∀ k : ℕ, (χ / (2 * μ ^ 2) - C_ζ ^ 2 / μ ^ 4) *
        (assimilationLoss I_h u v T (b k) - assimilationLoss I_h u v T bStar) ≤
      (1 / 2 : ℝ) * ‖gradE (b k)‖ ^ 2 +
        (C_ζ ^ 2 / μ ^ 4) * assimilationLoss I_h u v T bStar) :
    Filter.limsup (fun k : ℕ ↦
      assimilationLoss I_h u v T (b k) - assimilationLoss I_h u v T bStar) Filter.atTop ≤
      (4 * C_ζ ^ 2 / (χ * μ ^ 2 - 4 * C_ζ ^ 2)) * assimilationLoss I_h u v T bStar := by
  set c : ℝ := (χ * μ ^ 2 - 4 * C_ζ ^ 2) / (2 * μ ^ 4)
  set M : ℝ := (4 * C_ζ ^ 2 / (χ * μ ^ 2 - 4 * C_ζ ^ 2)) * assimilationLoss I_h u v T bStar
  set d : ℕ → ℝ := fun k ↦ assimilationLoss I_h u v T (b k) - assimilationLoss I_h u v T bStar
  set B₀ : ℝ := max (d 0 - M) 0
  have hnum_pos : 0 < χ * μ ^ 2 - 4 * C_ζ ^ 2 := sub_pos.2 hμ_thresh
  have hc_pos : 0 < c := by
    dsimp [c]
    positivity
  have hr_lt_one : 1 - γ_min * c < 1 := by
    have : 0 < γ_min * c := mul_pos hγ_min_pos hc_pos
    linarith
  have hr_nonneg : 0 ≤ 1 - γ_min * c := by
    have hγ_min_le_max : γ_min ≤ γ_max := (hγ_bounds 0).1.trans (hγ_bounds 0).2.1
    have hγ_min_lt : γ_min < 2 * μ ^ 4 / (χ * μ ^ 2 - 4 * C_ζ ^ 2) :=
      lt_of_le_of_lt hγ_min_le_max hγ_max_lt
    have hmul : γ_min * c < 1 := by
      dsimp [c]
      rw [mul_div_assoc', div_lt_one (by positivity)]
      rw [lt_div_iff₀ hnum_pos] at hγ_min_lt
      linarith
    linarith
  have hbound : ∀ k : ℕ, d k ≤ M + (1 - γ_min * c) ^ k * B₀ := fun k ↦
    asymp_grad_descent_iterate_le hμ hCζ hμ_thresh hsmooth hγ_min_pos hγ_max_lt
      hγ_bounds hstep hgrad_err hpl k
  have htend : Tendsto (fun k : ℕ ↦ M + (1 - γ_min * c) ^ k * B₀) atTop (nhds M) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt_one
    simpa using tendsto_const_nhds.add (hpow.mul_const B₀)
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop d := by
    refine ⟨-assimilationLoss I_h u v T bStar, fun a ha ↦ ?_⟩
    obtain ⟨k, hk⟩ := (eventually_map.1 ha).exists
    have hnn := assimilationLoss_nonneg I_h u v T (b k)
    dsimp [d] at hk hnn
    linarith
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ M + (1 - γ_min * c) ^ k * B₀) :=
    htend.isBoundedUnder_le
  calc
    Filter.limsup d atTop
      ≤ Filter.limsup (fun k : ℕ ↦ M + (1 - γ_min * c) ^ k * B₀) atTop :=
        limsup_le_limsup (Eventually.of_forall hbound) hcobdd hbdd
    _ = M := htend.limsup_eq

end GradientDescentConvergence

section InlineEpochs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [CompleteSpace Θ]

omit [CompleteSpace Θ] in
/-- **Section 5.3 (`sec:inline`), Equation (1229) — Epoch sensitivity transition**:
if `b_prev : Θ → Θ` maps `b_{k+1}` to `b_k` with Fréchet derivative `D_bprev` at `b_{k+1}` and
`c ↦ v c t_k` has Fréchet derivative `W_k` at `b_prev b_{k+1}`, then the initial sensitivity at
the start of epoch `k + 1` satisfies `D_{b_{k+1}} v(t_k; b_k) = W_k ∘ D_bprev`. -/
theorem inline_epoch_sensitivity_transition (v : Θ → ℝ → E) (t_k : ℝ) (b_prev : Θ → Θ)
    (b_next : Θ) {W_k : Θ →L[ℝ] E} {D_bprev : Θ →L[ℝ] Θ}
    (hv : HasFDerivAt (fun c ↦ v c t_k) W_k (b_prev b_next))
    (hb : HasFDerivAt b_prev D_bprev b_next) :
    HasFDerivAt (fun c ↦ v (b_prev c) t_k) (W_k.comp D_bprev) b_next :=
  hv.comp b_next hb

/-- **Section 5.3 (`sec:inline`), Equation (1258) — Neumann-series inverse perturbation bound**:
on a complete normed space `Θ`, if `‖A - I‖ ≤ δ < 1`, then `A` is an invertible continuous linear
operator (`u : (Θ →L[ℝ] Θ)ˣ` with `(u : Θ →L[ℝ] Θ) = A`) whose inverse satisfies
`‖(↑u⁻¹ : Θ →L[ℝ] Θ) - I‖ ≤ δ / (1 - δ)`. -/
theorem opNorm_inv_sub_id_le_of_opNorm_sub_id_lt_one (A : Θ →L[ℝ] Θ) {δ : ℝ}
    (hδ_nn : 0 ≤ δ) (hδ_lt : δ < 1)
    (hA : ‖A - ContinuousLinearMap.id ℝ Θ‖ ≤ δ) :
    ∃ u : (Θ →L[ℝ] Θ)ˣ,
      (u : Θ →L[ℝ] Θ) = A ∧
        ‖(↑u⁻¹ : Θ →L[ℝ] Θ) - ContinuousLinearMap.id ℝ Θ‖ ≤ δ / (1 - δ) := by
  set I_op : Θ →L[ℝ] Θ := ContinuousLinearMap.id ℝ Θ
  set T : Θ →L[ℝ] Θ := I_op - A
  have hT_le : ‖T‖ ≤ δ := by
    dsimp [T, I_op]
    rwa [norm_sub_rev]
  have hT_lt : ‖T‖ < 1 := lt_of_le_of_lt hT_le hδ_lt
  set u : (Θ →L[ℝ] Θ)ˣ := Units.oneSub T hT_lt
  have hu_val : (u : Θ →L[ℝ] Θ) = A := by
    change (1 : Θ →L[ℝ] Θ) - T = A
    have h1 : (1 : Θ →L[ℝ] Θ) = I_op := rfl
    rw [h1]
    dsimp [T]
    abel
  have hinv_eq : (↑u⁻¹ : Θ →L[ℝ] Θ) = I_op + T * (↑u⁻¹ : Θ →L[ℝ] Θ) := by
    have h1 := NormedRing.inverse_one_sub_nth_order' 1 hT_lt
    rw [NormedRing.inverse_one_sub T hT_lt] at h1
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, pow_one] at h1
    exact h1
  have h1mδ : 0 < 1 - δ := sub_pos.2 hδ_lt
  have hinv_norm_le : ‖(↑u⁻¹ : Θ →L[ℝ] Θ)‖ ≤ 1 / (1 - δ) := by
    have htri : ‖(↑u⁻¹ : Θ →L[ℝ] Θ)‖ ≤ ‖I_op‖ + ‖T‖ * ‖(↑u⁻¹ : Θ →L[ℝ] Θ)‖ := by
      calc
        ‖(↑u⁻¹ : Θ →L[ℝ] Θ)‖ = ‖I_op + T * (↑u⁻¹ : Θ →L[ℝ] Θ)‖ := congrArg norm hinv_eq
        _ ≤ ‖I_op‖ + ‖T * (↑u⁻¹ : Θ →L[ℝ] Θ)‖ := norm_add_le _ _
        _ ≤ ‖I_op‖ + ‖T‖ * ‖(↑u⁻¹ : Θ →L[ℝ] Θ)‖ := by gcongr; exact norm_mul_le T _
    have hI_le : ‖I_op‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hT_mul : ‖T‖ * ‖(↑u⁻¹ : Θ →L[ℝ] Θ)‖ ≤ δ * ‖(↑u⁻¹ : Θ →L[ℝ] Θ)‖ :=
      mul_le_mul_of_nonneg_right hT_le (norm_nonneg _)
    have hmul : (1 - δ) * ‖(↑u⁻¹ : Θ →L[ℝ] Θ)‖ ≤ 1 := by linarith
    rw [le_div_iff₀ h1mδ]
    linarith [show ‖(↑u⁻¹ : Θ →L[ℝ] Θ)‖ * (1 - δ) = (1 - δ) * ‖(↑u⁻¹ : Θ →L[ℝ] Θ)‖ by ring]
  have hdiff_eq : (↑u⁻¹ : Θ →L[ℝ] Θ) - I_op = T * (↑u⁻¹ : Θ →L[ℝ] Θ) := by
    calc
      (↑u⁻¹ : Θ →L[ℝ] Θ) - I_op = (I_op + T * (↑u⁻¹ : Θ →L[ℝ] Θ)) - I_op :=
        congrArg (· - I_op) hinv_eq
      _ = T * (↑u⁻¹ : Θ →L[ℝ] Θ) := add_sub_cancel_left _ _
  refine ⟨u, hu_val, ?_⟩
  rw [hdiff_eq]
  calc
    ‖T * (↑u⁻¹ : Θ →L[ℝ] Θ)‖ ≤ ‖T‖ * ‖(↑u⁻¹ : Θ →L[ℝ] Θ)‖ := norm_mul_le T _
    _ ≤ δ * (1 / (1 - δ)) := mul_le_mul hT_le hinv_norm_le (norm_nonneg _) hδ_nn
    _ = δ / (1 - δ) := by ring

/-- Specialization of `opNorm_inv_sub_id_le_of_opNorm_sub_id_lt_one` to an epoch parameter update
with `‖D_{b_k} b_{k+1} - I‖ ≤ (γ_k C_M) / μ`, yielding
`‖(D_{b_k} b_{k+1})⁻¹ - I‖ ≤ (γ_k C_M) / (μ - γ_k C_M)`. -/
theorem opNorm_epoch_param_inv_sub_id_le (D_bnext : Θ →L[ℝ] Θ) {μ γ_k C_M : ℝ}
    (hμ : 0 < μ) (hγ : 0 ≤ γ_k) (hCM : 0 ≤ C_M) (hsmall : γ_k * C_M < μ)
    (hD : ‖D_bnext - ContinuousLinearMap.id ℝ Θ‖ ≤ (γ_k * C_M) / μ) :
    ∃ u : (Θ →L[ℝ] Θ)ˣ,
      (u : Θ →L[ℝ] Θ) = D_bnext ∧
        ‖(↑u⁻¹ : Θ →L[ℝ] Θ) - ContinuousLinearMap.id ℝ Θ‖ ≤ (γ_k * C_M) / (μ - γ_k * C_M) := by
  have hδ_nn : 0 ≤ (γ_k * C_M) / μ := by positivity
  have hδ_lt : (γ_k * C_M) / μ < 1 := (div_lt_one hμ).2 hsmall
  obtain ⟨u, hu, hbound⟩ := opNorm_inv_sub_id_le_of_opNorm_sub_id_lt_one D_bnext hδ_nn hδ_lt hD
  have hsub_ne : μ - γ_k * C_M ≠ 0 := (sub_pos.2 hsmall).ne'
  have halg : ((γ_k * C_M) / μ) / (1 - (γ_k * C_M) / μ) = (γ_k * C_M) / (μ - γ_k * C_M) := by
    field_simp [hμ.ne', hsub_ne]
  exact ⟨u, hu, halg ▸ hbound⟩

end InlineEpochs

end Papers.arxiv_2610_02686
