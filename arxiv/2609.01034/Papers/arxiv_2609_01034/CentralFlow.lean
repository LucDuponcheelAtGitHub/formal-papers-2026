module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Berthier, "The Multiple Timescales
   of Gradient Descent on the Edge of Stability: A Perturbative Derivation of the Central Flow",
   arXiv:2609.01034 (v1), https://arxiv.org/abs/2609.01034. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.SymmetricFrobenius
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2609_01034.ArbitraryCodim
public import Papers.arxiv_2609_01034.CodimOne
public import Papers.arxiv_2609_01034.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Module
import Papers.arxiv_2609_01034.MultiscaleTaylor
import TauCeti.Analysis.Calculus.Gradient

/-!
# Convergence to the Central Flow, Loss Monotonicity, and Moving-EoS Witness (`arXiv:2609.01034v1`)

This module formalizes Section 3 (Results 3.1 and 3.2) of Raphaël Berthier,
*"The Multiple Timescales of Gradient Descent on the Edge of Stability: A Perturbative Derivation
of the Central Flow"* (`arXiv:2609.01034v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2609_01034.tendsto_floor_mul_nhdsWithin`,
  `Papers.arxiv_2609_01034.tendsto_multiscaleApprox2_rescaled`,
  `Papers.arxiv_2609_01034.tendsto_rescaledIterates_of_multiscaleApprox2`: convergence transfer
  from `IsMultiscaleExpansion2` to slow-time rescaled iterates $z(\lfloor t_3 / \varepsilon
  \rfloor)$.
* `Papers.arxiv_2609_01034.result_conv_cf`,
  `Papers.arxiv_2609_01034.result_conv_cf_general`,
  `Papers.arxiv_2609_01034.result_conv_cf_of_result_conv_cf_general`,
  `Papers.arxiv_2609_01034.result_conv_cf_general_of_rescaledIterates`,
  `Papers.arxiv_2609_01034.result_conv_cf_of_rescaledIterates`: Results 3.1 and 3.2, their
  codimension-one specialization link, and rescaled-iterate formulations.
* `Papers.arxiv_2609_01034.inner_adjoint_sharpHessianDerivY_deriv_eq_zero`,
  `Papers.arxiv_2609_01034.centralFlow_loss_hasDerivAt`,
  `Papers.arxiv_2609_01034.centralFlow_loss_antitone`: complementarity orthogonality
  $\langle (D_y S)^*[\Sigma], \partial_{t_3} y_0 \rangle = 0$ and loss dissipation
  $\frac{\mathrm{d}}{\mathrm{d} t_3} h(0, y_0(t_3)) = -\eta^{-1} \|\partial_{t_3} y_0\|^2 \le 0$.
* `Papers.arxiv_2609_01034.movingEoSG`, `Papers.arxiv_2609_01034.movingEoSH`,
  `Papers.arxiv_2609_01034.gdIterates_movingEoS`,
  `Papers.arxiv_2609_01034.movingEoS_gdIterates_converges_to_centralFlow`: explicit moving
  edge-of-stability GD trajectory converging as $\varepsilon \to 0^+$ to a non-stationary central
  flow.

## Source correspondence & Formalization Notes

* `notes.tex`, Section 3 (Result 3.1, Result 3.2, lines 90--150). Consistent with `notes.tex:114`
  (acknowledging formal derivations), `result_conv_cf*` are conditioned on `IsMultiscaleExpansion2`
  with $C^3$/$C^1$ regularity and valley strict positivity (`notes.tex:82`), and
  `result_conv_cf*_of_rescaledIterates` bridge `rescaledIterates` convergence via local uniform
  bounds `hbdd` and vanishing multiscale remainder `hrem`.
-/

public section

namespace Papers.arxiv_2609_01034

open Filter Topology Asymptotics InnerProductSpace
open scoped RealInnerProductSpace ContDiff

/-! ### 1. Rescaled Iterates and Multiscale Convergence Transfer -/

section RescaledTransfer

/-- Slow-time floor rescaling $\lfloor t_3 / \varepsilon \rfloor \varepsilon \to t_3$ as
$\varepsilon \to 0^+$ for any $t_3 \ge 0$. -/
theorem tendsto_floor_mul_nhdsWithin {t₃ : ℝ} (ht₃ : 0 ≤ t₃) :
    Tendsto (fun ε : ℝ ↦ (⌊t₃ / ε⌋₊ : ℝ) * ε) (𝓝[>] (0 : ℝ)) (𝓝 t₃) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)) (a := 0)))
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hmul_le : (⌊t₃ / ε⌋₊ : ℝ) * ε ≤ t₃ :=
    (le_div_iff₀ hε).mp (Nat.floor_le (div_nonneg ht₃ hε.le))
  have hmul_lt : t₃ < ((⌊t₃ / ε⌋₊ : ℝ) + 1) * ε :=
    (div_lt_iff₀ hε).mp (Nat.lt_floor_add_one (t₃ / ε))
  rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hmul_le)]
  dsimp only [id_eq]
  linarith

private theorem tendsto_sqrt_Ioi_zero_cf : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  simpa [Real.sqrt_zero] using
    (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

/-- Under local uniform boundedness of $z_1, z_2$ on $[t_3 - 1, t_3]$, the multiscale
approximation `multiscaleApprox2` evaluated along $(t_1, t_2, t_3) = (\lfloor t_3 / \varepsilon
\rfloor, \varepsilon^{1/2} \lfloor t_3 / \varepsilon \rfloor, \varepsilon \lfloor t_3 / \varepsilon
\rfloor)$ converges to $(0, y_0(t_3))$ as $\varepsilon \to 0^+$. -/
theorem tendsto_multiscaleApprox2_rescaled {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] {g h : ValleySpace X Y → ℝ} {η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y} (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y)
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    {t₃ : ℝ} (ht₃ : 0 ≤ t₃) {R₁ R₂ : ℝ}
    (hbdd : ∀ (k : ℕ) (t₂ s₃ : ℝ), t₃ - 1 ≤ s₃ → s₃ ≤ t₃ →
      ‖z₁ k t₂ s₃‖ ≤ R₁ ∧ ‖z₂ k t₂ s₃‖ ≤ R₂) :
    Tendsto
      (fun ε : ℝ ↦
        multiscaleApprox2 z₀ z₁ z₂ ε ⌊t₃ / ε⌋₊ (Real.sqrt ε * ⌊t₃ / ε⌋₊) (ε * ⌊t₃ / ε⌋₊))
      (𝓝[>] (0 : ℝ)) (𝓝 (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))) := by
  let y₀ : ℝ → Y := fun s ↦ valleyY (z₀ 0 0 s)
  have hz₀_eq : ∀ k t₂ s₃, z₀ k t₂ s₃ = valleyPoint 0 (y₀ s₃) := fun k t₂ s₃ ↦
    ValleySpace.ext (by rw [valleyX_valleyPoint, hx₀]) (by
      rw [valleyY_valleyPoint]
      exact valleyY_z₀_eq_of_isMultiscaleExpansion2 hg hh hV he hx₀ k t₂ s₃)
  have hy₀_cont : Continuous y₀ := by
    rw [show y₀ = fun s ↦ valleySnd X Y (z₀ 0 (0 : ℝ) s) from
      funext fun s ↦ (valleySnd_apply X Y _).symm]
    exact ((valleySnd X Y).contDiff.comp ((he.contDiff_z₀ 0).comp
      (contDiff_const.prodMk contDiff_id))).continuous
  have hvp_cont : Continuous (fun s : ℝ ↦ valleyPoint (0 : X) (y₀ s)) :=
    (valleyInr X Y).continuous.comp hy₀_cont |>.congr fun s ↦ valleyInr_apply X Y (y₀ s)
  have hfloor : Tendsto (fun ε : ℝ ↦ ε * (⌊t₃ / ε⌋₊ : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 t₃) := by
    simpa [mul_comm] using tendsto_floor_mul_nhdsWithin ht₃
  have hz₀_lim : Tendsto
      (fun ε : ℝ ↦ z₀ ⌊t₃ / ε⌋₊ (Real.sqrt ε * ⌊t₃ / ε⌋₊) (ε * ⌊t₃ / ε⌋₊))
      (𝓝[>] (0 : ℝ)) (𝓝 (valleyPoint 0 (y₀ t₃))) :=
    (hvp_cont.continuousAt.tendsto.comp hfloor).congr fun ε ↦ (hz₀_eq _ _ _).symm
  have hs₃_mem : ∀ {ε : ℝ}, ε ∈ Set.Ioo (0 : ℝ) 1 →
      t₃ - 1 ≤ ε * (⌊t₃ / ε⌋₊ : ℝ) ∧ ε * (⌊t₃ / ε⌋₊ : ℝ) ≤ t₃ := fun {ε} hε ↦ by
    have hmul_le : ε * (⌊t₃ / ε⌋₊ : ℝ) ≤ t₃ := by
      rw [mul_comm]; exact (le_div_iff₀ hε.1).mp (Nat.floor_le (div_nonneg ht₃ hε.1.le))
    have hmul_lt : t₃ < ε * ((⌊t₃ / ε⌋₊ : ℝ) + 1) := by
      rw [mul_comm]; exact (div_lt_iff₀ hε.1).mp (Nat.lt_floor_add_one (t₃ / ε))
    exact ⟨by linarith [hε.2], hmul_le⟩
  have hz₁_lim : Tendsto
      (fun ε : ℝ ↦ Real.sqrt ε • z₁ ⌊t₃ / ε⌋₊ (Real.sqrt ε * ⌊t₃ / ε⌋₊) (ε * ⌊t₃ / ε⌋₊))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using tendsto_sqrt_Ioi_zero_cf.mul_const R₁)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hs := hs₃_mem hε
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg ε)]
    exact mul_le_mul_of_nonneg_left (hbdd _ _ _ hs.1 hs.2).1 (Real.sqrt_nonneg ε)
  have hz₂_lim : Tendsto
      (fun ε : ℝ ↦ ε • z₂ ⌊t₃ / ε⌋₊ (Real.sqrt ε * ⌊t₃ / ε⌋₊) (ε * ⌊t₃ / ε⌋₊))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using (tendsto_id.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)) (a := 0))).mul_const R₂)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hs := hs₃_mem hε
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε.1]
    exact mul_le_mul_of_nonneg_left (hbdd _ _ _ hs.1 hs.2).2 hε.1.le
  simpa only [multiscaleApprox2_apply, add_zero] using (hz₀_lim.add hz₁_lim).add hz₂_lim

/-- Convergence transfer from `multiscaleApprox2` to slow-time `rescaledIterates` when the
remainder vanishes as $\varepsilon \to 0^+$. -/
theorem tendsto_rescaledIterates_of_multiscaleApprox2 {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] {g h : ValleySpace X Y → ℝ} {η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y} (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y)
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    {t₃ : ℝ} (ht₃ : 0 ≤ t₃) {R₁ R₂ : ℝ}
    (hbdd : ∀ (k : ℕ) (t₂ s₃ : ℝ), t₃ - 1 ≤ s₃ → s₃ ≤ t₃ →
      ‖z₁ k t₂ s₃‖ ≤ R₁ ∧ ‖z₂ k t₂ s₃‖ ≤ R₂)
    {zInit : ℝ → ValleySpace X Y}
    (hrem : Tendsto
      (fun ε : ℝ ↦
        rescaledIterates (perturbedLoss g h ε) η ε (zInit ε) t₃ -
          multiscaleApprox2 z₀ z₁ z₂ ε ⌊t₃ / ε⌋₊ (Real.sqrt ε * ⌊t₃ / ε⌋₊) (ε * ⌊t₃ / ε⌋₊))
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun ε : ℝ ↦ rescaledIterates (perturbedLoss g h ε) η ε (zInit ε) t₃)
      (𝓝[>] (0 : ℝ)) (𝓝 (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))) := by
  have happrox := tendsto_multiscaleApprox2_rescaled hg hh hV he hx₀ ht₃ hbdd
  simpa only [sub_add_cancel, zero_add] using hrem.add happrox

end RescaledTransfer

/-! ### 2. Results 3.1 & 3.2 and Codimension-One Specialization -/

section CentralFlowResults

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Result 3.1**: in codimension one ($\dim_{\mathbb{R}} X = 1$), a
non-secular expansion staying in the stable valley $V_{\mathrm{S}}$ decouples as
$z_0 = (0, y_0(t_3))$ and satisfies the constrained central flow ODE with scalar Lagrange
multiplier $\sigma^2(t_3) \ge 0$ and complementarity slackness $\sigma^2(t_3) = 0$ or
$\eta S(0, y_0(t_3)) = 2$. -/
theorem result_conv_cf (hdim : Module.finrank ℝ X = 1)
    {g h : ValleySpace X Y → ℝ} {η : ℝ} {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y}
    (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (hη : 0 < η)
    (hsp : ∀ t₃, IsStrictlyPositive (sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))))
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (hstable : ∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (z₀ t₁ t₂ t₃)) ∈ stableValley g η) :
    let y₀ := fun t₃ ↦ valleyY (z₀ 0 0 t₃)
    (∀ t₁ t₂ t₃, z₀ t₁ t₂ t₃ = valleyPoint 0 (y₀ t₃)) ∧
      ∃ sigmaSq : ℝ → ℝ, ∀ t₃ : ℝ, 0 ≤ sigmaSq t₃ ∧
        (sigmaSq t₃ = 0 ∨ η * sharpScalar g (valleyPoint 0 (y₀ t₃)) = 2) ∧
        deriv y₀ t₃ = -η • (gradY h 0 (y₀ t₃) +
          (sigmaSq t₃ / 2) • gradient (fun y' ↦ sharpScalar g (valleyPoint 0 y')) (y₀ t₃)) := by
  refine ⟨fun t₁ t₂ t₃ ↦ ValleySpace.ext (by rw [valleyX_valleyPoint, hx₀]) (by
      rw [valleyY_valleyPoint]
      exact valleyY_z₀_eq_of_isMultiscaleExpansion2 hg hh hV he hx₀ t₁ t₂ t₃),
    codimOne_centralFlow_exists hdim hg hh hV hη hsp he hx₀ hstable⟩

/-- **Result 3.2**: in arbitrary finite codimension, a
non-secular expansion staying in the stable valley $V_{\mathrm{S}}$ decouples as
$z_0 = (0, y_0(t_3))$ and satisfies the constrained central flow ODE with positive semidefinite
operator multiplier $\Sigma(t_3) \in \mathrm{Sym}_+ X$ and Frobenius complementarity
$\langle \Sigma(t_3), 2\,\mathrm{Id}_X - \eta S(0, y_0(t_3)) \rangle_{\mathrm{F}} = 0$. -/
theorem result_conv_cf_general
    {g h : ValleySpace X Y → ℝ} {η : ℝ} {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y}
    (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (hη : 0 < η)
    (hsp : ∀ t₃, IsStrictlyPositive (sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))))
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (hstable : ∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (z₀ t₁ t₂ t₃)) ∈ stableValley g η) :
    let y₀ := fun t₃ ↦ valleyY (z₀ 0 0 t₃)
    (∀ t₁ t₂ t₃, z₀ t₁ t₂ t₃ = valleyPoint 0 (y₀ t₃)) ∧
      ∃ Sigmaf : ℝ → SymmetricFrobenius X, ∀ t₃ : ℝ, (Sigmaf t₃).IsPositive ∧
        ⟪Sigmaf t₃,
          (2 : ℝ) • SymmetricFrobenius.id X - η • sharpHessian g (valleyPoint 0 (y₀ t₃))⟫_ℝ = 0 ∧
        deriv y₀ t₃ = -η • (gradY h 0 (y₀ t₃) +
          (2⁻¹ : ℝ) • (sharpHessianDerivY g 0 (y₀ t₃)).adjoint (Sigmaf t₃)) := by
  refine ⟨fun t₁ t₂ t₃ ↦ ValleySpace.ext (by rw [valleyX_valleyPoint, hx₀]) (by
      rw [valleyY_valleyPoint]
      exact valleyY_z₀_eq_of_isMultiscaleExpansion2 hg hh hV he hx₀ t₁ t₂ t₃),
    arbitraryCodim_centralFlow_exists hg hh hV hη hsp he hx₀ hstable⟩

/-- Explicit specialization of Result 3.2 to Result 3.1 when $\dim_{\mathbb{R}} X = 1$:
taking $\sigma^2 = \mathrm{Tr}(\Sigma)$ recovers nonnegativity, scalar complementarity slackness,
and the codimension-one central flow equation. -/
theorem result_conv_cf_of_result_conv_cf_general (hdim : Module.finrank ℝ X = 1)
    {g h : ValleySpace X Y → ℝ} (hg : ContDiff ℝ 3 g) {y₀ : ℝ → Y} {η t₃ : ℝ}
    {Sigma : SymmetricFrobenius X} (hpos : Sigma.IsPositive)
    (hcomp : ⟪Sigma,
      (2 : ℝ) • SymmetricFrobenius.id X - η • sharpHessian g (valleyPoint 0 (y₀ t₃))⟫_ℝ = 0)
    (hode : deriv y₀ t₃ = -η • (gradY h 0 (y₀ t₃) +
      (2⁻¹ : ℝ) • (sharpHessianDerivY g 0 (y₀ t₃)).adjoint Sigma)) :
    let sigmaSq := SymmetricFrobenius.traceCLM Sigma
    0 ≤ sigmaSq ∧ (sigmaSq = 0 ∨ η * sharpScalar g (valleyPoint 0 (y₀ t₃)) = 2) ∧
      deriv y₀ t₃ = -η • (gradY h 0 (y₀ t₃) +
        (sigmaSq / 2) • gradient (fun y' ↦ sharpScalar g (valleyPoint 0 y')) (y₀ t₃)) := by
  intro sigmaSq
  obtain ⟨e, he_norm⟩ := exists_norm_eq_one_of_finrank_eq_one hdim
  have hid_rank : SymmetricFrobenius.rankOneSelf e = SymmetricFrobenius.id X := by
    rw [rankOneSelf_eq_norm_sq_smul_id_of_finrank_eq_one hdim e, he_norm, one_pow, one_smul]
  have htr_id : ⟪SymmetricFrobenius.id X, SymmetricFrobenius.id X⟫_ℝ = 1 := by
    rw [← innerSL_apply_apply, ← SymmetricFrobenius.traceCLM_def, ← hid_rank,
      SymmetricFrobenius.traceCLM_rankOneSelf, he_norm, one_pow]
  have hSigma_eq : Sigma = sigmaSq • SymmetricFrobenius.id X :=
    eq_traceCLM_smul_id_of_finrank_eq_one hdim Sigma
  have hS_eq : sharpHessian g (valleyPoint 0 (y₀ t₃)) =
      sharpScalar g (valleyPoint 0 (y₀ t₃)) • SymmetricFrobenius.id X := by
    rw [sharpScalar_def]
    exact eq_traceCLM_smul_id_of_finrank_eq_one hdim _
  have hslack : sigmaSq = 0 ∨ η * sharpScalar g (valleyPoint 0 (y₀ t₃)) = 2 := by
    rw [hSigma_eq, hS_eq, smul_smul, ← sub_smul, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, htr_id, mul_one, mul_eq_zero, sub_eq_zero] at hcomp
    exact hcomp.imp id fun h ↦ h.symm
  have hadj : (sharpHessianDerivY g 0 (y₀ t₃)).adjoint Sigma =
      sigmaSq • gradient (fun y' ↦ sharpScalar g (valleyPoint 0 y')) (y₀ t₃) := by
    rw [hSigma_eq, ← hid_rank, map_smul, adjoint_sharpHessianDerivY_rankOneSelf hdim hg (y₀ t₃) e,
      he_norm, one_pow, one_smul]
  refine ⟨(isPositive_iff_traceCLM_nonneg_of_finrank_eq_one hdim Sigma).mp hpos, hslack, ?_⟩
  rw [hode, hadj, smul_smul, show (2⁻¹ : ℝ) * sigmaSq = sigmaSq / 2 by ring]

/-- Rescaled-iterate formulation of **Result 3.2**: if `rescaledIterates` converges to `zLim`
and stays within $o(1)$ of a locally uniformly bounded `IsMultiscaleExpansion2`, then `zLim`
lies in $V = \{0\} \times Y$, matches $(0, y_0(t_3))$ for all $t_3 \ge 0$, and solves the
arbitrary-codimension central flow ODE at every $t_3 > 0$. -/
theorem result_conv_cf_general_of_rescaledIterates
    {g h : ValleySpace X Y → ℝ} {η : ℝ} {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y}
    {zInit zLim : ℝ → ValleySpace X Y}
    (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (hη : 0 < η)
    (hsp : ∀ t₃, IsStrictlyPositive (sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))))
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (hstable : ∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (z₀ t₁ t₂ t₃)) ∈ stableValley g η)
    (hconv : ∀ t₃ ≥ 0,
      Tendsto (fun ε : ℝ ↦ rescaledIterates (perturbedLoss g h ε) η ε (zInit ε) t₃)
        (𝓝[>] (0 : ℝ)) (𝓝 (zLim t₃)))
    (hbdd : ∀ t₃ ≥ 0, ∃ R₁ R₂ : ℝ, ∀ (k : ℕ) (t₂ s₃ : ℝ), t₃ - 1 ≤ s₃ → s₃ ≤ t₃ →
      ‖z₁ k t₂ s₃‖ ≤ R₁ ∧ ‖z₂ k t₂ s₃‖ ≤ R₂)
    (hrem : ∀ t₃ ≥ 0,
      Tendsto (fun ε : ℝ ↦
        rescaledIterates (perturbedLoss g h ε) η ε (zInit ε) t₃ -
          multiscaleApprox2 z₀ z₁ z₂ ε ⌊t₃ / ε⌋₊ (Real.sqrt ε * ⌊t₃ / ε⌋₊) (ε * ⌊t₃ / ε⌋₊))
        (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    (∀ t₃ ≥ 0, zLim t₃ = valleyPoint 0 (valleyY (z₀ 0 0 t₃))) ∧
      (∀ t₃ ≥ 0, valleyX (zLim t₃) = 0) ∧
      ∃ Sigmaf : ℝ → SymmetricFrobenius X, ∀ t₃ > 0,
        (Sigmaf t₃).IsPositive ∧
          ⟪Sigmaf t₃, (2 : ℝ) • SymmetricFrobenius.id X -
            η • sharpHessian g (valleyPoint 0 (valleyY (zLim t₃)))⟫_ℝ = 0 ∧
          deriv (fun s ↦ valleyY (zLim s)) t₃ = -η • (gradY h 0 (valleyY (zLim t₃)) +
            (2⁻¹ : ℝ) • (sharpHessianDerivY g 0 (valleyY (zLim t₃))).adjoint (Sigmaf t₃)) := by
  have hzLim : ∀ t₃ ≥ 0, zLim t₃ = valleyPoint 0 (valleyY (z₀ 0 0 t₃)) := fun t₃ ht₃ ↦ by
    obtain ⟨R₁, R₂, hbdd_t⟩ := hbdd t₃ ht₃
    exact tendsto_nhds_unique (hconv t₃ ht₃)
      (tendsto_rescaledIterates_of_multiscaleApprox2 hg hh hV he hx₀ ht₃ hbdd_t (hrem t₃ ht₃))
  obtain ⟨_, Sigmaf, hSigmaf⟩ := result_conv_cf_general hg hh hV hη hsp he hx₀ hstable
  refine ⟨hzLim, fun t₃ ht₃ ↦ by rw [hzLim t₃ ht₃, valleyX_valleyPoint], Sigmaf,
    fun t₃ ht₃ ↦ ?_⟩
  have hev : (fun s ↦ valleyY (zLim s)) =ᶠ[𝓝 t₃] (fun s ↦ valleyY (z₀ 0 0 s)) := by
    filter_upwards [Ioi_mem_nhds ht₃] with s (hs : 0 < s)
    rw [hzLim s hs.le, valleyY_valleyPoint]
  have hy_val : valleyY (zLim t₃) = valleyY (z₀ 0 0 t₃) := by
    rw [hzLim t₃ ht₃.le, valleyY_valleyPoint]
  simpa only [hy_val, hev.deriv_eq] using hSigmaf t₃

/-- Rescaled-iterate formulation of **Result 3.1** in codimension one ($\dim_{\mathbb{R}} X = 1$):
under the hypotheses of `result_conv_cf_general_of_rescaledIterates`, `zLim` stays in
$V = \{0\} \times Y$ for $t_3 \ge 0$ and solves the codimension-one central flow ODE at every
$t_3 > 0$. -/
theorem result_conv_cf_of_rescaledIterates (hdim : Module.finrank ℝ X = 1)
    {g h : ValleySpace X Y → ℝ} {η : ℝ} {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y}
    {zInit zLim : ℝ → ValleySpace X Y}
    (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (hη : 0 < η)
    (hsp : ∀ t₃, IsStrictlyPositive (sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))))
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (hstable : ∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (z₀ t₁ t₂ t₃)) ∈ stableValley g η)
    (hconv : ∀ t₃ ≥ 0,
      Tendsto (fun ε : ℝ ↦ rescaledIterates (perturbedLoss g h ε) η ε (zInit ε) t₃)
        (𝓝[>] (0 : ℝ)) (𝓝 (zLim t₃)))
    (hbdd : ∀ t₃ ≥ 0, ∃ R₁ R₂ : ℝ, ∀ (k : ℕ) (t₂ s₃ : ℝ), t₃ - 1 ≤ s₃ → s₃ ≤ t₃ →
      ‖z₁ k t₂ s₃‖ ≤ R₁ ∧ ‖z₂ k t₂ s₃‖ ≤ R₂)
    (hrem : ∀ t₃ ≥ 0,
      Tendsto (fun ε : ℝ ↦
        rescaledIterates (perturbedLoss g h ε) η ε (zInit ε) t₃ -
          multiscaleApprox2 z₀ z₁ z₂ ε ⌊t₃ / ε⌋₊ (Real.sqrt ε * ⌊t₃ / ε⌋₊) (ε * ⌊t₃ / ε⌋₊))
        (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    (∀ t₃ ≥ 0, zLim t₃ = valleyPoint 0 (valleyY (z₀ 0 0 t₃))) ∧
      (∀ t₃ ≥ 0, valleyX (zLim t₃) = 0) ∧
      ∃ sigmaSq : ℝ → ℝ, ∀ t₃ > 0,
        0 ≤ sigmaSq t₃ ∧
          (sigmaSq t₃ = 0 ∨ η * sharpScalar g (valleyPoint 0 (valleyY (zLim t₃))) = 2) ∧
          deriv (fun s ↦ valleyY (zLim s)) t₃ = -η • (gradY h 0 (valleyY (zLim t₃)) +
            (sigmaSq t₃ / 2) •
              gradient (fun y' ↦ sharpScalar g (valleyPoint 0 y')) (valleyY (zLim t₃))) := by
  obtain ⟨hzLim, hxLim, Sigmaf, hSigmaf⟩ :=
    result_conv_cf_general_of_rescaledIterates hg hh hV hη hsp he hx₀ hstable hconv hbdd hrem
  refine ⟨hzLim, hxLim, fun t₃ ↦ SymmetricFrobenius.traceCLM (Sigmaf t₃), fun t₃ ht₃ ↦ ?_⟩
  obtain ⟨hpos, hcomp, hode⟩ := hSigmaf t₃ ht₃
  exact result_conv_cf_of_result_conv_cf_general hdim hg hpos hcomp hode

end CentralFlowResults

/-! ### 3. Loss Monotonicity Along the Central Flow -/

section LossMonotonicity

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [FiniteDimensional ℝ X] [CompleteSpace Y] in
private theorem hasFDerivAt_valleyPoint_left_cf (y : Y) (x : X) :
    HasFDerivAt (fun x' : X ↦ valleyPoint x' y) (valleyInl X Y) x := by
  convert ((valleyInl X Y).hasFDerivAt (x := x)).add
    (hasFDerivAt_const (valleyPoint (0 : X) y) x) using 1 <;> [ext x'; skip] <;> simp

omit [FiniteDimensional ℝ X] [CompleteSpace Y] in
private theorem hasFDerivAt_valleyPoint_right_cf (x : X) (y : Y) :
    HasFDerivAt (fun y' : Y ↦ valleyPoint x y') (valleyInr X Y) y := by
  convert (hasFDerivAt_const (valleyPoint x (0 : Y)) y).add
    ((valleyInr X Y).hasFDerivAt (x := y)) using 1 <;> [ext y'; skip] <;> simp

private theorem sharpHessianOp_eq_comp_fderiv_cf {g : ValleySpace X Y → ℝ} (hg : ContDiff ℝ 2 g)
    (z : ValleySpace X Y) :
    sharpHessianOp g z = (valleyFst X Y).comp ((fderiv ℝ (gradient g) z).comp (valleyInl X Y)) := by
  have hdg := hg.differentiable (by norm_num)
  have hd_grad := (hg.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero
  rw [sharpHessianOp_def, show (fun x' : X ↦ gradX g x' (valleyY z)) =
      ((valleyFst X Y) ∘ gradient g) ∘ (fun x' : X ↦ valleyPoint x' (valleyY z)) from
    funext fun x' ↦ by
      rw [Function.comp_apply, Function.comp_apply, gradient_valleyPoint (hdg _),
        valleyFst_apply, valleyX_valleyPoint]]
  have h1 : HasFDerivAt ((valleyFst X Y) ∘ gradient g)
      ((valleyFst X Y).comp (fderiv ℝ (gradient g) z)) (valleyPoint (valleyX z) (valleyY z)) := by
    rw [valleyPoint_valleyX_valleyY]
    exact HasFDerivAt.comp z (valleyFst X Y).hasFDerivAt (hd_grad z).hasFDerivAt
  exact (h1.comp (valleyX z) (hasFDerivAt_valleyPoint_left_cf (valleyY z) (valleyX z))).fderiv

private theorem contDiff_sharpHessian_cf {g : ValleySpace X Y → ℝ} (hg : ContDiff ℝ 3 g) :
    ContDiff ℝ 1 (sharpHessian g) := by
  let L : (ValleySpace X Y →L[ℝ] ValleySpace X Y) →L[ℝ] (X →L[ℝ] X) :=
    (ContinuousLinearMap.compL ℝ X (ValleySpace X Y) X (valleyFst X Y)).comp
      ((ContinuousLinearMap.compL ℝ X (ValleySpace X Y) (ValleySpace X Y)).flip (valleyInl X Y))
  rw [show sharpHessian g = (SymmetricFrobenius.symmPartCLM.comp L) ∘ fderiv ℝ (gradient g) from
    funext fun z ↦ by
      simp [L, sharpHessian_def, sharpHessianOp_eq_comp_fderiv_cf (hg.of_le (by norm_num))]]
  exact (SymmetricFrobenius.symmPartCLM.comp L).contDiff.comp
    ((hg.gradient_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num))

/-- Complementarity orthogonality along the stable valley: if $S \in \mathrm{Sym}_+ X$ satisfies
$\langle S, 2\,\mathrm{Id}_X - \eta S(0, y_0(t_3)) \rangle_{\mathrm{F}} = 0$ and $(0, y_0(s))
\in V_{\mathrm{S}}$ for all $s$, then $\langle (D_y S(0, y_0(t_3)))^*[S], \partial_{t_3} y_0(t_3)
\rangle = 0$. -/
theorem inner_adjoint_sharpHessianDerivY_deriv_eq_zero
    {g : ValleySpace X Y → ℝ} (hg : ContDiff ℝ 3 g) {y₀ : ℝ → Y} {η t₃ : ℝ}
    (hy₀ : DifferentiableAt ℝ y₀ t₃)
    (hstable : ∀ s : ℝ, valleyPoint 0 (y₀ s) ∈ stableValley g η) (hη : 0 < η)
    {S : SymmetricFrobenius X} (hS : S.IsPositive)
    (hcomp : ⟪S,
      (2 : ℝ) • SymmetricFrobenius.id X - η • sharpHessian g (valleyPoint 0 (y₀ t₃))⟫_ℝ = 0) :
    ⟪(sharpHessianDerivY g 0 (y₀ t₃)).adjoint S, deriv y₀ t₃⟫_ℝ = 0 := by
  let M : ℝ → SymmetricFrobenius X := fun s ↦
    (2 : ℝ) • SymmetricFrobenius.id X - η • sharpHessian g (valleyPoint 0 (y₀ s))
  have hM_pos : ∀ s : ℝ, (M s).IsPositive := fun s ↦ by
    have hle := ((mem_stableValley_iff g η _).mp (hstable s)).2
    have hclm : (M s).toCLM = (2 : ℝ) • ContinuousLinearMap.id ℝ X -
        η • sharpHessianOp g (valleyPoint 0 (y₀ s)) := by
      simp only [M, SymmetricFrobenius.toCLM_sub, SymmetricFrobenius.toCLM_smul,
        SymmetricFrobenius.toCLM_id, toCLM_sharpHessian_eq_sharpHessianOp (hg.of_le (by norm_num))]
    rw [SymmetricFrobenius.isPositive_iff, hclm, ← ContinuousLinearMap.nonneg_iff_isPositive]
    exact sub_nonneg.mpr hle
  have hmin : IsLocalMin (fun s : ℝ ↦ ⟪S, M s⟫_ℝ) t₃ :=
    Eventually.of_forall fun s ↦ by
      change ⟪S, M t₃⟫_ℝ ≤ ⟪S, M s⟫_ℝ
      rw [show ⟪S, M t₃⟫_ℝ = 0 from hcomp]
      exact SymmetricFrobenius.inner_nonneg_of_isPositive hS (hM_pos s)
  have hS_fderiv : HasFDerivAt (fun y' : Y ↦ sharpHessian g (valleyPoint 0 y'))
      (sharpHessianDerivY g 0 (y₀ t₃)) (y₀ t₃) := by
    have hc := ((contDiff_sharpHessian_cf hg).differentiable one_ne_zero
      (valleyPoint 0 (y₀ t₃))).hasFDerivAt.comp (y₀ t₃) (hasFDerivAt_valleyPoint_right_cf 0 (y₀ t₃))
    rw [sharpHessianDerivY_def]
    exact hc.fderiv ▸ hc
  have hinner_S_deriv : HasDerivAt (fun s : ℝ ↦ ⟪S, sharpHessian g (valleyPoint 0 (y₀ s))⟫_ℝ)
      ⟪S, sharpHessianDerivY g 0 (y₀ t₃) (deriv y₀ t₃)⟫_ℝ t₃ := by
    have hd := ((innerSL ℝ S).hasFDerivAt
      (x := sharpHessian g (valleyPoint 0 (y₀ t₃)))).comp_hasDerivAt
      t₃ (hS_fderiv.comp_hasDerivAt t₃ hy₀.hasDerivAt)
    simpa only [Function.comp_def, innerSL_apply_apply] using hd
  have hinner_deriv : HasDerivAt (fun s : ℝ ↦ ⟪S, M s⟫_ℝ)
      (-(η * ⟪S, sharpHessianDerivY g 0 (y₀ t₃) (deriv y₀ t₃)⟫_ℝ)) t₃ := by
    refine ((hinner_S_deriv.const_mul η).const_sub
      (2 * ⟪S, SymmetricFrobenius.id X⟫_ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ ?_)
    simp only [M, inner_sub_right, inner_smul_right]
  have hzero : ⟪S, sharpHessianDerivY g 0 (y₀ t₃) (deriv y₀ t₃)⟫_ℝ = 0 := by
    have hmul := hmin.hasDerivAt_eq_zero hinner_deriv
    rw [neg_eq_zero, mul_eq_zero] at hmul
    exact hmul.resolve_left hη.ne'
  rwa [ContinuousLinearMap.adjoint_inner_left]

/-- Exact loss-dissipation identity along the central flow:
$\frac{\mathrm{d}}{\mathrm{d} t_3} h(0, y_0(t_3)) = -\eta^{-1} \|\partial_{t_3} y_0(t_3)\|^2$ for
every $t_3 \in \mathbb{R}$. -/
theorem centralFlow_loss_hasDerivAt
    {g h : ValleySpace X Y → ℝ} {η : ℝ} {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y}
    (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (hη : 0 < η)
    (hsp : ∀ t₃, IsStrictlyPositive (sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))))
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (hstable : ∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (z₀ t₁ t₂ t₃)) ∈ stableValley g η) :
    let y₀ := fun t₃ ↦ valleyY (z₀ 0 0 t₃)
    ∀ t₃ : ℝ, HasDerivAt (fun s ↦ h (valleyPoint 0 (y₀ s))) (-(η⁻¹) * ‖deriv y₀ t₃‖ ^ 2) t₃ := by
  intro y₀ t₃
  obtain ⟨_, Sigmaf, hSigmaf⟩ := result_conv_cf_general hg hh hV hη hsp he hx₀ hstable
  obtain ⟨hpos, hcomp, hode⟩ := hSigmaf t₃
  have hy₀_diff : DifferentiableAt ℝ y₀ t₃ := by
    have hsnd : y₀ = fun s ↦ valleySnd X Y (z₀ 0 (0 : ℝ) s) :=
      funext fun s ↦ (valleySnd_apply X Y _).symm
    rw [hsnd]
    exact (((valleySnd X Y).contDiff.comp ((he.contDiff_z₀ 0).comp
      (contDiff_const.prodMk contDiff_id))).differentiable (by norm_num)) t₃
  have hh_slice : ContDiff ℝ 1 (fun y' : Y ↦ h (valleyPoint 0 y')) := by
    have heq : (fun y' : Y ↦ h (valleyPoint (0 : X) y')) = h ∘ valleyInr X Y :=
      funext fun y' ↦ congrArg h (valleyInr_apply X Y y').symm
    rw [heq]
    exact hh.comp (valleyInr X Y).contDiff
  have hh_grad : HasGradientAt (fun y' : Y ↦ h (valleyPoint 0 y')) (gradY h 0 (y₀ t₃)) (y₀ t₃) := by
    rw [gradY_def]
    exact (hh_slice.differentiable one_ne_zero (y₀ t₃)).hasGradientAt
  have hcomp_deriv : HasDerivAt (fun s : ℝ ↦ h (valleyPoint 0 (y₀ s)))
      ⟪gradY h 0 (y₀ t₃), deriv y₀ t₃⟫_ℝ t₃ := by
    simpa only [Function.comp_def, toDual_apply_apply] using
      hh_grad.hasFDerivAt.comp_hasDerivAt t₃ hy₀_diff.hasDerivAt
  have hadj_orth : ⟪(sharpHessianDerivY g 0 (y₀ t₃)).adjoint (Sigmaf t₃), deriv y₀ t₃⟫_ℝ = 0 :=
    inner_adjoint_sharpHessianDerivY_deriv_eq_zero hg hy₀_diff
      (fun s ↦ hstable 0 0 s) hη hpos hcomp
  have hnorm_sq : ‖deriv y₀ t₃‖ ^ 2 = -η * ⟪gradY h 0 (y₀ t₃), deriv y₀ t₃⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rw 1 [hode]
    rw [inner_smul_left, RCLike.conj_to_real, inner_add_left, inner_smul_left,
      RCLike.conj_to_real, hadj_orth, mul_zero, add_zero]
  have hrate : ⟪gradY h 0 (y₀ t₃), deriv y₀ t₃⟫_ℝ = -(η⁻¹) * ‖deriv y₀ t₃‖ ^ 2 := by
    rw [hnorm_sq]
    field_simp [hη.ne']
  exact hcomp_deriv.congr_deriv hrate

/-- Perturbation loss $t_3 \mapsto h(0, y_0(t_3))$ is monotonically nonincreasing along the central
flow. -/
theorem centralFlow_loss_antitone
    {g h : ValleySpace X Y → ℝ} {η : ℝ} {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace X Y}
    (hg : ContDiff ℝ 3 g) (hh : ContDiff ℝ 1 h)
    (hV : minimizerValley g = zeroSharpSubspace X Y) (hη : 0 < η)
    (hsp : ∀ t₃, IsStrictlyPositive (sharpHessianOp g (valleyPoint 0 (valleyY (z₀ 0 0 t₃)))))
    (he : IsMultiscaleExpansion2 g h η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (hstable : ∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (z₀ t₁ t₂ t₃)) ∈ stableValley g η) :
    Antitone (fun s ↦ h (valleyPoint 0 (valleyY (z₀ 0 0 s)))) := by
  have hd := centralFlow_loss_hasDerivAt hg hh hV hη hsp he hx₀ hstable
  refine antitone_of_deriv_nonpos (fun s ↦ (hd s).differentiableAt) fun s ↦ ?_
  rw [(hd s).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr hη.le)) (sq_nonneg _)

end LossMonotonicity

/-! ### 4. Concrete Moving Edge-of-Stability `gdIterates` Convergence Witness (`ℝ × ℝ²`) -/

section MovingEoSWitness

/-- Moving edge-of-stability sharp-valley loss
$g(x, y) = \tfrac{1}{2}\bigl(\sqrt{1 + y_0^2} + 2\bigr) x^2$ on $\mathbb{R} \oplus^\perp
\mathbb{R}^2$. -/
noncomputable def movingEoSG (z : ValleySpace ℝ (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  (1 / 2 : ℝ) * (Real.sqrt (1 + (valleyY z) 0 ^ 2) + 2) * valleyX z ^ 2

theorem movingEoSG_def : movingEoSG = fun z ↦
    (1 / 2 : ℝ) * (Real.sqrt (1 + (valleyY z) 0 ^ 2) + 2) * valleyX z ^ 2 := by rfl

@[simp] theorem movingEoSG_apply (z : ValleySpace ℝ (EuclideanSpace ℝ (Fin 2))) :
    movingEoSG z = (1 / 2 : ℝ) * (Real.sqrt (1 + (valleyY z) 0 ^ 2) + 2) * valleyX z ^ 2 := by rfl

/-- Linear valley perturbation $h(x, y) = -\tfrac{6}{5} y_0 - y_1$ driving motion along $y_1$ at
the edge of stability $y_0 = \tfrac{3}{4}$. -/
noncomputable def movingEoSH (z : ValleySpace ℝ (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  -(6 / 5 : ℝ) * (valleyY z) 0 - (valleyY z) 1

theorem movingEoSH_def :
    movingEoSH = fun z ↦ -(6 / 5 : ℝ) * (valleyY z) 0 - (valleyY z) 1 := by rfl

@[simp] theorem movingEoSH_apply (z : ValleySpace ℝ (EuclideanSpace ℝ (Fin 2))) :
    movingEoSH z = -(6 / 5 : ℝ) * (valleyY z) 0 - (valleyY z) 1 := by rfl

/-- Moving central flow trajectory $z_0(t_1, t_2, t_3) = (0, (\tfrac{3}{4}, \tfrac{8}{13} t_3))$
at learning rate $\eta = \tfrac{8}{13}$. -/
noncomputable def movingEoSZ₀ (_ : ℕ) (_ t₃ : ℝ) : ValleySpace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  valleyPoint 0 !₂[(3 / 4 : ℝ), (8 / 13 : ℝ) * t₃]

theorem movingEoSZ₀_def : movingEoSZ₀ = fun (_ : ℕ) (_ t₃ : ℝ) ↦
    valleyPoint 0 !₂[(3 / 4 : ℝ), (8 / 13 : ℝ) * t₃] := by rfl

@[simp] theorem movingEoSZ₀_apply (t₁ : ℕ) (t₂ t₃ : ℝ) :
    movingEoSZ₀ t₁ t₂ t₃ = valleyPoint 0 !₂[(3 / 4 : ℝ), (8 / 13 : ℝ) * t₃] := by rfl

/-- Order-$\varepsilon^{1/2}$ edge-of-stability oscillation profile
$z_1(t_1, t_2, t_3) = ((-1)^{t_1} 2, 0)$. -/
noncomputable def movingEoSZ₁ (t₁ : ℕ) (_ _ : ℝ) : ValleySpace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  valleyPoint ((-1 : ℝ) ^ t₁ * 2) 0

theorem movingEoSZ₁_def :
    movingEoSZ₁ = fun (t₁ : ℕ) (_ _ : ℝ) ↦ valleyPoint ((-1 : ℝ) ^ t₁ * 2) 0 := by rfl

@[simp] theorem movingEoSZ₁_apply (t₁ : ℕ) (t₂ t₃ : ℝ) :
    movingEoSZ₁ t₁ t₂ t₃ = valleyPoint ((-1 : ℝ) ^ t₁ * 2) 0 := by rfl

/-- Vanishing order-$\varepsilon$ correction profile $z_2 \equiv 0$. -/
def movingEoSZ₂ (_ : ℕ) (_ _ : ℝ) : ValleySpace ℝ (EuclideanSpace ℝ (Fin 2)) := 0

theorem movingEoSZ₂_def : movingEoSZ₂ = fun (_ : ℕ) (_ _ : ℝ) ↦
    (0 : ValleySpace ℝ (EuclideanSpace ℝ (Fin 2))) := by rfl

@[simp] theorem movingEoSZ₂_apply (t₁ : ℕ) (t₂ t₃ : ℝ) : movingEoSZ₂ t₁ t₂ t₃ = 0 := by rfl

private theorem contDiff_valleyX_movingEoS {n : WithTop ℕ∞} :
    ContDiff ℝ n (valleyX : ValleySpace ℝ (EuclideanSpace ℝ (Fin 2)) → ℝ) := by
  rw [show (valleyX : ValleySpace ℝ (EuclideanSpace ℝ (Fin 2)) → ℝ) =
      valleyFst ℝ (EuclideanSpace ℝ (Fin 2)) from
    funext fun z ↦ (valleyFst_apply ℝ (EuclideanSpace ℝ (Fin 2)) z).symm]
  exact (valleyFst ℝ (EuclideanSpace ℝ (Fin 2))).contDiff

private theorem contDiff_valleyY_coord {n : WithTop ℕ∞} (i : Fin 2) :
    ContDiff ℝ n (fun z : ValleySpace ℝ (EuclideanSpace ℝ (Fin 2)) ↦ (valleyY z) i) := by
  rw [show (fun z : ValleySpace ℝ (EuclideanSpace ℝ (Fin 2)) ↦ (valleyY z) i) =
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp (valleySnd ℝ (EuclideanSpace ℝ (Fin 2))) from
    funext fun z ↦ by simp]
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
    (valleySnd ℝ (EuclideanSpace ℝ (Fin 2))).contDiff

/-- Global smoothness (`ContDiff ℝ n`) of `movingEoSG`. -/
theorem contDiff_movingEoSG (n : WithTop ℕ∞) : ContDiff ℝ n movingEoSG := by
  rw [movingEoSG_def, contDiff_iff_contDiffAt]; intro z
  have h1 : ContDiffAt ℝ n (fun w : ValleySpace ℝ (EuclideanSpace ℝ (Fin 2)) ↦
      Real.sqrt (1 + (valleyY w) 0 ^ 2)) z :=
    ((contDiff_const.add ((contDiff_valleyY_coord 0).pow 2)).contDiffAt).sqrt
      (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne'
  exact (contDiffAt_const.mul (h1.add contDiffAt_const)).mul
    ((contDiff_valleyX_movingEoS (n := n)).pow 2).contDiffAt

/-- Global smoothness (`ContDiff ℝ n`) of `movingEoSH`. -/
theorem contDiff_movingEoSH (n : WithTop ℕ∞) : ContDiff ℝ n movingEoSH :=
  movingEoSH_def ▸ (contDiff_const.mul (contDiff_valleyY_coord 0)).sub (contDiff_valleyY_coord 1)

/-- The global minimizer valley of `movingEoSG` is $\{0\} \times \mathbb{R}^2$. -/
theorem minimizerValley_movingEoSG :
    minimizerValley movingEoSG = zeroSharpSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext z; simp only [mem_minimizerValley_iff, mem_zeroSharpSubspace_iff]
  refine ⟨fun hmin ↦ ?_, fun hx w _ ↦ ?_⟩
  · have h0 : movingEoSG z ≤ movingEoSG 0 := hmin (Set.mem_univ 0)
    rw [movingEoSG_apply, movingEoSG_apply, valleyX_zero, zero_pow two_ne_zero, mul_zero] at h0
    have hc : 0 < (1 / 2 : ℝ) * (Real.sqrt (1 + (valleyY z) 0 ^ 2) + 2) := by positivity
    exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right h0 hc) (sq_nonneg _))
  · change movingEoSG z ≤ movingEoSG w
    rw [movingEoSG_apply, movingEoSG_apply, hx, zero_pow two_ne_zero, mul_zero]; positivity

private theorem gradX_movingEoSG (x : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    gradX movingEoSG x y = (Real.sqrt (1 + y 0 ^ 2) + 2) * x := by
  rw [gradX_def, gradient_eq_deriv',
    show (fun x' : ℝ ↦ movingEoSG (valleyPoint x' y)) =
      fun x' ↦ (1 / 2 : ℝ) * (Real.sqrt (1 + y 0 ^ 2) + 2) * x' ^ 2 from
      funext fun x' ↦ by simp]
  exact ((((hasDerivAt_id' x).fun_pow 2).const_mul
    ((1 / 2 : ℝ) * (Real.sqrt (1 + y 0 ^ 2) + 2))).congr_deriv (by ring)).deriv

private theorem sharpHessianOp_movingEoSG (z : ValleySpace ℝ (EuclideanSpace ℝ (Fin 2))) :
    sharpHessianOp movingEoSG z =
      (Real.sqrt (1 + (valleyY z) 0 ^ 2) + 2) • ContinuousLinearMap.id ℝ ℝ := by
  rw [sharpHessianOp_def, show (fun x' : ℝ ↦ gradX movingEoSG x' (valleyY z)) =
      fun x' ↦ (Real.sqrt (1 + (valleyY z) 0 ^ 2) + 2) * x' from
    funext fun x' ↦ gradX_movingEoSG x' (valleyY z)]
  exact (((hasDerivAt_id' (valleyX z)).const_mul
    (Real.sqrt (1 + (valleyY z) 0 ^ 2) + 2)).hasFDerivAt.congr_fderiv
    (by ext; simp [mul_comm])).fderiv

/-- Scalar sharpness of `movingEoSG` is $S(x, y) = \sqrt{1 + y_0^2} + 2$. -/
@[simp] theorem sharpScalar_movingEoSG (z : ValleySpace ℝ (EuclideanSpace ℝ (Fin 2))) :
    sharpScalar movingEoSG z = Real.sqrt (1 + (valleyY z) 0 ^ 2) + 2 := by
  rw [sharpScalar_def, sharpHessian_def, sharpHessianOp_movingEoSG,
    show ContinuousLinearMap.id ℝ ℝ = (SymmetricFrobenius.id ℝ).toCLM from
      SymmetricFrobenius.toCLM_id.symm,
    ← SymmetricFrobenius.toCLM_smul, SymmetricFrobenius.symmPartCLM_toCLM, map_smul, smul_eq_mul]
  have heq : SymmetricFrobenius.id ℝ = SymmetricFrobenius.rankOneSelf (1 : ℝ) :=
    SymmetricFrobenius.toCLM_inj.mp (by
      ext; simp [SymmetricFrobenius.toCLM_rankOneSelf, SymmetricFrobenius.toCLM_id])
  rw [heq, SymmetricFrobenius.traceCLM_rankOneSelf, norm_one, one_pow, mul_one]

private theorem gradY_movingEoSG (x : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    gradY movingEoSG x y =
      ((x ^ 2 / 2 * y 0) / Real.sqrt (1 + y 0 ^ 2)) • EuclideanSpace.single (0 : Fin 2) 1 := by
  rw [gradY_def]; refine HasGradientAt.gradient ?_; rw [hasGradientAt_iff_hasFDerivAt,
    show (fun y' : EuclideanSpace ℝ (Fin 2) ↦ movingEoSG (valleyPoint x y')) =
      fun y' ↦ ((1 / 2 : ℝ) * x ^ 2) * (Real.sqrt (1 + y' 0 ^ 2) + 2) from
      funext fun y' ↦ by simp; ring]
  have hp0 : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin 2) ↦ y' 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  refine (((((hp0.pow 2).const_add 1).sqrt (by positivity)).add_const 2).const_mul
    ((1 / 2 : ℝ) * x ^ 2)).congr_fderiv ?_
  ext dy; have hpos : 0 < Real.sqrt (1 + y 0 ^ 2) := by positivity
  simp only [toDual_apply_apply, smul_apply, smul_eq_mul, EuclideanSpace.proj, PiLp.proj_apply,
    inner_smul_left, EuclideanSpace.inner_single_left, RCLike.conj_to_real]
  field_simp [hpos.ne']; ring

private theorem gradX_movingEoSH (x : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    gradX movingEoSH x y = 0 := by
  rw [gradX_def, show (fun x' : ℝ ↦ movingEoSH (valleyPoint x' y)) =
      fun _ ↦ -(6 / 5 : ℝ) * y 0 - y 1 from funext fun _ ↦ by simp, gradient_fun_const]

private theorem gradY_movingEoSH (x : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    gradY movingEoSH x y = !₂[-(6 / 5 : ℝ), -1] := by
  rw [gradY_def]; refine HasGradientAt.gradient ?_; rw [hasGradientAt_iff_hasFDerivAt,
    show (fun y' : EuclideanSpace ℝ (Fin 2) ↦ movingEoSH (valleyPoint x y')) =
      fun y' ↦ ⟪!₂[-(6 / 5 : ℝ), -1], y'⟫_ℝ from funext fun y' ↦ by
      simp [PiLp.inner_apply, Fin.sum_univ_two]; ring,
    show toDual ℝ (EuclideanSpace ℝ (Fin 2)) !₂[-(6 / 5 : ℝ), -1] =
      innerSL ℝ !₂[-(6 / 5 : ℝ), -1] from by ext; simp]
  exact (innerSL ℝ !₂[-(6 / 5 : ℝ), -1]).hasFDerivAt

private theorem sqrt_one_add_three_fourths_sq : Real.sqrt (1 + (3 / 4 : ℝ) ^ 2) = 5 / 4 := by
  rw [show (1 : ℝ) + (3 / 4 : ℝ) ^ 2 = (5 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem gradient_perturbedLoss_movingEoS {ε x y₁ : ℝ} (hx_sq : x ^ 2 = 4 * ε) :
    gradient (perturbedLoss movingEoSG movingEoSH ε) (valleyPoint x !₂[(3 / 4 : ℝ), y₁]) =
      valleyPoint ((13 / 4 : ℝ) * x) !₂[(0 : ℝ), -ε] := by
  set y : EuclideanSpace ℝ (Fin 2) := !₂[(3 / 4 : ℝ), y₁]
  have hy0 : y 0 = 3 / 4 := by simp [y]
  have hdg := (contDiff_movingEoSG 1).differentiable one_ne_zero
  have hdh := (contDiff_movingEoSH 1).differentiable one_ne_zero
  have hgrad_f : gradient (perturbedLoss movingEoSG movingEoSH ε) (valleyPoint x y) =
      gradient movingEoSG (valleyPoint x y) + ε • gradient movingEoSH (valleyPoint x y) := by
    rw [show perturbedLoss movingEoSG movingEoSH ε = movingEoSG + ε • movingEoSH from
        funext fun w ↦ by simp [perturbedLoss_apply],
      TauCeti.gradient_add (hdg _) ((hdh _).const_smul ε), TauCeti.gradient_const_smul,
      RCLike.conj_to_real]
  rw [hgrad_f, gradient_valleyPoint (hdg _), gradient_valleyPoint (hdh _),
    gradX_movingEoSG, gradY_movingEoSG, gradX_movingEoSH, gradY_movingEoSH, hy0,
    sqrt_one_add_three_fourths_sq, hx_sq]
  apply ValleySpace.ext
  · simp only [valleyX_add, valleyX_smul, valleyX_valleyPoint, smul_eq_mul]; ring
  · ext i; fin_cases i <;> simp; ring

private theorem gdStep_movingEoS {ε x y₁ : ℝ} (hx_sq : x ^ 2 = 4 * ε) :
    gdStep (perturbedLoss movingEoSG movingEoSH ε) (8 / 13)
      (valleyPoint x !₂[(3 / 4 : ℝ), y₁]) =
      valleyPoint (-x) !₂[(3 / 4 : ℝ), y₁ + (8 / 13 : ℝ) * ε] := by
  rw [gdStep_apply, gradient_perturbedLoss_movingEoS hx_sq]
  apply ValleySpace.ext
  · simp only [valleyX_sub, valleyX_smul, valleyX_valleyPoint, smul_eq_mul]; ring
  · ext i; fin_cases i <;> simp

private theorem multiscaleApprox2_movingEoS (ε : ℝ) (t₁ : ℕ) (t₂ t₃ : ℝ) :
    multiscaleApprox2 movingEoSZ₀ movingEoSZ₁ movingEoSZ₂ ε t₁ t₂ t₃ =
      valleyPoint (Real.sqrt ε * ((-1 : ℝ) ^ t₁ * 2)) !₂[(3 / 4 : ℝ), (8 / 13 : ℝ) * t₃] := by
  rw [multiscaleApprox2_apply, movingEoSZ₀_apply, movingEoSZ₁_apply, movingEoSZ₂_apply]
  apply ValleySpace.ext <;> simp [smul_eq_mul]

/-- Exact discrete-time GD trajectory on `movingEoSG + ε * movingEoSH` with step size
$\eta = \tfrac{8}{13}$ from $z_{\mathrm{init}}(\varepsilon) = (2\sqrt{\varepsilon},
(\tfrac{3}{4}, 0))$: for every $\varepsilon > 0$ and $k \in \mathbb{N}$, the iterates coincide
identically with `multiscaleApprox2 movingEoSZ₀ movingEoSZ₁ movingEoSZ₂`. -/
theorem gdIterates_movingEoS {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    gdIterates (perturbedLoss movingEoSG movingEoSH ε) (8 / 13)
        (valleyPoint (Real.sqrt ε * 2) !₂[(3 / 4 : ℝ), 0]) k =
      multiscaleApprox2 movingEoSZ₀ movingEoSZ₁ movingEoSZ₂ ε k
        (Real.sqrt ε * k) (ε * k) := by
  rw [multiscaleApprox2_movingEoS]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [gdIterates_succ, ih]
    have hx_sq : (Real.sqrt ε * ((-1 : ℝ) ^ k * 2)) ^ 2 = 4 * ε := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hε.le, ← pow_mul, mul_comm k 2, pow_mul]; norm_num; ring
    rw [gdStep_movingEoS hx_sq]
    apply ValleySpace.ext
    · simp only [valleyX_valleyPoint, pow_succ]; ring
    · ext i; fin_cases i <;> simp [Nat.cast_add, Nat.cast_one]; ring

/-- Complete moving edge-of-stability convergence witness on $\mathbb{R} \oplus^\perp \mathbb{R}^2$:
`gdIterates` with $\eta = \tfrac{8}{13}$ converges as $\varepsilon \to 0^+$ to the moving
central flow $z_0(t_3) = (0, (\tfrac{3}{4}, \tfrac{8}{13} t_3))$ along the boundary
$\eta S(0, y_0) = 2$, with non-vanishing velocity $\partial_{t_3} y_0 = (0, \tfrac{8}{13}) \ne 0$,
strictly negative boundary pushing $-\tfrac{18}{25} < 0$, Result 3.1 multiplier $\sigma^2 = 4$,
and strictly decreasing perturbation loss $h(0, y_0(t_3))$ at constant rate $-\tfrac{8}{13}$. -/
theorem movingEoS_gdIterates_converges_to_centralFlow :
    (∀ n : WithTop ℕ∞, ContDiff ℝ n movingEoSG ∧ ContDiff ℝ n movingEoSH) ∧
      minimizerValley movingEoSG = zeroSharpSubspace ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      (∀ y : EuclideanSpace ℝ (Fin 2),
        IsStrictlyPositive (sharpHessianOp movingEoSG (valleyPoint 0 y))) ∧
      IsMultiscaleExpansion2 movingEoSG movingEoSH (8 / 13)
        movingEoSZ₀ movingEoSZ₁ movingEoSZ₂ ∧
      (∀ t₁ t₂ t₃,
        valleyPoint 0 (valleyY (movingEoSZ₀ t₁ t₂ t₃)) ∈ stableValley movingEoSG (8 / 13)) ∧
      (∀ t₃ : ℝ, (8 / 13 : ℝ) *
        sharpScalar movingEoSG (valleyPoint 0 (valleyY (movingEoSZ₀ 0 0 t₃))) = 2) ∧
      (∀ t₃ ≥ 0, Tendsto (fun ε : ℝ ↦
        rescaledIterates (perturbedLoss movingEoSG movingEoSH ε) (8 / 13) ε
          (valleyPoint (Real.sqrt ε * 2) !₂[(3 / 4 : ℝ), 0]) t₃)
        (𝓝[>] (0 : ℝ)) (𝓝 (movingEoSZ₀ 0 0 t₃))) ∧
      (∀ t₃ : ℝ, deriv (fun s ↦ valleyY (movingEoSZ₀ 0 0 s)) t₃ = !₂[0, (8 / 13 : ℝ)] ∧
        deriv (fun s ↦ valleyY (movingEoSZ₀ 0 0 s)) t₃ ≠ 0) ∧
      (∀ t₃ : ℝ,
        let y₀ := fun s ↦ valleyY (movingEoSZ₀ 0 0 s)
        let gradS := gradient (fun y' ↦ sharpScalar movingEoSG (valleyPoint 0 y')) (y₀ t₃)
        ⟪gradY movingEoSH 0 (y₀ t₃), gradS⟫_ℝ = -(18 / 25 : ℝ) ∧
          ⟪gradY movingEoSH 0 (y₀ t₃), gradS⟫_ℝ < 0 ∧
          deriv y₀ t₃ =
            -(8 / 13 : ℝ) • (gradY movingEoSH 0 (y₀ t₃) + ((4 : ℝ) / 2) • gradS)) ∧
      (∀ t₃ : ℝ, HasDerivAt
        (fun s ↦ movingEoSH (valleyPoint 0 (valleyY (movingEoSZ₀ 0 0 s))))
        (-(8 / 13 : ℝ)) t₃) ∧
      StrictAnti (fun s ↦ movingEoSH (valleyPoint 0 (valleyY (movingEoSZ₀ 0 0 s)))) := by
  have hsp : ∀ y : EuclideanSpace ℝ (Fin 2),
      IsStrictlyPositive (sharpHessianOp movingEoSG (valleyPoint 0 y)) := fun y ↦ by
    rw [isStrictlyPositive_sharpHessianOp_iff_sharpScalar_pos (Module.finrank_self ℝ)
      (contDiff_movingEoSG 2), sharpScalar_movingEoSG, valleyY_valleyPoint]; positivity
  have hmult : IsMultiscaleExpansion2 movingEoSG movingEoSH (8 / 13)
      movingEoSZ₀ movingEoSZ₁ movingEoSZ₂ := by
    refine ⟨?_, fun _ ↦ contDiff_const, fun _ ↦ continuous_const, ?_, ?_, ?_, ?_⟩
    · intro t₁
      rw [show (fun p : ℝ × ℝ ↦ movingEoSZ₀ t₁ p.1 p.2) = fun p ↦
          valleyInr ℝ (EuclideanSpace ℝ (Fin 2))
            ((3 / 4 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1 +
              ((8 / 13 : ℝ) * p.2) • EuclideanSpace.single (1 : Fin 2) 1) from
        funext fun p ↦ ValleySpace.ext (by simp) (by ext i; fin_cases i <;> simp)]
      exact (valleyInr ℝ (EuclideanSpace ℝ (Fin 2))).contDiff.comp
        (contDiff_const.add ((contDiff_const.mul contDiff_snd).smul contDiff_const))
    · intro t₁ t₂ t₃
      refine (isLittleO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      set xε : ℝ := Real.sqrt ε * ((-1 : ℝ) ^ t₁ * 2)
      have hx_sq : xε ^ 2 = 4 * ε := by
        dsimp only [xε]
        rw [mul_pow, mul_pow, Real.sq_sqrt hε.le, ← pow_mul, mul_comm t₁ 2, pow_mul]
        norm_num; ring
      rw [multiscaleApprox2_movingEoS, multiscaleApprox2_movingEoS,
        gradient_perturbedLoss_movingEoS hx_sq]
      symm; apply ValleySpace.ext
      · simp only [valleyX_sub, valleyX_smul, valleyX_valleyPoint, valleyX_zero, xε, pow_succ,
          smul_eq_mul]; ring
      · ext i; fin_cases i <;> simp; ring
    · intro _ _; refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨2, ?_⟩
      rintro _ ⟨t₁, rfl⟩; simp [Metric.mem_closedBall, dist_zero_right]
    · intro _ _; exact Bornology.isBounded_singleton.subset (by rintro _ ⟨_, rfl⟩; rfl)
    · intro _ _; exact Bornology.isBounded_singleton.subset (by rintro _ ⟨_, rfl⟩; rfl)
  have heos : ∀ t₃ : ℝ, (8 / 13 : ℝ) *
      sharpScalar movingEoSG (valleyPoint 0 (valleyY (movingEoSZ₀ 0 0 t₃))) = 2 := fun t₃ ↦ by
    simp [sqrt_one_add_three_fourths_sq]; norm_num
  have hstab : ∀ t₁ t₂ t₃,
      valleyPoint 0 (valleyY (movingEoSZ₀ t₁ t₂ t₃)) ∈ stableValley movingEoSG (8 / 13) := by
    intro t₁ t₂ t₃
    rw [mem_stableValley_iff, minimizerValley_movingEoSG, valleyPoint_mem_zeroSharpSubspace_iff,
      smul_sharpHessianOp_le_two_iff (Module.finrank_self ℝ) (contDiff_movingEoSG 2)]
    exact ⟨rfl, by simpa only [movingEoSZ₀_apply] using (heos t₃).le⟩
  have hconv : ∀ t₃ ≥ 0, Tendsto (fun ε : ℝ ↦
      rescaledIterates (perturbedLoss movingEoSG movingEoSH ε) (8 / 13) ε
        (valleyPoint (Real.sqrt ε * 2) !₂[(3 / 4 : ℝ), 0]) t₃)
      (𝓝[>] (0 : ℝ)) (𝓝 (movingEoSZ₀ 0 0 t₃)) := fun t₃ ht₃ ↦ by
    have hrem : Tendsto (fun ε : ℝ ↦
        rescaledIterates (perturbedLoss movingEoSG movingEoSH ε) (8 / 13) ε
          (valleyPoint (Real.sqrt ε * 2) !₂[(3 / 4 : ℝ), 0]) t₃ -
          multiscaleApprox2 movingEoSZ₀ movingEoSZ₁ movingEoSZ₂ ε
            ⌊t₃ / ε⌋₊ (Real.sqrt ε * ⌊t₃ / ε⌋₊) (ε * ⌊t₃ / ε⌋₊))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [rescaledIterates_apply, gdIterates_movingEoS hε ⌊t₃ / ε⌋₊, sub_self]
    simpa only [movingEoSZ₀_apply, valleyY_valleyPoint] using
      tendsto_rescaledIterates_of_multiscaleApprox2 (contDiff_movingEoSG 3) (contDiff_movingEoSH 1)
        minimizerValley_movingEoSG hmult (fun _ _ _ ↦ by simp) ht₃ (R₁ := 2) (R₂ := 0)
        (fun _ _ _ _ _ ↦ by simp [movingEoSZ₁_apply, movingEoSZ₂_apply]) hrem
  have hderiv_y₀ : ∀ t₃ : ℝ,
      deriv (fun s ↦ valleyY (movingEoSZ₀ 0 0 s)) t₃ = !₂[0, (8 / 13 : ℝ)] := fun t₃ ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ !₂[(3 / 4 : ℝ), 0] + s • !₂[(0 : ℝ), 8 / 13])
        !₂[(0 : ℝ), 8 / 13] t₃ := by
      simpa using
        ((hasDerivAt_id t₃).smul_const !₂[(0 : ℝ), 8 / 13]).const_add !₂[(3 / 4 : ℝ), 0]
    rw [show (fun s : ℝ ↦ valleyY (movingEoSZ₀ 0 0 s)) = fun s ↦
        !₂[(3 / 4 : ℝ), 0] + s • !₂[(0 : ℝ), 8 / 13] from
      funext fun s ↦ by ext i; fin_cases i <;> simp; ring]
    exact hd.deriv
  have hderiv_ne : ∀ t₃ : ℝ, deriv (fun s ↦ valleyY (movingEoSZ₀ 0 0 s)) t₃ ≠ 0 := fun t₃ h0 ↦ by
    rw [hderiv_y₀ t₃] at h0
    exact absurd (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0) (by simp)
  have hgradS : ∀ t₃ : ℝ,
      gradient (fun y' ↦ sharpScalar movingEoSG (valleyPoint 0 y'))
        (valleyY (movingEoSZ₀ 0 0 t₃)) = !₂[(3 / 5 : ℝ), 0] := fun t₃ ↦ by
    simp only [movingEoSZ₀_apply, valleyY_valleyPoint]
    set y_ref : EuclideanSpace ℝ (Fin 2) := !₂[(3 / 4 : ℝ), (8 / 13 : ℝ) * t₃]
    have hy0 : y_ref 0 = 3 / 4 := by simp [y_ref]
    simp_rw [sharpScalar_movingEoSG, valleyY_valleyPoint]
    refine HasGradientAt.gradient ?_; rw [hasGradientAt_iff_hasFDerivAt]
    have hp0 : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin 2) ↦ y' 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) y_ref :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    refine ((((hp0.pow 2).const_add 1).sqrt (by positivity)).add_const 2).congr_fderiv ?_
    ext dy
    simp only [toDual_apply_apply, smul_apply, smul_eq_mul, EuclideanSpace.proj, PiLp.proj_apply,
      hy0, sqrt_one_add_three_fourths_sq, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      conj_trivial]; simp; ring
  have hpush_ode : ∀ t₃ : ℝ,
      let y₀ := fun s ↦ valleyY (movingEoSZ₀ 0 0 s)
      let gradS := gradient (fun y' ↦ sharpScalar movingEoSG (valleyPoint 0 y')) (y₀ t₃)
      ⟪gradY movingEoSH 0 (y₀ t₃), gradS⟫_ℝ = -(18 / 25 : ℝ) ∧
        ⟪gradY movingEoSH 0 (y₀ t₃), gradS⟫_ℝ < 0 ∧
        deriv y₀ t₃ = -(8 / 13 : ℝ) • (gradY movingEoSH 0 (y₀ t₃) + ((4 : ℝ) / 2) • gradS) := by
    intro t₃ y₀ gradS
    have hgS : gradS = !₂[(3 / 5 : ℝ), 0] := hgradS t₃
    have hgH : gradY movingEoSH 0 (y₀ t₃) = !₂[-(6 / 5 : ℝ), -1] := gradY_movingEoSH 0 _
    have hinner : ⟪gradY movingEoSH 0 (y₀ t₃), gradS⟫_ℝ = -(18 / 25 : ℝ) := by
      rw [hgH, hgS, PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply]; norm_num
    refine ⟨hinner, by rw [hinner]; norm_num, ?_⟩
    rw [hderiv_y₀ t₃, hgH, hgS]; ext i; fin_cases i <;> simp; norm_num
  have hloss_deriv : ∀ t₃ : ℝ, HasDerivAt
      (fun s ↦ movingEoSH (valleyPoint 0 (valleyY (movingEoSZ₀ 0 0 s)))) (-(8 / 13 : ℝ)) t₃ :=
    fun t₃ ↦ by
    rw [show (fun s ↦ movingEoSH (valleyPoint 0 (valleyY (movingEoSZ₀ 0 0 s)))) =
        fun s ↦ -(9 / 10 : ℝ) + (-(8 / 13 : ℝ)) * s from
      funext fun s ↦ by
        simp only [movingEoSZ₀_apply, valleyY_valleyPoint, movingEoSH_apply]; simp; ring]
    simpa using ((hasDerivAt_id t₃).const_mul (-(8 / 13 : ℝ))).const_add (-(9 / 10 : ℝ))
  exact ⟨fun n ↦ ⟨contDiff_movingEoSG n, contDiff_movingEoSH n⟩, minimizerValley_movingEoSG,
    hsp, hmult, hstab, heos, hconv, fun t₃ ↦ ⟨hderiv_y₀ t₃, hderiv_ne t₃⟩, hpush_ode,
    hloss_deriv, strictAnti_of_hasDerivAt_neg hloss_deriv fun _ ↦ by norm_num⟩

end MovingEoSWitness

end Papers.arxiv_2609_01034
