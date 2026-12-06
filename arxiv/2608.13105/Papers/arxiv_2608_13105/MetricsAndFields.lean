module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matvei Fedin, Kirill Gubarev, Andrey
   Morozov, "Limits of the inverse scattering problem", arXiv:2608.13105 (v1),
   https://arxiv.org/abs/2608.13105v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13105.Defs
public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Machine-Learning Forward Model, Evaluation Metrics, Losses, and Energy Scales (§7, App A)

Formalizes Section 7 and Appendix A of `arXiv:2608.13105v1` (`Tomography.tex:943–1165,
1355–1469, 1571–1710, 1810–1815, 1995–2056`):
- Discretized $256 \times 256$ launch geometry and $A / v_0^2$ nondimensional scaling.
- Clipped measurement channels $D_1, D_2, D_3 \in [-1, 1]$, target encoding, and `amplitudeGrid`.
- Inner disk $\Omega_{0.85}$, evaluation metrics (`relMAE`, `relL2`, `fieldGain`, `relRMS`,
  `fieldPearsonCorr`), DC-shift invariance, and Pearson correlation amplitude blindness.
- FFPM residual block, generator loss, and PatchNCE nonnegativity.
- Energy ratio $\kappa$, perturbative $\epsilon = (2\kappa)^{-1}$, potential scales
  $E_{\mathrm{pot}}^{(1\text{--}5)}$, and naive accessibility fractions on $\Omega_{0.85}$.
-/

public section

namespace Papers.arxiv_2608_13105

open InnerProductSpace MeasureTheory Filter Topology
open scoped ProbabilityTheory NNReal

section DiscretizedLaunchAndScaling

/-- Discretized boundary launch angle $\phi_i = 2\pi i / 256$ (`Tomography.tex:952`). -/
noncomputable def gridPhi (i : Fin 256) : ℝ := 2 * Real.pi * (i : ℝ) / 256
theorem gridPhi_def : gridPhi = fun i : Fin 256 ↦ 2 * Real.pi * (i : ℝ) / 256 := by rfl
@[simp, grind =] theorem gridPhi_apply (i : Fin 256) :
    gridPhi i = 2 * Real.pi * (i : ℝ) / 256 := by rfl

/-- Discretized tangent-relative launch angle $\gamma_j = \pi j / 256$ (`Tomography.tex:957`). -/
noncomputable def gridGamma (j : Fin 256) : ℝ := Real.pi * (j : ℝ) / 256
theorem gridGamma_def : gridGamma = fun j : Fin 256 ↦ Real.pi * (j : ℝ) / 256 := by rfl
@[simp, grind =] theorem gridGamma_apply (j : Fin 256) :
    gridGamma j = Real.pi * (j : ℝ) / 256 := by rfl

/-- Discretized laboratory-frame direction $\alpha^{\mathrm{abs}}_{ij} = \phi_i + \pi/2 + \gamma_j$
(`Tomography.tex:958–959`). -/
noncomputable def gridAlphaAbs (i j : Fin 256) : ℝ := launchAbsAngle (gridPhi i) (gridGamma j)
theorem gridAlphaAbs_def :
    gridAlphaAbs = fun i j : Fin 256 ↦ launchAbsAngle (gridPhi i) (gridGamma j) := by rfl
@[simp, grind =] theorem gridAlphaAbs_apply (i j : Fin 256) :
    gridAlphaAbs i j = launchAbsAngle (gridPhi i) (gridGamma j) := by rfl

/-- Discretized initial velocity $\mathbf{v}_{ij}$ on the $256 \times 256$ grid
(`Tomography.tex:961–965`). -/
noncomputable def gridLaunchVelocity (v₀ : ℝ) (i j : Fin 256) : EuclideanSpace ℝ (Fin 2) :=
  launchVelocity v₀ (gridPhi i) (gridGamma j)
theorem gridLaunchVelocity_def : gridLaunchVelocity =
    fun v₀ : ℝ ↦ fun i j : Fin 256 ↦ launchVelocity v₀ (gridPhi i) (gridGamma j) := by rfl
@[simp, grind =] theorem gridLaunchVelocity_apply (v₀ : ℝ) (i j : Fin 256) :
    gridLaunchVelocity v₀ i j = launchVelocity v₀ (gridPhi i) (gridGamma j) := by rfl

theorem norm_gridLaunchVelocity (v₀ : ℝ) (i j : Fin 256) : ‖gridLaunchVelocity v₀ i j‖ = |v₀| := by
  rw [gridLaunchVelocity_apply, launchVelocity_apply, norm_smul, norm_unitNormal,
    Real.norm_eq_abs, mul_one]

theorem gridPhi_mem_Ico (i : Fin 256) : gridPhi i ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
  rw [gridPhi_apply, Set.mem_Ico]
  have hi256 : (i : ℝ) < 256 := by exact_mod_cast i.isLt
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ (by norm_num)]; nlinarith [Real.pi_pos]

theorem gridGamma_mem_Ico (j : Fin 256) : gridGamma j ∈ Set.Ico (0 : ℝ) Real.pi := by
  rw [gridGamma_apply, Set.mem_Ico]
  have hj256 : (j : ℝ) < 256 := by exact_mod_cast j.isLt
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ (by norm_num)]; nlinarith [Real.pi_pos]

/-- Dimensionless trajectory scaling invariance (`Tomography.tex:970`): rescaling
$\mathbf{y}(\tau) = \mathbf{x}(\tau / v_0)$ normalizes initial speed to $1$ and turns
$\mathbf{x}''(t) = A\,\mathbf{F}_0(\mathbf{x}(t))$ into
$\mathbf{y}''(\tau) = (A / v_0^2)\,\mathbf{F}_0(\mathbf{y}(\tau))$. -/
theorem trajectory_nondim_scaling
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F₀ : E → E} {x : ℝ → E} {A v₀ : ℝ} (hv₀ : 0 < v₀)
    (hx_diff : ∀ t : ℝ, DifferentiableAt ℝ x t)
    (hx_ode : ∀ t : ℝ, HasDerivAt (deriv x) (A • F₀ (x t)) t)
    (hx_speed : ‖deriv x 0‖ = v₀) :
    let y : ℝ → E := fun τ ↦ x (τ / v₀)
    y 0 = x 0 ∧ ‖deriv y 0‖ = 1 ∧
      (∀ τ : ℝ, HasDerivAt (deriv y) ((A / v₀ ^ 2) • F₀ (y τ)) τ) ∧
      (∀ τ : ℝ, deriv (deriv y) τ = (A / v₀ ^ 2) • F₀ (y τ)) := by
  intro y
  have hy_deriv : ∀ η : ℝ, deriv y η = (1 / v₀) • deriv x (η / v₀) := fun η ↦ by
    have hd : HasDerivAt y ((1 / v₀) • deriv x (η / v₀)) η := by
      simpa only [y, Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
        mul_one] using (hx_diff (η / v₀)).hasDerivAt.hasFDerivAt.comp_hasDerivAt η
          ((hasDerivAt_id' η).div_const v₀)
    exact hd.deriv
  have hspeed : ‖deriv y 0‖ = 1 := by
    rw [hy_deriv 0, zero_div, norm_smul, hx_speed, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr hv₀), one_div_mul_cancel hv₀.ne']
  have hode : ∀ τ : ℝ, HasDerivAt (deriv y) ((A / v₀ ^ 2) • F₀ (y τ)) τ := fun τ ↦ by
    rw [show deriv y = fun η : ℝ ↦ (1 / v₀) • deriv x (η / v₀) from funext hy_deriv]
    have hcomp := HasDerivAt.const_smul (1 / v₀) (by
      simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
        mul_one] using (hx_ode (τ / v₀)).hasFDerivAt.comp_hasDerivAt τ
          ((hasDerivAt_id' τ).div_const v₀) :
        HasDerivAt (fun η : ℝ ↦ deriv x (η / v₀)) ((1 / v₀) • (A • F₀ (x (τ / v₀)))) τ)
    rwa [show (1 / v₀) • ((1 / v₀) • (A • F₀ (x (τ / v₀)))) = (A / v₀ ^ 2) • F₀ (y τ) by
      simp only [y, smul_smul]; congr 1; ring] at hcomp
  exact ⟨by simp [y], hspeed, hode, fun τ ↦ (hode τ).deriv⟩

end DiscretizedLaunchAndScaling

section MeasurementChannelsAndGrid

/-- Clipping function onto $[-1, 1]$ (`Tomography.tex:989`). -/
noncomputable def clipUnit (x : ℝ) : ℝ := max (-1 : ℝ) (min (1 : ℝ) x)
theorem clipUnit_def : clipUnit = fun x : ℝ ↦ max (-1 : ℝ) (min (1 : ℝ) x) := by rfl
@[simp, grind =] theorem clipUnit_apply (x : ℝ) :
    clipUnit x = max (-1 : ℝ) (min (1 : ℝ) x) := by rfl

theorem clipUnit_mem_Icc (x : ℝ) : clipUnit x ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clipUnit_eq_self {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : clipUnit x = x := by
  rw [clipUnit_apply, min_eq_right hx.2, max_eq_right hx.1]

/-- Measurement channel $D_1 = \mathrm{clip}_{[-1,1]}(\mathbf{V}_y / (|\mathbf{V}| + 10^{-12}))$
(`Tomography.tex:982, 989`). -/
noncomputable def measChannel1 (V : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  clipUnit (V.ofLp 1 / (‖V‖ + 1e-12))
theorem measChannel1_def :
    measChannel1 = fun V : EuclideanSpace ℝ (Fin 2) ↦ clipUnit (V.ofLp 1 / (‖V‖ + 1e-12)) := by
  rfl
@[simp, grind =] theorem measChannel1_apply (V : EuclideanSpace ℝ (Fin 2)) :
    measChannel1 V = clipUnit (V.ofLp 1 / (‖V‖ + 1e-12)) := by rfl

/-- Measurement channel $D_2 = \mathrm{clip}_{[-1,1]}(2|\mathbf{V}|/v_0 - 1)$
(`Tomography.tex:983, 989`). -/
noncomputable def measChannel2 (v₀ : ℝ) (V : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  clipUnit (2 * (‖V‖ / v₀) - 1)
theorem measChannel2_def : measChannel2 =
    fun v₀ : ℝ ↦ fun V : EuclideanSpace ℝ (Fin 2) ↦ clipUnit (2 * (‖V‖ / v₀) - 1) := by rfl
@[simp, grind =] theorem measChannel2_apply (v₀ : ℝ) (V : EuclideanSpace ℝ (Fin 2)) :
    measChannel2 v₀ V = clipUnit (2 * (‖V‖ / v₀) - 1) := by rfl

/-- Measurement channel $D_3 = \mathrm{clip}_{[-1,1]}(2 N_{\mathrm{in}} / N_{\mathrm{steps}} - 1)$
(`Tomography.tex:984, 989`). -/
noncomputable def measChannel3 (N_in N_steps : ℕ) : ℝ :=
  clipUnit (2 * ((N_in : ℝ) / (N_steps : ℝ)) - 1)
theorem measChannel3_def :
    measChannel3 = fun N_in N_steps : ℕ ↦ clipUnit (2 * ((N_in : ℝ) / (N_steps : ℝ)) - 1) := by
  rfl
@[simp, grind =] theorem measChannel3_apply (N_in N_steps : ℕ) :
    measChannel3 N_in N_steps = clipUnit (2 * ((N_in : ℝ) / (N_steps : ℝ)) - 1) := by rfl

theorem measChannel1_mem_Icc (V : EuclideanSpace ℝ (Fin 2)) :
    measChannel1 V ∈ Set.Icc (-1 : ℝ) 1 := clipUnit_mem_Icc _

theorem measChannel2_mem_Icc (v₀ : ℝ) (V : EuclideanSpace ℝ (Fin 2)) :
    measChannel2 v₀ V ∈ Set.Icc (-1 : ℝ) 1 := clipUnit_mem_Icc _

theorem measChannel3_mem_Icc (N_in N_steps : ℕ) :
    measChannel3 N_in N_steps ∈ Set.Icc (-1 : ℝ) 1 := clipUnit_mem_Icc _

theorem measChannel1_eq_div (V : EuclideanSpace ℝ (Fin 2)) :
    measChannel1 V = V.ofLp 1 / (‖V‖ + 1e-12) := by
  rw [measChannel1_apply]; apply clipUnit_eq_self
  have hcoord : |V.ofLp 1| ≤ ‖V‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le V 1
  have hden : 0 < ‖V‖ + (1e-12 : ℝ) := by positivity
  rw [Set.mem_Icc, le_div_iff₀ hden, div_le_iff₀ hden]
  obtain ⟨h1, h2⟩ := abs_le.mp (hcoord.trans (by linarith)); exact ⟨by linarith, by linarith⟩

theorem measChannel3_eq_of_le {N_in N_steps : ℕ} (hN : N_in ≤ N_steps) :
    measChannel3 N_in N_steps = 2 * ((N_in : ℝ) / (N_steps : ℝ)) - 1 := by
  rw [measChannel3_apply]; apply clipUnit_eq_self
  have h0 : (0 : ℝ) ≤ (N_in : ℝ) / (N_steps : ℝ) := by positivity
  have h1 : (N_in : ℝ) / (N_steps : ℝ) ≤ 1 := by
    by_cases hzero : N_steps = 0
    · simp [hzero]
    · exact div_le_one_of_le₀ (by exact_mod_cast hN) (Nat.cast_nonneg N_steps)
  exact ⟨by linarith, by linarith⟩

/-- Energy conservation determines $D_2$ solely from $U(\mathbf{x}_{\mathrm{in}}) -
U(\mathbf{x}_{\mathrm{out}})$ (`Tomography.tex:993`). -/
theorem measChannel2_of_energy_conservation {E : Type*} {U : E → ℝ} {x_in x_out : E}
    {v₀ : ℝ} {V : EuclideanSpace ℝ (Fin 2)} (hv₀ : 0 < v₀)
    (henergy : (1 / 2 : ℝ) * ‖V‖ ^ 2 + U x_out = (1 / 2 : ℝ) * v₀ ^ 2 + U x_in) :
    measChannel2 v₀ V =
      clipUnit (2 * Real.sqrt (1 + 2 * (U x_in - U x_out) / v₀ ^ 2) - 1) := by
  have hV_sq : ‖V‖ ^ 2 = v₀ ^ 2 + 2 * (U x_in - U x_out) := by linarith
  have hratio_sq : (‖V‖ / v₀) ^ 2 = 1 + 2 * (U x_in - U x_out) / v₀ ^ 2 := by
    rw [div_pow, hV_sq, add_div, div_self (sq_pos_of_pos hv₀).ne']
  rw [measChannel2_apply, show ‖V‖ / v₀ = Real.sqrt (1 + 2 * (U x_in - U x_out) / v₀ ^ 2) from by
    rw [← hratio_sq, Real.sqrt_sq (div_nonneg (norm_nonneg V) hv₀.le)]]

/-- When $U(\mathbf{x}_{\mathrm{out}}) = U(\mathbf{x}_{\mathrm{in}})$, energy conservation forces
$\|\mathbf{V}\| = v_0$ and hence $D_2 = 2(v_0 / v_0) - 1 = 1$ (`Tomography.tex:983, 993`). -/
theorem measChannel2_eq_one_of_energy_const {E : Type*} {U : E → ℝ} {x_in x_out : E}
    {v₀ : ℝ} {V : EuclideanSpace ℝ (Fin 2)} (hv₀ : 0 < v₀)
    (henergy : (1 / 2 : ℝ) * ‖V‖ ^ 2 + U x_out = (1 / 2 : ℝ) * v₀ ^ 2 + U x_in)
    (hconst : U x_out = U x_in) : measChannel2 v₀ V = 1 := by
  rw [measChannel2_of_energy_conservation hv₀ henergy, hconst, sub_self, mul_zero, zero_div,
    add_zero, Real.sqrt_one, mul_one]
  norm_num [clipUnit_apply]

/-- Target force-field channel encoding $Y = (0, F_y, F_x)$ (`Tomography.tex:999, 2008`). -/
def encodeTargetChannel (F : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ := ![0, F.ofLp 1, F.ofLp 0]
theorem encodeTargetChannel_def :
    encodeTargetChannel = fun F : EuclideanSpace ℝ (Fin 2) ↦ ![0, F.ofLp 1, F.ofLp 0] := by rfl
@[simp, grind =] theorem encodeTargetChannel_apply (F : EuclideanSpace ℝ (Fin 2)) :
    encodeTargetChannel F = ![0, F.ofLp 1, F.ofLp 0] := by rfl

/-- Potential amplitude grid $A_k = \frac{1}{10} \cdot 2^{k - 5}$ for $k = 0, \dots, 15$
(`Tomography.tex:1020`). -/
noncomputable def amplitudeGrid (k : Fin 16) : ℝ := (1 / 10 : ℝ) * (2 : ℝ) ^ ((k : ℤ) - 5)
theorem amplitudeGrid_def :
    amplitudeGrid = fun k : Fin 16 ↦ (1 / 10 : ℝ) * (2 : ℝ) ^ ((k : ℤ) - 5) := by rfl
@[simp, grind =] theorem amplitudeGrid_apply (k : Fin 16) :
    amplitudeGrid k = (1 / 10 : ℝ) * (2 : ℝ) ^ ((k : ℤ) - 5) := by rfl

theorem amplitudeGrid_pos (k : Fin 16) : 0 < amplitudeGrid k := by
  rw [amplitudeGrid_apply]; positivity

theorem amplitudeGrid_succ (k : Fin 15) :
    amplitudeGrid k.succ = 2 * amplitudeGrid k.castSucc := by
  rw [amplitudeGrid_apply, amplitudeGrid_apply, Fin.val_succ, Fin.val_castSucc, Nat.cast_add,
    Nat.cast_one, add_sub_right_comm, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  ring

theorem strictMono_amplitudeGrid : StrictMono amplitudeGrid := by
  intro a b hab; rw [amplitudeGrid_apply, amplitudeGrid_apply]
  refine mul_lt_mul_of_pos_left ?_ (by norm_num)
  exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr (by omega)

theorem amplitudeGrid_zero : amplitudeGrid 0 = 1 / 320 := by rw [amplitudeGrid_apply]; norm_num
theorem amplitudeGrid_fifteen : amplitudeGrid 15 = 512 / 5 := by rw [amplitudeGrid_apply]; norm_num

end MeasurementChannelsAndGrid

section InnerDiskAndFieldMetrics

/-- Inner evaluation disk $\Omega_{0.85} = \{\mathbf{x} \in \mathbb{R}^2 : \|\mathbf{x}\| \le
0.85\}$ (`Tomography.tex:1120`). -/
noncomputable def innerDisk : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall 0 (85 / 100 : ℝ)
theorem innerDisk_def : innerDisk = Metric.closedBall 0 (85 / 100 : ℝ) := by rfl
@[simp, grind =] theorem mem_innerDisk_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ innerDisk ↔ ‖x‖ ≤ (85 / 100 : ℝ) := by
  rw [innerDisk_def, Metric.mem_closedBall, dist_zero_right]

section MetricDefs

variable {Ω E : Type*} [MeasurableSpace Ω]

/-- Relative mean absolute error $\mathrm{relMAE}(F)$ (`Tomography.tex:1116–1118`). -/
noncomputable def relMAE [NormedAddCommGroup E] (F_hat F : Ω → E) (μ : Measure Ω) : ℝ :=
  (∫ x, ‖F_hat x - F x‖ ∂μ) / ∫ x, ‖F x‖ ∂μ
theorem relMAE_def [NormedAddCommGroup E] : (relMAE : (Ω → E) → (Ω → E) → Measure Ω → ℝ) =
    fun F_hat F μ ↦ (∫ x, ‖F_hat x - F x‖ ∂μ) / ∫ x, ‖F x‖ ∂μ := by rfl
@[simp, grind =] theorem relMAE_apply [NormedAddCommGroup E] (F_hat F : Ω → E) (μ : Measure Ω) :
    relMAE F_hat F μ = (∫ x, ‖F_hat x - F x‖ ∂μ) / ∫ x, ‖F x‖ ∂μ := by rfl

/-- Relative $L_2$ error $\mathrm{relL2}(F)$ (`Tomography.tex:1127–1129`). -/
noncomputable def relL2 [NormedAddCommGroup E] (F_hat F : Ω → E) (μ : Measure Ω) : ℝ :=
  Real.sqrt (∫ x, ‖F_hat x - F x‖ ^ 2 ∂μ) / Real.sqrt (∫ x, ‖F x‖ ^ 2 ∂μ)
theorem relL2_def [NormedAddCommGroup E] : (relL2 : (Ω → E) → (Ω → E) → Measure Ω → ℝ) =
    fun F_hat F μ ↦ Real.sqrt (∫ x, ‖F_hat x - F x‖ ^ 2 ∂μ) /
      Real.sqrt (∫ x, ‖F x‖ ^ 2 ∂μ) := by rfl
@[simp, grind =] theorem relL2_apply [NormedAddCommGroup E] (F_hat F : Ω → E) (μ : Measure Ω) :
    relL2 F_hat F μ =
      Real.sqrt (∫ x, ‖F_hat x - F x‖ ^ 2 ∂μ) / Real.sqrt (∫ x, ‖F x‖ ^ 2 ∂μ) := by rfl

/-- Multiplicative gain $\mathrm{gain}(F) = \langle \widehat{\mathbf{F}}, \mathbf{F}
\rangle / \langle \mathbf{F}, \mathbf{F} \rangle$ (`Tomography.tex:1141–1143`). -/
noncomputable def fieldGain [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F_hat F : Ω → E) (μ : Measure Ω) : ℝ :=
  (∫ x, ⟪F_hat x, F x⟫_ℝ ∂μ) / ∫ x, ‖F x‖ ^ 2 ∂μ
theorem fieldGain_def [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (fieldGain : (Ω → E) → (Ω → E) → Measure Ω → ℝ) =
      fun F_hat F μ ↦ (∫ x, ⟪F_hat x, F x⟫_ℝ ∂μ) / ∫ x, ‖F x‖ ^ 2 ∂μ := by rfl
@[simp, grind =] theorem fieldGain_apply [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F_hat F : Ω → E) (μ : Measure Ω) :
    fieldGain F_hat F μ = (∫ x, ⟪F_hat x, F x⟫_ℝ ∂μ) / ∫ x, ‖F x‖ ^ 2 ∂μ := by rfl

/-- Relative potential RMS error $\mathrm{relRMS}(U)$ (`Tomography.tex:1148–1159`). -/
noncomputable def relRMS (U_hat U : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  Real.sqrt (Var[U_hat - U; μ] / Var[U; μ])
theorem relRMS_def : (relRMS : (Ω → ℝ) → (Ω → ℝ) → Measure Ω → ℝ) =
    fun U_hat U μ ↦ Real.sqrt (Var[U_hat - U; μ] / Var[U; μ]) := by rfl
@[simp, grind =] theorem relRMS_apply (U_hat U : Ω → ℝ) (μ : Measure Ω) :
    relRMS U_hat U μ = Real.sqrt (Var[U_hat - U; μ] / Var[U; μ]) := by rfl

/-- Pearson linear correlation $\rho(\widehat{U}, U)$ (`Tomography.tex:1130–1139`). -/
noncomputable def fieldPearsonCorr (U_hat U : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  ProbabilityTheory.pearsonCorr U_hat U μ
theorem fieldPearsonCorr_def : (fieldPearsonCorr : (Ω → ℝ) → (Ω → ℝ) → Measure Ω → ℝ) =
    fun U_hat U μ ↦ ProbabilityTheory.pearsonCorr U_hat U μ := by rfl
@[simp, grind =] theorem fieldPearsonCorr_apply (U_hat U : Ω → ℝ) (μ : Measure Ω) :
    fieldPearsonCorr U_hat U μ = ProbabilityTheory.pearsonCorr U_hat U μ := by rfl

theorem relMAE_nonneg [NormedAddCommGroup E] (F_hat F : Ω → E) (μ : Measure Ω) :
    0 ≤ relMAE F_hat F μ :=
  div_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _)

theorem relMAE_self [NormedAddCommGroup E] (F : Ω → E) (μ : Measure Ω) : relMAE F F μ = 0 := by
  simp [relMAE_apply]

theorem relMAE_smul [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Ω → E} {μ : Measure Ω}
    (hF : 0 < ∫ x, ‖F x‖ ∂μ) (α : ℝ) : relMAE (α • F) F μ = |α - 1| := by
  rw [relMAE_apply, show (fun x ↦ ‖(α • F) x - F x‖) = fun x ↦ |α - 1| * ‖F x‖ from funext fun x ↦
    by rw [Pi.smul_apply, show α • F x - F x = (α - 1) • F x by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs], integral_const_mul, mul_div_cancel_right₀ _ hF.ne']

theorem relL2_nonneg [NormedAddCommGroup E] (F_hat F : Ω → E) (μ : Measure Ω) :
    0 ≤ relL2 F_hat F μ := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem relL2_self [NormedAddCommGroup E] (F : Ω → E) (μ : Measure Ω) : relL2 F F μ = 0 := by
  simp [relL2_apply]

theorem relL2_smul [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Ω → E} {μ : Measure Ω}
    (hF : 0 < ∫ x, ‖F x‖ ^ 2 ∂μ) (α : ℝ) : relL2 (α • F) F μ = |α - 1| := by
  rw [relL2_apply, show (fun x ↦ ‖(α • F) x - F x‖ ^ 2) = fun x ↦ |α - 1| ^ 2 * ‖F x‖ ^ 2 from
    funext fun x ↦ by rw [Pi.smul_apply, show α • F x - F x = (α - 1) • F x by
      rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs, mul_pow],
    integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _),
    mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hF).ne']

theorem fieldGain_self [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Ω → E} {μ : Measure Ω} (hF : 0 < ∫ x, ‖F x‖ ^ 2 ∂μ) : fieldGain F F μ = 1 := by
  rw [fieldGain_apply]; simp only [real_inner_self_eq_norm_sq, div_self hF.ne']

theorem fieldGain_smul [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Ω → E} {μ : Measure Ω} (hF : 0 < ∫ x, ‖F x‖ ^ 2 ∂μ) (α : ℝ) :
    fieldGain (α • F) F μ = α := by
  rw [fieldGain_apply, show (fun x ↦ ⟪(α • F) x, F x⟫_ℝ) = fun x ↦ α * ‖F x‖ ^ 2 from
    funext fun x ↦ by rw [Pi.smul_apply, real_inner_smul_left, real_inner_self_eq_norm_sq],
    integral_const_mul, mul_div_cancel_right₀ _ hF.ne']

theorem relRMS_nonneg (U_hat U : Ω → ℝ) (μ : Measure Ω) : 0 ≤ relRMS U_hat U μ :=
  Real.sqrt_nonneg _

theorem relRMS_self (U : Ω → ℝ) (μ : Measure Ω) : relRMS U U μ = 0 := by simp [relRMS_apply]

/-- Gauge (DC-shift) invariance of `relRMS` (`Tomography.tex:1003, 1148`). -/
theorem relRMS_add_const_left {U_hat U : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hdiff : AEStronglyMeasurable (U_hat - U) μ) (c : ℝ) :
    relRMS (fun x ↦ U_hat x + c) U μ = relRMS U_hat U μ := by
  rw [relRMS_apply, relRMS_apply, show (fun x ↦ U_hat x + c) - U = fun x ↦ (U_hat - U) x + c from
    funext fun x ↦ by simp [Pi.sub_apply]; ring, ProbabilityTheory.variance_add_const hdiff c]

theorem relRMS_self_add_const (U : Ω → ℝ) {μ : Measure Ω} [IsProbabilityMeasure μ] (c : ℝ) :
    relRMS (fun x ↦ U x + c) U μ = 0 := by
  have heq : (fun x ↦ U x + c) - U = fun _ ↦ c := by ext x; simp [Pi.sub_apply]
  have hvar : Var[fun _ : Ω ↦ c; μ] = 0 := by
    rw [ProbabilityTheory.variance_eq_integral aemeasurable_const]; simp
  rw [relRMS_apply, heq, hvar, zero_div, Real.sqrt_zero]

theorem relRMS_affine {U : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hU : MemLp U 2 μ) (hVU : 0 < Var[U; μ]) (α β : ℝ) :
    relRMS (fun x ↦ α * U x + β) U μ = |α - 1| := by
  rw [relRMS_apply, show (fun x ↦ α * U x + β) - U = fun x ↦ (α - 1) * U x + β from funext fun x ↦
    by simp [Pi.sub_apply]; ring,
    ProbabilityTheory.variance_add_const (hU.const_mul (α - 1)).aestronglyMeasurable β,
    ProbabilityTheory.variance_const_mul, mul_div_cancel_right₀ _ hVU.ne', Real.sqrt_sq_eq_abs]

/-- **Amplitude blindness of Pearson correlation** (`Tomography.tex:1813`): for $\widehat{U} =
\alpha U + \beta$ ($\alpha > 0$) with $U \in L^2(\mu)$ and $\mathrm{Var}(U) > 0$, Pearson
correlation stays $1$. -/
theorem fieldPearsonCorr_affine_eq_one {U : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hU : MemLp U 2 μ) (hVU : 0 < Var[U; μ]) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    fieldPearsonCorr (fun x ↦ α * U x + β) U μ = 1 := by
  rw [fieldPearsonCorr_apply]
  have haff := ProbabilityTheory.pearsonCorr_affine_pos hU hU hα zero_lt_one β 0
  rw [show (fun x ↦ 1 * U x + 0) = U from funext fun x ↦ by ring] at haff
  exact haff.trans (ProbabilityTheory.pearsonCorr_self hU hVU)

/-- Combined amplitude-blindness contrast (`Tomography.tex:1813`). -/
theorem radon_amplitude_blindness [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Ω → ℝ} {F : Ω → E} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hU : MemLp U 2 μ) (hVU : 0 < Var[U; μ])
    (hF1 : 0 < ∫ x, ‖F x‖ ∂μ) (hF2 : 0 < ∫ x, ‖F x‖ ^ 2 ∂μ) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    fieldPearsonCorr (fun x ↦ α * U x + β) U μ = 1 ∧
      relRMS (fun x ↦ α * U x + β) U μ = |α - 1| ∧
      relMAE (α • F) F μ = |α - 1| ∧ fieldGain (α • F) F μ = α :=
  ⟨fieldPearsonCorr_affine_eq_one hU hVU hα β, relRMS_affine hU hVU α β,
    relMAE_smul hF1 α, fieldGain_smul hF2 α⟩

end MetricDefs

end InnerDiskAndFieldMetrics

section ResidualAndLosses

/-- FFPM residual block $h_{\mathrm{out}} = \mathrm{ReLU}(0.7\,h_{\mathrm{in}} +
0.3\,\mathcal{F}(h_{\mathrm{in}}))$ (`Tomography.tex:1999–2007`). -/
noncomputable def ffpmResBlock {ι : Type*} (h_in Fh : ι → ℝ) (i : ι) : ℝ :=
  max (0 : ℝ) ((7 / 10 : ℝ) * h_in i + (3 / 10 : ℝ) * Fh i)
theorem ffpmResBlock_def {ι : Type*} : (ffpmResBlock : (ι → ℝ) → (ι → ℝ) → ι → ℝ) =
    fun h_in Fh i ↦ max (0 : ℝ) ((7 / 10 : ℝ) * h_in i + (3 / 10 : ℝ) * Fh i) := by rfl
@[simp, grind =] theorem ffpmResBlock_apply {ι : Type*} (h_in Fh : ι → ℝ) (i : ι) :
    ffpmResBlock h_in Fh i = max (0 : ℝ) ((7 / 10 : ℝ) * h_in i + (3 / 10 : ℝ) * Fh i) := by rfl

theorem ffpmResBlock_nonneg {ι : Type*} (h_in Fh : ι → ℝ) (i : ι) :
    0 ≤ ffpmResBlock h_in Fh i := le_max_left _ _

/-- Total FFPM generator objective $\mathcal{L}_G = 20\,\mathcal{L}_{\mathrm{rec}} +
0.2\,\mathcal{L}_{\mathrm{NCE}} + 0.5\,\mathcal{L}_{\mathrm{GAN}}$ (`Tomography.tex:1359–1363`). -/
noncomputable def ffpmGeneratorLoss (L_rec L_NCE L_GAN : ℝ) : ℝ :=
  20 * L_rec + (1 / 5 : ℝ) * L_NCE + (1 / 2 : ℝ) * L_GAN
theorem ffpmGeneratorLoss_def : ffpmGeneratorLoss =
    fun L_rec L_NCE L_GAN : ℝ ↦ 20 * L_rec + (1 / 5 : ℝ) * L_NCE + (1 / 2 : ℝ) * L_GAN := by rfl
@[simp, grind =] theorem ffpmGeneratorLoss_apply (L_rec L_NCE L_GAN : ℝ) :
    ffpmGeneratorLoss L_rec L_NCE L_GAN =
      20 * L_rec + (1 / 5 : ℝ) * L_NCE + (1 / 2 : ℝ) * L_GAN := by rfl

theorem ffpmGeneratorLoss_nonneg {L_rec L_NCE L_GAN : ℝ}
    (hrec : 0 ≤ L_rec) (hnce : 0 ≤ L_NCE) (hgan : 0 ≤ L_GAN) :
    0 ≤ ffpmGeneratorLoss L_rec L_NCE L_GAN := by rw [ffpmGeneratorLoss_apply]; positivity

section PatchNCE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Single-level PatchNCE loss $\mathcal{L}_l$ with $\tau = 0.2$ (`Tomography.tex:2038–2048`). -/
noncomputable def patchNCELevelLoss {N : ℕ} (q k : Fin N → E) : ℝ :=
  -(1 / (N : ℝ)) * ∑ i : Fin N, Real.log (Real.exp (⟪q i, k i⟫_ℝ / (1 / 5 : ℝ)) /
    ∑ j : Fin N, Real.exp (⟪q i, k j⟫_ℝ / (1 / 5 : ℝ)))
theorem patchNCELevelLoss_def {N : ℕ} :
    (patchNCELevelLoss : (Fin N → E) → (Fin N → E) → ℝ) = fun q k ↦ -(1 / (N : ℝ)) *
      ∑ i : Fin N, Real.log (Real.exp (⟪q i, k i⟫_ℝ / (1 / 5 : ℝ)) /
        ∑ j : Fin N, Real.exp (⟪q i, k j⟫_ℝ / (1 / 5 : ℝ))) := by rfl
@[simp, grind =] theorem patchNCELevelLoss_apply {N : ℕ} (q k : Fin N → E) :
    patchNCELevelLoss q k = -(1 / (N : ℝ)) * ∑ i : Fin N, Real.log
      (Real.exp (⟪q i, k i⟫_ℝ / (1 / 5 : ℝ)) /
        ∑ j : Fin N, Real.exp (⟪q i, k j⟫_ℝ / (1 / 5 : ℝ))) := by rfl

/-- Four-scale PatchNCE loss $\mathcal{L}_{\mathrm{NCE}} = \frac{1}{4}\sum_{l=0}^3 \mathcal{L}_l$
(`Tomography.tex:2051–2054`). -/
noncomputable def patchNCELoss {N : Fin 4 → ℕ} (q k : (l : Fin 4) → Fin (N l) → E) : ℝ :=
  (1 / 4 : ℝ) * ∑ l : Fin 4, patchNCELevelLoss (q l) (k l)
theorem patchNCELoss_def {N : Fin 4 → ℕ} : (patchNCELoss :
      ((l : Fin 4) → Fin (N l) → E) → ((l : Fin 4) → Fin (N l) → E) → ℝ) =
    fun q k ↦ (1 / 4 : ℝ) * ∑ l : Fin 4, patchNCELevelLoss (q l) (k l) := by rfl
@[simp, grind =] theorem patchNCELoss_apply {N : Fin 4 → ℕ}
    (q k : (l : Fin 4) → Fin (N l) → E) :
    patchNCELoss q k = (1 / 4 : ℝ) * ∑ l : Fin 4, patchNCELevelLoss (q l) (k l) := by rfl

theorem patchNCELevelLoss_nonneg {N : ℕ} (q k : Fin N → E) : 0 ≤ patchNCELevelLoss q k := by
  rw [patchNCELevelLoss_apply]
  refine mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity))
    (Finset.sum_nonpos fun i _ ↦ ?_)
  have hle : Real.exp (⟪q i, k i⟫_ℝ / (1 / 5 : ℝ)) ≤
      ∑ j : Fin N, Real.exp (⟪q i, k j⟫_ℝ / (1 / 5 : ℝ)) :=
    Finset.single_le_sum (f := fun j : Fin N ↦ Real.exp (⟪q i, k j⟫_ℝ / (1 / 5 : ℝ)))
      (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i)
  have hsum := lt_of_lt_of_le (Real.exp_pos _) hle
  exact Real.log_nonpos (div_pos (Real.exp_pos _) hsum).le (div_le_one_of_le₀ hle hsum.le)

theorem patchNCELevelLoss_pos {N : ℕ} (hN : 2 ≤ N) (q k : Fin N → E) :
    0 < patchNCELevelLoss q k := by
  rw [patchNCELevelLoss_apply]
  refine mul_pos_of_neg_of_neg
    (neg_neg_of_pos (one_div_pos.mpr (by exact_mod_cast (by omega : 0 < N)))) ?_
  rw [← neg_pos, ← Finset.sum_neg_distrib]
  refine Finset.sum_pos (fun i _ ↦ ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let j : Fin N := ⟨if i.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
  have hj : j ≠ i := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [j] at hv; split_ifs at hv <;> omega
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun m : Fin N ↦ Real.exp (⟪q i, k m⟫_ℝ / (1 / 5 : ℝ))) (Finset.mem_univ i)
  have hle_erase : Real.exp (⟪q i, k j⟫_ℝ / (1 / 5 : ℝ)) ≤
      ∑ m ∈ Finset.univ.erase i, Real.exp (⟪q i, k m⟫_ℝ / (1 / 5 : ℝ)) :=
    Finset.single_le_sum (f := fun m : Fin N ↦ Real.exp (⟪q i, k m⟫_ℝ / (1 / 5 : ℝ)))
      (fun m _ ↦ (Real.exp_pos _).le) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  have hlt : Real.exp (⟪q i, k i⟫_ℝ / (1 / 5 : ℝ)) <
      ∑ m : Fin N, Real.exp (⟪q i, k m⟫_ℝ / (1 / 5 : ℝ)) := by
    linarith [Real.exp_pos (⟪q i, k j⟫_ℝ / (1 / 5 : ℝ))]
  have hsum := lt_trans (Real.exp_pos _) hlt
  exact neg_pos.mpr (Real.log_neg (div_pos (Real.exp_pos _) hsum) ((div_lt_one hsum).mpr hlt))

theorem patchNCELoss_nonneg {N : Fin 4 → ℕ} (q k : (l : Fin 4) → Fin (N l) → E) :
    0 ≤ patchNCELoss q k := by
  rw [patchNCELoss_apply]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun l _ ↦ patchNCELevelLoss_nonneg _ _)

end PatchNCE

end ResidualAndLosses

section EnergyScalesAndAccessibility

/-- Initial kinetic energy $E_{\mathrm{kin}} = m v_0^2 / 2$ (`Tomography.tex:1581–1583`). -/
noncomputable def kineticEnergy (m v₀ : ℝ) : ℝ := m * v₀ ^ 2 / 2
theorem kineticEnergy_def : kineticEnergy = fun m v₀ : ℝ ↦ m * v₀ ^ 2 / 2 := by rfl
@[simp, grind =] theorem kineticEnergy_apply (m v₀ : ℝ) :
    kineticEnergy m v₀ = m * v₀ ^ 2 / 2 := by rfl

/-- Dimensionless energy ratio $\kappa = E_{\mathrm{kin}} / E_{\mathrm{pot}}$
(`Tomography.tex:1577–1579`). -/
noncomputable def energyRatio (E_kin E_pot : ℝ) : ℝ := E_kin / E_pot
theorem energyRatio_def : energyRatio = fun E_kin E_pot : ℝ ↦ E_kin / E_pot := by rfl
@[simp, grind =] theorem energyRatio_apply (E_kin E_pot : ℝ) :
    energyRatio E_kin E_pot = E_kin / E_pot := by rfl

theorem pertEpsilon_eq_inv_two_kappa (m E_pot v₀ : ℝ) :
    pertEpsilon m E_pot v₀ = E_pot / (2 * kineticEnergy m v₀) ∧
      E_pot / (2 * kineticEnergy m v₀) = (2 * energyRatio (kineticEnergy m v₀) E_pot)⁻¹ := by
  rw [pertEpsilon_apply, kineticEnergy_apply, energyRatio_apply]
  refine ⟨by ring, ?_⟩
  by_cases hE : E_pot = 0
  · simp [hE]
  · by_cases hmv : m * v₀ ^ 2 = 0
    · simp [hmv]
    · field_simp [hE, hmv]

theorem kappa_Icc_iff_eps_Icc {κ : ℝ} (hκ : 0 < κ) :
    (1 ≤ κ ∧ κ ≤ 3) ↔ (1 / 6 : ℝ) ≤ (2 * κ)⁻¹ ∧ (2 * κ)⁻¹ ≤ (1 / 2 : ℝ) := by
  have h2κ : 0 < 2 * κ := by linarith
  rw [le_inv_comm₀ (by norm_num) h2κ, inv_le_comm₀ h2κ (by norm_num)]
  norm_num
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

section PotScales

variable {α : Type*}

private lemma meanAbs_nonneg (S : Finset α) (U : α → ℝ) :
    0 ≤ (∑ x ∈ S, |U x|) / (S.card : ℝ) :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _)

private lemma meanAbs_le_maxAbs {S : Finset α} (hS : S.Nonempty) (U : α → ℝ) :
    (∑ x ∈ S, |U x|) / (S.card : ℝ) ≤ ((S.sup fun x ↦ ‖U x‖₊ : ℝ≥0) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hS.card_pos)]
  have hsum : ∑ x ∈ S, |U x| ≤ ∑ _x ∈ S, ((S.sup fun y ↦ ‖U y‖₊ : ℝ≥0) : ℝ) :=
    Finset.sum_le_sum fun x hx ↦ by exact_mod_cast (Finset.le_sup hx (f := fun y ↦ ‖U y‖₊))
  simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hsum

private lemma maxAbs_mono {S₁ S₂ : Finset α} (hsub : S₁ ⊆ S₂) (U : α → ℝ) :
    ((S₁.sup fun x ↦ ‖U x‖₊ : ℝ≥0) : ℝ) ≤ ((S₂.sup fun x ↦ ‖U x‖₊ : ℝ≥0) : ℝ) := by
  exact_mod_cast Finset.sup_mono hsub

/-- Five characteristic potential scales $E_{\mathrm{pot}}^{(1\text{--}5)}$
(`Tomography.tex:1610–1648`). -/
noncomputable def potScale1 (U : α → ℝ) (Ω_pts : Finset α) : ℝ :=
  (∑ x ∈ Ω_pts, |U x|) / (Ω_pts.card : ℝ)
theorem potScale1_def : (potScale1 : (α → ℝ) → Finset α → ℝ) =
    fun U Ω_pts ↦ (∑ x ∈ Ω_pts, |U x|) / (Ω_pts.card : ℝ) := by rfl
@[simp, grind =] theorem potScale1_apply (U : α → ℝ) (Ω_pts : Finset α) :
    potScale1 U Ω_pts = (∑ x ∈ Ω_pts, |U x|) / (Ω_pts.card : ℝ) := by rfl

/-- Characteristic scale $E_{\mathrm{pot}}^{(2)} = \max_{\mathbf{x}\in\Omega}|U(\mathbf{x})|$
(`Tomography.tex:1617–1621`). -/
noncomputable def potScale2 (U : α → ℝ) (Ω_pts : Finset α) : ℝ :=
  ((Ω_pts.sup fun x ↦ ‖U x‖₊ : ℝ≥0) : ℝ)
theorem potScale2_def : (potScale2 : (α → ℝ) → Finset α → ℝ) =
    fun U Ω_pts ↦ ((Ω_pts.sup fun x ↦ ‖U x‖₊ : ℝ≥0) : ℝ) := by rfl
@[simp, grind =] theorem potScale2_apply (U : α → ℝ) (Ω_pts : Finset α) :
    potScale2 U Ω_pts = ((Ω_pts.sup fun x ↦ ‖U x‖₊ : ℝ≥0) : ℝ) := by rfl

/-- Characteristic scale
$E_{\mathrm{pot}}^{(3)} = \max_{\partial\Omega}|U| - \langle|U|\rangle_{\partial\Omega}$
(`Tomography.tex:1624–1630`). -/
noncomputable def potScale3 (U : α → ℝ) (bd_pts : Finset α) : ℝ :=
  ((bd_pts.sup fun x ↦ ‖U x‖₊ : ℝ≥0) : ℝ) - (∑ x ∈ bd_pts, |U x|) / (bd_pts.card : ℝ)
theorem potScale3_def : (potScale3 : (α → ℝ) → Finset α → ℝ) = fun U bd_pts ↦
    ((bd_pts.sup fun x ↦ ‖U x‖₊ : ℝ≥0) : ℝ) - (∑ x ∈ bd_pts, |U x|) / (bd_pts.card : ℝ) := by rfl
@[simp, grind =] theorem potScale3_apply (U : α → ℝ) (bd_pts : Finset α) :
    potScale3 U bd_pts =
      ((bd_pts.sup fun x ↦ ‖U x‖₊ : ℝ≥0) : ℝ) - (∑ x ∈ bd_pts, |U x|) / (bd_pts.card : ℝ) := by rfl

/-- Characteristic scale
$E_{\mathrm{pot}}^{(4)} = \max_{\Omega}|U| - \langle|U|\rangle_{\partial\Omega}$
(`Tomography.tex:1633–1640`). -/
noncomputable def potScale4 (U : α → ℝ) (Ω_pts bd_pts : Finset α) : ℝ :=
  ((Ω_pts.sup fun x ↦ ‖U x‖₊ : ℝ≥0) : ℝ) - (∑ x ∈ bd_pts, |U x|) / (bd_pts.card : ℝ)
theorem potScale4_def : (potScale4 : (α → ℝ) → Finset α → Finset α → ℝ) =
    fun U Ω_pts bd_pts ↦ ((Ω_pts.sup fun x ↦ ‖U x‖₊ : ℝ≥0) : ℝ) -
      (∑ x ∈ bd_pts, |U x|) / (bd_pts.card : ℝ) := by rfl
@[simp, grind =] theorem potScale4_apply (U : α → ℝ) (Ω_pts bd_pts : Finset α) :
    potScale4 U Ω_pts bd_pts = ((Ω_pts.sup fun x ↦ ‖U x‖₊ : ℝ≥0) : ℝ) -
      (∑ x ∈ bd_pts, |U x|) / (bd_pts.card : ℝ) := by rfl

/-- Characteristic scale
$E_{\mathrm{pot}}^{(5)} = \max_{\Omega}|U| - \max_{\partial\Omega}|U|$
(`Tomography.tex:1642–1648`). -/
noncomputable def potScale5 (U : α → ℝ) (Ω_pts bd_pts : Finset α) : ℝ :=
  ((Ω_pts.sup fun x ↦ ‖U x‖₊ : ℝ≥0) : ℝ) - ((bd_pts.sup fun x ↦ ‖U x‖₊ : ℝ≥0) : ℝ)
theorem potScale5_def : (potScale5 : (α → ℝ) → Finset α → Finset α → ℝ) =
    fun U Ω_pts bd_pts ↦ ((Ω_pts.sup fun x ↦ ‖U x‖₊ : ℝ≥0) : ℝ) -
      ((bd_pts.sup fun x ↦ ‖U x‖₊ : ℝ≥0) : ℝ) := by rfl
@[simp, grind =] theorem potScale5_apply (U : α → ℝ) (Ω_pts bd_pts : Finset α) :
    potScale5 U Ω_pts bd_pts = ((Ω_pts.sup fun x ↦ ‖U x‖₊ : ℝ≥0) : ℝ) -
      ((bd_pts.sup fun x ↦ ‖U x‖₊ : ℝ≥0) : ℝ) := by rfl

/-- Scale ordering $0 \le E_{\mathrm{pot}}^{(5)} \le E_{\mathrm{pot}}^{(4)} \le
E_{\mathrm{pot}}^{(2)}$ and $0 \le E_{\mathrm{pot}}^{(3)} \le E_{\mathrm{pot}}^{(4)}$
(`Tomography.tex:1610–1649`). -/
theorem potScale_inequalities (U : α → ℝ) {Ω_pts bd_pts : Finset α}
    (hbd : bd_pts.Nonempty) (hsub : bd_pts ⊆ Ω_pts) :
    0 ≤ potScale5 U Ω_pts bd_pts ∧ potScale5 U Ω_pts bd_pts ≤ potScale4 U Ω_pts bd_pts ∧
      potScale4 U Ω_pts bd_pts ≤ potScale2 U Ω_pts ∧ 0 ≤ potScale3 U bd_pts ∧
      potScale3 U bd_pts ≤ potScale4 U Ω_pts bd_pts ∧ 0 ≤ potScale1 U Ω_pts ∧
      potScale1 U Ω_pts ≤ potScale2 U Ω_pts ∧
      potScale4 U Ω_pts bd_pts - potScale3 U bd_pts = potScale5 U Ω_pts bd_pts := by
  have h1 := meanAbs_nonneg bd_pts U
  have h2 := meanAbs_le_maxAbs hbd U
  have h3 := maxAbs_mono hsub U
  have h4 := meanAbs_nonneg Ω_pts U
  have h5 := meanAbs_le_maxAbs (hbd.mono hsub) U
  simp only [potScale1_apply, potScale2_apply, potScale3_apply, potScale4_apply, potScale5_apply]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, h4, h5, by ring⟩

end PotScales

/-- Empirical normalization constants $C_1 = 0.551, C_2 = 0.973, C_3 = 0.272, C_4 = 0.497,
C_5 = 0.225$ (`Tomography.tex:1614–1648`). -/
noncomputable def empiricalPotScaleConst (k : Fin 5) : ℝ :=
  ![551 / 1000, 973 / 1000, 272 / 1000, 497 / 1000, 225 / 1000] k
theorem empiricalPotScaleConst_def : empiricalPotScaleConst =
    fun k : Fin 5 ↦ ![551 / 1000, 973 / 1000, 272 / 1000, 497 / 1000, 225 / 1000] k := by rfl
@[simp, grind =] theorem empiricalPotScaleConst_apply (k : Fin 5) : empiricalPotScaleConst k =
    ![551 / 1000, 973 / 1000, 272 / 1000, 497 / 1000, 225 / 1000] k := by rfl

theorem empiricalPotScaleConst_order :
    0 ≤ empiricalPotScaleConst 4 ∧ empiricalPotScaleConst 4 ≤ empiricalPotScaleConst 3 ∧
      empiricalPotScaleConst 3 ≤ empiricalPotScaleConst 1 ∧ 0 ≤ empiricalPotScaleConst 2 ∧
      empiricalPotScaleConst 2 ≤ empiricalPotScaleConst 3 ∧
      empiricalPotScaleConst 3 - empiricalPotScaleConst 2 = empiricalPotScaleConst 4 := by
  simp only [empiricalPotScaleConst_apply]; norm_num

/-- Local potential excess $\Delta U(\mathbf{x}) = |U(\mathbf{x})| -
\langle |U| \rangle_{\partial\Omega}$ (`Tomography.tex:1654–1658`), using the normalized
boundary average `⨍ y, |U y| ∂μ_bd`. -/
noncomputable def localPotentialExcess {α : Type*} [MeasurableSpace α]
    (U : α → ℝ) (μ_bd : Measure α) (x : α) : ℝ := |U x| - ⨍ y, |U y| ∂μ_bd
theorem localPotentialExcess_def {α : Type*} [MeasurableSpace α] :
    (localPotentialExcess : (α → ℝ) → Measure α → α → ℝ) =
      fun U μ_bd x ↦ |U x| - ⨍ y, |U y| ∂μ_bd := by rfl
@[simp, grind =] theorem localPotentialExcess_apply {α : Type*} [MeasurableSpace α]
    (U : α → ℝ) (μ_bd : Measure α) (x : α) :
    localPotentialExcess U μ_bd x = |U x| - ⨍ y, |U y| ∂μ_bd := by rfl

/-- On a probability boundary measure, `localPotentialExcess` reduces to subtraction of the
boundary integral. -/
theorem localPotentialExcess_eq_sub_integral {α : Type*} [MeasurableSpace α]
    (U : α → ℝ) (μ_bd : Measure α) [IsProbabilityMeasure μ_bd] (x : α) :
    localPotentialExcess U μ_bd x = |U x| - ∫ y, |U y| ∂μ_bd := by
  rw [localPotentialExcess_apply, MeasureTheory.average_eq_integral]

/-- For a constant potential and any nonzero finite boundary measure, `localPotentialExcess`
vanishes identically. -/
theorem localPotentialExcess_const {α : Type*} [MeasurableSpace α]
    (c : ℝ) (μ_bd : Measure α) [IsFiniteMeasure μ_bd] [NeZero μ_bd] (x : α) :
    localPotentialExcess (fun _ ↦ c) μ_bd x = 0 := by
  rw [localPotentialExcess_apply, MeasureTheory.average_const, sub_self]

/-- Accessible and inaccessible area fractions on $\Omega_{0.85}$ (`Tomography.tex:1664–1691`). -/
noncomputable def accessibleFraction (U : EuclideanSpace ℝ (Fin 2) → ℝ)
    (μ μ_bd : Measure (EuclideanSpace ℝ (Fin 2))) (E_kin : ℝ) : ℝ :=
  μ.real {x ∈ innerDisk | localPotentialExcess U μ_bd x ≤ E_kin} / μ.real innerDisk
theorem accessibleFraction_def : accessibleFraction = fun U μ μ_bd E_kin ↦
    μ.real {x ∈ innerDisk | localPotentialExcess U μ_bd x ≤ E_kin} / μ.real innerDisk := by rfl
@[simp, grind =] theorem accessibleFraction_apply (U : EuclideanSpace ℝ (Fin 2) → ℝ)
    (μ μ_bd : Measure (EuclideanSpace ℝ (Fin 2))) (E_kin : ℝ) :
    accessibleFraction U μ μ_bd E_kin =
      μ.real {x ∈ innerDisk | localPotentialExcess U μ_bd x ≤ E_kin} / μ.real innerDisk := by rfl

/-- Naively inaccessible area fraction $f_{\mathrm{inacc}}$ on $\Omega_{0.85}$
(`Tomography.tex:1678–1691`). -/
noncomputable def inaccessibleFraction (U : EuclideanSpace ℝ (Fin 2) → ℝ)
    (μ μ_bd : Measure (EuclideanSpace ℝ (Fin 2))) (E_kin : ℝ) : ℝ :=
  μ.real {x ∈ innerDisk | E_kin < localPotentialExcess U μ_bd x} / μ.real innerDisk
theorem inaccessibleFraction_def : inaccessibleFraction = fun U μ μ_bd E_kin ↦
    μ.real {x ∈ innerDisk | E_kin < localPotentialExcess U μ_bd x} / μ.real innerDisk := by rfl
@[simp, grind =] theorem inaccessibleFraction_apply (U : EuclideanSpace ℝ (Fin 2) → ℝ)
    (μ μ_bd : Measure (EuclideanSpace ℝ (Fin 2))) (E_kin : ℝ) :
    inaccessibleFraction U μ μ_bd E_kin =
      μ.real {x ∈ innerDisk | E_kin < localPotentialExcess U μ_bd x} / μ.real innerDisk := by rfl

theorem accessibleFraction_nonneg (U : EuclideanSpace ℝ (Fin 2) → ℝ)
    (μ μ_bd : Measure (EuclideanSpace ℝ (Fin 2))) (E_kin : ℝ) :
    0 ≤ accessibleFraction U μ μ_bd E_kin := div_nonneg measureReal_nonneg measureReal_nonneg

theorem inaccessibleFraction_nonneg (U : EuclideanSpace ℝ (Fin 2) → ℝ)
    (μ μ_bd : Measure (EuclideanSpace ℝ (Fin 2))) (E_kin : ℝ) :
    0 ≤ inaccessibleFraction U μ μ_bd E_kin := div_nonneg measureReal_nonneg measureReal_nonneg

/-- A constant potential on a nonzero finite boundary measure is everywhere accessible for
`0 ≤ E_kin`. -/
theorem accessibleFraction_const (c : ℝ) (μ μ_bd : Measure (EuclideanSpace ℝ (Fin 2)))
    [IsFiniteMeasure μ_bd] [NeZero μ_bd] (hμ : 0 < μ.real innerDisk) {E_kin : ℝ}
    (hE : 0 ≤ E_kin) :
    accessibleFraction (fun _ ↦ c) μ μ_bd E_kin = 1 := by
  have hset : {x ∈ innerDisk | localPotentialExcess (fun _ ↦ c) μ_bd x ≤ E_kin} = innerDisk := by
    ext x; simp [hE]
  rw [accessibleFraction_apply, hset, div_self hμ.ne']

/-- A constant potential on a nonzero finite boundary measure has zero inaccessible fraction for
`0 ≤ E_kin`. -/
theorem inaccessibleFraction_const (c : ℝ) (μ μ_bd : Measure (EuclideanSpace ℝ (Fin 2)))
    [IsFiniteMeasure μ_bd] [NeZero μ_bd] {E_kin : ℝ} (hE : 0 ≤ E_kin) :
    inaccessibleFraction (fun _ ↦ c) μ μ_bd E_kin = 0 := by
  have hset : {x ∈ innerDisk | E_kin < localPotentialExcess (fun _ ↦ c) μ_bd x} = ∅ := by
    ext x; simp [hE]
  rw [inaccessibleFraction_apply, hset, measureReal_empty, zero_div]

/-- Complementary partition $f_{\mathrm{acc}} + f_{\mathrm{inacc}} = 1$ on $\Omega_{0.85}$
(`Tomography.tex:1691`). -/
theorem accessibleFraction_add_inaccessibleFraction
    {U : EuclideanSpace ℝ (Fin 2) → ℝ} (hU : Measurable U)
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} [IsFiniteMeasure μ]
    (μ_bd : Measure (EuclideanSpace ℝ (Fin 2))) (hμ : 0 < μ.real innerDisk) (E_kin : ℝ) :
    accessibleFraction U μ μ_bd E_kin + inaccessibleFraction U μ μ_bd E_kin = 1 := by
  set S_acc := {x ∈ innerDisk | localPotentialExcess U μ_bd x ≤ E_kin}
  set S_inacc := {x ∈ innerDisk | E_kin < localPotentialExcess U μ_bd x}
  have hmeas_exc : Measurable (localPotentialExcess U μ_bd) := by
    simp only [localPotentialExcess_def]
    exact (continuous_abs.measurable.comp hU).sub measurable_const
  have hDisk : MeasurableSet innerDisk := by rw [innerDisk_def]; exact measurableSet_closedBall
  have hdisj : Disjoint S_acc S_inacc :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.2
  have hunion : S_acc ∪ S_inacc = innerDisk := by
    ext x; simp only [S_acc, S_inacc, Set.mem_union, Set.mem_sep_iff]
    exact ⟨by rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx, fun hx ↦
      (le_or_gt (localPotentialExcess U μ_bd x) E_kin).elim
        (fun h ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr ⟨hx, h⟩)⟩
  have hadd : μ.real S_acc + μ.real S_inacc = μ.real innerDisk := by
    rw [← measureReal_union hdisj (hDisk.inter (hmeas_exc measurableSet_Ioi)), hunion]
  rw [accessibleFraction_apply, inaccessibleFraction_apply, ← add_div, hadd, div_self hμ.ne']

end EnergyScalesAndAccessibility

end Papers.arxiv_2608_13105
