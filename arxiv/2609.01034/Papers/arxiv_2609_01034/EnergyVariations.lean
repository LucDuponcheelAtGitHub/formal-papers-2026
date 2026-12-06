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

public import Papers.arxiv_2609_01034.MinimalExample
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Module
import TauCeti.Analysis.Calculus.Gradient

/-!
# Energy Variations in Self-Stabilization (`Result 4.4`, `arXiv:2609.01034v1`)

This module formalizes Section 4.3 (`Result 4.4`) and
Appendix A of Raphaël Berthier, *"The Multiple Timescales
of Gradient Descent on the Edge of Stability: A Perturbative Derivation of the Central Flow"*
(`arXiv:2609.01034v1`), under standard Lean axioms.

## Main declarations

* `IsMultiscaleExpansion3.toIsMultiscaleExpansion2`,
  `rhs_minimal_multiscaleApprox3_isLittleO`, `IsMultiscaleExpansion3.minimal_order_three_eq`:
  coercion to second order and order-$\varepsilon^{3/2}$ gradient/coordinate equations.
* `minimal_order_one_eos_profile`, `minimal_order_three_sec_a` (Eq. (A.1)),
  `minimal_order_three_sec_y` (Eq. (A.3)): edge-of-stability profiles and secular equations.
* `minimalSelfStab_periodAverage_{a_sq,y_sq_mul_a_sq,a_pow_four}`, `result_energy_variations`
  (`Result 4.4`): $\partial_{t_3} E = \eta^2 (2 - 9 \zeta^2) \langle y_1^2 \rangle_{t_2}$.
* `isMultiscaleExpansion3_minimalEoSWitness`, `exists_nontrivial_minimalSelfStab_periodic`:
  non-vacuity witnesses at the edge of stability with $\langle y_1^2 \rangle_{t_2} > 0$.

## Source correspondence & Formalization Notes

* `notes.tex`, Section 4.3 (lines 404--451) and Appendix A (lines 615--745).
* `result_energy_variations` formalizes `Result 4.4` (`notes.tex:413-420`) over
  `IsMultiscaleExpansion3` and the neighborhood edge-of-stability hypothesis
  $\eta y_0(s_3) = 2$ on $\mathcal{N}(t_3)$, ensuring $\partial_{t_3} E(t_3)$ is well-defined along
  the edge-of-stability phase.
-/

public section

namespace Papers.arxiv_2609_01034

open Filter Topology Asymptotics InnerProductSpace MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal

/-! ### 1. Coercion from Third-Order to Second-Order Multiscale Expansions -/

private theorem tendsto_sqrt_Ioi_zero' : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  simpa [Real.sqrt_zero] using
    (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

private theorem isLittleO_one_of_tendsto_zero' {E : Type*} [NormedAddCommGroup E] {l : Filter ℝ}
    {f : ℝ → E} (hf : Tendsto f l (𝓝 0)) : f =o[l] (fun _ : ℝ ↦ (1 : ℝ)) := by
  rw [isLittleO_iff]; intro c hc
  filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp hf).eventually (gt_mem_nhds hc)] with
    x hx
  simpa using hx.le

private theorem isLittleO_mul_sqrt_id_Ioi :
    (fun ε : ℝ ↦ ε * Real.sqrt ε) =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
  simpa [mul_comm] using (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ))).mul_isLittleO
    (isLittleO_one_of_tendsto_zero' tendsto_sqrt_Ioi_zero')

private theorem gradient_perturbedLoss' {Z : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [CompleteSpace Z] {g h : Z → ℝ}
    (hg : Differentiable ℝ g) (hh : Differentiable ℝ h) (ε : ℝ) (z : Z) :
    gradient (perturbedLoss g h ε) z = gradient g z + ε • gradient h z := by
  rw [show perturbedLoss g h ε = g + ε • h from funext fun w ↦ by simp [perturbedLoss_apply],
    TauCeti.gradient_add (hg z) ((hh z).const_smul ε), TauCeti.gradient_const_smul]; simp

private theorem tendsto_multiscaleApprox2 {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (z₀ z₁ z₂ : ℕ → ℝ → ℝ → Z) (t₁ : ℕ) (t₂ t₃ : ℝ) :
    Tendsto (fun ε : ℝ ↦ multiscaleApprox2 z₀ z₁ z₂ ε t₁ t₂ t₃)
      (𝓝[>] (0 : ℝ)) (𝓝 (z₀ t₁ t₂ t₃)) := by
  simpa [multiscaleApprox2_apply] using
    (tendsto_const_nhds.add (tendsto_sqrt_Ioi_zero'.smul_const (z₁ t₁ t₂ t₃))).add
      ((tendsto_id.mono_left nhdsWithin_le_nhds).smul_const (z₂ t₁ t₂ t₃))

private theorem tendsto_multiscaleApprox3 {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (z₀ z₁ z₂ z₃ : ℕ → ℝ → ℝ → Z) (t₁ : ℕ) (t₂ t₃ : ℝ) :
    Tendsto (fun ε : ℝ ↦ multiscaleApprox3 z₀ z₁ z₂ z₃ ε t₁ t₂ t₃)
      (𝓝[>] (0 : ℝ)) (𝓝 (z₀ t₁ t₂ t₃)) := by
  have h3 : Tendsto (fun ε : ℝ ↦ (ε * Real.sqrt ε) • z₃ t₁ t₂ t₃) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds).mul
      tendsto_sqrt_Ioi_zero').smul_const (z₃ t₁ t₂ t₃)
  simpa [multiscaleApprox3_apply] using (tendsto_multiscaleApprox2 z₀ z₁ z₂ t₁ t₂ t₃).add h3

/-- Coercion from a third-order ($o(\varepsilon^{3/2})$) multiscale expansion to a second-order
($o(\varepsilon)$) multiscale expansion whenever `g` is $C^2$ and `h` is $C^1$. -/
theorem IsMultiscaleExpansion3.toIsMultiscaleExpansion2 {Z : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [CompleteSpace Z] {g h : Z → ℝ} {η : ℝ}
    {z₀ z₁ z₂ z₃ : ℕ → ℝ → ℝ → Z} (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 1 h)
    (he : IsMultiscaleExpansion3 g h η z₀ z₁ z₂ z₃) :
    IsMultiscaleExpansion2 g h η z₀ z₁ z₂ where
  contDiff_z₀ := fun t₁ ↦ (he.contDiff_z₀ t₁).of_le (by norm_num)
  contDiff_z₁ := fun t₁ ↦ (he.contDiff_z₁ t₁).of_le (by norm_num)
  continuous_z₂ := fun t₁ ↦ (he.contDiff_z₂ t₁).continuous
  isBounded_t₁_z₁ := he.isBounded_t₁_z₁
  isBounded_t₁_z₂ := he.isBounded_t₁_z₂
  isBounded_t₂_z₁ := he.isBounded_t₂_z₁
  residual_isLittleO := by
    intro t₁ t₂ t₃
    let a₂ : ℝ → Z := fun ε ↦ multiscaleApprox2 z₀ z₁ z₂ ε t₁ t₂ t₃
    let a₃ : ℝ → Z := fun ε ↦ multiscaleApprox3 z₀ z₁ z₂ z₃ ε t₁ t₂ t₃
    let b₂ : ℝ → Z := fun ε ↦ multiscaleApprox2 z₀ z₁ z₂ ε (t₁ + 1) (t₂ + Real.sqrt ε) (t₃ + ε)
    let b₃ : ℝ → Z :=
      fun ε ↦ multiscaleApprox3 z₀ z₁ z₂ z₃ ε (t₁ + 1) (t₂ + Real.sqrt ε) (t₃ + ε)
    have hres3 := (he.residual_isLittleO t₁ t₂ t₃).trans isLittleO_mul_sqrt_id_Ioi
    have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hb_diff : (fun ε ↦ b₃ ε - b₂ ε) =o[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) := by
      have ht2_lim : Tendsto (fun ε : ℝ ↦ t₂ + Real.sqrt ε) (𝓝[>] (0 : ℝ)) (𝓝 t₂) := by
        simpa using tendsto_const_nhds.add tendsto_sqrt_Ioi_zero'
      have ht3_lim : Tendsto (fun ε : ℝ ↦ t₃ + ε) (𝓝[>] (0 : ℝ)) (𝓝 t₃) := by
        simpa using tendsto_const_nhds.add hid
      have hz₃_lim : Tendsto (fun ε : ℝ ↦ z₃ (t₁ + 1) (t₂ + Real.sqrt ε) (t₃ + ε))
          (𝓝[>] (0 : ℝ)) (𝓝 (z₃ (t₁ + 1) t₂ t₃)) :=
        (he.continuous_z₃ (t₁ + 1)).continuousAt.tendsto.comp (ht2_lim.prodMk_nhds ht3_lim)
      simpa [b₃, b₂, multiscaleApprox3_apply] using
        isLittleO_mul_sqrt_id_Ioi.smul_isBigO (hz₃_lim.isBigO_one ℝ)
    have ha_diff : (fun ε ↦ a₃ ε - a₂ ε) =o[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) := by
      simpa [a₃, a₂, multiscaleApprox3_apply] using isLittleO_mul_sqrt_id_Ioi.smul_isBigO
        ((tendsto_const_nhds (x := z₃ t₁ t₂ t₃)).isBigO_one ℝ)
    have hg_diff : (fun ε ↦ gradient g (a₃ ε) - gradient g (a₂ ε))
        =o[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) := by
      let w₀ := z₀ t₁ t₂ t₃; let L := fderiv ℝ (gradient g) w₀
      have hstrict : HasStrictFDerivAt (gradient g) L w₀ :=
        (hg.gradient_right (m := 1) (by norm_num)).hasStrictFDerivAt one_ne_zero
      have hp_lim : Tendsto (fun ε : ℝ ↦ (a₃ ε, a₂ ε)) (𝓝[>] (0 : ℝ)) (𝓝 (w₀, w₀)) :=
        (tendsto_multiscaleApprox3 z₀ z₁ z₂ z₃ t₁ t₂ t₃).prodMk_nhds
          (tendsto_multiscaleApprox2 z₀ z₁ z₂ t₁ t₂ t₃)
      have ho1 : (fun ε ↦ gradient g (a₃ ε) - gradient g (a₂ ε) - L (a₃ ε - a₂ ε))
          =o[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) := (hstrict.isLittleO.comp_tendsto hp_lim).trans ha_diff
      simpa using ho1.add ((L.isBigO_comp _ _).trans_isLittleO ha_diff)
    have hh_diff : (fun ε ↦ ε • (gradient h (a₃ ε) - gradient h (a₂ ε)))
        =o[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) := by
      have hcont := (hh.continuous_gradient one_ne_zero).continuousAt (x := z₀ t₁ t₂ t₃)
      have h3 : Tendsto (fun ε ↦ gradient h (a₃ ε)) (𝓝[>] (0 : ℝ))
          (𝓝 (gradient h (z₀ t₁ t₂ t₃))) :=
        hcont.tendsto.comp (tendsto_multiscaleApprox3 z₀ z₁ z₂ z₃ t₁ t₂ t₃)
      have h2 : Tendsto (fun ε ↦ gradient h (a₂ ε)) (𝓝[>] (0 : ℝ))
          (𝓝 (gradient h (z₀ t₁ t₂ t₃))) :=
        hcont.tendsto.comp (tendsto_multiscaleApprox2 z₀ z₁ z₂ t₁ t₂ t₃)
      have hlim : Tendsto (fun ε ↦ gradient h (a₃ ε) - gradient h (a₂ ε)) (𝓝[>] (0 : ℝ))
          (𝓝 0) := by simpa only [sub_self] using h3.sub h2
      simpa using (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ))).smul_isLittleO
        (isLittleO_one_of_tendsto_zero' hlim)
    have hgrad_diff : (fun ε ↦ -η • gradient (perturbedLoss g h ε) (a₃ ε) -
        (-η • gradient (perturbedLoss g h ε) (a₂ ε))) =o[𝓝[>] (0 : ℝ)] (fun ε ↦ ε) :=
      ((hg_diff.add hh_diff).const_smul_left (-η)).congr' (Eventually.of_forall fun ε ↦ by
        simp only [Pi.smul_apply, gradient_perturbedLoss' (hg.differentiable (by norm_num))
          (hh.differentiable one_ne_zero)]; module) EventuallyEq.rfl
    refine (((hres3.sub hb_diff).add ha_diff).add hgrad_diff).congr' ?_ EventuallyEq.rfl
    filter_upwards with ε; abel

/-! ### 2. Order-$\varepsilon^{3/2}$ RHS Taylor Expansion and Coordinate Equations -/

/-- Exact order-$\varepsilon^{3/2}$ RHS expansion (`notes.tex:635-638`) for
`perturbedLoss (minimalG ζ) minimalH ε` along $x_0 \equiv 0$. -/
theorem rhs_minimal_multiscaleApprox3_isLittleO (ζ η : ℝ)
    {z₀ z₁ z₂ z₃ : ℕ → ℝ → ℝ → ValleySpace ℝ ℝ} {t₁ : ℕ} {t₂ t₃ : ℝ}
    (hx₀ : valleyX (z₀ t₁ t₂ t₃) = 0) :
    (fun ε : ℝ ↦
      (-η • gradient (perturbedLoss (minimalG ζ) minimalH ε)
        (multiscaleApprox3 z₀ z₁ z₂ z₃ ε t₁ t₂ t₃)) -
      (Real.sqrt ε • valleyPoint (-η * valleyY (z₀ t₁ t₂ t₃) * valleyX (z₁ t₁ t₂ t₃)) 0 +
        ε • valleyPoint
          (-η * (valleyY (z₀ t₁ t₂ t₃) * valleyX (z₂ t₁ t₂ t₃) +
            (3 / 2 : ℝ) * ζ * valleyX (z₁ t₁ t₂ t₃) ^ 2 +
            valleyX (z₁ t₁ t₂ t₃) * valleyY (z₁ t₁ t₂ t₃) - 1))
          (-η * (valleyX (z₁ t₁ t₂ t₃) ^ 2 / 2 - 1)) +
        (ε * Real.sqrt ε) • valleyPoint
          (-η * (valleyY (z₀ t₁ t₂ t₃) * valleyX (z₃ t₁ t₂ t₃) +
            3 * ζ * valleyX (z₁ t₁ t₂ t₃) * valleyX (z₂ t₁ t₂ t₃) +
            valleyX (z₁ t₁ t₂ t₃) * valleyY (z₂ t₁ t₂ t₃) +
            valleyX (z₂ t₁ t₂ t₃) * valleyY (z₁ t₁ t₂ t₃)))
          (-η * (valleyX (z₁ t₁ t₂ t₃) * valleyX (z₂ t₁ t₂ t₃)))))
      =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε * Real.sqrt ε) := by
  set x₁ := valleyX (z₁ t₁ t₂ t₃); set x₂ := valleyX (z₂ t₁ t₂ t₃)
  set x₃ := valleyX (z₃ t₁ t₂ t₃); set y₀ := valleyY (z₀ t₁ t₂ t₃)
  set y₁ := valleyY (z₁ t₁ t₂ t₃); set y₂ := valleyY (z₂ t₁ t₂ t₃)
  set y₃ := valleyY (z₃ t₁ t₂ t₃)
  let c₄ : ValleySpace ℝ ℝ := valleyPoint
    (-η * (y₁ * x₃ + y₂ * x₂ + y₃ * x₁ + (3 / 2 : ℝ) * ζ * (x₂ ^ 2 + 2 * x₁ * x₃)))
    (-η * ((x₂ ^ 2 + 2 * x₁ * x₃) / 2))
  let c₅ : ValleySpace ℝ ℝ := valleyPoint
    (-η * (y₂ * x₃ + y₃ * x₂ + 3 * ζ * x₂ * x₃)) (-η * (x₂ * x₃))
  let c₆ : ValleySpace ℝ ℝ := valleyPoint
    (-η * (y₃ * x₃ + (3 / 2 : ℝ) * ζ * x₃ ^ 2)) (-η * (x₃ ^ 2 / 2))
  have hrem_smul : ∀ (g : ℝ → ℝ) (v : ValleySpace ℝ ℝ), Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0) →
      (fun ε : ℝ ↦ (ε * Real.sqrt ε * g ε) • v) =o[𝓝[>] (0 : ℝ)]
        (fun ε ↦ ε * Real.sqrt ε) := fun g v hg ↦ by
    have ho : (fun ε : ℝ ↦ g ε • v) =o[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
      isLittleO_one_of_tendsto_zero' (by simpa using hg.smul_const v)
    simpa [smul_smul] using
      (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε * Real.sqrt ε) (𝓝[>] (0 : ℝ))).smul_isLittleO ho
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hc₄ : (fun ε : ℝ ↦ (ε ^ 2) • c₄) =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε * Real.sqrt ε) :=
    (hrem_smul Real.sqrt c₄ tendsto_sqrt_Ioi_zero').congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [mul_assoc, Real.mul_self_sqrt hε.le, sq]) EventuallyEq.rfl
  have hc₅ : (fun ε : ℝ ↦ (ε ^ 2 * Real.sqrt ε) • c₅)
      =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε * Real.sqrt ε) :=
    (hrem_smul (fun ε ↦ ε) c₅ hid).congr' (by filter_upwards with ε; ring_nf) EventuallyEq.rfl
  have hc₆ : (fun ε : ℝ ↦ (ε ^ 3) • c₆) =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε * Real.sqrt ε) :=
    (hrem_smul (fun ε ↦ ε * Real.sqrt ε) c₆
      (by simpa using hid.mul tendsto_sqrt_Ioi_zero')).congr' (by
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        congr 1; linear_combination ε ^ 2 * Real.mul_self_sqrt hε.le) EventuallyEq.rfl
  refine ((hc₄.add hc₅).add hc₆).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  set z := multiscaleApprox3 z₀ z₁ z₂ z₃ ε t₁ t₂ t₃
  have hz_eq : z = valleyPoint
      (Real.sqrt ε * x₁ + ε * x₂ + (ε * Real.sqrt ε) * x₃)
      (y₀ + Real.sqrt ε * y₁ + ε * y₂ + (ε * Real.sqrt ε) * y₃) := by
    dsimp only [z]; rw [multiscaleApprox3_apply, multiscaleApprox2_apply]
    apply ValleySpace.ext <;> simp [x₁, x₂, x₃, y₀, y₁, y₂, y₃, hx₀, smul_eq_mul]
  rw [gradient_perturbedLoss' ((contDiff_minimalG ζ 1).differentiable one_ne_zero)
    ((contDiff_minimalH 1).differentiable one_ne_zero), hz_eq,
    gradient_minimalG_valleyPoint, gradient_minimalH]
  have hsq2 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
  have hpow : (Real.sqrt ε * x₁ + ε * x₂ + ε * Real.sqrt ε * x₃) ^ 2 =
      ε * x₁ ^ 2 + 2 * (ε * Real.sqrt ε) * x₁ * x₂ + ε ^ 2 * (x₂ ^ 2 + 2 * x₁ * x₃) +
        2 * (ε ^ 2 * Real.sqrt ε) * x₂ * x₃ + ε ^ 3 * x₃ ^ 2 := by
    linear_combination (x₁ ^ 2 + 2 * ε * x₁ * x₃ + ε ^ 2 * x₃ ^ 2) * hsq2
  apply ValleySpace.ext <;>
    simp only [valleyX_sub, valleyY_sub, valleyX_add, valleyY_add, valleyX_smul, valleyY_smul,
      valleyX_valleyPoint, valleyY_valleyPoint, smul_eq_mul, c₄, c₅, c₆]
  · have hprod : (y₀ + Real.sqrt ε * y₁ + ε * y₂ + ε * Real.sqrt ε * y₃) *
          (Real.sqrt ε * x₁ + ε * x₂ + ε * Real.sqrt ε * x₃) =
        Real.sqrt ε * (y₀ * x₁) + ε * (y₀ * x₂ + x₁ * y₁) +
          (ε * Real.sqrt ε) * (y₀ * x₃ + x₁ * y₂ + x₂ * y₁) +
          ε ^ 2 * (y₁ * x₃ + y₂ * x₂ + y₃ * x₁) +
          (ε ^ 2 * Real.sqrt ε) * (y₂ * x₃ + y₃ * x₂) + ε ^ 3 * (y₃ * x₃) := by
      linear_combination (x₁ * y₁ + ε * (y₁ * x₃ + y₃ * x₁) + ε ^ 2 * y₃ * x₃) * hsq2
    simp only [x₁, x₂, x₃, y₀, y₁, y₂, y₃]; rw [hpow, hprod]; ring
  · simp only [x₁, x₂, x₃]; rw [hpow]; ring

/-- Order-$\varepsilon^{3/2}$ vector difference equation (`notes.tex:662-665, 685-687`) for a
third-order multiscale expansion of `minimalG ζ, minimalH` with $x_0 \equiv 0$. -/
theorem IsMultiscaleExpansion3.minimal_order_three_eq {ζ η : ℝ}
    {z₀ z₁ z₂ z₃ : ℕ → ℝ → ℝ → ValleySpace ℝ ℝ}
    (he3 : IsMultiscaleExpansion3 (minimalG ζ) minimalH η z₀ z₁ z₂ z₃)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0) (t₁ : ℕ) (t₂ t₃ : ℝ) :
    discreteDiff (fun k ↦ z₃ k t₂ t₃) t₁ +
      partialT2 (z₂ t₁) t₂ t₃ +
      partialT2 (fun u v ↦ discreteDiff (fun k ↦ z₂ k u v) t₁) t₂ t₃ +
      partialT3 (z₁ t₁) t₂ t₃ + (2⁻¹ : ℝ) • partialT2 (partialT2 (z₁ t₁)) t₂ t₃ +
      partialT3 (fun u v ↦ discreteDiff (fun k ↦ z₁ k u v) t₁) t₂ t₃ +
      (2⁻¹ : ℝ) •
        partialT2 (partialT2 (fun u v ↦ discreteDiff (fun k ↦ z₁ k u v) t₁)) t₂ t₃ =
    valleyPoint
      (-η * (valleyY (z₀ 0 0 t₃) * valleyX (z₃ t₁ t₂ t₃) +
        3 * ζ * valleyX (z₁ t₁ t₂ t₃) * valleyX (z₂ t₁ t₂ t₃) +
        valleyX (z₁ t₁ t₂ t₃) * valleyY (z₂ t₁ t₂ t₃) +
        valleyX (z₂ t₁ t₂ t₃) * valleyY (z₁ t₁ t₂ t₃)))
      (-η * (valleyX (z₁ t₁ t₂ t₃) * valleyX (z₂ t₁ t₂ t₃))) := by
  have he2 := he3.toIsMultiscaleExpansion2 (contDiff_minimalG ζ 2) (contDiff_minimalH 1)
  have hz₀_eq : ∀ k u v, z₀ k u v = valleyPoint 0 (valleyY (z₀ 0 0 v)) := fun k u v ↦
    ValleySpace.ext (by simp [hx₀]) (by simp [minimal_valleyY_z₀_eq he2 hx₀ k u v])
  have hdz₀ : ∀ u v, discreteDiff (fun k ↦ z₀ k u v) t₁ = 0 := fun u v ↦ by
    rw [discreteDiff_apply, hz₀_eq (t₁ + 1) u v, hz₀_eq t₁ u v, sub_self]
  have hp2_p3_z₀ : partialT2 (partialT3 (z₀ t₁)) t₂ t₃ = 0 := by
    simp_rw [partialT2_def, partialT3_def, hz₀_eq t₁]; exact deriv_const _ _
  have hp222_z₀ : partialT2 (partialT2 (partialT2 (z₀ t₁))) t₂ t₃ = 0 := by
    simp_rw [partialT2_def, hz₀_eq t₁]; simp only [deriv_const]
  have hp2_p3_dz₀ : partialT2 (partialT3
      (fun u v ↦ discreteDiff (fun k ↦ z₀ k u v) t₁)) t₂ t₃ = 0 := by
    simp_rw [partialT2_def, partialT3_def, hdz₀, deriv_const]
  have hp222_dz₀ : partialT2 (partialT2 (partialT2
      (fun u v ↦ discreteDiff (fun k ↦ z₀ k u v) t₁))) t₂ t₃ = 0 := by
    simp_rw [partialT2_def, hdz₀, deriv_const]
  have hlhs := lhs_multiscaleApprox3_isLittleO he3.contDiff_z₀ he3.contDiff_z₁ he3.contDiff_z₂
    he3.continuous_z₃ t₁ t₂ t₃
  have hrhs := rhs_minimal_multiscaleApprox3_isLittleO ζ η (z₀ := z₀) (z₁ := z₁) (z₂ := z₂)
    (z₃ := z₃) (t₁ := t₁) (t₂ := t₂) (t₃ := t₃) (hx₀ t₁ t₂ t₃)
  let c₀ := discreteDiff (fun k ↦ z₀ k t₂ t₃) t₁
  let c₁ := discreteDiff (fun k ↦ z₁ k t₂ t₃) t₁ + partialT2 (z₀ t₁) t₂ t₃ +
    partialT2 (fun u v ↦ discreteDiff (fun k ↦ z₀ k u v) t₁) t₂ t₃ -
    valleyPoint (-η * valleyY (z₀ t₁ t₂ t₃) * valleyX (z₁ t₁ t₂ t₃)) 0
  let c₂ := discreteDiff (fun k ↦ z₂ k t₂ t₃) t₁ + partialT2 (z₁ t₁) t₂ t₃ +
    partialT2 (fun u v ↦ discreteDiff (fun k ↦ z₁ k u v) t₁) t₂ t₃ + partialT3 (z₀ t₁) t₂ t₃ +
    (2⁻¹ : ℝ) • partialT2 (partialT2 (z₀ t₁)) t₂ t₃ +
    partialT3 (fun u v ↦ discreteDiff (fun k ↦ z₀ k u v) t₁) t₂ t₃ +
    (2⁻¹ : ℝ) • partialT2 (partialT2 (fun u v ↦ discreteDiff (fun k ↦ z₀ k u v) t₁)) t₂ t₃ -
    valleyPoint (-η * (valleyY (z₀ t₁ t₂ t₃) * valleyX (z₂ t₁ t₂ t₃) +
      (3 / 2 : ℝ) * ζ * valleyX (z₁ t₁ t₂ t₃) ^ 2 +
      valleyX (z₁ t₁ t₂ t₃) * valleyY (z₁ t₁ t₂ t₃) - 1))
      (-η * (valleyX (z₁ t₁ t₂ t₃) ^ 2 / 2 - 1))
  let c₃ := (discreteDiff (fun k ↦ z₃ k t₂ t₃) t₁ + partialT2 (z₂ t₁) t₂ t₃ +
    partialT2 (fun u v ↦ discreteDiff (fun k ↦ z₂ k u v) t₁) t₂ t₃ + partialT3 (z₁ t₁) t₂ t₃ +
    (2⁻¹ : ℝ) • partialT2 (partialT2 (z₁ t₁)) t₂ t₃ +
    partialT3 (fun u v ↦ discreteDiff (fun k ↦ z₁ k u v) t₁) t₂ t₃ +
    (2⁻¹ : ℝ) • partialT2 (partialT2 (fun u v ↦ discreteDiff (fun k ↦ z₁ k u v) t₁)) t₂ t₃ +
    partialT2 (partialT3 (z₀ t₁)) t₂ t₃ +
    (6⁻¹ : ℝ) • partialT2 (partialT2 (partialT2 (z₀ t₁))) t₂ t₃ +
    partialT2 (partialT3 (fun u v ↦ discreteDiff (fun k ↦ z₀ k u v) t₁)) t₂ t₃ + (6⁻¹ : ℝ) •
    partialT2 (partialT2 (partialT2 (fun u v ↦ discreteDiff (fun k ↦ z₀ k u v) t₁))) t₂ t₃) -
    valleyPoint (-η * (valleyY (z₀ t₁ t₂ t₃) * valleyX (z₃ t₁ t₂ t₃) +
      3 * ζ * valleyX (z₁ t₁ t₂ t₃) * valleyX (z₂ t₁ t₂ t₃) +
      valleyX (z₁ t₁ t₂ t₃) * valleyY (z₂ t₁ t₂ t₃) +
      valleyX (z₂ t₁ t₂ t₃) * valleyY (z₁ t₁ t₂ t₃)))
      (-η * (valleyX (z₁ t₁ t₂ t₃) * valleyX (z₂ t₁ t₂ t₃)))
  have hdiff : (fun ε : ℝ ↦ c₀ + Real.sqrt ε • c₁ + ε • c₂ + (ε * Real.sqrt ε) • c₃)
      =o[𝓝[>] (0 : ℝ)] (fun ε ↦ ε * Real.sqrt ε) :=
    (((he3.residual_isLittleO t₁ t₂ t₃).sub hlhs).add hrhs).congr'
      (Eventually.of_forall fun ε ↦ by simp only [c₀, c₁, c₂, c₃, smul_sub]; abel)
      EventuallyEq.rfl
  obtain ⟨_, _, _, h3⟩ := extract_orders_3 hdiff
  dsimp only [c₃] at h3
  rw [hp2_p3_z₀, hp222_z₀, hp2_p3_dz₀, hp222_dz₀, smul_zero, add_zero, add_zero, add_zero,
    add_zero, minimal_valleyY_z₀_eq he2 hx₀ t₁ t₂ t₃] at h3
  exact sub_eq_zero.mp h3

/-! ### 3. Order-$\varepsilon$ Profile of $(x_2, y_2)$ at the Edge of Stability -/

private theorem clm_partialT2_slice {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (w : ℝ → ℝ → E) {t₂ t₃ : ℝ}
    (hw : DifferentiableAt ℝ (fun s ↦ w s t₃) t₂) :
    L (partialT2 w t₂ t₃) = partialT2 (fun u v ↦ L (w u v)) t₂ t₃ := by
  rw [partialT2_def, partialT2_def]
  exact ((L.hasFDerivAt (x := w t₂ t₃)).comp_hasDerivAt t₂ hw.hasDerivAt).deriv.symm

private theorem clm_partialT3_slice {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (w : ℝ → ℝ → E) {t₂ t₃ : ℝ}
    (hw : DifferentiableAt ℝ (fun s ↦ w t₂ s) t₃) :
    L (partialT3 w t₂ t₃) = partialT3 (fun u v ↦ L (w u v)) t₂ t₃ := by
  rw [partialT3_def, partialT3_def]
  exact ((L.hasFDerivAt (x := w t₂ t₃)).comp_hasDerivAt t₃ hw.hasDerivAt).deriv.symm

private theorem valleyX_partialT2 (w : ℝ → ℝ → ValleySpace ℝ ℝ) {t₂ t₃ : ℝ}
    (hw : DifferentiableAt ℝ (fun s ↦ w s t₃) t₂) :
    valleyX (partialT2 w t₂ t₃) = partialT2 (fun u v ↦ valleyX (w u v)) t₂ t₃ := by
  simpa only [valleyFst_apply] using clm_partialT2_slice (valleyFst ℝ ℝ) w hw

private theorem valleyY_partialT2 (w : ℝ → ℝ → ValleySpace ℝ ℝ) {t₂ t₃ : ℝ}
    (hw : DifferentiableAt ℝ (fun s ↦ w s t₃) t₂) :
    valleyY (partialT2 w t₂ t₃) = partialT2 (fun u v ↦ valleyY (w u v)) t₂ t₃ := by
  simpa only [valleySnd_apply] using clm_partialT2_slice (valleySnd ℝ ℝ) w hw

private theorem valleyX_partialT3 (w : ℝ → ℝ → ValleySpace ℝ ℝ) {t₂ t₃ : ℝ}
    (hw : DifferentiableAt ℝ (fun s ↦ w t₂ s) t₃) :
    valleyX (partialT3 w t₂ t₃) = partialT3 (fun u v ↦ valleyX (w u v)) t₂ t₃ := by
  simpa only [valleyFst_apply] using clm_partialT3_slice (valleyFst ℝ ℝ) w hw

private theorem valleyY_partialT3 (w : ℝ → ℝ → ValleySpace ℝ ℝ) {t₂ t₃ : ℝ}
    (hw : DifferentiableAt ℝ (fun s ↦ w t₂ s) t₃) :
    valleyY (partialT3 w t₂ t₃) = partialT3 (fun u v ↦ valleyY (w u v)) t₂ t₃ := by
  simpa only [valleySnd_apply] using clm_partialT3_slice (valleySnd ℝ ℝ) w hw

private theorem contDiff_valleyX_comp {n : WithTop ℕ∞} {w : ℝ → ℝ → ValleySpace ℝ ℝ}
    (hw : ContDiff ℝ n (fun p : ℝ × ℝ ↦ w p.1 p.2)) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ valleyX (w p.1 p.2)) := by
  simpa only [Function.comp_def, valleyFst_apply] using (valleyFst ℝ ℝ).contDiff.comp hw

private theorem contDiff_valleyY_comp {n : WithTop ℕ∞} {w : ℝ → ℝ → ValleySpace ℝ ℝ}
    (hw : ContDiff ℝ n (fun p : ℝ × ℝ ↦ w p.1 p.2)) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ valleyY (w p.1 p.2)) := by
  simpa only [Function.comp_def, valleySnd_apply] using (valleySnd ℝ ℝ).contDiff.comp hw

private theorem diff_slice_t₂_of_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} (hn : 1 ≤ n) {w : ℝ → ℝ → E}
    (hw : ContDiff ℝ n (fun p : ℝ × ℝ ↦ w p.1 p.2)) (t₃ : ℝ) :
    Differentiable ℝ (fun s ↦ w s t₃) :=
  ((hw.of_le hn).comp (contDiff_id.prodMk (contDiff_const (c := t₃)))).differentiable one_ne_zero

private theorem diff_slice_t₃_of_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} (hn : 1 ≤ n) {w : ℝ → ℝ → E}
    (hw : ContDiff ℝ n (fun p : ℝ × ℝ ↦ w p.1 p.2)) (t₂ : ℝ) :
    Differentiable ℝ (fun s ↦ w t₂ s) :=
  ((hw.of_le hn).comp ((contDiff_const (c := t₂)).prodMk contDiff_id)).differentiable one_ne_zero

private theorem diff_partialT2_slice_t₂_of_contDiff2 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {w : ℝ → ℝ → E}
    (hw : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ w p.1 p.2)) (t₃ : ℝ) :
    Differentiable ℝ (fun s ↦ partialT2 w s t₃) := by
  have h1 : ContDiff ℝ 2 (fun s : ℝ ↦ w s t₃) :=
    hw.comp (contDiff_id.prodMk (contDiff_const (c := t₃)))
  have hd : ContDiff ℝ 1 (fun s : ℝ ↦ deriv (fun u ↦ w u t₃) s) := by
    rw [show (fun s : ℝ ↦ deriv (fun u ↦ w u t₃) s) =
        (ContinuousLinearMap.apply ℝ E (1 : ℝ)) ∘ fderiv ℝ (fun u ↦ w u t₃) from rfl]
    exact (ContinuousLinearMap.apply ℝ E (1 : ℝ)).contDiff.comp (h1.fderiv_right (m := 1) le_rfl)
  simpa only [partialT2_def] using hd.differentiable one_ne_zero

private theorem isBounded_valleyX_comp {α : Type*} {f : α → ValleySpace ℝ ℝ}
    (h : Bornology.IsBounded (Set.range f)) :
    Bornology.IsBounded (Set.range fun a ↦ valleyX (f a)) := by
  rw [show (Set.range fun a ↦ valleyX (f a)) = valleyFst ℝ ℝ '' Set.range f from by
    ext x; simp [valleyFst_apply]]
  exact (valleyFst ℝ ℝ).lipschitzWith.isBounded_image h

private theorem isBounded_valleyY_comp {α : Type*} {f : α → ValleySpace ℝ ℝ}
    (h : Bornology.IsBounded (Set.range f)) :
    Bornology.IsBounded (Set.range fun a ↦ valleyY (f a)) := by
  rw [show (Set.range fun a ↦ valleyY (f a)) = valleySnd ℝ ℝ '' Set.range f from by
    ext x; simp [valleySnd_apply]]
  exact (valleySnd ℝ ℝ).lipschitzWith.isBounded_image h

private theorem minimal_order_one_simplified' {ζ η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace ℝ ℝ}
    (he : IsMultiscaleExpansion2 (minimalG ζ) minimalH η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0) (t₁ : ℕ) (t₂ t₃ : ℝ) :
    discreteDiff (fun k ↦ z₂ k t₂ t₃) t₁ + partialT2 (z₁ t₁) t₂ t₃ +
        partialT2 (fun u v ↦ discreteDiff (fun k ↦ z₁ k u v) t₁) t₂ t₃ +
        partialT3 (z₀ t₁) t₂ t₃ =
      -η • (valleyPoint (valleyY (z₀ 0 0 t₃) * valleyX (z₂ t₁ t₂ t₃)) 0 +
        valleyPoint ((3 / 2 : ℝ) * ζ * valleyX (z₁ t₁ t₂ t₃) ^ 2 +
            valleyX (z₁ t₁ t₂ t₃) * valleyY (z₁ 0 t₂ t₃)) (valleyX (z₁ t₁ t₂ t₃) ^ 2 / 2) +
        valleyPoint (-1) (-1)) := by
  have hz₀_eq : ∀ k u v, z₀ k u v = valleyPoint 0 (valleyY (z₀ 0 0 v)) := fun k u v ↦
    ValleySpace.ext (by simp [hx₀]) (by simp [minimal_valleyY_z₀_eq he hx₀ k u v])
  have hdz₀ : ∀ u v, discreteDiff (fun k ↦ z₀ k u v) t₁ = 0 := fun u v ↦ by
    rw [discreteDiff_apply, hz₀_eq (t₁ + 1) u v, hz₀_eq t₁ u v, sub_self]
  have hp22_z₀ : partialT2 (partialT2 (z₀ t₁)) t₂ t₃ = 0 := by
    simp_rw [partialT2_def, hz₀_eq t₁]; simp only [deriv_const]
  have hp3_d0 : partialT3 (fun u v ↦ discreteDiff (fun k ↦ z₀ k u v) t₁) t₂ t₃ = 0 := by
    simp_rw [partialT3_def, hdz₀, deriv_const]
  have hp22_d0 :
      partialT2 (partialT2 (fun a b ↦ discreteDiff (fun k ↦ z₀ k a b) t₁)) t₂ t₃ = 0 := by
    simp_rw [partialT2_def, hdz₀, deriv_const]
  have hone := he.order_one (contDiff_minimalG ζ 3) (contDiff_minimalH 1) t₁ t₂ t₃
  simp only [hp22_z₀, hp3_d0, hp22_d0, smul_zero, add_zero] at hone
  rwa [hz₀_eq t₁ t₂ t₃, fderiv_gradient_minimalG_valleyPoint_zero,
    fderiv2_gradient_minimalG_valleyPoint_zero, gradient_minimalH,
    minimal_valleyY_z₁_eq he hx₀ t₁ t₂ t₃] at hone

private theorem neg_one_pow_sq (k : ℕ) : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

private theorem partialT2_slice_eq_mul {f g : ℝ → ℝ → ℝ} {t₂ t₃ c : ℝ}
    (hg : DifferentiableAt ℝ (fun s ↦ g s t₃) t₂) (heq : ∀ s, f s t₃ = c * g s t₃) :
    partialT2 f t₂ t₃ = c * partialT2 g t₂ t₃ := by
  rw [partialT2_def, show (fun s ↦ f s t₃) = fun s ↦ c * g s t₃ from funext heq, partialT2_def]
  exact (hg.hasDerivAt.const_mul c).deriv

private theorem minimal_eos_core {ζ η : ℝ} (hη : 0 < η)
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace ℝ ℝ}
    (he : IsMultiscaleExpansion2 (minimalG ζ) minimalH η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0) {t₃ : ℝ}
    (hdy₀_zero : deriv (fun s ↦ valleyY (z₀ 0 0 s)) t₃ = 0)
    (heos : η * valleyY (z₀ 0 0 t₃) = 2) :
    let a₁ : ℝ → ℝ → ℝ := fun u v ↦ valleyX (z₁ 0 u v)
    let y₁p : ℝ → ℝ → ℝ := fun u v ↦ valleyY (z₁ 0 u v)
    let y₂p : ℝ → ℝ → ℝ := fun u v ↦ valleyY (z₂ 0 u v)
    let a₂ : ℝ → ℝ → ℝ := fun u v ↦
      valleyX (z₂ 0 u v) + (η / 2) * ((3 / 2 : ℝ) * ζ * a₁ u v ^ 2 - 1)
    valleyY (z₀ 0 0 t₃) = 2 / η ∧
      (∀ (t₁ : ℕ) (t₂ : ℝ), valleyX (z₁ t₁ t₂ t₃) = (-1 : ℝ) ^ t₁ * a₁ t₂ t₃) ∧
      (∀ (t₁ : ℕ) (t₂ : ℝ), valleyY (z₁ t₁ t₂ t₃) = y₁p t₂ t₃) ∧
      (∀ t₂ : ℝ, HasDerivAt (fun s ↦ a₁ s t₃) (η * a₁ t₂ t₃ * y₁p t₂ t₃) t₂) ∧
      (∀ t₂ : ℝ, HasDerivAt (fun s ↦ y₁p s t₃) (η * (1 - a₁ t₂ t₃ ^ 2 / 2)) t₂) ∧
      (∀ (t₁ : ℕ) (t₂ : ℝ), valleyY (z₂ t₁ t₂ t₃) = y₂p t₂ t₃) ∧
      (∀ (t₁ : ℕ) (t₂ : ℝ), valleyX (z₂ t₁ t₂ t₃) =
        -(η / 2) * ((3 / 2 : ℝ) * ζ * a₁ t₂ t₃ ^ 2 - 1) + (-1 : ℝ) ^ t₁ * a₂ t₂ t₃) := by
  intro a₁ y₁p y₂p a₂
  have hy₀_eq : valleyY (z₀ 0 0 t₃) = 2 / η := by field_simp [hη.ne']; linarith
  have hx₁_alt : ∀ (t₁ : ℕ) (t₂ : ℝ), valleyX (z₁ t₁ t₂ t₃) = (-1 : ℝ) ^ t₁ * a₁ t₂ t₃ := by
    intro t₁ t₂; have h := (minimal_order_half_x he hx₀ t₁ t₂ t₃).2; rw [heos] at h
    simpa [a₁] using h.trans (by norm_num)
  have hy₁_eq : ∀ (t₁ : ℕ) (t₂ : ℝ), valleyY (z₁ t₁ t₂ t₃) = y₁p t₂ t₃ :=
    fun t₁ t₂ ↦ minimal_valleyY_z₁_eq he hx₀ t₁ t₂ t₃
  have hd_a₁ : Differentiable ℝ (fun s ↦ a₁ s t₃) :=
    diff_slice_t₂_of_contDiff le_rfl (contDiff_valleyX_comp (he.contDiff_z₁ 0)) t₃
  have hd_y₁p : Differentiable ℝ (fun s ↦ y₁p s t₃) :=
    diff_slice_t₂_of_contDiff le_rfl (contDiff_valleyY_comp (he.contDiff_z₁ 0)) t₃
  have hd_z₁k : ∀ k, Differentiable ℝ (fun s ↦ z₁ k s t₃) :=
    fun k ↦ diff_slice_t₂_of_contDiff le_rfl (he.contDiff_z₁ k) t₃
  have hd_dz₁ : ∀ k t₂, DifferentiableAt ℝ (fun s ↦ discreteDiff (fun m ↦ z₁ m s t₃) k) t₂ :=
    fun k t₂ ↦ by simp_rw [discreteDiff_apply]; exact (hd_z₁k (k + 1) t₂).sub (hd_z₁k k t₂)
  have hsec_x2 : ∀ (t₂ : ℝ) (k : ℕ),
      discreteDiff (fun m ↦ valleyX (z₂ m t₂ t₃)) k + 2 * valleyX (z₂ k t₂ t₃) =
        -η * ((3 / 2 : ℝ) * ζ * a₁ t₂ t₃ ^ 2 - 1) +
          (deriv (fun s ↦ a₁ s t₃) t₂ - η * a₁ t₂ t₃ * y₁p t₂ t₃) * (-1 : ℝ) ^ k := fun t₂ k ↦ by
    have hone := congrArg valleyX (minimal_order_one_simplified' he hx₀ k t₂ t₃)
    simp only [valleyX_add, valleyX_smul, valleyX_partialT2 (z₁ k) (hd_z₁k k t₂),
      valleyX_partialT2 (fun u v ↦ discreteDiff (fun m ↦ z₁ m u v) k) (hd_dz₁ k t₂),
      valleyX_partialT3 (z₀ k) (diff_slice_t₃_of_contDiff one_le_two (he.contDiff_z₀ k) t₂ t₃),
      valleyX_valleyPoint, smul_eq_mul] at hone
    have hp3_x0 : partialT3 (fun u v ↦ valleyX (z₀ k u v)) t₂ t₃ = 0 := by
      simp_rw [partialT3_def, hx₀, deriv_const]
    have hp2_x1 : partialT2 (fun u v ↦ valleyX (z₁ k u v)) t₂ t₃ =
        (-1 : ℝ) ^ k * deriv (fun s ↦ a₁ s t₃) t₂ := by
      rw [partialT2_slice_eq_mul (hd_a₁ t₂) (hx₁_alt k), partialT2_def]
    have hp2_dx1 : partialT2 (fun u v ↦ valleyX (discreteDiff (fun m ↦ z₁ m u v) k)) t₂ t₃ =
        (-2 * (-1 : ℝ) ^ k) * deriv (fun s ↦ a₁ s t₃) t₂ := by
      rw [partialT2_slice_eq_mul (c := -2 * (-1 : ℝ) ^ k) (hd_a₁ t₂) (fun s ↦ by
        simp only [discreteDiff_apply, valleyX_sub, hx₁_alt (k + 1) s, hx₁_alt k s,
          pow_succ]; ring), partialT2_def]
    rw [hp3_x0, add_zero, hp2_x1, hp2_dx1, hx₁_alt k t₂,
      show valleyX (discreteDiff (fun m ↦ z₂ m t₂ t₃) k) =
        discreteDiff (fun m ↦ valleyX (z₂ m t₂ t₃)) k from by simp [discreteDiff_apply]] at hone
    have hηy : -η * (valleyY (z₀ 0 0 t₃) * valleyX (z₂ k t₂ t₃)) = -2 * valleyX (z₂ k t₂ t₃) := by
      rw [← mul_assoc, neg_mul, heos, neg_mul]
    rw [show ((-1 : ℝ) ^ k * a₁ t₂ t₃) ^ 2 = a₁ t₂ t₃ ^ 2 by
        linear_combination a₁ t₂ t₃ ^ 2 * neg_one_pow_sq k, mul_add, mul_add, hηy] at hone
    linarith
  have ha₁_ode : ∀ t₂ : ℝ, HasDerivAt (fun s ↦ a₁ s t₃) (η * a₁ t₂ t₃ * y₁p t₂ t₃) t₂ :=
    fun t₂ ↦ by
      have hbeta := beta_eq_zero_of_isBounded_secular (hsec_x2 t₂)
        (isBounded_valleyX_comp (he.isBounded_t₁_z₂ t₂ t₃))
      exact (hd_a₁ t₂).hasDerivAt.congr_deriv (by linarith)
  have hy_pair : ∀ t₂ : ℝ,
      HasDerivAt (fun s ↦ y₁p s t₃) (η * (1 - a₁ t₂ t₃ ^ 2 / 2)) t₂ ∧
      ∀ t₁ : ℕ, valleyY (z₂ t₁ t₂ t₃) = y₂p t₂ t₃ := fun t₂ ↦ by
    have hconst : ∀ k : ℕ, discreteDiff (fun m ↦ valleyY (z₂ m t₂ t₃)) k =
        -deriv (fun s ↦ y₁p s t₃) t₂ - η * (a₁ t₂ t₃ ^ 2 / 2 - 1) := fun k ↦ by
      have hone := congrArg valleyY (minimal_order_one_simplified' he hx₀ k t₂ t₃)
      simp only [valleyY_add, valleyY_smul, valleyY_partialT2 (z₁ k) (hd_z₁k k t₂),
        valleyY_partialT2 (fun u v ↦ discreteDiff (fun m ↦ z₁ m u v) k) (hd_dz₁ k t₂),
        valleyY_partialT3 (z₀ k) (diff_slice_t₃_of_contDiff one_le_two (he.contDiff_z₀ k) t₂ t₃),
        valleyY_valleyPoint, zero_add, smul_eq_mul] at hone
      have hp2_dy1 :
          partialT2 (fun u v ↦ valleyY (discreteDiff (fun m ↦ z₁ m u v) k)) t₂ t₃ = 0 := by
        simp_rw [partialT2_def, discreteDiff_apply, valleyY_sub, hy₁_eq, sub_self, deriv_const]
      have hp3_y0 : partialT3 (fun u v ↦ valleyY (z₀ k u v)) t₂ t₃ =
          deriv (fun s ↦ valleyY (z₀ 0 0 s)) t₃ := by
        rw [partialT3_def]; simp_rw [minimal_valleyY_z₀_eq he hx₀ k t₂]
      have hp2_y1 : partialT2 (fun u v ↦ valleyY (z₁ k u v)) t₂ t₃ =
          deriv (fun s ↦ y₁p s t₃) t₂ := by rw [partialT2_def]; simp_rw [hy₁_eq k]
      rw [hp2_dy1, add_zero, hp3_y0, hdy₀_zero, hp2_y1, hx₁_alt k t₂,
        show ((-1 : ℝ) ^ k * a₁ t₂ t₃) ^ 2 = a₁ t₂ t₃ ^ 2 by
          linear_combination a₁ t₂ t₃ ^ 2 * neg_one_pow_sq k,
        show valleyY (discreteDiff (fun m ↦ z₂ m t₂ t₃) k) =
          discreteDiff (fun m ↦ valleyY (z₂ m t₂ t₃)) k from by simp [discreteDiff_apply]] at hone
      linarith
    obtain ⟨_, hconstY⟩ := eq_zero_and_const_of_discreteDiff_eq_const_of_isBounded hconst
      (isBounded_valleyY_comp (he.isBounded_t₁_z₂ t₂ t₃))
    exact ⟨(hd_y₁p t₂).hasDerivAt.congr_deriv (by linarith), hconstY⟩
  have hx₂_eq : ∀ (t₁ : ℕ) (t₂ : ℝ), valleyX (z₂ t₁ t₂ t₃) =
      -(η / 2) * ((3 / 2 : ℝ) * ζ * a₁ t₂ t₃ ^ 2 - 1) + (-1 : ℝ) ^ t₁ * a₂ t₂ t₃ := fun t₁ t₂ ↦ by
    have hsec : ∀ k : ℕ, discreteDiff (fun m ↦ valleyX (z₂ m t₂ t₃)) k +
        2 * valleyX (z₂ k t₂ t₃) =
        (-η * ((3 / 2 : ℝ) * ζ * a₁ t₂ t₃ ^ 2 - 1)) + 0 * (-1 : ℝ) ^ k := fun k ↦ by
      have hraw := hsec_x2 t₂ k; rw [(ha₁_ode t₂).deriv, sub_self, zero_mul] at hraw
      simpa using hraw
    obtain ⟨c, hc⟩ := secular_iff.mp hsec
    have hc0 := hc 0; simp only [pow_zero, mul_one, CharP.cast_eq_zero, zero_mul, sub_zero] at hc0
    have hc_eq : c = a₂ t₂ t₃ := by dsimp only [a₂]; linarith
    have hct := hc t₁; rw [hc_eq, zero_mul, zero_mul, sub_zero] at hct; linarith
  exact ⟨hy₀_eq, hx₁_alt, hy₁_eq, ha₁_ode, fun t₂ ↦ (hy_pair t₂).1,
    fun t₁ t₂ ↦ (hy_pair t₂).2 t₁, hx₂_eq⟩

/-- Local neighborhood version of `Result 4.1(ii)` (`minimal_eos`) together with the
order-$\varepsilon$ profiles of $x_2$ and $y_2$ (`notes.tex:666, 684`) at the edge of
stability. -/
theorem minimal_order_one_eos_profile_of_nhds {ζ η : ℝ} (hη : 0 < η)
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace ℝ ℝ}
    (he : IsMultiscaleExpansion2 (minimalG ζ) minimalH η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    {t₃ : ℝ} (heos : ∀ᶠ s₃ in 𝓝 t₃, η * valleyY (z₀ 0 0 s₃) = 2) :
    let a₁ : ℝ → ℝ → ℝ := fun u v ↦ valleyX (z₁ 0 u v)
    let y₁p : ℝ → ℝ → ℝ := fun u v ↦ valleyY (z₁ 0 u v)
    let a₂ : ℝ → ℝ → ℝ := fun u v ↦
      valleyX (z₂ 0 u v) + (η / 2) * ((3 / 2 : ℝ) * ζ * a₁ u v ^ 2 - 1)
    let y₂p : ℝ → ℝ → ℝ := fun u v ↦ valleyY (z₂ 0 u v)
    valleyY (z₀ 0 0 t₃) = 2 / η ∧
      (∀ (t₁ : ℕ) (t₂ : ℝ), valleyX (z₁ t₁ t₂ t₃) = (-1 : ℝ) ^ t₁ * a₁ t₂ t₃) ∧
      (∀ (t₁ : ℕ) (t₂ : ℝ), valleyY (z₁ t₁ t₂ t₃) = y₁p t₂ t₃) ∧
      (∀ t₂ : ℝ, HasDerivAt (fun s ↦ a₁ s t₃) (η * a₁ t₂ t₃ * y₁p t₂ t₃) t₂) ∧
      (∀ t₂ : ℝ, HasDerivAt (fun s ↦ y₁p s t₃) (η * (1 - a₁ t₂ t₃ ^ 2 / 2)) t₂) ∧
      (∀ (t₁ : ℕ) (t₂ : ℝ), valleyY (z₂ t₁ t₂ t₃) = y₂p t₂ t₃) ∧
      (∀ (t₁ : ℕ) (t₂ : ℝ), valleyX (z₂ t₁ t₂ t₃) =
        -(η / 2) * ((3 / 2 : ℝ) * ζ * a₁ t₂ t₃ ^ 2 - 1) + (-1 : ℝ) ^ t₁ * a₂ t₂ t₃) := by
  have hy₀_ev : (fun s ↦ valleyY (z₀ 0 0 s)) =ᶠ[𝓝 t₃] fun _ ↦ 2 / η :=
    heos.mono fun s hs ↦ by field_simp [hη.ne']; linarith
  exact minimal_eos_core hη he hx₀ (by rw [hy₀_ev.deriv_eq, deriv_const]) heos.self_of_nhds

/-- Order-$\varepsilon$ representation of $x_2$ and $y_2$ at the edge of stability
(`notes.tex:666, 684`) under the assumptions of `Result 4.1`. -/
theorem minimal_order_one_eos_profile {ζ η : ℝ} (hη : 0 < η)
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace ℝ ℝ}
    (he : IsMultiscaleExpansion2 (minimalG ζ) minimalH η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (hy₀_le : ∀ s₃, η * valleyY (z₀ 0 0 s₃) ≤ 2)
    {t₃ : ℝ} (heos : η * valleyY (z₀ 0 0 t₃) = 2) :
    let a₁ : ℝ → ℝ → ℝ := fun u v ↦ valleyX (z₁ 0 u v)
    let a₂ : ℝ → ℝ → ℝ := fun u v ↦
      valleyX (z₂ 0 u v) + (η / 2) * ((3 / 2 : ℝ) * ζ * a₁ u v ^ 2 - 1)
    let y₂p : ℝ → ℝ → ℝ := fun u v ↦ valleyY (z₂ 0 u v)
    valleyY (z₀ 0 0 t₃) = 2 / η ∧
      (∀ (t₁ : ℕ) (t₂ : ℝ), valleyY (z₂ t₁ t₂ t₃) = y₂p t₂ t₃) ∧
      (∀ (t₁ : ℕ) (t₂ : ℝ), valleyX (z₂ t₁ t₂ t₃) =
        -(η / 2) * ((3 / 2 : ℝ) * ζ * a₁ t₂ t₃ ^ 2 - 1) + (-1 : ℝ) ^ t₁ * a₂ t₂ t₃) := by
  have hcore := minimal_eos_core hη he hx₀ (minimal_eos hη he hx₀ hy₀_le heos).2.1 heos
  exact ⟨hcore.1, hcore.2.2.2.2.2.1, hcore.2.2.2.2.2.2⟩

/-! ### 4. Order-$\varepsilon^{3/2}$ Secular Equations Eq. (A.1) and Eq. (A.3) -/

private theorem minimal_order_three_eq_clm {ζ η : ℝ}
    {z₀ z₁ z₂ z₃ : ℕ → ℝ → ℝ → ValleySpace ℝ ℝ}
    (he3 : IsMultiscaleExpansion3 (minimalG ζ) minimalH η z₀ z₁ z₂ z₃)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (L : ValleySpace ℝ ℝ →L[ℝ] ℝ) (k : ℕ) (t₂ t₃ : ℝ) :
    discreteDiff (fun m ↦ L (z₃ m t₂ t₃)) k +
      partialT2 (fun u v ↦ L (z₂ k u v)) t₂ t₃ +
      partialT2 (fun u v ↦ L (discreteDiff (fun m ↦ z₂ m u v) k)) t₂ t₃ +
      partialT3 (fun u v ↦ L (z₁ k u v)) t₂ t₃ +
      (2⁻¹ : ℝ) • partialT2 (partialT2 (fun u v ↦ L (z₁ k u v))) t₂ t₃ +
      partialT3 (fun u v ↦ L (discreteDiff (fun m ↦ z₁ m u v) k)) t₂ t₃ +
      (2⁻¹ : ℝ) •
        partialT2 (partialT2 (fun u v ↦ L (discreteDiff (fun m ↦ z₁ m u v) k))) t₂ t₃ =
    L (valleyPoint
      (-η * (valleyY (z₀ 0 0 t₃) * valleyX (z₃ k t₂ t₃) +
        3 * ζ * valleyX (z₁ k t₂ t₃) * valleyX (z₂ k t₂ t₃) +
        valleyX (z₁ k t₂ t₃) * valleyY (z₂ k t₂ t₃) +
        valleyX (z₂ k t₂ t₃) * valleyY (z₁ k t₂ t₃)))
      (-η * (valleyX (z₁ k t₂ t₃) * valleyX (z₂ k t₂ t₃)))) := by
  have hd_z₂k := diff_slice_t₂_of_contDiff le_rfl (he3.contDiff_z₂ k) t₃
  have hd_dz₁ : ∀ u, Differentiable ℝ (fun a ↦ discreteDiff (fun m ↦ z₁ m a u) k) := fun u ↦ by
    simp_rw [discreteDiff_apply]
    exact (diff_slice_t₂_of_contDiff one_le_two (he3.contDiff_z₁ (k + 1)) u).sub
      (diff_slice_t₂_of_contDiff one_le_two (he3.contDiff_z₁ k) u)
  have hd_dz₂ : Differentiable ℝ (fun a ↦ discreteDiff (fun m ↦ z₂ m a t₃) k) := by
    simp_rw [discreteDiff_apply]
    exact (diff_slice_t₂_of_contDiff le_rfl (he3.contDiff_z₂ (k + 1)) t₃).sub hd_z₂k
  have hd_z₁k_t₃ := diff_slice_t₃_of_contDiff one_le_two (he3.contDiff_z₁ k) t₂
  have hd_dz₁_t₃ : Differentiable ℝ (fun s ↦ discreteDiff (fun m ↦ z₁ m t₂ s) k) := by
    simp_rw [discreteDiff_apply]
    exact (diff_slice_t₃_of_contDiff one_le_two (he3.contDiff_z₁ (k + 1)) t₂).sub hd_z₁k_t₃
  have hd_p2dz₁ := diff_partialT2_slice_t₂_of_contDiff2
    (w := fun a b ↦ discreteDiff (fun m ↦ z₁ m a b) k) (by
      simp_rw [discreteDiff_apply]; exact (he3.contDiff_z₁ (k + 1)).sub (he3.contDiff_z₁ k)) t₃
  have h3 := congrArg L (he3.minimal_order_three_eq hx₀ k t₂ t₃)
  simp only [map_add, map_smul, clm_partialT2_slice L (z₂ k) (hd_z₂k t₂),
    clm_partialT2_slice L (fun u v ↦ discreteDiff (fun m ↦ z₂ m u v) k) (hd_dz₂ t₂),
    clm_partialT3_slice L (z₁ k) (hd_z₁k_t₃ t₃),
    clm_partialT3_slice L (fun u v ↦ discreteDiff (fun m ↦ z₁ m u v) k) (hd_dz₁_t₃ t₃),
    clm_partialT2_slice L (partialT2 (z₁ k))
      (diff_partialT2_slice_t₂_of_contDiff2 (he3.contDiff_z₁ k) t₃ t₂),
    clm_partialT2_slice L (partialT2 (fun u v ↦ discreteDiff (fun m ↦ z₁ m u v) k))
      (hd_p2dz₁ t₂)] at h3
  have h_p2_p2z₁ : (fun u v ↦ L (partialT2 (z₁ k) u v)) =
      fun u v ↦ partialT2 (fun a b ↦ L (z₁ k a b)) u v := funext fun u ↦ funext fun v ↦
    clm_partialT2_slice L (z₁ k) (diff_slice_t₂_of_contDiff one_le_two (he3.contDiff_z₁ k) v u)
  have h_p2_p2dz₁ :
      (fun u v ↦ L (partialT2 (fun a b ↦ discreteDiff (fun m ↦ z₁ m a b) k) u v)) =
      fun u v ↦ partialT2 (fun a b ↦ L (discreteDiff (fun m ↦ z₁ m a b) k)) u v :=
    funext fun u ↦ funext fun v ↦
      clm_partialT2_slice L (fun a b ↦ discreteDiff (fun m ↦ z₁ m a b) k) (hd_dz₁ v u)
  rwa [h_p2_p2z₁, h_p2_p2dz₁, show L (discreteDiff (fun m ↦ z₃ m t₂ t₃) k) =
    discreteDiff (fun m ↦ L (z₃ m t₂ t₃)) k from by simp [discreteDiff_apply]] at h3

/-- Order-$\varepsilon^{3/2}$ non-secularity equation Eq. (A.1) (`notes.tex:678-682`):
$\partial_{t_2} a_2 + \partial_{t_3} a_1 + \tfrac{1}{2}\partial_{t_2}^2 a_1 =
-\eta^2 \tfrac{3}{2} \zeta a_1 (\tfrac{3}{2} \zeta a_1^2 - 1) + \eta (a_1 y_2 + a_2 y_1)$. -/
theorem minimal_order_three_sec_a {ζ η : ℝ} (hη : 0 < η)
    {z₀ z₁ z₂ z₃ : ℕ → ℝ → ℝ → ValleySpace ℝ ℝ}
    (he3 : IsMultiscaleExpansion3 (minimalG ζ) minimalH η z₀ z₁ z₂ z₃)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    {t₃ : ℝ} (heos : ∀ᶠ s₃ in 𝓝 t₃, η * valleyY (z₀ 0 0 s₃) = 2) (t₂ : ℝ) :
    let a₁ : ℝ → ℝ → ℝ := fun u v ↦ valleyX (z₁ 0 u v)
    let a₂ : ℝ → ℝ → ℝ := fun u v ↦
      valleyX (z₂ 0 u v) + (η / 2) * ((3 / 2 : ℝ) * ζ * a₁ u v ^ 2 - 1)
    partialT2 a₂ t₂ t₃ + partialT3 a₁ t₂ t₃ + (1 / 2 : ℝ) * partialT2 (partialT2 a₁) t₂ t₃ =
      -η ^ 2 * (3 / 2 : ℝ) * ζ * a₁ t₂ t₃ * ((3 / 2 : ℝ) * ζ * a₁ t₂ t₃ ^ 2 - 1) +
        η * (a₁ t₂ t₃ * valleyY (z₂ 0 t₂ t₃) + a₂ t₂ t₃ * valleyY (z₁ 0 t₂ t₃)) := by
  intro a₁ a₂
  let y₁p : ℝ → ℝ → ℝ := fun u v ↦ valleyY (z₁ 0 u v)
  let y₂p : ℝ → ℝ → ℝ := fun u v ↦ valleyY (z₂ 0 u v)
  have he2 := he3.toIsMultiscaleExpansion2 (contDiff_minimalG ζ 2) (contDiff_minimalH 1)
  have hprof := minimal_order_one_eos_profile_of_nhds hη he2 hx₀ heos
  have ha₁_c2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ a₁ p.1 p.2) :=
    contDiff_valleyX_comp (he3.contDiff_z₁ 0)
  have ha₂_c1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ a₂ p.1 p.2) :=
    (contDiff_valleyX_comp (he3.contDiff_z₂ 0)).add
      (contDiff_const.mul ((contDiff_const.mul ((ha₁_c2.of_le one_le_two).pow 2)).sub
        contDiff_const))
  have hd_a₁_t₂ := diff_slice_t₂_of_contDiff one_le_two ha₁_c2 t₃
  have hd_a₂_t₂ := diff_slice_t₂_of_contDiff le_rfl ha₂_c1 t₃
  have hd_p2a₁ := diff_partialT2_slice_t₂_of_contDiff2 ha₁_c2 t₃
  have hx₁_alt : ∀ k u, valleyX (z₁ k u t₃) = (-1 : ℝ) ^ k * a₁ u t₃ := hprof.2.1
  have hy₁_eq : ∀ k u, valleyY (z₁ k u t₃) = y₁p u t₃ := hprof.2.2.1
  have hy₂_eq : ∀ k u, valleyY (z₂ k u t₃) = y₂p u t₃ := hprof.2.2.2.2.2.1
  have hx₂_eq : ∀ k u, valleyX (z₂ k u t₃) = -(η / 2) * ((3 / 2 : ℝ) * ζ * a₁ u t₃ ^ 2 - 1) +
      (-1 : ℝ) ^ k * a₂ u t₃ := hprof.2.2.2.2.2.2
  have hsec : ∀ k : ℕ, discreteDiff (fun m ↦ valleyX (z₃ m t₂ t₃)) k +
      2 * valleyX (z₃ k t₂ t₃) =
      ((3 / 2 : ℝ) * η * ζ * a₁ t₂ t₃ * partialT2 a₁ t₂ t₃ -
        η * (3 * ζ * a₁ t₂ t₃ * a₂ t₂ t₃ -
          (η / 2) * ((3 / 2 : ℝ) * ζ * a₁ t₂ t₃ ^ 2 - 1) * y₁p t₂ t₃)) +
      (partialT2 a₂ t₂ t₃ + partialT3 a₁ t₂ t₃ + (1 / 2 : ℝ) * partialT2 (partialT2 a₁) t₂ t₃ -
        (-η ^ 2 * (3 / 2 : ℝ) * ζ * a₁ t₂ t₃ * ((3 / 2 : ℝ) * ζ * a₁ t₂ t₃ ^ 2 - 1) +
          η * (a₁ t₂ t₃ * y₂p t₂ t₃ + a₂ t₂ t₃ * y₁p t₂ t₃))) * (-1 : ℝ) ^ k := fun k ↦ by
    have h3 := minimal_order_three_eq_clm he3 hx₀ (valleyFst ℝ ℝ) k t₂ t₃
    simp only [valleyFst_apply, valleyX_valleyPoint, smul_eq_mul] at h3
    have hp2_x2 : partialT2 (fun u v ↦ valleyX (z₂ k u v)) t₂ t₃ =
        -(3 / 2 : ℝ) * η * ζ * a₁ t₂ t₃ * partialT2 a₁ t₂ t₃ +
          (-1 : ℝ) ^ k * partialT2 a₂ t₂ t₃ := by
      rw [partialT2_def, show (fun u ↦ valleyX (z₂ k u t₃)) = fun u ↦
          -(η / 2) * ((3 / 2 : ℝ) * ζ * a₁ u t₃ ^ 2 - 1) + (-1 : ℝ) ^ k * a₂ u t₃ from
        funext fun u ↦ hx₂_eq k u]
      exact ((((((hd_a₁_t₂ t₂).hasDerivAt.fun_pow 2).const_mul ((3 / 2 : ℝ) * ζ)).sub_const 1
        |>.const_mul (-(η / 2))).congr_deriv (by rw [partialT2_def]; ring)).add
        (((hd_a₂_t₂ t₂).hasDerivAt.const_mul ((-1 : ℝ) ^ k)).congr_deriv
          (by rw [partialT2_def]))).deriv
    have hp2_dx2 : partialT2 (fun u v ↦ valleyX (discreteDiff (fun m ↦ z₂ m u v) k)) t₂ t₃ =
        (-2 * (-1 : ℝ) ^ k) * partialT2 a₂ t₂ t₃ :=
      partialT2_slice_eq_mul (hd_a₂_t₂ t₂) fun u ↦ by
        simp only [discreteDiff_apply, valleyX_sub, hx₂_eq (k + 1) u, hx₂_eq k u, pow_succ]; ring
    have hev_x1 : ∀ m : ℕ, (fun s₃ ↦ valleyX (z₁ m t₂ s₃)) =ᶠ[𝓝 t₃]
        fun s₃ ↦ (-1 : ℝ) ^ m * a₁ t₂ s₃ := fun m ↦ heos.mono fun s₃ hs₃ ↦ by
      have h := (minimal_order_half_x he2 hx₀ m t₂ s₃).2; rw [hs₃] at h
      simpa [a₁] using h.trans (by norm_num)
    have hd_a₁_t₃ := (diff_slice_t₃_of_contDiff one_le_two ha₁_c2 t₂ t₃).hasDerivAt
    have hp3_x1 : partialT3 (fun u v ↦ valleyX (z₁ k u v)) t₂ t₃ =
        (-1 : ℝ) ^ k * partialT3 a₁ t₂ t₃ := by
      rw [partialT3_def, (hev_x1 k).deriv_eq, partialT3_def]
      exact (hd_a₁_t₃.const_mul _).deriv
    have hp3_dx1 : partialT3 (fun u v ↦ valleyX (discreteDiff (fun m ↦ z₁ m u v) k)) t₂ t₃ =
        (-2 * (-1 : ℝ) ^ k) * partialT3 a₁ t₂ t₃ := by
      have hev : (fun s₃ ↦ valleyX (discreteDiff (fun m ↦ z₁ m t₂ s₃) k)) =ᶠ[𝓝 t₃]
          fun s₃ ↦ (-2 * (-1 : ℝ) ^ k) * a₁ t₂ s₃ := (hev_x1 (k + 1)).mp ((hev_x1 k).mono
        fun s₃ h0 h1 ↦ by simp only [discreteDiff_apply, valleyX_sub, h1, h0, pow_succ]; ring)
      rw [partialT3_def, hev.deriv_eq, partialT3_def]; exact (hd_a₁_t₃.const_mul _).deriv
    have hp22_x1 : partialT2 (partialT2 (fun u v ↦ valleyX (z₁ k u v))) t₂ t₃ =
        (-1 : ℝ) ^ k * partialT2 (partialT2 a₁) t₂ t₃ :=
      partialT2_slice_eq_mul (hd_p2a₁ t₂) fun u ↦ partialT2_slice_eq_mul (hd_a₁_t₂ u) (hx₁_alt k)
    have hp22_dx1 :
        partialT2 (partialT2 (fun u v ↦ valleyX (discreteDiff (fun m ↦ z₁ m u v) k))) t₂ t₃ =
        (-2 * (-1 : ℝ) ^ k) * partialT2 (partialT2 a₁) t₂ t₃ :=
      partialT2_slice_eq_mul (hd_p2a₁ t₂) fun u ↦ partialT2_slice_eq_mul (hd_a₁_t₂ u)
        fun s ↦ by
          simp only [discreteDiff_apply, valleyX_sub, hx₁_alt (k + 1) s, hx₁_alt k s, pow_succ]
          ring
    rw [hp2_x2, hp2_dx2, hp3_x1, hp3_dx1, hp22_x1, hp22_dx1, hx₁_alt k t₂, hy₁_eq k t₂,
      hy₂_eq k t₂, hx₂_eq k t₂, hprof.1] at h3
    have hηy : -η * (2 / η * valleyX (z₃ k t₂ t₃)) = -2 * valleyX (z₃ k t₂ t₃) := by
      field_simp [hη.ne']
    have hprod_mul : (-1 : ℝ) ^ k * a₁ t₂ t₃ *
          (-(η / 2) * ((3 / 2 : ℝ) * ζ * a₁ t₂ t₃ ^ 2 - 1) + (-1 : ℝ) ^ k * a₂ t₂ t₃) =
        (-1 : ℝ) ^ k * (-(η / 2) * a₁ t₂ t₃ * ((3 / 2 : ℝ) * ζ * a₁ t₂ t₃ ^ 2 - 1)) +
          a₁ t₂ t₃ * a₂ t₂ t₃ := by linear_combination a₁ t₂ t₃ * a₂ t₂ t₃ * neg_one_pow_sq k
    rw [mul_add, mul_add, mul_add, mul_assoc (3 * ζ), hηy, hprod_mul] at h3; linarith
  have hbeta := beta_eq_zero_of_isBounded_secular hsec
    (isBounded_valleyX_comp (he3.isBounded_t₁_z₃ t₂ t₃))
  change _ = -η ^ 2 * (3 / 2 : ℝ) * ζ * a₁ t₂ t₃ * ((3 / 2 : ℝ) * ζ * a₁ t₂ t₃ ^ 2 - 1) +
    η * (a₁ t₂ t₃ * y₂p t₂ t₃ + a₂ t₂ t₃ * y₁p t₂ t₃)
  linarith

/-- Order-$\varepsilon^{3/2}$ non-secularity equation Eq. (A.3) (`notes.tex:692-695`):
$\partial_{t_2} y_2 + \partial_{t_3} y_1 + \tfrac{1}{2}\partial_{t_2}^2 y_1 = -\eta a_1 a_2$. -/
theorem minimal_order_three_sec_y {ζ η : ℝ} (hη : 0 < η)
    {z₀ z₁ z₂ z₃ : ℕ → ℝ → ℝ → ValleySpace ℝ ℝ}
    (he3 : IsMultiscaleExpansion3 (minimalG ζ) minimalH η z₀ z₁ z₂ z₃)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    {t₃ : ℝ} (heos : ∀ᶠ s₃ in 𝓝 t₃, η * valleyY (z₀ 0 0 s₃) = 2) (t₂ : ℝ) :
    let y₁p : ℝ → ℝ → ℝ := fun u v ↦ valleyY (z₁ 0 u v)
    let y₂p : ℝ → ℝ → ℝ := fun u v ↦ valleyY (z₂ 0 u v)
    let a₁₀ : ℝ := valleyX (z₁ 0 t₂ t₃)
    let a₂₀ : ℝ := valleyX (z₂ 0 t₂ t₃) + (η / 2) * ((3 / 2 : ℝ) * ζ * a₁₀ ^ 2 - 1)
    partialT2 y₂p t₂ t₃ + partialT3 y₁p t₂ t₃ + (1 / 2 : ℝ) * partialT2 (partialT2 y₁p) t₂ t₃ =
      -η * a₁₀ * a₂₀ := by
  intro y₁p y₂p a₁₀ a₂₀
  let a₁ : ℝ → ℝ → ℝ := fun u v ↦ valleyX (z₁ 0 u v)
  let a₂ : ℝ → ℝ → ℝ := fun u v ↦
    valleyX (z₂ 0 u v) + (η / 2) * ((3 / 2 : ℝ) * ζ * a₁ u v ^ 2 - 1)
  have he2 := he3.toIsMultiscaleExpansion2 (contDiff_minimalG ζ 2) (contDiff_minimalH 1)
  have hprof := minimal_order_one_eos_profile_of_nhds hη he2 hx₀ heos
  have hx₁_alt : ∀ k u, valleyX (z₁ k u t₃) = (-1 : ℝ) ^ k * a₁ u t₃ := hprof.2.1
  have hx₂_eq : ∀ k u, valleyX (z₂ k u t₃) = -(η / 2) * ((3 / 2 : ℝ) * ζ * a₁ u t₃ ^ 2 - 1) +
      (-1 : ℝ) ^ k * a₂ u t₃ := hprof.2.2.2.2.2.2
  have hdiff : ∀ k : ℕ, discreteDiff (fun m ↦ valleyY (z₃ m t₂ t₃)) k =
      (-(partialT2 y₂p t₂ t₃ + partialT3 y₁p t₂ t₃ +
        (1 / 2 : ℝ) * partialT2 (partialT2 y₁p) t₂ t₃) - η * a₁ t₂ t₃ * a₂ t₂ t₃) +
      (-1 : ℝ) ^ k • ((η ^ 2 / 2) * a₁ t₂ t₃ * ((3 / 2 : ℝ) * ζ * a₁ t₂ t₃ ^ 2 - 1)) := fun k ↦ by
    have h3 := minimal_order_three_eq_clm he3 hx₀ (valleySnd ℝ ℝ) k t₂ t₃
    simp only [valleySnd_apply, valleyY_valleyPoint, smul_eq_mul] at h3
    have hp2_y2 : partialT2 (fun u v ↦ valleyY (z₂ k u v)) t₂ t₃ = partialT2 y₂p t₂ t₃ := by
      simp_rw [partialT2_def, hprof.2.2.2.2.2.1 k]; rfl
    have hdy₂0 : ∀ u, valleyY (discreteDiff (fun m ↦ z₂ m u t₃) k) = 0 := fun u ↦ by
      simp only [discreteDiff_apply, valleyY_sub, hprof.2.2.2.2.2.1 (k + 1) u,
        hprof.2.2.2.2.2.1 k u, sub_self]
    have hp2_dy2 :
        partialT2 (fun u v ↦ valleyY (discreteDiff (fun m ↦ z₂ m u v) k)) t₂ t₃ = 0 := by
      simp_rw [partialT2_def, hdy₂0, deriv_const]
    have hp3_y1 : partialT3 (fun u v ↦ valleyY (z₁ k u v)) t₂ t₃ = partialT3 y₁p t₂ t₃ := by
      simp_rw [partialT3_def, minimal_valleyY_z₁_eq he2 hx₀ k t₂]; rfl
    have hdy₁0 : ∀ u s, valleyY (discreteDiff (fun m ↦ z₁ m u s) k) = 0 := fun u s ↦ by
      simp only [discreteDiff_apply, valleyY_sub, minimal_valleyY_z₁_eq he2 hx₀ (k + 1) u s,
        minimal_valleyY_z₁_eq he2 hx₀ k u s, sub_self]
    have hp3_dy1 :
        partialT3 (fun u v ↦ valleyY (discreteDiff (fun m ↦ z₁ m u v) k)) t₂ t₃ = 0 := by
      simp_rw [partialT3_def, hdy₁0, deriv_const]
    have hp22_y1 : partialT2 (partialT2 (fun u v ↦ valleyY (z₁ k u v))) t₂ t₃ =
        partialT2 (partialT2 y₁p) t₂ t₃ := by
      simp_rw [partialT2_def, minimal_valleyY_z₁_eq he2 hx₀ k]; rfl
    have hp22_dy1 : partialT2 (partialT2
        (fun u v ↦ valleyY (discreteDiff (fun m ↦ z₁ m u v) k))) t₂ t₃ = 0 := by
      simp_rw [partialT2_def, hdy₁0, deriv_const]
    have hprod_mul : (-1 : ℝ) ^ k * a₁ t₂ t₃ *
          (-(η / 2) * ((3 / 2 : ℝ) * ζ * a₁ t₂ t₃ ^ 2 - 1) + (-1 : ℝ) ^ k * a₂ t₂ t₃) =
        (-1 : ℝ) ^ k * (-(η / 2) * a₁ t₂ t₃ * ((3 / 2 : ℝ) * ζ * a₁ t₂ t₃ ^ 2 - 1)) +
          a₁ t₂ t₃ * a₂ t₂ t₃ := by linear_combination a₁ t₂ t₃ * a₂ t₂ t₃ * neg_one_pow_sq k
    rw [hp2_y2, hp2_dy2, hp3_y1, hp3_dy1, hp22_y1, hp22_dy1, hx₁_alt k t₂, hx₂_eq k t₂, hprod_mul]
      at h3
    simp only [add_zero, mul_zero, smul_eq_mul] at h3 ⊢; linarith
  have hzero := eq_zero_of_discreteDiff_eq_const_add_alternating_of_isBounded hdiff
    (isBounded_valleyY_comp (he3.isBounded_t₁_z₃ t₂ t₃))
  change _ = -η * a₁ t₂ t₃ * a₂ t₂ t₃; linarith

/-! ### 5. Period-Average Identities, Lemma A.1, and `Result 4.4` -/

private theorem periodAverage_const_mul (T c : ℝ) (φ : ℝ → ℝ) :
    periodAverage T (fun t ↦ c * φ t) = c * periodAverage T φ := by
  simp_rw [← smul_eq_mul]; exact periodAverage_smul T c φ

private theorem periodAverage_add_cont {T : ℝ} {φ ψ : ℝ → ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ) :
    periodAverage T (fun t ↦ φ t + ψ t) = periodAverage T φ + periodAverage T ψ :=
  periodAverage_add (hφ.intervalIntegrable 0 T) (hψ.intervalIntegrable 0 T)

private theorem periodAverage_sub_cont {T : ℝ} {φ ψ : ℝ → ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ) :
    periodAverage T (fun t ↦ φ t - ψ t) = periodAverage T φ - periodAverage T ψ :=
  periodAverage_sub (hφ.intervalIntegrable 0 T) (hψ.intervalIntegrable 0 T)

/-- Period-average identity $\langle a_1^2 \rangle_{t_2} = 2$ on any periodic solution of
Eq. (4.4) (`notes.tex:727-731`). -/
theorem minimalSelfStab_periodAverage_a_sq {η T : ℝ} (hη : η ≠ 0) (hT : 0 < T)
    {a₁ y₁ : ℝ → ℝ} (hper_y : Function.Periodic y₁ T)
    (ha : ∀ t₂ : ℝ, HasDerivAt a₁ (η * a₁ t₂ * y₁ t₂) t₂)
    (hy : ∀ t₂ : ℝ, HasDerivAt y₁ (η * (1 - a₁ t₂ ^ 2 / 2)) t₂) :
    periodAverage T (fun t₂ ↦ a₁ t₂ ^ 2) = 2 := by
  have ha_cont : Continuous a₁ := continuous_iff_continuousAt.mpr fun t ↦ (ha t).continuousAt
  have havg0 := periodAverage_deriv_eq_zero_of_periodic hper_y hy (by fun_prop)
  have hhalf : periodAverage T (fun t₂ ↦ a₁ t₂ ^ 2 / 2) =
      (1 / 2 : ℝ) * periodAverage T (fun t₂ ↦ a₁ t₂ ^ 2) := by
    rw [show (fun t₂ : ℝ ↦ a₁ t₂ ^ 2 / 2) = fun t₂ ↦ (1 / 2 : ℝ) * a₁ t₂ ^ 2 from by ext t₂; ring,
      periodAverage_const_mul]
  rw [periodAverage_const_mul, periodAverage_sub_cont continuous_const (by fun_prop),
    periodAverage_const hT 1, hhalf] at havg0; linarith [(mul_eq_zero.mp havg0).resolve_left hη]

/-- Period-average identity $\langle y_1^2 a_1^2 \rangle_{t_2} = 2 \langle y_1^2 \rangle_{t_2}$ on
any periodic solution of Eq. (4.4) (`notes.tex:731-735`). -/
theorem minimalSelfStab_periodAverage_y_sq_mul_a_sq {η T : ℝ} (hη : η ≠ 0)
    {a₁ y₁ : ℝ → ℝ} (hper_y : Function.Periodic y₁ T)
    (ha : ∀ t₂ : ℝ, HasDerivAt a₁ (η * a₁ t₂ * y₁ t₂) t₂)
    (hy : ∀ t₂ : ℝ, HasDerivAt y₁ (η * (1 - a₁ t₂ ^ 2 / 2)) t₂) :
    periodAverage T (fun t₂ ↦ y₁ t₂ ^ 2 * a₁ t₂ ^ 2) =
      2 * periodAverage T (fun t₂ ↦ y₁ t₂ ^ 2) := by
  have ha_cont : Continuous a₁ := continuous_iff_continuousAt.mpr fun t ↦ (ha t).continuousAt
  have hy_cont : Continuous y₁ := continuous_iff_continuousAt.mpr fun t ↦ (hy t).continuousAt
  have havg0 := periodAverage_deriv_eq_zero_of_periodic
    (fun t ↦ show y₁ (t + T) ^ 3 = y₁ t ^ 3 by rw [hper_y t])
    (fun t₂ ↦ (((hy t₂).fun_pow 3).congr_deriv (by ring) : HasDerivAt (fun t ↦ y₁ t ^ 3)
      ((3 * η) * (y₁ t₂ ^ 2 - (1 / 2 : ℝ) * (y₁ t₂ ^ 2 * a₁ t₂ ^ 2))) t₂)) (by fun_prop)
  rw [periodAverage_const_mul, periodAverage_sub_cont (by fun_prop) (by fun_prop),
    periodAverage_const_mul] at havg0
  linarith [(mul_eq_zero.mp havg0).resolve_left (mul_ne_zero (by norm_num) hη)]

/-- Period-average identity $\langle a_1^4 \rangle_{t_2} = 4 + 8 \langle y_1^2 \rangle_{t_2}$ on
any periodic solution of Eq. (4.4) (`notes.tex:735-740`). -/
theorem minimalSelfStab_periodAverage_a_pow_four {η T : ℝ} (hη : η ≠ 0) (hT : 0 < T)
    {a₁ y₁ : ℝ → ℝ} (hper_a : Function.Periodic a₁ T) (hper_y : Function.Periodic y₁ T)
    (ha : ∀ t₂ : ℝ, HasDerivAt a₁ (η * a₁ t₂ * y₁ t₂) t₂)
    (hy : ∀ t₂ : ℝ, HasDerivAt y₁ (η * (1 - a₁ t₂ ^ 2 / 2)) t₂) :
    periodAverage T (fun t₂ ↦ a₁ t₂ ^ 4) = 4 + 8 * periodAverage T (fun t₂ ↦ y₁ t₂ ^ 2) := by
  have ha_cont : Continuous a₁ := continuous_iff_continuousAt.mpr fun t ↦ (ha t).continuousAt
  have hy_cont : Continuous y₁ := continuous_iff_continuousAt.mpr fun t ↦ (hy t).continuousAt
  have havg0 := periodAverage_deriv_eq_zero_of_periodic
    (fun t ↦ show a₁ (t + T) ^ 2 * y₁ (t + T) = a₁ t ^ 2 * y₁ t by rw [hper_a t, hper_y t])
    (fun t₂ ↦ ((((ha t₂).fun_pow 2).fun_mul (hy t₂)).congr_deriv (by ring) :
      HasDerivAt (fun t ↦ a₁ t ^ 2 * y₁ t)
        (η * (2 * (y₁ t₂ ^ 2 * a₁ t₂ ^ 2) + a₁ t₂ ^ 2 - (1 / 2 : ℝ) * a₁ t₂ ^ 4)) t₂))
    (by fun_prop)
  rw [periodAverage_const_mul, periodAverage_sub_cont (by fun_prop) (by fun_prop),
    periodAverage_add_cont (by fun_prop) (by fun_prop), periodAverage_const_mul,
    periodAverage_const_mul] at havg0
  have h1 := (mul_eq_zero.mp havg0).resolve_left hη
  rw [minimalSelfStab_periodAverage_a_sq hη hT hper_y ha hy,
    minimalSelfStab_periodAverage_y_sq_mul_a_sq hη hper_y ha hy] at h1; linarith

private theorem minimalSelfStab_y_eq_of_a₀_zero {η : ℝ} {a y : ℝ → ℝ}
    (ha₀ : a 0 = 0) (ha : ∀ t : ℝ, HasDerivAt a (η * a t * y t) t)
    (hy : ∀ t : ℝ, HasDerivAt y (η * (1 - a t ^ 2 / 2)) t) (t : ℝ) : y t = y 0 + η * t := by
  have hy_cont : Continuous y := continuous_iff_continuousAt.mpr fun s ↦ (hy s).continuousAt
  let G : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, y r
  have hG : ∀ s : ℝ, HasDerivAt G (y s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hy_cont.intervalIntegrable 0 s)
      (hy_cont.stronglyMeasurableAtFilter _ (𝓝 s)) hy_cont.continuousAt
  have hF : ∀ s : ℝ, HasDerivAt (fun r ↦ a r * Real.exp (-η * G r)) 0 s := fun s ↦
    ((ha s).fun_mul (((hG s).const_mul (-η)).exp)).congr_deriv (by ring)
  have ha0 : ∀ s : ℝ, a s = 0 := fun s ↦ by
    have hFs : a s * Real.exp (-η * G s) = 0 := by
      simpa [G, ha₀] using
        is_const_of_deriv_eq_zero (fun r ↦ (hF r).differentiableAt) (fun r ↦ (hF r).deriv) s 0
    exact (mul_eq_zero.mp hFs).resolve_right (Real.exp_pos _).ne'
  have hconst : y t - η * t = y 0 - η * 0 := is_const_of_deriv_eq_zero
    (fun s ↦ ((hy s).sub ((hasDerivAt_id' s).const_mul η)).differentiableAt)
    (fun s ↦ (((hy s).sub ((hasDerivAt_id' s).const_mul η)).congr_deriv
      (by rw [ha0 s]; ring)).deriv) t 0; linarith

private theorem minimalSelfStab_a₀_ne_zero_of_isBounded {η : ℝ} (hη : 0 < η) {a y : ℝ → ℝ}
    (ha : ∀ t : ℝ, HasDerivAt a (η * a t * y t) t)
    (hy : ∀ t : ℝ, HasDerivAt y (η * (1 - a t ^ 2 / 2)) t)
    (hbdd : Bornology.IsBounded (Set.range y)) : a 0 ≠ 0 := fun ha₀ ↦ by
  obtain ⟨M, hM⟩ := hbdd.exists_norm_le; obtain ⟨N, hN⟩ := exists_nat_gt ((M + |y 0|) / η)
  have hle : |y (N : ℝ)| ≤ M := by simpa [Real.norm_eq_abs] using hM _ ⟨(N : ℝ), rfl⟩
  have hgt : M + |y 0| < η * (N : ℝ) := (div_lt_iff₀' hη).mp hN
  have hge : y 0 + η * (N : ℝ) ≤ |y (N : ℝ)| := by
    rw [← minimalSelfStab_y_eq_of_a₀_zero ha₀ ha hy (N : ℝ)]; exact le_abs_self _
  linarith [neg_le_abs (y 0)]

private theorem minimalSelfStab_a₀_ne_zero_of_periodic {η T : ℝ} (hη : 0 < η) (hT : 0 < T)
    {a y : ℝ → ℝ} (hper_y : Function.Periodic y T)
    (ha : ∀ t : ℝ, HasDerivAt a (η * a t * y t) t)
    (hy : ∀ t : ℝ, HasDerivAt y (η * (1 - a t ^ 2 / 2)) t) : a 0 ≠ 0 := fun ha₀ ↦ by
  linarith [minimalSelfStab_y_eq_of_a₀_zero ha₀ ha hy T,
    show y T = y 0 from by simpa using hper_y 0, mul_pos hη hT]

/-- `Result 4.4` (`notes.tex:413-420`, Appendix A `696-744`)
expressed for any positive period `T` of $(a_1(\cdot, t_3), y_1(\cdot, t_3))$:
$\partial_{t_3} E = \eta^2 (2 - 9\zeta^2) \langle y_1^2 \rangle_{t_2}$. -/
theorem result_energy_variations_of_period {ζ η : ℝ} (hη : 0 < η)
    {z₀ z₁ z₂ z₃ : ℕ → ℝ → ℝ → ValleySpace ℝ ℝ}
    (he3 : IsMultiscaleExpansion3 (minimalG ζ) minimalH η z₀ z₁ z₂ z₃)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    {t₃ : ℝ} (heos : ∀ᶠ s₃ in 𝓝 t₃, η * valleyY (z₀ 0 0 s₃) = 2)
    {T : ℝ} (hT : 0 < T)
    (hper_a : Function.Periodic (fun s ↦ valleyX (z₁ 0 s t₃)) T)
    (hper_y : Function.Periodic (fun s ↦ valleyY (z₁ 0 s t₃)) T) :
    let a₁ : ℝ → ℝ → ℝ := fun u v ↦ valleyX (z₁ 0 u v)
    let y₁p : ℝ → ℝ → ℝ := fun u v ↦ valleyY (z₁ 0 u v)
    deriv (fun r ↦ minimalEnergy (a₁ 0 r) (y₁p 0 r)) t₃ =
      η ^ 2 * (2 - 9 * ζ ^ 2) * periodAverage T (fun s ↦ y₁p s t₃ ^ 2) := by
  intro a₁ y₁p
  let a₂ : ℝ → ℝ → ℝ := fun u v ↦
    valleyX (z₂ 0 u v) + (η / 2) * ((3 / 2 : ℝ) * ζ * a₁ u v ^ 2 - 1)
  let y₂p : ℝ → ℝ → ℝ := fun u v ↦ valleyY (z₂ 0 u v)
  have he2 := he3.toIsMultiscaleExpansion2 (contDiff_minimalG ζ 2) (contDiff_minimalH 1)
  have hprof := minimal_order_one_eos_profile_of_nhds hη he2 hx₀ heos
  have ha₁_ode := hprof.2.2.2.1
  have hy₁_ode := hprof.2.2.2.2.1
  have ha₀_ne := minimalSelfStab_a₀_ne_zero_of_periodic hη hT hper_y ha₁_ode hy₁_ode
  have ha_ne : ∀ s : ℝ, a₁ s t₃ ≠ 0 :=
    (selfStabODE_ne_zero_and_sign (γ := η / 2) ha₀_ne ha₁_ode
      (fun s ↦ (hy₁_ode s).congr_deriv (by ring))).2.1
  obtain ⟨δ, hδ, R, hR, M, hM, hbdd_ode⟩ := selfStabODE_bounded hη hη (half_pos hη) ha₀_ne
    ha₁_ode (fun s ↦ (hy₁_ode s).congr_deriv (by ring))
  have ha₁_c2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ a₁ p.1 p.2) :=
    contDiff_valleyX_comp (he3.contDiff_z₁ 0)
  have hy₁_c2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ y₁p p.1 p.2) :=
    contDiff_valleyY_comp (he3.contDiff_z₁ 0)
  have ha₂_c1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ a₂ p.1 p.2) :=
    (contDiff_valleyX_comp (he3.contDiff_z₂ 0)).add
      (contDiff_const.mul ((contDiff_const.mul ((ha₁_c2.of_le one_le_two).pow 2)).sub
        contDiff_const))
  have hy₂_c1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ y₂p p.1 p.2) :=
    contDiff_valleyY_comp (he3.contDiff_z₂ 0)
  have hd_a₂ := diff_slice_t₂_of_contDiff le_rfl ha₂_c1 t₃
  have hd_y₂ := diff_slice_t₂_of_contDiff le_rfl hy₂_c1 t₃
  obtain ⟨B₁, hB₁⟩ := (isBounded_valleyX_comp (he3.isBounded_t₂_z₂ 0 t₃)).exists_pos_norm_le
  obtain ⟨B₂, hB₂⟩ := (isBounded_valleyY_comp (he3.isBounded_t₂_z₂ 0 t₃)).exists_pos_norm_le
  let F : ℝ → ℝ := fun s ↦ y₁p s t₃ * y₂p s t₃ + (a₁ s t₃ / 2 - 1 / a₁ s t₃) * a₂ s t₃
  have hF_bdd : Bornology.IsBounded (Set.range F) := by
    let B_a₂ := B₁ + (η / 2) * ((3 / 2 : ℝ) * |ζ| * R ^ 2 + 1)
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨M * B₂ + (R / 2 + δ⁻¹) * B_a₂, ?_⟩
    rintro _ ⟨s, rfl⟩; simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, F]
    have ha1_le := (hbdd_ode s).2.1
    have hx2_le : |valleyX (z₂ 0 s t₃)| ≤ B₁ := by simpa [Real.norm_eq_abs] using hB₁.2 _ ⟨s, rfl⟩
    have ha2_le : |a₂ s t₃| ≤ B_a₂ := by
      dsimp only [a₂, B_a₂]; refine (abs_add_le _ _).trans (add_le_add hx2_le ?_)
      rw [abs_mul, abs_of_pos (half_pos hη)]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ (by norm_num)))
        (half_pos hη).le
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2), abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ha1_le 2) (by positivity)
    refine (abs_add_le _ _).trans (add_le_add (by
      rw [abs_mul]; exact mul_le_mul (hbdd_ode s).2.2
        (by simpa [Real.norm_eq_abs] using hB₂.2 _ ⟨s, rfl⟩) (abs_nonneg _) hM) ?_)
    rw [abs_mul]; refine mul_le_mul ((abs_sub _ _).trans (add_le_add ?_ ?_)) ha2_le
      (abs_nonneg _) (add_nonneg (half_pos hR).le (inv_pos.mpr hδ).le)
    · rw [abs_div, show |(2 : ℝ)| = 2 from abs_of_pos two_pos]
      exact div_le_div_of_nonneg_right ha1_le two_pos.le
    · rw [one_div, abs_inv]; exact inv_anti₀ hδ (hbdd_ode s).1
  set dE : ℝ := deriv (fun r ↦ minimalEnergy (a₁ 0 r) (y₁p 0 r)) t₃
  have hdE_eq : ∀ s : ℝ, dE = y₁p s t₃ * partialT3 y₁p s t₃ +
      (a₁ s t₃ / 2 - 1 / a₁ s t₃) * partialT3 a₁ s t₃ := fun s ↦ by
    have hev_eq : (fun r ↦ minimalEnergy (a₁ s r) (y₁p s r)) =ᶠ[𝓝 t₃]
        fun r ↦ minimalEnergy (a₁ 0 r) (y₁p 0 r) := by
      filter_upwards [eventually_eventually_nhds.mpr heos,
        (diff_slice_t₃_of_contDiff one_le_two ha₁_c2 0 t₃).continuousAt.eventually_ne
          ha₀_ne] with r hr_eos hr_a0
      have hr_prof := minimal_order_one_eos_profile_of_nhds hη he2 hx₀ hr_eos
      exact minimalSelfStab_energy_conserved hη.ne' hr_a0 hr_prof.2.2.2.1 hr_prof.2.2.2.2.1 s
    have ha_t₃ := (diff_slice_t₃_of_contDiff one_le_two ha₁_c2 s t₃).hasDerivAt.congr_deriv
      (partialT3_def _ _ _).symm
    have hy_t₃ := (diff_slice_t₃_of_contDiff one_le_two hy₁_c2 s t₃).hasDerivAt.congr_deriv
      (partialT3_def _ _ _).symm
    have hE_deriv : HasDerivAt (fun r ↦ minimalEnergy (a₁ s r) (y₁p s r))
        (y₁p s t₃ * partialT3 y₁p s t₃ + (a₁ s t₃ / 2 - 1 / a₁ s t₃) * partialT3 a₁ s t₃) t₃ := by
      simp only [minimalEnergy_apply, sq]
      refine ((((hy_t₃.fun_mul hy_t₃).div_const 2).fun_add
        ((ha_t₃.fun_mul ha_t₃).div_const 4)).fun_sub (((ha_t₃.fun_mul ha_t₃).log
        (mul_ne_zero (ha_ne s) (ha_ne s))).const_mul (1 / 2 : ℝ))).congr_deriv ?_
      field_simp [ha_ne s]; ring
    dsimp only [dE]; rw [← hev_eq.deriv_eq, hE_deriv.deriv]
  have hp22_y₁ : ∀ s,
      partialT2 (partialT2 y₁p) s t₃ = -η ^ 2 * a₁ s t₃ ^ 2 * y₁p s t₃ := fun s ↦ by
    rw [partialT2_def, show (fun u ↦ partialT2 y₁p u t₃) = fun u ↦ η * (1 - a₁ u t₃ ^ 2 / 2) from
      funext fun u ↦ by rw [partialT2_def, (hy₁_ode u).deriv]]
    exact ((((hasDerivAt_const s (1 : ℝ)).sub
      (((ha₁_ode s).fun_pow 2).div_const 2)).const_mul η).congr_deriv (by ring)).deriv
  have hp22_a₁ : ∀ s, partialT2 (partialT2 a₁) s t₃ =
      η ^ 2 * a₁ s t₃ * (y₁p s t₃ ^ 2 + 1 - a₁ s t₃ ^ 2 / 2) := fun s ↦ by
    rw [partialT2_def, show (fun u ↦ partialT2 a₁ u t₃) = fun u ↦ η * a₁ u t₃ * y₁p u t₃ from
      funext fun u ↦ by rw [partialT2_def, (ha₁_ode u).deriv]]
    exact ((((ha₁_ode s).const_mul η).fun_mul (hy₁_ode s)).congr_deriv (by ring)).deriv
  let φ : ℝ → ℝ := fun s ↦ -dE + η ^ 2 *
    ((1 / 4 : ℝ) * (y₁p s t₃ ^ 2 * a₁ s t₃ ^ 2) + (1 / 2 : ℝ) * y₁p s t₃ ^ 2 +
      (1 / 2 - (3 / 2 : ℝ) * ζ) + (-(1 / 2 : ℝ) + (3 / 4 : ℝ) * ζ +
      (9 / 4 : ℝ) * ζ ^ 2) * a₁ s t₃ ^ 2 + (1 / 8 : ℝ) * (1 - 9 * ζ ^ 2) * a₁ s t₃ ^ 4)
  have hF_deriv : ∀ s : ℝ, HasDerivAt F (φ s) s := fun s ↦ by
    have hd_inv : HasDerivAt (fun u ↦ a₁ u t₃ / 2 - 1 / a₁ u t₃)
        ((1 / 2 + 1 / a₁ s t₃ ^ 2) * (η * a₁ s t₃ * y₁p s t₃)) s := by
      simp_rw [one_div]
      refine (((ha₁_ode s).div_const 2).fun_sub ((ha₁_ode s).inv (ha_ne s))).congr_deriv ?_
      have hne := ha_ne s; dsimp only [a₁] at hne; dsimp only [a₁, y₁p]; field_simp [hne]; ring
    have hF_raw := ((hy₁_ode s).fun_mul
      ((hd_y₂ s).hasDerivAt.congr_deriv (partialT2_def _ _ _).symm)).fun_add
      (hd_inv.fun_mul ((hd_a₂ s).hasDerivAt.congr_deriv (partialT2_def _ _ _).symm))
    have hsec_a := minimal_order_three_sec_a hη he3 hx₀ heos s
    have hsec_y := minimal_order_three_sec_y hη he3 hx₀ heos s
    have hp2_a2 : partialT2 a₂ s t₃ = -partialT3 a₁ s t₃ -
        (1 / 2 : ℝ) * partialT2 (partialT2 a₁) s t₃ -
        η ^ 2 * (3 / 2 : ℝ) * ζ * a₁ s t₃ * ((3 / 2 : ℝ) * ζ * a₁ s t₃ ^ 2 - 1) +
        η * (a₁ s t₃ * y₂p s t₃ + a₂ s t₃ * y₁p s t₃) := by
      dsimp only at hsec_a; dsimp only [a₁, y₁p, a₂, y₂p]; linarith
    have hp2_y2 : partialT2 y₂p s t₃ = -partialT3 y₁p s t₃ -
        (1 / 2 : ℝ) * partialT2 (partialT2 y₁p) s t₃ - η * a₁ s t₃ * a₂ s t₃ := by
      dsimp only at hsec_y; dsimp only [a₁, y₁p, a₂, y₂p]; linarith
    refine hF_raw.congr_deriv ?_
    dsimp only [φ]; rw [hp2_a2, hp2_y2, hp22_a₁ s, hp22_y₁ s, hdE_eq s]
    field_simp [ha_ne s]; ring
  have ha_cont := (diff_slice_t₂_of_contDiff one_le_two ha₁_c2 t₃).continuous
  have hy_cont := (diff_slice_t₂_of_contDiff one_le_two hy₁_c2 t₃).continuous
  have havg0 := periodAverage_eq_zero_of_hasDerivAt_of_isBounded hT (fun s ↦ by
    have ha_p := hper_a s; have hy_p := hper_y s
    dsimp only [φ, a₁, y₁p] at ha_p hy_p ⊢; rw [ha_p, hy_p]) (by fun_prop) hF_deriv hF_bdd
  have hφ_avg : periodAverage T φ = -dE + η ^ 2 *
      ((1 / 4 : ℝ) * periodAverage T (fun s ↦ y₁p s t₃ ^ 2 * a₁ s t₃ ^ 2) +
        (1 / 2 : ℝ) * periodAverage T (fun s ↦ y₁p s t₃ ^ 2) + (1 / 2 - (3 / 2 : ℝ) * ζ) +
        (-(1 / 2 : ℝ) + (3 / 4 : ℝ) * ζ + (9 / 4 : ℝ) * ζ ^ 2) *
          periodAverage T (fun s ↦ a₁ s t₃ ^ 2) +
        (1 / 8 : ℝ) * (1 - 9 * ζ ^ 2) * periodAverage T (fun s ↦ a₁ s t₃ ^ 4)) := by
    dsimp only [φ]
    rw [periodAverage_add_cont continuous_const (by fun_prop), periodAverage_const hT (-dE),
      periodAverage_const_mul, periodAverage_add_cont (by fun_prop) (by fun_prop),
      periodAverage_add_cont (by fun_prop) (by fun_prop),
      periodAverage_add_cont (by fun_prop) continuous_const,
      periodAverage_add_cont (by fun_prop) (by fun_prop), periodAverage_const hT]
    simp only [periodAverage_const_mul]
  rw [hφ_avg, minimalSelfStab_periodAverage_a_sq hη.ne' hT hper_y ha₁_ode hy₁_ode,
    minimalSelfStab_periodAverage_y_sq_mul_a_sq hη.ne' hper_y ha₁_ode hy₁_ode,
    minimalSelfStab_periodAverage_a_pow_four hη.ne' hT hper_a hper_y ha₁_ode hy₁_ode] at havg0
  linarith

/-- `Result 4.4` (`notes.tex:413-420`, Appendix A `696-744`):
for any third-order multiscale expansion at the edge of stability, $a_1(\cdot, t_3)$ never
vanishes, is periodic with some period $T > 0$, and the slow-timescale derivative of the
self-stabilization energy satisfies
$\partial_{t_3} E = \eta^2 (2 - 9\zeta^2) \langle y_1^2 \rangle_{t_2}$. -/
theorem result_energy_variations {ζ η : ℝ} (hη : 0 < η)
    {z₀ z₁ z₂ z₃ : ℕ → ℝ → ℝ → ValleySpace ℝ ℝ}
    (he3 : IsMultiscaleExpansion3 (minimalG ζ) minimalH η z₀ z₁ z₂ z₃)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    {t₃ : ℝ} (heos : ∀ᶠ s₃ in 𝓝 t₃, η * valleyY (z₀ 0 0 s₃) = 2) :
    let a₁ : ℝ → ℝ → ℝ := fun u v ↦ valleyX (z₁ 0 u v)
    let y₁p : ℝ → ℝ → ℝ := fun u v ↦ valleyY (z₁ 0 u v)
    (∀ t₂ : ℝ, a₁ t₂ t₃ ≠ 0) ∧
      ∃ T > 0, Function.Periodic (fun s ↦ a₁ s t₃) T ∧
        Function.Periodic (fun s ↦ y₁p s t₃) T ∧
        deriv (fun r ↦ minimalEnergy (a₁ 0 r) (y₁p 0 r)) t₃ =
          η ^ 2 * (2 - 9 * ζ ^ 2) * periodAverage T (fun s ↦ y₁p s t₃ ^ 2) := by
  intro a₁ y₁p
  have he2 := he3.toIsMultiscaleExpansion2 (contDiff_minimalG ζ 2) (contDiff_minimalH 1)
  have hprof := minimal_order_one_eos_profile_of_nhds hη he2 hx₀ heos
  have ha₀_ne := minimalSelfStab_a₀_ne_zero_of_isBounded hη hprof.2.2.2.1 hprof.2.2.2.2.1
    (isBounded_valleyY_comp (he3.isBounded_t₂_z₁ 0 t₃))
  have ha_ne : ∀ t₂ : ℝ, a₁ t₂ t₃ ≠ 0 :=
    (selfStabODE_ne_zero_and_sign (γ := η / 2) ha₀_ne hprof.2.2.2.1
      (fun s ↦ (hprof.2.2.2.2.1 s).congr_deriv (by ring))).2.1
  obtain ⟨T, hT, hper_a, hper_y⟩ :=
    minimalSelfStab_periodic hη ha₀_ne hprof.2.2.2.1 hprof.2.2.2.2.1
  exact ⟨ha_ne, T, hT, hper_a, hper_y,
    result_energy_variations_of_period hη he3 hx₀ heos hT hper_a hper_y⟩

/-! ### 6. Third-Order Edge-of-Stability Witness and Nontrivial Periodic Energy -/

/-- Concrete third-order edge-of-stability correction
$z_2 = (-\tfrac{\eta}{2}(3\zeta - 1), \tfrac{3}{2}\eta\zeta(3\zeta - 1))$. -/
noncomputable def minimalEoSWitness3Z₂ (ζ η : ℝ) (_t₁ : ℕ) (_t₂ _t₃ : ℝ) : ValleySpace ℝ ℝ :=
  valleyPoint (-(η / 2) * (3 * ζ - 1)) ((3 / 2 : ℝ) * η * ζ * (3 * ζ - 1))

/-- Pointwise evaluation formula for `minimalEoSWitness3Z₂`. -/
@[simp]
theorem minimalEoSWitness3Z₂_apply (ζ η : ℝ) (t₁ : ℕ) (t₂ t₃ : ℝ) :
    minimalEoSWitness3Z₂ ζ η t₁ t₂ t₃ =
      valleyPoint (-(η / 2) * (3 * ζ - 1)) ((3 / 2 : ℝ) * η * ζ * (3 * ζ - 1)) := by rfl

/-- Concrete third-order edge-of-stability $\varepsilon^{3/2}$ correction $z_3(t_1)$ balancing
the cubic-timescale forcing in $y$. -/
noncomputable def minimalEoSWitness3Z₃ (ζ η : ℝ) (t₁ : ℕ) (_t₂ _t₃ : ℝ) : ValleySpace ℝ ℝ :=
  valleyPoint 0 (((1 - (-1 : ℝ) ^ t₁) / 2) * (-η * Real.sqrt 2 * (-(η / 2) * (3 * ζ - 1))))

/-- Pointwise evaluation formula for `minimalEoSWitness3Z₃`. -/
@[simp]
theorem minimalEoSWitness3Z₃_apply (ζ η : ℝ) (t₁ : ℕ) (t₂ t₃ : ℝ) :
    minimalEoSWitness3Z₃ ζ η t₁ t₂ t₃ = valleyPoint 0
      (((1 - (-1 : ℝ) ^ t₁) / 2) * (-η * Real.sqrt 2 * (-(η / 2) * (3 * ζ - 1)))) := by rfl

/-- Joint third-order non-vacuity witness: for any `ζ : ℝ` and `η > 0`, the explicit quadruple
`(minimalEoSWitnessZ₀ η, minimalEoSWitnessZ₁, minimalEoSWitness3Z₂ ζ η,
minimalEoSWitness3Z₃ ζ η)` satisfies `IsMultiscaleExpansion3 (minimalG ζ) minimalH η` and
every hypothesis of `result_energy_variations` at the edge of stability. -/
theorem isMultiscaleExpansion3_minimalEoSWitness (ζ : ℝ) {η : ℝ} (hη : 0 < η) :
    IsMultiscaleExpansion3 (minimalG ζ) minimalH η
      (minimalEoSWitnessZ₀ η) minimalEoSWitnessZ₁
      (minimalEoSWitness3Z₂ ζ η) (minimalEoSWitness3Z₃ ζ η) ∧
      (∀ t₁ t₂ t₃, valleyX (minimalEoSWitnessZ₀ η t₁ t₂ t₃) = 0) ∧
      (∀ t₁ t₂ t₃, 0 < valleyY (minimalEoSWitnessZ₀ η t₁ t₂ t₃) ∧
        η * valleyY (minimalEoSWitnessZ₀ η t₁ t₂ t₃) = 2) ∧
      (∀ t₃, valleyX (minimalEoSWitnessZ₁ 0 0 t₃) ≠ 0) := by
  have hmult : IsMultiscaleExpansion3 (minimalG ζ) minimalH η
      (minimalEoSWitnessZ₀ η) minimalEoSWitnessZ₁
      (minimalEoSWitness3Z₂ ζ η) (minimalEoSWitness3Z₃ ζ η) := by
    refine ⟨fun _ ↦ by simp only [minimalEoSWitnessZ₀_apply]; exact contDiff_const,
      fun _ ↦ by simp only [minimalEoSWitnessZ₁_apply]; exact contDiff_const,
      fun _ ↦ by simp only [minimalEoSWitness3Z₂_apply]; exact contDiff_const,
      fun _ ↦ by simp only [minimalEoSWitness3Z₃_apply]; exact continuous_const,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t₁ t₂ t₃
      have hx₀ : valleyX (minimalEoSWitnessZ₀ η t₁ t₂ t₃) = 0 := by simp
      have hrhs := (rhs_minimal_multiscaleApprox3_isLittleO ζ η
        (z₀ := minimalEoSWitnessZ₀ η) (z₁ := minimalEoSWitnessZ₁)
        (z₂ := minimalEoSWitness3Z₂ ζ η) (z₃ := minimalEoSWitness3Z₃ ζ η) hx₀).neg_left
      refine hrhs.congr' ?_ EventuallyEq.rfl
      filter_upwards with ε; simp only [neg_sub]; congr 1
      rw [multiscaleApprox3_apply, multiscaleApprox3_apply, multiscaleApprox2_apply,
        multiscaleApprox2_apply]
      have hsq : ((-1 : ℝ) ^ t₁ * Real.sqrt 2) ^ 2 = 2 := by
        rw [mul_pow, Real.sq_sqrt zero_le_two]; linear_combination 2 * neg_one_pow_sq t₁
      apply ValleySpace.ext <;>
        simp only [valleyX_sub, valleyY_sub, valleyX_add, valleyY_add, valleyX_smul,
          valleyY_smul, minimalEoSWitnessZ₀_apply, minimalEoSWitnessZ₁_apply,
          minimalEoSWitness3Z₂_apply, minimalEoSWitness3Z₃_apply,
          valleyX_valleyPoint, valleyY_valleyPoint, smul_eq_mul]
      · rw [hsq, pow_succ]; field_simp [hη.ne']; ring
      · rw [hsq, pow_succ]; ring
    · intro _ _; rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨Real.sqrt 2, ?_⟩; rintro _ ⟨t₁, rfl⟩; simp [abs_of_nonneg (Real.sqrt_nonneg 2)]
    · intro _ _; simp only [minimalEoSWitness3Z₂_apply]
      exact Bornology.isBounded_singleton.subset (by rintro _ ⟨_, rfl⟩; rfl)
    · intro _ _; rw [Metric.isBounded_iff_subset_closedBall 0]
      set K : ℝ := -η * Real.sqrt 2 * (-(η / 2) * (3 * ζ - 1))
      refine ⟨|K|, ?_⟩; rintro _ ⟨t₁, rfl⟩
      simp only [Metric.mem_closedBall, dist_zero_right, minimalEoSWitness3Z₃_apply,
        norm_valleyPoint_zero_left, Real.norm_eq_abs]
      have hc : |(1 - (-1 : ℝ) ^ t₁) / 2| ≤ 1 := by
        have h1 : |1 - (-1 : ℝ) ^ t₁| ≤ 2 :=
          (abs_sub _ _).trans (by rw [abs_one, abs_pow, abs_neg, abs_one, one_pow]; norm_num)
        rw [abs_div, show |(2 : ℝ)| = 2 from abs_of_pos two_pos]; linarith
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg K) hc
    · intro _ _; simp only [minimalEoSWitnessZ₁_apply]
      exact Bornology.isBounded_singleton.subset (by rintro _ ⟨_, rfl⟩; rfl)
    · intro _ _; simp only [minimalEoSWitness3Z₂_apply]
      exact Bornology.isBounded_singleton.subset (by rintro _ ⟨_, rfl⟩; rfl)
  refine ⟨hmult, fun _ _ _ ↦ by simp, fun _ _ _ ↦ ?_, fun _ ↦ ?_⟩
  · simp only [minimalEoSWitnessZ₀_apply, valleyY_valleyPoint]
    exact ⟨div_pos two_pos hη, by field_simp [hη.ne']⟩
  · simp only [minimalEoSWitnessZ₁_apply, pow_zero, one_mul, valleyX_valleyPoint]
    exact (Real.sqrt_pos.mpr two_pos).ne'

/-- For any $T$-periodic solution $(a_1, y_1)$ of Eq. (4.4) with $a_1(0) \ne 0$ and
strictly non-minimal energy $E_{\min} < E(a_1(0), y_1(0))$, the period average
$\langle y_1^2 \rangle_{t_2}$ is strictly positive. -/
theorem periodAverage_sq_pos_of_minimalSelfStab {η T : ℝ} (hη : 0 < η) (hT : 0 < T)
    {a₁ y₁ : ℝ → ℝ} (ha₀ : a₁ 0 ≠ 0)
    (ha : ∀ t : ℝ, HasDerivAt a₁ (η * a₁ t * y₁ t) t)
    (hy : ∀ t : ℝ, HasDerivAt y₁ (η * (1 - a₁ t ^ 2 / 2)) t)
    (hgt : minimalEnergyMin < minimalEnergy (a₁ 0) (y₁ 0)) :
    0 < periodAverage T (fun s ↦ y₁ s ^ 2) := by
  have hy_cont : Continuous y₁ := continuous_iff_continuousAt.mpr fun t ↦ (hy t).continuousAt
  have ha_ne : ∀ t : ℝ, a₁ t ≠ 0 :=
    (selfStabODE_ne_zero_and_sign (γ := η / 2) ha₀ ha
      (fun t ↦ (hy t).congr_deriv (by ring))).2.1
  have hcy : ∃ c ∈ Set.Icc (0 : ℝ) T, y₁ c ≠ 0 := by
    by_contra hno; push Not at hno
    have hev : y₁ =ᶠ[𝓝 (T / 2)] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Ioo_mem_nhds (by linarith) (by linarith))
        fun s hs ↦ hno s (Set.Ioo_subset_Icc_self hs)
    have hd0 : deriv y₁ (T / 2) = 0 := by rw [hev.deriv_eq, deriv_const]
    rw [(hy (T / 2)).deriv] at hd0
    have ha2 : a₁ (T / 2) ^ 2 = 2 := by
      have h1 : 1 - a₁ (T / 2) ^ 2 / 2 = 0 := (mul_eq_zero.mp hd0).resolve_left hη.ne'; linarith
    have hmin := (minimalEnergy_eq_min_iff (ha_ne (T / 2)) (y₁ (T / 2))).mpr
      ⟨ha2, hno (T / 2) ⟨by linarith, by linarith⟩⟩
    linarith [minimalSelfStab_energy_conserved hη.ne' ha₀ ha hy (T / 2)]
  obtain ⟨c, hc, hne⟩ := hcy
  have hint : 0 < ∫ s in (0 : ℝ)..T, y₁ s ^ 2 :=
    intervalIntegral.integral_pos hT (by fun_prop) (fun _ _ ↦ sq_nonneg _)
      ⟨c, hc, sq_pos_of_ne_zero hne⟩
  rw [periodAverage_apply, smul_eq_mul]; exact mul_pos (inv_pos.mpr hT) hint

private noncomputable def minimalSelfStabHam (p : ℝ × ℝ) : ℝ :=
  p.2 ^ 2 / 2 + (Real.exp (2 * p.1) - 1 - 2 * p.1) / 2

private noncomputable def minimalSelfStabVF (η : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (η * p.2, η * (1 - Real.exp (2 * p.1)))

private theorem norm_le_one_of_minimalSelfStabHam_eq {p : ℝ × ℝ}
    (hp : minimalSelfStabHam p = 1 / 2) : ‖p‖ ≤ 1 := by
  rcases p with ⟨q, y⟩; simp only [minimalSelfStabHam] at hp
  have hexp_ge : 0 ≤ (Real.exp (2 * q) - 1 - 2 * q) / 2 := by
    linarith [Real.add_one_le_exp (2 * q)]
  have hy : |y| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hq_exp : Real.exp (2 * q) - 2 * q ≤ 2 := by nlinarith [sq_nonneg y]
  have hq_low : -1 ≤ q := by linarith [Real.exp_pos (2 * q)]
  have hq_high : q ≤ 1 := by
    by_contra hlt; push Not at hlt
    have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have he2 : (4 : ℝ) < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    have heq : Real.exp (2 * q) = Real.exp 2 * Real.exp (2 * (q - 1)) := by
      rw [← Real.exp_add]; ring_nf
    nlinarith [Real.add_one_le_exp (2 * (q - 1))]
  rw [← dist_zero_right, Prod.dist_eq]
  simpa [Real.dist_eq] using max_le (abs_le.mpr ⟨hq_low, hq_high⟩) hy

private theorem minimalSelfStabVF_bound_and_lip {η σ : ℝ} (hη : 0 < η) (hσ : |σ| = 1) :
    let L : ℝ := η * (2 * Real.exp 4 + 1)
    ∃ Lnn : ℝ≥0, (Lnn : ℝ) = L ∧ 0 < L ∧
      (∀ p ∈ Metric.closedBall (0 : ℝ × ℝ) 2, ‖σ • minimalSelfStabVF η p‖ ≤ L) ∧
      LipschitzOnWith Lnn (fun p ↦ σ • minimalSelfStabVF η p)
        (Metric.closedBall (0 : ℝ × ℝ) 2) := by
  intro L; have hL : 0 < L := by positivity
  let Lnn : ℝ≥0 := ⟨L, hL.le⟩; have hLnn : (Lnn : ℝ) = L := rfl
  have hmem : ∀ p ∈ Metric.closedBall (0 : ℝ × ℝ) 2, |p.1| ≤ 2 ∧ |p.2| ≤ 2 := fun p hp ↦ by
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hp; simpa [Real.dist_eq] using hp
  have hb0 : ∀ p ∈ Metric.closedBall (0 : ℝ × ℝ) 2, ‖minimalSelfStabVF η p‖ ≤ L := fun p hp ↦ by
    obtain ⟨hp1, hp2⟩ := hmem p hp
    have hexp4 := Real.exp_le_exp.mpr (show 2 * p.1 ≤ 4 by linarith [(abs_le.mp hp1).2])
    have he1 : 1 ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
    have h1 : |η * p.2| ≤ L := by
      rw [abs_mul, abs_of_pos hη]; exact mul_le_mul_of_nonneg_left (by linarith) hη.le
    have h2 : |η * (1 - Real.exp (2 * p.1))| ≤ L := by
      rw [abs_mul, abs_of_pos hη]
      exact (mul_le_mul_of_nonneg_left (by
        simpa [abs_of_pos (Real.exp_pos _)] using abs_sub (1 : ℝ) (Real.exp (2 * p.1)))
        hη.le).trans (mul_le_mul_of_nonneg_left (by linarith) hη.le)
    rw [← dist_zero_right, Prod.dist_eq]
    simpa [Real.dist_eq, minimalSelfStabVF] using max_le h1 h2
  have hlip0 : LipschitzOnWith Lnn (minimalSelfStabVF η) (Metric.closedBall 0 2) :=
      fun p hp q hq ↦ by
    obtain ⟨hp1, _⟩ := hmem p hp; obtain ⟨hq1, _⟩ := hmem q hq
    have hdp1 : |p.1 - q.1| ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_left _ _
    have hdp2 : |p.2 - q.2| ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_right _ _
    have hmvt : |Real.exp (2 * q.1) - Real.exp (2 * p.1)| ≤ 2 * Real.exp 4 * |p.1 - q.1| := by
      have hd : ∀ x : ℝ, HasDerivAt (fun r : ℝ ↦ Real.exp (2 * r)) (2 * Real.exp (2 * x)) x :=
        fun x ↦ (((hasDerivAt_id' x).const_mul 2).exp).congr_deriv (by ring)
      simpa [Real.norm_eq_abs, abs_sub_comm q.1 p.1] using
        (convex_Icc (-2 : ℝ) 2).norm_image_sub_le_of_norm_deriv_le (C := 2 * Real.exp 4)
          (fun x _ ↦ (hd x).differentiableAt) (fun x hx ↦ by
            rw [(hd x).deriv, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos,
              abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hx.2])) two_pos.le)
          (abs_le.mp hp1) (abs_le.mp hq1)
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul Lnn.coe_nonneg]
    refine ENNReal.ofReal_le_ofReal (by
      rw [Prod.dist_eq, max_le_iff, hLnn]; simp only [Real.dist_eq, minimalSelfStabVF]
      refine ⟨?_, ?_⟩
      · rw [← mul_sub, abs_mul, abs_of_pos hη]
        exact (mul_le_mul_of_nonneg_left hdp2 hη.le).trans (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right hη.le (by linarith [Real.exp_pos (4 : ℝ)])) dist_nonneg)
      · rw [show η * (1 - Real.exp (2 * p.1)) - η * (1 - Real.exp (2 * q.1)) =
            η * (Real.exp (2 * q.1) - Real.exp (2 * p.1)) by ring, abs_mul, abs_of_pos hη]
        exact ((mul_le_mul_of_nonneg_left hmvt hη.le).trans
          (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hdp1 (by positivity))).trans
          (mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith) dist_nonneg))
  refine ⟨Lnn, rfl, hL,
    fun p hp ↦ by rw [norm_smul, Real.norm_eq_abs, hσ, one_mul]; exact hb0 p hp,
    fun p hp q hq ↦ ?_⟩
  simp_rw [edist_dist]; rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, hσ, one_mul,
    ← dist_eq_norm]; simp_rw [← edist_dist]; exact hlip0 hp hq

private theorem minimalSelfStab_halfLine {η σ : ℝ} (hη : 0 < η) (hσ : |σ| = 1)
    {xInit : ℝ × ℝ} (hxInit : minimalSelfStabHam xInit = 1 / 2) :
    ∃ α : ℝ → ℝ × ℝ, α 0 = xInit ∧
      ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt α (σ • minimalSelfStabVF η (α t)) (Set.Ici 0) t ∧
          minimalSelfStabHam (α t) = 1 / 2 := by
  obtain ⟨Lnn, hLnn, hL, hb, hlip⟩ := minimalSelfStabVF_bound_and_lip hη hσ
  set L : ℝ := η * (2 * Real.exp 4 + 1); set δ : ℝ := 1 / L; have hδ : 0 < δ := one_div_pos.mpr hL
  have hlt_n : ∀ m : ℕ, (m : ℝ) * δ < ((m + 1 : ℕ) : ℝ) * δ :=
    fun m ↦ mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self m) hδ
  have hle_n : ∀ m : ℕ, (m : ℝ) * δ ≤ ((m + 1 : ℕ) : ℝ) * δ := fun m ↦ (hlt_n m).le
  let S := {p : ℝ × ℝ // minimalSelfStabHam p = 1 / 2}
  have hcons : ∀ (a b : ℝ), a ≤ b → ∀ (α : ℝ → ℝ × ℝ),
      (∀ t ∈ Set.Icc a b, HasDerivWithinAt α (σ • minimalSelfStabVF η (α t)) (Set.Icc a b) t) →
      minimalSelfStabHam (α a) = 1 / 2 →
      ∀ t ∈ Set.Icc a b, minimalSelfStabHam (α t) = 1 / 2 := fun a b hab α hα ha t ht ↦ by
    have hH : ∀ s ∈ Set.Icc a b,
        HasDerivWithinAt (fun r ↦ minimalSelfStabHam (α r)) 0 (Set.Icc a b) s := fun s hs ↦ by
      have hq : HasDerivWithinAt (fun r ↦ (α r).1) (σ * (η * (α s).2)) (Set.Icc a b) s :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
          (hα s hs)).congr_deriv (by simp [minimalSelfStabVF, smul_eq_mul])
      have hy : HasDerivWithinAt (fun r ↦ (α r).2)
          (σ * (η * (1 - Real.exp (2 * (α s).1)))) (Set.Icc a b) s :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
          (hα s hs)).congr_deriv (by simp [minimalSelfStabVF, smul_eq_mul])
      simp only [minimalSelfStabHam, sq]
      exact (((hy.fun_mul hy).div_const 2).fun_add ((((hq.const_mul 2).exp.sub_const 1).sub
        (hq.const_mul 2)).div_const 2)).congr_deriv (by ring)
    have hle := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hH
      (fun _ _ ↦ by simp) ⟨le_rfl, hab⟩ ht
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle; exact hle.trans ha
  let step : (n : ℕ) → (p : S) → {α : ℝ → ℝ × ℝ // α ((n : ℝ) * δ) = p.1 ∧
      (∀ t ∈ Set.Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ),
        HasDerivWithinAt α (σ • minimalSelfStabVF η (α t))
          (Set.Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ)) t) ∧
      minimalSelfStabHam (α (((n + 1 : ℕ) : ℝ) * δ)) = 1 / 2} := fun n p ↦ by classical
    have hpl : IsPicardLindelof (fun _ q ↦ σ • minimalSelfStabVF η q)
        (tmin := (n : ℝ) * δ) (tmax := ((n + 1 : ℕ) : ℝ) * δ)
        ⟨(n : ℝ) * δ, ⟨le_rfl, hle_n n⟩⟩ 0 2 1 Lnn Lnn := by
      refine IsPicardLindelof.of_time_independent (fun p hp ↦ hLnn.symm ▸ hb p hp) hlip ?_
      rw [show max (((n + 1 : ℕ) : ℝ) * δ - (n : ℝ) * δ) ((n : ℝ) * δ - (n : ℝ) * δ) = δ by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_sub_cancel_left, sub_self,
          max_eq_left hδ.le], hLnn, show ((2 : ℝ≥0) : ℝ) = 2 by rfl,
        show ((1 : ℝ≥0) : ℝ) = 1 by rfl]
      dsimp only [δ]; rw [mul_one_div, div_self hL.ne']; norm_num
    have hex := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt
      (by simpa [Metric.mem_closedBall, dist_zero_right] using
        norm_le_one_of_minimalSelfStabHam_eq p.2)
    let α := Classical.choose hex; have hα := Classical.choose_spec hex
    have hα0 : α ((n : ℝ) * δ) = p.1 := hα.1
    exact ⟨α, hα0, hα.2, hcons _ _ (hle_n n) α hα.2 (by rw [hα0]; exact p.2) _ ⟨hle_n n, le_rfl⟩⟩
  let seq : ℕ → S := Nat.rec ⟨xInit, hxInit⟩ fun n p ↦
    ⟨(step n p).1 (((n + 1 : ℕ) : ℝ) * δ), (step n p).2.2.2⟩
  let seg : ℕ → ℝ → ℝ × ℝ := fun n ↦ (step n (seq n)).1
  let Φ : ℝ → ℝ × ℝ := fun t ↦ seg ⌊t / δ⌋₊ t
  have hΦ0 : Φ 0 = xInit := by
    dsimp only [Φ, seg]; rw [show ⌊(0 : ℝ) / δ⌋₊ = 0 by simp]
    simpa [seq] using (step 0 (seq 0)).2.1
  refine ⟨Φ, hΦ0, fun t ht ↦ ?_⟩
  set n : ℕ := ⌊t / δ⌋₊
  have hn_le : (n : ℝ) * δ ≤ t := (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg ht hδ.le))
  have ht_lt : t < ((n + 1 : ℕ) : ℝ) * δ := by
    rw [Nat.cast_add, Nat.cast_one]; exact (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (t / δ))
  have hmem_t : t ∈ Set.Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ) := ⟨hn_le, ht_lt.le⟩
  have hH_t : minimalSelfStabHam (Φ t) = 1 / 2 := hcons _ _ (hle_n n) (seg n)
    (step n (seq n)).2.2.1 (by dsimp only [seg]; rw [(step n (seq n)).2.1]; exact (seq n).2)
    t hmem_t
  have hfloor_eq : ∀ {m : ℕ} {s : ℝ}, s ∈ Set.Ico ((m : ℝ) * δ) (((m + 1 : ℕ) : ℝ) * δ) →
      Φ s = seg m s := fun {m s} hs ↦ by
    have hm : ⌊s / δ⌋₊ = m := (Nat.floor_eq_iff (div_nonneg (le_trans (by positivity) hs.1)
      hδ.le)).mpr ⟨(le_div_iff₀ hδ).mpr hs.1,
        by rw [← Nat.cast_one, ← Nat.cast_add]; exact (div_lt_iff₀ hδ).mpr hs.2⟩
    dsimp only [Φ]; rw [hm]
  refine ⟨?_, hH_t⟩
  rcases lt_or_eq_of_le hn_le with hgt | h_eq
  · exact (((step n (seq n)).2.2.1 t hmem_t).hasDerivAt
      (Icc_mem_nhds hgt ht_lt)).congr_of_eventuallyEq (Filter.eventually_of_mem
        (Ioo_mem_nhds hgt ht_lt) fun s hs ↦ hfloor_eq ⟨hs.1.le, hs.2⟩) |>.hasDerivWithinAt
  · rcases eq_or_ne n 0 with hn0 | hn0
    · have ht0 : t = 0 := by rw [hn0, Nat.cast_zero, zero_mul] at h_eq; exact h_eq.symm
      have h0 := ((step 0 (seq 0)).2.2.1 0 ⟨by simp, by positivity⟩).mono (fun s hs ↦
        ⟨by simpa using hs.1, by simpa using hs.2.le⟩ :
          Set.Ico (0 : ℝ) δ ⊆ Set.Icc ((0 : ℕ) * δ) (((0 + 1 : ℕ) : ℝ) * δ))
      have hs0 : seg 0 0 = xInit := by dsimp only [seg]; simpa [seq] using (step 0 (seq 0)).2.1
      rw [ht0, hΦ0, ← hs0]
      exact (h0.congr_of_eventuallyEq_of_mem (Filter.eventually_of_mem self_mem_nhdsWithin
        fun s hs ↦ hfloor_eq ⟨by simpa using hs.1, by simpa using hs.2⟩)
        ⟨le_rfl, hδ⟩).mono_of_mem_nhdsWithin (Ico_mem_nhdsGE hδ)
    · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      have htm : t = ((m + 1 : ℕ) : ℝ) * δ := by rw [← h_eq, hm_eq]
      have hlt_m : (m : ℝ) * δ < t := htm ▸ hlt_n m
      have hlt_s : t < ((m + 1 + 1 : ℕ) : ℝ) * δ := htm ▸ hlt_n (m + 1)
      have hΦt : Φ t = seg (m + 1) t := by dsimp only [Φ]; rw [show ⌊t / δ⌋₊ = m + 1 from hm_eq]
      have h_join : seg (m + 1) t = seg m t := by
        dsimp only [seg]; rw [htm]; exact (step (m + 1) (seq (m + 1))).2.1
      dsimp only [seg] at hΦt h_join
      have h_right := ((((step (m + 1) (seq (m + 1))).2.2.1 t ⟨htm.ge, hlt_s.le⟩).mono
        (fun s hs ↦ ⟨htm ▸ hs.1, hs.2.le⟩ : Set.Ico t (((m + 1 + 1 : ℕ) : ℝ) * δ) ⊆
          Set.Icc (((m + 1 : ℕ) : ℝ) * δ)
            (((m + 1 + 1 : ℕ) : ℝ) * δ))).congr_of_eventuallyEq_of_mem
        (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ hfloor_eq ⟨htm ▸ hs.1, hs.2⟩)
        ⟨le_rfl, hlt_s⟩).mono_of_mem_nhdsWithin (Ico_mem_nhdsGE hlt_s)
      have h_l_ev : Set.EqOn Φ (seg m) (Set.Ioc ((m : ℝ) * δ) t) := fun s hs ↦ by
        rcases lt_or_eq_of_le (htm ▸ hs.2) with hslt | rfl
        · exact hfloor_eq ⟨hs.1.le, hslt⟩
        · exact (hfloor_eq ⟨le_rfl, hlt_n (m + 1)⟩).trans (step (m + 1) (seq (m + 1))).2.1
      have h_left := ((((step m (seq m)).2.2.1 t ⟨hlt_m.le, htm.le⟩).mono
        (fun s hs ↦ ⟨hs.1.le, htm ▸ hs.2⟩ : Set.Ioc ((m : ℝ) * δ) t ⊆
          Set.Icc ((m : ℝ) * δ) (((m + 1 : ℕ) : ℝ) * δ))).congr_of_eventuallyEq_of_mem
        (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ h_l_ev hs)
        ⟨hlt_m, le_rfl⟩).mono_of_mem_nhdsWithin (Ioc_mem_nhdsLE hlt_m)
      rw [← hΦt] at h_right; rw [← h_join, ← hΦt] at h_left
      exact ((h_left.union h_right).hasDerivAt (by simp [Set.Iic_union_Ici])).hasDerivWithinAt

/-- Existence of a genuine non-constant periodic solution $(a_1, y_1)$ to Eq. (4.4)
with initial state $(a_1(0), y_1(0)) = (\sqrt{2}, 1)$ and strictly positive period average
$\langle y_1^2 \rangle_{t_2} > 0$, witnessing that the factor $\langle y_1^2 \rangle_{t_2}$ in
`result_energy_variations` can be non-zero. -/
theorem exists_nontrivial_minimalSelfStab_periodic {η : ℝ} (hη : 0 < η) :
    ∃ a₁ y₁ : ℝ → ℝ, ∃ T > 0,
      a₁ 0 = Real.sqrt 2 ∧ y₁ 0 = 1 ∧
      (∀ t : ℝ, HasDerivAt a₁ (η * a₁ t * y₁ t) t) ∧
      (∀ t : ℝ, HasDerivAt y₁ (η * (1 - a₁ t ^ 2 / 2)) t) ∧
      Function.Periodic a₁ T ∧ Function.Periodic y₁ T ∧
      0 < periodAverage T (fun s ↦ y₁ s ^ 2) := by
  have hx0 : minimalSelfStabHam ((0 : ℝ), (1 : ℝ)) = 1 / 2 := by simp [minimalSelfStabHam]
  obtain ⟨Φp, hΦp0, hΦp⟩ := minimalSelfStab_halfLine hη (by norm_num : |(1 : ℝ)| = 1) hx0
  obtain ⟨Φm, hΦm0, hΦm⟩ := minimalSelfStab_halfLine hη (by norm_num : |(-1 : ℝ)| = 1) hx0
  let Φ : ℝ → ℝ × ℝ := fun t ↦ if 0 ≤ t then Φp t else Φm (-t)
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ (minimalSelfStabVF η (Φ t)) t := fun t ↦ by
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · have hd := (hΦm (-t) (show (0 : ℝ) ≤ -t by linarith)).1.hasDerivAt
        (Ici_mem_nhds (show (0 : ℝ) < -t by linarith))
      refine ((hd.scomp t (hasDerivAt_neg t)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ by
          dsimp only [Φ]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs))).congr_deriv
        (by dsimp only [Φ]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt), smul_smul]
            norm_num)
    · have hΦ0 : Φ 0 = Φp 0 := ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h
      have h_r : HasDerivWithinAt Φ (minimalSelfStabVF η (Φ 0)) (Set.Ici 0) 0 :=
        (show HasDerivWithinAt Φp (minimalSelfStabVF η (Φ 0)) (Set.Ici 0) 0 by
          simpa [hΦ0] using (hΦp 0 le_rfl).1).congr_of_eventuallyEq_of_mem
          (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ by
            dsimp only [Φ]; exact ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Ici.mp hs) h)
          le_rfl
      have h_l : HasDerivWithinAt Φ (minimalSelfStabVF η (Φ 0)) (Set.Iic 0) 0 := by
        have hΦm_neg0 : HasDerivWithinAt Φm ((-1 : ℝ) • minimalSelfStabVF η (Φm (-0)))
            (Set.Ici 0) (-0) := by rw [neg_zero]; exact (hΦm 0 le_rfl).1
        have h0 : HasDerivWithinAt (fun s : ℝ ↦ Φm (-s))
            (minimalSelfStabVF η (Φ 0)) (Set.Iic 0) 0 :=
          (hΦm_neg0.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt
            (fun s hs ↦ show (0 : ℝ) ≤ -s by linarith [Set.mem_Iic.mp hs])).congr_deriv (by
              rw [hΦ0, hΦp0, neg_zero, hΦm0, smul_smul]; norm_num)
        refine h0.congr_of_eventuallyEq_of_mem (Filter.eventually_of_mem self_mem_nhdsWithin
          fun s hs ↦ ?_) le_rfl
        dsimp only [Φ]; rcases lt_or_eq_of_le (Set.mem_Iic.mp hs) with hlt | rfl
        · exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), neg_zero, hΦp0, hΦm0]
      exact (h_l.union h_r).hasDerivAt (by simp [Set.Iic_union_Ici])
    · have hd := (hΦp t hgt.le).1.hasDerivAt (Ici_mem_nhds hgt); simp only [one_smul] at hd
      refine (hd.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ by
        dsimp only [Φ]; exact ite_eq_left_iff.mpr fun h ↦ absurd hs.le h)).congr_deriv ?_
      dsimp only [Φ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt.le h]
  let a₁ : ℝ → ℝ := fun t ↦ Real.sqrt 2 * Real.exp (Φ t).1; let y₁ : ℝ → ℝ := fun t ↦ (Φ t).2
  have ha₀ : a₁ 0 = Real.sqrt 2 := by simp [a₁, Φ, hΦp0]
  have hy₀ : y₁ 0 = 1 := by simp [y₁, Φ, hΦp0]
  have ha₁ : ∀ t : ℝ, HasDerivAt a₁ (η * a₁ t * y₁ t) t := fun t ↦
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      (hΦ_deriv t)).exp.const_mul (Real.sqrt 2)).congr_deriv (by
        simp only [a₁, y₁, minimalSelfStabVF, Function.comp_def, ContinuousLinearMap.coe_fst']
        ring)
  have hy₁ : ∀ t : ℝ, HasDerivAt y₁ (η * (1 - a₁ t ^ 2 / 2)) t := fun t ↦ by
    refine ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      (hΦ_deriv t)).congr_deriv ?_
    rw [show a₁ t ^ 2 / 2 = Real.exp (2 * (Φ t).1) by
      dsimp only [a₁]; rw [mul_pow, Real.sq_sqrt zero_le_two, ← Real.exp_nat_mul]; ring_nf]
    simp [minimalSelfStabVF]
  have ha₀_ne : a₁ 0 ≠ 0 := by rw [ha₀]; exact (Real.sqrt_pos.mpr two_pos).ne'
  have hgt : minimalEnergyMin < minimalEnergy (a₁ 0) (y₁ 0) := by
    rw [ha₀, hy₀, minimalEnergy_apply, minimalEnergyMin_def, Real.sq_sqrt zero_le_two]
    norm_num; linarith
  obtain ⟨T, hT, hper_a, hper_y⟩ := minimalSelfStab_periodic hη ha₀_ne ha₁ hy₁
  exact ⟨a₁, y₁, T, hT, ha₀, hy₀, ha₁, hy₁, hper_a, hper_y,
    periodAverage_sq_pos_of_minimalSelfStab hη hT ha₀_ne ha₁ hy₁ hgt⟩

end Papers.arxiv_2609_01034
