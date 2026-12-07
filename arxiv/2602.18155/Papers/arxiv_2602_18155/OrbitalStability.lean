module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masashi Aiki, Mitsuo Higaki, "Stability of
   the Shape for Circular Vortex Filaments under Non-Symmetric Perturbations", arXiv:2602.18155
   (v3), https://arxiv.org/abs/2602.18155. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.VortexFilament.FlowWellPosedness
public import Papers.arxiv_2602_18155.Basic
public import Papers.arxiv_2602_18155.LowModes
public import Papers.arxiv_2602_18155.ZeroMode

/-!
# Orbital Stability of Circular Vortex Filaments and Tilted Optimality Example

Main global-in-time orbital stability theorems (Theorem 1.1) for circular vortex filaments
under general non-symmetric perturbations governed by the periodic Localized Induction Equation
on $\mathbb{T}_{2\pi R}$ without any smallness assumption, together with the concrete tilted
circular filament example (Subsection 2.4) demonstrating joint satisfiability of the hypotheses
and optimality of the $O((d_1 + d_2) t)$ zero-mode drift estimate.

Both `orbitalStability_of_isPeriodicBinormalSolution` and the full well-posedness theorem
`orbitalStability_circularFilament` (invoking Tani--Nishiyama global existence
`VortexFilament.taniNishiyama_exists_periodicBinormalSolution`) as well as all tilted-filament
optimality results compile under standard Lean axioms.

## Main declarations

- **Main orbital stability theorems (Theorem 1.1)**:
  `Papers.arxiv_2602_18155.orbitalStability_of_isPeriodicBinormalSolution`,
  `Papers.arxiv_2602_18155.orbitalStability_circularFilament`.
- **Tilted circular vortex filament (Subsection 2.4)**:
  `Papers.arxiv_2602_18155.tiltedCircularProfile`,
  `Papers.arxiv_2602_18155.tiltedCircularEvolution`,
  `Papers.arxiv_2602_18155.isRealPeriodic_tiltedCircularProfile`,
  `Papers.arxiv_2602_18155.isArclengthPeriodicCurve_tiltedCircularProfile`,
  `Papers.arxiv_2602_18155.isPeriodicBinormalSolution_tiltedCircularEvolution`,
  `Papers.arxiv_2602_18155.tiltedCircularEvolution_eq_taniNishiyamaSolution`,
  `Papers.arxiv_2602_18155.fluidImpulse_tiltedCircularProfile`,
  `Papers.arxiv_2602_18155.fluidImpulse_tiltedCircularEvolution`,
  `Papers.arxiv_2602_18155.projHigh_two_tiltedCircularProfile`,
  `Papers.arxiv_2602_18155.projHigh_two_tiltedCircularProfile_sub_circularProfile`,
  `Papers.arxiv_2602_18155.relativeEnergy_tiltedCircularProfile_sub_circularProfile`,
  `Papers.arxiv_2602_18155.norm_fluidImpulse_tiltedCircularProfile_sub`,
  `Papers.arxiv_2602_18155.realRep_tiltedCircularEvolution_sub_circularEvolution`,
  `Papers.arxiv_2602_18155.norm_realRep_tiltedCircularEvolution_sub_sq`,
  `Papers.arxiv_2602_18155.sup_norm_realRep_tiltedCircularEvolution_sub`,
  `Papers.arxiv_2602_18155.norm_zeroModeVec_tiltedCircularEvolution_sub`,
  `Papers.arxiv_2602_18155.tiltedCircular_joint_nonvacuity_and_optimality`,
  `Papers.arxiv_2602_18155.orbitalStability_constant_ge_inv_pi_mul_cube`,
  `Papers.arxiv_2602_18155.orbitalStability_circularFilament_constant_ge`.

## Source correspondence

- Source manuscript: `v3_arXiv_Manuscript.tex` (`arXiv:2602.18155v3`):
  - Section 1, Theorem 1.1 (lines 274--304): global orbital stability bound (1.3) and
    linear-in-time drift bound (1.4) in terms of $d_1 = |\mathbf{P}[\mathbf{x}_0] -
    \pi R^2 \mathbf{e}_3|$ and $d_2 = \|\boldsymbol{\varphi}_{0ss}\|^2 -
    R^{-2}\|\boldsymbol{\varphi}_{0s}\|^2$, without any smallness assumption.
  - Subsection 2.4 (lines 893--1008): assembly of (1.3) and (1.4), tilted circular vortex
    filament $\mathbf{x}^\alpha = Q^\alpha_y \mathbf{x}^R$, explicit perturbation formula,
    $L^\infty$ norm identity, and optimality of (1.4).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_18155

open Complex Matrix Real TauCeti TauCeti.CircleSobolev VortexFilament

local notation "E₃" => EuclideanSpace ℂ (Fin 3)
local notation "R₃" => EuclideanSpace ℝ (Fin 3)

private lemma pos_radius_of_fact (R : ℝ) [hL : Fact (0 < 2 * π * R)] : 0 < R :=
  pos_of_mul_pos_right hL.out (by positivity)

/-! ### 1. Main Orbital Stability Theorems -/

section MainTheorems

/-- **Conditional global-in-time orbital stability**: for any radius $R > 0$, there exists a
constant $C > 0$ such that for every real-periodic arclength-parametrized initial curve
$\mathbf{x}_0 \in H^4(\mathbb{T}_{2\pi R})$ and every periodic binormal curvature flow solution
$\mathbf{x}$ with $\mathbf{x}(0) = \mathbf{x}_0$ (without any smallness assumption), both the
orbital stability bound $\mathrm{dist}(\mathbf{x}(t), \Sigma) \le C \sqrt{d_1 + d_2}$ and the
linear-in-time zero-mode drift bound $|\mathcal{P}_0(\mathbf{x}(t) - \mathbf{x}^R(t) -
\mathbf{x}_0)| \le C (d_1 + d_2) t$ hold for all $t \ge 0$. -/
theorem orbitalStability_of_isPeriodicBinormalSolution (R : ℝ) [Fact (0 < 2 * π * R)] :
    ∃ C > 0, ∀ (x : ℝ → CircleSobolev 4 E₃) (x₀ : CircleSobolev 4 E₃),
      IsPeriodicBinormalSolution (2 * π * R) x x₀ →
      IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 4) x₀ →
      let d₁ := ‖fluidImpulse (2 * π * R)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) x₀) -
            (π * R ^ 2) • e3Basis 2‖
      let d₂ := relativeEnergy R
          (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x₀ - circularProfile R 4))
      ∀ {t : ℝ}, 0 ≤ t →
        orbitalDist R (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x t)) ≤
            C * Real.sqrt (d₁ + d₂) ∧
          ‖zeroModeVec (projZero (x t - circularEvolution R t - x₀))‖ ≤ C * (d₁ + d₂) * t := by
  have hR : 0 < R := pos_radius_of_fact R
  obtain ⟨C_zero, hC_zero, h_zero⟩ := norm_zeroModeVec_sub_circularEvolution_sub_init_le R
  let c_pm1 : ℝ := (∑ j : Fin 3, (1 / R) ^ (2 * j.1)) * (4 * R)
  let c_hi : ℝ := (4 / 3) * (R ^ 4 + R ^ 2 + 1)
  let c_orb : ℝ := max c_pm1 c_hi
  have hc_hi_pos : 0 < c_hi := by
    dsimp [c_hi]
    nlinarith [sq_nonneg (R ^ 2), sq_nonneg R]
  have hc_orb_pos : 0 < c_orb := lt_of_lt_of_le hc_hi_pos (le_max_right _ _)
  let C : ℝ := max (Real.sqrt c_orb) C_zero
  have hC : 0 < C := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  refine ⟨C, hC, fun x x₀ hsol harc {t} ht ↦ ⟨?_, ?_⟩⟩
  · let d₁ := ‖fluidImpulse (2 * π * R)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) x₀) -
          (π * R ^ 2) • e3Basis 2‖
    let d₂ := relativeEnergy R
        (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x₀ - circularProfile R 4))
    have hd₁_nn : 0 ≤ d₁ := norm_nonneg _
    have hd₂_nn : 0 ≤ d₂ := relativeEnergy_nonneg R _
    have hdecomp := orbitalDist_sq_eq_pm1OrbitalDistH2_sq_add_highMode R (hsol.isRealPeriodic ht)
    have h1 := pm1OrbitalDistH2_sq_le R hsol harc ht
    have h2 := highModePerturb_hmNorm_sq_le_relativeEnergy R hsol harc ht
    have hsq :
        orbitalDist R (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x t)) ^ 2 ≤
          (C * Real.sqrt (d₁ + d₂)) ^ 2 := by
      calc orbitalDist R (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x t)) ^ 2
          = pm1OrbitalDistH2 R
                (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (pm1ModePerturb R x t)) ^ 2 +
              hmNorm (2 * π * R) 2
                (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (highModePerturb R x t)) ^ 2 :=
            hdecomp
        _ ≤ c_pm1 * d₁ + c_hi * d₂ := add_le_add h1 h2
        _ ≤ c_orb * d₁ + c_orb * d₂ := add_le_add
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hd₁_nn)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hd₂_nn)
        _ = (Real.sqrt c_orb) ^ 2 * (d₁ + d₂) := by
            rw [Real.sq_sqrt hc_orb_pos.le]; ring
        _ ≤ C ^ 2 * (d₁ + d₂) := by
            refine mul_le_mul_of_nonneg_right ?_ (add_nonneg hd₁_nn hd₂_nn)
            exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2
        _ = (C * Real.sqrt (d₁ + d₂)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (add_nonneg hd₁_nn hd₂_nn)]
    exact (pow_le_pow_iff_left₀ (orbitalDist_nonneg R _)
      (mul_nonneg hC.le (Real.sqrt_nonneg _)) two_ne_zero).mp hsq
  · rw [zeroModeVec_projZero]
    let d₁ := ‖fluidImpulse (2 * π * R)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) x₀) -
          (π * R ^ 2) • e3Basis 2‖
    let d₂ := relativeEnergy R
        (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x₀ - circularProfile R 4))
    have hz := h_zero x x₀ hsol harc ht
    have hC_ge : C_zero ≤ C := le_max_right _ _
    have hdt : 0 ≤ (d₁ + d₂) * t :=
      mul_nonneg (add_nonneg (norm_nonneg _) (relativeEnergy_nonneg R _)) ht
    calc ‖zeroModeVec (x t - circularEvolution R t - x₀)‖
        ≤ C_zero * (d₁ + d₂) * t := hz
      _ = C_zero * ((d₁ + d₂) * t) := by ring
      _ ≤ C * ((d₁ + d₂) * t) := mul_le_mul_of_nonneg_right hC_ge hdt
      _ = C * (d₁ + d₂) * t := by ring

/-- **Main Theorem (Theorem 1.1)**: global-in-time orbital stability of the circular vortex
filament $\mathbf{x}^R$ under general non-symmetric perturbations without any smallness
assumption. For any radius $R > 0$, there exists $C > 0$ such that for any real-periodic
arclength-parametrized initial curve $\mathbf{x}_0 \in H^4(\mathbb{T}_{2\pi R})$, the unique
global-in-time solution $\mathbf{x}$ of the periodic Localized Induction Equation satisfies
$\mathrm{dist}(\mathbf{x}(t), \Sigma) \le C \sqrt{d_1 + d_2}$ and
$|\mathcal{P}_0(\mathbf{x}(t) - \mathbf{x}^R(t) - \mathbf{x}_0)| \le C (d_1 + d_2) t$ for all
$t \ge 0$, where $d_1 = |\mathbf{P}[\mathbf{x}_0] - \pi R^2 \mathbf{e}_3|$ and
$d_2 = \|\boldsymbol{\varphi}_{0ss}\|^2 - R^{-2}\|\boldsymbol{\varphi}_{0s}\|^2$. -/
theorem orbitalStability_circularFilament (R : ℝ) [Fact (0 < 2 * π * R)] :
    ∃ C > 0, ∀ (x₀ : CircleSobolev 4 E₃)
      (hreal : IsRealPeriodic x₀)
      (harc : IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 4) x₀),
      let x := taniNishiyamaSolution (2 * π * R) hreal harc
      let d₁ := ‖fluidImpulse (2 * π * R)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) x₀) -
            (π * R ^ 2) • e3Basis 2‖
      let d₂ := relativeEnergy R
          (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x₀ - circularProfile R 4))
      IsPeriodicBinormalSolution (2 * π * R) x x₀ ∧
        (∀ y : ℝ → CircleSobolev 4 E₃,
          IsPeriodicBinormalSolution (2 * π * R) y x₀ → Set.EqOn y x (Set.Ici (0 : ℝ))) ∧
        (∀ {t : ℝ}, 0 ≤ t →
          orbitalDist R (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x t)) ≤
              C * Real.sqrt (d₁ + d₂) ∧
            ‖zeroModeVec (projZero (x t - circularEvolution R t - x₀))‖ ≤ C * (d₁ + d₂) * t) := by
  obtain ⟨C, hC, hstab⟩ := orbitalStability_of_isPeriodicBinormalSolution R
  refine ⟨C, hC, fun x₀ hreal harc ↦ ?_⟩
  let x := taniNishiyamaSolution (2 * π * R) hreal harc
  have hx : IsPeriodicBinormalSolution (2 * π * R) x x₀ :=
    isPeriodicBinormalSolution_taniNishiyamaSolution (2 * π * R) hreal harc
  refine ⟨hx, fun y hy t (ht : 0 ≤ t) ↦ eq_taniNishiyamaSolution (2 * π * R) hreal harc hy ht,
    fun {t} ht ↦ hstab x x₀ hx harc ht⟩

end MainTheorems

/-! ### 2. Concrete Tilted Circular Filament Example and Optimality of the Drift Estimate -/

section TiltedCircularExample

private lemma rotY_zero_eq : rotY 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma rotY_e3Basis_zero (α : ℝ) :
    matMulR3 (rotY α) (e3Basis 0) = Real.cos α • e3Basis 0 - Real.sin α • e3Basis 2 := by
  ext i
  fin_cases i <;> simp

private lemma rotY_e3Basis_one (α : ℝ) :
    matMulR3 (rotY α) (e3Basis 1) = e3Basis 1 := by
  ext i
  fin_cases i <;> simp

private lemma inclusion_circularProfile {s t : ℝ} (h : t ≤ s) (R : ℝ) :
    CircleSobolev.inclusion h (circularProfile R s) = circularProfile R t :=
  CircleSobolev.ext (funext fun n ↦ by simp)

private lemma projHigh_two_circularProfile (R s : ℝ) :
    projHigh 2 (circularProfile R s) = 0 := by
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  classical
  simp only [coeff_projHigh, Set.indicator_apply, Set.mem_ofPred_eq, coeff_circularProfile,
    coeff_zero, Pi.zero_apply]
  rcases eq_or_ne n 1 with rfl | hn1
  · simp
  · rcases eq_or_ne n (-1) with rfl | hnm1
    · simp
    · simp [hn1, hnm1]

private lemma matMulSobolevC3_single (Q : Matrix (Fin 3) (Fin 3) ℝ) {s : ℝ} (n : ℤ) (v : E₃) :
    matMulSobolevC3 Q (CircleSobolev.single (s := s) n v) =
      CircleSobolev.single n (matMulC3 Q v) := by
  refine CircleSobolev.ext (funext fun k ↦ ?_)
  rcases eq_or_ne k n with rfl | hk <;> simp [*]

private lemma sin_sq_add_cos_sub_one_sq (α : ℝ) :
    Real.sin α ^ 2 + (Real.cos α - 1) ^ 2 = 4 * Real.sin (α / 2) ^ 2 := by
  have hcos : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (α / 2)
    have h2 := Real.cos_sq_add_sin_sq (α / 2)
    rw [show 2 * (α / 2) = α by ring] at h1
    linarith
  have hcs := Real.cos_sq_add_sin_sq α
  nlinarith

private lemma norm_sin_e0_add_cos_sub_one_e2 (α : ℝ) :
    ‖Real.sin α • e3Basis 0 + (Real.cos α - 1) • e3Basis 2‖ = 2 * |Real.sin (α / 2)| := by
  have hsq :
      ‖Real.sin α • e3Basis 0 + (Real.cos α - 1) • e3Basis 2‖ ^ 2 =
        (2 * |Real.sin (α / 2)|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e3Basis_apply,
      ite_true, ite_false, Fin.reduceEq, mul_one, mul_zero, add_zero, zero_add]
    rw [zero_pow two_ne_zero, add_zero, mul_pow, sq_abs, sin_sq_add_cos_sub_one_sq]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Tilted circular filament initial profile $\mathbf{x}^\alpha_0 = Q^\alpha_y \mathbf{x}^R_0$
obtained by rotating the standard circular profile by angle $\alpha$ around the $y$-axis. -/
noncomputable def tiltedCircularProfile (R α : ℝ) : CircleSobolev 4 E₃ :=
  matMulSobolevC3 (rotY α) (circularProfile R 4)

theorem tiltedCircularProfile_def (R α : ℝ) :
    tiltedCircularProfile R α = matMulSobolevC3 (rotY α) (circularProfile R 4) := by
  rfl

@[simp] theorem tiltedCircularProfile_zero (R : ℝ) :
    tiltedCircularProfile R 0 = circularProfile R 4 := by
  rw [tiltedCircularProfile_def, rotY_zero_eq, matMulSobolevC3_one, ContinuousLinearMap.id_apply]

/-- The tilted circular filament initial profile is real-valued periodic. -/
theorem isRealPeriodic_tiltedCircularProfile (R α : ℝ) :
    IsRealPeriodic (tiltedCircularProfile R α) :=
  (isRealPeriodic_circularProfile R 4).matMulSobolevC3 (rotY α)

/-- The tilted circular filament initial profile is unit-speed arclength-parametrized. -/
theorem isArclengthPeriodicCurve_tiltedCircularProfile (R α : ℝ) [Fact (0 < 2 * π * R)] :
    IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 4)
      (tiltedCircularProfile R α) := by
  rw [isArclengthPeriodicCurve_iff]
  intro θ
  rw [tiltedCircularProfile_def, derivative_matMulSobolevC3, toContinuousMap_matMulSobolevC3,
    norm_matMulC3_of_mem_orthogonalGroup (rotY_mem_specialOrthogonalGroup α).1]
  exact (isArclengthPeriodicCurve_iff (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 4)
    (circularProfile R 4)).mp (isArclengthPeriodicCurve_circularProfile R (by norm_num)) θ

/-- Tilted circular vortex filament solution $\mathbf{x}^\alpha(t) = Q^\alpha_y \mathbf{x}^R(t)$
translating along the tilted axis $Q^\alpha_y \mathbf{e}_3$. -/
noncomputable def tiltedCircularEvolution (R α t : ℝ) : CircleSobolev 4 E₃ :=
  matMulSobolevC3 (rotY α) (circularEvolution R t)

theorem tiltedCircularEvolution_def (R α t : ℝ) :
    tiltedCircularEvolution R α t = matMulSobolevC3 (rotY α) (circularEvolution R t) := by
  rfl

@[simp] theorem tiltedCircularEvolution_zero_time (R α : ℝ) :
    tiltedCircularEvolution R α 0 = tiltedCircularProfile R α := by
  rw [tiltedCircularEvolution_def, circularEvolution_zero, tiltedCircularProfile_def]

@[simp] theorem tiltedCircularEvolution_zero_angle (R t : ℝ) :
    tiltedCircularEvolution R 0 t = circularEvolution R t := by
  rw [tiltedCircularEvolution_def, rotY_zero_eq, matMulSobolevC3_one,
    ContinuousLinearMap.id_apply]

/-- Explicit mode decomposition $\mathbf{x}^\alpha(t) = \mathbf{x}^\alpha_0 + \frac{t}{R}
Q^\alpha_y \mathbf{e}_3$. -/
theorem tiltedCircularEvolution_eq_add (R α t : ℝ) :
    tiltedCircularEvolution R α t =
      tiltedCircularProfile R α +
        CircleSobolev.single 0
          (((t / R : ℝ) : ℂ) • ofRealE3 (Real.sin α • e3Basis 0 + Real.cos α • e3Basis 2)) := by
  rw [tiltedCircularEvolution_def, circularEvolution_def, map_add, tiltedCircularProfile_def,
    matMulSobolevC3_single, map_smul, matMulC3_ofRealE3, rotY_e3Basis_two]

/-- The tilted circular filament evolution is real-valued periodic for every time $t \in
\mathbb{R}$. -/
theorem isRealPeriodic_tiltedCircularEvolution (R α t : ℝ) :
    IsRealPeriodic (tiltedCircularEvolution R α t) :=
  (isRealPeriodic_circularEvolution R t).matMulSobolevC3 (rotY α)

/-- For every angle $\alpha \in \mathbb{R}$, `tiltedCircularEvolution R α` solves the periodic
Localized Induction Equation starting at `tiltedCircularProfile R α`. -/
theorem isPeriodicBinormalSolution_tiltedCircularEvolution (R α : ℝ) [Fact (0 < 2 * π * R)] :
    IsPeriodicBinormalSolution (2 * π * R) (tiltedCircularEvolution R α)
      (tiltedCircularProfile R α) := by
  have hcirc := isPeriodicBinormalSolution_circularEvolution R (pos_radius_of_fact R)
  have hrot := hcirc.matMulSobolevC3_rotate_add (2 * π * R)
    (rotY_mem_specialOrthogonalGroup α) 0 0
  have hev :
      tiltedCircularEvolution R α = fun t ↦ matMulSobolevC3 (rotY α) (circularEvolution R t) :=
    funext fun t ↦ tiltedCircularEvolution_def R α t
  have h0 : CircleSobolev.single (s := (4 : ℝ)) 0 (0 : E₃) = 0 := by
    refine CircleSobolev.ext (funext fun n ↦ ?_)
    simp
  rw [hev, tiltedCircularProfile_def]
  simpa only [CircleSobolev.rotate_zero, map_zero, h0, add_zero] using hrot

/-- The tilted circular filament solution coincides for all $t \ge 0$ with the canonical
Tani--Nishiyama global solution starting at `tiltedCircularProfile R α`. -/
theorem tiltedCircularEvolution_eq_taniNishiyamaSolution (R α : ℝ) [Fact (0 < 2 * π * R)]
    {t : ℝ} (ht : 0 ≤ t) :
    tiltedCircularEvolution R α t =
      taniNishiyamaSolution (2 * π * R) (isRealPeriodic_tiltedCircularProfile R α)
        (isArclengthPeriodicCurve_tiltedCircularProfile R α) t :=
  eq_taniNishiyamaSolution (2 * π * R) (isRealPeriodic_tiltedCircularProfile R α)
    (isArclengthPeriodicCurve_tiltedCircularProfile R α)
    (isPeriodicBinormalSolution_tiltedCircularEvolution R α) ht

/-- Fluid impulse of the tilted circular profile:
$\mathbf{P}[\mathbf{x}^\alpha_0] = \pi R^2 (\sin\alpha\,\mathbf{e}_1 + \cos\alpha\,\mathbf{e}_3)$.
-/
theorem fluidImpulse_tiltedCircularProfile (R α : ℝ) [Fact (0 < 2 * π * R)] :
    fluidImpulse (2 * π * R)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) (tiltedCircularProfile R α)) =
      (π * R ^ 2) • (Real.sin α • e3Basis 0 + Real.cos α • e3Basis 2) := by
  rw [tiltedCircularProfile_def, inclusion_matMulSobolevC3,
    inclusion_circularProfile (by norm_num : (1 : ℝ) ≤ 4) R,
    fluidImpulse_matMulSobolevC3 (2 * π * R) (rotY_mem_specialOrthogonalGroup α),
    fluidImpulse_circularProfile, map_smul, rotY_e3Basis_two]

/-- Fluid impulse of the tilted circular evolution:
$\mathbf{P}[\mathbf{x}^\alpha(t)] = \pi R^2 (\sin\alpha\,\mathbf{e}_1 +
\cos\alpha\,\mathbf{e}_3)$ for all $t \in \mathbb{R}$. -/
theorem fluidImpulse_tiltedCircularEvolution (R α t : ℝ) [Fact (0 < 2 * π * R)] :
    fluidImpulse (2 * π * R)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) (tiltedCircularEvolution R α t)) =
      (π * R ^ 2) • (Real.sin α • e3Basis 0 + Real.cos α • e3Basis 2) := by
  rw [tiltedCircularEvolution_def, inclusion_matMulSobolevC3,
    fluidImpulse_matMulSobolevC3 (2 * π * R) (rotY_mem_specialOrthogonalGroup α)]
  have hev :
      fluidImpulse (2 * π * R)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) (circularEvolution R t)) =
        (π * R ^ 2) • e3Basis 2 := by
    have hpm1 :
        projPm1 (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) (circularEvolution R t)) =
          circularProfile R 1 := by
      refine CircleSobolev.ext (funext fun n ↦ ?_)
      classical
      simp only [coeff_projPm1, Set.indicator_apply, Set.mem_insert_iff, Set.mem_singleton_iff,
        coeff_inclusion, coeff_circularEvolution, coeff_circularProfile]
      split_ifs <;> simp_all
    have hhi :
        projHigh 2 (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) (circularEvolution R t)) =
          0 := by
      refine CircleSobolev.ext (funext fun n ↦ ?_)
      classical
      simp only [coeff_projHigh, Set.indicator_apply, Set.mem_ofPred_eq, coeff_inclusion,
        coeff_circularEvolution, coeff_zero, Pi.zero_apply]
      by_cases h2 : 2 ≤ n.natAbs
      · have hn0 : n ≠ 0 := by omega
        have hn1 : n ≠ 1 := by omega
        have hnm1 : n ≠ -1 := by omega
        simp [h2, hn0, hn1, hnm1]
      · simp [h2]
    rw [fluidImpulse_eq_projPm1_add_projHigh, hpm1, hhi,
      show fluidImpulse (2 * π * R) (0 : CircleSobolev 1 E₃) = 0 by
        simp [fluidImpulse_def, fluidImpulseC_def],
      add_zero, fluidImpulse_circularProfile]
  rw [hev, map_smul, rotY_e3Basis_two]

/-- The tilted circular profile has vanishing $|n| \ge 2$ Fourier projection. -/
theorem projHigh_two_tiltedCircularProfile (R α : ℝ) :
    projHigh 2 (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4)
        (tiltedCircularProfile R α)) = 0 := by
  rw [tiltedCircularProfile_def, inclusion_matMulSobolevC3,
    inclusion_circularProfile (by norm_num : (2 : ℝ) ≤ 4) R, projHigh, ← matMulSobolevC3_projSet,
    ← projHigh, projHigh_two_circularProfile, map_zero]

/-- The initial tilted perturbation $\boldsymbol{\varphi}_0 = \mathbf{x}^\alpha_0 -
\mathbf{x}^R_0$ has vanishing $|n| \ge 2$ Fourier projection. -/
theorem projHigh_two_tiltedCircularProfile_sub_circularProfile (R α : ℝ) :
    projHigh 2
        (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4)
          (tiltedCircularProfile R α - circularProfile R 4)) = 0 := by
  rw [map_sub, map_sub, projHigh_two_tiltedCircularProfile,
    inclusion_circularProfile (by norm_num : (2 : ℝ) ≤ 4) R, projHigh_two_circularProfile,
    sub_zero]

/-- The initial tilted perturbation $\boldsymbol{\varphi}_0 = \mathbf{x}^\alpha_0 -
\mathbf{x}^R_0$ has vanishing relative energy $d_2 = E[\boldsymbol{\varphi}_0] = 0$. -/
theorem relativeEnergy_tiltedCircularProfile_sub_circularProfile (R α : ℝ)
    [Fact (0 < 2 * π * R)] :
    relativeEnergy R
      (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4)
        (tiltedCircularProfile R α - circularProfile R 4)) = 0 := by
  rw [← relativeEnergy_projHigh_two, projHigh_two_tiltedCircularProfile_sub_circularProfile]
  have hR : 0 < R := pos_radius_of_fact R
  have h0 : energyNorm R 0 = 0 :=
    le_antisymm ((energyNorm_le_hmNorm R 0).trans (by simp [hmNorm_zero]))
      (energyNorm_nonneg R 0)
  have hsq : (1 / (2 * π * R)) * relativeEnergy R 0 = 0 := by
    rw [← energyNorm_sq, h0, zero_pow two_ne_zero]
  exact (mul_eq_zero.mp hsq).resolve_left (by positivity)

/-- Exact norm of the initial fluid impulse deviation for the tilted circular profile:
$|\mathbf{P}[\mathbf{x}^\alpha_0] - \pi R^2 \mathbf{e}_3| = 2\pi R^2 |\sin(\alpha/2)|$. -/
theorem norm_fluidImpulse_tiltedCircularProfile_sub (R α : ℝ) [Fact (0 < 2 * π * R)] :
    ‖fluidImpulse (2 * π * R)
          (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) (tiltedCircularProfile R α)) -
        (π * R ^ 2) • e3Basis 2‖ =
      2 * π * R ^ 2 * |Real.sin (α / 2)| := by
  rw [fluidImpulse_tiltedCircularProfile]
  have hvec :
      (π * R ^ 2) • (Real.sin α • e3Basis 0 + Real.cos α • e3Basis 2) - (π * R ^ 2) • e3Basis 2 =
        (π * R ^ 2) • (Real.sin α • e3Basis 0 + (Real.cos α - 1) • e3Basis 2) := by
    rw [← smul_sub]
    congr 1
    ext i
    fin_cases i <;> simp
  rw [hvec, norm_smul, Real.norm_of_nonneg (by positivity), norm_sin_e0_add_cos_sub_one_e2]
  ring

/-- Explicit pointwise formula for the tilted perturbation
$\boldsymbol{\varphi}(s, t) = \mathbf{x}^\alpha(s, t) - \mathbf{x}^R(s, t)$. -/
theorem realRep_tiltedCircularEvolution_sub_circularEvolution (R α t s : ℝ)
    [Fact (0 < 2 * π * R)] :
    realRep (2 * π * R) (by norm_num : (1 / 2 : ℝ) < 4)
        (tiltedCircularEvolution R α t - circularEvolution R t)
        (s : AddCircle (2 * π * R)) =
      (t / R) • (Real.sin α • e3Basis 0 + (Real.cos α - 1) • e3Basis 2) +
        (R * Real.cos (s / R)) • ((Real.cos α - 1) • e3Basis 0 - Real.sin α • e3Basis 2) := by
  have hev :
      realRep (2 * π * R) (by norm_num : (1 / 2 : ℝ) < 4) (circularEvolution R t)
          (s : AddCircle (2 * π * R)) =
        (R * Real.cos (s / R)) • e3Basis 0 + (R * Real.sin (s / R)) • e3Basis 1 +
          (t / R) • e3Basis 2 := by
    rw [realRep_apply, circularEvolution_def, map_add, ContinuousMap.add_apply,
      toContinuousMap_circularProfile R (by norm_num : (1 / 2 : ℝ) < 4) s,
      toContinuousMap_single]
    ext i
    fin_cases i <;> simp [-Complex.ofReal_div]
  have htilted :
      realRep (2 * π * R) (by norm_num : (1 / 2 : ℝ) < 4) (tiltedCircularEvolution R α t)
          (s : AddCircle (2 * π * R)) =
        (R * Real.cos (s / R)) • (Real.cos α • e3Basis 0 - Real.sin α • e3Basis 2) +
          (R * Real.sin (s / R)) • e3Basis 1 +
          (t / R) • (Real.sin α • e3Basis 0 + Real.cos α • e3Basis 2) := by
    rw [tiltedCircularEvolution_def, realRep_matMulSobolevC3, hev, map_add, map_add, map_smul,
      map_smul, map_smul, rotY_e3Basis_zero, rotY_e3Basis_one, rotY_e3Basis_two]
  rw [realRep_apply, map_sub, ContinuousMap.sub_apply, map_sub, ← realRep_apply, ← realRep_apply,
    htilted, hev]
  ext i
  fin_cases i <;> simp <;> ring

/-- Exact pointwise Euclidean squared norm of $\mathbf{x}^\alpha(s, t) - \mathbf{x}^R(s, t)$:
$|\mathbf{x}^\alpha(s, t) - \mathbf{x}^R(s, t)|^2 =
4 \sin^2(\alpha/2) \big((t/R)^2 + R^2 \cos^2(s/R)\big)$. -/
theorem norm_realRep_tiltedCircularEvolution_sub_sq (R α t s : ℝ) [Fact (0 < 2 * π * R)] :
    ‖realRep (2 * π * R) (by norm_num : (1 / 2 : ℝ) < 4)
        (tiltedCircularEvolution R α t - circularEvolution R t)
        (s : AddCircle (2 * π * R))‖ ^ 2 =
      4 * (Real.sin (α / 2)) ^ 2 * ((t / R) ^ 2 + R ^ 2 * (Real.cos (s / R)) ^ 2) := by
  rw [realRep_tiltedCircularEvolution_sub_circularEvolution, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three]
  simp only [Fin.isValue, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    e3Basis_apply, ite_true, ite_false, Fin.reduceEq, mul_one, mul_zero, add_zero, zero_add,
    sub_zero, zero_sub]
  have htri : Real.sin α ^ 2 + (Real.cos α - 1) ^ 2 = 4 * Real.sin (α / 2) ^ 2 :=
    sin_sq_add_cos_sub_one_sq α
  linear_combination ((t / R) ^ 2 + R ^ 2 * (Real.cos (s / R)) ^ 2) * htri

/-- Exact $L^\infty(\mathbb{T}_{2\pi R})$ norm identity:
$\|\mathbf{x}^\alpha(t) - \mathbf{x}^R(t)\|_{L^\infty(\mathbb{T})} =
2|\sin(\alpha/2)| \sqrt{(t/R)^2 + R^2}$. -/
theorem sup_norm_realRep_tiltedCircularEvolution_sub (R α t : ℝ) [Fact (0 < 2 * π * R)] :
    ⨆ θ : AddCircle (2 * π * R),
        ‖realRep (2 * π * R) (by norm_num : (1 / 2 : ℝ) < 4)
          (tiltedCircularEvolution R α t - circularEvolution R t) θ‖ =
      2 * |Real.sin (α / 2)| * Real.sqrt ((t / R) ^ 2 + R ^ 2) := by
  let M : ℝ := 2 * |Real.sin (α / 2)| * Real.sqrt ((t / R) ^ 2 + R ^ 2)
  have hM_nonneg : 0 ≤ M := by positivity
  have hM_sq : M ^ 2 = 4 * (Real.sin (α / 2)) ^ 2 * ((t / R) ^ 2 + R ^ 2) := by
    dsimp [M]
    rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
    ring
  have hupper : ∀ θ : AddCircle (2 * π * R),
      ‖realRep (2 * π * R) (by norm_num : (1 / 2 : ℝ) < 4)
          (tiltedCircularEvolution R α t - circularEvolution R t) θ‖ ≤ M := by
    intro θ
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
    have hsq :
        ‖realRep (2 * π * R) (by norm_num : (1 / 2 : ℝ) < 4)
            (tiltedCircularEvolution R α t - circularEvolution R t)
            (s : AddCircle (2 * π * R))‖ ^ 2 ≤ M ^ 2 := by
      rw [norm_realRep_tiltedCircularEvolution_sub_sq, hM_sq]
      have hcos : Real.cos (s / R) ^ 2 ≤ 1 := Real.cos_sq_le_one _
      have hcoef : 0 ≤ 4 * (Real.sin (α / 2)) ^ 2 := by positivity
      gcongr
      nlinarith [sq_nonneg R]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hM_nonneg two_ne_zero).mp hsq
  have hbdd : BddAbove (Set.range fun θ : AddCircle (2 * π * R) ↦
      ‖realRep (2 * π * R) (by norm_num : (1 / 2 : ℝ) < 4)
        (tiltedCircularEvolution R α t - circularEvolution R t) θ‖) :=
    ⟨M, Set.forall_mem_range.mpr hupper⟩
  refine le_antisymm (ciSup_le hupper) ?_
  have hat0 :
      ‖realRep (2 * π * R) (by norm_num : (1 / 2 : ℝ) < 4)
          (tiltedCircularEvolution R α t - circularEvolution R t)
          ((0 : ℝ) : AddCircle (2 * π * R))‖ = M := by
    have hsq :
        ‖realRep (2 * π * R) (by norm_num : (1 / 2 : ℝ) < 4)
            (tiltedCircularEvolution R α t - circularEvolution R t)
            ((0 : ℝ) : AddCircle (2 * π * R))‖ ^ 2 = M ^ 2 := by
      rw [norm_realRep_tiltedCircularEvolution_sub_sq, hM_sq, zero_div, Real.cos_zero, one_pow,
        mul_one]
    exact (sq_eq_sq₀ (norm_nonneg _) hM_nonneg).mp hsq
  calc M = ‖realRep (2 * π * R) (by norm_num : (1 / 2 : ℝ) < 4)
            (tiltedCircularEvolution R α t - circularEvolution R t)
            ((0 : ℝ) : AddCircle (2 * π * R))‖ := hat0.symm
    _ ≤ ⨆ θ : AddCircle (2 * π * R),
          ‖realRep (2 * π * R) (by norm_num : (1 / 2 : ℝ) < 4)
            (tiltedCircularEvolution R α t - circularEvolution R t) θ‖ :=
        le_ciSup hbdd ((0 : ℝ) : AddCircle (2 * π * R))

/-- Exact zero-mode drift norm for the tilted circular filament solution for all $t \ge 0$:
$|\mathcal{P}_0(\mathbf{x}^\alpha(t) - \mathbf{x}^R(t) - \mathbf{x}^\alpha_0)| =
2|\sin(\alpha/2)| \frac{t}{R}$. -/
theorem norm_zeroModeVec_tiltedCircularEvolution_sub (R α : ℝ) [Fact (0 < 2 * π * R)]
    {t : ℝ} (ht : 0 ≤ t) :
    ‖zeroModeVec (projZero
        (tiltedCircularEvolution R α t - circularEvolution R t - tiltedCircularProfile R α))‖ =
      2 * |Real.sin (α / 2)| * (t / R) := by
  have hR : 0 < R := pos_radius_of_fact R
  have hz :
      zeroModeVec (projZero
          (tiltedCircularEvolution R α t - circularEvolution R t - tiltedCircularProfile R α)) =
        (t / R) • (Real.sin α • e3Basis 0 + (Real.cos α - 1) • e3Basis 2) := by
    rw [zeroModeVec_projZero, zeroModeVec_sub, zeroModeVec_sub, tiltedCircularEvolution_eq_add,
      circularEvolution_def, zeroModeVec_add, zeroModeVec_add]
    have hcirc0 : zeroModeVec (circularProfile R 4) = 0 := by
      ext i; simp [zeroModeVec_apply]
    have hrot0 :
        zeroModeVec (CircleSobolev.single (s := (4 : ℝ)) 0
          (((t / R : ℝ) : ℂ) • ofRealE3 (Real.sin α • e3Basis 0 + Real.cos α • e3Basis 2))) =
          (t / R) • (Real.sin α • e3Basis 0 + Real.cos α • e3Basis 2) := by
      ext i
      fin_cases i <;> simp [-Complex.ofReal_div, -Complex.ofReal_mul, -Complex.ofReal_sin,
        -Complex.ofReal_cos]
    have hce0 :
        zeroModeVec (CircleSobolev.single (s := (4 : ℝ)) 0
          (((t / R : ℝ) : ℂ) • ofRealE3 (e3Basis 2))) = (t / R) • e3Basis 2 := by
      ext i
      fin_cases i <;> simp [-Complex.ofReal_div]
    rw [hrot0, hcirc0, zero_add, hce0]
    ext i
    fin_cases i
    · simp
    · simp
    · simp; ring
  rw [hz, norm_smul, Real.norm_of_nonneg (div_nonneg ht hR.le), norm_sin_e0_add_cos_sub_one_e2]
  ring

/-- **Joint non-vacuity and optimality of the linear drift estimate (1.4)**: for any radius
$R > 0$ and any $0 < \varepsilon \le 2\pi R^2$, choosing tilt angle
$\alpha = 2 \arcsin(\varepsilon / (2\pi R^2)) > 0$ yields a non-circular unit-speed initial
curve $\mathbf{x}_0 = \mathbf{x}^\alpha_0 \ne \mathbf{x}^R_0$ with arbitrarily small initial
deviation $d_1 = \varepsilon$ and $d_2 = 0$, whose solution $\mathbf{x}^\alpha$ exhibits the
exact linear-in-time drift $\frac{1}{\pi R^3} (d_1 + d_2) t$ for all $t \ge 0$. -/
theorem tiltedCircular_joint_nonvacuity_and_optimality (R : ℝ) [Fact (0 < 2 * π * R)]
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 2 * π * R ^ 2) :
    let α := 2 * Real.arcsin (ε / (2 * π * R ^ 2))
    let x₀ := tiltedCircularProfile R α
    0 < α ∧ IsRealPeriodic x₀ ∧
      IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 4) x₀ ∧
      ‖fluidImpulse (2 * π * R) (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) x₀) -
          (π * R ^ 2) • e3Basis 2‖ = ε ∧
      relativeEnergy R
          (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x₀ - circularProfile R 4)) = 0 ∧
      hmNorm (2 * π * R) 2
          (projHigh 2 (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) x₀)) = 0 ∧
      IsPeriodicBinormalSolution (2 * π * R) (tiltedCircularEvolution R α) x₀ ∧
      x₀ ≠ circularProfile R 4 ∧
      ∀ {t : ℝ}, 0 ≤ t →
        ‖zeroModeVec (projZero (tiltedCircularEvolution R α t - circularEvolution R t - x₀))‖ =
          (1 / (π * R ^ 3)) * ε * t := by
  have hR : 0 < R := pos_radius_of_fact R
  have hpiR : 0 < 2 * π * R ^ 2 := by positivity
  let q : ℝ := ε / (2 * π * R ^ 2)
  have hq_pos : 0 < q := div_pos hε_pos hpiR
  have hq_le : q ≤ 1 := (div_le_one hpiR).mpr hε_le
  have hq_ge : -1 ≤ q := by linarith
  let α : ℝ := 2 * Real.arcsin q
  have hsin_half : Real.sin (α / 2) = q := by
    rw [show α / 2 = Real.arcsin q by dsimp [α]; ring]
    exact Real.sin_arcsin hq_ge hq_le
  have hP_eq :
      ‖fluidImpulse (2 * π * R)
            (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) (tiltedCircularProfile R α)) -
          (π * R ^ 2) • e3Basis 2‖ = ε := by
    rw [norm_fluidImpulse_tiltedCircularProfile_sub, hsin_half, abs_of_pos hq_pos]
    dsimp [q]
    field_simp [Real.pi_ne_zero, hR.ne']
  have hhigh_eq :
      hmNorm (2 * π * R) 2
          (projHigh 2 (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4)
            (tiltedCircularProfile R α))) = 0 := by
    rw [projHigh_two_tiltedCircularProfile, hmNorm_zero]
  refine ⟨mul_pos two_pos (Real.arcsin_pos.mpr hq_pos),
    isRealPeriodic_tiltedCircularProfile R α,
    isArclengthPeriodicCurve_tiltedCircularProfile R α,
    hP_eq,
    relativeEnergy_tiltedCircularProfile_sub_circularProfile R α,
    hhigh_eq,
    isPeriodicBinormalSolution_tiltedCircularEvolution R α,
    ?_,
    ?_⟩
  · intro heq
    have hP0 :
        ‖fluidImpulse (2 * π * R)
              (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) (tiltedCircularProfile R α)) -
            (π * R ^ 2) • e3Basis 2‖ = 0 := by
      rw [heq, inclusion_circularProfile (by norm_num : (1 : ℝ) ≤ 4) R,
        fluidImpulse_circularProfile, sub_self, norm_zero]
    rw [hP_eq] at hP0
    linarith
  · intro t ht
    rw [norm_zeroModeVec_tiltedCircularEvolution_sub R α ht, hsin_half, abs_of_pos hq_pos]
    dsimp [q]
    field_simp [Real.pi_ne_zero, hR.ne']

/-- Optimality of the constant in the linear-in-time drift bound (1.4): any constant $C$
satisfying $|\mathcal{P}_0(\mathbf{x}(t) - \mathbf{x}^R(t) - \mathbf{x}_0)| \le
C (d_1 + d_2) t$ for all unit-speed solutions of the periodic Localized Induction Equation
must satisfy $C \ge \frac{1}{\pi R^3}$. -/
theorem orbitalStability_constant_ge_inv_pi_mul_cube (R C : ℝ) [Fact (0 < 2 * π * R)]
    (hstab : ∀ (x : ℝ → CircleSobolev 4 E₃) (x₀ : CircleSobolev 4 E₃),
      IsPeriodicBinormalSolution (2 * π * R) x x₀ →
      IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 4) x₀ →
      ∀ {t : ℝ}, 0 ≤ t →
        ‖zeroModeVec (projZero (x t - circularEvolution R t - x₀))‖ ≤
          C * (‖fluidImpulse (2 * π * R)
                  (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) x₀) -
                (π * R ^ 2) • e3Basis 2‖ +
              relativeEnergy R
                (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4)
                  (x₀ - circularProfile R 4))) * t) :
    1 / (π * R ^ 3) ≤ C := by
  have hR : 0 < R := pos_radius_of_fact R
  let ε : ℝ := 2 * π * R ^ 2
  have hε_pos : 0 < ε := by positivity
  obtain ⟨_, _, harc, hP, hE, _, hsol, _, hdrift⟩ :=
    tiltedCircular_joint_nonvacuity_and_optimality R hε_pos (le_refl ε)
  have hup := hstab _ _ hsol harc (t := 1) zero_le_one
  rw [hdrift zero_le_one, hP, hE, add_zero, mul_one, mul_one] at hup
  exact le_of_mul_le_mul_right hup hε_pos

/-- Optimality of the constant in the linear-in-time drift bound (1.4) for Tani--Nishiyama
solutions: any constant $C$ satisfying (1.4) on `taniNishiyamaSolution` satisfies
$C \ge \frac{1}{\pi R^3}$. -/
theorem orbitalStability_circularFilament_constant_ge (R C : ℝ) [Fact (0 < 2 * π * R)]
    (hstab : ∀ (x₀ : CircleSobolev 4 E₃) (hreal : IsRealPeriodic x₀)
      (harc : IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 4) x₀),
      let x := taniNishiyamaSolution (2 * π * R) hreal harc
      ∀ {t : ℝ}, 0 ≤ t →
        ‖zeroModeVec (projZero (x t - circularEvolution R t - x₀))‖ ≤
          C * (‖fluidImpulse (2 * π * R)
                  (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) x₀) -
                (π * R ^ 2) • e3Basis 2‖ +
              relativeEnergy R
                (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4)
                  (x₀ - circularProfile R 4))) * t) :
    1 / (π * R ^ 3) ≤ C := by
  have hR : 0 < R := pos_radius_of_fact R
  let ε : ℝ := 2 * π * R ^ 2
  have hε_pos : 0 < ε := by positivity
  obtain ⟨_, hreal, harc, hP, hE, _, _, _, hdrift⟩ :=
    tiltedCircular_joint_nonvacuity_and_optimality R hε_pos (le_refl ε)
  let α := 2 * Real.arcsin (ε / (2 * π * R ^ 2))
  have hup := hstab (tiltedCircularProfile R α) hreal harc (t := 1) zero_le_one
  rw [← tiltedCircularEvolution_eq_taniNishiyamaSolution R α zero_le_one, hdrift zero_le_one,
    hP, hE, add_zero, mul_one, mul_one] at hup
  exact le_of_mul_le_mul_right hup hε_pos

end TiltedCircularExample

end Papers.arxiv_2602_18155

end
