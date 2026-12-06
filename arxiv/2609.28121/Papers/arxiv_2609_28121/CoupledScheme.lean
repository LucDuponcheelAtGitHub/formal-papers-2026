module
/- Source paper attribution (adapted work):
   Adapted from S. Clain et al. (https://arxiv.org/abs/2609.28121); copyright (c) 2026 the
   author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   README.md. -/
public import Papers.arxiv_2609_28121.PolynomialReduction
public import Papers.arxiv_2609_28121.PotentialEquilibrium
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
/-!
# Discrete Forward-Euler Scheme, Coupled Single-Step Model, and Dichotomy Convergence
Discrete time-stepping conservation laws, single-step concentration-potential coupling, endpoint
diffusion-limit singularities, and dichotomy (bisection) convergence for the 0D
Doyle–Fuller–Newman lithium-ion cell model of S. Clain, M. C. Lucas, M. T. Malheiro, and
C. M. Costa, *An efficient 0D-space conservative and positivity preserving battery model*
(`arXiv:2609.28121`).
## Main declarations
- **Discrete forward-Euler solid scheme and step-wise electrolyte balance**:
  `uniformTimeStep`, `uniformGridTime`, `uniformGridTime_self`, `uniformGridTime_mem_Icc`,
  `CellParams.eulerSolidNegStep`, `CellParams.eulerSolidPosStep`, `CellParams.eulerSolidNegSeq`,
  `CellParams.eulerSolidPosSeq`, `CellParams.eulerSolid_step_mass_conservation`,
  `CellParams.eulerSolid_seq_mass_conservation`, `CellParams.eulerSolidNegSeq_eq_sub_sum`,
  `CellParams.eulerSolidPosSeq_eq_add_sum`, `CellParams.solidStepLimitNeg`,
  `CellParams.solidStepLimitPos`, `CellParams.solidStepLimitNeg_neg`,
  `CellParams.solidStepLimitPos_pos`, `CellParams.eulerSolidStep_admissible_iff`,
  `CellParams.discrete_electrolyte_step_system`.
- **Coupled implicit single-step model, endpoint singularities, and quasi-stationary uniqueness**:
  `CellParams.coupledConcRatio`, `CellParams.coupledConcDrop`, `CellParams.coupledIotaNeg`,
  `CellParams.coupledIotaPos`, `CellParams.coupledResidualPotential`,
  `CellParams.coupledConcRatio_zero`, `CellParams.coupledConcDrop_zero`,
  `CellParams.coupledResidualPotential_zero_intensity`,
  `CellParams.coupledConcRatio_diffusionLimitPos`,
  `CellParams.coupledConcRatio_denom_diffusionLimitNeg`,
  `CellParams.coupledConcRatio_pos_of_mem_Ioo`, `CellParams.strictAntiOn_coupledConcRatio`,
  `CellParams.tendsto_coupledConcRatio_diffusionLimitPos`,
  `CellParams.tendsto_coupledConcRatio_diffusionLimitNeg_atTop`,
  `CellParams.strictMonoOn_coupledConcDrop`,
  `CellParams.tendsto_coupledConcDrop_diffusionLimitPos_atTop`,
  `CellParams.tendsto_coupledConcDrop_diffusionLimitNeg_atBot`,
  `CellParams.continuousOn_coupledResidualPotential_Ico`,
  `CellParams.continuousOn_coupledResidualPotential_Ico_of_lt_solidLimit`,
  `CellParams.tendsto_coupledResidualPotential_diffusionLimitPos_atBot`,
  `CellParams.tendsto_coupledResidualPotential_pos_atBot_of_lt_solidLimit`,
  `CellParams.continuousOn_coupledResidualPotential_Ioc`,
  `CellParams.continuousOn_coupledResidualPotential_Ioc_of_solidLimit_lt`,
  `CellParams.tendsto_coupledResidualPotential_diffusionLimitNeg_atTop`,
  `CellParams.tendsto_coupledResidualPotential_neg_atTop_of_solidLimit_lt`,
  `CellParams.strictAntiOn_coupledResidualPotential_zero_dt`,
  `CellParams.existsUnique_coupledResidualPotential_zero_dt_eq_zero`,
  `CellParams.coupled_discharge_target_resistance`, `CellParams.coupled_charge_target_resistance`,
  `CellParams.exists_coupled_discharge_intermediate_root`,
  `CellParams.exists_coupled_charge_intermediate_root`.
- **Dichotomy (bisection) algorithm, positivity invariant, and convergence**:
  `bisectDischargeBracket`, `bisectDischargeMidpoint`, `bisectChargeBracket`,
  `bisectChargeMidpoint`, `bisectDischargeBracket_width`, `bisectDischargeMidpoint_mem_Ioo`,
  `bisectChargeBracket_width`, `bisectChargeMidpoint_mem_Ioo`,
  `CellParams.elecConcProfile_bisectDischargeMidpoint_pos`,
  `CellParams.elecConcProfile_bisectChargeMidpoint_pos`, `exists_bisectDischarge_converges`,
  `exists_bisectCharge_converges`, `CellParams.exists_coupled_bisectDischarge_converges`,
  `CellParams.exists_coupled_bisectCharge_converges`,
  `sampleCellParams_coupled_bisectDischarge_converges`.
## Source correspondence

- `sec6_numerical.tex`:
  - §6.1.1 (`\label{sec:numerical_concentration_problem}`, lines 1–36, `\eqref{discrete:electrode}`,
    `\eqref{discrete:separator}`, `\eqref{discrete:electrolyte}`): uniform time grid
    $t^k = k\,\Delta t$, forward-Euler solid species updates, solid lithium mass conservation,
    step-size current admissibility bounds, and discrete electrolyte mass conservation and
    positivity.
  - §6.3 (`\label{sec:numerical_potential_problem_complete_model}`, lines 102–152, including
    §6.3.1, §6.3.2, and Remark 6): coupled concentration-potential system (Group (1) and Group (2)),
    open-circuit evaluation at $I = 0$, collector concentration vanishing at $I_e^\pm$, monotonicity
    and logarithmic blow-up of $\Delta_c(I)$ on $(I_e^-, I_e^+)$, and eligible target-intensity
    equilibrium regimes.
  - §6.3.3 (lines 153–168): discharge and charge dichotomy algorithms on $[0, I_e^+]$ and
    $[I_e^-, 0]$, iterate-wise spatial electrolyte positivity, geometric bracket contraction, root
    convergence, and finite-tolerance termination.

## Formalization Notes

None.
-/

@[expose] public section

namespace DoyleFullerNewman

open Filter Function Set
open scoped Topology

/-! ### 1. Discrete Forward-Euler Concentration Scheme (§6.1.1) -/

/-- Uniform discrete time step $\Delta t = t_{\mathrm{end}} / K$ on $[0, t_{\mathrm{end}}]$. -/
noncomputable def uniformTimeStep (tEnd : ℝ) (K : ℕ) : ℝ := tEnd / K

/-- Uniform discrete time grid node $t^k = k\,\Delta t$ at step $k \in \mathbb{N}$. -/
noncomputable def uniformGridTime (tEnd : ℝ) (K k : ℕ) : ℝ := k * uniformTimeStep tEnd K

theorem uniformTimeStep_def (tEnd : ℝ) (K : ℕ) : uniformTimeStep tEnd K = tEnd / K := rfl
theorem uniformGridTime_def (tEnd : ℝ) (K k : ℕ) :
    uniformGridTime tEnd K k = k * uniformTimeStep tEnd K := rfl

@[simp, grind =] theorem uniformTimeStep_zero_right (tEnd : ℝ) : uniformTimeStep tEnd 0 = 0 := by
  simp [uniformTimeStep_def]
@[simp, grind =] theorem uniformTimeStep_zero_left (K : ℕ) : uniformTimeStep 0 K = 0 := by
  simp [uniformTimeStep_def]

/-- Strict positivity of `uniformTimeStep` for $t_{\mathrm{end}} > 0$ and $K > 0$. -/
theorem uniformTimeStep_pos {tEnd : ℝ} {K : ℕ} (ht : 0 < tEnd) (hK : 0 < K) :
    0 < uniformTimeStep tEnd K :=
  div_pos ht (Nat.cast_pos.mpr hK)

@[simp, grind =] theorem uniformGridTime_zero (tEnd : ℝ) (K : ℕ) :
    uniformGridTime tEnd K 0 = 0 := by simp [uniformGridTime_def]

/-- One-step increment identity $t^{k+1} = t^k + \Delta t$ for `uniformGridTime`. -/
theorem uniformGridTime_succ (tEnd : ℝ) (K k : ℕ) :
    uniformGridTime tEnd K (k + 1) = uniformGridTime tEnd K k + uniformTimeStep tEnd K := by
  rw [uniformGridTime_def, uniformGridTime_def, Nat.cast_add, Nat.cast_one, add_one_mul]

/-- At the final index $k = K$ ($K \ne 0$), `uniformGridTime` reaches $t_{\mathrm{end}}$. -/
theorem uniformGridTime_self (tEnd : ℝ) {K : ℕ} (hK : K ≠ 0) :
    uniformGridTime tEnd K K = tEnd := by
  rw [uniformGridTime_def, uniformTimeStep_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hK)]

/-- Every grid node $t^k$ with $k \le K$ ($K \ne 0$, $t_{\mathrm{end}} \ge 0$) lies in
$[0, t_{\mathrm{end}}]$. -/
theorem uniformGridTime_mem_Icc {tEnd : ℝ} {K k : ℕ} (ht : 0 ≤ tEnd) (hK : K ≠ 0) (hk : k ≤ K) :
    uniformGridTime tEnd K k ∈ Set.Icc 0 tEnd := by
  have hdt : 0 ≤ uniformTimeStep tEnd K := div_nonneg ht (Nat.cast_nonneg K)
  refine ⟨by rw [uniformGridTime_def]; exact mul_nonneg (Nat.cast_nonneg k) hdt, ?_⟩
  calc
    uniformGridTime tEnd K k = k * uniformTimeStep tEnd K := rfl
    _ ≤ K * uniformTimeStep tEnd K := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hdt
    _ = tEnd := uniformGridTime_self tEnd hK

namespace CellParams

/-- Single-step forward-Euler update for the negative-electrode solid concentration
$\overline{c}_n[k] = \overline{c}_n[k-1] - \Delta t\,\frac{I}{A F \varepsilon_n L_n}$. -/
noncomputable def eulerSolidNegStep (P : CellParams) (dt cNegPrev I : ℝ) : ℝ :=
  cNegPrev - dt * (I / (P.area * P.faraday * P.porosityNeg * P.lenNeg))

/-- Single-step forward-Euler update for the positive-electrode solid concentration
$\overline{c}_p[k] = \overline{c}_p[k-1] + \Delta t\,\frac{I}{A F \varepsilon_p L_p}$. -/
noncomputable def eulerSolidPosStep (P : CellParams) (dt cPosPrev I : ℝ) : ℝ :=
  cPosPrev + dt * (I / (P.area * P.faraday * P.porosityPos * P.lenPos))

/-- Multi-step forward-Euler trajectory $\overline{c}_n[k]$ of the negative-electrode solid
concentration starting from $c_{n,0}$ under discrete current sequence $k \mapsto I(k)$. -/
noncomputable def eulerSolidNegSeq (P : CellParams) (dt cNeg0 : ℝ) (I : ℕ → ℝ) : ℕ → ℝ
  | 0 => cNeg0
  | k + 1 => P.eulerSolidNegStep dt (P.eulerSolidNegSeq dt cNeg0 I k) (I (k + 1))

/-- Multi-step forward-Euler trajectory $\overline{c}_p[k]$ of the positive-electrode solid
concentration starting from $c_{p,0}$ under discrete current sequence $k \mapsto I(k)$. -/
noncomputable def eulerSolidPosSeq (P : CellParams) (dt cPos0 : ℝ) (I : ℕ → ℝ) : ℕ → ℝ
  | 0 => cPos0
  | k + 1 => P.eulerSolidPosStep dt (P.eulerSolidPosSeq dt cPos0 I k) (I (k + 1))

theorem eulerSolidNegStep_def (P : CellParams) (dt cNegPrev I : ℝ) :
    P.eulerSolidNegStep dt cNegPrev I =
      cNegPrev - dt * (I / (P.area * P.faraday * P.porosityNeg * P.lenNeg)) := rfl
theorem eulerSolidPosStep_def (P : CellParams) (dt cPosPrev I : ℝ) :
    P.eulerSolidPosStep dt cPosPrev I =
      cPosPrev + dt * (I / (P.area * P.faraday * P.porosityPos * P.lenPos)) := rfl

@[simp, grind =] theorem eulerSolidNegStep_zero_intensity (P : CellParams) (dt cNegPrev : ℝ) :
    P.eulerSolidNegStep dt cNegPrev 0 = cNegPrev := by simp [eulerSolidNegStep_def]
@[simp, grind =] theorem eulerSolidPosStep_zero_intensity (P : CellParams) (dt cPosPrev : ℝ) :
    P.eulerSolidPosStep dt cPosPrev 0 = cPosPrev := by simp [eulerSolidPosStep_def]
@[simp, grind =] theorem eulerSolidNegStep_zero_dt (P : CellParams) (cNegPrev I : ℝ) :
    P.eulerSolidNegStep 0 cNegPrev I = cNegPrev := by simp [eulerSolidNegStep_def]
@[simp, grind =] theorem eulerSolidPosStep_zero_dt (P : CellParams) (cPosPrev I : ℝ) :
    P.eulerSolidPosStep 0 cPosPrev I = cPosPrev := by simp [eulerSolidPosStep_def]
@[simp, grind =] theorem eulerSolidNegSeq_zero (P : CellParams) (dt cNeg0 : ℝ) (I : ℕ → ℝ) :
    P.eulerSolidNegSeq dt cNeg0 I 0 = cNeg0 := rfl
@[simp, grind =] theorem eulerSolidPosSeq_zero (P : CellParams) (dt cPos0 : ℝ) (I : ℕ → ℝ) :
    P.eulerSolidPosSeq dt cPos0 I 0 = cPos0 := rfl
@[simp, grind =] theorem eulerSolidNegSeq_succ (P : CellParams) (dt cNeg0 : ℝ) (I : ℕ → ℝ) (k : ℕ) :
    P.eulerSolidNegSeq dt cNeg0 I (k + 1) =
      P.eulerSolidNegStep dt (P.eulerSolidNegSeq dt cNeg0 I k) (I (k + 1)) := rfl
@[simp, grind =] theorem eulerSolidPosSeq_succ (P : CellParams) (dt cPos0 : ℝ) (I : ℕ → ℝ) (k : ℕ) :
    P.eulerSolidPosSeq dt cPos0 I (k + 1) =
      P.eulerSolidPosStep dt (P.eulerSolidPosSeq dt cPos0 I k) (I (k + 1)) := rfl

/-- Exact single-step solid-phase lithium conservation across the negative and positive electrodes
for the forward-Euler update. -/
theorem eulerSolid_step_mass_conservation (P : CellParams) [P.IsPhysical]
    (dt cNegPrev cPosPrev I : ℝ) :
    P.porosityNeg * P.lenNeg * P.eulerSolidNegStep dt cNegPrev I +
      P.porosityPos * P.lenPos * P.eulerSolidPosStep dt cPosPrev I =
      P.porosityNeg * P.lenNeg * cNegPrev + P.porosityPos * P.lenPos * cPosPrev := by
  have hA := (IsPhysical.area_pos (P := P)).ne'; have hF := (IsPhysical.faraday_pos (P := P)).ne'
  have hεn := (IsPhysical.porosityNeg_pos (P := P)).ne'
  have hLn := (IsPhysical.lenNeg_pos (P := P)).ne'
  have hεp := (IsPhysical.porosityPos_pos (P := P)).ne'
  have hLp := (IsPhysical.lenPos_pos (P := P)).ne'
  rw [eulerSolidNegStep_def, eulerSolidPosStep_def]; field_simp [hA, hF, hεn, hLn, hεp, hLp]; ring

/-- Exact multi-step solid-phase lithium conservation at every discrete step $k \in \mathbb{N}$. -/
theorem eulerSolid_seq_mass_conservation (P : CellParams) [P.IsPhysical]
    (dt cNeg0 cPos0 : ℝ) (I : ℕ → ℝ) (k : ℕ) :
    P.porosityNeg * P.lenNeg * P.eulerSolidNegSeq dt cNeg0 I k +
      P.porosityPos * P.lenPos * P.eulerSolidPosSeq dt cPos0 I k =
      P.porosityNeg * P.lenNeg * cNeg0 + P.porosityPos * P.lenPos * cPos0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [eulerSolidNegSeq_succ, eulerSolidPosSeq_succ, P.eulerSolid_step_mass_conservation, ih]

/-- Closed-form cumulative-charge representation of `eulerSolidNegSeq` at step $k$. -/
theorem eulerSolidNegSeq_eq_sub_sum (P : CellParams) (dt cNeg0 : ℝ) (I : ℕ → ℝ) (k : ℕ) :
    P.eulerSolidNegSeq dt cNeg0 I k =
      cNeg0 - dt / (P.area * P.faraday * P.porosityNeg * P.lenNeg) *
        ∑ j ∈ Finset.range k, I (j + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [eulerSolidNegSeq_succ, ih, eulerSolidNegStep_def, Finset.sum_range_succ]; ring

/-- Closed-form cumulative-charge representation of `eulerSolidPosSeq` at step $k$. -/
theorem eulerSolidPosSeq_eq_add_sum (P : CellParams) (dt cPos0 : ℝ) (I : ℕ → ℝ) (k : ℕ) :
    P.eulerSolidPosSeq dt cPos0 I k =
      cPos0 + dt / (P.area * P.faraday * P.porosityPos * P.lenPos) *
        ∑ j ∈ Finset.range k, I (j + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [eulerSolidPosSeq_succ, ih, eulerSolidPosStep_def, Finset.sum_range_succ]; ring

/-- Lower current-intensity bound preventing anode solid saturation and cathode solid depletion in a
single forward-Euler step of size $\Delta t$. -/
noncomputable def solidStepLimitNeg (P : CellParams) (dt cNegPrev cPosPrev : ℝ) : ℝ :=
  max (-(P.area * P.faraday * P.porosityNeg * P.lenNeg * (P.maxConcNeg - cNegPrev) / dt))
    (-(P.area * P.faraday * P.porosityPos * P.lenPos * cPosPrev / dt))

/-- Upper current-intensity bound preventing anode solid depletion and cathode solid saturation in a
single forward-Euler step of size $\Delta t$. -/
noncomputable def solidStepLimitPos (P : CellParams) (dt cNegPrev cPosPrev : ℝ) : ℝ :=
  min (P.area * P.faraday * P.porosityNeg * P.lenNeg * cNegPrev / dt)
    (P.area * P.faraday * P.porosityPos * P.lenPos * (P.maxConcPos - cPosPrev) / dt)

theorem solidStepLimitNeg_def (P : CellParams) (dt cNegPrev cPosPrev : ℝ) :
    P.solidStepLimitNeg dt cNegPrev cPosPrev =
      max (-(P.area * P.faraday * P.porosityNeg * P.lenNeg * (P.maxConcNeg - cNegPrev) / dt))
        (-(P.area * P.faraday * P.porosityPos * P.lenPos * cPosPrev / dt)) := rfl
theorem solidStepLimitPos_def (P : CellParams) (dt cNegPrev cPosPrev : ℝ) :
    P.solidStepLimitPos dt cNegPrev cPosPrev =
      min (P.area * P.faraday * P.porosityNeg * P.lenNeg * cNegPrev / dt)
        (P.area * P.faraday * P.porosityPos * P.lenPos * (P.maxConcPos - cPosPrev) / dt) := rfl

private lemma solidCapNeg_pos (P : CellParams) [P.IsPhysical] :
    0 < P.area * P.faraday * P.porosityNeg * P.lenNeg :=
  mul_pos (mul_pos (mul_pos IsPhysical.area_pos IsPhysical.faraday_pos) IsPhysical.porosityNeg_pos)
    IsPhysical.lenNeg_pos
private lemma solidCapPos_pos (P : CellParams) [P.IsPhysical] :
    0 < P.area * P.faraday * P.porosityPos * P.lenPos :=
  mul_pos (mul_pos (mul_pos IsPhysical.area_pos IsPhysical.faraday_pos) IsPhysical.porosityPos_pos)
    IsPhysical.lenPos_pos

/-- Strict negativity of `solidStepLimitNeg` for $\Delta t > 0$ and strictly interior prior solid
concentrations $c_{n,\mathrm{prev}} < c_n^{\max}$ and $0 < c_{p,\mathrm{prev}}$. -/
theorem solidStepLimitNeg_neg (P : CellParams) [P.IsPhysical] {dt cNegPrev cPosPrev : ℝ}
    (hdt : 0 < dt) (hcNeg_max : cNegPrev < P.maxConcNeg) (hcPos : 0 < cPosPrev) :
    P.solidStepLimitNeg dt cNegPrev cPosPrev < 0 := by
  rw [solidStepLimitNeg_def, max_lt_iff]
  exact ⟨neg_neg_of_pos (div_pos (mul_pos P.solidCapNeg_pos (sub_pos.mpr hcNeg_max)) hdt),
    neg_neg_of_pos (div_pos (mul_pos P.solidCapPos_pos hcPos) hdt)⟩

/-- Strict positivity of `solidStepLimitPos` for $\Delta t > 0$ and strictly interior prior solid
concentrations $0 < c_{n,\mathrm{prev}}$ and $c_{p,\mathrm{prev}} < c_p^{\max}$. -/
theorem solidStepLimitPos_pos (P : CellParams) [P.IsPhysical] {dt cNegPrev cPosPrev : ℝ}
    (hdt : 0 < dt) (hcNeg : 0 < cNegPrev) (hcPos_max : cPosPrev < P.maxConcPos) :
    0 < P.solidStepLimitPos dt cNegPrev cPosPrev := by
  rw [solidStepLimitPos_def, lt_min_iff]
  exact ⟨div_pos (mul_pos P.solidCapNeg_pos hcNeg) hdt,
    div_pos (mul_pos P.solidCapPos_pos (sub_pos.mpr hcPos_max)) hdt⟩

private lemma step_sub_pos_iff {dt Q c I : ℝ} (hdt : 0 < dt) (hQ : 0 < Q) :
    0 < c - dt * (I / Q) ↔ I < Q * c / dt := by
  rw [sub_pos, ← mul_div_assoc, div_lt_iff₀ hQ, ← lt_div_iff₀' hdt, mul_comm c Q]
private lemma step_sub_lt_iff {dt Q c cMax I : ℝ} (hdt : 0 < dt) (hQ : 0 < Q) :
    c - dt * (I / Q) < cMax ↔ -(Q * (cMax - c) / dt) < I := by
  rw [sub_lt_comm, ← mul_div_assoc, lt_div_iff₀ hQ,
    show (c - cMax) * Q = -(Q * (cMax - c)) by ring, ← div_lt_iff₀' hdt, neg_div]

/-- Exact characterization of the current intensities $I$ preserving strictly interior solid
concentrations $\overline{c}_n[k] \in (0, c_n^{\max})$ and $\overline{c}_p[k] \in (0, c_p^{\max})$
in a single forward-Euler step of size $\Delta t > 0$. -/
theorem eulerSolidStep_admissible_iff (P : CellParams) [P.IsPhysical] {dt : ℝ} (hdt : 0 < dt)
    (cNegPrev cPosPrev I : ℝ) :
    (0 < P.eulerSolidNegStep dt cNegPrev I ∧
        P.eulerSolidNegStep dt cNegPrev I < P.maxConcNeg ∧
        0 < P.eulerSolidPosStep dt cPosPrev I ∧
        P.eulerSolidPosStep dt cPosPrev I < P.maxConcPos) ↔
      I ∈ Set.Ioo (P.solidStepLimitNeg dt cNegPrev cPosPrev)
        (P.solidStepLimitPos dt cNegPrev cPosPrev) := by
  have h1 := step_sub_pos_iff (c := cNegPrev) (I := I) hdt P.solidCapNeg_pos
  have h2 := step_sub_lt_iff (c := cNegPrev) (cMax := P.maxConcNeg) (I := I) hdt P.solidCapNeg_pos
  have hneg : dt * (I / (P.area * P.faraday * P.porosityPos * P.lenPos)) =
      -(dt * (-I / (P.area * P.faraday * P.porosityPos * P.lenPos))) := by ring
  have h3 : 0 < P.eulerSolidPosStep dt cPosPrev I ↔
      -(P.area * P.faraday * P.porosityPos * P.lenPos * cPosPrev / dt) < I := by
    rw [eulerSolidPosStep_def, hneg, ← sub_eq_add_neg]
    exact (step_sub_pos_iff (c := cPosPrev) (I := -I) hdt P.solidCapPos_pos).trans neg_lt
  have h4 : P.eulerSolidPosStep dt cPosPrev I < P.maxConcPos ↔
      I < P.area * P.faraday * P.porosityPos * P.lenPos * (P.maxConcPos - cPosPrev) / dt := by
    rw [eulerSolidPosStep_def, hneg, ← sub_eq_add_neg]
    exact (step_sub_lt_iff (c := cPosPrev) (cMax := P.maxConcPos) (I := -I) hdt
      P.solidCapPos_pos).trans neg_lt_neg_iff
  rw [eulerSolidNegStep_def, h1, h2, h3, h4, Set.mem_Ioo, solidStepLimitNeg_def,
    solidStepLimitPos_def, max_lt_iff, lt_min_iff]
  tauto

/-- Discrete electrolyte balance, exact cation mass conservation, and sharp spatial nonnegativity at
step $k \in \mathbb{N}$ for any prescribed discrete current trajectory $I : \mathbb{N} \to
\mathbb{R}$. -/
theorem discrete_electrolyte_step_system (P : CellParams) [P.IsPhysical] (I : ℕ → ℝ) (k : ℕ) :
    P.porosityVolume * P.avgElecSep (I k) =
      P.initialElectrolyteMass + P.molarFluxFactor (I k) *
        (P.porosityPos * P.lenPos * P.transportResPos -
          P.porosityNeg * P.lenNeg * P.transportResNeg) ∧
    P.avgElecNeg (I k) = P.avgElecSep (I k) + P.molarFluxFactor (I k) * P.transportResNeg ∧
    P.avgElecPos (I k) = P.avgElecSep (I k) - P.molarFluxFactor (I k) * P.transportResPos ∧
    P.porosityNeg * P.lenNeg * P.avgElecNeg (I k) +
      P.porositySep * P.lenSep * P.avgElecSep (I k) +
      P.porosityPos * P.lenPos * P.avgElecPos (I k) = P.initialElectrolyteMass ∧
    ((∀ x ∈ P.omegaCell, 0 ≤ P.elecConcProfile (I k) x) ↔
      I k ∈ Set.Icc P.diffusionLimitNeg P.diffusionLimitPos) :=
  ⟨by rw [P.avgElecSep_def, mul_div_cancel₀ _ P.porosityVolume_pos.ne'],
    P.avgElecNeg_def (I k), P.avgElecPos_def (I k), P.avgElec_mass_conservation (I k),
    P.forall_omegaCell_elecConcProfile_nonneg_iff (I k)⟩

/-! ### 2. Coupled Implicit Single-Step System (§6.3, Group (1) + Group (2)) -/

/-- Coupled interface-to-collector electrolyte concentration ratio
$R_c(I) = (\hat{c}_{ep,c}(I)\,\hat{c}_{es}(x_{ep}; I)) /
(\hat{c}_{es}(x_{en}; I)\,\hat{c}_{en,c}(I))$. -/
noncomputable def coupledConcRatio (P : CellParams) (I : ℝ) : ℝ :=
  (P.collectorElecPos I * P.interfaceElecPos I) / (P.interfaceElecNeg I * P.collectorElecNeg I)

/-- Coupled electrolyte concentration potential drop $\Delta_c(I)$ induced by intensity $I$. -/
noncomputable def coupledConcDrop (P : CellParams) (I : ℝ) : ℝ :=
  concPotentialDrop P.transference P.invThermalPotential (P.collectorElecNeg I)
    (P.interfaceElecNeg I) (P.interfaceElecPos I) (P.collectorElecPos I)

/-- Coupled single-step anode Butler–Volmer exchange amplitude
$\iota_n(\overline{c}_n[k](I), \hat{c}_{en}(I))$. -/
noncomputable def coupledIotaNeg (P : CellParams) (dt cNegPrev I : ℝ) : ℝ :=
  P.iotaNeg (P.eulerSolidNegStep dt cNegPrev I) (P.avgElecNeg I)

/-- Coupled single-step cathode Butler–Volmer exchange amplitude
$\iota_p(\overline{c}_p[k](I), \hat{c}_{ep}(I))$. -/
noncomputable def coupledIotaPos (P : CellParams) (dt cPosPrev I : ℝ) : ℝ :=
  P.iotaPos (P.eulerSolidPosStep dt cPosPrev I) (P.avgElecPos I)

/-- Coupled single-step cell residual potential $V_{\mathrm{res}}[k](I, R_{\mathrm{ext}})$ combining
Group (1) concentration updates and Group (2) potential-intensity relations. -/
noncomputable def coupledResidualPotential
    (P : CellParams) (dt cNegPrev cPosPrev Uext I Rext : ℝ) : ℝ :=
  P.steadyResidualPotential Uext (P.coupledConcDrop I) (P.coupledIotaNeg dt cNegPrev I)
    (P.coupledIotaPos dt cPosPrev I) I Rext

theorem coupledConcRatio_def (P : CellParams) (I : ℝ) :
    P.coupledConcRatio I = (P.collectorElecPos I * P.interfaceElecPos I) /
      (P.interfaceElecNeg I * P.collectorElecNeg I) := rfl
theorem coupledConcDrop_def (P : CellParams) (I : ℝ) :
    P.coupledConcDrop I = concPotentialDrop P.transference P.invThermalPotential
      (P.collectorElecNeg I) (P.interfaceElecNeg I) (P.interfaceElecPos I)
      (P.collectorElecPos I) := rfl
theorem coupledIotaNeg_def (P : CellParams) (dt cNegPrev I : ℝ) :
    P.coupledIotaNeg dt cNegPrev I =
      P.iotaNeg (P.eulerSolidNegStep dt cNegPrev I) (P.avgElecNeg I) := rfl
theorem coupledIotaPos_def (P : CellParams) (dt cPosPrev I : ℝ) :
    P.coupledIotaPos dt cPosPrev I =
      P.iotaPos (P.eulerSolidPosStep dt cPosPrev I) (P.avgElecPos I) := rfl
theorem coupledResidualPotential_def (P : CellParams) (dt cNegPrev cPosPrev Uext I Rext : ℝ) :
    P.coupledResidualPotential dt cNegPrev cPosPrev Uext I Rext = P.steadyResidualPotential Uext
      (P.coupledConcDrop I) (P.coupledIotaNeg dt cNegPrev I) (P.coupledIotaPos dt cPosPrev I)
      I Rext := rfl

/-- Logarithmic representation $\Delta_c(I) = \frac{2 t^+ - 1}{2 f} \ln R_c(I)$ of
`coupledConcDrop`. -/
theorem coupledConcDrop_eq_mul_log (P : CellParams) (I : ℝ) :
    P.coupledConcDrop I =
      (2 * P.transference - 1) / (2 * P.invThermalPotential) * Real.log (P.coupledConcRatio I) := by
  rw [coupledConcDrop_def, concPotentialDrop_def, coupledConcRatio_def]

/-- Affine dependence of `coupledResidualPotential` on external resistance $R_{\mathrm{ext}}$. -/
theorem coupledResidualPotential_eq_zero_Rext_sub
    (P : CellParams) (dt cNegPrev cPosPrev Uext I Rext : ℝ) :
    P.coupledResidualPotential dt cNegPrev cPosPrev Uext I Rext =
      P.coupledResidualPotential dt cNegPrev cPosPrev Uext I 0 - Rext * I := by
  rw [coupledResidualPotential_def, coupledResidualPotential_def, steadyResidualPotential_def,
    steadyResidualPotential_def, residualPotential_eq_zero_Rext_sub]

@[simp, grind =] theorem coupledConcRatio_zero (P : CellParams) [P.IsPhysical] :
    P.coupledConcRatio 0 = 1 := by
  rw [coupledConcRatio_def, P.collectorElecPos_zero, P.interfaceElecPos_zero,
    P.interfaceElecNeg_zero, P.collectorElecNeg_zero,
    div_self (mul_pos IsPhysical.initConcElec_pos IsPhysical.initConcElec_pos).ne']
@[simp, grind =] theorem coupledConcDrop_zero (P : CellParams) [P.IsPhysical] :
    P.coupledConcDrop 0 = 0 := by
  rw [coupledConcDrop_def, P.collectorElecNeg_zero, P.interfaceElecNeg_zero,
    P.interfaceElecPos_zero, P.collectorElecPos_zero,
    concPotentialDrop_same _ _ IsPhysical.initConcElec_pos]
@[simp, grind =] theorem coupledIotaNeg_zero_intensity (P : CellParams) [P.IsPhysical]
    (dt cNegPrev : ℝ) : P.coupledIotaNeg dt cNegPrev 0 = P.iotaNeg cNegPrev P.initConcElec := by
  simp [coupledIotaNeg_def]
@[simp, grind =] theorem coupledIotaPos_zero_intensity (P : CellParams) [P.IsPhysical]
    (dt cPosPrev : ℝ) : P.coupledIotaPos dt cPosPrev 0 = P.iotaPos cPosPrev P.initConcElec := by
  simp [coupledIotaPos_def]
@[simp, grind =] theorem coupledResidualPotential_zero_intensity (P : CellParams) [P.IsPhysical]
    (dt cNegPrev cPosPrev Uext Rext : ℝ) :
    P.coupledResidualPotential dt cNegPrev cPosPrev Uext 0 Rext = P.ocpPos - P.ocpNeg - Uext := by
  rw [coupledResidualPotential_def, P.steadyResidualPotential_zero_intensity,
    P.coupledConcDrop_zero, P.steadyOpenCircuitVoltage_def, sub_zero]

/-- At the upper diffusion-limited current $I_e^+$, the cathode-collector concentration vanishes and
forces `P.coupledConcRatio P.diffusionLimitPos = 0`, outside the $(0, +\infty)$ domain of $\ln$. -/
@[simp, grind =] theorem coupledConcRatio_diffusionLimitPos (P : CellParams) [P.IsPhysical] :
    P.coupledConcRatio P.diffusionLimitPos = 0 := by
  rw [coupledConcRatio_def, P.collectorElecPos_diffusionLimitPos, zero_mul, zero_div]

/-- At the lower diffusion-limited current $I_e^-$, the anode-collector concentration vanishes and
forces the denominator of `P.coupledConcRatio` to vanish. -/
theorem coupledConcRatio_denom_diffusionLimitNeg (P : CellParams) [P.IsPhysical] :
    P.interfaceElecNeg P.diffusionLimitNeg * P.collectorElecNeg P.diffusionLimitNeg = 0 := by
  rw [P.collectorElecNeg_diffusionLimitNeg, mul_zero]

/-- Strict positivity of `coupledConcRatio I` for every eligible current $I \in (I_e^-, I_e^+)$. -/
theorem coupledConcRatio_pos_of_mem_Ioo (P : CellParams) [P.IsPhysical] {I : ℝ}
    (hI : I ∈ Set.Ioo P.diffusionLimitNeg P.diffusionLimitPos) : 0 < P.coupledConcRatio I := by
  rw [coupledConcRatio_def]
  exact div_pos (mul_pos (P.collectorElecPos_pos_of_mem_Ioo hI)
    (P.interfaceElecPos_pos_of_mem_Ioo hI))
    (mul_pos (P.interfaceElecNeg_pos_of_mem_Ioo hI) (P.collectorElecNeg_pos_of_mem_Ioo hI))

private lemma affine_ratio_lt_of_lt {c0 m1 m2 x y : ℝ} (hc0 : 0 < c0) (hm : m1 < m2)
    (hxy : x < y) (hgx : 0 < c0 + m2 * x) (hgy : 0 < c0 + m2 * y) :
    (c0 + m1 * y) / (c0 + m2 * y) < (c0 + m1 * x) / (c0 + m2 * x) := by
  rw [div_lt_div_iff₀ hgy hgx]
  have hdiff : (c0 + m1 * x) * (c0 + m2 * y) - (c0 + m1 * y) * (c0 + m2 * x) =
      c0 * (m2 - m1) * (y - x) := by ring
  linarith [mul_pos (mul_pos hc0 (sub_pos.mpr hm)) (sub_pos.mpr hxy)]

private lemma avgElecSep_eq_affine (P : CellParams) [P.IsPhysical] (I : ℝ) :
    P.avgElecSep I = P.initConcElec +
      ((1 - P.transference) / (P.area * P.faraday) *
        ((P.porosityPos * P.lenPos * P.transportResPos -
          P.porosityNeg * P.lenNeg * P.transportResNeg) / P.porosityVolume)) * I := by
  have hV : P.porosityVolume ≠ 0 := P.porosityVolume_pos.ne'
  rw [avgElecSep_def, initialElectrolyteMass_def, molarFluxFactor_def]; field_simp [hV]

/-- Strict decrease of `coupledConcRatio` across the open diffusion-limited interval
$(I_e^-, I_e^+)$. -/
theorem strictAntiOn_coupledConcRatio (P : CellParams) [P.IsPhysical] :
    StrictAntiOn P.coupledConcRatio (Set.Ioo P.diffusionLimitNeg P.diffusionLimitPos) := by
  intro I₁ hI₁ I₂ hI₂ hlt
  have hcol_lt : P.collectorElecPos I₂ / P.collectorElecNeg I₂ <
      P.collectorElecPos I₁ / P.collectorElecNeg I₁ := by
    have hm : -P.collectorElecPosSlopeMag < P.collectorElecNegSlope :=
      (neg_neg_of_pos P.collectorElecPosSlopeMag_pos).trans P.collectorElecNegSlope_pos
    have hg1 : 0 < P.initConcElec + P.collectorElecNegSlope * I₁ := by
      rw [← P.collectorElecNeg_eq_affine]; exact P.collectorElecNeg_pos_of_mem_Ioo hI₁
    have hg2 : 0 < P.initConcElec + P.collectorElecNegSlope * I₂ := by
      rw [← P.collectorElecNeg_eq_affine]; exact P.collectorElecNeg_pos_of_mem_Ioo hI₂
    simpa only [P.collectorElecPos_eq_affine, P.collectorElecNeg_eq_affine, sub_eq_add_neg,
      neg_mul] using affine_ratio_lt_of_lt IsPhysical.initConcElec_pos hm hlt hg1 hg2
  set kFlux := (1 - P.transference) / (P.area * P.faraday)
  set sSep := kFlux * ((P.porosityPos * P.lenPos * P.transportResPos -
    P.porosityNeg * P.lenNeg * P.transportResNeg) / P.porosityVolume)
  set dSep := kFlux * (P.lenSep / (2 * P.diffElecSep))
  have hkFlux : 0 < kFlux :=
    div_pos P.one_sub_transference_pos (mul_pos IsPhysical.area_pos IsPhysical.faraday_pos)
  have hint_pos_eq : ∀ I, P.interfaceElecPos I = P.initConcElec + (sSep - dSep) * I := fun I ↦ by
    rw [interfaceElecPos_def, P.avgElecSep_eq_affine I, molarFluxFactor_def]; ring
  have hint_neg_eq : ∀ I, P.interfaceElecNeg I = P.initConcElec + (sSep + dSep) * I := fun I ↦ by
    rw [interfaceElecNeg_def, P.avgElecSep_eq_affine I, molarFluxFactor_def]; ring
  have hdSep_pos : 0 < dSep :=
    mul_pos hkFlux (div_pos IsPhysical.lenSep_pos (mul_pos zero_lt_two IsPhysical.diffElecSep_pos))
  have hint_lt : P.interfaceElecPos I₂ / P.interfaceElecNeg I₂ <
      P.interfaceElecPos I₁ / P.interfaceElecNeg I₁ := by
    have hg1 : 0 < P.initConcElec + (sSep + dSep) * I₁ := by
      rw [← hint_neg_eq]; exact P.interfaceElecNeg_pos_of_mem_Ioo hI₁
    have hg2 : 0 < P.initConcElec + (sSep + dSep) * I₂ := by
      rw [← hint_neg_eq]; exact P.interfaceElecNeg_pos_of_mem_Ioo hI₂
    rw [hint_pos_eq, hint_pos_eq, hint_neg_eq, hint_neg_eq]
    exact affine_ratio_lt_of_lt IsPhysical.initConcElec_pos (by linarith) hlt hg1 hg2
  have hcol_pos : 0 < P.collectorElecPos I₂ / P.collectorElecNeg I₂ :=
    div_pos (P.collectorElecPos_pos_of_mem_Ioo hI₂) (P.collectorElecNeg_pos_of_mem_Ioo hI₂)
  have hint_pos : 0 < P.interfaceElecPos I₂ / P.interfaceElecNeg I₂ :=
    div_pos (P.interfaceElecPos_pos_of_mem_Ioo hI₂) (P.interfaceElecNeg_pos_of_mem_Ioo hI₂)
  have hprod := mul_lt_mul'' hcol_lt hint_lt hcol_pos.le hint_pos.le
  simpa only [div_mul_div_comm, mul_comm (P.collectorElecNeg _), ← coupledConcRatio_def] using hprod

private lemma continuous_molarFluxFactor (P : CellParams) : Continuous P.molarFluxFactor := by
  rw [show P.molarFluxFactor = _ from funext P.molarFluxFactor_def]; fun_prop
private lemma continuous_avgElecSep (P : CellParams) : Continuous P.avgElecSep := by
  have hc := P.continuous_molarFluxFactor
  rw [show P.avgElecSep = _ from funext P.avgElecSep_def]; fun_prop
private lemma continuous_avgElecNeg (P : CellParams) : Continuous P.avgElecNeg := by
  have hs := P.continuous_avgElecSep; have hc := P.continuous_molarFluxFactor
  rw [show P.avgElecNeg = _ from funext P.avgElecNeg_def]; fun_prop
private lemma continuous_avgElecPos (P : CellParams) : Continuous P.avgElecPos := by
  have hs := P.continuous_avgElecSep; have hc := P.continuous_molarFluxFactor
  rw [show P.avgElecPos = _ from funext P.avgElecPos_def]; fun_prop
private lemma continuous_collectorElecNeg (P : CellParams) : Continuous P.collectorElecNeg := by
  have hn := P.continuous_avgElecNeg; have hc := P.continuous_molarFluxFactor
  rw [show P.collectorElecNeg = _ from funext P.collectorElecNeg_def]; fun_prop
private lemma continuous_interfaceElecNeg (P : CellParams) : Continuous P.interfaceElecNeg := by
  have hs := P.continuous_avgElecSep; have hc := P.continuous_molarFluxFactor
  rw [show P.interfaceElecNeg = _ from funext P.interfaceElecNeg_def]; fun_prop
private lemma continuous_interfaceElecPos (P : CellParams) : Continuous P.interfaceElecPos := by
  have hs := P.continuous_avgElecSep; have hc := P.continuous_molarFluxFactor
  rw [show P.interfaceElecPos = _ from funext P.interfaceElecPos_def]; fun_prop
private lemma continuous_collectorElecPos (P : CellParams) : Continuous P.collectorElecPos := by
  have hp := P.continuous_avgElecPos; have hc := P.continuous_molarFluxFactor
  rw [show P.collectorElecPos = _ from funext P.collectorElecPos_def]; fun_prop

private lemma interfaceElecNeg_diffusionLimitPos_pos (P : CellParams) [P.IsPhysical] :
    0 < P.interfaceElecNeg P.diffusionLimitPos := by
  have hflux : 0 < P.molarFluxFactor P.diffusionLimitPos := by
    rw [molarFluxFactor_def]
    exact mul_pos (div_pos P.one_sub_transference_pos
      (mul_pos IsPhysical.area_pos IsPhysical.faraday_pos)) P.diffusionLimitPos_pos
  have hep : 0 < P.interfaceElecPos P.diffusionLimitPos := by
    rw [← P.elecConcPosProfile_xEp, elecConcPosProfile_def, P.collectorElecPos_diffusionLimitPos,
      zero_add, show P.xEp - P.xCp = -P.lenPos by linarith [P.xCp_sub_xEp], neg_sq]
    exact mul_pos hflux (div_pos (sq_pos_of_pos IsPhysical.lenPos_pos)
      (mul_pos (mul_pos zero_lt_two IsPhysical.lenPos_pos) IsPhysical.diffElecPos_pos))
  have hsep : 0 < P.lenSep / (2 * P.diffElecSep) :=
    div_pos IsPhysical.lenSep_pos (mul_pos zero_lt_two IsPhysical.diffElecSep_pos)
  rw [interfaceElecNeg_def]; rw [interfaceElecPos_def] at hep; linarith [mul_pos hflux hsep]

private lemma interfaceElecPos_diffusionLimitNeg_pos (P : CellParams) [P.IsPhysical] :
    0 < P.interfaceElecPos P.diffusionLimitNeg := by
  have hflux : 0 < -P.molarFluxFactor P.diffusionLimitNeg := by
    rw [molarFluxFactor_def]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (div_pos P.one_sub_transference_pos
      (mul_pos IsPhysical.area_pos IsPhysical.faraday_pos)) P.diffusionLimitNeg_neg)
  have hen : 0 < P.interfaceElecNeg P.diffusionLimitNeg := by
    rw [← P.elecConcNegProfile_xEn, elecConcNegProfile_def, P.collectorElecNeg_diffusionLimitNeg,
      zero_sub, neg_mul_eq_neg_mul, P.xEn_sub_xCn]
    exact mul_pos hflux (div_pos (sq_pos_of_pos IsPhysical.lenNeg_pos)
      (mul_pos (mul_pos zero_lt_two IsPhysical.diffElecNeg_pos) IsPhysical.lenNeg_pos))
  have hsep : 0 < P.lenSep / (2 * P.diffElecSep) :=
    div_pos IsPhysical.lenSep_pos (mul_pos zero_lt_two IsPhysical.diffElecSep_pos)
  rw [interfaceElecPos_def]; rw [interfaceElecNeg_def] at hen; linarith [mul_pos hflux hsep]

/-- Left-hand limit $\lim_{I \to (I_e^+)^-} R_c(I) = 0$ at the discharging diffusion limit. -/
theorem tendsto_coupledConcRatio_diffusionLimitPos (P : CellParams) [P.IsPhysical] :
    Filter.Tendsto P.coupledConcRatio
      (nhdsWithin P.diffusionLimitPos (Set.Iio P.diffusionLimitPos)) (nhds 0) := by
  have hden_pos : 0 < P.interfaceElecNeg P.diffusionLimitPos *
      P.collectorElecNeg P.diffusionLimitPos :=
    mul_pos P.interfaceElecNeg_diffusionLimitPos_pos ((P.collectorElecNeg_pos_iff
      P.diffusionLimitPos).mpr P.diffusionLimitNeg_lt_diffusionLimitPos)
  have hcont_at : ContinuousAt P.coupledConcRatio P.diffusionLimitPos := by
    rw [show P.coupledConcRatio = _ from funext P.coupledConcRatio_def]
    exact (P.continuous_collectorElecPos.continuousAt.mul
      P.continuous_interfaceElecPos.continuousAt).div
      (P.continuous_interfaceElecNeg.continuousAt.mul
        P.continuous_collectorElecNeg.continuousAt) hden_pos.ne'
  simpa only [P.coupledConcRatio_diffusionLimitPos] using
    hcont_at.tendsto.mono_left nhdsWithin_le_nhds

/-- Right-hand divergence $\lim_{I \to (I_e^-)^+} R_c(I) = +\infty$ at the charging limit. -/
theorem tendsto_coupledConcRatio_diffusionLimitNeg_atTop (P : CellParams) [P.IsPhysical] :
    Filter.Tendsto P.coupledConcRatio
      (nhdsWithin P.diffusionLimitNeg (Set.Ioi P.diffusionLimitNeg)) Filter.atTop := by
  have hnum_pos : 0 < P.collectorElecPos P.diffusionLimitNeg *
      P.interfaceElecPos P.diffusionLimitNeg :=
    mul_pos ((P.collectorElecPos_pos_iff P.diffusionLimitNeg).mpr
      P.diffusionLimitNeg_lt_diffusionLimitPos) P.interfaceElecPos_diffusionLimitNeg_pos
  have hnum := ((P.continuous_collectorElecPos.tendsto P.diffusionLimitNeg).mul
    (P.continuous_interfaceElecPos.tendsto P.diffusionLimitNeg)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi P.diffusionLimitNeg))
  have hden_nhds : Tendsto (fun I ↦ P.interfaceElecNeg I * P.collectorElecNeg I)
      (𝓝[>] P.diffusionLimitNeg) (𝓝 0) := by
    have h := ((P.continuous_interfaceElecNeg.tendsto P.diffusionLimitNeg).mul
      (P.continuous_collectorElecNeg.tendsto P.diffusionLimitNeg)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi P.diffusionLimitNeg))
    rwa [P.coupledConcRatio_denom_diffusionLimitNeg] at h
  have hIoo : Set.Ioo P.diffusionLimitNeg P.diffusionLimitPos ∈ 𝓝[>] P.diffusionLimitNeg :=
    inter_mem_nhdsWithin _ (Iio_mem_nhds P.diffusionLimitNeg_lt_diffusionLimitPos)
  have hden_pos : Tendsto (fun I ↦ P.interfaceElecNeg I * P.collectorElecNeg I)
      (𝓝[>] P.diffusionLimitNeg) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden_nhds
      (Filter.eventually_of_mem hIoo fun _ hI ↦
        mul_pos (P.interfaceElecNeg_pos_of_mem_Ioo hI) (P.collectorElecNeg_pos_of_mem_Ioo hI))
  exact (Filter.Tendsto.pos_mul_atTop hnum_pos hnum (tendsto_inv_nhdsGT_zero.comp hden_pos)).congr
    fun I ↦ by rw [coupledConcRatio_def, div_eq_mul_inv]; rfl

/-- For $t^+ < 1 / 2$, `coupledConcDrop` is strictly increasing on $(I_e^-, I_e^+)$. -/
theorem strictMonoOn_coupledConcDrop (P : CellParams) [P.IsPhysical] (ht : P.transference < 1 / 2) :
    StrictMonoOn P.coupledConcDrop (Set.Ioo P.diffusionLimitNeg P.diffusionLimitPos) := by
  intro I₁ hI₁ I₂ hI₂ hlt
  have hlog := Real.log_lt_log (P.coupledConcRatio_pos_of_mem_Ioo hI₂)
    (P.strictAntiOn_coupledConcRatio hI₁ hI₂ hlt)
  rw [P.coupledConcDrop_eq_mul_log I₁, P.coupledConcDrop_eq_mul_log I₂]
  exact mul_lt_mul_of_neg_left hlog
    (div_neg_of_neg_of_pos (by linarith) (mul_pos zero_lt_two IsPhysical.invThermalPotential_pos))

/-- For $t^+ \le 1 / 2$, `coupledConcDrop` is nondecreasing across $(I_e^-, I_e^+)$. -/
theorem monotoneOn_coupledConcDrop (P : CellParams) [P.IsPhysical] (ht : P.transference ≤ 1 / 2) :
    MonotoneOn P.coupledConcDrop (Set.Ioo P.diffusionLimitNeg P.diffusionLimitPos) := by
  intro I₁ hI₁ I₂ hI₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · have hlog := (Real.log_lt_log (P.coupledConcRatio_pos_of_mem_Ioo hI₂)
      (P.strictAntiOn_coupledConcRatio hI₁ hI₂ hlt)).le
    rw [P.coupledConcDrop_eq_mul_log I₁, P.coupledConcDrop_eq_mul_log I₂]
    exact mul_le_mul_of_nonpos_left hlog (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (mul_pos zero_lt_two IsPhysical.invThermalPotential_pos).le)

/-- For $t^+ < 1 / 2$, `coupledConcDrop I` diverges to $+\infty$ as $I \to (I_e^+)^-$. -/
theorem tendsto_coupledConcDrop_diffusionLimitPos_atTop (P : CellParams) [P.IsPhysical]
    (ht : P.transference < 1 / 2) :
    Filter.Tendsto P.coupledConcDrop
      (nhdsWithin P.diffusionLimitPos (Set.Iio P.diffusionLimitPos)) Filter.atTop := by
  have hIoo : Set.Ioo P.diffusionLimitNeg P.diffusionLimitPos ∈ 𝓝[<] P.diffusionLimitPos :=
    inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds P.diffusionLimitNeg_lt_diffusionLimitPos))
      self_mem_nhdsWithin
  have hrat_pos : Tendsto P.coupledConcRatio (𝓝[<] P.diffusionLimitPos) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      P.tendsto_coupledConcRatio_diffusionLimitPos
      (Filter.eventually_of_mem hIoo fun _ hI ↦ P.coupledConcRatio_pos_of_mem_Ioo hI)
  rw [show P.coupledConcDrop = _ from funext P.coupledConcDrop_eq_mul_log]
  exact (Real.tendsto_log_nhdsGT_zero.comp hrat_pos).const_mul_atBot_of_neg
    (div_neg_of_neg_of_pos (by linarith) (mul_pos zero_lt_two IsPhysical.invThermalPotential_pos))

/-- For $t^+ < 1 / 2$, `coupledConcDrop I` diverges to $-\infty$ as $I \to (I_e^-)^+$. -/
theorem tendsto_coupledConcDrop_diffusionLimitNeg_atBot (P : CellParams) [P.IsPhysical]
    (ht : P.transference < 1 / 2) :
    Filter.Tendsto P.coupledConcDrop
      (nhdsWithin P.diffusionLimitNeg (Set.Ioi P.diffusionLimitNeg)) Filter.atBot := by
  rw [show P.coupledConcDrop = _ from funext P.coupledConcDrop_eq_mul_log]
  exact (Real.tendsto_log_atTop.comp
    P.tendsto_coupledConcRatio_diffusionLimitNeg_atTop).const_mul_atTop_of_neg
      (div_neg_of_neg_of_pos (by linarith) (mul_pos zero_lt_two IsPhysical.invThermalPotential_pos))

private lemma continuousOn_coupledConcDrop_Ioo (P : CellParams) [P.IsPhysical] :
    ContinuousOn P.coupledConcDrop (Set.Ioo P.diffusionLimitNeg P.diffusionLimitPos) := by
  have hnum := (P.continuous_collectorElecPos.mul P.continuous_interfaceElecPos).continuousOn
    (s := Set.Ioo P.diffusionLimitNeg P.diffusionLimitPos)
  have hden := (P.continuous_interfaceElecNeg.mul P.continuous_collectorElecNeg).continuousOn
    (s := Set.Ioo P.diffusionLimitNeg P.diffusionLimitPos)
  have hrat : ContinuousOn P.coupledConcRatio (Set.Ioo P.diffusionLimitNeg P.diffusionLimitPos) :=
    (hnum.div hden fun _ hI ↦ (mul_pos (P.interfaceElecNeg_pos_of_mem_Ioo hI)
      (P.collectorElecNeg_pos_of_mem_Ioo hI)).ne').congr fun I _ ↦ P.coupledConcRatio_def I
  exact (continuousOn_const.mul (hrat.log fun _ hI ↦
    (P.coupledConcRatio_pos_of_mem_Ioo hI).ne')).congr fun I _ ↦ P.coupledConcDrop_eq_mul_log I
private lemma continuous_iota_expr {K cMax α : ℝ} {cSolid cElec : ℝ → ℝ}
    (hα : 0 ≤ α) (h1α : 0 ≤ 1 - α) (hs : Continuous cSolid) (he : Continuous cElec) :
    Continuous (fun I ↦ K * cElec I ^ α * (cSolid I * (cMax - cSolid I)) ^ (1 - α)) :=
  (continuous_const.mul (he.rpow_const fun _ ↦ Or.inr hα)).mul
    ((hs.mul (continuous_const.sub hs)).rpow_const fun _ ↦ Or.inr h1α)
private lemma continuous_coupledIotaNeg (P : CellParams) [P.IsPhysical] (dt cNegPrev : ℝ) :
    Continuous (P.coupledIotaNeg dt cNegPrev) := by
  have hs : Continuous (P.eulerSolidNegStep dt cNegPrev) := by
    rw [show P.eulerSolidNegStep dt cNegPrev = _ from funext (P.eulerSolidNegStep_def dt cNegPrev)]
    fun_prop
  exact (continuous_iota_expr (K := 2 * P.faraday * P.area * P.lenNeg * P.activeAreaNeg *
    P.rateNeg) (cMax := P.maxConcNeg) IsPhysical.alphaNeg_pos.le P.one_sub_alphaNeg_pos.le hs
    P.continuous_avgElecNeg).congr fun I ↦ by rw [coupledIotaNeg_def, iotaNeg_def]
private lemma continuous_coupledIotaPos (P : CellParams) [P.IsPhysical] (dt cPosPrev : ℝ) :
    Continuous (P.coupledIotaPos dt cPosPrev) := by
  have hs : Continuous (P.eulerSolidPosStep dt cPosPrev) := by
    rw [show P.eulerSolidPosStep dt cPosPrev = _ from funext (P.eulerSolidPosStep_def dt cPosPrev)]
    fun_prop
  exact (continuous_iota_expr (K := 2 * P.faraday * P.area * P.lenPos * P.activeAreaPos *
    P.ratePos) (cMax := P.maxConcPos) IsPhysical.alphaPos_pos.le P.one_sub_alphaPos_pos.le hs
    P.continuous_avgElecPos).congr fun I ↦ by rw [coupledIotaPos_def, iotaPos_def]
private lemma continuousOn_coupledResidualPotential_of_iota_pos (P : CellParams) [P.IsPhysical]
    {dt cNegPrev cPosPrev : ℝ} (Uext Rext : ℝ) {S : Set ℝ}
    (hS : S ⊆ Set.Ioo P.diffusionLimitNeg P.diffusionLimitPos)
    (hιn : ∀ I ∈ S, 0 < P.coupledIotaNeg dt cNegPrev I)
    (hιp : ∀ I ∈ S, 0 < P.coupledIotaPos dt cPosPrev I) :
    ContinuousOn (fun I ↦ P.coupledResidualPotential dt cNegPrev cPosPrev Uext I Rext) S := by
  have hαn : P.alphaNeg ∈ Set.Ioo 0 1 := ⟨IsPhysical.alphaNeg_pos, IsPhysical.alphaNeg_lt_one⟩
  have hαp : 1 - P.alphaPos ∈ Set.Ioo 0 1 :=
    ⟨P.one_sub_alphaPos_pos, by linarith [IsPhysical.alphaPos_pos (P := P)]⟩
  have hdrop : ContinuousOn P.coupledConcDrop S := P.continuousOn_coupledConcDrop_Ioo.mono hS
  have hbn := (Real.continuous_argBsinh hαn).comp_continuousOn
    (continuousOn_id.div (P.continuous_coupledIotaNeg dt cNegPrev).continuousOn
      fun I hI ↦ (hιn I hI).ne')
  have hbp := (Real.continuous_argBsinh hαp).comp_continuousOn
    (continuousOn_id.div (P.continuous_coupledIotaPos dt cPosPrev).continuousOn
      fun I hI ↦ (hιp I hI).ne')
  have hmap : ContinuousOn (fun I ↦ (Rext + P.internalResistance) * I +
      2 / P.invThermalPotential *
        (Real.argBsinh (I / P.coupledIotaNeg dt cNegPrev I) P.alphaNeg +
          Real.argBsinh (I / P.coupledIotaPos dt cPosPrev I) (1 - P.alphaPos))) S :=
    (continuousOn_const.mul continuousOn_id).add (continuousOn_const.mul (hbn.add hbp))
  exact ((continuousOn_const (c := P.ocpPos - P.ocpNeg - Uext)).sub hdrop |>.sub hmap).congr
    fun I _ ↦ by rw [coupledResidualPotential_def, steadyResidualPotential_def,
      steadyOpenCircuitVoltage_def, residualPotential_def, currentVoltageMap_def]; rfl

private lemma strictAnti_eulerSolidNegStep (P : CellParams) [P.IsPhysical] {dt : ℝ}
    (hdt : 0 < dt) (cNegPrev : ℝ) : StrictAnti (P.eulerSolidNegStep dt cNegPrev) := fun _ _ hlt ↦ by
  rw [eulerSolidNegStep_def, eulerSolidNegStep_def]
  linarith [mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hlt P.solidCapNeg_pos) hdt]

private lemma strictMono_eulerSolidPosStep (P : CellParams) [P.IsPhysical] {dt : ℝ}
    (hdt : 0 < dt) (cPosPrev : ℝ) : StrictMono (P.eulerSolidPosStep dt cPosPrev) := fun _ _ hlt ↦ by
  rw [eulerSolidPosStep_def, eulerSolidPosStep_def]
  linarith [mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hlt P.solidCapPos_pos) hdt]

private lemma coupledIota_pos_on_Ico (P : CellParams) [P.IsPhysical] {dt cNegPrev cPosPrev : ℝ}
    (hdt : 0 ≤ dt) (hcNeg : cNegPrev ∈ Set.Ioo 0 P.maxConcNeg)
    (hcPos : cPosPrev ∈ Set.Ioo 0 P.maxConcPos)
    (hLimNeg : 0 ≤ P.eulerSolidNegStep dt cNegPrev P.diffusionLimitPos)
    (hLimPos : P.eulerSolidPosStep dt cPosPrev P.diffusionLimitPos ≤ P.maxConcPos)
    {I : ℝ} (hI : I ∈ Set.Ico 0 P.diffusionLimitPos) :
    0 < P.coupledIotaNeg dt cNegPrev I ∧ 0 < P.coupledIotaPos dt cPosPrev I := by
  have hIoo : I ∈ Set.Ioo P.diffusionLimitNeg P.diffusionLimitPos :=
    ⟨P.diffusionLimitNeg_neg.trans_le hI.1, hI.2⟩
  rcases eq_or_lt_of_le hdt with rfl | hdt_pos
  · rw [coupledIotaNeg_def, coupledIotaPos_def, eulerSolidNegStep_zero_dt,
      eulerSolidPosStep_zero_dt]
    exact ⟨P.iotaNeg_pos hcNeg.1 hcNeg.2 (P.avgElecNeg_pos_of_mem_Ioo hIoo),
      P.iotaPos_pos hcPos.1 hcPos.2 (P.avgElecPos_pos_of_mem_Ioo hIoo)⟩
  · have hanti := P.strictAnti_eulerSolidNegStep hdt_pos cNegPrev
    have hmono := P.strictMono_eulerSolidPosStep hdt_pos cPosPrev
    exact ⟨P.iotaNeg_pos (hLimNeg.trans_lt (hanti hI.2))
        ((hanti.antitone hI.1).trans_lt (by simpa using hcNeg.2))
        (P.avgElecNeg_pos_of_mem_Ioo hIoo),
      P.iotaPos_pos ((by simpa using hcPos.1 : 0 < P.eulerSolidPosStep dt cPosPrev 0).trans_le
          (hmono.monotone hI.1))
        ((hmono hI.2).trans_le hLimPos) (P.avgElecPos_pos_of_mem_Ioo hIoo)⟩

private lemma coupledIota_pos_on_Ioc (P : CellParams) [P.IsPhysical] {dt cNegPrev cPosPrev : ℝ}
    (hdt : 0 ≤ dt) (hcNeg : cNegPrev ∈ Set.Ioo 0 P.maxConcNeg)
    (hcPos : cPosPrev ∈ Set.Ioo 0 P.maxConcPos)
    (hLimNeg : P.eulerSolidNegStep dt cNegPrev P.diffusionLimitNeg ≤ P.maxConcNeg)
    (hLimPos : 0 ≤ P.eulerSolidPosStep dt cPosPrev P.diffusionLimitNeg)
    {I : ℝ} (hI : I ∈ Set.Ioc P.diffusionLimitNeg 0) :
    0 < P.coupledIotaNeg dt cNegPrev I ∧ 0 < P.coupledIotaPos dt cPosPrev I := by
  have hIoo : I ∈ Set.Ioo P.diffusionLimitNeg P.diffusionLimitPos :=
    ⟨hI.1, hI.2.trans_lt P.diffusionLimitPos_pos⟩
  rcases eq_or_lt_of_le hdt with rfl | hdt_pos
  · rw [coupledIotaNeg_def, coupledIotaPos_def, eulerSolidNegStep_zero_dt,
      eulerSolidPosStep_zero_dt]
    exact ⟨P.iotaNeg_pos hcNeg.1 hcNeg.2 (P.avgElecNeg_pos_of_mem_Ioo hIoo),
      P.iotaPos_pos hcPos.1 hcPos.2 (P.avgElecPos_pos_of_mem_Ioo hIoo)⟩
  · have hanti := P.strictAnti_eulerSolidNegStep hdt_pos cNegPrev
    have hmono := P.strictMono_eulerSolidPosStep hdt_pos cPosPrev
    exact ⟨P.iotaNeg_pos ((by simpa using hcNeg.1 : 0 < P.eulerSolidNegStep dt cNegPrev 0).trans_le
          (hanti.antitone hI.2))
        ((hanti hI.1).trans_le hLimNeg) (P.avgElecNeg_pos_of_mem_Ioo hIoo),
      P.iotaPos_pos (hLimPos.trans_lt (hmono hI.1))
        ((hmono.monotone hI.2).trans_lt (by simpa using hcPos.2))
        (P.avgElecPos_pos_of_mem_Ioo hIoo)⟩

/-- Continuity of `coupledResidualPotential` on $[0, I_e^+)$ for $\Delta t \ge 0$, interior prior
solid concentrations, and solid updates at $I_e^+$ remaining in $[0, c^{\max}]$. -/
theorem continuousOn_coupledResidualPotential_Ico (P : CellParams) [P.IsPhysical]
    {dt cNegPrev cPosPrev : ℝ} (hdt : 0 ≤ dt)
    (hcNeg : cNegPrev ∈ Set.Ioo 0 P.maxConcNeg) (hcPos : cPosPrev ∈ Set.Ioo 0 P.maxConcPos)
    (hLimNeg : 0 ≤ P.eulerSolidNegStep dt cNegPrev P.diffusionLimitPos)
    (hLimPos : P.eulerSolidPosStep dt cPosPrev P.diffusionLimitPos ≤ P.maxConcPos)
    (Uext Rext : ℝ) :
    ContinuousOn (fun I ↦ P.coupledResidualPotential dt cNegPrev cPosPrev Uext I Rext)
      (Set.Ico 0 P.diffusionLimitPos) :=
  P.continuousOn_coupledResidualPotential_of_iota_pos Uext Rext
    (fun _ hI ↦ ⟨P.diffusionLimitNeg_neg.trans_le hI.1, hI.2⟩)
    (fun _ hI ↦ (P.coupledIota_pos_on_Ico hdt hcNeg hcPos hLimNeg hLimPos hI).1)
    (fun _ hI ↦ (P.coupledIota_pos_on_Ico hdt hcNeg hcPos hLimNeg hLimPos hI).2)

/-- For $\Delta t > 0$ with $I_e^+ < I_{\mathrm{solid}}^+(\Delta t)$, `coupledResidualPotential` is
continuous on $[0, I_e^+)$. -/
theorem continuousOn_coupledResidualPotential_Ico_of_lt_solidLimit (P : CellParams) [P.IsPhysical]
    {dt cNegPrev cPosPrev : ℝ} (hdt : 0 < dt)
    (hcNeg : cNegPrev ∈ Set.Ioo 0 P.maxConcNeg) (hcPos : cPosPrev ∈ Set.Ioo 0 P.maxConcPos)
    (hlim : P.diffusionLimitPos < P.solidStepLimitPos dt cNegPrev cPosPrev) (Uext Rext : ℝ) :
    ContinuousOn (fun I ↦ P.coupledResidualPotential dt cNegPrev cPosPrev Uext I Rext)
      (Set.Ico 0 P.diffusionLimitPos) := by
  have hadm := (P.eulerSolidStep_admissible_iff hdt cNegPrev cPosPrev P.diffusionLimitPos).mpr
    ⟨(P.solidStepLimitNeg_neg hdt hcNeg.2 hcPos.1).trans P.diffusionLimitPos_pos, hlim⟩
  exact P.continuousOn_coupledResidualPotential_Ico hdt.le hcNeg hcPos hadm.1.le hadm.2.2.2.le
    Uext Rext

/-- Divergence $\lim_{I \to (I_e^+)^-} V_{\mathrm{res}}[k](I, R_{\mathrm{ext}}) = -\infty$ for
$t^+ < 1 / 2$ and $R_{\mathrm{ext}} \ge 0$ (in particular $R_{\mathrm{ext}} = 0$). -/
theorem tendsto_coupledResidualPotential_diffusionLimitPos_atBot (P : CellParams) [P.IsPhysical]
    {dt cNegPrev cPosPrev Rext : ℝ} (ht : P.transference < 1 / 2) (hdt : 0 ≤ dt)
    (hcNeg : cNegPrev ∈ Set.Ioo 0 P.maxConcNeg) (hcPos : cPosPrev ∈ Set.Ioo 0 P.maxConcPos)
    (hLimNeg : 0 ≤ P.eulerSolidNegStep dt cNegPrev P.diffusionLimitPos)
    (hLimPos : P.eulerSolidPosStep dt cPosPrev P.diffusionLimitPos ≤ P.maxConcPos)
    (hRext : 0 ≤ Rext) (Uext : ℝ) :
    Filter.Tendsto (fun I ↦ P.coupledResidualPotential dt cNegPrev cPosPrev Uext I Rext)
      (nhdsWithin P.diffusionLimitPos (Set.Iio P.diffusionLimitPos)) Filter.atBot := by
  have hαn : P.alphaNeg ∈ Set.Ioo 0 1 := ⟨IsPhysical.alphaNeg_pos, IsPhysical.alphaNeg_lt_one⟩
  have hαp : 1 - P.alphaPos ∈ Set.Ioo 0 1 :=
    ⟨P.one_sub_alphaPos_pos, by linarith [IsPhysical.alphaPos_pos (P := P)]⟩
  have hupper : Tendsto (fun I ↦ (P.ocpPos - P.ocpNeg - Uext) - P.coupledConcDrop I)
      (𝓝[<] P.diffusionLimitPos) atBot := by
    simpa only [sub_eq_add_neg, Function.comp_def] using tendsto_const_nhds.add_atBot
      (tendsto_neg_atTop_atBot.comp (P.tendsto_coupledConcDrop_diffusionLimitPos_atTop ht))
  have hIco : Set.Ico 0 P.diffusionLimitPos ∈ 𝓝[<] P.diffusionLimitPos :=
    inter_mem (nhdsWithin_le_nhds (Ici_mem_nhds P.diffusionLimitPos_pos)) self_mem_nhdsWithin
  refine tendsto_atBot_mono' (𝓝[<] P.diffusionLimitPos) ?_ hupper
  filter_upwards [hIco] with I hI
  obtain ⟨hιn, hιp⟩ := P.coupledIota_pos_on_Ico hdt hcNeg hcPos hLimNeg hLimPos hI
  have hbn : 0 ≤ Real.argBsinh (I / P.coupledIotaNeg dt cNegPrev I) P.alphaNeg :=
    (Real.argBsinh_nonneg_iff hαn _).mpr (div_nonneg hI.1 hιn.le)
  have hbp : 0 ≤ Real.argBsinh (I / P.coupledIotaPos dt cPosPrev I) (1 - P.alphaPos) :=
    (Real.argBsinh_nonneg_iff hαp _).mpr (div_nonneg hI.1 hιp.le)
  have hmap : 0 ≤ currentVoltageMap P.internalResistance P.invThermalPotential
      (P.coupledIotaNeg dt cNegPrev I) (P.coupledIotaPos dt cPosPrev I)
      P.alphaNeg (1 - P.alphaPos) I Rext := by
    rw [currentVoltageMap_def]
    exact add_nonneg (mul_nonneg (add_nonneg hRext P.internalResistance_pos.le) hI.1)
      (mul_nonneg (div_pos zero_lt_two IsPhysical.invThermalPotential_pos).le (add_nonneg hbn hbp))
  rw [coupledResidualPotential_def, steadyResidualPotential_def, steadyOpenCircuitVoltage_def,
    residualPotential_def]
  linarith

/-- For $\Delta t > 0$ with $I_e^+ < I_{\mathrm{solid}}^+(\Delta t)$ and $t^+ < 1 / 2$,
`coupledResidualPotential ... I 0` diverges to $-\infty$ as $I \to (I_e^+)^-$. -/
theorem tendsto_coupledResidualPotential_pos_atBot_of_lt_solidLimit
    (P : CellParams) [P.IsPhysical] {dt cNegPrev cPosPrev : ℝ} (ht : P.transference < 1 / 2)
    (hdt : 0 < dt) (hcNeg : cNegPrev ∈ Set.Ioo 0 P.maxConcNeg)
    (hcPos : cPosPrev ∈ Set.Ioo 0 P.maxConcPos)
    (hlim : P.diffusionLimitPos < P.solidStepLimitPos dt cNegPrev cPosPrev) (Uext : ℝ) :
    Filter.Tendsto (fun I ↦ P.coupledResidualPotential dt cNegPrev cPosPrev Uext I 0)
      (nhdsWithin P.diffusionLimitPos (Set.Iio P.diffusionLimitPos)) Filter.atBot := by
  have hadm := (P.eulerSolidStep_admissible_iff hdt cNegPrev cPosPrev P.diffusionLimitPos).mpr
    ⟨(P.solidStepLimitNeg_neg hdt hcNeg.2 hcPos.1).trans P.diffusionLimitPos_pos, hlim⟩
  exact P.tendsto_coupledResidualPotential_diffusionLimitPos_atBot ht hdt.le hcNeg hcPos
    hadm.1.le hadm.2.2.2.le le_rfl Uext

/-- Continuity of `coupledResidualPotential` on $(I_e^-, 0]$ for $\Delta t \ge 0$, interior prior
solid concentrations, and solid updates at $I_e^-$ remaining in $[0, c^{\max}]$. -/
theorem continuousOn_coupledResidualPotential_Ioc (P : CellParams) [P.IsPhysical]
    {dt cNegPrev cPosPrev : ℝ} (hdt : 0 ≤ dt)
    (hcNeg : cNegPrev ∈ Set.Ioo 0 P.maxConcNeg) (hcPos : cPosPrev ∈ Set.Ioo 0 P.maxConcPos)
    (hLimNeg : P.eulerSolidNegStep dt cNegPrev P.diffusionLimitNeg ≤ P.maxConcNeg)
    (hLimPos : 0 ≤ P.eulerSolidPosStep dt cPosPrev P.diffusionLimitNeg)
    (Uext Rext : ℝ) :
    ContinuousOn (fun I ↦ P.coupledResidualPotential dt cNegPrev cPosPrev Uext I Rext)
      (Set.Ioc P.diffusionLimitNeg 0) :=
  P.continuousOn_coupledResidualPotential_of_iota_pos Uext Rext
    (fun _ hI ↦ ⟨hI.1, hI.2.trans_lt P.diffusionLimitPos_pos⟩)
    (fun _ hI ↦ (P.coupledIota_pos_on_Ioc hdt hcNeg hcPos hLimNeg hLimPos hI).1)
    (fun _ hI ↦ (P.coupledIota_pos_on_Ioc hdt hcNeg hcPos hLimNeg hLimPos hI).2)

/-- For $\Delta t > 0$ with $I_{\mathrm{solid}}^-(\Delta t) < I_e^-$, `coupledResidualPotential` is
continuous on $(I_e^-, 0]$. -/
theorem continuousOn_coupledResidualPotential_Ioc_of_solidLimit_lt (P : CellParams) [P.IsPhysical]
    {dt cNegPrev cPosPrev : ℝ} (hdt : 0 < dt)
    (hcNeg : cNegPrev ∈ Set.Ioo 0 P.maxConcNeg) (hcPos : cPosPrev ∈ Set.Ioo 0 P.maxConcPos)
    (hlim : P.solidStepLimitNeg dt cNegPrev cPosPrev < P.diffusionLimitNeg) (Uext Rext : ℝ) :
    ContinuousOn (fun I ↦ P.coupledResidualPotential dt cNegPrev cPosPrev Uext I Rext)
      (Set.Ioc P.diffusionLimitNeg 0) := by
  have hadm := (P.eulerSolidStep_admissible_iff hdt cNegPrev cPosPrev P.diffusionLimitNeg).mpr
    ⟨hlim, P.diffusionLimitNeg_neg.trans (P.solidStepLimitPos_pos hdt hcNeg.1 hcPos.2)⟩
  exact P.continuousOn_coupledResidualPotential_Ioc hdt.le hcNeg hcPos hadm.2.1.le hadm.2.2.1.le
    Uext Rext

/-- Divergence $\lim_{I \to (I_e^-)^+} V_{\mathrm{res}}[k](I, R_{\mathrm{ext}}) = +\infty$ for
$t^+ < 1 / 2$ and $R_{\mathrm{ext}} \ge 0$ (in particular $R_{\mathrm{ext}} = 0$). -/
theorem tendsto_coupledResidualPotential_diffusionLimitNeg_atTop (P : CellParams) [P.IsPhysical]
    {dt cNegPrev cPosPrev Rext : ℝ} (ht : P.transference < 1 / 2) (hdt : 0 ≤ dt)
    (hcNeg : cNegPrev ∈ Set.Ioo 0 P.maxConcNeg) (hcPos : cPosPrev ∈ Set.Ioo 0 P.maxConcPos)
    (hLimNeg : P.eulerSolidNegStep dt cNegPrev P.diffusionLimitNeg ≤ P.maxConcNeg)
    (hLimPos : 0 ≤ P.eulerSolidPosStep dt cPosPrev P.diffusionLimitNeg)
    (hRext : 0 ≤ Rext) (Uext : ℝ) :
    Filter.Tendsto (fun I ↦ P.coupledResidualPotential dt cNegPrev cPosPrev Uext I Rext)
      (nhdsWithin P.diffusionLimitNeg (Set.Ioi P.diffusionLimitNeg)) Filter.atTop := by
  have hαn : P.alphaNeg ∈ Set.Ioo 0 1 := ⟨IsPhysical.alphaNeg_pos, IsPhysical.alphaNeg_lt_one⟩
  have hαp : 1 - P.alphaPos ∈ Set.Ioo 0 1 :=
    ⟨P.one_sub_alphaPos_pos, by linarith [IsPhysical.alphaPos_pos (P := P)]⟩
  have hlower : Tendsto (fun I ↦ (P.ocpPos - P.ocpNeg - Uext) - P.coupledConcDrop I)
      (𝓝[>] P.diffusionLimitNeg) atTop := by
    simpa only [sub_eq_add_neg, Function.comp_def] using tendsto_const_nhds.add_atTop
      (tendsto_neg_atBot_atTop.comp (P.tendsto_coupledConcDrop_diffusionLimitNeg_atBot ht))
  have hIoc : Set.Ioc P.diffusionLimitNeg 0 ∈ 𝓝[>] P.diffusionLimitNeg :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds P.diffusionLimitNeg_neg))
  refine tendsto_atTop_mono' (𝓝[>] P.diffusionLimitNeg) ?_ hlower
  filter_upwards [hIoc] with I hI
  obtain ⟨hιn, hιp⟩ := P.coupledIota_pos_on_Ioc hdt hcNeg hcPos hLimNeg hLimPos hI
  have hbn : Real.argBsinh (I / P.coupledIotaNeg dt cNegPrev I) P.alphaNeg ≤ 0 :=
    (Real.argBsinh_nonpos_iff hαn _).mpr (div_nonpos_of_nonpos_of_nonneg hI.2 hιn.le)
  have hbp : Real.argBsinh (I / P.coupledIotaPos dt cPosPrev I) (1 - P.alphaPos) ≤ 0 :=
    (Real.argBsinh_nonpos_iff hαp _).mpr (div_nonpos_of_nonpos_of_nonneg hI.2 hιp.le)
  have hmap : currentVoltageMap P.internalResistance P.invThermalPotential
      (P.coupledIotaNeg dt cNegPrev I) (P.coupledIotaPos dt cPosPrev I)
      P.alphaNeg (1 - P.alphaPos) I Rext ≤ 0 := by
    rw [currentVoltageMap_def]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos
      (add_nonneg hRext P.internalResistance_pos.le) hI.2)
      (mul_nonpos_of_nonneg_of_nonpos
        (div_pos zero_lt_two IsPhysical.invThermalPotential_pos).le (add_nonpos hbn hbp))
  rw [coupledResidualPotential_def, steadyResidualPotential_def, steadyOpenCircuitVoltage_def,
    residualPotential_def]
  linarith

/-- For $\Delta t > 0$ with $I_{\mathrm{solid}}^-(\Delta t) < I_e^-$ and $t^+ < 1 / 2$,
`coupledResidualPotential ... I 0` diverges to $+\infty$ as $I \to (I_e^-)^+$. -/
theorem tendsto_coupledResidualPotential_neg_atTop_of_solidLimit_lt
    (P : CellParams) [P.IsPhysical] {dt cNegPrev cPosPrev : ℝ} (ht : P.transference < 1 / 2)
    (hdt : 0 < dt) (hcNeg : cNegPrev ∈ Set.Ioo 0 P.maxConcNeg)
    (hcPos : cPosPrev ∈ Set.Ioo 0 P.maxConcPos)
    (hlim : P.solidStepLimitNeg dt cNegPrev cPosPrev < P.diffusionLimitNeg) (Uext : ℝ) :
    Filter.Tendsto (fun I ↦ P.coupledResidualPotential dt cNegPrev cPosPrev Uext I 0)
      (nhdsWithin P.diffusionLimitNeg (Set.Ioi P.diffusionLimitNeg)) Filter.atTop := by
  have hadm := (P.eulerSolidStep_admissible_iff hdt cNegPrev cPosPrev P.diffusionLimitNeg).mpr
    ⟨hlim, P.diffusionLimitNeg_neg.trans (P.solidStepLimitPos_pos hdt hcNeg.1 hcPos.2)⟩
  exact P.tendsto_coupledResidualPotential_diffusionLimitNeg_atTop ht hdt.le hcNeg hcPos
    hadm.2.1.le hadm.2.2.1.le le_rfl Uext

/-- In the quasi-stationary limit $\Delta t = 0$ with interior solid concentrations,
`coupledResidualPotential` is continuous across the entire open interval $(I_e^-, I_e^+)$. -/
theorem continuousOn_coupledResidualPotential_zero_dt (P : CellParams) [P.IsPhysical]
    {cNegPrev cPosPrev : ℝ} (hcNeg : cNegPrev ∈ Set.Ioo 0 P.maxConcNeg)
    (hcPos : cPosPrev ∈ Set.Ioo 0 P.maxConcPos) (Uext Rext : ℝ) :
    ContinuousOn (fun I ↦ P.coupledResidualPotential 0 cNegPrev cPosPrev Uext I Rext)
      (Set.Ioo P.diffusionLimitNeg P.diffusionLimitPos) :=
  P.continuousOn_coupledResidualPotential_of_iota_pos Uext Rext Subset.rfl
    (fun I hI ↦ by
      rw [coupledIotaNeg_def, eulerSolidNegStep_zero_dt]
      exact P.iotaNeg_pos hcNeg.1 hcNeg.2 (P.avgElecNeg_pos_of_mem_Ioo hI))
    (fun I hI ↦ by
      rw [coupledIotaPos_def, eulerSolidPosStep_zero_dt]
      exact P.iotaPos_pos hcPos.1 hcPos.2 (P.avgElecPos_pos_of_mem_Ioo hI))

private lemma strictMonoOn_div_affine_rpow {c0 m α a b : ℝ} (hc0 : 0 < c0)
    (hα : α ∈ Set.Ioo 0 1) (hpos : ∀ x ∈ Set.Ioo a b, 0 < c0 + m * x) :
    StrictMonoOn (fun x ↦ x / (c0 + m * x) ^ α) (Set.Ioo a b) := by
  have hcont_aff : ContinuousOn (fun x ↦ c0 + m * x) (Set.Ioo a b) := by fun_prop
  have hcont_pow : ContinuousOn (fun x ↦ (c0 + m * x) ^ α) (Set.Ioo a b) :=
    hcont_aff.rpow_const fun _ _ ↦ Or.inr hα.1.le
  have hcont : ContinuousOn (fun x ↦ x / (c0 + m * x) ^ α) (Set.Ioo a b) :=
    continuousOn_id.div hcont_pow fun x hx ↦ (Real.rpow_pos_of_pos (hpos x hx) α).ne'
  refine strictMonoOn_of_deriv_pos (convex_Ioo a b) hcont fun x hx ↦ ?_
  rw [isOpen_Ioo.interior_eq] at hx
  have hu : 0 < c0 + m * x := hpos x hx
  have hd_aff : HasDerivAt (fun s ↦ c0 + m * s) m x := by
    simpa using ((hasDerivAt_id' x).const_mul m).const_add c0
  have hd_pow : HasDerivAt (fun s ↦ (c0 + m * s) ^ α) (m * α * (c0 + m * x) ^ (α - 1)) x :=
    (hd_aff.rpow_const (Or.inl hu.ne')).congr_deriv (by ring)
  have hd_quot := (hasDerivAt_id' x).fun_div hd_pow (Real.rpow_pos_of_pos hu α).ne'
  rw [hd_quot.deriv]
  have hpow_split : (c0 + m * x) ^ α = (c0 + m * x) ^ (α - 1) * (c0 + m * x) := by
    conv_lhs => rw [show α = α - 1 + 1 by ring, Real.rpow_add hu (α - 1) 1, Real.rpow_one]
  have hnum_eq : 1 * (c0 + m * x) ^ α - x * (m * α * (c0 + m * x) ^ (α - 1)) =
      (c0 + m * x) ^ (α - 1) * (α * c0 + (1 - α) * (c0 + m * x)) := by rw [hpow_split]; ring
  rw [hnum_eq]
  exact div_pos (mul_pos (Real.rpow_pos_of_pos hu (α - 1))
    (add_pos (mul_pos hα.1 hc0) (mul_pos (sub_pos.mpr hα.2) hu)))
    (sq_pos_of_pos (Real.rpow_pos_of_pos hu α))

/-- In the quasi-stationary limit $\Delta t = 0$ with $t^+ \le 1 / 2$, $R_{\mathrm{ext}} \ge 0$,
and interior solid concentrations, `coupledResidualPotential` is strictly decreasing across
$(I_e^-, I_e^+)$. -/
theorem strictAntiOn_coupledResidualPotential_zero_dt (P : CellParams) [P.IsPhysical]
    {cNegPrev cPosPrev Rext : ℝ} (ht : P.transference ≤ 1 / 2)
    (hcNeg : cNegPrev ∈ Set.Ioo 0 P.maxConcNeg) (hcPos : cPosPrev ∈ Set.Ioo 0 P.maxConcPos)
    (hRext : 0 ≤ Rext) (Uext : ℝ) :
    StrictAntiOn (fun I ↦ P.coupledResidualPotential 0 cNegPrev cPosPrev Uext I Rext)
      (Set.Ioo P.diffusionLimitNeg P.diffusionLimitPos) := by
  set sSep := (1 - P.transference) / (P.area * P.faraday) *
    ((P.porosityPos * P.lenPos * P.transportResPos -
      P.porosityNeg * P.lenNeg * P.transportResNeg) / P.porosityVolume)
  set mNeg := sSep + (1 - P.transference) / (P.area * P.faraday) * P.transportResNeg
  set mPos := sSep - (1 - P.transference) / (P.area * P.faraday) * P.transportResPos
  have havgNeg_eq : ∀ I, P.avgElecNeg I = P.initConcElec + mNeg * I := fun I ↦ by
    rw [avgElecNeg_def, P.avgElecSep_eq_affine I, molarFluxFactor_def]; ring
  have havgPos_eq : ∀ I, P.avgElecPos I = P.initConcElec + mPos * I := fun I ↦ by
    rw [avgElecPos_def, P.avgElecSep_eq_affine I, molarFluxFactor_def]; ring
  have hαn : P.alphaNeg ∈ Set.Ioo 0 1 := ⟨IsPhysical.alphaNeg_pos, IsPhysical.alphaNeg_lt_one⟩
  have hαp : P.alphaPos ∈ Set.Ioo 0 1 := ⟨IsPhysical.alphaPos_pos, IsPhysical.alphaPos_lt_one⟩
  have hβp : 1 - P.alphaPos ∈ Set.Ioo 0 1 := ⟨P.one_sub_alphaPos_pos, by linarith [hαp.1]⟩
  have hmono_rn := strictMonoOn_div_affine_rpow (a := P.diffusionLimitNeg)
    (b := P.diffusionLimitPos) IsPhysical.initConcElec_pos hαn fun I hI ↦ by
      rw [← havgNeg_eq]; exact P.avgElecNeg_pos_of_mem_Ioo hI
  have hmono_rp := strictMonoOn_div_affine_rpow (a := P.diffusionLimitNeg)
    (b := P.diffusionLimitPos) IsPhysical.initConcElec_pos hαp fun I hI ↦ by
      rw [← havgPos_eq]; exact P.avgElecPos_pos_of_mem_Ioo hI
  have hKn : 0 < P.iotaNeg cNegPrev 1 := P.iotaNeg_pos hcNeg.1 hcNeg.2 zero_lt_one
  have hKp : 0 < P.iotaPos cPosPrev 1 := P.iotaPos_pos hcPos.1 hcPos.2 zero_lt_one
  intro I₁ hI₁ I₂ hI₂ hlt
  have hqn : I₁ / P.coupledIotaNeg 0 cNegPrev I₁ < I₂ / P.coupledIotaNeg 0 cNegPrev I₂ := by
    have hrew : ∀ I, I / P.coupledIotaNeg 0 cNegPrev I =
        (P.iotaNeg cNegPrev 1)⁻¹ * (I / (P.initConcElec + mNeg * I) ^ P.alphaNeg) := fun I ↦ by
      rw [coupledIotaNeg_def, eulerSolidNegStep_zero_dt, iotaNeg_def, iotaNeg_def, Real.one_rpow,
        mul_one, havgNeg_eq I]
      simp only [div_eq_mul_inv, mul_inv]; ring
    rw [hrew I₁, hrew I₂]; exact mul_lt_mul_of_pos_left (hmono_rn hI₁ hI₂ hlt) (inv_pos.mpr hKn)
  have hqp : I₁ / P.coupledIotaPos 0 cPosPrev I₁ < I₂ / P.coupledIotaPos 0 cPosPrev I₂ := by
    have hrew : ∀ I, I / P.coupledIotaPos 0 cPosPrev I =
        (P.iotaPos cPosPrev 1)⁻¹ * (I / (P.initConcElec + mPos * I) ^ P.alphaPos) := fun I ↦ by
      rw [coupledIotaPos_def, eulerSolidPosStep_zero_dt, iotaPos_def, iotaPos_def, Real.one_rpow,
        mul_one, havgPos_eq I]
      simp only [div_eq_mul_inv, mul_inv]; ring
    rw [hrew I₁, hrew I₂]; exact mul_lt_mul_of_pos_left (hmono_rp hI₁ hI₂ hlt) (inv_pos.mpr hKp)
  have hbv : 2 / P.invThermalPotential *
      (Real.argBsinh (I₁ / P.coupledIotaNeg 0 cNegPrev I₁) P.alphaNeg +
        Real.argBsinh (I₁ / P.coupledIotaPos 0 cPosPrev I₁) (1 - P.alphaPos)) <
      2 / P.invThermalPotential *
      (Real.argBsinh (I₂ / P.coupledIotaNeg 0 cNegPrev I₂) P.alphaNeg +
        Real.argBsinh (I₂ / P.coupledIotaPos 0 cPosPrev I₂) (1 - P.alphaPos)) :=
    mul_lt_mul_of_pos_left (add_lt_add (Real.strictMono_argBsinh hαn hqn)
      (Real.strictMono_argBsinh hβp hqp)) (div_pos zero_lt_two IsPhysical.invThermalPotential_pos)
  have hohm : (Rext + P.internalResistance) * I₁ < (Rext + P.internalResistance) * I₂ :=
    mul_lt_mul_of_pos_left hlt (add_pos_of_nonneg_of_pos hRext P.internalResistance_pos)
  have hdrop : P.coupledConcDrop I₁ ≤ P.coupledConcDrop I₂ :=
    P.monotoneOn_coupledConcDrop ht hI₁ hI₂ hlt.le
  simp only [coupledResidualPotential_def, steadyResidualPotential_def,
    steadyOpenCircuitVoltage_def, residualPotential_def, currentVoltageMap_def]
  linarith

/-- Global existence and uniqueness of an eligible equilibrium current intensity
$I \in (I_e^-, I_e^+)$ solving `P.coupledResidualPotential 0 cNegPrev cPosPrev Uext I Rext = 0` in
the quasi-stationary limit $\Delta t = 0$ with $t^+ < 1 / 2$ and $R_{\mathrm{ext}} \ge 0$. -/
theorem existsUnique_coupledResidualPotential_zero_dt_eq_zero (P : CellParams) [P.IsPhysical]
    {cNegPrev cPosPrev Rext : ℝ} (ht : P.transference < 1 / 2)
    (hcNeg : cNegPrev ∈ Set.Ioo 0 P.maxConcNeg) (hcPos : cPosPrev ∈ Set.Ioo 0 P.maxConcPos)
    (hRext : 0 ≤ Rext) (Uext : ℝ) :
    ∃! I : ℝ, I ∈ Set.Ioo P.diffusionLimitNeg P.diffusionLimitPos ∧
      P.coupledResidualPotential 0 cNegPrev cPosPrev Uext I Rext = 0 := by
  let f : ℝ → ℝ := fun I ↦ P.coupledResidualPotential 0 cNegPrev cPosPrev Uext I Rext
  have hcont := P.continuousOn_coupledResidualPotential_zero_dt hcNeg hcPos Uext Rext
  have hanti := P.strictAntiOn_coupledResidualPotential_zero_dt ht.le hcNeg hcPos hRext Uext
  have htop : Tendsto f (𝓝[>] P.diffusionLimitNeg) atTop :=
    P.tendsto_coupledResidualPotential_diffusionLimitNeg_atTop ht le_rfl hcNeg hcPos
      (by simp [hcNeg.2.le]) (by simp [hcPos.1.le]) hRext Uext
  have hbot : Tendsto f (𝓝[<] P.diffusionLimitPos) atBot :=
    P.tendsto_coupledResidualPotential_diffusionLimitPos_atBot ht le_rfl hcNeg hcPos
      (by simp [hcNeg.1.le]) (by simp [hcPos.2.le]) hRext Uext
  have hIoo_left : Set.Ioo P.diffusionLimitNeg P.diffusionLimitPos ∈ 𝓝[>] P.diffusionLimitNeg :=
    inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iio_mem_nhds P.diffusionLimitNeg_lt_diffusionLimitPos))
  have hIoo_right : Set.Ioo P.diffusionLimitNeg P.diffusionLimitPos ∈ 𝓝[<] P.diffusionLimitPos :=
    inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds P.diffusionLimitNeg_lt_diffusionLimitPos))
      self_mem_nhdsWithin
  obtain ⟨x₁, hfx₁, hx₁⟩ := ((htop.eventually (eventually_gt_atTop 0)).and hIoo_left).exists
  obtain ⟨x₂, hfx₂, hx₂⟩ := ((hbot.eventually (eventually_lt_atBot 0)).and hIoo_right).exists
  have hx₁₂ : x₁ < x₂ := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith
    · linarith [hanti hx₂ hx₁ hlt]
  have hsub : Set.Icc x₁ x₂ ⊆ Set.Ioo P.diffusionLimitNeg P.diffusionLimitPos :=
    Icc_subset_Ioo hx₁.1 hx₂.2
  obtain ⟨x, hx_mem, hfx⟩ := intermediate_value_Icc' hx₁₂.le (hcont.mono hsub) ⟨hfx₂.le, hfx₁.le⟩
  refine ⟨x, ⟨hsub hx_mem, hfx⟩, ?_⟩
  rintro y ⟨hy_mem, hfy⟩
  exact hanti.injOn hy_mem (hsub hx_mem) (hfy.trans hfx.symm)

/-! #### §6.3.2 Eligible target intensity $I_0 \in (I_e^-, I_e^+)$ -/

/-- Discharging target-resistance achievement ($I_0 > 0$): when $V_0 \ge 0$, setting
$R_{\mathrm{ext}} = V_0 / I_0 \ge 0$ achieves exact equilibrium. -/
theorem coupled_discharge_target_resistance (P : CellParams) (dt cNegPrev cPosPrev Uext : ℝ)
    {I0 : ℝ} (hI0 : 0 < I0) (hV0 : 0 ≤ P.coupledResidualPotential dt cNegPrev cPosPrev Uext I0 0) :
    0 ≤ P.coupledResidualPotential dt cNegPrev cPosPrev Uext I0 0 / I0 ∧
      P.coupledResidualPotential dt cNegPrev cPosPrev Uext I0
        (P.coupledResidualPotential dt cNegPrev cPosPrev Uext I0 0 / I0) = 0 :=
  ⟨div_nonneg hV0 hI0.le, by
    rw [P.coupledResidualPotential_eq_zero_Rext_sub, div_mul_cancel₀ _ hI0.ne', sub_self]⟩

/-- Charging target-resistance achievement ($I_0 < 0$): when $V_0 \le 0$, setting
$R_{\mathrm{ext}} = V_0 / I_0 \ge 0$ achieves exact equilibrium. -/
theorem coupled_charge_target_resistance (P : CellParams) (dt cNegPrev cPosPrev Uext : ℝ)
    {I0 : ℝ} (hI0 : I0 < 0) (hV0 : P.coupledResidualPotential dt cNegPrev cPosPrev Uext I0 0 ≤ 0) :
    0 ≤ P.coupledResidualPotential dt cNegPrev cPosPrev Uext I0 0 / I0 ∧
      P.coupledResidualPotential dt cNegPrev cPosPrev Uext I0
        (P.coupledResidualPotential dt cNegPrev cPosPrev Uext I0 0 / I0) = 0 :=
  ⟨div_nonneg_of_nonpos hV0 hI0.le, by
    rw [P.coupledResidualPotential_eq_zero_Rext_sub, div_mul_cancel₀ _ hI0.ne, sub_self]⟩

/-- Opposite-sign short-circuit root existence in the discharging regime ($0 < I_0 < I_e^+$). -/
theorem exists_coupled_discharge_intermediate_root (P : CellParams) [P.IsPhysical]
    {dt cNegPrev cPosPrev Uext I0 : ℝ} (hI0 : I0 ∈ Set.Ioo 0 P.diffusionLimitPos)
    (hV00 : 0 < P.coupledResidualPotential dt cNegPrev cPosPrev Uext 0 0)
    (hV0 : P.coupledResidualPotential dt cNegPrev cPosPrev Uext I0 0 < 0)
    (hcont : ContinuousOn (fun I ↦ P.coupledResidualPotential dt cNegPrev cPosPrev Uext I 0)
      (Set.Icc 0 I0)) :
    ∃ IMax ∈ Set.Ioo 0 I0, IMax ∈ Set.Ioo P.diffusionLimitNeg P.diffusionLimitPos ∧
      P.coupledResidualPotential dt cNegPrev cPosPrev Uext IMax 0 = 0 := by
  obtain ⟨IMax, hmem, hzero⟩ := intermediate_value_Ioo' hI0.1.le hcont ⟨hV0, hV00⟩
  exact ⟨IMax, hmem, ⟨P.diffusionLimitNeg_neg.trans hmem.1, hmem.2.trans hI0.2⟩, hzero⟩

/-- Opposite-sign short-circuit root existence in the charging regime ($I_e^- < I_0 < 0$). -/
theorem exists_coupled_charge_intermediate_root (P : CellParams) [P.IsPhysical]
    {dt cNegPrev cPosPrev Uext I0 : ℝ} (hI0 : I0 ∈ Set.Ioo P.diffusionLimitNeg 0)
    (hV00 : P.coupledResidualPotential dt cNegPrev cPosPrev Uext 0 0 < 0)
    (hV0 : 0 < P.coupledResidualPotential dt cNegPrev cPosPrev Uext I0 0)
    (hcont : ContinuousOn (fun I ↦ P.coupledResidualPotential dt cNegPrev cPosPrev Uext I 0)
      (Set.Icc I0 0)) :
    ∃ IMax ∈ Set.Ioo I0 0, IMax ∈ Set.Ioo P.diffusionLimitNeg P.diffusionLimitPos ∧
      P.coupledResidualPotential dt cNegPrev cPosPrev Uext IMax 0 = 0 := by
  obtain ⟨IMax, hmem, hzero⟩ := intermediate_value_Ioo' hI0.2.le hcont ⟨hV00, hV0⟩
  exact ⟨IMax, hmem, ⟨hI0.1.trans hmem.1, hmem.2.trans P.diffusionLimitPos_pos⟩, hzero⟩

end CellParams

/-! ### 3. Dichotomy (Bisection) Algorithm & Convergence (§6.3.3) -/

/-- Discharge dichotomy (bisection) bracket sequence $[I_a^\ell, I_b^\ell]$ on $[0, b_0]$. -/
noncomputable def bisectDischargeBracket (f : ℝ → ℝ) (b0 : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, b0)
  | ℓ + 1 =>
    let (a, b) := bisectDischargeBracket f b0 ℓ
    let c := (a + b) / 2
    if 0 < f c then (c, b) else (a, c)

/-- Midpoint iterate $I_c^\ell = (I_a^\ell + I_b^\ell) / 2$ of `bisectDischargeBracket`. -/
noncomputable def bisectDischargeMidpoint (f : ℝ → ℝ) (b0 : ℝ) (ℓ : ℕ) : ℝ :=
  ((bisectDischargeBracket f b0 ℓ).1 + (bisectDischargeBracket f b0 ℓ).2) / 2

/-- Charge dichotomy (bisection) bracket sequence $[I_a^\ell, I_b^\ell]$ on $[a_0, 0]$. -/
noncomputable def bisectChargeBracket (f : ℝ → ℝ) (a0 : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a0, 0)
  | ℓ + 1 =>
    let (a, b) := bisectChargeBracket f a0 ℓ
    let c := (a + b) / 2
    if f c < 0 then (a, c) else (c, b)

/-- Midpoint iterate $I_c^\ell = (I_a^\ell + I_b^\ell) / 2$ of `bisectChargeBracket`. -/
noncomputable def bisectChargeMidpoint (f : ℝ → ℝ) (a0 : ℝ) (ℓ : ℕ) : ℝ :=
  ((bisectChargeBracket f a0 ℓ).1 + (bisectChargeBracket f a0 ℓ).2) / 2

@[simp, grind =] theorem bisectDischargeBracket_zero (f : ℝ → ℝ) (b0 : ℝ) :
    bisectDischargeBracket f b0 0 = (0, b0) := rfl
theorem bisectDischargeBracket_succ (f : ℝ → ℝ) (b0 : ℝ) (ℓ : ℕ) :
    bisectDischargeBracket f b0 (ℓ + 1) =
      if 0 < f (bisectDischargeMidpoint f b0 ℓ) then
        (bisectDischargeMidpoint f b0 ℓ, (bisectDischargeBracket f b0 ℓ).2)
      else
        ((bisectDischargeBracket f b0 ℓ).1, bisectDischargeMidpoint f b0 ℓ) := rfl
theorem bisectDischargeMidpoint_def (f : ℝ → ℝ) (b0 : ℝ) (ℓ : ℕ) :
    bisectDischargeMidpoint f b0 ℓ =
      ((bisectDischargeBracket f b0 ℓ).1 + (bisectDischargeBracket f b0 ℓ).2) / 2 := rfl

@[simp, grind =] theorem bisectChargeBracket_zero (f : ℝ → ℝ) (a0 : ℝ) :
    bisectChargeBracket f a0 0 = (a0, 0) := rfl
theorem bisectChargeBracket_succ (f : ℝ → ℝ) (a0 : ℝ) (ℓ : ℕ) :
    bisectChargeBracket f a0 (ℓ + 1) =
      if f (bisectChargeMidpoint f a0 ℓ) < 0 then
        ((bisectChargeBracket f a0 ℓ).1, bisectChargeMidpoint f a0 ℓ)
      else
        (bisectChargeMidpoint f a0 ℓ, (bisectChargeBracket f a0 ℓ).2) := rfl
theorem bisectChargeMidpoint_def (f : ℝ → ℝ) (a0 : ℝ) (ℓ : ℕ) :
    bisectChargeMidpoint f a0 ℓ =
      ((bisectChargeBracket f a0 ℓ).1 + (bisectChargeBracket f a0 ℓ).2) / 2 := rfl

private lemma bisectChargeBracket_eq_neg_discharge (f : ℝ → ℝ) (a0 : ℝ) (ℓ : ℕ) :
    bisectChargeBracket f a0 ℓ =
      (-(bisectDischargeBracket (fun x ↦ -f (-x)) (-a0) ℓ).2,
        -(bisectDischargeBracket (fun x ↦ -f (-x)) (-a0) ℓ).1) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have hmid : bisectChargeMidpoint f a0 ℓ =
        -bisectDischargeMidpoint (fun x ↦ -f (-x)) (-a0) ℓ := by
      rw [bisectChargeMidpoint_def, bisectDischargeMidpoint_def, ih]; ring
    rw [bisectChargeBracket_succ, bisectDischargeBracket_succ, hmid, ih]
    by_cases hc : f (-bisectDischargeMidpoint (fun x ↦ -f (-x)) (-a0) ℓ) < 0
    · have hc' : 0 < -(f (-bisectDischargeMidpoint (fun x ↦ -f (-x)) (-a0) ℓ)) := neg_pos.mpr hc
      simp only [hc, hc', ↓reduceIte]
    · have hc' : ¬ (0 < -(f (-bisectDischargeMidpoint (fun x ↦ -f (-x)) (-a0) ℓ))) :=
        fun h ↦ hc (neg_pos.mp h)
      simp only [hc, hc', ↓reduceIte]

private lemma bisectChargeMidpoint_eq_neg_discharge (f : ℝ → ℝ) (a0 : ℝ) (ℓ : ℕ) :
    bisectChargeMidpoint f a0 ℓ =
      -bisectDischargeMidpoint (fun x ↦ -f (-x)) (-a0) ℓ := by
  rw [bisectChargeMidpoint_def, bisectDischargeMidpoint_def, bisectChargeBracket_eq_neg_discharge]
  ring

/-- Exact interval width formula $I_b^\ell - I_a^\ell = b_0 / 2^\ell$ for
`bisectDischargeBracket`. -/
theorem bisectDischargeBracket_width (f : ℝ → ℝ) (b0 : ℝ) (ℓ : ℕ) :
    (bisectDischargeBracket f b0 ℓ).2 - (bisectDischargeBracket f b0 ℓ).1 = b0 / 2 ^ ℓ := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [bisectDischargeBracket_succ, bisectDischargeMidpoint_def]
    split_ifs <;> · rw [pow_succ, ← div_div, ← ih]; ring

/-- Exact interval width formula $I_b^\ell - I_a^\ell = -a_0 / 2^\ell$ for
`bisectChargeBracket`. -/
theorem bisectChargeBracket_width (f : ℝ → ℝ) (a0 : ℝ) (ℓ : ℕ) :
    (bisectChargeBracket f a0 ℓ).2 - (bisectChargeBracket f a0 ℓ).1 = -a0 / 2 ^ ℓ := by
  rw [bisectChargeBracket_eq_neg_discharge]
  simpa [sub_eq_add_neg, add_comm] using
    bisectDischargeBracket_width (fun x ↦ -f (-x)) (-a0) ℓ

private lemma bisectDischargeBracket_bounds {b0 : ℝ} (f : ℝ → ℝ) (hb0 : 0 < b0) :
    Monotone (fun ℓ ↦ (bisectDischargeBracket f b0 ℓ).1) ∧
      Antitone (fun ℓ ↦ (bisectDischargeBracket f b0 ℓ).2) ∧
      ∀ ℓ : ℕ, 0 ≤ (bisectDischargeBracket f b0 ℓ).1 ∧
        (bisectDischargeBracket f b0 ℓ).1 < (bisectDischargeBracket f b0 ℓ).2 ∧
        (bisectDischargeBracket f b0 ℓ).2 ≤ b0 := by
  have hlt : ∀ ℓ : ℕ, (bisectDischargeBracket f b0 ℓ).1 < (bisectDischargeBracket f b0 ℓ).2 :=
    fun ℓ ↦ sub_pos.mp (by
      rw [bisectDischargeBracket_width]; exact div_pos hb0 (pow_pos zero_lt_two ℓ))
  have hstep1 : ∀ ℓ : ℕ, (bisectDischargeBracket f b0 ℓ).1 ≤
      (bisectDischargeBracket f b0 (ℓ + 1)).1 := fun ℓ ↦ by
    rw [bisectDischargeBracket_succ, bisectDischargeMidpoint_def]; split_ifs
    · dsimp; linarith [hlt ℓ]
    · exact le_rfl
  have hstep2 : ∀ ℓ : ℕ, (bisectDischargeBracket f b0 (ℓ + 1)).2 ≤
      (bisectDischargeBracket f b0 ℓ).2 := fun ℓ ↦ by
    rw [bisectDischargeBracket_succ, bisectDischargeMidpoint_def]; split_ifs
    · exact le_rfl
    · dsimp; linarith [hlt ℓ]
  have hmono : Monotone (fun ℓ ↦ (bisectDischargeBracket f b0 ℓ).1) :=
    monotone_nat_of_le_succ hstep1
  have hanti : Antitone (fun ℓ ↦ (bisectDischargeBracket f b0 ℓ).2) :=
    antitone_nat_of_succ_le hstep2
  refine ⟨hmono, hanti, fun ℓ ↦ ⟨?_, hlt ℓ, ?_⟩⟩
  · simpa using hmono (Nat.zero_le ℓ)
  · simpa using hanti (Nat.zero_le ℓ)

/-- Strict open-interval containment $I_c^\ell \in (0, b_0)$ at every step $\ell \in \mathbb{N}$ of
`bisectDischargeMidpoint` when $b_0 > 0$. -/
theorem bisectDischargeMidpoint_mem_Ioo {b0 : ℝ} (f : ℝ → ℝ) (hb0 : 0 < b0) (ℓ : ℕ) :
    bisectDischargeMidpoint f b0 ℓ ∈ Set.Ioo 0 b0 := by
  obtain ⟨h0, hlt, hb⟩ := (bisectDischargeBracket_bounds f hb0).2.2 ℓ
  rw [bisectDischargeMidpoint_def, Set.mem_Ioo]; exact ⟨by linarith, by linarith⟩

/-- Strict open-interval containment $I_c^\ell \in (a_0, 0)$ at every step $\ell \in \mathbb{N}$ of
`bisectChargeMidpoint` when $a_0 < 0$. -/
theorem bisectChargeMidpoint_mem_Ioo {a0 : ℝ} (f : ℝ → ℝ) (ha0 : a0 < 0) (ℓ : ℕ) :
    bisectChargeMidpoint f a0 ℓ ∈ Set.Ioo a0 0 := by
  rw [bisectChargeMidpoint_eq_neg_discharge]
  obtain ⟨h1, h2⟩ := bisectDischargeMidpoint_mem_Ioo (fun x ↦ -f (-x)) (neg_pos.mpr ha0) ℓ
  exact ⟨by linarith, by linarith⟩

/-- Step 2 electrolyte positivity invariant of the discharge dichotomy algorithm on $[0, I_e^+]$. -/
theorem CellParams.elecConcProfile_bisectDischargeMidpoint_pos (P : CellParams) [P.IsPhysical]
    (f : ℝ → ℝ) (ℓ : ℕ) :
    (∀ x ∈ P.omegaCell,
      0 < P.elecConcProfile (bisectDischargeMidpoint f P.diffusionLimitPos ℓ) x) ∧
    0 < P.collectorElecNeg (bisectDischargeMidpoint f P.diffusionLimitPos ℓ) ∧
    0 < P.interfaceElecNeg (bisectDischargeMidpoint f P.diffusionLimitPos ℓ) ∧
    0 < P.interfaceElecPos (bisectDischargeMidpoint f P.diffusionLimitPos ℓ) ∧
    0 < P.collectorElecPos (bisectDischargeMidpoint f P.diffusionLimitPos ℓ) := by
  have hmid := bisectDischargeMidpoint_mem_Ioo f P.diffusionLimitPos_pos ℓ
  have hIoo : bisectDischargeMidpoint f P.diffusionLimitPos ℓ ∈
      Set.Ioo P.diffusionLimitNeg P.diffusionLimitPos :=
    ⟨P.diffusionLimitNeg_neg.trans hmid.1, hmid.2⟩
  exact ⟨(P.forall_omegaCell_elecConcProfile_pos_iff _).mpr hIoo,
    P.collectorElecNeg_pos_of_mem_Ioo hIoo, P.interfaceElecNeg_pos_of_mem_Ioo hIoo,
    P.interfaceElecPos_pos_of_mem_Ioo hIoo, P.collectorElecPos_pos_of_mem_Ioo hIoo⟩

/-- Symmetric electrolyte positivity invariant of the charge dichotomy algorithm on $[I_e^-, 0]$. -/
theorem CellParams.elecConcProfile_bisectChargeMidpoint_pos (P : CellParams) [P.IsPhysical]
    (f : ℝ → ℝ) (ℓ : ℕ) :
    (∀ x ∈ P.omegaCell,
      0 < P.elecConcProfile (bisectChargeMidpoint f P.diffusionLimitNeg ℓ) x) ∧
    0 < P.collectorElecNeg (bisectChargeMidpoint f P.diffusionLimitNeg ℓ) ∧
    0 < P.interfaceElecNeg (bisectChargeMidpoint f P.diffusionLimitNeg ℓ) ∧
    0 < P.interfaceElecPos (bisectChargeMidpoint f P.diffusionLimitNeg ℓ) ∧
    0 < P.collectorElecPos (bisectChargeMidpoint f P.diffusionLimitNeg ℓ) := by
  have hmid := bisectChargeMidpoint_mem_Ioo f P.diffusionLimitNeg_neg ℓ
  have hIoo := (⟨hmid.1, hmid.2.trans P.diffusionLimitPos_pos⟩ :
    bisectChargeMidpoint f P.diffusionLimitNeg ℓ ∈ Set.Ioo P.diffusionLimitNeg P.diffusionLimitPos)
  exact ⟨(P.forall_omegaCell_elecConcProfile_pos_iff _).mpr hIoo,
    P.collectorElecNeg_pos_of_mem_Ioo hIoo, P.interfaceElecNeg_pos_of_mem_Ioo hIoo,
    P.interfaceElecPos_pos_of_mem_Ioo hIoo, P.collectorElecPos_pos_of_mem_Ioo hIoo⟩

/-- Convergence, geometric error bound, and finite-tolerance termination of the discharge dichotomy
algorithm on $[0, b_0)$ for any function $f$ continuous on $[0, b_0)$ with $f(0) > 0$ and
$\lim_{x \to b_0^-} f(x) = -\infty$. -/
theorem exists_bisectDischarge_converges {f : ℝ → ℝ} {b0 : ℝ} (hb0 : 0 < b0) (hf0 : 0 < f 0)
    (hcont : ContinuousOn f (Set.Ico 0 b0))
    (htend : Filter.Tendsto f (nhdsWithin b0 (Set.Iio b0)) Filter.atBot) :
    ∃ I_lim ∈ Set.Ioo 0 b0,
      Filter.Tendsto (bisectDischargeMidpoint f b0) Filter.atTop (nhds I_lim) ∧
      f I_lim = 0 ∧
      (∀ ℓ : ℕ, |bisectDischargeMidpoint f b0 ℓ - I_lim| ≤ b0 / 2 ^ (ℓ + 1)) ∧
      (∀ tol > 0, ∃ ℓ : ℕ, |f (bisectDischargeMidpoint f b0 ℓ)| ≤ tol ∧
        |(bisectDischargeBracket f b0 (ℓ + 1)).1 -
          (bisectDischargeBracket f b0 (ℓ + 1)).2| ≤ tol) := by
  let a : ℕ → ℝ := fun ℓ ↦ (bisectDischargeBracket f b0 ℓ).1
  let b : ℕ → ℝ := fun ℓ ↦ (bisectDischargeBracket f b0 ℓ).2
  obtain ⟨hmono_a, hanti_b, hbds⟩ := bisectDischargeBracket_bounds f hb0
  have hbdd_a : BddAbove (Set.range a) :=
    ⟨b0, by rintro _ ⟨ℓ, rfl⟩; exact (hbds ℓ).2.1.le.trans (hbds ℓ).2.2⟩
  set I_lim : ℝ := ⨆ ℓ, a ℓ
  have htend_a : Tendsto a atTop (𝓝 I_lim) := tendsto_atTop_ciSup hmono_a hbdd_a
  have htend_width : Tendsto (fun ℓ : ℕ ↦ b0 / 2 ^ ℓ) atTop (𝓝 0) := by
    have hpow : Tendsto (fun ℓ : ℕ ↦ ((2⁻¹ : ℝ) ^ ℓ)) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [div_eq_mul_inv, inv_pow, mul_zero] using hpow.const_mul b0
  have hb_eq : ∀ ℓ, b ℓ = a ℓ + b0 / 2 ^ ℓ := fun ℓ ↦ by
    linarith [bisectDischargeBracket_width f b0 ℓ]
  have htend_b : Tendsto b atTop (𝓝 I_lim) := by
    rw [show b = fun ℓ ↦ a ℓ + b0 / 2 ^ ℓ from funext hb_eq]
    simpa only [add_zero] using htend_a.add htend_width
  have htend_mid : Tendsto (bisectDischargeMidpoint f b0) atTop (𝓝 I_lim) := by
    have h := (htend_a.add htend_b).div_const 2; rwa [add_self_div_two] at h
  have ha_le : ∀ ℓ, a ℓ ≤ I_lim := fun ℓ ↦ le_ciSup hbdd_a ℓ
  have hle_b : ∀ ℓ, I_lim ≤ b ℓ := fun ℓ ↦
    le_of_tendsto htend_b (eventually_atTop.mpr ⟨ℓ, fun _ hm ↦ hanti_b hm⟩)
  have hfa_pos : ∀ ℓ : ℕ, 0 < f (a ℓ) := by
    intro ℓ; induction ℓ with
    | zero => simpa [a] using hf0
    | succ ℓ ih =>
      dsimp only [a]; rw [bisectDischargeBracket_succ]; split_ifs with hc
      · exact hc
      · exact ih
  have hfb_inv : ∀ ℓ : ℕ, b ℓ = b0 ∨ (b ℓ < b0 ∧ f (b ℓ) ≤ 0) := by
    intro ℓ; induction ℓ with
    | zero => exact Or.inl rfl
    | succ ℓ ih =>
      dsimp only [b]; rw [bisectDischargeBracket_succ]; split_ifs with hc
      · exact ih
      · exact Or.inr ⟨(bisectDischargeMidpoint_mem_Ioo f hb0 ℓ).2, le_of_not_gt hc⟩
  have ha_lt_b0 : ∀ ℓ, a ℓ < b0 := fun ℓ ↦ (hbds ℓ).2.1.trans_le (hbds ℓ).2.2
  have hI_lim_lt_b0 : I_lim < b0 := by
    refine lt_of_le_of_ne (hle_b 0) fun heq ↦ ?_
    have ha_nhds : Tendsto a atTop (𝓝[<] b0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within a (heq ▸ htend_a)
        (Eventually.of_forall ha_lt_b0)
    obtain ⟨ℓ, hneg⟩ := ((htend.comp ha_nhds).eventually (eventually_lt_atBot 0)).exists
    dsimp at hneg; linarith [hfa_pos ℓ]
  have hI_lim_Ico : I_lim ∈ Set.Ico 0 b0 := ⟨by simpa [a] using ha_le 0, hI_lim_lt_b0⟩
  have hf_ge : 0 ≤ f I_lim := by
    have ha_Ico : Tendsto a atTop (𝓝[Set.Ico 0 b0] I_lim) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within a htend_a
        (Eventually.of_forall fun ℓ ↦ ⟨(hbds ℓ).1, ha_lt_b0 ℓ⟩)
    exact ge_of_tendsto ((hcont I_lim hI_lim_Ico).tendsto.comp ha_Ico)
      (Eventually.of_forall fun ℓ ↦ (hfa_pos ℓ).le)
  have hf_le : f I_lim ≤ 0 := by
    have hb_lt_ev : ∀ᶠ ℓ in atTop, b ℓ < b0 := htend_b.eventually (Iio_mem_nhds hI_lim_lt_b0)
    have hb_Ico : Tendsto b atTop (𝓝[Set.Ico 0 b0] I_lim) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within b htend_b
        (hb_lt_ev.mono fun ℓ hlt ↦ ⟨(hbds ℓ).1.trans (hbds ℓ).2.1.le, hlt⟩)
    exact le_of_tendsto ((hcont I_lim hI_lim_Ico).tendsto.comp hb_Ico)
      (hb_lt_ev.mono fun ℓ hlt ↦ (hfb_inv ℓ).resolve_left hlt.ne |>.2)
  have hf_zero : f I_lim = 0 := le_antisymm hf_le hf_ge
  have hI_lim_pos : 0 < I_lim := lt_of_le_of_ne hI_lim_Ico.1 fun h0 ↦ hf0.ne' (h0 ▸ hf_zero)
  refine ⟨I_lim, ⟨hI_lim_pos, hI_lim_lt_b0⟩, htend_mid, hf_zero, fun ℓ ↦ ?_, fun tol htol ↦ ?_⟩
  · have h1 := ha_le ℓ; have h2 := hle_b ℓ
    have hrew : b0 / 2 ^ (ℓ + 1) = (b ℓ - a ℓ) / 2 := by
      rw [bisectDischargeBracket_width f b0 ℓ, pow_succ, ← div_div]
    rw [bisectDischargeMidpoint_def, hrew, abs_le]
    exact ⟨by dsimp [a, b] at h1 h2 ⊢; linarith, by dsimp [a, b] at h1 h2 ⊢; linarith⟩
  · have hmid_Ico : Tendsto (bisectDischargeMidpoint f b0) atTop (𝓝[Set.Ico 0 b0] I_lim) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_mid
        (Eventually.of_forall fun ℓ ↦
          Ioo_subset_Ico_self (bisectDischargeMidpoint_mem_Ioo f hb0 ℓ))
    have hf_mid : Tendsto (fun ℓ ↦ |f (bisectDischargeMidpoint f b0 ℓ)|) atTop (𝓝 0) := by
      simpa only [hf_zero, abs_zero, Function.comp_def] using
        ((hcont I_lim hI_lim_Ico).tendsto.comp hmid_Ico).abs
    have hw_succ : Tendsto (fun ℓ : ℕ ↦ |(bisectDischargeBracket f b0 (ℓ + 1)).1 -
        (bisectDischargeBracket f b0 (ℓ + 1)).2|) atTop (𝓝 0) := by
      have heq : (fun ℓ : ℕ ↦ |(bisectDischargeBracket f b0 (ℓ + 1)).1 -
          (bisectDischargeBracket f b0 (ℓ + 1)).2|) = fun ℓ ↦ b0 / 2 ^ (ℓ + 1) := by
        ext ℓ; rw [abs_sub_comm, bisectDischargeBracket_width,
          abs_of_pos (div_pos hb0 (pow_pos zero_lt_two (ℓ + 1)))]
      rw [heq]; exact htend_width.comp (tendsto_add_atTop_nat 1)
    exact ((hf_mid.eventually (Iic_mem_nhds htol)).and
      (hw_succ.eventually (Iic_mem_nhds htol))).exists

/-- Symmetric convergence, geometric error bound, and finite-tolerance termination of the charge
dichotomy algorithm on $(a_0, 0]$ for any function $f$ continuous on $(a_0, 0]$ with $f(0) < 0$
and $\lim_{x \to a_0^+} f(x) = +\infty$. -/
theorem exists_bisectCharge_converges {f : ℝ → ℝ} {a0 : ℝ} (ha0 : a0 < 0) (hf0 : f 0 < 0)
    (hcont : ContinuousOn f (Set.Ioc a0 0))
    (htend : Filter.Tendsto f (nhdsWithin a0 (Set.Ioi a0)) Filter.atTop) :
    ∃ I_lim ∈ Set.Ioo a0 0,
      Filter.Tendsto (bisectChargeMidpoint f a0) Filter.atTop (nhds I_lim) ∧
      f I_lim = 0 ∧
      (∀ ℓ : ℕ, |bisectChargeMidpoint f a0 ℓ - I_lim| ≤ -a0 / 2 ^ (ℓ + 1)) ∧
      (∀ tol > 0, ∃ ℓ : ℕ, |f (bisectChargeMidpoint f a0 ℓ)| ≤ tol ∧
        |(bisectChargeBracket f a0 (ℓ + 1)).1 -
          (bisectChargeBracket f a0 (ℓ + 1)).2| ≤ tol) := by
  let g : ℝ → ℝ := fun x ↦ -f (-x)
  have hg_cont : ContinuousOn g (Set.Ico 0 (-a0)) :=
    (hcont.comp continuousOn_neg fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩).neg
  have hneg0 : Tendsto (fun x : ℝ ↦ -x) (𝓝 (-a0)) (𝓝 a0) := by
    simpa only [neg_neg] using continuous_neg.tendsto (-a0)
  have hneg_nhds : Tendsto (fun x : ℝ ↦ -x) (𝓝[<] (-a0)) (𝓝[>] a0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hneg0.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun x (hx : x < -a0) ↦
        Set.mem_Ioi.mpr (by linarith))
  have hg_tend : Tendsto g (𝓝[<] (-a0)) atBot :=
    tendsto_neg_atTop_atBot.comp (htend.comp hneg_nhds)
  obtain ⟨y, hy_mem, hy_tend, hgy, hy_err, hy_tol⟩ :=
    exists_bisectDischarge_converges (neg_pos.mpr ha0) (by simp [g, hf0]) hg_cont hg_tend
  refine ⟨-y, ⟨by linarith [hy_mem.2], by linarith [hy_mem.1]⟩, ?_, ?_, fun ℓ ↦ ?_,
    fun tol htol ↦ ?_⟩
  · rw [show bisectChargeMidpoint f a0 = fun ℓ ↦ -bisectDischargeMidpoint g (-a0) ℓ from
      funext (bisectChargeMidpoint_eq_neg_discharge f a0)]
    exact hy_tend.neg
  · dsimp [g] at hgy; linarith
  · rw [bisectChargeMidpoint_eq_neg_discharge]
    change |-bisectDischargeMidpoint g (-a0) ℓ - -y| ≤ -a0 / 2 ^ (ℓ + 1)
    rw [show -bisectDischargeMidpoint g (-a0) ℓ - -y =
      -(bisectDischargeMidpoint g (-a0) ℓ - y) by ring, abs_neg]
    exact hy_err ℓ
  · obtain ⟨ℓ, h1, h2⟩ := hy_tol tol htol
    refine ⟨ℓ, ?_, ?_⟩
    · rw [bisectChargeMidpoint_eq_neg_discharge]; simpa only [g, abs_neg] using h1
    · rw [bisectChargeBracket_eq_neg_discharge]
      change |-(bisectDischargeBracket g (-a0) (ℓ + 1)).2 -
        -(bisectDischargeBracket g (-a0) (ℓ + 1)).1| ≤ tol
      rw [show -(bisectDischargeBracket g (-a0) (ℓ + 1)).2 -
        -(bisectDischargeBracket g (-a0) (ℓ + 1)).1 =
        (bisectDischargeBracket g (-a0) (ℓ + 1)).1 -
          (bisectDischargeBracket g (-a0) (ℓ + 1)).2 by ring]
      exact h2

/-- Coupled discharge dichotomy convergence on $[0, I_e^+)$ for $t^+ < 1 / 2$ and
$U_{\mathrm{ext}} < U_{ep} - U_{en}$. -/
theorem CellParams.exists_coupled_bisectDischarge_converges (P : CellParams) [P.IsPhysical]
    {dt cNegPrev cPosPrev Uext : ℝ} (ht : P.transference < 1 / 2)
    (hU : Uext < P.ocpPos - P.ocpNeg) (hdt : 0 ≤ dt)
    (hcNeg : cNegPrev ∈ Set.Ioo 0 P.maxConcNeg) (hcPos : cPosPrev ∈ Set.Ioo 0 P.maxConcPos)
    (hLimNeg : 0 ≤ P.eulerSolidNegStep dt cNegPrev P.diffusionLimitPos)
    (hLimPos : P.eulerSolidPosStep dt cPosPrev P.diffusionLimitPos ≤ P.maxConcPos) :
    let f := fun I ↦ P.coupledResidualPotential dt cNegPrev cPosPrev Uext I 0
    ∃ I_lim ∈ Set.Ioo 0 P.diffusionLimitPos,
      Filter.Tendsto (bisectDischargeMidpoint f P.diffusionLimitPos) Filter.atTop (nhds I_lim) ∧
      P.coupledResidualPotential dt cNegPrev cPosPrev Uext I_lim 0 = 0 ∧
      (∀ x ∈ P.omegaCell, 0 < P.elecConcProfile I_lim x) ∧
      (∀ ℓ : ℕ, |bisectDischargeMidpoint f P.diffusionLimitPos ℓ - I_lim| ≤
        P.diffusionLimitPos / 2 ^ (ℓ + 1)) ∧
      (∀ tol > 0, ∃ ℓ : ℕ, |f (bisectDischargeMidpoint f P.diffusionLimitPos ℓ)| ≤ tol ∧
        |(bisectDischargeBracket f P.diffusionLimitPos (ℓ + 1)).1 -
          (bisectDischargeBracket f P.diffusionLimitPos (ℓ + 1)).2| ≤ tol) := by
  intro f
  have hf0 : 0 < f 0 := by dsimp [f]; rw [P.coupledResidualPotential_zero_intensity]; linarith
  obtain ⟨I_lim, hmem, htend_mid, hf_zero, herr, htol⟩ :=
    exists_bisectDischarge_converges P.diffusionLimitPos_pos hf0
      (P.continuousOn_coupledResidualPotential_Ico hdt hcNeg hcPos hLimNeg hLimPos Uext 0)
      (P.tendsto_coupledResidualPotential_diffusionLimitPos_atBot ht hdt hcNeg hcPos hLimNeg
        hLimPos le_rfl Uext)
  exact ⟨I_lim, hmem, htend_mid, hf_zero, (P.forall_omegaCell_elecConcProfile_pos_iff I_lim).mpr
    ⟨P.diffusionLimitNeg_neg.trans hmem.1, hmem.2⟩, herr, htol⟩

/-- Symmetric coupled charge dichotomy convergence on $(I_e^-, 0]$ for $t^+ < 1 / 2$ and
$U_{ep} - U_{en} < U_{\mathrm{ext}}$. -/
theorem CellParams.exists_coupled_bisectCharge_converges (P : CellParams) [P.IsPhysical]
    {dt cNegPrev cPosPrev Uext : ℝ} (ht : P.transference < 1 / 2)
    (hU : P.ocpPos - P.ocpNeg < Uext) (hdt : 0 ≤ dt)
    (hcNeg : cNegPrev ∈ Set.Ioo 0 P.maxConcNeg) (hcPos : cPosPrev ∈ Set.Ioo 0 P.maxConcPos)
    (hLimNeg : P.eulerSolidNegStep dt cNegPrev P.diffusionLimitNeg ≤ P.maxConcNeg)
    (hLimPos : 0 ≤ P.eulerSolidPosStep dt cPosPrev P.diffusionLimitNeg) :
    let f := fun I ↦ P.coupledResidualPotential dt cNegPrev cPosPrev Uext I 0
    ∃ I_lim ∈ Set.Ioo P.diffusionLimitNeg 0,
      Filter.Tendsto (bisectChargeMidpoint f P.diffusionLimitNeg) Filter.atTop (nhds I_lim) ∧
      P.coupledResidualPotential dt cNegPrev cPosPrev Uext I_lim 0 = 0 ∧
      (∀ x ∈ P.omegaCell, 0 < P.elecConcProfile I_lim x) ∧
      (∀ ℓ : ℕ, |bisectChargeMidpoint f P.diffusionLimitNeg ℓ - I_lim| ≤
        -P.diffusionLimitNeg / 2 ^ (ℓ + 1)) ∧
      (∀ tol > 0, ∃ ℓ : ℕ, |f (bisectChargeMidpoint f P.diffusionLimitNeg ℓ)| ≤ tol ∧
        |(bisectChargeBracket f P.diffusionLimitNeg (ℓ + 1)).1 -
          (bisectChargeBracket f P.diffusionLimitNeg (ℓ + 1)).2| ≤ tol) := by
  intro f
  have hf0 : f 0 < 0 := by dsimp [f]; rw [P.coupledResidualPotential_zero_intensity]; linarith
  obtain ⟨I_lim, hmem, htend_mid, hf_zero, herr, htol⟩ :=
    exists_bisectCharge_converges P.diffusionLimitNeg_neg hf0
      (P.continuousOn_coupledResidualPotential_Ioc hdt hcNeg hcPos hLimNeg hLimPos Uext 0)
      (P.tendsto_coupledResidualPotential_diffusionLimitNeg_atTop ht hdt hcNeg hcPos hLimNeg
        hLimPos le_rfl Uext)
  exact ⟨I_lim, hmem, htend_mid, hf_zero, (P.forall_omegaCell_elecConcProfile_pos_iff I_lim).mpr
    ⟨hmem.1, hmem.2.trans P.diffusionLimitPos_pos⟩, herr, htol⟩

/-- Concrete non-vacuity instantiation on `sampleCellParams` at $\Delta t = 0$,
$c_{n,\mathrm{prev}} = 25000$, $c_{p,\mathrm{prev}} = 15000$, and $U_{\mathrm{ext}} = 0$. -/
theorem sampleCellParams_coupled_bisectDischarge_converges :
    let P := sampleCellParams
    let f := fun I ↦ P.coupledResidualPotential 0 25000 15000 0 I 0
    ∃ I_lim ∈ Set.Ioo 0 P.diffusionLimitPos,
      Filter.Tendsto (bisectDischargeMidpoint f P.diffusionLimitPos) Filter.atTop (nhds I_lim) ∧
      P.coupledResidualPotential 0 25000 15000 0 I_lim 0 = 0 ∧
      (∀ x ∈ P.omegaCell, 0 < P.elecConcProfile I_lim x) ∧
      (∀ ℓ : ℕ, |bisectDischargeMidpoint f P.diffusionLimitPos ℓ - I_lim| ≤
        P.diffusionLimitPos / 2 ^ (ℓ + 1)) ∧
      (∀ tol > 0, ∃ ℓ : ℕ, |f (bisectDischargeMidpoint f P.diffusionLimitPos ℓ)| ≤ tol ∧
        |(bisectDischargeBracket f P.diffusionLimitPos (ℓ + 1)).1 -
          (bisectDischargeBracket f P.diffusionLimitPos (ℓ + 1)).2| ≤ tol) := by
  have ht : sampleCellParams.transference = 364 / 1000 := rfl
  have hocpN : sampleCellParams.ocpNeg = 0 := rfl
  have hocpP : sampleCellParams.ocpPos = 38 / 10 := rfl
  have hmaxN : sampleCellParams.maxConcNeg = 50000 := rfl
  have hmaxP : sampleCellParams.maxConcPos = 30000 := rfl
  exact sampleCellParams.exists_coupled_bisectDischarge_converges
    (by rw [ht]; norm_num) (by rw [hocpP, hocpN]; norm_num) le_rfl
    ⟨by norm_num, by rw [hmaxN]; norm_num⟩ ⟨by norm_num, by rw [hmaxP]; norm_num⟩
    (by rw [CellParams.eulerSolidNegStep_zero_dt]; norm_num)
    (by rw [CellParams.eulerSolidPosStep_zero_dt, hmaxP]; norm_num)

end DoyleFullerNewman
