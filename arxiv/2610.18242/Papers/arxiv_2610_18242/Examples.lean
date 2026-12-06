module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Bagagiolo, Andrea Corli, Stefan
   Moreti, Massimiliano D. Rosini, "One-way pressure-independent valves with hysteresis and
   chattering", arXiv:2610.18242 (v1), https://arxiv.org/abs/2610.18242. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18242.Coherence

import all Papers.arxiv_2610_18242.ValveDefs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Numerical Scheme Properties and Worked Examples

Random Choice Method (RCM) discretization properties, coherent and incoherent Riemann examples,
equilibrium configuration, total-variation scaling, open-valve flux deviation functional $F$, and
hysteresis-regime threshold comparisons (`arXiv:2610.18242v1`, Section 6), formalized under
standard Lean axioms.

## Source correspondence

* `arXiv:2610.18242v1`, Section 6.1 (`\label{s:num1}`): van der Corput sequence, spatial grid
  partition, adaptive CFL time step, RCM cell/mode updates, and `\label{e:relerr}`.
* `arXiv:2610.18242v1`, Section 6.2 (`\label{s:num2}`): Examples 6.1–6.4 (`\label{ex:1}`–
  `\label{ex:4}`).
* `arXiv:2610.18242v1`, Section 6.3 (`\label{s:num3}`): Examples 6.5–6.7 (`\label{ex:CHc1}`–
  `\label{ex:CHc3}`).
* `arXiv:2610.18242v1`, Section 6.4 (`\label{s:num4}`): equilibrium (L2112), TV scaling (L2324),
  deviation functional $F$ (L2331–2333), and Examples 6.8–6.11 (`\label{ex:nohis}`,
  `\label{ex:hissp}`, `\label{ex:hisspsm}`, `\label{ex:hissm}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_18242

open MeasureTheory Set Filter
open scoped NNReal ENNReal

/-! ### Section 1: RCM Discretization Properties (Subsection 6.1) -/

private lemma sum_two_zpow_neg_succ (m : ℕ) :
    ∑ k ∈ Finset.range m, (2 : ℝ) ^ (-(k + 1 : ℤ)) = 1 - (2 : ℝ) ^ (-(m : ℤ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hpow : (2 : ℝ) ^ (-(m + 1 : ℤ)) = (2 : ℝ) ^ (-(m : ℤ)) / 2 := by
      rw [show (-(m + 1 : ℤ)) = -(m : ℤ) - 1 by omega, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0),
        zpow_one]
    push_cast at hpow ⊢; linarith

/-- Nonnegativity of the base-2 van der Corput sequence: $\theta^n \ge 0$. -/
theorem vanDerCorput_nonneg (n : ℕ) : 0 ≤ vanDerCorput n := by
  rw [vanDerCorput_def]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (by positivity)

/-- Strict upper bound $\theta^n < 1$ for the base-2 van der Corput sequence. -/
theorem vanDerCorput_lt_one (n : ℕ) : vanDerCorput n < 1 := by
  rw [vanDerCorput_def]; dsimp only; set d := Nat.digits 2 n
  have hle : ∑ k ∈ Finset.range d.length, (d.getD k 0 : ℝ) * (2 : ℝ) ^ (-(k + 1 : ℤ)) ≤
      ∑ k ∈ Finset.range d.length, (2 : ℝ) ^ (-(k + 1 : ℤ)) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk' : k < d.length := Finset.mem_range.mp hk
    have hdig : d.getD k 0 < 2 :=
      List.getD_eq_getElem _ _ hk' ▸ Nat.digits_lt_base (by norm_num) (List.getElem_mem hk')
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast Nat.le_of_lt_succ hdig)
  rw [sum_two_zpow_neg_succ] at hle
  linarith [show (0 : ℝ) < (2 : ℝ) ^ (-(d.length : ℤ)) by positivity]

/-- Strict positivity $\theta^n > 0$ for every $n > 0$. -/
theorem vanDerCorput_pos_of_pos {n : ℕ} (hn : 0 < n) : 0 < vanDerCorput n := by
  rw [vanDerCorput_def]; dsimp only; set d := Nat.digits 2 n
  have hne : d ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne'
  have hidx : d.length - 1 < d.length := Nat.sub_lt (List.length_pos_of_ne_nil hne) zero_lt_one
  refine Finset.sum_pos' (fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (by positivity))
    ⟨d.length - 1, Finset.mem_range.mpr hidx, ?_⟩
  have hlast : d.getD (d.length - 1) 0 ≠ 0 := by
    rw [List.getD_eq_getElem _ _ hidx, ← List.getLast_eq_getElem hne]
    exact Nat.getLast_digit_ne_zero 2 hn.ne'
  exact mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hlast)) (by positivity)

/-- Explicit value $\theta^0 = 0$. -/
@[simp]
theorem vanDerCorput_zero : vanDerCorput 0 = 0 := by rw [vanDerCorput_def]; simp

/-- Explicit value $\theta^1 = 1 / 2$. -/
theorem vanDerCorput_one : vanDerCorput 1 = 1 / 2 := by
  rw [vanDerCorput_def, show Nat.digits 2 1 = [1] by decide]; norm_num [Finset.sum_range_succ]

/-- Explicit value $\theta^2 = 1 / 4$. -/
theorem vanDerCorput_two : vanDerCorput 2 = 1 / 4 := by
  rw [vanDerCorput_def, show Nat.digits 2 2 = [0, 1] by decide]; norm_num [Finset.sum_range_succ]

/-- Explicit value $\theta^3 = 3 / 4$. -/
theorem vanDerCorput_three : vanDerCorput 3 = 3 / 4 := by
  rw [vanDerCorput_def, show Nat.digits 2 3 = [1, 1] by decide]; norm_num [Finset.sum_range_succ]

/-- Pairwise disjointness of the spatial cells $K_j = [(j - 1)\Delta x, j\Delta x)$ for
$\Delta x > 0$. -/
theorem pairwise_disjoint_gridCell {Δx : ℝ} (hΔx : 0 < Δx) :
    Pairwise (Function.onFun Disjoint (gridCell Δx)) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
  rw [gridCell_def, mem_Ico, gridFace_def, gridFace_def] at hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have : (i : ℝ) ≤ ((j - 1 : ℤ) : ℝ) := by exact_mod_cast Int.le_sub_one_of_lt hlt
    nlinarith
  · have : (j : ℝ) ≤ ((i - 1 : ℤ) : ℝ) := by exact_mod_cast Int.le_sub_one_of_lt hgt
    nlinarith

/-- Covering property $\bigcup_{j \in \mathbb{Z}} K_j = \mathbb{R}$ for $\Delta x > 0$. -/
theorem iUnion_gridCell_eq_univ {Δx : ℝ} (hΔx : 0 < Δx) : (⋃ j : ℤ, gridCell Δx j) = univ := by
  ext x; simp only [mem_iUnion, mem_univ, iff_true]; refine ⟨⌊x / Δx⌋ + 1, ?_⟩
  rw [gridCell_def, mem_Ico, gridFace_def, gridFace_def, add_sub_cancel_right]; push_cast
  exact ⟨(le_div_iff₀ hΔx).mp (Int.floor_le _), (div_lt_iff₀ hΔx).mp (Int.lt_floor_add_one _)⟩

/-- Each cell center $x_j = (j - 1/2)\Delta x$ lies inside $K_j$ when $\Delta x > 0$. -/
theorem gridCenter_mem_gridCell {Δx : ℝ} (hΔx : 0 < Δx) (j : ℤ) :
    gridCenter Δx j ∈ gridCell Δx j := by
  rw [gridCell_def, gridCenter_def, gridFace_def, gridFace_def, mem_Ico]; push_cast
  exact ⟨by nlinarith, by nlinarith⟩

/-- Lebesgue measure $|K_j| = \mathrm{ofReal}(\Delta x)$ of each spatial cell. -/
theorem volume_gridCell (Δx : ℝ) (j : ℤ) : volume (gridCell Δx j) = ENNReal.ofReal Δx := by
  rw [gridCell_def, Real.volume_Ico, gridFace_def, gridFace_def]; congr 1; push_cast; ring

/-- Positivity of the adaptive CFL time step $\Delta t_{n+1} > 0$. -/
theorem cflTimeStep_pos {a cCFL Δx : ℝ} {u : ℤ → ℝ × ℝ} (hc : 0 < cCFL) (hΔx : 0 < Δx)
    (hmax : 0 < maxAbsCharSpeed a u) : 0 < cflTimeStep a cCFL Δx u := by
  rw [cflTimeStep_def]; positivity

private lemma rcmCellUpdate_eq (a Δx Δt : ℝ) (ucMinusApprox : (ℝ × ℝ) × ℝ → ℝ × ℝ)
    (ucPlusApprox : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → ℝ × ℝ) (jc : ℤ) (n : ℕ)
    (u : ℤ → ℝ × ℝ) (hn : ℝ) (j : ℤ) :
    rcmCellUpdate a Δx Δt ucMinusApprox ucPlusApprox jc n u hn j =
      let θ := vanDerCorput n
      if j = jc then
        if θ ≤ 1 / 2 then standardRiemannSolver a (u (jc - 1)) (u jc) (θ * (Δx / Δt))
        else standardRiemannSolver a (u jc) (ucMinusApprox (u jc, hn)) ((θ - 1) * (Δx / Δt))
      else if j = jc + 1 then
        if θ ≤ 1 / 2 then
          standardRiemannSolver a (ucPlusApprox (u jc, u (jc + 1), hn)) (u (jc + 1))
            (θ * (Δx / Δt))
        else standardRiemannSolver a (u (jc + 1)) (u (jc + 2)) ((θ - 1) * (Δx / Δt))
      else
        if θ ≤ 1 / 2 then standardRiemannSolver a (u (j - 1)) (u j) (θ * (Δx / Δt))
        else standardRiemannSolver a (u j) (u (j + 1)) ((θ - 1) * (Δx / Δt)) := rfl

/-- Invariance of the fluid state domain $\Omega$ under one RCM spatial cell update. -/
theorem rcmCellUpdate_mem_stateDomain {a Δx Δt : ℝ} (ha : 0 < a)
    (ucMinusApprox : (ℝ × ℝ) × ℝ → ℝ × ℝ) (ucPlusApprox : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → ℝ × ℝ)
    (jc : ℤ) (n : ℕ) {u : ℤ → ℝ × ℝ} (hu : ∀ j, u j ∈ stateDomain) {hn : ℝ}
    (hMinus : ucMinusApprox (u jc, hn) ∈ stateDomain)
    (hPlus : ucPlusApprox (u jc, u (jc + 1), hn) ∈ stateDomain) (j : ℤ) :
    rcmCellUpdate a Δx Δt ucMinusApprox ucPlusApprox jc n u hn j ∈ stateDomain := by
  rw [rcmCellUpdate_eq]; dsimp only; split_ifs
  · exact standardRiemannSolver_mem_stateDomain ha (hu (jc - 1)) (hu jc) _
  · exact standardRiemannSolver_mem_stateDomain ha (hu jc) hMinus _
  · exact standardRiemannSolver_mem_stateDomain ha hPlus (hu (jc + 1)) _
  · exact standardRiemannSolver_mem_stateDomain ha (hu (jc + 1)) (hu (jc + 2)) _
  · exact standardRiemannSolver_mem_stateDomain ha (hu (j - 1)) (hu j) _
  · exact standardRiemannSolver_mem_stateDomain ha (hu j) (hu (j + 1)) _

/-- Invariance of the binary valve mode set $\{0, 1\}$ under one RCM mode update. -/
theorem rcmModeUpdate_mem_valveModes (a qStarMinus qStarPlus : ℝ) (jc : ℤ) (u : ℤ → ℝ × ℝ)
    {hn : ℝ} (hhn : hn ∈ valveModes) :
    rcmModeUpdate a qStarMinus qStarPlus jc u hn ∈ valveModes := by
  rw [rcmModeUpdate_def]; exact valveCouplingMode_mem_valveModes a qStarMinus qStarPlus (u jc) hhn

/-- Nonnegativity of the relative $\mathbf{L^1}$-error on $[x_1, x_2]$ for $x_1 \le x_2$. -/
theorem relativeL1Error_nonneg (uApprox uExact : ℝ → ℝ → ℝ × ℝ) {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂)
    (t : ℝ) : 0 ≤ relativeL1Error uApprox uExact x₁ x₂ t := by
  rw [relativeL1Error_def]
  exact div_nonneg (intervalIntegral.integral_nonneg hx fun _ _ ↦ norm_nonneg _)
    (intervalIntegral.integral_nonneg hx fun _ _ ↦ norm_nonneg _)

/-- Vanishing of the relative $\mathbf{L^1}$-error when approximation equals exact solution. -/
@[simp]
theorem relativeL1Error_self (u : ℝ → ℝ → ℝ × ℝ) (x₁ x₂ t : ℝ) :
    relativeL1Error u u x₁ x₂ t = 0 := by rw [relativeL1Error_def]; simp

/-! ### Section 2: Coherent Examples 6.1–6.4 (Subsection 6.2) -/

private lemma exp_neg_fifths_bounds {m : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlo : a ^ 5 < (2.7182818283 : ℝ) ^ m) (hhi : (2.7182818286 : ℝ) ^ m < b ^ 5) :
    b⁻¹ < Real.exp (-((m : ℝ) / 5)) ∧ Real.exp (-((m : ℝ) / 5)) < a⁻¹ := by
  have he1 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le m
  have he2 := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le m
  have hpow : Real.exp ((m : ℝ) / 5) ^ 5 = Real.exp 1 ^ m := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; ring
  have h1 : a < Real.exp ((m : ℝ) / 5) := by
    by_contra! hle; have := pow_le_pow_left₀ (Real.exp_pos _).le hle 5; rw [hpow] at this; linarith
  have h2 : Real.exp ((m : ℝ) / 5) < b := by
    by_contra! hge; have := pow_le_pow_left₀ hb.le hge 5; rw [hpow] at this; linarith
  rw [Real.exp_neg]; exact ⟨inv_strictAnti₀ (Real.exp_pos _) h2, inv_strictAnti₀ ha h1⟩

private lemma sonicQ_gt_of_velocity_lt {a : ℝ} (ha : 0 < a) {uR : ℝ × ℝ}
    (huR : uR ∈ stateDomain) (hv : velocity uR < a) : a * uR.1 < sonicQ a uR := by
  have hρ := mem_stateDomain_iff.mp huR
  have hbl : backwardLaxCurve a 2 uR uR.1 < a * uR.1 := by
    rw [backwardLaxCurve_eq_self huR]; exact (div_lt_iff₀ hρ).mp (velocity_def uR ▸ hv)
  rw [sonicQ_def]
  exact mul_lt_mul_of_pos_left ((backwardLaxCurve_two_lt_sonic_iff ha huR hρ).mp hbl) ha

private lemma maxFlowRho_le_fst_of_vel_le {a : ℝ} (ha : 0 < a) {uL : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (hv : velocity uL ≤ a) : maxFlowRho a uL ≤ uL.1 := by
  rw [maxFlowRho_subsonic ha huL hv]
  exact mul_le_of_le_one_right (mem_stateDomain_iff.mp huL).le
    (Real.exp_le_one_iff.mpr (sub_nonpos.mpr ((div_le_one ha).mpr hv)))

private lemma checkRho_lt_fst_of_gt {a q : ℝ} (ha : 0 < a) {uR : ℝ × ℝ}
    (huR : uR ∈ stateDomain) (hq : 0 ≤ q) (hlt : q < uR.2) : checkRho a q uR < uR.1 := by
  by_contra! hge
  have hle := (backwardLaxCurve_two_le_iff_le_checkRho ha huR (mem_stateDomain_iff.mp huR) hq).mpr
    hge
  rw [backwardLaxCurve_eq_self huR] at hle; linarith

private lemma fst_lt_checkRho_of_lt {a q : ℝ} (ha : 0 < a) {uR : ℝ × ℝ}
    (huR : uR ∈ stateDomain) (hq : 0 ≤ q) (hlt : uR.2 < q) : uR.1 < checkRho a q uR := by
  rw [← backwardLaxCurve_two_lt_iff_lt_checkRho ha huR (mem_stateDomain_iff.mp huR) hq,
    backwardLaxCurve_eq_self huR]
  exact hlt

private lemma demandFlow_ex1_bounds :
    let uL : ℝ × ℝ := (5 / 2, 2)
    velocity uL < 2 ∧ 2.74 < demandFlow 2 uL ∧ demandFlow 2 uL < 2.75 := by
  intro uL; have hv : velocity uL < 2 := by rw [velocity_mk]; norm_num
  have hQ : demandFlow 2 uL = 5 * Real.exp (-((3 : ℕ) / 5 : ℝ)) := by
    rw [demandFlow_of_lt hv, subsonicDemand_def, velocity_mk,
      show (2 : ℝ) / (5 / 2) / 2 = 2 / 5 by norm_num,
      show (2 : ℝ) * (5 / 2) / Real.exp 1 * Real.exp (2 / 5) =
        5 * (Real.exp (2 / 5) / Real.exp 1) by ring, ← Real.exp_sub]; norm_num
  have ⟨hlo, hhi⟩ := exp_neg_fifths_bounds (m := 3) (a := 20 / 11) (b := 250 / 137)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hlo hhi; exact ⟨hv, by rw [hQ]; linarith, by rw [hQ]; linarith⟩

private lemma backwardLaxCurve_uStarZeroPlus_lt {ρ q c : ℝ} (hρ : 0 < ρ)
    (hlt : ρ < 2 * Real.exp 1) (hc : 0 < c) (hc_sq : c ^ 2 < 2 * Real.exp 1 / ρ)
    (hq : 4 * Real.exp 1 - 2 * ρ < q * c) :
    backwardLaxCurve 2 1 (uStarZeroPlus 2 4) ρ < q := by
  have h0 : uStarZeroPlusRho 2 4 = 2 * Real.exp 1 := by
    rw [uStarZeroPlusRho_eq (by norm_num) (by norm_num)]; ring
  have hlt' : ρ < (uStarZeroPlus 2 4).1 := by rw [uStarZeroPlus_fst, h0]; exact hlt
  rw [backwardLaxCurve_one, ite_eq_left_iff.mpr fun h ↦ absurd hlt' h, shockCurve_def,
    velocity_def, uStarZeroPlus_snd, uStarZeroPlus_fst, h0, zero_div, zero_add, pow_one]
  set r := 2 * Real.exp 1 / ρ; have hr_pos : 0 < r := by positivity
  set s := Real.sqrt r; have hs_pos : 0 < s := Real.sqrt_pos.mpr hr_pos
  have hc_lt : c < s := by
    rw [← Real.sqrt_sq hc.le]; exact Real.sqrt_lt_sqrt (sq_nonneg c) hc_sq
  have hinv : Real.sqrt (ρ / (2 * Real.exp 1)) = s⁻¹ := by
    rw [show ρ / (2 * Real.exp 1) = r⁻¹ by dsimp [r]; field_simp, Real.sqrt_inv]
  have heq : (-1 : ℝ) * 2 * (Real.sqrt (ρ / (2 * Real.exp 1)) - s) * ρ * s =
      4 * Real.exp 1 - 2 * ρ := by
    rw [hinv]
    have hmul : (-1 : ℝ) * 2 * (s⁻¹ - s) * ρ * s = 2 * ρ * (s * s - 1) := by
      field_simp [hs_pos.ne']; ring
    rw [hmul, Real.mul_self_sqrt hr_pos.le]; dsimp [r]; field_simp [hρ.ne']; ring
  exact lt_of_mul_lt_mul_right (by rw [heq]; nlinarith :
    ((-1 : ℝ) * 2 * (Real.sqrt (ρ / (2 * Real.exp 1)) - s) * ρ) * s < q * s) hs_pos.le

private lemma mem_incoherenceLeft_of_dom {uL uR : ℝ × ℝ} :
    ((uL, uR, 0) ∈ incoherenceDomain 2 (valveCouplingFunction 2 2 3 4) →
      uL ∈ incoherenceLeftZero 2 4) ∧
    ((uL, uR, 1) ∈ incoherenceDomain 2 (valveCouplingFunction 2 2 3 4) →
      uL ∈ incoherenceLeftOne 2 2 4) := by
  have heq := incoherenceDomain_valve_eq_prod (a := 2) (qStarMinus := 2) (qStar := 3)
    (qStarPlus := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  constructor <;> intro h <;> rw [heq] at h <;> rcases h with ⟨h0, _, h1⟩ | ⟨h0, _, h1⟩
  · exact h0
  · norm_num at h1
  · norm_num at h1
  · exact h0

/-- Example 6.1 (`\label{ex:1}`): initially open valve with $u_\ell = (5/2, 2)$,
$u_r = (5, -2)$, $h_o = 1$ yields a coherent solution consisting of a 1-rarefaction, a stationary
c-wave at flux $\overline{Q}(u_\ell) \in (2.74, 2.75)$, and a 2-shock. -/
theorem example_6_1 :
    let C := valveCouplingFunction 2 2 3 4
    let uL : ℝ × ℝ := (5 / 2, 2); let uR : ℝ × ℝ := (5, -2); let res := C (uL, uR, 1)
    velocity uL < 2 ∧ 2.74 < demandFlow 2 uL ∧ demandFlow 2 uL < 2.75 ∧
      demandFlow 2 uL ∈ Icc 2 4 ∧ valveCouplingMode 2 2 4 uL 1 = 1 ∧
      valveCouplingFlow 2 2 3 4 uL 1 = demandFlow 2 uL ∧ IsCoherentAt 2 C uL uR 1 ∧
      res.1 = (maxFlowRho 2 uL, demandFlow 2 uL) ∧ res.1.1 < 5 / 2 ∧
      res.1.2 = demandFlow 2 uL ∧ res.2.1.2 = demandFlow 2 uL ∧ 5 < res.2.1.1 := by
  intro C uL uR res
  have ha : (0 : ℝ) < 2 := by norm_num
  have huL : uL ∈ stateDomain := mem_stateDomain_iff.mpr (by norm_num)
  have huR : uR ∈ stateDomain := mem_stateDomain_iff.mpr (by norm_num)
  obtain ⟨hvL, hQlo, hQhi⟩ := demandFlow_ex1_bounds
  have hIcc : demandFlow 2 uL ∈ Icc 2 4 := ⟨by linarith, by linarith⟩
  have hmode : valveCouplingMode 2 2 4 uL 1 = 1 := by
    rw [valveCouplingMode_def, ite_eq_left_iff.mpr fun h ↦ absurd hIcc h]
  have hflow : valveCouplingFlow 2 2 3 4 uL 1 = demandFlow 2 uL := by
    rw [valveCouplingFlow_def, hmode, one_mul, min_eq_right (by linarith)]
  have hcoh : IsCoherentAt 2 C uL uR 1 :=
    (isCoherentAt_valve_iff ha (by norm_num) (by norm_num) (by norm_num) huL huR
      (mem_valveModes_iff.mpr (Or.inr rfl))).mpr fun h0 ↦ by linarith
  have hucm : res.1 = (maxFlowRho 2 uL, demandFlow 2 uL) := by
    dsimp [res, C]; rw [valveCouplingFunction_def, hflow, couplingLeftTrace_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h.1 hvL.not_gt]
    have hbar := demandFlow_eq_maxFlowQ_of_le ha huL hvL.le
    exact Prod.ext (by rw [hatState_fst, hbar, (hatRho_eq_maxFlowRho_iff ha huL le_rfl).mpr rfl])
      (hatState_snd _ _ _)
  have hrhoM : res.1.1 < 5 / 2 := by
    rw [hucm, maxFlowRho_subsonic ha huL hvL.le, velocity_mk]
    have : Real.exp (2 / (5 / 2 : ℝ) / 2 - 1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    dsimp only [uL]; nlinarith
  have hsonic : demandFlow 2 uL ≤ sonicQ 2 uR := by
    have hs := sonicQ_gt_of_velocity_lt ha huR (by rw [velocity_mk]; norm_num)
    dsimp only [uR] at hs; linarith
  have hucp : res.2.1 = checkState 2 (demandFlow 2 uL) uR := by
    dsimp [res, C]; rw [valveCouplingFunction_def, hflow, couplingRightTrace_def,
      ite_eq_left_iff.mpr fun h ↦ absurd hsonic h]
  have hrhoP : 5 < res.2.1.1 := by
    rw [hucp, checkState_fst]
    exact fst_lt_checkRho_of_lt ha huR (by linarith) (by dsimp [uR]; linarith)
  exact ⟨hvL, hQlo, hQhi, hIcc, hmode, hflow, hcoh, hucm, hrhoM, by rw [hucm],
    by rw [hucp, checkState_snd], hrhoP⟩

/-- Example 6.2 (`\label{ex:2}`): initially closed valve with $u_\ell = (5/2, 2)$,
$u_r = (5, -2)$, $h_o = 0$ yields a coherent solution with a 1-shock, a zero-flux c-wave, and a
2-shock, distinct from Example 6.1. -/
theorem example_6_2 :
    let C := valveCouplingFunction 2 2 3 4
    let uL : ℝ × ℝ := (5 / 2, 2); let uR : ℝ × ℝ := (5, -2); let res := C (uL, uR, 0)
    valveCouplingMode 2 2 4 uL 0 = 0 ∧ valveCouplingFlow 2 2 3 4 uL 0 = 0 ∧
      IsCoherentAt 2 C uL uR 0 ∧ 5 / 2 < res.1.1 ∧ res.1.2 = 0 ∧ res.2.1.2 = 0 ∧
      5 < res.2.1.1 ∧ C (uL, uR, 1) ≠ C (uL, uR, 0) := by
  intro C uL uR res; have ha : (0 : ℝ) < 2 := by norm_num
  have huL : uL ∈ stateDomain := mem_stateDomain_iff.mpr (by norm_num)
  have huR : uR ∈ stateDomain := mem_stateDomain_iff.mpr (by norm_num)
  obtain ⟨hvL, hQlo, hQhi⟩ := demandFlow_ex1_bounds
  have hIcc : demandFlow 2 uL ∈ Icc 2 4 := ⟨by linarith, by linarith⟩
  have hmode0 : valveCouplingMode 2 2 4 uL 0 = 0 := by
    rw [valveCouplingMode_def, ite_eq_left_iff.mpr fun h ↦ absurd hIcc h]
  have hflow0 : valveCouplingFlow 2 2 3 4 uL 0 = 0 := by
    rw [valveCouplingFlow_def, hmode0, zero_mul]
  have hcoh : IsCoherentAt 2 C uL uR 0 :=
    (isCoherentAt_valve_iff ha (by norm_num) (by norm_num) (by norm_num) huL huR
      (mem_valveModes_iff.mpr (Or.inl rfl))).mpr fun _ ↦
      (demandFlow_hatState_le_of_velocity_le ha huL hvL.le (maxFlowQ_pos ha huL).le).trans
        (by linarith)
  have hucm : res.1 = hatState 2 0 uL := by
    dsimp [res, C]; rw [valveCouplingFunction_def, hflow0, couplingLeftTrace_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h.1 hvL.not_gt]
  have hrhoM : 5 / 2 < res.1.1 := by
    rw [hucm, hatState_fst, lt_hatRho_iff_of_ge ha huL (maxFlowQ_pos ha huL).le
      (maxFlowRho_le_fst_of_vel_le ha huL hvL.le), forwardLaxCurve_eq_self huL]; norm_num
  have hucp : res.2.1 = checkState 2 0 uR := by
    dsimp [res, C]; rw [valveCouplingFunction_def, hflow0, couplingRightTrace_def,
      ite_eq_left_iff.mpr fun h ↦ absurd (sonicQ_pos ha huR).le h]
  have hrhoP : 5 < res.2.1.1 := by
    rw [hucp, checkState_fst]; exact fst_lt_checkRho_of_lt ha huR le_rfl (by norm_num)
  have hne : C (uL, uR, 1) ≠ C (uL, uR, 0) := fun heq ↦ by
    have hm := congrArg (fun p ↦ p.2.2) heq; dsimp [C] at hm
    rw [valveCouplingFunction_def, valveCouplingFunction_def, hmode0,
      valveCouplingMode_def, ite_eq_left_iff.mpr fun h ↦ absurd hIcc h] at hm; norm_num at hm
  exact ⟨hmode0, hflow0, hcoh, hrhoM, by rw [hucm, hatState_snd], by rw [hucp, checkState_snd],
    hrhoP, hne⟩

/-- Example 6.3 (`\label{ex:3}`): supersonic left state $u_\ell = (1/4, 5/2)$ in
$\mathsf{CH}_{\ell, 0}^\complement(4) \setminus \mathsf{CH}_{\ell, 1}^\complement(2, 4)$ with
$u_r = (2, 7/2)$ and $h_o = 1$ yields a coherent solution with no 1-wave, a c-wave at $q = 5/2$,
and a 2-rarefaction. -/
theorem example_6_3 :
    let C := valveCouplingFunction 2 2 3 4
    let uL : ℝ × ℝ := (1 / 4, 5 / 2); let uR : ℝ × ℝ := (2, 7 / 2); let res := C (uL, uR, 1)
    velocity uL = 10 ∧ 2 < velocity uL ∧ demandFlow 2 uL = 5 / 2 ∧ demandFlow 2 uL ∈ Icc 2 4 ∧
      valveCouplingMode 2 2 4 uL 1 = 1 ∧ valveCouplingFlow 2 2 3 4 uL 1 = 5 / 2 ∧ res.1 = uL ∧
      res.2.1.1 < 2 ∧ uL ∈ incoherenceLeftZero 2 4 \ incoherenceLeftOne 2 2 4 ∧
      IsCoherentAt 2 C uL uR 1 := by
  intro C uL uR res
  have ha : (0 : ℝ) < 2 := by norm_num
  have huL : uL ∈ stateDomain := mem_stateDomain_iff.mpr (by norm_num)
  have huR : uR ∈ stateDomain := mem_stateDomain_iff.mpr (by norm_num)
  have hvL_eq : velocity uL = 10 := by rw [velocity_mk]; norm_num
  have hvL : 2 < velocity uL := by linarith
  have hQ : demandFlow 2 uL = 5 / 2 := demandFlow_of_ge hvL.le
  have hIcc : demandFlow 2 uL ∈ Icc 2 4 := by rw [hQ]; norm_num
  have hmode : valveCouplingMode 2 2 4 uL 1 = 1 := by
    rw [valveCouplingMode_def, ite_eq_left_iff.mpr fun h ↦ absurd hIcc h]
  have hflow : valveCouplingFlow 2 2 3 4 uL 1 = 5 / 2 := by
    rw [valveCouplingFlow_def, hmode, hQ]; norm_num
  have hucm : res.1 = uL := by
    dsimp [res, C]; rw [valveCouplingFunction_def, hflow, couplingLeftTrace_def,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨hvL, rfl⟩ h]
  have hsonic : (5 / 2 : ℝ) ≤ sonicQ 2 uR := by
    have hs := sonicQ_gt_of_velocity_lt ha huR (by rw [velocity_mk]; norm_num)
    dsimp only [uR] at hs; linarith
  have hucp : res.2.1 = checkState 2 (5 / 2) uR := by
    dsimp [res, C]; rw [valveCouplingFunction_def, hflow, couplingRightTrace_def,
      ite_eq_left_iff.mpr fun h ↦ absurd hsonic h]
  have hrhoP : res.2.1.1 < 2 := by
    rw [hucp, checkState_fst]; exact checkRho_lt_fst_of_gt ha huR (by norm_num) (by norm_num)
  have hbl : backwardLaxCurve 2 1 (uStarZeroPlus 2 4) uL.1 < uL.2 :=
    backwardLaxCurve_uStarZeroPlus_lt (c := 4.6) (by norm_num)
      (by dsimp [uL]; linarith [Real.exp_one_gt_d9]) (by norm_num)
      (by dsimp [uL]; linarith [Real.exp_one_gt_d9])
      (by dsimp [uL]; linarith [Real.exp_one_lt_d9])
  have hinc0 : (uL, uR, 0) ∈ incoherenceDomain 2 C := by
    rw [incoherenceDomain_valve_eq ha (by norm_num) (by norm_num) (by norm_num)]
    refine ⟨mem_riemannDomain_iff.mpr ⟨huL, huR⟩, mem_valveModes_iff.mpr (Or.inl rfl), ?_,
      (qStarPlus_lt_demandFlow_hatState_zero_iff ha (by norm_num) huL).2.1.mpr hbl⟩
    rw [valveCouplingFlow_def, valveCouplingMode_def,
      ite_eq_left_iff.mpr fun h ↦ absurd hIcc h, zero_mul]
  have huL_not_one : uL ∉ incoherenceLeftOne 2 2 4 := by
    rw [mem_incoherenceLeftOne_iff]; intro h; norm_num [uL] at h
  have hcoh : IsCoherentAt 2 C uL uR 1 :=
    (isCoherentAt_valve_iff ha (by norm_num) (by norm_num) (by norm_num) huL huR
      (mem_valveModes_iff.mpr (Or.inr rfl))).mpr fun h0 ↦ by linarith
  exact ⟨hvL_eq, hvL, hQ, hIcc, hmode, hflow, hucm, hrhoP,
    ⟨mem_incoherenceLeft_of_dom.1 hinc0, huL_not_one⟩, hcoh⟩

/-- Example 6.4 (`\label{ex:4}`): $u_\ell = (5/2, -4)$ and $u_r = (3, 3)$ satisfy
$\overline{Q}(u_\ell) \in (0.8, 0.85) \subset (0, 2)$, so the valve closes regardless of $h_o$,
producing a coherent solution with a 1-rarefaction, a zero-flux c-wave, and a 2-rarefaction. -/
theorem example_6_4 :
    let C := valveCouplingFunction 2 2 3 4
    let uL : ℝ × ℝ := (5 / 2, -4); let uR : ℝ × ℝ := (3, 3)
    velocity uL < 2 ∧ 0.8 < demandFlow 2 uL ∧ demandFlow 2 uL < 0.85 ∧ demandFlow 2 uL < 2 ∧
      C (uL, uR, 0) = C (uL, uR, 1) ∧
      ∀ h₀ ∈ valveModes,
        valveCouplingMode 2 2 4 uL h₀ = 0 ∧ valveCouplingFlow 2 2 3 4 uL h₀ = 0 ∧
        IsCoherentAt 2 C uL uR h₀ ∧ (C (uL, uR, h₀)).1.1 < 5 / 2 ∧
        (C (uL, uR, h₀)).1.2 = 0 ∧ (C (uL, uR, h₀)).2.1.2 = 0 ∧ (C (uL, uR, h₀)).2.1.1 < 3 := by
  intro C uL uR
  have ha : (0 : ℝ) < 2 := by norm_num
  have huL : uL ∈ stateDomain := mem_stateDomain_iff.mpr (by norm_num)
  have huR : uR ∈ stateDomain := mem_stateDomain_iff.mpr (by norm_num)
  have hvL : velocity uL < 2 := by rw [velocity_mk]; norm_num
  have hQ_eq : demandFlow 2 uL = 5 * Real.exp (-((9 : ℕ) / 5 : ℝ)) := by
    rw [demandFlow_of_lt hvL, subsonicDemand_def, velocity_mk,
      show (-4 : ℝ) / (5 / 2) / 2 = -(4 / 5 : ℝ) by norm_num,
      show (2 : ℝ) * (5 / 2) / Real.exp 1 * Real.exp (-(4 / 5 : ℝ)) =
        5 * (Real.exp (-(4 / 5 : ℝ)) / Real.exp 1) by ring, ← Real.exp_sub]; norm_num
  have ⟨hlo, hhi⟩ := exp_neg_fifths_bounds (m := 9) (a := 100 / 17) (b := 25 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hlo hhi
  have hQlo : 0.8 < demandFlow 2 uL := by rw [hQ_eq]; linarith
  have hQhi : demandFlow 2 uL < 0.85 := by rw [hQ_eq]; linarith
  have hQlt2 : demandFlow 2 uL < 2 := by linarith
  have hmode_all : ∀ h₀ : ℝ, valveCouplingMode 2 2 4 uL h₀ = 0 := fun h₀ ↦
    (valveCouplingMode_eq_zero_iff (by norm_num) uL h₀).mpr (Or.inl hQlt2)
  have hflow_all : ∀ h₀ : ℝ, valveCouplingFlow 2 2 3 4 uL h₀ = 0 := fun h₀ ↦ by
    rw [valveCouplingFlow_def, hmode_all h₀, zero_mul]
  have hC_eq : C (uL, uR, 0) = C (uL, uR, 1) := by
    dsimp [C]; rw [valveCouplingFunction_def, valveCouplingFunction_def,
      hmode_all 0, hmode_all 1, hflow_all 0, hflow_all 1]
  refine ⟨hvL, hQlo, hQhi, hQlt2, hC_eq, fun h₀ hh₀ ↦ ?_⟩
  have hcoh : IsCoherentAt 2 C uL uR h₀ :=
    (isCoherentAt_valve_iff ha (by norm_num) (by norm_num) (by norm_num) huL huR hh₀).mpr fun _ ↦
      (demandFlow_hatState_le_of_velocity_le ha huL hvL.le (maxFlowQ_pos ha huL).le).trans
        (by linarith)
  have hucm : (C (uL, uR, h₀)).1 = hatState 2 0 uL := by
    dsimp [C]; rw [valveCouplingFunction_def, hflow_all h₀, couplingLeftTrace_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h.1 hvL.not_gt]
  have hrhoM : (C (uL, uR, h₀)).1.1 < 5 / 2 := by
    rw [hucm, hatState_fst]; by_contra! hge
    have hle := (le_hatRho_iff_of_ge ha huL (maxFlowQ_pos ha huL).le
      (maxFlowRho_le_fst_of_vel_le ha huL hvL.le)).mp hge
    rw [forwardLaxCurve_eq_self huL] at hle; norm_num at hle
  have hucp : (C (uL, uR, h₀)).2.1 = checkState 2 0 uR := by
    dsimp [C]; rw [valveCouplingFunction_def, hflow_all h₀, couplingRightTrace_def,
      ite_eq_left_iff.mpr fun h ↦ absurd (sonicQ_pos ha huR).le h]
  have hrhoP : (C (uL, uR, h₀)).2.1.1 < 3 := by
    rw [hucp, checkState_fst]; exact checkRho_lt_fst_of_gt ha huR le_rfl (by norm_num)
  exact ⟨hmode_all h₀, hflow_all h₀, hcoh, hrhoM, by rw [hucm, hatState_snd],
    by rw [hucp, checkState_snd], hrhoP⟩

/-! ### Section 3: Incoherent Examples 6.5–6.7 (Subsection 6.3) -/

/-- Example 6.5 (`\label{ex:CHc1}`): $u_\ell = (9/50, 39/20) \in \mathsf{CH}_{\ell, 1}^\complement
(2, 4)$ and $u_r = (1, 1/2)$ lie in $\mathsf{CH}^\complement$ for both $h_o = 0$ and $h_o = 1$,
and $q_\ell = 39/20$ lies outside the valve flux range $\{0\} \cup [2, 3]$. -/
theorem example_6_5 :
    let C := valveCouplingFunction 2 2 3 4
    let uL : ℝ × ℝ := (9 / 50, 39 / 20); let uR : ℝ × ℝ := (1, 1 / 2)
    2 < velocity uL ∧ demandFlow 2 uL = 39 / 20 ∧ demandFlow 2 uL < 2 ∧
      (∀ h₀ ∈ valveModes, valveCouplingFlow 2 2 3 4 uL h₀ = 0) ∧
      uL ∈ incoherenceLeftOne 2 2 4 ∧
      (uL, uR, 0) ∈ incoherenceDomain 2 C ∧ (uL, uR, 1) ∈ incoherenceDomain 2 C ∧
      ∀ u ∈ stateDomain, ∀ h ∈ valveModes, uL.2 ≠ valveCouplingFlow 2 2 3 4 u h := by
  intro C uL uR
  have ha : (0 : ℝ) < 2 := by norm_num
  have huL : uL ∈ stateDomain := mem_stateDomain_iff.mpr (by norm_num)
  have huR : uR ∈ stateDomain := mem_stateDomain_iff.mpr (by norm_num)
  have hvL : 2 < velocity uL := by rw [velocity_mk]; norm_num
  have hQ : demandFlow 2 uL = 39 / 20 := demandFlow_of_ge hvL.le
  have hQlt2 : demandFlow 2 uL < 2 := by rw [hQ]; norm_num
  have hflow_all : ∀ h₀ ∈ valveModes, valveCouplingFlow 2 2 3 4 uL h₀ = 0 := fun h₀ _ ↦ by
    rw [valveCouplingFlow_def,
      (valveCouplingMode_eq_zero_iff (by norm_num) uL h₀).mpr (Or.inl hQlt2), zero_mul]
  have hbl : backwardLaxCurve 2 1 (uStarZeroPlus 2 4) uL.1 < uL.2 :=
    backwardLaxCurve_uStarZeroPlus_lt (c := 5.45) (by norm_num)
      (by dsimp [uL]; linarith [Real.exp_one_gt_d9]) (by norm_num)
      (by dsimp [uL]; linarith [Real.exp_one_gt_d9])
      (by dsimp [uL]; linarith [Real.exp_one_lt_d9])
  have hinc : ∀ h₀ ∈ valveModes, (uL, uR, h₀) ∈ incoherenceDomain 2 C := fun h₀ hh₀ ↦ by
    rw [incoherenceDomain_valve_eq ha (by norm_num) (by norm_num) (by norm_num)]
    exact ⟨mem_riemannDomain_iff.mpr ⟨huL, huR⟩, hh₀, hflow_all h₀ hh₀,
      (qStarPlus_lt_demandFlow_hatState_zero_iff ha (by norm_num) huL).2.1.mpr hbl⟩
  have hinc0 := hinc 0 (mem_valveModes_iff.mpr (Or.inl rfl))
  have hinc1 := hinc 1 (mem_valveModes_iff.mpr (Or.inr rfl))
  refine ⟨hvL, hQ, hQlt2, hflow_all, mem_incoherenceLeft_of_dom.2 hinc1, hinc0, hinc1,
    fun u _ h hh heq ↦ ?_⟩
  have hrange := valveCouplingFlow_mem_range (a := 2) (by norm_num : (2 : ℝ) ≤ 3)
    (by norm_num : (3 : ℝ) ≤ 4) u hh
  rw [← heq] at hrange
  simp only [uL, mem_union, mem_singleton_iff, mem_Icc] at hrange; norm_num at hrange

/-- Example 6.6 (`\label{ex:CHc2}`): $u_\ell = (3/4, 19/5) \in \mathsf{CH}_{\ell, 0}^\complement(4)
\setminus \mathsf{CH}_{\ell, 1}^\complement(2, 4)$ and $u_r = (1, 1/2)$ are incoherent at
$h_o = 0$ and coherent at $h_o = 1$. -/
theorem example_6_6 :
    let C := valveCouplingFunction 2 2 3 4
    let uL : ℝ × ℝ := (3 / 4, 19 / 5); let uR : ℝ × ℝ := (1, 1 / 2)
    2 < velocity uL ∧ demandFlow 2 uL = 19 / 5 ∧ demandFlow 2 uL ∈ Ioo 3 4 ∧
      uL ∈ incoherenceLeftZero 2 4 \ incoherenceLeftOne 2 2 4 ∧
      (uL, uR, 0) ∈ incoherenceDomain 2 C ∧ IsCoherentAt 2 C uL uR 1 := by
  intro C uL uR
  have ha : (0 : ℝ) < 2 := by norm_num
  have huL : uL ∈ stateDomain := mem_stateDomain_iff.mpr (by norm_num)
  have huR : uR ∈ stateDomain := mem_stateDomain_iff.mpr (by norm_num)
  have hvL : 2 < velocity uL := by rw [velocity_mk]; norm_num
  have hQ : demandFlow 2 uL = 19 / 5 := demandFlow_of_ge hvL.le
  have hIoo : demandFlow 2 uL ∈ Ioo 3 4 := by rw [hQ]; norm_num
  have hIcc : demandFlow 2 uL ∈ Icc 2 4 := ⟨by linarith [hIoo.1], hIoo.2.le⟩
  have hbl : backwardLaxCurve 2 1 (uStarZeroPlus 2 4) uL.1 < uL.2 :=
    backwardLaxCurve_uStarZeroPlus_lt (c := 2.69) (by norm_num)
      (by dsimp [uL]; linarith [Real.exp_one_gt_d9]) (by norm_num)
      (by dsimp [uL]; linarith [Real.exp_one_gt_d9])
      (by dsimp [uL]; linarith [Real.exp_one_lt_d9])
  have hinc0 : (uL, uR, 0) ∈ incoherenceDomain 2 C := by
    rw [incoherenceDomain_valve_eq ha (by norm_num) (by norm_num) (by norm_num)]
    refine ⟨mem_riemannDomain_iff.mpr ⟨huL, huR⟩, mem_valveModes_iff.mpr (Or.inl rfl), ?_,
      (qStarPlus_lt_demandFlow_hatState_zero_iff ha (by norm_num) huL).2.1.mpr hbl⟩
    rw [valveCouplingFlow_def, valveCouplingMode_def,
      ite_eq_left_iff.mpr fun h ↦ absurd hIcc h, zero_mul]
  have huL_not_one : uL ∉ incoherenceLeftOne 2 2 4 := by
    rw [mem_incoherenceLeftOne_iff]; intro h; norm_num [uL] at h
  have hcoh1 : IsCoherentAt 2 C uL uR 1 :=
    (isCoherentAt_valve_iff ha (by norm_num) (by norm_num) (by norm_num) huL huR
      (mem_valveModes_iff.mpr (Or.inr rfl))).mpr fun h0 ↦ by
      rw [valveCouplingFlow_def, valveCouplingMode_def,
        ite_eq_left_iff.mpr fun h ↦ absurd hIcc h, one_mul, hQ] at h0; norm_num at h0
  exact ⟨hvL, hQ, hIoo, ⟨mem_incoherenceLeft_of_dom.1 hinc0, huL_not_one⟩, hinc0, hcoh1⟩

/-- Example 6.7 (`\label{ex:CHc3}`): the same fluid states $u_\ell = (1/4, 5/2)$ and
$u_r = (2, 7/2)$ as Example 6.3 are incoherent when $h_o = 0$, contrasting with coherence at
$h_o = 1$. -/
theorem example_6_7 :
    let C := valveCouplingFunction 2 2 3 4
    let uL : ℝ × ℝ := (1 / 4, 5 / 2); let uR : ℝ × ℝ := (2, 7 / 2)
    (uL, uR, 0) ∈ incoherenceDomain 2 C ∧ IsCoherentAt 2 C uL uR 1 := by
  intro C uL uR; have hex3 := example_6_3
  refine ⟨?_, hex3.2.2.2.2.2.2.2.2.2⟩
  rw [incoherenceDomain_valve_eq_prod (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  exact Or.inl ⟨hex3.2.2.2.2.2.2.2.2.1.1, mem_stateDomain_iff.mpr (by norm_num), rfl⟩

/-! ### Section 4: Equilibrium, TV Scaling, Deviation Functional, and Regimes 6.8–6.11 -/

private lemma standardRiemannSolver_self' {a : ℝ} (ha : 0 < a) {u : ℝ × ℝ}
    (hu : u ∈ stateDomain) (ξ : ℝ) : standardRiemannSolver a u u ξ = u := by
  have hmid : laxIntersectionState a u u = u :=
    (laxIntersectionState_unique ha hu hu
      ((mem_forwardLaxGraph_iff _ _ _ _).mpr ⟨mem_stateDomain_iff.mp hu,
        (forwardLaxCurve_eq_self hu).symm⟩)
      ((mem_backwardLaxGraph_iff _ _ _ _).mpr ⟨mem_stateDomain_iff.mp hu,
        (backwardLaxCurve_eq_self hu).symm⟩)).symm
  rw [standardRiemannSolver_def]; dsimp only; rw [hmid, standardRiemannWave2_def]; split_ifs <;> rfl

/-- Equilibrium configuration for Subsection 6.4 (L2112): for $a = 2$, $q_* = 3$,
$q_*^- \le 3 \le q_*^+$, the quiescent state $u_o = (3, 0)$ with closed valve $h_o = 0$ is a
coherent fixed point of $C$ and yields $\mathcal{RS}_{\mathrm{c}}[u_o, u_o, 0](\xi) \equiv
(u_o, 0)$. -/
theorem equilibrium_configuration {qStarMinus qStarPlus : ℝ} (hq2 : 3 ≤ qStarPlus) :
    let C := valveCouplingFunction 2 qStarMinus 3 qStarPlus
    let u₀ : ℝ × ℝ := (3, 0)
    demandFlow 2 u₀ < 3 ∧ C (u₀, u₀, 0) = (u₀, u₀, 0) ∧
      (∀ ξ, valveCRiemannSolver 2 qStarMinus 3 qStarPlus u₀ u₀ 0 ξ = (u₀, 0)) ∧
      IsCoherentAt 2 C u₀ u₀ 0 := by
  intro C u₀
  have ha : (0 : ℝ) < 2 := by norm_num
  have hu₀ : u₀ ∈ stateDomain := mem_stateDomain_iff.mpr (by norm_num)
  have hh0 : (0 : ℝ) ∈ valveModes := mem_valveModes_iff.mpr (Or.inl rfl)
  have hQ_lt : demandFlow 2 u₀ < 3 := by
    have hv : velocity u₀ < 2 := by rw [velocity_mk]; norm_num
    rw [demandFlow_of_lt hv, subsonicDemand_def, velocity_mk]
    rw [zero_div, zero_div, Real.exp_zero, mul_one, div_lt_iff₀ (Real.exp_pos 1)]
    linarith [Real.exp_one_gt_d9]
  have hmode : valveCouplingMode 2 qStarMinus qStarPlus u₀ 0 = 0 := by
    rw [valveCouplingMode_def]; split_ifs with _ hgt <;> [rfl; linarith; rfl]
  have hfp : C (u₀, u₀, 0) = (u₀, u₀, 0) :=
    (valveCouplingFunction_fixedPoint_iff ha (by norm_num) hu₀ hu₀ hh0).mpr
      ⟨hmode.symm, by norm_num, rfl, by rw [velocity_mk]; norm_num⟩
  have hsolver : ∀ ξ, valveCRiemannSolver 2 qStarMinus 3 qStarPlus u₀ u₀ 0 ξ = (u₀, 0) := fun ξ ↦ by
    rw [valveCRiemannSolver_def]
    by_cases hξ : ξ < 0
    · rw [cRiemannSolver_of_lt hξ]
      change (standardRiemannSolver 2 u₀ (C (u₀, u₀, 0)).1 ξ, (C (u₀, u₀, 0)).2.2) = (u₀, 0)
      rw [hfp, standardRiemannSolver_self' ha hu₀]
    · rw [cRiemannSolver_of_nonneg (not_lt.mp hξ)]
      change (standardRiemannSolver 2 (C (u₀, u₀, 0)).2.1 u₀ ξ, (C (u₀, u₀, 0)).2.2) = (u₀, 0)
      rw [hfp, standardRiemannSolver_self' ha hu₀]
  have hcoh : IsCoherentAt 2 C u₀ u₀ 0 := by
    have hfp' : valveCouplingFunction 2 qStarMinus 3 qStarPlus (u₀, u₀, 0) = (u₀, u₀, 0) := hfp
    rw [isCoherentAt_iff_fixedPoint ha (isCouplingFunction_valveCouplingFunction ha (by norm_num))
      hu₀ hu₀ hh0, hfp']
    exact ⟨mem_riemannDomain_iff.mpr ⟨hu₀, hu₀⟩, hfp'⟩
  exact ⟨hQ_lt, hfp, hsolver, hcoh⟩

/-- When the lower hysteresis threshold equals the target flux ($q_*^- = q_* \le q_*^+$), the valve
coupling flow satisfies $q_{\mathrm{c}}^0 = q_* h_{\mathrm{c}}$. -/
theorem valveCouplingFlow_eq_mul_mode_of_eq {a qStar qStarPlus : ℝ} (hq_le : qStar ≤ qStarPlus)
    (u : ℝ × ℝ) {h : ℝ} (hh : h ∈ valveModes) :
    valveCouplingFlow a qStar qStar qStarPlus u h =
      qStar * valveCouplingMode a qStar qStarPlus u h := by
  rw [valveCouplingFlow_def]
  rcases mem_valveModes_iff.mp (valveCouplingMode_mem_valveModes a qStar qStarPlus u hh)
      with hm0 | hm1
  · rw [hm0, zero_mul, mul_zero]
  · have hge : qStar ≤ demandFlow a u := by
      by_contra! hlt
      linarith [(valveCouplingMode_eq_zero_iff hq_le u h).mpr (Or.inl hlt)]
    rw [hm1, one_mul, mul_one, min_eq_left hge]

/-- Total-variation scaling identity (Subsection 6.4, L2324):
$\mathrm{TV}_s(q_* h) = q_* \, \mathrm{TV}_s(h)$ for all $q_* \ge 0$. -/
theorem eVariationOn_const_mul {qStar : ℝ} (hq : 0 ≤ qStar) (h : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun t ↦ qStar * h t) s = ENNReal.ofReal qStar * eVariationOn h s := by
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · simp only [zero_mul, ENNReal.ofReal_zero]
    exact eVariationOn.constant_on (by rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩; rfl)
  · let K : ℝ≥0 := ⟨qStar, hq⟩; let Kinv : ℝ≥0 := ⟨qStar⁻¹, inv_nonneg.mpr hq⟩
    have hK_coe : (K : ℝ≥0∞) = ENNReal.ofReal qStar := (ENNReal.ofReal_eq_coe_nnreal hq).symm
    have hlip : LipschitzWith K (fun x : ℝ ↦ qStar * x) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hq_pos]; rfl
    have hlip_inv : LipschitzWith Kinv (fun x : ℝ ↦ qStar⁻¹ * x) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hq_pos)]; rfl
    have h1 : eVariationOn (fun t ↦ qStar * h t) s ≤ ENNReal.ofReal qStar * eVariationOn h s :=
      hK_coe ▸ (hlip.lipschitzOnWith (s := univ)).comp_eVariationOn_le (mapsTo_univ h s)
    have h2 : ENNReal.ofReal qStar * eVariationOn h s ≤ eVariationOn (fun t ↦ qStar * h t) s := by
      have hcomp : ((fun x : ℝ ↦ qStar⁻¹ * x) ∘ fun t ↦ qStar * h t) = h := by
        funext t; dsimp only [Function.comp_apply]; field_simp [hq_pos.ne']
      have hle_inv := (hlip_inv.lipschitzOnWith (s := univ)).comp_eVariationOn_le
        (mapsTo_univ (fun t ↦ qStar * h t) s)
      rw [hcomp] at hle_inv
      have hmul : (K : ℝ≥0∞) * eVariationOn h s ≤
          (K : ℝ≥0∞) * ((Kinv : ℝ≥0∞) * eVariationOn (fun t ↦ qStar * h t) s) := by gcongr
      have hKK : (K : ℝ≥0∞) * (Kinv : ℝ≥0∞) = 1 := by
        rw [← ENNReal.coe_mul]; exact_mod_cast Subtype.ext (mul_inv_cancel₀ hq_pos.ne')
      rw [← mul_assoc, hKK, one_mul, hK_coe] at hmul; exact hmul
    exact le_antisymm h1 h2

/-- Nonnegativity of the cumulative open-valve flux deviation functional $F(t) \ge 0$. -/
theorem fluxDeviationFunctional_nonneg (qStar : ℝ) (h qc0 : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hh : ∀ s ∈ Icc 0 t, 0 ≤ h s) : 0 ≤ fluxDeviationFunctional qStar h qc0 t := by
  rw [fluxDeviationFunctional_def]
  exact intervalIntegral.integral_nonneg ht fun s hs ↦ mul_nonneg (hh s hs) (abs_nonneg _)

/-- Vanishing of the deviation functional $F(t) = 0$ when $q_*^- = q_*$ so that
$q_{\mathrm{c}}^0(s) = q_* h(s)$ with $h(s) \in \{0, 1\}$ (Examples 6.8 and 6.9). -/
theorem fluxDeviationFunctional_eq_zero_of_no_lower_hysteresis (qStar : ℝ) {h qc0 : ℝ → ℝ}
    (t : ℝ) (hh : ∀ s, h s ∈ valveModes) (hqc : ∀ s, qc0 s = qStar * h s) :
    fluxDeviationFunctional qStar h qc0 t = 0 := by
  rw [fluxDeviationFunctional_def]
  have hzero : (fun s ↦ h s * |qStar - qc0 s|) = fun _ ↦ (0 : ℝ) := by
    funext s; rw [hqc s]
    rcases mem_valveModes_iff.mp (hh s) with h0 | h1
    · rw [h0, zero_mul]
    · rw [h1, mul_one, sub_self, abs_zero, mul_zero]
  rw [hzero, intervalIntegral.integral_zero]

private lemma intervalIntegrable_and_integral_piece {qStar a b c : ℝ} {h qc0 : ℝ → ℝ}
    (hab : a ≤ b) (hc : ∀ s ∈ Ico a b, h s * |qStar - qc0 s| = c) :
    IntervalIntegrable (fun s ↦ h s * |qStar - qc0 s|) volume a b ∧
      ∫ s in a..b, h s * |qStar - qc0 s| = (b - a) * c := by
  have hne_b : ∀ᵐ s ∂volume, s ≠ b := ae_iff.mpr (by simp)
  have hae : ∀ᵐ s ∂volume, s ∈ uIoc a b → h s * |qStar - qc0 s| = c := by
    filter_upwards [hne_b] with s hsb hs
    rw [uIoc_of_le hab] at hs; exact hc s ⟨hs.1.le, lt_of_le_of_ne hs.2 hsb⟩
  have hint : IntervalIntegrable (fun s ↦ h s * |qStar - qc0 s|) volume a b :=
    (intervalIntegrable_const (c := c)).congr_ae <| by
      filter_upwards [(ae_restrict_iff' measurableSet_uIoc).mpr hae] with s hs; exact hs.symm
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]
  exact ⟨hint, rfl⟩

/-- Exact Riemann-sum representation of $F(t^N)$ on a piecewise-constant time discretization
(Subsection 6.4, L2331). -/
theorem fluxDeviationFunctional_piecewise_eq_sum (qStar : ℝ) {tGrid : ℕ → ℝ} (h0 : tGrid 0 = 0)
    (hmono : StrictMono tGrid) {h qc0 : ℝ → ℝ} {hVal qcVal : ℕ → ℝ} (N : ℕ)
    (hconst : ∀ n < N, ∀ s ∈ Ico (tGrid n) (tGrid (n + 1)), h s = hVal n ∧ qc0 s = qcVal n) :
    fluxDeviationFunctional qStar h qc0 (tGrid N) =
      ∑ n ∈ Finset.range N, (tGrid (n + 1) - tGrid n) * (hVal n * |qStar - qcVal n|) := by
  rw [fluxDeviationFunctional_def]
  suffices hmain :
      IntervalIntegrable (fun s ↦ h s * |qStar - qc0 s|) volume (0 : ℝ) (tGrid N) ∧
        ∫ s in (0 : ℝ)..(tGrid N), h s * |qStar - qc0 s| =
          ∑ n ∈ Finset.range N, (tGrid (n + 1) - tGrid n) * (hVal n * |qStar - qcVal n|) from
    hmain.2
  induction N with
  | zero => rw [h0]; exact ⟨IntervalIntegrable.refl, by simp⟩
  | succ N ih =>
    obtain ⟨hint_prev, hval_prev⟩ := ih fun n hn s hs ↦ hconst n (Nat.lt_succ_of_lt hn) s hs
    have hpiece := intervalIntegrable_and_integral_piece (qStar := qStar) (h := h) (qc0 := qc0)
      (hmono (Nat.lt_succ_self N)).le fun s hs ↦ by
        obtain ⟨hh, hqc⟩ := hconst N (Nat.lt_succ_self N) s hs; rw [hh, hqc]
    refine ⟨hint_prev.trans hpiece.1, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_prev hpiece.1, hval_prev, hpiece.2,
      Finset.sum_range_succ]

/-- Opening-set characterization: starting from $h_o = 0$, the valve switches open iff
$\overline{Q}(u) > q_*^+$. -/
theorem valveCouplingMode_zero_eq_one_iff {a qStarMinus qStarPlus : ℝ} (u : ℝ × ℝ) :
    valveCouplingMode a qStarMinus qStarPlus u 0 = 1 ↔ qStarPlus < demandFlow a u := by
  rw [valveCouplingMode_def]; split_ifs with hIcc hgt
  · exact ⟨fun h ↦ by norm_num at h, fun h ↦ by linarith [hIcc.2]⟩
  · exact ⟨fun _ ↦ hgt, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h hgt⟩

/-- Closing-set characterization: starting from $h_o = 1$, the valve closes iff
$\overline{Q}(u) < q_*^-$. -/
theorem valveCouplingMode_one_eq_zero_iff {a qStarMinus qStarPlus : ℝ}
    (hq : qStarMinus ≤ qStarPlus) (u : ℝ × ℝ) :
    valveCouplingMode a qStarMinus qStarPlus u 1 = 0 ↔ demandFlow a u < qStarMinus := by
  rw [valveCouplingMode_eq_zero_iff hq]; simp

private lemma exists_state_with_demandFlow {q : ℝ} (hq : 0 < q) :
    ∃ u ∈ stateDomain, demandFlow 2 u = q := by
  refine ⟨(q / 2, q), mem_stateDomain_iff.mpr (by positivity), demandFlow_of_ge ?_⟩
  rw [velocity_mk]; exact (show q / (q / 2) = 2 by field_simp [hq.ne']).ge

/-- Threshold-regime comparison across Examples 6.8–6.11 (`\label{ex:nohis}`, `\label{ex:hissp}`,
`\label{ex:hisspsm}`, `\label{ex:hissm}`) for $a = 2$ and $q_* = 3$. -/
theorem examples_6_8_to_6_11_regime_comparison :
    let openSet : ℝ → ℝ → Set (ℝ × ℝ) :=
      fun qm qp ↦ {u ∈ stateDomain | valveCouplingMode 2 qm qp u 0 = 1}
    let closeSet : ℝ → ℝ → Set (ℝ × ℝ) :=
      fun qm qp ↦ {u ∈ stateDomain | valveCouplingMode 2 qm qp u 1 = 0}
    openSet 3 (7 / 2) ⊂ openSet 3 3 ∧ closeSet 3 (7 / 2) = closeSet 3 3 ∧
      openSet 2 (7 / 2) = openSet 3 (7 / 2) ∧ openSet 2 (7 / 2) ⊂ openSet 3 3 ∧
      closeSet 2 (7 / 2) ⊂ closeSet 3 3 ∧
      (∀ u ∈ stateDomain, ∀ h ∈ valveModes,
        valveCouplingMode 2 2 (7 / 2) u h = 1 →
          valveCouplingFlow 2 2 3 (7 / 2) u h ∈ Icc 2 3) ∧
      openSet 2 (7 / 2) ⊂ openSet 2 3 ∧ openSet 2 3 = openSet 3 3 ∧
      closeSet 2 3 = closeSet 2 (7 / 2) := by
  intro openSet closeSet
  have hopen_eq : ∀ qm qp, openSet qm qp = {u ∈ stateDomain | qp < demandFlow 2 u} :=
    fun qm qp ↦ by ext u; simp only [openSet, mem_sep_iff, valveCouplingMode_zero_eq_one_iff]
  have hclose_eq : ∀ qm qp, qm ≤ qp → closeSet qm qp = {u ∈ stateDomain | demandFlow 2 u < qm} :=
    fun qm qp hq ↦ by ext u; simp only [closeSet, mem_sep_iff, valveCouplingMode_one_eq_zero_iff hq]
  have hopen_sub : openSet 3 (7 / 2) ⊂ openSet 3 3 := by
    rw [hopen_eq, hopen_eq]
    refine ssubset_iff_subset_ne.mpr ⟨fun u hu ↦ ⟨hu.1, by linarith [hu.2]⟩, fun heq ↦ ?_⟩
    obtain ⟨u, hu, hQ⟩ := exists_state_with_demandFlow (by norm_num : (0 : ℝ) < 13 / 4)
    have hmem : u ∈ {u ∈ stateDomain | 3 < demandFlow 2 u} := ⟨hu, by rw [hQ]; norm_num⟩
    rw [← heq] at hmem; linarith [hmem.2]
  have hclose_sub : closeSet 2 (7 / 2) ⊂ closeSet 3 3 := by
    rw [hclose_eq 2 (7 / 2) (by norm_num), hclose_eq 3 3 le_rfl]
    refine ssubset_iff_subset_ne.mpr ⟨fun u hu ↦ ⟨hu.1, by linarith [hu.2]⟩, fun heq ↦ ?_⟩
    obtain ⟨u, hu, hQ⟩ := exists_state_with_demandFlow (by norm_num : (0 : ℝ) < 5 / 2)
    have hmem : u ∈ {u ∈ stateDomain | demandFlow 2 u < 3} := ⟨hu, by rw [hQ]; norm_num⟩
    rw [← heq] at hmem; linarith [hmem.2]
  have hopen_hisspsm : openSet 2 (7 / 2) = openSet 3 (7 / 2) := by rw [hopen_eq, hopen_eq]
  have hopen_hissm : openSet 2 3 = openSet 3 3 := by rw [hopen_eq, hopen_eq]
  refine ⟨hopen_sub, by rw [hclose_eq 3 (7 / 2) (by norm_num), hclose_eq 3 3 le_rfl],
    hopen_hisspsm, hopen_hisspsm ▸ hopen_sub, hclose_sub, fun u _ h _ hm ↦ ?_,
    hopen_hisspsm ▸ hopen_hissm ▸ hopen_sub, hopen_hissm,
    by rw [hclose_eq 2 3 (by norm_num), hclose_eq 2 (7 / 2) (by norm_num)]⟩
  have hge : 2 ≤ demandFlow 2 u := by
    by_contra! hlt
    linarith [(valveCouplingMode_eq_zero_iff (by norm_num : (2 : ℝ) ≤ 7 / 2) u h).mpr (Or.inl hlt)]
  rw [valveCouplingFlow_def, hm, one_mul]
  exact ⟨le_min (by norm_num) hge, min_le_left _ _⟩

end Papers.arxiv_2610_18242

end
