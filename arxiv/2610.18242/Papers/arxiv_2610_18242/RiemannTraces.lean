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

public import Papers.arxiv_2610_18242.DemandFunction
public import Papers.arxiv_2610_18242.ValveDefs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Standard Riemann Solver Traces, Boundary Loci, and Demand Bounds
Wave structure, right-continuity, BV, side traces, and $\xi = 0$ Rankine-Hugoniot trace
conservation for $\mathcal{RS}_{\mathrm{s}}$; boundary loci $\Gamma^\pm$ (Props. 2.5–2.6,
Erratum 1); demand bound/attainment (Prop. 2.8, Rem. 2.9, `\eqref{e:Periphery}`); and coupling
traces (Rem. 3.4), under standard Lean axioms (`arXiv:2610.18242v1`, Secs. 2.3, 3.2). -/

public section
noncomputable section
namespace Papers.arxiv_2610_18242
open Set Filter Topology

/-! ### Section 1: Rarefaction Fan States and Shock Speed Identities -/

private lemma sd_pos {u : ℝ × ℝ} (h : u ∈ stateDomain) : 0 < u.1 := mem_stateDomain_iff.mp h
private lemma fl_eq {a : ℝ} {u₀ u : ℝ × ℝ} (h : u ∈ forwardLaxGraph a 1 u₀) :
    u.2 = forwardLaxCurve a 1 u₀ u.1 := ((mem_forwardLaxGraph_iff _ _ _ _).mp h).2
private lemma mid_fl {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ} (hL : uL ∈ stateDomain)
    (hR : uR ∈ stateDomain) : laxIntersectionState a uL uR ∈ forwardLaxGraph a 1 uL :=
  laxIntersectionState_mem_forwardLaxGraph ha hL hR
private lemma mid_bl {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ} (hL : uL ∈ stateDomain)
    (hR : uR ∈ stateDomain) : laxIntersectionState a uL uR ∈ backwardLaxGraph a 2 uR :=
  laxIntersectionState_mem_backwardLaxGraph ha hL hR
private lemma mid_sd {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ} (hL : uL ∈ stateDomain)
    (hR : uR ∈ stateDomain) : laxIntersectionState a uL uR ∈ stateDomain :=
  laxIntersectionState_mem_stateDomain ha hL hR
private lemma self_mem_fl {a : ℝ} {u : ℝ × ℝ} (h : u ∈ stateDomain) : u ∈ forwardLaxGraph a 1 u :=
  (mem_forwardLaxGraph_iff _ _ _ _).mpr ⟨sd_pos h, (forwardLaxCurve_eq_self h).symm⟩
private lemma self_mem_bl {a : ℝ} {u : ℝ × ℝ} (h : u ∈ stateDomain) : u ∈ backwardLaxGraph a 2 u :=
  (mem_backwardLaxGraph_iff _ _ _ _).mpr ⟨sd_pos h, (backwardLaxCurve_eq_self h).symm⟩
private lemma mid_eq_right {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ} (hL : uL ∈ stateDomain)
    (hR : uR ∈ stateDomain) (h : uR ∈ forwardLaxGraph a 1 uL) :
    laxIntersectionState a uL uR = uR :=
  (laxIntersectionState_unique ha hL hR h (self_mem_bl hR)).symm
/-- Strict positivity of the density along a 1-rarefaction fan for `uL ∈ stateDomain`. -/
theorem rarefactionFan1Rho_pos {a : ℝ} {uL : ℝ × ℝ} (huL : uL ∈ stateDomain) (ξ : ℝ) :
    0 < rarefactionFan1Rho a uL ξ :=
  rarefactionFan1Rho_def a uL ξ ▸ mul_pos (sd_pos huL) (Real.exp_pos _)
/-- Every state along a 1-rarefaction fan from `uL ∈ stateDomain` belongs to `stateDomain`. -/
theorem rarefactionFan1State_mem_stateDomain {a : ℝ} {uL : ℝ × ℝ} (huL : uL ∈ stateDomain)
    (ξ : ℝ) : rarefactionFan1State a uL ξ ∈ stateDomain :=
  mem_stateDomain_iff.mpr (rarefactionFan1State_def a uL ξ ▸ rarefactionFan1Rho_pos huL ξ)
/-- Strict positivity of the density along a 2-rarefaction fan for `uR ∈ stateDomain`. -/
theorem rarefactionFan2Rho_pos {a : ℝ} {uR : ℝ × ℝ} (huR : uR ∈ stateDomain) (ξ : ℝ) :
    0 < rarefactionFan2Rho a uR ξ :=
  rarefactionFan2Rho_def a uR ξ ▸ mul_pos (sd_pos huR) (Real.exp_pos _)
/-- Every state along a 2-rarefaction fan at `uR ∈ stateDomain` belongs to `stateDomain`. -/
theorem rarefactionFan2State_mem_stateDomain {a : ℝ} {uR : ℝ × ℝ} (huR : uR ∈ stateDomain)
    (ξ : ℝ) : rarefactionFan2State a uR ξ ∈ stateDomain :=
  mem_stateDomain_iff.mpr (rarefactionFan2State_def a uR ξ ▸ rarefactionFan2Rho_pos huR ξ)
private lemma vel_rf1 {a : ℝ} {uL : ℝ × ℝ} (huL : uL ∈ stateDomain) (ξ : ℝ) :
    velocity (rarefactionFan1State a uL ξ) = ξ + a := by
  rw [velocity_def, rarefactionFan1State_def, mul_div_cancel_right₀ _
    (rarefactionFan1Rho_pos huL ξ).ne']
private lemma vel_rf2 {a : ℝ} {uR : ℝ × ℝ} (huR : uR ∈ stateDomain) (ξ : ℝ) :
    velocity (rarefactionFan2State a uR ξ) = ξ - a := by
  rw [velocity_def, rarefactionFan2State_def, mul_div_cancel_right₀ _
    (rarefactionFan2Rho_pos huR ξ).ne']
/-- Left endpoint identity along a 1-rarefaction fan at $\xi = \lambda_1(u_\ell)$. -/
theorem rarefactionFan1State_charSpeed_left (a : ℝ) {uL : ℝ × ℝ} (huL : uL ∈ stateDomain) :
    rarefactionFan1State a uL (charSpeed a 1 uL) = uL := by
  rw [rarefactionFan1State_def, rarefactionFan1Rho_def, charSpeed_one, sub_self, zero_div,
    Real.exp_zero, mul_one, sub_add_cancel, velocity_def, div_mul_cancel₀ _ (sd_pos huL).ne']
/-- Right endpoint identity along a 2-rarefaction fan at $\xi = \lambda_2(u_r)$. -/
theorem rarefactionFan2State_charSpeed_right (a : ℝ) {uR : ℝ × ℝ} (huR : uR ∈ stateDomain) :
    rarefactionFan2State a uR (charSpeed a 2 uR) = uR := by
  rw [rarefactionFan2State_def, rarefactionFan2Rho_def, charSpeed_two, add_sub_cancel_left,
    sub_self, zero_div, Real.exp_zero, mul_one, add_sub_cancel_right, velocity_def,
    div_mul_cancel₀ _ (sd_pos huR).ne']
/-- A 1-rarefaction fan from `uL ∈ stateDomain` lies on `rarefactionGraph a 1 uL`. -/
theorem rarefactionFan1State_mem_rarefactionGraph {a : ℝ} (ha : 0 < a) {uL : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (ξ : ℝ) : rarefactionFan1State a uL ξ ∈ rarefactionGraph a 1 uL := by
  rw [mem_rarefactionGraph_iff, rarefactionFan1State_def]; refine ⟨rarefactionFan1Rho_pos huL ξ, ?_⟩
  rw [rarefactionCurve_def, rarefactionFan1Rho_def, pow_one,
    mul_div_cancel_left₀ _ (sd_pos huL).ne', Real.log_exp]; field_simp [ha.ne']; ring
/-- A 2-rarefaction fan terminating at `uR ∈ stateDomain` lies on `rarefactionGraph a 2 uR`. -/
theorem rarefactionFan2State_mem_rarefactionGraph {a : ℝ} (ha : 0 < a) {uR : ℝ × ℝ}
    (huR : uR ∈ stateDomain) (ξ : ℝ) : rarefactionFan2State a uR ξ ∈ rarefactionGraph a 2 uR := by
  rw [mem_rarefactionGraph_iff, rarefactionFan2State_def]; refine ⟨rarefactionFan2Rho_pos huR ξ, ?_⟩
  rw [rarefactionCurve_def, rarefactionFan2Rho_def, neg_one_sq, one_mul,
    mul_div_cancel_left₀ _ (sd_pos huR).ne', Real.log_exp]; field_simp [ha.ne']; ring
/-- For `u ∈ forwardLaxGraph a 1 uL` with `u.1 ≤ uL.1`, the 1-fan recovers `u` at `λ₁(u)`. -/
theorem rarefactionFan1State_charSpeed_of_mem {a : ℝ} (ha : 0 < a) {uL u : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (hu : u ∈ forwardLaxGraph a 1 uL) (hle : u.1 ≤ uL.1) :
    rarefactionFan1State a uL (charSpeed a 1 u) = u := by
  rw [mem_forwardLaxGraph_iff, forwardLaxCurve_one, ite_eq_left hle, rarefactionCurve_def,
    pow_one] at hu
  have hρ : rarefactionFan1Rho a uL (charSpeed a 1 u) = u.1 := by
    rw [rarefactionFan1Rho_def, charSpeed_one, velocity_def u, hu.2, mul_div_cancel_right₀ _
      hu.1.ne', show (velocity uL - a - (velocity uL + -1 * a * Real.log (u.1 / uL.1) - a)) / a =
      Real.log (u.1 / uL.1) by field_simp [ha.ne']; ring,
      Real.exp_log (div_pos hu.1 (sd_pos huL)), mul_div_cancel₀ _ (sd_pos huL).ne']
  rw [rarefactionFan1State_def, hρ, charSpeed_one, sub_add_cancel, velocity_def,
    div_mul_cancel₀ _ hu.1.ne']
/-- Right endpoint recovery of `laxIntersectionState a uL uR` along the 1-fan. -/
theorem rarefactionFan1State_charSpeed_mid {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain)
    (hle : (laxIntersectionState a uL uR).1 ≤ uL.1) :
    rarefactionFan1State a uL (charSpeed a 1 (laxIntersectionState a uL uR)) =
      laxIntersectionState a uL uR :=
  rarefactionFan1State_charSpeed_of_mem ha huL (mid_fl ha huL huR) hle
/-- For `u ∈ backwardLaxGraph a 2 uR` with `u.1 ≤ uR.1`, the 2-fan recovers `u` at `λ₂(u)`. -/
theorem rarefactionFan2State_charSpeed_of_mem {a : ℝ} (ha : 0 < a) {uR u : ℝ × ℝ}
    (huR : uR ∈ stateDomain) (hu : u ∈ backwardLaxGraph a 2 uR) (hle : u.1 ≤ uR.1) :
    rarefactionFan2State a uR (charSpeed a 2 u) = u := by
  rw [mem_backwardLaxGraph_iff, backwardLaxCurve_two, ite_eq_left hle, rarefactionCurve_def,
    neg_one_sq, one_mul] at hu
  have hρ : rarefactionFan2Rho a uR (charSpeed a 2 u) = u.1 := by
    rw [rarefactionFan2Rho_def, charSpeed_two, velocity_def u, hu.2, mul_div_cancel_right₀ _
      hu.1.ne', show (velocity uR + a * Real.log (u.1 / uR.1) + a - velocity uR - a) / a =
      Real.log (u.1 / uR.1) by field_simp [ha.ne']; ring,
      Real.exp_log (div_pos hu.1 (sd_pos huR)), mul_div_cancel₀ _ (sd_pos huR).ne']
  rw [rarefactionFan2State_def, hρ, charSpeed_two, add_sub_cancel_right, velocity_def,
    div_mul_cancel₀ _ hu.1.ne']
/-- Left endpoint recovery of `laxIntersectionState a uL uR` along the 2-fan. -/
theorem rarefactionFan2State_charSpeed_mid {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain)
    (hle : (laxIntersectionState a uL uR).1 ≤ uR.1) :
    rarefactionFan2State a uR (charSpeed a 2 (laxIntersectionState a uL uR)) =
      laxIntersectionState a uL uR :=
  rarefactionFan2State_charSpeed_of_mem ha huR (mid_bl ha huL huR) hle
/-- Symmetry of the 2-shock graph and speed between `u ∈ backwardLaxGraph a 2 uR` and `uR`. -/
theorem shockSpeed_two_symm {a : ℝ} {uR u : ℝ × ℝ} (huR : uR ∈ stateDomain)
    (hu : u ∈ backwardLaxGraph a 2 uR) (hlt : uR.1 < u.1) :
    uR ∈ shockGraph a 2 u ∧ shockSpeed a 2 u uR.1 = shockSpeed a 2 uR u.1 := by
  rw [mem_backwardLaxGraph_iff, backwardLaxCurve_two, ite_eq_right hlt.not_ge, shockCurve_def,
    neg_one_sq, one_mul] at hu
  have hv : velocity u = velocity uR + a * (Real.sqrt (u.1 / uR.1) - Real.sqrt (uR.1 / u.1)) := by
    rw [velocity_def, hu.2, mul_div_cancel_right₀ _ hu.1.ne']
  refine ⟨(mem_shockGraph_iff _ _ _ _).mpr ⟨sd_pos huR, ?_⟩, ?_⟩
  · rw [shockCurve_def, neg_one_sq, one_mul, hv]; ring_nf
    rw [velocity_def, div_mul_cancel₀ _ (sd_pos huR).ne']
  · rw [shockSpeed_def, shockSpeed_def, neg_one_sq, one_mul, hv]; ring
private lemma wave1_speeds_of_mem {a : ℝ} (ha : 0 < a) {uL u : ℝ × ℝ} (huL : uL ∈ stateDomain)
    (hu : u ∈ forwardLaxGraph a 1 uL) : (u.1 ≤ uL.1 → charSpeed a 1 uL ≤ charSpeed a 1 u ∧
      (u.1 < uL.1 ↔ charSpeed a 1 uL < charSpeed a 1 u)) ∧ (uL.1 < u.1 → charSpeed a 1 u <
      shockSpeed a 1 uL u.1 ∧ shockSpeed a 1 uL u.1 < charSpeed a 1 uL ∧
      shockSpeed a 1 uL u.1 < velocity u) := by
  refine ⟨fun hle ↦ ?_, fun hlt ↦ ?_⟩
  · rw [mem_forwardLaxGraph_iff, forwardLaxCurve_one, ite_eq_left hle, rarefactionCurve_def,
      pow_one] at hu
    have hv : charSpeed a 1 u = charSpeed a 1 uL - a * Real.log (u.1 / uL.1) := by
      rw [charSpeed_one, charSpeed_one, velocity_def, hu.2, mul_div_cancel_right₀ _ hu.1.ne']; ring
    have hpos := div_pos hu.1 (sd_pos huL)
    have hlog := Real.log_nonpos hpos.le ((div_le_one (sd_pos huL)).mpr hle)
    refine ⟨by rw [hv]; linarith [mul_nonpos_of_nonneg_of_nonpos ha.le hlog], ?_⟩
    rw [hv, lt_sub_iff_add_lt, add_lt_iff_neg_left, mul_neg_iff, Real.log_neg_iff hpos,
      div_lt_one (sd_pos huL)]
    exact ⟨fun h ↦ Or.inl ⟨ha, h⟩, fun h ↦ h.elim (·.2) fun x ↦ absurd ha x.1.not_gt⟩
  · rw [mem_forwardLaxGraph_iff, forwardLaxCurve_one, ite_eq_right hlt.not_ge, shockCurve_def,
      pow_one] at hu
    have hr2p := Real.sqrt_pos.mpr (div_pos (sd_pos huL) hu.1)
    have hr2 := Real.sqrt_one ▸
      Real.sqrt_lt_sqrt (div_pos (sd_pos huL) hu.1).le ((div_lt_one hu.1).mpr hlt)
    have hr1 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one ((one_lt_div (sd_pos huL)).mpr hlt)
    rw [shockSpeed_def, pow_one, charSpeed_one, charSpeed_one, velocity_def u, hu.2,
      mul_div_cancel_right₀ _ hu.1.ne']; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
private lemma wave2_speeds_of_mem {a : ℝ} (ha : 0 < a) {uR u : ℝ × ℝ} (huR : uR ∈ stateDomain)
    (hu : u ∈ backwardLaxGraph a 2 uR) : (u.1 ≤ uR.1 → charSpeed a 2 u ≤ charSpeed a 2 uR ∧
      (u.1 < uR.1 ↔ charSpeed a 2 u < charSpeed a 2 uR)) ∧ (uR.1 < u.1 → charSpeed a 2 uR <
      shockSpeed a 2 u uR.1 ∧ shockSpeed a 2 u uR.1 < charSpeed a 2 u ∧
      velocity u < shockSpeed a 2 u uR.1) := by
  refine ⟨fun hle ↦ ?_, fun hlt ↦ ?_⟩
  · rw [mem_backwardLaxGraph_iff, backwardLaxCurve_two, ite_eq_left hle, rarefactionCurve_def,
      neg_one_sq, one_mul] at hu
    have hv : charSpeed a 2 u = charSpeed a 2 uR + a * Real.log (u.1 / uR.1) := by
      rw [charSpeed_two, charSpeed_two, velocity_def, hu.2, mul_div_cancel_right₀ _ hu.1.ne']; ring
    have hpos := div_pos hu.1 (sd_pos huR)
    have hlog := Real.log_nonpos hpos.le ((div_le_one (sd_pos huR)).mpr hle)
    refine ⟨by rw [hv]; linarith [mul_nonpos_of_nonneg_of_nonpos ha.le hlog], ?_⟩
    rw [hv, add_lt_iff_neg_left, mul_neg_iff, Real.log_neg_iff hpos, div_lt_one (sd_pos huR)]
    exact ⟨fun h ↦ Or.inl ⟨ha, h⟩, fun h ↦ h.elim (·.2) fun x ↦ absurd ha x.1.not_gt⟩
  · rw [mem_backwardLaxGraph_iff, backwardLaxCurve_two, ite_eq_right hlt.not_ge, shockCurve_def,
      neg_one_sq, one_mul] at hu
    have hr2p := Real.sqrt_pos.mpr (div_pos (sd_pos huR) hu.1)
    have hr2 := Real.sqrt_one ▸
      Real.sqrt_lt_sqrt (div_pos (sd_pos huR) hu.1).le ((div_lt_one hu.1).mpr hlt)
    have hr1 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one ((one_lt_div (sd_pos huR)).mpr hlt)
    rw [shockSpeed_def, neg_one_sq, one_mul, charSpeed_two, charSpeed_two, velocity_def u, hu.2,
      mul_div_cancel_right₀ _ hu.1.ne']; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
/-- Lax 1-wave characteristic and shock speed separation between `uL` and `uMid`. -/
theorem laxWave1_speed_sep {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ} (huL : uL ∈ stateDomain)
    (huR : uR ∈ stateDomain) : let uMid := laxIntersectionState a uL uR
    (uMid.1 ≤ uL.1 → charSpeed a 1 uL ≤ charSpeed a 1 uMid ∧
      (uMid.1 < uL.1 ↔ charSpeed a 1 uL < charSpeed a 1 uMid)) ∧
    (uL.1 < uMid.1 → charSpeed a 1 uMid < shockSpeed a 1 uL uMid.1 ∧
      shockSpeed a 1 uL uMid.1 < charSpeed a 1 uL) :=
  let h := wave1_speeds_of_mem ha huL (mid_fl ha huL huR); ⟨h.1, fun t ↦ ⟨(h.2 t).1, (h.2 t).2.1⟩⟩
/-- Lax 2-wave characteristic and shock speed separation between `uMid` and `uR`. -/
theorem laxWave2_speed_sep {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ} (huL : uL ∈ stateDomain)
    (huR : uR ∈ stateDomain) : let uMid := laxIntersectionState a uL uR
    (uMid.1 ≤ uR.1 → charSpeed a 2 uMid ≤ charSpeed a 2 uR ∧
      (uMid.1 < uR.1 ↔ charSpeed a 2 uMid < charSpeed a 2 uR)) ∧
    (uR.1 < uMid.1 → charSpeed a 2 uR < shockSpeed a 2 uMid uR.1 ∧
      shockSpeed a 2 uMid uR.1 < charSpeed a 2 uMid) :=
  let h := wave2_speeds_of_mem ha huR (mid_bl ha huL huR); ⟨h.1, fun t ↦ ⟨(h.2 t).1, (h.2 t).2.1⟩⟩
/-- Separation between the 1-wave end and 2-wave start at `laxIntersectionState a uL uR`. -/
theorem charSpeed_one_mid_lt_wave2_start {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (_huL : uL ∈ stateDomain) (_huR : uR ∈ stateDomain) : let uMid := laxIntersectionState a uL uR
    charSpeed a 1 uMid < charSpeed a 2 uMid ∧
      (uR.1 < uMid.1 → charSpeed a 1 uMid < shockSpeed a 2 uMid uR.1) := by
  set m := laxIntersectionState a uL uR; refine ⟨charSpeed_one_lt_charSpeed_two ha m, fun _ ↦ ?_⟩
  rw [charSpeed_one, shockSpeed_def, neg_one_sq, one_mul]
  linarith [mul_nonneg ha.le (Real.sqrt_nonneg (uR.1 / m.1))]
private def wave1End (a : ℝ) (uL m : ℝ × ℝ) : ℝ :=
  if m.1 ≤ uL.1 then charSpeed a 1 m else shockSpeed a 1 uL m.1
private def wave2Start (a : ℝ) (m uR : ℝ × ℝ) : ℝ :=
  if m.1 ≤ uR.1 then charSpeed a 2 m else shockSpeed a 2 m uR.1
private def riemannWave1 (a : ℝ) (uL m : ℝ × ℝ) (ξ : ℝ) : ℝ × ℝ :=
  if m.1 ≤ uL.1 then if ξ < charSpeed a 1 uL then uL
    else if ξ < charSpeed a 1 m then rarefactionFan1State a uL ξ else m
  else if ξ < shockSpeed a 1 uL m.1 then uL else m
private lemma wave1End_lt_wave2Start {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain) :
    wave1End a uL (laxIntersectionState a uL uR) < velocity (laxIntersectionState a uL uR) ∧
      velocity (laxIntersectionState a uL uR) < wave2Start a (laxIntersectionState a uL uR) uR := by
  refine ⟨?_, ?_⟩
  · dsimp [wave1End]; split_ifs with h; { rw [charSpeed_one]; linarith }
    exact ((wave1_speeds_of_mem ha huL (mid_fl ha huL huR)).2 (not_le.mp h)).2.2
  · dsimp [wave2Start]; split_ifs with h; { rw [charSpeed_two]; linarith }
    exact ((wave2_speeds_of_mem ha huR (mid_bl ha huL huR)).2 (not_le.mp h)).2.2

/-! ### Section 2: Solver Simplification, Regularity, BV, and Side Traces -/

/-- For $\xi$ below the 2-wave start speed, `standardRiemannSolver` reduces to its 1-wave. -/
theorem standardRiemannSolver_of_lt_wave2Start {a : ℝ} (_ha : 0 < a) {uL uR : ℝ × ℝ}
    (_huL : uL ∈ stateDomain) (_huR : uR ∈ stateDomain) {ξ : ℝ}
    (hξ : ξ < if (laxIntersectionState a uL uR).1 ≤ uR.1 then
      charSpeed a 2 (laxIntersectionState a uL uR)
    else shockSpeed a 2 (laxIntersectionState a uL uR) uR.1) :
    standardRiemannSolver a uL uR ξ = let uMid := laxIntersectionState a uL uR
      if uMid.1 ≤ uL.1 then if ξ < charSpeed a 1 uL then uL
        else if ξ < charSpeed a 1 uMid then rarefactionFan1State a uL ξ else uMid
      else if ξ < shockSpeed a 1 uL uMid.1 then uL else uMid := by
  rw [standardRiemannSolver_def]; dsimp only; rw [standardRiemannWave2_def]
  by_cases h : (laxIntersectionState a uL uR).1 ≤ uR.1 <;>
    (simp only [h, ↓reduceIte] at hξ ⊢; rw [ite_eq_left hξ])
/-- Beyond the 1-wave end speed, `standardRiemannSolver` reduces to `standardRiemannWave2`. -/
theorem standardRiemannSolver_eq_wave2 {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain) {ξ : ℝ}
    (h1 : (if (laxIntersectionState a uL uR).1 ≤ uL.1 then
        charSpeed a 1 (laxIntersectionState a uL uR)
      else shockSpeed a 1 uL (laxIntersectionState a uL uR).1) ≤ ξ) :
    standardRiemannSolver a uL uR ξ =
      standardRiemannWave2 a (laxIntersectionState a uL uR) uR ξ := by
  rw [standardRiemannSolver_def]; dsimp only
  by_cases h : (laxIntersectionState a uL uR).1 ≤ uL.1 <;> simp only [h, ↓reduceIte] at h1 ⊢
  · rw [ite_eq_right (not_lt.mpr (((laxWave1_speed_sep ha huL huR).1 h).1.trans h1)),
      ite_eq_right (not_lt.mpr h1)]
  · exact ite_eq_right (not_lt.mpr h1)
/-- On the intermediate band, `standardRiemannSolver` equals `laxIntersectionState a uL uR`. -/
theorem standardRiemannSolver_eq_laxIntersectionState {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain) {ξ : ℝ}
    (h1 : (if (laxIntersectionState a uL uR).1 ≤ uL.1 then
        charSpeed a 1 (laxIntersectionState a uL uR)
      else shockSpeed a 1 uL (laxIntersectionState a uL uR).1) ≤ ξ)
    (h2 : ξ < if (laxIntersectionState a uL uR).1 ≤ uR.1 then
        charSpeed a 2 (laxIntersectionState a uL uR)
      else shockSpeed a 2 (laxIntersectionState a uL uR) uR.1) :
    standardRiemannSolver a uL uR ξ = laxIntersectionState a uL uR := by
  rw [standardRiemannSolver_eq_wave2 ha huL huR h1, standardRiemannWave2_def]
  by_cases h : (laxIntersectionState a uL uR).1 ≤ uR.1 <;>
    (simp only [h, ↓reduceIte] at h2 ⊢; exact ite_eq_left h2)
/-- Far to the left of all 1-wave speeds, `standardRiemannSolver` equals `uL`. -/
theorem standardRiemannSolver_eq_uL_of_lt {a : ℝ} {uL uR : ℝ × ℝ} {ξ : ℝ}
    (hξ : ξ < min (charSpeed a 1 uL) (shockSpeed a 1 uL (laxIntersectionState a uL uR).1)) :
    standardRiemannSolver a uL uR ξ = uL := by
  rw [standardRiemannSolver_def]; dsimp only; rw [ite_eq_left (hξ.trans_le (min_le_left _ _)),
    ite_eq_left (hξ.trans_le (min_le_right _ _)), ite_self]
/-- Far to the right of all 2-wave speeds, `standardRiemannSolver` equals `uR`. -/
theorem standardRiemannSolver_eq_uR_of_ge {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain) {ξ : ℝ}
    (hξ : max (charSpeed a 2 uR) (shockSpeed a 2 (laxIntersectionState a uL uR) uR.1) ≤ ξ) :
    standardRiemannSolver a uL uR ξ = uR := by
  set m := laxIntersectionState a uL uR; have h12 := wave1End_lt_wave2Start ha huL huR
  have hlt := h12.1.trans h12.2; have h1 : wave1End a uL m ≤ ξ := by
    dsimp [wave2Start] at hlt; split_ifs at hlt with h
    · exact hlt.le.trans (((laxWave2_speed_sep ha huL huR).1 h).1.trans
        ((le_max_left _ _).trans hξ))
    · exact hlt.le.trans ((le_max_right _ _).trans hξ)
  rw [standardRiemannSolver_eq_wave2 ha huL huR h1, standardRiemannWave2_def]
  by_cases h : m.1 ≤ uR.1
  · have h2a := (le_max_left _ _).trans hξ
    rw [ite_eq_left h,
      ite_eq_right (not_lt.mpr (((laxWave2_speed_sep ha huL huR).1 h).1.trans h2a)),
      ite_eq_right (not_lt.mpr h2a)]
  · rw [ite_eq_right h, ite_eq_right (not_lt.mpr ((le_max_right _ _).trans hξ))]
/-- Every value of `standardRiemannSolver a uL uR` lies in `stateDomain`. -/
theorem standardRiemannSolver_mem_stateDomain {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain) (ξ : ℝ) :
    standardRiemannSolver a uL uR ξ ∈ stateDomain := by
  rw [standardRiemannSolver_def]; dsimp only; simp only [standardRiemannWave2_def]
  split_ifs <;> first
    | exact huL | exact huR | exact mid_sd ha huL huR
    | exact rarefactionFan1State_mem_stateDomain huL ξ
    | exact rarefactionFan2State_mem_stateDomain huR ξ
/-- Outside a bounded interval `[-M, M]`, `standardRiemannSolver` equals `uL` or `uR`. -/
theorem exists_bound_standardRiemannSolver_const {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain) :
    ∃ M > 0, (∀ ξ < -M, standardRiemannSolver a uL uR ξ = uL) ∧
      (∀ ξ ≥ M, standardRiemannSolver a uL uR ξ = uR) := by
  let a₁ := min (charSpeed a 1 uL) (shockSpeed a 1 uL (laxIntersectionState a uL uR).1)
  let a₂ := max (charSpeed a 2 uR) (shockSpeed a 2 (laxIntersectionState a uL uR) uR.1)
  refine ⟨max |a₁| |a₂| + 1, by positivity, fun _ _ ↦ standardRiemannSolver_eq_uL_of_lt (by
    linarith [neg_abs_le a₁, le_max_left |a₁| |a₂|]), fun _ _ ↦ standardRiemannSolver_eq_uR_of_ge
    ha huL huR (by linarith [le_abs_self a₂, le_max_right |a₁| |a₂|])⟩
private lemma raref_threePiece_reg {a ρ₀ s b k c d : ℝ} (hle : c ≤ d) :
    let g : ℝ → ℝ × ℝ := fun x ↦
      (ρ₀ * Real.exp ((s * x + b) / a), (x + k) * (ρ₀ * Real.exp ((s * x + b) / a)))
    Continuous (fun x ↦ if x < c then g c else if x < d then g x else g d) ∧
      BoundedVariationOn (fun x ↦ if x < c then g c else if x < d then g x else g d) univ := by
  let r x := ρ₀ * Real.exp ((s * x + b) / a); let g x := (r x, (x + k) * r x)
  let g' x := ((s / a) * r x, r x + (x + k) * ((s / a) * r x)); let φ x := max c (min x d)
  have hg (x) : HasDerivAt g (g' x) x :=
    let hr : HasDerivAt r ((s / a) * r x) x :=
      (((((hasDerivAt_id' x).const_mul s).add_const b).div_const a).exp.const_mul ρ₀).congr_deriv
        (by dsimp [r]; ring)
    hr.prodMk ((((hasDerivAt_id' x).add_const k).fun_mul hr).congr_deriv (by dsimp [g']; ring))
  have hgf : (fun x ↦ if x < c then g c else if x < d then g x else g d) = g ∘ φ :=
    funext fun x ↦ by
      dsimp [φ]; split_ifs with h₁ h₂
      · rw [min_eq_left (h₁.le.trans hle), max_eq_left h₁.le]
      · rw [min_eq_left h₂.le, max_eq_right (not_lt.mp h₁)]
      · rw [min_eq_right (not_lt.mp h₂), max_eq_right hle]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc c d)
    (by dsimp [g', r]; fun_prop : Continuous g').continuousOn
  have hlip := (convex_Icc c d).lipschitzOnWith_of_nnNorm_deriv_le
    (fun x _ ↦ (hg x).differentiableAt) fun x hx ↦ by
      rw [(hg x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right C 0)]
      exact (hC x hx).trans (le_max_left C 0)
  dsimp only; rw [hgf]; refine ⟨(continuous_iff_continuousAt.mpr fun x ↦ (hg x).continuousAt).comp
    (by fun_prop), ne_top_of_le_ne_top ?_ (eVariationOn.comp_le_of_monotoneOn g (s := Icc c d) φ
      (fun _ _ _ _ h ↦ max_le_max_left c (min_le_min_right d h))
      fun _ _ ↦ ⟨le_max_left _ _, max_le hle (min_le_right _ _)⟩)⟩
  simpa [BoundedVariationOn, inter_self] using hlip.locallyBoundedVariationOn c d ⟨le_rfl, hle⟩
    ⟨hle, le_rfl⟩
private lemma continuousWithinAt_step_right {c : ℝ} (u₁ u₂ : ℝ × ℝ) (ξ : ℝ) :
    ContinuousWithinAt (fun x ↦ if x < c then u₁ else u₂) (Ici ξ) ξ := by
  by_cases h : ξ < c
  · exact continuousWithinAt_const.congr_of_eventuallyEq (eventually_of_mem
      (nhdsWithin_le_nhds (Iio_mem_nhds h)) fun _ hy ↦ ite_eq_left hy) (ite_eq_left h)
  · exact continuousWithinAt_const.congr
      (fun _ hy ↦ ite_eq_right (not_lt.mpr ((not_lt.mp h).trans hy))) (ite_eq_right h)
private lemma continuousAt_step_ne {c : ℝ} (u₁ u₂ : ℝ × ℝ) {ξ : ℝ} (hne : ξ ≠ c) :
    ContinuousAt (fun x ↦ if x < c then u₁ else u₂) ξ := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact continuousAt_const.congr
      (eventually_of_mem (Iio_mem_nhds h) fun _ hy ↦ (ite_eq_left hy).symm)
  · exact continuousAt_const.congr
      (eventually_of_mem (Ioi_mem_nhds h) fun _ hy ↦ (ite_eq_right (mem_Ioi.mp hy).not_gt).symm)
private lemma tendsto_step_left {c : ℝ} (u₁ u₂ : ℝ × ℝ) :
    Tendsto (fun x ↦ if x < c then u₁ else u₂) (𝓝[Iio c] c) (𝓝 u₁) :=
  tendsto_const_nhds.congr'
    (by filter_upwards [self_mem_nhdsWithin] with _ h; exact (ite_eq_left h).symm)
private lemma boundedVariationOn_step {c : ℝ} (u₁ u₂ : ℝ × ℝ) :
    BoundedVariationOn (fun x ↦ if x < c then u₁ else u₂) univ := by
  let φ : ℝ → ℝ := fun x ↦ if x < c then 0 else 1
  let g : ℝ → ℝ × ℝ := fun t ↦ if t < 1 then u₁ else u₂
  rw [BoundedVariationOn, show (fun x ↦ if x < c then u₁ else u₂) = g ∘ φ from
    funext fun x ↦ by dsimp [g, φ]; by_cases h : x < c <;> simp [h]]
  exact ne_top_of_le_ne_top (edist_ne_top (g 0) (g 1)) ((eVariationOn.comp_le_of_monotoneOn g φ
    (fun _ _ _ _ _ ↦ by dsimp [φ]; split_ifs <;> linarith)
    (fun _ _ ↦ by dsimp [φ]; split_ifs <;> simp)).trans_eq (eVariationOn.pair g 0 1))
private lemma wave1_reg {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ} (huL : uL ∈ stateDomain)
    (huR : uR ∈ stateDomain) (hle : (laxIntersectionState a uL uR).1 ≤ uL.1) :
    Continuous (riemannWave1 a uL (laxIntersectionState a uL uR)) ∧
      BoundedVariationOn (riemannWave1 a uL (laxIntersectionState a uL uR)) univ := by
  have hg (x : ℝ) : (uL.1 * Real.exp ((-1 * x + (velocity uL - a)) / a), (x + a) * (uL.1 *
      Real.exp ((-1 * x + (velocity uL - a)) / a))) = rarefactionFan1State a uL x := by
    rw [rarefactionFan1State_def, rarefactionFan1Rho_def]; ring_nf
  have hr := raref_threePiece_reg (a := a) (ρ₀ := uL.1) (s := -1) (b := velocity uL - a) (k := a)
    ((laxWave1_speed_sep ha huL huR).1 hle).1; dsimp only at hr; simp_rw [hg] at hr
  rw [rarefactionFan1State_charSpeed_left a huL,
    rarefactionFan1State_charSpeed_mid ha huL huR hle] at hr
  rwa [show riemannWave1 a uL (laxIntersectionState a uL uR) = _ from
    funext fun _ ↦ ite_eq_left hle]
private lemma wave2_reg {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ} (huL : uL ∈ stateDomain)
    (huR : uR ∈ stateDomain) (hle : (laxIntersectionState a uL uR).1 ≤ uR.1) :
    Continuous (standardRiemannWave2 a (laxIntersectionState a uL uR) uR) ∧
      BoundedVariationOn (standardRiemannWave2 a (laxIntersectionState a uL uR) uR) univ := by
  have hg (x : ℝ) : (uR.1 * Real.exp ((1 * x + (-velocity uR - a)) / a), (x + -a) * (uR.1 *
      Real.exp ((1 * x + (-velocity uR - a)) / a))) = rarefactionFan2State a uR x := by
    rw [rarefactionFan2State_def, rarefactionFan2Rho_def]; ring_nf
  have hr := raref_threePiece_reg (a := a) (ρ₀ := uR.1) (s := 1) (b := -velocity uR - a) (k := -a)
    ((laxWave2_speed_sep ha huL huR).1 hle).1; dsimp only at hr; simp_rw [hg] at hr
  rw [rarefactionFan2State_charSpeed_mid ha huL huR hle,
    rarefactionFan2State_charSpeed_right a huR] at hr
  rwa [show standardRiemannWave2 a (laxIntersectionState a uL uR) uR = _ from
    funext fun _ ↦ by rw [standardRiemannWave2_def, ite_eq_left hle]]
private lemma solver_near_shock1 {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ} (huL : uL ∈ stateDomain)
    (huR : uR ∈ stateDomain) (h1 : uL.1 < (laxIntersectionState a uL uR).1) :
    ∀ᶠ y in 𝓝 (shockSpeed a 1 uL (laxIntersectionState a uL uR).1),
      standardRiemannSolver a uL uR y = if y < shockSpeed a 1 uL (laxIntersectionState a uL uR).1
        then uL else laxIntersectionState a uL uR := by
  have h := wave1End_lt_wave2Start ha huL huR; have h12 := h.1.trans h.2
  dsimp [wave1End] at h12; rw [ite_eq_right h1.not_ge] at h12
  filter_upwards [Iio_mem_nhds h12] with y hy
  rw [standardRiemannSolver_of_lt_wave2Start ha huL huR hy]; exact ite_eq_right h1.not_ge
private lemma solver_near_shock2 {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ} (huL : uL ∈ stateDomain)
    (huR : uR ∈ stateDomain) (h2 : uR.1 < (laxIntersectionState a uL uR).1) :
    ∀ᶠ y in 𝓝 (shockSpeed a 2 (laxIntersectionState a uL uR) uR.1),
      standardRiemannSolver a uL uR y = if y < shockSpeed a 2 (laxIntersectionState a uL uR) uR.1
        then laxIntersectionState a uL uR else uR := by
  have h := wave1End_lt_wave2Start ha huL huR; have h12 := h.1.trans h.2
  dsimp [wave2Start] at h12; rw [ite_eq_right h2.not_ge] at h12
  filter_upwards [Ioi_mem_nhds h12] with y hy
  rw [standardRiemannSolver_eq_wave2 ha huL huR hy.le, standardRiemannWave2_def]
  exact ite_eq_right h2.not_ge
private lemma continuousAt_standardRiemannSolver_of_not_shock {a : ℝ} (ha : 0 < a)
    {uL uR : ℝ × ℝ} (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain) {ξ : ℝ}
    (h1 : ¬ (uL.1 < (laxIntersectionState a uL uR).1 ∧
      ξ = shockSpeed a 1 uL (laxIntersectionState a uL uR).1))
    (h2 : ¬ (uR.1 < (laxIntersectionState a uL uR).1 ∧
      ξ = shockSpeed a 2 (laxIntersectionState a uL uR) uR.1)) :
    ContinuousAt (standardRiemannSolver a uL uR) ξ := by
  set m := laxIntersectionState a uL uR; have hw := wave1End_lt_wave2Start ha huL huR
  rcases lt_or_ge ξ (wave2Start a m uR) with hlt | hge
  · refine ContinuousAt.congr ?_ (eventually_of_mem (Iio_mem_nhds hlt) fun _ hy ↦
      (standardRiemannSolver_of_lt_wave2Start ha huL huR hy).symm)
    by_cases h : m.1 ≤ uL.1; { exact (wave1_reg ha huL huR h).1.continuousAt }
    change ContinuousAt (riemannWave1 a uL m) ξ
    rw [show riemannWave1 a uL m = fun x ↦ if x < shockSpeed a 1 uL m.1 then uL else m from
      funext fun _ ↦ ite_eq_right h]
    exact continuousAt_step_ne uL m fun heq ↦ h1 ⟨not_le.mp h, heq⟩
  · refine ContinuousAt.congr ?_ (eventually_of_mem
      (Ioi_mem_nhds ((hw.1.trans hw.2).trans_le hge))
      fun _ hy ↦ (standardRiemannSolver_eq_wave2 ha huL huR (mem_Ioi.mp hy).le).symm)
    by_cases h : m.1 ≤ uR.1; { exact (wave2_reg ha huL huR h).1.continuousAt }
    rw [show standardRiemannWave2 a m uR = fun x ↦ if x < shockSpeed a 2 m uR.1 then m else uR
      from funext fun _ ↦ by rw [standardRiemannWave2_def]; exact ite_eq_right h]
    exact continuousAt_step_ne m uR fun heq ↦ h2 ⟨not_le.mp h, heq⟩
/-- Right-continuity of `standardRiemannSolver a uL uR` at every $\xi \in \mathbb{R}$. -/
theorem continuousWithinAt_standardRiemannSolver_right {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain) (ξ : ℝ) :
    ContinuousWithinAt (standardRiemannSolver a uL uR) (Ici ξ) ξ := by
  set m := laxIntersectionState a uL uR; by_cases h1 : uL.1 < m.1 ∧ ξ = shockSpeed a 1 uL m.1
  · have hev := solver_near_shock1 ha huL huR h1.1; rw [← h1.2] at hev
    exact (continuousWithinAt_step_right uL m ξ).congr_of_eventuallyEq
      (nhdsWithin_le_nhds hev) hev.self_of_nhds
  · by_cases h2 : uR.1 < m.1 ∧ ξ = shockSpeed a 2 m uR.1
    · have hev := solver_near_shock2 ha huL huR h2.1; rw [← h2.2] at hev
      exact (continuousWithinAt_step_right m uR ξ).congr_of_eventuallyEq
        (nhdsWithin_le_nhds hev) hev.self_of_nhds
    · exact (continuousAt_standardRiemannSolver_of_not_shock ha huL huR h1 h2).continuousWithinAt
/-- Continuity of `standardRiemannSolver a uL uR` away from the two possible shock speeds. -/
theorem standardRiemannSolver_continuousOn_compl {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain) :
    ContinuousOn (standardRiemannSolver a uL uR)
      ({shockSpeed a 1 uL (laxIntersectionState a uL uR).1,
        shockSpeed a 2 (laxIntersectionState a uL uR) uR.1}ᶜ) := fun _ hξ ↦ by
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hξ
  exact (continuousAt_standardRiemannSolver_of_not_shock ha huL huR (fun h ↦ hξ.1 h.2)
    (fun h ↦ hξ.2 h.2)).continuousWithinAt
/-- Global bounded variation of `standardRiemannSolver a uL uR` on $\mathbb{R}$. -/
theorem boundedVariationOn_standardRiemannSolver {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain) :
    BoundedVariationOn (standardRiemannSolver a uL uR) univ := by
  set m := laxIntersectionState a uL uR; obtain ⟨h1, h2⟩ := wave1End_lt_wave2Start ha huL huR
  have hbv1 : BoundedVariationOn (riemannWave1 a uL m) univ := by
    by_cases h : m.1 ≤ uL.1; { exact (wave1_reg ha huL huR h).2 }
    rw [show riemannWave1 a uL m = fun x ↦ if x < shockSpeed a 1 uL m.1 then uL else m from
      funext fun _ ↦ ite_eq_right h]; exact boundedVariationOn_step uL m
  have hbv2 : BoundedVariationOn (standardRiemannWave2 a m uR) univ := by
    by_cases h : m.1 ≤ uR.1; { exact (wave2_reg ha huL huR h).2 }
    rw [show standardRiemannWave2 a m uR = fun x ↦ if x < shockSpeed a 2 m uR.1 then m else uR
      from funext fun _ ↦ by rw [standardRiemannWave2_def]; exact ite_eq_right h]
    exact boundedVariationOn_step m uR
  rw [BoundedVariationOn, ← Iic_union_Ici (a := velocity m),
    eVariationOn.union _ isGreatest_Iic isLeast_Ici]
  refine ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top hbv1 ?_, ne_top_of_le_ne_top hbv2 ?_⟩
  · rw [eVariationOn.congr (g := riemannWave1 a uL m) fun _ hξ ↦
      standardRiemannSolver_of_lt_wave2Start ha huL huR (lt_of_le_of_lt (mem_Iic.mp hξ) h2)]
    exact eVariationOn.mono _ (subset_univ _)
  · rw [eVariationOn.congr (g := standardRiemannWave2 a m uR) fun _ hξ ↦
      standardRiemannSolver_eq_wave2 ha huL huR (le_trans h1.le (mem_Ici.mp hξ))]
    exact eVariationOn.mono _ (subset_univ _)
/-- Convergence and exact value of the right trace of `standardRiemannSolver a uL uR` at `ξ`. -/
theorem tendsto_standardRiemannSolver_rightTrace {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain) (ξ : ℝ) :
    Tendsto (standardRiemannSolver a uL uR) (𝓝[Ioi ξ] ξ)
      (𝓝 (rightTrace (standardRiemannSolver a uL uR) ξ)) ∧
      rightTrace (standardRiemannSolver a uL uR) ξ = standardRiemannSolver a uL uR ξ := by
  have ht := (continuousWithinAt_standardRiemannSolver_right ha huL huR ξ).mono Ioi_subset_Ici_self
  have hr : rightTrace (standardRiemannSolver a uL uR) ξ = standardRiemannSolver a uL uR ξ := by
    rw [rightTrace_def]; exact ht.limUnder_eq
  exact ⟨hr ▸ ht, hr⟩
/-- Convergence and exact value of the left trace of `standardRiemannSolver a uL uR` at `ξ`. -/
theorem tendsto_standardRiemannSolver_leftTrace {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain) (ξ : ℝ) :
    Tendsto (standardRiemannSolver a uL uR) (𝓝[Iio ξ] ξ)
      (𝓝 (leftTrace (standardRiemannSolver a uL uR) ξ)) ∧
      leftTrace (standardRiemannSolver a uL uR) ξ =
        let uMid := laxIntersectionState a uL uR
        if uL.1 < uMid.1 ∧ ξ = shockSpeed a 1 uL uMid.1 then uL
        else if uR.1 < uMid.1 ∧ ξ = shockSpeed a 2 uMid uR.1 then uMid
        else standardRiemannSolver a uL uR ξ := by
  set m := laxIntersectionState a uL uR
  set l : ℝ × ℝ := if uL.1 < m.1 ∧ ξ = shockSpeed a 1 uL m.1 then uL
    else if uR.1 < m.1 ∧ ξ = shockSpeed a 2 m uR.1 then m else standardRiemannSolver a uL uR ξ
  have ht : Tendsto (standardRiemannSolver a uL uR) (𝓝[Iio ξ] ξ) (𝓝 l) := by
    dsimp [l]; split_ifs with h1 h2
    · have hev := solver_near_shock1 ha huL huR h1.1; rw [← h1.2] at hev
      exact (tendsto_step_left uL m).congr'
        (by filter_upwards [nhdsWithin_le_nhds hev] with _ h; exact h.symm)
    · have hev := solver_near_shock2 ha huL huR h2.1; rw [← h2.2] at hev
      exact (tendsto_step_left m uR).congr'
        (by filter_upwards [nhdsWithin_le_nhds hev] with _ h; exact h.symm)
    · exact (continuousAt_standardRiemannSolver_of_not_shock ha huL huR h1 h2).tendsto.mono_left
        nhdsWithin_le_nhds
  have hl : leftTrace (standardRiemannSolver a uL uR) ξ = l := by
    rw [leftTrace_def]; exact ht.limUnder_eq
  exact ⟨hl ▸ ht, hl⟩
/-- Every left and right trace of `standardRiemannSolver a uL uR` belongs to `stateDomain`. -/
theorem leftTrace_standardRiemannSolver_mem_stateDomain {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain) (ξ : ℝ) :
    leftTrace (standardRiemannSolver a uL uR) ξ ∈ stateDomain ∧
      rightTrace (standardRiemannSolver a uL uR) ξ ∈ stateDomain := by
  rw [(tendsto_standardRiemannSolver_leftTrace ha huL huR ξ).2,
    (tendsto_standardRiemannSolver_rightTrace ha huL huR ξ).2]; dsimp only
  refine ⟨?_, standardRiemannSolver_mem_stateDomain ha huL huR ξ⟩
  split_ifs; exacts [huL, mid_sd ha huL huR, standardRiemannSolver_mem_stateDomain ha huL huR ξ]
private lemma shock1_rh_of_fl {a : ℝ} {uL u : ℝ × ℝ} (huL : uL ∈ stateDomain)
    (hfl : u ∈ forwardLaxGraph a 1 uL) (hlt : uL.1 < u.1) :
    u.2 - uL.2 = shockSpeed a 1 uL u.1 * (u.1 - uL.1) := by
  have h := (mem_forwardLaxGraph_iff _ _ _ _).mp hfl
  rw [forwardLaxCurve_one, ite_eq_right hlt.not_ge] at h
  have hRH := (rankineHugoniot_iff _ _ _ _).mp
    (rankineHugoniot_shockCurve (a := a) (i := 1) huL h.1)
  dsimp only at hRH; rw [← h.2] at hRH; linarith [hRH.1]
/-- Mass conservation across $\xi = 0$ (`e:RHp`): left and right momentum traces coincide. -/
theorem rankineHugoniot_standardRiemannSolver_zero {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain) :
    (leftTrace (standardRiemannSolver a uL uR) 0).2 =
        (rightTrace (standardRiemannSolver a uL uR) 0).2 ∧
      (rightTrace (standardRiemannSolver a uL uR) 0).2 = standardZeroFlow a uL uR := by
  set m := laxIntersectionState a uL uR
  have hr := (tendsto_standardRiemannSolver_rightTrace ha huL huR 0).2
  have hl := (tendsto_standardRiemannSolver_leftTrace ha huL huR 0).2
  refine ⟨?_, by rw [hr, standardZeroFlow_def]⟩; rw [hr, hl]; dsimp only; split_ifs with h1 h2
  · have hRH := shock1_rh_of_fl huL (mid_fl ha huL huR) h1.1
    have hs := (solver_near_shock1 ha huL huR h1.1).self_of_nhds; rw [← h1.2] at hs hRH
    rw [hs, ite_eq_right (lt_irrefl 0)]; linarith
  · obtain ⟨hsg, _⟩ := shockSpeed_two_symm huR (mid_bl ha huL huR) h2.1
    have hRH := (rankineHugoniot_iff _ _ _ _).mp
      (rankineHugoniot_shockCurve (a := a) (i := 2) (mid_sd ha huL huR) (sd_pos huR))
    rw [((mem_shockGraph_iff _ _ _ _).mp hsg).2.symm, ← h2.2] at hRH
    have hs := (solver_near_shock2 ha huL huR h2.1).self_of_nhds; rw [← h2.2] at hs
    rw [hs, ite_eq_right (lt_irrefl 0)]; linarith [hRH.1]
  · rfl

/-! ### Section 3: Proposition 2.5 (`p:Korn`) -/

private lemma vel_hatState {a q : ℝ} (ha : 0 < a) {uL : ℝ × ℝ} (huL : uL ∈ stateDomain)
    (hq : q ≤ maxFlowQ a uL) :
    forwardLaxCurve a 1 uL (hatRho a q uL) / hatRho a q uL = velocity (hatState a q uL) := by
  rw [forwardLaxCurve_one_hatRho ha huL hq, velocity_def, hatState_fst, hatState_snd]
private lemma rarefactionFan1State_zero_mem_fl {a : ℝ} (ha : 0 < a) {uL : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (hc : charSpeed a 1 uL ≤ 0) :
    rarefactionFan1State a uL 0 ∈ forwardLaxGraph a 1 uL := by
  rw [charSpeed_one] at hc; have hρle : (rarefactionFan1State a uL 0).1 ≤ uL.1 := by
    rw [rarefactionFan1State_def, rarefactionFan1Rho_def, sub_zero]
    exact mul_le_of_le_one_right (sd_pos huL).le
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hc ha.le))
  rw [mem_forwardLaxGraph_iff, forwardLaxCurve_one, ite_eq_left hρle]
  exact (mem_rarefactionGraph_iff _ _ _ _).mp (rarefactionFan1State_mem_rarefactionGraph ha huL 0)
private lemma hatRho_snd_of_supersonic {a : ℝ} (ha : 0 < a) {uL : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (hvel : a < velocity uL) : velocity (hatState a uL.2 uL) < a := by
  have hvpos := ha.trans hvel; set ρ₁ := uL.1 * (velocity uL / a) ^ 2
  have hgt : uL.1 < ρ₁ :=
    lt_mul_of_one_lt_right (sd_pos huL) (one_lt_pow₀ ((one_lt_div ha).mpr hvel) (by norm_num))
  have hfl : forwardLaxCurve a 1 uL ρ₁ = uL.2 := by
    rw [forwardLaxCurve_one, ite_eq_right hgt.not_ge, shockCurve_def, pow_one,
      show ρ₁ / uL.1 = (velocity uL / a) ^ 2 by dsimp [ρ₁]; field_simp [(sd_pos huL).ne'],
      show uL.1 / ρ₁ = (a / velocity uL) ^ 2 by dsimp [ρ₁]; field_simp [(sd_pos huL).ne'],
      Real.sqrt_sq (div_pos hvpos ha).le, Real.sqrt_sq (div_pos ha hvpos).le]
    dsimp [ρ₁]; rw [velocity_def]; field_simp [ha.ne', (sd_pos huL).ne', hvpos.ne']; ring
  have hge : maxFlowRho a uL ≤ ρ₁ := by
    by_contra hlt; have hq := strictMonoOn_forwardLaxCurve_one_Ioc ha huL
      ⟨sd_pos huL, (fst_lt_maxFlowRho_of_gt ha huL hvel).le⟩
      ⟨(sd_pos huL).trans hgt, (not_le.mp hlt).le⟩ hgt
    rw [forwardLaxCurve_eq_self huL, hfl] at hq; exact lt_irrefl _ hq
  rw [velocity_def, hatState_fst, hatState_snd,
    ← hatRho_unique_of_ge ha huL (snd_le_maxFlowQ ha huL) hge hfl]
  have hq : uL.2 = uL.1 * velocity uL := by rw [velocity_def, mul_div_cancel₀ _ (sd_pos huL).ne']
  rw [div_lt_iff₀ (mul_pos (sd_pos huL) (sq_pos_of_pos (div_pos hvpos ha))), hq]
  have hsq : a * (uL.1 * (velocity uL / a) ^ 2) = uL.1 * (velocity uL ^ 2 / a) := by
    field_simp [ha.ne']
  rw [hsq]
  have hlt_v : velocity uL < velocity uL ^ 2 / a := by
    rw [lt_div_iff₀ ha]; nlinarith
  exact mul_lt_mul_of_pos_left hlt_v (sd_pos huL)
private lemma maxFlowRho_le_of_le {a : ℝ} (ha : 0 < a) {uL : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (hvel : velocity uL ≤ a) : maxFlowRho a uL ≤ uL.1 := by
  rw [maxFlowRho_subsonic ha huL hvel]; exact mul_le_of_le_one_right (sd_pos huL).le
    (Real.exp_le_one_iff.mpr (sub_nonpos.mpr ((div_le_one ha).mpr hvel)))
private lemma fl_maxFlowRho_le_iff_vel_le {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain) (hfl : uR ∈ forwardLaxGraph a 1 uL)
    (hvelL : velocity uL ≤ a) : maxFlowRho a uL ≤ uR.1 ↔ velocity uR ≤ a := by
  have hm := velocity_maxFlowState_of_le ha huL hvelL
  rw [velocity_def, maxFlowState_fst, maxFlowState_snd, maxFlowQ_def] at hm
  have h := (strictAntiOn_velocity_forwardLaxCurve_one ha huL).le_iff_ge
    (sd_pos huR) (maxFlowRho_pos ha huL)
  rw [velocity_def, fl_eq hfl]
  simpa only [hm] using h.symm
private lemma gammaMinus_props {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain) (hu : uR ∈ gammaMinus a uL) :
    laxIntersectionState a uL uR = uR ∧ 0 ≤ velocity uR ∧
      (uR ≠ uL → velocity uR ≤ a) ∧ (uL.1 < uR.1 → shockSpeed a 1 uL uR.1 < 0) := by
  rw [gammaMinus_def, mem_sep_iff] at hu; rcases hu with ⟨hfl, hcase⟩
  have hmid := mid_eq_right ha huL huR hfl
  have hnn : maxFlowRho a uL ≤ uR.1 → uR.1 ≤ hatRho a 0 uL → 0 ≤ velocity uR := fun h1 h2 ↦ by
    rw [velocity_def]; exact div_nonneg (fl_eq hfl ▸
      (le_hatRho_iff_of_ge ha huL (maxFlowQ_pos ha huL).le h1).mp h2) (sd_pos huR).le
  have hsh : uL.1 < uR.1 → uR.2 < uL.2 → shockSpeed a 1 uL uR.1 < 0 := fun hlt _ ↦ by
    have := shock1_rh_of_fl huL hfl hlt; nlinarith
  rcases hcase with ⟨hvelL, rfl | hIoc⟩ | ⟨hvelL, hIcc⟩
  · exact ⟨hmid, (ha.trans hvelL).le, fun h ↦ absurd rfl h, fun h ↦ absurd h (lt_irrefl _)⟩
  · have h2 := (uL_fst_lt_hatRho_snd_of_supersonic ha huL hvelL).2
    have hanti := strictAntiOn_velocity_forwardLaxCurve_one ha huL
      (hatRho_pos ha huL (snd_le_maxFlowQ ha huL)) (sd_pos huR) hIoc.1; dsimp only at hanti
    rw [← fl_eq hfl, ← velocity_def, vel_hatState ha huL (snd_le_maxFlowQ ha huL)] at hanti
    have hq_lt := strictAntiOn_forwardLaxCurve_one_Ici ha huL h2.le (h2.trans hIoc.1).le hIoc.1
    rw [forwardLaxCurve_one_hatRho ha huL (snd_le_maxFlowQ ha huL), ← fl_eq hfl] at hq_lt
    exact ⟨hmid, hnn (h2.trans hIoc.1).le hIoc.2,
      fun _ ↦ (hanti.trans (hatRho_snd_of_supersonic ha huL hvelL)).le, fun hlt ↦ hsh hlt hq_lt⟩
  · refine ⟨hmid, hnn hIcc.1 hIcc.2,
      fun _ ↦ (fl_maxFlowRho_le_iff_vel_le ha huL huR hfl hvelL).mp hIcc.1, fun hlt ↦ hsh hlt ?_⟩
    have hm := maxFlowRho_le_of_le ha huL hvelL
    have h := strictAntiOn_forwardLaxCurve_one_Ici ha huL hm (hm.trans hlt.le) hlt
    rwa [forwardLaxCurve_eq_self huL, ← fl_eq hfl] at h
/-- Wave structure of $\Gamma^-(u_\ell)$ (Proposition 2.5): $\tilde{u} = u_r$,
$\mathcal{RS}_{\mathrm{s}}(\xi) = u_r$ for $\xi \ge 0$, and $v(u_r) > a \implies u_r = u_\ell$. -/
theorem gammaMinus_wave_structure {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain) (hu : uR ∈ gammaMinus a uL) :
    laxIntersectionState a uL uR = uR ∧ (∀ ξ ≥ 0, standardRiemannSolver a uL uR ξ = uR) ∧
      (a < |velocity uR| → a < |velocity uL| ∧ uR = uL) := by
  obtain ⟨hmid, hnn, hsub, hshock⟩ := gammaMinus_props ha huL huR hu
  refine ⟨hmid, fun ξ hξ ↦ ?_, fun hsup ↦ ?_⟩
  · have hw2 : ∀ z, standardRiemannWave2 a uR uR z = uR := fun z ↦ by
      rw [standardRiemannWave2_def]; split_ifs <;> rfl
    by_cases heq : uR = uL
    · subst heq; rw [standardRiemannSolver_def]; dsimp only
      rw [hmid, hw2, ite_eq_left le_rfl]; split_ifs <;> rfl
    · have h1 : (if uR.1 ≤ uL.1 then charSpeed a 1 uR else shockSpeed a 1 uL uR.1) ≤ ξ := by
        split_ifs with hle; { rw [charSpeed_one]; linarith [hsub heq] }
        exact (hshock (not_le.mp hle)).le.trans hξ
      rw [standardRiemannSolver_eq_wave2 ha huL huR (by rw [hmid]; exact h1), hmid, hw2]
  · rw [abs_of_nonneg hnn] at hsup
    have heq : uR = uL := by by_contra hne; exact absurd hsup (not_lt.mpr (hsub hne))
    subst heq; exact ⟨lt_of_lt_of_le hsup (le_abs_self _), rfl⟩
private lemma leftTrace_zero_props {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain)
    (hl : leftTrace (standardRiemannSolver a uL uR) 0 = uR) (hv : 0 ≤ velocity uR) :
    laxIntersectionState a uL uR = uR ∧ (uR ≠ uL →
      (uR.1 ≤ uL.1 → velocity uR ≤ a) ∧ (uL.1 < uR.1 → shockSpeed a 1 uL uR.1 < 0)) := by
  set m := laxIntersectionState a uL uR
  have hl_eq := (tendsto_standardRiemannSolver_leftTrace ha huL huR 0).2
  rw [hl] at hl_eq; dsimp only at hl_eq
  have hw2 : 0 < wave2Start a m uR := by
    by_contra h2; push Not at h2
    have hle : m.1 ≤ uR.1 := not_lt.mp fun hlt ↦ by
      have := ((laxWave2_speed_sep ha huL huR).2 hlt).1; rw [charSpeed_two] at this
      dsimp [wave2Start] at h2; rw [ite_eq_right hlt.not_ge] at h2; linarith
    have hc2m : charSpeed a 2 m ≤ 0 := by dsimp [wave2Start] at h2; rwa [ite_eq_left hle] at h2
    have hw := wave1End_lt_wave2Start ha huL huR; have hgt1 := hw.1.trans (hw.2.trans_le h2)
    have hc2 : 0 < charSpeed a 2 uR := by rw [charSpeed_two]; linarith
    rw [standardRiemannSolver_eq_wave2 ha huL huR hgt1.le, standardRiemannWave2_def,
      ite_eq_left hle, ite_eq_right hc2m.not_gt, ite_eq_left hc2, ite_eq_right fun h ↦ hgt1.not_ge
        (by dsimp [wave1End]; rw [ite_eq_right h.1.not_ge, ← h.2]),
      ite_eq_right fun h ↦ hle.not_gt h.1] at hl_eq
    have hvel := vel_rf2 (a := a) huR 0; rw [← hl_eq] at hvel; linarith
  have hnot2 : ¬ (uR.1 < m.1 ∧ (0 : ℝ) = shockSpeed a 2 m uR.1) := fun h ↦ by
    dsimp [wave2Start] at hw2; rw [ite_eq_right h.1.not_ge, ← h.2] at hw2; exact lt_irrefl 0 hw2
  rw [ite_eq_right hnot2] at hl_eq
  by_cases h1 : uL.1 < m.1 ∧ (0 : ℝ) = shockSpeed a 1 uL m.1
  · rw [ite_eq_left h1] at hl_eq
    have hmid : m = uR := mid_eq_right ha huL huR (by rw [hl_eq]; exact self_mem_fl huL)
    exact absurd h1.1 (by rw [hmid, hl_eq]; exact lt_irrefl _)
  · rw [ite_eq_right h1, standardRiemannSolver_of_lt_wave2Start ha huL huR hw2] at hl_eq
    dsimp only at hl_eq; change uR = if m.1 ≤ uL.1 then if (0 : ℝ) < charSpeed a 1 uL then uL
      else if (0 : ℝ) < charSpeed a 1 m then rarefactionFan1State a uL 0 else m
      else if (0 : ℝ) < shockSpeed a 1 uL m.1 then uL else m at hl_eq
    split_ifs at hl_eq with hm hc1 hc2 hs
    · exact ⟨mid_eq_right ha huL huR (by rw [hl_eq]; exact self_mem_fl huL),
        fun hne ↦ absurd hl_eq hne⟩
    · have hmid : m = uR := mid_eq_right ha huL huR
        (by rw [hl_eq]; exact rarefactionFan1State_zero_mem_fl ha huL (not_lt.mp hc1))
      exact ⟨hmid, fun _ ↦ ⟨fun _ ↦ by
          have := vel_rf1 (a := a) huL 0; rw [← hl_eq] at this; linarith,
        fun hlt ↦ absurd hm (by rw [hmid]; exact hlt.not_ge)⟩⟩
    · have hmid : m = uR := hl_eq.symm
      exact ⟨hmid, fun _ ↦ ⟨fun _ ↦ by rw [hmid, charSpeed_one] at hc2; linarith,
        fun hlt ↦ absurd hm (by rw [hmid]; exact hlt.not_ge)⟩⟩
    · exact ⟨mid_eq_right ha huL huR (by rw [hl_eq]; exact self_mem_fl huL),
        fun hne ↦ absurd hl_eq hne⟩
    · have hmid : m = uR := hl_eq.symm
      exact ⟨hmid, fun _ ↦ ⟨fun hle ↦ absurd hle (by rw [hmid] at hm; exact hm),
        fun _ ↦ lt_of_le_of_ne (not_lt.mp (by rw [hmid] at hs; exact hs)) fun h ↦
          h1 ⟨not_le.mp hm, by rw [hmid]; exact h.symm⟩⟩⟩
/-- Proposition 2.5 (`p:Korn`): characterization of $\Gamma^-(u_\ell)$ via left trace at $0$. -/
theorem prop_korn_iff {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain) :
    (leftTrace (standardRiemannSolver a uL uR) 0 = uR ∧ 0 ≤ velocity uR) ↔
      uR ∈ gammaMinus a uL := by
  constructor
  · rintro ⟨hl, hv⟩; obtain ⟨hmid, hprop⟩ := leftTrace_zero_props ha huL huR hl hv
    have hfl : uR ∈ forwardLaxGraph a 1 uL := hmid ▸ mid_fl ha huL huR
    have hle_hat0 : maxFlowRho a uL ≤ uR.1 → uR.1 ≤ hatRho a 0 uL := fun hge ↦
      (le_hatRho_iff_of_ge ha huL (maxFlowQ_pos ha huL).le hge).mpr
        (fl_eq hfl ▸ by rw [velocity_def, le_div_iff₀ (sd_pos huR)] at hv; linarith)
    rw [gammaMinus_def, mem_sep_iff]; refine ⟨hfl, ?_⟩; by_cases heq : uR = uL
    · subst heq; rcases lt_or_ge a (velocity uR) with hvel | hvel
      · exact Or.inl ⟨hvel, Or.inl rfl⟩
      exact Or.inr ⟨hvel, maxFlowRho_le_of_le ha huR hvel,
        hle_hat0 (maxFlowRho_le_of_le ha huR hvel)⟩
    · obtain ⟨hvel_le, hsh⟩ := hprop heq
      have hneρ : uR.1 ≠ uL.1 :=
        fun h ↦ heq (Prod.ext h (by rw [fl_eq hfl, h, forwardLaxCurve_eq_self huL]))
      rcases lt_or_gt_of_ne hneρ with hlt | hgt
      · have hvelR := hvel_le hlt.le
        have hanti := strictAntiOn_velocity_forwardLaxCurve_one ha huL (sd_pos huR) (sd_pos huL) hlt
        dsimp only at hanti
        rw [← fl_eq hfl, ← velocity_def, forwardLaxCurve_eq_self huL, ← velocity_def] at hanti
        have hmax :=
          (fl_maxFlowRho_le_iff_vel_le ha huL huR hfl (hanti.trans_le hvelR).le).mpr hvelR
        exact Or.inr ⟨(hanti.trans_le hvelR).le, hmax, hle_hat0 hmax⟩
      · have hq_lt : uR.2 < uL.2 := by have := shock1_rh_of_fl huL hfl hgt; nlinarith [hsh hgt]
        rcases lt_or_ge a (velocity uL) with hvelL | hvelL
        · have ⟨h1, h2⟩ := uL_fst_lt_hatRho_snd_of_supersonic ha huL hvelL
          have hhat_lt : hatRho a uL.2 uL < uR.1 := by
            by_contra hle_hat; push Not at hle_hat
            rcases le_or_gt uR.1 (maxFlowRho a uL) with hm | hm
            · have := strictMonoOn_forwardLaxCurve_one_Ioc ha huL ⟨sd_pos huL, h1.le⟩
                ⟨sd_pos huR, hm⟩ hgt
              rw [forwardLaxCurve_eq_self huL, ← fl_eq hfl] at this; linarith
            · have := (le_hatRho_iff_of_ge ha huL (snd_le_maxFlowQ ha huL) hm.le).mp hle_hat
              rw [← fl_eq hfl] at this; linarith
          exact Or.inl ⟨hvelL, Or.inr ⟨hhat_lt, hle_hat0 (h2.trans hhat_lt).le⟩⟩
        · exact Or.inr ⟨hvelL, (maxFlowRho_le_of_le ha huL hvelL).trans hgt.le,
            hle_hat0 ((maxFlowRho_le_of_le ha huL hvelL).trans hgt.le)⟩
  · intro hu; obtain ⟨hmid, hwave, _⟩ := gammaMinus_wave_structure ha huL huR hu
    obtain ⟨_, hnn, _, hshock⟩ := gammaMinus_props ha huL huR hu; refine ⟨?_, hnn⟩
    rw [(tendsto_standardRiemannSolver_leftTrace ha huL huR 0).2]; dsimp only
    rw [hmid]; simp only [lt_irrefl, false_and, ↓reduceIte]
    rw [ite_eq_right (fun h ↦ (hshock h.1).ne h.2.symm)]; exact hmid ▸ hwave 0 le_rfl

/-! ### Section 4: Proposition 2.6 (`p:Loathe`) and Erratum 1 Counterexample -/

private lemma gammaPlus_case1_props {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain)
    (hIcc : uL.1 ∈ Icc (checkRho a 0 uR) (sonicRho a uR))
    (hbl : uL.2 = backwardLaxCurve a 2 uR uL.1) :
    laxIntersectionState a uL uR = uL ∧ velocity uL ∈ Icc 0 a ∧
      ∀ ξ ≤ 0, standardRiemannSolver a uL uR ξ = uL := by
  have hmid := (laxIntersectionState_unique ha huL huR (self_mem_fl huL)
    ((mem_backwardLaxGraph_iff _ _ _ _).mpr ⟨sd_pos huL, hbl⟩)).symm
  have hq_nn : 0 ≤ uL.2 := not_lt.mp fun hlt ↦ hIcc.1.not_gt
    ((backwardLaxCurve_two_lt_iff_lt_checkRho ha huR (sd_pos huL) le_rfl).mp (hbl ▸ hlt))
  have hq_le : uL.2 ≤ a * uL.1 := not_lt.mp fun hlt ↦ hIcc.2.not_gt
    ((sonic_lt_backwardLaxCurve_two_iff ha huR (sd_pos huL)).mp (hbl ▸ hlt))
  have hvel : velocity uL ∈ Icc 0 a := by
    rw [mem_Icc, velocity_def]
    exact ⟨div_nonneg hq_nn (sd_pos huL).le, (div_le_iff₀ (sd_pos huL)).mpr hq_le⟩
  refine ⟨hmid, hvel, fun ξ _ ↦ ?_⟩
  have hw2 : ξ < wave2Start a uL uR := by
    dsimp [wave2Start]; split_ifs; { rw [charSpeed_two]; linarith [hvel.1] }
    rw [shockSpeed_def, neg_one_sq, one_mul]
    linarith [hvel.1, mul_pos ha (Real.sqrt_pos.mpr (div_pos (sd_pos huR) (sd_pos huL)))]
  rw [standardRiemannSolver_of_lt_wave2Start ha huL huR (by rw [hmid]; exact hw2)]
  dsimp only; rw [hmid, ite_eq_left le_rfl]; split_ifs <;> rfl
private lemma gammaPlus_case2_props {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain)
    (hgt : sonicRho a uR < uL.1) (hq : uL.2 = a * uL.1) :
    sonicRho a uR < laxIntersectionRho a uL uR ∧ laxIntersectionRho a uL uR < uL.1 ∧
      velocity uL = a ∧ ∀ ξ ≤ 0, standardRiemannSolver a uL uR ξ = uL := by
  have hsρ := sonicRho_pos ha huR
  have hvel : velocity uL = a := by rw [velocity_def, hq, mul_div_cancel_right₀ _ (sd_pos huL).ne']
  have hlt_mid : laxIntersectionRho a uL uR < uL.1 := by
    rw [laxIntersectionRho_lt_iff ha huL huR (sd_pos huL), forwardLaxCurve_eq_self huL, hq]
    exact (sonic_lt_backwardLaxCurve_two_iff ha huR (sd_pos huL)).mpr hgt
  have hgt_mid : sonicRho a uR < laxIntersectionRho a uL uR := by
    rw [lt_laxIntersectionRho_iff ha huL huR hsρ, backwardLaxCurve_two_sonicRho ha huR,
      forwardLaxCurve_one, ite_eq_left hgt.le, rarefactionCurve_def, pow_one, hvel]
    linarith [mul_pos (neg_pos.mpr (mul_neg_of_pos_of_neg ha
      (Real.log_neg (div_pos hsρ (sd_pos huL)) ((div_lt_one (sd_pos huL)).mpr hgt)))) hsρ]
  refine ⟨hgt_mid, hlt_mid, hvel, fun ξ hξ ↦ ?_⟩
  have hcL : charSpeed a 1 uL = 0 := by rw [charSpeed_one, hvel, sub_self]
  have hcM : 0 < charSpeed a 1 (laxIntersectionState a uL uR) := by
    have h := ((laxWave1_speed_sep ha huL huR).1
      (laxIntersectionState_fst a uL uR ▸ hlt_mid.le)).2.mp
      (laxIntersectionState_fst a uL uR ▸ hlt_mid)
    linarith
  have hw2 : ξ < wave2Start a (laxIntersectionState a uL uR) uR := by
    have h := wave1End_lt_wave2Start ha huL huR; have h12 := h.1.trans h.2; dsimp [wave1End] at h12
    rw [laxIntersectionState_fst, ite_eq_left hlt_mid.le] at h12; linarith
  rw [standardRiemannSolver_of_lt_wave2Start ha huL huR hw2]; dsimp only
  rw [ite_eq_left (laxIntersectionState_fst a uL uR ▸ hlt_mid.le)]
  rcases lt_or_eq_of_le hξ with hlt0 | rfl; { rw [ite_eq_left (by rw [hcL]; exact hlt0)] }
  rw [ite_eq_right (by rw [hcL]; exact lt_irrefl 0), ite_eq_left hcM, ← hcL,
    rarefactionFan1State_charSpeed_left a huL]
/-- Wave structure of $\Gamma^+(u_r)$ (Proposition 2.6): item (I), item (II), and subsonic
characterization. -/
theorem gammaPlus_wave_structure {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain) :
    (uL.1 ∈ Icc (checkRho a 0 uR) (sonicRho a uR) → uL.2 = backwardLaxCurve a 2 uR uL.1 →
      laxIntersectionState a uL uR = uL ∧ ∀ ξ < 0, standardRiemannSolver a uL uR ξ = uL) ∧
    (sonicRho a uR < uL.1 → uL.2 = a * uL.1 →
      sonicRho a uR < laxIntersectionRho a uL uR ∧ laxIntersectionRho a uL uR < uL.1 ∧
        ∀ ξ < 0, standardRiemannSolver a uL uR ξ = uL) ∧
    (uL ∈ gammaPlus a uR → |velocity uL| < a →
      uL.1 ∈ Icc (checkRho a 0 uR) (sonicRho a uR) ∧ uL.2 = backwardLaxCurve a 2 uR uL.1) := by
  refine ⟨fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_, fun hu hsub ↦ ?_⟩
  · obtain ⟨hmid, _, hwave⟩ := gammaPlus_case1_props ha huL huR h1 h2
    exact ⟨hmid, fun ξ hξ ↦ hwave ξ hξ.le⟩
  · obtain ⟨hgt, hlt, _, hwave⟩ := gammaPlus_case2_props ha huL huR h1 h2
    exact ⟨hgt, hlt, fun ξ hξ ↦ hwave ξ hξ.le⟩
  · rw [gammaPlus_def, mem_sep_iff] at hu; rcases hu.2 with hI | ⟨_, hq⟩; · exact hI
    · rw [velocity_def, hq, mul_div_cancel_right₀ _ (sd_pos huL).ne', abs_of_pos ha] at hsub
      exact absurd hsub (lt_irrefl _)
/-- Proposition 2.6 (`p:Loathe`): characterization of $\Gamma^+(u_r)$ via right trace at $0$. -/
theorem prop_loathe_iff {a : ℝ} (ha : 0 < a) {uR uL : ℝ × ℝ}
    (huR : uR ∈ stateDomain) (huL : uL ∈ stateDomain) :
    (rightTrace (standardRiemannSolver a uL uR) 0 = uL ∧ velocity uL ∈ Icc 0 a) ↔
      uL ∈ gammaPlus a uR := by
  constructor
  · rintro ⟨hr, hv⟩; rw [(tendsto_standardRiemannSolver_rightTrace ha huL huR 0).2] at hr
    set m := laxIntersectionState a uL uR
    have hnot_w2 : standardRiemannWave2 a m uR 0 = uL → m = uL := fun hw ↦ by
      rw [standardRiemannWave2_def] at hw; split_ifs at hw; any_goals exact hw
      · have := vel_rf2 (a := a) huR 0; rw [hw] at this; linarith [hv.1]
      all_goals exact (laxIntersectionState_unique ha huL huR (self_mem_fl huL)
        (hw ▸ self_mem_bl huR)).symm
    have hnot_lt : ¬ uL.1 < m.1 := fun hlt ↦ by
      have hs := ((laxWave1_speed_sep ha huL huR).2 hlt).2
      have hlt0 : shockSpeed a 1 uL m.1 < 0 := by rw [charSpeed_one] at hs; linarith [hv.2]
      rw [standardRiemannSolver_def] at hr; dsimp only at hr
      rw [ite_eq_right hlt.not_ge, ite_eq_right hlt0.not_gt] at hr
      exact hlt.ne (congrArg Prod.fst (hnot_w2 hr).symm)
    rw [gammaPlus_def, mem_sep_iff]; refine ⟨huL, ?_⟩
    rcases eq_or_lt_of_le (not_lt.mp hnot_lt) with heq | hlt
    · have huMid_eq : m = uL :=
        Prod.ext heq (by rw [fl_eq (mid_fl ha huL huR), heq, forwardLaxCurve_eq_self huL])
      have hbl_mem := mid_bl ha huL huR; change m ∈ backwardLaxGraph a 2 uR at hbl_mem
      rw [huMid_eq, mem_backwardLaxGraph_iff] at hbl_mem
      have hbl := hbl_mem.2
      refine Or.inl ⟨⟨not_lt.mp fun hlt_c ↦ ?_, not_lt.mp fun hlt_s ↦ ?_⟩, hbl⟩
      · have := (backwardLaxCurve_two_lt_iff_lt_checkRho ha huR (sd_pos huL) le_rfl).mpr hlt_c
        have hv0 := hv.1; rw [velocity_def, le_div_iff₀ (sd_pos huL)] at hv0
        rw [← hbl] at this; linarith
      · have := (sonic_lt_backwardLaxCurve_two_iff ha huR (sd_pos huL)).mpr hlt_s
        rw [← hbl] at this; have := (div_le_iff₀ (sd_pos huL)).mp (velocity_def uL ▸ hv.2); linarith
    · rw [standardRiemannSolver_def] at hr; dsimp only at hr
      have hcL : charSpeed a 1 uL ≤ 0 := by rw [charSpeed_one]; linarith [hv.2]
      rw [ite_eq_left (not_lt.mp hnot_lt), ite_eq_right hcL.not_gt] at hr
      by_cases hcM : (0 : ℝ) < charSpeed a 1 m
      · rw [ite_eq_left hcM] at hr; have hvel := vel_rf1 (a := a) huL 0; rw [hr] at hvel
        have hq : uL.2 = a * uL.1 := by
          rw [velocity_def] at hvel; exact (div_eq_iff (sd_pos huL).ne').mp (by linarith)
        refine Or.inr ⟨not_le.mp fun hle_s ↦ ?_, hq⟩
        have hle_b : backwardLaxCurve a 2 uR uL.1 ≤ a * uL.1 := not_lt.mp fun hgt_s ↦
          hle_s.not_gt ((sonic_lt_backwardLaxCurve_two_iff ha huR (sd_pos huL)).mp hgt_s)
        exact ((laxIntersectionRho_lt_iff ha huL huR (sd_pos huL)).not.mpr (by
          rw [forwardLaxCurve_eq_self huL, hq]; exact not_lt.mpr hle_b))
          (laxIntersectionState_fst a uL uR ▸ hlt)
      · rw [ite_eq_right hcM] at hr
        exact absurd (hnot_w2 hr) (fun h ↦ hlt.ne (congrArg Prod.fst h))
  · intro hu; rw [gammaPlus_def, mem_sep_iff] at hu; rcases hu.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨_, hvel, hwave⟩ := gammaPlus_case1_props ha huL huR h1 h2
      exact ⟨(tendsto_standardRiemannSolver_rightTrace ha huL huR 0).2 ▸ hwave 0 le_rfl, hvel⟩
    · obtain ⟨_, _, hvel, hwave⟩ := gammaPlus_case2_props ha huL huR h1 h2
      exact ⟨(tendsto_standardRiemannSolver_rightTrace ha huL huR 0).2 ▸ hwave 0 le_rfl,
        by rw [hvel]; exact ⟨ha.le, le_rfl⟩⟩
/-- Erratum 1 counterexample (Proposition 2.6 item (I)): `uL ∈ gammaPlusLiteral 1 (1, 0)` has
negative velocity, hence lies outside `gammaPlus 1 (1, 0)`. -/
theorem gammaPlusLiteral_counterexample :
    let uL : ℝ × ℝ := (1 / 2, backwardLaxCurve 1 2 (1, 0) (1 / 2))
    uL ∈ gammaPlusLiteral 1 (1, 0) ∧ velocity uL < 0 ∧
      velocity uL ∉ Icc (0 : ℝ) 1 ∧ uL ∉ gammaPlus 1 (1, 0) := by
  intro uL; have huR : (1, 0) ∈ stateDomain := by rw [mem_stateDomain_iff]; norm_num
  have huL : uL ∈ stateDomain := by rw [mem_stateDomain_iff]; norm_num
  have h1_lt : 1 < sonicRho 1 (1, 0) := (backwardLaxCurve_two_lt_sonic_iff zero_lt_one huR
    zero_lt_one).mp (by rw [backwardLaxCurve_eq_self huR]; norm_num)
  have hv : velocity uL < 0 := by
    have hq : backwardLaxCurve 1 2 (1, 0) (1 / 2) = Real.log (1 / 2) * (1 / 2) := by
      rw [backwardLaxCurve_two, ite_eq_left (by norm_num), rarefactionCurve_def, velocity_mk]
      norm_num
    rw [velocity_def, show uL.2 = Real.log (1 / 2) * (1 / 2) from hq, show uL.1 = 1 / 2 from rfl,
      mul_div_cancel_right₀ _ (by norm_num)]; exact Real.log_neg (by norm_num) (by norm_num)
  refine ⟨by rw [gammaPlusLiteral_def, mem_sep_iff]; exact ⟨huL, Or.inl ⟨⟨by norm_num,
    by dsimp [uL]; linarith⟩, rfl⟩⟩, hv, fun h ↦ hv.not_ge h.1,
    fun hmem ↦ hv.not_ge ((prop_loathe_iff zero_lt_one huR huL).mpr hmem).2.1⟩

/-! ### Section 5: Proposition 2.8 (`p:Leprous`), `\eqref{e:Periphery}`, and Remark 3.4 -/

private lemma standardRiemannWave2_zero_lt_of_ne {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain)
    (hne : standardRiemannWave2 a (laxIntersectionState a uL uR) uR 0 ≠
      laxIntersectionState a uL uR) :
    (standardRiemannWave2 a (laxIntersectionState a uL uR) uR 0).2 < 0 := by
  set m := laxIntersectionState a uL uR
  have hv_neg : velocity uR < 0 → uR.2 < 0 := fun h ↦ by
    rw [velocity_def, div_neg_iff] at h
    exact h.elim (fun x ↦ absurd (sd_pos huR) x.2.not_gt) (·.1)
  rw [standardRiemannWave2_def] at hne ⊢; split_ifs at hne ⊢ with hle hc1 hc2 hs
  any_goals exact absurd rfl hne
  · rw [rarefactionFan2State_def]
    exact mul_neg_of_neg_of_pos (by linarith) (rarefactionFan2Rho_pos huR 0)
  · exact hv_neg (by rw [charSpeed_two] at hc2; linarith [not_lt.mp hc2])
  · exact hv_neg (by
      have h2 := ((laxWave2_speed_sep ha huL huR).2 (not_le.mp hle)).1
      rw [charSpeed_two] at h2; linarith [not_lt.mp hs])
/-- Proposition 2.8 (`p:Leprous`, upper bound): `standardZeroFlow a uL uR ≤ demandFlow a uL`. -/
theorem standardZeroFlow_le_demandFlow {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain) :
    standardZeroFlow a uL uR ≤ demandFlow a uL := by
  set m := laxIntersectionState a uL uR
  have hmid_le : m.2 ≤ maxFlowQ a uL :=
    fl_eq (mid_fl ha huL huR) ▸ forwardLaxCurve_one_le_maxFlowQ ha huL (sd_pos (mid_sd ha huL huR))
  have hw2_le : ∀ M, m.2 ≤ M → 0 < M → (standardRiemannWave2 a m uR 0).2 ≤ M := fun M h1 h2 ↦ by
    by_cases heq : standardRiemannWave2 a m uR 0 = m; { rwa [heq] }
    exact ((standardRiemannWave2_zero_lt_of_ne ha huL huR heq).trans h2).le
  rw [standardZeroFlow_def, standardRiemannSolver_def]; dsimp only; by_cases hvel : velocity uL ≤ a
  · rw [demandFlow_eq_maxFlowQ_of_le ha huL hvel]; split_ifs with h1 hc1 hc2
    · exact snd_le_maxFlowQ ha huL
    · have hmem := (mem_forwardLaxGraph_iff _ _ _ _).mp
        (rarefactionFan1State_zero_mem_fl ha huL (not_lt.mp hc1))
      exact hmem.2 ▸ forwardLaxCurve_one_le_maxFlowQ ha huL hmem.1
    · exact hw2_le _ hmid_le (maxFlowQ_pos ha huL)
    · exact snd_le_maxFlowQ ha huL
    · exact hw2_le _ hmid_le (maxFlowQ_pos ha huL)
  · push Not at hvel; rw [demandFlow_of_ge hvel.le]
    have hc1 : 0 < charSpeed a 1 uL := by rw [charSpeed_one]; linarith
    by_cases h1 : m.1 ≤ uL.1; { rw [ite_eq_left h1, ite_eq_left hc1] }
    rw [ite_eq_right h1]; split_ifs with hs; { exact le_rfl }
    have hRH := shock1_rh_of_fl huL (mid_fl ha huL huR) (not_le.mp h1)
    exact hw2_le _ (by nlinarith [not_le.mp h1, not_lt.mp hs])
      (by rw [← demandFlow_of_ge hvel.le]; exact demandFlow_pos ha huL)
/-- Proposition 2.8 / Remark 2.9 (`p:Leprous`, `r:Leprous`): attainment of `demandFlow a uL`. -/
theorem exists_standardZeroFlow_eq_demandFlow {a : ℝ} (ha : 0 < a) {uL : ℝ × ℝ}
    (huL : uL ∈ stateDomain) : ∃ uR ∈ stateDomain, standardZeroFlow a uL uR = demandFlow a uL := by
  by_cases hvel : a ≤ velocity uL
  · refine ⟨uL, huL, ?_⟩
    rw [standardZeroFlow_def, demandFlow_of_ge hvel, standardRiemannSolver_def]
    dsimp only; rw [mid_eq_right ha huL huL (self_mem_fl huL), standardRiemannWave2_def]
    split_ifs <;> rfl
  · push Not at hvel; refine ⟨maxFlowState a uL, maxFlowState_mem_stateDomain ha huL, ?_⟩
    have hmem : maxFlowState a uL ∈ gammaMinus a uL := by
      rw [gammaMinus_def, mem_sep_iff]
      refine ⟨maxFlowState_mem_forwardLaxGraph ha huL, Or.inr ⟨hvel.le, ?_⟩⟩
      rw [maxFlowState_fst]; exact ⟨le_rfl, maxFlowRho_le_hatRho ha huL (maxFlowQ_pos ha huL).le⟩
    rw [standardZeroFlow_def,
      (gammaMinus_wave_structure ha huL (maxFlowState_mem_stateDomain ha huL) hmem).2.1 0 le_rfl,
      maxFlowState_snd, demandFlow_eq_maxFlowQ_of_le ha huL hvel.le]
private lemma gammaMinus_sd {a : ℝ} {uL u : ℝ × ℝ}
    (hu : u ∈ gammaMinus a uL) : u ∈ stateDomain := by
  rw [gammaMinus_def, mem_sep_iff, mem_forwardLaxGraph_iff] at hu
  exact mem_stateDomain_iff.mpr hu.1.1
/-- Boundary demand bound `\eqref{e:Periphery}`: `u ∈ gammaMinus a uL → u.2 ≤ demandFlow a uL`. -/
theorem snd_le_demandFlow_of_mem_gammaMinus {a : ℝ} (ha : 0 < a) {uL u : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (hu : u ∈ gammaMinus a uL) : u.2 ≤ demandFlow a uL :=
  (congrArg Prod.snd ((gammaMinus_wave_structure ha huL (gammaMinus_sd hu) hu).2.1 0
    le_rfl)).symm.trans_le ((standardZeroFlow_def a uL u) ▸
      standardZeroFlow_le_demandFlow ha huL (gammaMinus_sd hu))
/-- Remark 3.4(iii)a: `u ∈ gammaMinus a uL` yields left trace `u` at `0` and `u` on `[0, ∞)`. -/
theorem standardRiemannSolver_leftTrace_of_mem_gammaMinus {a : ℝ} (ha : 0 < a) {uL u : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (hu : u ∈ gammaMinus a uL) :
    leftTrace (standardRiemannSolver a uL u) 0 = u ∧
      ∀ ξ ≥ 0, standardRiemannSolver a uL u ξ = u :=
  ⟨((prop_korn_iff ha huL (gammaMinus_sd hu)).mpr hu).1,
    (gammaMinus_wave_structure ha huL (gammaMinus_sd hu) hu).2.1⟩
/-- Remark 3.4(iii)b: `u ∈ gammaPlus a uR` yields right trace `u` at `0` and `u` on `(-∞, 0)`. -/
theorem standardRiemannSolver_rightTrace_of_mem_gammaPlus {a : ℝ} (ha : 0 < a) {uR u : ℝ × ℝ}
    (huR : uR ∈ stateDomain) (hu : u ∈ gammaPlus a uR) :
    rightTrace (standardRiemannSolver a u uR) 0 = u ∧
      ∀ ξ < 0, standardRiemannSolver a u uR ξ = u := by
  have hu' : u ∈ stateDomain := by rw [gammaPlus_def, mem_sep_iff] at hu; exact hu.1
  refine ⟨((prop_loathe_iff ha huR hu').mpr hu).1, fun ξ hξ ↦ ?_⟩
  rw [gammaPlus_def, mem_sep_iff] at hu; rcases hu.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ((gammaPlus_wave_structure ha hu' huR).1 h1 h2).2 ξ hξ
  · exact ((gammaPlus_wave_structure ha hu' huR).2.1 h1 h2).2.2 ξ hξ
/-- Membership of `couplingLeftTrace a qc uL` in $\Gamma^-(u_\ell)$ for
$q_{\mathrm{c}} \in [0, \overline{Q}(u_\ell)]$. -/
theorem couplingLeftTrace_mem_gammaMinus {a qc : ℝ} (ha : 0 < a) {uL : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (hqc : qc ∈ Icc 0 (demandFlow a uL)) :
    couplingLeftTrace a qc uL ∈ gammaMinus a uL := by
  have hqc_bar : qc ≤ maxFlowQ a uL := hqc.2.trans (demandFlow_le_maxFlowQ ha huL)
  rw [couplingLeftTrace_def, gammaMinus_def, mem_sep_iff]; split_ifs with hsup
  · exact ⟨self_mem_fl huL, Or.inl ⟨hsup.1, Or.inl rfl⟩⟩
  · refine ⟨hatState_mem_forwardLaxGraph ha huL hqc_bar, ?_⟩; rw [hatState_fst]
    have hhat0 := (strictAntiOn_hatRho ha huL).antitoneOn (maxFlowQ_pos ha huL).le hqc_bar hqc.1
    by_cases hvel : a < velocity uL
    · have hlt : qc < uL.2 :=
        lt_of_le_of_ne (demandFlow_of_ge hvel.le ▸ hqc.2) fun h ↦ hsup ⟨hvel, h⟩
      exact Or.inl ⟨hvel, Or.inr
        ⟨strictAntiOn_hatRho ha huL hqc_bar (snd_le_maxFlowQ ha huL) hlt, hhat0⟩⟩
    · exact Or.inr ⟨not_lt.mp hvel, maxFlowRho_le_hatRho ha huL hqc_bar, hhat0⟩
/-- Remark 3.4(iv) (`e:ucpm` left): characterization of $u_{\mathrm{c}}^-$. -/
theorem mem_gammaMinus_and_snd_iff_eq_couplingLeftTrace {a qc : ℝ} (ha : 0 < a) {uL u : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (hqc : qc ∈ Icc 0 (demandFlow a uL)) :
    (u ∈ gammaMinus a uL ∧ u.2 = qc) ↔ u = couplingLeftTrace a qc uL := by
  have hqc_bar : qc ≤ maxFlowQ a uL := hqc.2.trans (demandFlow_le_maxFlowQ ha huL); constructor
  · rintro ⟨hu, rfl⟩
    have hu' := hu; rw [gammaMinus_def, mem_sep_iff, mem_forwardLaxGraph_iff] at hu'
    rw [couplingLeftTrace_def]; split_ifs with hsup
    · rcases hu'.2 with ⟨_, hsub | hIoc⟩ | ⟨hvelL, _⟩; · exact hsub
      · have hm := (uL_fst_lt_hatRho_snd_of_supersonic ha huL hsup.1).2
        have := strictAntiOn_forwardLaxCurve_one_Ici ha huL hm.le (hm.trans hIoc.1).le hIoc.1
        rw [forwardLaxCurve_one_hatRho ha huL (snd_le_maxFlowQ ha huL), ← hu'.1.2, hsup.2] at this
        exact absurd this (lt_irrefl _)
      · exact absurd hsup.1 hvelL.not_gt
    · have hge : maxFlowRho a uL ≤ u.1 := by
        rcases hu'.2 with ⟨hvelL, hsub | hIoc⟩ | ⟨_, hIcc⟩
        · exact absurd ⟨hvelL, by rw [hsub]⟩ hsup
        · exact ((uL_fst_lt_hatRho_snd_of_supersonic ha huL hvelL).2.trans hIoc.1).le
        · exact hIcc.1
      exact Prod.ext (hatState_fst a u.2 uL ▸ hatRho_unique_of_ge ha huL hqc_bar hge hu'.1.2.symm)
        (hatState_snd a u.2 uL).symm
  · rintro rfl; refine ⟨couplingLeftTrace_mem_gammaMinus ha huL hqc, ?_⟩
    rw [couplingLeftTrace_def]; split_ifs with h; exacts [h.2.symm, hatState_snd a qc uL]
/-- Remark 3.4(iv) velocity condition for $u_{\mathrm{c}}^-$: $v(u_{\mathrm{c}}^-) > a$ iff
$v(u_\ell) > a$ and $q_{\mathrm{c}} = q_\ell$. -/
theorem velocity_couplingLeftTrace_gt_iff {a qc : ℝ} (ha : 0 < a) {uL : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (hqc : qc ∈ Icc 0 (demandFlow a uL)) :
    a < velocity (couplingLeftTrace a qc uL) ↔ a < velocity uL ∧ qc = uL.2 := by
  have hqc_bar : qc ≤ maxFlowQ a uL := hqc.2.trans (demandFlow_le_maxFlowQ ha huL)
  rw [couplingLeftTrace_def]; split_ifs with hsup; { exact ⟨fun _ ↦ hsup, fun _ ↦ hsup.1⟩ }
  refine ⟨fun hgt ↦ absurd hgt (not_lt.mpr ?_), fun h ↦ absurd h hsup⟩
  by_cases hvel : velocity uL ≤ a
  · rcases eq_or_lt_of_le hqc_bar with rfl | hlt
    · have hst : hatState a (maxFlowQ a uL) uL = maxFlowState a uL := Prod.ext
        (by rw [hatState_fst, maxFlowState_fst, (hatRho_eq_maxFlowRho_iff ha huL le_rfl).mpr rfl])
        (by rw [hatState_snd, maxFlowState_snd])
      rw [hst, velocity_maxFlowState_of_le ha huL hvel]
    · exact (velocity_hatState_lt_of_le_of_lt ha huL hvel hlt).le
  · push Not at hvel
    have hlt : qc < uL.2 :=
      lt_of_le_of_ne (demandFlow_of_ge hvel.le ▸ hqc.2) fun h ↦ hsup ⟨hvel, h⟩
    have hanti := strictAntiOn_velocity_forwardLaxCurve_one ha huL
      (hatRho_pos ha huL (snd_le_maxFlowQ ha huL)) (hatRho_pos ha huL hqc_bar)
      (strictAntiOn_hatRho ha huL hqc_bar (snd_le_maxFlowQ ha huL) hlt); dsimp only at hanti
    rw [vel_hatState ha huL hqc_bar, vel_hatState ha huL (snd_le_maxFlowQ ha huL)] at hanti
    exact (hanti.trans (hatRho_snd_of_supersonic ha huL hvel)).le
/-- Membership of `couplingRightTrace a qc uR` in $\Gamma^+(u_r)$ for $q_{\mathrm{c}} \ge 0$. -/
theorem couplingRightTrace_mem_gammaPlus {a qc : ℝ} (ha : 0 < a) {uR : ℝ × ℝ}
    (huR : uR ∈ stateDomain) (hqc : 0 ≤ qc) :
    couplingRightTrace a qc uR ∈ gammaPlus a uR := by
  rw [couplingRightTrace_def, gammaPlus_def, mem_sep_iff]; split_ifs with hle
  · refine ⟨checkState_mem_stateDomain ha huR hqc, Or.inl ⟨⟨?_, ?_⟩, ?_⟩⟩
    · rw [checkState_fst]; exact (strictMonoOn_checkRho ha huR).monotoneOn le_rfl hqc hqc
    · rw [checkState_fst]; exact (checkRho_le_sonicRho_iff ha huR hqc).mpr hle
    · rw [checkState_snd, checkState_fst]; exact (backwardLaxCurve_two_checkRho ha huR hqc).symm
  · push Not at hle
    refine ⟨by rw [mem_stateDomain_iff]; exact div_pos ((sonicQ_pos ha huR).trans hle) ha,
      Or.inr ⟨by rw [sonicQ_def] at hle; exact (lt_div_iff₀' ha).mpr hle,
        by dsimp only; field_simp [ha.ne']⟩⟩
/-- Remark 3.4(iv) (`e:ucpm` right): characterization of $u_{\mathrm{c}}^+$. -/
theorem mem_gammaPlus_and_snd_iff_eq_couplingRightTrace {a qc : ℝ} (ha : 0 < a) {uR u : ℝ × ℝ}
    (huR : uR ∈ stateDomain) (hqc : 0 ≤ qc) :
    (u ∈ gammaPlus a uR ∧ u.2 = qc) ↔ u = couplingRightTrace a qc uR := by
  constructor
  · rintro ⟨hu, rfl⟩; rw [gammaPlus_def, mem_sep_iff] at hu; rw [couplingRightTrace_def]
    split_ifs with hle
    · rcases hu.2 with ⟨_, hbl⟩ | ⟨hgt, _⟩
      · exact Prod.ext (checkState_fst a u.2 uR ▸
          checkRho_unique ha huR hqc (sd_pos hu.1) hbl.symm) (checkState_snd a u.2 uR).symm
      · rw [sonicQ_def] at hle; linarith [mul_lt_mul_of_pos_left hgt ha]
    · push Not at hle; rcases hu.2 with ⟨hIcc, hbl⟩ | ⟨_, hq⟩
      · have hle_a : backwardLaxCurve a 2 uR u.1 ≤ a * u.1 := not_lt.mp fun hlt ↦
          hIcc.2.not_gt ((sonic_lt_backwardLaxCurve_two_iff ha huR (sd_pos hu.1)).mp hlt)
        rw [sonicQ_def] at hle; linarith [mul_le_mul_of_nonneg_left hIcc.2 ha.le]
      · exact Prod.ext (by rw [hq, mul_div_cancel_left₀ _ ha.ne']) rfl
  · rintro rfl; refine ⟨couplingRightTrace_mem_gammaPlus ha huR hqc, ?_⟩
    rw [couplingRightTrace_def]; split_ifs <;> simp [checkState_snd]
/-- Non-supersonic outflow property of $u_{\mathrm{c}}^+$: $v(u_{\mathrm{c}}^+) \le a$. -/
theorem velocity_couplingRightTrace_le {a qc : ℝ} (ha : 0 < a) {uR : ℝ × ℝ}
    (huR : uR ∈ stateDomain) (hqc : 0 ≤ qc) : velocity (couplingRightTrace a qc uR) ≤ a := by
  have hmem := couplingRightTrace_mem_gammaPlus ha huR hqc
  exact ((prop_loathe_iff ha huR (by rw [gammaPlus_def, mem_sep_iff] at hmem; exact hmem.1)).mpr
    hmem).2.2

end Papers.arxiv_2610_18242
