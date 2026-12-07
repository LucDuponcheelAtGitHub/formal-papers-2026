module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, David Simmons, "Well and
   badly approximable sets, and rapid winning", arXiv:2608.25349v2,
   https://arxiv.org/abs/2608.25349v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25349.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2608_25349.AuxiliaryStrategy
import Papers.arxiv_2608_25349.DefaultStrategy
import Papers.arxiv_2608_25349.LatticeGrid
import Papers.arxiv_2608_25349.OneStepDefault
import Papers.arxiv_2608_25349.SL2Dynamics

/-!
# Combined Four-Mode Strategy for Strong $\Psi$-Rapid Winning

This module implements and verifies the combined four-mode winning strategy for Alice in the
strong $\Psi$-rapid game (Subsection 4.3, `\label{subsec:completion}` of `arXiv:2608.25349`),
stitching together the interleaved homogeneous/inhomogeneous default strategy (`DefaultStrategy`),
the auxiliary cusp-entry move (`AuxiliaryStrategy`), and the sign-aligned cusp-recovery step
(`OneStepDefault`).

## Main declarations

- `denomWindowInf_nonneg` and `rapidGaugeOfApprox_nonneg`: nonnegativity of the denominator-window
  infimum and rapid gauge.
- `exists_pos_denomWindowInf` and `exists_pos_rapidGaugeOfApprox`: eventual positivity of
  `denomWindowInf` and `rapidGaugeOfApprox` for every positive approximation function $\psi$.
- `isStrongPsiRapidWinningOn_wellApprox_inter_inhomBad`: for fixed $0 < \alpha < 1/4$ and
  $0 < \beta < 1$, constructs universal constants $0 < a < b$ and $c_* > 0$ such that
  $\mathcal{W}(\psi) \cap \Bad^\gamma$ is strong $(\Psi_\psi, \alpha, \beta)$-rapid winning on
  every target set $I_0 \subseteq \mathbb{R}$, for every non-integer shift $\gamma \in \mathbb{R}$
  and every positive $\psi : \mathbb{N} \to (0, \infty)$.

## Source correspondence

- Subsection 4.3 (`\label{subsec:completion}`): combined strategy, cusp-exit induction,
  default-interleaved recovery segments, case split on finitely vs. infinitely many auxiliary
  moves, and continuous-time inhomogeneous grid avoidance via Dani's correspondence.

## Axioms

All results in this module are proved under standard Lean axioms.
-/

public section

open Filter Metric Set Topology
open scoped MatrixGroups

namespace Papers.arxiv_2608_25349

/-! ### Gauge Positivity -/

section GaugePositivity

/-- Nonnegativity of `denomWindowInf ψ a b Q` whenever $\psi \ge 0$ on $\mathbb{N}_{\ge 1}$. -/
theorem denomWindowInf_nonneg {ψ : ℕ → ℝ} (hψ : ∀ q, 1 ≤ q → 0 ≤ ψ q) (a b Q : ℝ) :
    0 ≤ denomWindowInf ψ a b Q := by
  rw [denomWindowInf_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨q, hq1, _, _, rfl⟩
  exact mul_nonneg (Nat.cast_nonneg q) (hψ q hq1)

/-- Nonnegativity of `rapidGaugeOfApprox ψ a b cStar ρ` whenever $c_* \ge 0$ and $\psi \ge 0$ on
$\mathbb{N}_{\ge 1}$. -/
theorem rapidGaugeOfApprox_nonneg {ψ : ℕ → ℝ} (hψ : ∀ q, 1 ≤ q → 0 ≤ ψ q)
    {a b cStar : ℝ} (hc : 0 ≤ cStar) (ρ : ℝ) :
    0 ≤ rapidGaugeOfApprox ψ a b cStar ρ := by
  rw [rapidGaugeOfApprox_def]
  exact mul_nonneg hc (denomWindowInf_nonneg hψ a b _)

/-- Whenever $0 < a < b$ and $\psi(q) > 0$ for all $q \ge 1$, the denominator-window infimum
$\Phi_\psi(Q)$ is strictly positive for all sufficiently large $Q$. -/
theorem exists_pos_denomWindowInf {ψ : ℕ → ℝ} (hψ : ∀ q, 1 ≤ q → 0 < ψ q)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ Q₁ > (0 : ℝ), ∀ Q : ℝ, Q₁ ≤ Q → 0 < denomWindowInf ψ a b Q := by
  have hba : 0 < b - a := sub_pos.mpr hab
  refine ⟨max (2 / a) (2 / (b - a)), lt_of_lt_of_le (div_pos two_pos ha) (le_max_left _ _),
    fun Q hQ ↦ ?_⟩
  have hQa : 2 / a ≤ Q := (le_max_left _ _).trans hQ
  have hQba : 2 / (b - a) ≤ Q := (le_max_right _ _).trans hQ
  have haQ_ge : 2 ≤ a * Q := by have := (div_le_iff₀ ha).mp hQa; linarith
  have hbaQ_ge : 2 ≤ (b - a) * Q := by have := (div_le_iff₀ hba).mp hQba; linarith
  let q₀ : ℕ := Nat.ceil (a * Q)
  have hq₀a : a * Q ≤ (q₀ : ℝ) := Nat.le_ceil (a * Q)
  have hq₀b : (q₀ : ℝ) ≤ b * Q := by
    have hlt : (q₀ : ℝ) < a * Q + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hq₀1 : 1 ≤ q₀ := by
    have : (1 : ℝ) ≤ (q₀ : ℝ) := by linarith
    exact_mod_cast this
  let S : Set ℝ :=
    {y : ℝ | ∃ q : ℕ, 1 ≤ q ∧ a * Q ≤ (q : ℝ) ∧ (q : ℝ) ≤ b * Q ∧ y = (q : ℝ) * ψ q}
  have hSne : S.Nonempty := ⟨(q₀ : ℝ) * ψ q₀, q₀, hq₀1, hq₀a, hq₀b, rfl⟩
  have hSfin : S.Finite := by
    refine ((Set.finite_Iic (Nat.floor (b * Q))).image (fun q : ℕ ↦ (q : ℝ) * ψ q)).subset ?_
    rintro _ ⟨q, _, _, hqb, rfl⟩
    exact ⟨q, Nat.le_floor hqb, rfl⟩
  rcases hSfin.isClosed.csInf_mem hSne hSfin.bddBelow with ⟨q, hq1, _, _, hEq⟩
  rw [denomWindowInf_def, hEq]
  exact mul_pos (Nat.cast_pos.mpr (by omega)) (hψ q hq1)

/-- Whenever $0 < a < b$, $c_* > 0$, and $\psi(q) > 0$ for all $q \ge 1$, the rapid gauge
`rapidGaugeOfApprox ψ a b cStar` is strictly positive on $(0, \rho_1]$ for some $\rho_1 > 0$. -/
theorem exists_pos_rapidGaugeOfApprox {ψ : ℕ → ℝ} (hψ : ∀ q, 1 ≤ q → 0 < ψ q)
    {a b cStar : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < cStar) :
    ∃ ρ₁ > (0 : ℝ), ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₁ → 0 < rapidGaugeOfApprox ψ a b cStar ρ := by
  obtain ⟨Q₁, hQ₁, hpos⟩ := exists_pos_denomWindowInf hψ ha hab
  refine ⟨Q₁ ^ (-2 : ℝ), Real.rpow_pos_of_pos hQ₁ (-2), fun ρ hρ hρ₁ ↦ ?_⟩
  rw [rapidGaugeOfApprox_def]
  have hQ_ge : Q₁ ≤ ρ ^ (-(1 / 2 : ℝ)) := by
    have hpow : (Q₁ ^ (-2 : ℝ)) ^ (-(1 / 2 : ℝ)) = Q₁ := by
      rw [← Real.rpow_mul hQ₁.le]; norm_num
    calc Q₁ = (Q₁ ^ (-2 : ℝ)) ^ (-(1 / 2 : ℝ)) := hpow.symm
      _ ≤ ρ ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_nonpos hρ hρ₁ (by norm_num)
  exact mul_pos hc (hpos _ hQ_ge)

end GaugePositivity

/-! ### Dynamics and Legality Helpers -/

section DynamicsHelpers

private theorem legalPlay_bob_pos {α β : ℝ} {I₀ : Set ℝ} {B : ℕ → BobMove ℝ}
    {A : ℕ → AliceMove ℝ} (hplay : IsLegalPlay α β I₀ B A) (n : ℕ) :
    0 < (B n).radius ∧ 0 < (B n).alpha ∧ (B n).alpha < α := by
  rcases isLegalPlay_iff.mp hplay with ⟨h0, _, hB⟩
  rcases n with _ | n
  · have h0' := isLegalBobInit_iff.mp h0
    exact ⟨h0'.2.1, h0'.2.2.1, h0'.2.2.2⟩
  · have hB' := isLegalBobNext_iff.mp (hB n)
    exact ⟨hB'.2.2.1, hB'.2.2.2.1, hB'.2.2.2.2⟩

private theorem legalPlay_bobNext {α β : ℝ} {I₀ : Set ℝ} {B : ℕ → BobMove ℝ}
    {A : ℕ → AliceMove ℝ} (hplay : IsLegalPlay α β I₀ B A) (n : ℕ) :
    IsLegalBobNext α β (A n) (B (n + 1)) :=
  (isLegalPlay_iff.mp hplay).2.2 n

/-- Initial state discreteness for any center $x_0$, radius $\rho_0$, and non-integer shift
$\gamma \notin \mathbb{Z}$. -/
private theorem exists_initial_state_bounds {x₀ ρ₀ γ : ℝ} (hγ : ∀ m : ℤ, γ ≠ (m : ℝ)) :
    ∃ θ₀ θ'₀ : ℝ, 0 < θ₀ ∧ 0 < θ'₀ ∧
      ballHomState x₀ ρ₀ ∈ InHomCompact θ₀ ∧
      ballInhomState γ x₀ ρ₀ ∈ InGridAvoidance θ'₀ := by
  let t₀ : ℝ := ballFlowTime ρ₀
  have hdist_pos : 0 < Real.distInt γ := by
    refine lt_of_le_of_ne (Real.distInt_nonneg γ) (Ne.symm ?_)
    rw [ne_eq, Real.distInt_eq_zero_iff]
    rintro ⟨m, rfl⟩
    exact hγ m rfl
  refine ⟨min (Real.exp t₀) (Real.exp (-t₀)),
    min (Real.exp t₀ * Real.distInt γ) (Real.exp (-t₀)),
    lt_min (Real.exp_pos t₀) (Real.exp_pos (-t₀)),
    lt_min (mul_pos (Real.exp_pos t₀) hdist_pos) (Real.exp_pos (-t₀)), ?_, ?_⟩
  · rw [ballHomState_def]; exact homLattice_flow_mem_inHomCompact x₀ t₀
  · rw [ballInhomState_def]; exact inhomGrid_flow_mem_inGridAvoidance x₀ γ t₀

/-- Continuous-time inhomogeneous grid avoidance across any default-sized step. -/
private theorem continuous_avoidance_of_mem_ball {α β γ r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) {bm bm' : BobMove ℝ} {xInf t : ℝ}
    (hbm : 0 < bm.radius) (hx : xInf ∈ bm.toSet) (hβrad : β * α * bm.radius ≤ bm'.radius)
    (ht0 : ballFlowTime bm.radius ≤ t) (ht1 : t ≤ ballFlowTime bm'.radius)
    (hH : ballInhomState γ bm.center bm.radius ∈ InGridAvoidance r) :
    (diagFlow t • inhomGrid xInf γ) ∈ InGridAvoidance (r * Real.sqrt (β * α) / 2) := by
  obtain ⟨τ, w, _, _, _, _, hgrid, hlow⟩ :=
    exists_intermediate_matrix_of_mem_ball hα0 hα1 hβ0 hβ1 hbm hx hβrad ht0 ht1
  refine mem_inGridAvoidance_iff.mpr fun u hu ↦ ?_
  rw [hgrid γ] at hu
  let M : SL(2, ℝ) := diagFlow τ * horocycle w
  have hv : memGrid (ballInhomState γ bm.center bm.radius) (M⁻¹.1.mulVec u) :=
    (memGrid_smul_iff_inv M (ballInhomState γ bm.center bm.radius) u).mp hu
  have hnorm_v : r ≤ ‖M⁻¹.1.mulVec u‖ := mem_inGridAvoidance_iff.mp hH _ hv
  have hMu : M.1.mulVec (M⁻¹.1.mulVec u) = u := by
    rw [← sl2_mulVec_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
  have hbd := hlow (M⁻¹.1.mulVec u)
  rw [hMu, inv_div] at hbd
  calc r * Real.sqrt (β * α) / 2
      = (Real.sqrt (β * α) / 2) * r := by ring
    _ ≤ (Real.sqrt (β * α) / 2) * ‖M⁻¹.1.mulVec u‖ :=
        mul_le_mul_of_nonneg_left hnorm_v (by positivity)
    _ ≤ ‖u‖ := hbd

end DynamicsHelpers

/-! ### Four-Mode Combined Strategy Construction -/

section CombinedStrategyDef

/-- Internal mode of Alice's four-mode combined strategy. -/
private inductive StratMode
  | init (k : ℕ)
  | ready (j k : ℕ)
  | cusp (j : ℕ)
  | recover (j k : ℕ)

/-- Count of auxiliary moves played prior to the current mode. -/
private def StratMode.idx : StratMode → ℕ
  | .init _ => 0
  | .ready j _ => j
  | .cusp j => j
  | .recover j _ => j

private noncomputable def stratA (α β : ℝ) : ℝ := auxDenomLow (defaultHomZeta α β)
private noncomputable def stratB (α β : ℝ) : ℝ := auxDenomHigh (defaultHomZeta α β)
private noncomputable def stratCStar (α β : ℝ) : ℝ :=
  1 / (100 * auxApproxConst (defaultHomZeta α β))
private noncomputable def stratGauge (α β : ℝ) (ψ : ℕ → ℝ) (ρ : ℝ) : ℝ :=
  rapidGaugeOfApprox ψ (stratA α β) (stratB α β) (stratCStar α β) ρ
private noncomputable def stratW0 (α β : ℝ) : ℝ :=
  auxWedgeSepBound (defaultHomZeta α β) (defaultInhomZeta α β)
private noncomputable def stratEtaAux (α β : ℝ) : ℝ :=
  stratW0 α β * Real.sqrt β / (4 * stratB α β)
private noncomputable def stratThetaExit (α β : ℝ) : ℝ :=
  min (min (1 / 2) (1 / oneStepNormBound α β))
    (defaultHomZeta α β * β / (8 * stratB α β))
private noncomputable def stratThetaPrimeExit (α β : ℝ) : ℝ :=
  min (stratW0 α β / oneStepNormBound α β) (stratEtaAux α β)

private theorem stratThetaExit_pos {α β : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β) :
    0 < stratThetaExit α β := by
  have hζ := defaultHomZeta_pos hα0 hβ0
  exact lt_min (lt_min (by norm_num) (div_pos one_pos (oneStepNormBound_pos hα0 hβ0)))
    (div_pos (mul_pos hζ hβ0) (mul_pos (by norm_num) (auxDenomHigh_pos hζ)))

private theorem stratEtaAux_pos {α β : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β) :
    0 < stratEtaAux α β := by
  have hζ := defaultHomZeta_pos hα0 hβ0
  exact div_pos (mul_pos (auxWedgeSepBound_pos hζ (defaultInhomZeta_pos hα0 hβ0))
    (Real.sqrt_pos.mpr hβ0)) (mul_pos (by norm_num) (auxDenomHigh_pos hζ))

private theorem stratThetaPrimeExit_pos {α β : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β) :
    0 < stratThetaPrimeExit α β := by
  have hζ := defaultHomZeta_pos hα0 hβ0
  exact lt_min (div_pos (auxWedgeSepBound_pos hζ (defaultInhomZeta_pos hα0 hβ0))
    (oneStepNormBound_pos hα0 hβ0)) (stratEtaAux_pos hα0 hβ0)

private def inZeta (α β γ : ℝ) (bm : BobMove ℝ) : Prop :=
  ballHomState bm.center bm.radius ∈ InHomCompact (defaultHomZeta α β) ∧
    ballInhomState γ bm.center bm.radius ∈ InGridAvoidance (defaultInhomZeta α β)

private def inThetaExit (α β : ℝ) (bm : BobMove ℝ) : Prop :=
  ballHomState bm.center bm.radius ∈ InHomCompact (stratThetaExit α β)

private noncomputable def defaultMove (α γ : ℝ) (k : ℕ) (bm : BobMove ℝ) : AliceMove ℝ :=
  if k % 2 = 0 then homDefaultAliceMove α bm else inhomDefaultAliceMove α γ bm

private theorem defaultMove_radius (α γ : ℝ) (k : ℕ) (bm : BobMove ℝ) :
    (defaultMove α γ k bm).radius = α * bm.radius := by
  unfold defaultMove
  split_ifs <;> simp [homDefaultAliceMove_def, inhomDefaultAliceMove_def]

private theorem isLegalAliceStep_defaultMove {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (γ : ℝ)
    (k : ℕ) {bm : BobMove ℝ} (hr : 0 < bm.radius) (hba : bm.alpha < α) :
    IsLegalAliceStep bm (defaultMove α γ k bm) := by
  unfold defaultMove
  split_ifs
  · exact isLegalAliceStep_homDefault hα0 hα1 hr hba
  · exact isLegalAliceStep_inhomDefault hα0 hα1 γ hr hba

private noncomputable def stepReady (α β γ : ℝ) (ψ : ℕ → ℝ) (j k : ℕ) (bm : BobMove ℝ) :
    AliceMove ℝ × StratMode :=
  let _ := Classical.propDecidable
  if inZeta α β γ bm ∧ bm.alpha ≤ (1 / ((j + 1 : ℝ) ^ 2)) * stratGauge α β ψ bm.radius then
    (auxAliceMove (defaultHomZeta α β) (defaultInhomZeta α β) γ bm, .cusp (j + 1))
  else
    (defaultMove α γ k bm, .ready j (k + 1))

private noncomputable def stepRecover (α β γ : ℝ) (ψ : ℕ → ℝ) (j k : ℕ) (bm : BobMove ℝ) :
    AliceMove ℝ × StratMode :=
  let _ := Classical.propDecidable
  if inZeta α β γ bm then stepReady α β γ ψ j 0 bm
  else (defaultMove α γ k bm, .recover j (k + 1))

private noncomputable def combinedStep (α β γ : ℝ) (ψ : ℕ → ℝ) (mode : StratMode)
    (bm : BobMove ℝ) : AliceMove ℝ × StratMode :=
  let _ := Classical.propDecidable
  match mode with
  | .init k =>
      if inZeta α β γ bm then stepReady α β γ ψ 0 0 bm
      else (defaultMove α γ k bm, .init (k + 1))
  | .ready j k => stepReady α β γ ψ j k bm
  | .cusp j =>
      if inThetaExit α β bm then stepRecover α β γ ψ j 0 bm
      else (homDefaultAliceMove α bm, .cusp j)
  | .recover j k => stepRecover α β γ ψ j k bm

private def isAuxStep (α β γ : ℝ) (ψ : ℕ → ℝ) (mode : StratMode) (bm : BobMove ℝ) : Prop :=
  match mode with
  | .init _ =>
      inZeta α β γ bm ∧ bm.alpha ≤ (1 / ((0 + 1 : ℝ) ^ 2)) * stratGauge α β ψ bm.radius
  | .ready j _ =>
      inZeta α β γ bm ∧ bm.alpha ≤ (1 / ((j + 1 : ℝ) ^ 2)) * stratGauge α β ψ bm.radius
  | .cusp j =>
      inThetaExit α β bm ∧ inZeta α β γ bm ∧
        bm.alpha ≤ (1 / ((j + 1 : ℝ) ^ 2)) * stratGauge α β ψ bm.radius
  | .recover j _ =>
      inZeta α β γ bm ∧ bm.alpha ≤ (1 / ((j + 1 : ℝ) ^ 2)) * stratGauge α β ψ bm.radius

private noncomputable def combinedRun (α β γ : ℝ) (ψ : ℕ → ℝ) :
    (n : ℕ) → (Fin (n + 1) → BobMove ℝ) → AliceMove ℝ × StratMode
  | 0, B => combinedStep α β γ ψ (.init 0) (B 0)
  | n + 1, B =>
      combinedStep α β γ ψ (combinedRun α β γ ψ n (fun i ↦ B i.castSucc)).2
        (B (Fin.last (n + 1)))

private noncomputable def combinedStrategy (α β γ : ℝ) (ψ : ℕ → ℝ) : AliceStrategy ℝ :=
  fun n B _ ↦ (combinedRun α β γ ψ n B).1

private noncomputable def modeSeq (α β γ : ℝ) (ψ : ℕ → ℝ) (B : ℕ → BobMove ℝ) :
    ℕ → StratMode
  | 0 => .init 0
  | n + 1 => (combinedStep α β γ ψ (modeSeq α β γ ψ B n) (B n)).2

private theorem combinedRun_eq_combinedStep (α β γ : ℝ) (ψ : ℕ → ℝ) (B : ℕ → BobMove ℝ) :
    ∀ n : ℕ, combinedRun α β γ ψ n (fun i : Fin (n + 1) ↦ B i) =
      combinedStep α β γ ψ (modeSeq α β γ ψ B n) (B n)
  | 0 => rfl
  | n + 1 => by
      simp only [combinedRun, modeSeq, Fin.val_castSucc, Fin.val_last]
      rw [combinedRun_eq_combinedStep α β γ ψ B n]

private theorem aliceMovesOfSeq_combinedStrategy (α β γ : ℝ) (ψ : ℕ → ℝ)
    (B : ℕ → BobMove ℝ) (n : ℕ) :
    aliceMovesOfSeq (combinedStrategy α β γ ψ) B n =
      (combinedStep α β γ ψ (modeSeq α β γ ψ B n) (B n)).1 := by
  rw [aliceMovesOfSeq_apply, combinedStrategy, combinedRun_eq_combinedStep]

private theorem isLegalAliceStep_stepReady {α β : ℝ} (hα0 : 0 < α) (hα4 : α < 1 / 4)
    (hβ0 : 0 < β) (γ : ℝ) (ψ : ℕ → ℝ) (j k : ℕ) {bm : BobMove ℝ}
    (hr : 0 < bm.radius) (hba0 : 0 < bm.alpha) (hba : bm.alpha < α) :
    IsLegalAliceStep bm (stepReady α β γ ψ j k bm).1 := by
  classical
  unfold stepReady
  split_ifs with h
  · exact isLegalAliceStep_aux (defaultHomZeta_pos hα0 hβ0) hr hba0 (hba.trans hα4) h.1.1 h.1.2
  · exact isLegalAliceStep_defaultMove hα0 (by linarith) γ k hr hba

private theorem isLegalAliceStep_stepRecover {α β : ℝ} (hα0 : 0 < α) (hα4 : α < 1 / 4)
    (hβ0 : 0 < β) (γ : ℝ) (ψ : ℕ → ℝ) (j k : ℕ) {bm : BobMove ℝ}
    (hr : 0 < bm.radius) (hba0 : 0 < bm.alpha) (hba : bm.alpha < α) :
    IsLegalAliceStep bm (stepRecover α β γ ψ j k bm).1 := by
  classical
  unfold stepRecover
  split_ifs
  · exact isLegalAliceStep_stepReady hα0 hα4 hβ0 γ ψ j 0 hr hba0 hba
  · exact isLegalAliceStep_defaultMove hα0 (by linarith) γ k hr hba

private theorem isLegalAliceStep_combinedStep {α β : ℝ} (hα0 : 0 < α) (hα4 : α < 1 / 4)
    (hβ0 : 0 < β) (γ : ℝ) (ψ : ℕ → ℝ) (mode : StratMode) {bm : BobMove ℝ}
    (hr : 0 < bm.radius) (hba0 : 0 < bm.alpha) (hba : bm.alpha < α) :
    IsLegalAliceStep bm (combinedStep α β γ ψ mode bm).1 := by
  classical
  cases mode with
  | init k =>
      simp only [combinedStep]
      split_ifs
      · exact isLegalAliceStep_stepReady hα0 hα4 hβ0 γ ψ 0 0 hr hba0 hba
      · exact isLegalAliceStep_defaultMove hα0 (by linarith) γ k hr hba
  | ready j k => exact isLegalAliceStep_stepReady hα0 hα4 hβ0 γ ψ j k hr hba0 hba
  | cusp j =>
      simp only [combinedStep]
      split_ifs
      · exact isLegalAliceStep_stepRecover hα0 hα4 hβ0 γ ψ j 0 hr hba0 hba
      · exact isLegalAliceStep_homDefault hα0 (by linarith) hr hba
  | recover j k => exact isLegalAliceStep_stepRecover hα0 hα4 hβ0 γ ψ j k hr hba0 hba

private theorem isLegalAliceStrategy_combinedStrategy {α β : ℝ} (hα0 : 0 < α) (hα4 : α < 1 / 4)
    (hβ0 : 0 < β) (γ : ℝ) (ψ : ℕ → ℝ) (I₀ : Set ℝ) :
    IsLegalAliceStrategy α β I₀ (combinedStrategy α β γ ψ) := by
  rw [isLegalAliceStrategy_iff]
  intro n B A h0 _ hB
  have hbm : 0 < (B (Fin.last n)).radius ∧ 0 < (B (Fin.last n)).alpha ∧
      (B (Fin.last n)).alpha < α := by
    rcases n with _ | n
    · have h0' := isLegalBobInit_iff.mp h0
      exact ⟨h0'.2.1, h0'.2.2.1, h0'.2.2.2⟩
    · have hlast := isLegalBobNext_iff.mp (hB (Fin.last n))
      exact ⟨hlast.2.2.1, hlast.2.2.2.1, hlast.2.2.2.2⟩
  rcases n with _ | n
  · exact isLegalAliceStep_combinedStep hα0 hα4 hβ0 γ ψ (.init 0) hbm.1 hbm.2.1 hbm.2.2
  · exact isLegalAliceStep_combinedStep hα0 hα4 hβ0 γ ψ _ hbm.1 hbm.2.1 hbm.2.2

private theorem combinedStep_of_isAuxStep {α β γ : ℝ} {ψ : ℕ → ℝ} {mode : StratMode}
    {bm : BobMove ℝ} (haux : isAuxStep α β γ ψ mode bm) :
    inZeta α β γ bm ∧
      bm.alpha ≤ (1 / ((mode.idx + 1 : ℝ) ^ 2)) * stratGauge α β ψ bm.radius ∧
      (combinedStep α β γ ψ mode bm).1 =
        auxAliceMove (defaultHomZeta α β) (defaultInhomZeta α β) γ bm ∧
      (combinedStep α β γ ψ mode bm).2 = .cusp (mode.idx + 1) := by
  classical
  cases mode with
  | init k =>
      rcases haux with ⟨hz, hle⟩
      have hcond : inZeta α β γ bm ∧
          bm.alpha ≤ (1 / (((0 : ℕ) : ℝ) + 1) ^ 2) * stratGauge α β ψ bm.radius := by
        simpa using And.intro hz hle
      refine ⟨hz, by simpa [StratMode.idx] using hle, ?_, ?_⟩ <;>
        · simp only [combinedStep, stepReady, StratMode.idx]; split_ifs; rfl
  | ready j k =>
      rcases haux with ⟨hz, hle⟩
      have hcond : inZeta α β γ bm ∧
          bm.alpha ≤ (1 / ((j + 1 : ℝ) ^ 2)) * stratGauge α β ψ bm.radius := ⟨hz, hle⟩
      refine ⟨hz, hle, ?_, ?_⟩ <;>
        · simp only [combinedStep, stepReady, StratMode.idx]; split_ifs; rfl
  | cusp j =>
      rcases haux with ⟨ht, hz, hle⟩
      have hcond : inZeta α β γ bm ∧
          bm.alpha ≤ (1 / ((j + 1 : ℝ) ^ 2)) * stratGauge α β ψ bm.radius := ⟨hz, hle⟩
      refine ⟨hz, hle, ?_, ?_⟩ <;>
        · simp only [combinedStep, stepRecover, stepReady, StratMode.idx]; split_ifs; rfl
  | recover j k =>
      rcases haux with ⟨hz, hle⟩
      have hcond : inZeta α β γ bm ∧
          bm.alpha ≤ (1 / ((j + 1 : ℝ) ^ 2)) * stratGauge α β ψ bm.radius := ⟨hz, hle⟩
      refine ⟨hz, hle, ?_, ?_⟩ <;>
        · simp only [combinedStep, stepRecover, stepReady, StratMode.idx]; split_ifs; rfl

private theorem combinedStep_of_not_isAuxStep {α β γ : ℝ} {ψ : ℕ → ℝ} {mode : StratMode}
    {bm : BobMove ℝ} (hnaux : ¬ isAuxStep α β γ ψ mode bm) :
    (combinedStep α β γ ψ mode bm).1.radius = α * bm.radius ∧
      (combinedStep α β γ ψ mode bm).2.idx = mode.idx := by
  classical
  cases mode with
  | init k =>
      simp only [isAuxStep] at hnaux
      simp only [combinedStep, stepReady]
      split_ifs with hz hcond
      · exact False.elim (hnaux (by simpa using hcond))
      · exact ⟨defaultMove_radius α γ 0 bm, rfl⟩
      · exact ⟨defaultMove_radius α γ k bm, rfl⟩
  | ready j k =>
      simp only [isAuxStep] at hnaux
      simp only [combinedStep, stepReady]
      split_ifs
      · exact ⟨defaultMove_radius α γ k bm, rfl⟩
  | cusp j =>
      simp only [isAuxStep] at hnaux
      simp only [combinedStep, stepRecover, stepReady]
      split_ifs with ht hz hcond
      · exact False.elim (hnaux ⟨ht, hcond.1, hcond.2⟩)
      · exact ⟨defaultMove_radius α γ 0 bm, rfl⟩
      · exact ⟨defaultMove_radius α γ 0 bm, rfl⟩
      · exact ⟨by rw [homDefaultAliceMove_def], rfl⟩
  | recover j k =>
      simp only [isAuxStep] at hnaux
      simp only [combinedStep, stepRecover, stepReady]
      split_ifs
      · exact ⟨defaultMove_radius α γ 0 bm, rfl⟩
      · exact ⟨defaultMove_radius α γ k bm, rfl⟩

end CombinedStrategyDef

/-! ### Phase Analysis and Global Inductive Invariant -/

section PhaseAnalysis

/-- Global inductive invariant maintained at every stage $n \ge n_{\mathrm{init}}$. -/
private def GoodState (α β γ : ℝ) (ψ : ℕ → ℝ) (B : ℕ → BobMove ℝ) (n : ℕ) : Prop :=
  let A := aliceMovesOfSeq (combinedStrategy α β γ ψ) B
  match modeSeq α β γ ψ B n with
  | .init _ => inZeta α β γ (B n)
  | .cusp _ =>
      ballInhomState γ (B n).center (B n).radius ∈ InGridAvoidance (stratThetaPrimeExit α β) ∧
      (inThetaExit α β (B n) ∨
        ∃ a : Fin 2 → ℝ,
          IsPrimitiveLatticeVec (ballHomState (B n).center (B n).radius) a ∧
          ‖a‖ < 1 / 2 ∧
          stratW0 α β ≤ wedgeSep a (ballInhomState γ (B n).center (B n).radius))
  | .recover _ k =>
      1 ≤ k ∧ k ≤ n ∧
      inThetaExit α β (B (n - k)) ∧
      ballInhomState γ (B (n - k)).center (B (n - k)).radius ∈
        InGridAvoidance (stratThetaPrimeExit α β) ∧
      ∀ m < k, A (n - k + m) = defaultMove α γ m (B (n - k + m))
  | .ready _ k =>
      1 ≤ k ∧ k ≤ n ∧
      inZeta α β γ (B (n - k)) ∧
      ∀ m < k, A (n - k + m) = defaultMove α γ m (B (n - k + m))

private theorem goodState_cusp_of_auxStep {α β γ : ℝ} (hα0 : 0 < α) (hα4 : α < 1 / 4)
    (hβ0 : 0 < β) (hβ1 : β < 1) {bm bm' : BobMove ℝ}
    (hρ : 0 < bm.radius) (hba0 : 0 < bm.alpha) (hba : bm.alpha < α)
    (hz : inZeta α β γ bm)
    (hnext : IsLegalBobNext α β
      (auxAliceMove (defaultHomZeta α β) (defaultInhomZeta α β) γ bm) bm') :
    ballInhomState γ bm'.center bm'.radius ∈ InGridAvoidance (stratThetaPrimeExit α β) ∧
      (inThetaExit α β bm' ∨
        ∃ a : Fin 2 → ℝ,
          IsPrimitiveLatticeVec (ballHomState bm'.center bm'.radius) a ∧
          ‖a‖ < 1 / 2 ∧
          stratW0 α β ≤ wedgeSep a (ballInhomState γ bm'.center bm'.radius)) := by
  have hζ := defaultHomZeta_pos hα0 hβ0
  have hζ' := defaultInhomZeta_pos hα0 hβ0
  have hcusp := lemma_auxiliary_cusp hζ hζ' hβ0 hβ1 hρ hba0 (hba.trans hα4) hz.1 hz.2
  have hnext' := isLegalBobNext_iff.mp hnext
  have hβ_rad : β * (bm.alpha * bm.radius) ≤ bm'.radius := by
    have h := hnext'.2.1; rwa [auxAliceMove_radius] at h
  obtain ⟨hK', hF', a', ha'_prim, ha'_sep, ha'_norm⟩ :=
    hcusp.2.2.2.1 bm' hnext'.1 hβ_rad hnext'.2.2.1
  refine ⟨inGridAvoidance_anti (min_le_right _ _) hF', ?_⟩
  by_cases hhalf : 1 / 2 ≤ ‖a'‖
  · left
    have hb_pos : 0 < stratB α β := auxDenomHigh_pos hζ
    have hsqrtβ_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ0
    have hbound : 1 / 2 ≤ (2 * stratB α β / Real.sqrt β) * Real.sqrt bm.alpha :=
      hhalf.trans ha'_norm
    have hsqrt_alpha : Real.sqrt β / (4 * stratB α β) ≤ Real.sqrt bm.alpha := by
      have h1 : Real.sqrt β ≤ 4 * stratB α β * Real.sqrt bm.alpha := by
        have := mul_le_mul_of_nonneg_left hbound hsqrtβ_pos.le
        have hEq : Real.sqrt β * (2 * stratB α β / Real.sqrt β * Real.sqrt bm.alpha) =
            2 * stratB α β * Real.sqrt bm.alpha := by field_simp [hsqrtβ_pos.ne']
        linarith
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hle : stratThetaExit α β ≤ defaultHomZeta α β * Real.sqrt (β * bm.alpha) / 2 := by
      calc stratThetaExit α β
          ≤ defaultHomZeta α β * β / (8 * stratB α β) := min_le_right _ _
        _ = defaultHomZeta α β * (Real.sqrt β * (Real.sqrt β / (4 * stratB α β))) / 2 := by
            field_simp [hb_pos.ne']
            rw [Real.sq_sqrt hβ0.le]; ring
        _ ≤ defaultHomZeta α β * (Real.sqrt β * Real.sqrt bm.alpha) / 2 := by gcongr
        _ = defaultHomZeta α β * Real.sqrt (β * bm.alpha) / 2 := by rw [Real.sqrt_mul hβ0.le]
    exact inHomCompact_anti hle hK'
  · right; exact ⟨a', ha'_prim, lt_of_not_ge hhalf, ha'_sep⟩

private theorem goodState_cusp_step {α β γ : ℝ} (hα0 : 0 < α) (hα4 : α < 1 / 4)
    (hβ0 : 0 < β) (hβ1 : β < 1) {bm bm' : BobMove ℝ} (hρ : 0 < bm.radius)
    (hnext : IsLegalBobNext α β (homDefaultAliceMove α bm) bm') {a : Fin 2 → ℝ}
    (ha_prim : IsPrimitiveLatticeVec (ballHomState bm.center bm.radius) a)
    (ha_lt : ‖a‖ < 1 / 2)
    (ha_sep : stratW0 α β ≤ wedgeSep a (ballInhomState γ bm.center bm.radius)) :
    ∃ a' : Fin 2 → ℝ,
      IsPrimitiveLatticeVec (ballHomState bm'.center bm'.radius) a' ∧
      growthFactor α * ‖a‖ ≤ ‖a'‖ ∧
      stratW0 α β ≤ wedgeSep a' (ballInhomState γ bm'.center bm'.radius) ∧
      ballInhomState γ bm'.center bm'.radius ∈ InGridAvoidance (stratThetaPrimeExit α β) ∧
      (1 / 2 ≤ ‖a'‖ → inThetaExit α β bm') := by
  have hnext' := isLegalBobNext_iff.mp hnext
  have hshift : homDefaultShift α (ballHomState bm.center bm.radius) = signAlignedShift α a :=
    homDefaultShift_eq_signAlignedShift_of_lt_half ha_prim ha_lt
  have hsub : bm'.toSet ⊆
      (AliceMove.mk ⟨bm.center + bm.radius * signAlignedShift α a, α * bm.radius⟩).toSet := by
    have h := hnext'.1; rwa [homDefaultAliceMove_def, hshift] at h
  have hrad : β * (α * bm.radius) ≤ bm'.radius := by
    have h := hnext'.2.1; rwa [homDefaultAliceMove_def] at h
  obtain ⟨s, y, hs0, hs1, hy, _, hinhom_eq⟩ :=
    exists_oneStep_matrix_of_bobNext hα0 hβ0 hρ hsub hrad hnext'.2.2.1
  have ha_proj : IsPrimitiveLatticeVec (gridProj (ballInhomState γ bm.center bm.radius)) a := by
    rwa [gridProj_ballInhomState]
  have hrec := cuspRecovery_oneStep hα0 hα4 hβ0 hβ1 hs0 hs1 hy ha_proj ha_lt ha_sep
  let M : SL(2, ℝ) :=
    diagFlow s * horocycle y * diagFlow (ballFlowTime α) * horocycle (signAlignedShift α a)
  refine ⟨M.1.mulVec a, ?_, hrec.2.1, ?_, ?_, fun hhalf ↦ ?_⟩
  · have h1 := hrec.1; rw [← hinhom_eq γ, gridProj_ballInhomState] at h1; exact h1
  · have h4 := hrec.2.2.2.1; rwa [← hinhom_eq γ] at h4
  · have h6 := hrec.2.2.2.2.2.1; rw [← hinhom_eq γ] at h6
    exact inGridAvoidance_anti (min_le_left _ _) h6
  · have h7 := hrec.2.2.2.2.2.2 hhalf; rw [← hinhom_eq γ, gridProj_ballInhomState] at h7
    exact inHomCompact_anti (min_le_left _ _) h7

private theorem goodState_of_stepReady {α β γ : ℝ} (hα0 : 0 < α) (hα4 : α < 1 / 4)
    (hβ0 : 0 < β) (hβ1 : β < 1) {ψ : ℕ → ℝ} {I₀ : Set ℝ} {B : ℕ → BobMove ℝ}
    (hplay : IsLegalPlay α β I₀ B (aliceMovesOfSeq (combinedStrategy α β γ ψ) B))
    {n j k : ℕ}
    (heq : combinedStep α β γ ψ (modeSeq α β γ ψ B n) (B n) = stepReady α β γ ψ j k (B n))
    (hk : k = 0 → inZeta α β γ (B n))
    (hk_pos : 1 ≤ k →
      k ≤ n ∧ inZeta α β γ (B (n - k)) ∧
        ∀ m < k, aliceMovesOfSeq (combinedStrategy α β γ ψ) B (n - k + m) =
          defaultMove α γ m (B (n - k + m))) :
    GoodState α β γ ψ B (n + 1) ∧ ∀ r, modeSeq α β γ ψ B (n + 1) ≠ .init r := by
  classical
  have hBpos := legalPlay_bob_pos hplay n
  have hAn : aliceMovesOfSeq (combinedStrategy α β γ ψ) B n =
      (stepReady α β γ ψ j k (B n)).1 := by rw [aliceMovesOfSeq_combinedStrategy, heq]
  have hmn : modeSeq α β γ ψ B (n + 1) = (stepReady α β γ ψ j k (B n)).2 := by
    rw [modeSeq, heq]
  unfold stepReady at hAn hmn
  split_ifs at hAn hmn with hcond
  · have hnext : IsLegalBobNext α β
        (auxAliceMove (defaultHomZeta α β) (defaultInhomZeta α β) γ (B n)) (B (n + 1)) := by
      have h := legalPlay_bobNext hplay n; rwa [hAn] at h
    refine ⟨?_, fun r hr ↦ by rw [hmn] at hr; cases hr⟩
    unfold GoodState; rw [hmn]
    exact goodState_cusp_of_auxStep hα0 hα4 hβ0 hβ1 hBpos.1 hBpos.2.1 hBpos.2.2 hcond.1 hnext
  · refine ⟨?_, fun r hr ↦ by rw [hmn] at hr; cases hr⟩
    unfold GoodState; rw [hmn]
    rcases k with _ | k
    · refine ⟨le_rfl, by omega, by simpa using hk rfl, fun m hm ↦ ?_⟩
      have hm0 : m = 0 := by omega
      rw [hm0]; simpa using hAn
    · obtain ⟨hkn, hzk, hprev⟩ := hk_pos (by omega)
      have hsub : n + 1 - (k + 1 + 1) = n - (k + 1) := by omega
      refine ⟨by omega, by omega, hsub ▸ hzk, fun m hm ↦ ?_⟩
      rw [hsub]
      by_cases hlt : m < k + 1
      · exact hprev m hlt
      · have hmeq : m = k + 1 := by omega
        rw [hmeq]
        have hadd : n - (k + 1) + (k + 1) = n := by omega
        rw [hadd]; exact hAn

private theorem goodState_step {α β γ : ℝ} (hα0 : 0 < α) (hα4 : α < 1 / 4)
    (hβ0 : 0 < β) (hβ1 : β < 1) {ψ : ℕ → ℝ} {I₀ : Set ℝ} {B : ℕ → BobMove ℝ}
    (hplay : IsLegalPlay α β I₀ B (aliceMovesOfSeq (combinedStrategy α β γ ψ) B))
    {n : ℕ} (hgood : GoodState α β γ ψ B n) :
    GoodState α β γ ψ B (n + 1) ∧ ∀ r, modeSeq α β γ ψ B (n + 1) ≠ .init r := by
  classical
  have hBpos := legalPlay_bob_pos hplay n
  cases hmode : modeSeq α β γ ψ B n with
  | init k =>
      have hz : inZeta α β γ (B n) := by
        unfold GoodState at hgood; rw [hmode] at hgood; exact hgood
      have heq : combinedStep α β γ ψ (modeSeq α β γ ψ B n) (B n) =
          stepReady α β γ ψ 0 0 (B n) := by rw [hmode]; simp [combinedStep, hz]
      exact goodState_of_stepReady hα0 hα4 hβ0 hβ1 hplay heq (fun _ ↦ hz) (fun h ↦ by omega)
  | ready j k =>
      have hgood' : 1 ≤ k ∧ k ≤ n ∧ inZeta α β γ (B (n - k)) ∧
          ∀ m < k, aliceMovesOfSeq (combinedStrategy α β γ ψ) B (n - k + m) =
            defaultMove α γ m (B (n - k + m)) := by
        unfold GoodState at hgood; rw [hmode] at hgood; exact hgood
      have heq : combinedStep α β γ ψ (modeSeq α β γ ψ B n) (B n) =
          stepReady α β γ ψ j k (B n) := by rw [hmode]; rfl
      exact goodState_of_stepReady hα0 hα4 hβ0 hβ1 hplay heq
        (fun hk0 ↦ by omega) (fun _ ↦ hgood'.2)
  | cusp j =>
      have hgood' : ballInhomState γ (B n).center (B n).radius ∈
            InGridAvoidance (stratThetaPrimeExit α β) ∧
          (inThetaExit α β (B n) ∨
            ∃ a : Fin 2 → ℝ,
              IsPrimitiveLatticeVec (ballHomState (B n).center (B n).radius) a ∧
              ‖a‖ < 1 / 2 ∧
              stratW0 α β ≤ wedgeSep a (ballInhomState γ (B n).center (B n).radius)) := by
        unfold GoodState at hgood; rw [hmode] at hgood; exact hgood
      by_cases ht : inThetaExit α β (B n)
      · by_cases hz : inZeta α β γ (B n)
        · have heq : combinedStep α β γ ψ (modeSeq α β γ ψ B n) (B n) =
              stepReady α β γ ψ j 0 (B n) := by
            rw [hmode]; simp [combinedStep, stepRecover, ht, hz]
          exact goodState_of_stepReady hα0 hα4 hβ0 hβ1 hplay heq (fun _ ↦ hz) (fun h ↦ by omega)
        · have hAn : aliceMovesOfSeq (combinedStrategy α β γ ψ) B n =
              defaultMove α γ 0 (B n) := by
            rw [aliceMovesOfSeq_combinedStrategy, hmode]; simp [combinedStep, stepRecover, ht, hz]
          have hmn : modeSeq α β γ ψ B (n + 1) = .recover j 1 := by
            rw [modeSeq, hmode]; simp [combinedStep, stepRecover, ht, hz]
          refine ⟨?_, fun r hr ↦ by rw [hmn] at hr; cases hr⟩
          unfold GoodState; rw [hmn]
          refine ⟨le_rfl, by omega, by simpa using ht, by simpa using hgood'.1, fun m hm ↦ ?_⟩
          have hm0 : m = 0 := by omega
          rw [hm0]; simpa using hAn
      · rcases hgood'.2 with ht' | ⟨a, ha_prim, ha_lt, ha_sep⟩
        · exact False.elim (ht ht')
        · have hAn : aliceMovesOfSeq (combinedStrategy α β γ ψ) B n =
              homDefaultAliceMove α (B n) := by
            rw [aliceMovesOfSeq_combinedStrategy, hmode]; simp [combinedStep, ht]
          have hmn : modeSeq α β γ ψ B (n + 1) = .cusp j := by
            rw [modeSeq, hmode]; simp [combinedStep, ht]
          have hnext : IsLegalBobNext α β (homDefaultAliceMove α (B n)) (B (n + 1)) := by
            have h := legalPlay_bobNext hplay n; rwa [hAn] at h
          obtain ⟨a', ha'_prim, _, ha'_sep, hF', hhalf⟩ :=
            goodState_cusp_step hα0 hα4 hβ0 hβ1 hBpos.1 hnext ha_prim ha_lt ha_sep
          refine ⟨?_, fun r hr ↦ by rw [hmn] at hr; cases hr⟩
          unfold GoodState; rw [hmn]
          refine ⟨hF', ?_⟩
          by_cases h12 : 1 / 2 ≤ ‖a'‖
          · exact Or.inl (hhalf h12)
          · exact Or.inr ⟨a', ha'_prim, lt_of_not_ge h12, ha'_sep⟩
  | recover j k =>
      have hgood' : 1 ≤ k ∧ k ≤ n ∧ inThetaExit α β (B (n - k)) ∧
          ballInhomState γ (B (n - k)).center (B (n - k)).radius ∈
            InGridAvoidance (stratThetaPrimeExit α β) ∧
          ∀ m < k, aliceMovesOfSeq (combinedStrategy α β γ ψ) B (n - k + m) =
            defaultMove α γ m (B (n - k + m)) := by
        unfold GoodState at hgood; rw [hmode] at hgood; exact hgood
      by_cases hz : inZeta α β γ (B n)
      · have heq : combinedStep α β γ ψ (modeSeq α β γ ψ B n) (B n) =
            stepReady α β γ ψ j 0 (B n) := by
          rw [hmode]; simp [combinedStep, stepRecover, hz]
        exact goodState_of_stepReady hα0 hα4 hβ0 hβ1 hplay heq (fun _ ↦ hz) (fun h ↦ by omega)
      · have hAn : aliceMovesOfSeq (combinedStrategy α β γ ψ) B n =
            defaultMove α γ k (B n) := by
          rw [aliceMovesOfSeq_combinedStrategy, hmode]; simp [combinedStep, stepRecover, hz]
        have hmn : modeSeq α β γ ψ B (n + 1) = .recover j (k + 1) := by
          rw [modeSeq, hmode]; simp [combinedStep, stepRecover, hz]
        refine ⟨?_, fun r hr ↦ by rw [hmn] at hr; cases hr⟩
        unfold GoodState; rw [hmn]
        have hsub : n + 1 - (k + 1) = n - k := by omega
        refine ⟨by omega, by omega, hsub ▸ hgood'.2.2.1, hsub ▸ hgood'.2.2.2.1, fun m hm ↦ ?_⟩
        rw [hsub]
        by_cases hlt : m < k
        · exact hgood'.2.2.2.2 m hlt
        · have hmeq : m = k := by omega
          rw [hmeq]
          have hadd : n - k + k = n := by omega
          rw [hadd]; exact hAn

private theorem exists_exit_init {α β γ : ℝ} (hα0 : 0 < α) (hα4 : α < 1 / 4)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hγ : ∀ m : ℤ, γ ≠ (m : ℝ))
    {ψ : ℕ → ℝ} {I₀ : Set ℝ} {B : ℕ → BobMove ℝ}
    (hplay : IsLegalPlay α β I₀ B (aliceMovesOfSeq (combinedStrategy α β γ ψ) B)) :
    ∃ n_init : ℕ, (∀ n ≥ n_init, GoodState α β γ ψ B n) ∧
      (∀ n > n_init, ∀ r, modeSeq α β γ ψ B n ≠ .init r) := by
  classical
  obtain ⟨θ₀, θ'₀, hθ₀, hθ'₀, hK₀, hF₀⟩ :=
    exists_initial_state_bounds (x₀ := (B 0).center) (ρ₀ := (B 0).radius) hγ
  obtain ⟨_, _, N₀, _, _, hseg⟩ :=
    defaultInterleaved_segment_recovery hα0 hα4 hβ0 hβ1 hθ₀ hθ'₀
  have hex : ∃ n : ℕ, inZeta α β γ (B n) := by
    by_contra hno
    push Not at hno
    have hinit : ∀ m : ℕ, modeSeq α β γ ψ B m = .init m ∧
        aliceMovesOfSeq (combinedStrategy α β γ ψ) B m = defaultMove α γ m (B m) := by
      intro m
      induction m with
      | zero =>
          refine ⟨rfl, ?_⟩
          rw [aliceMovesOfSeq_combinedStrategy, modeSeq]; simp [combinedStep, hno 0]
      | succ m ih =>
          have hm : modeSeq α β γ ψ B (m + 1) = .init (m + 1) := by
            rw [modeSeq, ih.1]; simp [combinedStep, hno m]
          refine ⟨hm, ?_⟩
          rw [aliceMovesOfSeq_combinedStrategy, hm]; simp [combinedStep, hno (m + 1)]
    have hrec := (hseg γ 0 N₀ B (aliceMovesOfSeq (combinedStrategy α β γ ψ) B)
      (legalPlay_bob_pos hplay 0).1
      (fun m _ ↦ by simpa [defaultMove] using (hinit m).2)
      (fun m _ ↦ by simpa using legalPlay_bobNext hplay m) hK₀ hF₀).2 N₀ le_rfl le_rfl
    exact hno N₀ (by simpa [inZeta] using hrec)
  let n_init : ℕ := Nat.find hex
  have hn_init_z : inZeta α β γ (B n_init) := Nat.find_spec hex
  have hmin : ∀ m < n_init, ¬ inZeta α β γ (B m) := fun m hm ↦ Nat.find_min hex hm
  have hmode_init : modeSeq α β γ ψ B n_init = .init n_init := by
    have haux : ∀ m ≤ n_init, modeSeq α β γ ψ B m = .init m := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih => rw [modeSeq, ih (by omega)]; simp [combinedStep, hmin m (by omega)]
    exact haux n_init le_rfl
  have hgood0 : GoodState α β γ ψ B n_init := by unfold GoodState; rw [hmode_init]; exact hn_init_z
  have hgood_all : ∀ k : ℕ, GoodState α β γ ψ B (n_init + k) ∧
      (0 < k → ∀ r, modeSeq α β γ ψ B (n_init + k) ≠ .init r) := by
    intro k
    induction k with
    | zero => exact ⟨hgood0, fun h ↦ by omega⟩
    | succ k ih =>
        have hst := goodState_step hα0 hα4 hβ0 hβ1 hplay ih.1
        exact ⟨hst.1, fun _ ↦ hst.2⟩
  refine ⟨n_init, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · have hEq : n_init + (n - n_init) = n := by omega
    rw [← hEq]; exact (hgood_all (n - n_init)).1
  · have hEq : n_init + (n - n_init) = n := by omega
    rw [← hEq]; exact (hgood_all (n - n_init)).2 (by omega)

private theorem exists_uniform_discrete_avoidance {α β : ℝ} (hα0 : 0 < α) (hα4 : α < 1 / 4)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ θ'_unif : ℝ, 0 < θ'_unif ∧
      ∀ (γ : ℝ) (ψ : ℕ → ℝ) (I₀ : Set ℝ) (B : ℕ → BobMove ℝ),
        IsLegalPlay α β I₀ B (aliceMovesOfSeq (combinedStrategy α β γ ψ) B) →
        ∀ n : ℕ, GoodState α β γ ψ B n →
          ballInhomState γ (B n).center (B n).radius ∈ InGridAvoidance θ'_unif := by
  have hζ := defaultHomZeta_pos hα0 hβ0
  have hζ' := defaultInhomZeta_pos hα0 hβ0
  obtain ⟨_, θ'₁_rec, _, _, hθ'₁_rec, hseg_rec⟩ :=
    defaultInterleaved_segment_recovery hα0 hα4 hβ0 hβ1
      (stratThetaExit_pos hα0 hβ0) (stratThetaPrimeExit_pos hα0 hβ0)
  obtain ⟨_, θ'₁_ready, _, _, hθ'₁_ready, hseg_ready⟩ :=
    defaultInterleaved_segment_recovery hα0 hα4 hβ0 hβ1 hζ hζ'
  let θ'_unif : ℝ :=
    min (min (stratThetaPrimeExit α β) θ'₁_rec) (min θ'₁_ready (defaultInhomZeta α β))
  have hpos : 0 < θ'_unif :=
    lt_min (lt_min (stratThetaPrimeExit_pos hα0 hβ0) hθ'₁_rec) (lt_min hθ'₁_ready hζ')
  refine ⟨θ'_unif, hpos, fun γ ψ I₀ B hplay n hgood ↦ ?_⟩
  cases hmode : modeSeq α β γ ψ B n with
  | init k =>
      unfold GoodState at hgood; rw [hmode] at hgood
      exact inGridAvoidance_anti ((min_le_right _ _).trans (min_le_right _ _)) hgood.2
  | cusp j =>
      unfold GoodState at hgood; rw [hmode] at hgood
      exact inGridAvoidance_anti ((min_le_left _ _).trans (min_le_left _ _)) hgood.1
  | recover j k =>
      unfold GoodState at hgood; rw [hmode] at hgood
      rcases hgood with ⟨_, hkn, ht, hF, hA⟩
      have hseg := (hseg_rec γ (n - k) k B (aliceMovesOfSeq (combinedStrategy α β γ ψ) B)
        (legalPlay_bob_pos hplay (n - k)).1 (fun m hm ↦ by simpa [defaultMove] using hA m hm)
        (fun m _ ↦ legalPlay_bobNext hplay (n - k + m)) ht hF).1 k le_rfl
      have hadd : n - k + k = n := by omega
      rw [hadd] at hseg
      exact inGridAvoidance_anti ((min_le_left _ _).trans (min_le_right _ _)) hseg.2
  | ready j k =>
      unfold GoodState at hgood; rw [hmode] at hgood
      rcases hgood with ⟨_, hkn, hz, hA⟩
      have hseg := (hseg_ready γ (n - k) k B (aliceMovesOfSeq (combinedStrategy α β γ ψ) B)
        (legalPlay_bob_pos hplay (n - k)).1 (fun m hm ↦ by simpa [defaultMove] using hA m hm)
        (fun m _ ↦ legalPlay_bobNext hplay (n - k + m)) hz.1 hz.2).1 k le_rfl
      have hadd : n - k + k = n := by omega
      rw [hadd] at hseg
      exact inGridAvoidance_anti ((min_le_right _ _).trans (min_le_left _ _)) hseg.2

private theorem mem_inhomBadSet_of_combinedStrategy {α β γ : ℝ} (hα0 : 0 < α) (hα4 : α < 1 / 4)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hγ : ∀ m : ℤ, γ ≠ (m : ℝ))
    {ψ : ℕ → ℝ} {I₀ : Set ℝ} {B : ℕ → BobMove ℝ}
    (hplay : IsLegalPlay α β I₀ B (aliceMovesOfSeq (combinedStrategy α β γ ψ) B))
    (hr : Tendsto (fun n ↦ (B n).radius) atTop (𝓝 0))
    {xInf : ℝ} (hxInf : xInf ∈ ⋂ n : ℕ, (B n).toSet) :
    xInf ∈ inhomBadSet γ := by
  classical
  have hα1 : α < 1 := by linarith
  have hζ := defaultHomZeta_pos hα0 hβ0
  have hζ' := defaultInhomZeta_pos hα0 hβ0
  obtain ⟨n_init, hgood_all, _⟩ := exists_exit_init hα0 hα4 hβ0 hβ1 hγ hplay
  obtain ⟨θ'_unif, hθ'_unif, hdisc⟩ := exists_uniform_discrete_avoidance hα0 hα4 hβ0 hβ1
  have hflow_top : Tendsto (fun n ↦ ballFlowTime (B n).radius) atTop atTop := by
    have hlog : Tendsto (fun n ↦ Real.log (B n).radius) atTop atBot :=
      Real.tendsto_log_nhdsGT_zero.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr
          (Filter.Eventually.of_forall fun n ↦ (legalPlay_bob_pos hplay n).1))
    have hmul := Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      (tendsto_neg_atBot_atTop.comp hlog)
    exact hmul.congr fun n ↦ by simp only [Function.comp_apply]; rw [ballFlowTime_def]; ring
  let ε_cont : ℝ := min (stratEtaAux α β) (θ'_unif * Real.sqrt (β * α) / 2)
  have hε_pos : 0 < ε_cont :=
    lt_min (stratEtaAux_pos hα0 hβ0)
      (div_pos (mul_pos hθ'_unif (Real.sqrt_pos.mpr (mul_pos hβ0 hα0))) two_pos)
  refine lemma_dani_inhomogeneous_of_gridAvoidance ⟨ε_cont, hε_pos,
    ballFlowTime (B n_init).radius, fun t ht ↦ ?_⟩
  have hex_gt : ∃ k : ℕ, t < ballFlowTime (B (n_init + k)).radius := by
    obtain ⟨N, hN⟩ := (hflow_top.eventually (Filter.eventually_gt_atTop t)).exists_forall_of_atTop
    exact ⟨N, hN (n_init + N) (by omega)⟩
  let k₀ : ℕ := Nat.find hex_gt
  have hk₀_gt : t < ballFlowTime (B (n_init + k₀)).radius := Nat.find_spec hex_gt
  have hk₀_pos : 0 < k₀ := by
    by_contra h0
    have hk0 : k₀ = 0 := by omega
    rw [hk0, add_zero] at hk₀_gt; linarith
  let n : ℕ := n_init + (k₀ - 1)
  have ht_lo : ballFlowTime (B n).radius ≤ t :=
    le_of_not_gt (Nat.find_min hex_gt (by omega))
  have ht_hi : t ≤ ballFlowTime (B (n + 1)).radius := by
    have hEq : n + 1 = n_init + k₀ := by omega
    rw [hEq]; exact hk₀_gt.le
  have hx_mem : ∀ m, xInf ∈ (B m).toSet := fun m ↦ Set.mem_iInter.mp hxInf m
  have hBn := legalPlay_bob_pos hplay n
  have hnext_n := isLegalBobNext_iff.mp (legalPlay_bobNext hplay n)
  by_cases haux : isAuxStep α β γ ψ (modeSeq α β γ ψ B n) (B n)
  · have hstep := combinedStep_of_isAuxStep haux
    have hAn : aliceMovesOfSeq (combinedStrategy α β γ ψ) B n =
        auxAliceMove (defaultHomZeta α β) (defaultInhomZeta α β) γ (B n) := by
      rw [aliceMovesOfSeq_combinedStrategy, hstep.2.2.1]
    have hcusp := lemma_auxiliary_cusp hζ hζ' hβ0 hβ1 hBn.1 hBn.2.1 (hBn.2.2.trans hα4)
      hstep.1.1 hstep.1.2
    have hx_aux : xInf ∈
        (auxAliceMove (defaultHomZeta α β) (defaultInhomZeta α β) γ (B n)).toSet := by
      have hsub := hnext_n.1; rw [hAn] at hsub; exact hsub (hx_mem (n + 1))
    have hrad_le : β * (B n).alpha * (B n).radius ≤ (B (n + 1)).radius := by
      have h := hnext_n.2.1; rw [hAn, auxAliceMove_radius] at h; linarith
    have ht_hi' : t ≤ ballFlowTime (β * (B n).alpha * (B n).radius) := by
      refine ht_hi.trans ?_
      rw [ballFlowTime_def, ballFlowTime_def]
      have hlog_le := Real.log_le_log (mul_pos (mul_pos hβ0 hBn.2.1) hBn.1) hrad_le
      linarith
    exact inGridAvoidance_anti (min_le_left _ _) (hcusp.2.2.1 xInf hx_aux t ht_lo ht_hi')
  · have hstep := combinedStep_of_not_isAuxStep haux
    have hrad_le : β * α * (B n).radius ≤ (B (n + 1)).radius := by
      have h := hnext_n.2.1; rw [aliceMovesOfSeq_combinedStrategy, hstep.1] at h; linarith
    exact inGridAvoidance_anti (min_le_right _ _)
      (continuous_avoidance_of_mem_ball hα0 hα1 hβ0 hβ1 hBn.1 (hx_mem n) hrad_le ht_lo ht_hi
        (hdisc γ ψ I₀ B hplay n (hgood_all n (by omega))))

private theorem not_isPsiRapidPlay_of_bounded_aux {α β γ : ℝ} (hα0 : 0 < α) (hα4 : α < 1 / 4)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hγ : ∀ m : ℤ, γ ≠ (m : ℝ))
    {ψ : ℕ → ℝ} (hψ : ∀ q, 1 ≤ q → 0 < ψ q) {I₀ : Set ℝ} {B : ℕ → BobMove ℝ}
    (hplay : IsLegalPlay α β I₀ B (aliceMovesOfSeq (combinedStrategy α β γ ψ) B))
    (hr : Tendsto (fun n ↦ (B n).radius) atTop (𝓝 0))
    (hfin : ∃ N₀ : ℕ, ∀ n ≥ N₀, ¬ isAuxStep α β γ ψ (modeSeq α β γ ψ B n) (B n)) :
    ¬ IsPsiRapidPlay (stratGauge α β ψ) B := by
  classical
  have hζ := defaultHomZeta_pos hα0 hβ0
  have hζ' := defaultInhomZeta_pos hα0 hβ0
  obtain ⟨n_init, hgood_all, hno_init⟩ := exists_exit_init hα0 hα4 hβ0 hβ1 hγ hplay
  obtain ⟨_, _, N_rec, _, _, hseg_rec⟩ :=
    defaultInterleaved_segment_recovery hα0 hα4 hβ0 hβ1
      (stratThetaExit_pos hα0 hβ0) (stratThetaPrimeExit_pos hα0 hβ0)
  obtain ⟨_, _, N_ready, _, _, hseg_ready⟩ :=
    defaultInterleaved_segment_recovery hα0 hα4 hβ0 hβ1 hζ hζ'
  obtain ⟨N₀', hno_aux'⟩ := hfin
  let N₀ : ℕ := max N₀' (n_init + 1)
  have hno_aux : ∀ n ≥ N₀, ¬ isAuxStep α β γ ψ (modeSeq α β γ ψ B n) (B n) :=
    fun n hn ↦ hno_aux' n ((le_max_left _ _).trans hn)
  have hrec_to_ready : ∀ m j k, N₀ ≤ m → modeSeq α β γ ψ B m = .recover j k →
      ∃ m' ≥ N₀, ∃ k', modeSeq α β γ ψ B m' = .ready j k' := by
    intro m j k hm hmode
    have hex_z : ∃ t : ℕ, inZeta α β γ (B (m + t)) := by
      by_contra hno
      push Not at hno
      have hstay : ∀ t : ℕ, modeSeq α β γ ψ B (m + t) = .recover j (k + t) := by
        intro t
        induction t with
        | zero => simpa using hmode
        | succ t ih =>
            have hEq : m + (t + 1) = (m + t) + 1 := by omega
            rw [hEq, modeSeq, ih]; simp [combinedStep, stepRecover, hno t, add_assoc]
      have hgood_t := hgood_all (m + N_rec) (by omega)
      unfold GoodState at hgood_t; rw [hstay N_rec] at hgood_t
      rcases hgood_t with ⟨_, hle, ht, hF, hA⟩
      have hrec := (hseg_rec γ (m + N_rec - (k + N_rec)) (k + N_rec) B
        (aliceMovesOfSeq (combinedStrategy α β γ ψ) B) (legalPlay_bob_pos hplay _).1
        (fun r hr ↦ by simpa [defaultMove] using hA r hr)
        (fun r _ ↦ legalPlay_bobNext hplay _) ht hF).2 (k + N_rec) (by omega) le_rfl
      have hadd : m + N_rec - (k + N_rec) + (k + N_rec) = m + N_rec := by omega
      rw [hadd] at hrec; exact hno N_rec hrec
    let t₀ := Nat.find hex_z
    have ht₀_z : inZeta α β γ (B (m + t₀)) := Nat.find_spec hex_z
    have ht₀_min : ∀ s < t₀, ¬ inZeta α β γ (B (m + s)) := fun s hs ↦ Nat.find_min hex_z hs
    have hmode_t₀ : modeSeq α β γ ψ B (m + t₀) = .recover j (k + t₀) := by
      have hstay : ∀ s ≤ t₀, modeSeq α β γ ψ B (m + s) = .recover j (k + s) := by
        intro s hs
        induction s with
        | zero => simpa using hmode
        | succ s ih =>
            have hEq : m + (s + 1) = (m + s) + 1 := by omega
            rw [hEq, modeSeq, ih (by omega)]
            simp [combinedStep, stepRecover, ht₀_min s (by omega), add_assoc]
      exact hstay t₀ le_rfl
    have hnaux_t₀ := hno_aux (m + t₀) (by omega)
    rw [hmode_t₀] at hnaux_t₀; simp only [isAuxStep] at hnaux_t₀
    refine ⟨m + t₀ + 1, by omega, 1, ?_⟩
    rw [modeSeq, hmode_t₀]
    simp only [combinedStep, stepRecover, stepReady]
    split_ifs
    rfl
  have hreach_ready : ∃ m_ready ≥ N₀, ∃ j k, modeSeq α β γ ψ B m_ready = .ready j k := by
    cases hmode : modeSeq α β γ ψ B N₀ with
    | init r => exact False.elim (hno_init N₀ (by omega) r hmode)
    | ready j k => exact ⟨N₀, le_rfl, j, k, hmode⟩
    | recover j k =>
        obtain ⟨m', hm', k', hmk'⟩ := hrec_to_ready N₀ j k le_rfl hmode
        exact ⟨m', hm', j, k', hmk'⟩
    | cusp j =>
        have hex_t : ∃ t : ℕ, inThetaExit α β (B (N₀ + t)) := by
          by_contra hno
          push Not at hno
          have hgood0 := hgood_all N₀ (by omega)
          unfold GoodState at hgood0; rw [hmode] at hgood0
          rcases hgood0.2 with ht0 | ⟨a₀, ha₀_prim, ha₀_lt, ha₀_sep⟩
          · exact hno 0 (by simpa using ht0)
          have hchain : ∀ t : ℕ, modeSeq α β γ ψ B (N₀ + t) = .cusp j ∧
              ∃ a : Fin 2 → ℝ,
                IsPrimitiveLatticeVec (ballHomState (B (N₀ + t)).center (B (N₀ + t)).radius) a ∧
                ‖a‖ < 1 / 2 ∧
                stratW0 α β ≤ wedgeSep a
                  (ballInhomState γ (B (N₀ + t)).center (B (N₀ + t)).radius) ∧
                (growthFactor α) ^ t * ‖a₀‖ ≤ ‖a‖ := by
            intro t
            induction t with
            | zero => exact ⟨by simpa using hmode, a₀, ha₀_prim, ha₀_lt, ha₀_sep, by simp⟩
            | succ t ih =>
                rcases ih with ⟨hm_t, a_t, ha_prim, ha_lt, ha_sep, ha_grow⟩
                have hnt : ¬ inThetaExit α β (B (N₀ + t)) := hno t
                have hAn : aliceMovesOfSeq (combinedStrategy α β γ ψ) B (N₀ + t) =
                    homDefaultAliceMove α (B (N₀ + t)) := by
                  rw [aliceMovesOfSeq_combinedStrategy, hm_t]; simp [combinedStep, hnt]
                have hm_succ : modeSeq α β γ ψ B (N₀ + (t + 1)) = .cusp j := by
                  have hEq : N₀ + (t + 1) = (N₀ + t) + 1 := by omega
                  rw [hEq, modeSeq, hm_t]; simp [combinedStep, hnt]
                have hnext : IsLegalBobNext α β (homDefaultAliceMove α (B (N₀ + t)))
                    (B (N₀ + (t + 1))) := by
                  have hEq : N₀ + (t + 1) = (N₀ + t) + 1 := by omega
                  rw [hEq]; have h := legalPlay_bobNext hplay (N₀ + t); rwa [hAn] at h
                obtain ⟨a', ha'_prim, ha'_grow, ha'_sep, _, hhalf⟩ :=
                  goodState_cusp_step hα0 hα4 hβ0 hβ1 (legalPlay_bob_pos hplay (N₀ + t)).1
                    hnext ha_prim ha_lt ha_sep
                have ha'_lt : ‖a'‖ < 1 / 2 := lt_of_not_ge fun h12 ↦ hno (t + 1) (hhalf h12)
                have hgf_pos : 0 < growthFactor α :=
                  lt_trans zero_lt_one (one_lt_growthFactor hα0 hα4)
                have hgrow' : (growthFactor α) ^ (t + 1) * ‖a₀‖ ≤ ‖a'‖ := by
                  calc (growthFactor α) ^ (t + 1) * ‖a₀‖
                      = growthFactor α * ((growthFactor α) ^ t * ‖a₀‖) := by rw [pow_succ']; ring
                    _ ≤ growthFactor α * ‖a_t‖ := mul_le_mul_of_nonneg_left ha_grow hgf_pos.le
                    _ ≤ ‖a'‖ := ha'_grow
                exact ⟨hm_succ, a', ha'_prim, ha'_lt, ha'_sep, hgrow'⟩
          have ha₀_pos : 0 < ‖a₀‖ := norm_pos_iff.mpr ha₀_prim.ne_zero
          have htend := Filter.Tendsto.atTop_mul_const ha₀_pos
            (tendsto_pow_atTop_atTop_of_one_lt (one_lt_growthFactor hα0 hα4))
          obtain ⟨t, ht⟩ := (htend.eventually (Filter.eventually_ge_atTop (1 / 2 : ℝ))).exists
          obtain ⟨_, _, _, ha_lt, _, ha_grow⟩ := hchain t
          linarith
        let t₀ := Nat.find hex_t
        have ht₀_t : inThetaExit α β (B (N₀ + t₀)) := Nat.find_spec hex_t
        have ht₀_min : ∀ s < t₀, ¬ inThetaExit α β (B (N₀ + s)) := fun s hs ↦ Nat.find_min hex_t hs
        have hmode_t₀ : modeSeq α β γ ψ B (N₀ + t₀) = .cusp j := by
          have hstay : ∀ s ≤ t₀, modeSeq α β γ ψ B (N₀ + s) = .cusp j := by
            intro s hs
            induction s with
            | zero => simpa using hmode
            | succ s ih =>
                have hEq : N₀ + (s + 1) = (N₀ + s) + 1 := by omega
                rw [hEq, modeSeq, ih (by omega)]; simp [combinedStep, ht₀_min s (by omega)]
          exact hstay t₀ le_rfl
        have hnaux_t₀ := hno_aux (N₀ + t₀) (by omega)
        rw [hmode_t₀] at hnaux_t₀; simp only [isAuxStep] at hnaux_t₀
        by_cases hz : inZeta α β γ (B (N₀ + t₀))
        · refine ⟨N₀ + t₀ + 1, by omega, j, 1, ?_⟩
          rw [modeSeq, hmode_t₀]
          simp only [combinedStep, stepRecover, stepReady]
          split_ifs with h3
          · exact False.elim (hnaux_t₀ ⟨ht₀_t, h3.1, h3.2⟩)
          · rfl
        · have hm_rec : modeSeq α β γ ψ B (N₀ + t₀ + 1) = .recover j 1 := by
            rw [modeSeq, hmode_t₀]; simp [combinedStep, stepRecover, ht₀_t, hz]
          obtain ⟨m', hm', k', hmk'⟩ := hrec_to_ready (N₀ + t₀ + 1) j 1 (by omega) hm_rec
          exact ⟨m', hm', j, k', hmk'⟩
  obtain ⟨m_ready, hm_ready, j, k₀, hmode_ready⟩ := hreach_ready
  have hstay_ready : ∀ t : ℕ, modeSeq α β γ ψ B (m_ready + t) = .ready j (k₀ + t) := by
    intro t
    induction t with
    | zero => simpa using hmode_ready
    | succ t ih =>
        have hEq : m_ready + (t + 1) = (m_ready + t) + 1 := by omega
        have hnaux := hno_aux (m_ready + t) (by omega)
        rw [ih] at hnaux; simp only [isAuxStep] at hnaux
        rw [hEq, modeSeq, ih]
        simp only [combinedStep, stepReady]
        split_ifs
        simp [add_assoc]
  have hc_pos : 0 < stratCStar α β :=
    div_pos one_pos (mul_pos (by norm_num) (auxApproxConst_pos hζ))
  obtain ⟨ρ₁, hρ₁, hgauge_pos⟩ :=
    exists_pos_rapidGaugeOfApprox hψ (auxDenomLow_pos hζ) (auxDenomLow_lt_auxDenomHigh hζ) hc_pos
  have hev_rad : ∀ᶠ n : ℕ in atTop, (B n).radius ≤ ρ₁ :=
    (hr.eventually (Iio_mem_nhds hρ₁)).mono fun _ hn ↦ hn.le
  have hev_ge : ∀ᶠ n : ℕ in atTop,
      1 / ((j + 1 : ℝ) ^ 2) ≤ (B n).alpha / stratGauge α β ψ (B n).radius := by
    refine ((Filter.eventually_ge_atTop (m_ready + N_ready)).and hev_rad).mono fun n ⟨hn, hrad⟩ ↦ ?_
    let t : ℕ := n - m_ready
    have hn_eq : m_ready + t = n := by omega
    have hmode_n : modeSeq α β γ ψ B n = .ready j (k₀ + t) := by rw [← hn_eq]; exact hstay_ready t
    have hgood_n := hgood_all n (by omega)
    unfold GoodState at hgood_n; rw [hmode_n] at hgood_n
    rcases hgood_n with ⟨_, hle, hz0, hA⟩
    have hrec := (hseg_ready γ (n - (k₀ + t)) (k₀ + t) B
      (aliceMovesOfSeq (combinedStrategy α β γ ψ) B) (legalPlay_bob_pos hplay _).1
      (fun r hr ↦ by simpa [defaultMove] using hA r hr)
      (fun r _ ↦ legalPlay_bobNext hplay _) hz0.1 hz0.2).2 (k₀ + t) (by omega) le_rfl
    have hadd : n - (k₀ + t) + (k₀ + t) = n := by omega
    rw [hadd] at hrec
    have hnaux := hno_aux n (by omega)
    rw [hmode_n] at hnaux; simp only [isAuxStep] at hnaux
    have hgt : (1 / ((j + 1 : ℝ) ^ 2)) * stratGauge α β ψ (B n).radius < (B n).alpha :=
      lt_of_not_ge fun hle' ↦ hnaux ⟨hrec, hle'⟩
    have hgpos := hgauge_pos (B n).radius (legalPlay_bob_pos hplay n).1 hrad
    exact (le_div_iff₀ hgpos).mpr hgt.le
  exact not_isPsiRapidPlay_of_eventually_ge (by positivity) hev_ge

private theorem mem_wellApproxSet_of_infinitely_many_aux {α β γ : ℝ} (hα0 : 0 < α)
    (hβ0 : 0 < β) {ψ : ℕ → ℝ} (hψ : ∀ q, 1 ≤ q → 0 < ψ q) {I₀ : Set ℝ} {B : ℕ → BobMove ℝ}
    (hplay : IsLegalPlay α β I₀ B (aliceMovesOfSeq (combinedStrategy α β γ ψ) B))
    (hr : Tendsto (fun n ↦ (B n).radius) atTop (𝓝 0))
    (hinf : ∀ N : ℕ, ∃ n ≥ N, isAuxStep α β γ ψ (modeSeq α β γ ψ B n) (B n))
    {xInf : ℝ} (hxInf : xInf ∈ ⋂ n : ℕ, (B n).toSet) :
    xInf ∈ wellApproxSet ψ := by
  have hζ := defaultHomZeta_pos hα0 hβ0
  have haux_psi := lemma_auxiliary_Psi (δ' := defaultInhomZeta α β) hζ
  have ha_pos : 0 < stratA α β := auxDenomLow_pos hζ
  have hC_pos : 0 < auxApproxConst (defaultHomZeta α β) := auxApproxConst_pos hζ
  rw [mem_wellApproxSet, Filter.frequently_atTop]
  intro Q
  have hQ_pos : 0 < ((Q : ℝ) + 1) / stratA α β := div_pos (by positivity) ha_pos
  let ρQ : ℝ := (((Q : ℝ) + 1) / stratA α β) ^ (-2 : ℝ)
  have hρQ_pos : 0 < ρQ := Real.rpow_pos_of_pos hQ_pos (-2)
  obtain ⟨N, hN⟩ := (hr.eventually (Iio_mem_nhds hρQ_pos)).exists_forall_of_atTop
  obtain ⟨n, hnN, haux⟩ := hinf N
  have hstep := combinedStep_of_isAuxStep haux
  have hAn : aliceMovesOfSeq (combinedStrategy α β γ ψ) B n =
      auxAliceMove (defaultHomZeta α β) (defaultInhomZeta α β) γ (B n) := by
    rw [aliceMovesOfSeq_combinedStrategy, hstep.2.2.1]
  have hx_aux : xInf ∈
      (auxAliceMove (defaultHomZeta α β) (defaultInhomZeta α β) γ (B n)).toSet := by
    have hsub := (isLegalBobNext_iff.mp (legalPlay_bobNext hplay n)).1
    rw [hAn] at hsub
    exact hsub (Set.mem_iInter.mp hxInf (n + 1))
  have hBn := legalPlay_bob_pos hplay n
  obtain ⟨q, hq1, hqa, _, _, hdist⟩ :=
    haux_psi.2.2.2 γ (B n) hBn.1 hBn.2.1 hstep.1.1 hstep.1.2
  have hcoeff_le : (1 / (((modeSeq α β γ ψ B n).idx + 1 : ℝ) ^ 2)) * stratCStar α β ≤
      (auxApproxConst (defaultHomZeta α β))⁻¹ := by
    have h1 : (1 / (((modeSeq α β γ ψ B n).idx + 1 : ℝ) ^ 2)) ≤ 1 := by
      refine div_le_one_of_le₀ ?_ (by positivity)
      have hge1 : (1 : ℝ) ≤ ((modeSeq α β γ ψ B n).idx : ℝ) + 1 := by
        linarith [Nat.cast_nonneg (α := ℝ) (modeSeq α β γ ψ B n).idx]
      nlinarith
    have h2 : stratCStar α β ≤ (auxApproxConst (defaultHomZeta α β))⁻¹ := by
      unfold stratCStar
      rw [one_div, inv_le_inv₀ (by positivity) hC_pos]; linarith
    calc (1 / (((modeSeq α β γ ψ B n).idx + 1 : ℝ) ^ 2)) * stratCStar α β
        ≤ 1 * (auxApproxConst (defaultHomZeta α β))⁻¹ :=
          mul_le_mul h1 h2 (div_nonneg zero_le_one (by positivity)) zero_le_one
      _ = (auxApproxConst (defaultHomZeta α β))⁻¹ := one_mul _
  have hα_le : (B n).alpha ≤ (auxApproxConst (defaultHomZeta α β))⁻¹ *
      denomWindowInf ψ (stratA α β) (stratB α β) ((B n).radius ^ (-(1 / 2 : ℝ))) := by
    have hnn := denomWindowInf_nonneg (fun m hm ↦ (hψ m hm).le)
      (stratA α β) (stratB α β) ((B n).radius ^ (-(1 / 2 : ℝ)))
    calc (B n).alpha
        ≤ (1 / (((modeSeq α β γ ψ B n).idx + 1 : ℝ) ^ 2)) * stratGauge α β ψ (B n).radius :=
          hstep.2.1
      _ = ((1 / (((modeSeq α β γ ψ B n).idx + 1 : ℝ) ^ 2)) * stratCStar α β) *
            denomWindowInf ψ (stratA α β) (stratB α β) ((B n).radius ^ (-(1 / 2 : ℝ))) := by
          rw [stratGauge, rapidGaugeOfApprox_def]; ring
      _ ≤ (auxApproxConst (defaultHomZeta α β))⁻¹ *
            denomWindowInf ψ (stratA α β) (stratB α β) ((B n).radius ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_right hcoeff_le hnn
  have hlt := hdist ψ (fun m hm ↦ (hψ m hm).le) hα_le xInf hx_aux
  have hQ_le_q : Q ≤ q := by
    have hpow : ρQ ^ (-(1 / 2 : ℝ)) = ((Q : ℝ) + 1) / stratA α β := by
      rw [← Real.rpow_mul hQ_pos.le]; norm_num
    have hge : ((Q : ℝ) + 1) / stratA α β ≤ (B n).radius ^ (-(1 / 2 : ℝ)) := by
      rw [← hpow]
      exact Real.rpow_le_rpow_of_nonpos hBn.1 (hN n hnN).le (by norm_num)
    have hmul : (Q : ℝ) + 1 ≤ stratA α β * (B n).radius ^ (-(1 / 2 : ℝ)) :=
      ((div_le_iff₀ ha_pos).mp hge).trans_eq (mul_comm _ _)
    have hqa' : stratA α β * (B n).radius ^ (-(1 / 2 : ℝ)) ≤ (q : ℝ) := hqa
    have hq_real : (Q : ℝ) ≤ (q : ℝ) := by linarith
    exact_mod_cast hq_real
  exact ⟨q, hQ_le_q, by omega, hlt⟩

end PhaseAnalysis

/-! ### Fixed-$(\alpha, \beta)$ Strong $\Psi$-Rapid Winning Theorem -/

/-- Fixed-$(\alpha, \beta)$ strong $\Psi$-rapid winning theorem for real non-integer shifts:
for $0 < \alpha < 1/4$ and $0 < \beta < 1$, there exist universal constants $0 < a < b$ and
$c_* > 0$ (independent of $\gamma$, $\psi$, and $I_0$) such that
$\mathcal{W}(\psi) \cap \Bad^\gamma$ is strong $(\Psi_\psi, \alpha, \beta)$-rapid winning on
every set $I_0 \subseteq \mathbb{R}$. -/
theorem isStrongPsiRapidWinningOn_wellApprox_inter_inhomBad {α β : ℝ} (hα0 : 0 < α)
    (hα4 : α < 1 / 4) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ a b cStar : ℝ, 0 < a ∧ a < b ∧ 0 < cStar ∧
      ∀ (γ : ℝ), (∀ m : ℤ, γ ≠ (m : ℝ)) →
        ∀ (ψ : ℕ → ℝ), (∀ q, 1 ≤ q → 0 < ψ q) →
          ∀ (I₀ : Set ℝ),
            IsStrongPsiRapidWinningOn (rapidGaugeOfApprox ψ a b cStar) α β I₀
              (wellApproxSet ψ ∩ inhomBadSet γ) := by
  have hζ := defaultHomZeta_pos hα0 hβ0
  refine ⟨stratA α β, stratB α β, stratCStar α β, auxDenomLow_pos hζ,
    auxDenomLow_lt_auxDenomHigh hζ,
    div_pos one_pos (mul_pos (by norm_num) (auxApproxConst_pos hζ)),
    fun γ hγ ψ hψ I₀ ↦ ?_⟩
  refine isStrongPsiRapidWinningOn_iff.mpr ⟨combinedStrategy α β γ ψ,
    isLegalAliceStrategy_combinedStrategy hα0 hα4 hβ0 γ ψ I₀, fun B hplay ↦ ?_⟩
  rw [aliceWinsPlay_iff]
  by_cases hr : Tendsto (fun n ↦ (B n).radius) atTop (𝓝 0)
  · by_cases hfin : ∃ N₀ : ℕ, ∀ n ≥ N₀, ¬ isAuxStep α β γ ψ (modeSeq α β γ ψ B n) (B n)
    · exact Or.inr (Or.inl (not_isPsiRapidPlay_of_bounded_aux hα0 hα4 hβ0 hβ1 hγ hψ hplay hr hfin))
    · right; right
      push Not at hfin
      obtain ⟨xInf, hxInf, _⟩ := hplay.existsUnique_iInter_toSet hr
      exact ⟨xInf, hxInf,
        mem_wellApproxSet_of_infinitely_many_aux hα0 hβ0 hψ hplay hr hfin hxInf,
        mem_inhomBadSet_of_combinedStrategy hα0 hα4 hβ0 hβ1 hγ hplay hr hxInf⟩
  · exact Or.inl hr

end Papers.arxiv_2608_25349
