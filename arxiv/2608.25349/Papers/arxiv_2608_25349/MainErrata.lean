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
public import Papers.arxiv_2608_25349.SL2Dynamics
public import Papers.arxiv_2608_25349.LatticeGrid
public import Papers.arxiv_2608_25349.OneStepDefault

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Sharpness Counterexamples for Theorem 1.9: Zero Shift and Lacunary Construction

Shared game-play and distortion helpers, the zero-shift sharpness counterexample for Theorem 1.9
(`\label{thm:main}`), and the lacunary approximation function construction used by
`Papers.«arxiv-2608.25349».FixedWindowErrata` for Mumtaz Hussain and David Simmons, *Well and
badly approximable sets, and rapid winning* (`arXiv:2608.25349`):

- **Zero inhomogeneous shift ($\gamma = 0$)**: `not_theorem_main_zero_shift` and
  `not_theorem_main_zero_shift_eventually` show $\mathcal{W}(2) \cap \mathbf{Bad}^0 = \emptyset$
  is not strong $(\Psi, \alpha, \beta)$-rapid winning on $[a_0, b_0]$ for any positive gauge.
- **Lacunary construction for fixed $(a, b, c_*)$**: `lacunaryM0`, `lacunaryQ`, `lacunaryPsi`,
  `rapidGaugeOfApprox_lacunaryPsi`, `counterexample_case1_window`, and `counterexample_case2_gap`.

## Main declarations

- `playWithState`, `playWithState_legal`, `intermediate_inHomCompact_of_mem_ball`,
  `ballHomState_inHomCompact_of_subset`, `exists_rational_approx_of_inHomCompact`
- `not_theorem_main_zero_shift`, `not_theorem_main_zero_shift_eventually`
- `lacunaryM0`, `lacunaryQ`, `lacunaryPsi`, `rapidGaugeOfApprox_lacunaryPsi`,
  `counterexample_case1_window`, `counterexample_case2_gap`

## Source correspondence

- Section 1 (`arXiv:2608.25349`): sharpness of Theorem 1.9 (`\label{thm:main}`).

## Formalization notes

- Theorem 1.4 (`\label{thm:main}`): requires $\gamma \neq 0$ in $\mathbb{R}/\mathbb{Z}$
  (`not_theorem_main_zero_shift`) and cannot hold for general $\psi \to 0$ with window constants
  $(a, b, c_*)$ fixed independently of $\beta$ across all small $\beta > 0$ (`FixedWindowErrata`).
-/

public section

open Filter Metric Set Topology
open scoped MatrixGroups Pointwise

namespace Papers.arxiv_2608_25349

/-! ### Shared Game-Play and Distortion Helpers -/

section SharedHelpers

/-- Inclusion of closed intervals (balls in $\mathbb{R}$) implies inequality of radii. -/
theorem radius_le_of_closedBall_subset {c₁ c₂ r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hsub : Metric.closedBall c₁ r₁ ⊆ Metric.closedBall c₂ r₂) : r₁ ≤ r₂ := by
  have hplus : |c₁ + r₁ - c₂| ≤ r₂ := by
    have hm := hsub (show c₁ + r₁ ∈ Metric.closedBall c₁ r₁ by
      rw [Metric.mem_closedBall, Real.dist_eq]; simp [abs_of_nonneg hr₁])
    rwa [Metric.mem_closedBall, Real.dist_eq] at hm
  have hminus : |c₁ - r₁ - c₂| ≤ r₂ := by
    have hm := hsub (show c₁ - r₁ ∈ Metric.closedBall c₁ r₁ by
      rw [Metric.mem_closedBall, Real.dist_eq]; simp [abs_of_nonneg hr₁])
    rwa [Metric.mem_closedBall, Real.dist_eq] at hm
  linarith [(abs_le.mp hplus).2, (abs_le.mp hminus).1]

/-- Any polynomial $C n^d$ is eventually dominated by an exponential $r^n$ with $r > 1$. -/
theorem exists_const_mul_pow_le_const_pow {C r : ℝ} (hr : 1 < r) (d : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, C * (n : ℝ) ^ d ≤ r ^ n := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt d hr
  have hM_pos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (max C 1)⁻¹ (inv_pos.mpr hM_pos)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdist := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  have hmul : (n : ℝ) ^ d ≤ (max C 1)⁻¹ * r ^ n :=
    (div_le_iff₀ (pow_pos (lt_trans zero_lt_one hr) n)).mp hdist.le
  have hmax : max C 1 * (n : ℝ) ^ d ≤ r ^ n := by
    have := mul_le_mul_of_nonneg_left hmul hM_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul] at this
  exact (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)).trans hmax

private lemma le_distInt_of_nonneg_of_le_half {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    y ≤ Real.distInt y := by
  rw [Real.distInt_def]
  set m : ℤ := round y
  rcases lt_trichotomy m 0 with hm | hm | hm
  · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
    rw [abs_of_nonneg (by linarith)]; linarith
  · simp [hm, abs_of_nonneg hy0]
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [abs_of_nonpos (by linarith)]; linarith

/-- Stateful play generator pitting an auxiliary-state Bob response rule against a full-history
Alice strategy $\sigma$. -/
noncomputable def playWithState {S : Type*} (σ : AliceStrategy ℝ)
    (init : BobMove ℝ × S) (step : ℕ → AliceMove ℝ → S → BobMove ℝ × S) :
    ℕ → BobMove ℝ × S × AliceMove ℝ
  | 0 => (init.1, init.2, σ 0 (fun _ ↦ init.1) Fin.elim0)
  | n + 1 =>
      let last := playWithState σ init step n
      let next := step n last.2.2 last.2.1
      let allB : Fin (n + 2) → BobMove ℝ := fun k ↦
        if _hk : k.1 ≤ n then (playWithState σ init step k.1).1 else next.1
      let prevA : Fin (n + 1) → AliceMove ℝ := fun k ↦ (playWithState σ init step k.1).2.2
      (next.1, next.2, σ (n + 1) allB prevA)

/-- Stage-$0$ equation for `playWithState`. -/
theorem playWithState_zero {S : Type*} (σ : AliceStrategy ℝ)
    (init : BobMove ℝ × S) (step : ℕ → AliceMove ℝ → S → BobMove ℝ × S) :
    playWithState σ init step 0 = (init.1, init.2, σ 0 (fun _ ↦ init.1) Fin.elim0) := by
  rw [playWithState]

/-- Stage-$(n + 1)$ Bob-move and state update equation for `playWithState`. -/
theorem playWithState_succ_fst_snd {S : Type*} (σ : AliceStrategy ℝ)
    (init : BobMove ℝ × S) (step : ℕ → AliceMove ℝ → S → BobMove ℝ × S) (n : ℕ) :
    ((playWithState σ init step (n + 1)).1, (playWithState σ init step (n + 1)).2.1) =
      step n (playWithState σ init step n).2.2 (playWithState σ init step n).2.1 := by
  rw [playWithState]

/-- Alice's moves produced by `playWithState` agree with `aliceMovesOfSeq` against Bob's move
sequence. -/
theorem playWithState_aliceMovesOfSeq {S : Type*} (σ : AliceStrategy ℝ)
    (init : BobMove ℝ × S) (step : ℕ → AliceMove ℝ → S → BobMove ℝ × S) :
    ∀ n : ℕ, (playWithState σ init step n).2.2 =
      aliceMovesOfSeq σ (fun k ↦ (playWithState σ init step k).1) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · rw [aliceMovesOfSeq_zero, playWithState_zero]
      refine congrArg₂ (σ 0) (funext fun i ↦ ?_) rfl
      fin_cases i
      exact (congrArg Prod.fst (playWithState_zero σ init step)).symm
    · rw [aliceMovesOfSeq_succ]
      conv_lhs => rw [playWithState]
      refine congrArg₂ (σ (m + 1)) (funext fun k ↦ ?_) (funext fun k ↦ ih k.1 k.2)
      by_cases hk : k.1 ≤ m
      · exact dite_eq_left_of_eq_true (eq_true hk)
      · have hk_eq : k.1 = m + 1 := by omega
        rw [dite_eq_right_of_eq_false (eq_false hk), hk_eq]
        exact (congrArg Prod.fst (playWithState_succ_fst_snd σ init step m)).symm

/-- If `init` and `step` preserve a state invariant `P` and produce legal Bob moves against legal
Alice replies, then `playWithState` generates a legal play satisfying `P` at every stage. -/
theorem playWithState_legal {S : Type*} {α β : ℝ} {I₀ : Set ℝ}
    {σ : AliceStrategy ℝ} (hσ : IsLegalAliceStrategy α β I₀ σ)
    (init : BobMove ℝ × S) {step : ℕ → AliceMove ℝ → S → BobMove ℝ × S}
    {P : ℕ → BobMove ℝ → S → Prop}
    (hinit_B : IsLegalBobInit α I₀ init.1) (hinit_P : P 0 init.1 init.2)
    (hstep : ∀ n (bm : BobMove ℝ) (s : S) (am : AliceMove ℝ),
      P n bm s → IsLegalAliceStep bm am →
      IsLegalBobNext α β am (step n am s).1 ∧ P (n + 1) (step n am s).1 (step n am s).2) :
    let B := fun k ↦ (playWithState σ init step k).1
    let st := fun k ↦ (playWithState σ init step k).2.1
    IsLegalPlay α β I₀ B (aliceMovesOfSeq σ B) ∧ ∀ n, P n (B n) (st n) := by
  intro B st
  have hB0 : B 0 = init.1 := congrArg Prod.fst (playWithState_zero σ init step)
  have hst0 : st 0 = init.2 := congrArg (fun p ↦ p.2.1) (playWithState_zero σ init step)
  have hA_eq : ∀ n, (playWithState σ init step n).2.2 = aliceMovesOfSeq σ B n :=
    playWithState_aliceMovesOfSeq σ init step
  have hrec : ∀ n : ℕ,
      (∀ k ≤ n, P k (B k) (st k)) ∧
      (∀ k ≤ n, IsLegalAliceStep (B k) (aliceMovesOfSeq σ B k)) ∧
      (∀ k < n, IsLegalBobNext α β (aliceMovesOfSeq σ B k) (B (k + 1))) := by
    intro n
    induction n with
    | zero =>
      have hA0 : IsLegalAliceStep (B 0) (aliceMovesOfSeq σ B 0) := by
        rw [aliceMovesOfSeq_zero]
        exact isLegalAliceStrategy_iff.mp hσ 0 (fun i ↦ B i) Fin.elim0
          (hB0 ▸ hinit_B) (fun k ↦ Fin.elim0 k) (fun k ↦ Fin.elim0 k)
      refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ by omega⟩
      · obtain rfl : k = 0 := by omega
        rwa [hB0, hst0]
      · obtain rfl : k = 0 := by omega
        exact hA0
    | succ m ih =>
      obtain ⟨hP_m, hA_m, hB_m⟩ := ih
      have hstep_m := hstep m (B m) (st m) (aliceMovesOfSeq σ B m) (hP_m m le_rfl) (hA_m m le_rfl)
      have hupd := playWithState_succ_fst_snd σ init step m
      rw [hA_eq m] at hupd
      have h1 : B (m + 1) = (step m (aliceMovesOfSeq σ B m) (st m)).1 := congrArg Prod.fst hupd
      have h2 : st (m + 1) = (step m (aliceMovesOfSeq σ B m) (st m)).2 := congrArg Prod.snd hupd
      have hB_next : IsLegalBobNext α β (aliceMovesOfSeq σ B m) (B (m + 1)) := by
        rw [h1]; exact hstep_m.1
      have hP_next : P (m + 1) (B (m + 1)) (st (m + 1)) := by
        rw [h1, h2]; exact hstep_m.2
      have hB_all : ∀ k < m + 1, IsLegalBobNext α β (aliceMovesOfSeq σ B k) (B (k + 1)) := by
        intro k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact hB_m k hlt
        · exact hB_next
      have hA_next : IsLegalAliceStep (B (m + 1)) (aliceMovesOfSeq σ B (m + 1)) := by
        rw [aliceMovesOfSeq_succ]
        exact isLegalAliceStrategy_iff.mp hσ (m + 1) (fun i ↦ B i)
          (fun k ↦ aliceMovesOfSeq σ B k) (hB0 ▸ hinit_B)
          (fun k ↦ hA_m k.1 (Nat.le_of_lt_succ k.2)) (fun k ↦ hB_all k.1 k.2)
      refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, hB_all⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hk) with hlt | rfl
        · exact hP_m k (Nat.le_of_lt_succ hlt)
        · exact hP_next
      · rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hk) with hlt | rfl
        · exact hA_m k (Nat.le_of_lt_succ hlt)
        · exact hA_next
  refine ⟨isLegalPlay_iff.mpr ⟨hB0 ▸ hinit_B, fun n ↦ (hrec n).2.1 n le_rfl,
    fun n ↦ (hrec (n + 1)).2.2 n (Nat.lt_succ_self n)⟩, fun n ↦ (hrec n).1 n le_rfl⟩

/-- Compactness preservation for the diagonal flow at any intermediate time between two nested
balls with controlled contraction ratio. -/
theorem intermediate_inHomCompact_of_mem_ball {c₁ c₂ r : ℝ}
    (hc1_0 : 0 < c₁) (hc1_1 : c₁ < 1) (hc2_0 : 0 < c₂) (hc2_1 : c₂ < 1)
    {bm bm' : BobMove ℝ} {xInf t : ℝ} (hbm : 0 < bm.radius) (hx : xInf ∈ bm.toSet)
    (hrad : c₂ * c₁ * bm.radius ≤ bm'.radius)
    (ht0 : ballFlowTime bm.radius ≤ t) (ht1 : t ≤ ballFlowTime bm'.radius)
    (hΛ : ballHomState bm.center bm.radius ∈ InHomCompact r) :
    diagFlow t • homLattice xInf ∈ InHomCompact (r * Real.sqrt (c₂ * c₁) / 2) := by
  obtain ⟨τ, w, _, _, _, hhom, _, hdist⟩ :=
    exists_intermediate_matrix_of_mem_ball hc1_0 hc1_1 hc2_0 hc2_1 hbm hx hrad ht0 ht1
  let G := diagFlow τ * horocycle w
  rw [hhom]
  refine mem_inHomCompact_iff.mpr fun u hu hu0 ↦ ?_
  let v := G⁻¹.1.mulVec u
  have hv : memLattice (ballHomState bm.center bm.radius) v :=
    (memLattice_smul_iff_inv G _ u).mp hu
  have hGv : G.1.mulVec v = u := sl2_mulVec_inv G u
  have hv0 : v ≠ 0 := fun h0 ↦ hu0 (by rw [← hGv, h0, Matrix.mulVec_zero])
  have hr_le : r ≤ ‖v‖ := mem_inHomCompact_iff.mp hΛ v hv hv0
  have hlow := hdist v
  rw [hGv] at hlow
  calc r * Real.sqrt (c₂ * c₁) / 2 = (2 / Real.sqrt (c₂ * c₁))⁻¹ * r := by
        rw [inv_div]; ring
    _ ≤ (2 / Real.sqrt (c₂ * c₁))⁻¹ * ‖v‖ :=
        mul_le_mul_of_nonneg_left hr_le (by positivity)
    _ ≤ ‖u‖ := hlow

/-- Endpoint specialization of `intermediate_inHomCompact_of_mem_ball` to a nested sub-ball. -/
theorem ballHomState_inHomCompact_of_subset {c₁ c₂ r : ℝ}
    (hc1_0 : 0 < c₁) (hc1_1 : c₁ < 1) (hc2_0 : 0 < c₂) (hc2_1 : c₂ < 1)
    {bm bm' : BobMove ℝ} (hbm : 0 < bm.radius) (hbm' : 0 < bm'.radius)
    (hsub : bm'.toSet ⊆ bm.toSet) (hrad : c₂ * c₁ * bm.radius ≤ bm'.radius)
    (hΛ : ballHomState bm.center bm.radius ∈ InHomCompact r) :
    ballHomState bm'.center bm'.radius ∈ InHomCompact (r * Real.sqrt (c₂ * c₁) / 2) := by
  have hx : bm'.center ∈ bm.toSet :=
    hsub (by rw [BobMove.toSet_def]; exact bm'.ball.center_mem_toSet hbm'.le)
  have hle : bm'.radius ≤ bm.radius :=
    radius_le_of_closedBall_subset hbm'.le
      (by simpa [BobMove.toSet_def, RapidBall.toSet_def] using hsub)
  have ht0 : ballFlowTime bm.radius ≤ ballFlowTime bm'.radius := by
    rw [ballFlowTime_def, ballFlowTime_def]
    linarith [Real.log_le_log hbm' hle]
  rw [ballHomState_def]
  exact intermediate_inHomCompact_of_mem_ball hc1_0 hc1_1 hc2_0 hc2_1 hbm hx hrad ht0 le_rfl hΛ

/-- From a lattice minimum inside a homogeneous compact set `InHomCompact ζ`, extract a rational
approximation $p / q_0$ to $x$ at scale $R$ with $q_0 \le C_0 R^{-1/2}$. -/
theorem exists_rational_approx_of_inHomCompact {ζ c₀ C₀ x R : ℝ}
    (hc₀ : 0 < c₀) (hR : 0 < R)
    (hmin : ∀ Λ ∈ InHomCompact ζ, ∃ a : Fin 2 → ℝ,
      IsPrimitiveLatticeVec Λ a ∧ c₀ ≤ |a 1| ∧ |a 1| ≤ C₀ ∧ |a 0 / a 1| ≤ 1 / 2)
    (hΛ : ballHomState x R ∈ InHomCompact ζ) :
    ∃ (p : ℤ) (q₀ : ℕ), 1 ≤ q₀ ∧
      (q₀ : ℝ) ≤ C₀ * R ^ (-(1 / 2 : ℝ)) ∧
      |(p : ℝ) / (q₀ : ℝ) - x| ≤ (1 / 2) * R := by
  obtain ⟨a, ha_prim, ha1_lo, ha1_hi, ha_rat⟩ := hmin _ hΛ
  have ha_mem := ha_prim.memLattice
  rw [ballHomState_def, memLattice_smul_iff_inv, memLattice_homLattice_iff] at ha_mem
  obtain ⟨p, q, hpq⟩ := ha_mem
  have ha_eq : a = vec2 (Real.exp (ballFlowTime R) * ((p : ℝ) - (q : ℝ) * x))
      (Real.exp (-ballFlowTime R) * (q : ℝ)) := by
    have hmul := congrArg (diagFlow (ballFlowTime R)).1.mulVec hpq
    rw [sl2_mulVec_inv, diagFlow_mulVec, vec2_zero, vec2_one] at hmul
    exact hmul.symm
  have ha0 : a 0 = R ^ (-(1 / 2 : ℝ)) * ((p : ℝ) - (q : ℝ) * x) := by
    rw [ha_eq, vec2_zero, exp_ballFlowTime hR]
  have ha1 : a 1 = R ^ (1 / 2 : ℝ) * (q : ℝ) := by
    rw [ha_eq, vec2_one, exp_neg_ballFlowTime hR]
  have hR_pos_half : 0 < R ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hR _
  have hR_neg_half : 0 < R ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hR _
  have hR_prod : R ^ (-(1 / 2 : ℝ)) * R ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hR]; norm_num
  have hR_div : R ^ (-(1 / 2 : ℝ)) / R ^ (1 / 2 : ℝ) = R⁻¹ := by
    rw [← Real.rpow_sub hR, show -(1 / 2 : ℝ) - 1 / 2 = -1 by norm_num, Real.rpow_neg_one]
  have hq0 : q ≠ 0 := by
    intro h0; rw [ha1, h0, Int.cast_zero, mul_zero, abs_zero] at ha1_lo; linarith
  have hq_abs_pos : 0 < q.natAbs := Int.natAbs_pos.mpr hq0
  have hq_le : (q.natAbs : ℝ) ≤ C₀ * R ^ (-(1 / 2 : ℝ)) := by
    have h1 : R ^ (1 / 2 : ℝ) * (q.natAbs : ℝ) ≤ C₀ := by
      have hcast : ((q.natAbs : ℕ) : ℝ) = |(q : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rw [hcast]
      rw [ha1, abs_mul, abs_of_pos hR_pos_half] at ha1_hi
      exact ha1_hi
    calc (q.natAbs : ℝ) = R ^ (-(1 / 2 : ℝ)) * (R ^ (1 / 2 : ℝ) * (q.natAbs : ℝ)) := by
          rw [← mul_assoc, hR_prod, one_mul]
      _ ≤ R ^ (-(1 / 2 : ℝ)) * C₀ := mul_le_mul_of_nonneg_left h1 hR_neg_half.le
      _ = C₀ * R ^ (-(1 / 2 : ℝ)) := mul_comm _ _
  have hrat_eq : ∀ (p' : ℤ) (q₀ : ℕ), (0 : ℝ) < (q₀ : ℝ) →
      ((p : ℝ) - (q : ℝ) * x) / (q : ℝ) = ((p' : ℝ) - (q₀ : ℝ) * x) / (q₀ : ℝ) →
      |(p' : ℝ) / (q₀ : ℝ) - x| ≤ (1 / 2) * R := by
    intro p' q₀ hq₀_pos hfrac
    have ha_div : a 0 / a 1 = ((p' : ℝ) / (q₀ : ℝ) - x) / R := by
      rw [ha0, ha1, mul_div_mul_comm, hR_div, hfrac, sub_div, mul_div_cancel_left₀ _ hq₀_pos.ne']
      ring
    rw [ha_div, abs_div, abs_of_pos hR, div_le_iff₀ hR] at ha_rat
    linarith
  rcases lt_or_gt_of_ne hq0 with hqn | hqp
  · refine ⟨-p, q.natAbs, hq_abs_pos, hq_le,
      hrat_eq (-p) q.natAbs (Nat.cast_pos.mpr hq_abs_pos) ?_⟩
    have hq_eq : (q.natAbs : ℝ) = -(q : ℝ) := by
      have hcast : ((q.natAbs : ℕ) : ℝ) = |(q : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rw [hcast, abs_of_neg (Int.cast_lt_zero.mpr hqn)]
    rw [hq_eq, Int.cast_neg]
    have hq_ne : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq0
    field_simp [hq_ne]; ring
  · refine ⟨p, q.natAbs, hq_abs_pos, hq_le,
      hrat_eq p q.natAbs (Nat.cast_pos.mpr hq_abs_pos) ?_⟩
    have hq_eq : (q.natAbs : ℝ) = (q : ℝ) := by
      have hcast : ((q.natAbs : ℕ) : ℝ) = |(q : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rw [hcast, abs_of_pos (Int.cast_pos.mpr hqp)]
    rw [hq_eq]

/-- Discrete intermediate-value step: if $r(n_1) \le t \le r(n_2)$ with $n_1 < n_2$, then some
adjacent step $[m, m + 1] \subseteq [n_1, n_2]$ brackets $t$. -/
theorem exists_intermediate_step {r : ℕ → ℝ} {t : ℝ} {n₁ n₂ : ℕ}
    (hle : n₁ ≤ n₂) (ht0 : r n₁ ≤ t) (ht1 : t ≤ r n₂) (hn : n₁ < n₂) :
    ∃ m : ℕ, n₁ ≤ m ∧ m < n₂ ∧ r m ≤ t ∧ t ≤ r (m + 1) := by
  induction n₂ with
  | zero => omega
  | succ k ih =>
    by_cases htk : t ≤ r k
    · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hn) with rfl | hlt
      · exact ⟨n₁, le_rfl, Nat.lt_succ_self n₁, ht0, ht1⟩
      · obtain ⟨m, hm1, hm2, h1, h2⟩ := ih (Nat.le_of_lt hlt) htk hlt
        exact ⟨m, hm1, Nat.lt_succ_of_lt hm2, h1, h2⟩
    · push Not at htk
      exact ⟨k, Nat.le_of_lt_succ hn, Nat.lt_succ_self k, htk.le, ht1⟩

end SharedHelpers

/-! ### Counterexample 1: Necessity of $\gamma \neq 0$ in Theorem 1.9 -/

section ZeroShiftCounterexample

private lemma wellApproxRpow_two_inter_badSet_eq_empty :
    wellApproxRpow 2 ∩ inhomBadCircleSet (0 : UnitAddCircle) = ∅ := by
  ext x
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  intro hxW hxB
  rw [inhomBadCircleSet_zero, mem_badSet] at hxB
  obtain ⟨c, hc, hbad⟩ := hxB
  rw [mem_wellApproxRpow, Filter.frequently_atTop] at hxW
  obtain ⟨q, hq_ge, hq_pos, hlt⟩ := hxW (Nat.ceil (1 / c) + 1)
  have hq_real : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hq_gt : 1 / c < (q : ℝ) := by
    have h1 : 1 / c ≤ (Nat.ceil (1 / c) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (1 / c) : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hq_ge
    linarith
  have hpow : (q : ℝ) * (q : ℝ) ^ (-(2 : ℝ)) = (q : ℝ)⁻¹ := by
    calc (q : ℝ) * (q : ℝ) ^ (-(2 : ℝ))
        = (q : ℝ) ^ (1 : ℝ) * (q : ℝ) ^ (-(2 : ℝ)) := by rw [Real.rpow_one]
      _ = (q : ℝ) ^ ((1 : ℝ) + -(2 : ℝ)) := (Real.rpow_add hq_real _ _).symm
      _ = (q : ℝ) ^ (-(1 : ℝ)) := by norm_num
      _ = (q : ℝ)⁻¹ := Real.rpow_neg_one _
  have h1 : c ≤ (q : ℝ) * Real.distInt ((q : ℝ) * x) := hbad q hq_pos
  have h2 : (q : ℝ) * Real.distInt ((q : ℝ) * x) < (q : ℝ)⁻¹ := by
    rw [← hpow]; exact mul_lt_mul_of_pos_left hlt hq_real
  have h3 : (q : ℝ)⁻¹ < c := by
    rw [inv_lt_comm₀ hq_real hc]; simpa [one_div] using hq_gt
  linarith

/-- Sharpness counterexample for Theorem 1.9 (`\label{thm:main}`): at
$\gamma = 0 \in \mathbb{R}/\mathbb{Z}$ and $\psi(q) = q^{-2}$,
$\mathcal{W}(\psi) \cap \mathbf{Bad}^0 = \emptyset$ is not strong $(\Psi, \alpha, \beta)$-rapid
winning on $[a_0, b_0]$ ($a_0 < b_0$) for any gauge $\Psi$ strictly positive on $(0, \rho_1]$ and
any $\alpha > 0$, $0 < \beta < 1$. -/
theorem not_theorem_main_zero_shift {Ψ : ℝ → ℝ} {α β a₀ b₀ ρ₁ : ℝ}
    (hα0 : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (hab : a₀ < b₀) (hρ₁ : 0 < ρ₁)
    (hΨ : ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₁ → 0 < Ψ ρ) :
    ¬ IsStrongPsiRapidWinningOn Ψ α β (Set.Icc a₀ b₀)
        (wellApproxRpow 2 ∩ inhomBadCircleSet (0 : UnitAddCircle)) := by
  rw [wellApproxRpow_two_inter_badSet_eq_empty, isStrongPsiRapidWinningOn_iff]
  rintro ⟨σ, hσ, hwin⟩
  let ρ₀ : ℝ := min ((b₀ - a₀) / 2) ρ₁
  have hρ₀_pos : 0 < ρ₀ := lt_min (by linarith) hρ₁
  have hρ₀_le : ρ₀ ≤ ρ₁ := min_le_right _ _
  let bm₀ : BobMove ℝ := ⟨⟨(a₀ + b₀) / 2, ρ₀⟩, min (α / 2) (Ψ ρ₀ / 2)⟩
  let step : ℕ → AliceMove ℝ → Unit → BobMove ℝ × Unit := fun n am _ ↦
    let ρ' := β * am.radius
    (⟨⟨am.center, ρ'⟩, min (α / 2) (Ψ ρ' / ((n : ℝ) + 2))⟩, ())
  have hinit_B : IsLegalBobInit α (Set.Icc a₀ b₀) bm₀ := by
    rw [isLegalBobInit_iff]
    refine ⟨?_, hρ₀_pos, lt_min (half_pos hα0) (half_pos (hΨ ρ₀ hρ₀_pos hρ₀_le)),
      (min_le_left _ _).trans_lt (half_lt_self hα0)⟩
    intro y hy
    rw [BobMove.mem_toSet_iff, Real.dist_eq] at hy
    have hρ₀_half : ρ₀ ≤ (b₀ - a₀) / 2 := min_le_left _ _
    have habs := abs_le.mp hy
    change -ρ₀ ≤ y - (a₀ + b₀) / 2 ∧ y - (a₀ + b₀) / 2 ≤ ρ₀ at habs
    exact ⟨by linarith, by linarith⟩
  let P : ℕ → BobMove ℝ → Unit → Prop := fun n bm _ ↦
    0 < bm.radius ∧ bm.radius ≤ β ^ n * ρ₀ ∧ bm.radius ≤ ρ₁ ∧
      bm.alpha ≤ Ψ bm.radius / ((n : ℝ) + 1)
  have hinit_P : P 0 bm₀ () := by
    refine ⟨hρ₀_pos, by simp [bm₀], hρ₀_le, ?_⟩
    have hpos := hΨ ρ₀ hρ₀_pos hρ₀_le
    change min (α / 2) (Ψ ρ₀ / 2) ≤ Ψ ρ₀ / ((0 : ℕ) + 1)
    exact (min_le_right _ _).trans (by simp; linarith)
  have hstep_ok : ∀ n bm s am, P n bm s → IsLegalAliceStep bm am →
      IsLegalBobNext α β am (step n am s).1 ∧ P (n + 1) (step n am s).1 (step n am s).2 := by
    intro n bm _ am ⟨_, hrad_pow, hrad_le1, _⟩ hA
    rw [isLegalAliceStep_iff] at hA
    have ham_le : am.radius ≤ bm.radius :=
      radius_le_of_closedBall_subset hA.2.2.le
        (by simpa [AliceMove.toSet_def, BobMove.toSet_def, RapidBall.toSet_def] using hA.1)
    have hρ'_pos : 0 < β * am.radius := mul_pos hβ0 hA.2.2
    have hρ'_pow : β * am.radius ≤ β ^ (n + 1) * ρ₀ := by
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (ham_le.trans hrad_pow) hβ0.le
    have hρ'_le1 : β * am.radius ≤ ρ₁ :=
      (mul_le_of_le_one_left hA.2.2.le hβ1.le).trans (ham_le.trans hrad_le1)
    have hΨ'_pos : 0 < Ψ (β * am.radius) := hΨ _ hρ'_pos hρ'_le1
    refine ⟨isLegalBobNext_iff.mpr ⟨?_, le_rfl, hρ'_pos,
      lt_min (half_pos hα0) (div_pos hΨ'_pos (by positivity)),
      (min_le_left _ _).trans_lt (half_lt_self hα0)⟩,
      hρ'_pos, hρ'_pow, hρ'_le1, ?_⟩
    · intro y hy
      rw [BobMove.mem_toSet_iff] at hy
      rw [AliceMove.mem_toSet_iff]
      exact hy.trans (mul_le_of_le_one_left hA.2.2.le hβ1.le)
    · change min (α / 2) (Ψ (β * am.radius) / ((n : ℝ) + 2)) ≤
        Ψ (β * am.radius) / (((n + 1 : ℕ) : ℝ) + 1)
      rw [show ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 by push_cast; ring]
      exact min_le_right _ _
  obtain ⟨hplay, hP⟩ := playWithState_legal hσ (bm₀, ()) hinit_B hinit_P hstep_ok
  set B := fun k ↦ (playWithState σ (bm₀, ()) step k).1
  have hrad_tendsto : Tendsto (fun n ↦ (B n).radius) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (hP n).1.le) (fun n ↦ (hP n).2.1)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).mul_const ρ₀)
  have hrapid : IsPsiRapidPlay Ψ B := by
    have hnn : ∀ᶠ n : ℕ in atTop, 0 ≤ (B n).alpha / Ψ (B n).radius :=
      Filter.Eventually.of_forall fun n ↦ by
        have hBα : 0 < (B n).alpha := by
          rcases n with _ | m
          · exact (isLegalBobInit_iff.mp (isLegalPlay_iff.mp hplay).1).2.2.1
          · exact (isLegalBobNext_iff.mp ((isLegalPlay_iff.mp hplay).2.2 m)).2.2.2.1
        exact div_nonneg hBα.le (hΨ _ (hP n).1 (hP n).2.2.1).le
    rw [isPsiRapidPlay_iff_of_eventually_nonneg hnn]
    intro ε hε
    rw [Filter.frequently_atTop]
    intro N
    let m := max N (Nat.ceil (1 / ε))
    refine ⟨m, le_max_left _ _, ?_⟩
    have hΨm : 0 < Ψ (B m).radius := hΨ _ (hP m).1 (hP m).2.2.1
    have hratio : (B m).alpha / Ψ (B m).radius ≤ 1 / ((m : ℝ) + 1) := by
      rw [div_le_iff₀ hΨm]
      calc (B m).alpha ≤ Ψ (B m).radius / ((m : ℝ) + 1) := (hP m).2.2.2
        _ = 1 / ((m : ℝ) + 1) * Ψ (B m).radius := by ring
    have hm_gt : 1 / ε < (m : ℝ) + 1 := by
      have h1 : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (1 / ε) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
      linarith
    have hinv : 1 / ((m : ℝ) + 1) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      have := (div_lt_iff₀ hε).mp hm_gt
      linarith
    exact hratio.trans hinv
  rcases (aliceWinsPlay_iff.mp (hwin B hplay)) with h1 | h2 | ⟨_, _, hx⟩
  · exact h1 hrad_tendsto
  · exact h2 hrapid
  · exact hx

/-- Corollary of `not_theorem_main_zero_shift`: at $\gamma = 0 \in \mathbb{R}/\mathbb{Z}$,
$\mathcal{W}(2) \cap \mathbf{Bad}^0$ is not eventually strong
$\Psi_{q \mapsto q^{-2}, a, b, c_*}$-rapid winning on $[a_0, b_0]$ for any $0 < a < b$,
$c_* > 0$, and $a_0 < b_0$. -/
theorem not_theorem_main_zero_shift_eventually {a b cStar a₀ b₀ : ℝ}
    (ha : 0 < a) (hab : a < b) (hc : 0 < cStar) (hI : a₀ < b₀) :
    ¬ IsEventuallyStrongPsiRapidWinningOn
        (rapidGaugeOfApprox (fun q ↦ (q : ℝ) ^ (-(2 : ℝ))) a b cStar) (Set.Icc a₀ b₀)
        (wellApproxRpow 2 ∩ inhomBadCircleSet (0 : UnitAddCircle)) := by
  rw [isEventuallyStrongPsiRapidWinningOn_iff]
  rintro ⟨α, hα0, _, β₀, hβ₀, hfor⟩
  let M : ℝ := max (2 / a) (2 / (b - a))
  have hM_pos : 0 < M := lt_of_lt_of_le (div_pos zero_lt_two ha) (le_max_left _ _)
  let ρ₁ : ℝ := M ^ (-(2 : ℝ))
  have hρ₁_pos : 0 < ρ₁ := Real.rpow_pos_of_pos hM_pos _
  have hΨ_pos : ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₁ →
      0 < rapidGaugeOfApprox (fun q ↦ (q : ℝ) ^ (-(2 : ℝ))) a b cStar ρ := by
    intro ρ hρ0 hρ1
    let Q : ℝ := ρ ^ (-(1 / 2 : ℝ))
    have hQ_ge : M ≤ Q := by
      have h1 : ρ₁ ^ (-(1 / 2 : ℝ)) ≤ ρ ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hρ0 hρ1 (by norm_num)
      have h2 : ρ₁ ^ (-(1 / 2 : ℝ)) = M := by
        rw [show ρ₁ = M ^ (-(2 : ℝ)) from rfl, ← Real.rpow_mul hM_pos.le]; norm_num
      rwa [h2] at h1
    have hQ_pos : 0 < Q := lt_of_lt_of_le hM_pos hQ_ge
    have haQ : 2 ≤ a * Q := by
      have := (div_le_iff₀ ha).mp ((le_max_left _ _).trans hQ_ge)
      linarith
    have hbaQ : 2 ≤ (b - a) * Q := by
      have := (div_le_iff₀ (sub_pos.mpr hab)).mp ((le_max_right _ _).trans hQ_ge)
      linarith
    let q₀ : ℕ := Nat.ceil (a * Q)
    have hq₀1 : 1 ≤ q₀ := by
      exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
    have hq₀a : a * Q ≤ (q₀ : ℝ) := Nat.le_ceil _
    have hq₀b : (q₀ : ℝ) ≤ b * Q := by
      have hlt : (q₀ : ℝ) < a * Q + 1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    have hbQ_pos : 0 < b * Q := mul_pos (lt_trans ha hab) hQ_pos
    have hinf : (b * Q)⁻¹ ≤ denomWindowInf (fun q ↦ (q : ℝ) ^ (-(2 : ℝ))) a b Q := by
      refine le_denomWindowInf ⟨q₀, hq₀1, hq₀a, hq₀b⟩ fun q hq1 _ hqb ↦ ?_
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
      have hpow : (q : ℝ) * (q : ℝ) ^ (-(2 : ℝ)) = (q : ℝ)⁻¹ := by
        calc (q : ℝ) * (q : ℝ) ^ (-(2 : ℝ))
            = (q : ℝ) ^ (1 : ℝ) * (q : ℝ) ^ (-(2 : ℝ)) := by rw [Real.rpow_one]
          _ = (q : ℝ) ^ ((1 : ℝ) + -(2 : ℝ)) := (Real.rpow_add hq_pos _ _).symm
          _ = (q : ℝ) ^ (-(1 : ℝ)) := by norm_num
          _ = (q : ℝ)⁻¹ := Real.rpow_neg_one _
      rw [hpow]
      exact (inv_le_inv₀ hbQ_pos hq_pos).mpr hqb
    rw [rapidGaugeOfApprox_def]
    exact mul_pos hc (lt_of_lt_of_le (inv_pos.mpr hbQ_pos) hinf)
  let β : ℝ := min (β₀ / 2) (1 / 2)
  exact not_theorem_main_zero_shift hα0 (lt_min (half_pos hβ₀) (by norm_num))
    ((min_le_right _ _).trans_lt (by norm_num)) hI hρ₁_pos hΨ_pos
    (hfor β (lt_min (half_pos hβ₀) (by norm_num))
      ((min_le_left _ _).trans_lt (half_lt_self hβ₀)))

end ZeroShiftCounterexample

/-! ### Lacunary Construction for the Fixed-Window Counterexample -/

section LacunaryConstruction

/-- Base integer multiplier $M_0(a, b)$ ensuring that the lacunary windows $[a Q_k, b Q_k]$ are
nonempty, pairwise separated, and have $M_0 \ge 2$. -/
noncomputable def lacunaryM0 (a b : ℝ) : ℕ :=
  max (Nat.ceil (2 / (b - a)) + 1)
    (max (Nat.ceil (2 / a) + 1) (Nat.ceil (2 * b / a) + 2))

/-- Definitional equality unfolding `lacunaryM0`. -/
theorem lacunaryM0_def (a b : ℝ) :
    lacunaryM0 a b =
      max (Nat.ceil (2 / (b - a)) + 1)
        (max (Nat.ceil (2 / a) + 1) (Nat.ceil (2 * b / a) + 2)) := by
  rfl

/-- Lacunary integer scale sequence $Q_k$ adapted to fixed window constants $0 < a < b$ so that
the denominator windows $[a Q_k, b Q_k]$ are nonempty, pairwise disjoint, and have super-geometric
gaps $Q_{k+1} / Q_k = M_0 2^{k+1}$. -/
noncomputable def lacunaryQ (a b : ℝ) : ℕ → ℕ
  | 0 => lacunaryM0 a b
  | k + 1 => lacunaryM0 a b * 2 ^ (k + 1) * lacunaryQ a b k

/-- Stage-$0$ equation for `lacunaryQ`. -/
theorem lacunaryQ_zero (a b : ℝ) : lacunaryQ a b 0 = lacunaryM0 a b := by rfl

/-- Recursive step equation for `lacunaryQ`. -/
theorem lacunaryQ_succ (a b : ℝ) (k : ℕ) :
    lacunaryQ a b (k + 1) = lacunaryM0 a b * 2 ^ (k + 1) * lacunaryQ a b k := by rfl

/-- The base multiplier satisfies $2 \le M_0(a, b)$. -/
theorem two_le_lacunaryM0 (a b : ℝ) : 2 ≤ lacunaryM0 a b := by
  rw [lacunaryM0_def]
  exact le_trans (le_trans (Nat.le_add_left 2 _) (le_max_right _ _)) (le_max_right _ _)

private lemma lacunaryM0_gt_two_div_sub (a b : ℝ) : 2 / (b - a) < (lacunaryM0 a b : ℝ) := by
  have h2 : Nat.ceil (2 / (b - a)) + 1 ≤ lacunaryM0 a b := by
    rw [lacunaryM0_def]; exact le_max_left _ _
  have h3 : (Nat.ceil (2 / (b - a)) : ℝ) + 1 ≤ (lacunaryM0 a b : ℝ) := by exact_mod_cast h2
  linarith [Nat.le_ceil (2 / (b - a))]

private lemma lacunaryM0_gt_two_div_a (a b : ℝ) : 2 / a < (lacunaryM0 a b : ℝ) := by
  have h2 : Nat.ceil (2 / a) + 1 ≤ lacunaryM0 a b := by
    rw [lacunaryM0_def]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have h3 : (Nat.ceil (2 / a) : ℝ) + 1 ≤ (lacunaryM0 a b : ℝ) := by exact_mod_cast h2
  linarith [Nat.le_ceil (2 / a)]

private lemma lacunaryM0_gt_two_b_div_a (a b : ℝ) : 2 * b / a < (lacunaryM0 a b : ℝ) := by
  have h2 : Nat.ceil (2 * b / a) + 2 ≤ lacunaryM0 a b := by
    rw [lacunaryM0_def]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have h3 : (Nat.ceil (2 * b / a) : ℝ) + 2 ≤ (lacunaryM0 a b : ℝ) := by exact_mod_cast h2
  linarith [Nat.le_ceil (2 * b / a)]

/-- Lower growth bound $M_0(a, b) \cdot 2^k \le Q_k$. -/
theorem lacunaryM0_mul_two_pow_le_lacunaryQ (a b : ℝ) :
    ∀ k : ℕ, lacunaryM0 a b * 2 ^ k ≤ lacunaryQ a b k
  | 0 => by simp [lacunaryQ_zero]
  | k + 1 => by
    rw [lacunaryQ_succ]
    have hM := two_le_lacunaryM0 a b
    have hih := lacunaryM0_mul_two_pow_le_lacunaryQ a b k
    exact Nat.le_mul_of_pos_right _ (le_trans (by omega)
      (le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hih))

/-- Positivity of every lacunary scale $Q_k$. -/
theorem lacunaryQ_pos (a b : ℝ) (k : ℕ) : 0 < lacunaryQ a b k := by
  nlinarith [lacunaryM0_mul_two_pow_le_lacunaryQ a b k, two_le_lacunaryM0 a b,
    show 0 < 2 ^ k by positivity]

/-- Strict monotonicity of the lacunary scale sequence $Q_k$. -/
theorem lacunaryQ_strictMono (a b : ℝ) : StrictMono (lacunaryQ a b) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [lacunaryQ_succ]
  have h2 : 2 ≤ 2 ^ (k + 1) :=
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos k)
  have h4 : 4 ≤ lacunaryM0 a b * 2 ^ (k + 1) := by nlinarith [two_le_lacunaryM0 a b]
  nlinarith [lacunaryQ_pos a b k]

private lemma lacunaryQ_window_sep {a b : ℝ} (ha : 0 < a) (hab : a < b) (k : ℕ) :
    b * (lacunaryQ a b k : ℝ) < a * (lacunaryQ a b (k + 1) : ℝ) := by
  rw [lacunaryQ_succ]; push_cast
  have hM : 2 * b < a * (lacunaryM0 a b : ℝ) := by
    linarith [(div_lt_iff₀ ha).mp (lacunaryM0_gt_two_b_div_a a b)]
  have hQ : (0 : ℝ) < (lacunaryQ a b k : ℝ) := Nat.cast_pos.mpr (lacunaryQ_pos a b k)
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
    exact_mod_cast (calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos k))
  have hprod : 2 * b < a * (lacunaryM0 a b : ℝ) * (2 : ℝ) ^ (k + 1) := by
    nlinarith [lt_trans ha hab]
  nlinarith [lt_trans ha hab]

private lemma lacunaryQ_window_unique {a b : ℝ} (ha : 0 < a) (hab : a < b) {k₁ k₂ : ℕ} {q : ℝ}
    (h1 : a * (lacunaryQ a b k₁ : ℝ) ≤ q ∧ q ≤ b * (lacunaryQ a b k₁ : ℝ))
    (h2 : a * (lacunaryQ a b k₂ : ℝ) ≤ q ∧ q ≤ b * (lacunaryQ a b k₂ : ℝ)) : k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have hmono : (lacunaryQ a b (k₁ + 1) : ℝ) ≤ (lacunaryQ a b k₂ : ℝ) :=
      Nat.cast_le.mpr ((lacunaryQ_strictMono a b).monotone hlt)
    nlinarith [lacunaryQ_window_sep ha hab k₁]
  · rfl
  · have hmono : (lacunaryQ a b (k₂ + 1) : ℝ) ≤ (lacunaryQ a b k₁ : ℝ) :=
      Nat.cast_le.mpr ((lacunaryQ_strictMono a b).monotone hgt)
    nlinarith [lacunaryQ_window_sep ha hab k₂]

private lemma lacunaryQ_window_nonempty {a b : ℝ} (ha : 0 < a) (hab : a < b) (k : ℕ) :
    ∃ q : ℕ, 1 ≤ q ∧ a * (lacunaryQ a b k : ℝ) ≤ (q : ℝ) ∧
      (q : ℝ) ≤ b * (lacunaryQ a b k : ℝ) := by
  have hQM : (lacunaryM0 a b : ℝ) ≤ (lacunaryQ a b k : ℝ) := by
    exact_mod_cast le_trans (Nat.le_mul_of_pos_right _ (by positivity))
      (lacunaryM0_mul_two_pow_le_lacunaryQ a b k)
  have haQ : 2 < a * (lacunaryQ a b k : ℝ) := by
    nlinarith [(div_lt_iff₀ ha).mp (lacunaryM0_gt_two_div_a a b)]
  have hbaQ : 2 < (b - a) * (lacunaryQ a b k : ℝ) := by
    nlinarith [(div_lt_iff₀ (sub_pos.mpr hab)).mp (lacunaryM0_gt_two_div_sub a b)]
  let q := Nat.ceil (a * (lacunaryQ a b k : ℝ))
  refine ⟨q, Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne', Nat.le_ceil _, ?_⟩
  linarith [Nat.ceil_lt_add_one (show 0 ≤ a * (lacunaryQ a b k : ℝ) by linarith)]

/-- Lacunary approximation function $\psi(q)$ equal to $(q (k + 1))^{-1}$ inside each window
$[a Q_k, b Q_k]$ and $2^{-q}$ outside all windows. -/
noncomputable def lacunaryPsi (a b : ℝ) (q : ℕ) : ℝ :=
  @dite ℝ (∃ k : ℕ, a * (lacunaryQ a b k : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ b * (lacunaryQ a b k : ℝ))
    (Classical.propDecidable _)
    (fun h ↦ 1 / ((q : ℝ) * ((h.choose : ℝ) + 1)))
    (fun _ ↦ (2 : ℝ) ^ (-(q : ℝ)))

/-- Definitional equality unfolding `lacunaryPsi`. -/
theorem lacunaryPsi_def (a b : ℝ) (q : ℕ) :
    lacunaryPsi a b q =
      @dite ℝ
        (∃ k : ℕ, a * (lacunaryQ a b k : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ b * (lacunaryQ a b k : ℝ))
        (Classical.propDecidable _)
        (fun h ↦ 1 / ((q : ℝ) * ((h.choose : ℝ) + 1)))
        (fun _ ↦ (2 : ℝ) ^ (-(q : ℝ))) := by rfl

/-- Positivity of `lacunaryPsi` on all positive integers $q \ge 1$. -/
theorem lacunaryPsi_pos (a b : ℝ) {q : ℕ} (hq : 1 ≤ q) : 0 < lacunaryPsi a b q := by
  rw [lacunaryPsi_def]
  split_ifs with h
  · have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq; positivity
  · positivity

private lemma lacunaryPsi_eq_of_mem_window {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {k q : ℕ} (hqa : a * (lacunaryQ a b k : ℝ) ≤ (q : ℝ))
    (hqb : (q : ℝ) ≤ b * (lacunaryQ a b k : ℝ)) :
    lacunaryPsi a b q = 1 / ((q : ℝ) * ((k : ℝ) + 1)) := by
  have hex :
      ∃ j : ℕ, a * (lacunaryQ a b j : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ b * (lacunaryQ a b j : ℝ) :=
    ⟨k, hqa, hqb⟩
  rw [lacunaryPsi_def, dite_eq_left_of_eq_true (eq_true hex),
    lacunaryQ_window_unique ha hab hex.choose_spec ⟨hqa, hqb⟩]

private lemma lacunaryPsi_eq_of_gap {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {k q : ℕ} (hlo : b * (lacunaryQ a b k : ℝ) < (q : ℝ))
    (hhi : (q : ℝ) < a * (lacunaryQ a b (k + 1) : ℝ)) :
    lacunaryPsi a b q = (2 : ℝ) ^ (-(q : ℝ)) := by
  rw [lacunaryPsi_def]
  split_ifs with h
  · exfalso
    obtain ⟨j, hj1, hj2⟩ := h
    rcases le_or_gt j k with hjk | hkj
    · have hmono : (lacunaryQ a b j : ℝ) ≤ (lacunaryQ a b k : ℝ) :=
        Nat.cast_le.mpr ((lacunaryQ_strictMono a b).monotone hjk)
      nlinarith [lt_trans ha hab]
    · have hmono : (lacunaryQ a b (k + 1) : ℝ) ≤ (lacunaryQ a b j : ℝ) :=
        Nat.cast_le.mpr ((lacunaryQ_strictMono a b).monotone hkj)
      nlinarith
  · rfl

/-- Convergence $\psi(q) \to 0$ as $q \to \infty$ for `lacunaryPsi`. -/
theorem lacunaryPsi_tendsto_zero (a b : ℝ) : Tendsto (lacunaryPsi a b) atTop (𝓝 0) := by
  have h1 : Tendsto (fun q : ℕ ↦ (1 : ℝ) / (q : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h2 : Tendsto (fun q : ℕ ↦ (1 / 2 : ℝ) ^ q) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hmax : Tendsto (fun q : ℕ ↦ max ((1 : ℝ) / (q : ℝ)) ((1 / 2 : ℝ) ^ q)) atTop (𝓝 0) := by
    simpa using h1.max h2
  refine squeeze_zero' ?_ ?_ hmax
  · refine eventually_atTop.mpr ⟨1, fun q hq ↦ (lacunaryPsi_pos a b hq).le⟩
  · refine eventually_atTop.mpr ⟨1, fun q hq ↦ ?_⟩
    rw [lacunaryPsi_def]
    split_ifs with h
    · refine le_trans ?_ (le_max_left _ _)
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
      have hc : (1 : ℝ) ≤ (h.choose : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) h.choose]
      rw [div_le_div_iff₀ (by positivity) hq_pos]; nlinarith
    · refine le_trans ?_ (le_max_right _ _)
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, ← inv_pow, one_div]

/-- Exact evaluation of the rapid gauge attached to `lacunaryPsi` at the lacunary scales
$\rho = Q_k^{-2}$. -/
theorem rapidGaugeOfApprox_lacunaryPsi {a b cStar : ℝ} (ha : 0 < a) (hab : a < b)
    (k : ℕ) :
    rapidGaugeOfApprox (lacunaryPsi a b) a b cStar ((lacunaryQ a b k : ℝ) ^ (-(2 : ℝ))) =
      cStar / ((k : ℝ) + 1) := by
  have hQ_pos : (0 : ℝ) < (lacunaryQ a b k : ℝ) := Nat.cast_pos.mpr (lacunaryQ_pos a b k)
  have hpow : ((lacunaryQ a b k : ℝ) ^ (-(2 : ℝ))) ^ (-(1 / 2 : ℝ)) = (lacunaryQ a b k : ℝ) := by
    rw [← Real.rpow_mul hQ_pos.le]; norm_num
  rw [rapidGaugeOfApprox_def, hpow]
  obtain ⟨q₀, hq₀1, hq₀a, hq₀b⟩ := lacunaryQ_window_nonempty ha hab k
  have hinf : denomWindowInf (lacunaryPsi a b) a b (lacunaryQ a b k : ℝ) =
      1 / ((k : ℝ) + 1) := by
    refine le_antisymm ?_ ?_
    · have hle := denomWindowInf_le_mul_apply (fun q hq ↦ (lacunaryPsi_pos a b hq).le)
        hq₀1 hq₀a hq₀b
      rw [lacunaryPsi_eq_of_mem_window ha hab hq₀a hq₀b] at hle
      have hq₀_ne : (q₀ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq₀1).ne'
      have heq : (q₀ : ℝ) * (1 / ((q₀ : ℝ) * ((k : ℝ) + 1))) = 1 / ((k : ℝ) + 1) := by
        field_simp [hq₀_ne]
      rwa [heq] at hle
    · refine le_denomWindowInf ⟨q₀, hq₀1, hq₀a, hq₀b⟩ fun q hq1 hqa hqb ↦ ?_
      rw [lacunaryPsi_eq_of_mem_window ha hab hqa hqb]
      have hq_ne : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq1).ne'
      have heq : (q : ℝ) * (1 / ((q : ℝ) * ((k : ℝ) + 1))) = 1 / ((k : ℝ) + 1) := by
        field_simp [hq_ne]
      rw [heq]
  rw [hinf]; ring

/-- Numerical bound $2 < \mathrm{growthFactor}(1/8)$. -/
theorem two_lt_growthFactor_one_eighth : (2 : ℝ) < growthFactor (1 / 8) := by
  rw [growthFactor_def, lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 / 8))]
  have hsq : Real.sqrt (1 / 8) ^ 2 = 1 / 8 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 / 8)]

/-- Window-case avoidance estimate: if $x_\infty$ lies within $Q_k^{-2}$ of
$p / q_0 + 10 Q_k^{-2}$ with $q_0 \le Q_k / (2000 (b + 1))$, then every $q \in [a Q_k, b Q_k]$
satisfies $\|q x_\infty\|_{\mathbb{Z}} \ge \psi(q)$. -/
theorem counterexample_case1_window {a b xInf : ℝ} (ha : 0 < a) (hab : a < b)
    {k q q₀ : ℕ} {p : ℤ} (hq₀1 : 1 ≤ q₀)
    (hqa : a * (lacunaryQ a b k : ℝ) ≤ (q : ℝ))
    (hqb : (q : ℝ) ≤ b * (lacunaryQ a b k : ℝ))
    (hq₀_le : (q₀ : ℝ) ≤ (lacunaryQ a b k : ℝ) / (2000 * (b + 1)))
    (hx : |xInf - ((p : ℝ) / (q₀ : ℝ) + 10 * (lacunaryQ a b k : ℝ) ^ (-(2 : ℝ)))| ≤
      (lacunaryQ a b k : ℝ) ^ (-(2 : ℝ)))
    (hQ_big : 22 * b ≤ (lacunaryQ a b k : ℝ))
    (hk1 : 1 ≤ 9 * a ^ 2 * ((k : ℝ) + 1))
    (hk2 : 1 ≤ 1989 * a * b * ((k : ℝ) + 1)) :
    lacunaryPsi a b q ≤ Real.distInt ((q : ℝ) * xInf) := by
  have hb : 0 < b := lt_trans ha hab
  have hQ_pos : (0 : ℝ) < (lacunaryQ a b k : ℝ) := Nat.cast_pos.mpr (lacunaryQ_pos a b k)
  have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le (mul_pos ha hQ_pos) hqa
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀1
  have hQinv2 : (lacunaryQ a b k : ℝ) ^ (-(2 : ℝ)) = ((lacunaryQ a b k : ℝ) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hQ_pos.le, Real.rpow_two]
  rw [lacunaryPsi_eq_of_mem_window ha hab hqa hqb]
  let εx : ℝ := xInf - (p : ℝ) / (q₀ : ℝ)
  have hε_lo : 9 * (lacunaryQ a b k : ℝ) ^ (-(2 : ℝ)) ≤ εx := by
    have := (abs_le.mp hx).1; dsimp [εx]; linarith
  have hε_nn : 0 ≤ εx := le_trans (by positivity) hε_lo
  have hε_hi : εx ≤ 11 * (lacunaryQ a b k : ℝ) ^ (-(2 : ℝ)) := by
    have := (abs_le.mp hx).2; dsimp [εx]; linarith
  have hqε_hi : (q : ℝ) * εx ≤ 11 * b / (lacunaryQ a b k : ℝ) := by
    calc (q : ℝ) * εx
        ≤ (b * (lacunaryQ a b k : ℝ)) * (11 * (lacunaryQ a b k : ℝ) ^ (-(2 : ℝ))) :=
          mul_le_mul hqb hε_hi hε_nn (by positivity)
      _ = 11 * b / (lacunaryQ a b k : ℝ) := by rw [hQinv2]; field_simp [hQ_pos.ne']
  have hqε_half : (q : ℝ) * εx ≤ 1 / 2 := by
    refine hqε_hi.trans ?_
    rw [div_le_iff₀ hQ_pos]; linarith
  have hqx_eq : (q : ℝ) * xInf = ((q : ℝ) * (p : ℝ)) / (q₀ : ℝ) + (q : ℝ) * εx := by
    dsimp [εx]; ring
  by_cases hdvd : (q₀ : ℤ) ∣ (q : ℤ) * p
  · obtain ⟨m, hm⟩ := hdvd
    have hrat_int : ((q : ℝ) * (p : ℝ)) / (q₀ : ℝ) = (m : ℝ) := by
      have hmR : (q : ℝ) * (p : ℝ) = (q₀ : ℝ) * (m : ℝ) := by exact_mod_cast hm
      rw [hmR, mul_div_cancel_left₀ _ hq₀_pos.ne']
    have hdist_eq : Real.distInt ((q : ℝ) * xInf) = Real.distInt ((q : ℝ) * εx) := by
      rw [hqx_eq, hrat_int, add_comm,
        show (q : ℝ) * εx + (m : ℝ) = (q : ℝ) * εx - ((-m : ℤ) : ℝ) by push_cast; ring,
        Real.distInt_sub_intCast]
    rw [hdist_eq]
    have hdist_ge : (q : ℝ) * εx ≤ Real.distInt ((q : ℝ) * εx) :=
      le_distInt_of_nonneg_of_le_half (mul_nonneg hq_pos.le hε_nn) hqε_half
    refine le_trans ?_ hdist_ge
    rw [div_le_iff₀ (by positivity)]
    have hqε_lo : 9 * (q : ℝ) ^ 2 / (lacunaryQ a b k : ℝ) ^ 2 ≤ (q : ℝ) * ((q : ℝ) * εx) := by
      have h1 : 9 * ((lacunaryQ a b k : ℝ) ^ 2)⁻¹ ≤ εx := by rwa [← hQinv2]
      calc 9 * (q : ℝ) ^ 2 / (lacunaryQ a b k : ℝ) ^ 2
          = (q : ℝ) * ((q : ℝ) * (9 * ((lacunaryQ a b k : ℝ) ^ 2)⁻¹)) := by ring
        _ ≤ (q : ℝ) * ((q : ℝ) * εx) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hq_pos.le) hq_pos.le
    have ha2 : 9 * a ^ 2 ≤ 9 * (q : ℝ) ^ 2 / (lacunaryQ a b k : ℝ) ^ 2 := by
      rw [le_div_iff₀ (pow_pos hQ_pos 2)]
      nlinarith [mul_nonneg ha.le hQ_pos.le]
    nlinarith [le_trans ha2 hqε_lo]
  · rw [Real.distInt_def]
    set m : ℤ := round ((q : ℝ) * xInf)
    have hne : (q : ℤ) * p - m * (q₀ : ℤ) ≠ 0 := fun h0 ↦ hdvd ⟨m, by linarith⟩
    have h1 : (1 : ℝ) ≤ |(q : ℝ) * (p : ℝ) - (m : ℝ) * (q₀ : ℝ)| := by
      exact_mod_cast Int.one_le_abs hne
    have hfrac_ge : 1 / (q₀ : ℝ) ≤ |((q : ℝ) * (p : ℝ)) / (q₀ : ℝ) - (m : ℝ)| := by
      have heq : ((q : ℝ) * (p : ℝ)) / (q₀ : ℝ) - (m : ℝ) =
          ((q : ℝ) * (p : ℝ) - (m : ℝ) * (q₀ : ℝ)) / (q₀ : ℝ) := by field_simp [hq₀_pos.ne']
      rw [heq, abs_div, abs_of_pos hq₀_pos, div_le_div_iff_of_pos_right hq₀_pos]
      exact h1
    have hinv_ge : 2000 * (b + 1) / (lacunaryQ a b k : ℝ) ≤ 1 / (q₀ : ℝ) := by
      rw [div_le_div_iff₀ hQ_pos hq₀_pos]
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2000 * (b + 1))).mp hq₀_le
      linarith
    have htri : |((q : ℝ) * (p : ℝ)) / (q₀ : ℝ) - (m : ℝ)| - |(q : ℝ) * εx| ≤
        |(q : ℝ) * xInf - (m : ℝ)| := by
      have hsub : (q : ℝ) * xInf - (m : ℝ) =
          (((q : ℝ) * (p : ℝ)) / (q₀ : ℝ) - (m : ℝ)) - (-((q : ℝ) * εx)) := by
        rw [hqx_eq]; ring
      rw [hsub, ← abs_neg ((q : ℝ) * εx)]
      exact abs_sub_abs_le_abs_sub _ _
    have hqε_abs : |(q : ℝ) * εx| ≤ 11 * b / (lacunaryQ a b k : ℝ) := by
      rw [abs_of_nonneg (mul_nonneg hq_pos.le hε_nn)]; exact hqε_hi
    have hdist_ge : 1989 * b / (lacunaryQ a b k : ℝ) ≤ |(q : ℝ) * xInf - (m : ℝ)| := by
      have hdiff : 1989 * b / (lacunaryQ a b k : ℝ) ≤
          2000 * (b + 1) / (lacunaryQ a b k : ℝ) - 11 * b / (lacunaryQ a b k : ℝ) := by
        rw [← sub_div, div_le_div_iff_of_pos_right hQ_pos]; linarith
      linarith
    refine le_trans ?_ hdist_ge
    rw [div_le_iff₀ (by positivity)]
    have hmul : 1989 * a * b ≤ (q : ℝ) * (1989 * b / (lacunaryQ a b k : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hQ_pos]; nlinarith
    nlinarith

/-- Gap-case avoidance estimate: if the diagonal orbit of $x_\infty$ remains in
`InHomCompact (c_cont / (k + 2))` over a flow-time interval containing
$\log (2 (k + 2) q / c_{\mathrm{cont}})$ for $q \in (b Q_k, a Q_{k+1})$, then
$\|q x_\infty\|_{\mathbb{Z}} \ge 2^{-q} = \psi(q)$. -/
theorem counterexample_case2_gap {a b xInf c_cont : ℝ} (ha : 0 < a) (hab : a < b)
    (hc_pos : 0 < c_cont) {k q : ℕ}
    (hlo : b * (lacunaryQ a b k : ℝ) < (q : ℝ))
    (hhi : (q : ℝ) < a * (lacunaryQ a b (k + 1) : ℝ))
    {R_lo R_hi : ℝ} (hR_lo : 0 < R_lo) (hR_hi : 0 < R_hi)
    (hflow : ∀ t : ℝ, ballFlowTime R_lo ≤ t → t ≤ ballFlowTime R_hi →
      diagFlow t • homLattice xInf ∈ InHomCompact (c_cont / ((k : ℝ) + 2)))
    (ht_lo : R_lo ^ (-(1 / 2 : ℝ)) ≤ 2 * ((k : ℝ) + 2) * (q : ℝ) / c_cont)
    (ht_hi : 2 * ((k : ℝ) + 2) * (q : ℝ) / c_cont ≤ R_hi ^ (-(1 / 2 : ℝ)))
    (hexp : (2 / c_cont ^ 2) * (q : ℝ) ^ 3 ≤ (2 : ℝ) ^ q) :
    lacunaryPsi a b q ≤ Real.distInt ((q : ℝ) * xInf) := by
  have hb : 0 < b := lt_trans ha hab
  have hQ_pos : (0 : ℝ) < (lacunaryQ a b k : ℝ) := Nat.cast_pos.mpr (lacunaryQ_pos a b k)
  have hq_pos : (0 : ℝ) < (q : ℝ) := lt_trans (mul_pos hb hQ_pos) hlo
  rw [lacunaryPsi_eq_of_gap ha hab hlo hhi]
  let δk : ℝ := c_cont / ((k : ℝ) + 2)
  have hδ_pos : 0 < δk := div_pos hc_pos (by positivity)
  let t : ℝ := Real.log (2 * (q : ℝ) / δk)
  have hexp_t : Real.exp t = 2 * (q : ℝ) / δk := Real.exp_log (by positivity)
  have h2qδ : 2 * (q : ℝ) / δk = 2 * ((k : ℝ) + 2) * (q : ℝ) / c_cont := by
    dsimp [δk]; field_simp [hc_pos.ne']
  have ht0 : ballFlowTime R_lo ≤ t := by
    rw [← Real.exp_le_exp, exp_ballFlowTime hR_lo, hexp_t, h2qδ]; exact ht_lo
  have ht1 : t ≤ ballFlowTime R_hi := by
    rw [← Real.exp_le_exp, exp_ballFlowTime hR_hi, hexp_t, h2qδ]; exact ht_hi
  have hcomp := hflow t ht0 ht1
  let p : ℤ := round ((q : ℝ) * xInf)
  have hdist : Real.distInt ((q : ℝ) * xInf) = |(p : ℝ) - (q : ℝ) * xInf| := by
    rw [Real.distInt_def, abs_sub_comm]
  have hv_mem : memLattice (diagFlow t • homLattice xInf)
      (vec2 (Real.exp t * ((p : ℝ) - (q : ℝ) * xInf)) (Real.exp (-t) * (q : ℝ))) := by
    rw [memLattice_smul_iff_inv, memLattice_homLattice_iff]
    refine ⟨p, q, ?_⟩
    rw [← diagFlow_neg, diagFlow_mulVec]
    ext i; fin_cases i <;> simp [← mul_assoc, ← Real.exp_add]
  have hv1 : Real.exp (-t) * (q : ℝ) = δk / 2 := by
    rw [Real.exp_neg, hexp_t, inv_div]; field_simp [hδ_pos.ne', hq_pos.ne']
  have hv_ne :
      vec2 (Real.exp t * ((p : ℝ) - (q : ℝ) * xInf)) (Real.exp (-t) * (q : ℝ)) ≠ 0 := by
    intro h0
    have := congr_fun h0 1
    simp only [vec2_one, hv1, Pi.zero_apply] at this
    linarith
  have hnorm := mem_inHomCompact_iff.mp hcomp _ hv_mem hv_ne
  rw [norm_vec2, abs_mul, abs_of_pos (Real.exp_pos t),
    abs_of_pos (by linarith [hv1] : 0 < Real.exp (-t) * (q : ℝ)),
    hv1, hexp_t, ← hdist] at hnorm
  have hfirst : δk ≤ 2 * (q : ℝ) / δk * Real.distInt ((q : ℝ) * xInf) :=
    (le_max_iff.mp hnorm).elim id fun h2 ↦ by linarith
  have hdist_ge : δk ^ 2 / (2 * (q : ℝ)) ≤ Real.distInt ((q : ℝ) * xInf) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ_pos] at hfirst
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hk2_lt_q : ((k : ℝ) + 2) < (q : ℝ) := by
    have hM2 : 2 < b * (lacunaryM0 a b : ℝ) := by
      have := (div_lt_iff₀ ha).mp (lacunaryM0_gt_two_div_a a b)
      nlinarith [two_le_lacunaryM0 a b]
    have hQ2 : (lacunaryM0 a b : ℝ) * (2 : ℝ) ^ k ≤ (lacunaryQ a b k : ℝ) := by
      exact_mod_cast lacunaryM0_mul_two_pow_le_lacunaryQ a b k
    have h2k : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
      exact_mod_cast Nat.lt_two_pow_self (n := k)
    nlinarith
  refine le_trans ?_ hdist_ge
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, ← one_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hprod : 2 * (q : ℝ) * ((k : ℝ) + 2) ^ 2 / c_cont ^ 2 ≤ (2 / c_cont ^ 2) * (q : ℝ) ^ 3 := by
    have hsq : ((k : ℝ) + 2) ^ 2 ≤ (q : ℝ) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * (q : ℝ) / c_cont ^ 2)
    linarith [show 2 * (q : ℝ) / c_cont ^ 2 * ((k : ℝ) + 2) ^ 2 =
      2 * (q : ℝ) * ((k : ℝ) + 2) ^ 2 / c_cont ^ 2 by ring,
      show 2 * (q : ℝ) / c_cont ^ 2 * (q : ℝ) ^ 2 = (2 / c_cont ^ 2) * (q : ℝ) ^ 3 by ring]
  have hbound : 2 * (q : ℝ) * ((k : ℝ) + 2) ^ 2 / c_cont ^ 2 ≤ (2 : ℝ) ^ q := hprod.trans hexp
  have hmul := (div_le_iff₀ (sq_pos_of_pos hc_pos)).mp hbound
  have hδsq : δk ^ 2 = c_cont ^ 2 / ((k : ℝ) + 2) ^ 2 := by dsimp [δk]; rw [div_pow]
  rw [hδsq, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith

end LacunaryConstruction

end Papers.arxiv_2608_25349
