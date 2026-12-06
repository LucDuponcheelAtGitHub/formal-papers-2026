module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Dépernet, Engel Lefaucheux,
   "Execution-Time Opacity in (Controllable) Timed Automata is Hard", arXiv:2610.15478,
   https://arxiv.org/abs/2610.15478, DOI: https://doi.org/10.4204/EPTCS.454.7. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15478.FullToWeak
public import Papers.arxiv_2610_15478.TimedAutomata
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# 1-Periodic Time Warps and Unit-Slot Invariance

Every 1-periodic strictly monotone bijection `Φ : ℝ≥0 → ℝ≥0` (`PeriodicHomeo`) fixes `ℕ`,
preserves all integer clock constraints on differences `Φ t - Φ s`, and warps any run `ρ` of a
timed automaton `A` to a run `ρ.warp Φ` with duration `Φ (ρ.duration)`, preserving privacy and
compatibility with every sequential strategy `σ`.

Consequently (`duration_slot_invariant`), for every `n : ℕ`, all durations in the open unit slot
`(n, n + 1)` have identical membership in `privDurationsUnder A σ` and `pubDurationsUnder A σ`, so
weak execution-time opacity reduces to checking each integer slot `{n}` and each open unit slot
`(n, n + 1)` (`weaklyETOpaqueUnder_iff_slots`, `weaklyETOpaque_iff_slots`).
-/

open scoped NNReal BigOperators

public section

namespace Papers.arxiv_2610_15478

/-- A 1-periodic strictly monotone bijection `Φ : ℝ≥0 → ℝ≥0` fixing all natural numbers. -/
structure PeriodicHomeo where
  /-- Forward time warp. -/
  toFun : ℝ≥0 → ℝ≥0
  /-- Inverse time warp. -/
  invFun : ℝ≥0 → ℝ≥0
  /-- Left inverse law. -/
  left_inv : Function.LeftInverse invFun toFun
  /-- Right inverse law. -/
  right_inv : Function.RightInverse invFun toFun
  /-- Strict monotonicity. -/
  strictMono : StrictMono toFun
  /-- Fixes `0`. -/
  map_zero : toFun 0 = 0
  /-- Commutes with `+ 1`. -/
  map_add_one : ∀ t : ℝ≥0, toFun (t + 1) = toFun t + 1

theorem PeriodicHomeo.map_add_nat (Φ : PeriodicHomeo) (t : ℝ≥0) (n : ℕ) :
    Φ.toFun (t + n) = Φ.toFun t + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, Φ.map_add_one, ih, add_assoc]

theorem PeriodicHomeo.map_nat (Φ : PeriodicHomeo) (n : ℕ) : Φ.toFun n = n := by
  have := Φ.map_add_nat 0 n
  simpa [Φ.map_zero] using this

theorem PeriodicHomeo.map_le_iff (Φ : PeriodicHomeo) {s t : ℝ≥0} :
    Φ.toFun s ≤ Φ.toFun t ↔ s ≤ t :=
  Φ.strictMono.le_iff_le

theorem PeriodicHomeo.map_lt_iff (Φ : PeriodicHomeo) {s t : ℝ≥0} :
    Φ.toFun s < Φ.toFun t ↔ s < t :=
  Φ.strictMono.lt_iff_lt

theorem PeriodicHomeo.map_eq_iff (Φ : PeriodicHomeo) {s t : ℝ≥0} :
    Φ.toFun s = Φ.toFun t ↔ s = t :=
  Φ.strictMono.injective.eq_iff

theorem PeriodicHomeo.eval_sub_iff (Φ : PeriodicHomeo) (op : CompOp) (b : ℕ) {s t : ℝ≥0}
    (hst : s ≤ t) :
    op.eval (Φ.toFun t - Φ.toFun s) b ↔ op.eval (t - s) b := by
  have hΦst : Φ.toFun s ≤ Φ.toFun t := Φ.strictMono.monotone hst
  cases op with
  | lt =>
    simp only [CompOp.eval_def]
    rw [tsub_lt_iff_left hΦst, tsub_lt_iff_left hst, ← Φ.map_add_nat, Φ.map_lt_iff]
  | le =>
    simp only [CompOp.eval_def]
    rw [tsub_le_iff_left, tsub_le_iff_left, ← Φ.map_add_nat, Φ.map_le_iff]
  | eq =>
    simp only [CompOp.eval_def]
    constructor
    · intro h
      have h1 : Φ.toFun t = Φ.toFun (s + b) := by
        rw [Φ.map_add_nat, ← h, add_comm, tsub_add_cancel_of_le hΦst]
      have h2 := Φ.map_eq_iff.mp h1
      rw [h2, add_tsub_cancel_left]
    · intro h
      have h1 : t = s + b := by rw [← h, add_comm, tsub_add_cancel_of_le hst]
      rw [h1, Φ.map_add_nat, add_tsub_cancel_left]
  | ge =>
    simp only [CompOp.eval_def]
    rw [le_tsub_iff_left hΦst, le_tsub_iff_left hst, ← Φ.map_add_nat, Φ.map_le_iff]
  | gt =>
    simp only [CompOp.eval_def]
    rw [lt_tsub_iff_left, lt_tsub_iff_left, ← Φ.map_add_nat, Φ.map_lt_iff]

/-- Piecewise-linear warp on `[0, 1)` mapping `a ∈ (0, 1)` to `b ∈ (0, 1)`. -/
private noncomputable def pwUnit (a b u : ℝ≥0) : ℝ≥0 :=
  if u ≤ a then (b / a) * u else b + ((1 - b) / (1 - a)) * (u - a)

private lemma pwUnit_zero {a b : ℝ≥0} : pwUnit a b 0 = 0 := by
  simp [pwUnit]

private lemma pwUnit_self {a b : ℝ≥0} (ha0 : 0 < a) : pwUnit a b a = b := by
  simp [pwUnit, div_mul_cancel₀ _ ha0.ne']

private lemma pwUnit_lt_one {a b u : ℝ≥0} (ha0 : 0 < a) (ha1 : a < 1) (hb1 : b < 1)
    (hu : u < 1) : pwUnit a b u < 1 := by
  unfold pwUnit
  split_ifs with hle
  · have h1 : (b / a) * u ≤ (b / a) * a := mul_le_mul_right hle _
    rw [div_mul_cancel₀ _ ha0.ne'] at h1
    exact lt_of_le_of_lt h1 hb1
  · push Not at hle
    have h1a : 0 < 1 - a := tsub_pos_of_lt ha1
    have h1b : 0 < 1 - b := tsub_pos_of_lt hb1
    have hsub : u - a < 1 - a := tsub_lt_tsub_right_of_le hle.le hu
    have hmul : ((1 - b) / (1 - a)) * (u - a) < ((1 - b) / (1 - a)) * (1 - a) :=
      mul_lt_mul_of_pos_left hsub (div_pos h1b h1a)
    rw [div_mul_cancel₀ _ h1a.ne'] at hmul
    have hadd := add_lt_add_right hmul b
    rwa [add_tsub_cancel_of_le hb1.le] at hadd

private lemma pwUnit_strictMonoOn {a b : ℝ≥0} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b)
    (hb1 : b < 1) {u v : ℝ≥0} (huv : u < v) : pwUnit a b u < pwUnit a b v := by
  have h1a : 0 < 1 - a := tsub_pos_of_lt ha1
  have h1b : 0 < 1 - b := tsub_pos_of_lt hb1
  unfold pwUnit
  split_ifs with hu hv hv
  · exact mul_lt_mul_of_pos_left huv (div_pos hb0 ha0)
  · push Not at hv
    have h1 : (b / a) * u ≤ (b / a) * a := mul_le_mul_right hu _
    rw [div_mul_cancel₀ _ ha0.ne'] at h1
    have hpos : 0 < ((1 - b) / (1 - a)) * (v - a) :=
      mul_pos (div_pos h1b h1a) (tsub_pos_of_lt hv)
    exact lt_of_le_of_lt h1 (lt_add_of_pos_right b hpos)
  · exfalso; exact hu (lt_of_lt_of_le huv hv).le
  · push Not at hu hv
    have hsub : u - a < v - a := tsub_lt_tsub_right_of_le hu.le huv
    exact add_lt_add_right (mul_lt_mul_of_pos_left hsub (div_pos h1b h1a)) b

private lemma pwUnit_inv {a b u : ℝ≥0} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    pwUnit b a (pwUnit a b u) = u := by
  have h1a : 0 < 1 - a := tsub_pos_of_lt ha1
  have h1b : 0 < 1 - b := tsub_pos_of_lt hb1
  unfold pwUnit
  split_ifs with hu hle hle
  · calc (a / b) * ((b / a) * u) = ((a / b) * (b / a)) * u := (mul_assoc ..).symm
      _ = 1 * u := by rw [div_mul_div_comm, mul_comm a b, div_self (mul_ne_zero hb0.ne' ha0.ne')]
      _ = u := one_mul u
  · exfalso
    have h1 : (b / a) * u ≤ (b / a) * a := mul_le_mul_right hu _
    rw [div_mul_cancel₀ _ ha0.ne'] at h1
    exact hle h1
  · exfalso
    push Not at hu
    have hpos : 0 < ((1 - b) / (1 - a)) * (u - a) :=
      mul_pos (div_pos h1b h1a) (tsub_pos_of_lt hu)
    exact not_lt_of_ge hle (lt_add_of_pos_right b hpos)
  · push Not at hu hle
    rw [add_tsub_cancel_left]
    have hcancel : ((1 - a) / (1 - b)) * (((1 - b) / (1 - a)) * (u - a)) = u - a := by
      rw [← mul_assoc, div_mul_div_comm, mul_comm (1 - a) (1 - b),
        div_self (mul_ne_zero h1b.ne' h1a.ne'), one_mul]
    rw [hcancel, add_tsub_cancel_of_le hu.le]

/-- 1-periodic extension of `pwUnit a b` to all of `ℝ≥0`. -/
private noncomputable def pwPeriodic (a b t : ℝ≥0) : ℝ≥0 :=
  (Nat.floor t : ℝ≥0) + pwUnit a b (t - (Nat.floor t : ℝ≥0))

private lemma pwPeriodic_add_one (a b t : ℝ≥0) :
    pwPeriodic a b (t + 1) = pwPeriodic a b t + 1 := by
  unfold pwPeriodic
  have hfl : Nat.floor (t + 1) = Nat.floor t + 1 := Nat.floor_add_one zero_le
  rw [hfl, Nat.cast_add, Nat.cast_one]
  have hsub : t + 1 - ((Nat.floor t : ℝ≥0) + 1) = t - (Nat.floor t : ℝ≥0) := by
    rw [add_comm (Nat.floor t : ℝ≥0) 1, ← tsub_tsub, add_tsub_cancel_right]
  rw [hsub]
  ring

private lemma pwPeriodic_zero (a b : ℝ≥0) : pwPeriodic a b 0 = 0 := by
  simp [pwPeriodic, pwUnit_zero]

private lemma pwPeriodic_strictMono {a b : ℝ≥0} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b)
    (hb1 : b < 1) : StrictMono (pwPeriodic a b) := by
  intro s t hst
  unfold pwPeriodic
  have hfl_le : Nat.floor s ≤ Nat.floor t := Nat.floor_mono hst.le
  rcases eq_or_lt_of_le hfl_le with hfeq | hflt
  · rw [hfeq]
    have hsub : s - (Nat.floor t : ℝ≥0) < t - (Nat.floor t : ℝ≥0) :=
      tsub_lt_tsub_right_of_le (hfeq ▸ Nat.floor_le zero_le) hst
    exact add_lt_add_right (pwUnit_strictMonoOn ha0 ha1 hb0 hb1 hsub) _
  · have hs_frac : s - (Nat.floor s : ℝ≥0) < 1 := by
      rw [tsub_lt_iff_left (Nat.floor_le zero_le)]
      exact Nat.lt_floor_add_one s
    have hpw_lt : pwUnit a b (s - (Nat.floor s : ℝ≥0)) < 1 :=
      pwUnit_lt_one ha0 ha1 hb1 hs_frac
    have hnat : ((Nat.floor s : ℝ≥0) + 1) ≤ (Nat.floor t : ℝ≥0) := by
      exact_mod_cast Nat.succ_le_of_lt hflt
    calc (Nat.floor s : ℝ≥0) + pwUnit a b (s - (Nat.floor s : ℝ≥0))
        < (Nat.floor s : ℝ≥0) + 1 := add_lt_add_right hpw_lt _
      _ ≤ (Nat.floor t : ℝ≥0) := hnat
      _ ≤ (Nat.floor t : ℝ≥0) + pwUnit a b (t - (Nat.floor t : ℝ≥0)) := le_self_add

private lemma pwPeriodic_inv {a b : ℝ≥0} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b)
    (hb1 : b < 1) (t : ℝ≥0) : pwPeriodic b a (pwPeriodic a b t) = t := by
  have ht_frac : t - (Nat.floor t : ℝ≥0) < 1 := by
    rw [tsub_lt_iff_left (Nat.floor_le zero_le)]
    exact Nat.lt_floor_add_one t
  have hpw_lt : pwUnit a b (t - (Nat.floor t : ℝ≥0)) < 1 :=
    pwUnit_lt_one ha0 ha1 hb1 ht_frac
  have hfl : Nat.floor (pwPeriodic a b t) = Nat.floor t := by
    rw [Nat.floor_eq_iff zero_le]
    refine ⟨le_self_add, add_lt_add_right hpw_lt _⟩
  change (Nat.floor (pwPeriodic a b t) : ℝ≥0) +
    pwUnit b a (pwPeriodic a b t - (Nat.floor (pwPeriodic a b t) : ℝ≥0)) = t
  rw [hfl]
  simp only [pwPeriodic, add_tsub_cancel_left]
  rw [pwUnit_inv ha0 ha1 hb0 hb1, add_tsub_cancel_of_le (Nat.floor_le zero_le)]

/-- For any `n : ℕ` and `x, y ∈ (n, n + 1)`, there exists a 1-periodic strictly monotone bijection
mapping `x` to `y`. -/
theorem exists_periodicHomeo_map {n : ℕ} {x y : ℝ≥0}
    (hx1 : (n : ℝ≥0) < x) (hx2 : x < ((n + 1 : ℕ) : ℝ≥0))
    (hy1 : (n : ℝ≥0) < y) (hy2 : y < ((n + 1 : ℕ) : ℝ≥0)) :
    ∃ Φ : PeriodicHomeo, Φ.toFun x = y := by
  let a : ℝ≥0 := x - (n : ℝ≥0)
  let b : ℝ≥0 := y - (n : ℝ≥0)
  have ha0 : 0 < a := tsub_pos_of_lt hx1
  have hb0 : 0 < b := tsub_pos_of_lt hy1
  have ha1 : a < 1 := by
    rw [tsub_lt_iff_left hx1.le]
    simpa [Nat.cast_succ] using hx2
  have hb1 : b < 1 := by
    rw [tsub_lt_iff_left hy1.le]
    simpa [Nat.cast_succ] using hy2
  refine ⟨{
    toFun := pwPeriodic a b
    invFun := pwPeriodic b a
    left_inv := pwPeriodic_inv ha0 ha1 hb0 hb1
    right_inv := pwPeriodic_inv hb0 hb1 ha0 ha1
    strictMono := pwPeriodic_strictMono ha0 ha1 hb0 hb1
    map_zero := pwPeriodic_zero a b
    map_add_one := pwPeriodic_add_one a b
  }, ?_⟩
  have hfl : Nat.floor x = n := by
    rw [Nat.floor_eq_iff zero_le]
    exact ⟨hx1.le, by simpa [Nat.cast_succ] using hx2⟩
  dsimp only [pwPeriodic]
  rw [hfl]
  change (n : ℝ≥0) + pwUnit a b a = y
  rw [pwUnit_self ha0]
  exact add_tsub_cancel_of_le hy1.le

/-- Warp a concrete run `ρ` of `A` by a 1-periodic homeomorphism `Φ`, replacing every timestamp `t`
by `Φ.toFun t`. -/
@[expose] noncomputable def Run.warp {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (Φ : PeriodicHomeo) (ρ : Run A) : Run A where
  len := ρ.len
  configs k :=
    { loc := (ρ.configs k).loc
      val := fun c ↦
        Φ.toFun (ρ.timeAt k) - Φ.toFun (ρ.lastResetTime c k.val (Nat.le_of_lt_succ k.isLt))
      inv := by
        intro a ha
        obtain ⟨hle, hval⟩ := ρ.lastResetTime_le_and_val_eq a.clock k.val (Nat.le_of_lt_succ k.isLt)
        have hsat := (ρ.configs k).inv a ha
        have hkeq : (⟨k.val, Nat.lt_succ_of_le (Nat.le_of_lt_succ k.isLt)⟩ : Fin (ρ.len + 1)) = k :=
          Fin.ext rfl
        rw [hkeq] at hle hval
        rw [hval] at hsat
        exact (Φ.eval_sub_iff a.op a.bound hle).mpr hsat }
  delays i := Φ.toFun (ρ.timeAt i.succ) - Φ.toFun (ρ.timeAt i.castSucc)
  edges := ρ.edges
  init_eq := by
    apply Config.ext
    · dsimp only; exact congrArg Config.loc ρ.init_eq
    · funext c
      simp [Run.timeAt_zero, Run.lastResetTime_zero, Φ.map_zero,
        TimedAutomaton.initConfig_def, zeroVal_def]
  final_last := ρ.final_last
  nonfinal_init := ρ.nonfinal_init
  steps i := by
    classical
    rcases ρ.steps i with ⟨cMid, hdel, hdisc⟩
    have htime_le : ρ.timeAt i.castSucc ≤ ρ.timeAt i.succ :=
      ρ.timeAt_mono (Fin.castSucc_le_succ i)
    have hΦ_le : Φ.toFun (ρ.timeAt i.castSucc) ≤ Φ.toFun (ρ.timeAt i.succ) :=
      Φ.strictMono.monotone htime_le
    have hlr_pair : ∀ c : Clock,
        ρ.lastResetTime c i.val (Nat.le_of_lt i.isLt) ≤ ρ.timeAt i.castSucc ∧
        (ρ.configs i.castSucc).val c =
          ρ.timeAt i.castSucc - ρ.lastResetTime c i.val (Nat.le_of_lt i.isLt) := by
      intro c
      have h := ρ.lastResetTime_le_and_val_eq c i.val (Nat.le_of_lt i.isLt)
      have hics : (⟨i.val, Nat.lt_succ_of_le (Nat.le_of_lt i.isLt)⟩ : Fin (ρ.len + 1)) =
          i.castSucc := Fin.ext rfl
      rwa [hics] at h
    have hlr_le : ∀ c : Clock,
        ρ.lastResetTime c i.val (Nat.le_of_lt i.isLt) ≤ ρ.timeAt i.castSucc :=
      fun c ↦ (hlr_pair c).1
    have hlr_le_succ : ∀ c : Clock,
        ρ.lastResetTime c i.val (Nat.le_of_lt i.isLt) ≤ ρ.timeAt i.succ :=
      fun c ↦ (hlr_le c).trans htime_le
    have hshift : ∀ c : Clock,
        shiftVal (fun c ↦ Φ.toFun (ρ.timeAt i.castSucc) -
            Φ.toFun (ρ.lastResetTime c i.val (Nat.le_of_lt i.isLt)))
          (Φ.toFun (ρ.timeAt i.succ) - Φ.toFun (ρ.timeAt i.castSucc)) c =
        Φ.toFun (ρ.timeAt i.succ) - Φ.toFun (ρ.lastResetTime c i.val (Nat.le_of_lt i.isLt)) := by
      intro c
      dsimp only [shiftVal_def]
      have h1 : Φ.toFun (ρ.lastResetTime c i.val (Nat.le_of_lt i.isLt)) ≤
          Φ.toFun (ρ.timeAt i.castSucc) := Φ.strictMono.monotone (hlr_le c)
      rw [tsub_add_eq_add_tsub h1, add_tsub_cancel_of_le hΦ_le]
    have hcMid_val : ∀ c : Clock,
        cMid.val c = ρ.timeAt i.succ - ρ.lastResetTime c i.val (Nat.le_of_lt i.isLt) := by
      intro c
      have h1 := congrFun hdel.2.1 c
      have h2 := (hlr_pair c).2
      rw [h1, shiftVal_apply, h2, tsub_add_eq_add_tsub (hlr_le c), ← Run.timeAt_succ]
    have hmid_inv : satisfies
        (shiftVal (fun c ↦ Φ.toFun (ρ.timeAt i.castSucc) -
            Φ.toFun (ρ.lastResetTime c i.val (Nat.le_of_lt i.isLt)))
          (Φ.toFun (ρ.timeAt i.succ) - Φ.toFun (ρ.timeAt i.castSucc)))
        (A.invariant (ρ.configs i.castSucc).loc) := by
      intro a ha
      rw [hshift a.clock]
      have hsat : a.op.eval (cMid.val a.clock) a.bound := by
        have := hdel.2.2 (ρ.delays i) le_rfl
        rw [← hdel.2.1] at this
        exact this a ha
      rw [hcMid_val a.clock] at hsat
      exact (Φ.eval_sub_iff a.op a.bound (hlr_le_succ a.clock)).mpr hsat
    refine ⟨⟨(ρ.configs i.castSucc).loc, _, hmid_inv⟩, (delayStep_iff).mpr ⟨rfl, rfl⟩,
      hdisc.1, hdisc.2.1.trans hdel.1, hdisc.2.2.1, ?_, ?_, ?_⟩
    · intro a ha
      dsimp only
      rw [hshift a.clock]
      have hsat := hdisc.2.2.2.1 a ha
      rw [hcMid_val a.clock] at hsat
      exact (Φ.eval_sub_iff a.op a.bound (hlr_le_succ a.clock)).mpr hsat
    · intro c hc
      change Φ.toFun (ρ.timeAt i.succ) -
        Φ.toFun (ρ.lastResetTime c (i.val + 1) (Nat.succ_le_of_lt i.isLt)) = 0
      simp only [Run.lastResetTime_succ, hc, ↓reduceIte,
        Run.transitionTime_eq_timeAt_succ]
      exact tsub_self _
    · intro c hnc
      dsimp only
      rw [hshift c]
      simp only [Fin.val_succ, Run.lastResetTime_succ, hnc, ↓reduceIte]

theorem Run.warp_timeAt {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (Φ : PeriodicHomeo) (ρ : Run A) (k : Fin (ρ.len + 1)) :
    (ρ.warp Φ).timeAt k = Φ.toFun (ρ.timeAt k) := by
  induction k using Fin.induction with
  | zero =>
    rw [Run.timeAt_zero, Φ.map_zero]
    exact Run.timeAt_zero (ρ.warp Φ)
  | succ i ih =>
    have hsucc : (ρ.warp Φ).timeAt i.succ = (ρ.warp Φ).timeAt i.castSucc + (ρ.warp Φ).delays i :=
      Run.timeAt_succ (ρ.warp Φ) i
    rw [hsucc, ih]
    change Φ.toFun (ρ.timeAt i.castSucc) +
      (Φ.toFun (ρ.timeAt i.succ) - Φ.toFun (ρ.timeAt i.castSucc)) = Φ.toFun (ρ.timeAt i.succ)
    exact add_tsub_cancel_of_le (Φ.strictMono.monotone (ρ.timeAt_mono (Fin.castSucc_le_succ i)))

theorem Run.warp_duration {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (Φ : PeriodicHomeo) (ρ : Run A) :
    (ρ.warp Φ).duration = Φ.toFun ρ.duration := by
  rw [← Run.timeAt_last, ← Run.timeAt_last]
  exact ρ.warp_timeAt Φ (Fin.last ρ.len)

theorem Run.warp_isPrivate {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (Φ : PeriodicHomeo) (ρ : Run A) :
    (ρ.warp Φ).isPrivate ↔ ρ.isPrivate := Iff.rfl

theorem Run.warp_isCompatible {Act Loc Clock : Type*} {A : TimedAutomaton Act Loc Clock}
    (Φ : PeriodicHomeo) (σ : SequentialStrategy Act) (ρ : Run A) :
    (ρ.warp Φ).IsCompatible σ ↔ ρ.IsCompatible σ := by
  rw [Run.isCompatible_iff_exists_monotone, Run.isCompatible_iff_exists_monotone]
  have htr : ∀ i : Fin ρ.len, (ρ.warp Φ).transitionTime i = Φ.toFun (ρ.transitionTime i) := by
    intro i
    have h1 : (ρ.warp Φ).transitionTime i = (ρ.warp Φ).timeAt i.succ :=
      Run.transitionTime_eq_timeAt_succ (ρ.warp Φ) i
    rw [h1, Run.transitionTime_eq_timeAt_succ]
    exact ρ.warp_timeAt Φ i.succ
  have hnat : ∀ (i : Fin ρ.len) (n : ℕ),
      (ρ.warp Φ).transitionTime i = (n : ℝ≥0) ↔ ρ.transitionTime i = (n : ℝ≥0) := by
    intro i n
    rw [htr i]
    exact ⟨fun h ↦ Φ.map_eq_iff.mp (h.trans (Φ.map_nat n).symm), fun h ↦ by rw [h, Φ.map_nat n]⟩
  have hopen : ∀ (i : Fin ρ.len) (n : ℕ),
      ((n : ℝ≥0) < (ρ.warp Φ).transitionTime i ∧
        (ρ.warp Φ).transitionTime i < ((n + 1 : ℕ) : ℝ≥0)) ↔
      ((n : ℝ≥0) < ρ.transitionTime i ∧ ρ.transitionTime i < ((n + 1 : ℕ) : ℝ≥0)) := by
    intro i n
    rw [htr i]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨Φ.map_lt_iff.mp (by rwa [Φ.map_nat]), Φ.map_lt_iff.mp (by rwa [Φ.map_nat])⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [← Φ.map_nat n]; exact Φ.map_lt_iff.mpr h1,
        by rw [← Φ.map_nat (n + 1)]; exact Φ.map_lt_iff.mpr h2⟩
  have hle : ∀ (i j : Fin ρ.len),
      (ρ.warp Φ).transitionTime i ≤ (ρ.warp Φ).transitionTime j ↔
      ρ.transitionTime i ≤ ρ.transitionTime j := by
    intro i j
    rw [htr i, htr j, Φ.map_le_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i act n hact ht ↦ h1 i act n hact ((hnat i n).mpr ht), fun n ↦ ?_⟩
    obtain ⟨idx, hmono, hact⟩ := h2 n
    refine ⟨fun a ↦ idx ⟨a.1, (hopen a.1 n).mpr a.2⟩,
      fun a b hab ↦ hmono _ _ ((hle a.1 b.1).mpr hab),
      fun a act ha ↦ hact _ act ha⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i act n hact ht ↦ h1 i act n hact ((hnat i n).mp ht), fun n ↦ ?_⟩
    obtain ⟨idx, hmono, hact⟩ := h2 n
    refine ⟨fun a ↦ idx ⟨a.1, (hopen a.1 n).mp a.2⟩,
      fun a b hab ↦ hmono _ _ ((hle a.1 b.1).mp hab),
      fun a act ha ↦ hact _ act ha⟩

/-- **Unit-slot invariance**: for any timed automaton `A`, any sequential strategy `σ`, and any
`x, y ∈ (n, n + 1)`, `x` and `y` have identical membership in `privDurationsUnder A σ` and
`pubDurationsUnder A σ`. -/
theorem duration_slot_invariant {Act Loc Clock : Type*} (A : TimedAutomaton Act Loc Clock)
    (σ : SequentialStrategy Act) {n : ℕ} {x y : ℝ≥0}
    (hx1 : (n : ℝ≥0) < x) (hx2 : x < ((n + 1 : ℕ) : ℝ≥0))
    (hy1 : (n : ℝ≥0) < y) (hy2 : y < ((n + 1 : ℕ) : ℝ≥0)) :
    (x ∈ privDurationsUnder A σ ↔ y ∈ privDurationsUnder A σ) ∧
    (x ∈ pubDurationsUnder A σ ↔ y ∈ pubDurationsUnder A σ) := by
  obtain ⟨Φ, hΦ⟩ := exists_periodicHomeo_map hx1 hx2 hy1 hy2
  obtain ⟨Ψ, hΨ⟩ := exists_periodicHomeo_map hy1 hy2 hx1 hx2
  constructor
  · constructor
    · rintro ⟨ρ, hcomp, hpriv, hdur⟩
      exact ⟨ρ.warp Φ, (ρ.warp_isCompatible Φ σ).mpr hcomp, (ρ.warp_isPrivate Φ).mpr hpriv,
        by rw [ρ.warp_duration, hdur, hΦ]⟩
    · rintro ⟨ρ, hcomp, hpriv, hdur⟩
      exact ⟨ρ.warp Ψ, (ρ.warp_isCompatible Ψ σ).mpr hcomp, (ρ.warp_isPrivate Ψ).mpr hpriv,
        by rw [ρ.warp_duration, hdur, hΨ]⟩
  · constructor
    · rintro ⟨ρ, hcomp, hpub, hdur⟩
      exact ⟨ρ.warp Φ, (ρ.warp_isCompatible Φ σ).mpr hcomp,
        fun h ↦ hpub ((ρ.warp_isPrivate Φ).mp h), by rw [ρ.warp_duration, hdur, hΦ]⟩
    · rintro ⟨ρ, hcomp, hpub, hdur⟩
      exact ⟨ρ.warp Ψ, (ρ.warp_isCompatible Ψ σ).mpr hcomp,
        fun h ↦ hpub ((ρ.warp_isPrivate Ψ).mp h), by rw [ρ.warp_duration, hdur, hΨ]⟩

/-- Weak ET-opacity under `σ` reduces to checking every integer slot `{n}` and open unit slot
`(n, n + 1)`. -/
theorem weaklyETOpaqueUnder_iff_slots {Act Loc Clock : Type*} (A : TimedAutomaton Act Loc Clock)
    (σ : SequentialStrategy Act) :
    WeaklyETOpaqueUnder A σ ↔
      ∀ n : ℕ,
        ((n : ℝ≥0) ∈ privDurationsUnder A σ → (n : ℝ≥0) ∈ pubDurationsUnder A σ) ∧
        ((∃ t : ℝ≥0, (n : ℝ≥0) < t ∧ t < ((n + 1 : ℕ) : ℝ≥0) ∧ t ∈ privDurationsUnder A σ) →
         (∃ t : ℝ≥0, (n : ℝ≥0) < t ∧ t < ((n + 1 : ℕ) : ℝ≥0) ∧ t ∈ pubDurationsUnder A σ)) := by
  constructor
  · intro h n
    refine ⟨fun hp ↦ h hp, fun ⟨t, h1, h2, hp⟩ ↦ ⟨t, h1, h2, h hp⟩⟩
  · intro h d hd
    let n := Nat.floor d
    have hn_le : (n : ℝ≥0) ≤ d := Nat.floor_le zero_le
    have hn_lt : d < ((n + 1 : ℕ) : ℝ≥0) := by
      simpa [Nat.cast_succ] using Nat.lt_floor_add_one d
    rcases eq_or_lt_of_le hn_le with heq | hlt
    · rw [← heq]; exact (h n).1 (by rwa [heq])
    · obtain ⟨y, hy1, hy2, hy_pub⟩ := (h n).2 ⟨d, hlt, hn_lt, hd⟩
      exact ((duration_slot_invariant A σ hlt hn_lt hy1 hy2).2).mpr hy_pub

/-- Uncontrolled weak ET-opacity reduces to checking every integer slot `{n}` and open unit slot
`(n, n + 1)`. -/
theorem weaklyETOpaque_iff_slots {Act Loc Clock : Type*} (A : TimedAutomaton Act Loc Clock) :
    WeaklyETOpaque A ↔
      ∀ n : ℕ,
        ((n : ℝ≥0) ∈ privDurations A → (n : ℝ≥0) ∈ pubDurations A) ∧
        ((∃ t : ℝ≥0, (n : ℝ≥0) < t ∧ t < ((n + 1 : ℕ) : ℝ≥0) ∧ t ∈ privDurations A) →
         (∃ t : ℝ≥0, (n : ℝ≥0) < t ∧ t < ((n + 1 : ℕ) : ℝ≥0) ∧ t ∈ pubDurations A)) := by
  let σ : SequentialStrategy Act :=
    { atNat := fun _ ↦ Set.univ
      atOpen := fun _ ↦ [Set.univ]
      atOpen_nonempty := fun _ ↦ by simp }
  have hcomp : ∀ ρ : Run A, ρ.IsCompatible σ := by
    intro ρ
    rw [Run.isCompatible_iff_exists_monotone]
    exact ⟨fun _ _ _ _ _ ↦ Set.mem_univ _, fun _ ↦ ⟨fun _ ↦ ⟨0, by simp [σ]⟩,
      fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ Set.mem_univ _⟩⟩
  have hpriv : privDurationsUnder A σ = privDurations A := by
    ext d; simp [privDurationsUnder_def, privDurations_def, hcomp]
  have hpub : pubDurationsUnder A σ = pubDurations A := by
    ext d; simp [pubDurationsUnder_def, pubDurations_def, hcomp]
  simpa [WeaklyETOpaqueUnder_def, WeaklyETOpaque_def, hpriv,
    hpub] using weaklyETOpaqueUnder_iff_slots A σ

end Papers.arxiv_2610_15478
