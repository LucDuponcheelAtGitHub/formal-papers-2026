module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciccarelli, Fabio Furini, "A tight
   1/3-approximation algorithm and fully polynomial-time approximation schemes for the Colored
   Knapsack Problem", arXiv:2609.17713 (v1), https://arxiv.org/abs/2609.17713v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17713.DualRegion2D

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Witness Extraction, U-Bound Tightening, and Affine Base Solver on `Region2D`

Provides `Region2D.witnessTimed`, `Region2D.tightenULoTimed`, `Region2D.tightenUHiTimed`, and
`solveAffineOnRegionTimed` minimizing an affine objective over a valid `Region2D` in
`O((cutsLo.length + cutsHi.length)^2 + 1)` steps.
-/

public section

namespace Papers.arxiv_2609_17713

/-- Pick a rational point in `[lo, hi]`. -/
@[expose] def pickInIntervalQ : Option ℚ → Option ℚ → ℚ
  | none, none => 0
  | some l, none => l
  | none, some h => h
  | some l, some _ => l

theorem inIntervalQ_pickInIntervalQ {lo hi : Option ℚ} (hne : ∃ u : ℚ, InIntervalQ lo hi u) :
    InIntervalQ lo hi (pickInIntervalQ lo hi) := by
  rcases hne with ⟨u, hu1, hu2⟩
  cases lo with
  | none =>
      cases hi with
      | none => simp [pickInIntervalQ, InIntervalQ_def]
      | some h => simp [pickInIntervalQ, InIntervalQ_def]
  | some l =>
      cases hi with
      | none => simp [pickInIntervalQ, InIntervalQ_def]
      | some h =>
          simp only [pickInIntervalQ, InIntervalQ_def, Option.some.injEq, forall_eq']
          exact ⟨le_rfl, le_trans (hu1 l rfl) (hu2 h rfl)⟩

/-- Compute a valid `v`-coordinate at a given `u` inside a valid `Region2D`. -/
@[expose] def Region2D.witnessVAtUTimed (R : Region2D) (u : ℚ) : Timed ℚ :=
  match R.cutsLo with
  | l0 :: ls =>
      let v := ls.foldl (fun acc c ↦ max acc (c.1 * u + c.2)) (l0.1 * u + l0.2)
      Timed.pure v |>.tick (R.cutsLo.length + 1)
  | [] =>
      match R.cutsHi with
      | h0 :: hs =>
          let v := hs.foldl (fun acc c ↦ min acc (c.1 * u + c.2)) (h0.1 * u + h0.2)
          Timed.pure v |>.tick (R.cutsHi.length + 1)
      | [] => Timed.pure 0 |>.tick 1

theorem Region2D.witnessVAtUTimed_steps_le (R : Region2D) (u : ℚ) :
    (R.witnessVAtUTimed u).steps ≤ R.cutsLo.length + R.cutsHi.length + 1 := by
  unfold witnessVAtUTimed
  cases R.cutsLo with
  | cons _ _ => simp
  | nil =>
      cases R.cutsHi with
      | cons _ _ => simp
      | nil => simp

private lemma foldl_max_ge (u : ℚ) :
    ∀ (l : List (ℚ × ℚ)) (init : ℚ),
      init ≤ l.foldl (fun acc c ↦ max acc (c.1 * u + c.2)) init ∧
      ∀ c ∈ l, c.1 * u + c.2 ≤ l.foldl (fun acc c ↦ max acc (c.1 * u + c.2)) init
  | [], init => ⟨le_rfl, fun _ h ↦ by simp at h⟩
  | a :: as, init => by
      simp only [List.foldl_cons, List.mem_cons]
      obtain ⟨h1, h2⟩ := foldl_max_ge u as (max init (a.1 * u + a.2))
      refine ⟨le_trans (le_max_left _ _) h1, ?_⟩
      rintro c (hc | hc)
      · rw [hc]; exact le_trans (le_max_right _ _) h1
      · exact h2 c hc

private lemma foldl_max_mem (u : ℚ) :
    ∀ (l : List (ℚ × ℚ)) (init : ℚ),
      l.foldl (fun acc c ↦ max acc (c.1 * u + c.2)) init = init ∨
      ∃ c ∈ l, l.foldl (fun acc c ↦ max acc (c.1 * u + c.2)) init = c.1 * u + c.2
  | [], _ => Or.inl rfl
  | a :: as, init => by
      simp only [List.foldl_cons, List.mem_cons]
      rcases foldl_max_mem u as (max init (a.1 * u + a.2)) with h | ⟨c, hc, heq⟩
      · rcases le_total init (a.1 * u + a.2) with hle | hle
        · exact Or.inr ⟨a, Or.inl rfl, h.trans (max_eq_right hle)⟩
        · exact Or.inl (h.trans (max_eq_left hle))
      · exact Or.inr ⟨c, Or.inr hc, heq⟩

private lemma foldl_min_le (u : ℚ) :
    ∀ (l : List (ℚ × ℚ)) (init : ℚ),
      l.foldl (fun acc c ↦ min acc (c.1 * u + c.2)) init ≤ init ∧
      ∀ c ∈ l, l.foldl (fun acc c ↦ min acc (c.1 * u + c.2)) init ≤ c.1 * u + c.2
  | [], init => ⟨le_rfl, fun _ h ↦ by simp at h⟩
  | a :: as, init => by
      simp only [List.foldl_cons, List.mem_cons]
      obtain ⟨h1, h2⟩ := foldl_min_le u as (min init (a.1 * u + a.2))
      refine ⟨le_trans h1 (min_le_left _ _), ?_⟩
      rintro c (hc | hc)
      · rw [hc]; exact le_trans h1 (min_le_right _ _)
      · exact h2 c hc

theorem Region2D.witnessVAtUTimed_spec {R : Region2D} (hR : RegionValid R) {u : ℚ}
    (hu : InIntervalQ R.uLo R.uHi u) :
    R.InRegion u (R.witnessVAtUTimed u).val := by
  unfold witnessVAtUTimed
  cases hlo : R.cutsLo with
  | cons l0 ls =>
      simp only [Timed.tick_val, Timed.pure_val]
      refine ⟨hu, fun c hc ↦ ?_, fun h hh ↦ ?_⟩
      · rw [hlo, List.mem_cons] at hc
        rcases hc with hc | hc'
        · rw [hc]; exact (foldl_max_ge u ls (l0.1 * u + l0.2)).1
        · exact (foldl_max_ge u ls (l0.1 * u + l0.2)).2 c hc'
      · rcases foldl_max_mem u ls (l0.1 * u + l0.2) with heq | ⟨lm, hlm, heq⟩
        · rw [heq]; exact hR.2 u hu l0 (by simp [hlo]) h hh
        · rw [heq]; exact hR.2 u hu lm (by simp [hlo, hlm]) h hh
  | nil =>
      cases hhi : R.cutsHi with
      | nil =>
          simp only [Timed.tick_val, Timed.pure_val]
          exact ⟨hu, fun _ h ↦ by simp [hlo] at h, fun _ h ↦ by simp [hhi] at h⟩
      | cons h0 hs =>
          simp only [Timed.tick_val, Timed.pure_val]
          refine ⟨hu, fun _ h ↦ by simp [hlo] at h, fun h hh ↦ ?_⟩
          rw [hhi, List.mem_cons] at hh
          rcases hh with hh | hh'
          · rw [hh]; exact (foldl_min_le u hs (h0.1 * u + h0.2)).1
          · exact (foldl_min_le u hs (h0.1 * u + h0.2)).2 h hh'

/-- Compute a witness `(u₀, v₀) ∈ R` for a valid `Region2D`. -/
@[expose] def Region2D.witnessTimed (R : Region2D) : Timed (ℚ × ℚ) :=
  let u₀ := pickInIntervalQ R.uLo R.uHi
  (R.witnessVAtUTimed u₀).map fun v₀ ↦ (u₀, v₀)

theorem Region2D.witnessTimed_steps_le (R : Region2D) :
    R.witnessTimed.steps ≤ R.cutsLo.length + R.cutsHi.length + 1 :=
  R.witnessVAtUTimed_steps_le _

theorem Region2D.witnessTimed_spec {R : Region2D} (hR : RegionValid R) :
    R.InRegion R.witnessTimed.val.1 R.witnessTimed.val.2 :=
  R.witnessVAtUTimed_spec hR (inIntervalQ_pickInIntervalQ hR.1)

/-- Enforce `l ≤ u` on `R` in `O(1)` steps. -/
@[expose] def Region2D.tightenULoTimed (R : Region2D) (l : ℚ) : Timed Region2D :=
  Timed.pure ⟨maxOptQ R.uLo l, R.uHi, R.cutsLo, R.cutsHi⟩ |>.tick 1

theorem Region2D.tightenULoTimed_def (R : Region2D) (l : ℚ) :
    R.tightenULoTimed l =
      (Timed.pure ⟨maxOptQ R.uLo l, R.uHi, R.cutsLo, R.cutsHi⟩ |>.tick 1) := rfl

/-- Enforce `u ≤ h` on `R` in `O(1)` steps. -/
@[expose] def Region2D.tightenUHiTimed (R : Region2D) (h : ℚ) : Timed Region2D :=
  Timed.pure ⟨R.uLo, minOptQ R.uHi h, R.cutsLo, R.cutsHi⟩ |>.tick 1

theorem Region2D.tightenUHiTimed_def (R : Region2D) (h : ℚ) :
    R.tightenUHiTimed h =
      (Timed.pure ⟨R.uLo, minOptQ R.uHi h, R.cutsLo, R.cutsHi⟩ |>.tick 1) := rfl

theorem Region2D.tightenULoTimed_spec {R : Region2D} (hR : RegionValid R) (l : ℚ)
    (hwit : ∃ u₀ v₀ : ℚ, R.InRegion u₀ v₀ ∧ l ≤ u₀) :
    let R' := (R.tightenULoTimed l).val
    RegionValid R' ∧ (R.tightenULoTimed l).steps = 1 ∧
    (∀ u v : ℚ, R'.InRegion u v ↔ R.InRegion u v ∧ l ≤ u) := by
  obtain ⟨u₀, v₀, hRu₀, hl0⟩ := hwit
  refine ⟨⟨⟨u₀, inIntervalQ_maxOptQ.mpr ⟨hRu₀.1, hl0⟩⟩, fun u hu l' hl' h hh ↦ ?_⟩,
    by simp [tightenULoTimed], fun u v ↦ ?_⟩
  · exact hR.2 u (inIntervalQ_maxOptQ.mp hu).1 l' hl' h hh
  · simp only [tightenULoTimed, Timed.tick_val, Timed.pure_val, Region2D.InRegion_def,
      inIntervalQ_maxOptQ]
    tauto

theorem Region2D.tightenUHiTimed_spec {R : Region2D} (hR : RegionValid R) (h : ℚ)
    (hwit : ∃ u₀ v₀ : ℚ, R.InRegion u₀ v₀ ∧ u₀ ≤ h) :
    let R' := (R.tightenUHiTimed h).val
    RegionValid R' ∧ (R.tightenUHiTimed h).steps = 1 ∧
    (∀ u v : ℚ, R'.InRegion u v ↔ R.InRegion u v ∧ u ≤ h) := by
  obtain ⟨u₀, v₀, hRu₀, hh0⟩ := hwit
  refine ⟨⟨⟨u₀, inIntervalQ_minOptQ.mpr ⟨hRu₀.1, hh0⟩⟩, fun u hu l' hl' h' hh' ↦ ?_⟩,
    by simp [tightenUHiTimed], fun u v ↦ ?_⟩
  · exact hR.2 u (inIntervalQ_minOptQ.mp hu).1 l' hl' h' hh'
  · simp only [tightenUHiTimed, Timed.tick_val, Timed.pure_val, Region2D.InRegion_def,
      inIntervalQ_minOptQ]
    tauto

/-- Boolean nonemptiness test on `Option ℚ × Option ℚ`. -/
@[expose] def nonEmptyBool : Option ℚ → Option ℚ → Bool
  | some a, some b => decide (a ≤ b)
  | _, _ => true

/-- Candidate point on a lower cut `l` minimizing `cU * u + cV * v` where `v = l.1 * u + l.2`. -/
@[expose] def candOfLoCut (cU cV : ℚ) (R : Region2D) (l : ℚ × ℚ) :
    Timed (Option (ℚ × ℚ)) :=
  let dom := R.cutsLo.all fun l' ↦ decide (l'.1 = l.1 → l'.2 ≤ l.2)
  (tightenWithHiCut l R.cutsLo R.uLo R.uHi).bind fun (a_l, b_l) ↦
    let res :=
      if dom && nonEmptyBool a_l b_l then
        let s := cU + cV * l.1
        if 0 < s then
          match a_l with | some a => some (a, l.1 * a + l.2) | none => none
        else if s < 0 then
          match b_l with | some b => some (b, l.1 * b + l.2) | none => none
        else
          let u := pickInIntervalQ a_l b_l
          some (u, l.1 * u + l.2)
      else none
    Timed.pure res |>.tick (R.cutsLo.length + 1)

/-- Candidate point on an upper cut `h` minimizing `cU * u + cV * v` where `v = h.1 * u + h.2`. -/
@[expose] def candOfHiCut (cU cV : ℚ) (R : Region2D) (h : ℚ × ℚ) :
    Timed (Option (ℚ × ℚ)) :=
  let dom := R.cutsHi.all fun h' ↦ decide (h'.1 = h.1 → h.2 ≤ h'.2)
  (tightenWithLoCut h R.cutsHi R.uLo R.uHi).bind fun (a_h, b_h) ↦
    let res :=
      if dom && nonEmptyBool a_h b_h then
        let s := cU + cV * h.1
        if 0 < s then
          match a_h with | some a => some (a, h.1 * a + h.2) | none => none
        else if s < 0 then
          match b_h with | some b => some (b, h.1 * b + h.2) | none => none
        else
          let u := pickInIntervalQ a_h b_h
          some (u, h.1 * u + h.2)
      else none
    Timed.pure res |>.tick (R.cutsHi.length + 1)

/-- Pick the better of two optional candidate points under `cConst + cU * u + cV * v`. -/
@[expose] def bestCandOpt (cConst cU cV : ℚ) (best cur : Option (ℚ × ℚ)) :
    Option (ℚ × ℚ) :=
  match best, cur with
  | none, y => y
  | x, none => x
  | some (u1, v1), some (u2, v2) =>
      if cConst + cU * u2 + cV * v2 ≤ cConst + cU * u1 + cV * v1 then some (u2, v2)
      else some (u1, v1)

/-- Fold candidate points over a list of cuts while tracking step count. -/
@[expose] def foldCandsTimed (cConst cU cV : ℚ) (cand : ℚ × ℚ → Timed (Option (ℚ × ℚ))) :
    List (ℚ × ℚ) → Option (ℚ × ℚ) → Timed (Option (ℚ × ℚ))
  | [], best => Timed.pure best
  | c :: cs, best =>
      (cand c).bind fun cur ↦
        foldCandsTimed cConst cU cV cand cs (bestCandOpt cConst cU cV best cur)

/-- Minimize an affine function `cConst + cU * u + cV * v` over `(u, v) ∈ R` in
`O((cutsLo.length + cutsHi.length)^2 + 1)` steps when `R` is valid and the objective is bounded
below on `R`. -/
@[expose] def solveAffineOnRegionTimed (cConst cU cV : ℚ) (R : Region2D) : Timed (ℚ × ℚ) :=
  if cV = 0 then
    if 0 < cU then
      match R.uLo with
      | some l => (R.witnessVAtUTimed l).map fun v ↦ (l, v)
      | none => R.witnessTimed
    else if cU < 0 then
      match R.uHi with
      | some h => (R.witnessVAtUTimed h).map fun v ↦ (h, v)
      | none => R.witnessTimed
    else R.witnessTimed
  else if 0 < cV then
    (foldCandsTimed cConst cU cV (candOfLoCut cU cV R) R.cutsLo none).map fun opt ↦
      opt.getD (0, 0)
  else
    (foldCandsTimed cConst cU cV (candOfHiCut cU cV R) R.cutsHi none).map fun opt ↦
      opt.getD (0, 0)

private lemma candOfLoCut_steps_le (cU cV : ℚ) (R : Region2D) (l : ℚ × ℚ) :
    (candOfLoCut cU cV R l).steps ≤ 2 * R.cutsLo.length + 1 := by
  simp only [candOfLoCut, Timed.bind_steps, Timed.tick_steps, Timed.pure_steps]
  have h := tightenWithHiCut_steps_le l R.cutsLo R.uLo R.uHi
  omega

private lemma candOfHiCut_steps_le (cU cV : ℚ) (R : Region2D) (h : ℚ × ℚ) :
    (candOfHiCut cU cV R h).steps ≤ 2 * R.cutsHi.length + 1 := by
  simp only [candOfHiCut, Timed.bind_steps, Timed.tick_steps, Timed.pure_steps]
  have h1 := tightenWithLoCut_steps_le h R.cutsHi R.uLo R.uHi
  omega

private lemma foldCandsTimed_steps_le (cConst cU cV : ℚ)
    (cand : ℚ × ℚ → Timed (Option (ℚ × ℚ))) (K : ℕ)
    (hcand : ∀ c, (cand c).steps ≤ K) :
    ∀ (l : List (ℚ × ℚ)) (best : Option (ℚ × ℚ)),
      (foldCandsTimed cConst cU cV cand l best).steps ≤ l.length * K
  | [], _ => by simp [foldCandsTimed]
  | c :: cs, best => by
      simp only [foldCandsTimed, Timed.bind_steps, List.length_cons]
      have h1 := hcand c
      have h2 := foldCandsTimed_steps_le cConst cU cV cand K hcand cs
        (bestCandOpt cConst cU cV best (cand c).val)
      nlinarith

theorem solveAffineOnRegionTimed_steps_le (cConst cU cV : ℚ) (R : Region2D) :
    (solveAffineOnRegionTimed cConst cU cV R).steps ≤
      2 * (R.cutsLo.length + R.cutsHi.length + 1) ^ 2 := by
  unfold solveAffineOnRegionTimed
  simp only [Nat.pow_two]
  split_ifs
  · cases R.uLo with
    | none => exact le_trans R.witnessTimed_steps_le (by nlinarith)
    | some l =>
        simp only [Timed.map_steps]
        exact le_trans (R.witnessVAtUTimed_steps_le l) (by nlinarith)
  · cases R.uHi with
    | none => exact le_trans R.witnessTimed_steps_le (by nlinarith)
    | some h =>
        simp only [Timed.map_steps]
        exact le_trans (R.witnessVAtUTimed_steps_le h) (by nlinarith)
  · exact le_trans R.witnessTimed_steps_le (by nlinarith)
  · simp only [Timed.map_steps]
    have h := foldCandsTimed_steps_le cConst cU cV (candOfLoCut cU cV R)
      (2 * R.cutsLo.length + 1) (candOfLoCut_steps_le cU cV R) R.cutsLo none
    exact le_trans h (by nlinarith)
  · simp only [Timed.map_steps]
    have h := foldCandsTimed_steps_le cConst cU cV (candOfHiCut cU cV R)
      (2 * R.cutsHi.length + 1) (candOfHiCut_steps_le cU cV R) R.cutsHi none
    exact le_trans h (by nlinarith)

private lemma nonEmptyBool_iff {lo hi : Option ℚ} :
    nonEmptyBool lo hi = true ↔ ∃ x : ℚ, InIntervalQ lo hi x := by
  cases lo with
  | none =>
      cases hi with
      | none => exact ⟨fun _ ↦ ⟨0, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩, fun _ ↦ rfl⟩
      | some b =>
          exact ⟨fun _ ↦ ⟨b, fun _ h ↦ by simp at h,
            fun h' hh' ↦ by injection hh' with heq; subst heq; exact le_rfl⟩, fun _ ↦ rfl⟩
  | some a =>
      cases hi with
      | none =>
          exact ⟨fun _ ↦ ⟨a, fun l' hl' ↦ by injection hl' with heq; subst heq; exact le_rfl,
            fun _ h ↦ by simp at h⟩, fun _ ↦ rfl⟩
      | some b =>
          simp only [nonEmptyBool, decide_eq_true_eq, InIntervalQ_def, Option.some.injEq,
            forall_eq']
          exact ⟨fun h ↦ ⟨a, le_rfl, h⟩, fun ⟨x, hx1, hx2⟩ ↦ le_trans hx1 hx2⟩

private lemma candOfLoCut_mem {cU cV : ℚ} {R : Region2D} (hR : RegionValid R)
    {l : ℚ × ℚ} (hl : l ∈ R.cutsLo) {u v : ℚ}
    (hres : (candOfLoCut cU cV R l).val = some (u, v)) :
    R.InRegion u v := by
  simp only [candOfLoCut, Timed.bind_val, Timed.tick_val, Timed.pure_val] at hres
  cases hab : (tightenWithHiCut l R.cutsLo R.uLo R.uHi).val with
  | mk a_l b_l =>
    rw [hab] at hres
    dsimp only at hres
    split_ifs at hres with hcond hp hn
    · simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcond
      have hne : ∃ x, InIntervalQ a_l b_l x := nonEmptyBool_iff.mp hcond.2
      have hu_hv : InIntervalQ a_l b_l u ∧ v = l.1 * u + l.2 := by
        cases ha : a_l with
        | none => simp [ha] at hres
        | some a =>
            simp only [ha, Option.some.injEq, Prod.mk.injEq] at hres
            rcases hres with ⟨rfl, rfl⟩
            refine ⟨⟨fun _ h' ↦ by injection h' with h''; exact le_of_eq h''.symm,
              fun b hb ↦ ?_⟩, rfl⟩
            rcases hne with ⟨x, hx1, hx2⟩
            exact le_trans (hx1 _ ha) (hx2 b hb)
      have hspec := (tightenWithHiCut_spec l R.cutsLo R.uLo R.uHi u).mp (hab ▸ hu_hv.1)
      refine ⟨hspec.1, fun l' hl' ↦ ?_, fun h hh ↦ ?_⟩
      · rw [hu_hv.2]
        by_cases heq : l'.1 = l.1
        · have hle := hcond.1 l' hl' heq; rw [heq]; linarith
        · exact hspec.2 l' hl' heq
      · rw [hu_hv.2]; exact hR.2 u hspec.1 l hl h hh
    · simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcond
      have hne : ∃ x, InIntervalQ a_l b_l x := nonEmptyBool_iff.mp hcond.2
      have hu_hv : InIntervalQ a_l b_l u ∧ v = l.1 * u + l.2 := by
        cases hb : b_l with
        | none => simp [hb] at hres
        | some b =>
            simp only [hb, Option.some.injEq, Prod.mk.injEq] at hres
            rcases hres with ⟨rfl, rfl⟩
            refine ⟨⟨fun a ha ↦ ?_,
              fun _ h' ↦ by injection h' with h''; exact le_of_eq h''⟩, rfl⟩
            rcases hne with ⟨x, hx1, hx2⟩
            exact le_trans (hx1 a ha) (hx2 _ hb)
      have hspec := (tightenWithHiCut_spec l R.cutsLo R.uLo R.uHi u).mp (hab ▸ hu_hv.1)
      refine ⟨hspec.1, fun l' hl' ↦ ?_, fun h hh ↦ ?_⟩
      · rw [hu_hv.2]
        by_cases heq : l'.1 = l.1
        · have hle := hcond.1 l' hl' heq; rw [heq]; linarith
        · exact hspec.2 l' hl' heq
      · rw [hu_hv.2]; exact hR.2 u hspec.1 l hl h hh
    · simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcond
      have hne : ∃ x, InIntervalQ a_l b_l x := nonEmptyBool_iff.mp hcond.2
      simp only [Option.some.injEq, Prod.mk.injEq] at hres
      rcases hres with ⟨rfl, rfl⟩
      have hspec := (tightenWithHiCut_spec l R.cutsLo R.uLo R.uHi (pickInIntervalQ a_l b_l)).mp
        (hab ▸ inIntervalQ_pickInIntervalQ hne)
      refine ⟨hspec.1, fun l' hl' ↦ ?_, fun h hh ↦ hR.2 _ hspec.1 l hl h hh⟩
      by_cases heq : l'.1 = l.1
      · have hle := hcond.1 l' hl' heq; rw [heq]; linarith
      · exact hspec.2 l' hl' heq

private lemma candOfHiCut_mem {cU cV : ℚ} {R : Region2D} (hR : RegionValid R)
    {h : ℚ × ℚ} (hh : h ∈ R.cutsHi) {u v : ℚ}
    (hres : (candOfHiCut cU cV R h).val = some (u, v)) :
    R.InRegion u v := by
  simp only [candOfHiCut, Timed.bind_val, Timed.tick_val, Timed.pure_val] at hres
  cases hab : (tightenWithLoCut h R.cutsHi R.uLo R.uHi).val with
  | mk a_h b_h =>
    rw [hab] at hres
    dsimp only at hres
    split_ifs at hres with hcond hp hn
    · simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcond
      have hne : ∃ x, InIntervalQ a_h b_h x := nonEmptyBool_iff.mp hcond.2
      have hu_hv : InIntervalQ a_h b_h u ∧ v = h.1 * u + h.2 := by
        cases ha : a_h with
        | none => simp [ha] at hres
        | some a =>
            simp only [ha, Option.some.injEq, Prod.mk.injEq] at hres
            rcases hres with ⟨rfl, rfl⟩
            refine ⟨⟨fun _ h' ↦ by injection h' with h''; exact le_of_eq h''.symm,
              fun b hb ↦ ?_⟩, rfl⟩
            rcases hne with ⟨x, hx1, hx2⟩
            exact le_trans (hx1 _ ha) (hx2 b hb)
      have hspec := (tightenWithLoCut_spec h R.cutsHi R.uLo R.uHi u).mp (hab ▸ hu_hv.1)
      refine ⟨hspec.1, fun l hl ↦ ?_, fun h' hh' ↦ ?_⟩
      · rw [hu_hv.2]; exact hR.2 u hspec.1 l hl h hh
      · rw [hu_hv.2]
        by_cases heq : h.1 = h'.1
        · have hle := hcond.1 h' hh' heq.symm; rw [heq]; linarith
        · exact hspec.2 h' hh' heq
    · simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcond
      have hne : ∃ x, InIntervalQ a_h b_h x := nonEmptyBool_iff.mp hcond.2
      have hu_hv : InIntervalQ a_h b_h u ∧ v = h.1 * u + h.2 := by
        cases hb : b_h with
        | none => simp [hb] at hres
        | some b =>
            simp only [hb, Option.some.injEq, Prod.mk.injEq] at hres
            rcases hres with ⟨rfl, rfl⟩
            refine ⟨⟨fun a ha ↦ ?_,
              fun _ h' ↦ by injection h' with h''; exact le_of_eq h''⟩, rfl⟩
            rcases hne with ⟨x, hx1, hx2⟩
            exact le_trans (hx1 a ha) (hx2 _ hb)
      have hspec := (tightenWithLoCut_spec h R.cutsHi R.uLo R.uHi u).mp (hab ▸ hu_hv.1)
      refine ⟨hspec.1, fun l hl ↦ ?_, fun h' hh' ↦ ?_⟩
      · rw [hu_hv.2]; exact hR.2 u hspec.1 l hl h hh
      · rw [hu_hv.2]
        by_cases heq : h.1 = h'.1
        · have hle := hcond.1 h' hh' heq.symm; rw [heq]; linarith
        · exact hspec.2 h' hh' heq
    · simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcond
      have hne : ∃ x, InIntervalQ a_h b_h x := nonEmptyBool_iff.mp hcond.2
      simp only [Option.some.injEq, Prod.mk.injEq] at hres
      rcases hres with ⟨rfl, rfl⟩
      have hspec := (tightenWithLoCut_spec h R.cutsHi R.uLo R.uHi (pickInIntervalQ a_h b_h)).mp
        (hab ▸ inIntervalQ_pickInIntervalQ hne)
      refine ⟨hspec.1, fun l hl ↦ hR.2 _ hspec.1 l hl h hh, fun h' hh' ↦ ?_⟩
      by_cases heq : h.1 = h'.1
      · have hle := hcond.1 h' hh' heq.symm; rw [heq]; linarith
      · exact hspec.2 h' hh' heq

private lemma exists_max_affine_mem (u : ℚ) :
    ∀ l : List (ℚ × ℚ), l ≠ [] → ∃ c ∈ l, ∀ c' ∈ l, c'.1 * u + c'.2 ≤ c.1 * u + c.2
  | [], h => absurd rfl h
  | [c], _ => ⟨c, List.mem_cons_self, fun c' hc' ↦ by simp_all⟩
  | c :: d :: ds, _ => by
      obtain ⟨m, hm, hle⟩ := exists_max_affine_mem u (d :: ds) (List.cons_ne_nil _ _)
      by_cases hcm : c.1 * u + c.2 ≤ m.1 * u + m.2
      · refine ⟨m, List.mem_cons_of_mem _ hm, fun c' hc' ↦ ?_⟩
        rcases List.mem_cons.mp hc' with hc | hc''
        · rw [hc]; exact hcm
        · exact hle c' hc''
      · refine ⟨c, List.mem_cons_self, fun c' hc' ↦ ?_⟩
        rcases List.mem_cons.mp hc' with hc | hc''
        · rw [hc]
        · exact le_trans (hle c' hc'') (le_of_not_ge hcm)

private lemma exists_min_affine_mem (u : ℚ) :
    ∀ l : List (ℚ × ℚ), l ≠ [] → ∃ c ∈ l, ∀ c' ∈ l, c.1 * u + c.2 ≤ c'.1 * u + c'.2
  | [], h => absurd rfl h
  | [c], _ => ⟨c, List.mem_cons_self, fun c' hc' ↦ by simp_all⟩
  | c :: d :: ds, _ => by
      obtain ⟨m, hm, hle⟩ := exists_min_affine_mem u (d :: ds) (List.cons_ne_nil _ _)
      by_cases hcm : m.1 * u + m.2 ≤ c.1 * u + c.2
      · refine ⟨m, List.mem_cons_of_mem _ hm, fun c' hc' ↦ ?_⟩
        rcases List.mem_cons.mp hc' with hc | hc''
        · rw [hc]; exact hcm
        · exact hle c' hc''
      · refine ⟨c, List.mem_cons_self, fun c' hc' ↦ ?_⟩
        rcases List.mem_cons.mp hc' with hc | hc''
        · rw [hc]
        · exact le_trans (le_of_not_ge hcm) (hle c' hc'')

private lemma candOfLoCut_opt {cConst cU cV : ℚ} (hcV : 0 < cV) {R : Region2D}
    (hR : RegionValid R) {lb : ℚ}
    (hbdd : ∀ u v : ℚ, R.InRegion u v → lb ≤ cConst + cU * u + cV * v)
    (hne : R.cutsLo ≠ []) {u v : ℚ} (huv : R.InRegion u v) :
    ∃ l ∈ R.cutsLo, ∃ u' v' : ℚ, (candOfLoCut cU cV R l).val = some (u', v') ∧
      cConst + cU * u' + cV * v' ≤ cConst + cU * u + cV * v := by
  obtain ⟨l, hl, hlmax⟩ := exists_max_affine_mem u R.cutsLo hne
  have hdom : R.cutsLo.all (fun l' ↦ decide (l'.1 = l.1 → l'.2 ≤ l.2)) = true := by
    simp only [List.all_eq_true, decide_eq_true_eq]
    intro l' hl' heq
    have := hlmax l' hl'
    rw [heq] at this; linarith
  have hu_ab : InIntervalQ (tightenWithHiCut l R.cutsLo R.uLo R.uHi).val.1
      (tightenWithHiCut l R.cutsLo R.uLo R.uHi).val.2 u := by
    rw [tightenWithHiCut_spec]
    exact ⟨huv.1, fun l' hl' _ ↦ hlmax l' hl'⟩
  rcases hab : (tightenWithHiCut l R.cutsLo R.uLo R.uHi).val with ⟨a_l, b_l⟩
  rw [hab] at hu_ab
  have hne_ab : nonEmptyBool a_l b_l = true := nonEmptyBool_iff.mpr ⟨u, hu_ab⟩
  have hInR_of_ab : ∀ x : ℚ, InIntervalQ a_l b_l x → R.InRegion x (l.1 * x + l.2) := by
    intro x hx
    have hx' : InIntervalQ (tightenWithHiCut l R.cutsLo R.uLo R.uHi).val.1
        (tightenWithHiCut l R.cutsLo R.uLo R.uHi).val.2 x := by rw [hab]; exact hx
    have hsp := (tightenWithHiCut_spec l R.cutsLo R.uLo R.uHi x).mp hx'
    refine ⟨hsp.1, fun l' hl' ↦ ?_, fun h hh ↦ hR.2 x hsp.1 l hl h hh⟩
    by_cases heq : l'.1 = l.1
    · have h1 := hlmax l' hl'; rw [heq] at h1 ⊢; linarith
    · exact hsp.2 l' hl' heq
  have hl_le_v : l.1 * u + l.2 ≤ v := huv.2.1 l hl
  refine ⟨l, hl, ?_⟩
  simp only [candOfLoCut, Timed.bind_val, Timed.tick_val, Timed.pure_val, hab,
    hdom, hne_ab, Bool.and_self, ↓reduceIte]
  by_cases hs_pos : 0 < cU + cV * l.1
  · cases ha : a_l with
    | none =>
        exfalso
        let x := min u ((lb - cConst - cV * l.2 - 1) / (cU + cV * l.1))
        have hx : InIntervalQ a_l b_l x := ⟨fun _ h ↦ by simp [ha] at h, fun b hb ↦
          le_trans (min_le_left _ _) (hu_ab.2 b hb)⟩
        have h1 := hbdd x (l.1 * x + l.2) (hInR_of_ab x hx)
        have h2 : (cU + cV * l.1) * x ≤ lb - cConst - cV * l.2 - 1 :=
          (le_div_iff₀' hs_pos).mp (min_le_right _ _)
        linarith
    | some a =>
        refine ⟨a, l.1 * a + l.2, ?_, ?_⟩
        · simp only [hs_pos, ↓reduceIte]
        · have ha_le : a ≤ u := hu_ab.1 a ha
          nlinarith
  · by_cases hs_neg : cU + cV * l.1 < 0
    · cases hb : b_l with
      | none =>
          exfalso
          let x := max u ((lb - cConst - cV * l.2 - 1) / (cU + cV * l.1))
          have hx : InIntervalQ a_l b_l x := ⟨fun a ha ↦ le_trans (hu_ab.1 a ha) (le_max_left _ _),
            fun _ h ↦ by simp [hb] at h⟩
          have h1 := hbdd x (l.1 * x + l.2) (hInR_of_ab x hx)
          have h2 : (cU + cV * l.1) * x ≤ lb - cConst - cV * l.2 - 1 := by
            have hp : 0 < -(cU + cV * l.1) := neg_pos.mpr hs_neg
            have h3 : (-(lb - cConst - cV * l.2 - 1)) / (-(cU + cV * l.1)) ≤ x := by
              rw [neg_div_neg_eq]
              exact le_max_right u ((lb - cConst - cV * l.2 - 1) / (cU + cV * l.1))
            linarith [(div_le_iff₀' hp).mp h3]
          linarith
      | some b =>
          refine ⟨b, l.1 * b + l.2, ?_, ?_⟩
          · simp only [hs_pos, hs_neg, ↓reduceIte]
          · have hu_le : u ≤ b := hu_ab.2 b hb
            nlinarith
    · have hs0 : cU + cV * l.1 = 0 := le_antisymm (le_of_not_gt hs_pos) (le_of_not_gt hs_neg)
      let x := pickInIntervalQ a_l b_l
      refine ⟨x, l.1 * x + l.2, ?_, ?_⟩
      · simp only [hs_pos, hs_neg, ↓reduceIte, x]
      · have hcU_eq : cU = -(cV * l.1) := by linarith
        have heq : cConst + cU * x + cV * (l.1 * x + l.2) =
            cConst + cU * u + cV * (l.1 * u + l.2) := by
          rw [hcU_eq]; ring
        rw [heq]; nlinarith

private lemma candOfHiCut_opt {cConst cU cV : ℚ} (hcV : cV < 0) {R : Region2D}
    (hR : RegionValid R) {lb : ℚ}
    (hbdd : ∀ u v : ℚ, R.InRegion u v → lb ≤ cConst + cU * u + cV * v)
    (hne : R.cutsHi ≠ []) {u v : ℚ} (huv : R.InRegion u v) :
    ∃ h ∈ R.cutsHi, ∃ u' v' : ℚ, (candOfHiCut cU cV R h).val = some (u', v') ∧
      cConst + cU * u' + cV * v' ≤ cConst + cU * u + cV * v := by
  obtain ⟨h, hh, hhmin⟩ := exists_min_affine_mem u R.cutsHi hne
  have hdom : R.cutsHi.all (fun h' ↦ decide (h'.1 = h.1 → h.2 ≤ h'.2)) = true := by
    simp only [List.all_eq_true, decide_eq_true_eq]
    intro h' hh' heq
    have := hhmin h' hh'
    rw [heq] at this; linarith
  have hu_ab : InIntervalQ (tightenWithLoCut h R.cutsHi R.uLo R.uHi).val.1
      (tightenWithLoCut h R.cutsHi R.uLo R.uHi).val.2 u := by
    rw [tightenWithLoCut_spec]
    exact ⟨huv.1, fun h' hh' _ ↦ hhmin h' hh'⟩
  rcases hab : (tightenWithLoCut h R.cutsHi R.uLo R.uHi).val with ⟨a_h, b_h⟩
  rw [hab] at hu_ab
  have hne_ab : nonEmptyBool a_h b_h = true := nonEmptyBool_iff.mpr ⟨u, hu_ab⟩
  have hInR_of_ab : ∀ x : ℚ, InIntervalQ a_h b_h x → R.InRegion x (h.1 * x + h.2) := by
    intro x hx
    have hx' : InIntervalQ (tightenWithLoCut h R.cutsHi R.uLo R.uHi).val.1
        (tightenWithLoCut h R.cutsHi R.uLo R.uHi).val.2 x := by rw [hab]; exact hx
    have hsp := (tightenWithLoCut_spec h R.cutsHi R.uLo R.uHi x).mp hx'
    refine ⟨hsp.1, fun l hl ↦ hR.2 x hsp.1 l hl h hh, fun h' hh' ↦ ?_⟩
    by_cases heq : h.1 = h'.1
    · have h1 := hhmin h' hh'; rw [heq] at h1 ⊢; linarith
    · exact hsp.2 h' hh' heq
  have hv_le_h : v ≤ h.1 * u + h.2 := huv.2.2 h hh
  refine ⟨h, hh, ?_⟩
  simp only [candOfHiCut, Timed.bind_val, Timed.tick_val, Timed.pure_val, hab,
    hdom, hne_ab, Bool.and_self, ↓reduceIte]
  by_cases hs_pos : 0 < cU + cV * h.1
  · cases ha : a_h with
    | none =>
        exfalso
        let x := min u ((lb - cConst - cV * h.2 - 1) / (cU + cV * h.1))
        have hx : InIntervalQ a_h b_h x := ⟨fun _ h' ↦ by simp [ha] at h', fun b hb ↦
          le_trans (min_le_left _ _) (hu_ab.2 b hb)⟩
        have h1 := hbdd x (h.1 * x + h.2) (hInR_of_ab x hx)
        have h2 : (cU + cV * h.1) * x ≤ lb - cConst - cV * h.2 - 1 :=
          (le_div_iff₀' hs_pos).mp (min_le_right _ _)
        linarith
    | some a =>
        refine ⟨a, h.1 * a + h.2, ?_, ?_⟩
        · simp only [hs_pos, ↓reduceIte]
        · have ha_le : a ≤ u := hu_ab.1 a ha
          nlinarith
  · by_cases hs_neg : cU + cV * h.1 < 0
    · cases hb : b_h with
      | none =>
          exfalso
          let x := max u ((lb - cConst - cV * h.2 - 1) / (cU + cV * h.1))
          have hx : InIntervalQ a_h b_h x := ⟨fun a ha ↦ le_trans (hu_ab.1 a ha) (le_max_left _ _),
            fun _ h' ↦ by simp [hb] at h'⟩
          have h1 := hbdd x (h.1 * x + h.2) (hInR_of_ab x hx)
          have h2 : (cU + cV * h.1) * x ≤ lb - cConst - cV * h.2 - 1 := by
            have hp : 0 < -(cU + cV * h.1) := neg_pos.mpr hs_neg
            have h3 : (-(lb - cConst - cV * h.2 - 1)) / (-(cU + cV * h.1)) ≤ x := by
              rw [neg_div_neg_eq]
              exact le_max_right u ((lb - cConst - cV * h.2 - 1) / (cU + cV * h.1))
            linarith [(div_le_iff₀' hp).mp h3]
          linarith
      | some b =>
          refine ⟨b, h.1 * b + h.2, ?_, ?_⟩
          · simp only [hs_pos, hs_neg, ↓reduceIte]
          · have hu_le : u ≤ b := hu_ab.2 b hb
            nlinarith
    · have hs0 : cU + cV * h.1 = 0 := le_antisymm (le_of_not_gt hs_pos) (le_of_not_gt hs_neg)
      let x := pickInIntervalQ a_h b_h
      refine ⟨x, h.1 * x + h.2, ?_, ?_⟩
      · simp only [hs_pos, hs_neg, ↓reduceIte, x]
      · have hcU_eq : cU = -(cV * h.1) := by linarith
        have heq : cConst + cU * x + cV * (h.1 * x + h.2) =
            cConst + cU * u + cV * (h.1 * u + h.2) := by
          rw [hcU_eq]; ring
        rw [heq]; nlinarith

private lemma foldCandsTimed_spec (cConst cU cV : ℚ) (R : Region2D)
    (cand : ℚ × ℚ → Timed (Option (ℚ × ℚ))) :
    ∀ (l : List (ℚ × ℚ)) (best : Option (ℚ × ℚ)),
      (∀ p, best = some p → R.InRegion p.1 p.2) →
      (∀ c ∈ l, ∀ u v, (cand c).val = some (u, v) → R.InRegion u v) →
      (best.isSome ∨ ∃ c ∈ l, (cand c).val.isSome) →
      ∃ res : ℚ × ℚ, (foldCandsTimed cConst cU cV cand l best).val = some res ∧
        R.InRegion res.1 res.2 ∧
        (∀ b, best = some b → cConst + cU * res.1 + cV * res.2 ≤ cConst + cU * b.1 + cV * b.2) ∧
        (∀ c ∈ l, ∀ u v, (cand c).val = some (u, v) →
          cConst + cU * res.1 + cV * res.2 ≤ cConst + cU * u + cV * v) := by
  intro l
  induction l with
  | nil =>
      intro best hbest _ hsome
      rcases hsome with hb | ⟨c, hc, _⟩
      · obtain ⟨b, rfl⟩ := Option.isSome_iff_exists.mp hb
        refine ⟨b, rfl, hbest b rfl, ?_, fun _ hc ↦ by simp at hc⟩
        intro b' hb'; simp only [Option.some.injEq] at hb'; subst hb'; exact le_rfl
      · simp at hc
  | cons c cs ih =>
      intro best hbest hcand_l hsome
      simp only [foldCandsTimed, Timed.bind_val]
      have hbest' : ∀ p, bestCandOpt cConst cU cV best (cand c).val = some p →
          R.InRegion p.1 p.2 := by
        intro p hp
        rcases best with _ | b <;> rcases hcur : (cand c).val with _ | q
        · simp [bestCandOpt, hcur] at hp
        · simp only [bestCandOpt] at hp
          rw [hcur] at hp
          injection hp with hpq; rw [← hpq]
          exact hcand_l c List.mem_cons_self q.1 q.2 hcur
        · simp only [bestCandOpt] at hp
          rw [hcur] at hp
          injection hp with hpb; rw [← hpb]
          exact hbest b rfl
        · simp only [bestCandOpt] at hp
          rw [hcur] at hp
          dsimp only at hp
          split_ifs at hp <;> injection hp with hpq <;> rw [← hpq]
          · exact hcand_l c List.mem_cons_self q.1 q.2 hcur
          · exact hbest b rfl
      have hsome' : (bestCandOpt cConst cU cV best (cand c).val).isSome ∨
          ∃ c' ∈ cs, (cand c').val.isSome := by
        rcases hsome with hb | ⟨c', hc', hsc⟩
        · left; rcases best with _ | b
          · simp at hb
          · rcases (cand c).val with _ | q <;> simp [bestCandOpt]
            split_ifs <;> simp
        · rcases List.mem_cons.mp hc' with hce | hcs
          · left; rw [hce] at hsc
            rcases best with _ | b <;> rcases hcur : (cand c).val with _ | q
            · rw [hcur] at hsc; simp at hsc
            · simp [bestCandOpt]
            · simp [bestCandOpt]
            · simp [bestCandOpt]; split_ifs <;> simp
          · right; exact ⟨c', hcs, hsc⟩
      obtain ⟨res, hres_eq, hres_R, hres_best', hres_cs⟩ :=
        ih (bestCandOpt cConst cU cV best (cand c).val) hbest'
          (fun c' hc' ↦ hcand_l c' (List.mem_cons_of_mem _ hc')) hsome'
      refine ⟨res, hres_eq, hres_R, fun b hb ↦ ?_, fun c' hc' u v hcv ↦ ?_⟩
      · cases hcur : (cand c).val with
        | none =>
            apply hres_best' b; simp [bestCandOpt, hb, hcur]
        | some q =>
            by_cases hle : cConst + cU * q.1 + cV * q.2 ≤ cConst + cU * b.1 + cV * b.2
            · exact le_trans (hres_best' q (by simp [bestCandOpt, hb, hcur, hle])) hle
            · exact hres_best' b (by simp [bestCandOpt, hb, hcur, hle])
      · rcases List.mem_cons.mp hc' with hce | hcs
        · rw [hce] at hcv
          cases best with
          | none =>
              apply hres_best' (u, v); simp [bestCandOpt, hcv]
          | some b =>
              by_cases hle : cConst + cU * u + cV * v ≤ cConst + cU * b.1 + cV * b.2
              · exact hres_best' (u, v) (by simp [bestCandOpt, hcv, hle])
              · exact le_trans (hres_best' b (by simp [bestCandOpt, hcv, hle])) (le_of_not_ge hle)
        · exact hres_cs c' hcs u v hcv

theorem solveAffineOnRegionTimed_spec {cConst cU cV : ℚ} {R : Region2D} (hR : RegionValid R)
    (hbdd : ∃ lb : ℚ, ∀ u v : ℚ, R.InRegion u v → lb ≤ evalObj2D cConst cU cV [] u v) :
    let uv := (solveAffineOnRegionTimed cConst cU cV R).val
    R.InRegion uv.1 uv.2 ∧
    ∀ u v : ℚ, R.InRegion u v →
      evalObj2D cConst cU cV [] uv.1 uv.2 ≤ evalObj2D cConst cU cV [] u v := by
  obtain ⟨lb, hlb⟩ := hbdd
  have hlb' : ∀ u v : ℚ, R.InRegion u v → lb ≤ cConst + cU * u + cV * v := by
    intro u v huv; simpa [evalObj2D_def] using hlb u v huv
  simp only [solveAffineOnRegionTimed, evalObj2D_def, List.map_nil, List.sum_nil, add_zero]
  by_cases hcV0 : cV = 0
  · simp only [hcV0, ↓reduceIte]
    by_cases hcU_pos : 0 < cU
    · simp only [hcU_pos, ↓reduceIte]
      cases hlo : R.uLo with
      | none =>
          exfalso
          let x := min (pickInIntervalQ R.uLo R.uHi) ((lb - cConst - 1) / cU)
          have hx_int : InIntervalQ R.uLo R.uHi x := by
            have hp := inIntervalQ_pickInIntervalQ hR.1
            exact ⟨fun _ h ↦ by simp [hlo] at h, fun h hh ↦ le_trans (min_le_left _ _) (hp.2 h hh)⟩
          obtain ⟨v, hv⟩ := hR.inInterval_vBounds hx_int
          have h1 := hlb' x v hv
          have h2 : cU * x ≤ lb - cConst - 1 := (le_div_iff₀' hcU_pos).mp (min_le_right _ _)
          linarith [show cV * v = 0 by simp [hcV0]]
      | some l =>
          simp only [Timed.map_val]
          have hl_int : InIntervalQ R.uLo R.uHi l := by
            obtain ⟨u₀, hu₀⟩ := hR.1
            exact ⟨fun l' hl' ↦ by
                rw [hlo] at hl'; injection hl' with hl''; exact le_of_eq hl''.symm,
              fun h hh ↦ le_trans (hu₀.1 l hlo) (hu₀.2 h hh)⟩
          refine ⟨R.witnessVAtUTimed_spec hR hl_int, fun u v huv ↦ ?_⟩
          have hle : l ≤ u := huv.1.1 l hlo
          nlinarith [show cV * v = 0 by simp [hcV0]]
    · by_cases hcU_neg : cU < 0
      · simp only [hcU_pos, hcU_neg, ↓reduceIte]
        cases hhi : R.uHi with
        | none =>
            exfalso
            let x := max (pickInIntervalQ R.uLo R.uHi) ((lb - cConst - 1) / cU)
            have hx_int : InIntervalQ R.uLo R.uHi x := by
              have hp := inIntervalQ_pickInIntervalQ hR.1
              exact ⟨fun l hl ↦ le_trans (hp.1 l hl) (le_max_left _ _),
                fun _ h ↦ by simp [hhi] at h⟩
            obtain ⟨v, hv⟩ := hR.inInterval_vBounds hx_int
            have h1 := hlb' x v hv
            have h2 : cU * x ≤ lb - cConst - 1 := by
              have hp : 0 < -cU := neg_pos.mpr hcU_neg
              have h3 : (-(lb - cConst - 1)) / (-cU) ≤ x := by
                rw [neg_div_neg_eq]
                exact le_max_right (pickInIntervalQ R.uLo R.uHi) ((lb - cConst - 1) / cU)
              linarith [(div_le_iff₀' hp).mp h3]
            linarith [show cV * v = 0 by simp [hcV0]]
        | some h =>
            simp only [Timed.map_val]
            have hh_int : InIntervalQ R.uLo R.uHi h := by
              obtain ⟨u₀, hu₀⟩ := hR.1
              exact ⟨fun l hl ↦ le_trans (hu₀.1 l hl) (hu₀.2 h hhi),
                fun h' hh' ↦ by
                  rw [hhi] at hh'; injection hh' with hh''; exact le_of_eq hh''⟩
            refine ⟨R.witnessVAtUTimed_spec hR hh_int, fun u v huv ↦ ?_⟩
            have hle : u ≤ h := huv.1.2 h hhi
            nlinarith [show cV * v = 0 by simp [hcV0]]
      · have hcU0 : cU = 0 := le_antisymm (le_of_not_gt hcU_pos) (le_of_not_gt hcU_neg)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcU_pos),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hcU_neg)]
        refine ⟨R.witnessTimed_spec hR, fun u v _ ↦ ?_⟩
        simp [hcU0]
  · by_cases hcV_pos : 0 < cV
    · simp only [hcV0, hcV_pos, ↓reduceIte, Timed.map_val]
      have hne : R.cutsLo ≠ [] := by
        intro hnil
        rcases hwt : R.witnessTimed.val with ⟨u₀, v₀⟩
        have h0 := R.witnessTimed_spec hR
        rw [hwt] at h0
        let v := min v₀ ((lb - cConst - cU * u₀ - 1) / cV)
        have hv : R.InRegion u₀ v := ⟨h0.1, fun _ hc ↦ by simp [hnil] at hc,
          fun h hh ↦ le_trans (min_le_left _ _) (h0.2.2 h hh)⟩
        have h1 := hlb' u₀ v hv
        have h2 : cV * v ≤ lb - cConst - cU * u₀ - 1 :=
          (le_div_iff₀' hcV_pos).mp (min_le_right _ _)
        linarith
      obtain ⟨l0, hl0, u0', v0', hc0, _⟩ :=
        candOfLoCut_opt hcV_pos hR hlb' hne (R.witnessTimed_spec hR)
      obtain ⟨res, hres_eq, hres_R, _, hres_min⟩ :=
        foldCandsTimed_spec cConst cU cV R (candOfLoCut cU cV R) R.cutsLo none
          (fun _ h ↦ by simp at h) (fun l hl u v h ↦ candOfLoCut_mem hR hl h)
          (Or.inr ⟨l0, hl0, by simp [hc0]⟩)
      rw [hres_eq]
      refine ⟨hres_R, fun u v huv ↦ ?_⟩
      obtain ⟨l, hl, u', v', hc, hle⟩ := candOfLoCut_opt hcV_pos hR hlb' hne huv
      exact le_trans (hres_min l hl u' v' hc) hle
    · have hcV_neg : cV < 0 := lt_of_le_of_ne (le_of_not_gt hcV_pos) hcV0
      simp only [hcV0, hcV_pos, ↓reduceIte, Timed.map_val]
      have hne : R.cutsHi ≠ [] := by
        intro hnil
        rcases hwt : R.witnessTimed.val with ⟨u₀, v₀⟩
        have h0 := R.witnessTimed_spec hR
        rw [hwt] at h0
        let v := max v₀ ((lb - cConst - cU * u₀ - 1) / cV)
        have hv : R.InRegion u₀ v := ⟨h0.1, fun l hl ↦ le_trans (h0.2.1 l hl) (le_max_left _ _),
          fun _ hc ↦ by simp [hnil] at hc⟩
        have h1 := hlb' u₀ v hv
        have h2 : cV * v ≤ lb - cConst - cU * u₀ - 1 := by
          have hp : 0 < -cV := neg_pos.mpr hcV_neg
          have h3 : (-(lb - cConst - cU * u₀ - 1)) / (-cV) ≤ v := by
            rw [neg_div_neg_eq]
            exact le_max_right v₀ ((lb - cConst - cU * u₀ - 1) / cV)
          linarith [(div_le_iff₀' hp).mp h3]
        linarith
      obtain ⟨h0, hh0, u0', v0', hc0, _⟩ :=
        candOfHiCut_opt hcV_neg hR hlb' hne (R.witnessTimed_spec hR)
      obtain ⟨res, hres_eq, hres_R, _, hres_min⟩ :=
        foldCandsTimed_spec cConst cU cV R (candOfHiCut cU cV R) R.cutsHi none
          (fun _ h ↦ by simp at h) (fun h hh u v hc ↦ candOfHiCut_mem hR hh hc)
          (Or.inr ⟨h0, hh0, by simp [hc0]⟩)
      rw [hres_eq]
      refine ⟨hres_R, fun u v huv ↦ ?_⟩
      obtain ⟨h, hh, u', v', hc, hle⟩ := candOfHiCut_opt hcV_neg hR hlb' hne huv
      exact le_trans (hres_min h hh u' v' hc) hle

end Papers.arxiv_2609_17713
