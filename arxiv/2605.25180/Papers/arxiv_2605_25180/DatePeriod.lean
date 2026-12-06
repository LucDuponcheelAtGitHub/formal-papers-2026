module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyi Cui, Shrey Tiwari, Rohan Padhye,
   "DateSAT: A Framework for Solving Date and Period Constraints", arXiv:2605.25180v1,
   https://arxiv.org/abs/2605.25180. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Relation
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Order.Hom.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Date and Period Semantics for DateSAT

This module formalizes Section 3.1 of *DateSAT: A Framework for Solving Date and Period
Constraints* (`arXiv:2605.25180v1`, `main.tex:349-455`):

* Gregorian leap years, days-in-month `daysInMonth` (`\mathit{dim}`), raw date triples `RawDate`,
  and valid dates `Date` (Definition 1, `def:date`).
* Lexicographic total ordering on `Date` (Definition 2, `def:date-comparison`).
* Calendar periods `Period` with element-wise addition and integer scaling
  (Definition 3, `def:period`).
* Small-step operational semantics `Step` and transitive closure `MultiStep` from Figure 3
  (`fig:semantics`), together with normalized date-period addition `addPeriod`
  (Definition 4, `def:date-period-add`).
* Exact order-preserving epoch bijection `dateOrderIsoEpoch : Date ≃o ℤ` relative to March 1, 2000
  (`|2000, 3, 1|`), using Euclidean division and modulo over the full proleptic Gregorian calendar.
* Theorem 1 (`thm:normalization`: Normalization and Well-Formedness) and Properties 1–4
  (Monotonicity, Non-commutativity, Non-associativity, and Non-invertibility), plus equivalence
  with one-day-at-a-time Naive day stepping.
-/

public section

namespace Papers.arxiv_2605_25180

/-! ## Gregorian Calendar Primitives and Dates -/

/-- Boolean Gregorian leap-year predicate following astronomical year numbering
(`main.tex:572`). -/
@[expose] def isLeapYear (y : ℤ) : Bool :=
  decide (y % 4 = 0 ∧ (y % 100 ≠ 0 ∨ y % 400 = 0))

/-- Propositional Gregorian leap-year predicate. -/
@[expose] def IsLeapYear (y : ℤ) : Prop :=
  y % 4 = 0 ∧ (y % 100 ≠ 0 ∨ y % 400 = 0)

instance instDecidablePredIsLeapYear : DecidablePred IsLeapYear :=
  fun y ↦ inferInstanceAs (Decidable (y % 4 = 0 ∧ (y % 100 ≠ 0 ∨ y % 400 = 0)))

theorem isLeapYear_eq_true_iff (y : ℤ) : isLeapYear y = true ↔ IsLeapYear y := by
  simp [isLeapYear, IsLeapYear]

theorem isLeapYear_add_400 (y : ℤ) : IsLeapYear (y + 400) ↔ IsLeapYear y := by
  unfold IsLeapYear
  omega

/-- Number of days in month `m` of Gregorian year `y` (`\mathit{dim}(y, m)`, `main.tex:572`). -/
@[expose] def daysInMonth (y m : ℤ) : ℤ :=
  if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30
  else if m = 2 then (if isLeapYear y then 29 else 28)
  else 31

theorem daysInMonth_ge_28 (y m : ℤ) : 28 ≤ daysInMonth y m := by
  unfold daysInMonth
  split_ifs <;> omega

theorem daysInMonth_le_31 (y m : ℤ) : daysInMonth y m ≤ 31 := by
  unfold daysInMonth
  split_ifs <;> omega

theorem daysInMonth_pos (y m : ℤ) : 0 < daysInMonth y m := by
  have := daysInMonth_ge_28 y m
  omega

theorem daysInMonth_feb (y : ℤ) :
    daysInMonth y 2 = if IsLeapYear y then 29 else 28 := by
  unfold daysInMonth
  by_cases h : IsLeapYear y <;> simp [isLeapYear_eq_true_iff, h]

/-- A raw integer triple `|y, m, d|` representing an unvalidated calendar date. -/
@[ext] structure RawDate where
  /-- Astronomical year component. -/
  year : ℤ
  /-- Month ordinal (1 to 12 for valid dates). -/
  month : ℤ
  /-- Day-of-month ordinal (1 to `daysInMonth year month` for valid dates). -/
  day : ℤ
  deriving DecidableEq, Repr

/-- Validity predicate for Gregorian dates (Definition 1, `def:date`, `main.tex:354-358`). -/
@[expose] def ValidDate (d : RawDate) : Prop :=
  1 ≤ d.month ∧ d.month ≤ 12 ∧ 1 ≤ d.day ∧ d.day ≤ daysInMonth d.year d.month

instance instDecidablePredValidDate : DecidablePred ValidDate :=
  fun d ↦ inferInstanceAs
    (Decidable (1 ≤ d.month ∧ d.month ≤ 12 ∧ 1 ≤ d.day ∧ d.day ≤ daysInMonth d.year d.month))

/-- A valid Gregorian date `D ∈ 𝒟` (Definition 1, `def:date`, `main.tex:354-358`). -/
@[ext] structure Date where
  /-- Underlying raw integer triple `|year, month, day|`. -/
  toRaw : RawDate
  /-- Proof that the triple respects the Gregorian calendar rules. -/
  valid : ValidDate toRaw
  deriving DecidableEq

/-- Year component of a valid date. -/
@[expose] def Date.year (d : Date) : ℤ := d.toRaw.year

/-- Month component of a valid date. -/
@[expose] def Date.month (d : Date) : ℤ := d.toRaw.month

/-- Day component of a valid date. -/
@[expose] def Date.day (d : Date) : ℤ := d.toRaw.day

/-- Construct a valid `Date` from components and validity proof. -/
@[expose] def Date.mkOfValid (y m d : ℤ) (h : ValidDate ⟨y, m, d⟩) : Date :=
  ⟨⟨y, m, d⟩, h⟩

/-- The chosen epoch date `η = |2000, 3, 1|` (`main.tex:592`). -/
@[expose] def epochDate : Date :=
  ⟨⟨2000, 3, 1⟩, by decide⟩

instance instInhabitedDate : Inhabited Date := ⟨epochDate⟩

/-- Lexicographic order on raw date triples (`def:date-comparison`, `main.tex:360-369`). -/
@[expose] def RawDate.le (a b : RawDate) : Prop :=
  a.year < b.year ∨
    (a.year = b.year ∧ a.month < b.month) ∨
    (a.year = b.year ∧ a.month = b.month ∧ a.day ≤ b.day)

/-- Strict lexicographic order on raw date triples. -/
@[expose] def RawDate.lt (a b : RawDate) : Prop :=
  a.year < b.year ∨
    (a.year = b.year ∧ a.month < b.month) ∨
    (a.year = b.year ∧ a.month = b.month ∧ a.day < b.day)

instance instDecidableRelRawDateLe : DecidableRel RawDate.le :=
  fun a b ↦ inferInstanceAs
    (Decidable (a.year < b.year ∨ (a.year = b.year ∧ a.month < b.month) ∨
      (a.year = b.year ∧ a.month = b.month ∧ a.day ≤ b.day)))

instance instDecidableRelRawDateLt : DecidableRel RawDate.lt :=
  fun a b ↦ inferInstanceAs
    (Decidable (a.year < b.year ∨ (a.year = b.year ∧ a.month < b.month) ∨
      (a.year = b.year ∧ a.month = b.month ∧ a.day < b.day)))

instance instLinearOrderRawDate : LinearOrder RawDate where
  le := RawDate.le
  lt := RawDate.lt
  le_refl a := Or.inr (Or.inr ⟨rfl, rfl, le_rfl⟩)
  le_trans a b c hab hbc := by
    unfold RawDate.le at hab hbc ⊢
    rcases hab with h | ⟨hy1, h⟩ | ⟨hy1, hm1, hd1⟩ <;>
      rcases hbc with h2 | ⟨hy2, h2⟩ | ⟨hy2, hm2, hd2⟩ <;> omega
  lt_iff_le_not_ge a b := by
    unfold RawDate.le RawDate.lt
    omega
  le_antisymm a b hab hba := by
    unfold RawDate.le at hab hba
    ext <;> omega
  le_total a b := by
    unfold RawDate.le
    omega
  toDecidableLE := instDecidableRelRawDateLe
  toDecidableEq := inferInstance
  toDecidableLT := instDecidableRelRawDateLt

/-- Lexicographic total order on valid dates `⟨𝒟, ≤⟩`
(Definition 2, `def:date-comparison`, `main.tex:360-369`). -/
instance instLinearOrderDate : LinearOrder Date :=
  LinearOrder.lift' Date.toRaw (fun _ _ h ↦ Date.ext h)

theorem Date.le_iff (a b : Date) :
    a ≤ b ↔
      a.year < b.year ∨
      (a.year = b.year ∧ a.month < b.month) ∨
      (a.year = b.year ∧ a.month = b.month ∧ a.day ≤ b.day) :=
  Iff.rfl

theorem Date.lt_iff (a b : Date) :
    a < b ↔
      a.year < b.year ∨
      (a.year = b.year ∧ a.month < b.month) ∨
      (a.year = b.year ∧ a.month = b.month ∧ a.day < b.day) :=
  Iff.rfl

/-! ## Calendar Periods (Definition 3) -/

/-- A calendar period `⟨n_y, n_m, n_d⟩ ∈ 𝒫 = ℤ³`
(Definition 3, `def:period`, `main.tex:371-378`). -/
@[ext] structure Period where
  /-- Years component `n_y`. -/
  years : ℤ
  /-- Months component `n_m`. -/
  months : ℤ
  /-- Days component `n_d`. -/
  days : ℤ
  deriving DecidableEq, Repr

instance instAddCommGroupPeriod : AddCommGroup Period where
  zero := ⟨0, 0, 0⟩
  add p q := ⟨p.years + q.years, p.months + q.months, p.days + q.days⟩
  neg p := ⟨-p.years, -p.months, -p.days⟩
  sub p q := ⟨p.years - q.years, p.months - q.months, p.days - q.days⟩
  nsmul n p := ⟨n * p.years, n * p.months, n * p.days⟩
  zsmul n p := ⟨n * p.years, n * p.months, n * p.days⟩
  add_assoc a b c := by ext <;> change _ + _ + _ = _ + (_ + _) <;> ring
  zero_add a := by ext <;> change 0 + _ = _ <;> ring
  add_zero a := by ext <;> change _ + 0 = _ <;> ring
  add_comm a b := by ext <;> change _ + _ = _ + _ <;> ring
  neg_add_cancel a := by ext <;> change -_ + _ = 0 <;> ring
  sub_eq_add_neg a b := by ext <;> change _ - _ = _ + -_ <;> ring
  nsmul_zero a := by ext <;> change ((0 : ℕ) : ℤ) * _ = 0 <;> ring
  nsmul_succ n a := by ext <;> change ((n + 1 : ℕ) : ℤ) * _ = (n : ℤ) * _ + _ <;> push_cast <;> ring
  zsmul_zero' a := by ext <;> change (0 : ℤ) * _ = 0 <;> ring
  zsmul_succ' n a := by
    ext <;> change (Int.ofNat (n + 1)) * _ = (Int.ofNat n) * _ + _ <;>
      simp only [Int.ofNat_eq_natCast] <;> push_cast <;> ring
  zsmul_neg' n a := by
    ext <;> change (Int.negSucc n) * _ = -((Int.ofNat (n + 1)) * _) <;>
      simp only [Int.negSucc_eq, Int.ofNat_eq_natCast] <;> push_cast <;> ring

instance instModuleIntPeriod : Module ℤ Period where
  smul k p := ⟨k * p.years, k * p.months, k * p.days⟩
  one_smul p := by ext <;> change (1 : ℤ) * _ = _ <;> ring
  mul_smul k l p := by ext <;> change (k * l) * _ = k * (l * _) <;> ring
  smul_zero k := by ext <;> change k * 0 = 0 <;> ring
  smul_add k p q := by ext <;> change k * (_ + _) = k * _ + k * _ <;> ring
  add_smul k l p := by ext <;> change (k + l) * _ = k * _ + l * _ <;> ring
  zero_smul p := by ext <;> change (0 : ℤ) * _ = 0 <;> ring

@[simp] theorem Period.add_years (p q : Period) : (p + q).years = p.years + q.years := rfl
@[simp] theorem Period.add_months (p q : Period) : (p + q).months = p.months + q.months := rfl
@[simp] theorem Period.add_days (p q : Period) : (p + q).days = p.days + q.days := rfl
@[simp] theorem Period.sub_years (p q : Period) : (p - q).years = p.years - q.years := rfl
@[simp] theorem Period.sub_months (p q : Period) : (p - q).months = p.months - q.months := rfl
@[simp] theorem Period.sub_days (p q : Period) : (p - q).days = p.days - q.days := rfl
@[simp] theorem Period.neg_years (p : Period) : (-p).years = -p.years := rfl
@[simp] theorem Period.neg_months (p : Period) : (-p).months = -p.months := rfl
@[simp] theorem Period.neg_days (p : Period) : (-p).days = -p.days := rfl
@[simp] theorem Period.smul_years (k : ℤ) (p : Period) : (k • p).years = k * p.years := rfl
@[simp] theorem Period.smul_months (k : ℤ) (p : Period) : (k • p).months = k * p.months := rfl
@[simp] theorem Period.smul_days (k : ℤ) (p : Period) : (k • p).days = k * p.days := rfl

/-! ## Epoch Bijection Relative to March 1, 2000 -/

/-- Days elapsed since `|2000, 3, 1|` for a Gregorian triple `|y, m, d|`.
Uses the March-shifted year representation (`main.tex:592-601`). -/
@[expose] def rawDateToEpoch (r : RawDate) : ℤ :=
  let y' := (if r.month ≤ 2 then r.year - 1 else r.year) - 2000
  let m' := if r.month ≤ 2 then r.month + 9 else r.month - 3
  365 * y' + y' / 4 - y' / 100 + y' / 400 + (153 * m' + 2) / 5 + (r.day - 1)

/-- Convert an integer day offset `z` from `η = |2000, 3, 1|` back to a Gregorian `RawDate`. -/
@[expose] def epochToRawDate (z : ℤ) : RawDate :=
  let era := z / 146097
  let doe := z % 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let y' := yoe + 400 * era
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  let y := y' + 2000 + if m ≤ 2 then 1 else 0
  ⟨y, m, d⟩

private lemma shiftedYear_div_step (y' : ℤ) :
    ((y' + 1) / 4 - (y' + 1) / 100 + (y' + 1) / 400) -
      (y' / 4 - y' / 100 + y' / 400) =
      if IsLeapYear (y' + 2001) then 1 else 0 := by
  unfold IsLeapYear
  split_ifs <;> omega

private lemma daysBeforeMonth_succ (m' : ℤ) (hm0 : 0 ≤ m') (hm11 : m' < 11) :
    (153 * (m' + 1) + 2) / 5 - (153 * m' + 2) / 5 =
      daysInMonth (if m' = 10 then 2001 else 2000) (if m' < 10 then m' + 3 else m' - 9) := by
  unfold daysInMonth isLeapYear
  have : m' = 0 ∨ m' = 1 ∨ m' = 2 ∨ m' = 3 ∨ m' = 4 ∨ m' = 5 ∨
      m' = 6 ∨ m' = 7 ∨ m' = 8 ∨ m' = 9 ∨ m' = 10 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma daysInMonth_shifted_eq (y' m' : ℤ) (hm0 : 0 ≤ m') (hm11 : m' ≤ 11) :
    let m := if m' < 10 then m' + 3 else m' - 9
    let y := y' + 2000 + if m ≤ 2 then 1 else 0
    daysInMonth y m =
      if m' < 11 then (153 * (m' + 1) + 2) / 5 - (153 * m' + 2) / 5
      else if IsLeapYear (y' + 2001) then 29 else 28 := by
  dsimp only
  have : m' = 0 ∨ m' = 1 ∨ m' = 2 ∨ m' = 3 ∨ m' = 4 ∨ m' = 5 ∨
      m' = 6 ∨ m' = 7 ∨ m' = 8 ∨ m' = 9 ∨ m' = 10 ∨ m' = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [daysInMonth]
  · simp [daysInMonth]
  · simp [daysInMonth]
  · simp [daysInMonth]
  · simp [daysInMonth]
  · simp [daysInMonth]
  · simp [daysInMonth]
  · simp [daysInMonth]
  · simp [daysInMonth]
  · simp [daysInMonth]
  · simp [daysInMonth]
  · simp only [show ¬(11 : ℤ) < 10 by omega, ↓reduceIte, show (11 : ℤ) - 9 = 2 by omega,
      show (2 : ℤ) ≤ 2 by omega, show ¬(11 : ℤ) < 11 by omega]
    have hEq : y' + 2000 + 1 = y' + 2001 := by omega
    rw [hEq, daysInMonth_feb]

private lemma yoe_formula_inv (yoe doy : ℤ) (hy0 : 0 ≤ yoe) (hy1 : yoe < 400)
    (hd0 : 0 ≤ doy) (hd1 : doy < if IsLeapYear (yoe + 2001) then 366 else 365) :
    let doe := 365 * yoe + yoe / 4 - yoe / 100 + doy
    0 ≤ doe ∧ doe < 146097 ∧
      (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365 = yoe := by
  dsimp only
  set doe := 365 * yoe + yoe / 4 - yoe / 100 + doy
  set c := yoe / 100
  set k := yoe / 4
  set r := yoe % 4
  have hc0 : 0 ≤ c := by omega
  have hc3 : c ≤ 3 := by omega
  have hk0 : 0 ≤ k := by omega
  have hk99 : k ≤ 99 := by omega
  have hr0 : 0 ≤ r := by omega
  have hr3 : r ≤ 3 := by omega
  have hy_kr : yoe = 4 * k + r := by omega
  have hkc : c ≤ k := by omega
  have hd366 : doy ≤ 365 := by split_ifs at hd1 <;> omega
  have hdoe_eq : doe = 1460 * k + (k - c) + 365 * r + doy := by omega
  have hdoe0 : 0 ≤ doe := by omega
  have hdoe_lt : doe < 146097 := by
    by_cases hy399 : yoe = 399
    · subst hy399; omega
    · omega
  -- Prove `doe / 36524 - doe / 146096 = c`
  have hcent : doe / 36524 - doe / 146096 = c := by
    have hlo : 36524 * c ≤ doe := by
      have h1 : 100 * c ≤ yoe := by omega
      have h2 : 25 * c ≤ k := by omega
      omega
    by_cases htop : doe = 146096
    · have hc_eq : c = 3 := by omega
      rw [htop, hc_eq]; decide
    · have hlt146096 : doe < 146096 := by omega
      have hd146096 : doe / 146096 = 0 := Int.ediv_eq_zero_of_lt hdoe0 hlt146096
      have hhi : doe < 36524 * (c + 1) := by
        by_cases hcy : yoe = 100 * c + 99
        · have hnotleap : c < 3 → ¬ IsLeapYear (yoe + 2001) := by
            intro hc2
            unfold IsLeapYear
            omega
          by_cases hc3' : c = 3
          · omega
          · have hnl := hnotleap (by omega)
            simp only [hnl, ↓reduceIte] at hd1
            omega
        · have hy_le : yoe ≤ 100 * c + 98 := by omega
          have hk_le : k ≤ 25 * c + 24 := by omega
          omega
      have hd36524 : doe / 36524 = c := by
        have h1 : 36524 * c ≤ doe := hlo
        have h2 : doe < 36524 * (c + 1) := hhi
        omega
      omega
  -- Prove `k + doy - 364 ≤ doe / 1460 ≤ k + doy`
  have hdiv1460_le : doe / 1460 ≤ k + doy := by
    have hlt : doe < 1460 * (k + doy + 1) := by omega
    omega
  have hdiv1460_ge : k + doy - 364 ≤ doe / 1460 := by
    by_cases hd365 : doy = 365
    · have hleap : IsLeapYear (yoe + 2001) := by
        by_contra hnl
        simp only [hnl, ↓reduceIte] at hd1
        omega
      have hr_eq : r = 3 := by
        unfold IsLeapYear at hleap
        omega
      have hge : 1460 * (k + 1) ≤ doe := by omega
      omega
    · have hge : 1460 * k ≤ doe := by omega
      have hsub : k + doy - 364 ≤ k := by omega
      omega
  have hnum : 365 * yoe ≤ doe - doe / 1460 + doe / 36524 - doe / 146096 ∧
      doe - doe / 1460 + doe / 36524 - doe / 146096 < 365 * (yoe + 1) := by
    omega
  refine ⟨hdoe0, hdoe_lt, ?_⟩
  omega

private lemma exists_yoe_of_doe (doe : ℤ) (h0 : 0 ≤ doe) (h1 : doe < 146097) :
    ∃ yoe : ℤ, 0 ≤ yoe ∧ yoe < 400 ∧
      0 ≤ doe - (365 * yoe + yoe / 4 - yoe / 100) ∧
      doe - (365 * yoe + yoe / 4 - yoe / 100) <
        if IsLeapYear (yoe + 2001) then 366 else 365 := by
  have haux : ∀ k : ℕ, k ≤ 400 →
      doe < (if k = 400 then 146097 else 365 * (k : ℤ) + (k : ℤ) / 4 - (k : ℤ) / 100) →
      ∃ yoe : ℤ, 0 ≤ yoe ∧ yoe < k ∧
        0 ≤ doe - (365 * yoe + yoe / 4 - yoe / 100) ∧
        doe - (365 * yoe + yoe / 4 - yoe / 100) <
          if IsLeapYear (yoe + 2001) then 366 else 365 := by
    intro k
    induction k with
    | zero =>
      intro _ hlt
      simp only [show (0 : ℕ) ≠ 400 by omega, ↓reduceIte] at hlt
      omega
    | succ k ih =>
      intro hk hlt
      by_cases hge : 365 * (k : ℤ) + (k : ℤ) / 4 - (k : ℤ) / 100 ≤ doe
      · refine ⟨(k : ℤ), by omega, by omega, by omega, ?_⟩
        by_cases hk399 : k = 399
        · subst hk399
          have hl : IsLeapYear (((399 : ℕ) : ℤ) + 2001) := by decide
          simp only [hl, ↓reduceIte]
          simp only [show (399 + 1 : ℕ) = 400 from rfl, ↓reduceIte] at hlt
          omega
        · have hne : k + 1 ≠ 400 := by omega
          simp only [hne, ↓reduceIte] at hlt
          have hstep := shiftedYear_div_step (k : ℤ)
          have h400a : ((k : ℤ) + 1) / 400 = 0 := by omega
          have h400b : (k : ℤ) / 400 = 0 := by omega
          rw [h400a, h400b] at hstep
          have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
          rw [hcast] at hlt
          split_ifs at hstep ⊢ <;> omega
      · obtain ⟨yoe, hy0, hyk, hd0, hd1⟩ := ih (by omega) (by
          have hne : k ≠ 400 := by omega
          simp only [hne, ↓reduceIte]
          omega)
        exact ⟨yoe, hy0, by omega, hd0, hd1⟩
  exact haux 400 le_rfl (by simpa using h1)

private lemma yoe_formula_spec (doe : ℤ) (h0 : 0 ≤ doe) (h1 : doe < 146097) :
    let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
    let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
    0 ≤ yoe ∧ yoe < 400 ∧ 0 ≤ doy ∧
      doy < (if IsLeapYear (yoe + 2001) then 366 else 365) := by
  dsimp only
  obtain ⟨y, hy0, hy1, hd0, hd1⟩ := exists_yoe_of_doe doe h0 h1
  have hinv := yoe_formula_inv y (doe - (365 * y + y / 4 - y / 100)) hy0 hy1 hd0 hd1
  dsimp only at hinv
  have hrew : 365 * y + y / 4 - y / 100 + (doe - (365 * y + y / 4 - y / 100)) = doe := by omega
  rw [hrew] at hinv
  rw [hinv.2.2]
  exact ⟨hy0, hy1, hd0, hd1⟩

private lemma mp_formula_spec (doy : ℤ) (h0 : 0 ≤ doy) (h1 : doy < 366) :
    let mp := (5 * doy + 2) / 153
    let d := doy - (153 * mp + 2) / 5 + 1
    0 ≤ mp ∧ mp ≤ 11 ∧ 1 ≤ d ∧
      (mp < 11 → d ≤ (153 * (mp + 1) + 2) / 5 - (153 * mp + 2) / 5) ∧
      (mp = 11 → d = doy - 337 + 1) := by
  dsimp only
  omega

private lemma mp_formula_inv (mp d : ℤ) (hm0 : 0 ≤ mp) (hm1 : mp ≤ 11)
    (hd1 : 1 ≤ d)
    (hd2 : if mp < 11 then d ≤ (153 * (mp + 1) + 2) / 5 - (153 * mp + 2) / 5 else d ≤ 29) :
    let doy := (153 * mp + 2) / 5 + (d - 1)
    0 ≤ doy ∧ doy < 366 ∧ (5 * doy + 2) / 153 = mp := by
  dsimp only
  split_ifs at hd2 <;> omega

/-- Every integer day offset decodes to a valid Gregorian date. -/
theorem validDate_epochToRawDate (z : ℤ) : ValidDate (epochToRawDate z) := by
  unfold ValidDate epochToRawDate
  dsimp only
  set era := z / 146097
  set doe := z % 146097
  have hdoe0 : 0 ≤ doe := Int.emod_nonneg z (by omega)
  have hdoe1 : doe < 146097 := Int.emod_lt_of_pos z (by omega)
  have hy := yoe_formula_spec doe hdoe0 hdoe1
  set yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  set doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  have hdoy366 : doy < 366 := by
    have := hy.2.2.2
    split_ifs at this <;> omega
  have hmp := mp_formula_spec doy hy.2.2.1 hdoy366
  set mp := (5 * doy + 2) / 153
  set d := doy - (153 * mp + 2) / 5 + 1
  set m := if mp < 10 then mp + 3 else mp - 9
  set y := yoe + 400 * era + 2000 + if m ≤ 2 then 1 else 0
  have hdim := daysInMonth_shifted_eq (yoe + 400 * era) mp hmp.1 hmp.2.1
  dsimp only at hdim
  have hleap : IsLeapYear (yoe + 400 * era + 2001) ↔ IsLeapYear (yoe + 2001) := by
    unfold IsLeapYear
    omega
  refine ⟨by omega, by omega, hmp.2.2.1, ?_⟩
  rw [hdim]
  by_cases hlt : mp < 11
  · simp only [hlt, ↓reduceIte]
    exact hmp.2.2.2.1 hlt
  · have hmp11 : mp = 11 := by omega
    simp only [hlt, ↓reduceIte, hleap]
    have hd_eq := hmp.2.2.2.2 hmp11
    have hdoy_ub := hy.2.2.2
    split_ifs at hdoy_ub ⊢ <;> omega

/-- Decode an integer day offset from `η = |2000, 3, 1|` into a valid `Date`. -/
@[expose] def epochToDate (z : ℤ) : Date :=
  ⟨epochToRawDate z, validDate_epochToRawDate z⟩

/-- Encode a valid `Date` as days elapsed since `η = |2000, 3, 1|`. -/
@[expose] def dateToEpoch (d : Date) : ℤ :=
  rawDateToEpoch d.toRaw

theorem dateToEpoch_epochToDate (z : ℤ) : dateToEpoch (epochToDate z) = z := by
  unfold dateToEpoch epochToDate rawDateToEpoch epochToRawDate
  dsimp only
  set era := z / 146097
  set doe := z % 146097
  have hz : z = 146097 * era + doe := (Int.mul_ediv_add_emod z 146097).symm
  have hdoe0 : 0 ≤ doe := Int.emod_nonneg z (by omega)
  have hdoe1 : doe < 146097 := Int.emod_lt_of_pos z (by omega)
  have hy := yoe_formula_spec doe hdoe0 hdoe1
  set yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  set doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  have hdoy366 : doy < 366 := by
    have := hy.2.2.2
    split_ifs at this <;> omega
  have hmp := mp_formula_spec doy hy.2.2.1 hdoy366
  set mp := (5 * doy + 2) / 153
  set d := doy - (153 * mp + 2) / 5 + 1
  set m := if mp < 10 then mp + 3 else mp - 9
  have hm_le2 : m ≤ 2 ↔ ¬(mp < 10) := by omega
  have hy'_eq : (if m ≤ 2 then yoe + 400 * era + 2000 + (if m ≤ 2 then 1 else 0) - 1
      else yoe + 400 * era + 2000 + (if m ≤ 2 then 1 else 0)) - 2000 = yoe + 400 * era := by
    split_ifs <;> omega
  have hm'_eq : (if m ≤ 2 then m + 9 else m - 3) = mp := by omega
  rw [hy'_eq, hm'_eq]
  have h4 : (yoe + 400 * era) / 4 = yoe / 4 + 100 * era := by omega
  have h100 : (yoe + 400 * era) / 100 = yoe / 100 + 4 * era := by omega
  have h400 : (yoe + 400 * era) / 400 = era := by omega
  omega

theorem epochToDate_dateToEpoch (d : Date) : epochToDate (dateToEpoch d) = d := by
  apply Date.ext
  unfold epochToDate dateToEpoch
  dsimp only
  set z := rawDateToEpoch d.toRaw
  have hv := d.valid
  unfold ValidDate at hv
  set y' := (if d.toRaw.month ≤ 2 then d.toRaw.year - 1 else d.toRaw.year) - 2000
  set m' := if d.toRaw.month ≤ 2 then d.toRaw.month + 9 else d.toRaw.month - 3
  have hm'0 : 0 ≤ m' := by omega
  have hm'11 : m' ≤ 11 := by omega
  have hdim_eq := daysInMonth_shifted_eq y' m' hm'0 hm'11
  dsimp only at hdim_eq
  have hm_back : (if m' < 10 then m' + 3 else m' - 9) = d.toRaw.month := by omega
  have hy_back : y' + 2000 + (if d.toRaw.month ≤ 2 then 1 else 0) = d.toRaw.year := by omega
  rw [hm_back, hy_back] at hdim_eq
  have hd_ub : if m' < 11 then
      d.toRaw.day ≤ (153 * (m' + 1) + 2) / 5 - (153 * m' + 2) / 5
      else d.toRaw.day ≤ 29 := by
    have hle := hv.2.2.2
    rw [hdim_eq] at hle
    split_ifs at hle ⊢ <;> omega
  have hmp_inv := mp_formula_inv m' d.toRaw.day hm'0 hm'11 hv.2.2.1 hd_ub
  set doy := (153 * m' + 2) / 5 + (d.toRaw.day - 1)
  have hdoy_lt : doy < if IsLeapYear (y' + 2001) then 366 else 365 := by
    have hle := hv.2.2.2
    rw [hdim_eq] at hle
    by_cases hlt : m' < 11
    · simp only [hlt, ↓reduceIte] at hle
      have h10 : (153 * (m' + 1) + 2) / 5 ≤ 337 := by omega
      split_ifs <;> omega
    · have hm11 : m' = 11 := by omega
      simp only [hlt, ↓reduceIte] at hle
      have h153 : (153 * m' + 2) / 5 = 337 := by rw [hm11]; decide
      split_ifs at hle ⊢ <;> omega
  set era := y' / 400
  set yoe := y' % 400
  have hy'_split : y' = 400 * era + yoe := (Int.mul_ediv_add_emod y' 400).symm
  have hyoe0 : 0 ≤ yoe := Int.emod_nonneg y' (by omega)
  have hyoe1 : yoe < 400 := Int.emod_lt_of_pos y' (by omega)
  have hleap_eq : IsLeapYear (yoe + 2001) ↔ IsLeapYear (y' + 2001) := by
    unfold IsLeapYear
    omega
  simp only [← hleap_eq] at hdoy_lt
  have hyoe_inv := yoe_formula_inv yoe doy hyoe0 hyoe1 hmp_inv.1 hdoy_lt
  set doe := 365 * yoe + yoe / 4 - yoe / 100 + doy
  have hz_def : z = 365 * y' + y' / 4 - y' / 100 + y' / 400 + doy := by
    change 365 * y' + y' / 4 - y' / 100 + y' / 400 + (153 * m' + 2) / 5 + (d.toRaw.day - 1) = _
    omega
  have h4 : y' / 4 = 100 * era + yoe / 4 := by omega
  have h100 : y' / 100 = 4 * era + yoe / 100 := by omega
  have hz_eq : z = 146097 * era + doe := by omega
  have hz_div : z / 146097 = era := by
    rw [hz_eq]
    omega
  have hz_mod : z % 146097 = doe := by
    rw [hz_eq]
    omega
  unfold epochToRawDate
  dsimp only
  rw [hz_div, hz_mod]
  have hyoe_eq : (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365 = yoe := hyoe_inv.2.2
  rw [hyoe_eq]
  have hdoy_back : doe - (365 * yoe + yoe / 4 - yoe / 100) = doy := by omega
  rw [hdoy_back]
  have hmp_eq : (5 * doy + 2) / 153 = m' := hmp_inv.2.2
  rw [hmp_eq]
  have hd_back : doy - (153 * m' + 2) / 5 + 1 = d.toRaw.day := by omega
  rw [hd_back, hm_back]
  ext
  · dsimp only; omega
  · rfl
  · rfl

theorem dateToEpoch_lt_iff (a b : Date) : dateToEpoch a < dateToEpoch b ↔ a < b := by
  have helper : ∀ x y : Date, x < y → dateToEpoch x < dateToEpoch y := by
    intro x y hxy
    unfold dateToEpoch rawDateToEpoch
    dsimp only
    have hvx := x.valid
    have hvy := y.valid
    unfold ValidDate at hvx hvy
    set yx := (if x.toRaw.month ≤ 2 then x.toRaw.year - 1 else x.toRaw.year) - 2000
    set mx := if x.toRaw.month ≤ 2 then x.toRaw.month + 9 else x.toRaw.month - 3
    set yy := (if y.toRaw.month ≤ 2 then y.toRaw.year - 1 else y.toRaw.year) - 2000
    set my := if y.toRaw.month ≤ 2 then y.toRaw.month + 9 else y.toRaw.month - 3
    have hmx0 : 0 ≤ mx := by omega
    have hmx11 : mx ≤ 11 := by omega
    have hmy0 : 0 ≤ my := by omega
    have hmy11 : my ≤ 11 := by omega
    have hdx_dim := daysInMonth_shifted_eq yx mx hmx0 hmx11
    dsimp only at hdx_dim
    have hmx_back : (if mx < 10 then mx + 3 else mx - 9) = x.toRaw.month := by omega
    have hyx_back : yx + 2000 + (if x.toRaw.month ≤ 2 then 1 else 0) = x.toRaw.year := by omega
    rw [hmx_back, hyx_back] at hdx_dim
    have hdy_dim := daysInMonth_shifted_eq yy my hmy0 hmy11
    dsimp only at hdy_dim
    have hmy_back : (if my < 10 then my + 3 else my - 9) = y.toRaw.month := by omega
    have hyy_back : yy + 2000 + (if y.toRaw.month ≤ 2 then 1 else 0) = y.toRaw.year := by omega
    rw [hmy_back, hyy_back] at hdy_dim
    have hdoyx_lt : (153 * mx + 2) / 5 + (x.toRaw.day - 1) <
        if IsLeapYear (yx + 2001) then 366 else 365 := by
      have hle := hvx.2.2.2
      rw [hdx_dim] at hle
      by_cases hlt : mx < 11
      · simp only [hlt, ↓reduceIte] at hle
        split_ifs <;> omega
      · have h11 : mx = 11 := by omega
        simp only [hlt, ↓reduceIte] at hle
        have h153 : (153 * mx + 2) / 5 = 337 := by rw [h11]; decide
        split_ifs at hle ⊢ <;> omega
    have hdoyy_ge : 0 ≤ (153 * my + 2) / 5 + (y.toRaw.day - 1) := by omega
    have hlex : yx < yy ∨ (yx = yy ∧ mx < my) ∨ (yx = yy ∧ mx = my ∧
      x.toRaw.day < y.toRaw.day) := by
      rw [Date.lt_iff] at hxy
      unfold Date.year Date.month Date.day at hxy
      omega
    change 365 * yx + yx / 4 - yx / 100 + yx / 400 + (153 * mx + 2) / 5 + (x.toRaw.day - 1) <
      365 * yy + yy / 4 - yy / 100 + yy / 400 + (153 * my + 2) / 5 + (y.toRaw.day - 1)
    rcases hlex with hylt | ⟨hyeq, hmlt⟩ | ⟨hyeq, hmeq, hdlt⟩
    · have hstep := shiftedYear_div_step yx
      have hmono : ∀ a b : ℤ, a ≤ b →
          365 * a + a / 4 - a / 100 + a / 400 ≤ 365 * b + b / 4 - b / 100 + b / 400 := by
        intro a b hab
        omega
      have h1 := hmono (yx + 1) yy (by omega)
      split_ifs at hstep hdoyx_lt <;> omega
    · rw [hyeq]
      have hle := hvx.2.2.2
      rw [hdx_dim] at hle
      have hmx_lt11 : mx < 11 := by omega
      simp only [hmx_lt11, ↓reduceIte] at hle
      have hmon : (153 * (mx + 1) + 2) / 5 ≤ (153 * my + 2) / 5 := by omega
      omega
    · rw [hyeq, hmeq]
      omega
  constructor
  · intro h
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact hab
    · omega
    · have := helper b a hba
      omega
  · exact helper a b

theorem dateToEpoch_le_iff (a b : Date) : dateToEpoch a ≤ dateToEpoch b ↔ a ≤ b := by
  rw [← not_lt, ← not_lt, dateToEpoch_lt_iff]

theorem dateToEpoch_eq_iff (a b : Date) : dateToEpoch a = dateToEpoch b ↔ a = b := by
  constructor
  · intro h
    have := congrArg epochToDate h
    simpa [epochToDate_dateToEpoch] using this
  · intro h
    rw [h]

/-- Exact order isomorphism `𝒟 ≃o ℤ` sending `|2000, 3, 1|` to `0`. -/
@[expose] def dateOrderIsoEpoch : Date ≃o ℤ where
  toFun := dateToEpoch
  invFun := epochToDate
  left_inv := epochToDate_dateToEpoch
  right_inv := dateToEpoch_epochToDate
  map_rel_iff' := dateToEpoch_le_iff _ _

@[simp] theorem dateToEpoch_epochDate : dateToEpoch epochDate = 0 := by
  decide

/-! ## Small-Step Semantics (Figure 3) and Theorem 1 (Normalization) -/

/-- Expression syntax for the small-step date-period arithmetic semantics of Figure 3
(`fig:semantics`, `main.tex:380-419`). -/
inductive ArithExpr where
  /-- A date triple `|y, m, d|`. -/
  | date (r : RawDate)
  /-- Month addition `e +_M n`. -/
  | addMonths (e : ArithExpr) (n : ℤ)
  /-- Day addition `e +_D n`. -/
  | addDays (e : ArithExpr) (n : ℤ)
  /-- Period addition `|y, m, d| +_P ⟨n_y, n_m, n_d⟩`. -/
  | addPeriod (r : RawDate) (p : Period)
  deriving DecidableEq, Repr

/-- Single-step transition relation `→` for date and period arithmetic, transcribing the seven
inference rules of Figure 3 (`fig:semantics`, `main.tex:380-419`). -/
inductive Step : ArithExpr → ArithExpr → Prop where
  /-- `Add-Months`: shift year/month by `n` months and clamp day down to `dim(y', m')`. -/
  | addMonths (y m d n : ℤ) :
      Step (.addMonths (.date ⟨y, m, d⟩) n)
        (.date ⟨y + (m - 1 + n) / 12, 1 + (m - 1 + n) % 12,
          min d (daysInMonth (y + (m - 1 + n) / 12) (1 + (m - 1 + n) % 12))⟩)
  /-- `Add-Days`: day addition staying within the same month. -/
  | addDays (y m d n : ℤ)
      (hd1 : 1 ≤ d) (hd2 : d ≤ daysInMonth y m)
      (h1 : 1 ≤ d + n) (h2 : d + n ≤ daysInMonth y m) :
      Step (.addDays (.date ⟨y, m, d⟩) n) (.date ⟨y, m, d + n⟩)
  /-- `Add-Days-Over`: day addition overflowing past the end of the current month. -/
  | addDaysOver (y m d n : ℤ)
      (hd1 : 1 ≤ d) (hd2 : d ≤ daysInMonth y m)
      (hover : daysInMonth y m < d + n) :
      Step (.addDays (.date ⟨y, m, d⟩) n)
        (.addDays (.addMonths (.date ⟨y, m, 1⟩) 1) (n - (daysInMonth y m - d) - 1))
  /-- `Add-Days-Under1`: day subtraction underflowing from `d > 1` reduces to day 1. -/
  | addDaysUnder1 (y m d n : ℤ)
      (hd1 : 1 < d) (hd2 : d ≤ daysInMonth y m)
      (hunder : d + n ≤ 0) :
      Step (.addDays (.date ⟨y, m, d⟩) n) (.addDays (.date ⟨y, m, 1⟩) (d - 1 + n))
  /-- `Add-Days-Under2`: day subtraction underflowing from day 1 steps back one month. -/
  | addDaysUnder2 (y m n y' m' : ℤ)
      (hunder : 1 + n ≤ 0)
      (hprev : Step (.addMonths (.date ⟨y, m, 1⟩) (-1)) (.date ⟨y', m', 1⟩)) :
      Step (.addDays (.date ⟨y, m, 1⟩) n)
        (.addDays (.date ⟨y', m', 1⟩) (n + daysInMonth y' m'))
  /-- `Add-Comp` for `+_M`: congruence on the left operand of month addition. -/
  | addCompMonths {e e' : ArithExpr} (n : ℤ) (h : Step e e') :
      Step (.addMonths e n) (.addMonths e' n)
  /-- `Add-Comp` for `+_D`: congruence on the left operand of day addition. -/
  | addCompDays {e e' : ArithExpr} (n : ℤ) (h : Step e e') :
      Step (.addDays e n) (.addDays e' n)
  /-- `Add-Period`: decompose period addition into month addition followed by day addition. -/
  | addPeriod (r : RawDate) (p : Period) :
      Step (.addPeriod r p) (.addDays (.addMonths (.date r) (12 * p.years + p.months)) p.days)

/-- Reflexive-transitive closure `→*` of the Figure 3 small-step transition relation. -/
@[expose] def MultiStep : ArithExpr → ArithExpr → Prop :=
  Relation.ReflTransGen Step

theorem step_date_false (r : RawDate) (e' : ArithExpr) : ¬ Step (.date r) e' := by
  intro h
  cases r
  cases h

theorem step_deterministic {e e₁ e₂ : ArithExpr} (h₁ : Step e e₁) (h₂ : Step e e₂) :
    e₁ = e₂ := by
  induction h₁ generalizing e₂ with
  | addMonths y m d n =>
    cases h₂ with
    | addMonths => rfl
    | addCompMonths _ h => exact (step_date_false _ _ h).elim
  | addDays y m d n hd1 hd2 h1 h2 =>
    cases h₂ with
    | addDays => rfl
    | addDaysOver _ _ _ _ _ _ hover => omega
    | addDaysUnder1 _ _ _ _ _ _ hunder => omega
    | addDaysUnder2 _ _ _ _ _ hunder _ => omega
    | addCompDays _ h => exact (step_date_false _ _ h).elim
  | addDaysOver y m d n hd1 hd2 hover =>
    cases h₂ with
    | addDays _ _ _ _ _ _ h1 h2 => omega
    | addDaysOver => rfl
    | addDaysUnder1 _ _ _ _ _ _ hunder => omega
    | addDaysUnder2 _ _ _ _ _ hunder _ => omega
    | addCompDays _ h => exact (step_date_false _ _ h).elim
  | addDaysUnder1 y m d n hd1 hd2 hunder =>
    cases h₂ with
    | addDays _ _ _ _ _ _ h1 h2 => omega
    | addDaysOver _ _ _ _ _ _ hover => omega
    | addDaysUnder1 => rfl
    | addDaysUnder2 => omega
    | addCompDays _ h => exact (step_date_false _ _ h).elim
  | addDaysUnder2 y m n y' m' hunder hprev ihprev =>
    cases h₂ with
    | addDays _ _ _ _ _ _ h1 h2 => omega
    | addDaysOver _ _ _ _ _ _ hover => omega
    | addDaysUnder1 _ _ _ _ hd1 _ _ => omega
    | addDaysUnder2 _ _ _ y'' m'' _ hprev2 =>
      have heq := ihprev hprev2
      cases heq
      rfl
    | addCompDays _ h => exact (step_date_false _ _ h).elim
  | addCompMonths n h ih =>
    cases h₂ with
    | addMonths => exact (step_date_false _ _ h).elim
    | addCompMonths _ h' => rw [ih h']
  | addCompDays n h ih =>
    cases h₂ with
    | addDays => exact (step_date_false _ _ h).elim
    | addDaysOver => exact (step_date_false _ _ h).elim
    | addDaysUnder1 => exact (step_date_false _ _ h).elim
    | addDaysUnder2 => exact (step_date_false _ _ h).elim
    | addCompDays _ h' => rw [ih h']
  | addPeriod r p =>
    cases h₂
    rfl

theorem multiStep_date_unique {e : ArithExpr} {r₁ r₂ : RawDate}
    (h₁ : MultiStep e (.date r₁)) (h₂ : MultiStep e (.date r₂)) : r₁ = r₂ := by
  induction h₁ using Relation.ReflTransGen.head_induction_on with
  | refl =>
    cases h₂ using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head h _ => exact (step_date_false _ _ h).elim
  | head hstep _ ih =>
    cases h₂ using Relation.ReflTransGen.head_induction_on with
    | refl => exact (step_date_false _ _ hstep).elim
    | head hstep' hrest =>
      have := step_deterministic hstep hstep'
      subst this
      exact ih hrest

private lemma multiStep_addCompDays {e e' : ArithExpr} (n : ℤ) (h : MultiStep e e') :
    MultiStep (.addDays e n) (.addDays e' n) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (.addCompDays n hstep)

/-- Normalized month-addition function `d +_M n` on valid dates. -/
@[expose] def addMonthsRaw (r : RawDate) (n : ℤ) : RawDate :=
  let y' := r.year + (r.month - 1 + n) / 12
  let m' := 1 + (r.month - 1 + n) % 12
  ⟨y', m', min r.day (daysInMonth y' m')⟩

theorem validDate_addMonthsRaw {r : RawDate} (hr : ValidDate r) (n : ℤ) :
    ValidDate (addMonthsRaw r n) := by
  unfold ValidDate at hr ⊢
  unfold addMonthsRaw
  dsimp only
  have hmod0 : 0 ≤ (r.month - 1 + n) % 12 := Int.emod_nonneg _ (by omega)
  have hmod12 : (r.month - 1 + n) % 12 < 12 := Int.emod_lt_of_pos _ (by omega)
  have hdim := daysInMonth_pos (r.year + (r.month - 1 + n) / 12) (1 + (r.month - 1 + n) % 12)
  refine ⟨by omega, by omega, le_min hr.2.2.1 (by omega), min_le_right _ _⟩

/-- Normalized month addition on valid dates. -/
@[expose] def addMonthsDate (d : Date) (n : ℤ) : Date :=
  ⟨addMonthsRaw d.toRaw n, validDate_addMonthsRaw d.valid n⟩

/-- Normalized day addition on valid dates, computed via epoch offset. -/
@[expose] def addDaysDate (d : Date) (n : ℤ) : Date :=
  epochToDate (dateToEpoch d + n)

/-- Normalized date-period addition `+_{\mathcal{P}} : \mathcal{D} \times \mathcal{P} \to
\mathcal{D}` (Definition 4, `def:date-period-add`, `main.tex:421-423`). -/
@[expose] def addPeriod (d : Date) (p : Period) : Date :=
  addDaysDate (addMonthsDate d (12 * p.years + p.months)) p.days

private lemma rawDateToEpoch_nextMonth_day1 (y : ℤ) {m : ℤ} (hm1 : 1 ≤ m) (hm12 : m ≤ 12) :
    let r' := addMonthsRaw ⟨y, m, 1⟩ 1
    rawDateToEpoch r' = rawDateToEpoch ⟨y, m, 1⟩ + daysInMonth y m := by
  dsimp only [addMonthsRaw, rawDateToEpoch]
  have hdim_pos := daysInMonth_pos (y + (m - 1 + 1) / 12) (1 + (m - 1 + 1) % 12)
  have hmin : min (1 : ℤ) (daysInMonth (y + (m - 1 + 1) / 12) (1 + (m - 1 + 1) % 12)) = 1 :=
    min_eq_left (by omega)
  rw [hmin]
  have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
      m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
  rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [daysInMonth]; omega
  · rw [daysInMonth_feb]
    have hstep := shiftedYear_div_step (y - 1 - 2000)
    have hleap : IsLeapYear (y - 1 - 2000 + 2001) ↔ IsLeapYear y := by
      unfold IsLeapYear; omega
    simp only [hleap] at hstep
    split_ifs at hstep ⊢ <;> omega
  · simp [daysInMonth]
  · simp [daysInMonth]; omega
  · simp [daysInMonth]; omega
  · simp [daysInMonth]; omega
  · simp [daysInMonth]; omega
  · simp [daysInMonth]; omega
  · simp [daysInMonth]; omega
  · simp [daysInMonth]; omega
  · simp [daysInMonth]; omega
  · simp [daysInMonth]; omega

private lemma rawDateToEpoch_prevMonth_day1 (y : ℤ) {m : ℤ} (hm1 : 1 ≤ m) (hm12 : m ≤ 12) :
    let r' := addMonthsRaw ⟨y, m, 1⟩ (-1)
    rawDateToEpoch ⟨y, m, 1⟩ = rawDateToEpoch r' + daysInMonth r'.year r'.month := by
  dsimp only [addMonthsRaw]
  set y' := y + (m - 1 + -1) / 12
  set m' := 1 + (m - 1 + -1) % 12
  have hm'1 : 1 ≤ m' := by omega
  have hm'12 : m' ≤ 12 := by omega
  have hnext := rawDateToEpoch_nextMonth_day1 y' hm'1 hm'12
  dsimp only [addMonthsRaw] at hnext
  have hy_back : y' + (m' - 1 + 1) / 12 = y := by omega
  have hm_back : 1 + (m' - 1 + 1) % 12 = m := by omega
  have hmin1 : min (1 : ℤ) (daysInMonth (y' + (m' - 1 + 1) / 12) (1 + (m' - 1 + 1) % 12)) = 1 :=
    min_eq_left (by have := daysInMonth_pos (y' + (m' - 1 + 1) / 12) (1 + (m' - 1 + 1) % 12); omega)
  have hmin2 : min (1 : ℤ) (daysInMonth y' m') = 1 :=
    min_eq_left (by have := daysInMonth_pos y' m'; omega)
  rw [hy_back, hm_back] at hmin1 hnext
  rw [hmin1] at hnext
  rw [hmin2]
  exact hnext

private lemma multiStep_addDays_nonneg (k : ℕ) :
    ∀ (d : Date), MultiStep (.addDays (.date d.toRaw) k) (.date (addDaysDate d k).toRaw) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro d
    rcases d with ⟨⟨y, m, day⟩, hv⟩
    have hv'0 := hv
    unfold ValidDate at hv
    dsimp only at hv
    by_cases hle : day + (k : ℤ) ≤ daysInMonth y m
    · have hstep : Step (.addDays (.date ⟨y, m, day⟩) k) (.date ⟨y, m, day + k⟩) :=
        .addDays y m day k hv.2.2.1 hv.2.2.2 (by omega) hle
      have hv' : ValidDate ⟨y, m, day + k⟩ := ⟨hv.1, hv.2.1, by dsimp only; omega, hle⟩
      have heq : (addDaysDate ⟨⟨y, m, day⟩, hv'0⟩ k).toRaw = ⟨y, m, day + k⟩ := by
        unfold addDaysDate dateToEpoch
        have hEp : rawDateToEpoch ⟨y, m, day⟩ + (k : ℤ) = rawDateToEpoch ⟨y, m, day + k⟩ := by
          unfold rawDateToEpoch; dsimp only; omega
        rw [hEp]
        exact congrArg Date.toRaw (epochToDate_dateToEpoch ⟨⟨y, m, day + k⟩, hv'⟩)
      rw [heq]
      exact Relation.ReflTransGen.single hstep
    · have hover : daysInMonth y m < day + (k : ℤ) := by omega
      have h1 : Step (.addDays (.date ⟨y, m, day⟩) k)
          (.addDays (.addMonths (.date ⟨y, m, 1⟩) 1) ((k : ℤ) - (daysInMonth y m - day) - 1)) :=
        .addDaysOver y m day k hv.2.2.1 hv.2.2.2 hover
      have h2 : Step (.addMonths (.date ⟨y, m, 1⟩) 1) (.date (addMonthsRaw ⟨y, m, 1⟩ 1)) :=
        .addMonths y m 1 1
      have h2' := Step.addCompDays ((k : ℤ) - (daysInMonth y m - day) - 1) h2
      have hv1 : ValidDate ⟨y, m, 1⟩ :=
        ⟨hv.1, hv.2.1, le_rfl, by have := daysInMonth_pos y m; dsimp only; omega⟩
      set d1 : Date := ⟨addMonthsRaw ⟨y, m, 1⟩ 1, validDate_addMonthsRaw hv1 1⟩
      set k' : ℕ := ((k : ℤ) - (daysInMonth y m - day) - 1).toNat
      have hk'_eq : (k' : ℤ) = (k : ℤ) - (daysInMonth y m - day) - 1 := by omega
      have hk'_lt : k' < k := by omega
      have hrec := ih k' hk'_lt d1
      have hEp_eq : dateToEpoch d1 + (k' : ℤ) = dateToEpoch ⟨⟨y, m, day⟩, hv'0⟩ + (k : ℤ) := by
        unfold dateToEpoch
        have hnm := rawDateToEpoch_nextMonth_day1 y hv.1 hv.2.1
        have hsame : rawDateToEpoch ⟨y, m, day⟩ = rawDateToEpoch ⟨y, m, 1⟩ + (day - 1) := by
          unfold rawDateToEpoch; dsimp only; omega
        dsimp only [d1]
        omega
      have htarget : addDaysDate d1 k' = addDaysDate ⟨⟨y, m, day⟩, hv'0⟩ k := by
        unfold addDaysDate
        rw [hEp_eq]
      rw [← hk'_eq] at h1 h2'
      rw [htarget] at hrec
      exact Relation.ReflTransGen.head h1 (Relation.ReflTransGen.head h2' hrec)

private lemma multiStep_addDays_neg (k : ℕ) :
    ∀ (d : Date), MultiStep (.addDays (.date d.toRaw) (-(k : ℤ)))
      (.date (addDaysDate d (-(k : ℤ))).toRaw) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro d
    rcases d with ⟨⟨y, m, day⟩, hv⟩
    have hv'0 := hv
    unfold ValidDate at hv
    dsimp only at hv
    by_cases hge : 1 ≤ day + -(k : ℤ)
    · have hstep : Step (.addDays (.date ⟨y, m, day⟩) (-(k : ℤ)))
          (.date ⟨y, m, day + -(k : ℤ)⟩) :=
        .addDays y m day (-(k : ℤ)) hv.2.2.1 hv.2.2.2 hge (by omega)
      have hv' : ValidDate ⟨y, m, day + -(k : ℤ)⟩ :=
        ⟨hv.1, hv.2.1, hge, by dsimp only; omega⟩
      have heq : (addDaysDate ⟨⟨y, m, day⟩, hv'0⟩ (-(k : ℤ))).toRaw = ⟨y, m, day + -(k : ℤ)⟩ := by
        unfold addDaysDate dateToEpoch
        have hEp : rawDateToEpoch ⟨y, m, day⟩ + -(k : ℤ) =
            rawDateToEpoch ⟨y, m, day + -(k : ℤ)⟩ := by
          unfold rawDateToEpoch; dsimp only; omega
        rw [hEp]
        exact congrArg Date.toRaw (epochToDate_dateToEpoch ⟨⟨y, m, day + -(k : ℤ)⟩, hv'⟩)
      rw [heq]
      exact Relation.ReflTransGen.single hstep
    · have hunder : day + -(k : ℤ) ≤ 0 := by omega
      by_cases hd1 : 1 < day
      · have h1 : Step (.addDays (.date ⟨y, m, day⟩) (-(k : ℤ)))
            (.addDays (.date ⟨y, m, 1⟩) (day - 1 + -(k : ℤ))) :=
          .addDaysUnder1 y m day (-(k : ℤ)) hd1 hv.2.2.2 hunder
        have hv1 : ValidDate ⟨y, m, 1⟩ :=
          ⟨hv.1, hv.2.1, le_rfl, by have := daysInMonth_pos y m; dsimp only; omega⟩
        set d1 : Date := ⟨⟨y, m, 1⟩, hv1⟩
        set k' : ℕ := (-(day - 1 + -(k : ℤ))).toNat
        have hk'_eq : -(k' : ℤ) = day - 1 + -(k : ℤ) := by omega
        have hk'_lt : k' < k := by omega
        have hrec := ih k' hk'_lt d1
        have hEp_eq : dateToEpoch d1 + -(k' : ℤ) =
            dateToEpoch ⟨⟨y, m, day⟩, hv'0⟩ + -(k : ℤ) := by
          unfold dateToEpoch rawDateToEpoch
          dsimp only [d1]
          omega
        have htarget : addDaysDate d1 (-(k' : ℤ)) =
            addDaysDate ⟨⟨y, m, day⟩, hv'0⟩ (-(k : ℤ)) := by
          unfold addDaysDate
          rw [hEp_eq]
        rw [← hk'_eq] at h1
        rw [htarget] at hrec
        exact Relation.ReflTransGen.head h1 hrec
      · have hday_eq : day = 1 := by omega
        subst hday_eq
        set y' := y + (m - 1 + -1) / 12
        set m' := 1 + (m - 1 + -1) % 12
        have hdim'_pos := daysInMonth_pos y' m'
        have hmin1 : min (1 : ℤ) (daysInMonth y' m') = 1 := min_eq_left (by omega)
        have hprev : Step (.addMonths (.date ⟨y, m, 1⟩) (-1)) (.date ⟨y', m', 1⟩) := by
          have := Step.addMonths y m 1 (-1)
          simpa only [y', m', hmin1] using this
        have h1 : Step (.addDays (.date ⟨y, m, 1⟩) (-(k : ℤ)))
            (.addDays (.date ⟨y', m', 1⟩) (-(k : ℤ) + daysInMonth y' m')) :=
          .addDaysUnder2 y m (-(k : ℤ)) y' m' hunder hprev
        have hv' : ValidDate ⟨y', m', 1⟩ := by
          have := validDate_addMonthsRaw hv'0 (-1)
          simpa only [addMonthsRaw, y', m', hmin1] using this
        set d1 : Date := ⟨⟨y', m', 1⟩, hv'⟩
        have hpm := rawDateToEpoch_prevMonth_day1 y hv.1 hv.2.1
        dsimp only [addMonthsRaw] at hpm
        simp only [show y + (m - 1 + -1) / 12 = y' from rfl,
          show 1 + (m - 1 + -1) % 12 = m' from rfl, hmin1] at hpm
        by_cases hnonneg : 0 ≤ -(k : ℤ) + daysInMonth y' m'
        · set j : ℕ := (-(k : ℤ) + daysInMonth y' m').toNat
          have hj_eq : (j : ℤ) = -(k : ℤ) + daysInMonth y' m' := by omega
          have hrec := multiStep_addDays_nonneg j d1
          have htarget : addDaysDate d1 j = addDaysDate ⟨⟨y, m, 1⟩, hv'0⟩ (-(k : ℤ)) := by
            unfold addDaysDate dateToEpoch
            dsimp only [d1]
            congr 1
            omega
          rw [← hj_eq] at h1
          rw [htarget] at hrec
          exact Relation.ReflTransGen.head h1 hrec
        · set k' : ℕ := (-(-(k : ℤ) + daysInMonth y' m')).toNat
          have hk'_eq : -(k' : ℤ) = -(k : ℤ) + daysInMonth y' m' := by omega
          have hk'_lt : k' < k := by
            have := daysInMonth_ge_28 y' m'
            omega
          have hrec := ih k' hk'_lt d1
          have htarget : addDaysDate d1 (-(k' : ℤ)) =
              addDaysDate ⟨⟨y, m, 1⟩, hv'0⟩ (-(k : ℤ)) := by
            unfold addDaysDate dateToEpoch
            dsimp only [d1]
            congr 1
            omega
          rw [← hk'_eq] at h1
          rw [htarget] at hrec
          exact Relation.ReflTransGen.head h1 hrec

theorem multiStep_addDays (d : Date) (n : ℤ) :
    MultiStep (.addDays (.date d.toRaw) n) (.date (addDaysDate d n).toRaw) := by
  by_cases hn : 0 ≤ n
  · set k : ℕ := n.toNat
    have hk : (k : ℤ) = n := by omega
    rw [← hk]
    exact multiStep_addDays_nonneg k d
  · set k : ℕ := (-n).toNat
    have hk : -(k : ℤ) = n := by omega
    rw [← hk]
    exact multiStep_addDays_neg k d

theorem multiStep_addPeriod (d : Date) (p : Period) :
    MultiStep (.addPeriod d.toRaw p) (.date (addPeriod d p).toRaw) := by
  have h1 : Step (.addPeriod d.toRaw p)
      (.addDays (.addMonths (.date d.toRaw) (12 * p.years + p.months)) p.days) :=
    .addPeriod d.toRaw p
  have h2 : Step (.addMonths (.date d.toRaw) (12 * p.years + p.months))
      (.date (addMonthsDate d (12 * p.years + p.months)).toRaw) := by
    rcases d with ⟨⟨y, m, day⟩, hv⟩
    exact .addMonths y m day (12 * p.years + p.months)
  have h2' := Step.addCompDays p.days h2
  have h3 := multiStep_addDays (addMonthsDate d (12 * p.years + p.months)) p.days
  exact Relation.ReflTransGen.head h1 (Relation.ReflTransGen.head h2' h3)

/-- **Theorem 1 (Normalization and Well-Formedness)** (`thm:normalization`, `main.tex:432-435`):
For any valid date `D ∈ 𝒟` and any period `P ∈ 𝒫`, there exists a unique valid date `D' ∈ 𝒟`
such that `D +_𝒫 P →* D'`. -/
theorem normalization_and_well_formedness (d : Date) (p : Period) :
    ∃! d' : Date, MultiStep (.addPeriod d.toRaw p) (.date d'.toRaw) := by
  refine ⟨addPeriod d p, multiStep_addPeriod d p, ?_⟩
  intro d' hd'
  exact Date.ext (multiStep_date_unique hd' (multiStep_addPeriod d p))

theorem multiStep_addPeriod_iff (d d' : Date) (p : Period) :
    MultiStep (.addPeriod d.toRaw p) (.date d'.toRaw) ↔ d' = addPeriod d p := by
  constructor
  · intro h
    exact Date.ext (multiStep_date_unique h (multiStep_addPeriod d p))
  · rintro rfl
    exact multiStep_addPeriod d p

/-! ## Properties 1–3: Monotonicity, Non-Commutativity, Non-Associativity -/

theorem addMonthsDate_mono {d₁ d₂ : Date} (h : d₁ ≤ d₂) (n : ℤ) :
    addMonthsDate d₁ n ≤ addMonthsDate d₂ n := by
  rw [Date.le_iff] at h ⊢
  unfold Date.year Date.month Date.day at h ⊢
  unfold addMonthsDate addMonthsRaw
  dsimp only
  have hv₁ := d₁.valid
  have hv₂ := d₂.valid
  unfold ValidDate at hv₁ hv₂
  set t₁ := 12 * d₁.toRaw.year + (d₁.toRaw.month - 1)
  set t₂ := 12 * d₂.toRaw.year + (d₂.toRaw.month - 1)
  have ht_le : t₁ ≤ t₂ := by omega
  have hq₁ : 12 * (d₁.toRaw.year + (d₁.toRaw.month - 1 + n) / 12) +
      (d₁.toRaw.month - 1 + n) % 12 = t₁ + n := by omega
  have hq₂ : 12 * (d₂.toRaw.year + (d₂.toRaw.month - 1 + n) / 12) +
      (d₂.toRaw.month - 1 + n) % 12 = t₂ + n := by omega
  by_cases hteq : t₁ = t₂
  · have hy_eq : d₁.toRaw.year = d₂.toRaw.year := by omega
    have hm_eq : d₁.toRaw.month = d₂.toRaw.month := by omega
    have hd_le : d₁.toRaw.day ≤ d₂.toRaw.day := by omega
    rw [hy_eq, hm_eq]
    exact Or.inr (Or.inr ⟨rfl, rfl, min_le_min_right _ hd_le⟩)
  · have htlt : t₁ < t₂ := by omega
    have hmod₁0 : 0 ≤ (d₁.toRaw.month - 1 + n) % 12 := Int.emod_nonneg _ (by omega)
    have hmod₁12 : (d₁.toRaw.month - 1 + n) % 12 < 12 := Int.emod_lt_of_pos _ (by omega)
    have hmod₂0 : 0 ≤ (d₂.toRaw.month - 1 + n) % 12 := Int.emod_nonneg _ (by omega)
    have hmod₂12 : (d₂.toRaw.month - 1 + n) % 12 < 12 := Int.emod_lt_of_pos _ (by omega)
    omega

theorem addDaysDate_mono {d₁ d₂ : Date} (h : d₁ ≤ d₂) (n : ℤ) :
    addDaysDate d₁ n ≤ addDaysDate d₂ n := by
  unfold addDaysDate
  rw [← dateToEpoch_le_iff, dateToEpoch_epochToDate, dateToEpoch_epochToDate]
  have := (dateToEpoch_le_iff d₁ d₂).mpr h
  omega

/-- **Property 1 (Monotonicity)** (`main.tex:438-440`):
For any two dates `D₁, D₂ ∈ 𝒟` and any period `P ∈ 𝒫`, `D₁ ≤ D₂ → (D₁ +_𝒫 P) ≤ (D₂ +_𝒫 P)`. -/
theorem addPeriod_mono {d₁ d₂ : Date} (h : d₁ ≤ d₂) (p : Period) :
    addPeriod d₁ p ≤ addPeriod d₂ p :=
  addDaysDate_mono (addMonthsDate_mono h (12 * p.years + p.months)) p.days

theorem addPeriod_eq_of_epoch (d d' : Date) (p : Period)
    (h : dateToEpoch (addMonthsDate d (12 * p.years + p.months)) + p.days = dateToEpoch d') :
    addPeriod d p = d' := by
  rw [show addPeriod d p =
      epochToDate (dateToEpoch (addMonthsDate d (12 * p.years + p.months)) + p.days) from rfl,
    h, epochToDate_dateToEpoch]

/-- Remark at `main.tex:442`: monotonicity is not strict (witnessed by
`|2020, 1, 30| < |2020, 1, 31|` and `⟨0, 1, 0⟩`). -/
theorem addPeriod_not_strictMono :
    ¬ (∀ (d₁ d₂ : Date) (p : Period), d₁ < d₂ → addPeriod d₁ p < addPeriod d₂ p) := by
  intro h
  have h1 := addPeriod_eq_of_epoch ⟨⟨2020, 1, 30⟩, by decide⟩ ⟨⟨2020, 2, 29⟩, by decide⟩
    ⟨0, 1, 0⟩ (by decide)
  have h2 := addPeriod_eq_of_epoch ⟨⟨2020, 1, 31⟩, by decide⟩ ⟨⟨2020, 2, 29⟩, by decide⟩
    ⟨0, 1, 0⟩ (by decide)
  have hres := h ⟨⟨2020, 1, 30⟩, by decide⟩ ⟨⟨2020, 1, 31⟩, by decide⟩ ⟨0, 1, 0⟩ (by decide)
  rw [h1, h2] at hres
  exact lt_irrefl _ hres

/-- **Property 2 (Non-commutativity)** (`main.tex:444-446`):
It is not the case that for all dates `D ∈ 𝒟` and periods `P₁, P₂ ∈ 𝒫`,
`(D +_𝒫 P₁) +_𝒫 P₂ = (D +_𝒫 P₂) +_𝒫 P₁`.
Witnessed by `D = |2020, 1, 30|`, `P₁ = ⟨0, 1, 0⟩`, `P₂ = ⟨0, 0, 1⟩` (`main.tex:448`). -/
theorem addPeriod_not_comm :
    ¬ (∀ (d : Date) (p₁ p₂ : Period),
      addPeriod (addPeriod d p₁) p₂ = addPeriod (addPeriod d p₂) p₁) := by
  intro h
  have h1 := addPeriod_eq_of_epoch ⟨⟨2020, 1, 30⟩, by decide⟩ ⟨⟨2020, 2, 29⟩, by decide⟩
    ⟨0, 1, 0⟩ (by decide)
  have h2 := addPeriod_eq_of_epoch ⟨⟨2020, 2, 29⟩, by decide⟩ ⟨⟨2020, 3, 1⟩, by decide⟩
    ⟨0, 0, 1⟩ (by decide)
  have h3 := addPeriod_eq_of_epoch ⟨⟨2020, 1, 30⟩, by decide⟩ ⟨⟨2020, 1, 31⟩, by decide⟩
    ⟨0, 0, 1⟩ (by decide)
  have h4 := addPeriod_eq_of_epoch ⟨⟨2020, 1, 31⟩, by decide⟩ ⟨⟨2020, 2, 29⟩, by decide⟩
    ⟨0, 1, 0⟩ (by decide)
  have hres := h ⟨⟨2020, 1, 30⟩, by decide⟩ ⟨0, 1, 0⟩ ⟨0, 0, 1⟩
  rw [h1, h2, h3, h4] at hres
  exact (by decide : (⟨⟨2020, 3, 1⟩, by decide⟩ : Date) ≠ ⟨⟨2020, 2, 29⟩, by decide⟩) hres

/-- **Property 3 (Non-associativity)** (`main.tex:450-452`):
It is not the case that for all dates `D ∈ 𝒟` and periods `P₁, P₂ ∈ 𝒫`,
`(D +_𝒫 P₁) +_𝒫 P₂ = D +_𝒫 (P₁ + P₂)`.
Witnessed by `D = |2020, 2, 29|`, `P₁ = ⟨1, 0, 0⟩`, `P₂ = ⟨0, 1, 0⟩` (`main.tex:455`). -/
theorem addPeriod_not_assoc :
    ¬ (∀ (d : Date) (p₁ p₂ : Period),
      addPeriod (addPeriod d p₁) p₂ = addPeriod d (p₁ + p₂)) := by
  intro h
  have h1 := addPeriod_eq_of_epoch ⟨⟨2020, 2, 29⟩, by decide⟩ ⟨⟨2021, 2, 28⟩, by decide⟩
    ⟨1, 0, 0⟩ (by decide)
  have h2 := addPeriod_eq_of_epoch ⟨⟨2021, 2, 28⟩, by decide⟩ ⟨⟨2021, 3, 28⟩, by decide⟩
    ⟨0, 1, 0⟩ (by decide)
  have h3 := addPeriod_eq_of_epoch ⟨⟨2020, 2, 29⟩, by decide⟩ ⟨⟨2021, 3, 29⟩, by decide⟩
    (⟨1, 0, 0⟩ + ⟨0, 1, 0⟩) (by decide)
  have hres := h ⟨⟨2020, 2, 29⟩, by decide⟩ ⟨1, 0, 0⟩ ⟨0, 1, 0⟩
  rw [h1, h2, h3] at hres
  exact (by decide : (⟨⟨2021, 3, 28⟩, by decide⟩ : Date) ≠ ⟨⟨2021, 3, 29⟩, by decide⟩) hres

/-- **Property 4 (Non-invertibility)** (PLDI 2026 / v2 revision):
It is not the case that for all dates `D ∈ 𝒟` and periods `P ∈ 𝒫`, `(D +_𝒫 P) +_𝒫 (-P) = D`.
Witnessed by `D = |2020, 1, 31|` and `P = ⟨0, 1, 0⟩`, where
`(|2020, 1, 31| +_𝒫 ⟨0, 1, 0⟩) +_𝒫 ⟨0, -1, 0⟩ = |2020, 1, 29| ≠ |2020, 1, 31|`. -/
theorem addPeriod_not_invertible :
    ¬ (∀ (d : Date) (p : Period), addPeriod (addPeriod d p) (-p) = d) := by
  intro h
  have h1 := addPeriod_eq_of_epoch ⟨⟨2020, 1, 31⟩, by decide⟩ ⟨⟨2020, 2, 29⟩, by decide⟩
    ⟨0, 1, 0⟩ (by decide)
  have h2 := addPeriod_eq_of_epoch ⟨⟨2020, 2, 29⟩, by decide⟩ ⟨⟨2020, 1, 29⟩, by decide⟩
    (-⟨0, 1, 0⟩) (by decide)
  have hres := h ⟨⟨2020, 1, 31⟩, by decide⟩ ⟨0, 1, 0⟩
  rw [h1, h2] at hres
  exact (by decide : (⟨⟨2020, 1, 29⟩, by decide⟩ : Date) ≠ ⟨⟨2020, 1, 31⟩, by decide⟩) hres

/-- Adding a fixed period `P` is not injective on dates (alternative form of non-invertibility):
witnessed by `P = ⟨0, 1, 0⟩`, `D₁ = |2020, 1, 30|`, `D₂ = |2020, 1, 31|`. -/
theorem addPeriod_not_injective :
    ¬ (∀ (p : Period) (d₁ d₂ : Date), addPeriod d₁ p = addPeriod d₂ p → d₁ = d₂) := by
  intro h
  have h1 := addPeriod_eq_of_epoch ⟨⟨2020, 1, 30⟩, by decide⟩ ⟨⟨2020, 2, 29⟩, by decide⟩
    ⟨0, 1, 0⟩ (by decide)
  have h2 := addPeriod_eq_of_epoch ⟨⟨2020, 1, 31⟩, by decide⟩ ⟨⟨2020, 2, 29⟩, by decide⟩
    ⟨0, 1, 0⟩ (by decide)
  exact (by decide : (⟨⟨2020, 1, 30⟩, by decide⟩ : Date) ≠ ⟨⟨2020, 1, 31⟩, by decide⟩)
    (h ⟨0, 1, 0⟩ _ _ (h1.trans h2.symm))

/-! ## One-Day Stepping Equivalence for the Naive Encoding -/

/-- Single forward calendar-day step used by the Naive encoding (`main.tex:580`). -/
@[expose] def stepNextRaw (r : RawDate) : RawDate :=
  if daysInMonth r.year r.month < r.day + 1 then
    if r.month = 12 then ⟨r.year + 1, 1, 1⟩ else ⟨r.year, r.month + 1, 1⟩
  else
    ⟨r.year, r.month, r.day + 1⟩

/-- Single backward calendar-day step used by the Naive encoding (`main.tex:583`). -/
@[expose] def stepPrevRaw (r : RawDate) : RawDate :=
  if 1 < r.day then
    ⟨r.year, r.month, r.day - 1⟩
  else if r.month = 1 then
    ⟨r.year - 1, 12, 31⟩
  else
    ⟨r.year, r.month - 1, daysInMonth r.year (r.month - 1)⟩

theorem validDate_stepNextRaw {r : RawDate} (hr : ValidDate r) : ValidDate (stepNextRaw r) := by
  unfold ValidDate at hr ⊢
  unfold stepNextRaw
  split_ifs with h1 h2
  · dsimp only
    refine ⟨by omega, by omega, by omega, ?_⟩
    simp [daysInMonth]
  · dsimp only
    refine ⟨by omega, by omega, by omega, ?_⟩
    have := daysInMonth_pos r.year (r.month + 1)
    omega
  · dsimp only
    exact ⟨hr.1, hr.2.1, by omega, by omega⟩

theorem rawDateToEpoch_stepNextRaw {r : RawDate} (hr : ValidDate r) :
    rawDateToEpoch (stepNextRaw r) = rawDateToEpoch r + 1 := by
  unfold ValidDate at hr
  unfold stepNextRaw
  split_ifs with h1 h2
  · have hd : r.day = daysInMonth r.year r.month := by omega
    have hnm := rawDateToEpoch_nextMonth_day1 r.year hr.1 hr.2.1
    dsimp only [addMonthsRaw] at hnm
    have h12 : r.month = 12 := h2
    rw [h12] at hnm hd
    have h12a : r.year + (12 - 1 + 1) / 12 = r.year + 1 := by omega
    norm_num at hnm
    have hmin : min (1 : ℤ) (daysInMonth (r.year + 1) 1) = 1 := by simp [daysInMonth]
    rw [hmin] at hnm
    have hsame : rawDateToEpoch r =
        rawDateToEpoch ⟨r.year, 12, 1⟩ + (r.day - 1) := by
      unfold rawDateToEpoch; rw [h12]; dsimp only; omega
    omega
  · have hd : r.day = daysInMonth r.year r.month := by omega
    have hnm := rawDateToEpoch_nextMonth_day1 r.year hr.1 hr.2.1
    dsimp only [addMonthsRaw] at hnm
    have hya : r.year + (r.month - 1 + 1) / 12 = r.year := by omega
    have hma : 1 + (r.month - 1 + 1) % 12 = r.month + 1 := by omega
    have hmin : min (1 : ℤ) (daysInMonth r.year (r.month + 1)) = 1 :=
      min_eq_left (by have := daysInMonth_pos r.year (r.month + 1); omega)
    rw [hya, hma, hmin] at hnm
    have hsame : rawDateToEpoch r = rawDateToEpoch ⟨r.year, r.month, 1⟩ + (r.day - 1) := by
      unfold rawDateToEpoch; dsimp only; omega
    omega
  · unfold rawDateToEpoch; dsimp only; omega

theorem validDate_stepPrevRaw {r : RawDate} (hr : ValidDate r) : ValidDate (stepPrevRaw r) := by
  unfold ValidDate at hr ⊢
  unfold stepPrevRaw
  split_ifs with h1 h2
  · dsimp only
    exact ⟨hr.1, hr.2.1, by omega, by omega⟩
  · dsimp only
    refine ⟨by omega, by omega, by omega, ?_⟩
    simp [daysInMonth]
  · dsimp only
    have := daysInMonth_pos r.year (r.month - 1)
    exact ⟨by omega, by omega, by omega, le_rfl⟩

theorem rawDateToEpoch_stepPrevRaw {r : RawDate} (hr : ValidDate r) :
    rawDateToEpoch (stepPrevRaw r) = rawDateToEpoch r - 1 := by
  unfold ValidDate at hr
  unfold stepPrevRaw
  split_ifs with h1 h2
  · unfold rawDateToEpoch; dsimp only; omega
  · have hd : r.day = 1 := by omega
    have hpm := rawDateToEpoch_prevMonth_day1 r.year hr.1 hr.2.1
    dsimp only [addMonthsRaw] at hpm
    rw [h2] at hpm
    have h1a : r.year + (1 - 1 + -1) / 12 = r.year - 1 := by omega
    have h1b : 1 + (1 - 1 + -1) % 12 = 12 := by omega
    have hmin : min (1 : ℤ) (daysInMonth (r.year - 1) 12) = 1 := by simp [daysInMonth]
    rw [h1a, h1b, hmin] at hpm
    have hdim12 : daysInMonth (r.year - 1) 12 = 31 := by simp [daysInMonth]
    rw [hdim12] at hpm
    have hsame1 : rawDateToEpoch r = rawDateToEpoch ⟨r.year, 1, 1⟩ := by
      unfold rawDateToEpoch; dsimp only; rw [h2, hd]
    have hsame2 : rawDateToEpoch ⟨r.year - 1, 12, 31⟩ =
        rawDateToEpoch ⟨r.year - 1, 12, 1⟩ + 30 := by
      unfold rawDateToEpoch; dsimp only; omega
    omega
  · have hd : r.day = 1 := by omega
    have hpm := rawDateToEpoch_prevMonth_day1 r.year hr.1 hr.2.1
    dsimp only [addMonthsRaw] at hpm
    have hya : r.year + (r.month - 1 + -1) / 12 = r.year := by omega
    have hma : 1 + (r.month - 1 + -1) % 12 = r.month - 1 := by omega
    have hmin : min (1 : ℤ) (daysInMonth r.year (r.month - 1)) = 1 :=
      min_eq_left (by have := daysInMonth_pos r.year (r.month - 1); omega)
    rw [hya, hma, hmin] at hpm
    have hsame1 : rawDateToEpoch r = rawDateToEpoch ⟨r.year, r.month, 1⟩ := by
      unfold rawDateToEpoch; dsimp only; rw [hd]
    have hsame2 : rawDateToEpoch ⟨r.year, r.month - 1, daysInMonth r.year (r.month - 1)⟩ =
        rawDateToEpoch ⟨r.year, r.month - 1, 1⟩ + (daysInMonth r.year (r.month - 1) - 1) := by
      unfold rawDateToEpoch; dsimp only; omega
    omega

/-- Iterated one-day stepping `naiveAddDaysRaw r n` matching Section 4.1 (`main.tex:580-583`). -/
@[expose] def naiveAddDaysRaw (r : RawDate) (n : ℤ) : RawDate :=
  if 0 ≤ n then stepNextRaw^[n.toNat] r else stepPrevRaw^[(-n).toNat] r

private lemma iter_stepNextRaw (k : ℕ) (r : RawDate) (hr : ValidDate r) :
    ValidDate (stepNextRaw^[k] r) ∧ rawDateToEpoch (stepNextRaw^[k] r) = rawDateToEpoch r + k := by
  induction k generalizing r with
  | zero => exact ⟨hr, by simp⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨hv, he⟩ := ih (stepNextRaw r) (validDate_stepNextRaw hr)
    refine ⟨hv, ?_⟩
    rw [he, rawDateToEpoch_stepNextRaw hr]
    omega

private lemma iter_stepPrevRaw (k : ℕ) (r : RawDate) (hr : ValidDate r) :
    ValidDate (stepPrevRaw^[k] r) ∧ rawDateToEpoch (stepPrevRaw^[k] r) = rawDateToEpoch r - k := by
  induction k generalizing r with
  | zero => exact ⟨hr, by simp⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨hv, he⟩ := ih (stepPrevRaw r) (validDate_stepPrevRaw hr)
    refine ⟨hv, ?_⟩
    rw [he, rawDateToEpoch_stepPrevRaw hr]
    omega

/-- Naive iterated one-day addition agrees identically with `addDaysDate` (and hence with the
Figure 3 small-step semantics). -/
theorem naiveAddDaysRaw_eq_addDaysDate (d : Date) (n : ℤ) :
    naiveAddDaysRaw d.toRaw n = (addDaysDate d n).toRaw := by
  unfold naiveAddDaysRaw
  split_ifs with hn
  · obtain ⟨hv, he⟩ := iter_stepNextRaw n.toNat d.toRaw d.valid
    have he' : rawDateToEpoch (stepNextRaw^[n.toNat] d.toRaw) = dateToEpoch d + n := by
      unfold dateToEpoch; omega
    have hEq := epochToDate_dateToEpoch ⟨stepNextRaw^[n.toNat] d.toRaw, hv⟩
    unfold dateToEpoch at hEq
    rw [he'] at hEq
    exact (congrArg Date.toRaw hEq).symm
  · obtain ⟨hv, he⟩ := iter_stepPrevRaw (-n).toNat d.toRaw d.valid
    have he' : rawDateToEpoch (stepPrevRaw^[(-n).toNat] d.toRaw) = dateToEpoch d + n := by
      unfold dateToEpoch; omega
    have hEq := epochToDate_dateToEpoch ⟨stepPrevRaw^[(-n).toNat] d.toRaw, hv⟩
    unfold dateToEpoch at hEq
    rw [he'] at hEq
    exact (congrArg Date.toRaw hEq).symm

/-! ## Semantic API Lemmas -/

@[simp] theorem Date.year_eq (d : Date) : d.year = d.toRaw.year := rfl
@[simp] theorem Date.month_eq (d : Date) : d.month = d.toRaw.month := rfl
@[simp] theorem Date.day_eq (d : Date) : d.day = d.toRaw.day := rfl

theorem validDate_iff (r : RawDate) :
    ValidDate r ↔ 1 ≤ r.month ∧ r.month ≤ 12 ∧ 1 ≤ r.day ∧ r.day ≤ daysInMonth r.year r.month := by
  cases r; exact Iff.rfl

theorem isLeapYear_eq_decide (y : ℤ) :
    isLeapYear y = decide (y % 4 = 0 ∧ (y % 100 ≠ 0 ∨ y % 400 = 0)) := rfl

theorem daysInMonth_eq_ite (y m : ℤ) :
    daysInMonth y m =
      if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30
      else if m = 2 then if isLeapYear y then 29 else 28 else 31 := rfl

theorem dateToEpoch_eq_rawDateToEpoch (d : Date) : dateToEpoch d = rawDateToEpoch d.toRaw := rfl
theorem epochToDate_toRaw (z : ℤ) : (epochToDate z).toRaw = epochToRawDate z := rfl

theorem rawDateToEpoch_formula (r : RawDate) :
    rawDateToEpoch r =
      let y' := (if r.month ≤ 2 then r.year - 1 else r.year) - 2000
      let m' := if r.month ≤ 2 then r.month + 9 else r.month - 3
      365 * y' + y' / 4 - y' / 100 + y' / 400 + (153 * m' + 2) / 5 + (r.day - 1) := rfl

theorem epochToRawDate_formula (z : ℤ) :
    epochToRawDate z =
      let era := z / 146097
      let doe := z % 146097
      let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
      let y' := yoe + 400 * era
      let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
      let mp := (5 * doy + 2) / 153
      let d := doy - (153 * mp + 2) / 5 + 1
      let m := if mp < 10 then mp + 3 else mp - 9
      let y := y' + 2000 + if m ≤ 2 then 1 else 0
      ⟨y, m, d⟩ := rfl

@[simp] theorem addMonthsRaw_year (r : RawDate) (n : ℤ) :
    (addMonthsRaw r n).year = r.year + (r.month - 1 + n) / 12 := rfl
@[simp] theorem addMonthsRaw_month (r : RawDate) (n : ℤ) :
    (addMonthsRaw r n).month = 1 + (r.month - 1 + n) % 12 := rfl
@[simp] theorem addMonthsRaw_day (r : RawDate) (n : ℤ) :
    (addMonthsRaw r n).day =
      min r.day (daysInMonth (r.year + (r.month - 1 + n) / 12) (1 + (r.month - 1 + n) % 12)) := rfl

theorem addMonthsDate_toRaw (d : Date) (n : ℤ) :
    (addMonthsDate d n).toRaw = addMonthsRaw d.toRaw n := rfl

theorem addMonthsDate_zero (d : Date) : addMonthsDate d 0 = d := by
  apply Date.ext
  have hv := d.valid; unfold ValidDate at hv
  ext <;> dsimp only [addMonthsDate_toRaw, addMonthsRaw_year, addMonthsRaw_month, addMonthsRaw_day]
  · omega
  · omega
  · have h1 : d.toRaw.year + (d.toRaw.month - 1 + 0) / 12 = d.toRaw.year := by omega
    have h2 : 1 + (d.toRaw.month - 1 + 0) % 12 = d.toRaw.month := by omega
    rw [h1, h2]; exact min_eq_left hv.2.2.2

theorem addDaysDate_eq_epochToDate (d : Date) (n : ℤ) :
    addDaysDate d n = epochToDate (dateToEpoch d + n) := rfl
theorem addDaysDate_zero (d : Date) : addDaysDate d 0 = d := by
  rw [addDaysDate_eq_epochToDate d 0, add_zero, epochToDate_dateToEpoch d]
theorem addPeriod_eq_addDaysDate (d : Date) (p : Period) :
    addPeriod d p = addDaysDate (addMonthsDate d (12 * p.years + p.months)) p.days := rfl
theorem dateToEpoch_addPeriod (d : Date) (p : Period) :
    dateToEpoch (addPeriod d p) =
      dateToEpoch (addMonthsDate d (12 * p.years + p.months)) + p.days :=
  dateToEpoch_epochToDate (dateToEpoch (addMonthsDate d (12 * p.years + p.months)) + p.days)
theorem addPeriod_days_zero (d : Date) {p : Period} (hd : p.days = 0) :
    addPeriod d p = addMonthsDate d (12 * p.years + p.months) := by
  rw [addPeriod_eq_addDaysDate d p, hd, addDaysDate_zero]
theorem addPeriod_of_years_months_zero (d : Date) {p : Period} (hy : p.years = 0)
    (hm : p.months = 0) : addPeriod d p = addDaysDate d p.days := by
  rw [addPeriod_eq_addDaysDate d p, hy, hm, mul_zero, add_zero, addMonthsDate_zero d]
theorem stepNextRaw_eq_ite (r : RawDate) :
    stepNextRaw r =
      if daysInMonth r.year r.month < r.day + 1 then
        if r.month = 12 then ⟨r.year + 1, 1, 1⟩ else ⟨r.year, r.month + 1, 1⟩
      else ⟨r.year, r.month, r.day + 1⟩ := rfl
theorem stepPrevRaw_eq_ite (r : RawDate) :
    stepPrevRaw r =
      if 1 < r.day then ⟨r.year, r.month, r.day - 1⟩
      else if r.month = 1 then ⟨r.year - 1, 12, 31⟩
      else ⟨r.year, r.month - 1, daysInMonth r.year (r.month - 1)⟩ := rfl
theorem naiveAddDaysRaw_nonneg {r : RawDate} {n : ℤ} (hn : 0 ≤ n) :
    naiveAddDaysRaw r n = stepNextRaw^[n.toNat] r := by unfold naiveAddDaysRaw; simp [hn]
theorem naiveAddDaysRaw_neg {r : RawDate} {n : ℤ} (hn : ¬ 0 ≤ n) :
    naiveAddDaysRaw r n = stepPrevRaw^[(-n).toNat] r := by unfold naiveAddDaysRaw; simp [hn]

end Papers.arxiv_2605_25180
