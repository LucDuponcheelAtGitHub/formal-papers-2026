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

public import Papers.arxiv_2605_25180.QF_LIA
public import Papers.arxiv_2605_25180.Syntax
import Mathlib.Tactic.Linarith

/-!
# SMT Encodings of DateSAT# into `𝒯_LIA`

This module formalizes the encoding mappings `ℳ_ε : Φ_{𝒯_Date} → Φ_{𝒯_LIA}` from Section 4 of
*DateSAT: A Framework for Solving Date and Period Constraints* (`arXiv:2605.25180v1`,
`main.tex:556-666`):

* Section 4.1 (`sec:naive`, `main.tex:569-589`): **Naive** encoding (`encodeNaive`) using
  `(y, m, d)` integer triples, `ValidDate` side constraints, month clamping, and `|n_d|` iterated
  one-day `ITE` transitions.
* Section 4.2 (`sec:epoch`, `main.tex:590-607`): **Epoch-based** encoding (`encodeEpoch`) using
  single integer day offsets `a_Δ` relative to `η = |2000, 3, 1|`.
* Section 4.3 (`main.tex:608-626`): **Hybrid** encodings (`encodeHybrid` / `Hybrid_init_ymd` and
  the PLDI 2026 / v2 variant `encodeHybridInitEpoch` / `Hybrid_init_epoch`) maintaining dual
  `((a_y, a_m, a_d), a_Δ, a_ymd, a_η)` representations with concrete encoder-level boolean flags
  and lazy `fixYmd`/`fixDelta` synchronization.
* Section 4.4 (`sec:alpha-beta`, `main.tex:627-638`): **Alpha-Beta** encoding (`encodeAlphaBeta`)
  using month/day-offset pairs `(a_{αΔ}, a_{βΔ})` with 0-indexed clamping
  `min(a_{βΔ}, dim(a''_{αΔ}) - 1)` and overflow conversion through epoch offsets.
* Section 4.5 (`sec:alpha-beta-table`, `main.tex:639-646`): precomputed 48-month cycle tables
  `dim48` and `dbm48` and their exactness domain analysis.
* Definition 7 (`main.tex:663-665`): `eval C E ε`, defined as evaluating the emitted `𝒯_LIA`
  formula `encode ε C` on the concrete assignment induced by `E`.
-/

public section

namespace Papers.arxiv_2605_25180

universe u v

/-! ## Alpha-Beta Mathematical Representation (`sec:alpha-beta`, `main.tex:627-638`) -/

/-- Convert a raw Gregorian date `|y, m, d|` to its Alpha-Beta pair `(α, β)` where `α` is months
since March 2000 and `β = d - 1` is the 0-indexed day offset (`main.tex:629`). -/
@[expose] def rawDateToAlphaBeta (r : RawDate) : ℤ × ℤ :=
  ((r.year - 2000) * 12 + (r.month - 3), r.day - 1)

/-- Convert a valid `Date` to its Alpha-Beta pair `(α, β)`. -/
@[expose] def dateToAlphaBeta (d : Date) : ℤ × ℤ :=
  rawDateToAlphaBeta d.toRaw

/-- Convert an Alpha-Beta pair `(α, β)` back to a raw Gregorian triple `|y, m, d|`. -/
@[expose] def alphaBetaToRawDate (α β : ℤ) : RawDate :=
  ⟨2000 + (α + 2) / 12, (α + 2) % 12 + 1, β + 1⟩

/-- Days in the month indexed by `α` months since March 2000 (`\mathit{dim}(a_{αΔ})`). -/
@[expose] def dimAlpha (α : ℤ) : ℤ :=
  daysInMonth (2000 + (α + 2) / 12) ((α + 2) % 12 + 1)

/-- Validity predicate for an Alpha-Beta pair `(α, β)`: `0 ≤ β < dimAlpha α` (`main.tex:634`). -/
@[expose] def ValidAlphaBeta (α β : ℤ) : Prop :=
  0 ≤ β ∧ β < dimAlpha α

instance instDecidableValidAlphaBeta (α β : ℤ) : Decidable (ValidAlphaBeta α β) :=
  inferInstanceAs (Decidable (0 ≤ β ∧ β < dimAlpha α))

/-- Convert an Alpha-Beta pair `(α, β)` (even with out-of-range `β`) to days since
`η = |2000, 3, 1|`. -/
@[expose] def alphaBetaToEpoch (α β : ℤ) : ℤ :=
  let y' := α / 12
  let m' := α % 12
  365 * y' + y' / 4 - y' / 100 + y' / 400 + (153 * m' + 2) / 5 + β

/-- Convert an epoch day offset `z` directly to its valid Alpha-Beta pair `(α, β)`. -/
@[expose] def epochToAlphaBeta (z : ℤ) : ℤ × ℤ :=
  let era := z / 146097
  let doe := z % 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let y' := yoe + 400 * era
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  (12 * y' + mp, doy - (153 * mp + 2) / 5)

theorem alphaBetaToRawDate_rawDateToAlphaBeta {r : RawDate} (hr : ValidDate r) :
    alphaBetaToRawDate (rawDateToAlphaBeta r).1 (rawDateToAlphaBeta r).2 = r := by
  rw [validDate_iff] at hr
  unfold alphaBetaToRawDate rawDateToAlphaBeta
  dsimp only
  ext <;> dsimp only <;> omega

theorem rawDateToAlphaBeta_alphaBetaToRawDate (α β : ℤ) :
    rawDateToAlphaBeta (alphaBetaToRawDate α β) = (α, β) := by
  unfold rawDateToAlphaBeta alphaBetaToRawDate
  dsimp only
  ext <;> dsimp only <;> omega

theorem validDate_alphaBetaToRawDate_iff (α β : ℤ) :
    ValidDate (alphaBetaToRawDate α β) ↔ ValidAlphaBeta α β := by
  rw [validDate_iff]
  unfold ValidAlphaBeta alphaBetaToRawDate dimAlpha
  dsimp only
  have h0 : 0 ≤ (α + 2) % 12 := Int.emod_nonneg _ (by omega)
  have h1 : (α + 2) % 12 < 12 := Int.emod_lt_of_pos _ (by omega)
  omega

theorem validAlphaBeta_dateToAlphaBeta (d : Date) :
    ValidAlphaBeta (dateToAlphaBeta d).1 (dateToAlphaBeta d).2 := by
  rw [← validDate_alphaBetaToRawDate_iff]
  unfold dateToAlphaBeta
  rw [alphaBetaToRawDate_rawDateToAlphaBeta d.valid]
  exact d.valid

theorem alphaBetaToEpoch_rawDateToAlphaBeta {r : RawDate} (hr : ValidDate r) :
    alphaBetaToEpoch (rawDateToAlphaBeta r).1 (rawDateToAlphaBeta r).2 = rawDateToEpoch r := by
  rw [validDate_iff] at hr
  rw [rawDateToEpoch_formula]
  unfold alphaBetaToEpoch rawDateToAlphaBeta
  dsimp only
  set α := (r.year - 2000) * 12 + (r.month - 3)
  have hy' : α / 12 = (if r.month ≤ 2 then r.year - 1 else r.year) - 2000 := by
    split_ifs <;> omega
  have hm' : α % 12 = if r.month ≤ 2 then r.month + 9 else r.month - 3 := by
    split_ifs <;> omega
  rw [hy', hm']

theorem alphaBetaToEpoch_add (α β n : ℤ) :
    alphaBetaToEpoch α (β + n) = alphaBetaToEpoch α β + n := by
  unfold alphaBetaToEpoch
  dsimp only
  omega

theorem epochToAlphaBeta_eq_dateToAlphaBeta (z : ℤ) :
    epochToAlphaBeta z = dateToAlphaBeta (epochToDate z) := by
  have hback : rawDateToEpoch (epochToRawDate z) = z := dateToEpoch_epochToDate z
  rw [rawDateToEpoch_formula, epochToRawDate_formula] at hback
  unfold epochToAlphaBeta dateToAlphaBeta rawDateToAlphaBeta
  rw [epochToDate_toRaw, epochToRawDate_formula]
  dsimp only at hback ⊢
  set era := z / 146097
  set doe := z % 146097
  set yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  set doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  set mp := (5 * doy + 2) / 153
  have hdoe0 : 0 ≤ doe := Int.emod_nonneg z (by decide)
  have hdoe1 : doe < 146097 := Int.emod_lt_of_pos z (by decide)
  have hyoe0 : 0 ≤ yoe := by omega
  have hyoe1 : yoe < 400 := by omega
  have hdiv : (yoe + 400 * era) / 4 = yoe / 4 + 100 * era ∧
      (yoe + 400 * era) / 100 = yoe / 100 + 4 * era ∧
      (yoe + 400 * era) / 400 = era := by
    omega
  ext
  · dsimp only
    split_ifs at hback ⊢ <;> omega
  · dsimp only
    omega

theorem dateToAlphaBeta_lt_iff (a b : Date) :
    ((dateToAlphaBeta a).1 < (dateToAlphaBeta b).1 ∨
      ((dateToAlphaBeta a).1 = (dateToAlphaBeta b).1 ∧
        (dateToAlphaBeta a).2 < (dateToAlphaBeta b).2)) ↔ a < b := by
  rw [Date.lt_iff]
  unfold dateToAlphaBeta rawDateToAlphaBeta
  simp only [Date.year_eq, Date.month_eq, Date.day_eq]
  have hva := (validDate_iff a.toRaw).mp a.valid
  have hvb := (validDate_iff b.toRaw).mp b.valid
  omega

theorem dateToAlphaBeta_eq_iff (a b : Date) :
    ((dateToAlphaBeta a).1 = (dateToAlphaBeta b).1 ∧
      (dateToAlphaBeta a).2 = (dateToAlphaBeta b).2) ↔ a = b := by
  constructor
  · rintro ⟨h1, h2⟩
    have hpair : dateToAlphaBeta a = dateToAlphaBeta b := Prod.ext h1 h2
    have hraw := congrArg (fun p : ℤ × ℤ ↦ alphaBetaToRawDate p.1 p.2) hpair
    unfold dateToAlphaBeta at hraw
    rw [alphaBetaToRawDate_rawDateToAlphaBeta a.valid,
      alphaBetaToRawDate_rawDateToAlphaBeta b.valid] at hraw
    exact Date.ext hraw
  · intro h
    rw [h]
    exact ⟨rfl, rfl⟩

/-- Alpha-Beta functional period addition with the 0-indexed clamping `min(β, dim(α'') - 1)`
(`sec:alpha-beta`, `main.tex:633-634`). -/
@[expose] def alphaBetaAddPeriod (α β : ℤ) (p : Period) : ℤ × ℤ :=
  let α'' := α + (12 * p.years + p.months)
  let β'' := min β (dimAlpha α'' - 1)
  let β''' := β'' + p.days
  if 0 ≤ β''' ∧ β''' < dimAlpha α'' then (α'', β''')
  else epochToAlphaBeta (alphaBetaToEpoch α'' β''')

/-- Literal Section 4.4 prose formula (`main.tex:633`), which uses `min(β, dim(α''))` instead of
`min(β, dim(α'') - 1)`. Used to verify the counterexample documented in `README.md`. -/
@[expose] def alphaBetaAddPeriodLiteralProse (α β : ℤ) (p : Period) : ℤ × ℤ :=
  let α'' := α + (12 * p.years + p.months)
  let β'' := min β (dimAlpha α'')
  let β''' := β'' + p.days
  if 0 ≤ β''' ∧ β''' < dimAlpha α'' then (α'', β''')
  else epochToAlphaBeta (alphaBetaToEpoch α'' β''')

theorem alphaBetaAddPeriod_eq_dateToAlphaBeta (d : Date) (p : Period) :
    alphaBetaAddPeriod (dateToAlphaBeta d).1 (dateToAlphaBeta d).2 p =
      dateToAlphaBeta (addPeriod d p) := by
  rw [addPeriod_eq_addDaysDate, addDaysDate_eq_epochToDate]
  unfold alphaBetaAddPeriod
  dsimp only
  set nm := 12 * p.years + p.months
  set dm := addMonthsDate d nm
  have hdm_ab : dateToAlphaBeta dm =
      ((dateToAlphaBeta d).1 + nm, min (dateToAlphaBeta d).2 (dimAlpha ((dateToAlphaBeta d).1 +
        nm) - 1)) := by
    unfold dateToAlphaBeta dm rawDateToAlphaBeta dimAlpha
    rw [addMonthsDate_toRaw]
    have hv := (validDate_iff d.toRaw).mp d.valid
    dsimp only [addMonthsRaw_year, addMonthsRaw_month, addMonthsRaw_day]
    have hα : (d.toRaw.year - 2000) * 12 + (d.toRaw.month - 3) + nm + 2 =
        12 * (d.toRaw.year - 2000) + (d.toRaw.month - 1 + nm) := by omega
    have hy' : 2000 + ((d.toRaw.year - 2000) * 12 + (d.toRaw.month - 3) + nm + 2) / 12 =
        d.toRaw.year + (d.toRaw.month - 1 + nm) / 12 := by omega
    have hm' : ((d.toRaw.year - 2000) * 12 + (d.toRaw.month - 3) + nm + 2) % 12 + 1 =
        1 + (d.toRaw.month - 1 + nm) % 12 := by omega
    rw [hy', hm']
    ext
    · dsimp only; omega
    · dsimp only; omega
  have hα'' : (dateToAlphaBeta d).1 + nm = (dateToAlphaBeta dm).1 := by
    rw [hdm_ab]
  have hβ'' : min (dateToAlphaBeta d).2 (dimAlpha ((dateToAlphaBeta d).1 + nm) - 1) =
      (dateToAlphaBeta dm).2 := by
    rw [hdm_ab]
  rw [hβ'', hα'']
  have hep_dm : alphaBetaToEpoch (dateToAlphaBeta dm).1 (dateToAlphaBeta dm).2 =
      dateToEpoch dm :=
    alphaBetaToEpoch_rawDateToAlphaBeta dm.valid
  have hep_add : alphaBetaToEpoch (dateToAlphaBeta dm).1 ((dateToAlphaBeta dm).2 + p.days) =
      dateToEpoch dm + p.days := by
    rw [alphaBetaToEpoch_add, hep_dm]
  split_ifs with hvalid
  · have hvalid_raw : ValidDate (alphaBetaToRawDate (dateToAlphaBeta dm).1
        ((dateToAlphaBeta dm).2 + p.days)) :=
      (validDate_alphaBetaToRawDate_iff _ _).mpr hvalid
    set dRes : Date := ⟨alphaBetaToRawDate (dateToAlphaBeta dm).1
      ((dateToAlphaBeta dm).2 + p.days), hvalid_raw⟩
    have hdRes_ab : dateToAlphaBeta dRes =
        ((dateToAlphaBeta dm).1, (dateToAlphaBeta dm).2 + p.days) :=
      rawDateToAlphaBeta_alphaBetaToRawDate _ _
    have hdRes_ep : dateToEpoch dRes = dateToEpoch dm + p.days := by
      rw [dateToEpoch_eq_rawDateToEpoch]
      have := alphaBetaToEpoch_rawDateToAlphaBeta dRes.valid
      change alphaBetaToEpoch (dateToAlphaBeta dRes).1 (dateToAlphaBeta dRes).2 = _ at this
      rw [hdRes_ab] at this
      rw [← this, hep_add]
    have hEq : epochToDate (dateToEpoch dm + p.days) = dRes := by
      rw [← hdRes_ep, epochToDate_dateToEpoch]
    rw [hEq, hdRes_ab]
  · rw [hep_add, epochToAlphaBeta_eq_dateToAlphaBeta]

/-! ## `𝒯_LIA` Term-Level Building Blocks -/

/-- `𝒯_LIA` minimum of two integer terms via `ITE`. -/
@[expose] def minTerm {V B : Type*} (a b : LIATerm V B) : LIATerm V B :=
  .ite (.le a b) a b

theorem evalTerm_minTerm {V B : Type*} (σ : LIAEnv V B) (a b : LIATerm V B) :
    evalTerm σ (minTerm a b) = min (evalTerm σ a) (evalTerm σ b) := by
  unfold minTerm
  simp only [evalTerm_ite, evalFormula_le]
  by_cases h : evalTerm σ a ≤ evalTerm σ b
  · simp [h]
  · simp [h, min_eq_right (le_of_not_ge h)]

/-- `𝒯_LIA` leap-year formula (`main.tex:572`). -/
@[expose] def isLeapFormula {V B : Type*} (y : LIATerm V B) : LIAFormula V B :=
  .and (.eq (.emod y 4) (.const 0))
    (.or (.not (.eq (.emod y 100) (.const 0)))
      (.eq (.emod y 400) (.const 0)))

theorem evalFormula_isLeapFormula {V B : Type*} (σ : LIAEnv V B) (y : LIATerm V B) :
    evalFormula σ (isLeapFormula y) = isLeapYear (evalTerm σ y) := by
  unfold isLeapFormula
  rw [isLeapYear_eq_decide]
  apply Bool.eq_iff_iff.mpr
  simp only [evalFormula_and, evalFormula_or, evalFormula_not, evalFormula_eq,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not]
  simp only [evalTerm_emod, evalTerm_const, PNat.val_ofNat, Nat.cast_ofNat]

/-- `𝒯_LIA` days-in-month term `\mathit{dim}(y, m)` (`main.tex:572`). -/
@[expose] def dimTerm {V B : Type*} (y m : LIATerm V B) : LIATerm V B :=
  .ite (.or (.eq m (.const 4))
      (.or (.eq m (.const 6)) (.or (.eq m (.const 9)) (.eq m (.const 11)))))
    (.const 30)
    (.ite (.eq m (.const 2)) (.ite (isLeapFormula y) (.const 29) (.const 28)) (.const 31))

theorem evalTerm_dimTerm {V B : Type*} (σ : LIAEnv V B) (y m : LIATerm V B) :
    evalTerm σ (dimTerm y m) = daysInMonth (evalTerm σ y) (evalTerm σ m) := by
  unfold dimTerm
  rw [daysInMonth_eq_ite]
  simp only [evalTerm_ite, evalFormula_or, evalFormula_eq, evalFormula_isLeapFormula,
    Bool.or_eq_true, decide_eq_true_eq]
  simp only [evalTerm_const]
  exact if_congr Iff.rfl rfl (if_congr Iff.rfl rfl rfl)

/-- `𝒯_LIA` date-validity constraint `1 ≤ m ≤ 12 ∧ 1 ≤ d ≤ dim(y, m)` (`main.tex:572`). -/
@[expose] def validYMDFormula {V B : Type*} (y m d : LIATerm V B) : LIAFormula V B :=
  .and (.le (.const 1) m)
    (.and (.le m (.const 12))
      (.and (.le (.const 1) d) (.le d (dimTerm y m))))

theorem evalFormula_validYMDFormula {V B : Type*} (σ : LIAEnv V B) (y m d : LIATerm V B) :
    evalFormula σ (validYMDFormula y m d) =
      decide (ValidDate ⟨evalTerm σ y, evalTerm σ m, evalTerm σ d⟩) := by
  unfold validYMDFormula
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff, validDate_iff]
  simp only [evalFormula_and, evalFormula_le, Bool.and_eq_true, decide_eq_true_eq]
  simp only [evalTerm_const, evalTerm_dimTerm]

/-- Triple of `𝒯_LIA` terms representing `(y, m, d)`. -/
structure RawDateTerm (V : Type u) (B : Type v) where
  /-- Year term. -/
  y : LIATerm V B
  /-- Month term. -/
  m : LIATerm V B
  /-- Day term. -/
  d : LIATerm V B

/-- Evaluate a `RawDateTerm` to a `RawDate`. -/
@[expose] def evalRawDateTerm {V B : Type*} (σ : LIAEnv V B) (r : RawDateTerm V B) : RawDate :=
  ⟨evalTerm σ r.y, evalTerm σ r.m, evalTerm σ r.d⟩

/-- `𝒯_LIA` month addition matching `Add-Months` (`main.tex:579`). -/
@[expose] def addMonthsTerm {V B : Type*} (r : RawDateTerm V B) (n : ℤ) : RawDateTerm V B :=
  let shifted := LIATerm.add (.sub r.m (.const 1)) (.const n)
  let y' := LIATerm.add r.y (.ediv shifted 12)
  let m' := LIATerm.add (.const 1) (.emod shifted 12)
  ⟨y', m', minTerm r.d (dimTerm y' m')⟩

theorem evalRawDateTerm_addMonthsTerm {V B : Type*} (σ : LIAEnv V B) (r : RawDateTerm V B)
    (n : ℤ) :
    evalRawDateTerm σ (addMonthsTerm r n) = addMonthsRaw (evalRawDateTerm σ r) n := by
  unfold evalRawDateTerm addMonthsTerm
  ext <;> simp only [addMonthsRaw_year, addMonthsRaw_month, addMonthsRaw_day,
    evalTerm_add, evalTerm_sub, evalTerm_const, evalTerm_ediv, evalTerm_emod,
    evalTerm_minTerm, evalTerm_dimTerm, PNat.val_ofNat, Nat.cast_ofNat]

/-- Single forward day-step in `𝒯_LIA` (`main.tex:580`). -/
@[expose] def stepNextTerm {V B : Type*} (r : RawDateTerm V B) : RawDateTerm V B :=
  let over : LIAFormula V B := .lt (dimTerm r.y r.m) (.add r.d (.const 1))
  let isDec : LIAFormula V B := .eq r.m (.const 12)
  ⟨.ite over (.ite isDec (.add r.y (.const 1)) r.y) r.y,
   .ite over (.ite isDec (.const 1) (.add r.m (.const 1))) r.m,
   .ite over (.const 1) (.add r.d (.const 1))⟩

/-- Single backward day-step in `𝒯_LIA` (`main.tex:583`). -/
@[expose] def stepPrevTerm {V B : Type*} (r : RawDateTerm V B) : RawDateTerm V B :=
  let gt1 : LIAFormula V B := .lt (.const 1) r.d
  let isJan : LIAFormula V B := .eq r.m (.const 1)
  ⟨.ite gt1 r.y (.ite isJan (.sub r.y (.const 1)) r.y),
   .ite gt1 r.m (.ite isJan (.const 12) (.sub r.m (.const 1))),
   .ite gt1 (.sub r.d (.const 1))
     (.ite isJan (.const 31) (dimTerm r.y (.sub r.m (.const 1))))⟩

theorem evalRawDateTerm_stepNextTerm {V B : Type*} (σ : LIAEnv V B) (r : RawDateTerm V B) :
    evalRawDateTerm σ (stepNextTerm r) = stepNextRaw (evalRawDateTerm σ r) := by
  unfold evalRawDateTerm stepNextTerm
  rw [stepNextRaw_eq_ite]
  simp only [evalTerm_ite, evalFormula_lt, evalFormula_eq, decide_eq_true_eq]
  simp only [evalTerm_add, evalTerm_const, evalTerm_dimTerm]
  by_cases h1 : daysInMonth (evalTerm σ r.y) (evalTerm σ r.m) < evalTerm σ r.d + 1
  · simp only [h1, ↓reduceIte]
    by_cases h2 : evalTerm σ r.m = 12 <;> simp [h2]
  · simp [h1]

theorem evalRawDateTerm_stepPrevTerm {V B : Type*} (σ : LIAEnv V B) (r : RawDateTerm V B) :
    evalRawDateTerm σ (stepPrevTerm r) = stepPrevRaw (evalRawDateTerm σ r) := by
  unfold evalRawDateTerm stepPrevTerm
  rw [stepPrevRaw_eq_ite]
  simp only [evalTerm_ite, evalFormula_lt, evalFormula_eq, decide_eq_true_eq]
  simp only [evalTerm_sub, evalTerm_const, evalTerm_dimTerm]
  by_cases h1 : 1 < evalTerm σ r.d
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : evalTerm σ r.m = 1 <;> simp [h2]

/-- Iterated one-day stepping in `𝒯_LIA` for the Naive encoding (`main.tex:580-583`). -/
@[expose] def naiveAddDaysTerm {V B : Type*} (r : RawDateTerm V B) (n : ℤ) : RawDateTerm V B :=
  if 0 ≤ n then stepNextTerm^[n.toNat] r else stepPrevTerm^[(-n).toNat] r

theorem evalRawDateTerm_naiveAddDaysTerm {V B : Type*} (σ : LIAEnv V B) (r : RawDateTerm V B)
    (n : ℤ) :
    evalRawDateTerm σ (naiveAddDaysTerm r n) = naiveAddDaysRaw (evalRawDateTerm σ r) n := by
  unfold naiveAddDaysTerm
  split_ifs with hn
  · rw [naiveAddDaysRaw_nonneg hn]
    induction n.toNat generalizing r with
    | zero => rfl
    | succ k ih =>
      simp only [Function.iterate_succ_apply]
      rw [ih, evalRawDateTerm_stepNextTerm]
  · rw [naiveAddDaysRaw_neg hn]
    induction (-n).toNat generalizing r with
    | zero => rfl
    | succ k ih =>
      simp only [Function.iterate_succ_apply]
      rw [ih, evalRawDateTerm_stepPrevTerm]

/-- `𝒯_LIA` lexicographic date comparison (`<` or `=`) on `(y, m, d)` triples (`main.tex:588`). -/
@[expose] def cmpRawDateTerm {V B : Type*} (op : SharpCmpOp) (a b : RawDateTerm V B) :
    LIAFormula V B :=
  match op with
  | .lt =>
      .or (.lt a.y b.y)
        (.or (.and (.eq a.y b.y) (.lt a.m b.m))
          (.and (.eq a.y b.y) (.and (.eq a.m b.m) (.lt a.d b.d))))
  | .eq =>
      .and (.eq a.y b.y) (.and (.eq a.m b.m) (.eq a.d b.d))

theorem evalFormula_cmpRawDateTerm {V B : Type*} (σ : LIAEnv V B) (op : SharpCmpOp)
    (a b : RawDateTerm V B) (da db : Date)
    (ha : evalRawDateTerm σ a = da.toRaw) (hb : evalRawDateTerm σ b = db.toRaw) :
    evalFormula σ (cmpRawDateTerm op a b) = op.eval da db := by
  unfold evalRawDateTerm at ha hb
  have hy1 : evalTerm σ a.y = da.year := congrArg RawDate.year ha
  have hm1 : evalTerm σ a.m = da.month := congrArg RawDate.month ha
  have hd1 : evalTerm σ a.d = da.day := congrArg RawDate.day ha
  have hy2 : evalTerm σ b.y = db.year := congrArg RawDate.year hb
  have hm2 : evalTerm σ b.m = db.month := congrArg RawDate.month hb
  have hd2 : evalTerm σ b.d = db.day := congrArg RawDate.day hb
  cases op
  · unfold cmpRawDateTerm
    simp only [SharpCmpOp.eval_lt, evalFormula_or, evalFormula_and, evalFormula_lt,
      evalFormula_eq, hy1, hm1, hd1, hy2, hm2, hd2]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact (Date.lt_iff da db).symm
  · unfold cmpRawDateTerm
    simp only [SharpCmpOp.eval_eq, evalFormula_and, evalFormula_eq, hy1, hm1, hd1, hy2, hm2, hd2]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hy, hm, hd⟩
      ext <;> assumption
    · rintro rfl
      exact ⟨rfl, rfl, rfl⟩

/-- `𝒯_LIA` encoding of `rawDateToEpoch` (`main.tex:600-601`). -/
@[expose] def dateToEpochTerm {V B : Type*} (r : RawDateTerm V B) : LIATerm V B :=
  let le2 : LIAFormula V B := .le r.m (.const 2)
  let y' : LIATerm V B := .sub (.ite le2 (.sub r.y (.const 1)) r.y) (.const 2000)
  let m' : LIATerm V B := .ite le2 (.add r.m (.const 9)) (.sub r.m (.const 3))
  .add
    (.add
      (.add (.sub (.add (.smul 365 y') (.ediv y' 4))
        (.ediv y' 100)) (.ediv y' 400))
      (.ediv (.add (.smul 153 m') (.const 2)) 5))
    (.sub r.d (.const 1))

theorem evalTerm_dateToEpochTerm {V B : Type*} (σ : LIAEnv V B) (r : RawDateTerm V B) :
    evalTerm σ (dateToEpochTerm r) = rawDateToEpoch (evalRawDateTerm σ r) := by
  unfold dateToEpochTerm evalRawDateTerm
  rw [rawDateToEpoch_formula]
  simp only [evalTerm_add, evalTerm_sub, evalTerm_smul, evalTerm_ediv, evalTerm_ite,
    evalFormula_le, decide_eq_true_eq]
  simp only [evalTerm_const, PNat.val_ofNat, Nat.cast_ofNat]
  by_cases h : evalTerm σ r.m ≤ 2 <;> simp [h]

/-- `𝒯_LIA` encoding of `epochToRawDate` (`main.tex:599-600`). -/
@[expose] def epochToDateTerm {V B : Type*} (z : LIATerm V B) : RawDateTerm V B :=
  let era := LIATerm.ediv z 146097
  let doe := LIATerm.emod z 146097
  let yoe := LIATerm.ediv
    (.sub (.add (.sub doe (.ediv doe 1460)) (.ediv doe 36524))
      (.ediv doe 146096)) 365
  let y' := LIATerm.add yoe (.smul 400 era)
  let doy := LIATerm.sub doe
    (.sub (.add (.smul 365 yoe) (.ediv yoe 4)) (.ediv yoe 100))
  let mp := LIATerm.ediv (.add (.smul 5 doy) (.const 2)) 153
  let d := LIATerm.add
    (.sub doy (.ediv (.add (.smul 153 mp) (.const 2)) 5)) (.const 1)
  let m := LIATerm.ite (.lt mp (.const 10)) (.add mp (.const 3)) (.sub mp (.const 9))
  let y := LIATerm.add (.add y' (.const 2000)) (.ite (.le m (.const 2)) (.const 1) (.const 0))
  ⟨y, m, d⟩

theorem evalRawDateTerm_epochToDateTerm {V B : Type*} (σ : LIAEnv V B) (z : LIATerm V B) :
    evalRawDateTerm σ (epochToDateTerm z) = epochToRawDate (evalTerm σ z) := by
  unfold evalRawDateTerm epochToDateTerm
  rw [epochToRawDate_formula]
  dsimp only
  simp only [evalTerm_add, evalTerm_ite, evalFormula_lt, evalFormula_le, decide_eq_true_eq]
  simp only [evalTerm_sub, evalTerm_smul, evalTerm_ediv, evalTerm_emod, evalTerm_const,
    PNat.val_ofNat, Nat.cast_ofNat]
  ext
  · dsimp only
    congr 1
  · dsimp only
    exact if_congr Iff.rfl rfl rfl
  · rfl

/-- `𝒯_LIA` encoding of `dimAlpha α` (`main.tex:631`). -/
@[expose] def dimAlphaTerm {V B : Type*} (α : LIATerm V B) : LIATerm V B :=
  let s := LIATerm.add α (.const 2)
  dimTerm (.add (.const 2000) (.ediv s 12))
    (.add (.emod s 12) (.const 1))

theorem evalTerm_dimAlphaTerm {V B : Type*} (σ : LIAEnv V B) (α : LIATerm V B) :
    evalTerm σ (dimAlphaTerm α) = dimAlpha (evalTerm σ α) := by
  unfold dimAlphaTerm dimAlpha
  simp only [evalTerm_dimTerm, evalTerm_add, evalTerm_ediv, evalTerm_emod, evalTerm_const,
    PNat.val_ofNat, Nat.cast_ofNat]

/-- `𝒯_LIA` validity constraint for Alpha-Beta pairs `0 ≤ β < dimAlpha α` (`main.tex:634`). -/
@[expose] def validAlphaBetaFormula {V B : Type*} (α β : LIATerm V B) : LIAFormula V B :=
  .and (.le (.const 0) β) (.lt β (dimAlphaTerm α))

theorem evalFormula_validAlphaBetaFormula {V B : Type*} (σ : LIAEnv V B) (α β : LIATerm V B) :
    evalFormula σ (validAlphaBetaFormula α β) =
      decide (ValidAlphaBeta (evalTerm σ α) (evalTerm σ β)) := by
  unfold validAlphaBetaFormula ValidAlphaBeta
  apply Bool.eq_iff_iff.mpr
  simp only [evalFormula_and, evalFormula_le, evalFormula_lt, Bool.and_eq_true, decide_eq_true_eq]
  simp only [evalTerm_const, evalTerm_dimAlphaTerm]
  exact decide_eq_true_iff.symm

/-- `𝒯_LIA` encoding of `alphaBetaToEpoch` (`main.tex:634`). -/
@[expose] def alphaBetaToEpochTerm {V B : Type*} (α β : LIATerm V B) : LIATerm V B :=
  let y' := LIATerm.ediv α 12
  let m' := LIATerm.emod α 12
  .add
    (.add
      (.add (.sub (.add (.smul 365 y') (.ediv y' 4))
        (.ediv y' 100)) (.ediv y' 400))
      (.ediv (.add (.smul 153 m') (.const 2)) 5))
    β

theorem evalTerm_alphaBetaToEpochTerm {V B : Type*} (σ : LIAEnv V B) (α β : LIATerm V B) :
    evalTerm σ (alphaBetaToEpochTerm α β) = alphaBetaToEpoch (evalTerm σ α) (evalTerm σ β) := by
  unfold alphaBetaToEpochTerm alphaBetaToEpoch
  simp only [evalTerm_add, evalTerm_sub, evalTerm_smul, evalTerm_ediv, evalTerm_emod,
    evalTerm_const, PNat.val_ofNat, Nat.cast_ofNat]

/-- `𝒯_LIA` encoding of `epochToAlphaBeta` (`main.tex:634`). -/
@[expose] def epochToAlphaBetaTerm {V B : Type*} (z : LIATerm V B) :
    LIATerm V B × LIATerm V B :=
  let era := LIATerm.ediv z 146097
  let doe := LIATerm.emod z 146097
  let yoe := LIATerm.ediv
    (.sub (.add (.sub doe (.ediv doe 1460)) (.ediv doe 36524))
      (.ediv doe 146096)) 365
  let y' := LIATerm.add yoe (.smul 400 era)
  let doy := LIATerm.sub doe
    (.sub (.add (.smul 365 yoe) (.ediv yoe 4)) (.ediv yoe 100))
  let mp := LIATerm.ediv (.add (.smul 5 doy) (.const 2)) 153
  (.add (.smul 12 y') mp, .sub doy (.ediv (.add (.smul 153 mp) (.const 2)) 5))

theorem evalTerm_epochToAlphaBetaTerm {V B : Type*} (σ : LIAEnv V B) (z : LIATerm V B) :
    (evalTerm σ (epochToAlphaBetaTerm z).1, evalTerm σ (epochToAlphaBetaTerm z).2) =
      epochToAlphaBeta (evalTerm σ z) := by
  unfold epochToAlphaBetaTerm epochToAlphaBeta
  simp only [evalTerm_add, evalTerm_sub, evalTerm_smul, evalTerm_ediv, evalTerm_emod,
    evalTerm_const, PNat.val_ofNat, Nat.cast_ofNat]

/-! ## Encoding Variables, Strategies, and the Four Unbounded Compilers -/

/-- Tagged `𝒯_LIA` integer variables emitted by the DateSAT encoding strategies. -/
inductive EncVar (α : Type*) where
  | intVar (x : α)
  | dateY (z : α)
  | dateM (z : α)
  | dateD (z : α)
  | dateDelta (z : α)
  | dateAlpha (z : α)
  | dateBeta (z : α)
  deriving DecidableEq, Repr

/-- The unbounded encoding strategies (`naive`, `epoch`, `hybrid` / `Hybrid_init_ymd`,
`hybridInitEpoch` / `Hybrid_init_epoch`, and `alphaBeta`). -/
inductive EncodingStrategy where
  | naive
  | epoch
  | hybrid
  | hybridInitEpoch
  | alphaBeta
  deriving DecidableEq, Repr

/-- Map a concrete `DateSAT` environment `E` to the corresponding `𝒯_LIA` assignment across all
tagged variable representations, projecting raw date triples directly so `ValidDate` is checked by
the encoded formula rather than pre-filtered in the assignment. -/
@[expose] def envToLIA {α : Type*} (E : Env α) : LIAEnv (EncVar α) α where
  intVal
    | .intVar x => E.getInt x
    | .dateY z => (E.getRawDate z).year
    | .dateM z => (E.getRawDate z).month
    | .dateD z => (E.getRawDate z).day
    | .dateDelta z => rawDateToEpoch (E.getRawDate z)
    | .dateAlpha z => (rawDateToAlphaBeta (E.getRawDate z)).1
    | .dateBeta z => (rawDateToAlphaBeta (E.getRawDate z)).2
  boolVal y := E.getBool y

/-! ### 4.1 Naive Encoding (`sec:naive`, `main.tex:569-589`) -/

/-- Naive date-expression encoder (`main.tex:574-583`). -/
@[expose] def encodeDateNaive {α : Type*} : SharpDateExpr α → RawDateTerm (EncVar α) α
  | .var z => ⟨.var (.dateY z), .var (.dateM z), .var (.dateD z)⟩
  | .lit y m d => ⟨.const y, .const m, .const d⟩
  | .addPeriod d p =>
      let pv := evalPeriodExpr p
      naiveAddDaysTerm (addMonthsTerm (encodeDateNaive d) (12 * pv.years + pv.months)) pv.days
  | .subPeriod d p =>
      let pv := -(evalPeriodExpr p)
      naiveAddDaysTerm (addMonthsTerm (encodeDateNaive d) (12 * pv.years + pv.months)) pv.days

/-- Naive integer-expression encoder. -/
@[expose] def encodeIntNaive {α : Type*} : SharpIntExpr α → LIATerm (EncVar α) α
  | .lit n => .const n
  | .var x => .var (.intVar x)
  | .add e₁ e₂ => .add (encodeIntNaive e₁) (encodeIntNaive e₂)
  | .sub e₁ e₂ => .sub (encodeIntNaive e₁) (encodeIntNaive e₂)
  | .neg e => .neg (encodeIntNaive e)
  | .mulLeft k e => .smul k (encodeIntNaive e)
  | .mulRight e k => .smul k (encodeIntNaive e)
  | .field d f =>
      let r := encodeDateNaive d
      match f with
      | .year => r.y
      | .month => r.m
      | .day => r.d

/-- Naive constraint-body encoder (`main.tex:588`). -/
@[expose] def encodeBodyNaive {α : Type*} : SharpConstraint α → LIAFormula (EncVar α) α
  | .tt => .tt
  | .ff => .ff
  | .var y => .bvar y
  | .not c => .not (encodeBodyNaive c)
  | .and c₁ c₂ => .and (encodeBodyNaive c₁) (encodeBodyNaive c₂)
  | .or c₁ c₂ => .or (encodeBodyNaive c₁) (encodeBodyNaive c₂)
  | .imp c₁ c₂ => .imp (encodeBodyNaive c₁) (encodeBodyNaive c₂)
  | .beq c₁ c₂ => .biff (encodeBodyNaive c₁) (encodeBodyNaive c₂)
  | .bne c₁ c₂ => .not (.biff (encodeBodyNaive c₁) (encodeBodyNaive c₂))
  | .cmpInt op e₁ e₂ =>
      match op with
      | .lt => .lt (encodeIntNaive e₁) (encodeIntNaive e₂)
      | .eq => .eq (encodeIntNaive e₁) (encodeIntNaive e₂)
  | .cmpDate op d₁ d₂ => cmpRawDateTerm op (encodeDateNaive d₁) (encodeDateNaive d₂)

/-- Conjunction of `ValidYMD` constraints for all free `DATE_VAR`s (`main.tex:572`). -/
@[expose] def naiveDateVarConstraints {α : Type*} (zs : List α) : LIAFormula (EncVar α) α :=
  zs.foldr (fun z acc ↦ .and (validYMDFormula (.var (.dateY z)) (.var (.dateM z))
    (.var (.dateD z))) acc) .tt

/-- Full Naive encoding `ℳ_Naive(C)` (`main.tex:569-589`). -/
@[expose] def encodeNaive {α : Type*} (C : SharpConstraint α) : LIAFormula (EncVar α) α :=
  .and (naiveDateVarConstraints C.dateVars) (encodeBodyNaive C)

/-! ### 4.2 Epoch-Based Encoding (`sec:epoch`, `main.tex:590-607`) -/

/-- Epoch-based date-expression encoder (`main.tex:595-602`). -/
@[expose] def encodeDateEpoch {α : Type*} : SharpDateExpr α → LIATerm (EncVar α) α
  | .var z => .var (.dateDelta z)
  | .lit y m d => .const (rawDateToEpoch ⟨y, m, d⟩)
  | .addPeriod d p =>
      let pv := evalPeriodExpr p
      let base := encodeDateEpoch d
      if pv.years = 0 ∧ pv.months = 0 then
        .add base (.const pv.days)
      else
        let r := epochToDateTerm base
        let r' := addMonthsTerm r (12 * pv.years + pv.months)
        .add (dateToEpochTerm r') (.const pv.days)
  | .subPeriod d p =>
      let pv := -(evalPeriodExpr p)
      let base := encodeDateEpoch d
      if pv.years = 0 ∧ pv.months = 0 then
        .add base (.const pv.days)
      else
        let r := epochToDateTerm base
        let r' := addMonthsTerm r (12 * pv.years + pv.months)
        .add (dateToEpochTerm r') (.const pv.days)

/-- Epoch-based integer-expression encoder. -/
@[expose] def encodeIntEpoch {α : Type*} : SharpIntExpr α → LIATerm (EncVar α) α
  | .lit n => .const n
  | .var x => .var (.intVar x)
  | .add e₁ e₂ => .add (encodeIntEpoch e₁) (encodeIntEpoch e₂)
  | .sub e₁ e₂ => .sub (encodeIntEpoch e₁) (encodeIntEpoch e₂)
  | .neg e => .neg (encodeIntEpoch e)
  | .mulLeft k e => .smul k (encodeIntEpoch e)
  | .mulRight e k => .smul k (encodeIntEpoch e)
  | .field d f =>
      let r := epochToDateTerm (encodeDateEpoch d)
      match f with
      | .year => r.y
      | .month => r.m
      | .day => r.d

/-- Full Epoch-based encoding `ℳ_epoch(C)` (`main.tex:590-607`).
No separate date-validity side constraints are needed because `epochToDate` bijects `ℤ` with `𝒟`. -/
@[expose] def encodeEpoch {α : Type*} : SharpConstraint α → LIAFormula (EncVar α) α
  | .tt => .tt
  | .ff => .ff
  | .var y => .bvar y
  | .not c => .not (encodeEpoch c)
  | .and c₁ c₂ => .and (encodeEpoch c₁) (encodeEpoch c₂)
  | .or c₁ c₂ => .or (encodeEpoch c₁) (encodeEpoch c₂)
  | .imp c₁ c₂ => .imp (encodeEpoch c₁) (encodeEpoch c₂)
  | .beq c₁ c₂ => .biff (encodeEpoch c₁) (encodeEpoch c₂)
  | .bne c₁ c₂ => .not (.biff (encodeEpoch c₁) (encodeEpoch c₂))
  | .cmpInt op e₁ e₂ =>
      match op with
      | .lt => .lt (encodeIntEpoch e₁) (encodeIntEpoch e₂)
      | .eq => .eq (encodeIntEpoch e₁) (encodeIntEpoch e₂)
  | .cmpDate op d₁ d₂ =>
      match op with
      | .lt => .lt (encodeDateEpoch d₁) (encodeDateEpoch d₂)
      | .eq => .eq (encodeDateEpoch d₁) (encodeDateEpoch d₂)

/-! ### 4.3 Hybrid Encoding (`main.tex:608-626`) -/

/-- Dual date representation `(a_y, a_m, a_d, a_Δ, a_ymd, a_η)` used by the Hybrid encoder
(`main.tex:613`), where `ymdValid` and `deltaValid` are concrete encoder-level boolean flags. -/
structure HybridDateTerm (V : Type u) (B : Type v) where
  /-- Naive `(y, m, d)` component terms. -/
  ymd : RawDateTerm V B
  /-- Epoch offset `Δ` term. -/
  delta : LIATerm V B
  /-- Concrete encoder-level flag `a_ymd`. -/
  ymdValid : Bool
  /-- Concrete encoder-level flag `a_η`. -/
  deltaValid : Bool

/-- Synchronize the `(y, m, d)` representation from `Δ` when `a_ymd = false` (`fix_ymd`,
`main.tex:615`). -/
@[expose] def HybridDateTerm.fixYmd {V B : Type*} (h : HybridDateTerm V B) :
    HybridDateTerm V B :=
  if h.ymdValid then h else ⟨epochToDateTerm h.delta, h.delta, true, h.deltaValid⟩

/-- Synchronize the `Δ` representation from `(y, m, d)` when `a_η = false` (`fix_η`,
`main.tex:615`). -/
@[expose] def HybridDateTerm.fixDelta {V B : Type*} (h : HybridDateTerm V B) :
    HybridDateTerm V B :=
  if h.deltaValid then h else ⟨h.ymd, dateToEpochTerm h.ymd, h.ymdValid, true⟩

/-- Hybrid period addition (`main.tex:617-622`). -/
@[expose] def hybridAddPeriodTerm {V B : Type*} (h : HybridDateTerm V B) (pv : Period) :
    HybridDateTerm V B :=
  if pv.years = 0 ∧ pv.months = 0 then
    let h1 := h.fixDelta
    ⟨h1.ymd, .add h1.delta (.const pv.days), false, true⟩
  else
    let h1 := h.fixYmd
    let ymd' := addMonthsTerm h1.ymd (12 * pv.years + pv.months)
    if pv.days = 0 then
      ⟨ymd', h1.delta, true, false⟩
    else
      ⟨ymd', .add (dateToEpochTerm ymd') (.const pv.days), false, true⟩

/-- Hybrid date comparison (`main.tex:624-625`). -/
@[expose] def hybridCmpTerm {V B : Type*} (op : SharpCmpOp) (a b : HybridDateTerm V B) :
    LIAFormula V B :=
  if a.deltaValid && b.deltaValid then
    match op with
    | .lt => .lt a.delta b.delta
    | .eq => .eq a.delta b.delta
  else if a.ymdValid && b.ymdValid then
    cmpRawDateTerm op a.ymd b.ymd
  else
    let a' := a.fixDelta
    let b' := b.fixDelta
    match op with
    | .lt => .lt a'.delta b'.delta
    | .eq => .eq a'.delta b'.delta

/-- Hybrid date-expression encoder (`main.tex:613-622`). -/
@[expose] def encodeDateHybrid {α : Type*} : SharpDateExpr α → HybridDateTerm (EncVar α) α
  | .var z => ⟨⟨.var (.dateY z), .var (.dateM z), .var (.dateD z)⟩, .const 0, true, false⟩
  | .lit y m d => ⟨⟨.const y, .const m, .const d⟩, .const (rawDateToEpoch ⟨y, m, d⟩), true, true⟩
  | .addPeriod d p => hybridAddPeriodTerm (encodeDateHybrid d) (evalPeriodExpr p)
  | .subPeriod d p => hybridAddPeriodTerm (encodeDateHybrid d) (-(evalPeriodExpr p))

/-- Hybrid integer-expression encoder. -/
@[expose] def encodeIntHybrid {α : Type*} : SharpIntExpr α → LIATerm (EncVar α) α
  | .lit n => .const n
  | .var x => .var (.intVar x)
  | .add e₁ e₂ => .add (encodeIntHybrid e₁) (encodeIntHybrid e₂)
  | .sub e₁ e₂ => .sub (encodeIntHybrid e₁) (encodeIntHybrid e₂)
  | .neg e => .neg (encodeIntHybrid e)
  | .mulLeft k e => .smul k (encodeIntHybrid e)
  | .mulRight e k => .smul k (encodeIntHybrid e)
  | .field d f =>
      let h := (encodeDateHybrid d).fixYmd
      match f with
      | .year => h.ymd.y
      | .month => h.ymd.m
      | .day => h.ymd.d

/-- Hybrid constraint-body encoder (`main.tex:624-625`). -/
@[expose] def encodeBodyHybrid {α : Type*} : SharpConstraint α → LIAFormula (EncVar α) α
  | .tt => .tt
  | .ff => .ff
  | .var y => .bvar y
  | .not c => .not (encodeBodyHybrid c)
  | .and c₁ c₂ => .and (encodeBodyHybrid c₁) (encodeBodyHybrid c₂)
  | .or c₁ c₂ => .or (encodeBodyHybrid c₁) (encodeBodyHybrid c₂)
  | .imp c₁ c₂ => .imp (encodeBodyHybrid c₁) (encodeBodyHybrid c₂)
  | .beq c₁ c₂ => .biff (encodeBodyHybrid c₁) (encodeBodyHybrid c₂)
  | .bne c₁ c₂ => .not (.biff (encodeBodyHybrid c₁) (encodeBodyHybrid c₂))
  | .cmpInt op e₁ e₂ =>
      match op with
      | .lt => .lt (encodeIntHybrid e₁) (encodeIntHybrid e₂)
      | .eq => .eq (encodeIntHybrid e₁) (encodeIntHybrid e₂)
  | .cmpDate op d₁ d₂ => hybridCmpTerm op (encodeDateHybrid d₁) (encodeDateHybrid d₂)

/-- Full Hybrid (`Hybrid_init_ymd`) encoding `ℳ_hybrid(C)` (`main.tex:613-626`). -/
@[expose] def encodeHybrid {α : Type*} (C : SharpConstraint α) : LIAFormula (EncVar α) α :=
  .and (naiveDateVarConstraints C.dateVars) (encodeBodyHybrid C)

/-- Alias highlighting that `encodeHybrid` is the `Hybrid_init_ymd` variant. -/
abbrev encodeHybridInitYmd {α : Type*} (C : SharpConstraint α) : LIAFormula (EncVar α) α :=
  encodeHybrid C

/-- Hybrid (`Hybrid_init_epoch`) date-expression encoder (PLDI 2026 / v2 revision):
initializes every free `DATE_VAR` `z` in its epoch representation `z_Δ` (`ymdValid = false`,
`deltaValid = true`). -/
@[expose] def encodeDateHybridInitEpoch {α : Type*} :
    SharpDateExpr α → HybridDateTerm (EncVar α) α
  | .var z => ⟨⟨.const 2000, .const 3, .const 1⟩, .var (.dateDelta z), false, true⟩
  | .lit y m d => ⟨⟨.const y, .const m, .const d⟩, .const (rawDateToEpoch ⟨y, m, d⟩), true, true⟩
  | .addPeriod d p => hybridAddPeriodTerm (encodeDateHybridInitEpoch d) (evalPeriodExpr p)
  | .subPeriod d p => hybridAddPeriodTerm (encodeDateHybridInitEpoch d) (-(evalPeriodExpr p))

/-- Hybrid (`Hybrid_init_epoch`) integer-expression encoder. -/
@[expose] def encodeIntHybridInitEpoch {α : Type*} : SharpIntExpr α → LIATerm (EncVar α) α
  | .lit n => .const n
  | .var x => .var (.intVar x)
  | .add e₁ e₂ => .add (encodeIntHybridInitEpoch e₁) (encodeIntHybridInitEpoch e₂)
  | .sub e₁ e₂ => .sub (encodeIntHybridInitEpoch e₁) (encodeIntHybridInitEpoch e₂)
  | .neg e => .neg (encodeIntHybridInitEpoch e)
  | .mulLeft k e => .smul k (encodeIntHybridInitEpoch e)
  | .mulRight e k => .smul k (encodeIntHybridInitEpoch e)
  | .field d f =>
      let h := (encodeDateHybridInitEpoch d).fixYmd
      match f with
      | .year => h.ymd.y
      | .month => h.ymd.m
      | .day => h.ymd.d

/-- Hybrid (`Hybrid_init_epoch`) constraint encoder `ℳ_{hybrid,init_epoch}(C)` (PLDI 2026 / v2
revision). No separate date-validity side constraints are needed since `z_Δ` ranges over `ℤ`. -/
@[expose] def encodeHybridInitEpoch {α : Type*} : SharpConstraint α → LIAFormula (EncVar α) α
  | .tt => .tt
  | .ff => .ff
  | .var y => .bvar y
  | .not c => .not (encodeHybridInitEpoch c)
  | .and c₁ c₂ => .and (encodeHybridInitEpoch c₁) (encodeHybridInitEpoch c₂)
  | .or c₁ c₂ => .or (encodeHybridInitEpoch c₁) (encodeHybridInitEpoch c₂)
  | .imp c₁ c₂ => .imp (encodeHybridInitEpoch c₁) (encodeHybridInitEpoch c₂)
  | .beq c₁ c₂ => .biff (encodeHybridInitEpoch c₁) (encodeHybridInitEpoch c₂)
  | .bne c₁ c₂ => .not (.biff (encodeHybridInitEpoch c₁) (encodeHybridInitEpoch c₂))
  | .cmpInt op e₁ e₂ =>
      match op with
      | .lt => .lt (encodeIntHybridInitEpoch e₁) (encodeIntHybridInitEpoch e₂)
      | .eq => .eq (encodeIntHybridInitEpoch e₁) (encodeIntHybridInitEpoch e₂)
  | .cmpDate op d₁ d₂ =>
      hybridCmpTerm op (encodeDateHybridInitEpoch d₁) (encodeDateHybridInitEpoch d₂)

/-! ### 4.4 Alpha-Beta Encoding (`sec:alpha-beta`, `main.tex:627-638`) -/

/-- Pair of `𝒯_LIA` terms representing `(a_{αΔ}, a_{βΔ})`. -/
structure AlphaBetaTerm (V : Type u) (B : Type v) where
  /-- Months since March 2000 `a_{αΔ}`. -/
  alpha : LIATerm V B
  /-- Zero-indexed day offset in month `a_{βΔ}`. -/
  beta : LIATerm V B

/-- Alpha-Beta period addition in `𝒯_LIA` (`main.tex:631-635`, using the 0-indexed clamp
`min(β, dim(α'') - 1)`). -/
@[expose] def alphaBetaAddPeriodTerm {V B : Type*} (ab : AlphaBetaTerm V B) (pv : Period) :
    AlphaBetaTerm V B :=
  let α'' : LIATerm V B := .add ab.alpha (.const (12 * pv.years + pv.months))
  let β'' : LIATerm V B := minTerm ab.beta (.sub (dimAlphaTerm α'') (.const 1))
  let β''' : LIATerm V B := .add β'' (.const pv.days)
  let inRange : LIAFormula V B := validAlphaBetaFormula α'' β'''
  let fallback := epochToAlphaBetaTerm (alphaBetaToEpochTerm α'' β''')
  ⟨.ite inRange α'' fallback.1, .ite inRange β''' fallback.2⟩

/-- Alpha-Beta date-expression encoder (`main.tex:629-635`). -/
@[expose] def encodeDateAlphaBeta {α : Type*} : SharpDateExpr α → AlphaBetaTerm (EncVar α) α
  | .var z => ⟨.var (.dateAlpha z), .var (.dateBeta z)⟩
  | .lit y m d =>
      let p := rawDateToAlphaBeta ⟨y, m, d⟩
      ⟨.const p.1, .const p.2⟩
  | .addPeriod d p => alphaBetaAddPeriodTerm (encodeDateAlphaBeta d) (evalPeriodExpr p)
  | .subPeriod d p => alphaBetaAddPeriodTerm (encodeDateAlphaBeta d) (-(evalPeriodExpr p))

/-- Alpha-Beta integer-expression encoder. -/
@[expose] def encodeIntAlphaBeta {α : Type*} : SharpIntExpr α → LIATerm (EncVar α) α
  | .lit n => .const n
  | .var x => .var (.intVar x)
  | .add e₁ e₂ => .add (encodeIntAlphaBeta e₁) (encodeIntAlphaBeta e₂)
  | .sub e₁ e₂ => .sub (encodeIntAlphaBeta e₁) (encodeIntAlphaBeta e₂)
  | .neg e => .neg (encodeIntAlphaBeta e)
  | .mulLeft k e => .smul k (encodeIntAlphaBeta e)
  | .mulRight e k => .smul k (encodeIntAlphaBeta e)
  | .field d f =>
      let ab := encodeDateAlphaBeta d
      let s := LIATerm.add ab.alpha (.const 2)
      match f with
      | .year => .add (.const 2000) (.ediv s 12)
      | .month => .add (.emod s 12) (.const 1)
      | .day => .add ab.beta (.const 1)

/-- Alpha-Beta constraint-body encoder (`main.tex:637`). -/
@[expose] def encodeBodyAlphaBeta {α : Type*} : SharpConstraint α → LIAFormula (EncVar α) α
  | .tt => .tt
  | .ff => .ff
  | .var y => .bvar y
  | .not c => .not (encodeBodyAlphaBeta c)
  | .and c₁ c₂ => .and (encodeBodyAlphaBeta c₁) (encodeBodyAlphaBeta c₂)
  | .or c₁ c₂ => .or (encodeBodyAlphaBeta c₁) (encodeBodyAlphaBeta c₂)
  | .imp c₁ c₂ => .imp (encodeBodyAlphaBeta c₁) (encodeBodyAlphaBeta c₂)
  | .beq c₁ c₂ => .biff (encodeBodyAlphaBeta c₁) (encodeBodyAlphaBeta c₂)
  | .bne c₁ c₂ => .not (.biff (encodeBodyAlphaBeta c₁) (encodeBodyAlphaBeta c₂))
  | .cmpInt op e₁ e₂ =>
      match op with
      | .lt => .lt (encodeIntAlphaBeta e₁) (encodeIntAlphaBeta e₂)
      | .eq => .eq (encodeIntAlphaBeta e₁) (encodeIntAlphaBeta e₂)
  | .cmpDate op d₁ d₂ =>
      let a := encodeDateAlphaBeta d₁
      let b := encodeDateAlphaBeta d₂
      match op with
      | .lt => .or (.lt a.alpha b.alpha) (.and (.eq a.alpha b.alpha) (.lt a.beta b.beta))
      | .eq => .and (.eq a.alpha b.alpha) (.eq a.beta b.beta)

/-- Conjunction of `0 ≤ z_β < dimAlpha z_α` constraints for all free `DATE_VAR`s. -/
@[expose] def alphaBetaDateVarConstraints {α : Type*} (zs : List α) : LIAFormula (EncVar α) α :=
  zs.foldr (fun z acc ↦ .and (validAlphaBetaFormula (.var (.dateAlpha z)) (.var (.dateBeta z)))
    acc) .tt

/-- Full Alpha-Beta encoding `ℳ_{αβ}(C)` (`main.tex:627-638`). -/
@[expose] def encodeAlphaBeta {α : Type*} (C : SharpConstraint α) : LIAFormula (EncVar α) α :=
  .and (alphaBetaDateVarConstraints C.dateVars) (encodeBodyAlphaBeta C)

/-! ## Unified Dispatch and Definition 7 (Evaluation) -/

/-- Dispatch the SMT encoding `ℳ_ε(C)` for strategy `ε`. -/
@[expose] def encode {α : Type*} (ε : EncodingStrategy) (C : SharpConstraint α) :
    LIAFormula (EncVar α) α :=
  match ε with
  | .naive => encodeNaive C
  | .epoch => encodeEpoch C
  | .hybrid => encodeHybrid C
  | .hybridInitEpoch => encodeHybridInitEpoch C
  | .alphaBeta => encodeAlphaBeta C

/-- **Definition 7 (Evaluation)** (`main.tex:663-665`):
`eval(C, E, ε)` is the boolean result of emitting the `ε`-encoded `𝒯_LIA` constraint `encode ε C`
and evaluating it on the concrete assignment `envToLIA E`. -/
@[expose] def eval {α : Type*} (C : SharpConstraint α) (E : Env α)
    (ε : EncodingStrategy) : Bool :=
  evalFormula (envToLIA E) (encode ε C)

/-- Model-level satisfiability of a `DateSAT#` constraint `C` under encoding `ε`
(`main.tex:687-699`). -/
@[expose] def SatBy {α : Type*} (ε : EncodingStrategy) (C : SharpConstraint α) : Prop :=
  ∃ E : Env α, C.Closed E ∧ eval C E ε = true

/-! ## Section 4.5: Alpha-Beta-Table Precomputed Lookup Tables (`sec:alpha-beta-table`) -/

/-- Precomputed 48-month days-in-month lookup table `\mathit{DIM}_{48}` for the 4-year leap cycle
starting at March 2000 (`main.tex:645`). -/
@[expose] def dim48 (i : Fin 48) : ℤ := dimAlpha i.val

/-- Precomputed 48-month days-before-month lookup table `\mathit{DBM}_{48}` for the 4-year leap
cycle starting at March 2000 (`main.tex:645`). -/
@[expose] def dbm48 (i : Fin 48) : ℤ := alphaBetaToEpoch i.val 0

/-- Corrected Alpha-Beta-Table conversion to epoch days: includes the `1461 * (α / 48)` 4-year
cycle multiple omitted in the prose formula of `main.tex:646`. -/
@[expose] def alphaBetaTableToEpoch (α β : ℤ) : ℤ :=
  let idx : Fin 48 := ⟨(α % 48).toNat, by
    have := Int.emod_lt_of_pos α (by decide : (0 : ℤ) < 48); omega⟩
  1461 * (α / 48) + dbm48 idx + β

/-- Literal Section 4.5 prose formula for `a_Δ` (`main.tex:646`), omitting `1461 * (α / 48)`. -/
@[expose] def alphaBetaTableToEpochLiteralProse (α β : ℤ) : ℤ :=
  let idx : Fin 48 := ⟨(α % 48).toNat, by
    have := Int.emod_lt_of_pos α (by decide : (0 : ℤ) < 48); omega⟩
  dbm48 idx + β

/-- Verify the paper's concrete table examples `DIM_48[2] = 31` and `DBM_48[2] = 61`
(`main.tex:645`). -/
theorem dim48_and_dbm48_examples : dim48 ⟨2, by decide⟩ = 31 ∧ dbm48 ⟨2, by decide⟩ = 61 := by
  decide

/-- Exactness of `dim48` over March 1900 through January 2100 (`-1200 ≤ α ≤ 1198`).
(At `α = 1199`, February 2100 has 28 days while `dim48 47 = 29`; see `README.md`.) -/
theorem dim48_eq_dimAlpha_of_bounds {α : ℤ} (hlo : -1200 ≤ α) (hhi : α ≤ 1198) :
    dim48 ⟨(α % 48).toNat, by
      have := Int.emod_lt_of_pos α (by decide : (0 : ℤ) < 48); omega⟩ = dimAlpha α := by
  unfold dim48 dimAlpha
  simp only [daysInMonth_eq_ite, isLeapYear_eq_decide]
  set r := α % 48
  have hr0 : 0 ≤ r := Int.emod_nonneg α (by decide)
  have hr48 : r < 48 := Int.emod_lt_of_pos α (by decide)
  have hcast : ((r.toNat : ℕ) : ℤ) = r := by omega
  rw [hcast]
  have hmod12 : (r + 2) % 12 = (α + 2) % 12 := by omega
  rw [hmod12]
  by_cases h30 : (α + 2) % 12 + 1 = 4 ∨ (α + 2) % 12 + 1 = 6 ∨
      (α + 2) % 12 + 1 = 9 ∨ (α + 2) % 12 + 1 = 11
  · simp [h30]
  · simp only [h30, ↓reduceIte]
    by_cases h2 : (α + 2) % 12 + 1 = 2
    · simp only [h2, ↓reduceIte]
      have hleap_iff :
          ((2000 + (r + 2) / 12) % 4 = 0 ∧
            ((2000 + (r + 2) / 12) % 100 ≠ 0 ∨ (2000 + (r + 2) / 12) % 400 = 0)) ↔
          ((2000 + (α + 2) / 12) % 4 = 0 ∧
            ((2000 + (α + 2) / 12) % 100 ≠ 0 ∨ (2000 + (α + 2) / 12) % 400 = 0)) := by
        have hy_lo : 1900 < 2000 + (α + 2) / 12 := by omega
        have hy_hi : 2000 + (α + 2) / 12 < 2100 := by omega
        omega
      simp only [decide_eq_true_eq, hleap_iff]
    · simp [h2]

/-- Exactness of `alphaBetaTableToEpoch` over the entire default bounded range
`|1900, 3, 1|` (`α = -1200`) through `|2100, 2, 28|` (`α = 1199`). -/
theorem alphaBetaTableToEpoch_eq_alphaBetaToEpoch {α β : ℤ} (hlo : -1200 ≤ α) (hhi : α ≤ 1199) :
    alphaBetaTableToEpoch α β = alphaBetaToEpoch α β := by
  unfold alphaBetaTableToEpoch dbm48 alphaBetaToEpoch; dsimp only
  set q := α / 48
  set r := α % 48
  have hr0 : 0 ≤ r := Int.emod_nonneg α (by omega)
  have hr48 : r < 48 := Int.emod_lt_of_pos α (by omega)
  have hcast : ((r.toNat : ℕ) : ℤ) = r := by omega
  rw [hcast]
  have hα_eq : α = 48 * q + r := (Int.mul_ediv_add_emod α 48).symm
  have hq_lo : -25 ≤ q := by omega
  have hq_hi : q ≤ 24 := by omega
  have hdiv12 : α / 12 = 4 * q + r / 12 := by omega
  have hmod12 : α % 12 = r % 12 := by omega
  rw [hdiv12, hmod12]
  have hr12_0 : 0 ≤ r / 12 := by omega
  have hr12_3 : r / 12 ≤ 3 := by omega
  have hcent : (4 * q + r / 12) / 100 - (4 * q + r / 12) / 400 = 0 := by omega
  have hrcent : (r / 12) / 100 = 0 := by omega
  have hr400 : (r / 12) / 400 = 0 := by omega
  have hr4 : (r / 12) / 4 = 0 := by omega
  have h4 : (4 * q + r / 12) / 4 = q := by omega
  omega

/-! ## Semantic API Lemmas -/

section EncodingsAPI

variable {V : Type u} {B : Type v} {α : Type*}

@[simp] theorem evalRawDateTerm_mk (σ : LIAEnv V B) (y m d : LIATerm V B) :
    evalRawDateTerm σ ⟨y, m, d⟩ = ⟨evalTerm σ y, evalTerm σ m, evalTerm σ d⟩ := rfl
@[simp] theorem evalRawDateTerm_year (σ : LIAEnv V B) (r : RawDateTerm V B) :
    (evalRawDateTerm σ r).year = evalTerm σ r.y := rfl
@[simp] theorem evalRawDateTerm_month (σ : LIAEnv V B) (r : RawDateTerm V B) :
    (evalRawDateTerm σ r).month = evalTerm σ r.m := rfl
@[simp] theorem evalRawDateTerm_day (σ : LIAEnv V B) (r : RawDateTerm V B) :
    (evalRawDateTerm σ r).day = evalTerm σ r.d := rfl

theorem validAlphaBeta_iff (α β : ℤ) : ValidAlphaBeta α β ↔ 0 ≤ β ∧ β < dimAlpha α := Iff.rfl

theorem dateToAlphaBeta_eq (d : Date) : dateToAlphaBeta d = rawDateToAlphaBeta d.toRaw := rfl

theorem alphaBetaToRawDate_eq (α β : ℤ) :
    alphaBetaToRawDate α β = ⟨2000 + (α + 2) / 12, (α + 2) % 12 + 1, β + 1⟩ := rfl

theorem alphaBetaAddPeriod_eq (α β : ℤ) (p : Period) :
    alphaBetaAddPeriod α β p =
      let α'' := α + (12 * p.years + p.months); let β''' := min β (dimAlpha α'' - 1) + p.days
      if 0 ≤ β''' ∧ β''' < dimAlpha α'' then (α'', β''')
      else epochToAlphaBeta (alphaBetaToEpoch α'' β''') := rfl

theorem alphaBetaAddPeriodLiteralProse_eq (α β : ℤ) (p : Period) :
    alphaBetaAddPeriodLiteralProse α β p =
      let α'' := α + (12 * p.years + p.months); let β''' := min β (dimAlpha α'') + p.days
      if 0 ≤ β''' ∧ β''' < dimAlpha α'' then (α'', β''')
      else epochToAlphaBeta (alphaBetaToEpoch α'' β''') := rfl

@[simp] theorem envToLIA_intVal_intVar (E : Env α) (x : α) :
    (envToLIA E).intVal (.intVar x) = E.getInt x := rfl
@[simp] theorem envToLIA_intVal_dateY (E : Env α) (z : α) :
    (envToLIA E).intVal (.dateY z) = (E.getRawDate z).year := rfl
@[simp] theorem envToLIA_intVal_dateM (E : Env α) (z : α) :
    (envToLIA E).intVal (.dateM z) = (E.getRawDate z).month := rfl
@[simp] theorem envToLIA_intVal_dateD (E : Env α) (z : α) :
    (envToLIA E).intVal (.dateD z) = (E.getRawDate z).day := rfl
@[simp] theorem envToLIA_intVal_dateDelta (E : Env α) (z : α) :
    (envToLIA E).intVal (.dateDelta z) = rawDateToEpoch (E.getRawDate z) := rfl
@[simp] theorem envToLIA_intVal_dateAlpha (E : Env α) (z : α) :
    (envToLIA E).intVal (.dateAlpha z) = (rawDateToAlphaBeta (E.getRawDate z)).1 := rfl
@[simp] theorem envToLIA_intVal_dateBeta (E : Env α) (z : α) :
    (envToLIA E).intVal (.dateBeta z) = (rawDateToAlphaBeta (E.getRawDate z)).2 := rfl
@[simp] theorem envToLIA_boolVal (E : Env α) (y : α) : (envToLIA E).boolVal y = E.getBool y := rfl

@[simp] theorem encodeDateNaive_var (z : α) :
    encodeDateNaive (.var z) = ⟨.var (.dateY z), .var (.dateM z), .var (.dateD z)⟩ := rfl
@[simp] theorem encodeDateNaive_lit (y m d : ℤ) :
    encodeDateNaive (.lit y m d : SharpDateExpr α) = ⟨.const y, .const m, .const d⟩ := rfl
@[simp] theorem encodeDateNaive_addPeriod (d : SharpDateExpr α) (p : PeriodExpr) :
    encodeDateNaive (.addPeriod d p) = let pv := evalPeriodExpr p
      naiveAddDaysTerm (addMonthsTerm (encodeDateNaive d) (12 * pv.years + pv.months)) pv.days :=
  rfl
@[simp] theorem encodeDateNaive_subPeriod (d : SharpDateExpr α) (p : PeriodExpr) :
    encodeDateNaive (.subPeriod d p) = let pv := -(evalPeriodExpr p)
      naiveAddDaysTerm (addMonthsTerm (encodeDateNaive d) (12 * pv.years + pv.months)) pv.days :=
  rfl

@[simp] theorem encodeIntNaive_lit (n : ℤ) :
    encodeIntNaive (.lit n : SharpIntExpr α) = .const n := rfl
@[simp] theorem encodeIntNaive_var (x : α) : encodeIntNaive (.var x) = .var (.intVar x) := rfl
@[simp] theorem encodeIntNaive_add (e₁ e₂ : SharpIntExpr α) :
    encodeIntNaive (.add e₁ e₂) = .add (encodeIntNaive e₁) (encodeIntNaive e₂) := rfl
@[simp] theorem encodeIntNaive_sub (e₁ e₂ : SharpIntExpr α) :
    encodeIntNaive (.sub e₁ e₂) = .sub (encodeIntNaive e₁) (encodeIntNaive e₂) := rfl
@[simp] theorem encodeIntNaive_neg (e : SharpIntExpr α) :
    encodeIntNaive (.neg e) = .neg (encodeIntNaive e) := rfl
@[simp] theorem encodeIntNaive_mulLeft (k : ℤ) (e : SharpIntExpr α) :
    encodeIntNaive (.mulLeft k e) = .smul k (encodeIntNaive e) := rfl
@[simp] theorem encodeIntNaive_mulRight (e : SharpIntExpr α) (k : ℤ) :
    encodeIntNaive (.mulRight e k) = .smul k (encodeIntNaive e) := rfl
@[simp] theorem encodeIntNaive_field_year (d : SharpDateExpr α) :
    encodeIntNaive (.field d .year) = (encodeDateNaive d).y := rfl
@[simp] theorem encodeIntNaive_field_month (d : SharpDateExpr α) :
    encodeIntNaive (.field d .month) = (encodeDateNaive d).m := rfl
@[simp] theorem encodeIntNaive_field_day (d : SharpDateExpr α) :
    encodeIntNaive (.field d .day) = (encodeDateNaive d).d := rfl

@[simp] theorem encodeBodyNaive_tt : encodeBodyNaive (.tt : SharpConstraint α) = .tt := rfl
@[simp] theorem encodeBodyNaive_ff : encodeBodyNaive (.ff : SharpConstraint α) = .ff := rfl
@[simp] theorem encodeBodyNaive_var (y : α) : encodeBodyNaive (.var y) = .bvar y := rfl
@[simp] theorem encodeBodyNaive_not (c : SharpConstraint α) :
    encodeBodyNaive (.not c) = .not (encodeBodyNaive c) := rfl
@[simp] theorem encodeBodyNaive_and (c₁ c₂ : SharpConstraint α) :
    encodeBodyNaive (.and c₁ c₂) = .and (encodeBodyNaive c₁) (encodeBodyNaive c₂) := rfl
@[simp] theorem encodeBodyNaive_or (c₁ c₂ : SharpConstraint α) :
    encodeBodyNaive (.or c₁ c₂) = .or (encodeBodyNaive c₁) (encodeBodyNaive c₂) := rfl
@[simp] theorem encodeBodyNaive_imp (c₁ c₂ : SharpConstraint α) :
    encodeBodyNaive (.imp c₁ c₂) = .imp (encodeBodyNaive c₁) (encodeBodyNaive c₂) := rfl
@[simp] theorem encodeBodyNaive_beq (c₁ c₂ : SharpConstraint α) :
    encodeBodyNaive (.beq c₁ c₂) = .biff (encodeBodyNaive c₁) (encodeBodyNaive c₂) := rfl
@[simp] theorem encodeBodyNaive_bne (c₁ c₂ : SharpConstraint α) :
    encodeBodyNaive (.bne c₁ c₂) = .not (.biff (encodeBodyNaive c₁) (encodeBodyNaive c₂)) := rfl
@[simp] theorem encodeBodyNaive_cmpInt_lt (e₁ e₂ : SharpIntExpr α) :
    encodeBodyNaive (.cmpInt .lt e₁ e₂) = .lt (encodeIntNaive e₁) (encodeIntNaive e₂) := rfl
@[simp] theorem encodeBodyNaive_cmpInt_eq (e₁ e₂ : SharpIntExpr α) :
    encodeBodyNaive (.cmpInt .eq e₁ e₂) = .eq (encodeIntNaive e₁) (encodeIntNaive e₂) := rfl
@[simp] theorem encodeBodyNaive_cmpDate (op : SharpCmpOp) (d₁ d₂ : SharpDateExpr α) :
    encodeBodyNaive (.cmpDate op d₁ d₂) =
      cmpRawDateTerm op (encodeDateNaive d₁) (encodeDateNaive d₂) := rfl

@[simp] theorem naiveDateVarConstraints_nil : naiveDateVarConstraints ([] : List α) = .tt := rfl
@[simp] theorem naiveDateVarConstraints_cons (z : α) (t : List α) :
    naiveDateVarConstraints (z :: t) =
      .and (validYMDFormula (.var (.dateY z)) (.var (.dateM z)) (.var (.dateD z)))
        (naiveDateVarConstraints t) := rfl

theorem encodeNaive_eq (C : SharpConstraint α) :
    encodeNaive C = .and (naiveDateVarConstraints C.dateVars) (encodeBodyNaive C) := rfl

@[simp] theorem encodeDateEpoch_var (z : α) : encodeDateEpoch (.var z) = .var (.dateDelta z) := rfl
@[simp] theorem encodeDateEpoch_lit (y m d : ℤ) :
    encodeDateEpoch (.lit y m d : SharpDateExpr α) = .const (rawDateToEpoch ⟨y, m, d⟩) := rfl
@[simp] theorem encodeDateEpoch_addPeriod (d : SharpDateExpr α) (p : PeriodExpr) :
    encodeDateEpoch (.addPeriod d p) =
      let pv := evalPeriodExpr p; let base := encodeDateEpoch d
      if pv.years = 0 ∧ pv.months = 0 then .add base (.const pv.days)
      else .add (dateToEpochTerm (addMonthsTerm (epochToDateTerm base)
        (12 * pv.years + pv.months))) (.const pv.days) := rfl
@[simp] theorem encodeDateEpoch_subPeriod (d : SharpDateExpr α) (p : PeriodExpr) :
    encodeDateEpoch (.subPeriod d p) =
      let pv := -(evalPeriodExpr p); let base := encodeDateEpoch d
      if pv.years = 0 ∧ pv.months = 0 then .add base (.const pv.days)
      else .add (dateToEpochTerm (addMonthsTerm (epochToDateTerm base)
        (12 * pv.years + pv.months))) (.const pv.days) := rfl

@[simp] theorem encodeIntEpoch_lit (n : ℤ) :
    encodeIntEpoch (.lit n : SharpIntExpr α) = .const n := rfl
@[simp] theorem encodeIntEpoch_var (x : α) : encodeIntEpoch (.var x) = .var (.intVar x) := rfl
@[simp] theorem encodeIntEpoch_add (e₁ e₂ : SharpIntExpr α) :
    encodeIntEpoch (.add e₁ e₂) = .add (encodeIntEpoch e₁) (encodeIntEpoch e₂) := rfl
@[simp] theorem encodeIntEpoch_sub (e₁ e₂ : SharpIntExpr α) :
    encodeIntEpoch (.sub e₁ e₂) = .sub (encodeIntEpoch e₁) (encodeIntEpoch e₂) := rfl
@[simp] theorem encodeIntEpoch_neg (e : SharpIntExpr α) :
    encodeIntEpoch (.neg e) = .neg (encodeIntEpoch e) := rfl
@[simp] theorem encodeIntEpoch_mulLeft (k : ℤ) (e : SharpIntExpr α) :
    encodeIntEpoch (.mulLeft k e) = .smul k (encodeIntEpoch e) := rfl
@[simp] theorem encodeIntEpoch_mulRight (e : SharpIntExpr α) (k : ℤ) :
    encodeIntEpoch (.mulRight e k) = .smul k (encodeIntEpoch e) := rfl
@[simp] theorem encodeIntEpoch_field_year (d : SharpDateExpr α) :
    encodeIntEpoch (.field d .year) = (epochToDateTerm (encodeDateEpoch d)).y := rfl
@[simp] theorem encodeIntEpoch_field_month (d : SharpDateExpr α) :
    encodeIntEpoch (.field d .month) = (epochToDateTerm (encodeDateEpoch d)).m := rfl
@[simp] theorem encodeIntEpoch_field_day (d : SharpDateExpr α) :
    encodeIntEpoch (.field d .day) = (epochToDateTerm (encodeDateEpoch d)).d := rfl

@[simp] theorem encodeEpoch_tt : encodeEpoch (.tt : SharpConstraint α) = .tt := rfl
@[simp] theorem encodeEpoch_ff : encodeEpoch (.ff : SharpConstraint α) = .ff := rfl
@[simp] theorem encodeEpoch_var (y : α) : encodeEpoch (.var y) = .bvar y := rfl
@[simp] theorem encodeEpoch_not (c : SharpConstraint α) :
    encodeEpoch (.not c) = .not (encodeEpoch c) := rfl
@[simp] theorem encodeEpoch_and (c₁ c₂ : SharpConstraint α) :
    encodeEpoch (.and c₁ c₂) = .and (encodeEpoch c₁) (encodeEpoch c₂) := rfl
@[simp] theorem encodeEpoch_or (c₁ c₂ : SharpConstraint α) :
    encodeEpoch (.or c₁ c₂) = .or (encodeEpoch c₁) (encodeEpoch c₂) := rfl
@[simp] theorem encodeEpoch_imp (c₁ c₂ : SharpConstraint α) :
    encodeEpoch (.imp c₁ c₂) = .imp (encodeEpoch c₁) (encodeEpoch c₂) := rfl
@[simp] theorem encodeEpoch_beq (c₁ c₂ : SharpConstraint α) :
    encodeEpoch (.beq c₁ c₂) = .biff (encodeEpoch c₁) (encodeEpoch c₂) := rfl
@[simp] theorem encodeEpoch_bne (c₁ c₂ : SharpConstraint α) :
    encodeEpoch (.bne c₁ c₂) = .not (.biff (encodeEpoch c₁) (encodeEpoch c₂)) := rfl
@[simp] theorem encodeEpoch_cmpInt_lt (e₁ e₂ : SharpIntExpr α) :
    encodeEpoch (.cmpInt .lt e₁ e₂) = .lt (encodeIntEpoch e₁) (encodeIntEpoch e₂) := rfl
@[simp] theorem encodeEpoch_cmpInt_eq (e₁ e₂ : SharpIntExpr α) :
    encodeEpoch (.cmpInt .eq e₁ e₂) = .eq (encodeIntEpoch e₁) (encodeIntEpoch e₂) := rfl
@[simp] theorem encodeEpoch_cmpDate_lt (d₁ d₂ : SharpDateExpr α) :
    encodeEpoch (.cmpDate .lt d₁ d₂) = .lt (encodeDateEpoch d₁) (encodeDateEpoch d₂) := rfl
@[simp] theorem encodeEpoch_cmpDate_eq (d₁ d₂ : SharpDateExpr α) :
    encodeEpoch (.cmpDate .eq d₁ d₂) = .eq (encodeDateEpoch d₁) (encodeDateEpoch d₂) := rfl

theorem HybridDateTerm.fixYmd_eq (h : HybridDateTerm V B) :
    h.fixYmd = if h.ymdValid then h else ⟨epochToDateTerm h.delta, h.delta, true, h.deltaValid⟩ :=
  rfl

theorem HybridDateTerm.fixDelta_eq (h : HybridDateTerm V B) :
    h.fixDelta = if h.deltaValid then h else ⟨h.ymd, dateToEpochTerm h.ymd, h.ymdValid, true⟩ :=
  rfl

theorem hybridAddPeriodTerm_eq (h : HybridDateTerm V B) (pv : Period) :
    hybridAddPeriodTerm h pv =
      if pv.years = 0 ∧ pv.months = 0 then
        let h1 := h.fixDelta; ⟨h1.ymd, .add h1.delta (.const pv.days), false, true⟩
      else
        let h1 := h.fixYmd; let ymd' := addMonthsTerm h1.ymd (12 * pv.years + pv.months)
        if pv.days = 0 then ⟨ymd', h1.delta, true, false⟩
        else ⟨ymd', .add (dateToEpochTerm ymd') (.const pv.days), false, true⟩ := rfl

theorem hybridCmpTerm_eq (op : SharpCmpOp) (a b : HybridDateTerm V B) :
    hybridCmpTerm op a b =
      if a.deltaValid && b.deltaValid then
        match op with | .lt => .lt a.delta b.delta | .eq => .eq a.delta b.delta
      else if a.ymdValid && b.ymdValid then cmpRawDateTerm op a.ymd b.ymd
      else let a' := a.fixDelta; let b' := b.fixDelta
        match op with | .lt => .lt a'.delta b'.delta | .eq => .eq a'.delta b'.delta := rfl

@[simp] theorem encodeDateHybrid_var (z : α) :
    encodeDateHybrid (.var z) =
      ⟨⟨.var (.dateY z), .var (.dateM z), .var (.dateD z)⟩, .const 0, true, false⟩ := rfl
@[simp] theorem encodeDateHybrid_lit (y m d : ℤ) :
    encodeDateHybrid (.lit y m d : SharpDateExpr α) =
      ⟨⟨.const y, .const m, .const d⟩, .const (rawDateToEpoch ⟨y, m, d⟩), true, true⟩ := rfl
@[simp] theorem encodeDateHybrid_addPeriod (d : SharpDateExpr α) (p : PeriodExpr) :
    encodeDateHybrid (.addPeriod d p) =
      hybridAddPeriodTerm (encodeDateHybrid d) (evalPeriodExpr p) := rfl
@[simp] theorem encodeDateHybrid_subPeriod (d : SharpDateExpr α) (p : PeriodExpr) :
    encodeDateHybrid (.subPeriod d p) =
      hybridAddPeriodTerm (encodeDateHybrid d) (-(evalPeriodExpr p)) := rfl

@[simp] theorem encodeIntHybrid_lit (n : ℤ) :
    encodeIntHybrid (.lit n : SharpIntExpr α) = .const n := rfl
@[simp] theorem encodeIntHybrid_var (x : α) : encodeIntHybrid (.var x) = .var (.intVar x) := rfl
@[simp] theorem encodeIntHybrid_add (e₁ e₂ : SharpIntExpr α) :
    encodeIntHybrid (.add e₁ e₂) = .add (encodeIntHybrid e₁) (encodeIntHybrid e₂) := rfl
@[simp] theorem encodeIntHybrid_sub (e₁ e₂ : SharpIntExpr α) :
    encodeIntHybrid (.sub e₁ e₂) = .sub (encodeIntHybrid e₁) (encodeIntHybrid e₂) := rfl
@[simp] theorem encodeIntHybrid_neg (e : SharpIntExpr α) :
    encodeIntHybrid (.neg e) = .neg (encodeIntHybrid e) := rfl
@[simp] theorem encodeIntHybrid_mulLeft (k : ℤ) (e : SharpIntExpr α) :
    encodeIntHybrid (.mulLeft k e) = .smul k (encodeIntHybrid e) := rfl
@[simp] theorem encodeIntHybrid_mulRight (e : SharpIntExpr α) (k : ℤ) :
    encodeIntHybrid (.mulRight e k) = .smul k (encodeIntHybrid e) := rfl
@[simp] theorem encodeIntHybrid_field_year (d : SharpDateExpr α) :
    encodeIntHybrid (.field d .year) = (encodeDateHybrid d).fixYmd.ymd.y := rfl
@[simp] theorem encodeIntHybrid_field_month (d : SharpDateExpr α) :
    encodeIntHybrid (.field d .month) = (encodeDateHybrid d).fixYmd.ymd.m := rfl
@[simp] theorem encodeIntHybrid_field_day (d : SharpDateExpr α) :
    encodeIntHybrid (.field d .day) = (encodeDateHybrid d).fixYmd.ymd.d := rfl

@[simp] theorem encodeBodyHybrid_tt : encodeBodyHybrid (.tt : SharpConstraint α) = .tt := rfl
@[simp] theorem encodeBodyHybrid_ff : encodeBodyHybrid (.ff : SharpConstraint α) = .ff := rfl
@[simp] theorem encodeBodyHybrid_var (y : α) : encodeBodyHybrid (.var y) = .bvar y := rfl
@[simp] theorem encodeBodyHybrid_not (c : SharpConstraint α) :
    encodeBodyHybrid (.not c) = .not (encodeBodyHybrid c) := rfl
@[simp] theorem encodeBodyHybrid_and (c₁ c₂ : SharpConstraint α) :
    encodeBodyHybrid (.and c₁ c₂) = .and (encodeBodyHybrid c₁) (encodeBodyHybrid c₂) := rfl
@[simp] theorem encodeBodyHybrid_or (c₁ c₂ : SharpConstraint α) :
    encodeBodyHybrid (.or c₁ c₂) = .or (encodeBodyHybrid c₁) (encodeBodyHybrid c₂) := rfl
@[simp] theorem encodeBodyHybrid_imp (c₁ c₂ : SharpConstraint α) :
    encodeBodyHybrid (.imp c₁ c₂) = .imp (encodeBodyHybrid c₁) (encodeBodyHybrid c₂) := rfl
@[simp] theorem encodeBodyHybrid_beq (c₁ c₂ : SharpConstraint α) :
    encodeBodyHybrid (.beq c₁ c₂) = .biff (encodeBodyHybrid c₁) (encodeBodyHybrid c₂) := rfl
@[simp] theorem encodeBodyHybrid_bne (c₁ c₂ : SharpConstraint α) :
    encodeBodyHybrid (.bne c₁ c₂) = .not (.biff (encodeBodyHybrid c₁) (encodeBodyHybrid c₂)) := rfl
@[simp] theorem encodeBodyHybrid_cmpInt_lt (e₁ e₂ : SharpIntExpr α) :
    encodeBodyHybrid (.cmpInt .lt e₁ e₂) = .lt (encodeIntHybrid e₁) (encodeIntHybrid e₂) := rfl
@[simp] theorem encodeBodyHybrid_cmpInt_eq (e₁ e₂ : SharpIntExpr α) :
    encodeBodyHybrid (.cmpInt .eq e₁ e₂) = .eq (encodeIntHybrid e₁) (encodeIntHybrid e₂) := rfl
@[simp] theorem encodeBodyHybrid_cmpDate (op : SharpCmpOp) (d₁ d₂ : SharpDateExpr α) :
    encodeBodyHybrid (.cmpDate op d₁ d₂) =
      hybridCmpTerm op (encodeDateHybrid d₁) (encodeDateHybrid d₂) := rfl

theorem encodeHybrid_eq (C : SharpConstraint α) :
    encodeHybrid C = .and (naiveDateVarConstraints C.dateVars) (encodeBodyHybrid C) := rfl

@[simp] theorem encodeDateHybridInitEpoch_var (z : α) :
    encodeDateHybridInitEpoch (.var z) =
      ⟨⟨.const 2000, .const 3, .const 1⟩, .var (.dateDelta z), false, true⟩ := rfl
@[simp] theorem encodeDateHybridInitEpoch_lit (y m d : ℤ) :
    encodeDateHybridInitEpoch (.lit y m d : SharpDateExpr α) =
      ⟨⟨.const y, .const m, .const d⟩, .const (rawDateToEpoch ⟨y, m, d⟩), true, true⟩ := rfl
@[simp] theorem encodeDateHybridInitEpoch_addPeriod (d : SharpDateExpr α) (p : PeriodExpr) :
    encodeDateHybridInitEpoch (.addPeriod d p) =
      hybridAddPeriodTerm (encodeDateHybridInitEpoch d) (evalPeriodExpr p) := rfl
@[simp] theorem encodeDateHybridInitEpoch_subPeriod (d : SharpDateExpr α) (p : PeriodExpr) :
    encodeDateHybridInitEpoch (.subPeriod d p) =
      hybridAddPeriodTerm (encodeDateHybridInitEpoch d) (-(evalPeriodExpr p)) := rfl

@[simp] theorem encodeIntHybridInitEpoch_lit (n : ℤ) :
    encodeIntHybridInitEpoch (.lit n : SharpIntExpr α) = .const n := rfl
@[simp] theorem encodeIntHybridInitEpoch_var (x : α) :
    encodeIntHybridInitEpoch (.var x) = .var (.intVar x) := rfl
@[simp] theorem encodeIntHybridInitEpoch_add (e₁ e₂ : SharpIntExpr α) :
    encodeIntHybridInitEpoch (.add e₁ e₂) =
      .add (encodeIntHybridInitEpoch e₁) (encodeIntHybridInitEpoch e₂) := rfl
@[simp] theorem encodeIntHybridInitEpoch_sub (e₁ e₂ : SharpIntExpr α) :
    encodeIntHybridInitEpoch (.sub e₁ e₂) =
      .sub (encodeIntHybridInitEpoch e₁) (encodeIntHybridInitEpoch e₂) := rfl
@[simp] theorem encodeIntHybridInitEpoch_neg (e : SharpIntExpr α) :
    encodeIntHybridInitEpoch (.neg e) = .neg (encodeIntHybridInitEpoch e) := rfl
@[simp] theorem encodeIntHybridInitEpoch_mulLeft (k : ℤ) (e : SharpIntExpr α) :
    encodeIntHybridInitEpoch (.mulLeft k e) = .smul k (encodeIntHybridInitEpoch e) := rfl
@[simp] theorem encodeIntHybridInitEpoch_mulRight (e : SharpIntExpr α) (k : ℤ) :
    encodeIntHybridInitEpoch (.mulRight e k) = .smul k (encodeIntHybridInitEpoch e) := rfl
@[simp] theorem encodeIntHybridInitEpoch_field_year (d : SharpDateExpr α) :
    encodeIntHybridInitEpoch (.field d .year) = (encodeDateHybridInitEpoch d).fixYmd.ymd.y := rfl
@[simp] theorem encodeIntHybridInitEpoch_field_month (d : SharpDateExpr α) :
    encodeIntHybridInitEpoch (.field d .month) = (encodeDateHybridInitEpoch d).fixYmd.ymd.m := rfl
@[simp] theorem encodeIntHybridInitEpoch_field_day (d : SharpDateExpr α) :
    encodeIntHybridInitEpoch (.field d .day) = (encodeDateHybridInitEpoch d).fixYmd.ymd.d := rfl

@[simp] theorem encodeHybridInitEpoch_tt :
    encodeHybridInitEpoch (.tt : SharpConstraint α) = .tt := rfl
@[simp] theorem encodeHybridInitEpoch_ff :
    encodeHybridInitEpoch (.ff : SharpConstraint α) = .ff := rfl
@[simp] theorem encodeHybridInitEpoch_var (y : α) : encodeHybridInitEpoch (.var y) = .bvar y := rfl
@[simp] theorem encodeHybridInitEpoch_not (c : SharpConstraint α) :
    encodeHybridInitEpoch (.not c) = .not (encodeHybridInitEpoch c) := rfl
@[simp] theorem encodeHybridInitEpoch_and (c₁ c₂ : SharpConstraint α) :
    encodeHybridInitEpoch (.and c₁ c₂) =
      .and (encodeHybridInitEpoch c₁) (encodeHybridInitEpoch c₂) := rfl
@[simp] theorem encodeHybridInitEpoch_or (c₁ c₂ : SharpConstraint α) :
    encodeHybridInitEpoch (.or c₁ c₂) =
      .or (encodeHybridInitEpoch c₁) (encodeHybridInitEpoch c₂) := rfl
@[simp] theorem encodeHybridInitEpoch_imp (c₁ c₂ : SharpConstraint α) :
    encodeHybridInitEpoch (.imp c₁ c₂) =
      .imp (encodeHybridInitEpoch c₁) (encodeHybridInitEpoch c₂) := rfl
@[simp] theorem encodeHybridInitEpoch_beq (c₁ c₂ : SharpConstraint α) :
    encodeHybridInitEpoch (.beq c₁ c₂) =
      .biff (encodeHybridInitEpoch c₁) (encodeHybridInitEpoch c₂) := rfl
@[simp] theorem encodeHybridInitEpoch_bne (c₁ c₂ : SharpConstraint α) :
    encodeHybridInitEpoch (.bne c₁ c₂) =
      .not (.biff (encodeHybridInitEpoch c₁) (encodeHybridInitEpoch c₂)) := rfl
@[simp] theorem encodeHybridInitEpoch_cmpInt_lt (e₁ e₂ : SharpIntExpr α) :
    encodeHybridInitEpoch (.cmpInt .lt e₁ e₂) =
      .lt (encodeIntHybridInitEpoch e₁) (encodeIntHybridInitEpoch e₂) := rfl
@[simp] theorem encodeHybridInitEpoch_cmpInt_eq (e₁ e₂ : SharpIntExpr α) :
    encodeHybridInitEpoch (.cmpInt .eq e₁ e₂) =
      .eq (encodeIntHybridInitEpoch e₁) (encodeIntHybridInitEpoch e₂) := rfl
@[simp] theorem encodeHybridInitEpoch_cmpDate (op : SharpCmpOp) (d₁ d₂ : SharpDateExpr α) :
    encodeHybridInitEpoch (.cmpDate op d₁ d₂) =
      hybridCmpTerm op (encodeDateHybridInitEpoch d₁) (encodeDateHybridInitEpoch d₂) := rfl

theorem alphaBetaAddPeriodTerm_eq (ab : AlphaBetaTerm V B) (pv : Period) :
    alphaBetaAddPeriodTerm ab pv =
      let α'' : LIATerm V B := .add ab.alpha (.const (12 * pv.years + pv.months))
      let β''' : LIATerm V B :=
        .add (minTerm ab.beta (.sub (dimAlphaTerm α'') (.const 1))) (.const pv.days)
      let cond := validAlphaBetaFormula α'' β'''
      let fb := epochToAlphaBetaTerm (alphaBetaToEpochTerm α'' β''')
      ⟨.ite cond α'' fb.1, .ite cond β''' fb.2⟩ := rfl

@[simp] theorem encodeDateAlphaBeta_var (z : α) :
    encodeDateAlphaBeta (.var z) = ⟨.var (.dateAlpha z), .var (.dateBeta z)⟩ := rfl
@[simp] theorem encodeDateAlphaBeta_lit (y m d : ℤ) :
    encodeDateAlphaBeta (.lit y m d : SharpDateExpr α) =
      ⟨.const (rawDateToAlphaBeta ⟨y, m, d⟩).1, .const (rawDateToAlphaBeta ⟨y, m, d⟩).2⟩ := rfl
@[simp] theorem encodeDateAlphaBeta_addPeriod (d : SharpDateExpr α) (p : PeriodExpr) :
    encodeDateAlphaBeta (.addPeriod d p) =
      alphaBetaAddPeriodTerm (encodeDateAlphaBeta d) (evalPeriodExpr p) := rfl
@[simp] theorem encodeDateAlphaBeta_subPeriod (d : SharpDateExpr α) (p : PeriodExpr) :
    encodeDateAlphaBeta (.subPeriod d p) =
      alphaBetaAddPeriodTerm (encodeDateAlphaBeta d) (-(evalPeriodExpr p)) := rfl

@[simp] theorem encodeIntAlphaBeta_lit (n : ℤ) :
    encodeIntAlphaBeta (.lit n : SharpIntExpr α) = .const n := rfl
@[simp] theorem encodeIntAlphaBeta_var (x : α) :
    encodeIntAlphaBeta (.var x) = .var (.intVar x) := rfl
@[simp] theorem encodeIntAlphaBeta_add (e₁ e₂ : SharpIntExpr α) :
    encodeIntAlphaBeta (.add e₁ e₂) = .add (encodeIntAlphaBeta e₁) (encodeIntAlphaBeta e₂) := rfl
@[simp] theorem encodeIntAlphaBeta_sub (e₁ e₂ : SharpIntExpr α) :
    encodeIntAlphaBeta (.sub e₁ e₂) = .sub (encodeIntAlphaBeta e₁) (encodeIntAlphaBeta e₂) := rfl
@[simp] theorem encodeIntAlphaBeta_neg (e : SharpIntExpr α) :
    encodeIntAlphaBeta (.neg e) = .neg (encodeIntAlphaBeta e) := rfl
@[simp] theorem encodeIntAlphaBeta_mulLeft (k : ℤ) (e : SharpIntExpr α) :
    encodeIntAlphaBeta (.mulLeft k e) = .smul k (encodeIntAlphaBeta e) := rfl
@[simp] theorem encodeIntAlphaBeta_mulRight (e : SharpIntExpr α) (k : ℤ) :
    encodeIntAlphaBeta (.mulRight e k) = .smul k (encodeIntAlphaBeta e) := rfl
@[simp] theorem encodeIntAlphaBeta_field_year (d : SharpDateExpr α) :
    encodeIntAlphaBeta (.field d .year) =
      .add (.const 2000) (.ediv (.add (encodeDateAlphaBeta d).alpha (.const 2)) 12) := rfl
@[simp] theorem encodeIntAlphaBeta_field_month (d : SharpDateExpr α) :
    encodeIntAlphaBeta (.field d .month) =
      .add (.emod (.add (encodeDateAlphaBeta d).alpha (.const 2)) 12) (.const 1) := rfl
@[simp] theorem encodeIntAlphaBeta_field_day (d : SharpDateExpr α) :
    encodeIntAlphaBeta (.field d .day) = .add (encodeDateAlphaBeta d).beta (.const 1) := rfl

@[simp] theorem encodeBodyAlphaBeta_tt : encodeBodyAlphaBeta (.tt : SharpConstraint α) = .tt := rfl
@[simp] theorem encodeBodyAlphaBeta_ff : encodeBodyAlphaBeta (.ff : SharpConstraint α) = .ff := rfl
@[simp] theorem encodeBodyAlphaBeta_var (y : α) : encodeBodyAlphaBeta (.var y) = .bvar y := rfl
@[simp] theorem encodeBodyAlphaBeta_not (c : SharpConstraint α) :
    encodeBodyAlphaBeta (.not c) = .not (encodeBodyAlphaBeta c) := rfl
@[simp] theorem encodeBodyAlphaBeta_and (c₁ c₂ : SharpConstraint α) :
    encodeBodyAlphaBeta (.and c₁ c₂) = .and (encodeBodyAlphaBeta c₁) (encodeBodyAlphaBeta c₂) := rfl
@[simp] theorem encodeBodyAlphaBeta_or (c₁ c₂ : SharpConstraint α) :
    encodeBodyAlphaBeta (.or c₁ c₂) = .or (encodeBodyAlphaBeta c₁) (encodeBodyAlphaBeta c₂) := rfl
@[simp] theorem encodeBodyAlphaBeta_imp (c₁ c₂ : SharpConstraint α) :
    encodeBodyAlphaBeta (.imp c₁ c₂) = .imp (encodeBodyAlphaBeta c₁) (encodeBodyAlphaBeta c₂) := rfl
@[simp] theorem encodeBodyAlphaBeta_beq (c₁ c₂ : SharpConstraint α) :
    encodeBodyAlphaBeta (.beq c₁ c₂) =
      .biff (encodeBodyAlphaBeta c₁) (encodeBodyAlphaBeta c₂) := rfl
@[simp] theorem encodeBodyAlphaBeta_bne (c₁ c₂ : SharpConstraint α) :
    encodeBodyAlphaBeta (.bne c₁ c₂) =
      .not (.biff (encodeBodyAlphaBeta c₁) (encodeBodyAlphaBeta c₂)) := rfl
@[simp] theorem encodeBodyAlphaBeta_cmpInt_lt (e₁ e₂ : SharpIntExpr α) :
    encodeBodyAlphaBeta (.cmpInt .lt e₁ e₂) =
      .lt (encodeIntAlphaBeta e₁) (encodeIntAlphaBeta e₂) := rfl
@[simp] theorem encodeBodyAlphaBeta_cmpInt_eq (e₁ e₂ : SharpIntExpr α) :
    encodeBodyAlphaBeta (.cmpInt .eq e₁ e₂) =
      .eq (encodeIntAlphaBeta e₁) (encodeIntAlphaBeta e₂) := rfl
@[simp] theorem encodeBodyAlphaBeta_cmpDate_lt (d₁ d₂ : SharpDateExpr α) :
    encodeBodyAlphaBeta (.cmpDate .lt d₁ d₂) =
      let a := encodeDateAlphaBeta d₁; let b := encodeDateAlphaBeta d₂
      .or (.lt a.alpha b.alpha) (.and (.eq a.alpha b.alpha) (.lt a.beta b.beta)) := rfl
@[simp] theorem encodeBodyAlphaBeta_cmpDate_eq (d₁ d₂ : SharpDateExpr α) :
    encodeBodyAlphaBeta (.cmpDate .eq d₁ d₂) =
      let a := encodeDateAlphaBeta d₁; let b := encodeDateAlphaBeta d₂
      .and (.eq a.alpha b.alpha) (.eq a.beta b.beta) := rfl

@[simp] theorem alphaBetaDateVarConstraints_nil :
    alphaBetaDateVarConstraints ([] : List α) = .tt := rfl
@[simp] theorem alphaBetaDateVarConstraints_cons (z : α) (t : List α) :
    alphaBetaDateVarConstraints (z :: t) =
      .and (validAlphaBetaFormula (.var (.dateAlpha z)) (.var (.dateBeta z)))
        (alphaBetaDateVarConstraints t) := rfl

theorem encodeAlphaBeta_eq (C : SharpConstraint α) :
    encodeAlphaBeta C = .and (alphaBetaDateVarConstraints C.dateVars) (encodeBodyAlphaBeta C) := rfl

@[simp] theorem encode_naive (C : SharpConstraint α) : encode .naive C = encodeNaive C := rfl
@[simp] theorem encode_epoch (C : SharpConstraint α) : encode .epoch C = encodeEpoch C := rfl
@[simp] theorem encode_hybrid (C : SharpConstraint α) : encode .hybrid C = encodeHybrid C := rfl
@[simp] theorem encode_hybridInitEpoch (C : SharpConstraint α) :
    encode .hybridInitEpoch C = encodeHybridInitEpoch C := rfl
@[simp] theorem encode_alphaBeta (C : SharpConstraint α) :
    encode .alphaBeta C = encodeAlphaBeta C := rfl

theorem eval_eq_evalFormula (C : SharpConstraint α) (E : Env α) (ε : EncodingStrategy) :
    eval C E ε = evalFormula (envToLIA E) (encode ε C) := rfl

end EncodingsAPI

end Papers.arxiv_2605_25180
