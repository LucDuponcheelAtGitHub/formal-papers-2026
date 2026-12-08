module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Takayuki Kuriyama, "Additive Bases from Primitive Dyck Words: Regular Underapproximations,
Motzkin Coding, and Digit Lifting", arXiv:2607.23521 (v1), https://arxiv.org/abs/2607.23521.
Original paper copyright (c) 2026 Takayuki Kuriyama, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2607_23521.Prerequisites.NumberTheory.AsymptoticBasis.DigitLifting
public import Papers.arxiv_2607_23521.MotzkinCoding
public import Papers.arxiv_2607_23521.FiniteCertificates

/-!
# Digit Lifting, Regular Underapproximation, and Covering Multiples of Four

This module formalizes the digit-lifting mechanism, the regular underapproximation `R` of the
primitive Dyck language `D_P` together with an explicit seven-state deterministic finite automaton
witnessing its regularity, the corresponding regular base-`4` family `E`, the finite certificate
bridge, and the six-summand covering theorem for multiples of `4` at least `100`
(`arXiv:2607.23521v1`). All declarations live in `namespace Papers.arxiv_2607_23521`.

## Main declarations

- `interval_digit_lifting`, `base4_digit_lifting`, `tail_propagation`: paper-facing
  instantiations of interval digit lifting, base-`4` digit lifting, and tail propagation from a
  finite seed interval.
- `constructiveTailRep`, `constructiveTailRep_def`, `constructiveTail_stages_le_real`,
  `constructiveTail_stages_le_ceil`, `constructiveTail_stages_isBigO`,
  `constructiveTail_work_isBigO`: computable base-`4` recursive tail-representation algorithm and
  logarithmic stage and digit-update complexity bounds.
- `regLanguage`, `regLanguage_def`, `mem_regLanguage_iff`, `regMidLanguage`, `regMidLanguage_def`,
  `mem_regMidLanguage_iff`, `regMidLanguage_le_motzkinLanguage`,
  `mem_regLanguage_iff_blockMorphism`, `regLanguage_eq_blockMorphism`,
  `regLanguage_le_primitiveDyckLanguage`: regular language `R = 11(01 | 10)*00`, its block-coding
  characterization `R = φ({[3]} * {1, 2}* * {[0]})`, and inclusion `R ≤ D_P`.
- `RegState`, `instFintypeRegState`, `regDFAStep`, `regDFA`, `regDFA_accepts`,
  `regLanguage_isRegular`: explicit seven-state DFA accepting `regLanguage` and proof of
  `regLanguage.IsRegular`.
- `EsetPos`, `EsetPos_def`, `mem_EsetPos_iff`, `Eset`, `Eset_def`, `mem_Eset_iff`,
  `zero_mem_Eset`, `EsetPos_subset_Eset`, `three_mem_EsetPos`, `three_le_of_mem_EsetPos`,
  `pos_of_mem_EsetPos`, `zero_notMem_EsetPos`, `EsetPos_eq_sdiff_zero`, `EsetPos_subset_Pset`,
  `binLangVal_regLanguage_eq`, `four_mul_Eset_subset_NpD`, `four_mul_add_one_mem_EsetPos`,
  `four_mul_add_two_mem_EsetPos`, `EsetPos_digit_closure`, `not_Eset_digit_closure`: the regular
  base-`4` family `E`, positive subfamily `E^+`, binary valuation identity, and base-`4` digit
  closure.
- `A0Set_subset_Eset`, `BSet_subset_EsetPos`, `ASet_subset_EsetPos`, `CSet_subset_EsetPos`,
  `Icc_25_217_subset_six_Eset`, `Icc_218_877_subset_six_EsetPos`, `Icc_25_877_subset_six_Eset`:
  inclusions of the finite certificate generator sets into `E` and `E^+` and assembled finite
  covering intervals `[25, 217] ⊆ 6 • E`, `[218, 877] ⊆ 6 • E^+`, and `[25, 877] ⊆ 6 • E`.
- `Ici_218_subset_six_EsetPos`, `Ici_25_subset_six_Eset`, `four_mul_mem_six_NpD_of_ge_100`,
  `repCount_le_six_of_dvd_four_of_ge_100`: tail covering `[218, ∞) ⊆ 6 • E^+`, full covering
  `[25, ∞) ⊆ 6 • E`, and the six-summand bound for every multiple of `4` at least `100`.

## Source correspondence

- `primitive_dyck_tkuriyama_arxiv.tex` (`arXiv:2607.23521v1`):
  - Section 4 (, lines 558–667):
    (`interval_digit_lifting`),  (`base4_digit_lifting`),
     (`tail_propagation`),
    (`constructiveTailRep`, `constructiveTail_stages_le_real`, `constructiveTail_stages_le_ceil`,
    `constructiveTail_stages_isBigO`, `constructiveTail_work_isBigO`).
  - Section 4.1 (lines 668–815): `regLanguage`, `regMidLanguage`,
    `regMidLanguage_le_motzkinLanguage`, `regLanguage_eq_blockMorphism`,
    `regLanguage_le_primitiveDyckLanguage`, `regDFA`, `regLanguage_isRegular`, `EsetPos`, `Eset`,
    `EsetPos_subset_Pset`, `binLangVal_regLanguage_eq`, `\eqref{eq:4E}`
    (`four_mul_Eset_subset_NpD`), `\eqref{eq:Eclosure}` (`EsetPos_digit_closure`),
     (`A0Set_subset_Eset`, `BSet_subset_EsetPos`, `ASet_subset_EsetPos`,
    `CSet_subset_EsetPos`, `Icc_25_217_subset_six_Eset`, `Icc_218_877_subset_six_EsetPos`,
    `Icc_25_877_subset_six_Eset`),  (`Ici_218_subset_six_EsetPos`,
    `Ici_25_subset_six_Eset`), and the corollary for multiples of `4` at least `100`
    (`four_mul_mem_six_NpD_of_ge_100`, `repCount_le_six_of_dvd_four_of_ge_100`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_23521

open scoped Pointwise Computability

/-! ### 1. Digit Lifting and Constructive Tail Propagation -/

/-- Interval digit lifting on `ℤ`: if `((b * ·) '' A) + Set.Icc α β ⊆ A` with `α ≤ β`, then for
every `k ≥ 1` and `m ∈ k • A`, `[b * m + k * α, b * m + k * β] ⊆ k • A`. -/
theorem interval_digit_lifting {b α β : ℤ} (hαβ : α ≤ β) {A : Set ℤ}
    (hA : ((b * ·) '' A) + Set.Icc α β ⊆ A) {k : ℕ} (hk : 1 ≤ k) {m : ℤ}
    (hm : m ∈ k • A) :
    Set.Icc (b * m + (k : ℤ) * α) (b * m + (k : ℤ) * β) ⊆ k • A :=
  Set.Icc_add_mul_subset_nsmul_int hαβ hA hk hm

/-- Base-`4` digit lifting on `ℕ`: if `((4 * ·) '' A) + ({1, 2} : Set ℕ) ⊆ A`, then for every
`k ≥ 1` and `m ∈ k • A`, `[4 * m + k, 4 * m + 2 * k] ⊆ k • A`. -/
theorem base4_digit_lifting {k : ℕ} (hk : 1 ≤ k) {A : Set ℕ}
    (hA : ((4 * ·) '' A) + ({1, 2} : Set ℕ) ⊆ A) {m : ℕ} (hm : m ∈ k • A) :
    Set.Icc (4 * m + k) (4 * m + 2 * k) ⊆ k • A :=
  Set.Icc_four_mul_subset_nsmul_nat hA hk hm

/-- Tail propagation from a finite seed interval in base `4`: for `k ≥ 3` and `M ≥ 1`, if
`((4 * ·) '' A) + ({1, 2} : Set ℕ) ⊆ A` and `[M, 4 * M + k - 1] ⊆ k • A`, then
`[M, ∞) ⊆ k • A`. -/
theorem tail_propagation {k M : ℕ} (hk : 3 ≤ k) (hM : 1 ≤ M) {A : Set ℕ}
    (hA : ((4 * ·) '' A) + ({1, 2} : Set ℕ) ⊆ A)
    (hseed : Set.Icc M (4 * M + k - 1) ⊆ k • A) :
    Set.Ici M ⊆ k • A :=
  Set.Ici_subset_nsmul_four_of_Icc_subset hk hM hA hseed

/-- Constructive recursive tail-representation algorithm in base `4`: given `k ≥ 3`, `M ≥ 1`,
digit closure `((4 * ·) '' A) + ({1, 2} : Set ℕ) ⊆ A`, and a stored `k`-term representation table
on `[M, 4 * M + k - 1]`, constructs a `k`-term representation in `A` for every `n ≥ M`. -/
def constructiveTailRep (k M : ℕ) (hk : 3 ≤ k) (hM : 1 ≤ M) (A : Set ℕ)
    (hA : ((4 * ·) '' A) + ({1, 2} : Set ℕ) ⊆ A)
    (seed : ∀ n, M ≤ n → n ≤ 4 * M + k - 1 →
      { f : Fin k → ℕ // (∀ i, f i ∈ A) ∧ ∑ i, f i = n })
    (n : ℕ) (hn : M ≤ n) :
    { f : Fin k → ℕ // (∀ i, f i ∈ A) ∧ ∑ i, f i = n } :=
  Nat.digitLiftingTailRep 4 k M (by decide) (by omega) hk hM A
    (fun a ha ↦ ((Set.digitClosureTwo_iff_forall 4 A).mp hA a ha).1)
    (fun a ha ↦ ((Set.digitClosureTwo_iff_forall 4 A).mp hA a ha).2)
    seed n hn

/-- Definitional equality for `constructiveTailRep`. -/
theorem constructiveTailRep_def (k M : ℕ) (hk : 3 ≤ k) (hM : 1 ≤ M) (A : Set ℕ)
    (hA : ((4 * ·) '' A) + ({1, 2} : Set ℕ) ⊆ A)
    (seed : ∀ n, M ≤ n → n ≤ 4 * M + k - 1 →
      { f : Fin k → ℕ // (∀ i, f i ∈ A) ∧ ∑ i, f i = n })
    (n : ℕ) (hn : M ≤ n) :
    constructiveTailRep k M hk hM A hA seed n hn =
      Nat.digitLiftingTailRep 4 k M (by decide) (by omega) hk hM A
        (fun a ha ↦ ((Set.digitClosureTwo_iff_forall 4 A).mp hA a ha).1)
        (fun a ha ↦ ((Set.digitClosureTwo_iff_forall 4 A).mp hA a ha).2)
        seed n hn :=
  rfl

/-- Real logarithmic stage bound for base-`4` constructive tail representations: for `k ≥ 3`,
`M ≥ 1`, and `n ≥ M`, the total number of stages is at most `1 + log(n / M) / log 4`. -/
theorem constructiveTail_stages_le_real {k M n : ℕ} (hk : 3 ≤ k) (hM : 1 ≤ M) (hMn : M ≤ n) :
    ((1 + Nat.digitLiftingStages 4 k M n : ℕ) : ℝ) ≤
      1 + Real.log ((n : ℝ) / (M : ℝ)) / Real.log 4 := by
  simpa using Nat.one_add_digitLiftingStages_le_real (b := 4) (by decide) (by omega) hM hMn

/-- Ceiling logarithmic stage bound for base-`4` constructive tail representations: for `k ≥ 3`,
`M ≥ 1`, and `n ≥ M`, the total number of stages is at most `1 + ⌈log(n / M) / log 4⌉₊`. -/
theorem constructiveTail_stages_le_ceil {k M n : ℕ} (hk : 3 ≤ k) (hM : 1 ≤ M) (hMn : M ≤ n) :
    1 + Nat.digitLiftingStages 4 k M n ≤
      1 + ⌈Real.log ((n : ℝ) / (M : ℝ)) / Real.log 4⌉₊ := by
  have hreal := constructiveTail_stages_le_real hk hM hMn
  have hceil : Real.log ((n : ℝ) / (M : ℝ)) / Real.log 4 ≤
      (⌈Real.log ((n : ℝ) / (M : ℝ)) / Real.log 4⌉₊ : ℝ) := Nat.le_ceil _
  exact_mod_cast (show ((1 + Nat.digitLiftingStages 4 k M n : ℕ) : ℝ) ≤
      ((1 + ⌈Real.log ((n : ℝ) / (M : ℝ)) / Real.log 4⌉₊ : ℕ) : ℝ) by
    push_cast at hreal ⊢
    linarith)

/-- Asymptotic `O(log (n / M))` bound on the number of recursive stages in base `4`. -/
theorem constructiveTail_stages_isBigO {k M : ℕ} (hk : 3 ≤ k) (hM : 1 ≤ M) :
    (fun n : ℕ ↦ ((1 + Nat.digitLiftingStages 4 k M n : ℕ) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.log ((n : ℝ) / (M : ℝ))) :=
  Nat.isBigO_one_add_digitLiftingStages (b := 4) (by decide) (by omega) hM

/-- Asymptotic `O(k * log (n / M))` bound on the total number of digit-map updates in base `4`. -/
theorem constructiveTail_work_isBigO {k M : ℕ} (hk : 3 ≤ k) (hM : 1 ≤ M) :
    (fun n : ℕ ↦ ((k * (1 + Nat.digitLiftingStages 4 k M n) : ℕ) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (k : ℝ) * Real.log ((n : ℝ) / (M : ℝ))) :=
  Nat.isBigO_mul_one_add_digitLiftingStages (b := 4) (by decide) (by omega) hM

/-! ### 2. Regular Underapproximation `R` and Explicit Seven-State DFA -/

/-- The regular underapproximation `R = 11(01 | 10)*00` of the primitive Dyck language. -/
def regLanguage : Language DyckStep :=
  ({[DyckStep.U, DyckStep.U]} : Language DyckStep) *
    ({[DyckStep.D, DyckStep.U]} + {[DyckStep.U, DyckStep.D]})∗ *
    {[DyckStep.D, DyckStep.D]}

/-- Definitional equality for `regLanguage`. -/
theorem regLanguage_def :
    regLanguage =
      ({[DyckStep.U, DyckStep.U]} : Language DyckStep) *
        ({[DyckStep.D, DyckStep.U]} + {[DyckStep.U, DyckStep.D]})∗ *
        {[DyckStep.D, DyckStep.D]} :=
  rfl

/-- Membership characterization for `regLanguage`. -/
theorem mem_regLanguage_iff {w : List DyckStep} :
    w ∈ regLanguage ↔
      ∃ m ∈ ({[DyckStep.D, DyckStep.U]} + {[DyckStep.U, DyckStep.D]} : Language DyckStep)∗,
        w = [DyckStep.U, DyckStep.U] ++ m ++ [DyckStep.D, DyckStep.D] := by
  rw [regLanguage_def, Language.mem_mul]
  constructor
  · rintro ⟨a, ha, y, hy, rfl⟩
    obtain rfl : y = [DyckStep.D, DyckStep.D] := hy
    rcases Language.mem_mul.mp ha with ⟨x, hx, m, hm, rfl⟩
    obtain rfl : x = [DyckStep.U, DyckStep.U] := hx
    exact ⟨m, hm, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨[DyckStep.U, DyckStep.U] ++ m, Language.append_mem_mul rfl hm,
      [DyckStep.D, DyckStep.D], rfl, rfl⟩

/-- The base-`4` digit language `{1, 2}*` of words over `Fin 4` whose digits lie in `{1, 2}`. -/
def regMidLanguage : Language (Fin 4) :=
  {w : List (Fin 4) | ∀ d ∈ w, d = 1 ∨ d = 2}

/-- Definitional equality for `regMidLanguage`. -/
theorem regMidLanguage_def :
    regMidLanguage = {w : List (Fin 4) | ∀ d ∈ w, d = 1 ∨ d = 2} :=
  rfl

/-- Membership characterization for `regMidLanguage`. -/
@[simp, grind =]
theorem mem_regMidLanguage_iff {w : List (Fin 4)} :
    w ∈ regMidLanguage ↔ ∀ d ∈ w, d = 1 ∨ d = 2 :=
  Iff.rfl

/-- Every word over `{1, 2}` is a two-coloured Motzkin word. -/
theorem regMidLanguage_le_motzkinLanguage : regMidLanguage ≤ motzkinLanguage := by
  intro w hw
  induction w with
  | nil => exact nil_mem_motzkinLanguage
  | cons d w ih =>
    have hw' : w ∈ motzkinLanguage :=
      ih fun x hx ↦ hw x (List.mem_cons_of_mem d hx)
    rcases hw d List.mem_cons_self with rfl | rfl
    · exact cons_one_mem_motzkinLanguage_iff.mpr hw'
    · exact cons_two_mem_motzkinLanguage_iff.mpr hw'

private lemma mem_midStar_iff_blockMorphism {m : List DyckStep} :
    m ∈ ({[DyckStep.D, DyckStep.U]} + {[DyckStep.U, DyckStep.D]} : Language DyckStep)∗ ↔
      ∃ u : List (Fin 4), (∀ d ∈ u, d = 1 ∨ d = 2) ∧ m = blockMorphism u := by
  constructor
  · intro hm
    obtain ⟨L, rfl, hL⟩ := Language.mem_kstar.mp hm
    clear hm
    induction L with
    | nil => exact ⟨[], by simp, rfl⟩
    | cons x L ih =>
      obtain ⟨u, hu, hu_eq⟩ := ih fun y hy ↦ hL y (List.mem_cons_of_mem x hy)
      rcases hL x List.mem_cons_self with rfl | rfl
      · refine ⟨1 :: u, ?_, by rw [List.flatten_cons, blockMorphism_cons, blockPair_one, hu_eq]⟩
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hdu
        · exact Or.inl rfl
        · exact hu d hdu
      · refine ⟨2 :: u, ?_, by rw [List.flatten_cons, blockMorphism_cons, blockPair_two, hu_eq]⟩
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hdu
        · exact Or.inr rfl
        · exact hu d hdu
  · rintro ⟨u, hu, rfl⟩
    refine Language.mem_kstar.mpr ⟨u.map blockPair, ?_, ?_⟩
    · clear hu
      induction u with
      | nil => rfl
      | cons d u ih => simp [ih]
    · intro x hx
      obtain ⟨d, hdu, rfl⟩ := List.mem_map.mp hx
      rcases hu d hdu with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl

/-- Elementwise block-coding characterization of `regLanguage`: a word belongs to `regLanguage`
if and only if it equals `blockMorphism (3 :: (u ++ [0]))` for some word `u` over `{1, 2}`. -/
theorem mem_regLanguage_iff_blockMorphism {w : List DyckStep} :
    w ∈ regLanguage ↔
      ∃ u : List (Fin 4), (∀ d ∈ u, d = 1 ∨ d = 2) ∧ w = blockMorphism (3 :: (u ++ [0])) := by
  rw [mem_regLanguage_iff]
  constructor
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨u, hu, rfl⟩ := mem_midStar_iff_blockMorphism.mp hm
    refine ⟨u, hu, ?_⟩
    simp
  · rintro ⟨u, hu, rfl⟩
    refine ⟨blockMorphism u, mem_midStar_iff_blockMorphism.mpr ⟨u, hu, rfl⟩, ?_⟩
    simp

/-- Language-level block-coding identity
`regLanguage = blockMorphism '' ({[3]} * regMidLanguage * {[0]})`. -/
theorem regLanguage_eq_blockMorphism :
    regLanguage =
      blockMorphism ''
        ({[(3 : Fin 4)]} * regMidLanguage * {[(0 : Fin 4)]} : Language (Fin 4)) := by
  ext w
  rw [mem_regLanguage_iff_blockMorphism]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨([3] ++ u) ++ [0], ?_, by simp⟩
    change ([3] ++ u) ++ [0] ∈
      ({[(3 : Fin 4)]} * regMidLanguage * {[(0 : Fin 4)]} : Language (Fin 4))
    exact Language.append_mem_mul (Language.append_mem_mul rfl hu) rfl
  · rintro ⟨q, hq, rfl⟩
    change q ∈ ({[(3 : Fin 4)]} * regMidLanguage * {[(0 : Fin 4)]} : Language (Fin 4)) at hq
    rcases Language.mem_mul.mp hq with ⟨a, ha, y, hy, rfl⟩
    obtain rfl : y = [0] := hy
    rcases Language.mem_mul.mp ha with ⟨x, hx, u, hu, rfl⟩
    obtain rfl : x = [3] := hx
    exact ⟨u, hu, by simp⟩

/-- The regular language `regLanguage` is contained in `primitiveDyckLanguage`. -/
theorem regLanguage_le_primitiveDyckLanguage : regLanguage ≤ primitiveDyckLanguage := by
  intro w hw
  obtain ⟨u, hu, rfl⟩ := mem_regLanguage_iff_blockMorphism.mp hw
  exact mem_primitiveDyckLanguage_iff_blockMorphism.mpr
    (Or.inr ⟨u, regMidLanguage_le_motzkinLanguage hu, rfl⟩)

/-- Seven states of the deterministic finite automaton recognizing `regLanguage`. -/
inductive RegState
  | start
  | oneU
  | block
  | afterU
  | afterD
  | accept
  | dead
  deriving DecidableEq

/-- `Fintype` instance for `RegState`. -/
instance instFintypeRegState : Fintype RegState where
  elems := {.start, .oneU, .block, .afterU, .afterD, .accept, .dead}
  complete s := by cases s <;> simp

/-- Transition function for the seven-state DFA recognizing `regLanguage = 11(01 | 10)*00`. -/
def regDFAStep : RegState → DyckStep → RegState
  | .start, .U => .oneU
  | .start, .D => .dead
  | .oneU, .U => .block
  | .oneU, .D => .dead
  | .block, .U => .afterU
  | .block, .D => .afterD
  | .afterU, .U => .dead
  | .afterU, .D => .block
  | .afterD, .U => .block
  | .afterD, .D => .accept
  | .accept, _ => .dead
  | .dead, _ => .dead

/-- Explicit seven-state deterministic finite automaton recognizing `regLanguage`. -/
def regDFA : DFA DyckStep RegState where
  step := regDFAStep
  start := .start
  accept := {.accept}

private lemma regDFA_evalFrom_dead (w : List DyckStep) :
    regDFA.evalFrom .dead w = .dead := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a <;> exact ih

private lemma regDFA_evalFrom_accept_iff (w : List DyckStep) :
    regDFA.evalFrom .accept w = .accept ↔ w = [] := by
  cases w with
  | nil => simp [DFA.evalFrom]
  | cons a w =>
    have hdead : regDFA.evalFrom .accept (a :: w) = .dead := by
      change regDFA.evalFrom (regDFAStep .accept a) w = .dead
      cases a <;> exact regDFA_evalFrom_dead w
    rw [hdead]
    simp

private lemma midStar_cons_cons_iff (a b : DyckStep) (v : List DyckStep) :
    (a :: b :: v) ∈
      ({[DyckStep.D, DyckStep.U]} + {[DyckStep.U, DyckStep.D]} : Language DyckStep)∗ ↔
      ((a = DyckStep.D ∧ b = DyckStep.U) ∨ (a = DyckStep.U ∧ b = DyckStep.D)) ∧
        v ∈ ({[DyckStep.D, DyckStep.U]} + {[DyckStep.U, DyckStep.D]} : Language DyckStep)∗ := by
  simp only [mem_midStar_iff_blockMorphism]
  constructor
  · rintro ⟨u, hu, heq⟩
    cases u with
    | nil => simp at heq
    | cons d u =>
      have hu' : ∀ x ∈ u, x = 1 ∨ x = 2 := fun x hx ↦ hu x (List.mem_cons_of_mem d hx)
      rcases hu d List.mem_cons_self with rfl | rfl
      · simp only [blockMorphism_cons, blockPair_one, List.cons_append, List.nil_append,
          List.cons.injEq] at heq
        exact ⟨Or.inl ⟨heq.1, heq.2.1⟩, u, hu', heq.2.2⟩
      · simp only [blockMorphism_cons, blockPair_two, List.cons_append, List.nil_append,
          List.cons.injEq] at heq
        exact ⟨Or.inr ⟨heq.1, heq.2.1⟩, u, hu', heq.2.2⟩
  · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, u, hu, rfl⟩
    · refine ⟨1 :: u, ?_, by simp⟩
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hdu
      · exact Or.inl rfl
      · exact hu d hdu
    · refine ⟨2 :: u, ?_, by simp⟩
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hdu
      · exact Or.inr rfl
      · exact hu d hdu

private lemma singleton_notMem_midStar (x : DyckStep) :
    [x] ∉ ({[DyckStep.D, DyckStep.U]} + {[DyckStep.U, DyckStep.D]} : Language DyckStep)∗ := by
  intro hm
  obtain ⟨u, _, hu⟩ := mem_midStar_iff_blockMorphism.mp hm
  have hlen := congrArg List.length hu
  simp at hlen
  omega

private lemma regDFA_evalFrom_block_iff (w : List DyckStep) :
    regDFA.evalFrom .block w = .accept ↔
      ∃ m ∈ ({[DyckStep.D, DyckStep.U]} + {[DyckStep.U, DyckStep.D]} : Language DyckStep)∗,
        w = m ++ [DyckStep.D, DyckStep.D] := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    match w with
    | [] =>
      constructor
      · intro h; simp [DFA.evalFrom] at h
      · rintro ⟨m, _, hm⟩; have := congrArg List.length hm; simp at this
    | [a] =>
      constructor
      · intro h; cases a <;> simp [DFA.evalFrom, regDFA, regDFAStep] at h
      · rintro ⟨m, _, hm⟩; have := congrArg List.length hm; simp at this
    | a :: b :: v =>
      have hlen_v : v.length < n := by simp at hn; omega
      cases a <;> cases b
      · -- U, U
        have hstep : regDFA.evalFrom .block (DyckStep.U :: DyckStep.U :: v) = .dead :=
          regDFA_evalFrom_dead v
        rw [hstep]
        constructor
        · intro h; cases h
        · rintro ⟨m, hm, hm_eq⟩
          cases m with
          | nil => simp at hm_eq
          | cons x m' =>
            cases m' with
            | nil => exact (singleton_notMem_midStar x hm).elim
            | cons y m'' =>
              simp only [List.cons_append, List.cons.injEq] at hm_eq
              obtain ⟨rfl, rfl, _⟩ := hm_eq
              have hpair := (midStar_cons_cons_iff DyckStep.U DyckStep.U m'').mp hm
              simp at hpair
      · -- U, D
        change regDFA.evalFrom .block v = .accept ↔ _
        rw [ih v.length hlen_v v rfl]
        constructor
        · rintro ⟨m, hm, rfl⟩
          exact ⟨DyckStep.U :: DyckStep.D :: m,
            (midStar_cons_cons_iff DyckStep.U DyckStep.D m).mpr ⟨Or.inr ⟨rfl, rfl⟩, hm⟩, rfl⟩
        · rintro ⟨m, hm, hm_eq⟩
          cases m with
          | nil => simp at hm_eq
          | cons x m' =>
            cases m' with
            | nil => exact (singleton_notMem_midStar x hm).elim
            | cons y m'' =>
              simp only [List.cons_append, List.cons.injEq] at hm_eq
              obtain ⟨rfl, rfl, hv⟩ := hm_eq
              exact ⟨m'', ((midStar_cons_cons_iff DyckStep.U DyckStep.D m'').mp hm).2, hv⟩
      · -- D, U
        change regDFA.evalFrom .block v = .accept ↔ _
        rw [ih v.length hlen_v v rfl]
        constructor
        · rintro ⟨m, hm, rfl⟩
          exact ⟨DyckStep.D :: DyckStep.U :: m,
            (midStar_cons_cons_iff DyckStep.D DyckStep.U m).mpr ⟨Or.inl ⟨rfl, rfl⟩, hm⟩, rfl⟩
        · rintro ⟨m, hm, hm_eq⟩
          cases m with
          | nil => simp at hm_eq
          | cons x m' =>
            cases m' with
            | nil => exact (singleton_notMem_midStar x hm).elim
            | cons y m'' =>
              simp only [List.cons_append, List.cons.injEq] at hm_eq
              obtain ⟨rfl, rfl, hv⟩ := hm_eq
              exact ⟨m'', ((midStar_cons_cons_iff DyckStep.D DyckStep.U m'').mp hm).2, hv⟩
      · -- D, D
        change regDFA.evalFrom .accept v = .accept ↔ _
        rw [regDFA_evalFrom_accept_iff]
        constructor
        · rintro rfl
          exact ⟨[], Language.nil_mem_kstar _, rfl⟩
        · rintro ⟨m, hm, hm_eq⟩
          cases m with
          | nil => simpa using hm_eq
          | cons x m' =>
            cases m' with
            | nil => exact (singleton_notMem_midStar x hm).elim
            | cons y m'' =>
              simp only [List.cons_append, List.cons.injEq] at hm_eq
              obtain ⟨rfl, rfl, _⟩ := hm_eq
              have hpair := (midStar_cons_cons_iff DyckStep.D DyckStep.D m'').mp hm
              simp at hpair

/-- The explicit seven-state automaton `regDFA` accepts precisely `regLanguage`. -/
theorem regDFA_accepts : regDFA.accepts = regLanguage := by
  ext w
  rw [DFA.mem_accepts, mem_regLanguage_iff]
  change regDFA.evalFrom .start w = .accept ↔ _
  match w with
  | [] =>
    constructor
    · intro h; simp [DFA.evalFrom] at h
    · rintro ⟨m, _, hm⟩; simp at hm
  | [a] =>
    constructor
    · intro h; cases a <;> simp [DFA.evalFrom, regDFA, regDFAStep] at h
    · rintro ⟨m, _, hm⟩; have := congrArg List.length hm; simp at this
  | a :: b :: v =>
    cases a <;> cases b
    · -- U, U
      change regDFA.evalFrom .block v = .accept ↔ _
      rw [regDFA_evalFrom_block_iff]
      simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and]
    · -- U, D
      have hdead : regDFA.evalFrom .start (DyckStep.U :: DyckStep.D :: v) = .dead :=
        regDFA_evalFrom_dead v
      rw [hdead]
      simp
    · -- D, U
      have hdead : regDFA.evalFrom .start (DyckStep.D :: DyckStep.U :: v) = .dead :=
        regDFA_evalFrom_dead v
      rw [hdead]
      simp
    · -- D, D
      have hdead : regDFA.evalFrom .start (DyckStep.D :: DyckStep.D :: v) = .dead :=
        regDFA_evalFrom_dead v
      rw [hdead]
      simp

/-- The language `regLanguage` is regular. -/
theorem regLanguage_isRegular : regLanguage.IsRegular :=
  ⟨RegState, instFintypeRegState, regDFA, regDFA_accepts⟩

/-! ### 3. Regular Base-4 Family `E` and Digit Closure -/

/-- The positive regular base-`4` family `E^+ = {[3 ε₁ … εⱼ]_4 : j ≥ 0, εᵢ ∈ {1, 2}}`. -/
def EsetPos : Set ℕ :=
  {n : ℕ | ∃ u : List (Fin 4), (∀ d ∈ u, d = 1 ∨ d = 2) ∧ quadVal (3 :: u) = n}

/-- Definitional equality for `EsetPos`. -/
theorem EsetPos_def :
    EsetPos = {n : ℕ | ∃ u : List (Fin 4), (∀ d ∈ u, d = 1 ∨ d = 2) ∧ quadVal (3 :: u) = n} :=
  rfl

/-- Membership characterization for `EsetPos`. -/
@[simp, grind =]
theorem mem_EsetPos_iff {n : ℕ} :
    n ∈ EsetPos ↔ ∃ u : List (Fin 4), (∀ d ∈ u, d = 1 ∨ d = 2) ∧ quadVal (3 :: u) = n :=
  Iff.rfl

/-- The regular base-`4` family `E = {0} ∪ E^+`. -/
def Eset : Set ℕ :=
  insert 0 EsetPos

/-- Definitional equality for `Eset`. -/
theorem Eset_def : Eset = insert 0 EsetPos :=
  rfl

/-- Membership characterization for `Eset`. -/
@[simp, grind =]
theorem mem_Eset_iff {n : ℕ} : n ∈ Eset ↔ n = 0 ∨ n ∈ EsetPos :=
  Set.mem_insert_iff

/-- `0` belongs to `Eset`. -/
theorem zero_mem_Eset : 0 ∈ Eset :=
  Set.mem_insert 0 EsetPos

/-- `EsetPos` is contained in `Eset`. -/
theorem EsetPos_subset_Eset : EsetPos ⊆ Eset :=
  Set.subset_insert 0 EsetPos

/-- `3` belongs to `EsetPos` (via the empty suffix `u = []`). -/
theorem three_mem_EsetPos : 3 ∈ EsetPos :=
  ⟨[], by simp, by decide⟩

/-- Every element of `EsetPos` belongs to the halved primitive Dyck family `Pset`. -/
theorem EsetPos_subset_Pset : EsetPos ⊆ Pset := by
  rintro n ⟨u, hu, rfl⟩
  exact mem_Pset_iff_exists_motzkin.mpr ⟨u, regMidLanguage_le_motzkinLanguage hu, rfl⟩

/-- Every element of `EsetPos` is at least `3`. -/
theorem three_le_of_mem_EsetPos {n : ℕ} (hn : n ∈ EsetPos) : 3 ≤ n :=
  three_le_of_mem_Pset (EsetPos_subset_Pset hn)

/-- Every element of `EsetPos` is strictly positive. -/
theorem pos_of_mem_EsetPos {n : ℕ} (hn : n ∈ EsetPos) : 0 < n := by
  have := three_le_of_mem_EsetPos hn
  omega

/-- `0` does not belong to `EsetPos`. -/
theorem zero_notMem_EsetPos : 0 ∉ EsetPos :=
  fun h ↦ by have := pos_of_mem_EsetPos h; omega

/-- Removing `0` from `Eset` recovers `EsetPos`. -/
theorem EsetPos_eq_sdiff_zero : EsetPos = Eset \ {0} := by
  ext n
  simp only [Set.mem_sdiff, mem_Eset_iff, Set.mem_singleton_iff]
  constructor
  · intro hn
    exact ⟨Or.inr hn, (pos_of_mem_EsetPos hn).ne'⟩
  · rintro ⟨rfl | hn, hne⟩
    · exact (hne rfl).elim
    · exact hn

/-- Binary valuation of the regular underapproximation:
`binLangVal regLanguage = (4 * ·) '' EsetPos`. -/
theorem binLangVal_regLanguage_eq : binLangVal regLanguage = (4 * ·) '' EsetPos := by
  ext n
  simp only [mem_binLangVal_iff, mem_regLanguage_iff_blockMorphism, Set.mem_image,
    mem_EsetPos_iff]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨quadVal (3 :: u), ⟨u, hu, rfl⟩, ?_⟩
    rw [binVal_blockMorphism, ← List.cons_append, quadVal_append_singleton]
    simp [mul_comm]
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨blockMorphism (3 :: (u ++ [0])), ⟨u, hu, rfl⟩, ?_⟩
    rw [binVal_blockMorphism, ← List.cons_append, quadVal_append_singleton]
    simp [mul_comm]

/-- Multiplying the regular family `E` by `4` lands inside `NpD`. -/
theorem four_mul_Eset_subset_NpD : (4 * ·) '' Eset ⊆ NpD := by
  rintro _ ⟨e, he, rfl⟩
  rcases mem_Eset_iff.mp he with rfl | hePos
  · exact zero_mem_NpD
  · exact (mem_Pset_iff.mp (EsetPos_subset_Pset hePos)).1

/-- If `e ∈ EsetPos`, then `4 * e + 1 ∈ EsetPos`. -/
theorem four_mul_add_one_mem_EsetPos {e : ℕ} (he : e ∈ EsetPos) : 4 * e + 1 ∈ EsetPos := by
  obtain ⟨u, hu, rfl⟩ := he
  refine ⟨u ++ [1], ?_, ?_⟩
  · intro d hd
    rcases List.mem_append.mp hd with hdu | hd1
    · exact hu d hdu
    · exact Or.inl (List.mem_singleton.mp hd1)
  · rw [← List.cons_append, quadVal_append_singleton]
    simp [mul_comm]

/-- If `e ∈ EsetPos`, then `4 * e + 2 ∈ EsetPos`. -/
theorem four_mul_add_two_mem_EsetPos {e : ℕ} (he : e ∈ EsetPos) : 4 * e + 2 ∈ EsetPos := by
  obtain ⟨u, hu, rfl⟩ := he
  refine ⟨u ++ [2], ?_, ?_⟩
  · intro d hd
    rcases List.mem_append.mp hd with hdu | hd2
    · exact hu d hdu
    · exact Or.inr (List.mem_singleton.mp hd2)
  · rw [← List.cons_append, quadVal_append_singleton]
    simp [mul_comm]

/-- Base-`4` digit closure of `EsetPos`: `((4 * ·) '' EsetPos) + ({1, 2} : Set ℕ) ⊆ EsetPos`. -/
theorem EsetPos_digit_closure : ((4 * ·) '' EsetPos) + ({1, 2} : Set ℕ) ⊆ EsetPos :=
  (Set.digitClosureTwo_iff_forall 4 EsetPos).mpr fun _ he ↦
    ⟨four_mul_add_one_mem_EsetPos he, four_mul_add_two_mem_EsetPos he⟩

/-- Unlike `EsetPos`, the zero-augmented family `Eset` fails base-`4` digit closure because
`0 ∈ Eset` would force `1 ∈ Eset`. -/
theorem not_Eset_digit_closure : ¬ (((4 * ·) '' Eset) + ({1, 2} : Set ℕ) ⊆ Eset) := by
  intro hcl
  have h1 : 1 ∈ Eset :=
    by simpa using ((Set.digitClosureTwo_iff_forall 4 Eset).mp hcl 0 zero_mem_Eset).1
  rcases mem_Eset_iff.mp h1 with h0 | hpos
  · omega
  · have := three_le_of_mem_EsetPos hpos
    omega

/-! ### 4. Finite Certificate Inclusions and Six-Summand Covering -/

private lemma add_nsmul_subset_nsmul {X Y S : Set ℕ} {a b : ℕ}
    (hX : X ⊆ S) (hY : Y ⊆ S) : a • X + b • Y ⊆ (a + b) • S := by
  rw [add_nsmul]
  exact Set.add_subset_add (Set.nsmul_subset_nsmul_left hX) (Set.nsmul_subset_nsmul_left hY)

private lemma thirteen_mem_EsetPos : 13 ∈ EsetPos :=
  four_mul_add_one_mem_EsetPos three_mem_EsetPos

private lemma fourteen_mem_EsetPos : 14 ∈ EsetPos :=
  four_mul_add_two_mem_EsetPos three_mem_EsetPos

private lemma fiftyThree_mem_EsetPos : 53 ∈ EsetPos :=
  four_mul_add_one_mem_EsetPos thirteen_mem_EsetPos

private lemma fiftyFour_mem_EsetPos : 54 ∈ EsetPos :=
  four_mul_add_two_mem_EsetPos thirteen_mem_EsetPos

private lemma fiftySeven_mem_EsetPos : 57 ∈ EsetPos :=
  four_mul_add_one_mem_EsetPos fourteen_mem_EsetPos

private lemma fiftyEight_mem_EsetPos : 58 ∈ EsetPos :=
  four_mul_add_two_mem_EsetPos fourteen_mem_EsetPos

/-- The small regular seed set `A0Set = {0, 3, 13, 14}` is contained in `Eset`. -/
theorem A0Set_subset_Eset : A0Set ⊆ Eset := by
  intro x hx
  simp only [mem_A0Set] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact zero_mem_Eset
  · exact EsetPos_subset_Eset three_mem_EsetPos
  · exact EsetPos_subset_Eset thirteen_mem_EsetPos
  · exact EsetPos_subset_Eset fourteen_mem_EsetPos

/-- The auxiliary regular set `BSet = {53, 54, 57, 58}` is contained in `EsetPos`. -/
theorem BSet_subset_EsetPos : BSet ⊆ EsetPos := by
  intro x hx
  simp only [mem_BSet] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact fiftyThree_mem_EsetPos
  · exact fiftyFour_mem_EsetPos
  · exact fiftySeven_mem_EsetPos
  · exact fiftyEight_mem_EsetPos

/-- The positive regular seed set `ASet = {3, 13, 14, 53, 54, 57, 58}` is contained in `EsetPos`.
-/
theorem ASet_subset_EsetPos : ASet ⊆ EsetPos := by
  intro x hx
  simp only [mem_ASet] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact three_mem_EsetPos
  · exact thirteen_mem_EsetPos
  · exact fourteen_mem_EsetPos
  · exact fiftyThree_mem_EsetPos
  · exact fiftyFour_mem_EsetPos
  · exact fiftySeven_mem_EsetPos
  · exact fiftyEight_mem_EsetPos

/-- The auxiliary regular set `CSet = {213, 214, 217, 218, 229, 230, 233, 234}` is contained in
`EsetPos`. -/
theorem CSet_subset_EsetPos : CSet ⊆ EsetPos := by
  intro x hx
  simp only [mem_CSet] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact four_mul_add_one_mem_EsetPos fiftyThree_mem_EsetPos
  · exact four_mul_add_two_mem_EsetPos fiftyThree_mem_EsetPos
  · exact four_mul_add_one_mem_EsetPos fiftyFour_mem_EsetPos
  · exact four_mul_add_two_mem_EsetPos fiftyFour_mem_EsetPos
  · exact four_mul_add_one_mem_EsetPos fiftySeven_mem_EsetPos
  · exact four_mul_add_two_mem_EsetPos fiftySeven_mem_EsetPos
  · exact four_mul_add_one_mem_EsetPos fiftyEight_mem_EsetPos
  · exact four_mul_add_two_mem_EsetPos fiftyEight_mem_EsetPos

/-- Finite lower covering for the regular family: `Set.Icc 25 217 ⊆ 6 • Eset`. -/
theorem Icc_25_217_subset_six_Eset : Set.Icc 25 217 ⊆ 6 • Eset := by
  have hB : BSet ⊆ Eset := BSet_subset_EsetPos.trans EsetPos_subset_Eset
  intro n hn
  rw [Set.mem_Icc] at hn
  by_cases h1 : n ≤ 62
  · exact Set.nsmul_subset_nsmul_left A0Set_subset_Eset (Icc_25_62_subset_six_A0 ⟨hn.1, h1⟩)
  · by_cases h2 : n ≤ 128
    · have hmem := Icc_56_128_subset_B_add_five_A0 ⟨by omega, h2⟩
      rw [← one_nsmul BSet] at hmem
      exact add_nsmul_subset_nsmul hB A0Set_subset_Eset hmem
    · by_cases h3 : n ≤ 172
      · exact add_nsmul_subset_nsmul hB A0Set_subset_Eset
          (Icc_106_172_subset_two_B_add_four_A0 ⟨by omega, h3⟩)
      · by_cases h4 : n ≤ 216
        · exact add_nsmul_subset_nsmul hB A0Set_subset_Eset
            (Icc_159_216_subset_three_B_add_three_A0 ⟨by omega, h4⟩)
        · exact add_nsmul_subset_nsmul hB A0Set_subset_Eset
            (Icc_212_260_subset_four_B_add_two_A0 ⟨by omega, by omega⟩)

/-- Finite seed covering for the positive regular family: `Set.Icc 218 877 ⊆ 6 • EsetPos`. -/
theorem Icc_218_877_subset_six_EsetPos : Set.Icc 218 877 ⊆ 6 • EsetPos := by
  intro n hn
  rw [Set.mem_Icc] at hn
  by_cases h1 : n ≤ 260
  · exact Set.nsmul_subset_nsmul_left ASet_subset_EsetPos (Icc_218_260_subset_six_A ⟨hn.1, h1⟩)
  · by_cases h2 : n ≤ 524
    · have hmem := Icc_258_524_subset_C_add_five_A ⟨by omega, h2⟩
      rw [← one_nsmul CSet] at hmem
      exact add_nsmul_subset_nsmul CSet_subset_EsetPos ASet_subset_EsetPos hmem
    · by_cases h3 : n ≤ 700
      · exact add_nsmul_subset_nsmul CSet_subset_EsetPos ASet_subset_EsetPos
          (Icc_446_700_subset_two_C_add_four_A ⟨by omega, h3⟩)
      · by_cases h4 : n ≤ 876
        · exact add_nsmul_subset_nsmul CSet_subset_EsetPos ASet_subset_EsetPos
            (Icc_648_876_subset_three_C_add_three_A ⟨by omega, h4⟩)
        · exact add_nsmul_subset_nsmul CSet_subset_EsetPos ASet_subset_EsetPos
            (Icc_858_1052_subset_four_C_add_two_A ⟨by omega, by omega⟩)

/-- Combined finite covering for the regular family: `Set.Icc 25 877 ⊆ 6 • Eset`. -/
theorem Icc_25_877_subset_six_Eset : Set.Icc 25 877 ⊆ 6 • Eset := by
  intro n hn
  rw [Set.mem_Icc] at hn
  by_cases h : n ≤ 217
  · exact Icc_25_217_subset_six_Eset ⟨hn.1, h⟩
  · exact Set.nsmul_subset_nsmul_left EsetPos_subset_Eset
      (Icc_218_877_subset_six_EsetPos ⟨by omega, hn.2⟩)

/-- Tail covering for the positive regular family: every `n ≥ 218` belongs to `6 • EsetPos`. -/
theorem Ici_218_subset_six_EsetPos : Set.Ici 218 ⊆ 6 • EsetPos :=
  tail_propagation (k := 6) (M := 218) (by decide) (by decide) EsetPos_digit_closure
    Icc_218_877_subset_six_EsetPos

/-- Every integer `n ≥ 25` belongs to `6 • Eset`. -/
theorem Ici_25_subset_six_Eset : Set.Ici 25 ⊆ 6 • Eset := by
  intro n hn
  rw [Set.mem_Ici] at hn
  by_cases h : n ≤ 217
  · exact Icc_25_217_subset_six_Eset ⟨hn, h⟩
  · exact Set.nsmul_subset_nsmul_left EsetPos_subset_Eset
      (Ici_218_subset_six_EsetPos (by omega : 218 ≤ n))

private lemma mul_mem_nsmul_image {c k n : ℕ} {S : Set ℕ} (hn : n ∈ k • S) :
    c * n ∈ k • ((c * ·) '' S) := by
  rw [Set.mem_nsmul_iff_exists_fin_sum] at hn ⊢
  obtain ⟨f, hf, rfl⟩ := hn
  exact ⟨fun i ↦ c * f i, fun i ↦ ⟨f i, hf i, rfl⟩, (Finset.mul_sum _ _ _).symm⟩

/-- Every multiple of `4` at least `100` belongs to `6 • NpD`. -/
theorem four_mul_mem_six_NpD_of_ge_100 {N : ℕ} (h4 : 4 ∣ N) (h100 : 100 ≤ N) :
    N ∈ 6 • NpD := by
  obtain ⟨n, rfl⟩ := h4
  have hn : n ∈ 6 • Eset := Ici_25_subset_six_Eset (by omega : 25 ≤ n)
  exact Set.nsmul_subset_nsmul_left four_mul_Eset_subset_NpD (mul_mem_nsmul_image hn)

/-- Every multiple of `4` at least `100` is a sum of at most six positive primitive Dyck numbers.
-/
theorem repCount_le_six_of_dvd_four_of_ge_100 {N : ℕ} (h4 : 4 ∣ N) (h100 : 100 ≤ N) :
    repCount N ≤ 6 := by
  have heven : Even N := by
    obtain ⟨n, rfl⟩ := h4
    exact ⟨2 * n, by ring⟩
  exact (repCount_le_iff_mem_nsmul_NpD heven 6).mpr (four_mul_mem_six_NpD_of_ge_100 h4 h100)

end Papers.arxiv_2607_23521
