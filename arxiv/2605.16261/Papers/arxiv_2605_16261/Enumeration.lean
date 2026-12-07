module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Milovanov, "Limit on the
   computational power of $\mathrm{C}$-random strings", arXiv:2605.16261v2,
   https://arxiv.org/abs/2605.16261v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16261.KolmogorovPrelims
import CslibFrontier.Foundations.Data.BitString.ShortWords
import CslibFrontier.Foundations.Data.Set.Card
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Nat.Log

/-!
# Canonical Enumeration, Marker Strings, Tail Bounds, and Busy Beaver Cutoff (`arXiv:2605.16261`)

This module formalizes the tower sequence (`a₀ = 1`, `a_{i+1} = 2^{a_i}`), the canonical
deduplicated enumeration `baseVTable` of pairs `(x, k)` witnessing `C_V(x) ≤ k` for the base
universal decompressor `baseV`, the last marker pair `lastPair n` (encoded as `wPair n`) and step
`lastPairStep n`, and proves:

* **Proposition `prop:wn_complexity`**: `C_V(w_n | n) = n - O(1)`.
* **Proposition `prop:tail_bound_overview`**: if `n < u` and `C_V(u | n) ≤ C`, then
  `Rest(n, u) ≤ 2^{u - n + O(1)}`.
* **Corollary `cor:exp_gap`**: `Rest(n, 2^n) ≤ c₁ · 2^{2^n - n}`.
* **Proposition `prop:computability`**: `approxK T b a` is primitive recursive and equals
  `K(a | b)` whenever `T ≥ lastPairStep n` and `|a| + |b| < n / 2` (for sufficiently large `n`).

## Main definitions

* `Papers.«arxiv-2605.16261».tower`, `towerIdx`, `towerFloor`: tower sequence and floor map.
* `Papers.«arxiv-2605.16261».baseVEnumCand`, `baseVTable`, `baseVTableNew`: canonical enumeration
  of `{(x, k) | C_V(x) ≤ k}`.
* `Papers.«arxiv-2605.16261».lastPairStep`, `lastPair`, `wPair`, `lastString`: last enumerated
  pair/string of complexity at most `n`.
* `Papers.«arxiv-2605.16261».restPairs`, `restCount`, `restStrings`: tail of the enumeration after
  `lastPairStep n`.
* `Papers.«arxiv-2605.16261».approxK`, `computeKFromMarker`: computable prefix-complexity evaluator
  using the marker cutoff.
-/

public section

namespace Papers.arxiv_2605_16261

open Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Encodable

/-! ### `Primrec` combinators -/

/-- Deciding a primitive recursive predicate is primitive recursive. -/
theorem primrec_decide_of_pred {α : Type*} [Primcodable α] {p : α → Prop}
    [DecidablePred p] (hp : PrimrecPred p) : Primrec fun a ↦ decide (p a) :=
  (Primrec.ite hp (Primrec.const true) (Primrec.const false)).of_eq fun a ↦ by
    by_cases h : p a <;> simp [h]

/-- List membership is a primitive recursive relation. -/
theorem primrecRel_list_mem {α : Type*} [Primcodable α] :
    PrimrecRel fun (x : α) (L : List α) ↦ x ∈ L := by
  classical
  have hstep : Primrec fun arg : (α × List α) × (Bool × α) ↦
      arg.2.1 || decide (arg.2.2 = arg.1.1) := by
    have heq : Primrec fun arg : (α × List α) × (Bool × α) ↦ decide (arg.2.2 = arg.1.1) :=
      primrec_decide_of_pred (Primrec.eq.comp (Primrec.snd.comp Primrec.snd)
        (Primrec.fst.comp Primrec.fst))
    exact Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const true))
      (Primrec.const true) heq |>.of_eq fun arg ↦ by cases arg.2.1 <;> simp
  have hstep₂ : Primrec₂ fun (arg : α × List α) (sb : Bool × α) ↦
      sb.1 || decide (sb.2 = arg.1) :=
    Primrec₂.mk hstep
  have hfold : Primrec fun arg : α × List α ↦
      arg.2.foldl (fun acc y ↦ acc || decide (y = arg.1)) false :=
    (Primrec.list_foldl Primrec.snd (Primrec.const false) hstep₂).of_eq fun _ ↦ rfl
  refine (Primrec.eq.comp hfold (Primrec.const true)).of_eq fun ⟨x, L⟩ ↦ ?_
  have haux : ∀ (b : Bool) (xs : List α),
      (xs.foldl (fun acc y ↦ acc || decide (y = x)) b = true) ↔ (b = true ∨ x ∈ xs) := by
    intro b xs
    induction xs generalizing b with
    | nil => simp
    | cons a tl ih =>
      rw [List.foldl_cons, ih]
      by_cases ha : a = x <;> cases b <;> simp [ha, Ne.symm]
  simpa using (haux false L)

/-! ### Tower sequence `a_0 = 1, a_{i+1} = 2^{a_i}` -/

/-- The tower sequence `a₀ = 1`, `a_{i+1} = 2^{a_i}` (`arXiv:2605.16261`, §3.3). -/
def tower : ℕ → ℕ
  | 0 => 1
  | i + 1 => 2 ^ tower i

/-- `tower 0 = 1`. -/
theorem tower_zero : tower 0 = 1 := by rfl

/-- `tower (i + 1) = 2 ^ tower i`. -/
theorem tower_succ (i : ℕ) : tower (i + 1) = 2 ^ tower i := by rfl

/-- `tower` is primitive recursive. -/
theorem primrec_tower : Primrec tower := by
  have hcons : Primrec₂ fun (_ : List ℕ) (hl : ℕ × List ℕ) ↦ 2 ^ hl.1 :=
    Primrec₂.mk <| primrec_two_pow.comp (Primrec.fst.comp Primrec.snd)
  have hval : Primrec fun L : List ℕ ↦
      match L.reverse with | [] => 1 | prev :: _ => 2 ^ prev :=
    (Primrec.list_casesOn Primrec.list_reverse (Primrec.const 1) hcons).of_eq fun L ↦ by
      cases L.reverse <;> rfl
  have hstep : Primrec₂ fun (_ : Unit) (L : List ℕ) ↦
      Option.some (match L.reverse with | [] => 1 | prev :: _ => 2 ^ prev) :=
    Primrec₂.mk <| Primrec.option_some.comp (hval.comp Primrec.snd)
  have hrec : Primrec₂ fun (_ : Unit) (n : ℕ) ↦ tower n := by
    refine Primrec.nat_strong_rec (fun (_ : Unit) (n : ℕ) ↦ tower n) hstep fun _ n ↦ ?_
    cases n with
    | zero => simp [tower]
    | succ m =>
      simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.reverse_append,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      rfl
  exact (hrec.comp (Primrec.const ()) Primrec.id).of_eq fun _ ↦ rfl

/-- `tower i > i` for every `i`. -/
theorem lt_tower (i : ℕ) : i < tower i := by
  induction i with
  | zero => decide
  | succ i ih =>
    simpa [tower] using lt_of_le_of_lt ih (Nat.lt_two_pow_self (n := tower i))

/-- `tower` is strictly monotone. -/
theorem tower_strictMono : StrictMono tower :=
  strictMono_nat_of_lt_succ fun i ↦ by simpa [tower] using Nat.lt_two_pow_self (n := tower i)

/-- `tower i ≥ 1` for every `i`. -/
theorem one_le_tower (i : ℕ) : 1 ≤ tower i :=
  Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le i) (lt_tower i))

/-- `tower i ^ Nat.log 2 (tower i) ≤ tower (i + 1)` for every `i`. -/
theorem tower_pow_log_le_tower_succ (i : ℕ) :
    tower i ^ Nat.log 2 (tower i) ≤ tower (i + 1) := by
  cases i with
  | zero => decide
  | succ j =>
    have hlog : Nat.log 2 (tower (j + 1)) = tower j := by
      simp [tower, Nat.log_pow (by decide : 1 < 2)]
    rw [hlog]
    change (2 ^ tower j) ^ tower j ≤ 2 ^ (2 ^ tower j)
    rw [← pow_mul]
    refine Nat.pow_le_pow_right (by decide) ?_
    cases j with
    | zero => decide
    | succ j =>
      cases j with
      | zero => decide
      | succ j =>
        cases j with
        | zero => decide
        | succ k =>
          have hge : 5 ≤ tower (k + 3) := by
            have := tower_strictMono.monotone (show 3 ≤ k + 3 by omega)
            have h3 : tower 3 = 16 := by decide
            omega
          have hsq : ∀ m : ℕ, 5 ≤ m → m * m ≤ 2 ^ m := by
            intro m hm
            obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
            induction r with
            | zero => decide
            | succ r ih =>
              have hprev := ih (by omega)
              have hpow : 2 ^ (r + 1 + 5) = 2 * 2 ^ (r + 5) := by
                rw [show r + 1 + 5 = (r + 5) + 1 by omega, pow_succ']
              nlinarith
          exact hsq (tower (k + 3)) hge

/-- Largest tower index `i ≤ q` with `tower i ≤ q`. -/
def towerIdx (q : ℕ) : ℕ :=
  (((List.range (q + 1)).filter fun i ↦ decide (tower i ≤ q)).reverse.head?).getD 0

/-- Unique tower element `a_i ≤ q < a_{i+1}` (for `q ≥ 1`). -/
def towerFloor (q : ℕ) : ℕ :=
  tower (towerIdx q)

/-- `towerIdx` is primitive recursive. -/
theorem primrec_towerIdx : Primrec towerIdx := by
  have hcond : PrimrecPred fun qi : ℕ × ℕ ↦ tower qi.2 ≤ qi.1 :=
    Primrec.nat_le.comp (primrec_tower.comp Primrec.snd) Primrec.fst
  have hflt : Primrec fun q : ℕ ↦
      (List.range (q + 1)).flatMap fun i ↦ if tower i ≤ q then [i] else [] :=
    Primrec.list_flatMap
      (Primrec.list_range.comp (Primrec.succ.comp Primrec.id))
      (Primrec₂.mk <| Primrec.ite hcond
        (Primrec.list_cons.comp Primrec.snd (Primrec.const [])) (Primrec.const []))
  exact (Primrec.option_getD.comp (Primrec.list_head?.comp (Primrec.list_reverse.comp hflt))
    (Primrec.const 0)).of_eq fun q ↦ by
      dsimp only [towerIdx]
      congr 3
      induction List.range (q + 1) with
      | nil => simp
      | cons a tl ih => by_cases h : tower a ≤ q <;> simp [h, ih]

/-- `towerFloor` is primitive recursive. -/
theorem primrec_towerFloor : Primrec towerFloor :=
  primrec_tower.comp primrec_towerIdx

/-- If `tower i ≤ q < tower (i + 1)`, then `towerIdx q = i`. -/
theorem towerIdx_eq_of_mem {i q : ℕ} (hlo : tower i ≤ q) (hhi : q < tower (i + 1)) :
    towerIdx q = i := by
  have hi_le : i ≤ q := le_trans (le_of_lt (lt_tower i)) hlo
  have hflt : (List.range (q + 1)).filter (fun j ↦ decide (tower j ≤ q)) = List.range (i + 1) := by
    have hsplit : List.range (q + 1) = List.range (i + 1) ++
        (List.range (q - i)).map (fun t ↦ i + 1 + t) := by
      have hlen : q + 1 = (i + 1) + (q - i) := by omega
      rw [hlen, List.range_add]
    rw [hsplit, List.filter_append]
    have h1 : (List.range (i + 1)).filter (fun j ↦ decide (tower j ≤ q)) = List.range (i + 1) := by
      refine List.filter_eq_self.mpr fun j hj ↦ ?_
      rw [List.mem_range] at hj
      exact decide_eq_true ((tower_strictMono.monotone (by omega)).trans hlo)
    have h2 : ((List.range (q - i)).map (fun t ↦ i + 1 + t)).filter
        (fun j ↦ decide (tower j ≤ q)) = [] := by
      refine List.filter_eq_nil_iff.mpr fun j hj ↦ ?_
      rw [List.mem_map] at hj
      obtain ⟨t, -, rfl⟩ := hj
      have hgt : q < tower (i + 1 + t) :=
        lt_of_lt_of_le hhi (tower_strictMono.monotone (by omega))
      simp [Nat.not_le.mpr hgt]
    rw [h1, h2, List.append_nil]
  rw [towerIdx, hflt, List.range_succ, List.reverse_append]
  simp

/-- If `tower i ≤ q < tower (i + 1)`, then `towerFloor q = tower i`. -/
theorem towerFloor_eq_of_mem {i q : ℕ} (hlo : tower i ≤ q) (hhi : q < tower (i + 1)) :
    towerFloor q = tower i := by
  rw [towerFloor, towerIdx_eq_of_mem hlo hhi]

/-- If `tower i ≤ q < (tower i) ^ Nat.log 2 (tower i)`, then `towerFloor q = tower i`. -/
theorem towerFloor_eq_of_lt_pow_log {i q : ℕ} (hlo : tower i ≤ q)
    (hhi : q < tower i ^ Nat.log 2 (tower i)) : towerFloor q = tower i :=
  towerFloor_eq_of_mem hlo (lt_of_lt_of_le hhi (tower_pow_log_le_tower_succ i))

/-! ### First missing binary string -/

/-- First string of the form `natBits i` (`i ≤ L.length`) not occurring in `L`. -/
def firstMissing (L : List (List Bool)) : List Bool :=
  (((List.range (L.length + 1)).map natBits).filter fun s ↦ !decide (s ∈ L)).head?.getD []

/-- `firstMissing` is primitive recursive. -/
theorem primrec_firstMissing : Primrec firstMissing := by
  have hmem : PrimrecPred fun Ls : List (List Bool) × List Bool ↦ Ls.2 ∈ Ls.1 :=
    primrecRel_list_mem.comp Primrec.snd Primrec.fst
  have hcand : Primrec fun L : List (List Bool) ↦ (List.range (L.length + 1)).map natBits :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp Primrec.list_length))
      (primrec_natBits.comp Primrec.snd).to₂
  have hflt : Primrec fun L : List (List Bool) ↦
      ((List.range (L.length + 1)).map natBits).flatMap fun s ↦ if s ∈ L then [] else [s] :=
    Primrec.list_flatMap hcand
      (Primrec₂.mk <| Primrec.ite hmem (Primrec.const [])
        (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))
  exact (Primrec.option_getD.comp (Primrec.list_head?.comp hflt) (Primrec.const [])).of_eq
    fun L ↦ by
      dsimp only [firstMissing]
      congr 2
      induction (List.range (L.length + 1)).map natBits with
      | nil => simp
      | cons a tl ih => by_cases h : a ∈ L <;> simp [h, ih]

/-- `firstMissing L` does not belong to `L`. -/
theorem firstMissing_not_mem (L : List (List Bool)) : firstMissing L ∉ L := by
  have hex : ∃ s ∈ (List.range (L.length + 1)).map natBits, s ∉ L := by
    by_contra hall
    push Not at hall
    have hsub : ((List.range (L.length + 1)).map natBits).toFinset ⊆ L.toFinset := by
      intro s hs
      rw [List.mem_toFinset] at hs ⊢
      exact hall s hs
    have hnodup : ((List.range (L.length + 1)).map natBits).Nodup :=
      List.nodup_range.map fun a b h ↦ by
        have := congrArg bitsToNat h
        simpa using this
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnodup, List.length_map, List.length_range] at hcard
    have hle : L.toFinset.card ≤ L.length := List.toFinset_card_le L
    omega
  set F := ((List.range (L.length + 1)).map natBits).filter fun s ↦ !decide (s ∈ L)
  have hne : F ≠ [] := by
    obtain ⟨s, hs, hns⟩ := hex
    intro hnil
    have hmem : s ∈ F := List.mem_filter.mpr ⟨hs, by simp [hns]⟩
    rw [hnil] at hmem
    cases hmem
  cases hF : F with
  | nil => exact absurd hF hne
  | cons a tl =>
    have ha : a ∈ F := by rw [hF]; exact List.mem_cons_self
    have hcond := (List.mem_filter.mp ha).2
    simpa [firstMissing, F, hF] using hcond

/-! ### Canonical enumeration of `baseV` -/

/-- Candidate stream for the canonical enumeration of `{(x, k) | C_V(x) ≤ k}`: index `s` decodes to
`(q, t)` and yields `some (x, q.length)` whenever `baseVRunFor q t = some x`. -/
def baseVEnumCand (s : ℕ) : Option (List Bool × ℕ) :=
  (decode (α := List Bool × ℕ) s).bind fun qt ↦
    (baseVRunFor qt.1 qt.2).map fun x ↦ (x, qt.1.length)

/-- `baseVEnumCand` is primitive recursive. -/
theorem primrec_baseVEnumCand : Primrec baseVEnumCand := by
  have hstep : Primrec₂ fun (_ : ℕ) (qt : List Bool × ℕ) ↦
      (baseVRunFor qt.1 qt.2).map fun x ↦ (x, qt.1.length) :=
    Primrec₂.mk <| Primrec.option_map
      (primrec₂_baseVRunFor.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec₂.mk <| Primrec.pair Primrec.snd
        (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
  exact (Primrec.option_bind Primrec.decode hstep).of_eq fun _ ↦ rfl

/-- Deduplicated prefix of the canonical enumeration of `{(x, k) | C_V(x) ≤ k}` up to step `T`. -/
def baseVTable (T : ℕ) : List (List Bool × ℕ) :=
  Nat.distinctValues baseVEnumCand T

/-- `baseVTable` is primitive recursive. -/
theorem primrec_baseVTable : Primrec baseVTable :=
  Primrec.distinctValues (f := fun _ s ↦ baseVEnumCand s)
    (primrec_baseVEnumCand.comp Primrec.snd).to₂ |>.comp (Primrec.const ()) Primrec.id
    |>.of_eq fun _ ↦ rfl

/-- `baseVTable` grows by list prefix. -/
theorem baseVTable_prefix {T₁ T₂ : ℕ} (h : T₁ ≤ T₂) : baseVTable T₁ <+: baseVTable T₂ :=
  Nat.distinctValues_prefix baseVEnumCand h

/-- `baseVTable T` has no duplicate pairs. -/
theorem nodup_baseVTable (T : ℕ) : (baseVTable T).Nodup :=
  Nat.nodup_distinctValues baseVEnumCand T

/-- Membership in `baseVTable T`. -/
theorem mem_baseVTable_iff {T : ℕ} {p : List Bool × ℕ} :
    p ∈ baseVTable T ↔ ∃ s < T, baseVEnumCand s = some p :=
  Nat.mem_distinctValues

/-- Newly added pair of `baseVTable` at step `i`, if any. -/
def baseVTableNew (i : ℕ) : Option (List Bool × ℕ) :=
  if (baseVTable (i + 1)).length = (baseVTable i).length then none
  else baseVEnumCand i

/-- `baseVTableNew` is primitive recursive. -/
theorem primrec_baseVTableNew : Primrec baseVTableNew := by
  have hcond : PrimrecPred fun i : ℕ ↦ (baseVTable (i + 1)).length = (baseVTable i).length :=
    Primrec.eq.comp
      (Primrec.list_length.comp (primrec_baseVTable.comp Primrec.succ))
      (Primrec.list_length.comp primrec_baseVTable)
  exact (Primrec.ite hcond (Primrec.const Option.none) primrec_baseVEnumCand).of_eq fun _ ↦ rfl

/-- Characterization of `baseVTableNew i = some p`. -/
theorem baseVTableNew_eq_some_iff {i : ℕ} {p : List Bool × ℕ} :
    baseVTableNew i = some p ↔ baseVEnumCand i = some p ∧ p ∉ baseVTable i := by
  unfold baseVTableNew baseVTable
  rw [Nat.distinctValues]
  cases hc : baseVEnumCand i with
  | none => simp
  | some q =>
    dsimp only
    by_cases hmem : q ∈ Nat.distinctValues baseVEnumCand i
    · simp only [hmem, ↓reduceIte, reduceCtorEq, Option.some.injEq, false_iff, not_and, not_not]
      rintro rfl
      exact hmem
    · have hne : (Nat.distinctValues baseVEnumCand i ++ [q]).length ≠
          (Nat.distinctValues baseVEnumCand i).length := by simp
      simp only [hmem, ↓reduceIte, hne, Option.some.injEq]
      exact ⟨fun h ↦ ⟨h, h ▸ hmem⟩, fun ⟨h, _⟩ ↦ h⟩

/-- `baseVTable (i + 1)` extends `baseVTable i` by `p` when `baseVTableNew i = some p`. -/
theorem baseVTable_succ_eq_append {i : ℕ} {p : List Bool × ℕ} (h : baseVTableNew i = some p) :
    baseVTable (i + 1) = baseVTable i ++ [p] := by
  obtain ⟨hc, hnot⟩ := baseVTableNew_eq_some_iff.mp h
  change Nat.distinctValues baseVEnumCand (i + 1) = _
  rw [Nat.distinctValues, hc]
  dsimp only
  simp [baseVTable] at hnot
  simp [baseVTable, hnot]

/-- When `baseVTableNew i = none`, `baseVTable (i + 1) = baseVTable i`. -/
theorem baseVTable_succ_eq_of_none {i : ℕ} (h : baseVTableNew i = none) :
    baseVTable (i + 1) = baseVTable i := by
  dsimp only [baseVTableNew] at h
  change Nat.distinctValues baseVEnumCand (i + 1) = Nat.distinctValues baseVEnumCand i
  rw [Nat.distinctValues]
  cases hc : baseVEnumCand i with
  | none => rfl
  | some q =>
    dsimp only
    by_cases hmem : q ∈ Nat.distinctValues baseVEnumCand i
    · simp [hmem]
    · have hne : (baseVTable (i + 1)).length ≠ (baseVTable i).length := by
        change (Nat.distinctValues baseVEnumCand (i + 1)).length ≠
          (Nat.distinctValues baseVEnumCand i).length
        rw [Nat.distinctValues, hc]
        simp [hmem]
      simp [hne, hc] at h

/-- Every pair appearing in `baseVTable` has a unique birth step `i`. -/
theorem existsUnique_baseVTableNew_of_mem {T : ℕ} {p : List Bool × ℕ} (hp : p ∈ baseVTable T) :
    ∃! i, i < T ∧ baseVTableNew i = some p := by
  classical
  have hex : ∃ i, i < T ∧ baseVEnumCand i = some p := mem_baseVTable_iff.mp hp
  let i₀ := Nat.find hex
  have hi₀ : i₀ < T ∧ baseVEnumCand i₀ = some p := Nat.find_spec hex
  have hnot : p ∉ baseVTable i₀ := by
    intro hmem
    obtain ⟨s, hs, hcs⟩ := mem_baseVTable_iff.mp hmem
    exact Nat.find_min hex hs ⟨lt_trans hs hi₀.1, hcs⟩
  refine ⟨i₀, ⟨hi₀.1, baseVTableNew_eq_some_iff.mpr ⟨hi₀.2, hnot⟩⟩, ?_⟩
  rintro j ⟨_, hj⟩
  rw [baseVTableNew_eq_some_iff] at hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Nat.find_min hex hlt ⟨lt_trans hlt hi₀.1, hj.1⟩
  · exact hj.2 (mem_baseVTable_iff.mpr ⟨i₀, hgt, hi₀.2⟩)

/-- If `(x, k)` appears in `baseVTable T`, then some program `q` of length `k` produces `x`. -/
theorem exists_produces_of_mem_baseVTable {T : ℕ} {x : List Bool} {k : ℕ}
    (h : (x, k) ∈ baseVTable T) : ∃ q : List Bool, q.length = k ∧ baseV.Produces q x := by
  obtain ⟨s, -, hs⟩ := mem_baseVTable_iff.mp h
  simp only [baseVEnumCand, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
  obtain ⟨⟨q, t⟩, -, x', hrun, hpair⟩ := hs
  cases hpair
  exact ⟨q, rfl, baseV_produces_iff_exists_baseVRunFor.mpr ⟨t, hrun⟩⟩

/-- If `(x, k) ∈ baseVTable T`, then `baseV.complexity x ≤ k`. -/
theorem complexity_le_of_mem_baseVTable {T : ℕ} {x : List Bool} {k : ℕ}
    (h : (x, k) ∈ baseVTable T) : baseV.complexity x ≤ k := by
  obtain ⟨q, rfl, hq⟩ := exists_produces_of_mem_baseVTable h
  have hle : (baseV.complexity x : ℕ∞) ≤ q.length := by
    rw [natCast_complexity_baseV]
    exact ecomplexity_le_length hq
  exact_mod_cast hle

/-- If `baseV.Produces q x`, then `(x, q.length)` appears in `baseVTable T` for some `T`. -/
theorem exists_mem_baseVTable_of_produces {q x : List Bool} (h : baseV.Produces q x) :
    ∃ T, (x, q.length) ∈ baseVTable T := by
  obtain ⟨t, ht⟩ := baseV_produces_iff_exists_baseVRunFor.mp h
  refine ⟨encode (q, t) + 1, mem_baseVTable_iff.mpr ⟨encode (q, t), Nat.lt_succ_self _, ?_⟩⟩
  simp [baseVEnumCand, encodek, ht]

/-- If `baseV.complexity x ≤ k`, then `(x, k') ∈ baseVTable T` for some `T` and `k' ≤ k`. -/
theorem exists_mem_baseVTable_of_complexity_le {x : List Bool} {k : ℕ}
    (h : baseV.complexity x ≤ k) :
    ∃ T, ∃ k' ≤ k, (x, k') ∈ baseVTable T := by
  obtain ⟨q, hq, hqlen⟩ := exists_length_eq_ecomplexity (ecomplexity_baseV_ne_top x)
  have hql : q.length = baseV.complexity x :=
    ENat.natCast_inj.mp (hqlen.trans (natCast_complexity_baseV x).symm)
  obtain ⟨T, hT⟩ := exists_mem_baseVTable_of_produces hq
  exact ⟨T, q.length, hql ▸ h, hT⟩

/-- All pairs `(x, k)` with `k ≤ n` that ever appear in `baseVTable`. -/
def enumeratedPairsLe (n : ℕ) : Set (List Bool × ℕ) :=
  {p | p.2 ≤ n ∧ ∃ T, p ∈ baseVTable T}

/-- The set `enumeratedPairsLe n` is finite and has cardinality strictly less than `2 ^ (n + 1)`. -/
theorem finite_and_ncard_enumeratedPairsLe_lt (n : ℕ) :
    (enumeratedPairsLe n).Finite ∧ (enumeratedPairsLe n).ncard < 2 ^ (n + 1) := by
  classical
  have hshort : ({q : List Bool | q.length < n + 1}).encard < (2 ^ (n + 1) : ℕ) := by
    have h1 := Cslib.BitString.encard_setOf_length_lt_add_one (n + 1)
    have hfin : ({q : List Bool | q.length < n + 1}).encard ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp) (le_self_add.trans_eq h1)
    rw [← ENat.add_one_le_iff hfin, h1]
    norm_cast
  have ⟨hfin_progs, hcard_progs⟩ := Set.encard_lt_coe_iff_finite_ncard_lt.mp hshort
  let S : Set (List Bool) := {q | q.length < n + 1 ∧ ∃ x, baseV.Produces q x}
  have hS_sub : S ⊆ {q : List Bool | q.length < n + 1} := fun _ h ↦ h.1
  have hS_fin : S.Finite := hfin_progs.subset hS_sub
  let f : List Bool → List Bool × ℕ := fun q ↦
    if h : ∃ x, baseV.Produces q x then (Classical.choose h, q.length) else ([], 0)
  have hsub : enumeratedPairsLe n ⊆ f '' S := by
    rintro ⟨x, k⟩ ⟨hk, T, hT⟩
    obtain ⟨q, rfl, hq⟩ := exists_produces_of_mem_baseVTable hT
    refine ⟨q, ⟨by omega, ⟨x, hq⟩⟩, ?_⟩
    have hex : ∃ y, baseV.Produces q y := ⟨x, hq⟩
    simp only [f, hex, ↓reduceDIte]
    exact Prod.ext ((Classical.choose_spec hex).unique hq) rfl
  have hfin_img : (f '' S).Finite := hS_fin.image f
  refine ⟨hfin_img.subset hsub, ?_⟩
  calc (enumeratedPairsLe n).ncard
      ≤ (f '' S).ncard := Set.ncard_le_ncard hsub hfin_img
    _ ≤ S.ncard := Set.ncard_image_le hS_fin
    _ ≤ ({q : List Bool | q.length < n + 1}).ncard := Set.ncard_le_ncard hS_sub hfin_progs
    _ < 2 ^ (n + 1) := hcard_progs

/-- The birth steps of all pairs `(x, k)` with `k ≤ n` form a nonempty finite set. -/
theorem birthStepsLe_finite_and_nonempty (n : ℕ) :
    ({i : ℕ | ∃ x k, k ≤ n ∧ baseVTableNew i = some (x, k)}).Finite ∧
      ({i : ℕ | ∃ x k, k ≤ n ∧ baseVTableNew i = some (x, k)}).Nonempty := by
  classical
  have hfin_p := (finite_and_ncard_enumeratedPairsLe_lt n).1
  let stepSet : Set ℕ := {i | ∃ x k, k ≤ n ∧ baseVTableNew i = some (x, k)}
  have hfin : stepSet.Finite := by
    let g : ℕ → List Bool × ℕ := fun i ↦ (baseVTableNew i).getD ([], 0)
    have hmap : Set.MapsTo g stepSet (enumeratedPairsLe n) := by
      rintro i ⟨x, k, hk, hi⟩
      refine ⟨?_, i + 1, ?_⟩
      · simpa [g, hi] using hk
      · have hmem : (x, k) ∈ baseVTable (i + 1) := by
          rw [baseVTable_succ_eq_append hi]; simp
        simpa [g, hi] using hmem
    have hinj : Set.InjOn g stepSet := by
      rintro i ⟨x₁, k₁, -, hi⟩ j ⟨x₂, k₂, -, hj⟩ heq
      have hp : (x₁, k₁) = (x₂, k₂) := by simpa [g, hi, hj] using heq
      cases hp
      have hmem : (x₁, k₁) ∈ baseVTable (max i j + 1) := by
        have h1 : (x₁, k₁) ∈ baseVTable (i + 1) := by rw [baseVTable_succ_eq_append hi]; simp
        exact (baseVTable_prefix (by omega)).subset h1
      obtain ⟨u, -, hu⟩ := existsUnique_baseVTableNew_of_mem hmem
      exact (hu i ⟨by omega, hi⟩).trans (hu j ⟨by omega, hj⟩).symm
    exact Set.Finite.of_finite_image (hfin_p.subset hmap.image_subset) hinj
  have hne : stepSet.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := exists_baseV_produces_nil
    obtain ⟨T, hT⟩ := exists_mem_baseVTable_of_produces hx₀
    obtain ⟨i, ⟨-, hi⟩, -⟩ := existsUnique_baseVTableNew_of_mem hT
    exact ⟨i, x₀, 0, Nat.zero_le n, by simpa using hi⟩
  exact ⟨hfin, hne⟩

/-! ### Last marker pair `lastPair n`, step `lastPairStep n`, and marker string `wPair n` -/

/-- The last enumeration step `i` at which a new pair `(x, k)` with `k ≤ n` enters `baseVTable`. -/
noncomputable def lastPairStep (n : ℕ) : ℕ :=
  ((birthStepsLe_finite_and_nonempty n).1.toFinset).max'
    (by
      obtain ⟨i, hi⟩ := (birthStepsLe_finite_and_nonempty n).2
      exact ⟨i, (birthStepsLe_finite_and_nonempty n).1.mem_toFinset.mpr hi⟩)

/-- The pair `(x_n, k_n)` entering `baseVTable` at `lastPairStep n`. -/
noncomputable def lastPair (n : ℕ) : List Bool × ℕ :=
  (baseVTableNew (lastPairStep n)).getD ([], 0)

/-- The binary-string encoding `w_n = ⟨x_n, k_n⟩` of the last marker pair (`arXiv:2605.16261`,
§3.2). -/
noncomputable def wPair (n : ℕ) : List Bool :=
  bitPair (lastPair n).1 (natBits (lastPair n).2)

/-- Defining equation for `wPair`. -/
theorem wPair_eq (n : ℕ) : wPair n = bitPair (lastPair n).1 (natBits (lastPair n).2) := by
  rfl

/-- The underlying string component of `lastPair n`. -/
noncomputable def lastString (n : ℕ) : List Bool := (lastPair n).1

/-- `baseVTableNew (lastPairStep n) = some (lastPair n)` and `(lastPair n).2 ≤ n`. -/
theorem baseVTableNew_lastPairStep (n : ℕ) :
    baseVTableNew (lastPairStep n) = some (lastPair n) ∧ (lastPair n).2 ≤ n := by
  have hmem := Finset.max'_mem ((birthStepsLe_finite_and_nonempty n).1.toFinset)
    (by
      obtain ⟨i, hi⟩ := (birthStepsLe_finite_and_nonempty n).2
      exact ⟨i, (birthStepsLe_finite_and_nonempty n).1.mem_toFinset.mpr hi⟩)
  rw [(birthStepsLe_finite_and_nonempty n).1.mem_toFinset] at hmem
  obtain ⟨x, k, hk, hi⟩ := hmem
  change baseVTableNew (lastPairStep n) = some (x, k) at hi
  have hlp : lastPair n = (x, k) := by simp [lastPair, hi]
  rw [hlp]; exact ⟨hi, hk⟩

/-- No pair `(x, k)` with `k ≤ n` enters `baseVTable` after `lastPairStep n`. -/
theorem no_new_pair_le_after_lastPairStep {n i : ℕ} {x : List Bool} {k : ℕ}
    (hi : lastPairStep n < i) (hk : k ≤ n) : baseVTableNew i ≠ some (x, k) := by
  intro heq
  have hmem : i ∈ (birthStepsLe_finite_and_nonempty n).1.toFinset :=
    (birthStepsLe_finite_and_nonempty n).1.mem_toFinset.mpr ⟨x, k, hk, heq⟩
  have hle : i ≤ lastPairStep n := Finset.le_max' _ _ hmem
  omega

/-- Every pair `(x, k)` with `k ≤ n` appearing in `baseVTable` already appears in
`baseVTable (lastPairStep n + 1)`. -/
theorem mem_baseVTable_lastPairStep_of_mem {n T : ℕ} {x : List Bool} {k : ℕ}
    (hk : k ≤ n) (h : (x, k) ∈ baseVTable T) : (x, k) ∈ baseVTable (lastPairStep n + 1) := by
  obtain ⟨i, ⟨-, hi⟩, -⟩ := existsUnique_baseVTableNew_of_mem h
  have hle : i ≤ lastPairStep n := by
    by_contra hgt
    exact no_new_pair_le_after_lastPairStep (by omega) hk hi
  have h1 : (x, k) ∈ baseVTable (i + 1) := by rw [baseVTable_succ_eq_append hi]; simp
  exact (baseVTable_prefix (by omega)).subset h1

/-- Every string `x` with `baseV.complexity x ≤ n` has a witness `(x, k)` with `k ≤ n` already in
`baseVTable (lastPairStep n + 1)`. -/
theorem mem_baseVTable_lastPairStep_of_complexity_le {n : ℕ} {x : List Bool}
    (hx : baseV.complexity x ≤ n) :
    ∃ k ≤ n, (x, k) ∈ baseVTable (lastPairStep n + 1) := by
  obtain ⟨T, k, hk, hT⟩ := exists_mem_baseVTable_of_complexity_le hx
  exact ⟨k, hk, mem_baseVTable_lastPairStep_of_mem hk hT⟩

/-- The unique step `i` at which `lastPair n` enters `baseVTable` is `lastPairStep n`. -/
theorem eq_lastPairStep_of_baseVTableNew_eq {n i : ℕ}
    (hi : baseVTableNew i = some (lastPair n)) : i = lastPairStep n := by
  have hlp := (baseVTableNew_lastPairStep n).1
  have hmem : lastPair n ∈ baseVTable (max i (lastPairStep n) + 1) := by
    have h1 : lastPair n ∈ baseVTable (lastPairStep n + 1) := by
      rw [baseVTable_succ_eq_append hlp]; simp
    exact (baseVTable_prefix (by omega)).subset h1
  obtain ⟨u, -, hu⟩ := existsUnique_baseVTableNew_of_mem hmem
  exact (hu i ⟨by omega, hi⟩).trans (hu (lastPairStep n) ⟨by omega, hlp⟩).symm

/-- Primitive recursive lookup of the last pair `(x, k)` with `k ≤ n` in `baseVTable T`. -/
def lastPairBefore (n T : ℕ) : Option (List Bool × ℕ) :=
  ((baseVTable T).filter fun p ↦ decide (p.2 ≤ n)).reverse.head?

/-- `lastPairBefore` is primitive recursive in `(n, T)`. -/
theorem primrec₂_lastPairBefore : Primrec₂ lastPairBefore := by
  have hcond : PrimrecPred fun arg : (ℕ × ℕ) × (List Bool × ℕ) ↦ arg.2.2 ≤ arg.1.1 :=
    Primrec.nat_le.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)
  have hflt : Primrec fun nT : ℕ × ℕ ↦
      (baseVTable nT.2).flatMap fun p ↦ if p.2 ≤ nT.1 then [p] else [] :=
    Primrec.list_flatMap (primrec_baseVTable.comp Primrec.snd)
      (Primrec₂.mk <| Primrec.ite hcond
        (Primrec.list_cons.comp Primrec.snd (Primrec.const [])) (Primrec.const []))
  exact Primrec₂.mk <| (Primrec.list_head?.comp (Primrec.list_reverse.comp hflt)).of_eq fun nT ↦ by
    dsimp only [lastPairBefore]
    congr 2
    induction baseVTable nT.2 with
    | nil => simp
    | cons hd tl ih => by_cases h : hd.2 ≤ nT.1 <;> simp [h, ih]

/-- For every `T > lastPairStep n`, `lastPairBefore n T = some (lastPair n)`. -/
theorem lastPairBefore_eq_of_gt {n T : ℕ} (hT : lastPairStep n < T) :
    lastPairBefore n T = some (lastPair n) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt hT)
  induction r with
  | zero =>
    have hlp := baseVTableNew_lastPairStep n
    rw [lastPairBefore, Nat.zero_add, baseVTable_succ_eq_append hlp.1, List.filter_append]
    simp [hlp.2]
  | succ r ih =>
    have hstep : lastPairStep n < r + (lastPairStep n + 1) := by omega
    have hprev := ih (by omega)
    rw [show r + 1 + (lastPairStep n + 1) = (r + (lastPairStep n + 1)) + 1 by omega]
    cases hnew : baseVTableNew (r + (lastPairStep n + 1)) with
    | none =>
      rw [lastPairBefore, baseVTable_succ_eq_of_none hnew]
      exact hprev
    | some p =>
      have hgt : n < p.2 := by
        by_contra hle
        exact no_new_pair_le_after_lastPairStep hstep (by omega) hnew
      rw [lastPairBefore, baseVTable_succ_eq_append hnew, List.filter_append]
      have hnil : [p].filter (fun q ↦ decide (q.2 ≤ n)) = [] := by
        simp [Nat.not_le.mpr hgt]
      rw [hnil, List.append_nil]
      exact hprev

/-- Primitive recursive lookup of the last step `i < T` with a new pair `(x, k)` satisfying
`k ≤ n`. -/
def lastStepBefore (n T : ℕ) : ℕ :=
  (((List.range T).filter fun i ↦
    match baseVTableNew i with
    | some p => decide (p.2 ≤ n)
    | none => false).reverse.head?).getD 0

/-- `lastStepBefore` is primitive recursive in `(n, T)`. -/
theorem primrec₂_lastStepBefore : Primrec₂ lastStepBefore := by
  have hpred : Primrec fun arg : (ℕ × ℕ) × ℕ ↦
      match baseVTableNew arg.2 with
      | some p => decide (p.2 ≤ arg.1.1)
      | none => false :=
    (Primrec.option_casesOn (primrec_baseVTableNew.comp Primrec.snd)
      (Primrec.const false)
      (Primrec₂.mk <| primrec_decide_of_pred <|
        Primrec.nat_le.comp (Primrec.snd.comp Primrec.snd)
          (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).of_eq fun arg ↦ by
        cases baseVTableNew arg.2 <;> rfl
  have hcond : PrimrecPred fun arg : (ℕ × ℕ) × ℕ ↦
      (match baseVTableNew arg.2 with
        | some p => decide (p.2 ≤ arg.1.1) | none => false) = true :=
    Primrec.eq.comp hpred (Primrec.const true)
  have hflt : Primrec fun nT : ℕ × ℕ ↦
      (List.range nT.2).flatMap fun i ↦
        if (match baseVTableNew i with | some p => decide (p.2 ≤ nT.1) | none => false) = true
        then [i] else [] :=
    Primrec.list_flatMap (Primrec.list_range.comp Primrec.snd)
      (Primrec₂.mk <| Primrec.ite hcond
        (Primrec.list_cons.comp Primrec.snd (Primrec.const [])) (Primrec.const []))
  exact Primrec₂.mk <| (Primrec.option_getD.comp
    (Primrec.list_head?.comp (Primrec.list_reverse.comp hflt)) (Primrec.const 0)).of_eq fun nT ↦ by
      dsimp only [lastStepBefore]
      congr 3
      induction List.range nT.2 with
      | nil => simp
      | cons a tl ih =>
        cases h : (match baseVTableNew a with | some p => decide (p.2 ≤ nT.1) | none => false) <;>
          simp [h, ih]

/-- For every `T > lastPairStep n`, `lastStepBefore n T = lastPairStep n`. -/
theorem lastStepBefore_eq_of_gt {n T : ℕ} (hT : lastPairStep n < T) :
    lastStepBefore n T = lastPairStep n := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt hT)
  induction r with
  | zero =>
    have hlp := baseVTableNew_lastPairStep n
    rw [lastStepBefore, Nat.zero_add, List.range_succ, List.filter_append]
    simp [hlp.1, hlp.2]
  | succ r ih =>
    have hstep : lastPairStep n < r + (lastPairStep n + 1) := by omega
    have hprev := ih (by omega)
    rw [show r + 1 + (lastPairStep n + 1) = (r + (lastPairStep n + 1)) + 1 by omega]
    rw [lastStepBefore, List.range_succ, List.filter_append]
    have hfalse : (match baseVTableNew (r + (lastPairStep n + 1)) with
        | some p => decide (p.2 ≤ n) | none => false) = false := by
      cases hnew : baseVTableNew (r + (lastPairStep n + 1)) with
      | none => rfl
      | some p =>
        have hgt : n < p.2 := by
          by_contra hle
          exact no_new_pair_le_after_lastPairStep hstep (by omega) hnew
        simp [Nat.not_le.mpr hgt]
    simp only [List.filter_cons, hfalse, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
      List.append_nil]
    exact hprev

/-! ### Proposition `prop:wn_complexity`: `C_V(w_n | n) = n - O(1)` -/

/-- Upper bound `C_V(w_n) ≤ n + O(1)` (unconditional, hence also given `n`). -/
theorem exists_complexity_baseV_wPair_le :
    ∃ c : ℕ, ∀ n : ℕ, baseV.complexity (wPair n) ≤ n + c := by
  obtain ⟨evalV, hevalV, hV⟩ := exists_partrec_baseV
  let f : List Bool →. List Bool := fun q ↦ (evalV q).map fun x ↦ bitPair x (natBits q.length)
  have hf : Partrec f :=
    Partrec.map hevalV
      (primrec₂_bitPair.comp Primrec.snd
        (primrec_natBits.comp (Primrec.list_length.comp Primrec.fst))).to_comp.to₂
  obtain ⟨c, hc⟩ := exists_complexity_baseV_le_of_partrec hf
  refine ⟨c, fun n ↦ ?_⟩
  have hlp := baseVTableNew_lastPairStep n
  have hmem : ((lastPair n).1, (lastPair n).2) ∈ baseVTable (lastPairStep n + 1) := by
    rw [baseVTable_succ_eq_append hlp.1]; simp
  obtain ⟨q, hqlen, hq⟩ := exists_produces_of_mem_baseVTable hmem
  have hmemf : wPair n ∈ f q := by
    simp only [f, Part.mem_map_iff, wPair]
    exact ⟨(lastPair n).1, (hV q _).mp hq, by rw [hqlen]⟩
  have hle := hc q (wPair n) hmemf
  have hkn := hlp.2
  omega

/-- **Proposition `prop:wn_complexity`** (`arXiv:2605.16261`, §3.2 & Appendix):
the conditional plain complexity of the last marker pair `w_n` given `n` satisfies
`|C_V(w_n | n) - n| ≤ c`. -/
theorem exists_abs_complexity_condBaseV_wPair_sub_le :
    ∃ c : ℕ, ∀ n : ℕ,
      |((condBaseV (natBits n)).complexity (wPair n) : ℤ) - n| ≤ c := by
  obtain ⟨c_up, h_up⟩ := exists_complexity_baseV_wPair_le
  obtain ⟨evalV, hevalV, hV⟩ := exists_partrec_baseV
  obtain ⟨c_drop, h_drop⟩ := exists_complexity_condBaseV_le_of_partrec₂
    (f := fun (_ : List Bool) (p : List Bool) ↦ evalV p) (hevalV.comp Computable.snd)
  obtain ⟨evalC, hevalC, hC⟩ := exists_partrec₂_condBaseV
  let findStep : (List Bool × ℕ) →. ℕ := fun xk ↦
    Nat.rfind fun i ↦ Part.some (decide (baseVTableNew i = some xk))
  have hfind : Partrec findStep := by
    refine Partrec.rfind ?_
    exact (primrec_decide_of_pred (Primrec.eq.comp (primrec_baseVTableNew.comp Primrec.snd)
      (Primrec.option_some.comp Primrec.fst))).to_comp
  let decMiss : List Bool →. List Bool := fun r ↦
    ((decodeSelfDelimiting? r : Option (List Bool × List Bool)) : Part (List Bool × List Bool)).bind
      fun cp ↦
        let n := cp.2.length + bitsToNat cp.1
        (evalC (natBits n) cp.2).bind fun w ↦
          (findStep (bitFst w, bitsToNat (bitSnd w))).map fun i ↦
            firstMissing (((baseVTable (i + 1)).filter fun p ↦ decide (p.2 ≤ n)).map Prod.fst)
  have hdecMiss : Partrec decMiss := by
    have hopt : Partrec fun r : List Bool ↦
        ((decodeSelfDelimiting? r : Option (List Bool × List Bool)) :
          Part (List Bool × List Bool)) :=
      Computable.ofOption primrec_decodeSelfDelimiting?.to_comp
    have hn : Primrec fun arg : List Bool × (List Bool × List Bool) ↦
        arg.2.2.length + bitsToNat arg.2.1 :=
      Primrec.nat_add.comp
        (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))
        (primrec_bitsToNat.comp (Primrec.fst.comp Primrec.snd))
    have hev : Partrec fun arg : List Bool × (List Bool × List Bool) ↦
        evalC (natBits (arg.2.2.length + bitsToNat arg.2.1)) arg.2.2 :=
      hevalC.comp (primrec_natBits.comp hn).to_comp (Computable.snd.comp Computable.snd)
    have hxk : Primrec fun arg : (List Bool × (List Bool × List Bool)) × List Bool ↦
        (bitFst arg.2, bitsToNat (bitSnd arg.2)) :=
      Primrec.pair (primrec_bitFst.comp Primrec.snd)
        (primrec_bitsToNat.comp (primrec_bitSnd.comp Primrec.snd))
    have hpost : Primrec fun arg : ((List Bool × (List Bool × List Bool)) × List Bool) × ℕ ↦
        firstMissing (((baseVTable (arg.2 + 1)).filter
          fun p ↦ decide (p.2 ≤ arg.1.1.2.2.length + bitsToNat arg.1.1.2.1)).map Prod.fst) := by
      have hcond : PrimrecPred fun z :
          (((List Bool × (List Bool × List Bool)) × List Bool) × ℕ) × (List Bool × ℕ) ↦
            z.2.2 ≤ z.1.1.1.2.2.length + bitsToNat z.1.1.1.2.1 :=
        Primrec.nat_le.comp (Primrec.snd.comp Primrec.snd)
          (hn.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      have hflat : Primrec fun arg : ((List Bool × (List Bool × List Bool)) × List Bool) × ℕ ↦
          (baseVTable (arg.2 + 1)).flatMap fun p ↦
            if p.2 ≤ arg.1.1.2.2.length + bitsToNat arg.1.1.2.1 then [p.1] else [] :=
        Primrec.list_flatMap (primrec_baseVTable.comp (Primrec.succ.comp Primrec.snd))
          (Primrec₂.mk <| Primrec.ite hcond
            (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.const []))
            (Primrec.const []))
      exact (primrec_firstMissing.comp hflat).of_eq fun arg ↦ by
        congr 1
        induction baseVTable (arg.2 + 1) with
        | nil => simp
        | cons hd tl ih =>
          by_cases h : hd.2 ≤ arg.1.1.2.2.length + bitsToNat arg.1.1.2.1 <;> simp [h, ih]
    exact Partrec.bind hopt (Partrec.bind hev
      (Partrec.map (hfind.comp hxk.to_comp) hpost.to_comp.to₂))
  obtain ⟨c_m, hc_m⟩ := exists_complexity_baseV_le_of_partrec hdecMiss
  have hgap : ∀ g : ℕ, 2 * c_m + 32 ≤ g → (selfDelimitingCode (natBits g)).length + c_m < g := by
    intro g hg
    have hsd : (selfDelimitingCode (natBits g)).length ≤ g.size + 2 * g.size.size + 1 := by
      rw [length_selfDelimitingCode, length_natBits]
      omega
    have hsz : ∀ m : ℕ, 4 * m.size ≤ m + 16 := by
      intro m
      by_cases hm : m ≤ 32
      · interval_cases m <;> decide
      · have hge : 6 ≤ m.size := by
          by_contra hlt
          have := Nat.size_le.mp (show m.size ≤ 5 by omega)
          omega
        have hpow : 2 ^ (m.size - 1) ≤ m := Nat.le_of_not_lt fun hlt ↦ by
          have := Nat.size_le.mpr hlt; omega
        have hlin : ∀ s : ℕ, 6 ≤ s → 4 * s ≤ 2 ^ (s - 1) + 16 := by
          intro s hs
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs
          induction k with
          | zero => decide
          | succ k ih =>
            have := ih (by omega)
            have h2 : 2 ^ (k + 1 + 6 - 1) = 2 * 2 ^ (k + 6 - 1) := by
              rw [show k + 1 + 6 - 1 = (k + 6 - 1) + 1 by omega, pow_succ']
            have hpos : 32 ≤ 2 ^ (k + 6 - 1) :=
              (by decide : 32 = 2 ^ 5).le.trans (Nat.pow_le_pow_right (by omega) (by omega))
            omega
        exact (hlin m.size hge).trans (by omega)
    have := hsz g; have := hsz g.size; omega
  let C₀ := 2 * c_m + 32
  refine ⟨max (c_up + c_drop) C₀, fun n ↦ ?_⟩
  have hupper : (condBaseV (natBits n)).complexity (wPair n) ≤ n + (c_up + c_drop) := by
    obtain ⟨q, hq, hqlen⟩ := exists_length_eq_ecomplexity (ecomplexity_baseV_ne_top (wPair n))
    have hql : q.length = baseV.complexity (wPair n) :=
      ENat.natCast_inj.mp (hqlen.trans (natCast_complexity_baseV _).symm)
    have h1 := h_drop (natBits n) q (wPair n) ((hV q _).mp hq)
    have h2 := h_up n
    omega
  have hlower : n ≤ (condBaseV (natBits n)).complexity (wPair n) + C₀ := by
    by_contra hlt
    push Not at hlt
    obtain ⟨p, hp, hplen⟩ := exists_length_eq_ecomplexity
      (ecomplexity_condBaseV_ne_top (natBits n) (wPair n))
    have hpl : p.length = (condBaseV (natBits n)).complexity (wPair n) :=
      ENat.natCast_inj.mp (hplen.trans (natCast_complexity_condBaseV _ _).symm)
    set g := n - p.length
    have hg : C₀ ≤ g := by omega
    have hn_eq : p.length + g = n := by omega
    let z := firstMissing
      (((baseVTable (lastPairStep n + 1)).filter fun p ↦ decide (p.2 ≤ n)).map Prod.fst)
    have hz_gt : n < baseV.complexity z := by
      by_contra hle
      push Not at hle
      obtain ⟨k, hk, hmem⟩ := mem_baseVTable_lastPairStep_of_complexity_le hle
      have hnot : z ∉ ((baseVTable (lastPairStep n + 1)).filter
          fun p ↦ decide (p.2 ≤ n)).map Prod.fst := firstMissing_not_mem _
      exact hnot (List.mem_map.mpr ⟨(z, k), List.mem_filter.mpr ⟨hmem, decide_eq_true hk⟩, rfl⟩)
    have hfind_mem : lastPairStep n ∈ findStep (lastPair n) := by
      refine (Nat.mem_rfind (p := fun i ↦ Part.some (decide (baseVTableNew i = some (lastPair n))))
        (n := lastPairStep n)).mpr ?_
      refine ⟨by simp [(baseVTableNew_lastPairStep n).1], fun {j} hj ↦ ?_⟩
      rw [Part.mem_some_iff, eq_comm, decide_eq_false_iff_not]
      intro hjeq
      have := eq_lastPairStep_of_baseVTableNew_eq hjeq
      omega
    have hmemd : z ∈ decMiss (selfDelimitingCode (natBits g) ++ p) := by
      simp only [decMiss, Part.mem_bind_iff, Part.mem_coe, Option.mem_def, Part.mem_map_iff]
      refine ⟨(natBits g, p), decodeSelfDelimiting?_selfDelimitingCode_append (natBits g) p, ?_⟩
      have hgn : p.length + bitsToNat (natBits g) = n := by rw [bitsToNat_natBits]; exact hn_eq
      refine ⟨wPair n, by rw [hgn]; exact (hC (natBits n) p (wPair n)).mp hp, ?_⟩
      refine ⟨lastPairStep n, ?_, by rw [hgn]⟩
      have hxk : (bitFst (wPair n), bitsToNat (bitSnd (wPair n))) = lastPair n := by simp [wPair]
      rw [hxk]; exact hfind_mem
    have hcz := hc_m (selfDelimitingCode (natBits g) ++ p) z hmemd
    rw [List.length_append] at hcz
    have hbad := hgap g hg
    omega
  rw [abs_le]
  constructor <;> omega

/-! ### Tail counts, Proposition `prop:tail_bound_overview`, and Corollary `cor:exp_gap` -/

/-- Set of pairs `(x, k)` with `k ≤ u` appearing in `baseVTable` strictly after `lastPairStep n`. -/
def restPairs (n u : ℕ) : Set (List Bool × ℕ) :=
  {p | p.2 ≤ u ∧ (∃ T, p ∈ baseVTable T) ∧ p ∉ baseVTable (lastPairStep n + 1)}

/-- Number of pairs `(x, k)` with `k ≤ u` appearing in `baseVTable` after `lastPairStep n`
(`Rest(n, u)` in `arXiv:2605.16261`, §3.2). -/
noncomputable def restCount (n u : ℕ) : ℕ :=
  (restPairs n u).ncard

/-- Set of strings `x` with `C_V(x) ≤ u` not yet witnessed with complexity `≤ u` at
`lastPairStep n`. -/
def restStrings (n u : ℕ) : Set (List Bool) :=
  {x | baseV.complexity x ≤ u ∧ ∀ k ≤ u, (x, k) ∉ baseVTable (lastPairStep n + 1)}

/-- `restPairs n u` is finite. -/
theorem finite_restPairs (n u : ℕ) : (restPairs n u).Finite :=
  (finite_and_ncard_enumeratedPairsLe_lt u).1.subset fun _ h ↦ ⟨h.1, h.2.1⟩

/-- The string-level tail count is bounded by the pair-level tail count `restCount n u`. -/
theorem ncard_restStrings_le_restCount (n u : ℕ) :
    (restStrings n u).ncard ≤ restCount n u := by
  have hsub : restStrings n u ⊆ Prod.fst '' restPairs n u := by
    intro x ⟨hx, hnot⟩
    obtain ⟨T, k, hk, hT⟩ := exists_mem_baseVTable_of_complexity_le hx
    exact ⟨(x, k), ⟨hk, ⟨T, hT⟩, hnot k hk⟩, rfl⟩
  exact (Set.ncard_le_ncard hsub ((finite_restPairs n u).image Prod.fst)).trans
    (Set.ncard_image_le (finite_restPairs n u))

/-- Count of pairs with `.2 ≤ u` in `baseVTable T`. -/
def countPairsLeBefore (u T : ℕ) : ℕ :=
  ((baseVTable T).filter fun p ↦ decide (p.2 ≤ u)).length

/-- `countPairsLeBefore` is primitive recursive in `(u, T)`. -/
theorem primrec₂_countPairsLeBefore : Primrec₂ countPairsLeBefore := by
  have hcond : PrimrecPred fun arg : (ℕ × ℕ) × (List Bool × ℕ) ↦ arg.2.2 ≤ arg.1.1 :=
    Primrec.nat_le.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)
  have hflt : Primrec fun uT : ℕ × ℕ ↦
      (baseVTable uT.2).flatMap fun p ↦ if p.2 ≤ uT.1 then [p] else [] :=
    Primrec.list_flatMap (primrec_baseVTable.comp Primrec.snd)
      (Primrec₂.mk <| Primrec.ite hcond
        (Primrec.list_cons.comp Primrec.snd (Primrec.const [])) (Primrec.const []))
  exact Primrec₂.mk <| (Primrec.list_length.comp hflt).of_eq fun uT ↦ by
    dsimp only [countPairsLeBefore]
    congr 1
    induction baseVTable uT.2 with
    | nil => simp
    | cons hd tl ih => by_cases h : hd.2 ≤ uT.1 <;> simp [h, ih]

/-- `countPairsLeBefore u T` equals the `ncard` of `{p ∈ baseVTable T | p.2 ≤ u}`. -/
theorem countPairsLeBefore_eq_ncard (u T : ℕ) :
    countPairsLeBefore u T = ({p : List Bool × ℕ | p ∈ baseVTable T ∧ p.2 ≤ u}).ncard := by
  have hnd : ((baseVTable T).filter fun p ↦ decide (p.2 ≤ u)).Nodup :=
    (nodup_baseVTable T).filter _
  have hset : {p : List Bool × ℕ | p ∈ baseVTable T ∧ p.2 ≤ u} =
      ↑(((baseVTable T).filter fun p ↦ decide (p.2 ≤ u)).toFinset) := by
    ext p; simp
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd, countPairsLeBefore]

/-- `countPairsLeBefore u (lastPairStep n + 1) + restCount n u = (enumeratedPairsLe u).ncard`. -/
theorem countPairsLeBefore_add_restCount (n u : ℕ) :
    countPairsLeBefore u (lastPairStep n + 1) + restCount n u = (enumeratedPairsLe u).ncard := by
  have hfin := (finite_and_ncard_enumeratedPairsLe_lt u).1
  let A : Set (List Bool × ℕ) := {p | p ∈ baseVTable (lastPairStep n + 1) ∧ p.2 ≤ u}
  have hA_sub : A ⊆ enumeratedPairsLe u := fun p ⟨hp, hu⟩ ↦ ⟨hu, lastPairStep n + 1, hp⟩
  have hR_sub : restPairs n u ⊆ enumeratedPairsLe u := fun p h ↦ ⟨h.1, h.2.1⟩
  have hunion : A ∪ restPairs n u = enumeratedPairsLe u := by
    ext p
    by_cases hp : p ∈ baseVTable (lastPairStep n + 1)
    · simp only [Set.mem_union, A, restPairs, enumeratedPairsLe, Set.mem_ofPred_eq, hp, true_and,
        not_true_eq_false, and_false, or_false]
      exact ⟨fun h ↦ ⟨h, lastPairStep n + 1, hp⟩, fun h ↦ h.1⟩
    · simp only [Set.mem_union, A, restPairs, enumeratedPairsLe, Set.mem_ofPred_eq, hp, false_and,
        not_false_eq_true, and_true, false_or]
  have hdisj : Disjoint A (restPairs n u) :=
    Set.disjoint_left.mpr fun p h1 h2 ↦ h2.2.2 h1.1
  rw [countPairsLeBefore_eq_ncard, restCount, ← hunion]
  exact (Set.ncard_union_eq hdisj (hfin.subset hA_sub) (hfin.subset hR_sub)).symm

private theorem bitsToNat_append_replicate_false (L : List Bool) (k : ℕ) :
    bitsToNat (L ++ List.replicate k false) = bitsToNat L := by
  rw [bitsToNat_eq, bitsToNat_eq, List.foldr_append]
  have hzero : (List.replicate k false).foldr Nat.bit 0 = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, ih]
  rw [hzero]

/-- **Proposition `prop:tail_bound_overview`** (`arXiv:2605.16261`, §3.2 & Appendix):
for any constant `C`, there exists `c` such that whenever `n < u` and `C_V(u | n) ≤ C`,
`restCount n u ≤ 2 ^ (u - n + c)`. -/
theorem exists_restCount_le_of_complexity_le (C : ℕ) :
    ∃ c : ℕ, ∀ n u : ℕ, n < u →
      (condBaseV (natBits n)).complexity (natBits u) ≤ C →
      restCount n u ≤ 2 ^ (u - n + c) := by
  obtain ⟨c_w, hc_w⟩ := exists_abs_complexity_condBaseV_wPair_sub_le
  obtain ⟨evalC, hevalC, hC⟩ := exists_partrec₂_condBaseV
  let waitCount : (ℕ × ℕ) →. ℕ := fun uTgt ↦
    Nat.rfind fun T ↦ Part.some (decide (uTgt.2 ≤ countPairsLeBefore uTgt.1 T))
  have hwait : Partrec waitCount := by
    refine Partrec.rfind ?_
    exact (primrec_decide_of_pred (Primrec.nat_le.comp (Primrec.snd.comp Primrec.fst)
      (primrec₂_countPairsLeBefore.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))).to_comp
  let recW : List Bool → List Bool →. List Bool := fun nb prog ↦
    let n := bitsToNat nb
    ((decodeSelfDelimiting? prog : Option (List Bool × List Bool)) :
      Part (List Bool × List Bool)).bind fun pr ↦
      (evalC nb pr.1).bind fun ub ↦
        let u := bitsToNat ub
        let h := n + 1 - pr.2.length
        let tgt := bitsToNat pr.2 * 2 ^ (u - n + h)
        (waitCount (u, tgt)).map fun T ↦
          let lp := (lastPairBefore n T).getD ([], 0)
          bitPair lp.1 (natBits lp.2)
  have hrecW : Partrec₂ recW := by
    have hopt : Partrec fun arg : List Bool × List Bool ↦
        ((decodeSelfDelimiting? arg.2 : Option (List Bool × List Bool)) :
          Part (List Bool × List Bool)) :=
      Computable.ofOption (primrec_decodeSelfDelimiting?.comp Primrec.snd).to_comp
    have hev : Partrec fun arg : (List Bool × List Bool) × (List Bool × List Bool) ↦
        evalC arg.1.1 arg.2.1 :=
      hevalC.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)
    have huTgt : Primrec fun arg :
        ((List Bool × List Bool) × (List Bool × List Bool)) × List Bool ↦
        (bitsToNat arg.2,
          bitsToNat arg.1.2.2 *
            2 ^ (bitsToNat arg.2 - bitsToNat arg.1.1.1 +
              (bitsToNat arg.1.1.1 + 1 - arg.1.2.2.length))) := by
      have hu : Primrec fun arg :
          ((List Bool × List Bool) × (List Bool × List Bool)) × List Bool ↦ bitsToNat arg.2 :=
        primrec_bitsToNat.comp Primrec.snd
      have hn : Primrec fun arg :
          ((List Bool × List Bool) × (List Bool × List Bool)) × List Bool ↦
            bitsToNat arg.1.1.1 :=
        primrec_bitsToNat.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      have hr : Primrec fun arg :
          ((List Bool × List Bool) × (List Bool × List Bool)) × List Bool ↦ arg.1.2.2 :=
        Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
      have hh := Primrec.nat_sub.comp (Primrec.succ.comp hn) (Primrec.list_length.comp hr)
      have hexp := Primrec.nat_add.comp (Primrec.nat_sub.comp hu hn) hh
      exact Primrec.pair hu
        (Primrec.nat_mul.comp (primrec_bitsToNat.comp hr) (primrec_two_pow.comp hexp))
    have hpost : Primrec fun arg :
        (((List Bool × List Bool) × (List Bool × List Bool)) × List Bool) × ℕ ↦
        let lp := (lastPairBefore (bitsToNat arg.1.1.1.1) arg.2).getD ([], 0)
        bitPair lp.1 (natBits lp.2) := by
      have hlp : Primrec fun arg :
          (((List Bool × List Bool) × (List Bool × List Bool)) × List Bool) × ℕ ↦
          (lastPairBefore (bitsToNat arg.1.1.1.1) arg.2).getD ([], 0) :=
        Primrec.option_getD.comp
          (primrec₂_lastPairBefore.comp
            (primrec_bitsToNat.comp
              (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
            Primrec.snd)
          (Primrec.const ([], 0))
      exact primrec₂_bitPair.comp (Primrec.fst.comp hlp)
        (primrec_natBits.comp (Primrec.snd.comp hlp))
    exact Partrec.bind hopt (Partrec.bind hev
      (Partrec.map (hwait.comp huTgt.to_comp) hpost.to_comp.to₂))
  obtain ⟨c_d, hc_d⟩ := exists_complexity_condBaseV_le_of_partrec₂ hrecW
  let hdr := C + 2 * C.size + 1
  refine ⟨c_w + c_d + hdr + 2, fun n u hnu hCu ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  set h := c_w + c_d + hdr + 2
  have htot := finite_and_ncard_enumeratedPairsLe_lt u
  set M_u := (enumeratedPairsLe u).ncard
  have hR_le : restCount n u ≤ M_u := by
    have := countPairsLeBefore_add_restCount n u; omega
  have h_le_n : h ≤ n := by
    have hpow_lt : 2 ^ (u - n + h) < 2 ^ (u + 1) := lt_trans hgt (lt_of_le_of_lt hR_le htot.2)
    have hexp : u - n + h < u + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
    omega
  set q_top := M_u / 2 ^ (u - n + h)
  have hq_lt : q_top < 2 ^ (n + 1 - h) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have hadd : (n + 1 - h) + (u - n + h) = u + 1 := by omega
    rw [← pow_add, hadd]
    exact htot.2
  have hq_bits_le : (natBits q_top).length ≤ n + 1 - h := by
    rw [length_natBits]
    exact Nat.size_le.mpr hq_lt
  let r : List Bool := natBits q_top ++ List.replicate (n + 1 - h - (natBits q_top).length) false
  have hr_len : r.length = n + 1 - h := by
    simp only [r, List.length_append, List.length_replicate]; omega
  have hr_val : bitsToNat r = q_top := by
    simpa [r, bitsToNat_natBits] using bitsToNat_append_replicate_false (natBits q_top) _
  set tgt := q_top * 2 ^ (u - n + h)
  have htgt_le : tgt ≤ M_u := Nat.div_mul_le_self M_u _
  have htgt_gt : countPairsLeBefore u (lastPairStep n + 1) < tgt := by
    have hrem : M_u % 2 ^ (u - n + h) < 2 ^ (u - n + h) := Nat.mod_lt _ (by positivity)
    have hdiv : tgt + M_u % 2 ^ (u - n + h) = M_u := by
      simpa [tgt, q_top, Nat.mul_comm] using Nat.div_add_mod M_u (2 ^ (u - n + h))
    have hsum := countPairsLeBefore_add_restCount n u
    omega
  have hex_T : ∃ T, tgt ≤ countPairsLeBefore u T := by
    have hfin := htot.1
    have hchoose : ∀ p ∈ hfin.toFinset, ∃ T, p ∈ baseVTable T := fun p hp ↦
      (hfin.mem_toFinset.mp hp).2
    choose Tof hTof using hchoose
    let Tmax := hfin.toFinset.sup fun p ↦ if hp : p ∈ hfin.toFinset then Tof p hp else 0
    refine ⟨Tmax, htgt_le.trans ?_⟩
    rw [countPairsLeBefore_eq_ncard]
    refine le_of_eq (congrArg Set.ncard ?_)
    ext p
    constructor
    · intro hp
      have hmem : p ∈ hfin.toFinset := hfin.mem_toFinset.mpr hp
      have hle : Tof p hmem ≤ Tmax := by
        have := Finset.le_sup (f := fun p ↦ if hp : p ∈ hfin.toFinset then Tof p hp else 0) hmem
        simpa [hmem] using this
      exact ⟨(baseVTable_prefix hle).subset (hTof p hmem), hp.1⟩
    · rintro ⟨hp, hu⟩
      exact ⟨hu, Tmax, hp⟩
  let T_tgt := Nat.find hex_T
  have hT_spec : tgt ≤ countPairsLeBefore u T_tgt := Nat.find_spec hex_T
  have hT_gt : lastPairStep n < T_tgt := by
    by_contra hle
    push Not at hle
    have hmono : countPairsLeBefore u T_tgt ≤ countPairsLeBefore u (lastPairStep n + 1) := by
      rw [countPairsLeBefore_eq_ncard, countPairsLeBefore_eq_ncard]
      refine Set.ncard_le_ncard (fun p ⟨hp, hu⟩ ↦
        ⟨(baseVTable_prefix (by omega)).subset hp, hu⟩) ?_
      exact htot.1.subset fun p ⟨hp, hu⟩ ↦ ⟨hu, lastPairStep n + 1, hp⟩
    omega
  obtain ⟨p_u, hp_u, hp_ulen⟩ := exists_length_eq_ecomplexity
    (ecomplexity_condBaseV_ne_top (natBits n) (natBits u))
  have hp_ul : p_u.length ≤ C := by
    have : p_u.length = (condBaseV (natBits n)).complexity (natBits u) :=
      ENat.natCast_inj.mp (hp_ulen.trans (natCast_complexity_condBaseV _ _).symm)
    omega
  have hwait_mem : T_tgt ∈ waitCount (u, tgt) := by
    refine (Nat.mem_rfind (p := fun T ↦ Part.some (decide (tgt ≤ countPairsLeBefore u T)))
      (n := T_tgt)).mpr ?_
    refine ⟨by simp [hT_spec], fun {j} hj ↦ ?_⟩
    rw [Part.mem_some_iff, eq_comm, decide_eq_false_iff_not]
    exact Nat.find_min hex_T hj
  have hmemw : wPair n ∈ recW (natBits n) (selfDelimitingCode p_u ++ r) := by
    simp only [recW, Part.mem_bind_iff, Part.mem_coe, Option.mem_def, Part.mem_map_iff]
    refine ⟨(p_u, r), decodeSelfDelimiting?_selfDelimitingCode_append p_u r, ?_⟩
    refine ⟨natBits u, (hC (natBits n) p_u (natBits u)).mp hp_u, ?_⟩
    refine ⟨T_tgt, ?_, ?_⟩
    · simp only [bitsToNat_natBits, hr_len, hr_val]
      have hh : n + 1 - (n + 1 - h) = h := by omega
      rw [hh]
      exact hwait_mem
    · simp only [bitsToNat_natBits, lastPairBefore_eq_of_gt hT_gt, Option.getD_some, wPair]
  have hcw := hc_d (natBits n) (selfDelimitingCode p_u ++ r) (wPair n) hmemw
  have hsd : (selfDelimitingCode p_u).length ≤ hdr := by
    rw [length_selfDelimitingCode]
    have h2 : p_u.length.size ≤ C.size := Nat.size_le_size hp_ul
    dsimp only [hdr]
    omega
  have hlb := abs_le.mp (hc_w n)
  rw [List.length_append, hr_len] at hcw
  omega

/-- **Corollary `cor:exp_gap`** (`arXiv:2605.16261`, §3.2):
there exists a positive constant `c₁` such that `restCount n (2^n) ≤ c₁ * 2 ^ (2^n - n)` for
every `n`. -/
theorem exists_restCount_two_pow_le :
    ∃ c₁ : ℕ, 0 < c₁ ∧ ∀ n : ℕ, restCount n (2 ^ n) ≤ c₁ * 2 ^ (2 ^ n - n) := by
  have hpow : Partrec₂ fun (y _ : List Bool) ↦ Part.some (natBits (2 ^ bitsToNat y)) :=
    Partrec.some.comp
      ((primrec_natBits.comp (primrec_two_pow.comp primrec_bitsToNat)).comp Primrec.fst).to_comp
  obtain ⟨C, hC⟩ := exists_complexity_condBaseV_le_of_partrec₂ hpow
  have hCu : ∀ n, (condBaseV (natBits n)).complexity (natBits (2 ^ n)) ≤ C := fun n ↦ by
    have h := hC (natBits n) [] (natBits (2 ^ n)) (by simp)
    simpa using h
  obtain ⟨c, hc⟩ := exists_restCount_le_of_complexity_le C
  refine ⟨2 ^ c, by positivity, fun n ↦ ?_⟩
  have h1 := hc n (2 ^ n) Nat.lt_two_pow_self (hCu n)
  rw [pow_add, mul_comm] at h1
  exact h1

/-- Canonical constant `c₁ > 0` from Corollary `cor:exp_gap`. -/
noncomputable def restExpConst : ℕ :=
  Classical.choose exists_restCount_two_pow_le

/-- `0 < restExpConst`. -/
theorem restExpConst_pos : 0 < restExpConst :=
  (Classical.choose_spec exists_restCount_two_pow_le).1

/-- `restCount n (2 ^ n) ≤ restExpConst * 2 ^ (2 ^ n - n)` for every `n`. -/
theorem restCount_two_pow_le (n : ℕ) :
    restCount n (2 ^ n) ≤ restExpConst * 2 ^ (2 ^ n - n) :=
  (Classical.choose_spec exists_restCount_two_pow_le).2 n

/-! ### Busy Beaver Cutoff and Proposition `prop:computability` (`approxK`) -/

/-- Prefix-table entries decoded to `List Bool` outputs at time `T`. -/
def condPrefixBitsTable (b : List Bool) (T : ℕ) : List (List Bool × List Bool) :=
  (condPrefixTable (encode b) T).map fun pm ↦ (pm.1, (decode (α := List Bool) pm.2).getD [])

/-- `condPrefixBitsTable` is primitive recursive in `(b, T)`. -/
theorem primrec₂_condPrefixBitsTable : Primrec₂ condPrefixBitsTable :=
  Primrec₂.mk <| Primrec.list_map
    (primrec₂_condPrefixTable.comp (Primrec.encode.comp Primrec.fst) Primrec.snd)
    (Primrec₂.mk <| Primrec.pair (Primrec.fst.comp Primrec.snd)
      (Primrec.option_getD.comp (Primrec.decode.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.const [])))

/-- `condPrefixBitsTable b` grows by list prefix. -/
theorem condPrefixBitsTable_prefix (b : List Bool) {T₁ T₂ : ℕ} (h : T₁ ≤ T₂) :
    condPrefixBitsTable b T₁ <+: condPrefixBitsTable b T₂ := by
  obtain ⟨tail, htail⟩ := condPrefixTable_prefix (encode b) h
  exact ⟨tail.map fun pm ↦ (pm.1, (decode (α := List Bool) pm.2).getD []), by
    simp only [condPrefixBitsTable, ← htail, List.map_append]⟩

/-- Programs in `condPrefixBitsTable b T` are duplicate-free. -/
theorem nodup_map_fst_condPrefixBitsTable (b : List Bool) (T : ℕ) :
    ((condPrefixBitsTable b T).map Prod.fst).Nodup := by
  simpa [condPrefixBitsTable, List.map_map, Function.comp_def] using
    nodup_map_fst_condPrefixTable (encode b) T

/-- `(condUniversalPrefixBits b).Produces p a` iff `(p, a) ∈ condPrefixBitsTable b T` for some
`T`. -/
theorem produces_condUniversalPrefixBits_iff_exists_table {b p a : List Bool} :
    (condUniversalPrefixBits b).Produces p a ↔ ∃ T, (p, a) ∈ condPrefixBitsTable b T := by
  rw [condUniversalPrefixBits, map_produces_iff]
  constructor
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨T, hT⟩ := produces_iff_exists_mem_condPrefixTable.mp hm
    exact ⟨T, List.mem_map.mpr ⟨(p, m), hT, rfl⟩⟩
  · rintro ⟨T, hT⟩
    obtain ⟨⟨p', m⟩, hm, heq⟩ := List.mem_map.mp hT
    cases heq
    exact ⟨m, mem_condPrefixTable_produces hm, rfl⟩

/-- Computable approximation `approxK T b a` to `K(a | b)` using cutoff `T`: minimum length of a
program `p` outputting `a` in `condPrefixBitsTable b T` (or `0` if none has halted by step `T`). -/
def approxK (T : ℕ) (b a : List Bool) : ℕ :=
  match ((condPrefixBitsTable b T).filter fun pa ↦ decide (pa.2 = a)).map (fun pa ↦ pa.1.length)
  with
  | [] => 0
  | k :: ks => ks.foldl min k

/-- `approxK` is primitive recursive in `(T, b, a)`. -/
theorem primrec_approxK :
    Primrec fun arg : (ℕ × List Bool) × List Bool ↦ approxK arg.1.1 arg.1.2 arg.2 := by
  have hcond : PrimrecPred fun z :
      ((ℕ × List Bool) × List Bool) × (List Bool × List Bool) ↦ z.2.2 = z.1.2 :=
    Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)
  have hlens : Primrec fun arg : (ℕ × List Bool) × List Bool ↦
      (condPrefixBitsTable arg.1.2 arg.1.1).flatMap fun pa ↦
        if pa.2 = arg.2 then [pa.1.length] else [] :=
    Primrec.list_flatMap
      (primrec₂_condPrefixBitsTable.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.fst.comp Primrec.fst))
      (Primrec₂.mk <| Primrec.ite hcond
        (Primrec.list_cons.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.const []))
        (Primrec.const []))
  have hminList : Primrec fun L : List ℕ ↦
      match L with | [] => 0 | k :: ks => ks.foldl min k := by
    have hmin : Primrec₂ (min : ℕ → ℕ → ℕ) :=
      Primrec₂.mk <| Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd)
        Primrec.fst Primrec.snd
    have hfold : Primrec fun ks : ℕ × List ℕ ↦ ks.2.foldl min ks.1 :=
      (Primrec.list_foldl Primrec.snd Primrec.fst
        (hmin.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
          fun _ ↦ rfl
    have hcons : Primrec₂ fun (_ : List ℕ) (kl : ℕ × List ℕ) ↦ kl.2.foldl min kl.1 :=
      Primrec₂.mk <| hfold.comp Primrec.snd
    exact (Primrec.list_casesOn Primrec.id (Primrec.const 0) hcons).of_eq fun L ↦ by
      cases L <;> rfl
  exact (hminList.comp hlens).of_eq fun arg ↦ by
    dsimp only [approxK]
    congr 1
    induction condPrefixBitsTable arg.1.2 arg.1.1 with
    | nil => simp
    | cons hd tl ih => by_cases h : hd.2 = arg.2 <;> simp [h, ih]

private theorem foldl_min_le_init (k : ℕ) (ks : List ℕ) : ks.foldl min k ≤ k := by
  induction ks generalizing k with
  | nil => exact le_rfl
  | cons a tl ih =>
    simp only [List.foldl_cons]
    exact (ih (min k a)).trans (min_le_left k a)

private theorem foldl_min_le_mem {k : ℕ} {ks : List ℕ} {m : ℕ} (hm : m ∈ k :: ks) :
    ks.foldl min k ≤ m := by
  induction ks generalizing k with
  | nil =>
    simp only [List.mem_singleton] at hm
    simp [hm]
  | cons a tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hm with rfl | htl
    · exact (foldl_min_le_init (min m a) tl).trans (min_le_left m a)
    · rcases List.mem_cons.mp htl with rfl | htl'
      · exact (foldl_min_le_init (min k m) tl).trans (min_le_right k m)
      · exact ih (List.mem_cons_of_mem _ htl')

private theorem foldl_min_mem (k : ℕ) (ks : List ℕ) : ks.foldl min k ∈ k :: ks := by
  induction ks generalizing k with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons]
    have h := ih (min k a)
    rcases List.mem_cons.mp h with heq | htl
    · rw [heq]
      rcases min_cases k a with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; exact List.mem_cons_self
      · rw [hm]; exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htl)

/-- If a shortest program `p` for `(condUniversalPrefixBits b)` producing `a` already appears in
`condPrefixBitsTable b T`, then `approxK T b a = (condUniversalPrefixBits b).complexity a`. -/
theorem approxK_eq_of_mem_table {T : ℕ} {b a p : List Bool}
    (hp : (p, a) ∈ condPrefixBitsTable b T)
    (hlen : p.length = (condUniversalPrefixBits b).complexity a) :
    approxK T b a = (condUniversalPrefixBits b).complexity a := by
  set L := ((condPrefixBitsTable b T).filter fun pa ↦ decide (pa.2 = a)).map (fun pa ↦ pa.1.length)
  have hmem : p.length ∈ L :=
    List.mem_map.mpr ⟨(p, a), List.mem_filter.mpr ⟨hp, by simp⟩, rfl⟩
  cases hL : L with
  | nil => rw [hL] at hmem; cases hmem
  | cons k ks =>
    have hval : approxK T b a = ks.foldl min k := by
      change (match L with | [] => 0 | k :: ks => ks.foldl min k) = _
      rw [hL]
    rw [hval]
    apply le_antisymm
    · rw [← hlen]
      exact foldl_min_le_mem (hL ▸ hmem)
    · have hres : ks.foldl min k ∈ L := hL ▸ foldl_min_mem k ks
      obtain ⟨⟨q, x⟩, hqx, hqlen⟩ := List.mem_map.mp hres
      obtain ⟨hqmem, hxa⟩ := List.mem_filter.mp hqx
      have hxa' : x = a := of_decide_eq_true hxa
      subst hxa'
      have hprod : (condUniversalPrefixBits b).Produces q x :=
        produces_condUniversalPrefixBits_iff_exists_table.mpr ⟨T, hqmem⟩
      have hle : ((condUniversalPrefixBits b).complexity x : ℕ∞) ≤ q.length := by
        rw [natCast_complexity_condUniversalPrefixBits]
        exact ecomplexity_le_length hprod
      rw [← hqlen]
      exact_mod_cast hle

/-- **Busy Beaver Cutoff & Proposition `prop:computability`** (`arXiv:2605.16261`, §4.3):
there exists `n₀` such that for all `n ≥ n₀`, every `T ≥ lastPairStep n`, and all strings `a, b`
with `|a| + |b| < n / 2`, `approxK T b a = K(a | b)`. -/
theorem exists_approxK_eq_of_ge_lastPairStep :
    ∃ n₀ : ℕ, ∀ n T : ℕ, n₀ ≤ n → lastPairStep n ≤ T →
      ∀ a b : List Bool, a.length + b.length < n / 2 →
        approxK T b a = (condUniversalPrefixBits b).complexity a := by
  let waitP : (List Bool × List Bool) →. ℕ := fun bp ↦
    Nat.rfind fun t ↦ Part.some (decide (bp.2 ∈ (condPrefixTable (encode bp.1) t).map Prod.fst))
  have hwaitP : Partrec waitP := by
    refine Partrec.rfind ?_
    have hlist : Primrec fun arg : (List Bool × List Bool) × ℕ ↦
        (condPrefixTable (encode arg.1.1) arg.2).map Prod.fst :=
      Primrec.list_map
        (primrec₂_condPrefixTable.comp (Primrec.encode.comp (Primrec.fst.comp Primrec.fst))
          Primrec.snd)
        (Primrec.fst.comp Primrec.snd).to₂
    exact (primrec_decide_of_pred
      (primrecRel_list_mem.comp (Primrec.snd.comp Primrec.fst) hlist)).to_comp
  let bbDec : List Bool →. List Bool := fun r ↦
    ((decodeSelfDelimiting? r : Option (List Bool × List Bool)) : Part _).bind fun bp ↦
      (waitP bp).map fun t ↦ firstMissing ((baseVTable t).map Prod.fst)
  have hbbDec : Partrec bbDec :=
    Partrec.bind (Computable.ofOption primrec_decodeSelfDelimiting?.to_comp)
      (Partrec.map (hwaitP.comp Computable.snd)
        (primrec_firstMissing.comp (Primrec.list_map (primrec_baseVTable.comp Primrec.snd)
          (Primrec.fst.comp Primrec.snd).to₂)).to_comp.to₂)
  obtain ⟨c_bb, hc_bb⟩ := exists_complexity_baseV_le_of_partrec hbbDec
  obtain ⟨c_pref, _, _, _, hpref⟩ := prefix_basic_properties_bits
  obtain ⟨c_id, hc_id⟩ := exists_complexity_condBaseV_le_of_partrec₂
    (f := fun (_ : List Bool) (p : List Bool) ↦ Part.some p) (Partrec.some.comp Computable.snd)
  have hc_len : ∀ a b : List Bool, (condUniversalPrefixBits b).complexity a ≤
      a.length + 2 * a.length.size + (c_id + 2 * c_id + 4 + c_pref) := fun a b ↦ by
    have h1 := hc_id b a a (Part.mem_some a); have h2 := hpref a b
    have hlt1 := Nat.lt_size_self a.length
    have hlt2 : c_id < 2 ^ (c_id + 1) :=
      Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self c_id))
    have hpos1 : 1 ≤ 2 ^ a.length.size := Nat.one_le_pow _ _ (by decide)
    have hpos2 : 1 ≤ 2 ^ (c_id + 1) := Nat.one_le_pow _ _ (by decide)
    have hmul : 2 ^ a.length.size + 2 ^ (c_id + 1) ≤ 2 ^ (a.length.size + c_id + 2) := by
      conv_rhs => rw [show a.length.size + c_id + 2 = (a.length.size + (c_id + 1)) + 1 by omega,
        pow_succ, pow_add]
      nlinarith
    have hsz : ((condBaseV b).complexity a).size ≤ a.length.size + c_id + 2 :=
      Nat.size_le.mpr (by omega)
    omega
  set c_len := c_id + 2 * c_id + 4 + c_pref
  have hsz_bound : ∀ n : ℕ, 256 ≤ n → 4 * n.size ≤ n / 4 := fun n hn ↦ by
    have hge : 9 ≤ n.size := by
      by_contra hlt; have := Nat.size_le.mp (show n.size ≤ 8 by omega); omega
    have hpow : 2 ^ (n.size - 1) ≤ n :=
      Nat.le_of_not_lt fun hlt ↦ by have := Nat.size_le.mpr hlt; omega
    have hlin : ∀ k : ℕ, 16 * (k + 9) + 3 ≤ 2 ^ (k + 8) := fun k ↦ by
      induction k with
      | zero => decide
      | succ k ih =>
        have hpos : 256 ≤ 2 ^ (k + 8) :=
          (by decide : 256 = 2 ^ 8).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
        rw [show k + 1 + 8 = (k + 8) + 1 by omega, pow_succ']; omega
    have := hlin (n.size - 9); rw [show n.size - 9 + 9 = n.size by omega,
      show n.size - 9 + 8 = n.size - 1 by omega] at this; omega
  refine ⟨max 256 (4 * (c_len + c_bb + 4)), fun n T hn hT a b hab ↦ ?_⟩
  obtain ⟨p, hp, hplen⟩ := exists_length_eq_ecomplexity
    (ecomplexity_condUniversalPrefixBits_ne_top b a)
  have hpl : p.length = (condUniversalPrefixBits b).complexity a :=
    ENat.natCast_inj.mp (hplen.trans (natCast_complexity_condUniversalPrefixBits b a).symm)
  obtain ⟨T₀, hT₀⟩ := produces_condUniversalPrefixBits_iff_exists_table.mp hp
  have hex_t : ∃ t, p ∈ (condPrefixTable (encode b) t).map Prod.fst := by
    obtain ⟨⟨p', m⟩, hm, heq⟩ := List.mem_map.mp hT₀
    exact ⟨T₀, List.mem_map.mpr ⟨(p', m), hm, (Prod.mk.inj heq).1⟩⟩
  let tStar := Nat.find hex_t
  have htStar_spec : p ∈ (condPrefixTable (encode b) tStar).map Prod.fst := Nat.find_spec hex_t
  have hpa_tStar : (p, a) ∈ condPrefixBitsTable b tStar := by
    obtain ⟨⟨p', m⟩, hm, hp'⟩ := List.mem_map.mp htStar_spec
    dsimp only at hp'; rw [hp'] at hm
    have heq_a : (decode (α := List Bool) m).getD [] = a :=
      (map_produces_iff.mpr ⟨m, mem_condPrefixTable_produces hm, rfl⟩).unique hp
    exact List.mem_map.mpr ⟨(p, m), hm, Prod.ext rfl heq_a⟩
  have htStar_le : tStar ≤ lastPairStep n := by
    by_contra hgt; push Not at hgt
    let z := firstMissing ((baseVTable tStar).map Prod.fst)
    have hwait_mem : tStar ∈ waitP (b, p) := (Nat.mem_rfind
      (p := fun t ↦ Part.some (decide (p ∈ (condPrefixTable (encode b) t).map Prod.fst)))
      (n := tStar)).mpr ⟨by simp [htStar_spec], fun {j} hj ↦ by
        rw [Part.mem_some_iff, eq_comm, decide_eq_false_iff_not]; exact Nat.find_min hex_t hj⟩
    have hmembb : z ∈ bbDec (selfDelimitingCode b ++ p) := by
      simp only [bbDec, Part.mem_bind_iff, Part.mem_coe, Option.mem_def, Part.mem_map_iff]
      exact ⟨(b, p), decodeSelfDelimiting?_selfDelimitingCode_append b p, tStar, hwait_mem, rfl⟩
    have hcz := hc_bb (selfDelimitingCode b ++ p) z hmembb
    rw [List.length_append, length_selfDelimitingCode] at hcz
    have hkp := hc_len a b; have hsz_b := Nat.size_le_size (show b.length ≤ n by omega)
    have hsz_a := Nat.size_le_size (show a.length ≤ n by omega)
    have hsz_n := hsz_bound n (le_trans (le_max_left _ _) hn)
    have hcz_le : baseV.complexity z ≤ n := by omega
    obtain ⟨k, -, hmem⟩ := mem_baseVTable_lastPairStep_of_complexity_le hcz_le
    have hmem_t : (z, k) ∈ baseVTable tStar := (baseVTable_prefix (by omega)).subset hmem
    exact firstMissing_not_mem ((baseVTable tStar).map Prod.fst)
      (List.mem_map.mpr ⟨(z, k), hmem_t, rfl⟩)
  obtain ⟨pm, hpm, heq⟩ := List.mem_map.mp hpa_tStar
  have hsub := (condPrefixTable_prefix (encode b) (htStar_le.trans hT)).subset hpm
  exact approxK_eq_of_mem_table (List.mem_map.mpr ⟨pm, hsub, heq⟩) hpl

/-- Canonical threshold `n₀` from Proposition `prop:computability` (`approxK`). -/
noncomputable def approxKCutoff : ℕ :=
  Classical.choose exists_approxK_eq_of_ge_lastPairStep

/-- For all `n ≥ approxKCutoff`, `T ≥ lastPairStep n`, and `|a| + |b| < n / 2`,
`approxK T b a = K(a | b)`. -/
theorem approxK_eq_of_ge_lastPairStep {n T : ℕ} (hn : approxKCutoff ≤ n)
    (hT : lastPairStep n ≤ T) {a b : List Bool} (hab : a.length + b.length < n / 2) :
    approxK T b a = (condUniversalPrefixBits b).complexity a :=
  Classical.choose_spec exists_approxK_eq_of_ge_lastPairStep n T hn hT a b hab

/-- Partial recursive evaluator computing `K(a | b)` from `(w, a, b)` by finding the birth step
of `(bitFst w, bitsToNat (bitSnd w))` in `baseVTable` and invoking `approxK`
(**Proposition `prop:computability`**, `arXiv:2605.16261`, §4.3). -/
def computeKFromMarker (w a b : List Bool) : Part ℕ :=
  (Nat.rfind fun i ↦
    Part.some (decide (baseVTableNew i = some (bitFst w, bitsToNat (bitSnd w))))).map
    fun T ↦ approxK T b a

/-- `computeKFromMarker` is partial recursive. -/
theorem partrec_computeKFromMarker :
    Partrec fun arg : (List Bool × List Bool) × List Bool ↦
      computeKFromMarker arg.1.1 arg.1.2 arg.2 := by
  have hfind : Partrec fun arg : (List Bool × List Bool) × List Bool ↦
      Nat.rfind fun i ↦ Part.some (decide (baseVTableNew i =
        some (bitFst arg.1.1, bitsToNat (bitSnd arg.1.1)))) := by
    refine Partrec.rfind ?_
    have hpair : Primrec fun z : ((List Bool × List Bool) × List Bool) × ℕ ↦
        (bitFst z.1.1.1, bitsToNat (bitSnd z.1.1.1)) :=
      Primrec.pair (primrec_bitFst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        (primrec_bitsToNat.comp
          (primrec_bitSnd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
    exact (primrec_decide_of_pred (Primrec.eq.comp (primrec_baseVTableNew.comp Primrec.snd)
      (Primrec.option_some.comp hpair))).to_comp
  have hpost : Primrec fun arg : ((List Bool × List Bool) × List Bool) × ℕ ↦
      approxK arg.2 arg.1.2 arg.1.1.2 :=
    primrec_approxK.comp
      (Primrec.pair (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  exact Partrec.map hfind hpost.to_comp.to₂

/-- **Proposition `prop:computability`** (`arXiv:2605.16261`, §4.3): on the true marker `wPair n`
with `n ≥ approxKCutoff` and `|a| + |b| < n / 2`, `computeKFromMarker` halts and outputs
`K(a | b)`. -/
theorem computeKFromMarker_wPair_eq {n : ℕ} (hn : approxKCutoff ≤ n) {a b : List Bool}
    (hab : a.length + b.length < n / 2) :
    (condUniversalPrefixBits b).complexity a ∈ computeKFromMarker (wPair n) a b := by
  simp only [computeKFromMarker, Part.mem_map_iff]
  refine ⟨lastPairStep n, ?_, approxK_eq_of_ge_lastPairStep hn le_rfl hab⟩
  have hxk : (bitFst (wPair n), bitsToNat (bitSnd (wPair n))) = lastPair n := by simp [wPair]
  rw [hxk]
  refine (Nat.mem_rfind (p := fun i ↦ Part.some (decide (baseVTableNew i = some (lastPair n))))
    (n := lastPairStep n)).mpr ?_
  refine ⟨by simp [(baseVTableNew_lastPairStep n).1], fun {j} hj ↦ ?_⟩
  rw [Part.mem_some_iff, eq_comm, decide_eq_false_iff_not]
  intro hjeq
  have := eq_lastPairStep_of_baseVTableNew_eq hjeq
  omega

end Papers.arxiv_2605_16261
