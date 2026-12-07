module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lewis-Pye, "Reaching Univalency with
   Subquadratic Communication", arXiv:2602.05356, https://arxiv.org/abs/2602.05356. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05356.Derandomization
public import Papers.arxiv_2602_05356.Reductions
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic `ε`-RPK and Theorems 1 & 2 (`arXiv:2602.05356`)

This module formalizes the deterministic recursive `ε`-RPK protocol (Figure 3,
`main.tex:500-543`) and completes the proofs of Theorems 1 and 2 (`main.tex:85-94`):

* `baseEpsilonBA`, `combineRPK`, `exists_epsilonRPK`: deterministic recursive `ε`-BA protocol
  with bit complexity at most `6 * k * n * Nat.clog 2 n + n`.
* `thm_epsilon_ba_intro` (Theorem 1, `main.tex:85-87`): deterministic `ε`-BA
  with `O(n log n)` communication complexity for `f < n (1/3 - ε)`.
* `thm_extractable_ba_intro` (Theorem 2, `main.tex:92-94`) and
  `thm_extractable_ba_all_f`: deterministic Extractable BA with `O(f log f)` communication
  complexity for `f < n (1/3 - ε)`.
-/

public section

namespace Papers.arxiv_2602_05356

open Cslib.Distributed.Byzantine Finset

/-! ### Part 2: Base `ε`-BA protocol (`n ≤ 2`) and deterministic `combineRPK` combinator -/

/-- Encode an `Option Bool` as an optional 1-bit message (`none` = silence, `some b` = `[b]`). -/
@[expose] def encodeOptBool : Option Bool → Option (List Bool)
  | none => none
  | some b => some [b]

/-- Decode an optional bit-string message back to `Option Bool`. -/
@[expose] def decodeOptBool : Option (List Bool) → Option Bool
  | some [b] => some b
  | _ => none

@[simp]
private theorem decodeOptBool_encodeOptBool (o : Option Bool) :
    decodeOptBool (encodeOptBool o) = o := by
  cases o <;> rfl

private theorem bitCost_encodeOptBool_le (o : Option Bool) :
    bitCost (encodeOptBool o) ≤ 1 := by
  cases o <;> simp [encodeOptBool]

/-- Constant-cost 1-round `ε`-BA protocol for `n ≤ 2` (`main.tex:501`): processor `0` sends its
input bit to all other processors in round `0`, and every processor adopts it. -/
@[expose] def baseEpsilonBA (n : ℕ) : Protocol (Fin n) Bool (Option (List Bool)) where
  init _ b := b
  send r i st j := if r = 0 ∧ i.val = 0 ∧ j.val ≠ 0 then some [st] else none
  update r _ st m :=
    if r = 0 then
      if h : 0 < n then (decodeOptBool (m ⟨0, h⟩)).getD st else st
    else st
  output _ st := st

private theorem baseEpsilonBA_solves {n f : ℕ} {ε : ℝ}
    (hn : n ≤ 2) (hε0 : 0 < ε) (hf : (f : ℝ) < (n : ℝ) * (1 / 3 - ε)) :
    SolvesEpsilonBA (baseEpsilonBA n) ε f 1 := by
  have hn_pos : 0 < n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst hn0
    have hf0 : (0 : ℝ) ≤ f := Nat.cast_nonneg f
    simp at hf
    linarith
  have hf0 : f = 0 := by
    have hnR : (n : ℝ) ≤ 2 := by exact_mod_cast hn
    have hlt1 : (f : ℝ) < 1 := by nlinarith
    have : f < 1 := by exact_mod_cast hlt1
    omega
  constructor
  intro F hF adv x
  have hFempty : F = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (hf0 ▸ hF))
  subst hFempty
  let p0 : Fin n := ⟨0, hn_pos⟩
  refine ⟨x p0, ∅, by simp,
    by simp only [card_empty, CharP.cast_eq_zero, Fintype.card_fin]; positivity, ?_, ?_⟩
  · intro p _ _
    have hdec : (baseEpsilonBA n).decision ∅ adv x 1 p =
        (decodeOptBool (if p0 ∈ (∅ : Finset (Fin n)) then adv 0 p0 p
          else (baseEpsilonBA n).send 0 p0 (x p0) p)).getD (x p) := by
      simp [Protocol.decision, Protocol.state, baseEpsilonBA, hn_pos, p0]
    rw [hdec]
    simp only [notMem_empty, ↓reduceIte]
    change (decodeOptBool (if 0 = 0 ∧ p0.val = 0 ∧ p.val ≠ 0 then some [x p0] else none)).getD
      (x p) = x p0
    by_cases hp0 : p.val = 0
    · have hpeq : p = p0 := Fin.ext hp0
      subst hpeq
      simp [p0, decodeOptBool]
    · simp [p0, hp0, decodeOptBool]
  · intro b hb
    by_contra hne
    have hmem : p0 ∈ univ.filter (fun p : Fin n => p ∉ (∅ : Finset (Fin n)) ∧ x p ≠ b) := by
      simp [hne]
    have h1 : 1 ≤ (univ.filter (fun p : Fin n => p ∉ (∅ : Finset (Fin n)) ∧ x p ≠ b)).card :=
      Finset.card_pos.mpr ⟨p0, hmem⟩
    have h1R : (1 : ℝ) ≤ ((univ.filter (fun p : Fin n =>
        p ∉ (∅ : Finset (Fin n)) ∧ x p ≠ b)).card : ℝ) := by exact_mod_cast h1
    have hnR : (n : ℝ) ≤ 2 := by exact_mod_cast hn
    have hε_lt : ε < 1 / 3 := by
      have hf_ge : (0 : ℝ) ≤ f := Nat.cast_nonneg f
      have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      nlinarith
    rw [Fintype.card_fin] at hb
    nlinarith

private theorem baseEpsilonBA_bits_le (n : ℕ) (F : Finset (Fin n))
    (adv : ℕ → Fin n → Fin n → Option (List Bool)) (x : Fin n → Bool) :
    correctBitsSent (baseEpsilonBA n) F adv x 1 ≤ n := by
  rw [correctBitsSent_eq_sum]
  simp only [Finset.range_one, Finset.sum_singleton]
  calc ∑ i ∈ univ.filter (· ∉ F), ∑ j : Fin n,
        bitCost ((baseEpsilonBA n).send 0 i ((baseEpsilonBA n).state F adv x 0 i) j)
      ≤ ∑ i : Fin n, ∑ j : Fin n,
          bitCost (if i.val = 0 ∧ j.val ≠ 0 then some [x i] else none) := by
        refine Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _) |>.trans_eq ?_
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp [baseEpsilonBA, Protocol.state]
    _ ≤ n := by
        rcases Nat.eq_zero_or_pos n with rfl | hn_pos
        · simp
        · let p0 : Fin n := ⟨0, hn_pos⟩
          rw [Finset.sum_eq_single p0]
          · calc ∑ j : Fin n, bitCost (if p0.val = 0 ∧ j.val ≠ 0 then some [x p0] else none)
                ≤ ∑ _j : Fin n, (1 : ℕ) := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  split_ifs <;> simp
              _ = n := by simp
          · intro i _ hi
            refine Finset.sum_eq_zero fun j _ => ?_
            have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
            simp [hne]
          · intro hp0; exact (hp0 (mem_univ p0)).elim

/-- Flat, non-recursive local state for one recursive level of deterministic `ε`-RPK
(`main.tex:509-534`). -/
@[ext]
structure CombineState (S₁ S₂ : Type) where
  /-- Current candidate value `v`. -/
  val : Bool
  /-- Step 1 / Step 4 response value in `{0, 1, ⊥}`. -/
  resp : Option Bool
  /-- Step 2 / Step 5 `(value, grade)` pair. -/
  vg : Bool × Fin 3
  /-- Sub-protocol state for committee `C₁` (when in `C₁`). -/
  sub1 : Option S₁
  /-- Sub-protocol state for committee `C₂` (when in `C₂`). -/
  sub2 : Option S₂

/-- Whether processor `p` samples `u` in a step with sampling map `s`. -/
@[expose] def Samples {n m k : ℕ} (s : Fin n → Fin k → Fin m) (p : Fin n) (u : Fin m) : Prop :=
  ∃ j : Fin k, s p j = u

private instance instDecidableSamples {n m k : ℕ} (s : Fin n → Fin k → Fin m) (p : Fin n)
    (u : Fin m) : Decidable (Samples s p u) :=
  inferInstanceAs (Decidable (∃ j : Fin k, s p j = u))

/-- Local Step 1 / Step 4 response-value update from `k` decoded sample messages. -/
private noncomputable def localStep1 {k : ℕ} (θ₁ : ℝ) (msgs : Fin k → Option Bool) :
    Option Bool := by
  classical
  let cT : ℝ := ((univ.filter (fun j : Fin k => msgs j = some true)).card : ℝ)
  let cF : ℝ := ((univ.filter (fun j : Fin k => msgs j = some false)).card : ℝ)
  exact if (k : ℝ) * θ₁ ≤ cT ∧ ¬ ((k : ℝ) * θ₁ ≤ cF) then some true
    else if (k : ℝ) * θ₁ ≤ cF ∧ ¬ ((k : ℝ) * θ₁ ≤ cT) then some false
    else none

/-- Local Step 2 / Step 5 `(value, grade)` update from `k` decoded sample messages. -/
private noncomputable def localStep2 {k : ℕ} (v : Bool) (msgs : Fin k → Option Bool) :
    Bool × Fin 3 := by
  classical
  let cT : ℝ := ((univ.filter (fun j : Fin k => msgs j = some true)).card : ℝ)
  let cF : ℝ := ((univ.filter (fun j : Fin k => msgs j = some false)).card : ℝ)
  exact if (k : ℝ) * (2 / 3) ≤ cT then (true, 2)
    else if (k : ℝ) * (2 / 3) ≤ cF then (false, 2)
    else if (k : ℝ) * (1 / 3) ≤ cT ∧ ¬ ((k : ℝ) * (1 / 3) ≤ cF) then (true, 1)
    else if (k : ℝ) * (1 / 3) ≤ cF ∧ ¬ ((k : ℝ) * (1 / 3) ≤ cT) then (false, 1)
    else (v, 0)

/-- Local Step 3 / Step 6 value update from `(value, grade)` and `k` committee outputs. -/
private def localStep3 {k : ℕ} (vg : Bool × Fin 3) (msgs : Fin k → Option Bool) : Bool :=
  if vg.2 = 2 then vg.1
  else
    let cT := (univ.filter (fun j : Fin k => msgs j = some true)).card
    let cF := (univ.filter (fun j : Fin k => msgs j = some false)).card
    decide (cF < cT)

/-- One recursive level of deterministic `ε`-RPK (`main.tex:509-534`), combining committee
protocols `π₁` (on `C₁`, `R₁` rounds) and `π₂` (on `C₂`, `R₂` rounds) with fixed sampling choice
`smp : SamplingChoice n k` into a `(6 + R₁ + R₂)`-round protocol on `Fin n`. -/
noncomputable def combineRPK {n k : ℕ} {S₁ S₂ : Type}
    (θ₁ : ℝ) (smp : SamplingChoice n k)
    (R₁ : ℕ) (π₁ : Protocol (Fin (n / 2)) S₁ (Option (List Bool)))
    (R₂ : ℕ) (π₂ : Protocol (Fin (n - n / 2)) S₂ (Option (List Bool))) :
    Protocol (Fin n) (CombineState S₁ S₂) (Option (List Bool)) where
  init _ b := ⟨b, none, (b, 0), none, none⟩
  send r q st p :=
    if r = 0 then
      if Samples smp.step1 p q then some [st.val] else none
    else if r = 1 then
      if Samples smp.step2 p q then encodeOptBool st.resp else none
    else if 2 ≤ r ∧ r < 2 + R₁ then
      if hq : q.val < n / 2 then
        if hp : p.val < n / 2 then
          match st.sub1 with
          | some s => π₁.send (r - 2) ⟨q.val, hq⟩ s ⟨p.val, hp⟩
          | none => none
        else none
      else none
    else if r = 2 + R₁ then
      if hq : q.val < n / 2 then
        if Samples smp.step3 p ⟨q.val, hq⟩ then
          match st.sub1 with
          | some s => some [π₁.output ⟨q.val, hq⟩ s]
          | none => none
        else none
      else none
    else if r = 3 + R₁ then
      if Samples smp.step4 p q then some [st.val] else none
    else if r = 4 + R₁ then
      if Samples smp.step5 p q then encodeOptBool st.resp else none
    else if 5 + R₁ ≤ r ∧ r < 5 + R₁ + R₂ then
      if hq : n / 2 ≤ q.val then
        if hp : n / 2 ≤ p.val then
          match st.sub2 with
          | some s =>
              π₂.send (r - (5 + R₁)) ⟨q.val - n / 2, by omega⟩ s ⟨p.val - n / 2, by omega⟩
          | none => none
        else none
      else none
    else if r = 5 + R₁ + R₂ then
      if hq : n / 2 ≤ q.val then
        if Samples smp.step6 p ⟨q.val - n / 2, by omega⟩ then
          match st.sub2 with
          | some s => some [π₂.output ⟨q.val - n / 2, by omega⟩ s]
          | none => none
        else none
      else none
    else none
  update r p st m :=
    if r = 0 then
      let resp1 := localStep1 θ₁ (fun j => decodeOptBool (m (smp.step1 p j)))
      { st with resp := resp1 }
    else if r = 1 then
      let vg2 := localStep2 st.val (fun j => decodeOptBool (m (smp.step2 p j)))
      let sub1 := if hp : p.val < n / 2 then some (π₁.init ⟨p.val, hp⟩ vg2.1) else none
      { st with vg := vg2, sub1 := sub1 }
    else if 2 ≤ r ∧ r < 2 + R₁ then
      if hp : p.val < n / 2 then
        let sub1' := st.sub1.map (fun s =>
          π₁.update (r - 2) ⟨p.val, hp⟩ s (fun u => m (embedC1 n u)))
        { st with sub1 := sub1' }
      else st
    else if r = 2 + R₁ then
      let val3 := localStep3 st.vg (fun j => decodeOptBool (m (embedC1 n (smp.step3 p j))))
      { st with val := val3 }
    else if r = 3 + R₁ then
      let resp4 := localStep1 θ₁ (fun j => decodeOptBool (m (smp.step4 p j)))
      { st with resp := resp4 }
    else if r = 4 + R₁ then
      let vg5 := localStep2 st.val (fun j => decodeOptBool (m (smp.step5 p j)))
      let sub2 := if hp : n / 2 ≤ p.val then
          some (π₂.init ⟨p.val - n / 2, by omega⟩ vg5.1)
        else none
      { st with vg := vg5, sub2 := sub2 }
    else if 5 + R₁ ≤ r ∧ r < 5 + R₁ + R₂ then
      if hp : n / 2 ≤ p.val then
        let sub2' := st.sub2.map (fun s =>
          π₂.update (r - (5 + R₁)) ⟨p.val - n / 2, by omega⟩ s (fun u => m (embedC2 n u)))
        { st with sub2 := sub2' }
      else st
    else if r = 5 + R₁ + R₂ then
      let out6 := localStep3 st.vg (fun j => decodeOptBool (m (embedC2 n (smp.step6 p j))))
      { st with val := out6 }
    else st
  output _ st := st.val

/-! ### Projection lemmas for `combineRPK` (preventing record unfolding in `simp`) -/

private theorem combineRPK_send_r0 {n k : ℕ} {S₁ S₂ : Type}
    (θ₁ : ℝ) (smp : SamplingChoice n k)
    (R₁ : ℕ) (π₁ : Protocol (Fin (n / 2)) S₁ (Option (List Bool)))
    (R₂ : ℕ) (π₂ : Protocol (Fin (n - n / 2)) S₂ (Option (List Bool)))
    (q p : Fin n) (st : CombineState S₁ S₂) :
    (combineRPK θ₁ smp R₁ π₁ R₂ π₂).send 0 q st p =
      if Samples smp.step1 p q then some [st.val] else none := rfl

private theorem combineRPK_send_r1 {n k : ℕ} {S₁ S₂ : Type}
    (θ₁ : ℝ) (smp : SamplingChoice n k)
    (R₁ : ℕ) (π₁ : Protocol (Fin (n / 2)) S₁ (Option (List Bool)))
    (R₂ : ℕ) (π₂ : Protocol (Fin (n - n / 2)) S₂ (Option (List Bool)))
    (q p : Fin n) (st : CombineState S₁ S₂) :
    (combineRPK θ₁ smp R₁ π₁ R₂ π₂).send 1 q st p =
      if Samples smp.step2 p q then encodeOptBool st.resp else none := rfl

private theorem combineRPK_send_c1 {n k : ℕ} {S₁ S₂ : Type}
    (θ₁ : ℝ) (smp : SamplingChoice n k)
    (R₁ : ℕ) (π₁ : Protocol (Fin (n / 2)) S₁ (Option (List Bool)))
    (R₂ : ℕ) (π₂ : Protocol (Fin (n - n / 2)) S₂ (Option (List Bool)))
    {r : ℕ} (hr1 : 2 ≤ r) (hr2 : r < 2 + R₁) (q p : Fin n) (st : CombineState S₁ S₂) :
    (combineRPK θ₁ smp R₁ π₁ R₂ π₂).send r q st p =
      if hq : q.val < n / 2 then
        if hp : p.val < n / 2 then
          match st.sub1 with
          | some s => π₁.send (r - 2) ⟨q.val, hq⟩ s ⟨p.val, hp⟩
          | none => none
        else none
      else none := by
  change (if r = 0 then _ else if r = 1 then _ else if 2 ≤ r ∧ r < 2 + R₁ then _ else _) = _
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨hr1, hr2⟩]

private theorem combineRPK_send_r3 {n k : ℕ} {S₁ S₂ : Type}
    (θ₁ : ℝ) (smp : SamplingChoice n k)
    (R₁ : ℕ) (π₁ : Protocol (Fin (n / 2)) S₁ (Option (List Bool)))
    (R₂ : ℕ) (π₂ : Protocol (Fin (n - n / 2)) S₂ (Option (List Bool)))
    (q p : Fin n) (st : CombineState S₁ S₂) :
    (combineRPK θ₁ smp R₁ π₁ R₂ π₂).send (2 + R₁) q st p =
      if hq : q.val < n / 2 then
        if Samples smp.step3 p ⟨q.val, hq⟩ then
          match st.sub1 with
          | some s => some [π₁.output ⟨q.val, hq⟩ s]
          | none => none
        else none
      else none := by
  change (if 2 + R₁ = 0 then _ else if 2 + R₁ = 1 then _
    else if 2 ≤ 2 + R₁ ∧ 2 + R₁ < 2 + R₁ then _ else if 2 + R₁ = 2 + R₁ then _ else _) = _
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

private theorem combineRPK_send_r4 {n k : ℕ} {S₁ S₂ : Type}
    (θ₁ : ℝ) (smp : SamplingChoice n k)
    (R₁ : ℕ) (π₁ : Protocol (Fin (n / 2)) S₁ (Option (List Bool)))
    (R₂ : ℕ) (π₂ : Protocol (Fin (n - n / 2)) S₂ (Option (List Bool)))
    (q p : Fin n) (st : CombineState S₁ S₂) :
    (combineRPK θ₁ smp R₁ π₁ R₂ π₂).send (3 + R₁) q st p =
      if Samples smp.step4 p q then some [st.val] else none := by
  change (if 3 + R₁ = 0 then _ else if 3 + R₁ = 1 then _
    else if 2 ≤ 3 + R₁ ∧ 3 + R₁ < 2 + R₁ then _ else if 3 + R₁ = 2 + R₁ then _
    else if 3 + R₁ = 3 + R₁ then _ else _) = _
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl]

private theorem combineRPK_send_r5 {n k : ℕ} {S₁ S₂ : Type}
    (θ₁ : ℝ) (smp : SamplingChoice n k)
    (R₁ : ℕ) (π₁ : Protocol (Fin (n / 2)) S₁ (Option (List Bool)))
    (R₂ : ℕ) (π₂ : Protocol (Fin (n - n / 2)) S₂ (Option (List Bool)))
    (q p : Fin n) (st : CombineState S₁ S₂) :
    (combineRPK θ₁ smp R₁ π₁ R₂ π₂).send (4 + R₁) q st p =
      if Samples smp.step5 p q then encodeOptBool st.resp else none := by
  change (if 4 + R₁ = 0 then _ else if 4 + R₁ = 1 then _
    else if 2 ≤ 4 + R₁ ∧ 4 + R₁ < 2 + R₁ then _ else if 4 + R₁ = 2 + R₁ then _
    else if 4 + R₁ = 3 + R₁ then _ else if 4 + R₁ = 4 + R₁ then _ else _) = _
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

private theorem combineRPK_send_c2 {n k : ℕ} {S₁ S₂ : Type}
    (θ₁ : ℝ) (smp : SamplingChoice n k)
    (R₁ : ℕ) (π₁ : Protocol (Fin (n / 2)) S₁ (Option (List Bool)))
    (R₂ : ℕ) (π₂ : Protocol (Fin (n - n / 2)) S₂ (Option (List Bool)))
    {r : ℕ} (hr1 : 5 + R₁ ≤ r) (hr2 : r < 5 + R₁ + R₂) (q p : Fin n) (st : CombineState S₁ S₂) :
    (combineRPK θ₁ smp R₁ π₁ R₂ π₂).send r q st p =
      if hq : n / 2 ≤ q.val then
        if hp : n / 2 ≤ p.val then
          match st.sub2 with
          | some s =>
              π₂.send (r - (5 + R₁)) ⟨q.val - n / 2, by omega⟩ s ⟨p.val - n / 2, by omega⟩
          | none => none
        else none
      else none := by
  change (if r = 0 then _ else if r = 1 then _ else if 2 ≤ r ∧ r < 2 + R₁ then _
    else if r = 2 + R₁ then _ else if r = 3 + R₁ then _ else if r = 4 + R₁ then _
    else if 5 + R₁ ≤ r ∧ r < 5 + R₁ + R₂ then _ else _) = _
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left ⟨hr1, hr2⟩]

private theorem combineRPK_send_r6 {n k : ℕ} {S₁ S₂ : Type}
    (θ₁ : ℝ) (smp : SamplingChoice n k)
    (R₁ : ℕ) (π₁ : Protocol (Fin (n / 2)) S₁ (Option (List Bool)))
    (R₂ : ℕ) (π₂ : Protocol (Fin (n - n / 2)) S₂ (Option (List Bool)))
    (q p : Fin n) (st : CombineState S₁ S₂) :
    (combineRPK θ₁ smp R₁ π₁ R₂ π₂).send (5 + R₁ + R₂) q st p =
      if hq : n / 2 ≤ q.val then
        if Samples smp.step6 p ⟨q.val - n / 2, by omega⟩ then
          match st.sub2 with
          | some s => some [π₂.output ⟨q.val - n / 2, by omega⟩ s]
          | none => none
        else none
      else none := by
  change (if 5 + R₁ + R₂ = 0 then _ else if 5 + R₁ + R₂ = 1 then _
    else if 2 ≤ 5 + R₁ + R₂ ∧ 5 + R₁ + R₂ < 2 + R₁ then _ else if 5 + R₁ + R₂ = 2 + R₁ then _
    else if 5 + R₁ + R₂ = 3 + R₁ then _ else if 5 + R₁ + R₂ = 4 + R₁ then _
    else if 5 + R₁ ≤ 5 + R₁ + R₂ ∧ 5 + R₁ + R₂ < 5 + R₁ + R₂ then _
    else if 5 + R₁ + R₂ = 5 + R₁ + R₂ then _ else _) = _
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl]

private theorem combineRPK_update_r0 {n k : ℕ} {S₁ S₂ : Type}
    (θ₁ : ℝ) (smp : SamplingChoice n k)
    (R₁ : ℕ) (π₁ : Protocol (Fin (n / 2)) S₁ (Option (List Bool)))
    (R₂ : ℕ) (π₂ : Protocol (Fin (n - n / 2)) S₂ (Option (List Bool)))
    (p : Fin n) (st : CombineState S₁ S₂) (m : Fin n → Option (List Bool)) :
    (combineRPK θ₁ smp R₁ π₁ R₂ π₂).update 0 p st m =
      { st with resp := localStep1 θ₁ (fun j => decodeOptBool (m (smp.step1 p j))) } := rfl

private theorem combineRPK_update_r1 {n k : ℕ} {S₁ S₂ : Type}
    (θ₁ : ℝ) (smp : SamplingChoice n k)
    (R₁ : ℕ) (π₁ : Protocol (Fin (n / 2)) S₁ (Option (List Bool)))
    (R₂ : ℕ) (π₂ : Protocol (Fin (n - n / 2)) S₂ (Option (List Bool)))
    (p : Fin n) (st : CombineState S₁ S₂) (m : Fin n → Option (List Bool)) :
    (combineRPK θ₁ smp R₁ π₁ R₂ π₂).update 1 p st m =
      let vg2 := localStep2 st.val (fun j => decodeOptBool (m (smp.step2 p j)))
      let sub1 := if hp : p.val < n / 2 then some (π₁.init ⟨p.val, hp⟩ vg2.1) else none
      { st with vg := vg2, sub1 := sub1 } := rfl

private theorem combineRPK_update_c1 {n k : ℕ} {S₁ S₂ : Type}
    (θ₁ : ℝ) (smp : SamplingChoice n k)
    (R₁ : ℕ) (π₁ : Protocol (Fin (n / 2)) S₁ (Option (List Bool)))
    (R₂ : ℕ) (π₂ : Protocol (Fin (n - n / 2)) S₂ (Option (List Bool)))
    {r : ℕ} (hr1 : 2 ≤ r) (hr2 : r < 2 + R₁) (p : Fin n) (st : CombineState S₁ S₂)
    (m : Fin n → Option (List Bool)) :
    (combineRPK θ₁ smp R₁ π₁ R₂ π₂).update r p st m =
      if hp : p.val < n / 2 then
        { st with sub1 := st.sub1.map (fun s =>
            π₁.update (r - 2) ⟨p.val, hp⟩ s (fun u => m (embedC1 n u))) }
      else st := by
  change (if r = 0 then _ else if r = 1 then _ else if 2 ≤ r ∧ r < 2 + R₁ then _ else _) = _
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨hr1, hr2⟩]

private theorem combineRPK_update_r3 {n k : ℕ} {S₁ S₂ : Type}
    (θ₁ : ℝ) (smp : SamplingChoice n k)
    (R₁ : ℕ) (π₁ : Protocol (Fin (n / 2)) S₁ (Option (List Bool)))
    (R₂ : ℕ) (π₂ : Protocol (Fin (n - n / 2)) S₂ (Option (List Bool)))
    (p : Fin n) (st : CombineState S₁ S₂) (m : Fin n → Option (List Bool)) :
    (combineRPK θ₁ smp R₁ π₁ R₂ π₂).update (2 + R₁) p st m =
      { st with val := (localStep3 st.vg
          fun j => decodeOptBool (m (embedC1 n (smp.step3 p j)))) } := by
  change (if 2 + R₁ = 0 then _ else if 2 + R₁ = 1 then _
    else if 2 ≤ 2 + R₁ ∧ 2 + R₁ < 2 + R₁ then _ else if 2 + R₁ = 2 + R₁ then _ else _) = _
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

private theorem combineRPK_update_r4 {n k : ℕ} {S₁ S₂ : Type}
    (θ₁ : ℝ) (smp : SamplingChoice n k)
    (R₁ : ℕ) (π₁ : Protocol (Fin (n / 2)) S₁ (Option (List Bool)))
    (R₂ : ℕ) (π₂ : Protocol (Fin (n - n / 2)) S₂ (Option (List Bool)))
    (p : Fin n) (st : CombineState S₁ S₂) (m : Fin n → Option (List Bool)) :
    (combineRPK θ₁ smp R₁ π₁ R₂ π₂).update (3 + R₁) p st m =
      { st with resp := localStep1 θ₁ (fun j => decodeOptBool (m (smp.step4 p j))) } := by
  change (if 3 + R₁ = 0 then _ else if 3 + R₁ = 1 then _
    else if 2 ≤ 3 + R₁ ∧ 3 + R₁ < 2 + R₁ then _ else if 3 + R₁ = 2 + R₁ then _
    else if 3 + R₁ = 3 + R₁ then _ else _) = _
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl]

private theorem combineRPK_update_r5 {n k : ℕ} {S₁ S₂ : Type}
    (θ₁ : ℝ) (smp : SamplingChoice n k)
    (R₁ : ℕ) (π₁ : Protocol (Fin (n / 2)) S₁ (Option (List Bool)))
    (R₂ : ℕ) (π₂ : Protocol (Fin (n - n / 2)) S₂ (Option (List Bool)))
    (p : Fin n) (st : CombineState S₁ S₂) (m : Fin n → Option (List Bool)) :
    (combineRPK θ₁ smp R₁ π₁ R₂ π₂).update (4 + R₁) p st m =
      let vg5 := localStep2 st.val (fun j => decodeOptBool (m (smp.step5 p j)))
      let sub2 := if hp : n / 2 ≤ p.val then
          some (π₂.init ⟨p.val - n / 2, by omega⟩ vg5.1)
        else none
      { st with vg := vg5, sub2 := sub2 } := by
  change (if 4 + R₁ = 0 then _ else if 4 + R₁ = 1 then _
    else if 2 ≤ 4 + R₁ ∧ 4 + R₁ < 2 + R₁ then _ else if 4 + R₁ = 2 + R₁ then _
    else if 4 + R₁ = 3 + R₁ then _ else if 4 + R₁ = 4 + R₁ then _ else _) = _
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

private theorem combineRPK_update_c2 {n k : ℕ} {S₁ S₂ : Type}
    (θ₁ : ℝ) (smp : SamplingChoice n k)
    (R₁ : ℕ) (π₁ : Protocol (Fin (n / 2)) S₁ (Option (List Bool)))
    (R₂ : ℕ) (π₂ : Protocol (Fin (n - n / 2)) S₂ (Option (List Bool)))
    {r : ℕ} (hr1 : 5 + R₁ ≤ r) (hr2 : r < 5 + R₁ + R₂) (p : Fin n) (st : CombineState S₁ S₂)
    (m : Fin n → Option (List Bool)) :
    (combineRPK θ₁ smp R₁ π₁ R₂ π₂).update r p st m =
      if hp : n / 2 ≤ p.val then
        { st with sub2 := st.sub2.map (fun s =>
            π₂.update (r - (5 + R₁)) ⟨p.val - n / 2, by omega⟩ s (fun u => m (embedC2 n u))) }
      else st := by
  change (if r = 0 then _ else if r = 1 then _ else if 2 ≤ r ∧ r < 2 + R₁ then _
    else if r = 2 + R₁ then _ else if r = 3 + R₁ then _ else if r = 4 + R₁ then _
    else if 5 + R₁ ≤ r ∧ r < 5 + R₁ + R₂ then _ else _) = _
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left ⟨hr1, hr2⟩]

private theorem combineRPK_update_r6 {n k : ℕ} {S₁ S₂ : Type}
    (θ₁ : ℝ) (smp : SamplingChoice n k)
    (R₁ : ℕ) (π₁ : Protocol (Fin (n / 2)) S₁ (Option (List Bool)))
    (R₂ : ℕ) (π₂ : Protocol (Fin (n - n / 2)) S₂ (Option (List Bool)))
    (p : Fin n) (st : CombineState S₁ S₂) (m : Fin n → Option (List Bool)) :
    (combineRPK θ₁ smp R₁ π₁ R₂ π₂).update (5 + R₁ + R₂) p st m =
      { st with val := (localStep3 st.vg
          fun j => decodeOptBool (m (embedC2 n (smp.step6 p j)))) } := by
  change (if 5 + R₁ + R₂ = 0 then _ else if 5 + R₁ + R₂ = 1 then _
    else if 2 ≤ 5 + R₁ + R₂ ∧ 5 + R₁ + R₂ < 2 + R₁ then _ else if 5 + R₁ + R₂ = 2 + R₁ then _
    else if 5 + R₁ + R₂ = 3 + R₁ then _ else if 5 + R₁ + R₂ = 4 + R₁ then _
    else if 5 + R₁ ≤ 5 + R₁ + R₂ ∧ 5 + R₁ + R₂ < 5 + R₁ + R₂ then _
    else if 5 + R₁ + R₂ = 5 + R₁ + R₂ then _ else _) = _
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl]

/-! ### Trace correspondence and bit complexity of `combineRPK` -/

/-- Each sampling round of `combineRPK` sends at most `n * k` bits from correct processors. -/
private theorem bits_sample_step_le {n m k : ℕ} (F : Finset (Fin n))
    (emb : Fin m → Fin n) (s : Fin n → Fin k → Fin m)
    (msg : Fin n → Fin n → Option (List Bool))
    (hcost : ∀ q p, bitCost (msg q p) ≤ 1)
    (hsupp : ∀ q p, msg q p ≠ none → ∃ j : Fin k, emb (s p j) = q) :
    ∑ q ∈ univ.filter (· ∉ F), ∑ p : Fin n, bitCost (msg q p) ≤ n * k := by
  classical
  calc ∑ q ∈ univ.filter (· ∉ F), ∑ p : Fin n, bitCost (msg q p)
      ≤ ∑ q : Fin n, ∑ p : Fin n, bitCost (msg q p) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ ≤ ∑ q : Fin n, ∑ p : Fin n, (if ∃ j : Fin k, emb (s p j) = q then 1 else 0) := by
        refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun p _ => ?_
        by_cases hnone : msg q p = none
        · rw [hnone]; simp
        · rw [ite_eq_left (hsupp q p hnone)]; exact hcost q p
    _ = ∑ p : Fin n, ∑ q : Fin n, (if ∃ j : Fin k, emb (s p j) = q then 1 else 0) :=
        Finset.sum_comm
    _ ≤ ∑ _p : Fin n, k := by
        refine Finset.sum_le_sum fun p _ => ?_
        have hsum : ∑ q : Fin n, (if ∃ j : Fin k, emb (s p j) = q then 1 else 0) =
            ((univ : Finset (Fin k)).image (fun j => emb (s p j))).card := by
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1; ext q
          simp [mem_image]
        rw [hsum]
        calc ((univ : Finset (Fin k)).image (fun j => emb (s p j))).card
            ≤ (univ : Finset (Fin k)).card := Finset.card_image_le
          _ = k := by simp
    _ = n * k := by simp

/-- Extract the induced `RPKAdversary`, committee adversaries, and trace correspondence for a
`combineRPK` execution `(F, adv, x)`. -/
private theorem combineRPK_trace_and_bits {n k : ℕ} {S₁ S₂ : Type}
    (θ₁ : ℝ) (smp : SamplingChoice n k)
    (R₁ : ℕ) (π₁ : Protocol (Fin (n / 2)) S₁ (Option (List Bool)))
    (R₂ : ℕ) (π₂ : Protocol (Fin (n - n / 2)) S₂ (Option (List Bool)))
    (F : Finset (Fin n)) (adv : ℕ → Fin n → Fin n → Option (List Bool)) (x : Fin n → Bool) :
    let π := combineRPK θ₁ smp R₁ π₁ R₂ π₂
    let adv₁ : ℕ → Fin (n / 2) → Fin (n / 2) → Option (List Bool) :=
      fun r u w => adv (2 + r) (embedC1 n u) (embedC1 n w)
    let adv₂ : ℕ → Fin (n - n / 2) → Fin (n - n / 2) → Option (List Bool) :=
      fun r u w => adv (5 + R₁ + r) (embedC2 n u) (embedC2 n w)
    let advRPK : RPKAdversary n :=
      { byz1 := fun q p => decodeOptBool (adv 0 q p)
        byz2 := fun q p => decodeOptBool (adv 1 q p)
        byz3 := fun u p => decodeOptBool (adv (2 + R₁) (embedC1 n u) p)
        byz4 := fun q p => decodeOptBool (adv (3 + R₁) q p)
        byz5 := fun q p => decodeOptBool (adv (4 + R₁) q p)
        byz6 := fun u p => decodeOptBool (adv (5 + R₁ + R₂) (embedC2 n u) p) }
    let resp1 := rpkStep1 θ₁ F x smp.step1 advRPK.byz1
    let vg2 := rpkStep2 F x resp1 smp.step2 advRPK.byz2
    let inC1 : Fin (n / 2) → Bool := fun u => (vg2 (embedC1 n u)).1
    let outC1 : Fin (n / 2) → Bool := fun u => π₁.decision (faultyC1 F) adv₁ inC1 R₁ u
    let val3 := rpkStep3 F (embedC1 n) vg2 outC1 smp.step3 advRPK.byz3
    let resp4 := rpkStep1 θ₁ F val3 smp.step4 advRPK.byz4
    let vg5 := rpkStep2 F val3 resp4 smp.step5 advRPK.byz5
    let inC2 : Fin (n - n / 2) → Bool := fun u => (vg5 (embedC2 n u)).1
    let outC2 : Fin (n - n / 2) → Bool := fun u => π₂.decision (faultyC2 F) adv₂ inC2 R₂ u
    let tr := runRPK θ₁ F x smp advRPK outC1 outC2
    (∀ p : Fin n, π.decision F adv x (6 + R₁ + R₂) p = tr.out6 p) ∧
    (∀ u : Fin (n / 2), (tr.vg2 (embedC1 n u)).1 = inC1 u) ∧
    (∀ u : Fin (n - n / 2), (tr.vg5 (embedC2 n u)).1 = inC2 u) ∧
    correctBitsSent π F adv x (6 + R₁ + R₂) ≤
      6 * k * n +
      correctBitsSent π₁ (faultyC1 F) adv₁ inC1 R₁ +
      correctBitsSent π₂ (faultyC2 F) adv₂ inC2 R₂ := by
  intro π adv₁ adv₂ advRPK resp1 vg2 inC1 outC1 val3 resp4 vg5 inC2 outC2 tr
  -- Round 0 -> Round 1: `val = x`, `resp = resp1`.
  have hst0 : ∀ p : Fin n, (π.state F adv x 0 p).val = x p := fun _ => rfl
  have hst1 : ∀ p : Fin n,
      (π.state F adv x 1 p).val = x p ∧ (π.state F adv x 1 p).resp = resp1 p := by
    intro p
    rw [Protocol.state, combineRPK_update_r0]
    refine ⟨rfl, ?_⟩
    change localStep1 θ₁ (fun j => decodeOptBool (if smp.step1 p j ∈ F then adv 0 (smp.step1 p j) p
      else π.send 0 (smp.step1 p j) (π.state F adv x 0 (smp.step1 p j)) p)) = resp1 p
    have hmsg : (fun j : Fin k => decodeOptBool (if smp.step1 p j ∈ F then adv 0 (smp.step1 p j) p
        else π.send 0 (smp.step1 p j) (π.state F adv x 0 (smp.step1 p j)) p)) =
        (fun j : Fin k => if smp.step1 p j ∈ F then advRPK.byz1 (smp.step1 p j) p
          else some (x (smp.step1 p j))) := by
      funext j
      by_cases hF : smp.step1 p j ∈ F
      · simp [hF, advRPK]
      · simp only [hF, ↓reduceIte]
        rw [combineRPK_send_r0, ite_eq_left ⟨j, rfl⟩, hst0]
        rfl
    rw [hmsg]
    rfl
  -- Round 1 -> Round 2: `vg = vg2`, `sub1 = some (π₁.init u (inC1 u))` for `p = embedC1 u`.
  have hst2_vg : ∀ p : Fin n, (π.state F adv x 2 p).vg = vg2 p := by
    intro p
    rw [Protocol.state, combineRPK_update_r1]
    dsimp only
    rw [(hst1 p).1]
    have hmsg : (fun j : Fin k => decodeOptBool (if smp.step2 p j ∈ F then adv 1 (smp.step2 p j) p
        else π.send 1 (smp.step2 p j) (π.state F adv x 1 (smp.step2 p j)) p)) =
        (fun j : Fin k => if smp.step2 p j ∈ F then advRPK.byz2 (smp.step2 p j) p
          else resp1 (smp.step2 p j)) := by
      funext j
      by_cases hF : smp.step2 p j ∈ F
      · simp [hF, advRPK]
      · simp only [hF, ↓reduceIte]
        rw [combineRPK_send_r1, ite_eq_left ⟨j, rfl⟩, (hst1 _).2, decodeOptBool_encodeOptBool]
    rw [hmsg]
    rfl
  have hst2_sub1 : ∀ u : Fin (n / 2),
      (π.state F adv x 2 (embedC1 n u)).sub1 = some (π₁.init u (inC1 u)) := by
    intro u
    have hvg := hst2_vg (embedC1 n u)
    rw [Protocol.state, combineRPK_update_r1] at hvg ⊢
    dsimp only at hvg ⊢
    rw [dite_eq_left (show (embedC1 n u).val < n / 2 from u.isLt)]
    have hu : (⟨(embedC1 n u).val, u.isLt⟩ : Fin (n / 2)) = u := Fin.ext rfl
    rw [hu, hvg]
  -- Rounds `2 .. 2 + R₁`: `vg` unchanged and `sub1` tracks `π₁.state`!
  have hstC1 : ∀ r ≤ R₁,
      (∀ p : Fin n, (π.state F adv x (2 + r) p).vg = vg2 p) ∧
      (∀ u : Fin (n / 2),
        (π.state F adv x (2 + r) (embedC1 n u)).sub1 =
          some (π₁.state (faultyC1 F) adv₁ inC1 r u)) := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨hst2_vg, hst2_sub1⟩
    | succ r ih =>
      intro hr
      have hrlt : r < R₁ := Nat.lt_of_succ_le hr
      have ⟨hvg_prev, hsub_prev⟩ := ih hrlt.le
      constructor
      · intro p
        rw [show 2 + (r + 1) = (2 + r) + 1 by omega, Protocol.state,
          combineRPK_update_c1 θ₁ smp R₁ π₁ R₂ π₂ (by omega) (by omega)]
        split_ifs <;> exact hvg_prev p
      · intro u
        rw [show 2 + (r + 1) = (2 + r) + 1 by omega, Protocol.state,
          combineRPK_update_c1 θ₁ smp R₁ π₁ R₂ π₂ (by omega) (by omega),
          dite_eq_left (show (embedC1 n u).val < n / 2 from u.isLt), hsub_prev u]
        simp only [Option.map_some, Option.some.injEq]
        rw [Protocol.state]
        have hu : (⟨(embedC1 n u).val, u.isLt⟩ : Fin (n / 2)) = u := Fin.ext rfl
        have hsub_eq : 2 + r - 2 = r := by omega
        rw [hu, hsub_eq]
        congr 1
        funext w
        by_cases hwF : w ∈ faultyC1 F
        · have hwF' : embedC1 n w ∈ F := (mem_filter.mp hwF).2
          simp [hwF, hwF', adv₁]
        · have hwF' : embedC1 n w ∉ F := fun h => hwF (mem_filter.mpr ⟨mem_univ w, h⟩)
          simp only [hwF, hwF', ↓reduceIte]
          rw [combineRPK_send_c1 θ₁ smp R₁ π₁ R₂ π₂ (by omega) (by omega),
            dite_eq_left (show (embedC1 n w).val < n / 2 from w.isLt),
            dite_eq_left (show (embedC1 n u).val < n / 2 from u.isLt), hsub_prev w]
          have hw : (⟨(embedC1 n w).val, w.isLt⟩ : Fin (n / 2)) = w := Fin.ext rfl
          rw [hw, hu, hsub_eq]
  have ⟨hvg_2R1, hsub_2R1⟩ := hstC1 R₁ le_rfl
  -- Round `2 + R₁` -> `3 + R₁`: `val = val3`.
  have hst3 : ∀ p : Fin n, (π.state F adv x (3 + R₁) p).val = val3 p := by
    intro p
    rw [show 3 + R₁ = (2 + R₁) + 1 by omega, Protocol.state, combineRPK_update_r3]
    dsimp only
    rw [hvg_2R1 p]
    have hmsg : (fun j : Fin k => decodeOptBool
        (if embedC1 n (smp.step3 p j) ∈ F then adv (2 + R₁) (embedC1 n (smp.step3 p j)) p
         else π.send (2 + R₁) (embedC1 n (smp.step3 p j))
           (π.state F adv x (2 + R₁) (embedC1 n (smp.step3 p j))) p)) =
        (fun j : Fin k => if embedC1 n (smp.step3 p j) ∈ F then advRPK.byz3 (smp.step3 p j) p
          else some (outC1 (smp.step3 p j))) := by
      funext j
      by_cases hF : embedC1 n (smp.step3 p j) ∈ F
      · simp [hF, advRPK]
      · simp only [hF, ↓reduceIte]
        let u := smp.step3 p j
        rw [combineRPK_send_r3, dite_eq_left (show (embedC1 n u).val < n / 2 from u.isLt)]
        have hu : (⟨(embedC1 n u).val, u.isLt⟩ : Fin (n / 2)) = u := Fin.ext rfl
        rw [hu, ite_eq_left ⟨j, rfl⟩, hsub_2R1 u]
        rfl
    rw [hmsg]
    rfl
  -- Round `3 + R₁` -> `4 + R₁`: `val = val3`, `resp = resp4`.
  have hst4 : ∀ p : Fin n,
      (π.state F adv x (4 + R₁) p).val = val3 p ∧
      (π.state F adv x (4 + R₁) p).resp = resp4 p := by
    intro p
    rw [show 4 + R₁ = (3 + R₁) + 1 by omega, Protocol.state, combineRPK_update_r4]
    refine ⟨hst3 p, ?_⟩
    have hmsg : (fun j : Fin k => decodeOptBool
        (if smp.step4 p j ∈ F then adv (3 + R₁) (smp.step4 p j) p
         else π.send (3 + R₁) (smp.step4 p j) (π.state F adv x (3 + R₁) (smp.step4 p j)) p)) =
        (fun j : Fin k => if smp.step4 p j ∈ F then advRPK.byz4 (smp.step4 p j) p
          else some (val3 (smp.step4 p j))) := by
      funext j
      by_cases hF : smp.step4 p j ∈ F
      · simp [hF, advRPK]
      · simp only [hF, ↓reduceIte]
        rw [combineRPK_send_r4, ite_eq_left ⟨j, rfl⟩, hst3]
        rfl
    rw [hmsg]
    rfl
  -- Round `4 + R₁` -> `5 + R₁`: `vg = vg5`, `sub2 = some (π₂.init u (inC2 u))`.
  have hst5_vg : ∀ p : Fin n, (π.state F adv x (5 + R₁) p).vg = vg5 p := by
    intro p
    rw [show 5 + R₁ = (4 + R₁) + 1 by omega, Protocol.state, combineRPK_update_r5]
    dsimp only
    rw [(hst4 p).1]
    have hmsg : (fun j : Fin k => decodeOptBool
        (if smp.step5 p j ∈ F then adv (4 + R₁) (smp.step5 p j) p
         else π.send (4 + R₁) (smp.step5 p j) (π.state F adv x (4 + R₁) (smp.step5 p j)) p)) =
        (fun j : Fin k => if smp.step5 p j ∈ F then advRPK.byz5 (smp.step5 p j) p
          else resp4 (smp.step5 p j)) := by
      funext j
      by_cases hF : smp.step5 p j ∈ F
      · simp [hF, advRPK]
      · simp only [hF, ↓reduceIte]
        rw [combineRPK_send_r5, ite_eq_left ⟨j, rfl⟩, (hst4 _).2, decodeOptBool_encodeOptBool]
    rw [hmsg]
    rfl
  have hst5_sub2 : ∀ u : Fin (n - n / 2),
      (π.state F adv x (5 + R₁) (embedC2 n u)).sub2 = some (π₂.init u (inC2 u)) := by
    intro u
    have hvg := hst5_vg (embedC2 n u)
    rw [show 5 + R₁ = (4 + R₁) + 1 by omega, Protocol.state, combineRPK_update_r5] at hvg ⊢
    dsimp only at hvg ⊢
    have hge : n / 2 ≤ (embedC2 n u).val := Nat.le_add_right _ _
    rw [dite_eq_left hge]
    have hu : (⟨(embedC2 n u).val - n / 2, by omega⟩ : Fin (n - n / 2)) = u :=
      Fin.ext (by simp)
    rw [hu, hvg]
  -- Rounds `5 + R₁ .. 5 + R₁ + R₂`: `vg` unchanged and `sub2` tracks `π₂.state`!
  have hstC2 : ∀ r ≤ R₂,
      (∀ p : Fin n, (π.state F adv x (5 + R₁ + r) p).vg = vg5 p) ∧
      (∀ u : Fin (n - n / 2),
        (π.state F adv x (5 + R₁ + r) (embedC2 n u)).sub2 =
          some (π₂.state (faultyC2 F) adv₂ inC2 r u)) := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨hst5_vg, hst5_sub2⟩
    | succ r ih =>
      intro hr
      have hrlt : r < R₂ := Nat.lt_of_succ_le hr
      have ⟨hvg_prev, hsub_prev⟩ := ih hrlt.le
      constructor
      · intro p
        rw [show 5 + R₁ + (r + 1) = (5 + R₁ + r) + 1 by omega, Protocol.state,
          combineRPK_update_c2 θ₁ smp R₁ π₁ R₂ π₂ (by omega) (by omega)]
        split_ifs <;> exact hvg_prev p
      · intro u
        have hge : n / 2 ≤ (embedC2 n u).val := Nat.le_add_right _ _
        rw [show 5 + R₁ + (r + 1) = (5 + R₁ + r) + 1 by omega, Protocol.state,
          combineRPK_update_c2 θ₁ smp R₁ π₁ R₂ π₂ (by omega) (by omega),
          dite_eq_left hge, hsub_prev u]
        simp only [Option.map_some, Option.some.injEq]
        rw [Protocol.state]
        have hu : (⟨(embedC2 n u).val - n / 2, by omega⟩ : Fin (n - n / 2)) = u :=
          Fin.ext (by simp)
        have hsub_eq : 5 + R₁ + r - (5 + R₁) = r := by omega
        rw [hu, hsub_eq]
        congr 1
        funext w
        by_cases hwF : w ∈ faultyC2 F
        · have hwF' : embedC2 n w ∈ F := (mem_filter.mp hwF).2
          simp [hwF, hwF', adv₂]
        · have hwF' : embedC2 n w ∉ F := fun h => hwF (mem_filter.mpr ⟨mem_univ w, h⟩)
          have hwge : n / 2 ≤ (embedC2 n w).val := Nat.le_add_right _ _
          simp only [hwF, hwF', ↓reduceIte]
          rw [combineRPK_send_c2 θ₁ smp R₁ π₁ R₂ π₂ (by omega) (by omega),
            dite_eq_left hwge, dite_eq_left hge, hsub_prev w]
          have hw : (⟨(embedC2 n w).val - n / 2, by omega⟩ : Fin (n - n / 2)) = w :=
            Fin.ext (by simp)
          rw [hw, hu, hsub_eq]
  have ⟨hvg_5R12, hsub_5R12⟩ := hstC2 R₂ le_rfl
  -- Round `5 + R₁ + R₂` -> `6 + R₁ + R₂`: final decision equals `tr.out6`.
  have hdec : ∀ p : Fin n, π.decision F adv x (6 + R₁ + R₂) p = tr.out6 p := by
    intro p
    rw [Protocol.decision, show 6 + R₁ + R₂ = (5 + R₁ + R₂) + 1 by omega, Protocol.state,
      combineRPK_update_r6]
    change localStep3 (π.state F adv x (5 + R₁ + R₂) p).vg _ = tr.out6 p
    rw [hvg_5R12 p]
    have hmsg : (fun j : Fin k => decodeOptBool
        (if embedC2 n (smp.step6 p j) ∈ F then adv (5 + R₁ + R₂) (embedC2 n (smp.step6 p j)) p
         else π.send (5 + R₁ + R₂) (embedC2 n (smp.step6 p j))
           (π.state F adv x (5 + R₁ + R₂) (embedC2 n (smp.step6 p j))) p)) =
        (fun j : Fin k => if embedC2 n (smp.step6 p j) ∈ F then advRPK.byz6 (smp.step6 p j) p
          else some (outC2 (smp.step6 p j))) := by
      funext j
      by_cases hF : embedC2 n (smp.step6 p j) ∈ F
      · simp [hF, advRPK]
      · simp only [hF, ↓reduceIte]
        let u := smp.step6 p j
        have hge : n / 2 ≤ (embedC2 n u).val := Nat.le_add_right _ _
        rw [combineRPK_send_r6, dite_eq_left hge]
        have hu : (⟨(embedC2 n u).val - n / 2, by omega⟩ : Fin (n - n / 2)) = u :=
          Fin.ext (by simp)
        rw [hu, ite_eq_left ⟨j, rfl⟩, hsub_5R12 u]
        rfl
    rw [hmsg]
    rfl
  refine ⟨hdec, fun _ => rfl, fun _ => rfl, ?_⟩
  -- Bit complexity bound: split `range (6 + R₁ + R₂)` into the 6 sampling rounds + 2 blocks.
  let roundCost (r : ℕ) : ℕ :=
    ∑ q ∈ univ.filter (· ∉ F), ∑ p : Fin n, bitCost (π.send r q (π.state F adv x r q) p)
  change ∑ r ∈ Finset.range (6 + R₁ + R₂), roundCost r ≤ _
  have hpart_sum : ∑ r ∈ Finset.range (6 + R₁ + R₂), roundCost r =
      roundCost 0 + roundCost 1 + (∑ r ∈ Finset.range R₁, roundCost (2 + r)) +
      roundCost (2 + R₁) + roundCost (3 + R₁) + roundCost (4 + R₁) +
      (∑ r ∈ Finset.range R₂, roundCost (5 + R₁ + r)) + roundCost (5 + R₁ + R₂) := by
    rw [show 6 + R₁ + R₂ = (5 + R₁ + R₂) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_add roundCost (5 + R₁) R₂,
      show 5 + R₁ = (4 + R₁) + 1 by omega, Finset.sum_range_succ,
      show 4 + R₁ = (3 + R₁) + 1 by omega, Finset.sum_range_succ,
      show 3 + R₁ = (2 + R₁) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_add roundCost 2 R₁,
      Finset.sum_range_succ, Finset.sum_range_one]
  rw [hpart_sum]
  have hrc0 : roundCost 0 ≤ n * k :=
    bits_sample_step_le F id smp.step1 (fun q p => π.send 0 q (π.state F adv x 0 q) p)
      (fun q p => by rw [combineRPK_send_r0]; split_ifs <;> simp)
      (fun q p hne => by
        rw [combineRPK_send_r0] at hne
        split_ifs at hne with hs
        · exact hs
        · exact (hne rfl).elim)
  have hrc1 : roundCost 1 ≤ n * k :=
    bits_sample_step_le F id smp.step2 (fun q p => π.send 1 q (π.state F adv x 1 q) p)
      (fun q p => by
        rw [combineRPK_send_r1]; split_ifs
        · exact bitCost_encodeOptBool_le _
        · simp)
      (fun q p hne => by
        rw [combineRPK_send_r1] at hne
        split_ifs at hne with hs
        · exact hs
        · exact (hne rfl).elim)
  have hrc3 : roundCost (2 + R₁) ≤ n * k :=
    bits_sample_step_le F (embedC1 n) smp.step3
      (fun q p => π.send (2 + R₁) q (π.state F adv x (2 + R₁) q) p)
      (fun q p => by
        rw [combineRPK_send_r3]
        split_ifs
        · cases (π.state F adv x (2 + R₁) q).sub1 <;> simp
        · simp
        · simp)
      (fun q p hne => by
        rw [combineRPK_send_r3] at hne
        split_ifs at hne with hq hs
        · rcases hs with ⟨j, hj⟩
          exact ⟨j, Fin.ext (by simpa using congrArg Fin.val hj)⟩
        · exact (hne rfl).elim
        · exact (hne rfl).elim)
  have hrc4 : roundCost (3 + R₁) ≤ n * k :=
    bits_sample_step_le F id smp.step4
      (fun q p => π.send (3 + R₁) q (π.state F adv x (3 + R₁) q) p)
      (fun q p => by rw [combineRPK_send_r4]; split_ifs <;> simp)
      (fun q p hne => by
        rw [combineRPK_send_r4] at hne
        split_ifs at hne with hs
        · exact hs
        · exact (hne rfl).elim)
  have hrc5 : roundCost (4 + R₁) ≤ n * k :=
    bits_sample_step_le F id smp.step5
      (fun q p => π.send (4 + R₁) q (π.state F adv x (4 + R₁) q) p)
      (fun q p => by
        rw [combineRPK_send_r5]; split_ifs
        · exact bitCost_encodeOptBool_le _
        · simp)
      (fun q p hne => by
        rw [combineRPK_send_r5] at hne
        split_ifs at hne with hs
        · exact hs
        · exact (hne rfl).elim)
  have hrc6 : roundCost (5 + R₁ + R₂) ≤ n * k :=
    bits_sample_step_le F (embedC2 n) smp.step6
      (fun q p => π.send (5 + R₁ + R₂) q (π.state F adv x (5 + R₁ + R₂) q) p)
      (fun q p => by
        rw [combineRPK_send_r6]
        split_ifs
        · cases (π.state F adv x (5 + R₁ + R₂) q).sub2 <;> simp
        · simp
        · simp)
      (fun q p hne => by
        rw [combineRPK_send_r6] at hne
        split_ifs at hne with hq hs
        · rcases hs with ⟨j, hj⟩
          refine ⟨j, Fin.ext ?_⟩
          have hv := congrArg Fin.val hj
          simp only [embedC2_val] at hv ⊢
          omega
        · exact (hne rfl).elim
        · exact (hne rfl).elim)
  have hblock1 : ∑ r ∈ Finset.range R₁, roundCost (2 + r) =
      correctBitsSent π₁ (faultyC1 F) adv₁ inC1 R₁ := by
    rw [correctBitsSent_eq_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrlt : r < R₁ := Finset.mem_range.mp hr
    have hsub_r := (hstC1 r hrlt.le).2
    have houter :
        roundCost (2 + r) =
        ∑ q ∈ (univ.filter (fun u : Fin (n / 2) => u ∉ faultyC1 F)).map
            ⟨embedC1 n, embedC1_injective n⟩,
          ∑ p : Fin n, bitCost (π.send (2 + r) q (π.state F adv x (2 + r) q) p) := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro q hq
        simp only [mem_map, Function.Embedding.coeFn_mk, mem_filter, mem_univ, true_and,
          mem_faultyC1_iff] at hq ⊢
        rcases hq with ⟨u, hu, rfl⟩
        exact hu
      · intro q hq hqnot
        refine Finset.sum_eq_zero fun p _ => ?_
        have hge : ¬ q.val < n / 2 := by
          intro hlt
          apply hqnot
          simp only [mem_map, Function.Embedding.coeFn_mk, mem_filter, mem_univ, true_and,
            mem_faultyC1_iff]
          exact ⟨⟨q.val, hlt⟩, by
            have heq : embedC1 n ⟨q.val, hlt⟩ = q := Fin.ext (by simp)
            simpa [heq] using (mem_filter.mp hq).2, Fin.ext (by simp)⟩
        rw [combineRPK_send_c1 θ₁ smp R₁ π₁ R₂ π₂ (by omega) (by omega), dite_eq_right hge]
        rfl
    rw [houter, Finset.sum_map]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Function.Embedding.coeFn_mk]
    have hinner :
        ∑ p : Fin n, bitCost (π.send (2 + r) (embedC1 n u)
            (π.state F adv x (2 + r) (embedC1 n u)) p) =
        ∑ p ∈ (univ : Finset (Fin (n / 2))).map ⟨embedC1 n, embedC1_injective n⟩,
          bitCost (π.send (2 + r) (embedC1 n u) (π.state F adv x (2 + r) (embedC1 n u)) p) := by
      symm
      refine Finset.sum_subset (subset_univ _) fun p _ hpnot => ?_
      have hge : ¬ p.val < n / 2 := by
        intro hlt
        apply hpnot
        simp only [mem_map, Function.Embedding.coeFn_mk, mem_univ, true_and]
        exact ⟨⟨p.val, hlt⟩, Fin.ext rfl⟩
      rw [combineRPK_send_c1 θ₁ smp R₁ π₁ R₂ π₂ (by omega) (by omega),
        dite_eq_left (show (embedC1 n u).val < n / 2 from u.isLt), dite_eq_right hge]
      rfl
    rw [hinner, Finset.sum_map]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Function.Embedding.coeFn_mk]
    rw [combineRPK_send_c1 θ₁ smp R₁ π₁ R₂ π₂ (by omega) (by omega),
      dite_eq_left (show (embedC1 n u).val < n / 2 from u.isLt),
      dite_eq_left (show (embedC1 n w).val < n / 2 from w.isLt), hsub_r u]
    have hu : (⟨(embedC1 n u).val, u.isLt⟩ : Fin (n / 2)) = u := Fin.ext rfl
    have hw : (⟨(embedC1 n w).val, w.isLt⟩ : Fin (n / 2)) = w := Fin.ext rfl
    have hsub_eq : 2 + r - 2 = r := by omega
    rw [hu, hw, hsub_eq]
  have hblock2 : ∑ r ∈ Finset.range R₂, roundCost (5 + R₁ + r) =
      correctBitsSent π₂ (faultyC2 F) adv₂ inC2 R₂ := by
    rw [correctBitsSent_eq_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrlt : r < R₂ := Finset.mem_range.mp hr
    have hsub_r := (hstC2 r hrlt.le).2
    have houter :
        roundCost (5 + R₁ + r) =
        ∑ q ∈ (univ.filter (fun u : Fin (n - n / 2) => u ∉ faultyC2 F)).map
            ⟨embedC2 n, embedC2_injective n⟩,
          ∑ p : Fin n, bitCost (π.send (5 + R₁ + r) q (π.state F adv x (5 + R₁ + r) q) p) := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro q hq
        simp only [mem_map, Function.Embedding.coeFn_mk, mem_filter, mem_univ, true_and,
          mem_faultyC2_iff] at hq ⊢
        rcases hq with ⟨u, hu, rfl⟩
        exact hu
      · intro q hq hqnot
        refine Finset.sum_eq_zero fun p _ => ?_
        have hlt : ¬ n / 2 ≤ q.val := by
          intro hge
          apply hqnot
          simp only [mem_map, Function.Embedding.coeFn_mk, mem_filter, mem_univ, true_and,
            mem_faultyC2_iff]
          refine ⟨⟨q.val - n / 2, by omega⟩, ?_, Fin.ext (by simp; omega)⟩
          have heq : embedC2 n ⟨q.val - n / 2, by omega⟩ = q :=
            Fin.ext (by simp; omega)
          rw [heq]
          exact (mem_filter.mp hq).2
        rw [combineRPK_send_c2 θ₁ smp R₁ π₁ R₂ π₂ (by omega) (by omega), dite_eq_right hlt]
        rfl
    rw [houter, Finset.sum_map]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Function.Embedding.coeFn_mk]
    have hge_u : n / 2 ≤ (embedC2 n u).val := Nat.le_add_right _ _
    have hinner :
        ∑ p : Fin n, bitCost (π.send (5 + R₁ + r) (embedC2 n u)
            (π.state F adv x (5 + R₁ + r) (embedC2 n u)) p) =
        ∑ p ∈ (univ : Finset (Fin (n - n / 2))).map ⟨embedC2 n, embedC2_injective n⟩,
          bitCost (π.send (5 + R₁ + r) (embedC2 n u)
            (π.state F adv x (5 + R₁ + r) (embedC2 n u)) p) := by
      symm
      refine Finset.sum_subset (subset_univ _) fun p _ hpnot => ?_
      have hlt : ¬ n / 2 ≤ p.val := by
        intro hge
        apply hpnot
        simp only [mem_map, Function.Embedding.coeFn_mk, mem_univ, true_and]
        exact ⟨⟨p.val - n / 2, by omega⟩, Fin.ext (by simp; omega)⟩
      rw [combineRPK_send_c2 θ₁ smp R₁ π₁ R₂ π₂ (by omega) (by omega),
        dite_eq_left hge_u, dite_eq_right hlt]
      rfl
    rw [hinner, Finset.sum_map]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Function.Embedding.coeFn_mk]
    have hge_w : n / 2 ≤ (embedC2 n w).val := Nat.le_add_right _ _
    rw [combineRPK_send_c2 θ₁ smp R₁ π₁ R₂ π₂ (by omega) (by omega),
      dite_eq_left hge_u, dite_eq_left hge_w, hsub_r u]
    have hu : (⟨(embedC2 n u).val - n / 2, by omega⟩ : Fin (n - n / 2)) = u :=
      Fin.ext (by simp)
    have hw : (⟨(embedC2 n w).val - n / 2, by omega⟩ : Fin (n - n / 2)) = w :=
      Fin.ext (by simp)
    have hsub_eq : 5 + R₁ + r - (5 + R₁) = r := by omega
    rw [hu, hw, hsub_eq]
  rw [hblock1, hblock2]
  have h6 : 6 * (n * k) = 6 * k * n := by ring
  omega

/-! ### Part 3: Recursive construction and exact `O(n log n)` / `O(f log f)` bounds -/

/-- Exact recursive construction of deterministic `ε`-RPK on `Fin n` with explicit bit complexity
`6 * k * n * Nat.clog 2 n + n` (`main.tex:500-539`). -/
theorem exists_epsilonRPK {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3) :
    ∃ k : ℕ, 0 < k ∧
      ∀ n : ℕ, ∃ (S : Type) (R : ℕ) (π : Protocol (Fin n) S (Option (List Bool))),
        (∀ f : ℕ, (f : ℝ) < (n : ℝ) * (1 / 3 - ε) → SolvesEpsilonBA π ε f R) ∧
        (∀ (F : Finset (Fin n)) (adv : ℕ → Fin n → Fin n → Option (List Bool)) (x : Fin n → Bool),
          correctBitsSent π F adv x R ≤ 6 * k * n * Nat.clog 2 n + n) := by
  obtain ⟨k, hk_pos, hsmp_all⟩ := exists_good_sampling_choice hε0
  refine ⟨k, hk_pos, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn2 : n ≤ 2
    · refine ⟨Bool, 1, baseEpsilonBA n,
        fun f hf => baseEpsilonBA_solves hn2 hε0 hf,
        fun F adv x => (baseEpsilonBA_bits_le n F adv x).trans (Nat.le_add_left _ _)⟩
    · have hn_gt2 : 2 < n := by omega
      obtain ⟨S₁, R₁, π₁, hsol1, hbits1⟩ := ih (n / 2) (by omega)
      obtain ⟨S₂, R₂, π₂, hsol2, hbits2⟩ := ih (n - n / 2) (by omega)
      obtain ⟨smp, hsmp⟩ := hsmp_all hn_gt2
      let π := combineRPK (2 / 3 - ε / 4) smp R₁ π₁ R₂ π₂
      refine ⟨CombineState S₁ S₂, 6 + R₁ + R₂, π, ?_, ?_⟩
      · intro f hf
        constructor
        intro F hF adv x
        obtain ⟨hdec, _, _, _⟩ :=
          combineRPK_trace_and_bits (2 / 3 - ε / 4) smp R₁ π₁ R₂ π₂ F adv x
        let adv₁ : ℕ → Fin (n / 2) → Fin (n / 2) → Option (List Bool) :=
          fun r u w => adv (2 + r) (embedC1 n u) (embedC1 n w)
        let adv₂ : ℕ → Fin (n - n / 2) → Fin (n - n / 2) → Option (List Bool) :=
          fun r u w => adv (5 + R₁ + r) (embedC2 n u) (embedC2 n w)
        let advRPK : RPKAdversary n :=
          { byz1 := fun q p => decodeOptBool (adv 0 q p)
            byz2 := fun q p => decodeOptBool (adv 1 q p)
            byz3 := fun u p => decodeOptBool (adv (2 + R₁) (embedC1 n u) p)
            byz4 := fun q p => decodeOptBool (adv (3 + R₁) q p)
            byz5 := fun q p => decodeOptBool (adv (4 + R₁) q p)
            byz6 := fun u p => decodeOptBool (adv (5 + R₁ + R₂) (embedC2 n u) p) }
        let resp1 := rpkStep1 (2 / 3 - ε / 4) F x smp.step1 advRPK.byz1
        let vg2 := rpkStep2 F x resp1 smp.step2 advRPK.byz2
        let inC1 : Fin (n / 2) → Bool := fun u => (vg2 (embedC1 n u)).1
        let outC1 : Fin (n / 2) → Bool := fun u => π₁.decision (faultyC1 F) adv₁ inC1 R₁ u
        let val3 := rpkStep3 F (embedC1 n) vg2 outC1 smp.step3 advRPK.byz3
        let resp4 := rpkStep1 (2 / 3 - ε / 4) F val3 smp.step4 advRPK.byz4
        let vg5 := rpkStep2 F val3 resp4 smp.step5 advRPK.byz5
        let inC2 : Fin (n - n / 2) → Bool := fun u => (vg5 (embedC2 n u)).1
        let outC2 : Fin (n - n / 2) → Bool := fun u => π₂.decision (faultyC2 F) adv₂ inC2 R₂ u
        have hC1 : ((faultyC1 F).card : ℝ) < ((n / 2 : ℕ) : ℝ) * (1 / 3 - ε) →
            CommitteeEpsilonBA (faultyC1 F)
              (fun u => ((runRPK (2 / 3 - ε / 4) F x smp advRPK outC1 outC2).vg2
                (embedC1 n u)).1) outC1 ε := by
          intro hhon
          have hsol := (hsol1 (faultyC1 F).card hhon).agreement_and_validity
            (faultyC1 F) le_rfl adv₁ inC1
          rw [Fintype.card_fin] at hsol
          exact hsol
        have hC2 : ((faultyC2 F).card : ℝ) < ((n - n / 2 : ℕ) : ℝ) * (1 / 3 - ε) →
            CommitteeEpsilonBA (faultyC2 F)
              (fun u => ((runRPK (2 / 3 - ε / 4) F x smp advRPK outC1 outC2).vg5
                (embedC2 n u)).1) outC2 ε := by
          intro hhon
          have hsol := (hsol2 (faultyC2 F).card hhon).agreement_and_validity
            (faultyC2 F) le_rfl adv₂ inC2
          rw [Fintype.card_fin] at hsol
          exact hsol
        have hlem := lemma_good_implies_correct hn_gt2 hk_pos hε0 hε1
          (by simpa only [Fintype.card_fin] using hf) hF x smp advRPK outC1 outC2
          hC1 hC2 (hsmp F x advRPK outC1 outC2)
        obtain ⟨v, X, hXcorr, hXcard, hXout, hXval⟩ := hlem
        refine ⟨v, X, hXcorr, by simpa only [Fintype.card_fin] using hXcard,
          fun p hpF hpX => (hdec p).trans (hXout p hpF hpX),
          fun b hb => hXval b (by simpa only [Fintype.card_fin] using hb)⟩
      · intro F adv x
        obtain ⟨_, _, _, hbits_comb⟩ :=
          combineRPK_trace_and_bits (2 / 3 - ε / 4) smp R₁ π₁ R₂ π₂ F adv x
        have hclog_eq : Nat.clog 2 n = Nat.clog 2 (n - n / 2) + 1 := by
          rw [Nat.clog_of_one_lt (by omega) (by omega)]
          have hdiv : (n + 2 - 1) / 2 = n - n / 2 := by omega
          rw [hdiv]
        have hclog1 : Nat.clog 2 (n / 2) ≤ Nat.clog 2 (n - n / 2) :=
          Nat.clog_mono_right 2 (by omega)
        have hsplit : n / 2 + (n - n / 2) = n := Nat.add_sub_cancel' (Nat.div_le_self n 2)
        have hstep_comb : correctBitsSent π F adv x (6 + R₁ + R₂) ≤
            6 * k * n + (6 * k * (n / 2) * Nat.clog 2 (n / 2) + n / 2) +
              (6 * k * (n - n / 2) * Nat.clog 2 (n - n / 2) + (n - n / 2)) :=
          le_trans hbits_comb
            (Nat.add_le_add (Nat.add_le_add_left (hbits1 _ _ _) _) (hbits2 _ _ _))
        have hstep1 : 6 * k * (n / 2) * Nat.clog 2 (n / 2) ≤
            6 * k * (n / 2) * Nat.clog 2 (n - n / 2) :=
          Nat.mul_le_mul_left _ hclog1
        calc correctBitsSent π F adv x (6 + R₁ + R₂)
            ≤ 6 * k * n + (6 * k * (n / 2) * Nat.clog 2 (n / 2) + n / 2) +
                (6 * k * (n - n / 2) * Nat.clog 2 (n - n / 2) + (n - n / 2)) := hstep_comb
          _ ≤ 6 * k * n + (6 * k * (n / 2) * Nat.clog 2 (n - n / 2) + n / 2) +
                (6 * k * (n - n / 2) * Nat.clog 2 (n - n / 2) + (n - n / 2)) := by
              omega
          _ = 6 * k * n + 6 * k * (n / 2 + (n - n / 2)) * Nat.clog 2 (n - n / 2) +
                (n / 2 + (n - n / 2)) := by ring
          _ = 6 * k * n * (Nat.clog 2 (n - n / 2) + 1) + n := by rw [hsplit]; ring
          _ = 6 * k * n * Nat.clog 2 n + n := by rw [hclog_eq]

/-- Helper bound: `(Nat.clog 2 n : ℝ) ≤ (2 / Real.log 2) * Real.log n` for every `n ≥ 2`. -/
private theorem nat_clog2_le_real_log {n : ℕ} (hn : 2 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ (2 / Real.log 2) * Real.log (n : ℝ) := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hclog_pos : 0 < Nat.clog 2 n := Nat.clog_pos (by omega) (by omega)
  have hpow_lt : 2 ^ (Nat.clog 2 n - 1) < n := by
    by_contra h
    push Not at h
    have hle := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr h
    omega
  have hpow_ltR : ((2 : ℝ) ^ (Nat.clog 2 n - 1)) < (n : ℝ) := by exact_mod_cast hpow_lt
  have hlog_lt : Real.log ((2 : ℝ) ^ (Nat.clog 2 n - 1)) < Real.log (n : ℝ) :=
    Real.log_lt_log (by positivity) hpow_ltR
  rw [Real.log_pow] at hlog_lt
  have hsub : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
    rw [Nat.cast_sub hclog_pos, Nat.cast_one]
  rw [hsub] at hlog_lt
  have hlog2_le : Real.log (2 : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hmul : (Nat.clog 2 n : ℝ) * Real.log 2 ≤ 2 * Real.log (n : ℝ) := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
  linarith

/-- **Theorem 1 (`main.tex:85-87`)**: for any constant
`ε ∈ (0, 1/3)`, there exists a constant `C > 0` such that for all `n, f` with
`f < n (1/3 - ε)`, there exists a deterministic `ε`-BA protocol on `Fin n` with communication
complexity at most `C * n * log n` (`O(n log n)`). -/
theorem thm_epsilon_ba_intro {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n f : ℕ), (f : ℝ) < (n : ℝ) * (1 / 3 - ε) →
        ∃ (S : Type) (R : ℕ) (π : Protocol (Fin n) S (Option (List Bool))),
          SolvesEpsilonBA π ε f R ∧
          ∀ (F : Finset (Fin n)) (adv : ℕ → Fin n → Fin n → Option (List Bool)) (x : Fin n → Bool),
            F.card ≤ f →
            (correctBitsSent π F adv x R : ℝ) ≤ C * (n : ℝ) * Real.log (n : ℝ) := by
  obtain ⟨k, hk_pos, hrpk⟩ := exists_epsilonRPK hε0 hε1
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let C : ℝ := (12 * (k : ℝ) + 1) / Real.log 2
  refine ⟨C, by positivity, fun n f hf => ?_⟩
  by_cases hn2 : n < 2
  · refine ⟨Bool, 1, baseEpsilonBA n, baseEpsilonBA_solves (by omega) hε0 hf, fun F adv x _ => ?_⟩
    have hzero : correctBitsSent (baseEpsilonBA n) F adv x 1 = 0 := by
      rw [correctBitsSent_eq_sum]
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun i _ =>
        Finset.sum_eq_zero fun j _ => ?_
      have hj0 : j.val = 0 := by omega
      simp [baseEpsilonBA, hj0]
    have hlog_nn : 0 ≤ (n : ℝ) * Real.log (n : ℝ) := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn2) with hlt | h1
      · have hn0 : n = 0 := by omega
        subst hn0; simp
      · have hn1 : n = 1 := by omega
        subst hn1; simp
    rw [hzero, Nat.cast_zero, mul_assoc]
    exact mul_nonneg (by positivity) hlog_nn
  · have hn : 2 ≤ n := by omega
    obtain ⟨S, R, π, hsol, hbits⟩ := hrpk n
    refine ⟨S, R, π, hsol f hf, fun F adv x _ => ?_⟩
    have hbR : (correctBitsSent π F adv x R : ℝ) ≤
        6 * (k : ℝ) * (n : ℝ) * (Nat.clog 2 n : ℝ) + (n : ℝ) := by
      exact_mod_cast hbits F adv x
    have hclog := nat_clog2_le_real_log hn
    have hlog2_le : Real.log (2 : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have h1_le : (1 : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]; linarith
    have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    calc (correctBitsSent π F adv x R : ℝ)
        ≤ 6 * (k : ℝ) * (n : ℝ) * ((2 / Real.log 2) * Real.log (n : ℝ)) +
            (n : ℝ) * (Real.log (n : ℝ) / Real.log 2) := by
          have h1 : 6 * (k : ℝ) * (n : ℝ) * (Nat.clog 2 n : ℝ) ≤
              6 * (k : ℝ) * (n : ℝ) * ((2 / Real.log 2) * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hclog (by positivity)
          have h2 : (n : ℝ) ≤ (n : ℝ) * (Real.log (n : ℝ) / Real.log 2) :=
            le_mul_of_one_le_right hn_nonneg h1_le
          linarith
      _ = C * (n : ℝ) * Real.log (n : ℝ) := by
          dsimp only [C]; ring

/-- **Theorem 2 (`main.tex:92-94`)**: for any constant
`ε ∈ (0, 1/3)`, there exist a constant `C > 0` and threshold `f₀` such that for all `n` and
`f ≥ f₀` with `f < n (1/3 - ε)`, there exists a deterministic finitely terminating Extractable BA
protocol on `Fin n` with authenticated communication complexity at most `C * f * log f`
(`O(f log f)`). -/
theorem thm_extractable_ba_intro {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3) :
    ∃ C : ℝ, 0 < C ∧ ∃ f₀ : ℕ,
      ∀ (n f : ℕ), f₀ ≤ f → (f : ℝ) < (n : ℝ) * (1 / 3 - ε) →
        ∃ (S : Type) (R : ℕ) (π : Protocol (Fin n) S (Option (AuthMsg (Fin n))))
          (extract : Set (AuthMsg (Fin n)) → Option Bool),
          SolvesExtractableBA π extract f R ∧
          ∀ (F : Finset (Fin n)) (adv : ℕ → Fin n → Fin n → Option (AuthMsg (Fin n)))
            (x : Fin n → Bool),
            F.card ≤ f →
            (authCorrectBitsSent π F adv x R : ℝ) ≤ C * (f : ℝ) * Real.log (f : ℝ) := by
  obtain ⟨k, hk_pos, hrpk⟩ := exists_epsilonRPK hε0 hε1
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hden_pos : 0 < 1 / 3 - ε := by linarith
  let A : ℝ := 1 / (1 / 3 - ε) + 1
  have hA_gt : 1 < A := by
    dsimp only [A]
    have : 0 < 1 / (1 / 3 - ε) := by positivity
    linarith
  have hlogA_pos : 0 < Real.log A := Real.log_pos hA_gt
  let C : ℝ :=
    (12 * (k : ℝ) * A * (Real.log A / Real.log 2 + 1) + 2 * A) / Real.log 2
  refine ⟨C, by positivity, 2, fun n f hf2 hf => ?_⟩
  let m := committeeSize ε f
  have ⟨hm_pos, hm_le_n, hf_lt_m⟩ := committeeSize_spec hε1 hf
  have hm_le_real : (m : ℝ) ≤ (f : ℝ) / (1 / 3 - ε) + 1 :=
    committeeSize_le_real hε1
  have hm_ge2 : 2 ≤ m := by
    have hfR : (2 : ℝ) ≤ f := by exact_mod_cast hf2
    have hm_gt1 : (1 : ℝ) < m := by nlinarith
    have : 1 < m := by exact_mod_cast hm_gt1
    omega
  obtain ⟨S₀, R₀, π₀, hsol₀, hbits₀⟩ := hrpk m
  let B₀ : ℕ := 6 * k * m * Nat.clog 2 m + m
  have ⟨hE, hcommE⟩ := prop_reduction hε0 hε1 hf π₀ (C := B₀)
    (hsol₀ f hf_lt_m) (fun F _ adv x => hbits₀ F adv x)
  refine ⟨Option S₀, R₀ + 1,
    reductionToExtractableBA (committeeSize_spec hε1 hf).1 (committeeSize_spec hε1 hf).2.1 π₀ R₀,
    reductionExtract (committeeSize_spec hε1 hf).2.1 f, hE, fun F adv x hF => ?_⟩
  have hb : (authCorrectBitsSent
      (reductionToExtractableBA (committeeSize_spec hε1 hf).1 (committeeSize_spec hε1 hf).2.1
        π₀ R₀) F adv x (R₀ + 1) : ℝ) ≤
      6 * (k : ℝ) * (m : ℝ) * (Nat.clog 2 m : ℝ) + 2 * (m : ℝ) := by
    have h1 := hcommE F hF adv x
    have h2 : (authCorrectBitsSent
        (reductionToExtractableBA (committeeSize_spec hε1 hf).1 (committeeSize_spec hε1 hf).2.1
          π₀ R₀) F adv x (R₀ + 1) : ℝ) ≤ (B₀ : ℝ) + (m : ℝ) := by exact_mod_cast h1
    have hB : (B₀ : ℝ) = 6 * (k : ℝ) * (m : ℝ) * (Nat.clog 2 m : ℝ) + (m : ℝ) := by
      dsimp only [B₀]; push_cast; ring
    linarith
  have hfR : (2 : ℝ) ≤ f := by exact_mod_cast hf2
  have hf_pos : (0 : ℝ) < f := by linarith
  have hm_le_Af : (m : ℝ) ≤ A * (f : ℝ) := by
    have h1 : (f : ℝ) / (1 / 3 - ε) + 1 ≤ (1 / (1 / 3 - ε) + 1) * (f : ℝ) := by
      have : (1 : ℝ) ≤ (f : ℝ) := by linarith
      have : (f : ℝ) / (1 / 3 - ε) = (1 / (1 / 3 - ε)) * (f : ℝ) := by ring
      linarith
    linarith
  have hlog2_le_logf : Real.log (2 : ℝ) ≤ Real.log (f : ℝ) :=
    Real.log_le_log (by norm_num) hfR
  have hlogm_le : Real.log (m : ℝ) ≤ (Real.log A / Real.log 2 + 1) * Real.log (f : ℝ) := by
    have h1 : Real.log (m : ℝ) ≤ Real.log (A * (f : ℝ)) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) hm_le_Af
    rw [Real.log_mul (by linarith) hf_pos.ne'] at h1
    have h2 : Real.log A ≤ (Real.log A / Real.log 2) * Real.log (f : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      exact mul_le_mul_of_nonneg_left hlog2_le_logf hlogA_pos.le
    linarith
  have hclog_m : (Nat.clog 2 m : ℝ) ≤
      (2 / Real.log 2) * ((Real.log A / Real.log 2 + 1) * Real.log (f : ℝ)) :=
    (nat_clog2_le_real_log hm_ge2).trans (mul_le_mul_of_nonneg_left hlogm_le (by positivity))
  have h1_le : (1 : ℝ) ≤ Real.log (f : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]; linarith
  have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  calc (authCorrectBitsSent
        (reductionToExtractableBA (committeeSize_spec hε1 hf).1 (committeeSize_spec hε1 hf).2.1
          π₀ R₀) F adv x (R₀ + 1) : ℝ)
      ≤ 6 * (k : ℝ) * (m : ℝ) * (Nat.clog 2 m : ℝ) + 2 * (m : ℝ) := hb
    _ ≤ 6 * (k : ℝ) * (A * (f : ℝ)) *
          ((2 / Real.log 2) * ((Real.log A / Real.log 2 + 1) * Real.log (f : ℝ))) +
        2 * (A * (f : ℝ)) * (Real.log (f : ℝ) / Real.log 2) := by
        have hterm1 : 6 * (k : ℝ) * (m : ℝ) * (Nat.clog 2 m : ℝ) ≤
            6 * (k : ℝ) * (A * (f : ℝ)) *
              ((2 / Real.log 2) * ((Real.log A / Real.log 2 + 1) * Real.log (f : ℝ))) := by
          have ha : 6 * (k : ℝ) * (m : ℝ) ≤ 6 * (k : ℝ) * (A * (f : ℝ)) :=
            mul_le_mul_of_nonneg_left hm_le_Af (by positivity)
          have hclog_nn : (0 : ℝ) ≤ Nat.clog 2 m := Nat.cast_nonneg _
          exact mul_le_mul ha hclog_m hclog_nn (by positivity)
        have hterm2 : 2 * (m : ℝ) ≤ 2 * (A * (f : ℝ)) * (Real.log (f : ℝ) / Real.log 2) := by
          have ha : 2 * (m : ℝ) ≤ 2 * (A * (f : ℝ)) := by linarith
          exact ha.trans (le_mul_of_one_le_right (by positivity) h1_le)
        linarith
    _ = C * (f : ℝ) * Real.log (f : ℝ) := by
        dsimp only [C]; ring

/-- All-`f` (`f ≥ 0`) variant of Theorem 2, valid also for
`f ∈ {0, 1}` with communication complexity `O((f + 2) log (f + 2))`. -/
theorem thm_extractable_ba_all_f {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n f : ℕ), 0 < n → (f : ℝ) < (n : ℝ) * (1 / 3 - ε) →
        ∃ (S : Type) (R : ℕ) (π : Protocol (Fin n) S (Option (AuthMsg (Fin n))))
          (extract : Set (AuthMsg (Fin n)) → Option Bool),
          SolvesExtractableBA π extract f R ∧
          ∀ (F : Finset (Fin n)) (adv : ℕ → Fin n → Fin n → Option (AuthMsg (Fin n)))
            (x : Fin n → Bool),
            F.card ≤ f →
            (authCorrectBitsSent π F adv x R : ℝ) ≤
              C * ((f : ℝ) + 2) * Real.log ((f : ℝ) + 2) := by
  obtain ⟨k, hk_pos, hrpk⟩ := exists_epsilonRPK hε0 hε1
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hden_pos : 0 < 1 / 3 - ε := by linarith
  let A : ℝ := 1 / (1 / 3 - ε) + 1
  have hA_gt : 1 < A := by
    dsimp only [A]
    have : 0 < 1 / (1 / 3 - ε) := by positivity
    linarith
  have hlogA_pos : 0 < Real.log A := Real.log_pos hA_gt
  let C : ℝ :=
    (12 * (k : ℝ) * A * (Real.log A / Real.log 2 + 1) + 2 * A) / Real.log 2
  refine ⟨C, by positivity, fun n f _ hf => ?_⟩
  let m := committeeSize ε f
  have ⟨hm_pos, hm_le_n, hf_lt_m⟩ := committeeSize_spec hε1 hf
  have hm_le_real : (m : ℝ) ≤ (f : ℝ) / (1 / 3 - ε) + 1 :=
    committeeSize_le_real hε1
  obtain ⟨S₀, R₀, π₀, hsol₀, hbits₀⟩ := hrpk m
  let B₀ : ℕ := 6 * k * m * Nat.clog 2 m + m
  have ⟨hE, hcommE⟩ := prop_reduction hε0 hε1 hf π₀ (C := B₀)
    (hsol₀ f hf_lt_m) (fun F _ adv x => hbits₀ F adv x)
  refine ⟨Option S₀, R₀ + 1,
    reductionToExtractableBA (committeeSize_spec hε1 hf).1 (committeeSize_spec hε1 hf).2.1 π₀ R₀,
    reductionExtract (committeeSize_spec hε1 hf).2.1 f, hE, fun F adv x hF => ?_⟩
  have hb : (authCorrectBitsSent
      (reductionToExtractableBA (committeeSize_spec hε1 hf).1 (committeeSize_spec hε1 hf).2.1
        π₀ R₀) F adv x (R₀ + 1) : ℝ) ≤
      6 * (k : ℝ) * (m : ℝ) * (Nat.clog 2 m : ℝ) + 2 * (m : ℝ) := by
    have h1 := hcommE F hF adv x
    have h2 : (authCorrectBitsSent
        (reductionToExtractableBA (committeeSize_spec hε1 hf).1 (committeeSize_spec hε1 hf).2.1
          π₀ R₀) F adv x (R₀ + 1) : ℝ) ≤ (B₀ : ℝ) + (m : ℝ) := by exact_mod_cast h1
    have hB : (B₀ : ℝ) = 6 * (k : ℝ) * (m : ℝ) * (Nat.clog 2 m : ℝ) + (m : ℝ) := by
      dsimp only [B₀]; push_cast; ring
    linarith
  have hf2_ge2 : (2 : ℝ) ≤ (f : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) f]
  have hf2_pos : (0 : ℝ) < (f : ℝ) + 2 := by linarith
  have hm_le_Af2 : (m : ℝ) ≤ A * ((f : ℝ) + 2) := by
    have h1 : (f : ℝ) / (1 / 3 - ε) = (1 / (1 / 3 - ε)) * (f : ℝ) := by ring
    have h2 : (0 : ℝ) ≤ (1 / (1 / 3 - ε)) := by positivity
    nlinarith
  have hlog2_le : Real.log (2 : ℝ) ≤ Real.log ((f : ℝ) + 2) :=
    Real.log_le_log (by norm_num) hf2_ge2
  have hclog_m : (Nat.clog 2 m : ℝ) ≤
      (2 / Real.log 2) * ((Real.log A / Real.log 2 + 1) * Real.log ((f : ℝ) + 2)) := by
    by_cases hm1 : m = 1
    · rw [hm1, Nat.clog_one_right, Nat.cast_zero]
      have : 0 ≤ Real.log ((f : ℝ) + 2) := le_trans hlog2_pos.le hlog2_le
      positivity
    · have hm_ge2 : 2 ≤ m := by omega
      have hlogm_le : Real.log (m : ℝ) ≤
          (Real.log A / Real.log 2 + 1) * Real.log ((f : ℝ) + 2) := by
        have h1 : Real.log (m : ℝ) ≤ Real.log (A * ((f : ℝ) + 2)) :=
          Real.log_le_log (Nat.cast_pos.mpr (by omega)) hm_le_Af2
        rw [Real.log_mul (by linarith) hf2_pos.ne'] at h1
        have h2 : Real.log A ≤ (Real.log A / Real.log 2) * Real.log ((f : ℝ) + 2) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
          exact mul_le_mul_of_nonneg_left hlog2_le hlogA_pos.le
        linarith
      exact (nat_clog2_le_real_log hm_ge2).trans
        (mul_le_mul_of_nonneg_left hlogm_le (by positivity))
  have h1_le : (1 : ℝ) ≤ Real.log ((f : ℝ) + 2) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]; linarith
  calc (authCorrectBitsSent
        (reductionToExtractableBA (committeeSize_spec hε1 hf).1 (committeeSize_spec hε1 hf).2.1
          π₀ R₀) F adv x (R₀ + 1) : ℝ)
      ≤ 6 * (k : ℝ) * (m : ℝ) * (Nat.clog 2 m : ℝ) + 2 * (m : ℝ) := hb
    _ ≤ 6 * (k : ℝ) * (A * ((f : ℝ) + 2)) *
          ((2 / Real.log 2) * ((Real.log A / Real.log 2 + 1) * Real.log ((f : ℝ) + 2))) +
        2 * (A * ((f : ℝ) + 2)) * (Real.log ((f : ℝ) + 2) / Real.log 2) := by
        have hterm1 : 6 * (k : ℝ) * (m : ℝ) * (Nat.clog 2 m : ℝ) ≤
            6 * (k : ℝ) * (A * ((f : ℝ) + 2)) *
              ((2 / Real.log 2) * ((Real.log A / Real.log 2 + 1) * Real.log ((f : ℝ) + 2))) := by
          have ha : 6 * (k : ℝ) * (m : ℝ) ≤ 6 * (k : ℝ) * (A * ((f : ℝ) + 2)) :=
            mul_le_mul_of_nonneg_left hm_le_Af2 (by positivity)
          exact mul_le_mul ha hclog_m (Nat.cast_nonneg _) (by positivity)
        have hterm2 : 2 * (m : ℝ) ≤
            2 * (A * ((f : ℝ) + 2)) * (Real.log ((f : ℝ) + 2) / Real.log 2) := by
          have ha : 2 * (m : ℝ) ≤ 2 * (A * ((f : ℝ) + 2)) := by linarith
          exact ha.trans (le_mul_of_one_le_right (by positivity) h1_le)
        linarith
    _ = C * ((f : ℝ) + 2) * Real.log ((f : ℝ) + 2) := by
        dsimp only [C]; ring

end Papers.arxiv_2602_05356
