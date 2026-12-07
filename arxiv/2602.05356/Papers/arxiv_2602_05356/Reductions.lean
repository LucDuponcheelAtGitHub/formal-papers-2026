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

public import Papers.arxiv_2602_05356.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Section 2 Reductions (`arXiv:2602.05356`)

This module formalizes the three propositions of Section 2 (`main.tex:211-284`):

* **Proposition 3** (`main.tex:226-232`): extending any `ε`-BA
  protocol to full BA via one all-to-all dissemination round and majority vote when
  `ε ∈ (0, 1/2)` and `f < n (1/2 - ε)`.
* **Proposition 4** (`main.tex:266-273`): extending any finitely
  terminating Extractable BA protocol to full authenticated BA via one all-to-all dissemination
  round followed by applying the extraction function.
* **Proposition 5** (`main.tex:277-283`): reducing Extractable BA on `n`
  processors to `ε`-BA on a committee of size `m = ⌊f / (1/3 - ε)⌋ + 1` with communication
  complexity `C(m) + m`.
-/

public section

namespace Papers.arxiv_2602_05356

open Cslib.Distributed.Byzantine Finset

/-! ### Helper: strict majority on a finite processor set -/

/-- Majority vote on `P → Bool`: returns `true` iff strictly more than `|P| / 2` entries are
`true`. -/
@[expose] def majorityBool {P : Type*} [Fintype P] (vals : P → Bool) : Bool :=
  decide (Fintype.card P < 2 * (univ.filter (fun j => vals j = true)).card)

private theorem majorityBool_eq_of_strict_majority {P : Type*} [Fintype P]
    (vals : P → Bool) (v : Bool)
    (hv : Fintype.card P < 2 * (univ.filter (fun j => vals j = v)).card) :
    majorityBool vals = v := by
  classical
  cases v
  · have hpart :
        (univ.filter (fun j => vals j = true)).card +
        (univ.filter (fun j => vals j = false)).card = Fintype.card P := by
      have hdisj : Disjoint (univ.filter (fun j => vals j = true))
          (univ.filter (fun j => vals j = false)) := by
        rw [Finset.disjoint_filter]
        intro j _ h1 h2
        simp [h1] at h2
      rw [← card_union_of_disjoint hdisj]
      have hunion : univ.filter (fun j => vals j = true) ∪
          univ.filter (fun j => vals j = false) = univ := by
        ext j
        simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
        cases vals j <;> simp
      rw [hunion, card_univ]
    simp only [majorityBool, decide_eq_false_iff_not]
    omega
  · simp only [majorityBool, decide_eq_true_eq]
    exact hv

private theorem card_filter_notMem_add {P : Type*} [Fintype P] [DecidableEq P] (F : Finset P) :
    (univ.filter (fun j => j ∉ F)).card + F.card = Fintype.card P := by
  have h1 : univ.filter (fun j => j ∉ F) = univ \ F := by
    ext j; simp
  rw [h1, card_sdiff_add_card_eq_card (subset_univ F), card_univ]

/-! ### Proposition 3 (`main.tex:226-232`) -/

/-- Extend an `R`-round `ε`-BA protocol `π` to an `(R + 1)`-round BA protocol by adding a single
all-to-all dissemination round and majority vote (`main.tex:226-228`). -/
@[expose] def epsilonToBA {P S M : Type*} [Fintype P] (π : Protocol P S M) (R : ℕ) :
    Protocol P (S × Bool) (M × Bool) where
  init i b := (π.init i b, false)
  send r i st j := (π.send r i st.1 j, if r = R then π.output i st.1 else false)
  update r i st m :=
    if r < R then
      (π.update r i st.1 (fun j => (m j).1), st.2)
    else if r = R then
      (st.1, majorityBool (fun j => (m j).2))
    else
      st
  output _ st := st.2

private theorem epsilonToBA_state_fst {P S M : Type*} [Fintype P] [DecidableEq P]
    (π : Protocol P S M) (R : ℕ) (F : Finset P) (adv : ℕ → P → P → M × Bool) (x : P → Bool) :
    ∀ r ≤ R, ∀ i : P,
      ((epsilonToBA π R).state F adv x r i).1 =
        π.state F (fun r' j i' => (adv r' j i').1) x r i := by
  intro r
  induction r with
  | zero => intro _ _; rfl
  | succ r ih =>
    intro hr i
    have hrlt : r < R := Nat.lt_of_succ_le hr
    have hprev := ih hrlt.le
    have hstep :
        ((epsilonToBA π R).state F adv x (r + 1) i).1 =
        π.update r i ((epsilonToBA π R).state F adv x r i).1
          (fun j => (if j ∈ F then adv r j i
            else (epsilonToBA π R).send r j ((epsilonToBA π R).state F adv x r j) i).1) := by
      rw [Protocol.state]
      change (if r < R then
        (π.update r i ((epsilonToBA π R).state F adv x r i).1
          (fun j => (if j ∈ F then adv r j i
            else (epsilonToBA π R).send r j ((epsilonToBA π R).state F adv x r j) i).1),
          ((epsilonToBA π R).state F adv x r i).2)
        else _).1 = _
      rw [ite_eq_left hrlt]
    rw [hstep, hprev i, Protocol.state]
    congr 1
    funext j
    split_ifs with hj
    · rfl
    · change π.send r j ((epsilonToBA π R).state F adv x r j).1 i = _
      rw [hprev j]

/-- **Proposition 3 (`main.tex:226-232`)**: for `ε ∈ (0, 1/2)` and
`f < n (1/2 - ε)`, any `R`-round protocol for `ε`-BA extends to an `(R + 1)`-round protocol for
full Byzantine Agreement. -/
theorem prop_epsilon_to_ba {P S M : Type*} [Fintype P] [DecidableEq P]
    {π : Protocol P S M} {ε : ℝ} {f R : ℕ}
    (hε0 : 0 < ε) (hf : (f : ℝ) < (Fintype.card P : ℝ) * (1 / 2 - ε))
    (hπ : SolvesEpsilonBA π ε f R) :
    (epsilonToBA π R).SolvesByzantineAgreement f (R + 1) := by
  have hmain :
      ∀ (F : Finset P), F.card ≤ f → ∀ (adv : ℕ → P → P → M × Bool) (x : P → Bool),
        ∃ v : Bool,
          (∀ i ∉ F, (epsilonToBA π R).decision F adv x (R + 1) i = v) ∧
          (∀ b : Bool, (∀ i ∉ F, x i = b) → v = b) := by
    intro F hF adv x
    let adv' : ℕ → P → P → M := fun r j i => (adv r j i).1
    obtain ⟨v, X, hXcorr, hXcard, hXout, hXval⟩ := hπ.agreement_and_validity F hF adv' x
    refine ⟨v, ?_, ?_⟩
    · intro i _
      have hdec : (epsilonToBA π R).decision F adv x (R + 1) i =
          majorityBool (fun j =>
            (if j ∈ F then adv R j i
              else (epsilonToBA π R).send R j ((epsilonToBA π R).state F adv x R j) i).2) := by
        rw [Protocol.decision, Protocol.state]
        dsimp only [epsilonToBA]
        simp
      rw [hdec]
      apply majorityBool_eq_of_strict_majority _ v
      have hsub : univ.filter (fun j => j ∉ F ∧ j ∉ X) ⊆
          univ.filter (fun j =>
            (if j ∈ F then adv R j i
              else (epsilonToBA π R).send R j ((epsilonToBA π R).state F adv x R j) i).2 = v) := by
        intro j hj
        simp only [mem_filter, mem_univ, true_and] at hj ⊢
        rw [ite_eq_right hj.1]
        change (if R = R then π.output j ((epsilonToBA π R).state F adv x R j).1 else false) = v
        rw [ite_eq_left rfl, epsilonToBA_state_fst π R F adv x R le_rfl j]
        exact hXout j hj.1 hj.2
      have hcard_le := card_le_card hsub
      have hdisjFX : Disjoint F X := by
        rw [Finset.disjoint_left]
        intro p hpF hpX
        exact hXcorr p hpX hpF
      have hgood : Fintype.card P =
          (univ.filter (fun j => j ∉ F ∧ j ∉ X)).card + (F ∪ X).card := by
        have hdisj : Disjoint (univ.filter (fun j => j ∉ F ∧ j ∉ X)) (F ∪ X) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [mem_filter, mem_univ, true_and, mem_union] at hp1 hp2
          rcases hp2 with h | h
          · exact hp1.1 h
          · exact hp1.2 h
        rw [← card_union_of_disjoint hdisj]
        have hunion : univ.filter (fun j => j ∉ F ∧ j ∉ X) ∪ (F ∪ X) = univ := by
          ext p
          simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
          tauto
        rw [hunion, card_univ]
      have hFX : (F ∪ X).card = F.card + X.card := card_union_of_disjoint hdisjFX
      have hF_real : (F.card : ℝ) ≤ f := by exact_mod_cast hF
      have hgood_real : ((univ.filter (fun j => j ∉ F ∧ j ∉ X)).card : ℝ) +
          (F.card : ℝ) + (X.card : ℝ) = Fintype.card P := by
        have h1 : (Fintype.card P : ℝ) =
            ((univ.filter (fun j => j ∉ F ∧ j ∉ X)).card : ℝ) + ((F ∪ X).card : ℝ) := by
          exact_mod_cast hgood
        have h2 : ((F ∪ X).card : ℝ) = (F.card : ℝ) + (X.card : ℝ) := by
          exact_mod_cast hFX
        linarith
      have hgt : (Fintype.card P : ℝ) <
          2 * ((univ.filter (fun j => j ∉ F ∧ j ∉ X)).card : ℝ) := by
        linarith
      have hgt_nat : Fintype.card P < 2 * (univ.filter (fun j => j ∉ F ∧ j ∉ X)).card := by
        exact_mod_cast hgt
      omega
    · intro b hb
      apply hXval b
      have hempty : univ.filter (fun p => p ∉ F ∧ x p ≠ b) = ∅ := by
        ext p
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and, not_not]
        exact hb p
      rw [hempty, card_empty, Nat.cast_zero]
      have hn_pos : (0 : ℝ) < Fintype.card P := by
        have h1 : (0 : ℝ) ≤ f := Nat.cast_nonneg f
        have h2 : (0 : ℝ) < (Fintype.card P : ℝ) * (1 / 2 - ε) := lt_of_le_of_lt h1 hf
        by_contra hle
        push Not at hle
        have hzero : (Fintype.card P : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
        rw [hzero, zero_mul] at h2
        exact lt_irrefl 0 h2
      positivity
  refine ⟨?_, ?_⟩
  · intro F hF adv x i hi j hj
    obtain ⟨v, hv, _⟩ := hmain F hF adv x
    rw [hv i hi, hv j hj]
  · intro F hF adv x b hb i hi
    obtain ⟨v, hv, hval⟩ := hmain F hF adv x
    rw [hv i hi, hval b hb]

/-! ### Proposition 4 (`main.tex:266-273`) -/

/-- Unwrap an optional authenticated dissemination transmission into a list of contained
messages (`bundle ms` yields `ms`; any other `some m` yields `[m]`; `none` yields `[]`). -/
@[expose] def unwrapBundle {P : Type*} : Option (AuthMsg P) → List (AuthMsg P)
  | none => []
  | some (.bundle ms) => ms
  | some m => [m]

@[simp]
theorem unwrapBundle_none {P : Type*} : unwrapBundle (none : Option (AuthMsg P)) = [] := rfl

@[simp]
theorem unwrapBundle_some_raw {P : Type*} (bs : List Bool) :
    unwrapBundle (some (AuthMsg.raw bs : AuthMsg P)) = [AuthMsg.raw bs] := rfl

@[simp]
theorem unwrapBundle_some_signed {P : Type*} (p : P) (m : AuthMsg P) :
    unwrapBundle (some (AuthMsg.signed p m)) = [AuthMsg.signed p m] := rfl

@[simp]
theorem unwrapBundle_some_bundle {P : Type*} (ms : List (AuthMsg P)) :
    unwrapBundle (some (AuthMsg.bundle ms)) = ms := rfl

private theorem mem_optSignedSubmsgs_of_mem_unwrapBundle {P : Type*}
    {opt : Option (AuthMsg P)} {msg : AuthMsg P} {k : P} {body : AuthMsg P}
    (hmsg : msg ∈ unwrapBundle opt) (hsub : (k, body) ∈ msg.signedSubmsgs) :
    (k, body) ∈ optSignedSubmsgs opt := by
  cases opt with
  | none => simp [unwrapBundle] at hmsg
  | some m =>
    cases m with
    | raw bs =>
      simp only [unwrapBundle, List.mem_singleton] at hmsg
      subst hmsg
      exact hsub
    | signed s inner =>
      simp only [unwrapBundle, List.mem_singleton] at hmsg
      subst hmsg
      exact hsub
    | bundle ms =>
      simp only [unwrapBundle] at hmsg
      simp only [optSignedSubmsgs_some, AuthMsg.signedSubmsgs_bundle, List.mem_flatMap]
      exact ⟨msg, hmsg, hsub⟩

/-- Extend a finitely terminating Extractable BA protocol `(π, extract, tStar)` to a
`(tStar + 1)`-round authenticated BA protocol by recording every message sent or received in
rounds `< tStar`, broadcasting the recorded list as a bundle at round `tStar`, and applying
`extract` to the union of all collected messages (`main.tex:266-268`). -/
@[expose] noncomputable def extractableToBA {P S : Type*} [Fintype P]
    (π : Protocol P S (Option (AuthMsg P)))
    (extract : Set (AuthMsg P) → Option Bool) (tStar : ℕ) :
    Protocol P (S × List (AuthMsg P) × Bool) (Option (AuthMsg P)) where
  init i b := (π.init i b, [], false)
  send r i st j :=
    if r < tStar then π.send r i st.1 j
    else if r = tStar then some (.bundle st.2.1)
    else none
  update r i st m :=
    if r < tStar then
      let sentNow := (Finset.univ : Finset P).toList.filterMap (fun j => π.send r i st.1 j)
      let recvNow := (Finset.univ : Finset P).toList.filterMap (fun j => m j)
      (π.update r i st.1 m, sentNow ++ recvNow ++ st.2.1, st.2.2)
    else if r = tStar then
      let collected : Set (AuthMsg P) :=
        { msg | ∃ j : P, msg ∈ unwrapBundle (m j) }
      (st.1, st.2.1, (extract collected).getD false)
    else
      st
  output _ st := st.2.2

private theorem extractableToBA_send_lt {P S : Type*} [Fintype P]
    (π : Protocol P S (Option (AuthMsg P))) (extract : Set (AuthMsg P) → Option Bool)
    {tStar r : ℕ} (hr : r < tStar) (i j : P) (st : S × List (AuthMsg P) × Bool) :
    (extractableToBA π extract tStar).send r i st j = π.send r i st.1 j := by
  change (if r < tStar then _ else _) = _
  rw [ite_eq_left hr]

private theorem extractableToBA_send_eq {P S : Type*} [Fintype P]
    (π : Protocol P S (Option (AuthMsg P))) (extract : Set (AuthMsg P) → Option Bool)
    (tStar : ℕ) (i j : P) (st : S × List (AuthMsg P) × Bool) :
    (extractableToBA π extract tStar).send tStar i st j = some (.bundle st.2.1) := by
  change (if tStar < tStar then _ else if tStar = tStar then _ else _) = _
  simp

private theorem extractableToBA_send_gt {P S : Type*} [Fintype P]
    (π : Protocol P S (Option (AuthMsg P))) (extract : Set (AuthMsg P) → Option Bool)
    {tStar r : ℕ} (hr : tStar < r) (i j : P) (st : S × List (AuthMsg P) × Bool) :
    (extractableToBA π extract tStar).send r i st j = none := by
  change (if r < tStar then _ else if r = tStar then _ else _) = _
  rw [ite_eq_right (not_lt.mpr hr.le), ite_eq_right hr.ne']

/-- Decision formula for `extractableToBA` at round `tStar + 1`. -/
theorem extractableToBA_decision_eq {P S : Type*} [Fintype P] [DecidableEq P]
    (π : Protocol P S (Option (AuthMsg P))) (extract : Set (AuthMsg P) → Option Bool)
    (tStar : ℕ) (F : Finset P) (adv : ℕ → P → P → Option (AuthMsg P)) (x : P → Bool) (i : P) :
    (extractableToBA π extract tStar).decision F adv x (tStar + 1) i =
      (extract { msg | ∃ j : P, msg ∈ unwrapBundle
        (if j ∈ F then adv tStar j i
         else some (.bundle ((extractableToBA π extract tStar).state F adv x tStar j).2.1)) }).getD
        false := by
  rw [Protocol.decision, Protocol.state]
  have hrecv_eq :
      (fun j => if j ∈ F then adv tStar j i
        else (extractableToBA π extract tStar).send tStar j
          ((extractableToBA π extract tStar).state F adv x tStar j) i) =
      (fun j => if j ∈ F then adv tStar j i
        else some (.bundle ((extractableToBA π extract tStar).state F adv x tStar j).2.1)) := by
    funext j
    split_ifs with hjF
    · rfl
    · rw [extractableToBA_send_eq]
  rw [hrecv_eq]
  dsimp only [extractableToBA]
  simp only [lt_self_iff_false, ↓reduceIte]

/-- First projection of `extractableToBA.state` agrees with `π.state` through round `tStar`. -/
theorem extractableToBA_state_fst {P S : Type*} [Fintype P] [DecidableEq P]
    (π : Protocol P S (Option (AuthMsg P))) (extract : Set (AuthMsg P) → Option Bool)
    (tStar : ℕ) (F : Finset P) (adv : ℕ → P → P → Option (AuthMsg P)) (x : P → Bool) :
    ∀ r ≤ tStar, ∀ i : P,
      ((extractableToBA π extract tStar).state F adv x r i).1 = π.state F adv x r i := by
  intro r
  induction r with
  | zero => intro _ _; rfl
  | succ r ih =>
    intro hr i
    have hrlt : r < tStar := Nat.lt_of_succ_le hr
    have hprev := ih hrlt.le
    have hstep :
        ((extractableToBA π extract tStar).state F adv x (r + 1) i).1 =
        π.update r i ((extractableToBA π extract tStar).state F adv x r i).1
          (fun j => if j ∈ F then adv r j i
            else (extractableToBA π extract tStar).send r j
              ((extractableToBA π extract tStar).state F adv x r j) i) := by
      rw [Protocol.state]
      dsimp only [extractableToBA]
      rw [ite_eq_left hrlt]
    rw [hstep, hprev i, Protocol.state]
    congr 1
    funext j
    split_ifs with hj
    · rfl
    · rw [extractableToBA_send_lt π extract hrlt, hprev j]

/-- Messages sent before `tStar` in `extractableToBA` coincide with those of `π`. -/
theorem extractableToBA_sentAt_eq {P S : Type*} [Fintype P] [DecidableEq P]
    (π : Protocol P S (Option (AuthMsg P))) (extract : Set (AuthMsg P) → Option Bool)
    (tStar : ℕ) (F : Finset P) (adv : ℕ → P → P → Option (AuthMsg P)) (x : P → Bool)
    {r : ℕ} (hr : r < tStar) (j i : P) :
    sentAt (extractableToBA π extract tStar) F adv x r j i = sentAt π F adv x r j i := by
  simp only [sentAt_eq_ite]
  split_ifs with hj
  · rfl
  · rw [extractableToBA_send_lt π extract hr,
      extractableToBA_state_fst π extract tStar F adv x r hr.le j]

/-- Exact characterization of the message log accumulated by a correct processor up to round `r`. -/
theorem mem_extractableToBA_log_iff {P S : Type*} [Fintype P] [DecidableEq P]
    (π : Protocol P S (Option (AuthMsg P))) (extract : Set (AuthMsg P) → Option Bool)
    (tStar : ℕ) (F : Finset P) (adv : ℕ → P → P → Option (AuthMsg P)) (x : P → Bool) :
    ∀ r ≤ tStar, ∀ i : P, i ∉ F → ∀ msg : AuthMsg P,
      msg ∈ ((extractableToBA π extract tStar).state F adv x r i).2.1 ↔
        ∃ r' < r, ∃ j : P,
          sentAt π F adv x r' i j = some msg ∨ sentAt π F adv x r' j i = some msg := by
  intro r
  induction r with
  | zero =>
    intro _ i _ msg
    simp [Protocol.state, extractableToBA]
  | succ r ih =>
    intro hr i hi msg
    have hrlt : r < tStar := Nat.lt_of_succ_le hr
    have hlog :
        ((extractableToBA π extract tStar).state F adv x (r + 1) i).2.1 =
          (Finset.univ : Finset P).toList.filterMap
            (fun j => π.send r i ((extractableToBA π extract tStar).state F adv x r i).1 j) ++
          (Finset.univ : Finset P).toList.filterMap
            (fun j => if j ∈ F then adv r j i
              else (extractableToBA π extract tStar).send r j
                ((extractableToBA π extract tStar).state F adv x r j) i) ++
          ((extractableToBA π extract tStar).state F adv x r i).2.1 := by
      rw [Protocol.state]
      dsimp only [extractableToBA]
      rw [ite_eq_left hrlt]
    rw [hlog]
    simp only [List.mem_append, List.mem_filterMap, Finset.mem_toList, mem_univ, true_and]
    rw [ih hrlt.le i hi msg, extractableToBA_state_fst π extract tStar F adv x r hrlt.le i]
    constructor
    · rintro ((⟨j, hj⟩ | ⟨j, hj⟩) | ⟨r', hr', j, hsr⟩)
      · refine ⟨r, Nat.lt_succ_self r, j, Or.inl ?_⟩
        rw [sentAt_of_notMem _ _ _ _ _ hi, hj]
      · refine ⟨r, Nat.lt_succ_self r, j, Or.inr ?_⟩
        by_cases hjF : j ∈ F
        · rw [sentAt_of_mem _ _ _ _ _ hjF]
          simp only [hjF, ↓reduceIte] at hj
          exact hj
        · rw [sentAt_of_notMem _ _ _ _ _ hjF]
          simp only [hjF, ↓reduceIte] at hj
          rw [extractableToBA_send_lt π extract hrlt,
            extractableToBA_state_fst π extract tStar F adv x r hrlt.le j] at hj
          exact hj
      · exact ⟨r', Nat.lt_succ_of_lt hr', j, hsr⟩
    · rintro ⟨r', hr', j, hsr⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr' with hlt | hr'eq
      · exact Or.inr ⟨r', hlt, j, hsr⟩
      · subst hr'eq
        rcases hsr with hsend | hrecv
        · refine Or.inl (Or.inl ⟨j, ?_⟩)
          rw [sentAt_of_notMem _ _ _ _ _ hi] at hsend
          exact hsend
        · refine Or.inl (Or.inr ⟨j, ?_⟩)
          by_cases hjF : j ∈ F
          · rw [sentAt_of_mem _ _ _ _ _ hjF] at hrecv
            simp only [hjF, ↓reduceIte]
            exact hrecv
          · rw [sentAt_of_notMem _ _ _ _ _ hjF] at hrecv
            simp only [hjF, ↓reduceIte]
            rw [extractableToBA_send_lt π extract hrlt,
              extractableToBA_state_fst π extract tStar F adv x r' hrlt.le j]
            exact hrecv

/-- **Proposition 4 (`main.tex:266-273`)**: any finitely
terminating protocol for Extractable BA extends to a full authenticated BA protocol by adding a
single all-to-all dissemination round followed by applying `extract`. -/
theorem prop_extractable_to_ba {P S : Type*} [Fintype P] [DecidableEq P]
    {π : Protocol P S (Option (AuthMsg P))}
    {extract : Set (AuthMsg P) → Option Bool} {f tStar : ℕ}
    (hπ : SolvesExtractableBA π extract f tStar) :
    SolvesAuthBA (extractableToBA π extract tStar) f (tStar + 1) := by
  have hws : WellSigned (extractableToBA π extract tStar) := by
    intro F adv x r j hj i k m hmem hkj
    rcases lt_trichotomy r tStar with hrlt | hreq | hrgt
    · rw [extractableToBA_send_lt π extract hrlt,
        extractableToBA_state_fst π extract tStar F adv x r hrlt.le j] at hmem
      obtain ⟨r', hr', s, hs⟩ := hπ.wellSigned F adv x r j hj i k m hmem hkj
      refine ⟨r', hr', s, ?_⟩
      rw [extractableToBA_sentAt_eq π extract tStar F adv x (hr'.trans hrlt) s j]
      exact hs
    · subst hreq
      rw [extractableToBA_send_eq π extract r] at hmem
      simp only [optSignedSubmsgs_some, AuthMsg.signedSubmsgs_bundle, List.mem_flatMap] at hmem
      obtain ⟨msg, hmsg_log, hkm⟩ := hmem
      rw [mem_extractableToBA_log_iff π extract r F adv x r le_rfl j hj msg] at hmsg_log
      obtain ⟨r', hr', u, hsend | hrecv⟩ := hmsg_log
      · rw [sentAt_of_notMem _ _ _ _ _ hj] at hsend
        have hmem' : (k, m) ∈ optSignedSubmsgs (π.send r' j (π.state F adv x r' j) u) := by
          rw [hsend]; exact hkm
        obtain ⟨r'', hr'', s, hs⟩ := hπ.wellSigned F adv x r' j hj u k m hmem' hkj
        refine ⟨r'', hr''.trans hr', s, ?_⟩
        rw [extractableToBA_sentAt_eq π extract r F adv x (hr''.trans hr') s j]
        exact hs
      · refine ⟨r', hr', u, ?_⟩
        rw [extractableToBA_sentAt_eq π extract r F adv x hr' u j, hrecv]
        exact hkm
    · rw [extractableToBA_send_gt π extract hrgt] at hmem
      simp at hmem
  have hmain :
      ∀ (F : Finset P), F.card ≤ f →
        ∀ (adv : ℕ → P → P → Option (AuthMsg P)) (x : P → Bool),
          AdvUnforgeable (extractableToBA π extract tStar) F adv x →
          ∃ v : Bool,
            (∀ i ∉ F, (extractableToBA π extract tStar).decision F adv x (tStar + 1) i = v) ∧
            (∀ b : Bool, (∀ i ∉ F, x i = b) → v = b) := by
    intro F hF adv x hadv
    let adv' : ℕ → P → P → Option (AuthMsg P) := fun r j i =>
      if r < tStar then adv r j i
      else (unwrapBundle (adv tStar j i))[r - tStar]?
    have hstate_eq : ∀ r ≤ tStar, ∀ i : P, π.state F adv' x r i = π.state F adv x r i := by
      intro r
      induction r with
      | zero => intro _ _; rfl
      | succ r ih =>
        intro hr i
        have hrlt : r < tStar := Nat.lt_of_succ_le hr
        simp only [Protocol.state]
        congr 1
        · exact ih hrlt.le i
        · funext j
          split_ifs with hj
          · simp only [adv', hrlt, ↓reduceIte]
          · rw [ih hrlt.le j]
    have hsent_eq : ∀ r < tStar, ∀ j i : P,
        sentAt π F adv' x r j i = sentAt π F adv x r j i := by
      intro r hr j i
      simp only [sentAt_eq_ite]
      split_ifs with hj
      · simp only [adv', hr, ↓reduceIte]
      · rw [hstate_eq r hr.le j]
    have hmc_eq : correctMessagesBy π F adv' x tStar = correctMessagesBy π F adv x tStar := by
      ext msg
      simp only [mem_correctMessagesBy_iff]
      constructor
      · rintro ⟨r, hr, j, i, hji, hs⟩
        exact ⟨r, hr, j, i, hji, by rwa [← hsent_eq r hr j i]⟩
      · rintro ⟨r, hr, j, i, hji, hs⟩
        exact ⟨r, hr, j, i, hji, by rwa [hsent_eq r hr j i]⟩
    have hadv' : AdvUnforgeable π F adv' x := by
      intro r j hj i k m hmem hkj
      by_cases hrlt : r < tStar
      · simp only [adv', hrlt, ↓reduceIte] at hmem
        obtain ⟨r', hr', s, hs⟩ := hadv r j hj i k m hmem hkj
        refine ⟨r', hr', s, ?_⟩
        rw [hsent_eq r' (hr'.trans hrlt) s j,
          ← extractableToBA_sentAt_eq π extract tStar F adv x (hr'.trans hrlt) s j]
        exact hs
      · simp only [adv', hrlt, ↓reduceIte] at hmem
        cases hget : (unwrapBundle (adv tStar j i))[r - tStar]? with
        | none => simp [hget] at hmem
        | some msg =>
          rw [hget] at hmem
          have hmem_unwrap : msg ∈ unwrapBundle (adv tStar j i) :=
            List.mem_of_getElem? hget
          have hsub_tStar : (k, m) ∈ optSignedSubmsgs (adv tStar j i) :=
            mem_optSignedSubmsgs_of_mem_unwrapBundle hmem_unwrap hmem
          obtain ⟨r', hr', s, hs⟩ := hadv tStar j hj i k m hsub_tStar hkj
          have hr'r : r' < r := lt_of_lt_of_le hr' (Nat.le_of_not_lt hrlt)
          refine ⟨r', hr'r, s, ?_⟩
          rw [hsent_eq r' hr' s j,
            ← extractableToBA_sentAt_eq π extract tStar F adv x hr' s j]
          exact hs
    obtain ⟨v, hv⟩ := hπ.termination F hF adv' x hadv'
    refine ⟨v, ?_, ?_⟩
    · intro i _
      let mRecv : P → Option (AuthMsg P) := fun j =>
        if j ∈ F then adv tStar j i
        else some (.bundle ((extractableToBA π extract tStar).state F adv x tStar j).2.1)
      let collected : Set (AuthMsg P) := { msg | ∃ j : P, msg ∈ unwrapBundle (mRecv j) }
      have hsub1 : correctMessagesBy π F adv' x tStar ⊆ collected := by
        intro msg hmsg
        rw [hmc_eq, mem_correctMessagesBy_iff] at hmsg
        obtain ⟨r, hr, j, u, hju, hsent⟩ := hmsg
        rcases hju with hj | hu
        · refine ⟨j, ?_⟩
          simp only [mRecv, hj, ↓reduceIte, unwrapBundle]
          rw [mem_extractableToBA_log_iff π extract tStar F adv x tStar le_rfl j hj msg]
          exact ⟨r, hr, u, Or.inl hsent⟩
        · refine ⟨u, ?_⟩
          simp only [mRecv, hu, ↓reduceIte, unwrapBundle]
          rw [mem_extractableToBA_log_iff π extract tStar F adv x tStar le_rfl u hu msg]
          exact ⟨r, hr, j, Or.inr hsent⟩
      have hsub2 : collected ⊆ allExecutionMessages π F adv' x := by
        intro msg ⟨j, hj⟩
        rw [mem_allExecutionMessages_iff]
        by_cases hjF : j ∈ F
        · simp only [mRecv, hjF, ↓reduceIte] at hj
          obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hj
          refine ⟨tStar + idx, j, i, ?_⟩
          rw [sentAt_of_mem _ _ _ _ _ hjF]
          simp only [adv', show ¬ (tStar + idx < tStar) by omega, ↓reduceIte,
            Nat.add_sub_cancel_left]
          rw [List.getElem?_eq_getElem hidx_lt, hidx_eq]
        · simp only [mRecv, hjF, ↓reduceIte, unwrapBundle] at hj
          rw [mem_extractableToBA_log_iff π extract tStar F adv x tStar le_rfl j hjF msg] at hj
          obtain ⟨r, hr, u, hsend | hrecv⟩ := hj
          · exact ⟨r, j, u, by rw [hsent_eq r hr j u]; exact hsend⟩
          · exact ⟨r, u, j, by rw [hsent_eq r hr u j]; exact hrecv⟩
      have hpref := hπ.consistency F hF adv' x hadv'
        (correctMessagesBy π F adv' x tStar) collected hsub1 hsub2
      rw [hv, optionPrefix_some_iff] at hpref
      have hdec : (extractableToBA π extract tStar).decision F adv x (tStar + 1) i =
          (extract collected).getD false := by
        rw [Protocol.decision, Protocol.state]
        have hrecv_eq :
            (fun j => if j ∈ F then adv tStar j i
              else (extractableToBA π extract tStar).send tStar j
                ((extractableToBA π extract tStar).state F adv x tStar j) i) = mRecv := by
          funext j
          split_ifs with hjF
          · simp [mRecv, hjF]
          · simp only [mRecv, hjF, ↓reduceIte, extractableToBA_send_eq]
        rw [hrecv_eq]
        dsimp only [extractableToBA]
        simp only [lt_self_iff_false, ↓reduceIte]
        rfl
      rw [hdec, hpref]
      rfl
    · intro b hb
      have hval := hπ.validity F hF adv' x hadv' b hb
      rw [hv] at hval
      exact Option.some.inj hval
  refine ⟨hws, ?_, ?_⟩
  · intro F hF adv x hadv i hi j hj
    obtain ⟨v, hv, _⟩ := hmain F hF adv x hadv
    rw [hv i hi, hv j hj]
  · intro F hF adv x hadv b hb i hi
    obtain ⟨v, hv, hval⟩ := hmain F hF adv x hadv
    rw [hv i hi, hval b hb]

/-! ### Proposition 5 (`main.tex:277-283`) -/

/-- Committee size `m = ⌊f / (1/3 - ε)⌋ + 1` in Proposition 5 (`main.tex:278`). -/
@[expose] noncomputable def committeeSize (ε : ℝ) (f : ℕ) : ℕ :=
  Nat.floor ((f : ℝ) / (1 / 3 - ε)) + 1

/-- For `ε ∈ (0, 1/3)` and `f < n (1/3 - ε)`, the committee size `m = ⌊f / (1/3 - ε)⌋ + 1`
satisfies `1 ≤ m ≤ n` and `f < m (1/3 - ε)`. -/
theorem committeeSize_spec {ε : ℝ} {n f : ℕ}
    (hε1 : ε < 1 / 3) (hf : (f : ℝ) < (n : ℝ) * (1 / 3 - ε)) :
    1 ≤ committeeSize ε f ∧ committeeSize ε f ≤ n ∧
      (f : ℝ) < (committeeSize ε f : ℝ) * (1 / 3 - ε) := by
  have hden : (0 : ℝ) < 1 / 3 - ε := by linarith
  have hdiv_lt : (f : ℝ) / (1 / 3 - ε) < (n : ℝ) := (div_lt_iff₀ hden).mpr hf
  have hfloor_lt : Nat.floor ((f : ℝ) / (1 / 3 - ε)) < n :=
    (Nat.floor_lt (div_nonneg (Nat.cast_nonneg f) hden.le)).mpr hdiv_lt
  have hlt_floor_succ : (f : ℝ) / (1 / 3 - ε) < (committeeSize ε f : ℝ) := by
    simp only [committeeSize, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  refine ⟨Nat.succ_pos _, hfloor_lt, ?_⟩
  exact (div_lt_iff₀ hden).mp hlt_floor_succ

/-- Upper bound `committeeSize ε f ≤ f / (1/3 - ε) + 1` in `ℝ`. -/
theorem committeeSize_le_real {ε : ℝ} {f : ℕ} (hε1 : ε < 1 / 3) :
    (committeeSize ε f : ℝ) ≤ (f : ℝ) / (1 / 3 - ε) + 1 := by
  have hden : (0 : ℝ) < 1 / 3 - ε := by linarith
  simp only [committeeSize, Nat.cast_add, Nat.cast_one]
  linarith [Nat.floor_le (div_nonneg (Nat.cast_nonneg f) hden.le)]

/-- Unwrap a raw bit-string payload from an optional authenticated message. -/
@[expose] def unwrapRaw {P : Type*} : Option (AuthMsg P) → Option (List Bool)
  | some (.raw bs) => some bs
  | _ => none

/-- Lift an `R`-round unauthenticated `ε`-BA protocol `π` on a committee `Fin m` (`m ≤ n`,
`1 ≤ m`) to an authenticated Extractable BA protocol on `Fin n` (`main.tex:281-283`):
committee members run `π` for `R` rounds using unsigned `.raw` messages, then at round `R` each
committee member sends its signed 1-bit output `⟨[out_i]⟩_i` to processor `0`. -/
@[expose] def reductionToExtractableBA {S : Type*} {n m : ℕ} (hm_pos : 1 ≤ m) (hm_le : m ≤ n)
    (π : Protocol (Fin m) S (Option (List Bool))) (R : ℕ) :
    Protocol (Fin n) (Option S) (Option (AuthMsg (Fin n))) where
  init i b :=
    if h : i.val < m then some (π.init ⟨i.val, h⟩ b) else none
  send r i st j :=
    if hi : i.val < m then
      match st with
      | none => none
      | some s =>
        if r < R then
          if hj : j.val < m then
            (π.send r ⟨i.val, hi⟩ s ⟨j.val, hj⟩).map AuthMsg.raw
          else none
        else if r = R then
          if j = ⟨0, lt_of_lt_of_le hm_pos hm_le⟩ then
            some (.signed i (.raw [π.output ⟨i.val, hi⟩ s]))
          else none
        else none
    else none
  update r i st msg :=
    if hi : i.val < m then
      match st with
      | none => none
      | some s =>
        if r < R then
          some (π.update r ⟨i.val, hi⟩ s (fun j => unwrapRaw (msg (Fin.castLE hm_le j))))
        else some s
    else none
  output _ _ := false

private theorem reductionToExtractableBA_send_of_ge {S : Type*} {n m : ℕ}
    (hm_pos : 1 ≤ m) (hm_le : m ≤ n) (π : Protocol (Fin m) S (Option (List Bool))) (R r : ℕ)
    (i j : Fin n) (st : Option S) (hi : ¬ i.val < m) :
    (reductionToExtractableBA hm_pos hm_le π R).send r i st j = none := by
  change (if hi' : i.val < m then _ else none) = none
  rw [dite_eq_right hi]

private theorem reductionToExtractableBA_send_some_lt {S : Type*} {n m : ℕ}
    (hm_pos : 1 ≤ m) (hm_le : m ≤ n) (π : Protocol (Fin m) S (Option (List Bool))) {R r : ℕ}
    (hr : r < R) (i j : Fin n) (hi : i.val < m) (s : S) :
    (reductionToExtractableBA hm_pos hm_le π R).send r i (some s) j =
      if hj : j.val < m then (π.send r ⟨i.val, hi⟩ s ⟨j.val, hj⟩).map AuthMsg.raw else none := by
  change (if hi' : i.val < m then _ else none) = _
  rw [dite_eq_left hi]
  exact ite_eq_left hr

private theorem reductionToExtractableBA_send_some_eq {S : Type*} {n m : ℕ}
    (hm_pos : 1 ≤ m) (hm_le : m ≤ n) (π : Protocol (Fin m) S (Option (List Bool))) (R : ℕ)
    (i j : Fin n) (hi : i.val < m) (s : S) :
    (reductionToExtractableBA hm_pos hm_le π R).send R i (some s) j =
      if j = ⟨0, lt_of_lt_of_le hm_pos hm_le⟩ then
        some (.signed i (.raw [π.output ⟨i.val, hi⟩ s]))
      else none := by
  change (if hi' : i.val < m then _ else none) = _
  rw [dite_eq_left hi]
  simp

private theorem reductionToExtractableBA_send_some_gt {S : Type*} {n m : ℕ}
    (hm_pos : 1 ≤ m) (hm_le : m ≤ n) (π : Protocol (Fin m) S (Option (List Bool))) {R r : ℕ}
    (hr : R < r) (i j : Fin n) (hi : i.val < m) (s : S) :
    (reductionToExtractableBA hm_pos hm_le π R).send r i (some s) j = none := by
  change (if hi' : i.val < m then _ else none) = _
  rw [dite_eq_left hi]
  change (if r < R then _ else if r = R then _ else none) = none
  rw [ite_eq_right (not_lt.mpr hr.le), ite_eq_right hr.ne']

private theorem reductionToExtractableBA_send_none {S : Type*} {n m : ℕ}
    (hm_pos : 1 ≤ m) (hm_le : m ≤ n) (π : Protocol (Fin m) S (Option (List Bool))) (R r : ℕ)
    (i j : Fin n) :
    (reductionToExtractableBA hm_pos hm_le π R).send r i none j = none := by
  change (if hi' : i.val < m then _ else none) = none
  split_ifs <;> rfl

/-- Extraction function for Proposition 5 (`main.tex:282-283`): given `M`, count distinct committee
members with signed outputs in `M`; if at least `m - f` distinct committee members have signed
outputs in `M`, return the majority signed bit, else return `none` (empty string). -/
noncomputable def reductionExtract {n m : ℕ} (hm_le : m ≤ n) (f : ℕ)
    (M : Set (AuthMsg (Fin n))) : Option Bool := by
  classical
  let sTrue := univ.filter (fun j : Fin m =>
    AuthMsg.signed (Fin.castLE hm_le j) (.raw [true]) ∈ M)
  let sFalse := univ.filter (fun j : Fin m =>
    AuthMsg.signed (Fin.castLE hm_le j) (.raw [false]) ∈ M)
  exact if m - f ≤ (sTrue ∪ sFalse).card then
    some (decide (sFalse.card < sTrue.card))
  else
    none

private theorem reductionToExtractableBA_state {S : Type*} {n m : ℕ}
    (hm_pos : 1 ≤ m) (hm_le : m ≤ n)
    (π : Protocol (Fin m) S (Option (List Bool))) (R : ℕ)
    (F : Finset (Fin n)) (adv : ℕ → Fin n → Fin n → Option (AuthMsg (Fin n)))
    (x : Fin n → Bool) :
    let Fc : Finset (Fin m) := univ.filter (fun j => Fin.castLE hm_le j ∈ F)
    let advc : ℕ → Fin m → Fin m → Option (List Bool) :=
      fun r j i => unwrapRaw (adv r (Fin.castLE hm_le j) (Fin.castLE hm_le i))
    let xc : Fin m → Bool := fun j => x (Fin.castLE hm_le j)
    ∀ r ≤ R, ∀ j : Fin m,
      (reductionToExtractableBA hm_pos hm_le π R).state F adv x r (Fin.castLE hm_le j) =
        some (π.state Fc advc xc r j) := by
  intro Fc advc xc r
  induction r with
  | zero =>
    intro _ j
    rw [Protocol.state]
    dsimp only [reductionToExtractableBA]
    rw [dite_eq_left (show (Fin.castLE hm_le j).val < m from j.isLt)]
    rfl
  | succ r ih =>
    intro hr j
    have hrlt : r < R := Nat.lt_of_succ_le hr
    have hprev := ih hrlt.le
    have hstep :
        (reductionToExtractableBA hm_pos hm_le π R).state F adv x (r + 1) (Fin.castLE hm_le j) =
        some (π.update r j (π.state Fc advc xc r j) (fun u =>
          unwrapRaw (if Fin.castLE hm_le u ∈ F then adv r (Fin.castLE hm_le u) (Fin.castLE hm_le j)
            else (reductionToExtractableBA hm_pos hm_le π R).send r (Fin.castLE hm_le u)
              ((reductionToExtractableBA hm_pos hm_le π R).state F adv x r (Fin.castLE hm_le u))
              (Fin.castLE hm_le j)))) := by
      rw [Protocol.state]
      change (if hi : (Fin.castLE hm_le j).val < m then
        match (reductionToExtractableBA hm_pos hm_le π R).state F adv x r (Fin.castLE hm_le j) with
        | none => none
        | some s =>
          if r < R then
            some (π.update r ⟨_, hi⟩ s (fun u =>
              unwrapRaw (if Fin.castLE hm_le u ∈ F then
                adv r (Fin.castLE hm_le u) (Fin.castLE hm_le j)
              else (reductionToExtractableBA hm_pos hm_le π R).send r (Fin.castLE hm_le u)
                ((reductionToExtractableBA hm_pos hm_le π R).state F adv x r (Fin.castLE hm_le u))
                (Fin.castLE hm_le j))))
          else some s
        else none) = _
      rw [dite_eq_left (show (Fin.castLE hm_le j).val < m from j.isLt), hprev j]
      simp only [hrlt, ↓reduceIte, Fin.val_castLE, Fin.eta]
    rw [hstep, Protocol.state]
    congr 2
    funext u
    by_cases huF : Fin.castLE hm_le u ∈ F
    · have huFc : u ∈ Fc := by simp [Fc, huF]
      rw [ite_eq_left huF, ite_eq_left huFc]
    · have huFc : u ∉ Fc := by simp [Fc, huF]
      rw [ite_eq_right huF, ite_eq_right huFc, hprev u,
        reductionToExtractableBA_send_some_lt hm_pos hm_le π hrlt _ _ u.isLt,
        dite_eq_left (show (Fin.castLE hm_le j).val < m from j.isLt)]
      simp only [Fin.val_castLE, Fin.eta]
      cases π.send r u (π.state Fc advc xc r u) j <;> rfl

/-- **Proposition 5 (`main.tex:277-283`)**: for `ε ∈ (0, 1/3)` and
`f < n (1/3 - ε)`, if `ε`-BA on `m = ⌊f / (1/3 - ε)⌋ + 1` processors can be solved in `R` rounds
with communication complexity at most `C`, then Extractable BA on `n` processors can be solved with
finite termination bound `R + 1` and communication complexity at most `C + m`. -/
theorem prop_reduction {S : Type*} {ε : ℝ} {n f R C : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 3) (hf : (f : ℝ) < (n : ℝ) * (1 / 3 - ε))
    (π : Protocol (Fin (committeeSize ε f)) S (Option (List Bool)))
    (hπ : SolvesEpsilonBA π ε f R)
    (hcomm : ∀ (Fc : Finset (Fin (committeeSize ε f))), Fc.card ≤ f →
      ∀ (advc : ℕ → Fin (committeeSize ε f) → Fin (committeeSize ε f) → Option (List Bool))
        (xc : Fin (committeeSize ε f) → Bool),
        correctBitsSent π Fc advc xc R ≤ C) :
    SolvesExtractableBA
      (reductionToExtractableBA (committeeSize_spec hε1 hf).1 (committeeSize_spec hε1 hf).2.1 π R)
      (reductionExtract (committeeSize_spec hε1 hf).2.1 f) f (R + 1) ∧
    (∀ (F : Finset (Fin n)), F.card ≤ f →
      ∀ (adv : ℕ → Fin n → Fin n → Option (AuthMsg (Fin n))) (x : Fin n → Bool),
        authCorrectBitsSent
          (reductionToExtractableBA (committeeSize_spec hε1 hf).1
            (committeeSize_spec hε1 hf).2.1 π R)
          F adv x (R + 1) ≤ C + committeeSize ε f) := by
  classical
  have hm := committeeSize_spec hε1 hf
  have hm_pos : 1 ≤ committeeSize ε f := hm.1
  have hm_le : committeeSize ε f ≤ n := hm.2.1
  have hf_m : (f : ℝ) < (committeeSize ε f : ℝ) * (1 / 3 - ε) := hm.2.2
  let πE := reductionToExtractableBA hm_pos hm_le π R
  let extract := reductionExtract hm_le f
  have hws : WellSigned πE := by
    intro F adv x r j _ i k msg hmem hkj
    by_cases hj_lt : j.val < committeeSize ε f
    · cases hst : πE.state F adv x r j with
      | none =>
        rw [hst, reductionToExtractableBA_send_none] at hmem
        simp at hmem
      | some s =>
        rw [hst] at hmem
        rcases lt_trichotomy r R with hrlt | hreq | hrgt
        · rw [reductionToExtractableBA_send_some_lt hm_pos hm_le π hrlt j i hj_lt s] at hmem
          split_ifs at hmem with hilt
          · cases hsnd : π.send r ⟨j.val, hj_lt⟩ s ⟨i.val, hilt⟩ with
            | none => simp [hsnd] at hmem
            | some bs => simp [hsnd] at hmem
          · simp at hmem
        · subst hreq
          rw [reductionToExtractableBA_send_some_eq hm_pos hm_le π r j i hj_lt s] at hmem
          split_ifs at hmem with hi0
          · simp only [optSignedSubmsgs_some, AuthMsg.signedSubmsgs_signed,
              AuthMsg.signedSubmsgs_raw, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
              or_false] at hmem
            exact (hkj hmem.1).elim
          · simp at hmem
        · rw [reductionToExtractableBA_send_some_gt hm_pos hm_le π hrgt j i hj_lt s] at hmem
          simp at hmem
    · rw [reductionToExtractableBA_send_of_ge hm_pos hm_le π R r j i _ hj_lt] at hmem
      simp at hmem
  have hcore :
      ∀ (F : Finset (Fin n)), F.card ≤ f →
        ∀ (adv : ℕ → Fin n → Fin n → Option (AuthMsg (Fin n))) (x : Fin n → Bool),
          AdvUnforgeable πE F adv x →
          ∃ v : Bool,
            (∀ M : Set (AuthMsg (Fin n)), M ⊆ allExecutionMessages πE F adv x →
              let sTrue := univ.filter (fun j : Fin (committeeSize ε f) =>
                AuthMsg.signed (Fin.castLE hm_le j) (.raw [true]) ∈ M)
              let sFalse := univ.filter (fun j : Fin (committeeSize ε f) =>
                AuthMsg.signed (Fin.castLE hm_le j) (.raw [false]) ∈ M)
              extract M = if committeeSize ε f - f ≤ (sTrue ∪ sFalse).card then some v
                else none) ∧
            extract (correctMessagesBy πE F adv x (R + 1)) = some v ∧
            (∀ b : Bool, (∀ p ∉ F, x p = b) → v = b) := by
    intro F hF adv x hadv
    let Fc : Finset (Fin (committeeSize ε f)) := univ.filter (fun j => Fin.castLE hm_le j ∈ F)
    let advc : ℕ → Fin (committeeSize ε f) → Fin (committeeSize ε f) → Option (List Bool) :=
      fun r j i => unwrapRaw (adv r (Fin.castLE hm_le j) (Fin.castLE hm_le i))
    let xc : Fin (committeeSize ε f) → Bool := fun j => x (Fin.castLE hm_le j)
    have hFc_card : Fc.card ≤ f := by
      have hmap : (Fc.map ⟨Fin.castLE hm_le, Fin.castLE_injective hm_le⟩) ⊆ F := by
        intro p hp
        simp only [mem_map, Function.Embedding.coeFn_mk, Fc, mem_filter, mem_univ, true_and] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact hj
      calc Fc.card = (Fc.map ⟨Fin.castLE hm_le, Fin.castLE_injective hm_le⟩).card :=
            (card_map _).symm
        _ ≤ F.card := card_le_card hmap
        _ ≤ f := hF
    obtain ⟨v, X, hXcorr, hXcard, hXout, hXval⟩ := hπ.agreement_and_validity Fc hFc_card advc xc
    have hall := authAllowable_of_wellSigned_advUnforgeable hws hadv
    have hprov : ∀ j : Fin (committeeSize ε f), j ∉ Fc → ∀ b : Bool,
        AuthMsg.signed (Fin.castLE hm_le j) (.raw [b]) ∈ allExecutionMessages πE F adv x →
        b = π.decision Fc advc xc R j := by
      intro j hj b hmem_all
      rw [mem_allExecutionMessages_iff] at hmem_all
      obtain ⟨r, u, w, hs⟩ := hmem_all
      have hjF : Fin.castLE hm_le j ∉ F := by simpa [Fc] using hj
      have hmem : (Fin.castLE hm_le j, AuthMsg.raw [b]) ∈
          optSignedSubmsgs (sentAt πE F adv x r u w) := by
        rw [hs]; simp
      obtain ⟨r₀, _, dst, horig⟩ := hall.exists_origin_of_mem_signedSubmsgs r u w _ _ hmem
      rw [sentAt_of_notMem _ _ _ _ _ hjF] at horig
      cases hst : πE.state F adv x r₀ (Fin.castLE hm_le j) with
      | none =>
        rw [hst, reductionToExtractableBA_send_none] at horig
        simp at horig
      | some s =>
        rw [hst] at horig
        rcases lt_trichotomy r₀ R with hrlt | hreq | hrgt
        · rw [reductionToExtractableBA_send_some_lt hm_pos hm_le π hrlt _ _ j.isLt s] at horig
          split_ifs at horig with hdst
          · cases hsnd : π.send r₀ ⟨j.val, j.isLt⟩ s ⟨dst.val, hdst⟩ with
            | none => simp [hsnd] at horig
            | some bs => simp [hsnd] at horig
          · simp at horig
        · subst hreq
          rw [reductionToExtractableBA_send_some_eq hm_pos hm_le π r₀ _ _ j.isLt s] at horig
          split_ifs at horig with hdst0
          · have hstR := reductionToExtractableBA_state hm_pos hm_le π r₀ F adv x r₀ le_rfl j
            have hs_eq : s = π.state Fc advc xc r₀ j := Option.some.inj (hst.symm.trans hstR)
            subst hs_eq
            simp only [optSignedSubmsgs_some, AuthMsg.signedSubmsgs_signed,
              AuthMsg.signedSubmsgs_raw, List.mem_cons, Prod.mk.injEq, AuthMsg.raw.injEq,
              List.cons.injEq, and_true, List.not_mem_nil, or_false] at horig
            exact horig.2
          · simp at horig
        · rw [reductionToExtractableBA_send_some_gt hm_pos hm_le π hrgt _ _ j.isLt s] at horig
          simp at horig
    have hextract_eq : ∀ M : Set (AuthMsg (Fin n)), M ⊆ allExecutionMessages πE F adv x →
        let sTrue := univ.filter (fun j : Fin (committeeSize ε f) =>
          AuthMsg.signed (Fin.castLE hm_le j) (.raw [true]) ∈ M)
        let sFalse := univ.filter (fun j : Fin (committeeSize ε f) =>
          AuthMsg.signed (Fin.castLE hm_le j) (.raw [false]) ∈ M)
        extract M = if committeeSize ε f - f ≤ (sTrue ∪ sFalse).card then some v else none := by
      intro M hM
      dsimp only
      let sTrue := univ.filter (fun j : Fin (committeeSize ε f) =>
        AuthMsg.signed (Fin.castLE hm_le j) (.raw [true]) ∈ M)
      let sFalse := univ.filter (fun j : Fin (committeeSize ε f) =>
        AuthMsg.signed (Fin.castLE hm_le j) (.raw [false]) ∈ M)
      have hex_def : extract M =
          if committeeSize ε f - f ≤ (sTrue ∪ sFalse).card then
            some (decide (sFalse.card < sTrue.card))
          else none := by
        simp only [extract, reductionExtract, sTrue, sFalse]
      rw [hex_def]
      split_ifs with hge
      · congr 1
        let sV := univ.filter (fun j : Fin (committeeSize ε f) =>
          AuthMsg.signed (Fin.castLE hm_le j) (.raw [v]) ∈ M)
        let sNotV := univ.filter (fun j : Fin (committeeSize ε f) =>
          AuthMsg.signed (Fin.castLE hm_le j) (.raw [!v]) ∈ M)
        have hNotV_sub : sNotV ⊆ Fc ∪ X := by
          intro j hj
          simp only [sNotV, mem_filter, mem_univ, true_and] at hj
          by_contra hnot
          simp only [mem_union, not_or] at hnot
          have hdec := hprov j hnot.1 (!v) (hM hj)
          have hout := hXout j hnot.1 hnot.2
          rw [hout] at hdec
          cases v <;> simp at hdec
        have hNotV_card : sNotV.card ≤ Fc.card + X.card :=
          (card_le_card hNotV_sub).trans (card_union_le Fc X)
        have hUnion_sub : (sTrue ∪ sFalse) \ (Fc ∪ X) ⊆ sV := by
          intro j hj
          simp only [mem_sdiff, mem_union, sTrue, sFalse, mem_filter, mem_univ, true_and,
            not_or] at hj
          simp only [sV, mem_filter, mem_univ, true_and]
          rcases hj.1 with ht | hf'
          · have hdec := hprov j hj.2.1 true (hM ht)
            have hout := hXout j hj.2.1 hj.2.2
            rw [hout] at hdec
            simpa [hdec] using ht
          · have hdec := hprov j hj.2.1 false (hM hf')
            have hout := hXout j hj.2.1 hj.2.2
            rw [hout] at hdec
            simpa [hdec] using hf'
        have hV_card : (sTrue ∪ sFalse).card - (Fc.card + X.card) ≤ sV.card := by
          have h1 := card_le_card hUnion_sub
          have h2 : (sTrue ∪ sFalse).card - (Fc ∪ X).card ≤ ((sTrue ∪ sFalse) \ (Fc ∪ X)).card :=
            le_card_sdiff _ _
          have h3 : (Fc ∪ X).card ≤ Fc.card + X.card := card_union_le Fc X
          omega
        have hXcard_m : (X.card : ℝ) < (committeeSize ε f : ℝ) * ε := by
          simpa only [Fintype.card_fin] using hXcard
        have hstrict_real : ((3 * f + 2 * X.card : ℕ) : ℝ) < (committeeSize ε f : ℝ) := by
          push_cast; linarith
        have hstrict_nat : 3 * f + 2 * X.card < committeeSize ε f := by exact_mod_cast hstrict_real
        have hlt : sNotV.card < sV.card := by omega
        cases v
        · simp only [decide_eq_false_iff_not, not_lt]
          exact hlt.le
        · simp only [decide_eq_true_eq]
          exact hlt
      · rfl
    refine ⟨v, hextract_eq, ?_, ?_⟩
    · have hmc_sub := (correctMessagesBy_subset_allCorrect πE F adv x (R + 1)).trans
        (allCorrectMessages_subset_allExecution πE F adv x)
      rw [hextract_eq _ hmc_sub]
      split_ifs with hge
      · rfl
      · exfalso
        apply hge
        let sTrue := univ.filter (fun j : Fin (committeeSize ε f) =>
          AuthMsg.signed (Fin.castLE hm_le j) (.raw [true]) ∈ correctMessagesBy πE F adv x (R + 1))
        let sFalse := univ.filter (fun j : Fin (committeeSize ε f) =>
          AuthMsg.signed (Fin.castLE hm_le j) (.raw [false]) ∈ correctMessagesBy πE F adv x (R + 1))
        have hcorr_sub : univ.filter (fun j : Fin (committeeSize ε f) => j ∉ Fc) ⊆
            sTrue ∪ sFalse := by
          intro j hj
          simp only [mem_filter, mem_univ, true_and] at hj
          have hjF : Fin.castLE hm_le j ∉ F := by simpa [Fc] using hj
          have hsent : sentAt πE F adv x R (Fin.castLE hm_le j) ⟨0, lt_of_lt_of_le hm_pos hm_le⟩ =
              some (.signed (Fin.castLE hm_le j) (.raw [π.decision Fc advc xc R j])) := by
            rw [sentAt_of_notMem _ _ _ _ _ hjF,
              reductionToExtractableBA_state hm_pos hm_le π R F adv x R le_rfl j,
              reductionToExtractableBA_send_some_eq hm_pos hm_le π R _ _ j.isLt, ite_eq_left rfl]
            rfl
          have hmem : AuthMsg.signed (Fin.castLE hm_le j) (.raw [π.decision Fc advc xc R j]) ∈
              correctMessagesBy πE F adv x (R + 1) := by
            rw [mem_correctMessagesBy_iff]
            exact ⟨R, Nat.lt_succ_self R, Fin.castLE hm_le j, ⟨0, lt_of_lt_of_le hm_pos hm_le⟩,
              Or.inl hjF, hsent⟩
          simp only [mem_union, sTrue, sFalse, mem_filter, mem_univ, true_and]
          cases hdec : π.decision Fc advc xc R j
          · rw [hdec] at hmem; exact Or.inr hmem
          · rw [hdec] at hmem; exact Or.inl hmem
        have hcorr_card : committeeSize ε f - f ≤
            (univ.filter (fun j : Fin (committeeSize ε f) => j ∉ Fc)).card := by
          have hsum := card_filter_notMem_add Fc
          rw [Fintype.card_fin] at hsum
          omega
        exact hcorr_card.trans (card_le_card hcorr_sub)
    · intro b hb
      apply hXval b
      have hempty : univ.filter (fun j : Fin (committeeSize ε f) => j ∉ Fc ∧ xc j ≠ b) = ∅ := by
        ext j
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and, not_not, Fc,
          xc]
        exact fun hj => hb (Fin.castLE hm_le j) hj
      rw [hempty, card_empty, Nat.cast_zero, Fintype.card_fin]
      have hm_real : (0 : ℝ) < committeeSize ε f :=
        Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm_pos)
      positivity
  refine ⟨⟨hws, ?_, ?_, ?_⟩, ?_⟩
  · intro F hF adv x hadv M₁ M₂ h12 h2a
    obtain ⟨v, hex, _, _⟩ := hcore F hF adv x hadv
    change OptionPrefix (extract M₁) (extract M₂)
    rw [hex M₁ (h12.trans h2a), hex M₂ h2a]
    split_ifs with h1 h2
    · exact optionPrefix_refl _
    · exfalso
      apply h2
      refine h1.trans (card_le_card ?_)
      intro j hj
      simp only [mem_union, mem_filter, mem_univ, true_and] at hj ⊢
      rcases hj with h | h
      · exact Or.inl (h12 h)
      · exact Or.inr (h12 h)
    · exact optionPrefix_none _
    · exact optionPrefix_none _
  · intro F hF adv x hadv
    obtain ⟨v, _, hterm, _⟩ := hcore F hF adv x hadv
    exact ⟨v, hterm⟩
  · intro F hF adv x hadv b hb
    obtain ⟨v, _, hterm, hval⟩ := hcore F hF adv x hadv
    change extract (correctMessagesBy πE F adv x (R + 1)) = some b
    rw [hterm, hval b hb]
  · intro F hF adv x
    let Fc : Finset (Fin (committeeSize ε f)) := univ.filter (fun j => Fin.castLE hm_le j ∈ F)
    let advc : ℕ → Fin (committeeSize ε f) → Fin (committeeSize ε f) → Option (List Bool) :=
      fun r j i => unwrapRaw (adv r (Fin.castLE hm_le j) (Fin.castLE hm_le i))
    let xc : Fin (committeeSize ε f) → Bool := fun j => x (Fin.castLE hm_le j)
    have hFc_card : Fc.card ≤ f := by
      have hmap : (Fc.map ⟨Fin.castLE hm_le, Fin.castLE_injective hm_le⟩) ⊆ F := by
        intro p hp
        simp only [mem_map, Function.Embedding.coeFn_mk, Fc, mem_filter, mem_univ, true_and] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact hj
      calc Fc.card = (Fc.map ⟨Fin.castLE hm_le, Fin.castLE_injective hm_le⟩).card :=
            (card_map _).symm
        _ ≤ F.card := card_le_card hmap
        _ ≤ f := hF
    change authCorrectBitsSent πE F adv x (R + 1) ≤ C + committeeSize ε f
    rw [authCorrectBitsSent_eq_sum, Finset.sum_range_succ]
    apply Nat.add_le_add
    · refine le_trans ?_ (hcomm Fc hFc_card advc xc)
      rw [correctBitsSent_eq_sum]
      refine Finset.sum_le_sum fun r hr => ?_
      have hrlt : r < R := Finset.mem_range.mp hr
      have hsum_i :
          ∑ i ∈ univ.filter (fun p : Fin n => p ∉ F), ∑ j : Fin n,
            optAuthBitCost (πE.send r i (πE.state F adv x r i) j) =
          ∑ i ∈ univ.filter (fun u : Fin (committeeSize ε f) => u ∉ Fc),
            ∑ j : Fin (committeeSize ε f),
              bitCost (π.send r i (π.state Fc advc xc r i) j) := by
        have hlhs :
            ∑ i ∈ univ.filter (fun p : Fin n => p ∉ F), ∑ j : Fin n,
              optAuthBitCost (πE.send r i (πE.state F adv x r i) j) =
            ∑ i ∈ (univ.filter (fun u : Fin (committeeSize ε f) => u ∉ Fc)).map
              ⟨Fin.castLE hm_le, Fin.castLE_injective hm_le⟩,
              ∑ j : Fin n, optAuthBitCost (πE.send r i (πE.state F adv x r i) j) := by
          symm
          refine Finset.sum_subset ?_ ?_
          · intro p hp
            simp only [mem_map, Function.Embedding.coeFn_mk, mem_filter, mem_univ, true_and,
              Fc] at hp ⊢
            rcases hp with ⟨u, hu, rfl⟩
            exact hu
          · intro p hp hpnot
            refine Finset.sum_eq_zero fun j _ => ?_
            have hge : ¬ (p.val < committeeSize ε f) := by
              intro hlt
              apply hpnot
              simp only [mem_map, Function.Embedding.coeFn_mk, mem_filter, mem_univ, true_and, Fc]
              exact ⟨⟨p.val, hlt⟩, by simpa using (mem_filter.mp hp).2, Fin.ext rfl⟩
            rw [reductionToExtractableBA_send_of_ge hm_pos hm_le π R r p j _ hge]
            rfl
        rw [hlhs, Finset.sum_map]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [Function.Embedding.coeFn_mk]
        have hlhs_j :
            ∑ j : Fin n, optAuthBitCost
              (πE.send r (Fin.castLE hm_le u) (πE.state F adv x r (Fin.castLE hm_le u)) j) =
            ∑ j ∈ (univ : Finset (Fin (committeeSize ε f))).map
              ⟨Fin.castLE hm_le, Fin.castLE_injective hm_le⟩,
              optAuthBitCost
                (πE.send r (Fin.castLE hm_le u) (πE.state F adv x r (Fin.castLE hm_le u)) j) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hjnot => ?_
          have hge : ¬ (j.val < committeeSize ε f) := by
            intro hlt
            apply hjnot
            simp only [mem_map, Function.Embedding.coeFn_mk, mem_univ, true_and]
            exact ⟨⟨j.val, hlt⟩, Fin.ext rfl⟩
          rw [reductionToExtractableBA_state hm_pos hm_le π R F adv x r hrlt.le u,
            reductionToExtractableBA_send_some_lt hm_pos hm_le π hrlt _ j u.isLt, dite_eq_right hge]
          rfl
        rw [hlhs_j, Finset.sum_map]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [Function.Embedding.coeFn_mk]
        rw [reductionToExtractableBA_state hm_pos hm_le π R F adv x r hrlt.le u,
          reductionToExtractableBA_send_some_lt hm_pos hm_le π hrlt _ _ u.isLt,
          dite_eq_left (show (Fin.castLE hm_le v).val < committeeSize ε f from v.isLt)]
        simp only [Fin.val_castLE, Fin.eta]
        cases π.send r u (π.state Fc advc xc r u) v <;> simp
      exact hsum_i.le
    · let p0 : Fin n := ⟨0, lt_of_lt_of_le hm_pos hm_le⟩
      have hroundR :
          ∑ i ∈ univ.filter (fun p : Fin n => p ∉ F), ∑ j : Fin n,
            optAuthBitCost (πE.send R i (πE.state F adv x R i) j) ≤
          ∑ _i ∈ univ.filter (fun p : Fin n => p.val < committeeSize ε f), (1 : ℕ) := by
        calc ∑ i ∈ univ.filter (fun p : Fin n => p ∉ F), ∑ j : Fin n,
              optAuthBitCost (πE.send R i (πE.state F adv x R i) j)
            ≤ ∑ i : Fin n, ∑ j : Fin n,
                optAuthBitCost (πE.send R i (πE.state F adv x R i) j) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = ∑ i ∈ univ.filter (fun p : Fin n => p.val < committeeSize ε f),
                ∑ j : Fin n, optAuthBitCost (πE.send R i (πE.state F adv x R i) j) := by
              symm
              refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
              simp only [mem_filter, mem_univ, true_and] at hi
              exact Finset.sum_eq_zero fun j _ => by
                rw [reductionToExtractableBA_send_of_ge hm_pos hm_le π R R i j _ hi]; rfl
          _ ≤ ∑ _i ∈ univ.filter (fun p : Fin n => p.val < committeeSize ε f), (1 : ℕ) := by
              refine Finset.sum_le_sum fun i hi => ?_
              simp only [mem_filter, mem_univ, true_and] at hi
              have hinner :
                  ∑ j : Fin n, optAuthBitCost (πE.send R i (πE.state F adv x R i) j) =
                  optAuthBitCost (πE.send R i (πE.state F adv x R i) p0) := by
                refine Finset.sum_eq_single p0 ?_ ?_
                · intro j _ hjne
                  cases πE.state F adv x R i with
                  | none =>
                    rw [reductionToExtractableBA_send_none]; rfl
                  | some s =>
                    rw [reductionToExtractableBA_send_some_eq hm_pos hm_le π R i j hi s,
                      ite_eq_right hjne]
                    rfl
                · intro hp0; exact (hp0 (mem_univ p0)).elim
              rw [hinner]
              cases πE.state F adv x R i with
              | none =>
                rw [reductionToExtractableBA_send_none]; exact Nat.zero_le 1
              | some s =>
                rw [reductionToExtractableBA_send_some_eq hm_pos hm_le π R i p0 hi s,
                  ite_eq_left rfl]
                simp
      have hcard_m : (univ.filter (fun p : Fin n => p.val < committeeSize ε f)).card =
          committeeSize ε f := by
        have heq : univ.filter (fun p : Fin n => p.val < committeeSize ε f) =
            (univ : Finset (Fin (committeeSize ε f))).map
              ⟨Fin.castLE hm_le, Fin.castLE_injective hm_le⟩ := by
          ext p
          simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
          constructor
          · intro hp; exact ⟨⟨p.val, hp⟩, Fin.ext rfl⟩
          · rintro ⟨u, rfl⟩; exact u.isLt
        rw [heq, card_map, card_univ, Fintype.card_fin]
      calc ∑ i ∈ univ.filter (fun p : Fin n => p ∉ F), ∑ j : Fin n,
            optAuthBitCost (πE.send R i (πE.state F adv x R i) j)
          ≤ ∑ _i ∈ univ.filter (fun p : Fin n => p.val < committeeSize ε f), (1 : ℕ) := hroundR
        _ = committeeSize ε f := by simp [hcard_m]

end Papers.arxiv_2602_05356
