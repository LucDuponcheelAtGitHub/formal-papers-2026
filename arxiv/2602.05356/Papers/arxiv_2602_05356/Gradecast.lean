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

public import Papers.arxiv_2602_05356.Reductions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Section 3.1 Background (Gradecast, Basic Phase King) and Literal-Consistency Note

This module formalizes:
* **Gradecast** (`Figure 1`, `main.tex:296-346`): Time-slot 1 Agreement,
  Validity⁺, and Knowledge of Agreement for `3f < n`.
* **Basic Phase King** (`main.tex:348-362`): 3-round-per-phase rotating-leader protocol solving
  Byzantine Agreement in `3 (f + 1)` rounds whenever `3f < n`.
* **Literal-Consistency Counterexample** (`prop_extractable_to_ba_literal_counterexample`):
  a compiling witness on `Fin 7` with `f = 2` demonstrating why Proposition 4
  (`main.tex:266-273`) requires the monotonic form of Consistency (`main.tex:259`) rather
  than the literal non-monotone clause (`main.tex:252`).
-/

public section

namespace Papers.arxiv_2602_05356

open Cslib.Distributed.Byzantine Finset

private theorem card_notMem_add {P : Type*} [Fintype P] [DecidableEq P] (F : Finset P) :
    (univ.filter (fun j => j ∉ F)).card + F.card = Fintype.card P := by
  have h1 : univ.filter (fun j => j ∉ F) = univ \ F := by ext j; simp
  rw [h1, card_sdiff_add_card_eq_card (subset_univ F), card_univ]

/-! ### Gradecast (`Figure 1`, `main.tex:296-346`) -/

/-- Local state for the 2-round Gradecast sub-protocol (`Figure 1`, `main.tex:296-322`). -/
@[ext]
structure GradecastState where
  /-- Current value in `{0, 1}`. -/
  val : Bool
  /-- Echo value sent in time-slot 1 (`none` if no value reached threshold `n - f`). -/
  echo : Option Bool
  /-- Output grade in `{0, 1, 2}` (stored as `Fin 3`). -/
  grade : Fin 3

/-- The 2-round Gradecast protocol (`Figure 1`, `main.tex:296-322`) on `P`
parameterized by the fault bound `f`. -/
@[expose] def gradecast {P : Type*} [Fintype P] (f : ℕ) :
    Protocol P GradecastState (Option Bool) where
  init _ b := ⟨b, none, 0⟩
  send r _ st _ :=
    if r = 0 then some st.val
    else if r = 1 then st.echo
    else none
  update r _ st m :=
    let n := Fintype.card P
    if r = 0 then
      let cT := (univ.filter (fun j => m j = some true)).card
      let cF := (univ.filter (fun j => m j = some false)).card
      let echo' := if n - f ≤ cT then some true else if n - f ≤ cF then some false else none
      ⟨st.val, echo', st.grade⟩
    else if r = 1 then
      let cT := (univ.filter (fun j => m j = some true)).card
      let cF := (univ.filter (fun j => m j = some false)).card
      if n - f ≤ cT then ⟨true, st.echo, 2⟩
      else if n - f ≤ cF then ⟨false, st.echo, 2⟩
      else if f + 1 ≤ cT then ⟨true, st.echo, 1⟩
      else if f + 1 ≤ cF then ⟨false, st.echo, 1⟩
      else ⟨st.val, st.echo, 0⟩
    else
      st
  output _ st := st.val

private theorem gradecast_state1_echo {P : Type*} [Fintype P] [DecidableEq P]
    (f : ℕ) (F : Finset P) (adv : ℕ → P → P → Option Bool) (x : P → Bool) (i : P) :
    ((gradecast f).state F adv x 1 i).echo =
      let m : P → Option Bool := fun j => if j ∈ F then adv 0 j i else some (x j)
      if Fintype.card P - f ≤ (univ.filter (fun j => m j = some true)).card then some true
      else if Fintype.card P - f ≤ (univ.filter (fun j => m j = some false)).card then some false
      else none := rfl

private theorem gradecast_state1_val {P : Type*} [Fintype P] [DecidableEq P]
    (f : ℕ) (F : Finset P) (adv : ℕ → P → P → Option Bool) (x : P → Bool) (i : P) :
    ((gradecast f).state F adv x 1 i).val = x i := rfl

private theorem gradecast_state2_eq {P : Type*} [Fintype P] [DecidableEq P]
    (f : ℕ) (F : Finset P) (adv : ℕ → P → P → Option Bool) (x : P → Bool) (i : P) :
    (gradecast f).state F adv x 2 i =
      let m1 : P → Option Bool := fun j =>
        if j ∈ F then adv 1 j i else ((gradecast f).state F adv x 1 j).echo
      let cT := (univ.filter (fun j => m1 j = some true)).card
      let cF := (univ.filter (fun j => m1 j = some false)).card
      if Fintype.card P - f ≤ cT then ⟨true, ((gradecast f).state F adv x 1 i).echo, 2⟩
      else if Fintype.card P - f ≤ cF then ⟨false, ((gradecast f).state F adv x 1 i).echo, 2⟩
      else if f + 1 ≤ cT then ⟨true, ((gradecast f).state F adv x 1 i).echo, 1⟩
      else if f + 1 ≤ cF then ⟨false, ((gradecast f).state F adv x 1 i).echo, 1⟩
      else ⟨x i, ((gradecast f).state F adv x 1 i).echo, 0⟩ := rfl

/-- **Time-slot 1 Agreement** (`main.tex:328`): when `3 * f < n`, no two correct processors echo
distinct values at time-slot 1 of Gradecast. -/
theorem gradecast_timeSlot1_agreement {P : Type*} [Fintype P] [DecidableEq P]
    {f : ℕ} (h3f : 3 * f < Fintype.card P)
    {F : Finset P} (hF : F.card ≤ f) (adv : ℕ → P → P → Option Bool) (x : P → Bool)
    {i j : P} {b b' : Bool}
    (hbi : ((gradecast f).state F adv x 1 i).echo = some b)
    (hbj : ((gradecast f).state F adv x 1 j).echo = some b') :
    b = b' := by
  by_contra hne
  have hcount : ∀ p : P, ∀ v : Bool,
      ((gradecast f).state F adv x 1 p).echo = some v →
      Fintype.card P - f - F.card ≤ (univ.filter (fun q => q ∉ F ∧ x q = v)).card := by
    intro p v hv
    rw [gradecast_state1_echo] at hv
    dsimp only at hv
    set m : P → Option Bool := fun q => if q ∈ F then adv 0 q p else some (x q)
    have hge : Fintype.card P - f ≤ (univ.filter (fun q => m q = some v)).card := by
      by_cases hT : Fintype.card P - f ≤ (univ.filter (fun q => m q = some true)).card
      · rw [ite_eq_left hT] at hv
        have : v = true := (Option.some.inj hv).symm
        subst this; exact hT
      · rw [ite_eq_right hT] at hv
        by_cases hF' : Fintype.card P - f ≤ (univ.filter (fun q => m q = some false)).card
        · rw [ite_eq_left hF'] at hv
          have : v = false := (Option.some.inj hv).symm
          subst this; exact hF'
        · rw [ite_eq_right hF'] at hv; cases hv
    have hsub : univ.filter (fun q => m q = some v) \ F ⊆
        univ.filter (fun q => q ∉ F ∧ x q = v) := by
      intro q hq
      simp only [mem_sdiff, mem_filter, mem_univ, true_and] at hq ⊢
      refine ⟨hq.2, ?_⟩
      simpa [m, hq.2] using hq.1
    have h1 := le_card_sdiff F (univ.filter (fun q => m q = some v))
    have h2 := card_le_card hsub
    omega
  have h1 := hcount i b hbi
  have h2 := hcount j b' hbj
  have hdisj : Disjoint (univ.filter (fun q => q ∉ F ∧ x q = b))
      (univ.filter (fun q => q ∉ F ∧ x q = b')) := by
    rw [Finset.disjoint_filter]
    intro q _ hq1 hq2
    exact hne (hq1.2.symm.trans hq2.2)
  have hle : (univ.filter (fun q => q ∉ F ∧ x q = b)).card +
      (univ.filter (fun q => q ∉ F ∧ x q = b')).card ≤ Fintype.card P - F.card := by
    rw [← card_union_of_disjoint hdisj]
    have hsub : univ.filter (fun q => q ∉ F ∧ x q = b) ∪
        univ.filter (fun q => q ∉ F ∧ x q = b') ⊆ univ.filter (fun q => q ∉ F) := by
      intro q hq
      simp only [mem_union, mem_filter, mem_univ, true_and] at hq ⊢
      rcases hq with h | h <;> exact h.1
    have hcard_corr := card_notMem_add F
    have := card_le_card hsub
    omega
  omega

/-- **Validity⁺** (`main.tex:336`): when `3 * f < n`, if all correct processors have the same input
`v`, then all correct processors output `v` with grade `2` at time-slot 2 of Gradecast. -/
theorem gradecast_validity_plus {P : Type*} [Fintype P] [DecidableEq P]
    {f : ℕ} (h3f : 3 * f < Fintype.card P)
    {F : Finset P} (hF : F.card ≤ f) (adv : ℕ → P → P → Option Bool) (x : P → Bool)
    (v : Bool) (hv : ∀ q ∉ F, x q = v) (i : P) :
    ((gradecast f).state F adv x 2 i).val = v ∧ ((gradecast f).state F adv x 2 i).grade = 2 := by
  have hcard_corr := card_notMem_add F
  have hecho : ∀ q ∉ F, ((gradecast f).state F adv x 1 q).echo = some v := by
    intro q _
    rw [gradecast_state1_echo]
    dsimp only
    let m : P → Option Bool := fun u => if u ∈ F then adv 0 u q else some (x u)
    have hge : Fintype.card P - f ≤ (univ.filter (fun u => m u = some v)).card := by
      have hsub : univ.filter (fun u => u ∉ F) ⊆ univ.filter (fun u => m u = some v) := by
        intro u hu
        simp only [mem_filter, mem_univ, true_and] at hu ⊢
        simp [m, hu, hv u hu]
      have := card_le_card hsub
      omega
    have hlt_opp : (univ.filter (fun u => m u = some (!v))).card < Fintype.card P - f := by
      have hsub : univ.filter (fun u => m u = some (!v)) ⊆ F := by
        intro u hu
        simp only [mem_filter, mem_univ, true_and] at hu
        by_contra huF
        simp only [m, huF, ↓reduceIte, Option.some.injEq] at hu
        rw [hv u huF] at hu
        cases v <;> simp at hu
      have := card_le_card hsub
      omega
    cases v
    · have hnot : ¬ (Fintype.card P - f ≤ (univ.filter (fun u => m u = some true)).card) := by
        simpa using hlt_opp.not_ge
      simp [m, hnot, hge]
    · simp [m, hge]
  let m1 : P → Option Bool := fun u =>
    if u ∈ F then adv 1 u i else ((gradecast f).state F adv x 1 u).echo
  have hge1 : Fintype.card P - f ≤ (univ.filter (fun u => m1 u = some v)).card := by
    have hsub : univ.filter (fun u => u ∉ F) ⊆ univ.filter (fun u => m1 u = some v) := by
      intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      simp [m1, hu, hecho u hu]
    have := card_le_card hsub
    omega
  have hlt1 : (univ.filter (fun u => m1 u = some (!v))).card < Fintype.card P - f := by
    have hsub : univ.filter (fun u => m1 u = some (!v)) ⊆ F := by
      intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu
      by_contra huF
      simp only [m1, huF, ↓reduceIte] at hu
      rw [hecho u huF] at hu
      cases v <;> simp at hu
    have := card_le_card hsub
    omega
  rw [gradecast_state2_eq]
  dsimp only
  cases v
  · have hnot : ¬ (Fintype.card P - f ≤ (univ.filter (fun u => m1 u = some true)).card) := by
      simpa using hlt1.not_ge
    simp [m1, hnot, hge1]
  · simp [m1, hge1]

/-- **Knowledge of Agreement** (`main.tex:341`): when `3 * f < n`, if any correct processor outputs
`b` with grade `2` in Gradecast, then every correct processor outputs `b`. -/
theorem gradecast_knowledge_of_agreement {P : Type*} [Fintype P] [DecidableEq P]
    {f : ℕ} (h3f : 3 * f < Fintype.card P)
    {F : Finset P} (hF : F.card ≤ f) (adv : ℕ → P → P → Option Bool) (x : P → Bool)
    {i j : P} {b : Bool}
    (hval : ((gradecast f).state F adv x 2 i).val = b)
    (hgrade : ((gradecast f).state F adv x 2 i).grade = 2) :
    ((gradecast f).state F adv x 2 j).val = b := by
  let m1 : P → P → Option Bool := fun p u =>
    if u ∈ F then adv 1 u p else ((gradecast f).state F adv x 1 u).echo
  have hi_ge : Fintype.card P - f ≤ (univ.filter (fun u => m1 i u = some b)).card := by
    rw [gradecast_state2_eq] at hval hgrade
    dsimp only at hval hgrade
    by_cases hT : Fintype.card P - f ≤ (univ.filter (fun u => m1 i u = some true)).card
    · rw [ite_eq_left hT] at hval
      dsimp only at hval; subst hval; exact hT
    · rw [ite_eq_right hT] at hval hgrade
      by_cases hF' : Fintype.card P - f ≤ (univ.filter (fun u => m1 i u = some false)).card
      · rw [ite_eq_left hF'] at hval
        dsimp only at hval; subst hval; exact hF'
      · rw [ite_eq_right hF'] at hgrade
        split_ifs at hgrade <;> simp at hgrade
  have hcorr_echo_b : Fintype.card P - 2 * f ≤
      (univ.filter (fun u => u ∉ F ∧ ((gradecast f).state F adv x 1 u).echo = some b)).card := by
    have hsub : univ.filter (fun u => m1 i u = some b) \ F ⊆
        univ.filter (fun u => u ∉ F ∧ ((gradecast f).state F adv x 1 u).echo = some b) := by
      intro u hu
      simp only [mem_sdiff, mem_filter, mem_univ, true_and] at hu ⊢
      exact ⟨hu.2, by simpa [m1, hu.2] using hu.1⟩
    have h1 := le_card_sdiff F (univ.filter (fun u => m1 i u = some b))
    have h2 := card_le_card hsub
    omega
  have hj_ge_f1 : f + 1 ≤ (univ.filter (fun u => m1 j u = some b)).card := by
    have hsub : univ.filter (fun u => u ∉ F ∧ ((gradecast f).state F adv x 1 u).echo = some b) ⊆
        univ.filter (fun u => m1 j u = some b) := by
      intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      simp [m1, hu.1, hu.2]
    have := card_le_card hsub
    omega
  have hj_opp_lt : (univ.filter (fun u => m1 j u = some (!b))).card ≤ f := by
    have hsub : univ.filter (fun u => m1 j u = some (!b)) ⊆ F := by
      intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu
      by_contra huF
      simp only [m1, huF, ↓reduceIte] at hu
      have hne_set : (univ.filter (fun w =>
          w ∉ F ∧ ((gradecast f).state F adv x 1 w).echo = some b)).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨w, hw⟩ := hne_set
      simp only [mem_filter, mem_univ, true_and] at hw
      have heq := gradecast_timeSlot1_agreement h3f hF adv x hw.2 hu
      cases b <;> simp at heq
    exact (card_le_card hsub).trans hF
  rw [gradecast_state2_eq]
  dsimp only
  cases b
  · have hnotT_hi : ¬ (Fintype.card P - f ≤ (univ.filter (fun u => m1 j u = some true)).card) := by
      simp only [Bool.not_false] at hj_opp_lt; omega
    have hnotT_lo : ¬ (f + 1 ≤ (univ.filter (fun u => m1 j u = some true)).card) := by
      simp only [Bool.not_false] at hj_opp_lt; omega
    rw [ite_eq_right hnotT_hi]
    by_cases hFhi : Fintype.card P - f ≤ (univ.filter (fun u => m1 j u = some false)).card
    · rw [ite_eq_left hFhi]
    · rw [ite_eq_right hFhi, ite_eq_right hnotT_lo, ite_eq_left hj_ge_f1]
  · by_cases hThi : Fintype.card P - f ≤ (univ.filter (fun u => m1 j u = some true)).card
    · rw [ite_eq_left hThi]
    · have hnotF_hi :
          ¬ (Fintype.card P - f ≤ (univ.filter (fun u => m1 j u = some false)).card) := by
        simp only [Bool.not_true] at hj_opp_lt; omega
      rw [ite_eq_right hThi, ite_eq_right hnotF_hi, ite_eq_left hj_ge_f1]

/-! ### Basic Phase King (`main.tex:348-362`) -/

/-- 3-round-per-phase Basic Phase King (`main.tex:348-362`) with `f + 1` distinct leaders
`leaders : Fin (f + 1) ↪ P`: each phase runs 2-round Gradecast followed by 1 leader tie-break
round. -/
@[expose] def basicPhaseKing {P : Type*} [Fintype P] [DecidableEq P]
    (f : ℕ) (leaders : Fin (f + 1) ↪ P) :
    Protocol P GradecastState (Option Bool) where
  init _ b := ⟨b, none, 0⟩
  send r i st _ :=
    let step := r % 3
    let phase := r / 3
    if hph : phase < f + 1 then
      if step = 0 then some st.val
      else if step = 1 then st.echo
      else if i = leaders ⟨phase, hph⟩ then some st.val else none
    else none
  update r _ st m :=
    let step := r % 3
    let phase := r / 3
    if hph : phase < f + 1 then
      if step = 0 then (gradecast f).update 0 (leaders ⟨phase, hph⟩) st m
      else if step = 1 then (gradecast f).update 1 (leaders ⟨phase, hph⟩) st m
      else
        if st.grade = 2 then ⟨st.val, none, 0⟩
        else ⟨(m (leaders ⟨phase, hph⟩)).getD st.val, none, 0⟩
    else st
  output _ st := st.val

private theorem basicPhaseKing_send_step0 {P : Type*} [Fintype P] [DecidableEq P]
    (f : ℕ) (leaders : Fin (f + 1) ↪ P) {k : ℕ} (hk : k < f + 1)
    (i j : P) (st : GradecastState) :
    (basicPhaseKing f leaders).send (3 * k) i st j = some st.val := by
  change (if hph : (3 * k) / 3 < f + 1 then _ else none) = _
  have hdiv : (3 * k) / 3 = k := by omega
  have hmod : (3 * k) % 3 = 0 := by omega
  rw [dite_eq_left (by omega : (3 * k) / 3 < f + 1), ite_eq_left hmod]

private theorem basicPhaseKing_send_step1 {P : Type*} [Fintype P] [DecidableEq P]
    (f : ℕ) (leaders : Fin (f + 1) ↪ P) {k : ℕ} (hk : k < f + 1)
    (i j : P) (st : GradecastState) :
    (basicPhaseKing f leaders).send (3 * k + 1) i st j = st.echo := by
  change (if hph : (3 * k + 1) / 3 < f + 1 then _ else none) = _
  rw [dite_eq_left (by omega : (3 * k + 1) / 3 < f + 1),
    ite_eq_right (by omega : ¬ (3 * k + 1) % 3 = 0),
    ite_eq_left (by omega : (3 * k + 1) % 3 = 1)]

private theorem basicPhaseKing_send_step2 {P : Type*} [Fintype P] [DecidableEq P]
    (f : ℕ) (leaders : Fin (f + 1) ↪ P) {k : ℕ} (hk : k < f + 1)
    (i j : P) (st : GradecastState) :
    (basicPhaseKing f leaders).send (3 * k + 2) i st j =
      if i = leaders ⟨k, hk⟩ then some st.val else none := by
  change (if hph : (3 * k + 2) / 3 < f + 1 then _ else none) = _
  have hdiv : (3 * k + 2) / 3 = k := by omega
  have hlt : (3 * k + 2) / 3 < f + 1 := by omega
  rw [dite_eq_left hlt,
    ite_eq_right (by omega : ¬ (3 * k + 2) % 3 = 0),
    ite_eq_right (by omega : ¬ (3 * k + 2) % 3 = 1)]
  have hfin : (⟨(3 * k + 2) / 3, hlt⟩ : Fin (f + 1)) = ⟨k, hk⟩ := Fin.ext hdiv
  rw [hfin]

private theorem basicPhaseKing_update_step0 {P : Type*} [Fintype P] [DecidableEq P]
    (f : ℕ) (leaders : Fin (f + 1) ↪ P) {k : ℕ} (hk : k < f + 1)
    (i : P) (st : GradecastState) (m : P → Option Bool) :
    (basicPhaseKing f leaders).update (3 * k) i st m = (gradecast f).update 0 i st m := by
  change (if hph : (3 * k) / 3 < f + 1 then _ else st) = _
  rw [dite_eq_left (by omega : (3 * k) / 3 < f + 1),
    ite_eq_left (by omega : (3 * k) % 3 = 0)]
  rfl

private theorem basicPhaseKing_update_step1 {P : Type*} [Fintype P] [DecidableEq P]
    (f : ℕ) (leaders : Fin (f + 1) ↪ P) {k : ℕ} (hk : k < f + 1)
    (i : P) (st : GradecastState) (m : P → Option Bool) :
    (basicPhaseKing f leaders).update (3 * k + 1) i st m = (gradecast f).update 1 i st m := by
  change (if hph : (3 * k + 1) / 3 < f + 1 then _ else st) = _
  rw [dite_eq_left (by omega : (3 * k + 1) / 3 < f + 1),
    ite_eq_right (by omega : ¬ (3 * k + 1) % 3 = 0),
    ite_eq_left (by omega : (3 * k + 1) % 3 = 1)]
  rfl

private theorem basicPhaseKing_update_step2 {P : Type*} [Fintype P] [DecidableEq P]
    (f : ℕ) (leaders : Fin (f + 1) ↪ P) {k : ℕ} (hk : k < f + 1)
    (i : P) (st : GradecastState) (m : P → Option Bool) :
    (basicPhaseKing f leaders).update (3 * k + 2) i st m =
      if st.grade = 2 then ⟨st.val, none, 0⟩
      else ⟨(m (leaders ⟨k, hk⟩)).getD st.val, none, 0⟩ := by
  change (if hph : (3 * k + 2) / 3 < f + 1 then _ else st) = _
  have hdiv : (3 * k + 2) / 3 = k := by omega
  have hlt : (3 * k + 2) / 3 < f + 1 := by omega
  rw [dite_eq_left hlt,
    ite_eq_right (by omega : ¬ (3 * k + 2) % 3 = 0),
    ite_eq_right (by omega : ¬ (3 * k + 2) % 3 = 1)]
  have hfin : (⟨(3 * k + 2) / 3, hlt⟩ : Fin (f + 1)) = ⟨k, hk⟩ := Fin.ext hdiv
  rw [hfin]

/-- Basic Phase King solves Byzantine Agreement in `3 * (f + 1)` rounds whenever `3 * f < n`
(`main.tex:359-362`). -/
theorem basicPhaseKing_solvesByzantineAgreement {P : Type*} [Fintype P] [DecidableEq P]
    {f : ℕ} (h3f : 3 * f < Fintype.card P) (leaders : Fin (f + 1) ↪ P) :
    (basicPhaseKing f leaders).SolvesByzantineAgreement f (3 * (f + 1)) := by
  have hphase_gradecast : ∀ (F : Finset P) (adv : ℕ → P → P → Option Bool) (x : P → Bool)
      (k : ℕ) (hk : k < f + 1),
      let xk : P → Bool := fun p => ((basicPhaseKing f leaders).state F adv x (3 * k) p).val
      let advk : ℕ → P → P → Option Bool := fun r j i => adv (3 * k + r) j i
      (∀ p : P, ((basicPhaseKing f leaders).state F adv x (3 * k + 1) p).echo =
          ((gradecast f).state F advk xk 1 p).echo ∧
        ((basicPhaseKing f leaders).state F adv x (3 * k + 1) p).val = xk p) ∧
      (∀ p : P, ((basicPhaseKing f leaders).state F adv x (3 * k + 2) p).val =
          ((gradecast f).state F advk xk 2 p).val ∧
        ((basicPhaseKing f leaders).state F adv x (3 * k + 2) p).grade =
          ((gradecast f).state F advk xk 2 p).grade) := by
    intro F adv x k hk xk advk
    have h1 : ∀ p : P, ((basicPhaseKing f leaders).state F adv x (3 * k + 1) p).echo =
        ((gradecast f).state F advk xk 1 p).echo ∧
      ((basicPhaseKing f leaders).state F adv x (3 * k + 1) p).val = xk p := by
      intro p
      rw [Protocol.state, basicPhaseKing_update_step0 f leaders hk]
      have hm0 :
          (fun j => if j ∈ F then adv (3 * k) j p
            else (basicPhaseKing f leaders).send (3 * k) j
              ((basicPhaseKing f leaders).state F adv x (3 * k) j) p) =
          (fun j => if j ∈ F then advk 0 j p else some (xk j)) := by
        funext j
        split_ifs with hj
        · rfl
        · rw [basicPhaseKing_send_step0 f leaders hk]
      rw [hm0]
      constructor
      · rw [gradecast_state1_echo]; rfl
      · rfl
    refine ⟨h1, fun p => ?_⟩
    rw [Protocol.state, basicPhaseKing_update_step1 f leaders hk]
    have hm1 :
        (fun j => if j ∈ F then adv (3 * k + 1) j p
          else (basicPhaseKing f leaders).send (3 * k + 1) j
            ((basicPhaseKing f leaders).state F adv x (3 * k + 1) j) p) =
        (fun j => if j ∈ F then advk 1 j p else ((gradecast f).state F advk xk 1 j).echo) := by
      funext j
      split_ifs with hj
      · rfl
      · rw [basicPhaseKing_send_step1 f leaders hk, (h1 j).1]
    rw [hm1, gradecast_state2_eq]
    have hval1 := (h1 p).2
    have heq2 : ∀ st : GradecastState, st.val = xk p → ∀ m : P → Option Bool,
        ((gradecast f).update 1 p st m).val =
          (if Fintype.card P - f ≤ (univ.filter (fun j => m j = some true)).card then true
           else if Fintype.card P - f ≤ (univ.filter (fun j => m j = some false)).card then false
           else if f + 1 ≤ (univ.filter (fun j => m j = some true)).card then true
           else if f + 1 ≤ (univ.filter (fun j => m j = some false)).card then false
           else xk p) ∧
        ((gradecast f).update 1 p st m).grade =
          (if Fintype.card P - f ≤ (univ.filter (fun j => m j = some true)).card then (2 : Fin 3)
           else if Fintype.card P - f ≤ (univ.filter (fun j => m j = some false)).card then 2
           else if f + 1 ≤ (univ.filter (fun j => m j = some true)).card then 1
           else if f + 1 ≤ (univ.filter (fun j => m j = some false)).card then 1
           else 0) := by
      intro st hst m
      dsimp only [gradecast]
      simp only [Nat.one_ne_zero, ↓reduceIte]
      split_ifs <;> simp [hst]
    have hres := heq2 _ hval1
      (fun j => if j ∈ F then advk 1 j p else ((gradecast f).state F advk xk 1 j).echo)
    dsimp only
    rw [hres.1, hres.2]
    split_ifs <;> exact ⟨rfl, rfl⟩
  have hpersist : ∀ (F : Finset P), F.card ≤ f →
      ∀ (adv : ℕ → P → P → Option Bool) (x : P → Bool) (k : ℕ) (hk : k < f + 1) (v : Bool),
        (∀ p ∉ F, ((basicPhaseKing f leaders).state F adv x (3 * k) p).val = v) →
        ∀ p ∉ F, ((basicPhaseKing f leaders).state F adv x (3 * (k + 1)) p).val = v := by
    intro F hF adv x k hk v huniv p _
    have hpg := (hphase_gradecast F adv x k hk).2 p
    have hvplus := gradecast_validity_plus h3f hF
      (fun r j i => adv (3 * k + r) j i)
      (fun q => ((basicPhaseKing f leaders).state F adv x (3 * k) q).val) v huniv p
    have hval2 : ((basicPhaseKing f leaders).state F adv x (3 * k + 2) p).val = v :=
      hpg.1.trans hvplus.1
    have hgrade2 : ((basicPhaseKing f leaders).state F adv x (3 * k + 2) p).grade = 2 :=
      hpg.2.trans hvplus.2
    change ((basicPhaseKing f leaders).state F adv x (3 * k + 2 + 1) p).val = v
    rw [Protocol.state, basicPhaseKing_update_step2 f leaders hk, ite_eq_left hgrade2]
    exact hval2
  have hconverge : ∀ (F : Finset P), F.card ≤ f →
      ∀ (adv : ℕ → P → P → Option Bool) (x : P → Bool) (k : ℕ) (hk : k < f + 1),
        leaders ⟨k, hk⟩ ∉ F →
        ∃ v : Bool, ∀ p ∉ F,
          ((basicPhaseKing f leaders).state F adv x (3 * (k + 1)) p).val = v := by
    intro F hF adv x k hk hlead
    let v := ((basicPhaseKing f leaders).state F adv x (3 * k + 2) (leaders ⟨k, hk⟩)).val
    refine ⟨v, fun p _ => ?_⟩
    change ((basicPhaseKing f leaders).state F adv x (3 * k + 2 + 1) p).val = v
    rw [Protocol.state, basicPhaseKing_update_step2 f leaders hk]
    by_cases hgr : ((basicPhaseKing f leaders).state F adv x (3 * k + 2) p).grade = 2
    · rw [ite_eq_left hgr]
      have hpg_p := (hphase_gradecast F adv x k hk).2 p
      have hpg_l := (hphase_gradecast F adv x k hk).2 (leaders ⟨k, hk⟩)
      have hka := gradecast_knowledge_of_agreement h3f hF
        (fun r j i => adv (3 * k + r) j i)
        (fun q => ((basicPhaseKing f leaders).state F adv x (3 * k) q).val)
        (j := leaders ⟨k, hk⟩) rfl (hpg_p.2.symm.trans hgr)
      exact hpg_p.1.trans (hka.symm.trans hpg_l.1.symm)
    · rw [ite_eq_right hgr, ite_eq_right hlead, basicPhaseKing_send_step2 f leaders hk,
        ite_eq_left rfl]
      rfl
  have hpersist_ge : ∀ (F : Finset P), F.card ≤ f →
      ∀ (adv : ℕ → P → P → Option Bool) (x : P → Bool) (k m : ℕ),
        k ≤ m → m ≤ f + 1 → ∀ (v : Bool),
        (∀ p ∉ F, ((basicPhaseKing f leaders).state F adv x (3 * k) p).val = v) →
        ∀ p ∉ F, ((basicPhaseKing f leaders).state F adv x (3 * m) p).val = v := by
    intro F hF adv x k m hkm hm v hv
    induction m with
    | zero =>
      have hk0 : k = 0 := Nat.le_zero.mp hkm
      subst hk0; exact hv
    | succ m ih =>
      rcases Nat.le_succ_iff.mp hkm with hle | rfl
      · exact hpersist F hF adv x m (Nat.lt_of_succ_le hm) v
          (ih hle (Nat.le_of_succ_le hm))
      · exact hv
  refine ⟨?_, ?_⟩
  · intro F hF adv x i hi j hj
    have hex_lead : ∃ k : Fin (f + 1), leaders k ∉ F := by
      by_contra hall
      push Not at hall
      have hsub : (univ : Finset (Fin (f + 1))).map leaders ⊆ F := by
        intro p hp
        simp only [mem_map, mem_univ, true_and] at hp
        rcases hp with ⟨k, rfl⟩
        exact hall k
      have hcard := card_le_card hsub
      rw [card_map, card_univ, Fintype.card_fin] at hcard
      omega
    obtain ⟨⟨k, hk⟩, hlead⟩ := hex_lead
    obtain ⟨v, hv⟩ := hconverge F hF adv x k hk hlead
    have hfinal := hpersist_ge F hF adv x (k + 1) (f + 1) (Nat.succ_le_of_lt hk) le_rfl v hv
    change ((basicPhaseKing f leaders).state F adv x (3 * (f + 1)) i).val =
      ((basicPhaseKing f leaders).state F adv x (3 * (f + 1)) j).val
    rw [hfinal i hi, hfinal j hj]
  · intro F hF adv x v hv i hi
    have hinit : ∀ p ∉ F, ((basicPhaseKing f leaders).state F adv x (3 * 0) p).val = v :=
      fun p hp => hv p hp
    have hfinal := hpersist_ge F hF adv x 0 (f + 1) (Nat.zero_le _) le_rfl v hinit
    exact hfinal i hi

/-! ### Counterexample: literal non-monotone Consistency (`main.tex:252`) fails Proposition 4 -/

/-- The literal non-monotone Consistency wording of `main.tex:252` (`∀ M ⊆ M_a, F M ⪯ F M_a`),
without the monotonicity condition (`M₁ ⊆ M₂ ⊆ M_a → F M₁ ⪯ F M₂`) from `main.tex:259`.
Includes all four literal requirements of `main.tex:252-263`: Consistency, Termination on `M_c`,
Validity on `M_c`, and finite termination at `tStar` (`M_c[t*]`). -/
structure SolvesExtractableBALiteral {P S : Type*} [DecidableEq P]
    (π : Protocol P S (Option (AuthMsg P))) (extract : Set (AuthMsg P) → Option Bool)
    (f tStar : ℕ) : Prop where
  /-- Correct processors obey signature unforgeability. -/
  wellSigned : WellSigned π
  /-- Literal non-monotone consistency (`main.tex:252`): only relates `M` directly to `M_a`. -/
  literal_consistency : ∀ (F : Finset P), F.card ≤ f →
    ∀ (adv : ℕ → P → P → Option (AuthMsg P)) (x : P → Bool),
      AdvUnforgeable π F adv x →
      ∀ M : Set (AuthMsg P), M ⊆ allExecutionMessages π F adv x →
        OptionPrefix (extract M) (extract (allExecutionMessages π F adv x))
  /-- Termination on `M_c` (`main.tex:254`). -/
  termination_all : ∀ (F : Finset P), F.card ≤ f →
    ∀ (adv : ℕ → P → P → Option (AuthMsg P)) (x : P → Bool),
      AdvUnforgeable π F adv x →
      ∃ b : Bool, extract (allCorrectMessages π F adv x) = some b
  /-- Validity on `M_c` (`main.tex:256`). -/
  validity_all : ∀ (F : Finset P), F.card ≤ f →
    ∀ (adv : ℕ → P → P → Option (AuthMsg P)) (x : P → Bool),
      AdvUnforgeable π F adv x →
      ∀ v : Bool, (∀ p ∉ F, x p = v) →
        extract (allCorrectMessages π F adv x) = some v
  /-- Finite termination at time-slot `tStar` (`main.tex:263`). -/
  termination : ∀ (F : Finset P), F.card ≤ f →
    ∀ (adv : ℕ → P → P → Option (AuthMsg P)) (x : P → Bool),
      AdvUnforgeable π F adv x →
      ∃ b : Bool, extract (correctMessagesBy π F adv x tStar) = some b
  /-- Validity at `tStar`. -/
  validity : ∀ (F : Finset P), F.card ≤ f →
    ∀ (adv : ℕ → P → P → Option (AuthMsg P)) (x : P → Bool),
      AdvUnforgeable π F adv x →
      ∀ v : Bool, (∀ p ∉ F, x p = v) →
        extract (correctMessagesBy π F adv x tStar) = some v

/-- Nested alternating signature chain of depth `d` on a fixed 2-bit marker payload between two
processors `a, b` (cannot be emitted before round `d - 1` under unforgeability). -/
private def altChain {P : Type*} (a b : P) : ℕ → AuthMsg P
  | 0 => .raw [false, false]
  | d + 1 => .signed (if d % 2 = 0 then a else b) (altChain a b d)

private theorem altChain_succ {P : Type*} (a b : P) (d : ℕ) :
    altChain a b (d + 1) = .signed (if d % 2 = 0 then a else b) (altChain a b d) := rfl

private theorem altChain_signedSubmsgs_succ {P : Type*} (a b : P) (d : ℕ) :
    (altChain a b (d + 1)).signedSubmsgs =
      (if d % 2 = 0 then a else b, altChain a b d) :: (altChain a b d).signedSubmsgs := by
  rw [altChain_succ, AuthMsg.signedSubmsgs_signed]

private theorem signedSubmsgs_trans {P : Type*} :
    ∀ (m : AuthMsg P) {k : P} {body : AuthMsg P},
      (k, body) ∈ m.signedSubmsgs →
      ∀ p ∈ body.signedSubmsgs, p ∈ m.signedSubmsgs
  | .raw _, _, _, h, _, _ => by simp at h
  | .signed _ inner, _, _, h, p, hp => by
      simp only [AuthMsg.signedSubmsgs_signed, List.mem_cons, Prod.mk.injEq] at h ⊢
      rcases h with ⟨_, rfl⟩ | hrec
      · exact Or.inr hp
      · exact Or.inr (signedSubmsgs_trans inner hrec p hp)
  | .bundle ms, _, _, h, p, hp => by
      simp only [AuthMsg.signedSubmsgs_bundle, List.mem_flatMap] at h ⊢
      rcases h with ⟨m', hm', hmem⟩
      exact ⟨m', hm', signedSubmsgs_trans m' hmem p hp⟩

private theorem altChain_min_round {P S : Type*} [DecidableEq P]
    {π : Protocol P S (Option (AuthMsg P))} {F : Finset P}
    {adv : ℕ → P → P → Option (AuthMsg P)} {x : P → Bool}
    (hall : AuthAllowable π F adv x) {a b : P} (hab : a ≠ b) :
    ∀ d : ℕ, ∀ (r : ℕ) (j i : P),
      (if d % 2 = 0 then a else b, altChain a b d) ∈
        optSignedSubmsgs (sentAt π F adv x r j i) →
      d ≤ r := by
  intro d
  induction d with
  | zero => intro _ _ _ _; exact Nat.zero_le _
  | succ d ih =>
    intro r j i hmem
    obtain ⟨r₀, hr₀, dst, horig⟩ := hall.exists_origin_of_mem_signedSubmsgs r j i _ _ hmem
    have hinner : (if d % 2 = 0 then a else b, altChain a b d) ∈
        optSignedSubmsgs (sentAt π F adv x r₀ (if (d + 1) % 2 = 0 then a else b) dst) := by
      generalize hopt : sentAt π F adv x r₀ (if (d + 1) % 2 = 0 then a else b) dst = opt at horig ⊢
      cases opt with
      | none => simp at horig
      | some m =>
        exact signedSubmsgs_trans m horig _ (by simp [altChain])
    have hne : (if d % 2 = 0 then a else b) ≠ (if (d + 1) % 2 = 0 then a else b) := by
      by_cases hpar : d % 2 = 0
      · have hpar' : (d + 1) % 2 ≠ 0 := by omega
        simpa [hpar, hpar'] using hab
      · have hpar' : (d + 1) % 2 = 0 := by omega
        simpa [hpar, hpar'] using hab.symm
    obtain ⟨r', hr', s, hs'⟩ := hall r₀ _ dst _ _ hinner hne
    have hle := ih r' s _ hs'
    omega

/-- Any protocol solving full Byzantine Agreement against `f < n` faults in `R` rounds
automatically solves `ε`-BA when `0 < ε` and `n * ε ≤ 1`. -/
theorem solvesEpsilonBA_of_solvesByzantineAgreement {P S M : Type*} [Fintype P] [DecidableEq P]
    {π : Protocol P S M} {ε : ℝ} {f R : ℕ}
    (hε0 : 0 < ε) (hnε : (Fintype.card P : ℝ) * ε ≤ 1) (hfn : f < Fintype.card P)
    (hπ : π.SolvesByzantineAgreement f R) :
    SolvesEpsilonBA π ε f R := by
  refine ⟨fun F hF adv x => ?_⟩
  have hcorr : ∃ p : P, p ∉ F := by
    by_contra hall
    push Not at hall
    have huniv : F = univ := by ext p; simp [hall p]
    have hcard : F.card = Fintype.card P := by rw [huniv, card_univ]
    omega
  obtain ⟨p₀, hp₀⟩ := hcorr
  refine ⟨π.decision F adv x R p₀, ∅, by simp, ?_, ?_, ?_⟩
  · simp only [card_empty, Nat.cast_zero]
    have hn : (0 : ℝ) < Fintype.card P := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le f) hfn)
    positivity
  · intro p hp _
    exact hπ.agreement F hF adv x p hp p₀ hp₀
  · intro b hb
    have hall : ∀ p ∉ F, x p = b := by
      by_contra hnot
      push Not at hnot
      obtain ⟨q, hqF, hqb⟩ := hnot
      have hpos : (1 : ℝ) ≤ ((univ.filter (fun p => p ∉ F ∧ x p ≠ b)).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨q, by simp [hqF, hqb]⟩
      linarith
    exact hπ.validity F hF adv x b hall p₀ hp₀

private def basicPhaseKingBits {P : Type*} [Fintype P] [DecidableEq P]
    (f : ℕ) (leaders : Fin (f + 1) ↪ P) :
    Protocol P GradecastState (Option (List Bool)) where
  init := (basicPhaseKing f leaders).init
  send r i st j := ((basicPhaseKing f leaders).send r i st j).map (fun b => [b])
  update r i st m := (basicPhaseKing f leaders).update r i st
    (fun j => match m j with | some [b] => some b | _ => none)
  output := (basicPhaseKing f leaders).output

private theorem basicPhaseKingBits_solvesBA {P : Type*} [Fintype P] [DecidableEq P]
    {f : ℕ} (h3f : 3 * f < Fintype.card P) (leaders : Fin (f + 1) ↪ P) :
    (basicPhaseKingBits f leaders).SolvesByzantineAgreement f (3 * (f + 1)) := by
  have hbase := basicPhaseKing_solvesByzantineAgreement h3f leaders
  have hst : ∀ (F : Finset P) (adv : ℕ → P → P → Option (List Bool)) (x : P → Bool) (r : ℕ)
      (i : P),
      (basicPhaseKingBits f leaders).state F adv x r i =
        (basicPhaseKing f leaders).state F
          (fun r' j u => match adv r' j u with | some [b] => some b | _ => none) x r i := by
    intro F adv x r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro i
      change (basicPhaseKing f leaders).update r i
        ((basicPhaseKingBits f leaders).state F adv x r i)
        (fun j => match (if j ∈ F then adv r j i
          else ((basicPhaseKing f leaders).send r j
            ((basicPhaseKingBits f leaders).state F adv x r j) i).map (fun b => [b])) with
          | some [b] => some b | _ => none) =
        (basicPhaseKing f leaders).update r i
          ((basicPhaseKing f leaders).state F _ x r i)
          (fun j => if j ∈ F then (match adv r j i with | some [b] => some b | _ => none)
            else (basicPhaseKing f leaders).send r j
              ((basicPhaseKing f leaders).state F _ x r j) i)
      rw [ih i]
      congr 1
      funext j
      split_ifs with hj
      · rfl
      · rw [ih j]
        cases (basicPhaseKing f leaders).send r j _ i <;> rfl
  refine ⟨?_, ?_⟩
  · intro F hF adv x i hi j hj
    change (basicPhaseKing f leaders).output i
        ((basicPhaseKingBits f leaders).state F adv x (3 * (f + 1)) i) =
      (basicPhaseKing f leaders).output j
        ((basicPhaseKingBits f leaders).state F adv x (3 * (f + 1)) j)
    rw [hst, hst]
    exact hbase.agreement F hF _ x i hi j hj
  · intro F hF adv x v hv i hi
    change (basicPhaseKing f leaders).output i
        ((basicPhaseKingBits f leaders).state F adv x (3 * (f + 1)) i) = v
    rw [hst]
    exact hbase.validity F hF _ x v hv i hi

private def ceLeaders : Fin 3 ↪ Fin 7 :=
  ⟨fun k => ⟨k.val, by omega⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩

private def ceTagMsg (p : Fin 7) : AuthMsg (Fin 7) :=
  .signed p (.raw [true, true, true])

/-- Ten-round authenticated protocol on `Fin 7` that runs `basicPhaseKingBits 2` for rounds
`0..8`, sends signed committee outputs to `0` at round `9`, sends signed tag messages `ceTagMsg i`
to `0` at round `10` (`tStar`), and is silent for `r ≥ 11`. -/
private def ceProto : Protocol (Fin 7) GradecastState (Option (AuthMsg (Fin 7))) where
  init := (basicPhaseKingBits 2 ceLeaders).init
  send r i st j :=
    if r < 9 then ((basicPhaseKingBits 2 ceLeaders).send r i st j).map AuthMsg.raw
    else if r = 9 then
      if j = 0 then some (.signed i (.raw [(basicPhaseKingBits 2 ceLeaders).output i st]))
      else none
    else if r = 10 then
      if j = 0 then some (ceTagMsg i) else none
    else none
  update r i st m :=
    if r < 9 then (basicPhaseKingBits 2 ceLeaders).update r i st (fun j => unwrapRaw (m j))
    else st
  output _ _ := false

private theorem ceProto_state_le9 (F : Finset (Fin 7))
    (adv : ℕ → Fin 7 → Fin 7 → Option (AuthMsg (Fin 7))) (x : Fin 7 → Bool) :
    ∀ r ≤ 9, ∀ i : Fin 7,
      ceProto.state F adv x r i =
        (basicPhaseKingBits 2 ceLeaders).state F (fun r' j u => unwrapRaw (adv r' j u)) x r i :=
  by
  intro r
  induction r with
  | zero => intro _ _; rfl
  | succ r ih =>
    intro hr i
    have hrlt : r < 9 := Nat.lt_of_succ_le hr
    have ih_r := ih hrlt.le
    change (if r < 9 then
        (basicPhaseKingBits 2 ceLeaders).update r i (ceProto.state F adv x r i)
          (fun j => unwrapRaw (if j ∈ F then adv r j i
            else ceProto.send r j (ceProto.state F adv x r j) i))
      else _) = _
    rw [ite_eq_left hrlt, ih_r i]
    congr 1
    funext j
    by_cases hj : j ∈ F
    · simp [hj]
    · simp only [hj, ↓reduceIte, ih_r j]
      change unwrapRaw (if r < 9 then
        ((basicPhaseKingBits 2 ceLeaders).send r j _ i).map AuthMsg.raw else _) = _
      rw [ite_eq_left hrlt]
      cases (basicPhaseKingBits 2 ceLeaders).send r j _ i <;> rfl

private theorem optSignedSubmsgs_map_raw {P : Type*} (opt : Option (List Bool)) :
    optSignedSubmsgs (opt.map (AuthMsg.raw : List Bool → AuthMsg P)) = [] := by
  cases opt with
  | none => simp only [Option.map_none, optSignedSubmsgs_none]
  | some bs => simp only [Option.map_some, optSignedSubmsgs_some, AuthMsg.signedSubmsgs_raw]

private theorem ceProto_send_lt9 {r : ℕ} (hr : r < 9) (i j : Fin 7) (st : GradecastState) :
    ceProto.send r i st j = ((basicPhaseKingBits 2 ceLeaders).send r i st j).map AuthMsg.raw := by
  change (if r < 9 then _ else _) = _
  exact ite_eq_left hr

private theorem ceProto_send_9 (i j : Fin 7) (st : GradecastState) :
    ceProto.send 9 i st j =
      if j = 0 then some (AuthMsg.signed i (.raw [(basicPhaseKingBits 2 ceLeaders).output i st]))
      else none := rfl

private theorem ceProto_send_10 (i j : Fin 7) (st : GradecastState) :
    ceProto.send 10 i st j = if j = 0 then some (ceTagMsg i) else none := rfl

private theorem ceProto_send_gt10 {r : ℕ} (hr : 10 < r) (i j : Fin 7) (st : GradecastState) :
    ceProto.send r i st j = none := by
  change (if r < 9 then _ else if r = 9 then _ else if r = 10 then _ else none) = none
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem ceProto_wellSigned : WellSigned ceProto := by
  intro F adv x r j _ i k m hmem hkj
  by_cases hr9 : r < 9
  · rw [ceProto_send_lt9 hr9, optSignedSubmsgs_map_raw] at hmem
    simp at hmem
  · by_cases hreq9 : r = 9
    · subst hreq9
      rw [ceProto_send_9] at hmem
      split_ifs at hmem
      · simp only [optSignedSubmsgs_some, AuthMsg.signedSubmsgs_signed, AuthMsg.signedSubmsgs_raw,
          List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
        exact (hkj hmem.1).elim
      · simp at hmem
    · by_cases hreq10 : r = 10
      · subst hreq10
        rw [ceProto_send_10] at hmem
        split_ifs at hmem
        · simp only [ceTagMsg, optSignedSubmsgs_some, AuthMsg.signedSubmsgs_signed,
            AuthMsg.signedSubmsgs_raw, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
            or_false] at hmem
          exact (hkj hmem.1).elim
        · simp at hmem
      · rw [ceProto_send_gt10 (by omega)] at hmem
        simp at hmem

private theorem ceProto_send_lt10_no_tag {r : ℕ} (hr : r < 10) (j u : Fin 7)
    (st : GradecastState) (p : Fin 7) :
    ceProto.send r j st u ≠ some (ceTagMsg p) := by
  intro hsnd
  by_cases hr9 : r < 9
  · rw [ceProto_send_lt9 hr9] at hsnd
    cases h : (basicPhaseKingBits 2 ceLeaders).send r j st u with
    | none => simp [h] at hsnd
    | some bs => simp [h, ceTagMsg] at hsnd
  · have hreq9 : r = 9 := by omega
    subst hreq9
    rw [ceProto_send_9] at hsnd
    split_ifs at hsnd
    · simp only [ceTagMsg, Option.some.injEq, AuthMsg.signed.injEq, AuthMsg.raw.injEq] at hsnd
      have hlen := congrArg List.length hsnd.2
      simp at hlen

private noncomputable def ceTagSigners (M : Set (AuthMsg (Fin 7))) : Finset (Fin 7) := by
  classical
  exact univ.filter (fun p : Fin 7 => ceTagMsg p ∈ M)

private noncomputable def ceST (M : Set (AuthMsg (Fin 7))) : Finset (Fin 7) := by
  classical
  exact univ.filter (fun j : Fin 7 => AuthMsg.signed j (.raw [true]) ∈ M)

private noncomputable def ceSF (M : Set (AuthMsg (Fin 7))) : Finset (Fin 7) := by
  classical
  exact univ.filter (fun j : Fin 7 => AuthMsg.signed j (.raw [false]) ∈ M)

private noncomputable def ceExtract (M : Set (AuthMsg (Fin 7))) : Option Bool := by
  classical
  exact if altChain (5 : Fin 7) 6 11 ∈ M ∧ (ceTagSigners M).card < 3 then none
    else if 5 ≤ (ceST M ∪ ceSF M).card then some (decide ((ceSF M).card < (ceST M).card))
    else none

/-- **Counterexample for literal non-monotone Consistency (`main.tex:252` vs `main.tex:259`)**:
on `Fin 7` with `f = 2`, there exists a finitely terminating authenticated protocol (non-silent at
round `tStar = 10`) and extraction function satisfying all four literal conditions of
`SolvesExtractableBALiteral` (`main.tex:252, 254, 256, 263`: literal Consistency, `M_c` Termination,
`M_c` Validity, and finite termination at `tStar`) whose `extractableToBA` extension fails
authenticated Byzantine Agreement. -/
theorem prop_extractable_to_ba_literal_counterexample :
    ∃ (S : Type) (π : Protocol (Fin 7) S (Option (AuthMsg (Fin 7))))
      (extract : Set (AuthMsg (Fin 7)) → Option Bool) (tStar : ℕ),
      SolvesExtractableBALiteral π extract 2 tStar ∧
      ¬ SolvesAuthBA (extractableToBA π extract tStar) 2 (tStar + 1) := by
  classical
  let πpk := basicPhaseKingBits 2 ceLeaders
  have h3f : 3 * 2 < Fintype.card (Fin 7) := by decide
  have hba := basicPhaseKingBits_solvesBA h3f ceLeaders
  let isSpoiler (M : Set (AuthMsg (Fin 7))) : Prop :=
    altChain (5 : Fin 7) 6 11 ∈ M ∧ (ceTagSigners M).card < 3
  refine ⟨GradecastState, ceProto, ceExtract, 10, ?_, ?_⟩
  · have hcore :
        ∀ (F : Finset (Fin 7)), F.card ≤ 2 →
          ∀ (adv : ℕ → Fin 7 → Fin 7 → Option (AuthMsg (Fin 7))) (x : Fin 7 → Bool),
            AdvUnforgeable ceProto F adv x →
            ∃ v : Bool,
              (∀ j ∉ F, AuthMsg.signed j (.raw [v]) ∈ correctMessagesBy ceProto F adv x 10) ∧
              (∀ j ∉ F, ∀ m ∈ allExecutionMessages ceProto F adv x,
                (j, .raw [!v]) ∉ m.signedSubmsgs) ∧
              (∀ b₀ : Bool, (∀ p ∉ F, x p = b₀) → v = b₀) := by
      intro F hF adv x hadv
      let advc : ℕ → Fin 7 → Fin 7 → Option (List Bool) :=
        fun r j i => unwrapRaw (adv r j i)
      have hF_lt : F.card < (univ : Finset (Fin 7)).card := by
        rw [card_univ, Fintype.card_fin]; omega
      obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hF_lt
      let v : Bool := πpk.decision F advc x 9 u₀
      have hv_all : ∀ u : Fin 7, u ∉ F → πpk.decision F advc x 9 u = v :=
        fun u hu => hba.agreement F hF advc x u hu u₀ hu₀
      have hsend9 : ∀ j : Fin 7, j ∉ F →
          sentAt ceProto F adv x 9 j 0 = some (.signed j (.raw [v])) := by
        intro j hj
        rw [sentAt_of_notMem _ _ _ _ _ hj, ceProto_send_9, ite_eq_left rfl,
          ceProto_state_le9 F adv x 9 (by omega) j]
        change some (AuthMsg.signed j (.raw [πpk.decision F advc x 9 j])) =
          some (AuthMsg.signed j (.raw [v]))
        rw [hv_all j hj]
      have hno_opp : ∀ j ∉ F, ∀ m ∈ allExecutionMessages ceProto F adv x,
          (j, .raw [!v]) ∉ m.signedSubmsgs := by
        intro j hj m hm_mem hsub
        rw [mem_allExecutionMessages_iff] at hm_mem
        obtain ⟨r, s, w, hsent⟩ := hm_mem
        have hall := authAllowable_of_wellSigned_advUnforgeable ceProto_wellSigned hadv
        have hsub' : (j, .raw [!v]) ∈ optSignedSubmsgs (sentAt ceProto F adv x r s w) := by
          rw [hsent]; exact hsub
        obtain ⟨r₀, _, dst, horig⟩ :=
          hall.exists_origin_of_mem_signedSubmsgs r s w j (.raw [!v]) hsub'
        rw [sentAt_of_notMem _ _ _ _ _ hj] at horig
        by_cases hr₀9 : r₀ < 9
        · rw [ceProto_send_lt9 hr₀9, optSignedSubmsgs_map_raw] at horig
          simp at horig
        · by_cases hr₀_eq9 : r₀ = 9
          · subst hr₀_eq9
            rw [ceProto_send_9] at horig
            split_ifs at horig
            · simp only [optSignedSubmsgs_some, AuthMsg.signedSubmsgs_signed,
                AuthMsg.signedSubmsgs_raw, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
                or_false] at horig
              have hdec_eq : πpk.output j (ceProto.state F adv x 9 j) = !v := by
                have hraw := horig.2
                injection hraw with hlist
                exact (List.cons.inj hlist).1.symm
              rw [ceProto_state_le9 F adv x 9 (by omega) j] at hdec_eq
              change πpk.decision F advc x 9 j = !v at hdec_eq
              rw [hv_all j hj] at hdec_eq
              cases v <;> simp at hdec_eq
            · simp at horig
          · by_cases hr₀_eq10 : r₀ = 10
            · subst hr₀_eq10
              rw [ceProto_send_10] at horig
              split_ifs at horig
              · simp [ceTagMsg] at horig
              · simp at horig
            · rw [ceProto_send_gt10 (by omega)] at horig
              simp at horig
      refine ⟨v, ?_, hno_opp, ?_⟩
      · intro j hj
        exact (mem_correctMessagesBy_iff _ _ _ _ _ _).mpr
          ⟨9, by omega, j, 0, Or.inl hj, hsend9 j hj⟩
      · intro b₀ hb₀
        exact hba.validity F hF advc x b₀ hb₀ u₀ hu₀
    have hextract_core :
        ∀ (F : Finset (Fin 7)), F.card ≤ 2 →
          ∀ (adv : ℕ → Fin 7 → Fin 7 → Option (AuthMsg (Fin 7))) (x : Fin 7 → Bool),
            AdvUnforgeable ceProto F adv x →
            ∃ v : Bool,
              (∀ M ⊆ allExecutionMessages ceProto F adv x,
                ceExtract M = none ∨ ceExtract M = some v) ∧
              (∀ M : Set (AuthMsg (Fin 7)),
                correctMessagesBy ceProto F adv x 10 ⊆ M →
                M ⊆ allExecutionMessages ceProto F adv x →
                ¬ isSpoiler M → ceExtract M = some v) ∧
              (∀ b₀ : Bool, (∀ p ∉ F, x p = b₀) → v = b₀) := by
      intro F hF adv x hadv
      obtain ⟨v, hmc, hno_opp, hval⟩ := hcore F hF adv x hadv
      refine ⟨v, ?_, ?_, hval⟩
      · intro M hM
        dsimp only [ceExtract]
        by_cases hsp : altChain (5 : Fin 7) 6 11 ∈ M ∧ (ceTagSigners M).card < 3
        · left; exact ite_eq_left hsp
        · rw [ite_eq_right hsp]
          by_cases h5 : 5 ≤ (ceST M ∪ ceSF M).card
          · right
            rw [ite_eq_left h5]
            congr 1
            have hcard_union : (ceST M ∪ ceSF M).card ≤ (ceST M).card + (ceSF M).card :=
              card_union_le (ceST M) (ceSF M)
            cases v
            · have hsT_le : (ceST M).card ≤ 2 := by
                have hsub : ceST M ⊆ F := by
                  intro u hu
                  simp only [ceST, mem_filter, mem_univ, true_and] at hu
                  by_contra huF
                  exact hno_opp u huF _ (hM hu) (by simp)
                exact (card_le_card hsub).trans hF
              simp only [decide_eq_false_iff_not, not_lt]; omega
            · have hsF_le : (ceSF M).card ≤ 2 := by
                have hsub : ceSF M ⊆ F := by
                  intro u hu
                  simp only [ceSF, mem_filter, mem_univ, true_and] at hu
                  by_contra huF
                  exact hno_opp u huF _ (hM hu) (by simp)
                exact (card_le_card hsub).trans hF
              simp only [decide_eq_true_eq]; omega
          · left; exact ite_eq_right h5
      · intro M hMc hMa hnosp
        dsimp only [ceExtract]
        rw [ite_eq_right
          (show ¬ (altChain (5 : Fin 7) 6 11 ∈ M ∧ (ceTagSigners M).card < 3) from hnosp)]
        have hsub_corr : univ.filter (fun u : Fin 7 => u ∉ F) ⊆ ceST M ∪ ceSF M := by
          intro u hu
          simp only [mem_filter, mem_univ, true_and, mem_union, ceST, ceSF] at hu ⊢
          have hmem := hMc (hmc u hu)
          cases v
          · exact Or.inr hmem
          · exact Or.inl hmem
        have h5 : 5 ≤ (ceST M ∪ ceSF M).card := by
          have h1 := card_notMem_add F
          rw [Fintype.card_fin] at h1
          have hcorr5 : 5 ≤ (univ.filter (fun u : Fin 7 => u ∉ F)).card := by omega
          exact hcorr5.trans (card_le_card hsub_corr)
        rw [ite_eq_left h5]
        congr 1
        have hcard_union : (ceST M ∪ ceSF M).card ≤ (ceST M).card + (ceSF M).card :=
          card_union_le (ceST M) (ceSF M)
        cases v
        · have hsT_le : (ceST M).card ≤ 2 := by
            have hsub : ceST M ⊆ F := by
              intro u hu
              simp only [ceST, mem_filter, mem_univ, true_and] at hu
              by_contra huF
              exact hno_opp u huF _ (hMa hu) (by simp)
            exact (card_le_card hsub).trans hF
          simp only [decide_eq_false_iff_not, not_lt]; omega
        · have hsF_le : (ceSF M).card ≤ 2 := by
            have hsub : ceSF M ⊆ F := by
              intro u hu
              simp only [ceSF, mem_filter, mem_univ, true_and] at hu
              by_contra huF
              exact hno_opp u huF _ (hMa hu) (by simp)
            exact (card_le_card hsub).trans hF
          simp only [decide_eq_true_eq]; omega
    have htag_mc : ∀ (F : Finset (Fin 7)), F.card ≤ 2 →
        ∀ adv x, ¬ isSpoiler (allCorrectMessages ceProto F adv x) := by
      intro F hF adv x ⟨_, hlt⟩
      have hsub : univ.filter (fun p : Fin 7 => p ∉ F) ⊆
          ceTagSigners (allCorrectMessages ceProto F adv x) := by
        intro p hp
        simp only [mem_filter, mem_univ, true_and, ceTagSigners] at hp ⊢
        refine (mem_allCorrectMessages_iff _ _ _ _ _).mpr ⟨10, p, 0, Or.inl hp, ?_⟩
        rw [sentAt_of_notMem _ _ _ _ _ hp]
        simp [ceProto]
      have h1 := card_notMem_add F
      rw [Fintype.card_fin] at h1
      have h5 : 5 ≤ (univ.filter (fun p : Fin 7 => p ∉ F)).card := by omega
      have hcard := h5.trans (card_le_card hsub)
      omega
    have htag_ma : ∀ (F : Finset (Fin 7)), F.card ≤ 2 →
        ∀ adv x, ¬ isSpoiler (allExecutionMessages ceProto F adv x) := by
      intro F hF adv x ⟨_, hlt⟩
      have hsub : univ.filter (fun p : Fin 7 => p ∉ F) ⊆
          ceTagSigners (allExecutionMessages ceProto F adv x) := by
        intro p hp
        simp only [mem_filter, mem_univ, true_and, ceTagSigners] at hp ⊢
        apply allCorrectMessages_subset_allExecution
        refine (mem_allCorrectMessages_iff _ _ _ _ _).mpr ⟨10, p, 0, Or.inl hp, ?_⟩
        rw [sentAt_of_notMem _ _ _ _ _ hp]
        simp [ceProto]
      have h1 := card_notMem_add F
      rw [Fintype.card_fin] at h1
      have h5 : 5 ≤ (univ.filter (fun p : Fin 7 => p ∉ F)).card := by omega
      have hcard := h5.trans (card_le_card hsub)
      omega
    have hno_mc10 : ∀ (F : Finset (Fin 7)) adv x, AdvUnforgeable ceProto F adv x →
        ¬ isSpoiler (correctMessagesBy ceProto F adv x 10) := by
      intro F adv x hadv ⟨h11, _⟩
      rw [mem_correctMessagesBy_iff] at h11
      obtain ⟨r, hr, j, i, _, hsent⟩ := h11
      have hall := authAllowable_of_wellSigned_advUnforgeable ceProto_wellSigned hadv
      have hmem : (5, altChain (5 : Fin 7) 6 10) ∈
          optSignedSubmsgs (sentAt ceProto F adv x r j i) := by
        rw [hsent]
        simp only [optSignedSubmsgs_some, altChain_signedSubmsgs_succ,
          show (10 : ℕ) % 2 = 0 by omega, ↓reduceIte, List.mem_cons, true_or]
      have hge := altChain_min_round hall (by decide) 10 r j i hmem
      omega
    refine ⟨ceProto_wellSigned, ?_, ?_, ?_, ?_, ?_⟩
    · intro F hF adv x hadv M hM
      obtain ⟨v, hsub, hsup, _⟩ := hextract_core F hF adv x hadv
      have hma_eq : ceExtract (allExecutionMessages ceProto F adv x) = some v :=
        hsup _ ((correctMessagesBy_subset_allCorrect _ _ _ _ 10).trans
          (allCorrectMessages_subset_allExecution _ _ _ _))
          Set.Subset.rfl (htag_ma F hF adv x)
      rw [hma_eq]
      rcases hsub M hM with hnone | hsome
      · rw [hnone]; exact optionPrefix_none _
      · rw [hsome]; exact optionPrefix_refl _
    · intro F hF adv x hadv
      obtain ⟨v, _, hsup, _⟩ := hextract_core F hF adv x hadv
      exact ⟨v, hsup _ (correctMessagesBy_subset_allCorrect _ _ _ _ 10)
        (allCorrectMessages_subset_allExecution _ _ _ _) (htag_mc F hF adv x)⟩
    · intro F hF adv x hadv b₀ hb₀
      obtain ⟨v, _, hsup, hval⟩ := hextract_core F hF adv x hadv
      rw [← hval b₀ hb₀]
      exact hsup _ (correctMessagesBy_subset_allCorrect _ _ _ _ 10)
        (allCorrectMessages_subset_allExecution _ _ _ _) (htag_mc F hF adv x)
    · intro F hF adv x hadv
      obtain ⟨v, _, hsup, _⟩ := hextract_core F hF adv x hadv
      exact ⟨v, hsup _ Set.Subset.rfl
        ((correctMessagesBy_subset_allCorrect _ _ _ _ 10).trans
          (allCorrectMessages_subset_allExecution _ _ _ _)) (hno_mc10 F adv x hadv)⟩
    · intro F hF adv x hadv b₀ hb₀
      obtain ⟨v, _, hsup, hval⟩ := hextract_core F hF adv x hadv
      rw [← hval b₀ hb₀]
      exact hsup _ Set.Subset.rfl
        ((correctMessagesBy_subset_allCorrect _ _ _ _ 10).trans
          (allCorrectMessages_subset_allExecution _ _ _ _)) (hno_mc10 F adv x hadv)
  · intro hBA
    let F : Finset (Fin 7) := {5, 6}
    have hF : F.card ≤ 2 := by decide
    let x : Fin 7 → Bool := fun _ => true
    let adv : ℕ → Fin 7 → Fin 7 → Option (AuthMsg (Fin 7)) := fun r j i =>
      if r < 10 then
        if r % 2 = 0 then
          if j = 5 ∧ i = 6 then some (altChain (5 : Fin 7) 6 (r + 1)) else none
        else
          if j = 6 ∧ i = 5 then some (altChain (5 : Fin 7) 6 (r + 1)) else none
      else if r = 10 then
        if j = 5 ∧ i = 0 then some (altChain (5 : Fin 7) 6 11) else none
      else none
    have hadv : AdvUnforgeable (extractableToBA ceProto ceExtract 10) F adv x := by
      intro r j _ i k m hmem hkj
      have hsent_eq_adv : ∀ r' < 10, ∀ u v : Fin 7, u ∈ F →
          sentAt (extractableToBA ceProto ceExtract 10) F adv x r' u v = adv r' u v := by
        intro r' _ u v huF
        exact sentAt_of_mem _ _ _ _ _ huF _
      have h5F : (5 : Fin 7) ∈ F := by simp [F]
      have h6F : (6 : Fin 7) ∈ F := by simp [F]
      by_cases hr10 : r < 10
      · simp only [adv, hr10, ↓reduceIte] at hmem
        by_cases hpar : r % 2 = 0
        · simp only [hpar, ↓reduceIte] at hmem
          split_ifs at hmem with hji
          · rcases hji with ⟨rfl, rfl⟩
            rw [optSignedSubmsgs_some, altChain_signedSubmsgs_succ] at hmem
            simp only [hpar, ↓reduceIte, List.mem_cons, Prod.mk.injEq] at hmem
            rcases hmem with ⟨rfl, _⟩ | htail
            · exact (hkj rfl).elim
            · rcases r with _ | r'
              · simp [altChain] at htail
              · refine ⟨r', Nat.lt_succ_self r', 6, ?_⟩
                rw [hsent_eq_adv r' (by omega) 6 5 h6F]
                have hpar' : r' % 2 ≠ 0 := by omega
                simp only [adv, show r' < 10 by omega, ↓reduceIte, hpar', and_self,
                  optSignedSubmsgs_some]
                exact htail
          · simp at hmem
        · simp only [hpar, ↓reduceIte] at hmem
          split_ifs at hmem with hji
          · rcases hji with ⟨rfl, rfl⟩
            rw [optSignedSubmsgs_some, altChain_signedSubmsgs_succ] at hmem
            simp only [hpar, ↓reduceIte, List.mem_cons, Prod.mk.injEq] at hmem
            rcases hmem with ⟨rfl, _⟩ | htail
            · exact (hkj rfl).elim
            · rcases r with _ | r'
              · omega
              · refine ⟨r', Nat.lt_succ_self r', 5, ?_⟩
                rw [hsent_eq_adv r' (by omega) 5 6 h5F]
                have hpar' : r' % 2 = 0 := by omega
                simp only [adv, show r' < 10 by omega, ↓reduceIte, hpar', and_self,
                  optSignedSubmsgs_some]
                exact htail
          · simp at hmem
      · by_cases hreq : r = 10
        · subst hreq
          simp only [adv, lt_self_iff_false, ↓reduceIte] at hmem
          split_ifs at hmem with hji
          · rcases hji with ⟨rfl, rfl⟩
            rw [optSignedSubmsgs_some, altChain_signedSubmsgs_succ] at hmem
            simp only [show (10 : ℕ) % 2 = 0 by omega, ↓reduceIte, List.mem_cons,
              Prod.mk.injEq] at hmem
            rcases hmem with ⟨rfl, _⟩ | htail
            · exact (hkj rfl).elim
            · refine ⟨9, by omega, 6, ?_⟩
              rw [hsent_eq_adv 9 (by omega) 6 5 h6F]
              simp only [adv, show (9 : ℕ) < 10 by omega, show ¬ ((9 : ℕ) % 2 = 0) by omega,
                ↓reduceIte, and_self, optSignedSubmsgs_some]
              exact htail
          · simp at hmem
        · simp [adv, hr10, hreq] at hmem
    have h0F : (0 : Fin 7) ∉ F := by decide
    have hdec := hBA.validity F hF adv x hadv true (fun _ _ => rfl) 0 h0F
    rw [extractableToBA_decision_eq] at hdec
    set collected : Set (AuthMsg (Fin 7)) :=
      { msg | ∃ j : Fin 7, msg ∈ unwrapBundle
        (if j ∈ F then adv 10 j 0
         else some (.bundle ((extractableToBA ceProto ceExtract 10).state F adv x 10 j).2.1)) }
    have hno_tag : ∀ p : Fin 7, ceTagMsg p ∉ collected := by
      intro p ⟨j, hj⟩
      by_cases hjF : j ∈ F
      · simp only [hjF, ↓reduceIte, adv, lt_self_iff_false] at hj
        split_ifs at hj
        · simp only [altChain_succ, unwrapBundle_some_signed, List.mem_singleton] at hj
          have hbody := (AuthMsg.signed.inj hj).2
          cases hbody
        · simp at hj
      · simp only [hjF, ↓reduceIte, unwrapBundle_some_bundle] at hj
        rw [mem_extractableToBA_log_iff ceProto ceExtract 10 F adv x 10 le_rfl j hjF
          (ceTagMsg p)] at hj
        obtain ⟨r', hr', u, hsend | hrecv⟩ := hj
        · rw [sentAt_of_notMem _ _ _ _ _ hjF] at hsend
          exact ceProto_send_lt10_no_tag hr' j u _ p hsend
        · by_cases huF : u ∈ F
          · rw [sentAt_of_mem _ _ _ _ _ huF] at hrecv
            simp only [adv, hr', ↓reduceIte] at hrecv
            split_ifs at hrecv
            · simp only [Option.some.injEq] at hrecv
              have hbody := (AuthMsg.signed.inj hrecv).2
              cases r' with
              | zero => simp [altChain] at hbody
              | succ r'' => rw [altChain_succ] at hbody; cases hbody
            · simp only [Option.some.injEq] at hrecv
              have hbody := (AuthMsg.signed.inj hrecv).2
              cases r' with
              | zero => simp [altChain] at hbody
              | succ r'' => rw [altChain_succ] at hbody; cases hbody
          · rw [sentAt_of_notMem _ _ _ _ _ huF] at hrecv
            exact ceProto_send_lt10_no_tag hr' u j _ p hrecv
    have hsp_col : isSpoiler collected := by
      refine ⟨?_, ?_⟩
      · refine ⟨5, ?_⟩
        have h5F : (5 : Fin 7) ∈ F := by simp [F]
        rw [ite_eq_left h5F]
        have hadv5 : adv 10 5 0 = some (altChain (5 : Fin 7) 6 11) := by simp [adv]
        rw [hadv5, altChain_succ]
        simp [altChain_succ]
      · have hzero : ceTagSigners collected = ∅ := by
          ext p
          simp only [ceTagSigners, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          exact hno_tag p
        rw [hzero, card_empty]
        omega
    have hex_none : ceExtract collected = none := by
      dsimp only [ceExtract]
      exact ite_eq_left hsp_col
    rw [hex_none] at hdec
    simp at hdec

end Papers.arxiv_2602_05356
