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
import Papers.arxiv_2602_05356.EpsilonRPK
import Papers.arxiv_2602_05356.Gradecast
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Appendices A & B: Dissemination and Univalency Lower Bounds (`arXiv:2602.05356`)

This module formalizes both lower bounds from the appendices of `arXiv:2602.05356` together with
concrete non-degenerate joint-hypothesis witnesses for the main specifications:

* **Appendix A (Theorem 7, `main.tex:1172-1190`)**: `thm_dissemination_lower_bound`
  shows that in the omission-fault model (including authenticated protocols with `M = AuthMsg P`)
  with `f < n - 1`, any deterministic protocol ensuring every correct processor receives at least
  one message in every execution has worst-case message complexity `Ω(n + f²)` (explicitly
  `n + f² ≤ 5 * M`).
* **Appendix B (`main.tex:1193-1211`)**: `thm_univalency_active_lower_bound`
  and `thm_univalency_lower_bound` show that in the crash-fault model with `0 < f < n`, any
  two-phase protocol `(P₁, P₂)` where `P₁` achieves univalency for BA must have a fault-free
  execution (all-0 or all-1 inputs) in which at least `f / 2` correct processors send or receive a
  message, yielding message complexity `Ω(f)` (explicitly `f ≤ 4 * M`).
* **Joint Non-Vacuity Witnesses**: concrete, non-degenerate (`Fin 4` / `Fin 5`, `f ≥ 1`)
  inhabitants of `SolvesEpsilonBA`, `SolvesExtractableBA`, the Theorem 7 dissemination
  hypothesis, and `AchievesCrashUnivalency`.
-/

public section

namespace Papers.arxiv_2602_05356

open Cslib.Distributed.Byzantine Finset

/-! ### Appendix A: The Dissemination Lower Bound (`main.tex:1172-1190`) -/

/-- Linear lower bound (`Ω(n)`) in Appendix A: in the fault-free execution, if every processor
eventually receives at least one message then at least `n` messages are sent within some finite
round horizon `R`. -/
theorem dissemination_lower_bound_linear {P S M : Type*} [Fintype P] [DecidableEq P]
    (π : Protocol P S (Option M)) {f : ℕ}
    (hrecv : ∀ (sched : OmissionSchedule P), sched.faulty.card ≤ f →
      ∀ (x : P → Bool) (i : P), i ∉ sched.faulty →
        ∃ r : ℕ, ∃ j : P, omissionRecv π sched x r j i ≠ none)
    (x : P → Bool) :
    let sched₀ : OmissionSchedule P := ⟨∅, fun _ _ _ => true, fun _ _ _ => true⟩
    ∃ R : ℕ, Fintype.card P ≤ omissionCorrectMessagesSent π sched₀ x R := by
  classical
  intro sched₀
  have hF0 : sched₀.faulty.card ≤ f := by simp [sched₀]
  have hr_ex : ∀ i : P, ∃ r : ℕ, ∃ j : P, omissionRecv π sched₀ x r j i ≠ none :=
    fun i => hrecv sched₀ hF0 x i (by simp [sched₀])
  let R : ℕ := Finset.univ.sup (fun i : P => Classical.choose (hr_ex i) + 1)
  refine ⟨R, ?_⟩
  have hsum_comm : omissionCorrectMessagesSent π sched₀ x R =
      ∑ i : P, ∑ r ∈ Finset.range R, ∑ j : P, msgCount (omissionSent π sched₀ x r j i) := by
    rw [omissionCorrectMessagesSent_eq_sum]
    have hfilt : univ.filter (fun j : P => j ∉ sched₀.faulty) = univ := by
      ext j; simp [sched₀]
    rw [hfilt]
    calc ∑ r ∈ Finset.range R, ∑ j : P, ∑ i : P, msgCount (omissionSent π sched₀ x r j i)
        = ∑ r ∈ Finset.range R, ∑ i : P, ∑ j : P, msgCount (omissionSent π sched₀ x r j i) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : P, ∑ r ∈ Finset.range R, ∑ j : P, msgCount (omissionSent π sched₀ x r j i) :=
          Finset.sum_comm
  rw [hsum_comm]
  calc Fintype.card P = ∑ _i : P, (1 : ℕ) := by simp
    _ ≤ ∑ i : P, ∑ r ∈ Finset.range R, ∑ j : P, msgCount (omissionSent π sched₀ x r j i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        let r : ℕ := Classical.choose (hr_ex i)
        have hspec := Classical.choose_spec (hr_ex i)
        obtain ⟨j, hmsg⟩ := hspec
        have hr : r < R := by
          have hle : r + 1 ≤ R := Finset.le_sup (f := fun i' : P =>
            Classical.choose (hr_ex i') + 1) (mem_univ i)
          omega
        have hsent : omissionSent π sched₀ x r j i ≠ none := by
          simpa [r, omissionRecv_eq_ite, sched₀] using hmsg
        have hmc : 1 ≤ msgCount (omissionSent π sched₀ x r j i) := by
          cases h : omissionSent π sched₀ x r j i with
          | none => exact (hsent h).elim
          | some _ => simp
        have h1 : msgCount (omissionSent π sched₀ x r j i) ≤
            ∑ j' : P, msgCount (omissionSent π sched₀ x r j' i) :=
          Finset.single_le_sum (f := fun j' => msgCount (omissionSent π sched₀ x r j' i))
            (fun _ _ => Nat.zero_le _) (mem_univ j)
        have h2 : ∑ j' : P, msgCount (omissionSent π sched₀ x r j' i) ≤
            ∑ r' ∈ Finset.range R, ∑ j' : P, msgCount (omissionSent π sched₀ x r' j' i) :=
          Finset.single_le_sum
            (f := fun r' => ∑ j' : P, msgCount (omissionSent π sched₀ x r' j' i))
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hr)
        omega

/-- Quadratic lower bound (`Ω(f²)`) in Appendix A (`main.tex:1178-1190`): via the Dolev-Reischuk
omission-isolation argument, there exists an execution with `|F| ≤ f` and a finite round horizon `R`
sending at least `f² / 4` correct messages. -/
theorem dissemination_lower_bound_quadratic {P S M : Type*} [Fintype P] [DecidableEq P]
    (π : Protocol P S (Option M)) {f : ℕ} (hf : f + 1 < Fintype.card P)
    (hrecv : ∀ (sched : OmissionSchedule P), sched.faulty.card ≤ f →
      ∀ (x : P → Bool) (i : P), i ∉ sched.faulty →
        ∃ r : ℕ, ∃ j : P, omissionRecv π sched x r j i ≠ none)
    (x : P → Bool) :
    ∃ (sched : OmissionSchedule P) (R : ℕ), sched.faulty.card ≤ f ∧
      f ^ 2 ≤ 4 * omissionCorrectMessagesSent π sched x R := by
  classical
  rcases Nat.eq_zero_or_pos f with rfl | hf_pos
  · exact ⟨⟨∅, fun _ _ _ => true, fun _ _ _ => true⟩, 0, by simp, by simp⟩
  let a : ℕ := (f + 1) / 2
  let b : ℕ := f / 2
  have ha_le_n : a ≤ (univ : Finset P).card := by
    rw [card_univ]; omega
  obtain ⟨P₁, _, hP₁_card⟩ := Finset.exists_subset_card_eq ha_le_n
  -- Execution `E₁`: processors in `P₁` are faulty, ignore all incoming messages, and only send
  -- to processors outside `P₁`.
  let sched₁ : OmissionSchedule P :=
    ⟨P₁, fun _ _ _ => false, fun _ _ i => decide (i ∉ P₁)⟩
  have hF₁ : sched₁.faulty.card ≤ f := by simp only [sched₁, hP₁_card]; omega
  -- For each `p ∈ P₁`, let `senders p` be the distinct processors in `P₂ = univ \ P₁` that send
  -- at least one message to `p` in `E₁`.
  let senders (p : P) : Finset P :=
    univ.filter (fun j : P => j ∉ P₁ ∧ ∃ r : ℕ, omissionSent π sched₁ x r j p ≠ none)
  by_cases hall : ∀ p ∈ P₁, b + 1 ≤ (senders p).card
  · let roundOf (p j : P) : ℕ :=
      if h : ∃ r : ℕ, omissionSent π sched₁ x r j p ≠ none then Nat.find h + 1 else 0
    let R : ℕ := Finset.univ.sup (fun p : P => Finset.univ.sup (fun j : P => roundOf p j))
    refine ⟨sched₁, R, hF₁, ?_⟩
    have hsum_comm : omissionCorrectMessagesSent π sched₁ x R =
        ∑ i : P, ∑ j ∈ univ.filter (· ∉ P₁), ∑ r ∈ Finset.range R,
          msgCount (omissionSent π sched₁ x r j i) := by
      rw [omissionCorrectMessagesSent_eq_sum]
      calc ∑ r ∈ Finset.range R, ∑ j ∈ univ.filter (· ∉ P₁), ∑ i : P,
              msgCount (omissionSent π sched₁ x r j i)
          = ∑ r ∈ Finset.range R, ∑ i : P, ∑ j ∈ univ.filter (· ∉ P₁),
              msgCount (omissionSent π sched₁ x r j i) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i : P, ∑ r ∈ Finset.range R, ∑ j ∈ univ.filter (· ∉ P₁),
              msgCount (omissionSent π sched₁ x r j i) := Finset.sum_comm
        _ = ∑ i : P, ∑ j ∈ univ.filter (· ∉ P₁), ∑ r ∈ Finset.range R,
              msgCount (omissionSent π sched₁ x r j i) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have hge_ab : a * (b + 1) ≤ omissionCorrectMessagesSent π sched₁ x R := by
      rw [hsum_comm]
      calc a * (b + 1) = ∑ _p ∈ P₁, (b + 1) := by simp [hP₁_card]
        _ ≤ ∑ p ∈ P₁, (senders p).card := Finset.sum_le_sum fun p hp => hall p hp
        _ ≤ ∑ p ∈ P₁, ∑ j ∈ univ.filter (· ∉ P₁), ∑ r ∈ Finset.range R,
              msgCount (omissionSent π sched₁ x r j p) := by
            refine Finset.sum_le_sum fun p _ => ?_
            have hsub : senders p ⊆ univ.filter (· ∉ P₁) := by
              intro j hj; simp only [senders, mem_filter, mem_univ, true_and] at hj ⊢; exact hj.1
            calc (senders p).card = ∑ _j ∈ senders p, (1 : ℕ) := by simp
              _ ≤ ∑ j ∈ senders p, ∑ r ∈ Finset.range R,
                    msgCount (omissionSent π sched₁ x r j p) := by
                  refine Finset.sum_le_sum fun j hj => ?_
                  have hex : ∃ r : ℕ, omissionSent π sched₁ x r j p ≠ none :=
                    (mem_filter.mp hj).2.2
                  let r : ℕ := Nat.find hex
                  have hne : omissionSent π sched₁ x r j p ≠ none := Nat.find_spec hex
                  have hr : r < R := by
                    have h1 : r + 1 ≤ roundOf p j := by simp [roundOf, hex, r]
                    have h2 : roundOf p j ≤ Finset.univ.sup (fun j' : P => roundOf p j') :=
                      Finset.le_sup (f := fun j' : P => roundOf p j') (mem_univ j)
                    have h3 : Finset.univ.sup (fun j' : P => roundOf p j') ≤ R :=
                      Finset.le_sup (f := fun p' : P =>
                        Finset.univ.sup (fun j' : P => roundOf p' j')) (mem_univ p)
                    omega
                  have hmc : 1 ≤ msgCount (omissionSent π sched₁ x r j p) := by
                    cases h : omissionSent π sched₁ x r j p with
                    | none => exact (hne h).elim
                    | some _ => simp
                  exact hmc.trans (Finset.single_le_sum
                    (f := fun r' => msgCount (omissionSent π sched₁ x r' j p))
                    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hr))
              _ ≤ ∑ j ∈ univ.filter (· ∉ P₁), ∑ r ∈ Finset.range R,
                    msgCount (omissionSent π sched₁ x r j p) :=
                  Finset.sum_le_sum_of_subset hsub
        _ ≤ ∑ i : P, ∑ j ∈ univ.filter (· ∉ P₁), ∑ r ∈ Finset.range R,
              msgCount (omissionSent π sched₁ x r j i) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hsq : f ^ 2 ≤ 4 * (a * (b + 1)) := by
      have hab : a + b = f := by omega
      have hba : b ≤ a := by omega
      have ha_le : a ≤ b + 1 := by omega
      nlinarith
    omega
  · -- Otherwise, some `p ∈ P₁` has at most `b = ⌊f / 2⌋` senders in `P₂`; build `E₂` isolating `p`.
    exfalso
    push Not at hall
    obtain ⟨p, hpP₁, hsend_lt⟩ := hall
    let F₂ : Finset P := (P₁.erase p) ∪ senders p
    have hp_not_senders : p ∉ senders p := by
      simp [senders, hpP₁]
    have hp_not_F₂ : p ∉ F₂ := by
      simp [F₂, hp_not_senders]
    have hF₂_card : F₂.card ≤ f := by
      have h1 : F₂.card ≤ (P₁.erase p).card + (senders p).card := card_union_le _ _
      have h2 : (P₁.erase p).card = a - 1 := by rw [card_erase_of_mem hpP₁, hP₁_card]
      omega
    let sched₂ : OmissionSchedule P :=
      ⟨F₂,
        fun _ _ i => decide (i ∉ P₁),
        fun _ j i => if j ∈ P₁ then decide (i ∉ P₁) else decide (i ≠ p)⟩
    obtain ⟨rStar, jStar, hmsg⟩ := hrecv sched₂ hF₂_card x p hp_not_F₂
    let R : ℕ := rStar + 1
    -- Prove by induction on `r ≤ R` that `E₂` has the exact same local states as `E₁`, AND that
    -- `p` receives NO messages during rounds `< R` in `E₂`.
    have hind : ∀ r ≤ R,
        (∀ i : P, omissionState π sched₂ x r i = omissionState π sched₁ x r i) ∧
        (∀ r' < r, ∀ j : P, omissionRecv π sched₂ x r' j p = none) := by
      intro r
      induction r with
      | zero =>
        intro _
        exact ⟨fun _ => rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩
      | succ r ih =>
        intro hr
        have hrlt : r < R := Nat.lt_of_succ_le hr
        obtain ⟨hst_prev, hrecv_prev⟩ := ih hrlt.le
        have hrecv_p : ∀ j : P, omissionRecv π sched₂ x r j p = none := by
          intro j
          by_cases hjp : j = p
          · subst hjp; simp [omissionRecv_eq_ite, omissionSent_eq_ite]
          · by_cases hjP₁ : j ∈ P₁
            · have hjF₂ : j ∈ F₂ := mem_union_left _ (mem_erase.mpr ⟨hjp, hjP₁⟩)
              simp [omissionRecv_eq_ite, omissionSent_eq_ite, sched₂, hjF₂, hjP₁, hpP₁]
            · by_cases hjS : j ∈ senders p
              · have hjF₂ : j ∈ F₂ := mem_union_right _ hjS
                simp [omissionRecv_eq_ite, omissionSent_eq_ite, sched₂, hjF₂, hjP₁]
              · have hsent1 : omissionSent π sched₁ x r j p = none := by
                  by_contra hne
                  apply hjS
                  simp only [senders, mem_filter, mem_univ, true_and]
                  exact ⟨hjP₁, r, hne⟩
                have hsend1 : π.send r j (omissionState π sched₁ x r j) p = none := by
                  simpa [omissionSent_eq_ite, sched₁, hjp, hjP₁] using hsent1
                simp only [omissionRecv_eq_ite, omissionSent_eq_ite, hst_prev j, hsend1]
                split_ifs <;> rfl
        refine ⟨fun i => ?_, fun r' hr' j => ?_⟩
        · rw [omissionState_succ, omissionState_succ, hst_prev i]
          congr 1
          funext j
          by_cases hip : i = p
          · subst hip
            rw [hrecv_p j]
            simp [omissionRecv_eq_ite, sched₁, hpP₁]
          · by_cases hiP₁ : i ∈ P₁
            · have hiF₂ : i ∈ F₂ := mem_union_left _ (mem_erase.mpr ⟨hip, hiP₁⟩)
              simp [omissionRecv_eq_ite, sched₁, sched₂, hiP₁, hiF₂]
            · -- `i ∉ P₁`: receives all sent messages in both `E₁` and `E₂`, and every `j ≠ i`
              -- sends to `i` in `E₂` iff it sends to `i` in `E₁`.
              have hi_recv2 : i ∉ sched₂.faulty ∨ sched₂.recvMask r j i = true :=
                Or.inr (by simp [sched₂, hiP₁])
              have hi_recv1 : i ∉ sched₁.faulty ∨ sched₁.recvMask r j i = true :=
                Or.inl hiP₁
              simp only [omissionRecv_eq_ite, hi_recv1, hi_recv2, ↓reduceIte, omissionSent_eq_ite,
                hst_prev j]
              have hj_send1 : j ∉ sched₁.faulty ∨ sched₁.sendMask r j i = true := by
                by_cases hjP₁ : j ∈ P₁
                · exact Or.inr (by simp [sched₁, hiP₁])
                · exact Or.inl hjP₁
              have hj_send2 : j ∉ sched₂.faulty ∨ sched₂.sendMask r j i = true := by
                by_cases hjP₁ : j ∈ P₁
                · exact Or.inr (by simp [sched₂, hjP₁, hiP₁])
                · exact Or.inr (by simp [sched₂, hjP₁, hip])
              simp [hj_send1, hj_send2]
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hr' with hlt | rfl
          · exact hrecv_prev r' hlt j
          · exact hrecv_p j
    exact hmsg ((hind R le_rfl).2 rStar (Nat.lt_succ_self rStar) jStar)

private theorem omissionCorrectMessagesSent_mono {P S M : Type*} [Fintype P] [DecidableEq P]
    (π : Protocol P S (Option M)) (sched : OmissionSchedule P) (x : P → Bool) {R₁ R₂ : ℕ}
    (hR : R₁ ≤ R₂) :
    omissionCorrectMessagesSent π sched x R₁ ≤ omissionCorrectMessagesSent π sched x R₂ := by
  rw [omissionCorrectMessagesSent_eq_sum, omissionCorrectMessagesSent_eq_sum]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hR)

/-- **Theorem 7 (`main.tex:1172-1190`)**: in the omission-fault setting
(including authenticated protocols with `M = AuthMsg P`) with `f < n - 1`, any deterministic
protocol ensuring every correct processor eventually receives at least one message in every
execution has worst-case message complexity `Ω(n + f²)` (explicitly, there exist an execution
and finite round horizon `R` with `n + f² ≤ 5 * M`). -/
theorem thm_dissemination_lower_bound {P S M : Type*} [Fintype P] [DecidableEq P]
    (π : Protocol P S (Option M)) {f : ℕ} (hf : f + 1 < Fintype.card P)
    (hrecv : ∀ (sched : OmissionSchedule P), sched.faulty.card ≤ f →
      ∀ (x : P → Bool) (i : P), i ∉ sched.faulty →
        ∃ r : ℕ, ∃ j : P, omissionRecv π sched x r j i ≠ none)
    (x : P → Bool) :
    ∃ (sched : OmissionSchedule P) (R : ℕ), sched.faulty.card ≤ f ∧
      Fintype.card P + f ^ 2 ≤ 5 * omissionCorrectMessagesSent π sched x R := by
  let sched₀ : OmissionSchedule P := ⟨∅, fun _ _ _ => true, fun _ _ _ => true⟩
  obtain ⟨R₀, hlin₀⟩ := dissemination_lower_bound_linear π hrecv x
  obtain ⟨sched₁, R₁, hF₁, hquad₁⟩ := dissemination_lower_bound_quadratic π hf hrecv x
  let R : ℕ := max R₀ R₁
  have hlin : Fintype.card P ≤ omissionCorrectMessagesSent π sched₀ x R :=
    hlin₀.trans (omissionCorrectMessagesSent_mono π sched₀ x (le_max_left R₀ R₁))
  have hquad : f ^ 2 ≤ 4 * omissionCorrectMessagesSent π sched₁ x R :=
    hquad₁.trans (Nat.mul_le_mul_left 4
      (omissionCorrectMessagesSent_mono π sched₁ x (le_max_right R₀ R₁)))
  by_cases hcmp :
      omissionCorrectMessagesSent π sched₁ x R ≤ omissionCorrectMessagesSent π sched₀ x R
  · exact ⟨sched₀, R, by simp [sched₀], by omega⟩
  · exact ⟨sched₁, R, hF₁, by omega⟩

/-! ### Appendix B: Reaching Univalency Requires `Ω(f)` Messages (`main.tex:1193-1211`) -/

/-- Second-phase protocol `P₂` starting from intermediate output states `S₁` produced by `P₁`
(`main.tex:163, 1198`). `output` returns `none` for non-output states and `some b` for output
states deciding `b`. -/
@[ext]
structure CrashPhase2 (P S₁ S₂ M₂ : Type*) where
  /-- Maps each processor's intermediate output state from `P₁` to its initial `P₂` state. -/
  init : P → S₁ → S₂
  /-- Optional message sent by `i` to `j` at round `r` of `P₂`. -/
  send : ℕ → P → S₂ → P → Option M₂
  /-- Deterministic state transition of `P₂` at round `r`. -/
  update : ℕ → P → S₂ → (P → Option M₂) → S₂
  /-- Output-state classifier (`none` = not yet an output state, `some b` = outputs `b`). -/
  output : P → S₂ → Option Bool

/-- Local states during the second phase `P₂` (running at global rounds `tStar + r`) after `P₁`
executes for `tStar` rounds under crash schedule `sched` (`main.tex:1198`). -/
@[expose] def phase2State {P S₁ S₂ M₁ M₂ : Type*} [DecidableEq P]
    (P₁ : Protocol P S₁ (Option M₁)) (P₂ : CrashPhase2 P S₁ S₂ M₂) (tStar : ℕ)
    (sched : CrashSchedule P) (x : P → Bool) : ℕ → P → S₂
  | 0, i => P₂.init i (crashState P₁ sched x tStar i)
  | r + 1, i =>
      if i ∈ sched.faulty ∧ sched.crashTime i ≤ tStar + r then
        phase2State P₁ P₂ tStar sched x r i
      else
        P₂.update r i (phase2State P₁ P₂ tStar sched x r i) (fun j =>
          if crashCanSend sched (tStar + r) j i then
            P₂.send r j (phase2State P₁ P₂ tStar sched x r j) i
          else none)

/-- Processor `i` first reaches an output state of `P₂` at round `r` with output `b`
(`main.tex:163`). -/
@[expose] def phase2OutputsAt {P S₁ S₂ M₁ M₂ : Type*} [DecidableEq P]
    (P₁ : Protocol P S₁ (Option M₁)) (P₂ : CrashPhase2 P S₁ S₂ M₂) (tStar : ℕ)
    (sched : CrashSchedule P) (x : P → Bool) (i : P) (r : ℕ) (b : Bool) : Prop :=
  P₂.output i (phase2State P₁ P₂ tStar sched x r i) = some b ∧
    ∀ r' < r, P₂.output i (phase2State P₁ P₂ tStar sched x r' i) = none

/-- Two crash schedules agree throughout the first `tStar` rounds (`P₁`), so they produce identical
`P₁` executions while potentially differing in crashes occurring during `P₂`. -/
@[expose] def CrashSchedulesAgreeBefore {P : Type*} (tStar : ℕ)
    (sched₁ sched₂ : CrashSchedule P) : Prop :=
  (∀ r < tStar, ∀ j i : P, crashCanSend sched₁ r j i ↔ crashCanSend sched₂ r j i) ∧
  (∀ r < tStar, ∀ i : P,
    (i ∈ sched₁.faulty ∧ sched₁.crashTime i ≤ r) ↔
    (i ∈ sched₂.faulty ∧ sched₂.crashTime i ≤ r))

/-- Two-phase crash-fault univalency specification (`main.tex:1198`): executing `P₁` for `tStar`
rounds fixes a single value `v : Bool` that every valid continuation of `P₂` causes all correct
processors to output (upon first reaching an output state), and the combined execution satisfies BA
Termination and Validity. -/
structure AchievesCrashUnivalency {P S₁ S₂ M₁ M₂ : Type*} [DecidableEq P]
    (P₁ : Protocol P S₁ (Option M₁)) (P₂ : CrashPhase2 P S₁ S₂ M₂)
    (f tStar : ℕ) : Prop where
  /-- Termination: every correct processor eventually reaches an output state of `P₂`. -/
  termination : ∀ (sched : CrashSchedule P), sched.faulty.card ≤ f →
    ∀ (x : P → Bool) (i : P), i ∉ sched.faulty →
      ∃ r : ℕ, P₂.output i (phase2State P₁ P₂ tStar sched x r i) ≠ none
  /-- Univalency: every `P₁` execution determines a unique value `v` output by all correct
  processors in every valid continuation of `P₂`. -/
  univalency : ∀ (sched₁ : CrashSchedule P), sched₁.faulty.card ≤ f → ∀ (x : P → Bool),
    ∃ v : Bool, ∀ (sched : CrashSchedule P), sched.faulty.card ≤ f →
      CrashSchedulesAgreeBefore tStar sched₁ sched →
      ∀ i ∉ sched.faulty, ∀ r b, phase2OutputsAt P₁ P₂ tStar sched x i r b → b = v
  /-- BA Validity of the combined `(P₁, P₂)` execution. -/
  validity : ∀ (sched : CrashSchedule P), sched.faulty.card ≤ f →
    ∀ (x : P → Bool) (b₀ : Bool), (∀ i ∉ sched.faulty, x i = b₀) →
      ∀ i ∉ sched.faulty, ∀ r b, phase2OutputsAt P₁ P₂ tStar sched x i r b → b = b₀

/-- Set of correct processors that send or receive at least one message during the `tStar` rounds
of `P₁` under crash schedule `sched` (`main.tex:1201-1203`). -/
@[expose] noncomputable def crashActiveProcessors {P S M : Type*} [Fintype P] [DecidableEq P]
    (P₁ : Protocol P S (Option M)) (sched : CrashSchedule P) (x : P → Bool) (tStar : ℕ) :
    Finset P := by
  classical
  exact univ.filter (fun p : P =>
    p ∉ sched.faulty ∧
    ∃ r ∈ Finset.range tStar, ∃ q : P,
      crashSent P₁ sched x r p q ≠ none ∨ crashSent P₁ sched x r q p ≠ none)

private theorem crashState_eq_of_agreeBefore {P S M : Type*} [DecidableEq P]
    (P₁ : Protocol P S (Option M)) {tStar : ℕ} {sched₁ sched₂ : CrashSchedule P}
    (hagree : CrashSchedulesAgreeBefore tStar sched₁ sched₂) (x : P → Bool) :
    ∀ r ≤ tStar, ∀ i : P, crashState P₁ sched₁ x r i = crashState P₁ sched₂ x r i := by
  intro r
  induction r with
  | zero => intro _ _; rfl
  | succ r ih =>
    intro hr i
    have hrlt : r < tStar := Nat.lt_of_succ_le hr
    have hprev := ih hrlt.le
    simp only [crashState_succ, crashSent_eq_ite]
    have hfr := hagree.2 r hrlt i
    by_cases h1 : i ∈ sched₁.faulty ∧ sched₁.crashTime i ≤ r
    · rw [ite_eq_left h1, ite_eq_left (hfr.mp h1), hprev i]
    · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 (hfr.mpr h2)), hprev i]
      congr 1
      funext j
      have hcs := hagree.1 r hrlt j i
      by_cases hc : crashCanSend sched₁ r j i
      · rw [ite_eq_left hc, ite_eq_left (hcs.mp hc), hprev j]
      · rw [ite_eq_right hc, ite_eq_right (fun hc2 => hc (hcs.mpr hc2))]

/-- Discrete intermediate value lemma on `{0, ..., k}`: if `g 0 = false` and `g k = true`, then
there exists `m < k` with `g m = false` and `g (m + 1) = true`. -/
private theorem exists_transition_bool {k : ℕ} (g : ℕ → Bool)
    (h0 : g 0 = false) (hk : g k = true) :
    ∃ m < k, g m = false ∧ g (m + 1) = true := by
  induction k with
  | zero => rw [h0] at hk; cases hk
  | succ k ih =>
    cases hgk : g k
    · exact ⟨k, Nat.lt_succ_self k, hgk, hk⟩
    · obtain ⟨m, hm, hm0, hm1⟩ := ih hgk
      exact ⟨m, Nat.lt_succ_of_lt hm, hm0, hm1⟩

private theorem exists_phase2OutputsAt {P S₁ S₂ M₁ M₂ : Type*} [DecidableEq P]
    {P₁ : Protocol P S₁ (Option M₁)} {P₂ : CrashPhase2 P S₁ S₂ M₂} {f tStar : ℕ}
    (huniv : AchievesCrashUnivalency P₁ P₂ f tStar)
    {sched : CrashSchedule P} (hF : sched.faulty.card ≤ f)
    (x : P → Bool) {i : P} (hi : i ∉ sched.faulty) :
    ∃ r b, phase2OutputsAt P₁ P₂ tStar sched x i r b := by
  classical
  have hex := huniv.termination sched hF x i hi
  let r₀ : ℕ := Nat.find hex
  have hne : P₂.output i (phase2State P₁ P₂ tStar sched x r₀ i) ≠ none := Nat.find_spec hex
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hne
  have hmin : ∀ r' < r₀, P₂.output i (phase2State P₁ P₂ tStar sched x r' i) = none :=
    fun r' hr' => not_not.mp (Nat.find_min hex hr')
  exact ⟨r₀, b, hb, hmin⟩

/-- **Active-processor lower bound in Appendix B (`main.tex:1201-1210`)**: for
`0 < f < n`, if `P₁` achieves crash-fault univalency for BA with `P₂`, then in at least one of the
two fault-free executions (`all-0` or `all-1`), at least `f / 2` correct processors send or receive
a message during `P₁`. -/
theorem thm_univalency_active_lower_bound {P S₁ S₂ M₁ M₂ : Type*} [Fintype P] [DecidableEq P]
    (P₁ : Protocol P S₁ (Option M₁)) (P₂ : CrashPhase2 P S₁ S₂ M₂) {f tStar : ℕ}
    (hf_lt : f < Fintype.card P)
    (huniv : AchievesCrashUnivalency P₁ P₂ f tStar) :
    let sched₀ : CrashSchedule P := ⟨∅, fun _ => 0, fun _ _ => false⟩
    f ≤ 2 * (crashActiveProcessors P₁ sched₀ (fun _ => false) tStar).card ∨
    f ≤ 2 * (crashActiveProcessors P₁ sched₀ (fun _ => true) tStar).card := by
  classical
  intro sched₀
  by_contra hcontra
  push Not at hcontra
  let x₀ : P → Bool := fun _ => false
  let x₁ : P → Bool := fun _ => true
  let A : Finset P :=
    crashActiveProcessors P₁ sched₀ x₀ tStar ∪ crashActiveProcessors P₁ sched₀ x₁ tStar
  have hA_lt_f : A.card < f := by
    have h1 : A.card ≤ (crashActiveProcessors P₁ sched₀ x₀ tStar).card +
        (crashActiveProcessors P₁ sched₀ x₁ tStar).card := card_union_le _ _
    dsimp only [x₀, x₁] at h1
    omega
  -- Processors outside `A` neither send nor receive any message during `P₁` in `x₀` or `x₁`.
  have hsilent_x0 : ∀ p ∉ A, ∀ r < tStar, ∀ q : P,
      crashSent P₁ sched₀ x₀ r p q = none ∧ crashSent P₁ sched₀ x₀ r q p = none := by
    intro p hp r hr q
    have hp0 : p ∉ crashActiveProcessors P₁ sched₀ x₀ tStar := fun h => hp (mem_union_left _ h)
    constructor <;> by_contra hne <;> apply hp0 <;>
      simp only [crashActiveProcessors, mem_filter, mem_univ, true_and, sched₀, notMem_empty,
        not_false_eq_true]
    · exact ⟨r, Finset.mem_range.mpr hr, q, Or.inl hne⟩
    · exact ⟨r, Finset.mem_range.mpr hr, q, Or.inr hne⟩
  have hsilent_x1 : ∀ p ∉ A, ∀ r < tStar, ∀ q : P,
      crashSent P₁ sched₀ x₁ r p q = none ∧ crashSent P₁ sched₀ x₁ r q p = none := by
    intro p hp r hr q
    have hp1 : p ∉ crashActiveProcessors P₁ sched₀ x₁ tStar := fun h => hp (mem_union_right _ h)
    constructor <;> by_contra hne <;> apply hp1 <;>
      simp only [crashActiveProcessors, mem_filter, mem_univ, true_and, sched₀, notMem_empty,
        not_false_eq_true]
    · exact ⟨r, Finset.mem_range.mpr hr, q, Or.inl hne⟩
    · exact ⟨r, Finset.mem_range.mpr hr, q, Or.inr hne⟩
  -- Schedule `schedA`: processors in `A` crash at round `0` without sending any messages.
  let schedA : CrashSchedule P := ⟨A, fun _ => 0, fun _ _ => false⟩
  have hA_le_f : schedA.faulty.card ≤ f := by simp only [schedA]; omega
  -- Silence lemma (`main.tex:1205`): for EVERY input `x`, under `schedA`, zero messages are sent
  -- during `P₁`, and each `p ∉ A` has the exact same `P₁` state as in `sched₀` on `all-(x p)`.
  have hsilence : ∀ (x : P → Bool) (r : ℕ), r ≤ tStar →
      ∀ p ∉ A, crashState P₁ schedA x r p =
        if x p then crashState P₁ sched₀ x₁ r p else crashState P₁ sched₀ x₀ r p := by
    intro x r
    induction r with
    | zero =>
      intro _ p _
      cases hxp : x p <;> simp [x₀, x₁, hxp]
    | succ r ih =>
      intro hr p hpA
      have hrlt : r < tStar := Nat.lt_of_succ_le hr
      have hprev := ih hrlt.le
      have hno_send : ∀ j i : P, crashSent P₁ schedA x r j i = none := by
        intro j i
        rw [crashSent_eq_ite]
        by_cases hjA : j ∈ A
        · have hnot : ¬ crashCanSend schedA r j i := by
            simp [crashCanSend_iff, schedA, hjA]
          rw [ite_eq_right hnot]
        · by_cases hji : j = i
          · subst hji; simp [crashCanSend_iff]
          · have hcs0 : crashCanSend sched₀ r j i := ⟨hji, Or.inl (by simp [sched₀])⟩
            rw [hprev j hjA]
            cases hxj : x j
            · have hs := (hsilent_x0 j hjA r hrlt i).1
              have hsend : P₁.send r j (crashState P₁ sched₀ x₀ r j) i = none := by
                simpa [crashSent_eq_ite, hcs0] using hs
              simp [hsend]
            · have hs := (hsilent_x1 j hjA r hrlt i).1
              have hsend : P₁.send r j (crashState P₁ sched₀ x₁ r j) i = none := by
                simpa [crashSent_eq_ite, hcs0] using hs
              simp [hsend]
      have hrecvA : (fun j => crashSent P₁ schedA x r j p) = fun _ => none :=
        funext fun j => hno_send j p
      have hrecv0 : (fun j => crashSent P₁ sched₀ x₀ r j p) = fun _ => none :=
        funext fun j => (hsilent_x0 p hpA r hrlt j).2
      have hrecv1 : (fun j => crashSent P₁ sched₀ x₁ r j p) = fun _ => none :=
        funext fun j => (hsilent_x1 p hpA r hrlt j).2
      simp only [crashState_succ, schedA, sched₀, hpA, notMem_empty, false_and, ↓reduceIte,
        hprev p hpA, hrecvA, hrecv0, hrecv1]
      cases x p <;> rfl
  -- Bivalency hybrid sequence over `B = univ \ A` (`main.tex:1208`).
  let B : Finset P := univ \ A
  let L : List P := B.toList
  have hL_nodup : L.Nodup := Finset.nodup_toList B
  have hL_len : L.length = B.card := Finset.length_toList B
  have hB_card : B.card = Fintype.card P - A.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, card_univ]
  have hB_pos : 0 < B.card := by omega
  let xHyb (m : ℕ) : P → Bool := fun p => decide (p ∈ L.take m)
  -- Choose the unique univalent value `val m` for each `(schedA, xHyb m)`.
  have hval_ex : ∀ m : ℕ, ∃ v : Bool, ∀ (sched : CrashSchedule P), sched.faulty.card ≤ f →
      CrashSchedulesAgreeBefore tStar schedA sched →
      ∀ i ∉ sched.faulty, ∀ r b, phase2OutputsAt P₁ P₂ tStar sched (xHyb m) i r b → b = v :=
    fun m => huniv.univalency schedA hA_le_f (xHyb m)
  let val (m : ℕ) : Bool := Classical.choose (hval_ex m)
  have hval_spec : ∀ m (sched : CrashSchedule P), sched.faulty.card ≤ f →
      CrashSchedulesAgreeBefore tStar schedA sched →
      ∀ i ∉ sched.faulty, ∀ r b,
        phase2OutputsAt P₁ P₂ tStar sched (xHyb m) i r b → b = val m :=
    fun m => Classical.choose_spec (hval_ex m)
  have hAgreeRefl : CrashSchedulesAgreeBefore tStar schedA schedA :=
    ⟨fun _ _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
  obtain ⟨qB, hqB⟩ := Finset.card_pos.mp hB_pos
  have hqB_notA : qB ∉ A := (mem_sdiff.mp hqB).2
  have hval0 : val 0 = false := by
    obtain ⟨r, b, hout⟩ := exists_phase2OutputsAt huniv hA_le_f (xHyb 0) hqB_notA
    have h1 := hval_spec 0 schedA hA_le_f hAgreeRefl qB hqB_notA r b hout
    have h2 := huniv.validity schedA hA_le_f (xHyb 0) false (fun _ _ => by simp [xHyb])
      qB hqB_notA r b hout
    exact h1.symm.trans h2
  have hvalK : val L.length = true := by
    obtain ⟨r, b, hout⟩ := exists_phase2OutputsAt huniv hA_le_f (xHyb L.length) hqB_notA
    have h1 := hval_spec L.length schedA hA_le_f hAgreeRefl qB hqB_notA r b hout
    have h2 := huniv.validity schedA hA_le_f (xHyb L.length) true (fun i hi => by
      have hiB : i ∈ B := mem_sdiff.mpr ⟨mem_univ i, hi⟩
      have hiL : i ∈ L := (Finset.mem_toList).mpr hiB
      simp [xHyb, hiL]) qB hqB_notA r b hout
    exact h1.symm.trans h2
  obtain ⟨m, hm_lt, hval_m, hval_m1⟩ := exists_transition_bool val hval0 hvalK
  -- Let `pStar = L[m]` be the unique processor whose input changes at step `m`.
  let pStar : P := L[m]'hm_lt
  have hpStar_B : pStar ∈ B := (Finset.mem_toList).mp (List.getElem_mem hm_lt)
  have hpStar_notA : pStar ∉ A := (mem_sdiff.mp hpStar_B).2
  have hhyb_eq : ∀ q : P, q ≠ pStar → xHyb m q = xHyb (m + 1) q := by
    intro q hqne
    have htake : L.take (m + 1) = L.take m ++ [pStar] := List.take_succ_eq_append_getElem hm_lt
    simp only [xHyb, htake, List.mem_append, List.mem_singleton, hqne, or_false]
  -- Extended schedule `schedExt`: `A` crashes at round `0`, and `pStar` crashes at round `tStar`
  -- (immediately after `P₁` completes), respecting `|F| = |A| + 1 ≤ f` (`main.tex:1210`).
  let Fext : Finset P := insert pStar A
  let schedExt : CrashSchedule P :=
    ⟨Fext, fun j => if j ∈ A then 0 else tStar, fun _ _ => false⟩
  have hFext_card : schedExt.faulty.card ≤ f := by
    simp only [schedExt, Fext, card_insert_of_notMem hpStar_notA]
    omega
  have hAgreeExt : CrashSchedulesAgreeBefore tStar schedA schedExt := by
    constructor
    · intro r hr j i
      simp only [crashCanSend_iff, schedA, schedExt, Fext, mem_insert, not_or]
      constructor
      · rintro ⟨hji, hj | hlt | ⟨_, hfl⟩⟩
        · refine ⟨hji, ?_⟩
          by_cases hjp : j = pStar
          · exact Or.inr (Or.inl (by simp [hjp, hpStar_notA, hr]))
          · exact Or.inl ⟨hjp, hj⟩
        · omega
        · cases hfl
      · rintro ⟨hji, ⟨_, hj⟩ | hlt | ⟨_, hfl⟩⟩
        · exact ⟨hji, Or.inl hj⟩
        · by_cases hjA : j ∈ A
          · simp [hjA] at hlt
          · exact ⟨hji, Or.inl hjA⟩
        · cases hfl
    · intro r hr i
      simp only [schedA, schedExt, Fext, mem_insert]
      constructor
      · intro ⟨hiA, _⟩; exact ⟨Or.inr hiA, by simp [hiA]⟩
      · rintro ⟨rfl | hiA, hle⟩
        · simp [hpStar_notA] at hle; omega
        · exact ⟨hiA, by omega⟩
  -- All processors outside `Fext` have identical `P₂` states in `(schedExt, xHyb m)` and
  -- `(schedExt, xHyb (m + 1))`!
  have hp2_eq : ∀ r : ℕ, ∀ q ∉ Fext,
      phase2State P₁ P₂ tStar schedExt (xHyb m) r q =
      phase2State P₁ P₂ tStar schedExt (xHyb (m + 1)) r q := by
    intro r
    induction r with
    | zero =>
      intro q hq
      have hqA : q ∉ A := fun h => hq (mem_insert_of_mem h)
      have hqp : q ≠ pStar := fun h => hq (h ▸ mem_insert_self pStar A)
      simp only [phase2State]
      congr 1
      rw [← crashState_eq_of_agreeBefore P₁ hAgreeExt (xHyb m) tStar le_rfl q,
        ← crashState_eq_of_agreeBefore P₁ hAgreeExt (xHyb (m + 1)) tStar le_rfl q,
        hsilence (xHyb m) tStar le_rfl q hqA, hsilence (xHyb (m + 1)) tStar le_rfl q hqA,
        hhyb_eq q hqp]
    | succ r ih =>
      intro q hq
      simp only [phase2State, schedExt, hq, false_and, ↓reduceIte, ih q hq]
      congr 1
      funext j
      by_cases hjF : j ∈ Fext
      · have hnot : ¬ crashCanSend schedExt (tStar + r) j q := by
          simp only [crashCanSend_iff, schedExt, hjF, not_true_eq_false, false_or]
          rintro ⟨_, hlt | ⟨_, hfl⟩⟩
          · split_ifs at hlt <;> omega
          · cases hfl
        rw [ite_eq_right hnot, ite_eq_right hnot]
      · rw [ih j hjF]
  -- Pick any correct `q₀ ∉ Fext` (since `|Fext| ≤ f < n`) to obtain `false = true`.
  have hFext_lt : Fext.card < (univ : Finset P).card := by
    rw [card_univ]; exact lt_of_le_of_lt hFext_card hf_lt
  obtain ⟨q₀, _, hq₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hFext_lt
  obtain ⟨r₀, b₀, hout₀⟩ := exists_phase2OutputsAt huniv hFext_card (xHyb m) hq₀
  have hb₀_false : b₀ = false :=
    (hval_spec m schedExt hFext_card hAgreeExt q₀ hq₀ r₀ b₀ hout₀).trans hval_m
  have hout₁ : phase2OutputsAt P₁ P₂ tStar schedExt (xHyb (m + 1)) q₀ r₀ b₀ := by
    refine ⟨?_, fun r' hr' => ?_⟩
    · rw [← hp2_eq r₀ q₀ hq₀]; exact hout₀.1
    · rw [← hp2_eq r' q₀ hq₀]; exact hout₀.2 r' hr'
  have hb₀_true : b₀ = true :=
    (hval_spec (m + 1) schedExt hFext_card hAgreeExt q₀ hq₀ r₀ b₀ hout₁).trans hval_m1
  rw [hb₀_false] at hb₀_true
  cases hb₀_true

/-- **Appendix B Lower Bound (`main.tex:1193-1211`)**: in the crash-fault setting with
`0 < f < n`, any protocol `P₁` achieving univalency for BA with a dissemination phase `P₂` has
message complexity `Ω(f)` (explicitly, there exists a fault-free execution sending at least `f / 4`
messages). -/
theorem thm_univalency_lower_bound {P S₁ S₂ M₁ M₂ : Type*} [Fintype P] [DecidableEq P]
    (P₁ : Protocol P S₁ (Option M₁)) (P₂ : CrashPhase2 P S₁ S₂ M₂) {f tStar : ℕ}
    (hf_lt : f < Fintype.card P)
    (huniv : AchievesCrashUnivalency P₁ P₂ f tStar) :
    ∃ (sched : CrashSchedule P) (x : P → Bool), sched.faulty.card ≤ f ∧
      f ≤ 4 * crashCorrectMessagesSent P₁ sched x tStar := by
  classical
  let sched₀ : CrashSchedule P := ⟨∅, fun _ => 0, fun _ _ => false⟩
  have hactive_le : ∀ x : P → Bool,
      (crashActiveProcessors P₁ sched₀ x tStar).card ≤
        2 * crashCorrectMessagesSent P₁ sched₀ x tStar := by
    intro x
    let Ssend : Finset P :=
      univ.filter (fun p : P => ∃ r ∈ Finset.range tStar, ∃ q : P,
        crashSent P₁ sched₀ x r p q ≠ none)
    let Srecv : Finset P :=
      univ.filter (fun p : P => ∃ r ∈ Finset.range tStar, ∃ q : P,
        crashSent P₁ sched₀ x r q p ≠ none)
    have hsub : crashActiveProcessors P₁ sched₀ x tStar ⊆ Ssend ∪ Srecv := by
      intro p hp
      simp only [crashActiveProcessors, mem_filter, mem_univ, true_and] at hp
      obtain ⟨_, r, hr, q, h | h⟩ := hp
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ p, r, hr, q, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ p, r, hr, q, h⟩)
    have hfilt : univ.filter (fun j : P => j ∉ sched₀.faulty) = univ := by
      ext j; simp [sched₀]
    have hsend_le : Ssend.card ≤ crashCorrectMessagesSent P₁ sched₀ x tStar := by
      rw [crashCorrectMessagesSent_eq_sum, hfilt]
      have hcomm : ∑ r ∈ Finset.range tStar, ∑ j : P, ∑ i : P,
            msgCount (crashSent P₁ sched₀ x r j i) =
          ∑ j : P, ∑ r ∈ Finset.range tStar, ∑ i : P,
            msgCount (crashSent P₁ sched₀ x r j i) := Finset.sum_comm
      rw [hcomm]
      calc Ssend.card = ∑ _p ∈ Ssend, (1 : ℕ) := by simp
        _ ≤ ∑ p ∈ Ssend, ∑ r ∈ Finset.range tStar, ∑ i : P,
              msgCount (crashSent P₁ sched₀ x r p i) := by
            refine Finset.sum_le_sum fun p hp => ?_
            obtain ⟨r, hr, q, hne⟩ := (mem_filter.mp hp).2
            have hmc : 1 ≤ msgCount (crashSent P₁ sched₀ x r p q) := by
              cases h : crashSent P₁ sched₀ x r p q with
              | none => exact (hne h).elim
              | some _ => simp
            have h1 := Finset.single_le_sum (f := fun i => msgCount (crashSent P₁ sched₀ x r p i))
              (fun _ _ => Nat.zero_le _) (mem_univ q)
            have h2 := Finset.single_le_sum
              (f := fun r' => ∑ i : P, msgCount (crashSent P₁ sched₀ x r' p i))
              (fun _ _ => Nat.zero_le _) hr
            omega
        _ ≤ ∑ j : P, ∑ r ∈ Finset.range tStar, ∑ i : P,
              msgCount (crashSent P₁ sched₀ x r j i) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hrecv_le : Srecv.card ≤ crashCorrectMessagesSent P₁ sched₀ x tStar := by
      rw [crashCorrectMessagesSent_eq_sum, hfilt]
      have hcomm : ∑ r ∈ Finset.range tStar, ∑ j : P, ∑ i : P,
            msgCount (crashSent P₁ sched₀ x r j i) =
          ∑ i : P, ∑ r ∈ Finset.range tStar, ∑ j : P,
            msgCount (crashSent P₁ sched₀ x r j i) := by
        calc ∑ r ∈ Finset.range tStar, ∑ j : P, ∑ i : P,
                msgCount (crashSent P₁ sched₀ x r j i)
            = ∑ r ∈ Finset.range tStar, ∑ i : P, ∑ j : P,
                msgCount (crashSent P₁ sched₀ x r j i) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ i : P, ∑ r ∈ Finset.range tStar, ∑ j : P,
                msgCount (crashSent P₁ sched₀ x r j i) := Finset.sum_comm
      rw [hcomm]
      calc Srecv.card = ∑ _p ∈ Srecv, (1 : ℕ) := by simp
        _ ≤ ∑ p ∈ Srecv, ∑ r ∈ Finset.range tStar, ∑ j : P,
              msgCount (crashSent P₁ sched₀ x r j p) := by
            refine Finset.sum_le_sum fun p hp => ?_
            obtain ⟨r, hr, q, hne⟩ := (mem_filter.mp hp).2
            have hmc : 1 ≤ msgCount (crashSent P₁ sched₀ x r q p) := by
              cases h : crashSent P₁ sched₀ x r q p with
              | none => exact (hne h).elim
              | some _ => simp
            have h1 := Finset.single_le_sum (f := fun j => msgCount (crashSent P₁ sched₀ x r j p))
              (fun _ _ => Nat.zero_le _) (mem_univ q)
            have h2 := Finset.single_le_sum
              (f := fun r' => ∑ j : P, msgCount (crashSent P₁ sched₀ x r' j p))
              (fun _ _ => Nat.zero_le _) hr
            omega
        _ ≤ ∑ i : P, ∑ r ∈ Finset.range tStar, ∑ j : P,
              msgCount (crashSent P₁ sched₀ x r j i) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hcard := (card_le_card hsub).trans (card_union_le Ssend Srecv)
    omega
  rcases thm_univalency_active_lower_bound P₁ P₂ hf_lt huniv with h0 | h1
  · exact ⟨sched₀, fun _ => false, by simp [sched₀], by linarith [hactive_le (fun _ => false)]⟩
  · exact ⟨sched₀, fun _ => true, by simp [sched₀], by linarith [hactive_le (fun _ => true)]⟩

/-! ### Joint non-vacuity witnesses for main specifications -/

/-- Non-degenerate joint-hypothesis witness for `SolvesEpsilonBA`: `basicPhaseKing` on `Fin 4`
with `f = 1`, `ε = 1/12`, `R = 6`. -/
theorem nonvacuity_solvesEpsilonBA :
    ∃ (S M : Type) (π : Protocol (Fin 4) S M),
      SolvesEpsilonBA π (1 / 12) 1 6 := by
  let leaders : Fin 2 ↪ Fin 4 :=
    ⟨fun k => ⟨k.val, by omega⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  refine ⟨GradecastState, Option Bool, basicPhaseKing 1 leaders,
    solvesEpsilonBA_of_solvesByzantineAgreement (by norm_num) (by simp; norm_num) (by simp)
      (basicPhaseKing_solvesByzantineAgreement (by simp) leaders)⟩

/-- Non-degenerate joint-hypothesis witness for `SolvesExtractableBA` and Proposition 4:
instantiating Theorem 2 (`thm_extractable_ba_all_f`) on `Fin 5` with `f = 1` and `ε = 1/12` yields
a finitely terminating authenticated Extractable BA protocol tolerating `f = 1` fault. -/
theorem nonvacuity_solvesExtractableBA :
    ∃ (S : Type) (R : ℕ) (π : Protocol (Fin 5) S (Option (AuthMsg (Fin 5))))
      (extract : Set (AuthMsg (Fin 5)) → Option Bool),
      SolvesExtractableBA π extract 1 R := by
  obtain ⟨_, _, h⟩ := thm_extractable_ba_all_f (ε := 1 / 12) (by norm_num) (by norm_num)
  obtain ⟨S, R, π, extract, hE, _⟩ := h 5 1 (by omega) (by norm_num)
  exact ⟨S, R, π, extract, hE⟩

/-- Non-degenerate joint-hypothesis witness for Appendix A (`thm_dissemination_lower_bound`):
on `Fin 4` with `f = 2` (`f + 1 < 4`), the 1-round all-to-all protocol satisfies `hrecv`. -/
theorem nonvacuity_dissemination_lower_bound :
    let π : Protocol (Fin 4) Bool (Option Bool) :=
      ⟨fun _ b => b, fun _ _ st _ => some st, fun _ _ st _ => st, fun _ st => st⟩
    2 + 1 < Fintype.card (Fin 4) ∧
    ∀ (sched : OmissionSchedule (Fin 4)), sched.faulty.card ≤ 2 →
      ∀ (x : Fin 4 → Bool) (i : Fin 4), i ∉ sched.faulty →
        ∃ r : ℕ, ∃ j : Fin 4, omissionRecv π sched x r j i ≠ none := by
  intro π
  refine ⟨by simp, fun sched hF x i hi => ?_⟩
  have hlt : (insert i sched.faulty).card < (univ : Finset (Fin 4)).card := by
    rw [card_insert_of_notMem hi, card_univ, Fintype.card_fin]; omega
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hji : j ≠ i := fun h => hj (by rw [h]; exact mem_insert_self i _)
  have hjF : j ∉ sched.faulty := fun h => hj (mem_insert_of_mem h)
  exact ⟨0, j, by simp [omissionRecv_eq_ite, omissionSent_eq_ite, hi, hji, hjF, π]⟩

/-- Non-degenerate joint-hypothesis witness for Appendix B (`AchievesCrashUnivalency` and
`thm_univalency_lower_bound`): 2-round FloodSet on `Fin 4` with `f = 1` (`0 < 1 < 4`),
`tStar = 2`. -/
theorem nonvacuity_achievesCrashUnivalency :
    0 < (1 : ℕ) ∧ (1 : ℕ) < Fintype.card (Fin 4) ∧
    ∃ (S₁ S₂ M₁ M₂ : Type) (P₁ : Protocol (Fin 4) S₁ (Option M₁))
      (P₂ : CrashPhase2 (Fin 4) S₁ S₂ M₂),
      AchievesCrashUnivalency P₁ P₂ 1 2 := by
  classical
  refine ⟨by omega, by simp, Finset (Fin 4 × Bool), Finset (Fin 4 × Bool),
    Finset (Fin 4 × Bool), Bool, ?_⟩
  let P₁ : Protocol (Fin 4) (Finset (Fin 4 × Bool)) (Option (Finset (Fin 4 × Bool))) :=
    { init := fun i b => {(i, b)}
      send := fun _ _ st _ => some st
      update := fun _ _ st m => st ∪ univ.biUnion (fun j => (m j).getD ∅)
      output := fun _ _ => false }
  let P₂ : CrashPhase2 (Fin 4) (Finset (Fin 4 × Bool)) (Finset (Fin 4 × Bool)) Bool :=
    { init := fun _ s => s
      send := fun _ _ _ _ => none
      update := fun _ _ s _ => s
      output := fun _ s => some
        (decide ((s.filter (fun p => p.2 = false)).card < (s.filter (fun p => p.2 = true)).card)) }
  refine ⟨P₁, P₂, ?_, ?_, ?_⟩
  · intro sched hF x i hi
    exact ⟨0, by simp [P₂]⟩
  · -- Univalency: after `tStar = 2` rounds of FloodSet with `|F| ≤ 1`, all correct processors
    -- hold the EXACT same state set `S*` (which depends only on `P₁`'s prefix).
    intro sched₁ hF₁ x
    have hcore : ∀ (sched : CrashSchedule (Fin 4)), sched.faulty.card ≤ 1 →
        ∀ i ∉ sched.faulty, ∀ j ∉ sched.faulty,
          crashState P₁ sched x 2 i = crashState P₁ sched x 2 j := by
      intro sched hF i hi j hj
      -- Helper: every pair in `crashState P₁ sched x r k` came from some `u`'s initial `(u, x u)`,
      -- and at `r = 1` every live `k` already has `(u, x u)` for all `u` that could send to `k`
      -- at round `0`.
      have hsub_le : ∀ (i j : Fin 4), i ∉ sched.faulty → j ∉ sched.faulty →
          crashState P₁ sched x 2 i ⊆ crashState P₁ sched x 2 j := by
        intro i j hi hj e he
        -- Trace `e ∈ state 2 i`: either `e ∈ state 1 i` or `e ∈ state 1 k` for some `k` sending
        -- to `i` at round `1`.
        have hi_step : crashState P₁ sched x 2 i =
            crashState P₁ sched x 1 i ∪
              univ.biUnion (fun k => (if crashCanSend sched 1 k i then
                some (crashState P₁ sched x 1 k) else none).getD ∅) := by
          simp [crashState_succ, crashSent_eq_ite, P₁, hi]
        have hj_step : crashState P₁ sched x 2 j =
            crashState P₁ sched x 1 j ∪
              univ.biUnion (fun k => (if crashCanSend sched 1 k j then
                some (crashState P₁ sched x 1 k) else none).getD ∅) := by
          simp [crashState_succ, crashSent_eq_ite, P₁, hj]
        -- Helper: any `k ∉ sched.faulty` has `state 1 k ⊆ state 2 j`.
        have hcorr_sub : ∀ k ∉ sched.faulty,
            crashState P₁ sched x 1 k ⊆ crashState P₁ sched x 2 j := by
          intro k hk
          rw [hj_step]
          by_cases hkj : k = j
          · subst hkj; exact subset_union_left
          · refine subset_trans ?_ subset_union_right
            intro y hy
            refine mem_biUnion.mpr ⟨k, mem_univ k, ?_⟩
            have hcs : crashCanSend sched 1 k j := ⟨hkj, Or.inl hk⟩
            simpa [hcs] using hy
        rw [hi_step, mem_union] at he
        rcases he with he1 | he2
        · exact hcorr_sub i hi he1
        · obtain ⟨k, _, hek⟩ := mem_biUnion.mp he2
          by_cases hcs : crashCanSend sched 1 k i
          · simp only [hcs, ↓reduceIte, Option.getD_some] at hek
            by_cases hkF : k ∈ sched.faulty
            · -- `k ∈ F` was STILL able to send at round `1`, so `sched.crashTime k ≥ 1`!
              -- Therefore at round `0`, `k` had NOT crashed (`0 < crashTime k`), AND every other
              -- processor `u ≠ k` is NOT in `F` (since `|F| ≤ 1`)! So EVERY processor sent its
              -- initial pair `(u, x u)` to EVERY other processor at round `0`!
              have hkt : 1 ≤ sched.crashTime k := by
                rcases hcs.2 with h | hlt | ⟨heq, _⟩
                · exact (h hkF).elim
                · omega
                · omega
              have hk_step : crashState P₁ sched x 1 k =
                  {(k, x k)} ∪ univ.biUnion (fun u => (if crashCanSend sched 0 u k then
                    some {(u, x u)} else none).getD ∅) := by
                have hnot : sched.crashTime k ≠ 0 := by omega
                simp [crashState_succ, crashSent_eq_ite, P₁, hnot]
              have he_init : ∃ u : Fin 4, e = (u, x u) := by
                rw [hk_step, mem_union] at hek
                rcases hek with h | h
                · exact ⟨k, mem_singleton.mp h⟩
                · obtain ⟨u, _, hu⟩ := mem_biUnion.mp h
                  split_ifs at hu
                  · exact ⟨u, mem_singleton.mp hu⟩
                  · simp at hu
              obtain ⟨u, rfl⟩ := he_init
              -- Since `u` can send to `j` at round `0` (either `u ∉ F` or `u = k` with
              -- `0 < crashTime k`), `(u, x u) ∈ state 1 j ⊆ state 2 j`!
              apply hcorr_sub j hj
              have hj1 : crashState P₁ sched x 1 j =
                  {(j, x j)} ∪ univ.biUnion (fun w => (if crashCanSend sched 0 w j then
                    some {(w, x w)} else none).getD ∅) := by
                simp [crashState_succ, crashSent_eq_ite, P₁, hj]
              rw [hj1, mem_union]
              by_cases huj : u = j
              · subst huj; exact Or.inl (mem_singleton_self _)
              · refine Or.inr (mem_biUnion.mpr ⟨u, mem_univ u, ?_⟩)
                have hcs0 : crashCanSend sched 0 u j := by
                  refine ⟨huj, ?_⟩
                  by_cases huF : u ∈ sched.faulty
                  · have huk : u = k := by
                      have hsub : ({u, k} : Finset (Fin 4)) ⊆ sched.faulty := by
                        intro z hz; simp only [mem_insert, mem_singleton] at hz
                        rcases hz with rfl | rfl <;> assumption
                      by_contra hne
                      have h2 : 2 ≤ sched.faulty.card := by
                        have := card_le_card hsub; rwa [card_pair hne] at this
                      omega
                    subst huk
                    exact Or.inr (Or.inl (by omega))
                  · exact Or.inl huF
                simp [hcs0]
            · exact hcorr_sub k hkF hek
          · simp [hcs] at hek
      exact Subset.antisymm (hsub_le i j hi hj) (hsub_le j i hj hi)
    -- Pick any correct `i₀ ∉ sched₁.faulty` (exists since `|F₁| ≤ 1 < 4`) to witness `v`.
    have hlt1 : sched₁.faulty.card < (univ : Finset (Fin 4)).card := by
      rw [card_univ, Fintype.card_fin]; omega
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt1
    let dec : Finset (Fin 4 × Bool) → Bool := fun s =>
      decide ((s.filter (fun p => p.2 = false)).card < (s.filter (fun p => p.2 = true)).card)
    refine ⟨dec (crashState P₁ sched₁ x 2 i₀), fun sched hF hagree i hi r b hout => ?_⟩
    have hr0 : r = 0 := by
      by_contra hne
      have h0 := hout.2 0 (Nat.pos_of_ne_zero hne)
      simp [P₂] at h0
    subst hr0
    have hb_eq : b = dec (crashState P₁ sched x 2 i) := by
      have hout1 := hout.1
      simp only [phase2State, P₂, Option.some.injEq] at hout1
      exact hout1.symm
    -- `crashState` at round `2` agrees between `sched` and `sched₁`!
    -- Pick a common processor `k` correct in BOTH `sched₁` and `sched` (`|F₁ ∪ F| ≤ 2 < 4`).
    have hlt2 : (sched₁.faulty ∪ sched.faulty).card < (univ : Finset (Fin 4)).card := by
      have := card_union_le sched₁.faulty sched.faulty
      rw [card_univ, Fintype.card_fin]; omega
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
    have hk1 : k ∉ sched₁.faulty := fun h => hk (mem_union_left _ h)
    have hk2 : k ∉ sched.faulty := fun h => hk (mem_union_right _ h)
    have h1 : crashState P₁ sched x 2 i = crashState P₁ sched x 2 k := hcore sched hF i hi k hk2
    have h2 : crashState P₁ sched x 2 k = crashState P₁ sched₁ x 2 k :=
      (crashState_eq_of_agreeBefore P₁ hagree x 2 le_rfl k).symm
    have h3 : crashState P₁ sched₁ x 2 k = crashState P₁ sched₁ x 2 i₀ :=
      hcore sched₁ hF₁ k hk1 i₀ hi₀
    rw [hb_eq, h1, h2, h3]
  · -- Validity: every correct `i` holds `(u, b₀)` for all `≥ 3` correct `u` and at most `1` faulty
    -- pair `(c, x c)`, so the strict majority bit in `crashState P₁ sched x 2 i` is `b₀`.
    intro sched hF x b₀ hb₀ i hi r b hout
    have hr0 : r = 0 := by
      by_contra hne
      have h0 := hout.2 0 (Nat.pos_of_ne_zero hne)
      simp [P₂] at h0
    subst hr0
    let S := crashState P₁ sched x 2 i
    have hb_eq : b = decide
        ((S.filter (fun p => p.2 = false)).card < (S.filter (fun p => p.2 = true)).card) := by
      have hout1 := hout.1
      simp only [phase2State, P₂, Option.some.injEq] at hout1
      exact hout1.symm
    have hcorr_in : ∀ u ∉ sched.faulty, (u, b₀) ∈ S := by
      intro u hu
      have hi2 : S = crashState P₁ sched x 1 i ∪
          univ.biUnion (fun k => (if crashCanSend sched 1 k i then
            some (crashState P₁ sched x 1 k) else none).getD ∅) := by
        simp [S, crashState_succ, crashSent_eq_ite, P₁, hi]
      rw [hi2, mem_union]
      left
      have hi1 : crashState P₁ sched x 1 i = {(i, x i)} ∪
          univ.biUnion (fun k => (if crashCanSend sched 0 k i then
            some {(k, x k)} else none).getD ∅) := by
        simp [crashState_succ, crashSent_eq_ite, P₁, hi]
      rw [hi1, mem_union]
      by_cases hui : u = i
      · subst hui; left; simp [hb₀ u hu]
      · right
        refine mem_biUnion.mpr ⟨u, mem_univ u, ?_⟩
        have hcs : crashCanSend sched 0 u i := ⟨hui, Or.inl hu⟩
        simp [hcs, hb₀ u hu]
    have hvalid_pair : ∀ e ∈ S, e.2 = x e.1 := by
      have hinv : ∀ r : ℕ, ∀ p : Fin 4, ∀ e ∈ crashState P₁ sched x r p, e.2 = x e.1 := by
        intro r
        induction r with
        | zero =>
          intro p e he
          simp only [crashState_zero, P₁, mem_singleton] at he
          subst he; rfl
        | succ r ih =>
          intro p e he
          simp only [crashState_succ, crashSent_eq_ite] at he
          split_ifs at he
          · exact ih p e he
          · simp only [P₁, mem_union, mem_biUnion, mem_univ, true_and] at he
            rcases he with h1 | ⟨k, hk⟩
            · exact ih p e h1
            · split_ifs at hk
              · exact ih k e hk
              · simp at hk
      exact hinv 2 i
    have hge3 : 3 ≤ (S.filter (fun p => p.2 = b₀)).card := by
      have hsub : (univ.filter (fun u : Fin 4 => u ∉ sched.faulty)).map
          ⟨fun u => (u, b₀), fun _ _ h => (Prod.mk.inj h).1⟩ ⊆ S.filter (fun p => p.2 = b₀) := by
        intro e he
        simp only [mem_map, mem_filter, mem_univ, true_and] at he ⊢
        rcases he with ⟨u, hu, rfl⟩
        exact ⟨hcorr_in u hu, rfl⟩
      have hcard_corr : 3 ≤ (univ.filter (fun u : Fin 4 => u ∉ sched.faulty)).card := by
        have h1 : univ.filter (fun u : Fin 4 => u ∉ sched.faulty) = univ \ sched.faulty := by
          ext u; simp
        have h2 := card_sdiff_add_card_eq_card (subset_univ sched.faulty)
        rw [← h1, card_univ, Fintype.card_fin] at h2
        omega
      have h1 := card_le_card hsub
      rw [card_map] at h1
      omega
    have hle1 : (S.filter (fun p => p.2 = !b₀)).card ≤ 1 := by
      have hsub : S.filter (fun p => p.2 = !b₀) ⊆
          sched.faulty.map ⟨fun u => (u, !b₀), fun _ _ h => (Prod.mk.inj h).1⟩ := by
        intro e he
        simp only [mem_filter, mem_map] at he ⊢
        refine ⟨e.1, ?_, Prod.ext rfl he.2.symm⟩
        by_contra hnot
        have h1 := hvalid_pair e he.1
        rw [hb₀ e.1 hnot] at h1
        rw [he.2] at h1
        cases b₀ <;> simp at h1
      have h1 := card_le_card hsub
      rw [card_map] at h1
      omega
    rw [hb_eq]
    cases b₀
    · simp only [Bool.not_false] at hle1
      simp only [decide_eq_false_iff_not, not_lt]
      omega
    · simp only [Bool.not_true] at hle1
      simp only [decide_eq_true_eq]
      omega

end Papers.arxiv_2602_05356
