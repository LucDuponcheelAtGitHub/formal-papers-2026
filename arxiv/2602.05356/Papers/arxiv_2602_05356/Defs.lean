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

public import CslibFrontier.Computability.Distributed.Byzantine.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic

/-!
# Model and Definitions for `arXiv:2602.05356`

This module defines the synchronous distributed computing models and agreement specifications
from Section 2 (`main.tex:147-265`) of Andrew Lewis-Pye,
*Reaching Univalency with Subquadratic Communication* (`arXiv:2602.05356`), building directly on
`Cslib.Distributed.Byzantine.Protocol` from `CslibFrontier`.

## Main definitions

* `Papers.arxiv_2602_05356.msgCount`, `bitCost`, `correctMessagesSent`, `correctBitsSent`:
  message and bit complexity accounting for `Option`-valued synchronous point-to-point protocols.
* `Papers.arxiv_2602_05356.SolvesEpsilonBA`: `ε`-Byzantine Agreement (`main.tex:217-222`).
* `Papers.arxiv_2602_05356.AuthMsg`, `AuthAllowable`, `WellSigned`: idealized unforgeable
  signature model (`main.tex:166-170`).
* `Papers.arxiv_2602_05356.OptionPrefix`, `ExtractableBA`, `FinitelyTerminatingExtractableBA`:
  Extractable Byzantine Agreement (`main.tex:245-265`).
* `Papers.arxiv_2602_05356.OmissionSchedule`, `omissionState`, `omissionCorrectMessagesSent`:
  synchronous omission-fault executions (`main.tex:178`).
* `Papers.arxiv_2602_05356.CrashSchedule`, `crashState`, `crashCorrectMessagesSent`:
  synchronous crash-fault executions (`main.tex:176`).

## Main results

* `Papers.arxiv_2602_05356.AuthAllowable.exists_origin_of_mem_signedSubmsgs`: signature
  provenance in the authenticated model.
-/

public section

namespace Papers.arxiv_2602_05356

open Cslib.Distributed.Byzantine

/-! ### Message and bit complexity accounting -/

/-- Number of messages represented by an optional channel transmission (`0` for silence, `1` for a
sent message). -/
@[expose] def msgCount {M : Type*} : Option M → ℕ
  | none => 0
  | some _ => 1

/-- Bit length of an optional bit-string transmission (`0` for silence, `max 1 bs.length` for a
sent message so that no non-silent transmission has zero bit cost). -/
@[expose] def bitCost : Option (List Bool) → ℕ
  | none => 0
  | some bs => max 1 bs.length

@[simp]
theorem msgCount_none {M : Type*} : msgCount (none : Option M) = 0 := rfl

@[simp]
theorem msgCount_some {M : Type*} (m : M) : msgCount (some m) = 1 := rfl

@[simp]
theorem bitCost_none : bitCost none = 0 := rfl

@[simp]
theorem bitCost_some (bs : List Bool) : bitCost (some bs) = max 1 bs.length := rfl

/-- Total number of messages sent by all correct processors over rounds `0, ..., R - 1` of a
synchronous Byzantine execution. -/
@[expose] def correctMessagesSent {P S M : Type*} [Fintype P] [DecidableEq P]
    (π : Protocol P S (Option M)) (F : Finset P) (adv : ℕ → P → P → Option M)
    (x : P → Bool) (R : ℕ) : ℕ :=
  ∑ r ∈ Finset.range R, ∑ i ∈ Finset.univ.filter (· ∉ F), ∑ j : P,
    msgCount (π.send r i (π.state F adv x r i) j)

/-- Total number of bits sent by all correct processors over rounds `0, ..., R - 1` of a
synchronous Byzantine execution with bit-string messages. -/
@[expose] def correctBitsSent {P S : Type*} [Fintype P] [DecidableEq P]
    (π : Protocol P S (Option (List Bool))) (F : Finset P) (adv : ℕ → P → P → Option (List Bool))
    (x : P → Bool) (R : ℕ) : ℕ :=
  ∑ r ∈ Finset.range R, ∑ i ∈ Finset.univ.filter (· ∉ F), ∑ j : P,
    bitCost (π.send r i (π.state F adv x r i) j)

/-- Sum expansion of `correctBitsSent`. -/
theorem correctBitsSent_eq_sum {P S : Type*} [Fintype P] [DecidableEq P]
    (π : Protocol P S (Option (List Bool))) (F : Finset P) (adv : ℕ → P → P → Option (List Bool))
    (x : P → Bool) (R : ℕ) :
    correctBitsSent π F adv x R =
      ∑ r ∈ Finset.range R, ∑ i ∈ Finset.univ.filter (· ∉ F), ∑ j : P,
        bitCost (π.send r i (π.state F adv x r i) j) := rfl

/-! ### `ε`-Byzantine Agreement -/

/-- A synchronous protocol `π` solves `ε`-Byzantine Agreement against at most `f` Byzantine faults
in `R` rounds (`main.tex:217-222`).

Termination is enforced by reading outputs after the fixed finite round bound `R`. For every
execution with `|F| ≤ f`, there exist a value `v : Bool` and an exceptional set `X` of correct
processors with `|X| < n * ε` such that all correct processors outside `X` output `v`, and
whenever fewer than `n * ε` correct processors have input differing from `b`, `v = b`. -/
structure SolvesEpsilonBA {P S M : Type*} [Fintype P] [DecidableEq P]
    (π : Protocol P S M) (ε : ℝ) (f R : ℕ) : Prop where
  /-- Combined `ε`-Agreement and `ε`-Validity bound to the same agreed value `v`. -/
  agreement_and_validity :
    ∀ (F : Finset P), F.card ≤ f → ∀ (adv : ℕ → P → P → M) (x : P → Bool),
      ∃ (v : Bool) (X : Finset P),
        (∀ p ∈ X, p ∉ F) ∧
        (X.card : ℝ) < (Fintype.card P : ℝ) * ε ∧
        (∀ p ∉ F, p ∉ X → π.decision F adv x R p = v) ∧
        (∀ b : Bool,
          ((Finset.univ.filter (fun p => p ∉ F ∧ x p ≠ b)).card : ℝ) <
            (Fintype.card P : ℝ) * ε → v = b)

/-! ### Idealized authenticated model (`main.tex:166-170`) -/

/-- Idealized authenticated messages over processor set `P`: raw bit strings, signed messages
`⟨m⟩_i`, and finite bundles of authenticated messages. -/
inductive AuthMsg (P : Type*) : Type _ where
  /-- An unsigned bit string. -/
  | raw (bits : List Bool) : AuthMsg P
  /-- Message `body` signed by processor `signer` (`⟨body⟩_signer`). -/
  | signed (signer : P) (body : AuthMsg P) : AuthMsg P
  /-- A finite bundle of authenticated messages sent together in one transmission. -/
  | bundle (msgs : List (AuthMsg P)) : AuthMsg P

/-- All `(signer, body)` signed submessages contained in an authenticated message. -/
@[expose] def AuthMsg.signedSubmsgs {P : Type*} : AuthMsg P → List (P × AuthMsg P)
  | .raw _ => []
  | .signed i m => (i, m) :: m.signedSubmsgs
  | .bundle ms => ms.flatMap signedSubmsgs

@[simp]
theorem AuthMsg.signedSubmsgs_raw {P : Type*} (bs : List Bool) :
    (AuthMsg.raw bs : AuthMsg P).signedSubmsgs = [] := by
  simp [AuthMsg.signedSubmsgs]

@[simp]
theorem AuthMsg.signedSubmsgs_signed {P : Type*} (i : P) (m : AuthMsg P) :
    (AuthMsg.signed i m).signedSubmsgs = (i, m) :: m.signedSubmsgs := by
  simp [AuthMsg.signedSubmsgs]

@[simp]
theorem AuthMsg.signedSubmsgs_bundle {P : Type*} (ms : List (AuthMsg P)) :
    (AuthMsg.bundle ms).signedSubmsgs = ms.flatMap AuthMsg.signedSubmsgs := by
  simp [AuthMsg.signedSubmsgs]

/-- Bit cost of an authenticated message. Following `main.tex:278`, signing a message preserves
its payload bit cost (so a signed bit `⟨b⟩_i` costs `1` bit). -/
@[expose] def AuthMsg.bitCost {P : Type*} : AuthMsg P → ℕ
  | .raw bs => max 1 bs.length
  | .signed _ m => m.bitCost
  | .bundle ms => max 1 (ms.map bitCost).sum

@[simp]
theorem AuthMsg.bitCost_raw {P : Type*} (bs : List Bool) :
    (AuthMsg.raw bs : AuthMsg P).bitCost = max 1 bs.length := by
  simp [AuthMsg.bitCost]

@[simp]
theorem AuthMsg.bitCost_signed {P : Type*} (i : P) (m : AuthMsg P) :
    (AuthMsg.signed i m).bitCost = m.bitCost := by
  simp [AuthMsg.bitCost]

@[simp]
theorem AuthMsg.bitCost_bundle {P : Type*} (ms : List (AuthMsg P)) :
    (AuthMsg.bundle ms).bitCost = max 1 (ms.map AuthMsg.bitCost).sum := by
  simp [AuthMsg.bitCost]

/-- Bit cost of an optional authenticated transmission (`0` when no message is sent). -/
@[expose] def optAuthBitCost {P : Type*} : Option (AuthMsg P) → ℕ
  | none => 0
  | some m => m.bitCost

@[simp]
theorem optAuthBitCost_none {P : Type*} : optAuthBitCost (none : Option (AuthMsg P)) = 0 := rfl

@[simp]
theorem optAuthBitCost_some {P : Type*} (m : AuthMsg P) :
    optAuthBitCost (some m) = m.bitCost := rfl

/-- Signed submessages contained in an optional authenticated transmission. -/
@[expose] def optSignedSubmsgs {P : Type*} : Option (AuthMsg P) → List (P × AuthMsg P)
  | none => []
  | some m => m.signedSubmsgs

@[simp]
theorem optSignedSubmsgs_none {P : Type*} :
    optSignedSubmsgs (none : Option (AuthMsg P)) = [] := rfl

@[simp]
theorem optSignedSubmsgs_some {P : Type*} (m : AuthMsg P) :
    optSignedSubmsgs (some m) = m.signedSubmsgs := rfl

/-- Message sent by processor `j` to processor `i` in round `r` under Byzantine fault set `F`
and adversary table `adv`. -/
@[expose] def sentAt {P S M : Type*} [DecidableEq P]
    (π : Protocol P S M) (F : Finset P) (adv : ℕ → P → P → M) (x : P → Bool)
    (r : ℕ) (j i : P) : M :=
  if j ∈ F then adv r j i else π.send r j (π.state F adv x r j) i

/-- Conditional characterization of `sentAt`. -/
theorem sentAt_eq_ite {P S M : Type*} [DecidableEq P]
    (π : Protocol P S M) (F : Finset P) (adv : ℕ → P → P → M) (x : P → Bool)
    (r : ℕ) (j i : P) :
    sentAt π F adv x r j i = if j ∈ F then adv r j i else π.send r j (π.state F adv x r j) i :=
  rfl

@[simp]
theorem sentAt_of_mem {P S M : Type*} [DecidableEq P]
    (π : Protocol P S M) (F : Finset P) (adv : ℕ → P → P → M) (x : P → Bool)
    (r : ℕ) {j : P} (hj : j ∈ F) (i : P) :
    sentAt π F adv x r j i = adv r j i := by
  simp [sentAt, hj]

@[simp]
theorem sentAt_of_notMem {P S M : Type*} [DecidableEq P]
    (π : Protocol P S M) (F : Finset P) (adv : ℕ → P → P → M) (x : P → Bool)
    (r : ℕ) {j : P} (hj : j ∉ F) (i : P) :
    sentAt π F adv x r j i = π.send r j (π.state F adv x r j) i := by
  simp [sentAt, hj]

/-- Total bits sent by correct processors over rounds `0, ..., R - 1` of an authenticated
protocol execution. -/
@[expose] def authCorrectBitsSent {P S : Type*} [Fintype P] [DecidableEq P]
    (π : Protocol P S (Option (AuthMsg P))) (F : Finset P)
    (adv : ℕ → P → P → Option (AuthMsg P)) (x : P → Bool) (R : ℕ) : ℕ :=
  ∑ r ∈ Finset.range R, ∑ i ∈ Finset.univ.filter (· ∉ F), ∑ j : P,
    optAuthBitCost (π.send r i (π.state F adv x r i) j)

/-- Sum expansion of `authCorrectBitsSent`. -/
theorem authCorrectBitsSent_eq_sum {P S : Type*} [Fintype P] [DecidableEq P]
    (π : Protocol P S (Option (AuthMsg P))) (F : Finset P)
    (adv : ℕ → P → P → Option (AuthMsg P)) (x : P → Bool) (R : ℕ) :
    authCorrectBitsSent π F adv x R =
      ∑ r ∈ Finset.range R, ∑ i ∈ Finset.univ.filter (· ∉ F), ∑ j : P,
        optAuthBitCost (π.send r i (π.state F adv x r i) j) := rfl

/-- Unforgeability condition for an execution `(F, adv, x)` of an authenticated protocol
(`main.tex:169`): no processor `j` (correct or faulty) may send any message containing `⟨m⟩_k`
with `k ≠ j` at round `r` unless `j` received a message containing `⟨m⟩_k` in some strictly
earlier round `r' < r`. -/
@[expose] def AuthAllowable {P S : Type*} [DecidableEq P]
    (π : Protocol P S (Option (AuthMsg P))) (F : Finset P)
    (adv : ℕ → P → P → Option (AuthMsg P)) (x : P → Bool) : Prop :=
  ∀ (r : ℕ) (j i : P) (k : P) (m : AuthMsg P),
    (k, m) ∈ optSignedSubmsgs (sentAt π F adv x r j i) →
    k ≠ j →
    ∃ r' < r, ∃ s : P, (k, m) ∈ optSignedSubmsgs (sentAt π F adv x r' s j)

/-- An adversarial strategy `adv` is unforgeable against `(π, F, x)` when every signature of
another processor sent by a faulty `j ∈ F` was received by `j` in an earlier round. -/
@[expose] def AdvUnforgeable {P S : Type*} [DecidableEq P]
    (π : Protocol P S (Option (AuthMsg P))) (F : Finset P)
    (adv : ℕ → P → P → Option (AuthMsg P)) (x : P → Bool) : Prop :=
  ∀ (r : ℕ) (j : P), j ∈ F → ∀ (i k : P) (m : AuthMsg P),
    (k, m) ∈ optSignedSubmsgs (adv r j i) →
    k ≠ j →
    ∃ r' < r, ∃ s : P, (k, m) ∈ optSignedSubmsgs (sentAt π F adv x r' s j)

/-- A protocol `π` is well-signed if correct processors obey the unforgeability rule in every
execution. -/
@[expose] def WellSigned {P S : Type*} [DecidableEq P]
    (π : Protocol P S (Option (AuthMsg P))) : Prop :=
  ∀ (F : Finset P) (adv : ℕ → P → P → Option (AuthMsg P)) (x : P → Bool)
    (r : ℕ) (j : P), j ∉ F → ∀ (i k : P) (m : AuthMsg P),
    (k, m) ∈ optSignedSubmsgs (π.send r j (π.state F adv x r j) i) →
    k ≠ j →
    ∃ r' < r, ∃ s : P, (k, m) ∈ optSignedSubmsgs (sentAt π F adv x r' s j)

/-- Combining `WellSigned` and `AdvUnforgeable` yields full execution unforgeability
`AuthAllowable`. -/
theorem authAllowable_of_wellSigned_advUnforgeable {P S : Type*} [DecidableEq P]
    {π : Protocol P S (Option (AuthMsg P))} {F : Finset P}
    {adv : ℕ → P → P → Option (AuthMsg P)} {x : P → Bool}
    (hws : WellSigned π) (hadv : AdvUnforgeable π F adv x) :
    AuthAllowable π F adv x := by
  intro r j i k m hmem hkj
  by_cases hj : j ∈ F
  · simp only [sentAt, hj, ↓reduceIte] at hmem
    exact hadv r j hj i k m hmem hkj
  · simp only [sentAt, hj, ↓reduceIte] at hmem
    exact hws F adv x r j hj i k m hmem hkj

/-- **Signature provenance**: in any unforgeable execution (`AuthAllowable`), if `(k, m)` appears
in any message sent at round `r`, then processor `k` itself emitted a message containing `(k, m)`
at some round `r₀ ≤ r`. -/
theorem AuthAllowable.exists_origin_of_mem_signedSubmsgs {P S : Type*} [DecidableEq P]
    {π : Protocol P S (Option (AuthMsg P))} {F : Finset P}
    {adv : ℕ → P → P → Option (AuthMsg P)} {x : P → Bool}
    (hall : AuthAllowable π F adv x) :
    ∀ (r : ℕ) (j i k : P) (m : AuthMsg P),
      (k, m) ∈ optSignedSubmsgs (sentAt π F adv x r j i) →
      ∃ r₀ ≤ r, ∃ dst : P, (k, m) ∈ optSignedSubmsgs (sentAt π F adv x r₀ k dst) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro j i k m hmem
    by_cases hkj : k = j
    · subst hkj
      exact ⟨r, le_rfl, i, hmem⟩
    · obtain ⟨r', hr', s, hmem'⟩ := hall r j i k m hmem hkj
      obtain ⟨r₀, hr₀, dst, horig⟩ := ih r' hr' s j k m hmem'
      exact ⟨r₀, hr₀.trans hr'.le, dst, horig⟩

/-! ### Extractable Byzantine Agreement (`main.tex:245-265`) -/

/-- Prefix relation on strings of length at most `1` over `{0, 1}`, represented as `Option Bool`
where `none` is the empty string and `some b` is the 1-bit string `b` (`main.tex:246-247`). -/
@[expose] def OptionPrefix (a b : Option Bool) : Prop :=
  a = none ∨ a = b

theorem optionPrefix_refl (a : Option Bool) : OptionPrefix a a :=
  Or.inr rfl

theorem optionPrefix_none (b : Option Bool) : OptionPrefix none b :=
  Or.inl rfl

theorem optionPrefix_some_iff {v : Bool} {b : Option Bool} :
    OptionPrefix (some v) b ↔ b = some v := by
  constructor
  · rintro (h | h)
    · cases h
    · exact h.symm
  · rintro rfl
    exact Or.inr rfl

/-- Set of messages sent or received by correct processors up to (strictly before) round `t`
(`M_c[t]` in `main.tex:263`). -/
def correctMessagesBy {P S : Type*} [DecidableEq P]
    (π : Protocol P S (Option (AuthMsg P))) (F : Finset P)
    (adv : ℕ → P → P → Option (AuthMsg P)) (x : P → Bool) (t : ℕ) : Set (AuthMsg P) :=
  { m | ∃ r < t, ∃ j i : P, (j ∉ F ∨ i ∉ F) ∧ sentAt π F adv x r j i = some m }

/-- Membership characterization for `correctMessagesBy`. -/
theorem mem_correctMessagesBy_iff {P S : Type*} [DecidableEq P]
    (π : Protocol P S (Option (AuthMsg P))) (F : Finset P)
    (adv : ℕ → P → P → Option (AuthMsg P)) (x : P → Bool) (t : ℕ) (m : AuthMsg P) :
    m ∈ correctMessagesBy π F adv x t ↔
      ∃ r < t, ∃ j i : P, (j ∉ F ∨ i ∉ F) ∧ sentAt π F adv x r j i = some m :=
  Iff.rfl

/-- Set of all messages sent or received by correct processors over the entire execution
(`M_c` in `main.tex:248`). -/
def allCorrectMessages {P S : Type*} [DecidableEq P]
    (π : Protocol P S (Option (AuthMsg P))) (F : Finset P)
    (adv : ℕ → P → P → Option (AuthMsg P)) (x : P → Bool) : Set (AuthMsg P) :=
  { m | ∃ r : ℕ, ∃ j i : P, (j ∉ F ∨ i ∉ F) ∧ sentAt π F adv x r j i = some m }

/-- Membership characterization for `allCorrectMessages`. -/
theorem mem_allCorrectMessages_iff {P S : Type*} [DecidableEq P]
    (π : Protocol P S (Option (AuthMsg P))) (F : Finset P)
    (adv : ℕ → P → P → Option (AuthMsg P)) (x : P → Bool) (m : AuthMsg P) :
    m ∈ allCorrectMessages π F adv x ↔
      ∃ r : ℕ, ∃ j i : P, (j ∉ F ∨ i ∉ F) ∧ sentAt π F adv x r j i = some m :=
  Iff.rfl

/-- Set of all messages sent or received by any processor over the entire execution
(`M_a` in `main.tex:248`). -/
def allExecutionMessages {P S : Type*} [DecidableEq P]
    (π : Protocol P S (Option (AuthMsg P))) (F : Finset P)
    (adv : ℕ → P → P → Option (AuthMsg P)) (x : P → Bool) : Set (AuthMsg P) :=
  { m | ∃ r : ℕ, ∃ j i : P, sentAt π F adv x r j i = some m }

/-- Membership characterization for `allExecutionMessages`. -/
theorem mem_allExecutionMessages_iff {P S : Type*} [DecidableEq P]
    (π : Protocol P S (Option (AuthMsg P))) (F : Finset P)
    (adv : ℕ → P → P → Option (AuthMsg P)) (x : P → Bool) (m : AuthMsg P) :
    m ∈ allExecutionMessages π F adv x ↔
      ∃ r : ℕ, ∃ j i : P, sentAt π F adv x r j i = some m :=
  Iff.rfl

theorem correctMessagesBy_subset_allCorrect {P S : Type*} [DecidableEq P]
    (π : Protocol P S (Option (AuthMsg P))) (F : Finset P)
    (adv : ℕ → P → P → Option (AuthMsg P)) (x : P → Bool) (t : ℕ) :
    correctMessagesBy π F adv x t ⊆ allCorrectMessages π F adv x :=
  fun _ ⟨r, _, j, i, hji, hsent⟩ => ⟨r, j, i, hji, hsent⟩

theorem allCorrectMessages_subset_allExecution {P S : Type*} [DecidableEq P]
    (π : Protocol P S (Option (AuthMsg P))) (F : Finset P)
    (adv : ℕ → P → P → Option (AuthMsg P)) (x : P → Bool) :
    allCorrectMessages π F adv x ⊆ allExecutionMessages π F adv x :=
  fun _ ⟨r, j, i, _, hsent⟩ => ⟨r, j, i, hsent⟩

/-- A protocol `π` with extraction function `extract` solves finitely terminating Extractable
Byzantine Agreement against at most `f` authenticated Byzantine faults with termination bound
`tStar` (`main.tex:245-265`).

Here `consistency` captures the monotonicity property stated in `main.tex:259`
(`∀ M₁ ⊆ M₂ ⊆ M_a, extract M₁ ⪯ extract M₂`), which strengthens the literal `M ⊆ M_a` clause of
`main.tex:252` and is required for Proposition 4 (`prop:extractable-to-ba`). -/
structure SolvesExtractableBA {P S : Type*} [DecidableEq P]
    (π : Protocol P S (Option (AuthMsg P))) (extract : Set (AuthMsg P) → Option Bool)
    (f tStar : ℕ) : Prop where
  /-- Correct processors obey signature unforgeability. -/
  wellSigned : WellSigned π
  /-- Monotonic consistency on subsets of `M_a` (`main.tex:252, 259`). -/
  consistency : ∀ (F : Finset P), F.card ≤ f →
    ∀ (adv : ℕ → P → P → Option (AuthMsg P)) (x : P → Bool),
      AdvUnforgeable π F adv x →
      ∀ M₁ M₂ : Set (AuthMsg P),
        M₁ ⊆ M₂ → M₂ ⊆ allExecutionMessages π F adv x →
        OptionPrefix (extract M₁) (extract M₂)
  /-- Finite termination at time-slot `tStar` (`main.tex:254, 263`). -/
  termination : ∀ (F : Finset P), F.card ≤ f →
    ∀ (adv : ℕ → P → P → Option (AuthMsg P)) (x : P → Bool),
      AdvUnforgeable π F adv x →
      ∃ b : Bool, extract (correctMessagesBy π F adv x tStar) = some b
  /-- Validity (`main.tex:256`). -/
  validity : ∀ (F : Finset P), F.card ≤ f →
    ∀ (adv : ℕ → P → P → Option (AuthMsg P)) (x : P → Bool),
      AdvUnforgeable π F adv x →
      ∀ v : Bool, (∀ p ∉ F, x p = v) →
        extract (correctMessagesBy π F adv x tStar) = some v

/-- Authenticated Byzantine Agreement solvability (`main.tex:186-193`, authenticated setting):
agreement and validity hold across all unforgeable executions with at most `f` faults. -/
structure SolvesAuthBA {P S : Type*} [DecidableEq P]
    (π : Protocol P S (Option (AuthMsg P))) (f R : ℕ) : Prop where
  /-- Correct processors obey signature unforgeability. -/
  wellSigned : WellSigned π
  /-- Agreement among all correct processors after `R` rounds. -/
  agreement : ∀ (F : Finset P), F.card ≤ f →
    ∀ (adv : ℕ → P → P → Option (AuthMsg P)) (x : P → Bool),
      AdvUnforgeable π F adv x →
      ∀ i ∉ F, ∀ j ∉ F, π.decision F adv x R i = π.decision F adv x R j
  /-- Validity when all correct processors share input `v`. -/
  validity : ∀ (F : Finset P), F.card ≤ f →
    ∀ (adv : ℕ → P → P → Option (AuthMsg P)) (x : P → Bool),
      AdvUnforgeable π F adv x →
      ∀ v : Bool, (∀ i ∉ F, x i = v) → ∀ i ∉ F, π.decision F adv x R i = v

/-! ### Omission-fault synchronous model (`main.tex:178`) -/

/-- An omission-fault schedule specifies the faulty set `F`, which incoming channels a faulty
processor keeps (`recvMask`), and which outgoing channels a faulty processor keeps (`sendMask`). -/
@[ext]
structure OmissionSchedule (P : Type*) where
  /-- Set of omission-faulty processors. -/
  faulty : Finset P
  /-- `recvMask r j i = true` if faulty `i` delivers the message arriving from `j` at round `r`. -/
  recvMask : ℕ → P → P → Bool
  /-- `sendMask r j i = true` if faulty `j` actually sends its message to `i` at round `r`. -/
  sendMask : ℕ → P → P → Bool

/-- Local states in a synchronous omission-fault execution (`main.tex:178`). Point-to-point
channels connect distinct processors (`j ≠ i`). -/
@[expose] def omissionState {P S M : Type*} [DecidableEq P]
    (π : Protocol P S (Option M)) (sched : OmissionSchedule P) (x : P → Bool) : ℕ → P → S
  | 0, i => π.init i (x i)
  | r + 1, i =>
      π.update r i (omissionState π sched x r i) (fun j =>
        if j ≠ i ∧ (j ∉ sched.faulty ∨ sched.sendMask r j i = true) ∧
            (i ∉ sched.faulty ∨ sched.recvMask r j i = true) then
          π.send r j (omissionState π sched x r j) i
        else none)

/-- Message actually sent on channel `(j, i)` (`j ≠ i`) at round `r` in an omission-fault
execution. -/
@[expose] def omissionSent {P S M : Type*} [DecidableEq P]
    (π : Protocol P S (Option M)) (sched : OmissionSchedule P) (x : P → Bool)
    (r : ℕ) (j i : P) : Option M :=
  if j ≠ i ∧ (j ∉ sched.faulty ∨ sched.sendMask r j i = true) then
    π.send r j (omissionState π sched x r j) i
  else none

/-- Message actually received by `i` from `j` (`j ≠ i`) at round `r` in an omission-fault
execution. -/
@[expose] def omissionRecv {P S M : Type*} [DecidableEq P]
    (π : Protocol P S (Option M)) (sched : OmissionSchedule P) (x : P → Bool)
    (r : ℕ) (j i : P) : Option M :=
  if i ∉ sched.faulty ∨ sched.recvMask r j i = true then
    omissionSent π sched x r j i
  else none

/-- Total messages sent by correct processors during rounds `0, ..., R - 1` of an omission-fault
execution. -/
@[expose] def omissionCorrectMessagesSent {P S M : Type*} [Fintype P] [DecidableEq P]
    (π : Protocol P S (Option M)) (sched : OmissionSchedule P) (x : P → Bool) (R : ℕ) : ℕ :=
  ∑ r ∈ Finset.range R, ∑ j ∈ Finset.univ.filter (· ∉ sched.faulty), ∑ i : P,
    msgCount (omissionSent π sched x r j i)

@[simp]
theorem omissionState_zero {P S M : Type*} [DecidableEq P]
    (π : Protocol P S (Option M)) (sched : OmissionSchedule P) (x : P → Bool) (i : P) :
    omissionState π sched x 0 i = π.init i (x i) := rfl

/-- One-round state transition in an omission-fault execution in terms of `omissionRecv`. -/
theorem omissionState_succ {P S M : Type*} [DecidableEq P]
    (π : Protocol P S (Option M)) (sched : OmissionSchedule P) (x : P → Bool) (r : ℕ) (i : P) :
    omissionState π sched x (r + 1) i =
      π.update r i (omissionState π sched x r i) (fun j => omissionRecv π sched x r j i) := by
  rcases sched with ⟨faulty, recvMask, sendMask⟩
  simp only [omissionState, omissionRecv, omissionSent]
  congr 1
  funext j
  split_ifs <;> tauto

/-- Conditional characterization of `omissionSent`. -/
theorem omissionSent_eq_ite {P S M : Type*} [DecidableEq P]
    (π : Protocol P S (Option M)) (sched : OmissionSchedule P) (x : P → Bool)
    (r : ℕ) (j i : P) :
    omissionSent π sched x r j i =
      if j ≠ i ∧ (j ∉ sched.faulty ∨ sched.sendMask r j i = true) then
        π.send r j (omissionState π sched x r j) i
      else none := rfl

/-- Conditional characterization of `omissionRecv`. -/
theorem omissionRecv_eq_ite {P S M : Type*} [DecidableEq P]
    (π : Protocol P S (Option M)) (sched : OmissionSchedule P) (x : P → Bool)
    (r : ℕ) (j i : P) :
    omissionRecv π sched x r j i =
      if i ∉ sched.faulty ∨ sched.recvMask r j i = true then
        omissionSent π sched x r j i
      else none := rfl

/-- Sum expansion of `omissionCorrectMessagesSent`. -/
theorem omissionCorrectMessagesSent_eq_sum {P S M : Type*} [Fintype P] [DecidableEq P]
    (π : Protocol P S (Option M)) (sched : OmissionSchedule P) (x : P → Bool) (R : ℕ) :
    omissionCorrectMessagesSent π sched x R =
      ∑ r ∈ Finset.range R, ∑ j ∈ Finset.univ.filter (· ∉ sched.faulty), ∑ i : P,
        msgCount (omissionSent π sched x r j i) := rfl

/-! ### Crash-fault synchronous model (`main.tex:176`) -/

/-- A crash-fault schedule specifies the faulty set `F`, each faulty processor's crash time-slot
`crashTime`, and the subset of outgoing channels `crashSend` it still sends on during its crash
time-slot (`main.tex:176`). -/
@[ext]
structure CrashSchedule (P : Type*) where
  /-- Set of crash-faulty processors. -/
  faulty : Finset P
  /-- Time-slot at which faulty processor `j` crashes. -/
  crashTime : P → ℕ
  /-- `crashSend j i = true` if `j` still sends its message to `i` at its crash time-slot. -/
  crashSend : P → P → Bool

/-- Whether processor `j` is permitted to send to `i` at round `r` under crash schedule `sched`. -/
@[expose] def crashCanSend {P : Type*}
    (sched : CrashSchedule P) (r : ℕ) (j i : P) : Prop :=
  j ≠ i ∧ (j ∉ sched.faulty ∨ r < sched.crashTime j ∨
    (r = sched.crashTime j ∧ sched.crashSend j i = true))

/-- Characterization of `crashCanSend`. -/
theorem crashCanSend_iff {P : Type*} (sched : CrashSchedule P) (r : ℕ) (j i : P) :
    crashCanSend sched r j i ↔
      j ≠ i ∧ (j ∉ sched.faulty ∨ r < sched.crashTime j ∨
        (r = sched.crashTime j ∧ sched.crashSend j i = true)) := by rfl

instance instDecidableCrashCanSend {P : Type*} [DecidableEq P]
    (sched : CrashSchedule P) (r : ℕ) (j i : P) : Decidable (crashCanSend sched r j i) := by
  unfold crashCanSend
  infer_instance

/-- Local states in a synchronous crash-fault execution (`main.tex:176`). Once `j ∈ F` crashes at
`crashTime j`, it stays frozen in its state at `crashTime j` and neither sends nor receives
further messages. -/
@[expose] def crashState {P S M : Type*} [DecidableEq P]
    (π : Protocol P S (Option M)) (sched : CrashSchedule P) (x : P → Bool) : ℕ → P → S
  | 0, i => π.init i (x i)
  | r + 1, i =>
      if i ∈ sched.faulty ∧ sched.crashTime i ≤ r then
        crashState π sched x r i
      else
        π.update r i (crashState π sched x r i) (fun j =>
          if crashCanSend sched r j i then
            π.send r j (crashState π sched x r j) i
          else none)

/-- Message sent by `j` to `i` at round `r` in a crash-fault execution. -/
@[expose] def crashSent {P S M : Type*} [DecidableEq P]
    (π : Protocol P S (Option M)) (sched : CrashSchedule P) (x : P → Bool)
    (r : ℕ) (j i : P) : Option M :=
  if crashCanSend sched r j i then
    π.send r j (crashState π sched x r j) i
  else none

/-- Total messages sent by correct processors during rounds `0, ..., R - 1` of a crash-fault
execution. -/
@[expose] def crashCorrectMessagesSent {P S M : Type*} [Fintype P] [DecidableEq P]
    (π : Protocol P S (Option M)) (sched : CrashSchedule P) (x : P → Bool) (R : ℕ) : ℕ :=
  ∑ r ∈ Finset.range R, ∑ j ∈ Finset.univ.filter (· ∉ sched.faulty), ∑ i : P,
    msgCount (crashSent π sched x r j i)

@[simp]
theorem crashState_zero {P S M : Type*} [DecidableEq P]
    (π : Protocol P S (Option M)) (sched : CrashSchedule P) (x : P → Bool) (i : P) :
    crashState π sched x 0 i = π.init i (x i) := rfl

/-- One-round state transition in a crash-fault execution in terms of `crashSent`. -/
theorem crashState_succ {P S M : Type*} [DecidableEq P]
    (π : Protocol P S (Option M)) (sched : CrashSchedule P) (x : P → Bool) (r : ℕ) (i : P) :
    crashState π sched x (r + 1) i =
      if i ∈ sched.faulty ∧ sched.crashTime i ≤ r then
        crashState π sched x r i
      else
        π.update r i (crashState π sched x r i) (fun j => crashSent π sched x r j i) := rfl

/-- Conditional characterization of `crashSent`. -/
theorem crashSent_eq_ite {P S M : Type*} [DecidableEq P]
    (π : Protocol P S (Option M)) (sched : CrashSchedule P) (x : P → Bool)
    (r : ℕ) (j i : P) :
    crashSent π sched x r j i =
      if crashCanSend sched r j i then π.send r j (crashState π sched x r j) i else none := rfl

/-- Sum expansion of `crashCorrectMessagesSent`. -/
theorem crashCorrectMessagesSent_eq_sum {P S M : Type*} [Fintype P] [DecidableEq P]
    (π : Protocol P S (Option M)) (sched : CrashSchedule P) (x : P → Bool) (R : ℕ) :
    crashCorrectMessagesSent π sched x R =
      ∑ r ∈ Finset.range R, ∑ j ∈ Finset.univ.filter (· ∉ sched.faulty), ∑ i : P,
        msgCount (crashSent π sched x r j i) := rfl

end Papers.arxiv_2602_05356
