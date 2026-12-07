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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Section 4: Probabilistic `ε`-RPK and Lemma 6 (`arXiv:2602.05356`)

This module formalizes the 6-step Probabilistic `ε`-RPK protocol (Figure 2,
`main.tex:389-421`) and the repaired Lemma 6 (`main.tex:443-456`). Tightening the Step-1 threshold
from `k (2/3 - ε/2)` to `k (2/3 - ε/4)` and
the sampling-error tolerance from `ε/2` to `ε/4` (including the Byzantine fraction `β_s`), every
execution whose sampling choice is not bad satisfies `ε`-Agreement and `ε`-Validity.

A counterexample to the literal statement (`θ₁ = 2/3 - ε/2`, tolerance `ε/2`) is formalized in
`Papers.arxiv_2602_05356.LiteralLemma4Counterexample`.
-/

public section

namespace Papers.arxiv_2602_05356

open Finset

/-! ### Committee partition of `Fin n` -/

/-- Embedding of the first committee `C₁` of size `⌊n / 2⌋` into `Fin n`. -/
@[expose] def embedC1 (n : ℕ) (u : Fin (n / 2)) : Fin n :=
  ⟨u.val, lt_of_lt_of_le u.isLt (Nat.div_le_self n 2)⟩

@[simp]
theorem embedC1_val (n : ℕ) (u : Fin (n / 2)) : (embedC1 n u).val = u.val := rfl

/-- Embedding of the second committee `C₂` of size `n - ⌊n / 2⌋` into `Fin n`. -/
@[expose] def embedC2 (n : ℕ) (u : Fin (n - n / 2)) : Fin n :=
  ⟨n / 2 + u.val, by omega⟩

@[simp]
theorem embedC2_val (n : ℕ) (u : Fin (n - n / 2)) : (embedC2 n u).val = n / 2 + u.val := rfl

theorem embedC1_injective (n : ℕ) : Function.Injective (embedC1 n) :=
  fun _ _ h => Fin.ext (by simpa [embedC1] using congrArg Fin.val h)

theorem embedC2_injective (n : ℕ) : Function.Injective (embedC2 n) :=
  fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [embedC2] at this; omega)

/-- Faulty subset restricted to committee `C₁`. -/
@[expose] def faultyC1 {n : ℕ} (F : Finset (Fin n)) : Finset (Fin (n / 2)) :=
  univ.filter (fun u => embedC1 n u ∈ F)

@[simp]
theorem mem_faultyC1_iff {n : ℕ} (F : Finset (Fin n)) (u : Fin (n / 2)) :
    u ∈ faultyC1 F ↔ embedC1 n u ∈ F := by
  simp [faultyC1]

/-- Faulty subset restricted to committee `C₂`. -/
@[expose] def faultyC2 {n : ℕ} (F : Finset (Fin n)) : Finset (Fin (n - n / 2)) :=
  univ.filter (fun u => embedC2 n u ∈ F)

@[simp]
theorem mem_faultyC2_iff {n : ℕ} (F : Finset (Fin n)) (u : Fin (n - n / 2)) :
    u ∈ faultyC2 F ↔ embedC2 n u ∈ F := by
  simp [faultyC2]

/-- The faulty counts in `C₁` and `C₂` sum to `|F|`. -/
theorem faultyC1_add_faultyC2_card {n : ℕ} (F : Finset (Fin n)) :
    (faultyC1 F).card + (faultyC2 F).card = F.card := by
  let S1 := (faultyC1 F).map ⟨embedC1 n, embedC1_injective n⟩
  let S2 := (faultyC2 F).map ⟨embedC2 n, embedC2_injective n⟩
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S1, S2, mem_map, Function.Embedding.coeFn_mk, faultyC1, faultyC2, mem_filter,
      mem_univ, true_and] at hp1 hp2
    rcases hp1 with ⟨u1, _, rfl⟩
    rcases hp2 with ⟨u2, _, heq⟩
    have hv := congrArg Fin.val heq
    simp only [embedC1, embedC2] at hv
    omega
  have hunion : S1 ∪ S2 = F := by
    ext p
    simp only [S1, S2, mem_union, mem_map, Function.Embedding.coeFn_mk, faultyC1, faultyC2,
      mem_filter, mem_univ, true_and]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> exact hu
    · intro hp
      by_cases hlt : p.val < n / 2
      · exact Or.inl ⟨⟨p.val, hlt⟩, by simpa [embedC1] using hp, Fin.ext rfl⟩
      · refine Or.inr ⟨⟨p.val - n / 2, by omega⟩, ?_, Fin.ext (by simp [embedC2]; omega)⟩
        simpa [embedC2, show n / 2 + (p.val - n / 2) = p.val by omega] using hp
  calc (faultyC1 F).card + (faultyC2 F).card
      = S1.card + S2.card := by simp [S1, S2]
    _ = (S1 ∪ S2).card := (card_union_of_disjoint hdisj).symm
    _ = F.card := by rw [hunion]

/-- At least one of `C₁` or `C₂` has Byzantine fraction at most `f / n < 1/3 - ε`
(`main.tex:370`). -/
theorem exists_honest_committee {n f : ℕ} {ε : ℝ}
    (hf : (f : ℝ) < (n : ℝ) * (1 / 3 - ε)) {F : Finset (Fin n)} (hF : F.card ≤ f) :
    ((faultyC1 F).card : ℝ) < ((n / 2 : ℕ) : ℝ) * (1 / 3 - ε) ∨
    ((faultyC2 F).card : ℝ) < ((n - n / 2 : ℕ) : ℝ) * (1 / 3 - ε) := by
  by_contra h
  push Not at h
  have hsum_nat := faultyC1_add_faultyC2_card F
  have hsum_real : ((faultyC1 F).card : ℝ) + ((faultyC2 F).card : ℝ) = (F.card : ℝ) := by
    exact_mod_cast hsum_nat
  have hn_split : ((n / 2 : ℕ) : ℝ) + ((n - n / 2 : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast Nat.add_sub_cancel' (Nat.div_le_self n 2)
  have hF_real : (F.card : ℝ) ≤ f := by exact_mod_cast hF
  have hmul : ((n / 2 : ℕ) : ℝ) * (1 / 3 - ε) + ((n - n / 2 : ℕ) : ℝ) * (1 / 3 - ε) =
      (n : ℝ) * (1 / 3 - ε) := by
    rw [← add_mul, hn_split]
  linarith

/-! ### Sampling choices and population / sample fractions -/

/-- A 6-step sampling choice on `n` processors with sample size `k` (`main.tex:428-431`). -/
@[ext]
structure SamplingChoice (n k : ℕ) where
  /-- Step 1 (round 1, value sampling from `Π`). -/
  step1 : Fin n → Fin k → Fin n
  /-- Step 2 (round 1, response sampling from `Π`). -/
  step2 : Fin n → Fin k → Fin n
  /-- Step 3 (round 1, committee output sampling from `C₁`). -/
  step3 : Fin n → Fin k → Fin (n / 2)
  /-- Step 4 (round 2, value sampling from `Π`). -/
  step4 : Fin n → Fin k → Fin n
  /-- Step 5 (round 2, response sampling from `Π`). -/
  step5 : Fin n → Fin k → Fin n
  /-- Step 6 (round 2, committee output sampling from `C₂`). -/
  step6 : Fin n → Fin k → Fin (n - n / 2)

/-- Population fraction `α_{s, b}`: fraction of the response set `Fin m` that are correct
processors with response value `some b` (`main.tex:434`). -/
@[expose] noncomputable def popFracVal {m : ℕ} (F : Finset (Fin m))
    (resp : Fin m → Option Bool) (b : Bool) : ℝ :=
  ((univ.filter (fun u : Fin m => u ∉ F ∧ resp u = some b)).card : ℝ) / (m : ℝ)

/-- Ratio formula for `popFracVal`. -/
theorem popFracVal_eq_div {m : ℕ} (F : Finset (Fin m))
    (resp : Fin m → Option Bool) (b : Bool) :
    popFracVal F resp b =
      ((univ.filter (fun u : Fin m => u ∉ F ∧ resp u = some b)).card : ℝ) / (m : ℝ) := rfl

/-- Sample fraction `α_{s, b, p}`: fraction of `p`'s `k` samples that are correct processors with
response value `some b` (`main.tex:434`). -/
@[expose] noncomputable def smpFracVal {n m k : ℕ} (F : Finset (Fin m))
    (resp : Fin m → Option Bool) (smp : Fin n → Fin k → Fin m) (p : Fin n) (b : Bool) : ℝ :=
  ((univ.filter (fun j : Fin k => smp p j ∉ F ∧ resp (smp p j) = some b)).card : ℝ) / (k : ℝ)

/-- Ratio formula for `smpFracVal`. -/
theorem smpFracVal_eq_div {n m k : ℕ} (F : Finset (Fin m))
    (resp : Fin m → Option Bool) (smp : Fin n → Fin k → Fin m) (p : Fin n) (b : Bool) :
    smpFracVal F resp smp p b =
      ((univ.filter (fun j : Fin k => smp p j ∉ F ∧ resp (smp p j) = some b)).card : ℝ) /
        (k : ℝ) := rfl

/-- Population fraction `β_s` of Byzantine processors in the response set `Fin m`. -/
@[expose] noncomputable def popFracByz {m : ℕ} (F : Finset (Fin m)) : ℝ :=
  (F.card : ℝ) / (m : ℝ)

/-- Ratio formula for `popFracByz`. -/
theorem popFracByz_eq_div {m : ℕ} (F : Finset (Fin m)) :
    popFracByz F = (F.card : ℝ) / (m : ℝ) := rfl

/-- Sample fraction `β_{s, p}` of Byzantine processors among `p`'s `k` samples. -/
@[expose] noncomputable def smpFracByz {n m k : ℕ} (F : Finset (Fin m))
    (smp : Fin n → Fin k → Fin m) (p : Fin n) : ℝ :=
  ((univ.filter (fun j : Fin k => smp p j ∈ F)).card : ℝ) / (k : ℝ)

/-- Ratio formula for `smpFracByz`. -/
theorem smpFracByz_eq_div {n m k : ℕ} (F : Finset (Fin m))
    (smp : Fin n → Fin k → Fin m) (p : Fin n) :
    smpFracByz F smp p = ((univ.filter (fun j : Fin k => smp p j ∈ F)).card : ℝ) / (k : ℝ) := rfl

/-- Population fraction of correct processors with response value `⊥` (`none`). -/
@[expose] noncomputable def popFracBot {m : ℕ} (F : Finset (Fin m))
    (resp : Fin m → Option Bool) : ℝ :=
  ((univ.filter (fun u : Fin m => u ∉ F ∧ resp u = none)).card : ℝ) / (m : ℝ)

/-- Sample fraction of correct processors with response value `⊥` (`none`) among `p`'s samples. -/
@[expose] noncomputable def smpFracBot {n m k : ℕ} (F : Finset (Fin m))
    (resp : Fin m → Option Bool) (smp : Fin n → Fin k → Fin m) (p : Fin n) : ℝ :=
  ((univ.filter (fun j : Fin k => smp p j ∉ F ∧ resp (smp p j) = none)).card : ℝ) / (k : ℝ)

/-- Single-step literal badness (`main.tex:436`): `|α_{s,b} - α_{s,b,p}| ≥ ε / 2` for some `b`. -/
@[expose] def IsBadStepForLiteral {n m k : ℕ} (F : Finset (Fin m))
    (resp : Fin m → Option Bool) (smp : Fin n → Fin k → Fin m) (p : Fin n) (ε : ℝ) : Prop :=
  ∃ b : Bool, ε / 2 ≤ |popFracVal F resp b - smpFracVal F resp smp p b|

/-- Single-step repaired badness with tolerance `δ`: deviation `≥ δ` on either `α_{s, b}`
(`b ∈ {0, 1}`) or the Byzantine fraction `β_s`. -/
@[expose] def IsBadStepFor {n m k : ℕ} (F : Finset (Fin m))
    (resp : Fin m → Option Bool) (smp : Fin n → Fin k → Fin m) (p : Fin n) (δ : ℝ) : Prop :=
  (∃ b : Bool, δ ≤ |popFracVal F resp b - smpFracVal F resp smp p b|) ∨
  δ ≤ |popFracByz F - smpFracByz F smp p|

/-- Characterization of single-step repaired badness `IsBadStepFor`. -/
theorem isBadStepFor_iff {n m k : ℕ} (F : Finset (Fin m))
    (resp : Fin m → Option Bool) (smp : Fin n → Fin k → Fin m) (p : Fin n) (δ : ℝ) :
    IsBadStepFor F resp smp p δ ↔
      (∃ b : Bool, δ ≤ |popFracVal F resp b - smpFracVal F resp smp p b|) ∨
      δ ≤ |popFracByz F - smpFracByz F smp p| := Iff.rfl

/-! ### 3-step round transition and 6-step Probabilistic `ε`-RPK execution -/

/-- Adversary message table for one 6-step execution of Probabilistic `ε`-RPK. -/
structure RPKAdversary (n : ℕ) where
  /-- Faulty responses in step 1. -/
  byz1 : Fin n → Fin n → Option Bool
  /-- Faulty responses in step 2. -/
  byz2 : Fin n → Fin n → Option Bool
  /-- Faulty responses in step 3 (from `C₁`). -/
  byz3 : Fin (n / 2) → Fin n → Option Bool
  /-- Faulty responses in step 4. -/
  byz4 : Fin n → Fin n → Option Bool
  /-- Faulty responses in step 5. -/
  byz5 : Fin n → Fin n → Option Bool
  /-- Faulty responses in step 6 (from `C₂`). -/
  byz6 : Fin (n - n / 2) → Fin n → Option Bool

/-- Step 1 (or Step 4) update (`main.tex:397`): given current values `v`, threshold `θ₁`, sampling
map `smp1`, faulty set `F`, and adversary responses `byz1`, compute each processor's response
value in `{0, 1, ⊥}` (`Option Bool`). -/
@[expose] noncomputable def rpkStep1 {n k : ℕ} (θ₁ : ℝ) (F : Finset (Fin n))
    (v : Fin n → Bool) (smp1 : Fin n → Fin k → Fin n) (byz1 : Fin n → Fin n → Option Bool)
    (p : Fin n) : Option Bool := by
  classical
  let msg (j : Fin k) : Option Bool :=
    let q := smp1 p j
    if q ∈ F then byz1 q p else some (v q)
  let cT : ℝ := ((univ.filter (fun j : Fin k => msg j = some true)).card : ℝ)
  let cF : ℝ := ((univ.filter (fun j : Fin k => msg j = some false)).card : ℝ)
  exact if (k : ℝ) * θ₁ ≤ cT ∧ ¬ ((k : ℝ) * θ₁ ≤ cF) then some true
    else if (k : ℝ) * θ₁ ≤ cF ∧ ¬ ((k : ℝ) * θ₁ ≤ cT) then some false
    else none

/-- Step 2 (or Step 5) update (`main.tex:400-406`): given current values `v`, Step-1 response values
`resp`, sampling map `smp2`, faulty set `F`, and adversary responses `byz2`, compute each
processor's updated `(value, grade)` pair. -/
@[expose] noncomputable def rpkStep2 {n k : ℕ} (F : Finset (Fin n))
    (v : Fin n → Bool) (resp : Fin n → Option Bool)
    (smp2 : Fin n → Fin k → Fin n) (byz2 : Fin n → Fin n → Option Bool)
    (p : Fin n) : Bool × Fin 3 := by
  classical
  let msg (j : Fin k) : Option Bool :=
    let q := smp2 p j
    if q ∈ F then byz2 q p else resp q
  let cT : ℝ := ((univ.filter (fun j : Fin k => msg j = some true)).card : ℝ)
  let cF : ℝ := ((univ.filter (fun j : Fin k => msg j = some false)).card : ℝ)
  exact if (k : ℝ) * (2 / 3) ≤ cT then (true, 2)
    else if (k : ℝ) * (2 / 3) ≤ cF then (false, 2)
    else if (k : ℝ) * (1 / 3) ≤ cT ∧ ¬ ((k : ℝ) * (1 / 3) ≤ cF) then (true, 1)
    else if (k : ℝ) * (1 / 3) ≤ cF ∧ ¬ ((k : ℝ) * (1 / 3) ≤ cT) then (false, 1)
    else (v p, 0)

/-- Step 3 (or Step 6) update (`main.tex:409-415`): processors with grade `2` keep their current
value; others adopt the majority reported output from the committee `Fin m`. -/
@[expose] def rpkStep3 {n m k : ℕ} (F : Finset (Fin n)) (emb : Fin m → Fin n)
    (vg : Fin n → Bool × Fin 3) (outC : Fin m → Bool)
    (smp3 : Fin n → Fin k → Fin m) (byz3 : Fin m → Fin n → Option Bool)
    (p : Fin n) : Bool :=
  if (vg p).2 = 2 then (vg p).1
  else
    let msg (j : Fin k) : Option Bool :=
      let u := smp3 p j
      if emb u ∈ F then byz3 u p else some (outC u)
    let cT := (univ.filter (fun j : Fin k => msg j = some true)).card
    let cF := (univ.filter (fun j : Fin k => msg j = some false)).card
    decide (cF < cT)

/-- A processor with grade `2` retains its current value in `rpkStep3`. -/
theorem rpkStep3_of_grade_eq_two {n m k : ℕ} (F : Finset (Fin n)) (emb : Fin m → Fin n)
    (vg : Fin n → Bool × Fin 3) (outC : Fin m → Bool)
    (smp3 : Fin n → Fin k → Fin m) (byz3 : Fin m → Fin n → Option Bool)
    {p : Fin n} (hg : (vg p).2 = 2) :
    rpkStep3 F emb vg outC smp3 byz3 p = (vg p).1 := by
  simp [rpkStep3, hg]

/-- Full 6-step execution trace of Probabilistic `ε`-RPK parameterized by Step-1 threshold `θ₁`. -/
structure RPKTrace (n : ℕ) where
  /-- Response values after Step 1. -/
  resp1 : Fin n → Option Bool
  /-- `(value, grade)` after Step 2. -/
  vg2 : Fin n → Bool × Fin 3
  /-- Values after Step 3 (inputs to Round 2). -/
  val3 : Fin n → Bool
  /-- Response values after Step 4. -/
  resp4 : Fin n → Option Bool
  /-- `(value, grade)` after Step 5. -/
  vg5 : Fin n → Bool × Fin 3
  /-- Final outputs after Step 6. -/
  out6 : Fin n → Bool

/-- Run all 6 steps of Probabilistic `ε`-RPK with Step-1 threshold `θ₁` given initial inputs `x`,
sampling choice `smp`, adversary `adv`, and committee outputs `outC1`, `outC2`. -/
@[expose] noncomputable def runRPK {n k : ℕ} (θ₁ : ℝ) (F : Finset (Fin n))
    (x : Fin n → Bool) (smp : SamplingChoice n k) (adv : RPKAdversary n)
    (outC1 : Fin (n / 2) → Bool) (outC2 : Fin (n - n / 2) → Bool) : RPKTrace n :=
  let resp1 := rpkStep1 θ₁ F x smp.step1 adv.byz1
  let vg2 := rpkStep2 F x resp1 smp.step2 adv.byz2
  let val3 := rpkStep3 F (embedC1 n) vg2 outC1 smp.step3 adv.byz3
  let resp4 := rpkStep1 θ₁ F val3 smp.step4 adv.byz4
  let vg5 := rpkStep2 F val3 resp4 smp.step5 adv.byz5
  let out6 := rpkStep3 F (embedC2 n) vg5 outC2 smp.step6 adv.byz6
  ⟨resp1, vg2, val3, resp4, vg5, out6⟩

/-- Whether the 6-step sampling choice is bad for `p` under the **repaired** definition
(tolerance `δ = ε / 4` on `α_{s, 0}`, `α_{s, 1}`, and `β_s`). -/
@[expose] def IsBadFor {n k : ℕ} (F : Finset (Fin n)) (x : Fin n → Bool)
    (tr : RPKTrace n) (smp : SamplingChoice n k) (outC1 : Fin (n / 2) → Bool)
    (outC2 : Fin (n - n / 2) → Bool) (p : Fin n) (δ : ℝ) : Prop :=
  IsBadStepFor F (fun q => some (x q)) smp.step1 p δ ∨
  IsBadStepFor F tr.resp1 smp.step2 p δ ∨
  IsBadStepFor (faultyC1 F) (fun u => some (outC1 u)) smp.step3 p δ ∨
  IsBadStepFor F (fun q => some (tr.val3 q)) smp.step4 p δ ∨
  IsBadStepFor F tr.resp4 smp.step5 p δ ∨
  IsBadStepFor (faultyC2 F) (fun u => some (outC2 u)) smp.step6 p δ

/-- Whether the 6-step sampling choice is bad for `p` under the **literal** paper definition
(`main.tex:436`: tolerance `ε / 2` on `α_{s, 0}`, `α_{s, 1}`). -/
@[expose] def IsBadForLiteral {n k : ℕ} (F : Finset (Fin n)) (x : Fin n → Bool)
    (tr : RPKTrace n) (smp : SamplingChoice n k) (outC1 : Fin (n / 2) → Bool)
    (outC2 : Fin (n - n / 2) → Bool) (p : Fin n) (ε : ℝ) : Prop :=
  IsBadStepForLiteral F (fun q => some (x q)) smp.step1 p ε ∨
  IsBadStepForLiteral F tr.resp1 smp.step2 p ε ∨
  IsBadStepForLiteral (faultyC1 F) (fun u => some (outC1 u)) smp.step3 p ε ∨
  IsBadStepForLiteral F (fun q => some (tr.val3 q)) smp.step4 p ε ∨
  IsBadStepForLiteral F tr.resp4 smp.step5 p ε ∨
  IsBadStepForLiteral (faultyC2 F) (fun u => some (outC2 u)) smp.step6 p ε

/-- `ε`-BA postcondition for a committee output `outC` on `Fin m` given committee inputs `inC` and
committee fault set `F_C`. -/
@[expose] def CommitteeEpsilonBA {m : ℕ} (F_C : Finset (Fin m)) (inC outC : Fin m → Bool)
    (ε : ℝ) : Prop :=
  ∃ (v : Bool) (X : Finset (Fin m)),
    (∀ u ∈ X, u ∉ F_C) ∧
    (X.card : ℝ) < (m : ℝ) * ε ∧
    (∀ u ∉ F_C, u ∉ X → outC u = v) ∧
    (∀ b : Bool,
      ((univ.filter (fun u : Fin m => u ∉ F_C ∧ inC u ≠ b)).card : ℝ) < (m : ℝ) * ε → v = b)

/-! ### Single-round analysis for the repaired protocol (`θ₁ = 2/3 - ε/4`, `δ = ε/4`) -/

private theorem smp_count_bounds {n m k : ℕ} (F : Finset (Fin m)) (resp : Fin m → Option Bool)
    (smp : Fin n → Fin k → Fin m) (byz : Fin m → Fin n → Option Bool) (p : Fin n) (b : Bool) :
    let msg (j : Fin k) : Option Bool :=
      let q := smp p j
      if q ∈ F then byz q p else resp q
    (univ.filter (fun j : Fin k => smp p j ∉ F ∧ resp (smp p j) = some b)).card ≤
      (univ.filter (fun j : Fin k => msg j = some b)).card ∧
    (univ.filter (fun j : Fin k => msg j = some b)).card ≤
      (univ.filter (fun j : Fin k => smp p j ∉ F ∧ resp (smp p j) = some b)).card +
      (univ.filter (fun j : Fin k => smp p j ∈ F)).card := by
  classical
  intro msg
  constructor
  · refine card_le_card fun j hj => ?_
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    simp only [msg, hj.1, ↓reduceIte, hj.2]
  · calc (univ.filter (fun j : Fin k => msg j = some b)).card
        ≤ ((univ.filter (fun j : Fin k => smp p j ∉ F ∧ resp (smp p j) = some b)) ∪
            (univ.filter (fun j : Fin k => smp p j ∈ F))).card := by
          refine card_le_card fun j hj => ?_
          simp only [mem_filter, mem_univ, true_and, mem_union] at hj ⊢
          by_cases hF : smp p j ∈ F
          · exact Or.inr hF
          · exact Or.inl ⟨hF, by simpa [msg, hF] using hj⟩
      _ ≤ _ := card_union_le _ _

private theorem smp_count_le_sub_opp {n k : ℕ} (F : Finset (Fin n)) (v : Fin n → Bool)
    (smp : Fin n → Fin k → Fin n) (byz : Fin n → Fin n → Option Bool) (p : Fin n) (b : Bool) :
    let msg (j : Fin k) : Option Bool :=
      let q := smp p j
      if q ∈ F then byz q p else some (v q)
    (univ.filter (fun j : Fin k => msg j = some b)).card +
      (univ.filter (fun j : Fin k => smp p j ∉ F ∧ v (smp p j) = !b)).card ≤ k := by
  classical
  intro msg
  have hdisj : Disjoint (univ.filter (fun j : Fin k => msg j = some b))
      (univ.filter (fun j : Fin k => smp p j ∉ F ∧ v (smp p j) = !b)) := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    simp only [msg, h2.1, ↓reduceIte, Option.some.injEq] at h1
    rw [h2.2] at h1
    cases b <;> simp at h1
  rw [← card_union_of_disjoint hdisj]
  calc ((univ.filter (fun j : Fin k => msg j = some b)) ∪
          (univ.filter (fun j : Fin k => smp p j ∉ F ∧ v (smp p j) = !b))).card
      ≤ (univ : Finset (Fin k)).card := card_le_univ _
    _ = k := by simp

private theorem smp_count_add_opp_le {k : ℕ} (msg : Fin k → Option Bool) :
    (univ.filter (fun j : Fin k => msg j = some true)).card +
    (univ.filter (fun j : Fin k => msg j = some false)).card ≤ k := by
  have hdisj : Disjoint (univ.filter (fun j : Fin k => msg j = some true))
      (univ.filter (fun j : Fin k => msg j = some false)) := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    simp [h1] at h2
  rw [← card_union_of_disjoint hdisj]
  calc ((univ.filter (fun j : Fin k => msg j = some true)) ∪
          (univ.filter (fun j : Fin k => msg j = some false))).card
      ≤ (univ : Finset (Fin k)).card := card_le_univ _
    _ = k := by simp

private theorem rpkStep1_eq_some_of_ge {n k : ℕ} {θ₁ : ℝ} (hθ : 1 / 2 < θ₁) (hk : 0 < k)
    (F : Finset (Fin n)) (v : Fin n → Bool) (smp1 : Fin n → Fin k → Fin n)
    (byz1 : Fin n → Fin n → Option Bool) (p : Fin n) (b : Bool)
    (hge : (k : ℝ) * θ₁ ≤
      ((univ.filter (fun j : Fin k =>
        (if smp1 p j ∈ F then byz1 (smp1 p j) p else some (v (smp1 p j))) = some b)).card : ℝ)) :
    rpkStep1 θ₁ F v smp1 byz1 p = some b := by
  classical
  let msg (j : Fin k) : Option Bool :=
    if smp1 p j ∈ F then byz1 (smp1 p j) p else some (v (smp1 p j))
  have hsum : ((univ.filter (fun j : Fin k => msg j = some true)).card : ℝ) +
      ((univ.filter (fun j : Fin k => msg j = some false)).card : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast smp_count_add_opp_le msg
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  change (k : ℝ) * θ₁ ≤ ((univ.filter (fun j : Fin k => msg j = some b)).card : ℝ) at hge
  have hnot_opp : ¬ ((k : ℝ) * θ₁ ≤
      ((univ.filter (fun j : Fin k => msg j = some (!b))).card : ℝ)) := by
    intro hopp
    cases b <;> simp only [Bool.not_false, Bool.not_true] at hopp <;> nlinarith
  change (if (k : ℝ) * θ₁ ≤ ((univ.filter (fun j => msg j = some true)).card : ℝ) ∧
        ¬ ((k : ℝ) * θ₁ ≤ ((univ.filter (fun j => msg j = some false)).card : ℝ)) then some true
      else if (k : ℝ) * θ₁ ≤ ((univ.filter (fun j => msg j = some false)).card : ℝ) ∧
        ¬ ((k : ℝ) * θ₁ ≤ ((univ.filter (fun j => msg j = some true)).card : ℝ)) then some false
      else none) = some b
  cases b
  · simp only [Bool.not_false] at hnot_opp
    rw [ite_eq_right (fun h => hnot_opp h.1), ite_eq_left ⟨hge, hnot_opp⟩]
  · simp only [Bool.not_true] at hnot_opp
    rw [ite_eq_left ⟨hge, hnot_opp⟩]

private theorem rpkStep1_ge_of_eq_some {n k : ℕ} {θ₁ : ℝ}
    (F : Finset (Fin n)) (v : Fin n → Bool) (smp1 : Fin n → Fin k → Fin n)
    (byz1 : Fin n → Fin n → Option Bool) (p : Fin n) (b : Bool)
    (heq : rpkStep1 θ₁ F v smp1 byz1 p = some b) :
    (k : ℝ) * θ₁ ≤
      ((univ.filter (fun j : Fin k =>
        (if smp1 p j ∈ F then byz1 (smp1 p j) p else some (v (smp1 p j))) = some b)).card : ℝ) := by
  classical
  let msg (j : Fin k) : Option Bool :=
    if smp1 p j ∈ F then byz1 (smp1 p j) p else some (v (smp1 p j))
  change (if (k : ℝ) * θ₁ ≤ ((univ.filter (fun j => msg j = some true)).card : ℝ) ∧
        ¬ ((k : ℝ) * θ₁ ≤ ((univ.filter (fun j => msg j = some false)).card : ℝ)) then some true
      else if (k : ℝ) * θ₁ ≤ ((univ.filter (fun j => msg j = some false)).card : ℝ) ∧
        ¬ ((k : ℝ) * θ₁ ≤ ((univ.filter (fun j => msg j = some true)).card : ℝ)) then some false
      else none) = some b at heq
  split_ifs at heq with h1 h2
  · cases Option.some.inj heq; exact h1.1
  · cases Option.some.inj heq; exact h2.1

/-- Step 1 Agreement for good processors (`θ₁ = 2/3 - ε/4`, `δ = ε/4`): no two good processors
set opposite response values in Step 1. -/
private theorem step1_good_agreement {n k f : ℕ} {ε : ℝ}
    (hn : 0 < n) (hk : 0 < k) (hf : (f : ℝ) < (n : ℝ) * (1 / 3 - ε))
    {F : Finset (Fin n)} (hF : F.card ≤ f)
    (v : Fin n → Bool) (smp1 : Fin n → Fin k → Fin n) (byz1 : Fin n → Fin n → Option Bool)
    {p0 p1 : Fin n}
    (hp0 : ¬ IsBadStepFor F (fun q => some (v q)) smp1 p0 (ε / 4))
    (hp1 : ¬ IsBadStepFor F (fun q => some (v q)) smp1 p1 (ε / 4))
    (hr0 : rpkStep1 (2 / 3 - ε / 4) F v smp1 byz1 p0 = some false)
    (hr1 : rpkStep1 (2 / 3 - ε / 4) F v smp1 byz1 p1 = some true) :
    False := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hpop_lt : ∀ (p : Fin n) (b : Bool),
      ¬ IsBadStepFor F (fun q => some (v q)) smp1 p (ε / 4) →
      rpkStep1 (2 / 3 - ε / 4) F v smp1 byz1 p = some b →
      popFracVal F (fun q => some (v q)) (!b) < 1 / 3 + ε / 2 := by
    intro p b hp hr
    have hge := rpkStep1_ge_of_eq_some F v smp1 byz1 p b hr
    have hsum : ((univ.filter (fun j : Fin k =>
        (if smp1 p j ∈ F then byz1 (smp1 p j) p else some (v (smp1 p j))) = some b)).card : ℝ) +
        ((univ.filter (fun j : Fin k => smp1 p j ∉ F ∧ v (smp1 p j) = !b)).card : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast smp_count_le_sub_opp F v smp1 byz1 p b
    have hsmp_le : smpFracVal F (fun q => some (v q)) smp1 p (!b) ≤ 1 / 3 + ε / 4 := by
      have hcard_eq : (univ.filter (fun j : Fin k =>
          smp1 p j ∉ F ∧ some (v (smp1 p j)) = some (!b))).card =
          (univ.filter (fun j : Fin k => smp1 p j ∉ F ∧ v (smp1 p j) = !b)).card := by
        congr 1; ext j; simp
      rw [smpFracVal, hcard_eq, div_le_iff₀ hkR]
      linarith
    have hdev : |popFracVal F (fun q => some (v q)) (!b) -
        smpFracVal F (fun q => some (v q)) smp1 p (!b)| < ε / 4 := by
      by_contra hge'
      push Not at hge'
      exact hp (Or.inl ⟨!b, hge'⟩)
    have hsub := (abs_lt.mp hdev).2
    linarith
  have hltT := hpop_lt p0 false hp0 hr0
  have hltF := hpop_lt p1 true hp1 hr1
  simp only [Bool.not_false, Bool.not_true] at hltT hltF
  have hpop_sum : popFracVal F (fun q => some (v q)) true +
      popFracVal F (fun q => some (v q)) false = 1 - popFracByz F := by
    rw [popFracVal, popFracVal, popFracByz]
    have hdisj : Disjoint (univ.filter (fun u : Fin n => u ∉ F ∧ some (v u) = some true))
        (univ.filter (fun u : Fin n => u ∉ F ∧ some (v u) = some false)) := by
      rw [Finset.disjoint_filter]; intro u _ h1 h2; simp [h1.2] at h2
    have hunion : univ.filter (fun u : Fin n => u ∉ F ∧ some (v u) = some true) ∪
        univ.filter (fun u : Fin n => u ∉ F ∧ some (v u) = some false) =
        univ.filter (fun u : Fin n => u ∉ F) := by
      ext u; simp only [mem_union, mem_filter, mem_univ, true_and, Option.some.injEq]
      cases v u <;> simp
    have hcard_sum :
        (univ.filter (fun u : Fin n => u ∉ F ∧ some (v u) = some true)).card +
        (univ.filter (fun u : Fin n => u ∉ F ∧ some (v u) = some false)).card +
        F.card = n := by
      rw [← card_union_of_disjoint hdisj, hunion]
      have h1 : univ.filter (fun u : Fin n => u ∉ F) = univ \ F := by ext u; simp
      rw [h1, card_sdiff_add_card_eq_card (subset_univ F), card_univ, Fintype.card_fin]
    have hreal :
        ((univ.filter (fun u : Fin n => u ∉ F ∧ some (v u) = some true)).card : ℝ) +
        ((univ.filter (fun u : Fin n => u ∉ F ∧ some (v u) = some false)).card : ℝ) +
        (F.card : ℝ) = (n : ℝ) := by exact_mod_cast hcard_sum
    field_simp
    linarith
  have hbyz_lt : popFracByz F < 1 / 3 - ε := by
    rw [popFracByz, div_lt_iff₀ hnR]
    have hFr : (F.card : ℝ) ≤ f := by exact_mod_cast hF
    linarith
  linarith

/-- One 3-step round validity: if fewer than `n ε` correct processors have input `≠ b` and fewer
than `n ε / 4` correct processors are bad, then every good processor reaches grade `2` with value
`b` in Step 2 and keeps `b` after Step 3. -/
private theorem round_validity {n m k f : ℕ} {ε : ℝ}
    (hn : 0 < n) (hk : 0 < k) (hε0 : 0 < ε) (hε1 : ε < 1 / 3)
    (hf : (f : ℝ) < (n : ℝ) * (1 / 3 - ε))
    {F : Finset (Fin n)} (hF : F.card ≤ f)
    {Good : Finset (Fin n)}
    (hGood_corr : ∀ p ∈ Good, p ∉ F)
    (hGood_card : ((univ.filter (fun p : Fin n => p ∉ F ∧ p ∉ Good)).card : ℝ) <
      (n : ℝ) * ε / 4)
    (v : Fin n → Bool) (smp1 smp2 : Fin n → Fin k → Fin n)
    (byz1 byz2 : Fin n → Fin n → Option Bool)
    (emb : Fin m → Fin n) (outC : Fin m → Bool)
    (smp3 : Fin n → Fin k → Fin m) (byz3 : Fin m → Fin n → Option Bool)
    (hGood_step1 : ∀ p ∈ Good, ¬ IsBadStepFor F (fun q => some (v q)) smp1 p (ε / 4))
    (hGood_step2 : ∀ p ∈ Good,
      ¬ IsBadStepFor F (rpkStep1 (2 / 3 - ε / 4) F v smp1 byz1) smp2 p (ε / 4))
    {b : Bool}
    (hval : ((univ.filter (fun p : Fin n => p ∉ F ∧ v p ≠ b)).card : ℝ) < (n : ℝ) * ε) :
    let resp := rpkStep1 (2 / 3 - ε / 4) F v smp1 byz1
    let vg := rpkStep2 F v resp smp2 byz2
    let v' := rpkStep3 F emb vg outC smp3 byz3
    ∀ p ∈ Good, v' p = b := by
  classical
  intro resp vg v'
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  -- Step 1: `α_{1, b} > 2/3`, so every good processor sets `resp p = some b`.
  have hpop1 : 2 / 3 < popFracVal F (fun q => some (v q)) b := by
    rw [popFracVal, lt_div_iff₀ hnR]
    have hdisj : Disjoint (univ.filter (fun u : Fin n => u ∉ F ∧ v u = b))
        (univ.filter (fun u : Fin n => u ∉ F ∧ v u ≠ b)) := by
      rw [Finset.disjoint_filter]; intro u _ h1 h2; exact h2.2 h1.2
    have hunion : univ.filter (fun u : Fin n => u ∉ F ∧ v u = b) ∪
        univ.filter (fun u : Fin n => u ∉ F ∧ v u ≠ b) = univ.filter (fun u : Fin n => u ∉ F) := by
      ext u; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
    have hpart : (univ.filter (fun u : Fin n => u ∉ F ∧ v u = b)).card +
        (univ.filter (fun u : Fin n => u ∉ F ∧ v u ≠ b)).card + F.card = n := by
      rw [← card_union_of_disjoint hdisj, hunion]
      have h1 : univ.filter (fun u : Fin n => u ∉ F) = univ \ F := by ext u; simp
      rw [h1, card_sdiff_add_card_eq_card (subset_univ F), card_univ, Fintype.card_fin]
    have hcard_eq : (univ.filter (fun u : Fin n => u ∉ F ∧ some (v u) = some b)).card =
        (univ.filter (fun u : Fin n => u ∉ F ∧ v u = b)).card := by
      congr 1; ext u; simp
    rw [hcard_eq]
    have hreal : ((univ.filter (fun u : Fin n => u ∉ F ∧ v u = b)).card : ℝ) +
        ((univ.filter (fun u : Fin n => u ∉ F ∧ v u ≠ b)).card : ℝ) + (F.card : ℝ) = n := by
      exact_mod_cast hpart
    have hFr : (F.card : ℝ) ≤ f := by exact_mod_cast hF
    linarith
  have hresp_good : ∀ p ∈ Good, resp p = some b := by
    intro p hp
    have hdev : |popFracVal F (fun q => some (v q)) b -
        smpFracVal F (fun q => some (v q)) smp1 p b| < ε / 4 := by
      by_contra hge
      push Not at hge
      exact hGood_step1 p hp (Or.inl ⟨b, hge⟩)
    have hsmp_gt : 2 / 3 - ε / 4 < smpFracVal F (fun q => some (v q)) smp1 p b := by
      linarith [(abs_lt.mp hdev).2]
    have hcnt_ge : (k : ℝ) * (2 / 3 - ε / 4) ≤
        ((univ.filter (fun j : Fin k =>
          (if smp1 p j ∈ F then byz1 (smp1 p j) p
            else some (v (smp1 p j))) = some b)).card : ℝ) := by
      have hbnd := (smp_count_bounds F (fun q => some (v q)) smp1 byz1 p b).1
      have hbndR : ((univ.filter (fun j : Fin k =>
          smp1 p j ∉ F ∧ some (v (smp1 p j)) = some b)).card : ℝ) ≤
          ((univ.filter (fun j : Fin k =>
            (if smp1 p j ∈ F then byz1 (smp1 p j) p
              else some (v (smp1 p j))) = some b)).card : ℝ) := by
        exact_mod_cast hbnd
      rw [smpFracVal, lt_div_iff₀ hkR] at hsmp_gt
      linarith
    exact rpkStep1_eq_some_of_ge (by linarith) hk F v smp1 byz1 p b hcnt_ge
  -- Step 2: `α_{2, b} > 2/3 + 3ε/4`, so every good processor gets `(b, 2)`.
  have hpop2 : 2 / 3 + 3 * ε / 4 < popFracVal F resp b := by
    rw [popFracVal, lt_div_iff₀ hnR]
    have hsub : Good ⊆ univ.filter (fun u : Fin n => u ∉ F ∧ resp u = some b) := by
      intro u hu
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨hGood_corr u hu, hresp_good u hu⟩
    have hGood_part : Good.card + (univ.filter (fun u : Fin n => u ∉ F ∧ u ∉ Good)).card +
        F.card = n := by
      have hdisj : Disjoint Good (univ.filter (fun u : Fin n => u ∉ F ∧ u ∉ Good)) := by
        rw [Finset.disjoint_left]; intro u hu1 hu2
        simp only [mem_filter, mem_univ, true_and] at hu2; exact hu2.2 hu1
      have hunion : Good ∪ univ.filter (fun u : Fin n => u ∉ F ∧ u ∉ Good) =
          univ.filter (fun u : Fin n => u ∉ F) := by
        ext u; simp only [mem_union, mem_filter, mem_univ, true_and]
        constructor
        · rintro (hu | hu)
          · exact hGood_corr u hu
          · exact hu.1
        · intro hu; by_cases hG : u ∈ Good <;> [exact Or.inl hG; exact Or.inr ⟨hu, hG⟩]
      rw [← card_union_of_disjoint hdisj, hunion]
      have h1 : univ.filter (fun u : Fin n => u ∉ F) = univ \ F := by ext u; simp
      rw [h1, card_sdiff_add_card_eq_card (subset_univ F), card_univ, Fintype.card_fin]
    have hle : (Good.card : ℝ) ≤
        ((univ.filter (fun u : Fin n => u ∉ F ∧ resp u = some b)).card : ℝ) := by
      exact_mod_cast card_le_card hsub
    have hreal : (Good.card : ℝ) +
        ((univ.filter (fun u : Fin n => u ∉ F ∧ u ∉ Good)).card : ℝ) + (F.card : ℝ) = n := by
      exact_mod_cast hGood_part
    have hFr : (F.card : ℝ) ≤ f := by exact_mod_cast hF
    linarith
  intro p hp
  have hdev2 : |popFracVal F resp b - smpFracVal F resp smp2 p b| < ε / 4 := by
    by_contra hge
    push Not at hge
    exact hGood_step2 p hp (Or.inl ⟨b, hge⟩)
  have hsmp2_gt : 2 / 3 < smpFracVal F resp smp2 p b := by
    linarith [(abs_lt.mp hdev2).2, hε0]
  let msg2 (j : Fin k) : Option Bool :=
    if smp2 p j ∈ F then byz2 (smp2 p j) p else resp (smp2 p j)
  have hc2_gt :
      (k : ℝ) * (2 / 3) < ((univ.filter (fun j : Fin k => msg2 j = some b)).card : ℝ) := by
    have hbnd := (smp_count_bounds F resp smp2 byz2 p b).1
    have hbndR : ((univ.filter (fun j : Fin k =>
        smp2 p j ∉ F ∧ resp (smp2 p j) = some b)).card : ℝ) ≤
        ((univ.filter (fun j : Fin k => msg2 j = some b)).card : ℝ) := by
      exact_mod_cast hbnd
    rw [smpFracVal, lt_div_iff₀ hkR] at hsmp2_gt
    linarith
  have hsum2 : ((univ.filter (fun j : Fin k => msg2 j = some true)).card : ℝ) +
      ((univ.filter (fun j : Fin k => msg2 j = some false)).card : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast smp_count_add_opp_le msg2
  have hvg_eq : vg p = (b, 2) := by
    change (if (k : ℝ) * (2 / 3) ≤ ((univ.filter (fun j => msg2 j = some true)).card : ℝ) then
        (true, 2)
      else if (k : ℝ) * (2 / 3) ≤ ((univ.filter (fun j => msg2 j = some false)).card : ℝ) then
        (false, 2)
      else _) = (b, 2)
    cases b
    · have hnotT : ¬ ((k : ℝ) * (2 / 3) ≤
          ((univ.filter (fun j => msg2 j = some true)).card : ℝ)) := by nlinarith
      rw [ite_eq_right hnotT, ite_eq_left hc2_gt.le]
    · rw [ite_eq_left hc2_gt.le]
  simp only [v', rpkStep3, hvg_eq, ↓reduceIte]

/-- One 3-step round agreement on an honest committee `C` (`|C| ≥ n / 4`, `|F_C| < |C|(1/3 - ε)`):
after Step 3, every good processor holds the committee's agreed value `v`. -/
private theorem round_agreement_honest_committee {n m k f : ℕ} {ε : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hk : 0 < k) (hε0 : 0 < ε) (hε1 : ε < 1 / 3)
    (hm_ge : (n : ℝ) / 4 ≤ (m : ℝ))
    (hf : (f : ℝ) < (n : ℝ) * (1 / 3 - ε))
    {F : Finset (Fin n)} (hF : F.card ≤ f)
    {Good : Finset (Fin n)}
    (hGood_card : ((univ.filter (fun p : Fin n => p ∉ F ∧ p ∉ Good)).card : ℝ) <
      (n : ℝ) * ε / 4)
    (v : Fin n → Bool) (smp1 smp2 : Fin n → Fin k → Fin n)
    (byz1 byz2 : Fin n → Fin n → Option Bool)
    (emb : Fin m → Fin n) (hemb_inj : Function.Injective emb)
    (outC : Fin m → Bool)
    (smp3 : Fin n → Fin k → Fin m) (byz3 : Fin m → Fin n → Option Bool)
    (hFC : ((univ.filter (fun u : Fin m => emb u ∈ F)).card : ℝ) < (m : ℝ) * (1 / 3 - ε))
    (hGood_step1 : ∀ p ∈ Good, ¬ IsBadStepFor F (fun q => some (v q)) smp1 p (ε / 4))
    (hGood_step2 : ∀ p ∈ Good,
      ¬ IsBadStepFor F (rpkStep1 (2 / 3 - ε / 4) F v smp1 byz1) smp2 p (ε / 4))
    (hGood_step3 : ∀ p ∈ Good,
      ¬ IsBadStepFor (univ.filter (fun u : Fin m => emb u ∈ F))
        (fun u => some (outC u)) smp3 p (ε / 4))
    (hcomm : CommitteeEpsilonBA (univ.filter (fun u : Fin m => emb u ∈ F))
      (fun u => (rpkStep2 F v (rpkStep1 (2 / 3 - ε / 4) F v smp1 byz1) smp2 byz2 (emb u)).1)
      outC ε) :
    let resp := rpkStep1 (2 / 3 - ε / 4) F v smp1 byz1
    let vg := rpkStep2 F v resp smp2 byz2
    let v' := rpkStep3 F emb vg outC smp3 byz3
    ∃ w : Bool, ∀ p ∈ Good, v' p = w := by
  classical
  intro resp vg v'
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let FC : Finset (Fin m) := univ.filter (fun u => emb u ∈ F)
  obtain ⟨w, X, hXcorr, hXcard, hXout, hXval⟩ := hcomm
  -- Step 2 Knowledge of Agreement: if ANY good processor `p*` gets grade 2 for `b`, then ALL good
  -- processors get value `b` in Step 2 (with grade ≥ 1), forcing `w = b`.
  have hka : ∀ pStar ∈ Good, ∀ b : Bool, vg pStar = (b, 2) →
      (∀ q ∈ Good, (vg q).1 = b) := by
    intro pStar hpStar b hvgStar
    -- Extract `c_b ≥ 2k/3` at `pStar`.
    let msgStar (j : Fin k) : Option Bool :=
      if smp2 pStar j ∈ F then byz2 (smp2 pStar j) pStar else resp (smp2 pStar j)
    have hgeStar : (k : ℝ) * (2 / 3) ≤
        ((univ.filter (fun j : Fin k => msgStar j = some b)).card : ℝ) := by
      change (if (k : ℝ) * (2 / 3) ≤ ((univ.filter (fun j => msgStar j = some true)).card : ℝ)
          then (true, 2)
        else if (k : ℝ) * (2 / 3) ≤ ((univ.filter (fun j => msgStar j = some false)).card : ℝ)
          then (false, 2)
        else if (k : ℝ) * (1 / 3) ≤ ((univ.filter (fun j => msgStar j = some true)).card : ℝ) ∧
          ¬ ((k : ℝ) * (1 / 3) ≤ ((univ.filter (fun j => msgStar j = some false)).card : ℝ))
          then (true, 1)
        else if (k : ℝ) * (1 / 3) ≤ ((univ.filter (fun j => msgStar j = some false)).card : ℝ) ∧
          ¬ ((k : ℝ) * (1 / 3) ≤ ((univ.filter (fun j => msgStar j = some true)).card : ℝ))
          then (false, 1)
        else (v pStar, 0)) = (b, 2) at hvgStar
      split_ifs at hvgStar with h1 h2 h3 h4
      · cases (Prod.mk.inj hvgStar).1; exact h1
      · cases (Prod.mk.inj hvgStar).1; exact h2
      · exfalso; have := (Prod.mk.inj hvgStar).2; simp at this
      · exfalso; have := (Prod.mk.inj hvgStar).2; simp at this
      · exfalso; have := (Prod.mk.inj hvgStar).2; simp at this
    -- Bound `α_{2, b} > 1/3 + ε/2`.
    have hupperStar := (smp_count_bounds F resp smp2 byz2 pStar b).2
    have hupperStarR : ((univ.filter (fun j : Fin k => msgStar j = some b)).card : ℝ) ≤
        ((univ.filter (fun j : Fin k =>
          smp2 pStar j ∉ F ∧ resp (smp2 pStar j) = some b)).card : ℝ) +
        ((univ.filter (fun j : Fin k => smp2 pStar j ∈ F)).card : ℝ) := by
      exact_mod_cast hupperStar
    have hfracStar : 2 / 3 ≤ smpFracVal F resp smp2 pStar b + smpFracByz F smp2 pStar := by
      rw [smpFracVal, smpFracByz, ← add_div, le_div_iff₀ hkR]
      linarith
    have hdevValStar : |popFracVal F resp b - smpFracVal F resp smp2 pStar b| < ε / 4 := by
      by_contra h; push Not at h; exact hGood_step2 pStar hpStar (Or.inl ⟨b, h⟩)
    have hdevByzStar : |popFracByz F - smpFracByz F smp2 pStar| < ε / 4 := by
      by_contra h; push Not at h; exact hGood_step2 pStar hpStar (Or.inr h)
    have hpopByz : popFracByz F < 1 / 3 - ε := by
      rw [popFracByz, div_lt_iff₀ hnR]
      have hFr : (F.card : ℝ) ≤ f := by exact_mod_cast hF
      linarith
    have hpop_b : 1 / 3 + ε / 2 < popFracVal F resp b := by
      have h1 := (abs_lt.mp hdevValStar).1
      have h2 := (abs_lt.mp hdevByzStar).1
      linarith
    -- Since `α_{2, b} > 1/3 + ε/2 > ε/4`, some GOOD processor set `resp p = some b` in Step 1.
    have hex_good_b : ∃ pB ∈ Good, resp pB = some b := by
      by_contra hnone
      push Not at hnone
      have hsub : univ.filter (fun u : Fin n => u ∉ F ∧ resp u = some b) ⊆
          univ.filter (fun u : Fin n => u ∉ F ∧ u ∉ Good) := by
        intro u hu
        simp only [mem_filter, mem_univ, true_and] at hu ⊢
        exact ⟨hu.1, fun huG => hnone u huG hu.2⟩
      have hle : ((univ.filter (fun u : Fin n => u ∉ F ∧ resp u = some b)).card : ℝ) ≤
          ((univ.filter (fun u : Fin n => u ∉ F ∧ u ∉ Good)).card : ℝ) := by
        exact_mod_cast card_le_card hsub
      rw [popFracVal, lt_div_iff₀ hnR] at hpop_b
      linarith
    obtain ⟨pB, hpB, hrespB⟩ := hex_good_b
    -- By Step 1 Agreement, NO good processor has `resp u = some (!b)`, so `α_{2, !b} < ε/4`.
    have hpop_opp : popFracVal F resp (!b) < ε / 4 := by
      rw [popFracVal, div_lt_iff₀ hnR]
      have hsub : univ.filter (fun u : Fin n => u ∉ F ∧ resp u = some (!b)) ⊆
          univ.filter (fun u : Fin n => u ∉ F ∧ u ∉ Good) := by
        intro u hu
        simp only [mem_filter, mem_univ, true_and] at hu ⊢
        refine ⟨hu.1, fun huG => ?_⟩
        cases b
        · exact step1_good_agreement hn hk hf hF v smp1 byz1
            (hGood_step1 pB hpB) (hGood_step1 u huG) hrespB hu.2
        · exact step1_good_agreement hn hk hf hF v smp1 byz1
            (hGood_step1 u huG) (hGood_step1 pB hpB) hu.2 hrespB
      have hle : ((univ.filter (fun u : Fin n => u ∉ F ∧ resp u = some (!b))).card : ℝ) ≤
          ((univ.filter (fun u : Fin n => u ∉ F ∧ u ∉ Good)).card : ℝ) := by
        exact_mod_cast card_le_card hsub
      linarith
    -- Every good processor `q` receives `> k/3` of `b` and `< k/3` of `!b`, so `(vg q).1 = b`.
    intro q hq
    have hdevValQ_b : |popFracVal F resp b - smpFracVal F resp smp2 q b| < ε / 4 := by
      by_contra h; push Not at h; exact hGood_step2 q hq (Or.inl ⟨b, h⟩)
    have hdevValQ_opp : |popFracVal F resp (!b) - smpFracVal F resp smp2 q (!b)| < ε / 4 := by
      by_contra h; push Not at h; exact hGood_step2 q hq (Or.inl ⟨!b, h⟩)
    have hdevByzQ : |popFracByz F - smpFracByz F smp2 q| < ε / 4 := by
      by_contra h; push Not at h; exact hGood_step2 q hq (Or.inr h)
    let msgQ (j : Fin k) : Option Bool :=
      if smp2 q j ∈ F then byz2 (smp2 q j) q else resp (smp2 q j)
    have hq_b_gt : (k : ℝ) * (1 / 3) <
        ((univ.filter (fun j : Fin k => msgQ j = some b)).card : ℝ) := by
      have hsmp_gt : 1 / 3 + ε / 4 < smpFracVal F resp smp2 q b := by
        linarith [(abs_lt.mp hdevValQ_b).2]
      rw [smpFracVal, lt_div_iff₀ hkR] at hsmp_gt
      have hlo : ((univ.filter (fun j : Fin k =>
          smp2 q j ∉ F ∧ resp (smp2 q j) = some b)).card : ℝ) ≤
          ((univ.filter (fun j : Fin k => msgQ j = some b)).card : ℝ) := by
        exact_mod_cast (smp_count_bounds F resp smp2 byz2 q b).1
      nlinarith
    have hq_opp_lt : ((univ.filter (fun j : Fin k => msgQ j = some (!b))).card : ℝ) <
        (k : ℝ) * (1 / 3) := by
      have hsmp_opp : smpFracVal F resp smp2 q (!b) + smpFracByz F smp2 q < 1 / 3 := by
        have h1 := (abs_lt.mp hdevValQ_opp).1
        have h2 := (abs_lt.mp hdevByzQ).1
        linarith
      rw [smpFracVal, smpFracByz, ← add_div, div_lt_iff₀ hkR] at hsmp_opp
      have hhi : ((univ.filter (fun j : Fin k => msgQ j = some (!b))).card : ℝ) ≤
          ((univ.filter (fun j : Fin k => smp2 q j ∉ F ∧ resp (smp2 q j) = some (!b))).card : ℝ) +
          ((univ.filter (fun j : Fin k => smp2 q j ∈ F)).card : ℝ) := by
        exact_mod_cast (smp_count_bounds F resp smp2 byz2 q (!b)).2
      linarith
    change (if (k : ℝ) * (2 / 3) ≤ ((univ.filter (fun j => msgQ j = some true)).card : ℝ)
        then (true, 2)
      else if (k : ℝ) * (2 / 3) ≤ ((univ.filter (fun j => msgQ j = some false)).card : ℝ)
        then (false, 2)
      else if (k : ℝ) * (1 / 3) ≤ ((univ.filter (fun j => msgQ j = some true)).card : ℝ) ∧
        ¬ ((k : ℝ) * (1 / 3) ≤ ((univ.filter (fun j => msgQ j = some false)).card : ℝ))
        then (true, 1)
      else if (k : ℝ) * (1 / 3) ≤ ((univ.filter (fun j => msgQ j = some false)).card : ℝ) ∧
        ¬ ((k : ℝ) * (1 / 3) ≤ ((univ.filter (fun j => msgQ j = some true)).card : ℝ))
        then (false, 1)
      else (v q, 0)).1 = b
    cases b
    · simp only [Bool.not_false] at hq_opp_lt
      have hnotT_hi : ¬ ((k : ℝ) * (2 / 3) ≤
          ((univ.filter (fun j => msgQ j = some true)).card : ℝ)) := by nlinarith
      have hnotT_lo : ¬ ((k : ℝ) * (1 / 3) ≤
          ((univ.filter (fun j => msgQ j = some true)).card : ℝ)) := not_le.mpr hq_opp_lt
      rw [ite_eq_right hnotT_hi]
      by_cases hFhi : (k : ℝ) * (2 / 3) ≤ ((univ.filter (fun j => msgQ j = some false)).card : ℝ)
      · rw [ite_eq_left hFhi]
      · rw [ite_eq_right hFhi, ite_eq_right (fun h => hnotT_lo h.1),
          ite_eq_left ⟨hq_b_gt.le, hnotT_lo⟩]
    · simp only [Bool.not_true] at hq_opp_lt
      have hnotF_hi : ¬ ((k : ℝ) * (2 / 3) ≤
          ((univ.filter (fun j => msgQ j = some false)).card : ℝ)) := by nlinarith
      have hnotF_lo : ¬ ((k : ℝ) * (1 / 3) ≤
          ((univ.filter (fun j => msgQ j = some false)).card : ℝ)) := not_le.mpr hq_opp_lt
      by_cases hThi : (k : ℝ) * (2 / 3) ≤ ((univ.filter (fun j => msgQ j = some true)).card : ℝ)
      · rw [ite_eq_left hThi]
      · rw [ite_eq_right hThi, ite_eq_right hnotF_hi, ite_eq_left ⟨hq_b_gt.le, hnotF_lo⟩]
  -- Step 3: committee `C` has `α_{3, w} > 2/3`, so every good processor sees strict majority `w`
  -- from `C`, and any good processor with grade 2 already has value `b = w`.
  have hpop3 : 2 / 3 < popFracVal FC (fun u => some (outC u)) w := by
    rw [popFracVal, lt_div_iff₀ hmR]
    have hdisjFX : Disjoint FC X := by
      rw [Finset.disjoint_left]; intro u huF huX; exact hXcorr u huX huF
    have hsub : univ.filter (fun u : Fin m => u ∉ FC ∧ u ∉ X) ⊆
        univ.filter (fun u : Fin m => u ∉ FC ∧ some (outC u) = some w) := by
      intro u hu
      simp only [mem_filter, mem_univ, true_and, Option.some.injEq] at hu ⊢
      exact ⟨hu.1, hXout u hu.1 hu.2⟩
    have hpart : (univ.filter (fun u : Fin m => u ∉ FC ∧ u ∉ X)).card + (FC ∪ X).card = m := by
      have hdisj : Disjoint (univ.filter (fun u : Fin m => u ∉ FC ∧ u ∉ X)) (FC ∪ X) := by
        rw [Finset.disjoint_left]; intro u h1 h2
        simp only [mem_filter, mem_univ, true_and, mem_union] at h1 h2
        rcases h2 with h | h <;> [exact h1.1 h; exact h1.2 h]
      rw [← card_union_of_disjoint hdisj]
      have hunion : univ.filter (fun u : Fin m => u ∉ FC ∧ u ∉ X) ∪ (FC ∪ X) = univ := by
        ext u; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; tauto
      rw [hunion, card_univ, Fintype.card_fin]
    have hle : ((univ.filter (fun u : Fin m => u ∉ FC ∧ u ∉ X)).card : ℝ) ≤
        ((univ.filter (fun u : Fin m => u ∉ FC ∧ some (outC u) = some w)).card : ℝ) := by
      exact_mod_cast card_le_card hsub
    have hreal : ((univ.filter (fun u : Fin m => u ∉ FC ∧ u ∉ X)).card : ℝ) +
        (FC.card : ℝ) + (X.card : ℝ) = m := by
      have h1 : ((univ.filter (fun u : Fin m => u ∉ FC ∧ u ∉ X)).card : ℝ) +
          ((FC ∪ X).card : ℝ) = m := by exact_mod_cast hpart
      have h2 : ((FC ∪ X).card : ℝ) = (FC.card : ℝ) + (X.card : ℝ) := by
        exact_mod_cast card_union_of_disjoint hdisjFX
      linarith
    linarith
  refine ⟨w, fun p hp => ?_⟩
  simp only [v', rpkStep3]
  by_cases hgr : (vg p).2 = 2
  · rw [ite_eq_left hgr]
    have hvg_eq : vg p = ((vg p).1, 2) := Prod.ext rfl hgr
    have hall_good : ∀ q ∈ Good, (vg q).1 = (vg p).1 := hka p hp (vg p).1 hvg_eq
    have hw_eq : w = (vg p).1 := by
      apply hXval (vg p).1
      have hsub : (univ.filter (fun u : Fin m => u ∉ FC ∧ (vg (emb u)).1 ≠ (vg p).1)).map
          ⟨emb, hemb_inj⟩ ⊆ univ.filter (fun q : Fin n => q ∉ F ∧ q ∉ Good) := by
        intro q hq
        simp only [mem_map, Function.Embedding.coeFn_mk, mem_filter, mem_univ, true_and, FC] at hq ⊢
        rcases hq with ⟨u, ⟨huF, hune⟩, rfl⟩
        exact ⟨huF, fun huG => hune (hall_good (emb u) huG)⟩
      have hle : ((univ.filter (fun u : Fin m => u ∉ FC ∧ (vg (emb u)).1 ≠ (vg p).1)).card : ℝ) ≤
          ((univ.filter (fun q : Fin n => q ∉ F ∧ q ∉ Good)).card : ℝ) := by
        have h1 := card_le_card hsub
        rw [card_map] at h1
        exact_mod_cast h1
      have hme : (n : ℝ) * ε / 4 ≤ (m : ℝ) * ε := by nlinarith
      linarith
    exact hw_eq.symm
  · rw [ite_eq_right hgr]
    have hdev3 : |popFracVal FC (fun u => some (outC u)) w -
        smpFracVal FC (fun u => some (outC u)) smp3 p w| < ε / 4 := by
      by_contra h; push Not at h; exact hGood_step3 p hp (Or.inl ⟨w, h⟩)
    have hsmp3_gt : 1 / 2 < smpFracVal FC (fun u => some (outC u)) smp3 p w := by
      have h1 := (abs_lt.mp hdev3).2
      linarith
    let msg3 (j : Fin k) : Option Bool :=
      if emb (smp3 p j) ∈ F then byz3 (smp3 p j) p else some (outC (smp3 p j))
    have hlo : ((univ.filter (fun j : Fin k =>
        smp3 p j ∉ FC ∧ some (outC (smp3 p j)) = some w)).card : ℝ) ≤
        ((univ.filter (fun j : Fin k => msg3 j = some w)).card : ℝ) := by
      have hsub : univ.filter (fun j : Fin k => smp3 p j ∉ FC ∧ some (outC (smp3 p j)) = some w) ⊆
          univ.filter (fun j : Fin k => msg3 j = some w) := by
        intro j hj
        simp only [mem_filter, mem_univ, true_and, FC] at hj ⊢
        simp only [msg3, hj.1, ↓reduceIte, hj.2]
      exact_mod_cast card_le_card hsub
    rw [smpFracVal, lt_div_iff₀ hkR] at hsmp3_gt
    have hsum3 : ((univ.filter (fun j : Fin k => msg3 j = some true)).card : ℝ) +
        ((univ.filter (fun j : Fin k => msg3 j = some false)).card : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast smp_count_add_opp_le msg3
    have hstrict : (univ.filter (fun j : Fin k => msg3 j = some (!w))).card <
        (univ.filter (fun j : Fin k => msg3 j = some w)).card := by
      have hreal : ((univ.filter (fun j : Fin k => msg3 j = some (!w))).card : ℝ) <
          ((univ.filter (fun j : Fin k => msg3 j = some w)).card : ℝ) := by
        cases w <;> simp only [Bool.not_false, Bool.not_true] at * <;> linarith
      exact_mod_cast hreal
    cases w
    · simp only [decide_eq_false_iff_not, not_lt]
      simp only [Bool.not_false] at hstrict
      exact hstrict.le
    · simp only [decide_eq_true_eq]
      exact hstrict

/-! ### Repaired Lemma 6 (`main.tex:443-456`) -/

/-- **Lemma 6 (repaired, `main.tex:443-456`)**: for `n > 2`,
`k > 0`, `ε ∈ (0, 1/3)`, and `f < n (1/3 - ε)`, if the sampling choice is not bad (fewer than
`n ε / 4` correct processors have deviation `≥ ε / 4` on any `α_{s, b}` or `β_s`), and each
sufficiently honest committee solves `ε`-BA, then repaired Probabilistic `ε`-RPK (with Step-1
threshold `k (2/3 - ε/4)`) achieves `ε`-Agreement and `ε`-Validity. -/
theorem lemma_good_implies_correct {n k f : ℕ} {ε : ℝ}
    (hn : 2 < n) (hk : 0 < k) (hε0 : 0 < ε) (hε1 : ε < 1 / 3)
    (hf : (f : ℝ) < (n : ℝ) * (1 / 3 - ε))
    {F : Finset (Fin n)} (hF : F.card ≤ f)
    (x : Fin n → Bool) (smp : SamplingChoice n k) (adv : RPKAdversary n)
    (outC1 : Fin (n / 2) → Bool) (outC2 : Fin (n - n / 2) → Bool)
    (hC1 : ((faultyC1 F).card : ℝ) < ((n / 2 : ℕ) : ℝ) * (1 / 3 - ε) →
      CommitteeEpsilonBA (faultyC1 F)
        (fun u => ((runRPK (2 / 3 - ε / 4) F x smp adv outC1 outC2).vg2 (embedC1 n u)).1)
        outC1 ε)
    (hC2 : ((faultyC2 F).card : ℝ) < ((n - n / 2 : ℕ) : ℝ) * (1 / 3 - ε) →
      CommitteeEpsilonBA (faultyC2 F)
        (fun u => ((runRPK (2 / 3 - ε / 4) F x smp adv outC1 outC2).vg5 (embedC2 n u)).1)
        outC2 ε)
    (hNotBad : ∀ Bad : Finset (Fin n),
      (∀ p ∈ Bad, p ∉ F ∧
        IsBadFor F x (runRPK (2 / 3 - ε / 4) F x smp adv outC1 outC2) smp outC1 outC2 p (ε / 4)) →
      (Bad.card : ℝ) < (n : ℝ) * ε / 4) :
    ∃ (v : Bool) (X : Finset (Fin n)),
      (∀ p ∈ X, p ∉ F) ∧
      (X.card : ℝ) < (n : ℝ) * ε ∧
      (∀ p ∉ F, p ∉ X → (runRPK (2 / 3 - ε / 4) F x smp adv outC1 outC2).out6 p = v) ∧
      (∀ b : Bool,
        ((univ.filter (fun p : Fin n => p ∉ F ∧ x p ≠ b)).card : ℝ) < (n : ℝ) * ε → v = b) := by
  classical
  set tr := runRPK (2 / 3 - ε / 4) F x smp adv outC1 outC2
  let Bad : Finset (Fin n) :=
    univ.filter (fun p => p ∉ F ∧ IsBadFor F x tr smp outC1 outC2 p (ε / 4))
  let Good : Finset (Fin n) :=
    univ.filter (fun p => p ∉ F ∧ ¬ IsBadFor F x tr smp outC1 outC2 p (ε / 4))
  have hGood_corr : ∀ p ∈ Good, p ∉ F := fun p hp => (mem_filter.mp hp).2.1
  have hGood_comp : univ.filter (fun p : Fin n => p ∉ F ∧ p ∉ Good) = Bad := by
    ext p
    simp only [Bad, Good, mem_filter, mem_univ, true_and, not_and, not_not]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨h1, h2 h1⟩
    · intro ⟨h1, h2⟩; exact ⟨h1, fun _ => h2⟩
  have hBad_card : (Bad.card : ℝ) < (n : ℝ) * ε / 4 :=
    hNotBad Bad (fun p hp => (mem_filter.mp hp).2)
  have hGood_card : ((univ.filter (fun p : Fin n => p ∉ F ∧ p ∉ Good)).card : ℝ) <
      (n : ℝ) * ε / 4 := by
    rw [hGood_comp]; exact hBad_card
  have hBad_lt_neps : (Bad.card : ℝ) < (n : ℝ) * ε := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    nlinarith
  have hG1 : ∀ p ∈ Good, ¬ IsBadStepFor F (fun q => some (x q)) smp.step1 p (ε / 4) :=
    fun p hp h => (mem_filter.mp hp).2.2 (Or.inl h)
  have hG2 : ∀ p ∈ Good, ¬ IsBadStepFor F tr.resp1 smp.step2 p (ε / 4) :=
    fun p hp h => (mem_filter.mp hp).2.2 (Or.inr (Or.inl h))
  have hG3 : ∀ p ∈ Good,
      ¬ IsBadStepFor (faultyC1 F) (fun u => some (outC1 u)) smp.step3 p (ε / 4) :=
    fun p hp h => (mem_filter.mp hp).2.2 (Or.inr (Or.inr (Or.inl h)))
  have hG4 : ∀ p ∈ Good, ¬ IsBadStepFor F (fun q => some (tr.val3 q)) smp.step4 p (ε / 4) :=
    fun p hp h => (mem_filter.mp hp).2.2 (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have hG5 : ∀ p ∈ Good, ¬ IsBadStepFor F tr.resp4 smp.step5 p (ε / 4) :=
    fun p hp h => (mem_filter.mp hp).2.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have hG6 : ∀ p ∈ Good,
      ¬ IsBadStepFor (faultyC2 F) (fun u => some (outC2 u)) smp.step6 p (ε / 4) :=
    fun p hp h => (mem_filter.mp hp).2.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  -- First prove `∃ v, ∀ p ∈ Good, tr.out6 p = v` (`ε`-Agreement).
  have hagree : ∃ v : Bool, ∀ p ∈ Good, tr.out6 p = v := by
    have hm1_ge : (n : ℝ) / 4 ≤ ((n / 2 : ℕ) : ℝ) := by
      have hnat : n ≤ 4 * (n / 2) := by omega
      have hreal : (n : ℝ) ≤ 4 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hm2_ge : (n : ℝ) / 4 ≤ ((n - n / 2 : ℕ) : ℝ) := by
      have hnat : n ≤ 4 * (n - n / 2) := by omega
      have hreal : (n : ℝ) ≤ 4 * ((n - n / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    rcases exists_honest_committee hf hF with hhon1 | hhon2
    · obtain ⟨w, hw⟩ := round_agreement_honest_committee (by omega) (by omega) hk hε0 hε1 hm1_ge
        hf hF hGood_card x smp.step1 smp.step2 adv.byz1 adv.byz2
        (embedC1 n) (embedC1_injective n) outC1 smp.step3 adv.byz3 hhon1 hG1 hG2 hG3 (hC1 hhon1)
      have hdisagree : ((univ.filter (fun p : Fin n => p ∉ F ∧ tr.val3 p ≠ w)).card : ℝ) <
          (n : ℝ) * ε := by
        have hsub : univ.filter (fun p : Fin n => p ∉ F ∧ tr.val3 p ≠ w) ⊆ Bad := by
          intro p hp
          simp only [mem_filter, mem_univ, true_and] at hp
          rw [← hGood_comp, mem_filter]
          exact ⟨mem_univ p, hp.1, fun hpG => hp.2 (hw p hpG)⟩
        have hle : ((univ.filter (fun p : Fin n => p ∉ F ∧ tr.val3 p ≠ w)).card : ℝ) ≤
            (Bad.card : ℝ) := by exact_mod_cast card_le_card hsub
        linarith
      exact ⟨w, round_validity (by omega) hk hε0 hε1 hf hF hGood_corr hGood_card
        tr.val3 smp.step4 smp.step5 adv.byz4 adv.byz5 (embedC2 n) outC2 smp.step6 adv.byz6
        hG4 hG5 hdisagree⟩
    · exact round_agreement_honest_committee (by omega) (by omega) hk hε0 hε1 hm2_ge
        hf hF hGood_card tr.val3 smp.step4 smp.step5 adv.byz4 adv.byz5
        (embedC2 n) (embedC2_injective n) outC2 smp.step6 adv.byz6 hhon2 hG4 hG5 hG6 (hC2 hhon2)
  -- Check that `Good` is nonempty so `v` is uniquely pinned in the `ε`-Validity branch.
  have hGood_nonempty : Good.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hcard : Bad.card + F.card = n := by
      have h1 : Bad = univ.filter (fun p : Fin n => p ∉ F) := by
        rw [← hGood_comp, hempty]; ext p; simp
      rw [h1]
      have h2 : univ.filter (fun p : Fin n => p ∉ F) = univ \ F := by ext p; simp
      rw [h2, card_sdiff_add_card_eq_card (subset_univ F), card_univ, Fintype.card_fin]
    have hreal : (Bad.card : ℝ) + (F.card : ℝ) = n := by exact_mod_cast hcard
    have hFr : (F.card : ℝ) ≤ f := by exact_mod_cast hF
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    nlinarith
  obtain ⟨v, hv⟩ := hagree
  refine ⟨v, Bad, fun p hp => (mem_filter.mp hp).2.1, hBad_lt_neps, ?_, ?_⟩
  · intro p hpF hpBad
    have hpGood : p ∈ Good := by
      simp only [Good, mem_filter, mem_univ, true_and]
      refine ⟨hpF, fun hbad => hpBad ?_⟩
      simp only [Bad, mem_filter, mem_univ, true_and]
      exact ⟨hpF, hbad⟩
    exact hv p hpGood
  · intro b hb
    have hstep3_b : ∀ p ∈ Good, tr.val3 p = b :=
      round_validity (by omega) hk hε0 hε1 hf hF hGood_corr hGood_card
        x smp.step1 smp.step2 adv.byz1 adv.byz2 (embedC1 n) outC1 smp.step3 adv.byz3 hG1 hG2 hb
    have hdisagree : ((univ.filter (fun p : Fin n => p ∉ F ∧ tr.val3 p ≠ b)).card : ℝ) <
        (n : ℝ) * ε := by
      have hsub : univ.filter (fun p : Fin n => p ∉ F ∧ tr.val3 p ≠ b) ⊆ Bad := by
        intro p hp
        simp only [mem_filter, mem_univ, true_and] at hp
        rw [← hGood_comp, mem_filter]
        exact ⟨mem_univ p, hp.1, fun hpG => hp.2 (hstep3_b p hpG)⟩
      have hle : ((univ.filter (fun p : Fin n => p ∉ F ∧ tr.val3 p ≠ b)).card : ℝ) ≤
          (Bad.card : ℝ) := by exact_mod_cast card_le_card hsub
      linarith
    have hstep6_b : ∀ p ∈ Good, tr.out6 p = b :=
      round_validity (by omega) hk hε0 hε1 hf hF hGood_corr hGood_card
        tr.val3 smp.step4 smp.step5 adv.byz4 adv.byz5 (embedC2 n) outC2 smp.step6 adv.byz6
        hG4 hG5 hdisagree
    obtain ⟨p₀, hp₀⟩ := hGood_nonempty
    exact (hv p₀ hp₀).symm.trans (hstep6_b p₀ hp₀)

end Papers.arxiv_2602_05356
