module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Dépernet, Engel Lefaucheux,
   "Execution-Time Opacity in (Controllable) Timed Automata is Hard", arXiv:2610.15478,
   https://arxiv.org/abs/2610.15478, DOI: https://doi.org/10.4204/EPTCS.454.7. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15478.BitProgEval
import Papers.arxiv_2610_15478.NumberTheory
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reduction from Succinct 3-CNF Satisfiability to `BitProg` Good-Tick Existence

This file assembles `progOfDecoder (code : CircuitCode) (Q L : ℕ) : BitProg` from the circuit
evaluation, clause-copying, and trial-division prime-finder blocks in `BitProgEval`, together
with the constant-period Phase B remainder loop (`emitPhaseB`), the mask loop (`emitMaskLoop`),
and a Chinese Remainder Theorem assignment encoding (`exists_nat_dvd_nth_prime_iff`), proving
`progOfDecoder_goodTick_iff`.
-/

public section

namespace Papers.arxiv_2610_15478

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Logic.PL

private lemma reg_vals'' :
    rZero = 0 ∧ rBranch = 1 ∧ rTmp0 = 2 ∧ rTmp1 = 3 ∧ rCarry = 4 ∧
    rEq = 5 ∧ rFlag = 6 ∧ rSign0 = 7 ∧ rSign1 = 8 ∧ rSign2 = 9 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma getD_set_eq'' (r : List Bool) {i : ℕ} (hi : i < r.length) (b : Bool) :
    (r.set i b).getD i false = b := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]

private lemma getD_set_ne'' (r : List Bool) {i j : ℕ} (hne : i ≠ j) (b : Bool) :
    (r.set i b).getD j false = r.getD j false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

/-! ### Part 4: Phase B Loop, Mask Loop, and `progOfDecoder` -/

/-- Exact tick period `K = 31 + 51 * W` of the Phase B remainder loop and mask loop. -/
abbrev phaseBPeriod (W : ℕ) : ℕ := 31 + 51 * W

/-- Exact static instruction count of `emitPhaseB`. -/
abbrev phaseBLen (W : ℕ) : ℕ := 32 + 51 * W

/-- Phase B loop: tests `rFlag`, emits `.markBad` at tick `+ 1` iff `rFlag = true`, updates
`r_j := (r_j + 1) % p_j` (`j = 0, 1, 2`), recomputes `rFlag`, and loops back in exact period
`phaseBPeriod W = 31 + 51 * W` ticks. -/
@[expose] def emitPhaseB (W pc0 : ℕ) : List BitInstr :=
  let p3 := pc0 + 3
  let p4 := p3 + (3 + 14 * W)
  let p5 := p4 + (3 + 14 * W)
  let p6 := p5 + (3 + 14 * W)
  [.branch rFlag (pc0 + 1) (pc0 + 2),
   .setConst rZero false p3,
   .markBad p3] ++
  emitStepMod (regBase 6 W) (regBase 3 W) W p3 ++
  emitStepMod (regBase 7 W) (regBase 4 W) W p4 ++
  emitStepMod (regBase 8 W) (regBase 5 W) W p5 ++
  emitComputeBadFlag W p6 ++
  [.setConst rZero false pc0]

lemma length_emitPhaseB (W pc0 : ℕ) : (emitPhaseB W pc0).length = phaseBLen W := by
  simp [emitPhaseB, phaseBLen, length_emitStepMod, length_emitComputeBadFlag]; ring

lemma wellFormed_emitPhaseB {R W pc0 : ℕ} (hR : 10 + 9 * W ≤ R) :
    (emitPhaseB W pc0).all (BitInstr.wellFormed R) = true := by
  rcases reg_vals'' with ⟨_, _, _, _, _, _, _, _, _, _⟩
  have : regBase 3 W = 10 + 3 * W := rfl; have : regBase 4 W = 10 + 4 * W := rfl
  have : regBase 5 W = 10 + 5 * W := rfl; have : regBase 6 W = 10 + 6 * W := rfl
  have : regBase 7 W = 10 + 7 * W := rfl; have : regBase 8 W = 10 + 8 * W := rfl
  simp only [emitPhaseB, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, BitInstr.wellFormed_def, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨by omega, by omega⟩,
    wellFormed_emitStepMod (by omega) (by omega) (by omega)⟩,
    wellFormed_emitStepMod (by omega) (by omega) (by omega)⟩,
    wellFormed_emitStepMod (by omega) (by omega) (by omega)⟩,
    wellFormed_emitComputeBadFlag hR⟩, by omega⟩

/-- Mask ring of length `K ≥ 3`: marks every offset `j ≠ 1` bad and leaves `j = 1` clean. -/
@[expose] def emitMaskLoop (K pc0 : ℕ) : List BitInstr :=
  (List.range K).map fun j ↦
    let nxt := if j + 1 < K then pc0 + j + 1 else pc0
    if j = 1 then .setConst rZero false nxt else .markBad nxt

lemma length_emitMaskLoop (K pc0 : ℕ) : (emitMaskLoop K pc0).length = K := by
  simp [emitMaskLoop]

lemma wellFormed_emitMaskLoop {R K pc0 : ℕ} (hR : 1 ≤ R) :
    (emitMaskLoop K pc0).all (BitInstr.wellFormed R) = true := by
  rcases reg_vals'' with ⟨_, _, _, _, _, _, _, _, _, _⟩
  simp only [emitMaskLoop, List.all_map, List.all_eq_true, List.mem_range, Function.comp_def]
  intro j _; split_ifs <;> simp [BitInstr.wellFormed_def] <;> omega

/-- Register width `W` chosen for label bit-width `L`. -/
abbrev widthOf (L : ℕ) : ℕ := max 10 (2 * L + 7)

/-- Barrier tick `T_0` for `progOfDecoder`. -/
@[expose] def barrierTick (Q L G : ℕ) : ℕ :=
  let W := widthOf L
  2 + Q + 3 * G + 6 * W + 6 * L + 25 + 2 ^ (4 * W + 8)

/-- Compile a succinct 3-CNF decoder circuit `(code, Q, L)` into a `BitProg`. -/
@[expose] def progOfDecoder (code : CircuitCode) (Q L : ℕ) : BitProg :=
  let W := widthOf L
  let G := code.1.length
  let K := phaseBPeriod W
  let T0 := barrierTick Q L G
  let maskStart := 2
  let mainStart := 3 + K
  let pcEval := 3 + K + Q
  let pcCopy := 3 + K + Q + 3 * G
  let base := 3 + K + Q + 3 * G + 6 * L
  let pcP0 := base + (6 + 3 * W)
  let pcP1 := base + (24 + 68 * W)
  let pcP2 := base + (42 + 133 * W)
  let pcZR0 := base + (60 + 198 * W)
  let pcZR1 := base + (60 + 199 * W)
  let pcZR2 := base + (60 + 200 * W)
  let pcFlag0 := base + (60 + 201 * W)
  let pcPhaseB := base + (80 + 210 * W)
  let nondetIdx := (List.range Q).map fun i ↦
    BitInstr.nondet (wireBase W + i) (mainStart + i + 1)
  { numRegs := numRegsOf W Q G
    instrs :=
      [.nondet rBranch 1,
       .branch rBranch maskStart mainStart,
       .waitUntil T0 (maskStart + 1)] ++
      emitMaskLoop K (maskStart + 1) ++
      nondetIdx ++
      emitEvalGates W Q code.1 pcEval ++
      emitCopyClause code.2 W Q G L pcCopy ++
      emitPrimeFinder (regBase 0 W) (regBase 3 W) W pcP0 ++
      emitPrimeFinder (regBase 1 W) (regBase 4 W) W pcP1 ++
      emitPrimeFinder (regBase 2 W) (regBase 5 W) W pcP2 ++
      emitZeroW (regBase 6 W) W pcZR0 ++
      emitZeroW (regBase 7 W) W pcZR1 ++
      emitZeroW (regBase 8 W) W pcZR2 ++
      emitComputeBadFlag W pcFlag0 ++
      [.waitUntil T0 pcPhaseB] ++
      emitPhaseB W pcPhaseB
    minGoodTick := T0 + 1 }

private lemma list_all_append_true {α : Type*} {p : α → Bool} {a b : List α}
    (ha : a.all p = true) (hb : b.all p = true) : (a ++ b).all p = true := by
  rw [List.all_append, ha, hb]; rfl

lemma progOfDecoder_wellFormed (code : CircuitCode) (Q L : ℕ) :
    (progOfDecoder code Q L).WellFormed := by
  rcases reg_vals'' with ⟨_, _, _, _, _, _, _, _, _, _⟩
  have hLW : L ≤ widthOf L := by simp [widthOf]; omega
  have hnr : numRegsOf (widthOf L) Q code.1.length =
      10 + 14 * widthOf L + Q + code.1.length := rfl
  have hwb : wireBase (widthOf L) = 10 + 14 * widthOf L := rfl
  have hrb : ∀ k, regBase k (widthOf L) = 10 + k * widthOf L := fun _ ↦ rfl
  have hhead : ∀ T0 m1, ([BitInstr.nondet rBranch 1, .branch rBranch 2 m1,
      .waitUntil T0 3]).all
        (BitInstr.wellFormed (numRegsOf (widthOf L) Q code.1.length)) = true := by
    intro T0 m1
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      BitInstr.wellFormed_def,
      decide_eq_true_eq]
    exact ⟨by omega, by omega⟩
  have hnondet : ∀ m1, ((List.range Q).map fun i ↦
      BitInstr.nondet (wireBase (widthOf L) + i) (m1 + i + 1)).all
        (BitInstr.wellFormed (numRegsOf (widthOf L) Q code.1.length)) = true := by
    intro m1
    simp only [List.all_map, List.all_eq_true, List.mem_range, Function.comp_def,
      BitInstr.wellFormed_def, decide_eq_true_eq]
    intro i hi; omega
  have hwait : ∀ T0 pcB, ([BitInstr.waitUntil T0 pcB]).all
      (BitInstr.wellFormed (numRegsOf (widthOf L) Q code.1.length)) = true := fun _ _ ↦ rfl
  unfold progOfDecoder; simp only [BitProg.WellFormed_def]
  refine list_all_append_true (list_all_append_true (list_all_append_true (list_all_append_true
    (list_all_append_true (list_all_append_true (list_all_append_true (list_all_append_true
    (list_all_append_true (list_all_append_true (list_all_append_true (list_all_append_true
    (list_all_append_true (hhead ..) (wellFormed_emitMaskLoop (by omega))) (hnondet ..))
    (wellFormed_emitEvalGates le_rfl))
    (wellFormed_emitCopyClause hLW le_rfl))
    (wellFormed_emitPrimeFinder (by rw [hrb]; omega) (by rw [hrb]; omega) (by omega)))
    (wellFormed_emitPrimeFinder (by rw [hrb]; omega) (by rw [hrb]; omega) (by omega)))
    (wellFormed_emitPrimeFinder (by rw [hrb]; omega) (by rw [hrb]; omega) (by omega)))
    (wellFormed_emitZeroW (by rw [hrb]; omega)))
    (wellFormed_emitZeroW (by rw [hrb]; omega)))
    (wellFormed_emitZeroW (by rw [hrb]; omega)))
    (wellFormed_emitComputeBadFlag (by omega)))
    (hwait ..))
    (wellFormed_emitPhaseB (by omega))

/-! ### Part 5: Chinese Remainder Theorem Assignment Encoding -/

/-- Every Boolean assignment `σ : ℕ → Bool` on variables `< N` is realized by divisibility
by the first `N` primes for some natural number `D : ℕ`. -/
lemma exists_nat_dvd_nth_prime_iff (σ : ℕ → Bool) (N : ℕ) :
    ∃ D : ℕ, ∀ v < N, decide (Nat.nth Nat.Prime v ∣ D) = σ v := by
  let s : ℕ → ℕ := Nat.nth Nat.Prime
  let a : ℕ → ℕ := fun v ↦ if σ v then 0 else 1
  have hcop : (List.range N).Pairwise (Function.onFun Nat.Coprime s) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hlt : i < j := by
      have hi' : (List.range N)[i] = i := List.getElem_range hi
      have hj' : (List.range N)[j] = j := List.getElem_range hj
      exact hij
    have hp1 : (s (List.range N)[i]).Prime :=
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    have hp2 : (s (List.range N)[j]).Prime :=
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    have hne : s (List.range N)[i] ≠ s (List.range N)[j] := by
      have hsm := Nat.nth_strictMono Nat.infinite_setOfPred_prime
      simp only [List.getElem_range]
      exact (hsm hlt).ne
    exact (hp1.coprime_iff_not_dvd).mpr fun hdvd ↦
      hne ((hp2.eq_one_or_self_of_dvd _ hdvd).resolve_left hp1.ne_one)
  let res := Nat.chineseRemainderOfList a s (List.range N) hcop
  refine ⟨res.1, fun v hv ↦ ?_⟩
  have hmod : res.1 ≡ a v [MOD s v] := res.2 v (List.mem_range.mpr hv)
  have hge2 : 2 ≤ s v := (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime v).two_le
  have hrem : res.1 % s v = a v := by
    rw [Nat.ModEq] at hmod
    rw [hmod, Nat.mod_eq_of_lt (by dsimp only [a]; split_ifs <;> omega)]
  cases hσ : σ v
  · have : res.1 % s v = 1 := by simp [hrem, a, hσ]
    have hnd : ¬ s v ∣ res.1 := fun hd ↦ by rw [Nat.mod_eq_zero_of_dvd hd] at this; omega
    simp [s, hnd]
  · have : res.1 % s v = 0 := by simp [hrem, a, hσ]
    have hd : s v ∣ res.1 := Nat.dvd_of_mod_eq_zero this
    simp [s, hd]

/-! ### Part 6: Soundness and Completeness of `progOfDecoder` -/

/-- Prime bound: for `v < 2 ^ L` and `W = widthOf L`, `Nat.nth Nat.Prime v + 1 < 2 ^ W`. -/
private lemma nth_prime_add_one_lt_two_pow_width {v L : ℕ} (hv : v < 2 ^ L) :
    Nat.nth Nat.Prime v + 1 < 2 ^ widthOf L := by
  have hq := nth_prime_le_quadratic v
  have h2L : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hv3 : v + 3 ≤ 3 * 2 ^ L := by omega
  have hsq : (v + 3) ^ 2 ≤ 9 * 2 ^ (2 * L) := by
    have : 2 ^ (2 * L) = 2 ^ L * 2 ^ L := by rw [two_mul, pow_add]
    nlinarith only [hv3, this]
  have h1 : 8 * (v + 3) ^ 2 + 1 < 2 ^ (2 * L + 7) := by
    have : 2 ^ (2 * L + 7) = 128 * 2 ^ (2 * L) := by rw [pow_add]; ring
    have hpos : 1 ≤ 2 ^ (2 * L) := Nat.one_le_two_pow
    nlinarith only [hsq, this, hpos]
  have hle : 2 * L + 7 ≤ widthOf L := le_max_right _ _
  exact lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by omega) hle)

/-- Phase B invariant: for every `D : ℕ`, entering `pcPhaseB` at `t0` with `r_j = 0`, `p_j ≥ 2`,
and `rFlag = falsified(0)` reaches `pcPhaseB` at `t0 + D * K` with `r_j = D % p_j` and
`rFlag = falsified(D)`, and hits `.markBad` at tick `t0 + D * K + 1` iff `falsified(D) = true`,
and hits NO `.markBad` at any other tick in `[t0, t0 + (D + 1) * K)`. -/
private lemma phaseB_exec {P : BitProg} {W pcB t0 : ℕ} {r0 : List Bool}
    (hlen : r0.length = P.numRegs) (hR : 10 + 9 * W ≤ P.numRegs)
    (hp0 : 2 ≤ readBits r0 (regBase 3 W) W)
    (hp1 : 2 ≤ readBits r0 (regBase 4 W) W)
    (hp2 : 2 ≤ readBits r0 (regBase 5 W) W)
    (hr0 : readBits r0 (regBase 6 W) W = 0)
    (hr1 : readBits r0 (regBase 7 W) W = 0)
    (hr2 : readBits r0 (regBase 8 W) W = 0)
    (hfl0 : r0.getD rFlag false =
      (((decide (0 % readBits r0 (regBase 3 W) W = 0) != r0.getD rSign0 false) &&
        (decide (0 % readBits r0 (regBase 4 W) W = 0) != r0.getD rSign1 false)) &&
        (decide (0 % readBits r0 (regBase 5 W) W = 0) != r0.getD rSign2 false)))
    (hblk : BlockAt P pcB (emitPhaseB W pcB)) :
    let K := phaseBPeriod W
    let p0 := readBits r0 (regBase 3 W) W
    let p1 := readBits r0 (regBase 4 W) W
    let p2 := readBits r0 (regBase 5 W) W
    let s0 := r0.getD rSign0 false
    let s1 := r0.getD rSign1 false
    let s2 := r0.getD rSign2 false
    let bad := fun D : ℕ ↦
      (((decide (D % p0 = 0) != s0) && (decide (D % p1 = 0) != s1)) &&
        (decide (D % p2 = 0) != s2))
    ∀ D : ℕ, ∃ rD,
      P.ReachFrom t0 pcB r0 (t0 + D * K) pcB rD ∧
      rD.length = P.numRegs ∧
      readBits rD (regBase 3 W) W = p0 ∧
      readBits rD (regBase 4 W) W = p1 ∧
      readBits rD (regBase 5 W) W = p2 ∧
      rD.getD rSign0 false = s0 ∧ rD.getD rSign1 false = s1 ∧ rD.getD rSign2 false = s2 ∧
      readBits rD (regBase 6 W) W = D % p0 ∧
      readBits rD (regBase 7 W) W = D % p1 ∧
      readBits rD (regBase 8 W) W = D % p2 ∧
      rD.getD rFlag false = bad D ∧
      (∀ t pc r, P.ReachFrom t0 pcB r0 t pc r →
        (t = t0 + D * K → pc = pcB ∧ r = rD) ∧
        (t = t0 + D * K + 1 →
          pc = (if bad D then pcB + 2 else pcB + 1) ∧ r = rD) ∧
        (t0 + D * K + 2 ≤ t → t < t0 + (D + 1) * K → NoMarkBad (P.instrs.getD pc .halt))) := by
  rcases reg_vals'' with ⟨_, _, _, _, _, _, _, _, _, _⟩
  have hrb3 : regBase 3 W = 10 + 3 * W := rfl; have hrb4 : regBase 4 W = 10 + 4 * W := rfl
  have hrb5 : regBase 5 W = 10 + 5 * W := rfl; have hrb6 : regBase 6 W = 10 + 6 * W := rfl
  have hrb7 : regBase 7 W = 10 + 7 * W := rfl; have hrb8 : regBase 8 W = 10 + 8 * W := rfl
  set K := phaseBPeriod W
  set p0 := readBits r0 (regBase 3 W) W
  set p1 := readBits r0 (regBase 4 W) W
  set p2 := readBits r0 (regBase 5 W) W
  set s0 := r0.getD rSign0 false; set s1 := r0.getD rSign1 false; set s2 := r0.getD rSign2 false
  set bad := fun D : ℕ ↦
    (((decide (D % p0 = 0) != s0) && (decide (D % p1 = 0) != s1)) &&
      (decide (D % p2 = 0) != s2))
  -- Slice `emitPhaseB` into its 6 pieces.
  have b5 := hblk.append_left; have b4 := b5.append_left
  have b3 := b4.append_left; have b2 := b3.append_left; have b1 := b2.append_left
  have hpc0lt : pcB < P.instrs.length := by simpa using b1.lt_len (i := 0) (by simp)
  have hpc1lt : pcB + 1 < P.instrs.length := b1.lt_len (i := 1) (by simp)
  have hpc2lt : pcB + 2 < P.instrs.length := b1.lt_len (i := 2) (by simp)
  have hins0 : P.instrs.getD pcB .halt = .branch rFlag (pcB + 1) (pcB + 2) := by
    simpa using b1.getD_eq (i := 0) (by simp)
  have hins1 : P.instrs.getD (pcB + 1) .halt = .setConst rZero false (pcB + 3) := by
    simpa using b1.getD_eq (i := 1) (by simp)
  have hins2 : P.instrs.getD (pcB + 2) .halt = .markBad (pcB + 3) := by
    simpa using b1.getD_eq (i := 2) (by simp)
  have subB : ∀ {a b : List BitInstr} {pc' : ℕ},
      BlockAt P pcB (a ++ b) → pcB + a.length = pc' → BlockAt P pc' b := fun h heq ↦
    heq ▸ h.append_right
  have blk_m0 : BlockAt P (pcB + 3) (emitStepMod (regBase 6 W) (regBase 3 W) W (pcB + 3)) :=
    subB b2 (by simp)
  have blk_m1 : BlockAt P (pcB + 3 + (3 + 14 * W))
      (emitStepMod (regBase 7 W) (regBase 4 W) W (pcB + 3 + (3 + 14 * W))) :=
    subB b3 (by simp [length_emitStepMod]; omega)
  have blk_m2 : BlockAt P (pcB + 3 + (3 + 14 * W) + (3 + 14 * W))
      (emitStepMod (regBase 8 W) (regBase 5 W) W (pcB + 3 + (3 + 14 * W) + (3 + 14 * W))) :=
    subB b4 (by simp [length_emitStepMod]; omega)
  have blk_fl : BlockAt P (pcB + 3 + (3 + 14 * W) + (3 + 14 * W) + (3 + 14 * W))
      (emitComputeBadFlag W (pcB + 3 + (3 + 14 * W) + (3 + 14 * W) + (3 + 14 * W))) :=
    subB b5 (by simp [length_emitStepMod]; omega)
  have blk_jmp : BlockAt P (pcB + K) [.setConst rZero false pcB] :=
    subB hblk (by simp [K, phaseBPeriod, length_emitStepMod, length_emitComputeBadFlag]; omega)
  clear hblk b5 b4 b3 b2 b1 subB
  -- Single-cycle step from `(tD, pcB, rD)` to `(tD + K, pcB, rNext)`.
  have hcycle : ∀ (D tD : ℕ) (rD : List Bool),
      rD.length = P.numRegs →
      readBits rD (regBase 3 W) W = p0 → readBits rD (regBase 4 W) W = p1 →
      readBits rD (regBase 5 W) W = p2 →
      rD.getD rSign0 false = s0 → rD.getD rSign1 false = s1 → rD.getD rSign2 false = s2 →
      readBits rD (regBase 6 W) W = D % p0 →
      readBits rD (regBase 7 W) W = D % p1 →
      readBits rD (regBase 8 W) W = D % p2 →
      rD.getD rFlag false = bad D →
      ∃ rMid rNext,
        P.Step tD pcB rD (if bad D then pcB + 2 else pcB + 1) rD ∧
        P.Step (tD + 1) (if bad D then pcB + 2 else pcB + 1) rD (pcB + 3) rMid ∧
        DetCleanExec P (tD + 2) (pcB + 3) rMid (tD + K) pcB rNext ∧
        rNext.length = P.numRegs ∧
        readBits rNext (regBase 3 W) W = p0 ∧ readBits rNext (regBase 4 W) W = p1 ∧
        readBits rNext (regBase 5 W) W = p2 ∧
        rNext.getD rSign0 false = s0 ∧ rNext.getD rSign1 false = s1 ∧
        rNext.getD rSign2 false = s2 ∧
        readBits rNext (regBase 6 W) W = (D + 1) % p0 ∧
        readBits rNext (regBase 7 W) W = (D + 1) % p1 ∧
        readBits rNext (regBase 8 W) W = (D + 1) % p2 ∧
        rNext.getD rFlag false = bad (D + 1) := by
    intro D tD rD hlenD hp0D hp1D hp2D hs0D hs1D hs2D hr0D hr1D hr2D hflD
    have hst0 : P.Step tD pcB rD (if bad D then pcB + 2 else pcB + 1) rD := by
      refine ⟨hpc0lt, ?_⟩; rw [hins0]; exact ⟨rfl, by rw [hflD]⟩
    let rMid := if bad D then rD else rD.set rZero false
    have hst1 : P.Step (tD + 1) (if bad D then pcB + 2 else pcB + 1) rD (pcB + 3) rMid := by
      cases hb : bad D
      · simp only [Bool.false_eq_true, ↓reduceIte, rMid, hb]
        exact ⟨hpc1lt, by rw [hins1]; exact ⟨rfl, rfl⟩⟩
      · simp only [↓reduceIte, rMid, hb]
        exact ⟨hpc2lt, by rw [hins2]; exact ⟨rfl, rfl⟩⟩
    have hlenM : rMid.length = P.numRegs := by dsimp [rMid]; split_ifs <;> simp [hlenD]
    have hrm_eq : ∀ i, i ≠ rZero → rMid.getD i false = rD.getD i false := fun i hi ↦ by
      dsimp [rMid]; split_ifs
      · rfl
      · exact getD_set_ne'' rD hi.symm false
    have hrbM : ∀ k, readBits rMid (regBase k W) W = readBits rD (regBase k W) W := fun k ↦
      readBits_congr fun j _ ↦ hrm_eq _ (by have : regBase k W = 10 + k * W := rfl; omega)
    obtain ⟨ra, hda, hlena, hra6, hpa⟩ :=
      detCleanExec_emitStepMod (t := tD + 2) hlenM (by omega) (by omega) (by omega) (by omega)
        (by omega) (by rw [hrbM 6, hrbM 3, hr0D, hp0D]; exact Nat.mod_lt _ (by omega)) blk_m0
    have hra7 : readBits ra (regBase 7 W) W = D % p1 := by
      rw [← hr1D, ← hrbM 7]; exact readBits_congr fun j _ ↦
        hpa _ (by omega) (by omega) (by omega) (by omega) (by omega)
    have hra4 : readBits ra (regBase 4 W) W = p1 := by
      rw [← hp1D, ← hrbM 4]; exact readBits_congr fun j _ ↦
        hpa _ (by omega) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨rb, hdb, hlenb, hrb7, hpb⟩ :=
      detCleanExec_emitStepMod (t := tD + 2 + (3 + 14 * W)) hlena (by omega) (by omega)
        (by omega) (by omega) (by omega)
        (by rw [hra7, hra4]; exact Nat.mod_lt _ (by omega)) blk_m1
    have hrb8 : readBits rb (regBase 8 W) W = D % p2 := by
      rw [← hr2D, ← hrbM 8]; exact readBits_congr fun j _ ↦ by
        rw [hpb _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hpa _ (by omega) (by omega) (by omega) (by omega) (by omega)]
    have hrb5 : readBits rb (regBase 5 W) W = p2 := by
      rw [← hp2D, ← hrbM 5]; exact readBits_congr fun j _ ↦ by
        rw [hpb _ (by omega) (by omega) (by omega) (by omega) (by omega),
          hpa _ (by omega) (by omega) (by omega) (by omega) (by omega)]
    obtain ⟨rc, hdc, hlenc, hrc8, hpc⟩ :=
      detCleanExec_emitStepMod (t := tD + 2 + (3 + 14 * W) + (3 + 14 * W)) hlenb (by omega)
        (by omega) (by omega) (by omega) (by omega)
        (by rw [hrb8, hrb5]; exact Nat.mod_lt _ (by omega)) blk_m2
    obtain ⟨rd, hdd, hlend, hfl_d, hpd⟩ :=
      detCleanExec_emitComputeBadFlag (t := tD + 2 + 3 * (3 + 14 * W)) hlenc hR blk_fl
    obtain ⟨hjlt, hjins⟩ := blk_jmp.cons_head
    let rNext := rd.set rZero false
    have hKeq : K = 31 + 51 * W := rfl
    have hdj := DetCleanExec.setConst (t := tD + K - 1) (r := rd) hjlt hjins
    have hde : DetCleanExec P (tD + 2) (pcB + 3) rMid (tD + K) pcB rNext := by
      have habc : DetCleanExec P (tD + 2) (pcB + 3) rMid (tD + 2 + 3 * (3 + 14 * W))
          (pcB + 3 + (3 + 14 * W) + (3 + 14 * W) + (3 + 14 * W)) rc :=
        ((hda.trans hdb).trans hdc).cast (by omega) rfl
      have habcd : DetCleanExec P (tD + 2) (pcB + 3) rMid (tD + K - 1) (pcB + K) rd :=
        (habc.trans hdd).cast (by omega) (by omega)
      exact (habcd.trans hdj).cast (by omega) rfl
    have hrc6 : readBits rc (regBase 6 W) W = (D + 1) % p0 := by
      have h1 : readBits rc (regBase 6 W) W = readBits ra (regBase 6 W) W :=
        readBits_congr fun j _ ↦ by
          rw [hpc _ (by omega) (by omega) (by omega) (by omega) (by omega),
            hpb _ (by omega) (by omega) (by omega) (by omega) (by omega)]
      rw [h1, hra6, hrbM 6, hrbM 3, hr0D, hp0D, Nat.mod_add_mod]
    have hrc7 : readBits rc (regBase 7 W) W = (D + 1) % p1 := by
      have h1 : readBits rc (regBase 7 W) W = readBits rb (regBase 7 W) W :=
        readBits_congr fun j _ ↦ hpc _ (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [h1, hrb7, hra7, hra4, Nat.mod_add_mod]
    have hrc8' : readBits rc (regBase 8 W) W = (D + 1) % p2 := by
      rw [hrc8, hrb8, hrb5, Nat.mod_add_mod]
    have hpres_rc : ∀ i, i ≠ rZero → i ≠ rTmp0 → i ≠ rTmp1 → i ≠ rCarry → i ≠ rEq →
        (i < regBase 6 W ∨ regBase 9 W ≤ i) → rc.getD i false = rD.getD i false := by
      intro i hi0 hi1 hi2 hic hie hiout
      have h9 : regBase 9 W = 10 + 9 * W := rfl
      rw [hpc i hi1 hi2 hic hie (by omega), hpb i hi1 hi2 hic hie (by omega),
        hpa i hi1 hi2 hic hie (by omega), hrm_eq i hi0]
    have hpres_next : ∀ i, i ≠ rZero → i ≠ rTmp0 → i ≠ rTmp1 → i ≠ rCarry → i ≠ rEq →
        i ≠ rFlag → (i < regBase 6 W ∨ regBase 9 W ≤ i) → rNext.getD i false = rD.getD i false := by
      intro i hi0 hi1 hi2 hic hie hif hiout
      rw [getD_set_ne'' rd hi0.symm, hpd i hi1 hi2 hic hie hif,
        hpres_rc i hi0 hi1 hi2 hic hie hiout]
    have h9 : regBase 9 W = 10 + 9 * W := rfl
    have hrNext6 : readBits rNext (regBase 6 W) W = (D + 1) % p0 := by
      rw [← hrc6]; exact readBits_congr fun j _ ↦ by
        rw [getD_set_ne'' rd (by omega),
          hpd _ (by omega) (by omega) (by omega) (by omega) (by omega)]
    have hrNext7 : readBits rNext (regBase 7 W) W = (D + 1) % p1 := by
      rw [← hrc7]; exact readBits_congr fun j _ ↦ by
        rw [getD_set_ne'' rd (by omega),
          hpd _ (by omega) (by omega) (by omega) (by omega) (by omega)]
    have hrNext8 : readBits rNext (regBase 8 W) W = (D + 1) % p2 := by
      rw [← hrc8']; exact readBits_congr fun j _ ↦ by
        rw [getD_set_ne'' rd (by omega),
          hpd _ (by omega) (by omega) (by omega) (by omega) (by omega)]
    refine ⟨rMid, rNext, hst0, hst1, hde, by simp [rNext, hlend],
      by rw [← hp0D]; exact readBits_congr fun j _ ↦
        hpres_next _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      by rw [← hp1D]; exact readBits_congr fun j _ ↦
        hpres_next _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      by rw [← hp2D]; exact readBits_congr fun j _ ↦
        hpres_next _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      by rw [hpres_next rSign0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega), hs0D],
      by rw [hpres_next rSign1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega), hs1D],
      by rw [hpres_next rSign2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega), hs2D],
      hrNext6, hrNext7, hrNext8, ?_⟩
    rw [getD_set_ne'' rd (by omega), hfl_d, hrc6, hrc7, hrc8',
      hpres_rc rSign0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hpres_rc rSign1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hpres_rc rSign2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hs0D, hs1D, hs2D]
  -- Prove the invariant for all `D` by induction on `D` (carrying also `ReachFrom` continuation).
  suffices hstrong : ∀ D : ℕ, ∃ rD,
      P.ReachFrom t0 pcB r0 (t0 + D * K) pcB rD ∧
      rD.length = P.numRegs ∧
      readBits rD (regBase 3 W) W = p0 ∧ readBits rD (regBase 4 W) W = p1 ∧
      readBits rD (regBase 5 W) W = p2 ∧
      rD.getD rSign0 false = s0 ∧ rD.getD rSign1 false = s1 ∧ rD.getD rSign2 false = s2 ∧
      readBits rD (regBase 6 W) W = D % p0 ∧
      readBits rD (regBase 7 W) W = D % p1 ∧
      readBits rD (regBase 8 W) W = D % p2 ∧
      rD.getD rFlag false = bad D ∧
      (∀ t pc r, P.ReachFrom t0 pcB r0 t pc r → t0 + D * K ≤ t →
        P.ReachFrom (t0 + D * K) pcB rD t pc r) by
    dsimp only
    intro D
    obtain ⟨rD, hreachD, hlenD, hp0D, hp1D, hp2D, hs0D, hs1D, hs2D, hr0D, hr1D, hr2D, hflD,
      hcont⟩ :=
      hstrong D
    obtain ⟨rMid, rNext, hst0, hst1, hde, _⟩ :=
      hcycle D (t0 + D * K) rD hlenD hp0D hp1D hp2D hs0D hs1D hs2D hr0D hr1D hr2D hflD
    refine ⟨rD, hreachD, hlenD, hp0D, hp1D, hp2D, hs0D, hs1D, hs2D, hr0D, hr1D, hr2D, hflD,
      fun t pc r hr ↦ ?_⟩
    refine ⟨fun ht0 ↦ ?_, fun ht1 ↦ ?_, fun hge2 hlt ↦ ?_⟩
    · have hc := hcont t pc r hr (by omega)
      rcases hc.head_cases with ⟨_, hpc, hr'⟩ | ⟨_, _, _, hrest⟩
      · exact ⟨hpc, hr'⟩
      · have := hrest.le_tick; omega
    · have hc := hcont t pc r hr (by omega)
      rcases hc.head_cases with ⟨h, _, _⟩ | ⟨pc1, r1, hs1, hrest1⟩
      · omega
      · obtain ⟨rfl, rfl⟩ := hs1.det_unique hst0 (by rw [hins0]; trivial)
        rcases hrest1.head_cases with ⟨_, hpc, hr'⟩ | ⟨_, _, _, hrest2⟩
        · exact ⟨hpc, hr'⟩
        · have := hrest2.le_tick; omega
    · have hc := hcont t pc r hr (by omega)
      rcases hc.head_cases with ⟨h, _, _⟩ | ⟨pc1, r1, hs1, hrest1⟩
      · omega
      · obtain ⟨rfl, rfl⟩ := hs1.det_unique hst0 (by rw [hins0]; trivial)
        rcases hrest1.head_cases with ⟨h, _, _⟩ | ⟨pc2, r2, hs2, hrest2⟩
        · omega
        · have hnd : NoNondet (P.instrs.getD (if bad D then pcB + 2 else pcB + 1) .halt) := by
            cases bad D
            · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hins1]; trivial
            · simp only [↓reduceIte]; rw [hins2]; trivial
          obtain ⟨rfl, rfl⟩ := hs2.det_unique hst1 hnd
          exact (hde.split hrest2).1 (by
            have : t0 + (D + 1) * K = t0 + D * K + K := by ring
            omega)
  intro D
  induction D with
  | zero =>
    refine ⟨r0, by rw [Nat.zero_mul, Nat.add_zero]; exact .refl .., hlen, rfl, rfl, rfl, rfl, rfl,
      rfl, by simp [hr0], by simp [hr1], by simp [hr2], hfl0, fun _ _ _ hr _ ↦ by simpa using hr⟩
  | succ D ih =>
    obtain ⟨rD, hreachD, hlenD, hp0D, hp1D, hp2D, hs0D, hs1D, hs2D, hr0D, hr1D, hr2D, hflD,
      hcont⟩ := ih
    obtain ⟨rMid, rNext, hst0, hst1, hde, hlenN, hp0N, hp1N, hp2N, hs0N, hs1N, hs2N,
      hr0N, hr1N, hr2N, hflN⟩ :=
      hcycle D (t0 + D * K) rD hlenD hp0D hp1D hp2D hs0D hs1D hs2D hr0D hr1D hr2D hflD
    have hreachN : P.ReachFrom t0 pcB r0 (t0 + (D + 1) * K) pcB rNext := by
      have h1 := ((hreachD.step hst0).step hst1).trans hde.reachFrom
      have ht : t0 + D * K + K = t0 + (D + 1) * K := by ring
      rwa [ht] at h1
    refine ⟨rNext, hreachN, hlenN, hp0N, hp1N, hp2N, hs0N, hs1N, hs2N, hr0N, hr1N, hr2N, hflN, ?_⟩
    intro t pc r hr hge
    have hKeq : K = 31 + 51 * W := rfl
    have hmul : t0 + D * K + K = t0 + (D + 1) * K := by ring
    have hc := hcont t pc r hr (by omega)
    rcases hc.head_cases with ⟨h, _, _⟩ | ⟨pc1, r1, hs1, hrest1⟩
    · omega
    · obtain ⟨rfl, rfl⟩ := hs1.det_unique hst0 (by rw [hins0]; trivial)
      rcases hrest1.head_cases with ⟨h, _, _⟩ | ⟨pc2, r2, hs2, hrest2⟩
      · omega
      · have hnd : NoNondet (P.instrs.getD (if bad D then pcB + 2 else pcB + 1) .halt) := by
          cases bad D
          · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hins1]; trivial
          · simp only [↓reduceIte]; rw [hins2]; trivial
        obtain ⟨rfl, rfl⟩ := hs2.det_unique hst1 hnd
        have h3 := (hde.split hrest2).2.2 (by omega)
        rwa [hmul] at h3

/-- Mask loop invariant: starting at `(t0, pcM, r0)`, at tick `t0 + D * K + j` (`j < K`), the
unique reachable state is at `pcM + j` (which is `.markBad` iff `j ≠ 1`). -/
private lemma maskLoop_exec {P : BitProg} {K pcM t0 : ℕ} {r0 : List Bool}
    (hK : 3 ≤ K) (hblk : BlockAt P pcM (emitMaskLoop K pcM)) :
    ∀ n : ℕ, ∃ rn,
      P.ReachFrom t0 pcM r0 (t0 + n) (pcM + n % K) rn ∧
      ∀ pc r, P.ReachFrom t0 pcM r0 (t0 + n) pc r → pc = pcM + n % K := by
  intro n
  induction n with
  | zero =>
    refine ⟨r0, by simpa using BitProg.ReachFrom.refl, fun pc r hr ↦ ?_⟩
    rcases hr.head_cases with ⟨_, rfl, _⟩ | ⟨_, _, _, hrest⟩
    · simp
    · have := hrest.le_tick; omega
  | succ n ih =>
    obtain ⟨rn, hreach, huniq⟩ := ih
    set j := n % K
    have hj : j < K := Nat.mod_lt n (by omega)
    have hlt : pcM + j < P.instrs.length := hblk.lt_len (by rw [length_emitMaskLoop]; exact hj)
    have hins : P.instrs.getD (pcM + j) .halt =
        (if j = 1 then .setConst rZero false (if j + 1 < K then pcM + j + 1 else pcM)
         else .markBad (if j + 1 < K then pcM + j + 1 else pcM)) := by
      rw [hblk.getD_eq (by rw [length_emitMaskLoop]; exact hj)]
      simp [emitMaskLoop, List.getD_eq_getElem?_getD, hj]
    have hmod_next : (if j + 1 < K then pcM + j + 1 else pcM) = pcM + (n + 1) % K := by
      by_cases hwrap : j + 1 < K
      · simp only [hwrap, ↓reduceIte]
        have : (n + 1) % K = j + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < K), Nat.mod_eq_of_lt hwrap]
        omega
      · simp only [hwrap, ↓reduceIte]
        have hjeq : j + 1 = K := by omega
        have : (n + 1) % K = 0 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < K), hjeq, Nat.mod_self]
        omega
    let rn' := if j = 1 then rn.set rZero false else rn
    have hstep : P.Step (t0 + n) (pcM + j) rn (pcM + (n + 1) % K) rn' := by
      refine ⟨hlt, ?_⟩
      rw [hins, hmod_next]
      by_cases hj1 : j = 1
      · simp [hj1, rn']
      · simp [hj1, rn']
    refine ⟨rn', by simpa [Nat.add_assoc] using hreach.step hstep, fun pc r hr ↦ ?_⟩
    cases hr with
    | @step _ pc' _ r' _ hprev hs =>
      have hpc' : pc' = pcM + j := huniq pc' r' hprev
      subst hpc'
      rcases hs with ⟨_, hb⟩
      rw [hins, hmod_next] at hb
      split_ifs at hb <;> exact hb.1

/-- Phase A + Phase B deterministic execution for a single clause index `idx < 2 ^ Q` on an
abstract `BitProg` containing the compiled evaluator, clause copier, three prime finders, three
zeroers, initial flag calculator, barrier `waitUntil`, and Phase B loop. -/
private lemma phaseA_exec {P : BitProg} {Q L idx : ℕ}
    (c : Circuit signature Q (3 * (L + 1)))
    (clauses : ℕ → Clause ℕ)
    (hlen3 : (clauses idx).length = 3)
    (hvars : ∀ l ∈ clauses idx, l.1 < 2 ^ L)
    (hdec : List.ofFn (c.eval interpretation fun i : Fin Q ↦ idx.testBit i) =
      (clauses idx).flatMap (Tableau.Decoder.litBits L))
    (hR_eq : P.numRegs = numRegsOf (widthOf L) Q c.code.1.length)
    {r0 : List Bool}
    (hlen_i : r0.length = P.numRegs)
    (hz_i : r0.getD rZero false = false)
    (hbits_i : ∀ i < Q, r0.getD (wireBase (widthOf L) + i) false = idx.testBit i)
    (blk_eval : BlockAt P (3 + phaseBPeriod (widthOf L) + Q)
      (emitEvalGates (widthOf L) Q c.code.1 (3 + phaseBPeriod (widthOf L) + Q)))
    (blk_copy : BlockAt P (3 + phaseBPeriod (widthOf L) + Q + 3 * c.code.1.length)
      (emitCopyClause c.code.2 (widthOf L) Q c.code.1.length L
        (3 + phaseBPeriod (widthOf L) + Q + 3 * c.code.1.length)))
    (blk_p0 : BlockAt P (3 + phaseBPeriod (widthOf L) + Q + 3 * c.code.1.length + 6 * L +
      (6 + 3 * widthOf L))
      (emitPrimeFinder (regBase 0 (widthOf L)) (regBase 3 (widthOf L)) (widthOf L)
        (3 + phaseBPeriod (widthOf L) + Q + 3 * c.code.1.length + 6 * L +
          (6 + 3 * widthOf L))))
    (blk_p1 : BlockAt P (3 + phaseBPeriod (widthOf L) + Q + 3 * c.code.1.length + 6 * L +
      (24 + 68 * widthOf L))
      (emitPrimeFinder (regBase 1 (widthOf L)) (regBase 4 (widthOf L)) (widthOf L)
        (3 + phaseBPeriod (widthOf L) + Q + 3 * c.code.1.length + 6 * L +
          (24 + 68 * widthOf L))))
    (blk_p2 : BlockAt P (3 + phaseBPeriod (widthOf L) + Q + 3 * c.code.1.length + 6 * L +
      (42 + 133 * widthOf L))
      (emitPrimeFinder (regBase 2 (widthOf L)) (regBase 5 (widthOf L)) (widthOf L)
        (3 + phaseBPeriod (widthOf L) + Q + 3 * c.code.1.length + 6 * L +
          (42 + 133 * widthOf L))))
    (blk_zr0 : BlockAt P (3 + phaseBPeriod (widthOf L) + Q + 3 * c.code.1.length + 6 * L +
      (60 + 198 * widthOf L))
      (emitZeroW (regBase 6 (widthOf L)) (widthOf L)
        (3 + phaseBPeriod (widthOf L) + Q + 3 * c.code.1.length + 6 * L +
          (60 + 198 * widthOf L))))
    (blk_zr1 : BlockAt P (3 + phaseBPeriod (widthOf L) + Q + 3 * c.code.1.length + 6 * L +
      (60 + 199 * widthOf L))
      (emitZeroW (regBase 7 (widthOf L)) (widthOf L)
        (3 + phaseBPeriod (widthOf L) + Q + 3 * c.code.1.length + 6 * L +
          (60 + 199 * widthOf L))))
    (blk_zr2 : BlockAt P (3 + phaseBPeriod (widthOf L) + Q + 3 * c.code.1.length + 6 * L +
      (60 + 200 * widthOf L))
      (emitZeroW (regBase 8 (widthOf L)) (widthOf L)
        (3 + phaseBPeriod (widthOf L) + Q + 3 * c.code.1.length + 6 * L +
          (60 + 200 * widthOf L))))
    (blk_fl0 : BlockAt P (3 + phaseBPeriod (widthOf L) + Q + 3 * c.code.1.length + 6 * L +
      (60 + 201 * widthOf L))
      (emitComputeBadFlag (widthOf L)
        (3 + phaseBPeriod (widthOf L) + Q + 3 * c.code.1.length + 6 * L +
          (60 + 201 * widthOf L))))
    (blk_wait : BlockAt P (3 + phaseBPeriod (widthOf L) + Q + 3 * c.code.1.length + 6 * L +
      (79 + 210 * widthOf L))
      [.waitUntil (barrierTick Q L c.code.1.length)
        (3 + phaseBPeriod (widthOf L) + Q + 3 * c.code.1.length + 6 * L +
          (80 + 210 * widthOf L))])
    (blk_phaseB : BlockAt P (3 + phaseBPeriod (widthOf L) + Q + 3 * c.code.1.length + 6 * L +
      (80 + 210 * widthOf L))
      (emitPhaseB (widthOf L)
        (3 + phaseBPeriod (widthOf L) + Q + 3 * c.code.1.length + 6 * L +
          (80 + 210 * widthOf L)))) :
    let W := widthOf L
    let G := c.code.1.length
    let K := phaseBPeriod W
    let T0 := barrierTick Q L G
    let pcEval := 3 + K + Q
    let pcPhaseB := 3 + K + Q + 3 * G + 6 * L + (80 + 210 * W)
    let assignOf : ℕ → ℕ → Bool := fun D v ↦ decide (Nat.nth Nat.Prime v ∣ D)
    ∃ rB0,
      DetCleanExec P (2 + Q) pcEval r0 (T0 + 1) pcPhaseB rB0 ∧
      rB0.length = P.numRegs ∧
      (∀ D : ℕ, ∃ rD,
        P.ReachFrom (T0 + 1) pcPhaseB rB0 (T0 + 1 + D * K) pcPhaseB rD ∧
        (∀ t pc r, P.ReachFrom (T0 + 1) pcPhaseB rB0 t pc r →
          (t = T0 + 1 + D * K → pc = pcPhaseB ∧ r = rD) ∧
          (t = T0 + 2 + D * K →
            pc = (if !(clauses idx).eval (assignOf D) then pcPhaseB + 2 else pcPhaseB + 1) ∧
            r = rD) ∧
          (T0 + 3 + D * K ≤ t → t < T0 + 1 + (D + 1) * K →
            NoMarkBad (P.instrs.getD pc .halt)))) := by
  rcases reg_vals'' with ⟨_, _, _, _, _, _, _, _, _, _⟩
  set W := widthOf L
  set G := c.code.1.length
  set K := phaseBPeriod W
  set T0 := barrierTick Q L G
  set pcEval := 3 + K + Q
  set pcCopy := 3 + K + Q + 3 * G
  set base := 3 + K + Q + 3 * G + 6 * L
  set pcP0 := base + (6 + 3 * W)
  set pcP1 := base + (24 + 68 * W)
  set pcP2 := base + (42 + 133 * W)
  set pcZR0 := base + (60 + 198 * W)
  set pcZR1 := base + (60 + 199 * W)
  set pcZR2 := base + (60 + 200 * W)
  set pcFlag0 := base + (60 + 201 * W)
  set pcWait := base + (79 + 210 * W)
  set pcPhaseB := base + (80 + 210 * W)
  have hW10 : 10 ≤ W := le_max_left _ _
  have hLW : L ≤ W := by simp [W, widthOf]; omega
  have hPFL : primeFinderLen W = 18 + 65 * W := rfl
  have hnr : numRegsOf W Q G = 10 + 14 * W + Q + G := rfl
  have hrb : ∀ k, regBase k W = 10 + k * W := fun _ ↦ rfl
  have hP_ge9 : 10 + 9 * W ≤ P.numRegs := by rw [hR_eq, hnr]; omega
  -- Unpack the 3 literals `[l0, l1, l2]` of `clauses idx`.
  rcases List.length_eq_three.mp hlen3 with ⟨l0, l1, l2, hcl_eq⟩
  have hl0 : l0.1 < 2 ^ L := hvars l0 (by rw [hcl_eq]; simp)
  have hl1 : l1.1 < 2 ^ L := hvars l1 (by rw [hcl_eq]; simp)
  have hl2 : l2.1 < 2 ^ L := hvars l2 (by rw [hcl_eq]; simp)
  -- Step 1: evaluate circuit gates.
  let xList : List Bool := List.ofFn fun i : Fin Q ↦ idx.testBit i
  have hxlen : xList.length = Q := by simp [xList]
  have hxget : ∀ i < Q, r0.getD (wireBase W + i) false = xList.getD i false := by
    intro i hi; rw [hbits_i i hi]; simp [xList, List.getD_eq_getElem?_getD, hi]
  obtain ⟨r1, hd1, hlen1, hz1, hvals1, _⟩ :=
    detCleanExec_emitEvalGates (t := 2 + Q) hlen_i (by rw [hR_eq]) hz_i hxlen hxget blk_eval
  -- Show circuit outputs match `[l0, l1, l2].flatMap (litBits L)`.
  have hout_r1 : ∀ k < 3 * (L + 1),
      r1.getD (outWireReg c.code.2 W Q G k) false =
        ([l0, l1, l2].flatMap (Tableau.Decoder.litBits L)).getD k false := by
    intro k hk
    have hev := evalCircuitOutputs_code c (fun i : Fin Q ↦ idx.testBit i)
    rw [hdec, hcl_eq] at hev
    have hgetk := congrArg (fun l : List Bool ↦ l.getD k false) hev
    rw [← hgetk]
    simp only [evalCircuitOutputs, evalOutputs, List.getD_eq_getElem?_getD]
    have hout_len : c.code.2.length = 3 * (L + 1) := by
      have h := congrArg List.length (evalCircuitOutputs_code c (fun _ ↦ false))
      simp [evalCircuitOutputs, evalOutputs] at h
      omega
    have hk2 : k < c.code.2.length := by omega
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk2, Option.map_some, Option.getD_some]
    set w := c.code.2[k]
    have hgd : c.code.2.getD k (Q + G) = w := by simp [w, List.getD_eq_getElem?_getD, hk2]
    simp only [outWireReg_def, safeWireReg_def]; rw [hgd]
    by_cases hw : w < Q + G
    · simp only [hw, ↓reduceIte]
      have := hvals1 w hw
      simpa [List.getD_eq_getElem?_getD] using this
    · simp only [hw, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD] at hz1
      rw [hz1]
      have hlen_ec : (evalCode interpretation false xList c.code.1).length = Q + G := by
        rw [length_evalCode, hxlen]
      have hnone : (evalCode interpretation false xList c.code.1)[w]? = none :=
        List.getElem?_eq_none (by omega)
      change false = ((evalCode interpretation false xList c.code.1)[w]?).getD false
      rw [hnone]; rfl
  -- Step 2: copy clause literals.
  obtain ⟨r2, hd2, hlen2, hv0, hs0, hv1, hs1, hv2, hs2, _⟩ :=
    detCleanExec_emitCopyClause (t := 2 + Q + 3 * G) hLW hlen1 (by rw [hR_eq])
      hl0 hl1 hl2 hout_r1 blk_copy
  -- Step 3: compute `p_0, p_1, p_2`.
  have : regBase 0 W = 10 + 0 * W := rfl; have : regBase 1 W = 10 + 1 * W := rfl
  have : regBase 2 W = 10 + 2 * W := rfl; have : regBase 3 W = 10 + 3 * W := rfl
  have : regBase 4 W = 10 + 4 * W := rfl; have : regBase 5 W = 10 + 5 * W := rfl
  have : regBase 6 W = 10 + 6 * W := rfl; have : regBase 7 W = 10 + 7 * W := rfl
  have : regBase 8 W = 10 + 8 * W := rfl; have : regBase 9 W = 10 + 9 * W := rfl
  have : regBase 14 W = 10 + 14 * W := rfl
  have hP_ge14 : 10 + 14 * W ≤ P.numRegs := by rw [hR_eq, hnr]; omega
  obtain ⟨Δ0, r3, hΔ0, hd3, hlen3, hp0_eq, hpr3⟩ :=
    detCleanExec_emitPrimeFinder (t := 2 + Q + 3 * G + (3 * W + 6 * L + 6))
      hW10 hlen2 hP_ge14 (by rw [hrb]; omega) (by rw [hrb]; omega)
      (by rw [hrb, hrb]; omega) (by rw [hrb, hrb]; omega)
      (by rw [hv0]; exact nth_prime_add_one_lt_two_pow_width hl0) blk_p0
  have hv1_r3 : readBits r3 (regBase 1 W) W = l1.1 := by
    rw [← hv1]; exact readBits_congr fun j _ ↦
      hpr3 _ (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [hrb, hrb]; omega) (by rw [hrb, hrb]; omega)
  obtain ⟨Δ1, r4, hΔ1, hd4, hlen4, hp1_eq, hpr4⟩ :=
    detCleanExec_emitPrimeFinder (t := 2 + Q + 3 * G + (3 * W + 6 * L + 6) + Δ0)
      hW10 hlen3 hP_ge14 (by rw [hrb]; omega) (by rw [hrb]; omega)
      (by rw [hrb, hrb]; omega) (by rw [hrb, hrb]; omega)
      (by rw [hv1_r3]; exact nth_prime_add_one_lt_two_pow_width hl1) blk_p1
  have hv2_r4 : readBits r4 (regBase 2 W) W = l2.1 := by
    rw [← hv2]; exact readBits_congr fun j _ ↦ by
      rw [hpr4 _ (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [hrb, hrb]; omega) (by rw [hrb, hrb]; omega),
        hpr3 _ (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [hrb, hrb]; omega) (by rw [hrb, hrb]; omega)]
  obtain ⟨Δ2, r5, hΔ2, hd5, hlen5, hp2_eq, hpr5⟩ :=
    detCleanExec_emitPrimeFinder (t := 2 + Q + 3 * G + (3 * W + 6 * L + 6) + Δ0 + Δ1)
      hW10 hlen4 hP_ge14 (by rw [hrb]; omega) (by rw [hrb]; omega)
      (by rw [hrb, hrb]; omega) (by rw [hrb, hrb]; omega)
      (by rw [hv2_r4]; exact nth_prime_add_one_lt_two_pow_width hl2) blk_p2
  -- Step 4: zero `r_0, r_1, r_2` and compute initial `rFlag`.
  set tZ0 := 2 + Q + 3 * G + (3 * W + 6 * L + 6) + Δ0 + Δ1 + Δ2
  obtain ⟨r6, hd6, hlen6, hzr0, hpr6⟩ :=
    detCleanExec_emitZeroW (t := tZ0) hlen5 (by omega) blk_zr0
  obtain ⟨r7, hd7, hlen7, hzr1, hpr7⟩ :=
    detCleanExec_emitZeroW (t := tZ0 + W) hlen6 (by omega) blk_zr1
  obtain ⟨r8, hd8, hlen8, hzr2, hpr8⟩ :=
    detCleanExec_emitZeroW (t := tZ0 + 2 * W) hlen7 (by omega) blk_zr2
  obtain ⟨r9, hd9, hlen9, hfl9, hpr9⟩ :=
    detCleanExec_emitComputeBadFlag (t := tZ0 + 3 * W) hlen8 hP_ge9 blk_fl0
  -- Step 5: waitUntil `T0` → `pcPhaseB` at `T0 + 1`.
  have ht_le_T0 : tZ0 + 3 * W + (19 + 9 * W) ≤ T0 := by
    have hpow : 3 * 2 ^ (4 * W + 6) + 9 * W ≤ 2 ^ (4 * W + 8) := by
      have h4 : 2 ^ (4 * W + 8) = 4 * 2 ^ (4 * W + 6) := by
        rw [show 4 * W + 8 = (4 * W + 6) + 2 by omega, pow_add]; ring
      have hWlt : W < 2 ^ W := Nat.lt_two_pow_self
      have hleW : 2 ^ W ≤ 2 ^ (4 * W + 6) := Nat.pow_le_pow_right (by omega) (by omega)
      have h9 : 9 * W ≤ 2 ^ (4 * W + 6) := by
        have : 9 * W < 64 * 2 ^ W := by omega
        have : 64 * 2 ^ W ≤ 2 ^ (4 * W + 6) := by
          rw [show 64 * 2 ^ W = 2 ^ (W + 6) by rw [pow_add]; ring]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        omega
      omega
    change 2 + Q + 3 * G + (3 * W + 6 * L + 6) + Δ0 + Δ1 + Δ2 + 3 * W + (19 + 9 * W) ≤
      2 + Q + 3 * G + 6 * W + 6 * L + 25 + 2 ^ (4 * W + 8)
    omega
  obtain ⟨hwlt, hwins⟩ := blk_wait.cons_head
  have hd10 := DetCleanExec.waitUntil (t := tZ0 + 3 * W + (19 + 9 * W)) (r := r9)
    hwlt hwins ht_le_T0
  have hphaseA_de : DetCleanExec P (2 + Q) pcEval r0 (T0 + 1) pcPhaseB r9 := by
    have h12 : DetCleanExec P (2 + Q) pcEval r0
        (2 + Q + 3 * G + (3 * W + 6 * L + 6)) pcP0 r2 :=
      ((hd1.cast rfl (by omega)).trans hd2).cast rfl (by omega)
    have h13 : DetCleanExec P (2 + Q) pcEval r0
        (2 + Q + 3 * G + (3 * W + 6 * L + 6) + Δ0) pcP1 r3 :=
      (h12.trans hd3).cast rfl (by rw [hPFL]; omega)
    have h14 : DetCleanExec P (2 + Q) pcEval r0
        (2 + Q + 3 * G + (3 * W + 6 * L + 6) + Δ0 + Δ1) pcP2 r4 :=
      (h13.trans hd4).cast rfl (by rw [hPFL]; omega)
    have h15 : DetCleanExec P (2 + Q) pcEval r0 tZ0 pcZR0 r5 :=
      (h14.trans hd5).cast rfl (by rw [hPFL]; omega)
    have h16 : DetCleanExec P (2 + Q) pcEval r0 (tZ0 + W) pcZR1 r6 :=
      (h15.trans hd6).cast rfl (by omega)
    have h17 : DetCleanExec P (2 + Q) pcEval r0 (tZ0 + 2 * W) pcZR2 r7 :=
      (h16.trans hd7).cast (by omega) (by omega)
    have h18 : DetCleanExec P (2 + Q) pcEval r0 (tZ0 + 3 * W) pcFlag0 r8 :=
      (h17.trans hd8).cast (by omega) (by omega)
    have h19 : DetCleanExec P (2 + Q) pcEval r0
        (tZ0 + 3 * W + (19 + 9 * W)) pcWait r9 :=
      (h18.trans hd9).cast rfl (by omega)
    exact h19.trans hd10
  -- Verify `r9` register values for `phaseB_exec`.
  have hr9_p0 : readBits r9 (regBase 3 W) W = Nat.nth Nat.Prime l0.1 := by
    rw [← hv0, ← hp0_eq]
    exact readBits_congr fun j _ ↦ by
      rw [hpr9 _ (by omega) (by omega) (by omega) (by omega) (by omega),
        hpr8 _ (by rw [hrb, hrb]; omega), hpr7 _ (by rw [hrb, hrb]; omega),
        hpr6 _ (by rw [hrb, hrb]; omega),
        hpr5 _ (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [hrb, hrb]; omega) (by rw [hrb, hrb]; omega),
        hpr4 _ (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [hrb, hrb]; omega) (by rw [hrb, hrb]; omega)]
  have hr9_p1 : readBits r9 (regBase 4 W) W = Nat.nth Nat.Prime l1.1 := by
    rw [← hv1_r3, ← hp1_eq]
    exact readBits_congr fun j _ ↦ by
      rw [hpr9 _ (by omega) (by omega) (by omega) (by omega) (by omega),
        hpr8 _ (by rw [hrb, hrb]; omega), hpr7 _ (by rw [hrb, hrb]; omega),
        hpr6 _ (by rw [hrb, hrb]; omega),
        hpr5 _ (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [hrb, hrb]; omega) (by rw [hrb, hrb]; omega)]
  have hr9_p2 : readBits r9 (regBase 5 W) W = Nat.nth Nat.Prime l2.1 := by
    rw [← hv2_r4, ← hp2_eq]
    exact readBits_congr fun j _ ↦ by
      rw [hpr9 _ (by omega) (by omega) (by omega) (by omega) (by omega),
        hpr8 _ (by rw [hrb, hrb]; omega), hpr7 _ (by rw [hrb, hrb]; omega),
        hpr6 _ (by rw [hrb, hrb]; omega)]
  have hr9_r0 : readBits r9 (regBase 6 W) W = 0 := by
    rw [← hzr0]; exact readBits_congr fun j _ ↦ by
      rw [hpr9 _ (by omega) (by omega) (by omega) (by omega) (by omega),
        hpr8 _ (by rw [hrb, hrb]; omega), hpr7 _ (by rw [hrb, hrb]; omega)]
  have hr9_r1 : readBits r9 (regBase 7 W) W = 0 := by
    rw [← hzr1]; exact readBits_congr fun j _ ↦ by
      rw [hpr9 _ (by omega) (by omega) (by omega) (by omega) (by omega),
        hpr8 _ (by rw [hrb, hrb]; omega)]
  have hr9_r2 : readBits r9 (regBase 8 W) W = 0 := by
    rw [← hzr2]; exact readBits_congr fun j _ ↦
      hpr9 _ (by omega) (by omega) (by omega) (by omega) (by omega)
  have hsign_pres : ∀ reg ∈ [rSign0, rSign1, rSign2],
      r9.getD reg false = r2.getD reg false := fun reg hreg ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl | rfl | rfl <;>
      rw [hpr9 _ (by omega) (by omega) (by omega) (by omega) (by omega),
        hpr8 _ (by rw [hrb]; omega), hpr7 _ (by rw [hrb]; omega), hpr6 _ (by rw [hrb]; omega),
        hpr5 _ (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [hrb]; omega) (by rw [hrb]; omega),
        hpr4 _ (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [hrb]; omega) (by rw [hrb]; omega),
        hpr3 _ (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [hrb]; omega) (by rw [hrb]; omega)]
  have hr9_s0 : r9.getD rSign0 false = l0.2 := by rw [hsign_pres rSign0 (by simp), hs0]
  have hr9_s1 : r9.getD rSign1 false = l1.2 := by rw [hsign_pres rSign1 (by simp), hs1]
  have hr9_s2 : r9.getD rSign2 false = l2.2 := by rw [hsign_pres rSign2 (by simp), hs2]
  have hr8_r0 : readBits r8 (regBase 6 W) W = 0 := by
    rw [← hzr0]; exact readBits_congr fun j _ ↦ by
      rw [hpr8 _ (by rw [hrb, hrb]; omega), hpr7 _ (by rw [hrb, hrb]; omega)]
  have hr8_r1 : readBits r8 (regBase 7 W) W = 0 := by
    rw [← hzr1]; exact readBits_congr fun j _ ↦ hpr8 _ (by rw [hrb, hrb]; omega)
  have hr8_s : ∀ reg ∈ [rSign0, rSign1, rSign2], r8.getD reg false = r9.getD reg false :=
    fun reg hreg ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
      rcases hreg with rfl | rfl | rfl <;>
        exact (hpr9 _ (by omega) (by omega) (by omega) (by omega) (by omega)).symm
  have hfl9' : r9.getD rFlag false =
      (((decide (0 % readBits r9 (regBase 3 W) W = 0) != r9.getD rSign0 false) &&
        (decide (0 % readBits r9 (regBase 4 W) W = 0) != r9.getD rSign1 false)) &&
        (decide (0 % readBits r9 (regBase 5 W) W = 0) != r9.getD rSign2 false)) := by
    rw [hfl9, hr8_r0, hr8_r1, hzr2, hr8_s rSign0 (by simp), hr8_s rSign1 (by simp),
      hr8_s rSign2 (by simp)]; simp
  have hpb := phaseB_exec (t0 := T0 + 1) hlen9 hP_ge9
    (by rw [hr9_p0]; exact (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _).two_le)
    (by rw [hr9_p1]; exact (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _).two_le)
    (by rw [hr9_p2]; exact (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _).two_le)
    hr9_r0 hr9_r1 hr9_r2 hfl9' blk_phaseB
  dsimp only
  refine ⟨r9, hphaseA_de, hlen9, fun D ↦ ?_⟩
  obtain ⟨rD, hrfD, _, _, _, _, _, _, _, _, _, _, _, hspecD⟩ := hpb D
  have hbad_eq :
      (((decide (D % readBits r9 (regBase 3 W) W = 0) != r9.getD rSign0 false) &&
        (decide (D % readBits r9 (regBase 4 W) W = 0) != r9.getD rSign1 false)) &&
        (decide (D % readBits r9 (regBase 5 W) W = 0) != r9.getD rSign2 false)) =
      !(clauses idx).eval (fun v ↦ decide (Nat.nth Nat.Prime v ∣ D)) := by
    rw [hr9_p0, hr9_p1, hr9_p2, hr9_s0, hr9_s1, hr9_s2, hcl_eq]
    simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Literal.eval]
    have hdvd_mod : ∀ p : ℕ, decide (D % p = 0) = decide (p ∣ D) := fun p ↦ by
      rw [Bool.eq_iff_iff]; simp [Nat.dvd_iff_mod_eq_zero]
    rw [hdvd_mod, hdvd_mod, hdvd_mod]
    cases decide (Nat.nth Nat.Prime l0.1 ∣ D) <;> cases l0.2 <;>
      cases decide (Nat.nth Nat.Prime l1.1 ∣ D) <;> cases l1.2 <;>
      cases decide (Nat.nth Nat.Prime l2.1 ∣ D) <;> cases l2.2 <;> rfl
  refine ⟨rD, hrfD, fun t pc r hrf ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hspecD t pc r hrf
  simp only [hbad_eq] at h2
  exact ⟨h1, fun ht ↦ h2 (by omega), fun hge hlt ↦ h3 (by omega) hlt⟩

/-- **Main soundness and completeness theorem for `progOfDecoder`**:
given any 3-CNF family `clauses : ℕ → Clause ℕ` on `2 ^ Q` clauses over variables `< 2 ^ L`
decoded by a De Morgan circuit `c : Circuit signature Q (3 * (L + 1))`, the compiled `BitProg`
`progOfDecoder c.code Q L` has a good tick iff every clause `clauses idx` (`idx < 2 ^ Q`) is
simultaneously satisfiable. -/
theorem progOfDecoder_goodTick_iff {Q L : ℕ}
    (c : Circuit signature Q (3 * (L + 1)))
    (clauses : ℕ → Clause ℕ)
    (hlen3 : ∀ idx < 2 ^ Q, (clauses idx).length = 3)
    (hvars : ∀ idx < 2 ^ Q, ∀ l ∈ clauses idx, l.1 < 2 ^ L)
    (hdec : ∀ idx < 2 ^ Q,
      List.ofFn (c.eval interpretation fun i : Fin Q ↦ idx.testBit i) =
        (clauses idx).flatMap (Tableau.Decoder.litBits L)) :
    (∃ t : ℕ, ¬ (progOfDecoder c.code Q L).BadTick t) ↔
      ∃ σ : ℕ → Bool, ∀ idx < 2 ^ Q, (clauses idx).eval σ = true := by
  rcases reg_vals'' with ⟨_, _, _, _, _, _, _, _, _, _⟩
  set P := progOfDecoder c.code Q L
  set W := widthOf L
  set G := c.code.1.length
  set K := phaseBPeriod W
  set T0 := barrierTick Q L G
  let maskStart : ℕ := 2
  set mainStart := 3 + K
  set pcEval := 3 + K + Q
  set pcCopy := 3 + K + Q + 3 * G
  set base := 3 + K + Q + 3 * G + 6 * L
  set pcP0 := base + (6 + 3 * W)
  set pcP1 := base + (24 + 68 * W)
  set pcP2 := base + (42 + 133 * W)
  set pcZR0 := base + (60 + 198 * W)
  set pcZR1 := base + (60 + 199 * W)
  set pcZR2 := base + (60 + 200 * W)
  set pcFlag0 := base + (60 + 201 * W)
  set pcWait := base + (79 + 210 * W)
  set pcPhaseB := base + (80 + 210 * W)
  have hKeq : K = 31 + 51 * W := rfl
  have hK3 : 3 ≤ K := by omega
  have hR_eq : P.numRegs = numRegsOf W Q G := rfl
  have hnr_g : numRegsOf W Q G = 10 + 14 * W + Q + G := rfl
  -- Slice all top-level blocks of `P`.
  have hself := BlockAt.self P
  have b13 := hself.append_left; have b12 := b13.append_left; have b11 := b12.append_left
  have b10 := b11.append_left; have b9 := b10.append_left; have b8 := b9.append_left
  have b7 := b8.append_left; have b6 := b7.append_left; have b5 := b6.append_left
  have b4 := b5.append_left; have b3 := b4.append_left; have b2 := b3.append_left
  have b1 := b2.append_left
  have subP : ∀ {a b : List BitInstr} {pc' : ℕ},
      BlockAt P 0 (a ++ b) → a.length = pc' → BlockAt P pc' b := fun h heq ↦ by
    have h' := h.append_right; simpa [heq] using h'
  have hpc0lt : 0 < P.instrs.length := by simpa using b1.lt_len (i := 0) (by simp)
  have hpc1lt : 1 < P.instrs.length := by simpa using b1.lt_len (i := 1) (by simp)
  have hpc2lt : 2 < P.instrs.length := by simpa using b1.lt_len (i := 2) (by simp)
  have hins0 : P.instrs.getD 0 .halt = .nondet rBranch 1 := by
    simpa using b1.getD_eq (i := 0) (by simp)
  have hins1 : P.instrs.getD 1 .halt = .branch rBranch maskStart mainStart := by
    simpa using b1.getD_eq (i := 1) (by simp)
  have hins2 : P.instrs.getD 2 .halt = .waitUntil T0 (maskStart + 1) := by
    simpa using b1.getD_eq (i := 2) (by simp)
  have blk_mask : BlockAt P (maskStart + 1) (emitMaskLoop K (maskStart + 1)) :=
    subP b2 (by simp [maskStart])
  have blk_nondet : BlockAt P mainStart
      ((List.range Q).map fun i ↦ BitInstr.nondet (wireBase W + i) (mainStart + i + 1)) :=
    subP b3 (by
      simp only [List.length_append, List.length_cons, List.length_nil,
        length_emitMaskLoop, mainStart, K, phaseBPeriod]; omega)
  have blk_eval : BlockAt P pcEval (emitEvalGates W Q c.code.1 pcEval) :=
    subP b4 (by
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
        List.length_range, length_emitMaskLoop, pcEval, K, phaseBPeriod]; omega)
  have blk_copy : BlockAt P pcCopy (emitCopyClause c.code.2 W Q G L pcCopy) :=
    subP b5 (by
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
        List.length_range, length_emitMaskLoop, length_emitEvalGates, pcCopy, G, K,
        phaseBPeriod]; omega)
  have blk_p0 : BlockAt P pcP0 (emitPrimeFinder (regBase 0 W) (regBase 3 W) W pcP0) :=
    subP b6 (by
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
        List.length_range, pcP0, base, length_emitMaskLoop, length_emitEvalGates,
        length_emitCopyClause, G, K, phaseBPeriod]; omega)
  have blk_p1 : BlockAt P pcP1 (emitPrimeFinder (regBase 1 W) (regBase 4 W) W pcP1) :=
    subP b7 (by
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
        List.length_range, pcP1, base, length_emitMaskLoop, length_emitEvalGates,
        length_emitCopyClause, length_emitPrimeFinder, G, K, phaseBPeriod, primeFinderLen_def];
          omega)
  have blk_p2 : BlockAt P pcP2 (emitPrimeFinder (regBase 2 W) (regBase 5 W) W pcP2) :=
    subP b8 (by
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
        List.length_range, pcP2, base, length_emitMaskLoop, length_emitEvalGates,
        length_emitCopyClause, length_emitPrimeFinder, G, K, phaseBPeriod, primeFinderLen_def];
          omega)
  have blk_zr0 : BlockAt P pcZR0 (emitZeroW (regBase 6 W) W pcZR0) :=
    subP b9 (by
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
        List.length_range, pcZR0, base, length_emitMaskLoop, length_emitEvalGates,
        length_emitCopyClause, length_emitPrimeFinder, G, K, phaseBPeriod, primeFinderLen_def];
          omega)
  have blk_zr1 : BlockAt P pcZR1 (emitZeroW (regBase 7 W) W pcZR1) :=
    subP b10 (by
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
        List.length_range, pcZR1, base, length_emitMaskLoop, length_emitEvalGates,
        length_emitCopyClause, length_emitPrimeFinder, length_emitZeroW, G, K,
        phaseBPeriod, primeFinderLen_def]; omega)
  have blk_zr2 : BlockAt P pcZR2 (emitZeroW (regBase 8 W) W pcZR2) :=
    subP b11 (by
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
        List.length_range, pcZR2, base, length_emitMaskLoop, length_emitEvalGates,
        length_emitCopyClause, length_emitPrimeFinder, length_emitZeroW, G, K,
        phaseBPeriod, primeFinderLen_def]; omega)
  have blk_fl0 : BlockAt P pcFlag0 (emitComputeBadFlag W pcFlag0) :=
    subP b12 (by
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
        List.length_range, pcFlag0, base, length_emitMaskLoop, length_emitEvalGates,
        length_emitCopyClause, length_emitPrimeFinder, length_emitZeroW, G, K,
        phaseBPeriod, primeFinderLen_def]; omega)
  have blk_wait : BlockAt P pcWait [.waitUntil T0 pcPhaseB] :=
    subP b13 (by
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
        List.length_range, pcWait, base, length_emitMaskLoop, length_emitEvalGates,
        length_emitCopyClause, length_emitPrimeFinder, length_emitZeroW,
        length_emitComputeBadFlag, G, K, phaseBPeriod, primeFinderLen_def]; omega)
  have blk_phaseB : BlockAt P pcPhaseB (emitPhaseB W pcPhaseB) :=
    subP hself (by
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
        List.length_range, pcPhaseB, base, length_emitMaskLoop, length_emitEvalGates,
        length_emitCopyClause, length_emitPrimeFinder, length_emitZeroW,
        length_emitComputeBadFlag, G, K, phaseBPeriod, primeFinderLen_def]; omega)
  clear hself b13 b12 b11 b10 b9 b8 b7 b6 b5 b4 b3 b2 b1 subP
  -- Initial branch split: `(0, 0, initRegs)` to `(2, maskStart, rF)` or `(2, mainStart, rT)`.
  let initR := List.replicate P.numRegs false
  let rF := initR.set rBranch false
  let rT := initR.set rBranch true
  have hst0_F : P.Step 0 0 initR 1 rF := ⟨hpc0lt, by rw [hins0]; exact ⟨rfl, Or.inl rfl⟩⟩
  have hst0_T : P.Step 0 0 initR 1 rT := ⟨hpc0lt, by rw [hins0]; exact ⟨rfl, Or.inr rfl⟩⟩
  have hst1_F : P.Step 1 1 rF maskStart rF := by
    refine ⟨hpc1lt, ?_⟩
    rw [hins1]; refine ⟨rfl, ?_⟩
    rw [getD_set_eq'' initR (by simp [initR, hR_eq]; omega)]; rfl
  have hst1_T : P.Step 1 1 rT mainStart rT := by
    refine ⟨hpc1lt, ?_⟩
    rw [hins1]; refine ⟨rfl, ?_⟩
    rw [getD_set_eq'' initR (by simp [initR, hR_eq]; omega)]; rfl
  have hreach_mask0 : P.Reach 2 maskStart rF := (BitProg.Reach.init.step hst0_F).step hst1_F
  have hreach_main0 : P.Reach 2 mainStart rT := (BitProg.Reach.init.step hst0_T).step hst1_T
  -- Branch 0 waitUntil to `(T0 + 1, maskStart + 1, rF)`.
  have hT0_ge2Q : 2 + Q ≤ T0 := by
    change 2 + Q ≤ 2 + Q + 3 * G + 6 * W + 6 * L + 25 + 2 ^ (4 * W + 8)
    have : 0 ≤ 2 ^ (4 * W + 8) := Nat.zero_le _
    omega
  have hT0_ge2 : 2 ≤ T0 := by omega
  have hmask_wait : DetCleanExec P 2 maskStart rF (T0 + 1) (maskStart + 1) rF :=
    DetCleanExec.waitUntil hpc2lt hins2 hT0_ge2
  -- Branch 1 nondet prefix: `Q` nondet steps from `(2, mainStart, rT)` produce `(2 + Q, pcEval,
  -- rIdx idx)`.
  let rIdx (idx : ℕ) : List Bool :=
    (List.range Q).foldl (fun acc i ↦ acc.set (wireBase W + i) (idx.testBit i)) rT
  have hrIdx_props : ∀ idx < 2 ^ Q,
      P.ReachFrom 2 mainStart rT (2 + Q) pcEval (rIdx idx) ∧
      (rIdx idx).length = P.numRegs ∧
      (rIdx idx).getD rZero false = false ∧
      ∀ i < Q, (rIdx idx).getD (wireBase W + i) false = idx.testBit i := by
    intro idx _
    suffices hinv : ∀ k ≤ Q,
        let rk := (List.range k).foldl (fun acc i ↦ acc.set (wireBase W + i) (idx.testBit i)) rT
        P.ReachFrom 2 mainStart rT (2 + k) (mainStart + k) rk ∧
        rk.length = P.numRegs ∧
        rk.getD rZero false = false ∧
        ∀ i < k, rk.getD (wireBase W + i) false = idx.testBit i by
      simpa [rIdx, pcEval] using hinv Q le_rfl
    intro k hk
    induction k with
    | zero =>
      refine ⟨.refl .., by simp [rT, initR], ?_, fun _ hi ↦ by omega⟩
      simp only [List.range_zero, List.foldl_nil]
      dsimp only [rT]; rw [getD_set_ne'' initR (by omega)]
      rw [List.getD_eq_getElem?_getD]
      have hpos : rZero < P.numRegs := by rw [hR_eq, hnr_g]; omega
      simp [initR, hpos]
    | succ k ih =>
      obtain ⟨hrk, hlenk, hzk, hbk⟩ := ih (by omega)
      set rk := (List.range k).foldl (fun acc i ↦ acc.set (wireBase W + i) (idx.testBit i)) rT
      have hfold : (List.range (k + 1)).foldl
          (fun acc i ↦ acc.set (wireBase W + i) (idx.testBit i)) rT =
          rk.set (wireBase W + k) (idx.testBit k) := by
        rw [List.range_succ, List.foldl_append]; rfl
      rw [hfold]
      have hlt : mainStart + k < P.instrs.length := blk_nondet.lt_len (by simp; omega)
      have hins : P.instrs.getD (mainStart + k) .halt =
          .nondet (wireBase W + k) (mainStart + k + 1) := by
        rw [blk_nondet.getD_eq (by simp; omega)]
        simp [List.getD_eq_getElem?_getD, show k < Q by omega]
      have hst : P.Step (2 + k) (mainStart + k) rk (mainStart + (k + 1))
          (rk.set (wireBase W + k) (idx.testBit k)) := by
        refine ⟨hlt, ?_⟩; rw [hins]
        refine ⟨by omega, ?_⟩
        cases idx.testBit k
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hwb : wireBase W = 10 + 14 * W := rfl
      have hnr : numRegsOf W Q G = 10 + 14 * W + Q + G := rfl
      refine ⟨by simpa [Nat.add_assoc] using hrk.step hst, by simp [hlenk],
        by rw [getD_set_ne'' rk (by omega), hzk], fun i hi ↦ ?_⟩
      by_cases hik : i = k
      · subst hik; exact getD_set_eq'' rk (by omega) _
      · rw [getD_set_ne'' rk (by omega)]; exact hbk i (by omega)
  -- Exhaustiveness of `Q` nondet steps: any `ReachFrom 2 mainStart rT t pc r` with `t ≥ 2 + Q`
  -- passes through `(2 + Q, pcEval, rIdx idx)` for some `idx < 2 ^ Q`.
  have hnondet_split : ∀ t pc r, P.ReachFrom 2 mainStart rT t pc r →
      2 + Q ≤ t →
      ∃ idx < 2 ^ Q, P.ReachFrom (2 + Q) pcEval (rIdx idx) t pc r := by
    suffices hinv : ∀ k ≤ Q, ∀ t pc r, P.ReachFrom 2 mainStart rT t pc r → 2 + k ≤ t →
        ∃ idx < 2 ^ k,
          P.ReachFrom (2 + k) (mainStart + k)
            ((List.range k).foldl (fun acc i ↦ acc.set (wireBase W + i) (idx.testBit i)) rT)
            t pc r by
      intro t pc r hr hge
      obtain ⟨idx, hidx, hrf⟩ := hinv Q le_rfl t pc r hr hge
      exact ⟨idx, hidx, hrf⟩
    intro k hk
    induction k with
    | zero =>
      intro t pc r hr _; exact ⟨0, by norm_num, by simpa using hr⟩
    | succ k ih =>
      intro t pc r hr hge
      obtain ⟨idx, hidx, hrf⟩ := ih (by omega) t pc r hr (by omega)
      rcases hrf.head_cases with ⟨h, _, _⟩ | ⟨pc1, r1, hst, hrest⟩
      · omega
      · have hins : P.instrs.getD (mainStart + k) .halt =
            .nondet (wireBase W + k) (mainStart + k + 1) := by
          rw [blk_nondet.getD_eq (by simp; omega)]
          simp [List.getD_eq_getElem?_getD, show k < Q by omega]
        rcases hst with ⟨_, hb⟩; rw [hins] at hb
        rcases hb with ⟨rfl, rfl | rfl⟩
        · refine ⟨idx, lt_trans hidx (Nat.pow_lt_pow_right (by omega) (by omega)), ?_⟩
          have htb : idx.testBit k = false := Nat.testBit_lt_two_pow hidx
          have hfold : (List.range (k + 1)).foldl
              (fun acc i ↦ acc.set (wireBase W + i) (idx.testBit i)) rT =
              ((List.range k).foldl (fun acc i ↦ acc.set (wireBase W + i) (idx.testBit i)) rT).set
                (wireBase W + k) false := by
            rw [List.range_succ, List.foldl_append]; simp [htb]
          rw [hfold]; simpa [Nat.add_assoc] using hrest
        · let idx' := idx + 2 ^ k
          have hidx' : idx' < 2 ^ (k + 1) := by simp [idx', Nat.pow_succ]; omega
          have htb_lt : ∀ i < k, idx'.testBit i = idx.testBit i := fun i hi ↦ by
            have hdvd : 2 ^ (i + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
            obtain ⟨m, hm⟩ := hdvd
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
            have hdiv : (idx + 2 ^ k) / 2 ^ i = idx / 2 ^ i + 2 * m := by
              rw [hm, show 2 ^ (i + 1) * m = 2 ^ i * (2 * m) by ring]
              exact Nat.add_mul_div_left _ _ (by positivity)
            simp [idx', hdiv, Nat.add_mul_mod_self_left]
          have htb_k : idx'.testBit k = true := by
            rw [Nat.testBit_eq_decide_div_mod_eq]
            have hdiv : (idx + 2 ^ k) / 2 ^ k = 1 := by
              rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hidx]
            simp [idx', hdiv]
          have hfold_eq : (List.range k).foldl
              (fun acc i ↦ acc.set (wireBase W + i) (idx'.testBit i)) rT =
              (List.range k).foldl (fun acc i ↦ acc.set (wireBase W + i) (idx.testBit i)) rT := by
            have hgen : ∀ m ≤ k, (List.range m).foldl
                (fun acc i ↦ acc.set (wireBase W + i) (idx'.testBit i)) rT =
                (List.range m).foldl (fun acc i ↦ acc.set (wireBase W + i) (idx.testBit i)) rT := by
              intro m hm; induction m with
              | zero => rfl
              | succ m ihm =>
                simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
                rw [ihm (by omega), htb_lt m (by omega)]
            exact hgen k le_rfl
          have hfold : (List.range (k + 1)).foldl
              (fun acc i ↦ acc.set (wireBase W + i) (idx'.testBit i)) rT =
              ((List.range k).foldl (fun acc i ↦ acc.set (wireBase W + i) (idx.testBit i)) rT).set
                (wireBase W + k) true := by
            rw [List.range_succ, List.foldl_append]; simp [hfold_eq, htb_k]
          refine ⟨idx', hidx', ?_⟩
          rw [hfold]; simpa [Nat.add_assoc] using hrest
  -- Phase A + B wrapper via `phaseA_exec`.
  let assignOf (D : ℕ) : ℕ → Bool := fun v ↦ decide (Nat.nth Nat.Prime v ∣ D)
  have hphaseA : ∀ idx < 2 ^ Q, ∃ rB0,
      DetCleanExec P (2 + Q) pcEval (rIdx idx) (T0 + 1) pcPhaseB rB0 ∧
      rB0.length = P.numRegs ∧
      (∀ D : ℕ, ∃ rD,
        P.ReachFrom (T0 + 1) pcPhaseB rB0 (T0 + 1 + D * K) pcPhaseB rD ∧
        (∀ t pc r, P.ReachFrom (T0 + 1) pcPhaseB rB0 t pc r →
          (t = T0 + 1 + D * K → pc = pcPhaseB ∧ r = rD) ∧
          (t = T0 + 2 + D * K →
            pc = (if !(clauses idx).eval (assignOf D) then pcPhaseB + 2 else pcPhaseB + 1) ∧
            r = rD) ∧
          (T0 + 3 + D * K ≤ t → t < T0 + 1 + (D + 1) * K →
            NoMarkBad (P.instrs.getD pc .halt)))) := fun idx hidx ↦
    let h := hrIdx_props idx hidx
    phaseA_exec c clauses (hlen3 idx hidx) (hvars idx hidx) (hdec idx hidx) hR_eq
      h.2.1 h.2.2.1 h.2.2.2 blk_eval blk_copy blk_p0 blk_p1 blk_p2 blk_zr0 blk_zr1 blk_zr2
      blk_fl0 blk_wait blk_phaseB
  -- Finally prove the iff!
  constructor
  · rintro ⟨t, hnotbad⟩
    have ht_ge : T0 + 1 ≤ t := by
      have hmgt : P.minGoodTick = T0 + 1 := rfl
      by_contra hlt; exact hnotbad (Or.inl (by omega))
    -- Use Branch 0 (`maskLoop`) to force `t = T0 + 2 + D * K` for some `D`.
    let n := t - (T0 + 1)
    have ht_eq : T0 + 1 + n = t := by omega
    obtain ⟨rn, hrf_m, _⟩ := maskLoop_exec (t0 := T0 + 1) (r0 := rF) hK3 blk_mask n
    have hreach_m : P.Reach t (maskStart + 1 + n % K) rn := by
      have h1 := hreach_mask0.trans_reachFrom (hmask_wait.reachFrom.trans hrf_m)
      rwa [ht_eq] at h1
    have hmod1 : n % K = 1 := by
      by_contra hne
      have hltK : n % K < K := Nat.mod_lt n (by omega)
      have hpc_lt : maskStart + 1 + n % K < P.instrs.length :=
        blk_mask.lt_len (by rw [length_emitMaskLoop]; exact hltK)
      have hins_m : P.instrs.getD (maskStart + 1 + n % K) .halt =
          .markBad (if n % K + 1 < K then maskStart + 1 + n % K + 1 else maskStart + 1) := by
        rw [blk_mask.getD_eq (by rw [length_emitMaskLoop]; exact hltK)]
        simp [emitMaskLoop, List.getD_eq_getElem?_getD, hltK, hne]
      exact hnotbad (Or.inr ⟨_, hpc_lt, rn, _, hreach_m, hins_m⟩)
    let D := n / K
    have ht_D : t = T0 + 2 + D * K := by
      have := Nat.div_add_mod n K
      rw [Nat.mul_comm] at this
      dsimp only [D]
      omega
    -- Show `assignOf D` satisfies every clause `idx < 2 ^ Q`.
    refine ⟨assignOf D, fun idx hidx ↦ ?_⟩
    by_contra hnot_sat
    have hfalse : (clauses idx).eval (assignOf D) = false := Bool.eq_false_iff.mpr hnot_sat
    obtain ⟨rB0, hdA, _, hPB⟩ := hphaseA idx hidx
    obtain ⟨rD, hrfD, hspecD⟩ := hPB D
    have hreachD : P.Reach (T0 + 1 + D * K) pcPhaseB rD :=
      (hreach_main0.trans_reachFrom (hrIdx_props idx hidx).1).trans_reachFrom
        (hdA.reachFrom.trans hrfD)
    have hpc_br_lt : pcPhaseB < P.instrs.length := by
      simpa using blk_phaseB.lt_len (i := 0) (by simp [emitPhaseB])
    have hins_br : P.instrs.getD pcPhaseB .halt = .branch rFlag (pcPhaseB + 1) (pcPhaseB + 2) := by
      simpa [emitPhaseB] using blk_phaseB.getD_eq (i := 0) (by simp [emitPhaseB])
    have hflD : rD.getD rFlag false = true := by
      have hst_br : P.Step (T0 + 1 + D * K) pcPhaseB rD
          (if rD.getD rFlag false then pcPhaseB + 2 else pcPhaseB + 1) rD :=
        ⟨hpc_br_lt, by rw [hins_br]; exact ⟨rfl, rfl⟩⟩
      have hrf1 : P.ReachFrom (T0 + 1) pcPhaseB rB0 (T0 + 2 + D * K)
          (if rD.getD rFlag false then pcPhaseB + 2 else pcPhaseB + 1) rD := by
        have h1 := hrfD.step hst_br
        rwa [show T0 + 1 + D * K + 1 = T0 + 2 + D * K by omega] at h1
      have hpc1 := (hspecD _ _ _ hrf1).2.1 rfl
      rw [hfalse] at hpc1
      cases hfl : rD.getD rFlag false
      · rw [hfl] at hpc1; simp at hpc1
      · rfl
    have hst_br : P.Step (T0 + 1 + D * K) pcPhaseB rD (pcPhaseB + 2) rD :=
      ⟨hpc_br_lt, by rw [hins_br]; exact ⟨rfl, by rw [hflD]; rfl⟩⟩
    have hreach_bad : P.Reach t (pcPhaseB + 2) rD := by
      have h1 := hreachD.step hst_br
      rwa [show T0 + 1 + D * K + 1 = t by omega] at h1
    have hpc2_lt : pcPhaseB + 2 < P.instrs.length :=
      blk_phaseB.lt_len (i := 2) (by simp [emitPhaseB])
    have hins2_b : P.instrs.getD (pcPhaseB + 2) .halt = .markBad (pcPhaseB + 3) := by
      simpa [emitPhaseB] using blk_phaseB.getD_eq (i := 2) (by simp [emitPhaseB])
    exact hnotbad (Or.inr ⟨pcPhaseB + 2, hpc2_lt, rD, pcPhaseB + 3, hreach_bad, hins2_b⟩)
  · rintro ⟨σ, hσ⟩
    obtain ⟨D, hD⟩ := exists_nat_dvd_nth_prime_iff σ (2 ^ L)
    refine ⟨T0 + 2 + D * K, fun hbad ↦ ?_⟩
    rcases hbad with hlt | ⟨pc, _, regs, next, hreach, hins⟩
    · change T0 + 2 + D * K < T0 + 1 at hlt; omega
    · -- Trace `hreach` from `(0, 0, initR)` through `pc = 0`, `pc = 1`, into Branch 0 or Branch 1.
      have hrf0 := BitProg.reach_iff_reachFrom.mp hreach
      rcases hrf0.head_cases with ⟨h, _, _⟩ | ⟨pc1, r1, hs0, hrf1⟩
      · omega
      · rcases hs0 with ⟨_, hb0⟩; rw [hins0] at hb0
        rcases hb0 with ⟨rfl, rfl | rfl⟩
        · -- Branch 0 (`rF`): hits `maskStart + 2` at `T0 + 2 + D * K` (not `.markBad`).
          rcases hrf1.head_cases with ⟨h, _, _⟩ | ⟨pc2, r2, hs1, hrf2⟩
          · omega
          · obtain ⟨rfl, rfl⟩ := hs1.det_unique hst1_F (by rw [hins1]; trivial)
            have hrf_m := (hmask_wait.split hrf2).2.2 (by omega)
            have hrf_m' : P.ReachFrom (T0 + 1) (maskStart + 1) rF
                (T0 + 1 + (D * K + 1)) pc regs := by
              rwa [show T0 + 1 + (D * K + 1) = T0 + 2 + D * K by omega]
            obtain ⟨_, _, hpc_m_fn⟩ :=
              maskLoop_exec (t0 := T0 + 1) (r0 := rF) hK3 blk_mask (D * K + 1)
            have hpc_m := hpc_m_fn pc regs hrf_m'
            have hmod : (D * K + 1) % K = 1 := by
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            rw [hmod] at hpc_m; subst hpc_m
            have hnotm : P.instrs.getD (maskStart + 1 + 1) .halt =
                .setConst rZero false (if 1 + 1 < K then maskStart + 1 + 1 + 1 else maskStart +
                  1) := by
              rw [blk_mask.getD_eq (by rw [length_emitMaskLoop]; omega)]
              simp [emitMaskLoop, List.getD_eq_getElem?_getD, show 1 < K by omega]
            rw [hnotm] at hins; cases hins
        · -- Branch 1 (`rT`): hits `pcPhaseB + 1` at `T0 + 2 + D * K` (not `.markBad`).
          rcases hrf1.head_cases with ⟨h, _, _⟩ | ⟨pc2, r2, hs1, hrf2⟩
          · omega
          · obtain ⟨rfl, rfl⟩ := hs1.det_unique hst1_T (by rw [hins1]; trivial)
            have hT0_ge : 2 + Q ≤ T0 + 2 + D * K := by omega
            obtain ⟨idx, hidx, hrf_ev⟩ := hnondet_split _ pc regs hrf2 hT0_ge
            obtain ⟨rB0, hdA, _, hPB⟩ := hphaseA idx hidx
            have hrf_B := (hdA.split hrf_ev).2.2 (by omega)
            obtain ⟨_, _, hspecD⟩ := hPB D
            have hpc_b := (hspecD _ pc regs hrf_B).2.1 rfl
            -- Evaluate `(clauses idx).eval (assignOf D) = (clauses idx).eval σ = true`.
            have heval_eq : (clauses idx).eval (assignOf D) = (clauses idx).eval σ := by
              rw [Bool.eq_iff_iff]
              simp only [Clause.eval, List.any_eq_true]
              constructor <;> rintro ⟨l, hl, hlv⟩ <;> refine ⟨l, hl, ?_⟩
              · have hlL := hvars idx hidx l hl
                simpa [Literal.eval, assignOf, hD l.1 hlL] using hlv
              · have hlL := hvars idx hidx l hl
                simpa [Literal.eval, assignOf, hD l.1 hlL] using hlv
            rw [heval_eq, hσ idx hidx] at hpc_b
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc_b
            have hpc_eq : pc = pcPhaseB + 1 := hpc_b.1
            subst hpc_eq
            have hnotm : P.instrs.getD (pcPhaseB + 1) .halt =
              .setConst rZero false (pcPhaseB + 3) := by
              simpa [emitPhaseB] using blk_phaseB.getD_eq (i := 1) (by simp [emitPhaseB])
            rw [hnotm] at hins; cases hins

/-! ### Public characterization lemmas for cross-module rewriting -/

theorem emitPhaseB_def (W pc0 : ℕ) :
    emitPhaseB W pc0 =
      (let p3 := pc0 + 3
       let p4 := p3 + (3 + 14 * W)
       let p5 := p4 + (3 + 14 * W)
       let p6 := p5 + (3 + 14 * W)
       [.branch rFlag (pc0 + 1) (pc0 + 2), .setConst rZero false p3, .markBad p3] ++
       emitStepMod (regBase 6 W) (regBase 3 W) W p3 ++
       emitStepMod (regBase 7 W) (regBase 4 W) W p4 ++
       emitStepMod (regBase 8 W) (regBase 5 W) W p5 ++
       emitComputeBadFlag W p6 ++ [.setConst rZero false pc0]) := rfl

theorem emitMaskLoop_def (K pc0 : ℕ) :
    emitMaskLoop K pc0 =
      (List.range K).map fun j ↦
        let nxt := if j + 1 < K then pc0 + j + 1 else pc0
        if j = 1 then .setConst rZero false nxt else .markBad nxt := rfl

theorem barrierTick_def (Q L G : ℕ) :
    barrierTick Q L G =
      (let W := widthOf L
       2 + Q + 3 * G + 6 * W + 6 * L + 25 + 2 ^ (4 * W + 8)) := rfl

theorem progOfDecoder_def (code : CircuitCode) (Q L : ℕ) :
    progOfDecoder code Q L =
      (let W := widthOf L; let G := code.1.length; let K := phaseBPeriod W
       let T0 := barrierTick Q L G; let maskStart := 2; let mainStart := 3 + K
       let pcEval := 3 + K + Q; let pcCopy := 3 + K + Q + 3 * G
       let base := 3 + K + Q + 3 * G + 6 * L
       let pcP0 := base + (6 + 3 * W); let pcP1 := base + (24 + 68 * W)
       let pcP2 := base + (42 + 133 * W); let pcZR0 := base + (60 + 198 * W)
       let pcZR1 := base + (60 + 199 * W); let pcZR2 := base + (60 + 200 * W)
       let pcFlag0 := base + (60 + 201 * W); let pcPhaseB := base + (80 + 210 * W)
       let nondetIdx := (List.range Q).map fun i ↦
         BitInstr.nondet (wireBase W + i) (mainStart + i + 1)
       { numRegs := numRegsOf W Q G
         instrs :=
           [.nondet rBranch 1, .branch rBranch maskStart mainStart,
            .waitUntil T0 (maskStart + 1)] ++
           emitMaskLoop K (maskStart + 1) ++ nondetIdx ++
           emitEvalGates W Q code.1 pcEval ++ emitCopyClause code.2 W Q G L pcCopy ++
           emitPrimeFinder (regBase 0 W) (regBase 3 W) W pcP0 ++
           emitPrimeFinder (regBase 1 W) (regBase 4 W) W pcP1 ++
           emitPrimeFinder (regBase 2 W) (regBase 5 W) W pcP2 ++
           emitZeroW (regBase 6 W) W pcZR0 ++ emitZeroW (regBase 7 W) W pcZR1 ++
           emitZeroW (regBase 8 W) W pcZR2 ++ emitComputeBadFlag W pcFlag0 ++
           [.waitUntil T0 pcPhaseB] ++ emitPhaseB W pcPhaseB
         minGoodTick := T0 + 1 }) := rfl

end Papers.arxiv_2610_15478
