module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Schadt, Christoph Coijanovic,
   Thorsten Strufe, "FoSAM: Forward Secret Messaging in Ad-Hoc Networks", arXiv:2603.12871v1,
   https://arxiv.org/abs/2603.12871. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12871.Defs
public import Papers.arxiv_2603_12871.HIBEReduction
public import Papers.arxiv_2603_12871.Ratchet
import Papers.arxiv_2603_12871.EpochTree
import Papers.arxiv_2603_12871.FSAnon
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

/-!
# Semantic Security (`fs-CPA`) of FoSAM (Section 6.1)

This module formalizes the semantic security analysis in Section 6.1 (`main.tex:690–695`) of
*FoSAM: Forward Secret Messaging in Ad-Hoc Networks* (`arXiv:2603.12871v1`), establishing that
Canetti's HIBE-to-`ke-PKE` transformation combined with a one-time IND-CPA symmetric cipher (DEM)
yields a forward-secure CPA (`fs-CPA`, Definition 2) encryption scheme for any polynomial-time
computable binary-tree depth schedule `depth : ℕ → ℕ`.

## Main definitions

* `Papers.arxiv_2603_12871.fsCPARandKeyHybrid`: random-key hybrid between the `false` and `true`
  `fs-CPA` trials using a real HIBE ciphertext paired with an independent random HIBE key.
* `Papers.arxiv_2603_12871.fsCPAToINDHIDAdv`: oracle-PPT reduction from adaptive 3-stage
  `fs-CPA` to `IND-HID-CPA` for Canetti's binary-tree forward-secret transformation (`Canetti et al.
  2003, Theorem 4`, cited at `main.tex:693`).
* `Papers.arxiv_2603_12871.fsCPAToDEMAdv`: PPT reduction from `fsCPARandKeyHybrid` to the
  one-time IND-CPA security of the symmetric cipher `E`.

## Main results

* `Papers.arxiv_2603_12871.computableInPolyTime_eqLength`: polynomial-time computability of the
  standard equal-length message predicate `m₀.length == m₁.length`.
* `Papers.arxiv_2603_12871.fosamKePKE_isFSCPA_of_isINDHIDCPA`: for any polynomial-time binary-tree
  depth schedule `depth : ℕ → ℕ`, Canetti's transformation `fosamKePKE H E depth` is `fs-CPA`
  secure whenever `H` is delegation-invariant, PPT, and `IND-HID-CPA` secure, and `E` is PPT and
  one-time IND-CPA secure.
* `Papers.arxiv_2603_12871.fosamKePKE_isFSCPA`: end-to-end semantic security of FoSAM from
  `PR-HID-CPA` security of the underlying HIBE (`main.tex:690–695`).
-/

public section

namespace Papers.arxiv_2603_12871

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Helper Lemmas -/

private theorem pmf_bind_congr_support {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) :
    p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a ((PMF.mem_support_iff p a).mpr ha)]

private theorem unframe_encPair_bits (a b : List Bool) :
    unframe (encPair encBits encBits (a, b)) = a := by
  simp [encPair_apply, encBits_apply, unframe_frame_append]

private theorem dropFrame_encPair_bits (a b : List Bool) :
    dropFrame (encPair encBits encBits (a, b)) = b := by
  simp [encPair_apply, encBits_apply, dropFrame_frame_append]

/-- Default message-validity predicate (`m₀.length == m₁.length`) is polynomial-time computable. -/
theorem computableInPolyTime_eqLength :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => p.2.1.length == p.2.2.length)
      (encPair encUnary (encPair encBits encBits)) encBool := by
  let e := encPair encUnary (encPair encBits encBits)
  have h0 : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.1.length) e encUnary :=
    ComputableInPolyTime.length_bits_comp (by polytime)
  have h1 : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2.length) e encUnary :=
    ComputableInPolyTime.length_bits_comp (by polytime)
  exact ComputableInPolyTime.unary_beq h0 h1

/-! ### Random-Key Hybrid and `IND-HID-CPA` Reduction -/

/-- Random-key hybrid between `fsCPATrial ... false` and `fsCPATrial ... true`: uses the real
HIBE ciphertext `cHibe` from `H.enc` at challenge epoch `j`, pairs it with a DEM ciphertext keyed
by an independent random HIBE key `kRand ← Prod.fst <$> H.sampleKC n`, passes the resulting
ciphertext to `A.chooseBreakin`, and returns `A.guess` on `skᵢ` when `j < i < totalEpochs`. -/
def fsCPARandKeyHybrid (H : HIBE) (E : SymCipher) (depth : ℕ → ℕ)
    (validMsg : ℕ → List Bool → List Bool → Bool)
    (A : FSCPAAdversary) (b : Bool) (n : ℕ) : ProbComp Bool := do
  let keys ← H.keyGen n
  let chal ← A.chooseChallenge n keys.1
  let j := chal.1.1
  let m₀ := chal.1.2.1
  let m₁ := chal.1.2.2
  if j < totalEpochs (depth n) ∧ validMsg n m₀ m₁ = true then
    let kc ← H.enc n keys.1 (epochId (depth n) j)
    let kRand ← H.sampleKC n
    let cDem ← E.encrypt n (E.kdf n kRand.1) (if b then m₁ else m₀)
    let c := encPair encBits encBits (kc.2, cDem)
    let brk ← A.chooseBreakin n chal.2 c
    let i := brk.1
    if j < i ∧ i < totalEpochs (depth n) then
      let skᵢ ← encKeyStack <$> skGenStack H n keys.2 (stackIds (depth n) i)
      A.guess n brk.2 skᵢ
    else
      return false
  else
    return false

/-- Oracle-PPT reduction from adaptive 3-stage `fs-CPA` to `IND-HID-CPA` (`Canetti et al. 2003,
Theorem 4`, `main.tex:693`): queries `Enc(epochId (depth n) j)` for the challenge epoch, passes the
resulting ciphertext to `A.chooseBreakin` to learn the adaptive break-in epoch `i > j`, and then
queries `USKGen` on `stackIds (depth n) i`. -/
def fsCPAToINDHIDAdv (E : SymCipher) (depth : ℕ → ℕ)
    (validMsg : ℕ → List Bool → List Bool → Bool)
    (A : FSCPAAdversary) (b : Bool) (skLimit encLimit : ℕ → ℕ) : PRHIDAdversary where
  run n pk := do
    let chal ← ProbOracleComp.sample (A.chooseChallenge n pk)
    let j := chal.1.1
    let m₀ := chal.1.2.1
    let m₁ := chal.1.2.2
    if decide (j < totalEpochs (depth n)) && validMsg n m₀ m₁ then
      let kcEnc ← List.take (encLimit n) <$>
        ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
          (PRHIDOp.enc, epochId (depth n) j)
      let cDem ← ProbOracleComp.sample (E.encrypt n (E.kdf n (unframe kcEnc))
        (if b then m₁ else m₀))
      let c := encPair encBits encBits (dropFrame kcEnc, cDem)
      let brk ← ProbOracleComp.sample (A.chooseBreakin n chal.2 c)
      let i := brk.1
      if decide (j < i) && decide (i < totalEpochs (depth n)) then
        let skᵢ ← queryStackOracle (skLimit n)
          (if i < totalEpochs (depth n) then stackIds (depth n) i else [])
        ProbOracleComp.sample (A.guess n brk.2 skᵢ)
      else
        return false
    else
      return false

private theorem isPPT_fsCPAToINDHIDAdv {E : SymCipher} (hE : E.IsPPT)
    {depth : ℕ → ℕ} (hDepth : ComputableInPolyTime depth encUnary encUnary)
    {validMsg : ℕ → List Bool → List Bool → Bool}
    (hvalid : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => validMsg p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encBits)) encBool)
    {A : FSCPAAdversary} (hA : A.IsPPT) (b : Bool)
    {skLimit encLimit : ℕ → ℕ}
    (hskLim : ComputableInPolyTime skLimit encUnary encUnary)
    (hencLim : ComputableInPolyTime encLimit encUnary encUnary) :
    (fsCPAToINDHIDAdv E depth validMsg A b skLimit encLimit).IsPPT := by
  let e0 := encPair encUnary encBits
  let e1 := encPair e0 encFSCPAChallengeOut
  have hStep1 : IsOraclePPTOn (Operation := PRHIDOp) e0 encFSCPAChallengeOut
      (fun p => ProbOracleComp.sample (A.chooseChallenge p.1 p.2)) :=
    hA.chooseChallenge.isOraclePPTOn
  have hCond1 : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ((ℕ × (List Bool × List Bool)) × List Bool) =>
        decide (p.2.1.1 < totalEpochs (depth p.1.1)) && validMsg p.1.1 p.2.1.2.1 p.2.1.2.2)
      e1 encBool := by
    have hj : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × ((ℕ × (List Bool × List Bool)) × List Bool) => p.2.1.1)
        e1 encNat := by polytime
    have hn : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × ((ℕ × (List Bool × List Bool)) × List Bool) => p.1.1)
        e1 encUnary := by polytime
    have htot : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × ((ℕ × (List Bool × List Bool)) × List Bool) =>
          totalEpochs (depth p.1.1))
        e1 encNat :=
      computableInPolyTime_totalEpochs.comp (hDepth.comp hn)
    have hlt := ComputableInPolyTime.binary_lt' hj htot
    have hvmArg : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × ((ℕ × (List Bool × List Bool)) × List Bool) =>
          (p.1.1, (p.2.1.2.1, p.2.1.2.2)))
        e1 (encPair encUnary (encPair encBits encBits)) := by polytime
    exact ComputableInPolyTime.bool_and' hlt (hvalid.comp hvmArg)
  let e2 := encPair e1 encBits
  let e3 := encPair e2 encBits
  let e4 := encPair e3 encFSCPABreakinOut
  let e5 := encPair e4 encBits
  have hYes1 : IsOraclePPTOn (Operation := PRHIDOp) e1 encBool
      (fun p => do
        let kcEnc ← List.take (encLimit p.1.1) <$>
          ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
            (PRHIDOp.enc, epochId (depth p.1.1) p.2.1.1)
        let cDem ← ProbOracleComp.sample (E.encrypt p.1.1 (E.kdf p.1.1 (unframe kcEnc))
          (if b then p.2.1.2.2 else p.2.1.2.1))
        let brk ← ProbOracleComp.sample
          (A.chooseBreakin p.1.1 p.2.2 (encPair encBits encBits (dropFrame kcEnc, cDem)))
        if decide (p.2.1.1 < brk.1) && decide (brk.1 < totalEpochs (depth p.1.1)) then
          let skᵢ ← queryStackOracle (skLimit p.1.1)
            (if brk.1 < totalEpochs (depth p.1.1) then stackIds (depth p.1.1) brk.1 else [])
          ProbOracleComp.sample (A.guess p.1.1 brk.2 skᵢ)
        else
          return false) := by
    have hn1 : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × ((ℕ × (List Bool × List Bool)) × List Bool) => p.1.1)
        e1 encUnary := by polytime
    have hnj1 : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × ((ℕ × (List Bool × List Bool)) × List Bool) =>
          (p.1.1, p.2.1.1))
        e1 (encPair encUnary encNat) := by polytime
    have hqEnc : IsOraclePPTOn (Operation := PRHIDOp) e1 encBits
        (fun p => List.take (encLimit p.1.1) <$>
          ProbOracleComp.query (spec := fun _ : PRHIDOp × List Bool => List Bool)
            (PRHIDOp.enc, epochId (depth p.1.1) p.2.1.1)) :=
      IsOraclePPTOn.query_take PRHIDOp.enc
        ((computableInPolyTime_fastEpochId hDepth).comp hnj1) (hencLim.comp hn1)
    have hDem : IsOraclePPTOn (Operation := PRHIDOp) e2 encBits
        (fun p => ProbOracleComp.sample
          (E.encrypt p.1.1.1 (E.kdf p.1.1.1 (unframe p.2))
            (if b then p.1.2.1.2.2 else p.1.2.1.2.1))) := by
      have hn2 : ComputableInPolyTime
          (fun p : ((ℕ × List Bool) × ((ℕ × (List Bool × List Bool)) × List Bool)) × List Bool =>
            p.1.1.1) e2 encUnary := by polytime
      have hk2 : ComputableInPolyTime
          (fun p : ((ℕ × List Bool) × ((ℕ × (List Bool × List Bool)) × List Bool)) × List Bool =>
            E.kdf p.1.1.1 (unframe p.2)) e2 encBits :=
        hE.kdf.comp (hn2.prod (by polytime))
      have hm2 : ComputableInPolyTime
          (fun p : ((ℕ × List Bool) × ((ℕ × (List Bool × List Bool)) × List Bool)) × List Bool =>
            if b then p.1.2.1.2.2 else p.1.2.1.2.1) e2 encBits := by
        cases b <;> polytime
      exact (hE.encrypt.preprocess (hn2.prod (hk2.prod hm2))).isOraclePPTOn
    have hBrk : IsOraclePPTOn (Operation := PRHIDOp) e3 encFSCPABreakinOut
        (fun p => ProbOracleComp.sample
          (A.chooseBreakin p.1.1.1.1 p.1.1.2.2
            (encPair encBits encBits (dropFrame p.1.2, p.2)))) := by
      have hn3 : ComputableInPolyTime
          (fun p : (((ℕ × List Bool) × ((ℕ × (List Bool × List Bool)) × List Bool)) ×
              List Bool) × List Bool => p.1.1.1.1) e3 encUnary := by polytime
      have hst3 : ComputableInPolyTime
          (fun p : (((ℕ × List Bool) × ((ℕ × (List Bool × List Bool)) × List Bool)) ×
              List Bool) × List Bool => p.1.1.2.2) e3 encBits := by polytime
      have hc3 : ComputableInPolyTime
          (fun p : (((ℕ × List Bool) × ((ℕ × (List Bool × List Bool)) × List Bool)) ×
              List Bool) × List Bool =>
            encPair encBits encBits (dropFrame p.1.2, p.2)) e3 encBits :=
        (by polytime : ComputableInPolyTime
          (fun p : (((ℕ × List Bool) × ((ℕ × (List Bool × List Bool)) × List Bool)) ×
              List Bool) × List Bool => (dropFrame p.1.2, p.2))
          e3 (encPair encBits encBits)).encoding_comp
      exact (hA.chooseBreakin.preprocess (hn3.prod (hst3.prod hc3))).isOraclePPTOn
    have hCond2 : ComputableInPolyTime
        (fun p : ((((ℕ × List Bool) × ((ℕ × (List Bool × List Bool)) × List Bool)) ×
            List Bool) × List Bool) × (ℕ × List Bool) =>
          decide (p.1.1.1.2.1.1 < p.2.1) && decide (p.2.1 < totalEpochs (depth p.1.1.1.1.1)))
        e4 encBool := by
      have hj4 : ComputableInPolyTime
          (fun p : ((((ℕ × List Bool) × ((ℕ × (List Bool × List Bool)) × List Bool)) ×
              List Bool) × List Bool) × (ℕ × List Bool) => p.1.1.1.2.1.1)
          e4 encNat := by polytime
      have hi4 : ComputableInPolyTime
          (fun p : ((((ℕ × List Bool) × ((ℕ × (List Bool × List Bool)) × List Bool)) ×
              List Bool) × List Bool) × (ℕ × List Bool) => p.2.1)
          e4 encNat := by polytime
      have hn4 : ComputableInPolyTime
          (fun p : ((((ℕ × List Bool) × ((ℕ × (List Bool × List Bool)) × List Bool)) ×
              List Bool) × List Bool) × (ℕ × List Bool) => p.1.1.1.1.1)
          e4 encUnary := by polytime
      have htot4 : ComputableInPolyTime
          (fun p : ((((ℕ × List Bool) × ((ℕ × (List Bool × List Bool)) × List Bool)) ×
              List Bool) × List Bool) × (ℕ × List Bool) => totalEpochs (depth p.1.1.1.1.1))
          e4 encNat :=
        computableInPolyTime_totalEpochs.comp (hDepth.comp hn4)
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.binary_lt' hj4 hi4)
        (ComputableInPolyTime.binary_lt' hi4 htot4)
    have hqSk : IsOraclePPTOn (Operation := PRHIDOp) e4 encBits
        (fun p => queryStackOracle (skLimit p.1.1.1.1.1)
          (if p.2.1 < totalEpochs (depth p.1.1.1.1.1) then
            stackIds (depth p.1.1.1.1.1) p.2.1
          else [])) := by
      have hn4 : ComputableInPolyTime
          (fun p : ((((ℕ × List Bool) × ((ℕ × (List Bool × List Bool)) × List Bool)) ×
              List Bool) × List Bool) × (ℕ × List Bool) => p.1.1.1.1.1)
          e4 encUnary := by polytime
      have hni4 : ComputableInPolyTime
          (fun p : ((((ℕ × List Bool) × ((ℕ × (List Bool × List Bool)) × List Bool)) ×
              List Bool) × List Bool) × (ℕ × List Bool) => (p.1.1.1.1.1, p.2.1))
          e4 (encPair encUnary encNat) := by polytime
      exact isOraclePPTOn_queryStackOracle_list (hskLim.comp hn4)
        ((computableInPolyTime_fastStackIds hDepth).comp hni4)
    have hGuess : IsOraclePPTOn (Operation := PRHIDOp) e5 encBool
        (fun p => ProbOracleComp.sample (A.guess p.1.1.1.1.1.1 p.1.2.2 p.2)) := by
      have hprep5 : ComputableInPolyTime
          (fun p : (((((ℕ × List Bool) × ((ℕ × (List Bool × List Bool)) × List Bool)) ×
              List Bool) × List Bool) × (ℕ × List Bool)) × List Bool =>
            (p.1.1.1.1.1.1, (p.1.2.2, p.2)))
          e5 encFSCPAGuessInput := by polytime
      exact (hA.guess.preprocess hprep5).isOraclePPTOn
    have hNo2 : IsOraclePPTOn (Operation := PRHIDOp) e4 encBool (fun _ => pure false) :=
      (ComputableInPolyTime.const false).isOraclePPTOn (Operation := PRHIDOp)
    exact hqEnc.bind_with <| hDem.bind_with <| hBrk.bind_with
      (IsOraclePPTOn.cond hCond2 (hqSk.bind_with hGuess) hNo2)
  have hNo1 : IsOraclePPTOn (Operation := PRHIDOp) e1 encBool (fun _ => pure false) :=
    (ComputableInPolyTime.const false).isOraclePPTOn (Operation := PRHIDOp)
  rw [PRHIDAdversary.isPPT_iff]
  exact (hStep1.bind_with (IsOraclePPTOn.cond hCond1 hYes1 hNo1)).isOraclePPT

private theorem runWith_queryStackOracle_indHID {H : HIBE} (bit : Bool) (n : ℕ)
    (pk msk : List Bool) (limit : ℕ) (ids : List EpochId)
    (hlim : ∀ eid ∈ ids, ∀ key ∈ (ProbComp.eval (H.skGen n msk eid)).support,
      (encPair encBits encBits key).length ≤ limit)
    (st : PRHIDState) :
    ProbOracleComp.runWith
      (fun req s => ProbComp.eval (indHIDOracle H bit n pk msk req s))
      (queryStackOracle limit ids) st =
    (ProbComp.eval (skGenStack H n msk ids)).map fun keys =>
      (encKeyStack keys, { st with queriedIds := ids.reverse ++ st.queriedIds }) := by
  induction ids generalizing st with
  | nil =>
    simp [queryStackOracle_nil, skGenStack_nil]
  | cons eid rest ih =>
    have hhead : ∀ key ∈ (ProbComp.eval (H.skGen n msk eid)).support,
        (encPair encBits encBits key).length ≤ limit := hlim eid List.mem_cons_self
    have htail : ∀ id ∈ rest, ∀ key ∈ (ProbComp.eval (H.skGen n msk id)).support,
        (encPair encBits encBits key).length ≤ limit :=
      fun id hid => hlim id (List.mem_cons_of_mem _ hid)
    simp only [queryStackOracle_cons, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, indHIDOracle_uskGen, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.map_bind, PMF.pure_map, PMF.pure_bind, Prod.map_apply, id_eq,
      skGenStack_cons]
    refine pmf_bind_congr_support _ _ _ fun key hkey => ?_
    rw [List.take_of_length_le (hhead key hkey)]
    rw [ih htail { st with queriedIds := eid :: st.queriedIds }]
    simp only [PMF.bind_map, ProbOracleComp.runWith_pure, Function.comp_def, List.reverse_cons,
      List.append_assoc, List.cons_append, List.nil_append, encKeyStack_cons,
      encPair_apply, encBits_apply]

private theorem eval_indHIDCPAGame_fsCPAToINDHIDAdv {H : HIBE} {E : SymCipher} (depth : ℕ → ℕ)
    (hDel : H.DelegationInvariant depth)
    (validMsg : ℕ → List Bool → List Bool → Bool)
    (A : FSCPAAdversary) (b bit : Bool)
    (skLimit encLimit : ℕ → ℕ)
    (hskLim : ∀ n pk msk, (pk, msk) ∈ (ProbComp.eval (H.keyGen n)).support →
      ∀ i < totalEpochs (depth n), ∀ eid ∈ stackIds (depth n) i,
        ∀ key ∈ (ProbComp.eval (H.skGen n msk eid)).support,
          (encPair encBits encBits key).length ≤ skLimit n)
    (hencLim : ∀ n pk msk, (pk, msk) ∈ (ProbComp.eval (H.keyGen n)).support →
      ∀ j < totalEpochs (depth n),
        (∀ kc ∈ (ProbComp.eval (H.enc n pk (epochId (depth n) j))).support,
          (encPair encBits encBits kc).length ≤ encLimit n) ∧
        (∀ kc ∈ (ProbComp.eval (H.enc n pk (epochId (depth n) j))).support,
          ∀ kRand ∈ (ProbComp.eval (H.sampleKC n)).support,
            (encPair encBits encBits (kRand.1, kc.2)).length ≤ encLimit n))
    (n : ℕ) :
    ProbComp.eval (indHIDCPAGame H (fsCPAToINDHIDAdv E depth validMsg A b skLimit encLimit) bit n) =
      if bit then ProbComp.eval (fsCPARandKeyHybrid H E depth validMsg A b n)
      else ProbComp.eval ((fosamKePKE H E depth).fsCPATrial
        (fun m => totalEpochs (depth m)) validMsg A b n) := by
  rw [eval_indHIDCPAGame]
  cases bit with
  | true =>
    simp only [↓reduceIte, fsCPARandKeyHybrid, ProbComp.eval_bind]
    refine pmf_bind_congr_support _ _ _ fun ⟨pk, msk⟩ hkg => ?_
    simp only [fsCPAToINDHIDAdv, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      PMF.map_bind, PMF.bind_map, Function.comp_def]
    refine pmf_bind_congr_support _ _ _ fun chal _ => ?_
    by_cases hcond1 : chal.1.1 < totalEpochs (depth n) ∧
        validMsg n chal.1.2.1 chal.1.2.2 = true
    · rcases hcond1 with ⟨hjD, hvm⟩
      simp only [hjD, hvm, and_self, decide_true, Bool.and_self, ↓reduceIte,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_sample, indHIDOracle_enc_none, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.bind_bind, PMF.map_bind, PMF.bind_map, PMF.pure_map,
        PMF.pure_bind, Prod.map_apply, id_eq, Function.comp_def]
      refine pmf_bind_congr_support _ _ _ fun ⟨k, c⟩ hkc => ?_
      refine pmf_bind_congr_support _ _ _ fun ⟨kR, cR⟩ hkR => ?_
      have hlen := (hencLim n pk msk hkg chal.1.1 hjD).2 (k, c) hkc (kR, cR) hkR
      rw [List.take_of_length_le hlen, unframe_encPair_bits, dropFrame_encPair_bits]
      refine pmf_bind_congr_support _ _ _ fun cDem _ => ?_
      refine pmf_bind_congr_support _ _ _ fun brk _ => ?_
      by_cases hcond2 : chal.1.1 < brk.1 ∧ brk.1 < totalEpochs (depth n)
      · rcases hcond2 with ⟨hji, hiD⟩
        simp only [hji, hiD, and_self, decide_true, Bool.and_self, ↓reduceIte,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.map_bind]
        rw [runWith_queryStackOracle_indHID true n pk msk (skLimit n) (stackIds (depth n) brk.1)
          (hskLim n pk msk hkg brk.1 hiD)]
        simp only [PMF.bind_map, Function.comp_def]
        have hadm : (PRHIDState.mk ((stackIds (depth n) brk.1).reverse ++ [])
            (some (epochId (depth n) chal.1.1))).admissible = true := by
          rw [PRHIDState.admissible_eq_true_iff]
          refine ⟨epochId (depth n) chal.1.1, rfl, fun q hq => ?_⟩
          simp only [List.append_nil, List.mem_reverse] at hq
          exact not_prefix_of_mem_stackIds hji hq
        simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind, hadm, ↓reduceIte,
          PMF.bind_pure, ProbComp.eval_bind, ProbComp.eval_map]
      · have hcond2' : (decide (chal.1.1 < brk.1) &&
            decide (brk.1 < totalEpochs (depth n))) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
          exact not_and_or.mp hcond2
        have hadm0 : (PRHIDState.mk [] (some (epochId (depth n) chal.1.1))).admissible = true := by
          rw [PRHIDState.admissible_eq_true_iff]
          exact ⟨epochId (depth n) chal.1.1, rfl, fun _ hq => by cases hq⟩
        simp only [hcond2', hcond2, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
          PMF.pure_map, hadm0, ProbComp.eval_pure]
    · have hcond1' : (decide (chal.1.1 < totalEpochs (depth n)) &&
          validMsg n chal.1.2.1 chal.1.2.2) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_cases hj : chal.1.1 < totalEpochs (depth n)
        · right; cases hv : validMsg n chal.1.2.1 chal.1.2.2 <;> simp_all
        · left; exact hj
      simp only [hcond1', hcond1, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
        PMF.pure_map, ProbComp.eval_pure, ite_self]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [KePKE.eval_fsCPATrial]
    simp only [fosamKePKE_keyGen, fosamKePKE_encrypt, eval_fosamKeyGen, PMF.bind_bind,
      PMF.bind_map, Function.comp_def]
    have hinner : ∀ keys : List Bool × List Bool,
        (keys ∈ (ProbComp.eval (H.keyGen n)).support) →
        ((ProbComp.eval (H.skGen n keys.2 [])).bind fun rootKey =>
          (ProbComp.eval (A.chooseChallenge n keys.1)).bind fun chal =>
            if chal.1.1 < totalEpochs (depth n) ∧ validMsg n chal.1.2.1 chal.1.2.2 = true then
              (ProbComp.eval (fosamEncrypt H E depth n chal.1.1 keys.1
                (if b then chal.1.2.2 else chal.1.2.1))).bind fun c =>
                (ProbComp.eval (A.chooseBreakin n chal.2 c)).bind fun brk =>
                  if chal.1.1 < brk.1 ∧ brk.1 < totalEpochs (depth n) then
                    (ProbComp.eval ((fosamKePKE H E depth).updateIter n brk.1
                      (encKeyStack [rootKey]))).bind fun skᵢ =>
                      ProbComp.eval (A.guess n brk.2 skᵢ)
                  else PMF.pure false
            else PMF.pure false) =
        (ProbComp.eval (A.chooseChallenge n keys.1)).bind fun chal =>
          if chal.1.1 < totalEpochs (depth n) ∧ validMsg n chal.1.2.1 chal.1.2.2 = true then
            (ProbComp.eval (fosamEncrypt H E depth n chal.1.1 keys.1
              (if b then chal.1.2.2 else chal.1.2.1))).bind fun c =>
              (ProbComp.eval (A.chooseBreakin n chal.2 c)).bind fun brk =>
                if chal.1.1 < brk.1 ∧ brk.1 < totalEpochs (depth n) then
                  (ProbComp.eval (skGenStack H n keys.2 (stackIds (depth n) brk.1))).bind
                    fun stack => ProbComp.eval (A.guess n brk.2 (encKeyStack stack))
                else PMF.pure false
          else PMF.pure false := by
      intro ⟨pk, msk⟩ hkg
      rw [PMF.bind_comm]
      refine pmf_bind_congr_support _ _ _ fun chal _ => ?_
      by_cases hcond1 : chal.1.1 < totalEpochs (depth n) ∧
          validMsg n chal.1.2.1 chal.1.2.2 = true
      · simp only [hcond1, and_self, ↓reduceIte]
        rw [PMF.bind_comm]
        refine pmf_bind_congr_support _ _ _ fun c _ => ?_
        rw [PMF.bind_comm]
        refine pmf_bind_congr_support _ _ _ fun brk _ => ?_
        by_cases hcond2 : chal.1.1 < brk.1 ∧ brk.1 < totalEpochs (depth n)
        · simp only [hcond2, and_self, ↓reduceIte]
          rw [← PMF.bind_bind]
          have hup := eval_fosamUpdateIter_eq_skGenStack (E := E) hDel hkg
            brk.1 (le_of_lt hcond2.2)
          rw [hup, PMF.bind_map]
          rfl
        · simp only [hcond2, ↓reduceIte, PMF.bind_const]
      · simp only [hcond1, ↓reduceIte, PMF.bind_const]
    refine pmf_bind_congr_support _ _ _ fun ⟨pk, msk⟩ hkg => ?_
    rw [hinner (pk, msk) hkg]
    simp only [fsCPAToINDHIDAdv, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      PMF.map_bind, PMF.bind_map, Function.comp_def]
    refine pmf_bind_congr_support _ _ _ fun chal _ => ?_
    by_cases hcond1 : chal.1.1 < totalEpochs (depth n) ∧
        validMsg n chal.1.2.1 chal.1.2.2 = true
    · rcases hcond1 with ⟨hjD, hvm⟩
      simp only [hjD, hvm, and_self, decide_true, Bool.and_self, ↓reduceIte, eval_fosamEncrypt,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_sample, indHIDOracle_enc_none, Bool.false_eq_true,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.bind_map, PMF.bind_bind,
        PMF.pure_map, PMF.pure_bind, Prod.map_apply, id_eq, Function.comp_def]
      refine pmf_bind_congr_support _ _ _ fun ⟨k, c⟩ hkc => ?_
      have hlen := (hencLim n pk msk hkg chal.1.1 hjD).1 (k, c) hkc
      rw [List.take_of_length_le hlen, unframe_encPair_bits, dropFrame_encPair_bits]
      refine pmf_bind_congr_support _ _ _ fun cDem _ => ?_
      refine pmf_bind_congr_support _ _ _ fun brk _ => ?_
      by_cases hcond2 : chal.1.1 < brk.1 ∧ brk.1 < totalEpochs (depth n)
      · rcases hcond2 with ⟨hji, hiD⟩
        simp only [hji, hiD, and_self, decide_true, Bool.and_self, ↓reduceIte,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.map_bind]
        rw [runWith_queryStackOracle_indHID false n pk msk (skLimit n) (stackIds (depth n) brk.1)
          (hskLim n pk msk hkg brk.1 hiD)]
        simp only [PMF.bind_map, Function.comp_def]
        have hadm : (PRHIDState.mk ((stackIds (depth n) brk.1).reverse ++ [])
            (some (epochId (depth n) chal.1.1))).admissible = true := by
          rw [PRHIDState.admissible_eq_true_iff]
          refine ⟨epochId (depth n) chal.1.1, rfl, fun q hq => ?_⟩
          simp only [List.append_nil, List.mem_reverse] at hq
          exact not_prefix_of_mem_stackIds hji hq
        simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind, hadm, ↓reduceIte,
          PMF.bind_pure]
      · have hcond2' : (decide (chal.1.1 < brk.1) &&
            decide (brk.1 < totalEpochs (depth n))) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
          exact not_and_or.mp hcond2
        have hadm0 : (PRHIDState.mk [] (some (epochId (depth n) chal.1.1))).admissible = true := by
          rw [PRHIDState.admissible_eq_true_iff]
          exact ⟨epochId (depth n) chal.1.1, rfl, fun _ hq => by cases hq⟩
        simp only [hcond2', hcond2, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
          PMF.pure_map, hadm0]
    · have hcond1' : (decide (chal.1.1 < totalEpochs (depth n)) &&
          validMsg n chal.1.2.1 chal.1.2.2) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_cases hj : chal.1.1 < totalEpochs (depth n)
        · right; cases hv : validMsg n chal.1.2.1 chal.1.2.2 <;> simp_all
        · left; exact hj
      simp only [hcond1', hcond1, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
        PMF.pure_map, ite_self]

/-! ### One-Time DEM Reduction Adversary -/

private def packDEMState (flag : Bool) (j : ℕ) (msk st₁ cHibe : List Bool) : List Bool :=
  encPair encBits (encPair encNat (encPair encBits (encPair encBits encBits)))
    (if flag then [true] else [], j, msk, st₁, cHibe)

private theorem unpack_packDEMState (flag : Bool) (j : ℕ) (msk st₁ cHibe : List Bool) :
    (unframe (packDEMState flag j msk st₁ cHibe) == [true]) = flag ∧
    ofBits (unframe (dropFrame (packDEMState flag j msk st₁ cHibe))) = j ∧
    unframe (dropFrame (dropFrame (packDEMState flag j msk st₁ cHibe))) = msk ∧
    unframe (dropFrame (dropFrame (dropFrame (packDEMState flag j msk st₁ cHibe)))) = st₁ ∧
    dropFrame (dropFrame (dropFrame (dropFrame (packDEMState flag j msk st₁ cHibe)))) = cHibe := by
  simp only [packDEMState, encPair_apply, encBits_apply, unframe_frame_append,
    dropFrame_frame_append, ofBits_encNat, and_self, and_true]
  cases flag <;> decide

/-- PPT one-time DEM adversary reducing the random-key hybrid `fsCPARandKeyHybrid` to
`E.IsOneTimeINDCPA`: in `choose`, simulates HIBE key generation, Phase 1 `A.chooseChallenge`, and
HIBE encapsulation `cHibe`, storing `(j, msk, st₁, cHibe)` in the state while forwarding
`(m₀, m₁)` to the DEM challenger; in `guess`, invokes Phase 2 `A.chooseBreakin`, derives `skᵢ`,
and finishes with `A.guess`. -/
def fsCPAToDEMAdv (H : HIBE) (depth : ℕ → ℕ)
    (validMsg : ℕ → List Bool → List Bool → Bool)
    (A : FSCPAAdversary) : SymCipher.OneTimeAdversary where
  choose n := do
    let keys ← H.keyGen n
    let chal ← A.chooseChallenge n keys.1
    let j := chal.1.1
    let m₀ := chal.1.2.1
    let m₁ := chal.1.2.2
    if decide (j < totalEpochs (depth n)) && validMsg n m₀ m₁ then
      let kc ← H.enc n keys.1 (epochId (depth n) j)
      return ((m₀, m₁), packDEMState true j keys.2 chal.2 kc.2)
    else
      return ((m₀, m₁), packDEMState false 0 [] [] [])
  guess n st' cDem :=
    if unframe st' == [true] then do
      let j := ofBits (unframe (dropFrame st'))
      let msk := unframe (dropFrame (dropFrame st'))
      let st₁ := unframe (dropFrame (dropFrame (dropFrame st')))
      let cHibe := dropFrame (dropFrame (dropFrame (dropFrame st')))
      let brk ← A.chooseBreakin n st₁ (encPair encBits encBits (cHibe, cDem))
      let i := brk.1
      if decide (j < i) && decide (i < totalEpochs (depth n)) then
        let skᵢ ← encKeyStack <$> skGenStack H n msk
          (if i < totalEpochs (depth n) then stackIds (depth n) i else [])
        A.guess n brk.2 skᵢ
      else
        return false
    else
      return false

private theorem isPPT_fsCPAToDEMAdv {H : HIBE} (hH : H.IsPPT)
    {depth : ℕ → ℕ} (hDepth : ComputableInPolyTime depth encUnary encUnary)
    {validMsg : ℕ → List Bool → List Bool → Bool}
    (hvalid : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => validMsg p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encBits)) encBool)
    {A : FSCPAAdversary} (hA : A.IsPPT) :
    (fsCPAToDEMAdv H depth validMsg A).IsPPT := by
  constructor
  · let e1 := encPair encUnary (encPair encBits encBits)
    let e2 := encPair e1 encFSCPAChallengeOut
    have hkg : IsPPTOn encUnary (encPair encBits encBits) H.keyGen := hH.keyGen
    have hchPrep : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool => (p.1, p.2.1)) e1 (encPair encUnary encBits) := by
      polytime
    have hch : IsPPTOn e1 encFSCPAChallengeOut (fun p => A.chooseChallenge p.1 p.2.1) :=
      hA.chooseChallenge.preprocess hchPrep
    have hcond : ComputableInPolyTime
        (fun p : (ℕ × (List Bool × List Bool)) ×
            ((ℕ × (List Bool × List Bool)) × List Bool) =>
          decide (p.2.1.1 < totalEpochs (depth p.1.1)) &&
            validMsg p.1.1 p.2.1.2.1 p.2.1.2.2)
        e2 encBool := by
      have hj : ComputableInPolyTime
          (fun p : (ℕ × (List Bool × List Bool)) ×
              ((ℕ × (List Bool × List Bool)) × List Bool) => p.2.1.1) e2 encNat := by polytime
      have hn : ComputableInPolyTime
          (fun p : (ℕ × (List Bool × List Bool)) ×
              ((ℕ × (List Bool × List Bool)) × List Bool) => p.1.1) e2 encUnary := by polytime
      have htot := computableInPolyTime_totalEpochs.comp (hDepth.comp hn)
      have hvmArg : ComputableInPolyTime
          (fun p : (ℕ × (List Bool × List Bool)) ×
              ((ℕ × (List Bool × List Bool)) × List Bool) =>
            (p.1.1, (p.2.1.2.1, p.2.1.2.2)))
          e2 (encPair encUnary (encPair encBits encBits)) := by polytime
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.binary_lt' hj htot) (hvalid.comp hvmArg)
    have hYes : IsPPTOn e2 (encPair (encPair encBits encBits) encBits)
        (fun p => do
          let kc ← H.enc p.1.1 p.1.2.1 (epochId (depth p.1.1) p.2.1.1)
          return ((p.2.1.2.1, p.2.1.2.2),
            packDEMState true p.2.1.1 p.1.2.2 p.2.2 kc.2)) := by
      have hnj : ComputableInPolyTime
          (fun p : (ℕ × (List Bool × List Bool)) ×
              ((ℕ × (List Bool × List Bool)) × List Bool) => (p.1.1, p.2.1.1))
          e2 (encPair encUnary encNat) := by polytime
      have hid := (computableInPolyTime_fastEpochId hDepth).comp hnj
      have hn : ComputableInPolyTime
          (fun p : (ℕ × (List Bool × List Bool)) ×
              ((ℕ × (List Bool × List Bool)) × List Bool) => p.1.1) e2 encUnary := by polytime
      have hpk : ComputableInPolyTime
          (fun p : (ℕ × (List Bool × List Bool)) ×
              ((ℕ × (List Bool × List Bool)) × List Bool) => p.1.2.1) e2 encBits := by polytime
      have henc : IsPPTOn e2 (encPair encBits encBits)
          (fun p => H.enc p.1.1 p.1.2.1 (epochId (depth p.1.1) p.2.1.1)) :=
        hH.enc.preprocess (hn.prod (hpk.prod hid))
      let e3 := encPair e2 (encPair encBits encBits)
      have hpost : ComputableInPolyTime
          (fun q : ((ℕ × (List Bool × List Bool)) ×
              ((ℕ × (List Bool × List Bool)) × List Bool)) × (List Bool × List Bool) =>
            ((q.1.2.1.2.1, q.1.2.1.2.2),
              packDEMState true q.1.2.1.1 q.1.1.2.2 q.1.2.2 q.2.2))
          e3 (encPair (encPair encBits encBits) encBits) := by
        have hmsg : ComputableInPolyTime
            (fun q : ((ℕ × (List Bool × List Bool)) ×
                ((ℕ × (List Bool × List Bool)) × List Bool)) × (List Bool × List Bool) =>
              (q.1.2.1.2.1, q.1.2.1.2.2)) e3 (encPair encBits encBits) := by polytime
        have hstTuple : ComputableInPolyTime
            (fun q : ((ℕ × (List Bool × List Bool)) ×
                ((ℕ × (List Bool × List Bool)) × List Bool)) × (List Bool × List Bool) =>
              ([true], (q.1.2.1.1, (q.1.1.2.2, (q.1.2.2, q.2.2)))))
            e3 (encPair encBits (encPair encNat (encPair encBits (encPair encBits encBits)))) := by
          polytime
        exact hmsg.prod hstTuple.encoding_comp
      exact (henc.keep_input.map hpost).congr fun p => by
        simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
          PMF.bind_bind, PMF.pure_bind, Function.comp_def, packDEMState]
    have hNo : IsPPTOn e2 (encPair (encPair encBits encBits) encBits)
        (fun p => pure ((p.2.1.2.1, p.2.1.2.2), packDEMState false 0 [] [] [])) := by
      have hm : ComputableInPolyTime
          (fun p : (ℕ × (List Bool × List Bool)) ×
              ((ℕ × (List Bool × List Bool)) × List Bool) =>
            (p.2.1.2.1, p.2.1.2.2)) e2 (encPair encBits encBits) := by polytime
      exact (hm.prod (ComputableInPolyTime.const (packDEMState false 0 [] [] []))).isPPTOn
    exact hkg.bind_with (hch.bind_with (IsPPTOn.cond hcond hYes hNo))
  · let eG := encPair encUnary (encPair encBits encBits)
    let eG1 := encPair eG encFSCPABreakinOut
    let eG2 := encPair eG1 encBits
    have hflag : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool => unframe p.2.1 == [true]) eG encBool := by
      polytime
    have hYes : IsPPTOn eG encBool
        (fun p => do
          let brk ← A.chooseBreakin p.1 (unframe (dropFrame (dropFrame (dropFrame p.2.1))))
            (encPair encBits encBits
              (dropFrame (dropFrame (dropFrame (dropFrame p.2.1))), p.2.2))
          if decide (ofBits (unframe (dropFrame p.2.1)) < brk.1) &&
              decide (brk.1 < totalEpochs (depth p.1)) then
            let skᵢ ← encKeyStack <$> skGenStack H p.1 (unframe (dropFrame (dropFrame p.2.1)))
              (if brk.1 < totalEpochs (depth p.1) then stackIds (depth p.1) brk.1 else [])
            A.guess p.1 brk.2 skᵢ
          else
            return false) := by
      have hBrk : IsPPTOn eG encFSCPABreakinOut
          (fun p => A.chooseBreakin p.1 (unframe (dropFrame (dropFrame (dropFrame p.2.1))))
            (encPair encBits encBits
              (dropFrame (dropFrame (dropFrame (dropFrame p.2.1))), p.2.2))) := by
        have hn : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.1)
            eG encUnary := by polytime
        have hst1 : ComputableInPolyTime
            (fun p : ℕ × List Bool × List Bool =>
              unframe (dropFrame (dropFrame (dropFrame p.2.1)))) eG encBits := by polytime
        have hc : ComputableInPolyTime
            (fun p : ℕ × List Bool × List Bool =>
              encPair encBits encBits
                (dropFrame (dropFrame (dropFrame (dropFrame p.2.1))), p.2.2)) eG encBits :=
          (by polytime : ComputableInPolyTime
            (fun p : ℕ × List Bool × List Bool =>
              (dropFrame (dropFrame (dropFrame (dropFrame p.2.1))), p.2.2))
            eG (encPair encBits encBits)).encoding_comp
        exact hA.chooseBreakin.preprocess (hn.prod (hst1.prod hc))
      have hCond2 : ComputableInPolyTime
          (fun p : (ℕ × List Bool × List Bool) × (ℕ × List Bool) =>
            decide (ofBits (unframe (dropFrame p.1.2.1)) < p.2.1) &&
              decide (p.2.1 < totalEpochs (depth p.1.1)))
          eG1 encBool := by
        have hjBits : ComputableInPolyTime
            (fun p : (ℕ × List Bool × List Bool) × (ℕ × List Bool) =>
              unframe (dropFrame p.1.2.1)) eG1 encBits := by polytime
        have hjNat : ComputableInPolyTime
            (fun p : (ℕ × List Bool × List Bool) × (ℕ × List Bool) =>
              ofBits (unframe (dropFrame p.1.2.1))) eG1 encNat :=
          ComputableInPolyTime.bitsToNat.comp hjBits
        have hi : ComputableInPolyTime
            (fun p : (ℕ × List Bool × List Bool) × (ℕ × List Bool) => p.2.1)
            eG1 encNat := by polytime
        have hn : ComputableInPolyTime
            (fun p : (ℕ × List Bool × List Bool) × (ℕ × List Bool) => p.1.1)
            eG1 encUnary := by polytime
        have htot := computableInPolyTime_totalEpochs.comp (hDepth.comp hn)
        exact ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.binary_lt' hjNat hi)
          (ComputableInPolyTime.binary_lt' hi htot)
      have hSk : IsPPTOn eG1 encBits
          (fun p => encKeyStack <$> skGenStack H p.1.1 (unframe (dropFrame (dropFrame p.1.2.1)))
            (if p.2.1 < totalEpochs (depth p.1.1) then stackIds (depth p.1.1) p.2.1 else [])) := by
        have hn : ComputableInPolyTime
            (fun p : (ℕ × List Bool × List Bool) × (ℕ × List Bool) => p.1.1)
            eG1 encUnary := by polytime
        have hmsk : ComputableInPolyTime
            (fun p : (ℕ × List Bool × List Bool) × (ℕ × List Bool) =>
              unframe (dropFrame (dropFrame p.1.2.1))) eG1 encBits := by polytime
        have hni : ComputableInPolyTime
            (fun p : (ℕ × List Bool × List Bool) × (ℕ × List Bool) => (p.1.1, p.2.1))
            eG1 (encPair encUnary encNat) := by polytime
        have hids := (computableInPolyTime_fastStackIds hDepth).comp hni
        exact (isPPTOn_skGenStack_list hH).preprocess (hn.prod (hmsk.prod hids))
      have hGuess : IsPPTOn eG2 encBool
          (fun p => A.guess p.1.1.1 p.1.2.2 p.2) := by
        have hprep : ComputableInPolyTime
            (fun p : ((ℕ × List Bool × List Bool) × (ℕ × List Bool)) × List Bool =>
              (p.1.1.1, (p.1.2.2, p.2)))
            eG2 encFSCPAGuessInput := by polytime
        exact hA.guess.preprocess hprep
      have hNo2 : IsPPTOn eG1 encBool (fun _ => pure false) :=
        (ComputableInPolyTime.const false).isPPTOn
      exact hBrk.bind_with (IsPPTOn.cond hCond2 (hSk.bind_with hGuess) hNo2)
    have hNo1 : IsPPTOn eG encBool (fun _ => pure false) :=
      (ComputableInPolyTime.const false).isPPTOn
    exact IsPPTOn.cond hflag hYes hNo1

private theorem eval_oneTimeGame_fsCPAToDEMAdv (H : HIBE) (E : SymCipher) (depth : ℕ → ℕ)
    (validMsg : ℕ → List Bool → List Bool → Bool) (A : FSCPAAdversary) (b : Bool) (n : ℕ) :
    ProbComp.eval (E.oneTimeGame (fun m => Prod.fst <$> H.sampleKC m) validMsg
      (fsCPAToDEMAdv H depth validMsg A) b n) =
    ProbComp.eval (fsCPARandKeyHybrid H E depth validMsg A b n) := by
  rw [SymCipher.eval_oneTimeGame]
  simp only [fsCPAToDEMAdv, fsCPARandKeyHybrid, ProbComp.eval_bind, PMF.bind_bind]
  refine pmf_bind_congr_support _ _ _ fun ⟨pk, msk⟩ _ => ?_
  refine pmf_bind_congr_support _ _ _ fun chal _ => ?_
  by_cases hcond1 : chal.1.1 < totalEpochs (depth n) ∧
      validMsg n chal.1.2.1 chal.1.2.2 = true
  · rcases hcond1 with ⟨hjD, hvm⟩
    simp only [hjD, hvm, and_self, decide_true, Bool.and_self, ↓reduceIte, ProbComp.eval_bind,
      ProbComp.eval_pure, ProbComp.eval_map, PMF.bind_bind, PMF.bind_map, Function.comp_def,
      PMF.pure_bind]
    refine pmf_bind_congr_support _ _ _ fun ⟨k, cHibe⟩ _ => ?_
    refine pmf_bind_congr_support _ _ _ fun kRand _ => ?_
    refine pmf_bind_congr_support _ _ _ fun cDem _ => ?_
    obtain ⟨h1, h2, h3, h4, h5⟩ :=
      unpack_packDEMState true chal.1.1 msk chal.2 cHibe
    simp only [h1, h2, h3, h4, h5, ↓reduceIte, ProbComp.eval_bind]
    refine pmf_bind_congr_support _ _ _ fun brk _ => ?_
    by_cases hcond2 : chal.1.1 < brk.1 ∧ brk.1 < totalEpochs (depth n)
    · rcases hcond2 with ⟨hji, hiD⟩
      simp only [hji, hiD, and_self, decide_true, Bool.and_self, ↓reduceIte, ProbComp.eval_bind,
        ProbComp.eval_map, PMF.bind_map, Function.comp_def]
    · have hcond2' : (decide (chal.1.1 < brk.1) &&
          decide (brk.1 < totalEpochs (depth n))) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        exact not_and_or.mp hcond2
      simp only [hcond2', hcond2, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]
  · have hcond1' : (decide (chal.1.1 < totalEpochs (depth n)) &&
        validMsg n chal.1.2.1 chal.1.2.2) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases hj : chal.1.1 < totalEpochs (depth n)
      · right; cases hv : validMsg n chal.1.2.1 chal.1.2.2 <;> simp_all
      · left; exact hj
    simp only [hcond1', hcond1, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
    by_cases hvm : validMsg n chal.1.2.1 chal.1.2.2 = true
    · obtain ⟨h1, _, _, _, _⟩ := unpack_packDEMState false 0 [] [] []
      simp only [hvm, ↓reduceIte, h1, Bool.false_eq_true, ProbComp.eval_pure, PMF.bind_const]
    · simp only [hvm, Bool.false_eq_true, ↓reduceIte]

/-! ### Main Semantic Security Theorems (Section 6.1, `main.tex:690–695`) -/

private theorem exists_depth_indHID_limits {H : HIBE} (hH : H.IsPPT) {depth : ℕ → ℕ}
    (hDepth : ComputableInPolyTime depth encUnary encUnary) :
    ∃ (skLimit encLimit : ℕ → ℕ),
      ComputableInPolyTime skLimit encUnary encUnary ∧
      ComputableInPolyTime encLimit encUnary encUnary ∧
      (∀ n pk msk, (pk, msk) ∈ (ProbComp.eval (H.keyGen n)).support →
        ∀ i < totalEpochs (depth n), ∀ eid ∈ stackIds (depth n) i,
          ∀ key ∈ (ProbComp.eval (H.skGen n msk eid)).support,
            (encPair encBits encBits key).length ≤ skLimit n) ∧
      (∀ n pk msk, (pk, msk) ∈ (ProbComp.eval (H.keyGen n)).support →
        ∀ j < totalEpochs (depth n),
          (∀ kc ∈ (ProbComp.eval (H.enc n pk (epochId (depth n) j))).support,
            (encPair encBits encBits kc).length ≤ encLimit n) ∧
          (∀ kc ∈ (ProbComp.eval (H.enc n pk (epochId (depth n) j))).support,
            ∀ kRand ∈ (ProbComp.eval (H.sampleKC n)).support,
              (encPair encBits encBits (kRand.1, kc.2)).length ≤ encLimit n)) := by
  obtain ⟨C, Edeg, hBound, hSampleBound⟩ := exists_uniform_oracle_reply_poly hH
  let skLimit : ℕ → ℕ := fun n => C * (n + depth n + 1) ^ Edeg
  let encLimit : ℕ → ℕ := fun n => 3 * (C * (n + depth n + 1) ^ Edeg) + 1
  have hskPoly : ComputableInPolyTime skLimit encUnary encUnary := by
    have hsum1 : ComputableInPolyTime (fun n : ℕ => n + depth n) encUnary encUnary :=
      ComputableInPolyTime.unary_add' ComputableInPolyTime.id' hDepth
    have hsum : ComputableInPolyTime (fun n : ℕ => n + depth n + 1) encUnary encUnary :=
      ComputableInPolyTime.unary_add' hsum1 (ComputableInPolyTime.const 1)
    have hpow : ComputableInPolyTime (fun n : ℕ => (n + depth n + 1) ^ Edeg) encUnary encUnary :=
      (ComputableInPolyTime.unary_pow Edeg).comp hsum
    exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const C) hpow
  have hencPoly : ComputableInPolyTime encLimit encUnary encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hskPoly)
      (ComputableInPolyTime.const 1)
  refine ⟨skLimit, encLimit, hskPoly, hencPoly, ?_, ?_⟩
  · intro n pk msk hkg i _ eid heid key hkey
    have heidLen : eid.length ≤ depth n := stackIds_length_mem_le (depth n) i eid heid
    have h1 := (hBound n pk msk hkg eid).1 key hkey
    have h2 : C * (n + eid.length + 1) ^ Edeg ≤ C * (n + depth n + 1) ^ Edeg :=
      Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) Edeg)
    exact h1.trans h2
  · intro n pk msk hkg j hj
    have heidLen : (epochId (depth n) j).length ≤ depth n := epochId_length_le hj
    have hmono : C * (n + (epochId (depth n) j).length + 1) ^ Edeg ≤
        C * (n + depth n + 1) ^ Edeg :=
      Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) Edeg)
    have hmono0 : C * (n + 1) ^ Edeg ≤ C * (n + depth n + 1) ^ Edeg :=
      Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) Edeg)
    refine ⟨?_, ?_⟩
    · intro kc hkc
      have h1 := ((hBound n pk msk hkg (epochId (depth n) j)).2.1 kc hkc).trans hmono
      dsimp only [encLimit]
      omega
    · intro kc hkc kRand hkRand
      have h1 := ((hBound n pk msk hkg (epochId (depth n) j)).2.1 kc hkc).trans hmono
      have h2 := (hSampleBound n kRand hkRand).trans hmono0
      have hlen : (encPair encBits encBits (kRand.1, kc.2)).length =
          2 * kRand.1.length + 1 + kc.2.length := by enc_len
      have hk1 : kRand.1.length ≤ (encPair encBits encBits kRand).length := by enc_len
      have hc2 : kc.2.length ≤ (encPair encBits encBits kc).length := by enc_len
      rw [hlen]
      dsimp only [encLimit]
      omega

/-- **Canetti's HIBE-to-`ke-PKE` Semantic Security (`main.tex:690–695`, Canetti et al. 2003,
Theorem 4)**: for any polynomial-time binary-tree depth schedule `depth : ℕ → ℕ`, if `H` is
delegation-invariant, PPT, and `IND-HID-CPA` secure, and the symmetric cipher `E` is PPT and
one-time IND-CPA secure under `Prod.fst <$> H.sampleKC`, then `fosamKePKE H E depth` is `fs-CPA`
secure over `totalEpochs (depth n) = 2 ^ (depth n + 1) - 1` epochs. -/
theorem fosamKePKE_isFSCPA_of_isINDHIDCPA {H : HIBE} {E : SymCipher} (depth : ℕ → ℕ)
    (hDepth : ComputableInPolyTime depth encUnary encUnary)
    {validMsg : ℕ → List Bool → List Bool → Bool}
    (hvalid : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => validMsg p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encBits)) encBool)
    (hH : H.IsPPT) (hDel : H.DelegationInvariant depth)
    (hIND : H.IsINDHIDCPA) (hE : E.IsPPT)
    (hDEM : E.IsOneTimeINDCPA (fun n => Prod.fst <$> H.sampleKC n) validMsg) :
    (fosamKePKE H E depth).IsFSCPA (fun n => totalEpochs (depth n)) validMsg := by
  rw [KePKE.isFSCPA_iff_indistinguishable]
  rw [HIBE.isINDHIDCPA_iff] at hIND
  rw [SymCipher.isOneTimeINDCPA_iff] at hDEM
  obtain ⟨skLimit, encLimit, hskPoly, hencPoly, hskLim, hencLim⟩ :=
    exists_depth_indHID_limits hH hDepth
  intro A hA
  let B₀ := fsCPAToINDHIDAdv E depth validMsg A false skLimit encLimit
  let B₁ := fsCPAToINDHIDAdv E depth validMsg A true skLimit encLimit
  let Bdem := fsCPAToDEMAdv H depth validMsg A
  have hB₀ : B₀.IsPPT := isPPT_fsCPAToINDHIDAdv hE hDepth hvalid hA false hskPoly hencPoly
  have hB₁ : B₁.IsPPT := isPPT_fsCPAToINDHIDAdv hE hDepth hvalid hA true hskPoly hencPoly
  have hBdem : Bdem.IsPPT := isPPT_fsCPAToDEMAdv hH hDepth hvalid hA
  have h1 : Negligible (fun n => Game.advantage
      (ProbComp.eval (indHIDCPAGame H B₀ false n))
      (ProbComp.eval (indHIDCPAGame H B₀ true n))) := hIND B₀ hB₀
  have h2 : Negligible (fun n => Game.advantage
      (ProbComp.eval (E.oneTimeGame (fun m => Prod.fst <$> H.sampleKC m) validMsg Bdem false n))
      (ProbComp.eval (E.oneTimeGame (fun m => Prod.fst <$> H.sampleKC m) validMsg Bdem true n))) :=
    hDEM Bdem hBdem
  have h3 : Negligible (fun n => Game.advantage
      (ProbComp.eval (indHIDCPAGame H B₁ false n))
      (ProbComp.eval (indHIDCPAGame H B₁ true n))) := hIND B₁ hB₁
  refine negligible_of_le ((h1.add h2).add h3) fun n => ?_
  have eq0f : ProbComp.eval (indHIDCPAGame H B₀ false n) =
      ProbComp.eval ((fosamKePKE H E depth).fsCPATrial
        (fun m => totalEpochs (depth m)) validMsg A false n) := by
    simpa [B₀] using eval_indHIDCPAGame_fsCPAToINDHIDAdv depth hDel validMsg A false false
      skLimit encLimit hskLim hencLim n
  have eq0t : ProbComp.eval (indHIDCPAGame H B₀ true n) =
      ProbComp.eval (fsCPARandKeyHybrid H E depth validMsg A false n) := by
    simpa [B₀] using eval_indHIDCPAGame_fsCPAToINDHIDAdv depth hDel validMsg A false true
      skLimit encLimit hskLim hencLim n
  have eq1f : ProbComp.eval (indHIDCPAGame H B₁ false n) =
      ProbComp.eval ((fosamKePKE H E depth).fsCPATrial
        (fun m => totalEpochs (depth m)) validMsg A true n) := by
    simpa [B₁] using eval_indHIDCPAGame_fsCPAToINDHIDAdv depth hDel validMsg A true false
      skLimit encLimit hskLim hencLim n
  have eq1t : ProbComp.eval (indHIDCPAGame H B₁ true n) =
      ProbComp.eval (fsCPARandKeyHybrid H E depth validMsg A true n) := by
    simpa [B₁] using eval_indHIDCPAGame_fsCPAToINDHIDAdv depth hDel validMsg A true true
      skLimit encLimit hskLim hencLim n
  have eqDf : ProbComp.eval (E.oneTimeGame (fun m => Prod.fst <$> H.sampleKC m) validMsg
      Bdem false n) = ProbComp.eval (fsCPARandKeyHybrid H E depth validMsg A false n) :=
    eval_oneTimeGame_fsCPAToDEMAdv H E depth validMsg A false n
  have eqDt : ProbComp.eval (E.oneTimeGame (fun m => Prod.fst <$> H.sampleKC m) validMsg
      Bdem true n) = ProbComp.eval (fsCPARandKeyHybrid H E depth validMsg A true n) :=
    eval_oneTimeGame_fsCPAToDEMAdv H E depth validMsg A true n
  dsimp only
  rw [← eq0f, ← eq1f]
  calc
    Game.advantage (ProbComp.eval (indHIDCPAGame H B₀ false n))
        (ProbComp.eval (indHIDCPAGame H B₁ false n))
      ≤ Game.advantage (ProbComp.eval (indHIDCPAGame H B₀ false n))
          (ProbComp.eval (indHIDCPAGame H B₀ true n)) +
        Game.advantage (ProbComp.eval (indHIDCPAGame H B₀ true n))
          (ProbComp.eval (indHIDCPAGame H B₁ false n)) :=
      Game.advantage_triangle _ _ _
    _ ≤ Game.advantage (ProbComp.eval (indHIDCPAGame H B₀ false n))
          (ProbComp.eval (indHIDCPAGame H B₀ true n)) +
        (Game.advantage (ProbComp.eval (indHIDCPAGame H B₀ true n))
          (ProbComp.eval (indHIDCPAGame H B₁ true n)) +
         Game.advantage (ProbComp.eval (indHIDCPAGame H B₁ true n))
          (ProbComp.eval (indHIDCPAGame H B₁ false n))) := by
      gcongr
      exact Game.advantage_triangle _ _ _
    _ = (Game.advantage (ProbComp.eval (indHIDCPAGame H B₀ false n))
          (ProbComp.eval (indHIDCPAGame H B₀ true n)) +
         Game.advantage
        (ProbComp.eval
          (E.oneTimeGame (fun m => Prod.fst <$> H.sampleKC m) validMsg Bdem false n))
        (ProbComp.eval
          (E.oneTimeGame (fun m => Prod.fst <$> H.sampleKC m) validMsg Bdem true n))) +
        Game.advantage (ProbComp.eval (indHIDCPAGame H B₁ false n))
          (ProbComp.eval (indHIDCPAGame H B₁ true n)) := by
      rw [eq0t, eq1t, eqDf, eqDt,
        Game.advantage_comm (ProbComp.eval (fsCPARandKeyHybrid H E depth validMsg A true n)),
        add_assoc]

/-- **Section 6.1 End-to-End Semantic Security of FoSAM (`main.tex:690–695`)**:
assuming the underlying HIBE is `PR-HID-CPA` secure (with product-space `sampleKC`),
delegation-invariant, and PPT, and the symmetric cipher `E` is PPT and one-time IND-CPA secure
under `sampleK`, the FoSAM key-evolving encryption scheme `fosamKePKE H E depth` is `fs-CPA`
secure for any polynomial-time depth schedule `depth : ℕ → ℕ` over
`totalEpochs (depth n) = 2 ^ (depth n + 1) - 1` epochs. -/
theorem fosamKePKE_isFSCPA {H : HIBE} {E : SymCipher}
    {sampleK sampleC : ℕ → ProbComp (List Bool)} (depth : ℕ → ℕ)
    (hDepth : ComputableInPolyTime depth encUnary encUnary)
    {validMsg : ℕ → List Bool → List Bool → Bool}
    (hvalid : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => validMsg p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encBits)) encBool)
    (hH : H.IsPPT) (hProd : HasProductSampleKC H sampleK sampleC)
    (hDel : H.DelegationInvariant depth)
    (hPR : H.IsPRHIDCPA) (hE : E.IsPPT)
    (hDEM : E.IsOneTimeINDCPA sampleK validMsg) :
    (fosamKePKE H E depth).IsFSCPA (fun n => totalEpochs (depth n)) validMsg := by
  have hIND : H.IsINDHIDCPA := isPRHIDCPA_imp_isINDHIDCPA hH hProd hPR
  have hDEM' : E.IsOneTimeINDCPA (fun n => Prod.fst <$> H.sampleKC n) validMsg := by
    rw [SymCipher.isOneTimeINDCPA_iff] at hDEM ⊢
    intro A hA
    have hEq : ∀ b n,
        ProbComp.eval (E.oneTimeGame (fun m => Prod.fst <$> H.sampleKC m) validMsg A b n) =
        ProbComp.eval (E.oneTimeGame sampleK validMsg A b n) := by
      intro b n
      simp only [SymCipher.eval_oneTimeGame, eval_map_fst_sampleKC hProd]
    simpa only [hEq] using hDEM A hA
  exact fosamKePKE_isFSCPA_of_isINDHIDCPA depth hDepth hvalid hH hDel hIND hE hDEM'

end Papers.arxiv_2603_12871
