module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Ben Daniel, "Constant-Probability
   Witness Isolation Implies $\mathrm{NP}\subseteq\mathrm{P/poly}$", arXiv:2609.29302,
   https://arxiv.org/abs/2609.29302. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29302.RegionalDomination

import CslibFrontier.Computability.Circuit.Boolean.CodeComposition
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Verification of Serialized Advice Testers (`Theorem 3.8` Infrastructure)

This module constructs the serialized advice representation `AdviceData`, total polynomial-time
decoder `adviceDataDecoder`, raw guarded-block and padded-gadget serializers, raw designated-region
enumerator, and the polynomial-time verifier `verifyRegionalAdvice` (`ComputableInPolyTime`) used in
the proof of the Regional Collapse Theorem (`Theorem 3.8`).
-/

public section

namespace Papers.arxiv_2609_29302

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime PaperLib
open scoped BigOperators

/-- Serialized advice bundle for a single source length `ℓ` in `Theorem 3.8`:
`(residualWords, isFallbackOnly, (L_pad, d_tag, thresh), pruningCode, seedWords,
  (familyPres, regionTagLists), testersList)`. -/
abbrev AdviceData :=
  List (List Bool) × Bool × (ℕ × ℕ × ℕ) × Complexity.CircuitCode × List (List Bool) ×
    (List (List (List Bool × Bool)) × List (List (List Bool))) ×
    List (List (List Bool × List Bool))

/-- Injective bitstring encoding for `AdviceData`. -/
def encAdviceData : AdviceData ↪ List Bool :=
  encPair (encList encBits)
    (encPair encBool
      (encPair (encPair encUnary (encPair encUnary encUnary))
        (encPair Boolean.encCode
          (encPair (encList encBits)
            (encPair
              (encPair (encList (encList (encPair encBits encBool)))
                (encList (encList encBits)))
              (encList (encList (encPair encBits encBits))))))))

/-- Exact bit-length decomposition of `encAdviceData d` in terms of its encoded components. -/
theorem length_encAdviceData_le (d : AdviceData) :
    (encAdviceData d).length ≤
      32 * ((encList encBits d.1).length +
        (encPair encUnary (encPair encUnary encUnary) d.2.2.1).length +
        (Boolean.encCode d.2.2.2.1).length +
        (encList encBits d.2.2.2.2.1).length +
        (encList (encList (encPair encBits encBool)) d.2.2.2.2.2.1.1).length +
        (encList (encList encBits) d.2.2.2.2.2.1.2).length +
        (encList (encList (encPair encBits encBits)) d.2.2.2.2.2.2).length + 16) := by
  dsimp only [encAdviceData]
  simp only [length_encPair, encBool_apply, List.length_singleton]
  omega

/-- Total polynomial-time decoder for `encAdviceData`. -/
def adviceDataDecoder : Decoder encAdviceData :=
  .pair (.list .bits)
    (.pair .bool
      (.pair (.pair .unary (.pair .unary .unary))
        (.pair codeDecoder
          (.pair (.list .bits)
            (.pair
              (.pair (.list (.list (.pair .bits .bool)))
                (.list (.list .bits)))
              (.list (.list (.pair .bits .bits))))))))

/-- Raw `CircuitCode` of `guardedBlockCircuit` built directly from `(d, R, ℓ, k)`, `(coeffBits,
rhs)`, and `memberWord`, agreeing identically with `(guardedBlockCircuit ...).code` when
`memberWord = encCircuitDesc E`. -/
def rawGuardedBlockCode (d R ℓ k : ℕ) (coeffBits : List Bool) (rhs : Bool)
    (memberWord : List Bool) : Complexity.CircuitCode :=
  let n := d + R * ℓ
  let decE := (rawCircuitDescDecoder.decode memberWord).1
  let arE := decE.1
  let codeE := decE.2
  let eqLeaves : List Complexity.CircuitCode :=
    ([(.const (!rhs), [])], [n]) ::
      ((List.range d).filter fun u => coeffBits.getD u false).map fun u => ([], [u])
  let eqCode := Circuit.balancedCode n xorOpCircuit.code ([(.const false, [])], [n]) eqLeaves
  let dummyLeaves : List Complexity.CircuitCode :=
    (List.range ℓ).map fun q =>
      Boolean.compCode n
        (Circuit.oneGate (σ := Boolean.signature) Boolean.Op.not id).code ([], [d + k * ℓ + q])
  let dummyCode := Circuit.balancedCode n andOpCircuit.code ([(.const true, [])], [n]) dummyLeaves
  let const2Code := Boolean.appendCodes n
    [([(.const false, [])], [n]), ([(.const true, [])], [n])]
  let idPlusConstCode := Boolean.appendCode n ([], List.range n) const2Code
  let wireSelCode : Complexity.CircuitCode :=
    ([], (List.range arE).map fun j => if j < ℓ then d + k * ℓ + j else n)
  let substCode := Boolean.compCode n wireSelCode idPlusConstCode
  let evalECode := Boolean.compCode n codeE substCode
  let tailLeaves : List Complexity.CircuitCode :=
    ((List.range ℓ).filter fun q => decide (arE ≤ q)).map fun q =>
      Boolean.compCode n
        (Circuit.oneGate (σ := Boolean.signature) Boolean.Op.not id).code ([], [d + k * ℓ + q])
  let tailCode := Circuit.balancedCode n andOpCircuit.code ([(.const true, [])], [n]) tailLeaves
  let and2 := andOpCircuit.code
  let or2 := (Circuit.oneGate (σ := Boolean.signature) Boolean.Op.or id).code
  let not1 := (Circuit.oneGate (σ := Boolean.signature) Boolean.Op.not id).code
  let normECode := Boolean.compCode n and2 (Boolean.appendCode n evalECode tailCode)
  let leftCode := Boolean.compCode n and2 (Boolean.appendCode n eqCode dummyCode)
  let notEqCode := Boolean.compCode n not1 eqCode
  let rightCode := Boolean.compCode n and2 (Boolean.appendCode n notEqCode normECode)
  Boolean.compCode n or2 (Boolean.appendCode n leftCode rightCode)

/-- `rawGuardedBlockCode` reproduces `(guardedBlockCircuit (ℓ := ℓ) k coeff rhs E).code`
exact. -/
theorem rawGuardedBlockCode_eq {d R ℓ : ℕ} (k : Fin R)
    (coeff : Fin d → Bool) (rhs : Bool) (E : CircuitDesc) :
    rawGuardedBlockCode d R ℓ k.val (List.ofFn coeff) rhs (encCircuitDesc E) =
      (guardedBlockCircuit (ℓ := ℓ) k coeff rhs E).code := by
  have hdec : (rawCircuitDescDecoder.decode (encCircuitDesc E)).1 = (E.arity, E.circuit.code) := by
    rw [decode_rawCircuitDescDecoder_encCircuitDesc]
  dsimp only [rawGuardedBlockCode]
  rw [hdec, code_guardedBlockCircuit (ℓ := ℓ)]
  dsimp only
  set n := d + R * ℓ
  have heq_code : (linearEqCircuit (n := n) (fun u : Fin d => ⟨u.val, by omega⟩) coeff rhs).code =
      Circuit.balancedCode n xorOpCircuit.code ([(.const false, [])], [n])
        (([(.const (!rhs), [])], [n]) ::
          ((List.range d).filter fun u => (List.ofFn coeff).getD u false).map
            fun u => ([], [u])) := by
    rw [code_linearEqCircuit]
    congr 2
    have hfr : List.range d = (List.finRange d).map Fin.val :=
      List.ext_getElem (by simp) fun i _ _ => by simp
    rw [hfr, List.filter_map, List.map_map]
    have hfilt_eq : coeff = ((fun u => (List.ofFn coeff).getD u false) ∘ Fin.val) := by
      funext u
      simp [List.getD_eq_getElem?_getD]
    rw [← hfilt_eq]
    rfl
  have hdummy_code : (balancedAnd1 n ((List.finRange ℓ).map fun q : Fin ℓ =>
      notCircuit1 (wireCircuit1 ⟨d + k.val * ℓ + q.val, blockWire_lt k q⟩))).code =
      Circuit.balancedCode n andOpCircuit.code ([(.const true, [])], [n])
        ((List.range ℓ).map fun q =>
          Boolean.compCode n
            (Circuit.oneGate (σ := Boolean.signature) Boolean.Op.not id).code
            ([], [d + k.val * ℓ + q])) := by
    rw [code_balancedAnd1, List.map_map]
    congr 1
    refine List.ext_getElem (by simp) fun q hq₁ _ => ?_
    simp only [List.length_map, List.length_finRange] at hq₁
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_range, Function.comp_apply]
    rw [code_notCircuit1, code_wireCircuit1]
    simp
  have hsubst_code : (E.circuit.comp (Boolean.substituteCircuit
      (fun j : Fin E.arity =>
        if h : j.val < ℓ then
          .inl (⟨d + k.val * ℓ + j.val, blockWire_lt k ⟨j.val, h⟩⟩ : Fin n)
        else .inr false))).code =
      Boolean.compCode n E.circuit.code
        (Boolean.compCode n
          ([], (List.range E.arity).map fun j => if j < ℓ then d + k.val * ℓ + j else n)
          (Boolean.appendCode n ([], List.range n)
            (Boolean.appendCodes n
              [([(.const false, [])], [n]), ([(.const true, [])], [n])]))) := by
    rw [← Boolean.compCode_code]
    congr 1
    dsimp only [Boolean.substituteCircuit]
    rw [← Boolean.compCode_code]
    congr 1
    · rw [Circuit.code_wiring_eq_map (g := fun j => if j < ℓ then d + k.val * ℓ + j else n)]
      intro j
      by_cases hj : j.val < ℓ <;> simp [hj]
    · rw [← Boolean.appendCode_code, Circuit.id, Circuit.code_wiring_id, ← Boolean.appendCodes_code]
      congr 1
  have htail_code : (balancedAnd1 n (((List.finRange ℓ).filter
      fun q : Fin ℓ => decide (E.arity ≤ q.val)).map fun q =>
        notCircuit1 (wireCircuit1 ⟨d + k.val * ℓ + q.val, blockWire_lt k q⟩))).code =
      Circuit.balancedCode n andOpCircuit.code ([(.const true, [])], [n])
        (((List.range ℓ).filter fun q => decide (E.arity ≤ q)).map fun q =>
          Boolean.compCode n
            (Circuit.oneGate (σ := Boolean.signature) Boolean.Op.not id).code
            ([], [d + k.val * ℓ + q])) := by
    rw [code_balancedAnd1, List.map_map]
    congr 1
    have hfr : List.range ℓ = (List.finRange ℓ).map Fin.val :=
      List.ext_getElem (by simp) fun i _ _ => by simp
    rw [hfr, List.filter_map, List.map_map]
    refine List.map_congr_left fun q _ => ?_
    simp only [Function.comp_apply]
    rw [code_notCircuit1, code_wireCircuit1]
  rw [code_orCircuit1, code_andCircuit1, code_andCircuit1, code_notCircuit1, code_andCircuit1,
    heq_code, hdummy_code, hsubst_code, htail_code]

/-- Raw padded tagged-gadget serializer matching
`encCircuitDesc ((taggedGadgetOfTuple F ℓ members).padTo L)`. -/
def rawPaddedGadgetWord (L d ℓ : ℕ)
    (familyPres : List (List (List Bool × Bool)))
    (memberWords : List (List Bool)) : List Bool :=
  let flatBlocks : List (ℕ × (List Bool × Bool)) :=
    familyPres.zipIdx.flatMap fun row => row.1.map fun eqPair => (row.2, eqPair)
  let R := flatBlocks.length
  let n := d + R * ℓ
  let blockCodes : List Complexity.CircuitCode :=
    flatBlocks.zipIdx.map fun item =>
      let i := item.1.1
      let coeffBits := item.1.2.1
      let rhs := item.1.2.2
      let k := item.2
      rawGuardedBlockCode d R ℓ k coeffBits rhs (memberWords.getD i [])
  let fullCode := Circuit.balancedCode n andOpCircuit.code ([(.const true, [])], [n]) blockCodes
  let baseWord := encPair (encPair encUnary Boolean.encCode) encBits ((n, fullCode), [])
  baseWord ++ List.replicate (L - baseWord.length) false

/-- `rawPaddedGadgetWord` reproduces
`encCircuitDesc ((taggedGadgetOfTuple F ℓ members).padTo L)`. -/
theorem rawPaddedGadgetWord_eq (F : RegionFamily) (ℓ L : ℕ)
    (members : Fin F.m → CircuitDesc) :
    let familyPres : List (List (List Bool × Bool)) :=
      (List.finRange F.m).map fun i =>
        (List.finRange (F.codim i)).map fun a =>
          (List.ofFn (fun u => decide (F.lam i a (Pi.single u 1) = 1)),
            decide (F.beta i a = 1))
    let memberWords : List (List Bool) :=
      (List.finRange F.m).map fun i => encCircuitDesc (members i)
    rawPaddedGadgetWord L F.d ℓ familyPres memberWords =
      encCircuitDesc ((taggedGadgetOfTuple F ℓ members).padTo L) := by
  intro familyPres memberWords
  dsimp only [rawPaddedGadgetWord]
  set flatBlocks : List (ℕ × (List Bool × Bool)) :=
    familyPres.zipIdx.flatMap fun row => row.1.map fun eqPair => (row.2, eqPair)
  have hflat_eq : flatBlocks = F.blocksList.map fun blk =>
      (blk.1.val,
        (List.ofFn (fun u => decide (F.lam blk.1 blk.2 (Pi.single u 1) = 1)),
          decide (F.beta blk.1 blk.2 = 1))) := by
    dsimp only [flatBlocks, familyPres]
    rw [F.blocksList_eq_flatMap]
    have hzip : ((List.finRange F.m).map fun i =>
        (List.finRange (F.codim i)).map fun a =>
          (List.ofFn (fun u => decide (F.lam i a (Pi.single u 1) = 1)),
            decide (F.beta i a = 1))).zipIdx =
        (List.finRange F.m).map fun i =>
          ((List.finRange (F.codim i)).map fun a =>
            (List.ofFn (fun u => decide (F.lam i a (Pi.single u 1) = 1)),
              decide (F.beta i a = 1)), i.val) := by
      refine List.ext_getElem (by simp) fun _ _ _ => by simp
    rw [hzip, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun i _ => ?_
    rw [List.map_map, List.map_map]
    rfl
  have hR_eq : flatBlocks.length = F.totalBlocks := by
    rw [hflat_eq, List.length_map, F.length_blocksList]
  have hcodes_eq : (flatBlocks.zipIdx.map fun item =>
      rawGuardedBlockCode F.d flatBlocks.length ℓ item.2 item.1.2.1 item.1.2.2
        (memberWords.getD item.1.1 [])) =
      ((List.finRange F.totalBlocks).map fun k =>
        let blk := F.blocksList[k.val]'(k.isLt.trans_eq F.length_blocksList.symm)
        (guardedBlockCircuit (d := F.d) (R := F.totalBlocks) (ℓ := ℓ) k
          (fun u => decide (F.lam blk.1 blk.2 (Pi.single u 1) = 1))
          (decide (F.beta blk.1 blk.2 = 1))
          (members blk.1)).code) := by
    rw [hR_eq]
    refine List.ext_getElem (by simp [hR_eq]) fun k _ hk₂ => ?_
    have hk_tot : k < F.totalBlocks := by simpa using hk₂
    have hfin_k : (List.finRange F.totalBlocks)[k]'(by simpa using hk_tot) = ⟨k, hk_tot⟩ := by
      ext; simp
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    rw [hfin_k]
    have hblk_len : k < F.blocksList.length := hk_tot.trans_eq F.length_blocksList.symm
    have hfk : flatBlocks[k]'(by omega) =
        ((F.blocksList[k]'hblk_len).1.val,
          (List.ofFn (fun u => decide (F.lam (F.blocksList[k]'hblk_len).1
              (F.blocksList[k]'hblk_len).2 (Pi.single u 1) = 1)),
            decide (F.beta (F.blocksList[k]'hblk_len).1 (F.blocksList[k]'hblk_len).2 = 1))) := by
      simp [hflat_eq]
    rw [hfk]
    dsimp only
    set blk := F.blocksList[k]'hblk_len
    have hm_getD : memberWords.getD blk.1.val [] = encCircuitDesc (members blk.1) := by
      dsimp only [memberWords]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [blk.1.isLt]),
        Option.getD_some]
      simp
    rw [hm_getD]
    exact rawGuardedBlockCode_eq (d := F.d) (R := F.totalBlocks) (ℓ := ℓ) ⟨k, hk_tot⟩ _ _ _
  rw [CircuitDesc.encCircuitDesc_padTo, hcodes_eq, hR_eq, ← code_taggedGadgetOfTuple]
  have hbase_eq : encPair (encPair encUnary Boolean.encCode) encBits
      ((F.d + F.totalBlocks * ℓ, (taggedGadgetOfTuple F ℓ members).circuit.code), []) =
      encCircuitDesc (taggedGadgetOfTuple F ℓ members) :=
    ((taggedGadgetOfTuple F ℓ members).encCircuitDesc_apply).symm
  rw [hbase_eq, (taggedGadgetOfTuple F ℓ members).length_encCircuitDesc]

/-- Compute the Boolean inner product `⨁_{u < d} (coeffBits[u] && tBits[u])` of two bit-lists. -/
def dotParityBits (d : ℕ) (coeffBits tBits : List Bool) : Bool :=
  (((List.range d).filter fun u => coeffBits.getD u false && tBits.getD u false).length % 2 == 1)

/-- `dotParityBits` agrees with evaluation of `lam : (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2`. -/
theorem dotParityBits_eq_f2 {d : ℕ} (lam : (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (t : BitString d) :
    dotParityBits d (List.ofFn fun u => decide (lam (Pi.single u 1) = 1)) (List.ofFn t) =
      decide (lam (BinaryAffine.bitVecAddEquivF2 d t) = 1) := by
  set tF2 := BinaryAffine.bitVecAddEquivF2 d t
  have ht_sum : ∑ u : Fin d, tF2 u • (Pi.single u 1 : Fin d → ZMod 2) = tF2 := by
    ext v; simp [Pi.single_apply]
  conv_rhs => rw [← ht_sum, map_sum]
  have hterm : ∀ u : Fin d, lam (tF2 u • Pi.single u 1) =
      if (decide (lam (Pi.single u 1) = 1) && t u) then (1 : ZMod 2) else 0 := by
    intro u
    rw [map_smul, smul_eq_mul]
    have ht_u : tF2 u = if t u then 1 else 0 := rfl
    rw [ht_u]
    generalize lam (Pi.single u 1) = z
    fin_cases z <;> cases t u <;> rfl
  simp_rw [hterm]
  rw [Finset.sum_boole]
  have hcard_eq : ((Finset.univ : Finset (Fin d)).filter
      fun u => (decide (lam (Pi.single u 1) = 1) && t u) = true).card =
      ((List.range d).filter fun u =>
        (List.ofFn fun u' => decide (lam (Pi.single u' 1) = 1)).getD u false &&
          (List.ofFn t).getD u false).length := by
    have hfr : List.range d = (List.finRange d).map Fin.val :=
      List.ext_getElem (by simp) fun i _ _ => by simp
    rw [hfr, List.filter_map, List.length_map, ← List.toFinset_card_of_nodup
      ((List.nodup_finRange d).filter _)]
    congr 1
    ext u
    simp [List.getD_eq_getElem?_getD]
  rw [hcard_eq]
  dsimp only [dotParityBits]
  set cnt := ((List.range d).filter fun u =>
    (List.ofFn fun u' => decide (lam (Pi.single u' 1) = 1)).getD u false &&
      (List.ofFn t).getD u false).length
  have hzmod : ((cnt : ZMod 2) = 1) ↔ cnt % 2 = 1 := by
    rw [← ZMod.val_natCast (n := 2) cnt]
    exact ⟨fun h => by rw [h]; rfl, fun h => by
      generalize (cnt : ZMod 2) = z at h ⊢
      fin_cases z
      · exact absurd h (by decide)
      · rfl⟩
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, hzmod]

/-- Enumerate the bit-list representations of `designatedRegion F j w` from `d`, `ℓ`, `j`,
`familyPres`, `regionTags`, and `Q_pairs`. -/
def rawDesignatedRegionWords (d ℓ j : ℕ)
    (familyPres : List (List (List Bool × Bool)))
    (regionTags : List (List Bool))
    (Q_pairs : List (List Bool × List Bool)) : List (List Bool) :=
  let flatBlocks : List (ℕ × (List Bool × Bool)) :=
    familyPres.zipIdx.flatMap fun row => row.1.map fun eqPair => (row.2, eqPair)
  regionTags.map fun tBits =>
    (tBits.take d) ++
      (flatBlocks.flatMap fun blk =>
        let i := blk.1
        let coeffBits := blk.2.1
        let rhs := blk.2.2
        if i == j then List.replicate ℓ false
        else
          let active := (dotParityBits d coeffBits tBits != rhs)
          if active then
            ((Q_pairs.getD i ([], [])).2 ++ List.replicate ℓ false).take ℓ
          else List.replicate ℓ false)

/-- `rawDesignatedRegionWords` enumerates the exact bit-lists of `designatedRegion F j w`. -/
theorem rawDesignatedRegionWords_eq (F : RegionFamily) (ℓ : ℕ) (j : Fin F.m)
    (members : Fin F.m → CircuitDesc) (w : Fin F.m → BitString ℓ) :
    let familyPres : List (List (List Bool × Bool)) :=
      (List.finRange F.m).map fun i =>
        (List.finRange (F.codim i)).map fun a =>
          (List.ofFn (fun u => decide (F.lam i a (Pi.single u 1) = 1)),
            decide (F.beta i a = 1))
    let regionTags : List (List Bool) :=
      (F.regionFinset j).toList.map fun tF2 =>
        List.ofFn ((BinaryAffine.bitVecAddEquivF2 F.d).symm tF2)
    let Q_pairs : List (List Bool × List Bool) :=
      (List.finRange F.m).map fun i => (encCircuitDesc (members i), List.ofFn (w i))
    rawDesignatedRegionWords F.d ℓ j.val familyPres regionTags Q_pairs =
      (F.regionFinset j).toList.map fun tF2 =>
        let t := (BinaryAffine.bitVecAddEquivF2 F.d).symm tF2
        List.ofFn (assembleGadgetPoint t (chiDesignated F j w t)) := by
  intro familyPres regionTags Q_pairs
  dsimp only [rawDesignatedRegionWords, regionTags]
  rw [List.map_map]
  refine List.map_congr_left fun tF2 _ => ?_
  simp only [Function.comp_apply]
  set t := (BinaryAffine.bitVecAddEquivF2 F.d).symm tF2
  have ht_f2 : BinaryAffine.bitVecAddEquivF2 F.d t = tF2 :=
    (BinaryAffine.bitVecAddEquivF2 F.d).apply_symm_apply tF2
  rw [List.take_of_length_le (by simp : (List.ofFn t).length ≤ F.d)]
  have hflat_eq : (familyPres.zipIdx.flatMap fun row => row.1.map fun eqPair => (row.2, eqPair)) =
      F.blocksList.map fun blk =>
        (blk.1.val,
          (List.ofFn (fun u => decide (F.lam blk.1 blk.2 (Pi.single u 1) = 1)),
            decide (F.beta blk.1 blk.2 = 1))) := by
    dsimp only [familyPres]
    rw [F.blocksList_eq_flatMap]
    have hzip : ((List.finRange F.m).map fun i =>
        (List.finRange (F.codim i)).map fun a =>
          (List.ofFn (fun u => decide (F.lam i a (Pi.single u 1) = 1)),
            decide (F.beta i a = 1))).zipIdx =
        (List.finRange F.m).map fun i =>
          ((List.finRange (F.codim i)).map fun a =>
            (List.ofFn (fun u => decide (F.lam i a (Pi.single u 1) = 1)),
              decide (F.beta i a = 1)), i.val) :=
      List.ext_getElem (by simp) fun _ _ _ => by simp
    rw [hzip, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun i _ => ?_
    rw [List.map_map, List.map_map]
    rfl
  rw [hflat_eq, List.flatMap_map, ofFn_assembleGadgetPoint]
  congr 1
  have hblk_list : F.blocksList = (List.finRange F.totalBlocks).map
      fun k => F.blocksList[k.val]'(k.isLt.trans_eq F.length_blocksList.symm) :=
    List.ext_getElem (by simp [F.length_blocksList]) fun k _ _ => by simp
  conv_lhs => rw [hblk_list, List.flatMap_map]
  let rowFn (r : Fin F.totalBlocks) : List Bool :=
    let blk := F.blocksList[r.val]'(r.isLt.trans_eq F.length_blocksList.symm)
    if blk.1.val == j.val then List.replicate ℓ false
    else
      if (dotParityBits F.d (List.ofFn fun u => decide (F.lam blk.1 blk.2 (Pi.single u 1) = 1))
          (List.ofFn t) != decide (F.beta blk.1 blk.2 = 1)) then
        ((Q_pairs.getD blk.1.val ([], [])).2 ++ List.replicate ℓ false).take ℓ
      else List.replicate ℓ false
  have hrow_len : ∀ r ∈ List.finRange F.totalBlocks, (rowFn r).length = ℓ := by
    intro r _
    dsimp only [rowFn]
    split_ifs <;> simp
  change (List.finRange F.totalBlocks).flatMap rowFn = _
  refine List.ext_getElem ?_ fun idx h₁ h₂ => ?_
  · rw [List.length_flatMap, List.length_ofFn]
    have hmap_len : ((List.finRange F.totalBlocks).map fun k => (rowFn k).length) =
        List.replicate F.totalBlocks ℓ :=
      List.ext_getElem (by simp) fun k _ _ => by
        rw [List.getElem_map, List.getElem_replicate]
        exact hrow_len _ (List.mem_finRange _)
    rw [hmap_len, List.sum_replicate, smul_eq_mul]
  · simp only [List.length_ofFn] at h₂
    have hℓ : 0 < ℓ := by
      rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
      · exact absurd h₂ (by simp)
      · exact hpos
    rw [List.getElem_ofFn]
    simp only [hℓ, ↓reduceDIte]
    set k : Fin F.totalBlocks := ⟨idx / ℓ, (Nat.div_lt_iff_lt_mul hℓ).mpr h₂⟩
    set q : Fin ℓ := ⟨idx % ℓ, Nat.mod_lt _ hℓ⟩
    have hget_row := BitString.getElem_listRow (width := ℓ) (row := k.val)
      (word := (List.finRange F.totalBlocks).flatMap rowFn ++ []) q.isLt
    have hrow_eq := BitString.listRow_flatMap_append rowFn (List.finRange F.totalBlocks)
      hrow_len [] k.val (by simp [k.isLt])
    rw [List.append_nil] at hget_row hrow_eq
    have hfin_k : (List.finRange F.totalBlocks)[k.val]'(by simp [k.isLt]) = k := by
      ext; simp
    rw [hfin_k] at hrow_eq
    have hdiv_mod : k.val * ℓ + q.val = idx := by
      dsimp only [k, q]
      have := Nat.div_add_mod idx ℓ
      linarith
    rw [hdiv_mod, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁,
      Option.getD_some] at hget_row
    have hrow_len_lt : q.val <
        (BitString.listRow ℓ k.val ((List.finRange F.totalBlocks).flatMap rowFn)).length := by
      rw [BitString.length_listRow]
      exact q.isLt
    have hto_getD : ((List.finRange F.totalBlocks).flatMap rowFn)[idx]'h₁ =
        (rowFn k).getD q.val false := by
      rw [← hget_row]
      symm
      rw [← hrow_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrow_len_lt,
        Option.getD_some]
    rw [hto_getD]
    dsimp only [rowFn]
    rw [chiDesignated_apply]
    set blk := F.blocksList[k.val]'(k.isLt.trans_eq F.length_blocksList.symm)
    have hrep_getD : (List.replicate ℓ false).getD q.val false = false := by
      have hq_rep : q.val < (List.replicate ℓ false).length := by
        rw [List.length_replicate]; exact q.isLt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq_rep, Option.getD_some,
        List.getElem_replicate]
    by_cases hij : blk.1 = j
    · have hij_b : (blk.1.val == j.val) = true := beq_iff_eq.mpr (congrArg Fin.val hij)
      rw [hij_b]
      simp only [↓reduceIte, hij]
      rw [hrep_getD]
      rfl
    · have hij_b : (blk.1.val == j.val) = false :=
        beq_eq_false_iff_ne.mpr fun hv => hij (Fin.ext hv)
      simp only [hij, hij_b, Bool.false_eq_true, ↓reduceIte]
      rw [dotParityBits_eq_f2, ht_f2]
      have hQ_getD : (Q_pairs.getD blk.1.val ([], [])).2 = List.ofFn (w blk.1) := by
        dsimp only [Q_pairs]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [blk.1.isLt]),
          Option.getD_some]
        simp
      by_cases hneq : F.lam blk.1 blk.2 tF2 = F.beta blk.1 blk.2
      · rw [hneq, bne_self_eq_false]
        simp only [Bool.false_eq_true, ↓reduceIte, sub_self, scaleWitness_zero]
        rw [hrep_getD]
        rfl
      · have hbne : (decide (F.lam blk.1 blk.2 tF2 = 1) != decide (F.beta blk.1 blk.2 = 1)) =
            true := by
          generalize F.lam blk.1 blk.2 tF2 = a at hneq ⊢
          generalize F.beta blk.1 blk.2 = b at hneq ⊢
          fin_cases a <;> fin_cases b <;> first | exact absurd rfl hneq | rfl
        have hdiff1 : F.lam blk.1 blk.2 tF2 - F.beta blk.1 blk.2 = 1 := by
          generalize F.lam blk.1 blk.2 tF2 = a at hneq ⊢
          generalize F.beta blk.1 blk.2 = b at hneq ⊢
          fin_cases a <;> fin_cases b <;> first | exact absurd rfl hneq | rfl
        simp only [hbne, ↓reduceIte, hQ_getD, hdiff1, scaleWitness_one]
        have hq_ofn : q.val < (List.ofFn (w blk.1)).length := by
          rw [List.length_ofFn]; exact q.isLt
        rw [List.take_left' (by simp : (List.ofFn (w blk.1)).length = ℓ),
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq_ofn,
          Option.getD_some, List.getElem_ofFn]

/-- Evaluate one serialized regional tester `X_pairs` on input word `y_word`. -/
def runRawTester (L_pad d_tag thresh : ℕ)
    (pruningCode : Complexity.CircuitCode)
    (seedWords : List (List Bool))
    (familyPres : List (List (List Bool × Bool)))
    (regionTagLists : List (List (List Bool)))
    (X_pairs : List (List Bool × List Bool))
    (y_word : List Bool) : Bool :=
  if (X_pairs.map Prod.fst).any (· == y_word) then true
  else
    let ℓ := y_word.length
    let y_rank := ofBits (y_word ++ [true])
    let before := X_pairs.filter fun p => decide (ofBits (p.1 ++ [true]) < y_rank)
    let after := X_pairs.filter fun p => decide (y_rank < ofBits (p.1 ++ [true]))
    let Q_pairs := before ++ [(y_word, List.replicate ℓ false)] ++ after
    let j := before.length
    let gadgetWord := rawPaddedGadgetWord L_pad d_tag ℓ familyPres (Q_pairs.map Prod.fst)
    let Rj_words := rawDesignatedRegionWords d_tag ℓ j familyPres
      (regionTagLists.getD j []) Q_pairs
    let isoCount := seedWords.countP fun seed =>
      let outWord := Complexity.evalCircuitOutputs pruningCode (gadgetWord ++ seed)
      let hitCount := Rj_words.countP fun zBits => evalRawDescAt outWord zBits
      decide (hitCount = 1)
    decide (isoCount < thresh)

/-- Short-circuit branch of `runRawTester` when `y_word` appears in `X_pairs`. -/
theorem runRawTester_of_any_eq_true (L_pad d_tag thresh : ℕ)
    (pruningCode : Complexity.CircuitCode)
    (seedWords : List (List Bool))
    (familyPres : List (List (List Bool × Bool)))
    (regionTagLists : List (List (List Bool)))
    (X_pairs : List (List Bool × List Bool))
    {y_word : List Bool} (h : (X_pairs.map Prod.fst).any (· == y_word) = true) :
    runRawTester L_pad d_tag thresh pruningCode seedWords familyPres regionTagLists X_pairs
      y_word = true := by
  simp only [runRawTester, h, ↓reduceIte]

/-- Regional-count branch of `runRawTester` when `y_word` does not appear in `X_pairs`. -/
theorem runRawTester_of_any_eq_false (L_pad d_tag thresh : ℕ)
    (pruningCode : Complexity.CircuitCode)
    (seedWords : List (List Bool))
    (familyPres : List (List (List Bool × Bool)))
    (regionTagLists : List (List (List Bool)))
    (X_pairs : List (List Bool × List Bool))
    {y_word : List Bool} (h : (X_pairs.map Prod.fst).any (· == y_word) = false) :
    runRawTester L_pad d_tag thresh pruningCode seedWords familyPres regionTagLists X_pairs
      y_word =
      let ℓ := y_word.length
      let y_rank := ofBits (y_word ++ [true])
      let before := X_pairs.filter fun p => decide (ofBits (p.1 ++ [true]) < y_rank)
      let after := X_pairs.filter fun p => decide (y_rank < ofBits (p.1 ++ [true]))
      let Q_pairs := before ++ [(y_word, List.replicate ℓ false)] ++ after
      let j := before.length
      let gadgetWord := rawPaddedGadgetWord L_pad d_tag ℓ familyPres (Q_pairs.map Prod.fst)
      let Rj_words := rawDesignatedRegionWords d_tag ℓ j familyPres
        (regionTagLists.getD j []) Q_pairs
      let isoCount := seedWords.countP fun seed =>
        let outWord := Complexity.evalCircuitOutputs pruningCode (gadgetWord ++ seed)
        let hitCount := Rj_words.countP fun zBits => evalRawDescAt outWord zBits
        decide (hitCount = 1)
      decide (isoCount < thresh) := by
  have hfalse : ((X_pairs.map Prod.fst).any (· == y_word)) = false := by
    simp [h]
  rw [runRawTester, hfalse]
  rfl

/-- Top-level polynomial-time verifier with advice `(advWord, y_word)` for `Theorem 3.8`. -/
def verifyRegionalAdvice (advWord y_word : List Bool) : Bool :=
  let adv := adviceDataDecoder.decode advWord
  let residualWords := adv.1
  let isFallbackOnly := adv.2.1
  if residualWords.any (· == y_word) then true
  else if isFallbackOnly then false
  else
    let L_pad := adv.2.2.1.1
    let d_tag := adv.2.2.1.2.1
    let thresh := adv.2.2.1.2.2
    let pruningCode := adv.2.2.2.1
    let seedWords := adv.2.2.2.2.1
    let familyPres := adv.2.2.2.2.2.1.1
    let regionTagLists := adv.2.2.2.2.2.1.2
    let testersList := adv.2.2.2.2.2.2
    testersList.any fun X_pairs =>
      runRawTester L_pad d_tag thresh pruningCode seedWords familyPres regionTagLists
        X_pairs y_word

/-- Evaluation of `verifyRegionalAdvice` on an encoded `data : AdviceData`. -/
theorem verifyRegionalAdvice_encAdviceData (data : AdviceData) (y_word : List Bool) :
    verifyRegionalAdvice (encAdviceData data) y_word =
      if data.1.any (· == y_word) then true
      else if data.2.1 then false
      else
        data.2.2.2.2.2.2.any fun X_pairs =>
          runRawTester data.2.2.1.1 data.2.2.1.2.1 data.2.2.1.2.2 data.2.2.2.1 data.2.2.2.2.1
            data.2.2.2.2.2.1.1 data.2.2.2.2.2.1.2 X_pairs y_word := by
  dsimp only [verifyRegionalAdvice]
  rw [adviceDataDecoder.decode_enc]

private abbrev RawGBIn := (ℕ × ℕ × ℕ × ℕ) × (List Bool × Bool × List Bool)

private def encRawGBIn : RawGBIn ↪ List Bool :=
  encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
    (encPair encBits (encPair encBool encBits))

private theorem computableInPolyTime_rawGuardedBlockCode :
    ComputableInPolyTime
      (fun a : RawGBIn =>
        rawGuardedBlockCode a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 a.2.1 a.2.2.1 a.2.2.2)
      encRawGBIn Boolean.encCode := by
  have hd_u : ComputableInPolyTime (fun a : RawGBIn => a.1.1) encRawGBIn encUnary := by
    dsimp only [encRawGBIn]; fun_prop
  have hR_u : ComputableInPolyTime (fun a : RawGBIn => a.1.2.1) encRawGBIn encUnary := by
    dsimp only [encRawGBIn]; fun_prop
  have hℓ_u : ComputableInPolyTime (fun a : RawGBIn => a.1.2.2.1) encRawGBIn encUnary := by
    dsimp only [encRawGBIn]; fun_prop
  have hk_u : ComputableInPolyTime (fun a : RawGBIn => a.1.2.2.2) encRawGBIn encUnary := by
    dsimp only [encRawGBIn]; fun_prop
  have hn_u : ComputableInPolyTime
      (fun a : RawGBIn => a.1.1 + a.1.2.1 * a.1.2.2.1) encRawGBIn encUnary :=
    unary_add' hd_u (unary_mul' hR_u hℓ_u)
  have hn_b : ComputableInPolyTime
      (fun a : RawGBIn => a.1.1 + a.1.2.1 * a.1.2.2.1) encRawGBIn encNat :=
    unary_to_binary.comp hn_u
  have hcoeff : ComputableInPolyTime (fun a : RawGBIn => a.2.1) encRawGBIn encBits := by
    dsimp only [encRawGBIn]; fun_prop
  have hrhs : ComputableInPolyTime (fun a : RawGBIn => a.2.2.1) encRawGBIn encBool := by
    dsimp only [encRawGBIn]; fun_prop
  have hmemw : ComputableInPolyTime (fun a : RawGBIn => a.2.2.2) encRawGBIn encBits := by
    dsimp only [encRawGBIn]; fun_prop
  have hdecE := (rawCircuitDescDecoder.computableInPolyTime.comp hmemw).fst'
  have harE_u := hdecE.fst'
  have hcodeE := hdecE.snd'
  have heq_head : ComputableInPolyTime
      (fun a : RawGBIn =>
        (([(.const (!a.2.2.1), [])] : List (Boolean.Op × List ℕ)),
          [a.1.1 + a.1.2.1 * a.1.2.2.1]))
      encRawGBIn Boolean.encCode := by
    have hgate_op : ComputableInPolyTime
        (fun a : RawGBIn => (Boolean.Op.const (!a.2.2.1), ([] : List ℕ)))
        encRawGBIn Boolean.encGate :=
      ((of_finite Boolean.Op.const).comp (bool_not.comp hrhs)).prod (const [])
    exact (hgate_op.cons' (const [])).prod (hn_b.cons' (const []))
  have heq_filt : ComputableInPolyTime
      (fun a : RawGBIn => (List.range a.1.1).filter fun u => a.2.1.getD u false)
      encRawGBIn (encList encUnary) :=
    filterWithInput (range.comp hd_u)
      (bitsGetDWithInput (hcoeff.comp (fst _ _)) (snd _ _) false)
  have heq_tail : ComputableInPolyTime
      (fun a : RawGBIn =>
        ((List.range a.1.1).filter fun u => a.2.1.getD u false).map
          fun u => (([] : List (Boolean.Op × List ℕ)), [u]))
      encRawGBIn (encList Boolean.encCode) :=
    mapWithInput heq_filt
      ((const []).prod ((unary_to_binary.comp (snd _ _)).cons' (const [])))
  have heq_unit : ComputableInPolyTime
      (fun a : RawGBIn =>
        (([(Boolean.Op.const false, ([] : List ℕ))] : List (Boolean.Op × List ℕ)),
          [a.1.1 + a.1.2.1 * a.1.2.2.1]))
      encRawGBIn Boolean.encCode :=
    (const [(Boolean.Op.const false, ([] : List ℕ))]).prod (hn_b.cons' (const []))
  have heqCode : ComputableInPolyTime
      (fun a : RawGBIn =>
        let n := a.1.1 + a.1.2.1 * a.1.2.2.1
        Circuit.balancedCode n xorOpCircuit.code ([(.const false, [])], [n])
          (([(.const (!a.2.2.1), [])], [n]) ::
            ((List.range a.1.1).filter fun u => a.2.1.getD u false).map fun u => ([], [u])))
      encRawGBIn Boolean.encCode :=
    Circuit.computableInPolyTime_balancedCode hn_b (const xorOpCircuit.code) heq_unit
      (heq_head.cons' heq_tail)
  have htrue_unit : ComputableInPolyTime
      (fun a : RawGBIn =>
        (([(Boolean.Op.const true, ([] : List ℕ))] : List (Boolean.Op × List ℕ)),
          [a.1.1 + a.1.2.1 * a.1.2.2.1]))
      encRawGBIn Boolean.encCode :=
    (const [(Boolean.Op.const true, ([] : List ℕ))]).prod (hn_b.cons' (const []))
  have hwire_idx_pair : ComputableInPolyTime
      (fun p : RawGBIn × ℕ => p.1.1.1 + p.1.1.2.2.2 * p.1.1.2.2.1 + p.2)
      (encPair encRawGBIn encUnary) encNat :=
    unary_to_binary.comp
      (unary_add'
        (unary_add' (hd_u.comp (fst encRawGBIn encUnary))
          (unary_mul' (hk_u.comp (fst encRawGBIn encUnary))
            (hℓ_u.comp (fst encRawGBIn encUnary))))
        (snd encRawGBIn encUnary))
  have hn_b_pair : ComputableInPolyTime
      (fun p : RawGBIn × ℕ => p.1.1.1 + p.1.1.2.1 * p.1.1.2.2.1)
      (encPair encRawGBIn encUnary) encNat :=
    hn_b.comp (fst encRawGBIn encUnary)
  have hdummy_leaves : ComputableInPolyTime
      (fun a : RawGBIn =>
        let n := a.1.1 + a.1.2.1 * a.1.2.2.1
        (List.range a.1.2.2.1).map fun q =>
          Boolean.compCode n
            (Circuit.oneGate (σ := Boolean.signature) Boolean.Op.not id).code
            ([], [a.1.1 + a.1.2.2.2 * a.1.2.2.1 + q]))
      encRawGBIn (encList Boolean.encCode) :=
    mapWithInput (range.comp hℓ_u)
      (Boolean.computableInPolyTime_compCode hn_b_pair (const _)
        ((const []).prod (hwire_idx_pair.cons' (const []))))
  have hdummyCode := Circuit.computableInPolyTime_balancedCode hn_b (const andOpCircuit.code)
    htrue_unit hdummy_leaves
  have hid_code : ComputableInPolyTime
      (fun a : RawGBIn => (([] : List (Boolean.Op × List ℕ)),
        List.range (a.1.1 + a.1.2.1 * a.1.2.2.1)))
      encRawGBIn Boolean.encCode :=
    (const []).prod (((map unary_to_binary).comp (range.comp hn_u)).of_enc_eq fun _ => by simp)
  have hconst2_code : ComputableInPolyTime
      (fun a : RawGBIn =>
        let n := a.1.1 + a.1.2.1 * a.1.2.2.1
        Boolean.appendCodes n [([(.const false, [])], [n]), ([(.const true, [])], [n])])
      encRawGBIn Boolean.encCode :=
    Boolean.computableInPolyTime_appendCodes hn_b
      (heq_unit.cons' (htrue_unit.cons' (const [])))
  have hidPlusConst := Boolean.computableInPolyTime_appendCode hn_b hid_code hconst2_code
  have hwireSel : ComputableInPolyTime
      (fun a : RawGBIn =>
        let n := a.1.1 + a.1.2.1 * a.1.2.2.1
        let arE := (rawCircuitDescDecoder.decode a.2.2.2).1.1
        (([] : List (Boolean.Op × List ℕ)),
          (List.range arE).map fun j =>
            if j < a.1.2.2.1 then a.1.1 + a.1.2.2.2 * a.1.2.2.1 + j else n))
      encRawGBIn Boolean.encCode := by
    refine (const []).prod (mapWithInput (range.comp harE_u) ?_)
    have hj_lt : ComputableInPolyTime
        (fun p : RawGBIn × ℕ => decide (p.2 < p.1.1.2.2.1))
        (encPair encRawGBIn encUnary) encBool :=
      binary_lt' (unary_to_binary.comp (snd _ _))
        (unary_to_binary.comp (hℓ_u.comp (fst _ _)))
    exact (hj_lt.ite hwire_idx_pair hn_b_pair).of_enc_eq fun _ => by simp
  have hsubstCode := Boolean.computableInPolyTime_compCode hn_b hwireSel hidPlusConst
  have hevalECode := Boolean.computableInPolyTime_compCode hn_b hcodeE hsubstCode
  have htail_filt : ComputableInPolyTime
      (fun a : RawGBIn =>
        let arE := (rawCircuitDescDecoder.decode a.2.2.2).1.1
        (List.range a.1.2.2.1).filter fun q => decide (arE ≤ q))
      encRawGBIn (encList encUnary) := by
    refine filterWithInput (range.comp hℓ_u) ?_
    exact binary_le' (unary_to_binary.comp (harE_u.comp (fst encRawGBIn encUnary)))
      (unary_to_binary.comp (snd encRawGBIn encUnary))
  have htail_leaves : ComputableInPolyTime
      (fun a : RawGBIn =>
        let n := a.1.1 + a.1.2.1 * a.1.2.2.1
        let arE := (rawCircuitDescDecoder.decode a.2.2.2).1.1
        ((List.range a.1.2.2.1).filter fun q => decide (arE ≤ q)).map fun q =>
          Boolean.compCode n
            (Circuit.oneGate (σ := Boolean.signature) Boolean.Op.not id).code
            ([], [a.1.1 + a.1.2.2.2 * a.1.2.2.1 + q]))
      encRawGBIn (encList Boolean.encCode) :=
    mapWithInput htail_filt
      (Boolean.computableInPolyTime_compCode hn_b_pair (const _)
        ((const []).prod (hwire_idx_pair.cons' (const []))))
  have htailCode := Circuit.computableInPolyTime_balancedCode hn_b (const andOpCircuit.code)
    htrue_unit htail_leaves
  have hnormE := Boolean.computableInPolyTime_compCode hn_b (const andOpCircuit.code)
    (Boolean.computableInPolyTime_appendCode hn_b hevalECode htailCode)
  have hleft := Boolean.computableInPolyTime_compCode hn_b (const andOpCircuit.code)
    (Boolean.computableInPolyTime_appendCode hn_b heqCode hdummyCode)
  have hnotEq := Boolean.computableInPolyTime_compCode hn_b
    (const (Circuit.oneGate (σ := Boolean.signature) Boolean.Op.not id).code) heqCode
  have hright := Boolean.computableInPolyTime_compCode hn_b (const andOpCircuit.code)
    (Boolean.computableInPolyTime_appendCode hn_b hnotEq hnormE)
  exact (Boolean.computableInPolyTime_compCode hn_b
    (const (Circuit.oneGate (σ := Boolean.signature) Boolean.Op.or id).code)
    (Boolean.computableInPolyTime_appendCode hn_b hleft hright)).of_enc_eq fun _ => rfl

private abbrev RawPadIn := (ℕ × ℕ × ℕ) ×
  (List (List (List Bool × Bool)) × List (List Bool))

private abbrev encRawPadIn : RawPadIn ↪ List Bool :=
  encPair (encPair encUnary (encPair encUnary encUnary))
    (encPair (encList (encList (encPair encBits encBool))) (encList encBits))

private theorem computableInPolyTime_rawPaddedGadgetWord :
    ComputableInPolyTime
      (fun a : RawPadIn => rawPaddedGadgetWord a.1.1 a.1.2.1 a.1.2.2 a.2.1 a.2.2)
      encRawPadIn encBits := by
  have hL_u : ComputableInPolyTime (fun a : RawPadIn => a.1.1) encRawPadIn encUnary := by
    dsimp only [encRawPadIn]; fun_prop
  have hd_u : ComputableInPolyTime (fun a : RawPadIn => a.1.2.1) encRawPadIn encUnary := by
    dsimp only [encRawPadIn]; fun_prop
  have hℓ_u : ComputableInPolyTime (fun a : RawPadIn => a.1.2.2) encRawPadIn encUnary := by
    dsimp only [encRawPadIn]; fun_prop
  have hpres : ComputableInPolyTime (fun a : RawPadIn => a.2.1) encRawPadIn
      (encList (encList (encPair encBits encBool))) := by
    dsimp only [encRawPadIn]; fun_prop
  have hmwords : ComputableInPolyTime (fun a : RawPadIn => a.2.2) encRawPadIn
      (encList encBits) := by
    dsimp only [encRawPadIn]; fun_prop
  have hflat : ComputableInPolyTime
      (fun a : RawPadIn =>
        a.2.1.zipIdx.flatMap fun row => row.1.map fun eqPair => (row.2, eqPair))
      encRawPadIn (encList (encPair encUnary (encPair encBits encBool))) := by
    refine flatMapWithInput (zipIdx _ |>.comp hpres) ?_
    let hp := id' (encIn := encPair encRawPadIn
      (encPair (encList (encPair encBits encBool)) encUnary))
    let hq := id' (encIn := encPair
      (encPair encRawPadIn (encPair (encList (encPair encBits encBool)) encUnary))
      (encPair encBits encBool))
    exact mapWithInput hp.snd'.fst' (hq.fst'.snd'.snd'.prod hq.snd')
  have hR_u : ComputableInPolyTime
      (fun a : RawPadIn =>
        (a.2.1.zipIdx.flatMap fun row => row.1.map fun eqPair => (row.2, eqPair)).length)
      encRawPadIn encUnary := (length_list _).comp hflat
  have hn_u : ComputableInPolyTime
      (fun a : RawPadIn =>
        a.1.2.1 + (a.2.1.zipIdx.flatMap fun row =>
          row.1.map fun eqPair => (row.2, eqPair)).length * a.1.2.2)
      encRawPadIn encUnary :=
    unary_add' hd_u (unary_mul' hR_u hℓ_u)
  have hn_b : ComputableInPolyTime
      (fun a : RawPadIn =>
        a.1.2.1 + (a.2.1.zipIdx.flatMap fun row =>
          row.1.map fun eqPair => (row.2, eqPair)).length * a.1.2.2)
      encRawPadIn encNat :=
    unary_to_binary.comp hn_u
  have hblock_codes : ComputableInPolyTime
      (fun a : RawPadIn =>
        let flatBlocks := a.2.1.zipIdx.flatMap fun row =>
          row.1.map fun eqPair => (row.2, eqPair)
        flatBlocks.zipIdx.map fun item =>
          rawGuardedBlockCode a.1.2.1 flatBlocks.length a.1.2.2 item.2
            item.1.2.1 item.1.2.2 (a.2.2.getD item.1.1 []))
      encRawPadIn (encList Boolean.encCode) := by
    refine mapWithInput ((zipIdx _).comp hflat) ?_
    let hp := id' (encIn := encPair encRawPadIn
      (encPair (encPair encUnary (encPair encBits encBool)) encUnary))
    have hadapt : ComputableInPolyTime
        (fun p : RawPadIn × ((ℕ × (List Bool × Bool)) × ℕ) =>
          ((p.1.1.2.1,
            ((p.1.2.1.zipIdx.flatMap fun row =>
              row.1.map fun eqPair => (row.2, eqPair)).length,
             (p.1.1.2.2, p.2.2))),
           (p.2.1.2.1, (p.2.1.2.2, p.1.2.2.getD p.2.1.1 []))))
        (encPair encRawPadIn
          (encPair (encPair encUnary (encPair encBits encBool)) encUnary))
        encRawGBIn := by
      have hmw_get := listGetDWithInput (hmwords.comp hp.fst') hp.snd'.fst'.fst' []
      dsimp only [encRawGBIn]
      exact ((hd_u.comp hp.fst').prod
        ((hR_u.comp hp.fst').prod
          ((hℓ_u.comp hp.fst').prod hp.snd'.snd'))).prod
        (hp.snd'.fst'.snd'.fst'.prod
          (hp.snd'.fst'.snd'.snd'.prod hmw_get))
    exact (computableInPolyTime_rawGuardedBlockCode.comp hadapt).of_enc_eq fun _ => rfl
  have htrue_unit : ComputableInPolyTime
      (fun a : RawPadIn =>
        let n := a.1.2.1 + (a.2.1.zipIdx.flatMap fun row =>
          row.1.map fun eqPair => (row.2, eqPair)).length * a.1.2.2
        (([(Boolean.Op.const true, ([] : List ℕ))] : List (Boolean.Op × List ℕ)), [n]))
      encRawPadIn Boolean.encCode :=
    (const [(Boolean.Op.const true, ([] : List ℕ))]).prod (hn_b.cons' (const []))
  have hfull := Circuit.computableInPolyTime_balancedCode hn_b (const andOpCircuit.code)
    htrue_unit hblock_codes
  have hbase : ComputableInPolyTime
      (fun a : RawPadIn =>
        let flatBlocks := a.2.1.zipIdx.flatMap fun row =>
          row.1.map fun eqPair => (row.2, eqPair)
        let n := a.1.2.1 + flatBlocks.length * a.1.2.2
        let blockCodes := flatBlocks.zipIdx.map fun item =>
          rawGuardedBlockCode a.1.2.1 flatBlocks.length a.1.2.2 item.2
            item.1.2.1 item.1.2.2 (a.2.2.getD item.1.1 [])
        let fullCode := Circuit.balancedCode n andOpCircuit.code ([(.const true, [])], [n])
          blockCodes
        encPair (encPair encUnary Boolean.encCode) encBits ((n, fullCode), []))
      encRawPadIn encBits :=
    ((of_eq (f := encPair (encPair encUnary Boolean.encCode) encBits)
      (encIn := encPair (encPair encUnary Boolean.encCode) encBits)
      (encOut := encBits) fun _ => rfl).comp
      ((hn_u.prod hfull).prod (const (encOut := encBits) []))).of_enc_eq fun _ => rfl
  have hpad_sub := unary_sub.comp (hL_u.prod (length_bits_comp hbase))
  exact (hbase.bitsAppend ((bitsReplicate false).comp hpad_sub)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_dotParityBits :
    ComputableInPolyTime
      (fun p : ℕ × (List Bool × List Bool) => dotParityBits p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encBits)) encBool := by
  have hfilt : ComputableInPolyTime
      (fun p : ℕ × (List Bool × List Bool) =>
        (List.range p.1).filter fun u => p.2.1.getD u false && p.2.2.getD u false)
      (encPair encUnary (encPair encBits encBits)) (encList encUnary) := by
    let hp := id' (encIn := encPair encUnary (encPair encBits encBits))
    refine filterWithInput (range.comp hp.fst') ?_
    let hq := id' (encIn := encPair (encPair encUnary (encPair encBits encBits)) encUnary)
    have hb1 := bitsGetDWithInput hq.fst'.snd'.fst' hq.snd' false
    have hb2 := bitsGetDWithInput hq.fst'.snd'.snd' hq.snd' false
    exact bool_and' hb1 hb2
  have hmod2 : ∀ l : List ℕ, (l.length % 2 == 1) = l.foldl (fun acc _ => !acc) false := by
    intro l
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton l a ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih, List.length_append,
        List.length_singleton]
      rcases Nat.mod_two_eq_zero_or_one l.length with h0 | h1
      · have : (l.length + 1) % 2 = 1 := by omega
        simp [h0, this]
      · have : (l.length + 1) % 2 = 0 := by omega
        simp [h1, this]
  have hfold_parity : ComputableInPolyTime
      (fun l : List ℕ => l.foldl (fun acc _ => !acc) false)
      (encList encUnary) encBool :=
    foldl' id' (const false) (bool_not.comp (fst encBool encUnary)) (B := fun _ => 1) (.const 1)
      (fun _ _ _ => by simp)
  exact (hfold_parity.comp hfilt).of_enc_eq fun p => by
    dsimp only [dotParityBits, Function.comp_apply]
    exact congrArg encBool (hmod2 _)

private abbrev RawDesigIn := (ℕ × ℕ × ℕ) ×
  (List (List (List Bool × Bool)) × List (List Bool) × List (List Bool × List Bool))

private abbrev encRawDesigIn : RawDesigIn ↪ List Bool :=
  encPair (encPair encUnary (encPair encUnary encUnary))
    (encPair (encList (encList (encPair encBits encBool)))
      (encPair (encList encBits) (encList (encPair encBits encBits))))

private theorem computableInPolyTime_rawDesignatedRegionWords :
    ComputableInPolyTime
      (fun a : RawDesigIn =>
        rawDesignatedRegionWords a.1.1 a.1.2.1 a.1.2.2 a.2.1 a.2.2.1 a.2.2.2)
      encRawDesigIn (encList encBits) := by
  have hd_u : ComputableInPolyTime (fun a : RawDesigIn => a.1.1) encRawDesigIn encUnary := by
    dsimp only [encRawDesigIn]; fun_prop
  have hℓ_u : ComputableInPolyTime (fun a : RawDesigIn => a.1.2.1) encRawDesigIn encUnary := by
    dsimp only [encRawDesigIn]; fun_prop
  have hj_u : ComputableInPolyTime (fun a : RawDesigIn => a.1.2.2) encRawDesigIn encUnary := by
    dsimp only [encRawDesigIn]; fun_prop
  have hpres : ComputableInPolyTime (fun a : RawDesigIn => a.2.1) encRawDesigIn
      (encList (encList (encPair encBits encBool))) := by
    dsimp only [encRawDesigIn]; fun_prop
  have hrtags : ComputableInPolyTime (fun a : RawDesigIn => a.2.2.1) encRawDesigIn
      (encList encBits) := by
    dsimp only [encRawDesigIn]; fun_prop
  have hQpairs : ComputableInPolyTime (fun a : RawDesigIn => a.2.2.2) encRawDesigIn
      (encList (encPair encBits encBits)) := by
    dsimp only [encRawDesigIn]; fun_prop
  have hflat : ComputableInPolyTime
      (fun a : RawDesigIn =>
        a.2.1.zipIdx.flatMap fun row => row.1.map fun eqPair => (row.2, eqPair))
      encRawDesigIn (encList (encPair encUnary (encPair encBits encBool))) := by
    refine flatMapWithInput (zipIdx _ |>.comp hpres) ?_
    let hp := id' (encIn := encPair encRawDesigIn
      (encPair (encList (encPair encBits encBool)) encUnary))
    let hq := id' (encIn := encPair
      (encPair encRawDesigIn (encPair (encList (encPair encBits encBool)) encUnary))
      (encPair encBits encBool))
    exact mapWithInput hp.snd'.fst' (hq.fst'.snd'.snd'.prod hq.snd')
  let hp_tag := id' (encIn := encPair encRawDesigIn encBits)
  have ht_take : ComputableInPolyTime
      (fun p : RawDesigIn × List Bool => p.2.take p.1.1.1)
      (encPair encRawDesigIn encBits) encBits :=
    bitsTakeWithInput hp_tag.snd' (hd_u.comp hp_tag.fst')
  have hblocks_list : ComputableInPolyTime
      (fun p : RawDesigIn × List Bool =>
        let a := p.1
        let tBits := p.2
        let flatBlocks := a.2.1.zipIdx.flatMap fun row =>
          row.1.map fun eqPair => (row.2, eqPair)
        flatBlocks.map fun blk =>
          if blk.1 == a.1.2.2 then List.replicate a.1.2.1 false
          else
            if (dotParityBits a.1.1 blk.2.1 tBits != blk.2.2) then
              ((a.2.2.2.getD blk.1 ([], [])).2 ++ List.replicate a.1.2.1 false).take a.1.2.1
            else List.replicate a.1.2.1 false)
      (encPair encRawDesigIn encBits) (encList encBits) := by
    refine mapWithInput (hflat.comp hp_tag.fst') ?_
    let hq := id' (encIn := encPair (encPair encRawDesigIn encBits)
      (encPair encUnary (encPair encBits encBool)))
    have hi_eq_j : ComputableInPolyTime
        (fun q : (RawDesigIn × List Bool) × (ℕ × (List Bool × Bool)) =>
          q.2.1 == q.1.1.1.2.2)
        (encPair (encPair encRawDesigIn encBits)
          (encPair encUnary (encPair encBits encBool))) encBool :=
      (decide_eq' (unary_to_binary.comp hq.snd'.fst')
        (unary_to_binary.comp (hj_u.comp hq.fst'.fst'))).of_enc_eq fun _ => by simp [beq_eq_decide]
    have hzeros : ComputableInPolyTime
        (fun q : (RawDesigIn × List Bool) × (ℕ × (List Bool × Bool)) =>
          List.replicate q.1.1.1.2.1 false)
        (encPair (encPair encRawDesigIn encBits)
          (encPair encUnary (encPair encBits encBool))) encBits :=
      (bitsReplicate false).comp (hℓ_u.comp hq.fst'.fst')
    have hact : ComputableInPolyTime
        (fun q : (RawDesigIn × List Bool) × (ℕ × (List Bool × Bool)) =>
          dotParityBits q.1.1.1.1 q.2.2.1 q.1.2 != q.2.2.2)
        (encPair (encPair encRawDesigIn encBits)
          (encPair encUnary (encPair encBits encBool))) encBool := by
      have hdp := (computableInPolyTime_dotParityBits.comp
        ((hd_u.comp hq.fst'.fst').prod
          (hq.snd'.snd'.fst'.prod hq.fst'.snd'))).of_enc_eq fun _ => rfl
      exact bne hdp hq.snd'.snd'.snd'
    have hw_slice : ComputableInPolyTime
        (fun q : (RawDesigIn × List Bool) × (ℕ × (List Bool × Bool)) =>
          ((q.1.1.2.2.2.getD q.2.1 ([], [])).2 ++ List.replicate q.1.1.1.2.1 false).take
            q.1.1.1.2.1)
        (encPair (encPair encRawDesigIn encBits)
          (encPair encUnary (encPair encBits encBool))) encBits := by
      have hget := (listGetDWithInput (hQpairs.comp hq.fst'.fst')
        hq.snd'.fst' ([], [])).snd'
      exact bitsTakeWithInput (hget.bitsAppend hzeros) (hℓ_u.comp hq.fst'.fst')
    exact hi_eq_j.ite hzeros (hact.ite hw_slice hzeros)
  have hrow_body := (ht_take.bitsAppend (bitsFlatten hblocks_list)).of_enc_eq
    (encD := encBits)
    (g := fun p : RawDesigIn × List Bool =>
      p.2.take p.1.1.1 ++
        ((p.1.2.1.zipIdx.flatMap fun row => row.1.map fun eqPair => (row.2, eqPair)).flatMap
          fun blk =>
            if blk.1 == p.1.1.2.2 then List.replicate p.1.1.2.1 false
            else if (dotParityBits p.1.1.1 blk.2.1 p.2 != blk.2.2) then
              ((p.1.2.2.2.getD blk.1 ([], [])).2 ++ List.replicate p.1.1.2.1 false).take p.1.1.2.1
            else List.replicate p.1.1.2.1 false))
    fun p => by simp only [List.flatten_eq_flatMap, List.flatMap_map, id_eq]
  exact (mapWithInput hrtags hrow_body).of_enc_eq fun _ => rfl

private abbrev TesterIn := (AdviceData × List Bool) × List (List Bool × List Bool)

private abbrev encTesterIn : TesterIn ↪ List Bool :=
  encPair (encPair encAdviceData encBits) (encList (encPair encBits encBits))

private theorem computableInPolyTime_runRawTester :
    ComputableInPolyTime
      (fun q : TesterIn =>
        runRawTester q.1.1.2.2.1.1 q.1.1.2.2.1.2.1 q.1.1.2.2.1.2.2 q.1.1.2.2.2.1
          q.1.1.2.2.2.2.1 q.1.1.2.2.2.2.2.1.1 q.1.1.2.2.2.2.2.1.2 q.2 q.1.2)
      encTesterIn encBool := by
  let hq_id := id' (encIn := encTesterIn)
  have hadv : ComputableInPolyTime (fun q : TesterIn => q.1.1) encTesterIn encAdviceData :=
    hq_id.fst'.fst'
  have hy : ComputableInPolyTime (fun q : TesterIn => q.1.2) encTesterIn encBits :=
    hq_id.fst'.snd'
  have hX : ComputableInPolyTime (fun q : TesterIn => q.2) encTesterIn
      (encList (encPair encBits encBits)) := hq_id.snd'
  have hL_u : ComputableInPolyTime (fun q : TesterIn => q.1.1.2.2.1.1)
      encTesterIn encUnary := hadv.snd'.snd'.fst'.fst'
  have hd_u : ComputableInPolyTime (fun q : TesterIn => q.1.1.2.2.1.2.1)
      encTesterIn encUnary := hadv.snd'.snd'.fst'.snd'.fst'
  have hthresh_u : ComputableInPolyTime (fun q : TesterIn => q.1.1.2.2.1.2.2)
      encTesterIn encUnary := hadv.snd'.snd'.fst'.snd'.snd'
  have hpcode : ComputableInPolyTime (fun q : TesterIn => q.1.1.2.2.2.1)
      encTesterIn Boolean.encCode := hadv.snd'.snd'.snd'.fst'
  have hseeds : ComputableInPolyTime (fun q : TesterIn => q.1.1.2.2.2.2.1)
      encTesterIn (encList encBits) := hadv.snd'.snd'.snd'.snd'.fst'
  have hpres : ComputableInPolyTime (fun q : TesterIn => q.1.1.2.2.2.2.2.1.1)
      encTesterIn (encList (encList (encPair encBits encBool))) :=
    hadv.snd'.snd'.snd'.snd'.snd'.fst'.fst'
  have hrlists : ComputableInPolyTime (fun q : TesterIn => q.1.1.2.2.2.2.2.1.2)
      encTesterIn (encList (encList encBits)) :=
    hadv.snd'.snd'.snd'.snd'.snd'.fst'.snd'
  have hstep1 : ComputableInPolyTime
      (fun q : TesterIn => (q.2.map Prod.fst).any (· == q.1.2))
      encTesterIn encBool := by
    refine anyWithInput ((map (fst encBits encBits)).comp hX) ?_
    let hr := id' (encIn := encPair encTesterIn encBits)
    exact (decide_eq' hr.snd' (hy.comp hr.fst')).of_enc_eq fun _ => by simp [beq_eq_decide]
  have hy_rank : ComputableInPolyTime
      (fun q : TesterIn => ofBits (q.1.2 ++ [true])) encTesterIn encNat :=
    bitsToNat.comp (hy.bitsAppend (const [true]))
  let hr_pair := id' (encIn := encPair encTesterIn (encPair encBits encBits))
  have hbefore : ComputableInPolyTime
      (fun q : TesterIn =>
        q.2.filter fun p => decide (ofBits (p.1 ++ [true]) < ofBits (q.1.2 ++ [true])))
      encTesterIn (encList (encPair encBits encBits)) :=
    filterWithInput hX
      (binary_lt' (bitsToNat.comp (hr_pair.snd'.fst'.bitsAppend (const [true])))
        (hy_rank.comp hr_pair.fst'))
  have hafter : ComputableInPolyTime
      (fun q : TesterIn =>
        q.2.filter fun p => decide (ofBits (q.1.2 ++ [true]) < ofBits (p.1 ++ [true])))
      encTesterIn (encList (encPair encBits encBits)) :=
    filterWithInput hX
      (binary_lt' (hy_rank.comp hr_pair.fst')
        (bitsToNat.comp (hr_pair.snd'.fst'.bitsAppend (const [true]))))
  have hℓ_u := length_bits_comp hy
  have hmid_pair : ComputableInPolyTime
      (fun q : TesterIn => [(q.1.2, List.replicate q.1.2.length false)])
      encTesterIn (encList (encPair encBits encBits)) :=
    (hy.prod ((bitsReplicate false).comp hℓ_u)).cons' (const [])
  have hQpairs := (hbefore.listAppend' hmid_pair).listAppend' hafter
  have hj_u := (length_list _).comp hbefore
  have hgadget : ComputableInPolyTime
      (fun q : TesterIn =>
        let adv := q.1.1
        let y_word := q.1.2
        let before := q.2.filter fun p =>
          decide (ofBits (p.1 ++ [true]) < ofBits (y_word ++ [true]))
        let after := q.2.filter fun p =>
          decide (ofBits (y_word ++ [true]) < ofBits (p.1 ++ [true]))
        let Q_pairs := before ++ [(y_word, List.replicate y_word.length false)] ++ after
        rawPaddedGadgetWord adv.2.2.1.1 adv.2.2.1.2.1 y_word.length
          adv.2.2.2.2.2.1.1 (Q_pairs.map Prod.fst))
      encTesterIn encBits :=
    (computableInPolyTime_rawPaddedGadgetWord.comp ((hL_u.prod (hd_u.prod hℓ_u)).prod
      (hpres.prod ((map (fst encBits encBits)).comp hQpairs)))).of_enc_eq fun _ => rfl
  have hRj : ComputableInPolyTime
      (fun q : TesterIn =>
        let adv := q.1.1
        let y_word := q.1.2
        let before := q.2.filter fun p =>
          decide (ofBits (p.1 ++ [true]) < ofBits (y_word ++ [true]))
        let after := q.2.filter fun p =>
          decide (ofBits (y_word ++ [true]) < ofBits (p.1 ++ [true]))
        let Q_pairs := before ++ [(y_word, List.replicate y_word.length false)] ++ after
        let j := before.length
        rawDesignatedRegionWords adv.2.2.1.2.1 y_word.length j
          adv.2.2.2.2.2.1.1 (adv.2.2.2.2.2.1.2.getD j []) Q_pairs)
      encTesterIn (encList encBits) :=
    (computableInPolyTime_rawDesignatedRegionWords.comp ((hd_u.prod (hℓ_u.prod hj_u)).prod
      (hpres.prod ((listGetDWithInput hrlists hj_u []).prod hQpairs)))).of_enc_eq fun _ => rfl
  have hisoCount : ComputableInPolyTime
      (fun q : TesterIn =>
        let adv := q.1.1
        let y_word := q.1.2
        let before := q.2.filter fun p =>
          decide (ofBits (p.1 ++ [true]) < ofBits (y_word ++ [true]))
        let after := q.2.filter fun p =>
          decide (ofBits (y_word ++ [true]) < ofBits (p.1 ++ [true]))
        let Q_pairs := before ++ [(y_word, List.replicate y_word.length false)] ++ after
        let j := before.length
        let gadgetWord := rawPaddedGadgetWord adv.2.2.1.1 adv.2.2.1.2.1 y_word.length
          adv.2.2.2.2.2.1.1 (Q_pairs.map Prod.fst)
        let Rj_words := rawDesignatedRegionWords adv.2.2.1.2.1 y_word.length j
          adv.2.2.2.2.2.1.1 (adv.2.2.2.2.2.1.2.getD j []) Q_pairs
        adv.2.2.2.2.1.countP fun seed =>
          let outWord := Complexity.evalCircuitOutputs adv.2.2.2.1 (gadgetWord ++ seed)
          decide ((Rj_words.countP fun zBits => evalRawDescAt outWord zBits) = 1))
      encTesterIn encUnary := by
    refine countPWithInput hseeds ?_
    have houtWord := Complexity.computableInPolyTime_evalCircuitOutputs
      (hpcode.comp (fst encTesterIn encBits))
      ((hgadget.comp (fst encTesterIn encBits)).bitsAppend (snd encTesterIn encBits))
    have hhitCount : ComputableInPolyTime
        (fun s : TesterIn × List Bool =>
          (let adv := s.1.1.1
           let y_word := s.1.1.2
           let before := s.1.2.filter fun p =>
             decide (ofBits (p.1 ++ [true]) < ofBits (y_word ++ [true]))
           let after := s.1.2.filter fun p =>
             decide (ofBits (y_word ++ [true]) < ofBits (p.1 ++ [true]))
           let Q_pairs := before ++ [(y_word, List.replicate y_word.length false)] ++ after
           let j := before.length
           rawDesignatedRegionWords adv.2.2.1.2.1 y_word.length j
             adv.2.2.2.2.2.1.1 (adv.2.2.2.2.2.1.2.getD j []) Q_pairs).countP fun zBits =>
            evalRawDescAt
              (Complexity.evalCircuitOutputs s.1.1.1.2.2.2.1
                ((let adv := s.1.1.1
                  let y_word := s.1.1.2
                  let before := s.1.2.filter fun p =>
                    decide (ofBits (p.1 ++ [true]) < ofBits (y_word ++ [true]))
                  let after := s.1.2.filter fun p =>
                    decide (ofBits (y_word ++ [true]) < ofBits (p.1 ++ [true]))
                  let Q_pairs := before ++ [(y_word, List.replicate y_word.length false)] ++ after
                  rawPaddedGadgetWord adv.2.2.1.1 adv.2.2.1.2.1 y_word.length
                    adv.2.2.2.2.2.1.1 (Q_pairs.map Prod.fst)) ++ s.2))
              zBits)
        (encPair encTesterIn encBits) encUnary :=
      countPWithInput (hRj.comp (fst encTesterIn encBits))
        ((computableInPolyTime_evalRawDescAt.comp
          ((houtWord.comp (fst (encPair encTesterIn encBits) encBits)).prod
            (snd (encPair encTesterIn encBits) encBits))).of_enc_eq fun _ => rfl)
    exact (decide_eq' (unary_to_binary.comp hhitCount) (const (1 : ℕ))).of_enc_eq fun _ => rfl
  have hstep2 := binary_lt' (unary_to_binary.comp hisoCount) (unary_to_binary.comp hthresh_u)
  exact (hstep1.ite (const true) hstep2).of_enc_eq fun _ => rfl

/-- `verifyRegionalAdvice` is computable in polynomial time on `(advWord, y_word)`. -/
theorem computableInPolyTime_verifyRegionalAdvice :
    ComputableInPolyTime (fun p : List Bool × List Bool => verifyRegionalAdvice p.1 p.2)
      (encPair encBits encBits) encBool := by
  have hdec_adv : ComputableInPolyTime
      (fun p : List Bool × List Bool => (adviceDataDecoder.decode p.1, p.2))
      (encPair encBits encBits) (encPair encAdviceData encBits) :=
    (adviceDataDecoder.computableInPolyTime.comp (fst encBits encBits)).prod (snd encBits encBits)
  let hp_adv := id' (encIn := encPair encAdviceData encBits)
  have hres_any : ComputableInPolyTime
      (fun p : AdviceData × List Bool => p.1.1.any (· == p.2))
      (encPair encAdviceData encBits) encBool := by
    refine anyWithInput hp_adv.fst'.fst' ?_
    let hq := id' (encIn := encPair (encPair encAdviceData encBits) encBits)
    exact (decide_eq' hq.snd' hq.fst'.snd').of_enc_eq fun _ => by simp [beq_eq_decide]
  have hfallback : ComputableInPolyTime
      (fun p : AdviceData × List Bool => p.1.2.1)
      (encPair encAdviceData encBits) encBool :=
    hp_adv.fst'.snd'.fst'
  have htesters_list : ComputableInPolyTime
      (fun p : AdviceData × List Bool => p.1.2.2.2.2.2.2)
      (encPair encAdviceData encBits) (encList (encList (encPair encBits encBits))) :=
    hp_adv.fst'.snd'.snd'.snd'.snd'.snd'.snd'
  have htesters_any := anyWithInput
    (test := fun p X_pairs =>
      runRawTester p.1.2.2.1.1 p.1.2.2.1.2.1 p.1.2.2.1.2.2 p.1.2.2.2.1
        p.1.2.2.2.2.1 p.1.2.2.2.2.2.1.1 p.1.2.2.2.2.2.1.2 X_pairs p.2)
    htesters_list computableInPolyTime_runRawTester
  exact ((hres_any.ite (const true) (hfallback.ite (const false) htesters_any)).comp
    hdec_adv).of_enc_eq fun _ => rfl

end Papers.arxiv_2609_29302
