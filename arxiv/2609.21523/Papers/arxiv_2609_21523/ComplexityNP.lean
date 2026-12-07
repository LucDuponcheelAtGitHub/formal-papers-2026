module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "What Must Survive? Exact
   Task-Information--State Frontiers Under Partial Task Revelation", arXiv:2609.21523 (v2),
   https://arxiv.org/abs/2609.21523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21523.ComplexityDefs

import Papers.arxiv_2609_21523.ComplexityRank
import Papers.arxiv_2609_21523.ComplexityWitness
import Papers.arxiv_2609_21523.ExactFrontier
import PaperLib.Computability.Complexity.BinaryNat
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith

/-!
# $\mathrm{NP}$ Membership for Exact and Disjoint-Coordinate Task-Frontier Languages

Proves unconditional polynomial-time verifiable $\mathrm{NP}$ membership (`InNP`) under the compact
binary encoding `encodeBinaryTaskFrontier` for Corollary 2.5 (`cor:nphard`) of Katende
(arXiv:2609.21523v2):

- `exactTaskFrontierLanguage_inNP`: `InNP encodeBinaryTaskFrontier exactTaskFrontierLanguage`,
  verifying `assign` and cell-wise integer rank certificates $(\Delta_c, D_c, E_c)$ with
  $\Delta_c M_c = D_c E_c$ via sign-split pure-`ℕ` dot products.
- `disjointCoordTaskFrontierLanguage_inNP`: `InNP encodeBinaryTaskFrontier
  disjointCoordTaskFrontierLanguage`, via `InNP.inter_inP` and polynomial-time decidability of
  `IsWellFormed ∧ IsDisjointCoord`.

## Source correspondence

- `main.tex` (arXiv:2609.21523v2): Corollary 2.5 (`cor:nphard`,
  L225–235).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21523

open Computability

section PolyComb

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pnat {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} (n : ℕ) :
    ComputableInPolyTime ea unaryUnit (fun _ ↦ n) := computableInPolyTime_const ea unaryUnit n

private lemma pbin {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} (n : ℕ) :
    ComputableInPolyTime ea encodeBinaryNat (fun _ ↦ n) :=
  computableInPolyTime_const ea encodeBinaryNat n

private lemma padd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma ple {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma paddB {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_binary

private lemma pmulB {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_binary

private lemma pltB {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_binary

private lemma pleB {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_binary

private lemma peqB {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_binary

private lemma pxor {α αΓ : Type} {ea : α → List αΓ} {f g : α → Bool}
    (hf : ComputableInPolyTime ea encodeBool f) (hg : ComputableInPolyTime ea encodeBool g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ xor (f x) (g x)) :=
  (hf.beq_bool hg).not.of_eq fun x ↦ by cases f x <;> cases g x <;> rfl

private lemma ptoBin {α αΓ : Type} {ea : α → List αΓ} {f : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea encodeBinaryNat f :=
  hf.comp computableInPolyTime_unaryToBinaryNat

private lemma instListAt {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → LinearTaskFrontierInstance} {idx : α → ℕ}
    (hfI : ComputableInPolyTime ea encodeBinaryTaskFrontier fI)
    (hidx : ComputableInPolyTime ea unaryUnit idx) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ (fI x).toNatList.getD (idx x) 0) :=
  ((hfI.comp toNatList_poly).prodMk hidx).comp computableInPolyTime_getD_binaryNatList

end PolyComb

/-! ### Section 1: NP Verifier and Proof of `exactTaskFrontierLanguage_inNP` -/

section ExactNP

private def cellStride (I : LinearTaskFrontierInstance) : ℕ :=
  1 + instRowSumUn I * instBEffUn I + instBEffUn I * instNUn I

private lemma cellStride_poly :
    ComputableInPolyTime encodeBinaryTaskFrontier unaryUnit cellStride :=
  padd (padd (pnat 1) (pmul instRowSumUn_poly instBEffUn_poly))
    (pmul instBEffUn_poly instNUn_poly)

private def checkCellEntry (I : LinearTaskFrontierInstance) (w : List Bool)
    (c i j : ℕ) : Bool :=
  let m := instM I
  let n := instNUn I
  let rowSum := instRowSumUn I
  let B_eff := instBEffUn I
  let st := cellStride I
  let base := m + c * st
  let Δ := readWitnessNat w base
  let u := instTaskOfRow I i
  let M_code := if readWitnessNat w u = c then I.toNatList.getD (4 + m + i * n + j) 0 else 0
  let terms := List.range B_eff
  let posSum := (terms.map fun k ↦
    let dc := readWitnessNat w (base + 1 + i * B_eff + k)
    let ec := readWitnessNat w (base + 1 + rowSum * B_eff + k * n + j)
    if !(xor (codeIsNeg dc) (codeIsNeg ec)) then codeAbs dc * codeAbs ec else 0).sum
  let negSum := (terms.map fun k ↦
    let dc := readWitnessNat w (base + 1 + i * B_eff + k)
    let ec := readWitnessNat w (base + 1 + rowSum * B_eff + k * n + j)
    if xor (codeIsNeg dc) (codeIsNeg ec) then codeAbs dc * codeAbs ec else 0).sum
  let lhsPos := if !(codeIsNeg M_code) then Δ * codeAbs M_code else 0
  let lhsNeg := if codeIsNeg M_code then Δ * codeAbs M_code else 0
  decide (lhsPos + negSum = lhsNeg + posSum)

private lemma dotSplit_eq_sum_int (N Δ lhsCode : ℕ) (dc ec : ℕ → ℕ) :
    ((if !(codeIsNeg lhsCode) then Δ * codeAbs lhsCode else 0) +
        ((List.range N).map fun k ↦
          if xor (codeIsNeg (dc k)) (codeIsNeg (ec k)) then
            codeAbs (dc k) * codeAbs (ec k) else 0).sum =
      (if codeIsNeg lhsCode then Δ * codeAbs lhsCode else 0) +
        ((List.range N).map fun k ↦
          if !(xor (codeIsNeg (dc k)) (codeIsNeg (ec k))) then
            codeAbs (dc k) * codeAbs (ec k) else 0).sum) ↔
      (Δ : ℤ) * natToInt lhsCode = ∑ k ∈ Finset.range N, natToInt (dc k) * natToInt (ec k) := by
  have hlhs : (Δ : ℤ) * natToInt lhsCode =
      ((if !(codeIsNeg lhsCode) then Δ * codeAbs lhsCode else 0 : ℕ) : ℤ) -
        ((if codeIsNeg lhsCode then Δ * codeAbs lhsCode else 0 : ℕ) : ℤ) := by
    rw [natToInt_eq_sign_abs]
    cases codeIsNeg lhsCode <;> simp
  have hrhs :
      ((List.range N).map fun k ↦
          if !(xor (codeIsNeg (dc k)) (codeIsNeg (ec k))) then
            codeAbs (dc k) * codeAbs (ec k) else 0).sum -
        (((List.range N).map fun k ↦
          if xor (codeIsNeg (dc k)) (codeIsNeg (ec k)) then
            codeAbs (dc k) * codeAbs (ec k) else 0).sum : ℤ) =
        ∑ k ∈ Finset.range N, natToInt (dc k) * natToInt (ec k) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_singleton, List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_singleton, Finset.sum_range_succ, Nat.cast_add, Nat.cast_add]
      have hterm : ((if !(xor (codeIsNeg (dc N)) (codeIsNeg (ec N))) then
            codeAbs (dc N) * codeAbs (ec N) else 0 : ℕ) : ℤ) -
          ((if xor (codeIsNeg (dc N)) (codeIsNeg (ec N)) then
            codeAbs (dc N) * codeAbs (ec N) else 0 : ℕ) : ℤ) =
          natToInt (dc N) * natToInt (ec N) := by
        rw [natToInt_eq_sign_abs (dc N), natToInt_eq_sign_abs (ec N)]
        cases codeIsNeg (dc N) <;> cases codeIsNeg (ec N) <;> simp
      linarith
  rw [hlhs, ← hrhs]
  omega

private lemma checkCellEntry_eq_true_iff (I : LinearTaskFrontierInstance) (w : List Bool)
    (c i j : ℕ) :
    checkCellEntry I w c i j = true ↔
      let m := instM I
      let n := instNUn I
      let rowSum := instRowSumUn I
      let B_eff := instBEffUn I
      let st := cellStride I
      let base := m + c * st
      let Δ := readWitnessNat w base
      let u := instTaskOfRow I i
      let M_int : ℤ :=
        if readWitnessNat w u = c then
          natToInt (I.toNatList.getD (4 + m + i * n + j) 0)
        else 0
      (Δ : ℤ) * M_int =
        ∑ k ∈ Finset.range B_eff,
          natToInt (readWitnessNat w (base + 1 + i * B_eff + k)) *
            natToInt (readWitnessNat w (base + 1 + rowSum * B_eff + k * n + j)) := by
  dsimp only [checkCellEntry]
  rw [decide_eq_true_eq]
  have hM_eq : (if readWitnessNat w (instTaskOfRow I i) = c then
      natToInt (I.toNatList.getD (4 + instM I + i * instNUn I + j) 0) else 0) =
      natToInt (if readWitnessNat w (instTaskOfRow I i) = c then
        I.toNatList.getD (4 + instM I + i * instNUn I + j) 0 else 0) := by
    split_ifs <;> simp
  rw [hM_eq]
  exact dotSplit_eq_sum_int (instBEffUn I) (readWitnessNat w (instM I + c * cellStride I)) _ _ _

private lemma checkCellEntry_poly :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeProdList
        (encodeProdList encodeBinaryTaskFrontier (id : List Bool → List Bool)) unaryUnit)
        unaryUnit) unaryUnit)
      encodeBool
      (fun q ↦ checkCellEntry q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2) := by
  let enc1 := encodeProdList encodeBinaryTaskFrontier (id : List Bool → List Bool)
  let enc2 := encodeProdList enc1 unaryUnit
  let enc3 := encodeProdList enc2 unaryUnit
  let enc4 := encodeProdList enc3 unaryUnit
  let enc5 := encodeProdList enc4 unaryUnit
  have hI : ComputableInPolyTime enc4 encodeBinaryTaskFrontier (fun q ↦ q.1.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp pfst
  have hw : ComputableInPolyTime enc4 (id : List Bool → List Bool) (fun q ↦ q.1.1.1.2) :=
    ((pfst.comp pfst).comp pfst).comp psnd
  have hc : ComputableInPolyTime enc4 unaryUnit (fun q ↦ q.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have hi : ComputableInPolyTime enc4 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hj : ComputableInPolyTime enc4 unaryUnit (fun q ↦ q.2) := psnd
  have hm : ComputableInPolyTime enc4 unaryUnit (fun q ↦ instM q.1.1.1.1) := hI.comp instM_poly
  have hn : ComputableInPolyTime enc4 unaryUnit (fun q ↦ instNUn q.1.1.1.1) :=
    hI.comp instNUn_poly
  have hrowSum : ComputableInPolyTime enc4 unaryUnit (fun q ↦ instRowSumUn q.1.1.1.1) :=
    hI.comp instRowSumUn_poly
  have hBeff : ComputableInPolyTime enc4 unaryUnit (fun q ↦ instBEffUn q.1.1.1.1) :=
    hI.comp instBEffUn_poly
  have hbase : ComputableInPolyTime enc4 unaryUnit
      (fun q ↦ instM q.1.1.1.1 + q.1.1.2 * cellStride q.1.1.1.1) :=
    padd hm (pmul hc (hI.comp cellStride_poly))
  have hDelta : ComputableInPolyTime enc4 encodeBinaryNat
      (fun q ↦ readWitnessNat q.1.1.1.2 (instM q.1.1.1.1 + q.1.1.2 * cellStride q.1.1.1.1)) :=
    (hw.prodMk hbase).comp computableInPolyTime_readWitnessNat
  have hMCode : ComputableInPolyTime enc4 encodeBinaryNat
      (fun q ↦ if readWitnessNat q.1.1.1.2 (instTaskOfRow q.1.1.1.1 q.1.2) = q.1.1.2 then
        q.1.1.1.1.toNatList.getD
          (4 + instM q.1.1.1.1 + q.1.2 * instNUn q.1.1.1.1 + q.2) 0
        else 0) :=
    (ComputableInPolyTime.ite
      (peqB ((hw.prodMk ((hI.prodMk hi).comp instTaskOfRow_poly)).comp
          computableInPolyTime_readWitnessNat)
        (ptoBin hc))
      (instListAt hI (padd (padd (padd (pnat 4) hm) (pmul hi hn)) hj))
      (pbin 0)).of_eq fun _ ↦ by simp only [Function.comp_apply, decide_eq_true_eq]
  have hLhsPos : ComputableInPolyTime enc4 encodeBinaryNat
      (fun q ↦
        let M_code := if readWitnessNat q.1.1.1.2 (instTaskOfRow q.1.1.1.1 q.1.2) = q.1.1.2 then
          q.1.1.1.1.toNatList.getD
            (4 + instM q.1.1.1.1 + q.1.2 * instNUn q.1.1.1.1 + q.2) 0 else 0
        if !(codeIsNeg M_code) then
          readWitnessNat q.1.1.1.2 (instM q.1.1.1.1 + q.1.1.2 * cellStride q.1.1.1.1) *
            codeAbs M_code
        else 0) :=
    ComputableInPolyTime.ite (hMCode.comp computableInPolyTime_codeIsNeg).not
      (pmulB hDelta (hMCode.comp computableInPolyTime_codeAbs)) (pbin 0)
  have hLhsNeg : ComputableInPolyTime enc4 encodeBinaryNat
      (fun q ↦
        let M_code := if readWitnessNat q.1.1.1.2 (instTaskOfRow q.1.1.1.1 q.1.2) = q.1.1.2 then
          q.1.1.1.1.toNatList.getD
            (4 + instM q.1.1.1.1 + q.1.2 * instNUn q.1.1.1.1 + q.2) 0 else 0
        if codeIsNeg M_code then
          readWitnessNat q.1.1.1.2 (instM q.1.1.1.1 + q.1.1.2 * cellStride q.1.1.1.1) *
            codeAbs M_code
        else 0) :=
    ComputableInPolyTime.ite (hMCode.comp computableInPolyTime_codeIsNeg)
      (pmulB hDelta (hMCode.comp computableInPolyTime_codeAbs)) (pbin 0)
  have hdc : ComputableInPolyTime enc5 encodeBinaryNat
      (fun r ↦ readWitnessNat r.1.1.1.1.2
        ((instM r.1.1.1.1.1 + r.1.1.1.2 * cellStride r.1.1.1.1.1) + 1 +
          r.1.1.2 * instBEffUn r.1.1.1.1.1 + r.2)) :=
    ((pfst.comp hw).prodMk
      (padd (padd (padd (pfst.comp hbase) (pnat 1)) (pmul (pfst.comp hi) (pfst.comp hBeff)))
        psnd)).comp computableInPolyTime_readWitnessNat
  have hec : ComputableInPolyTime enc5 encodeBinaryNat
      (fun r ↦ readWitnessNat r.1.1.1.1.2
        ((instM r.1.1.1.1.1 + r.1.1.1.2 * cellStride r.1.1.1.1.1) + 1 +
          instRowSumUn r.1.1.1.1.1 * instBEffUn r.1.1.1.1.1 +
          r.2 * instNUn r.1.1.1.1.1 + r.1.2)) :=
    (((pfst.comp hw).prodMk
      (padd (padd (padd (pfst.comp hbase) (pnat 1))
          (pmul (pfst.comp hrowSum) (pfst.comp hBeff)))
        (padd (pmul psnd (pfst.comp hn)) (pfst.comp hj)))).comp
      computableInPolyTime_readWitnessNat).of_eq fun _ ↦ by
        simp only [Function.comp_apply]; ring_nf
  have hdiff : ComputableInPolyTime enc5 encodeBool
      (fun r ↦
        let dc := readWitnessNat r.1.1.1.1.2
          ((instM r.1.1.1.1.1 + r.1.1.1.2 * cellStride r.1.1.1.1.1) + 1 +
            r.1.1.2 * instBEffUn r.1.1.1.1.1 + r.2)
        let ec := readWitnessNat r.1.1.1.1.2
          ((instM r.1.1.1.1.1 + r.1.1.1.2 * cellStride r.1.1.1.1.1) + 1 +
            instRowSumUn r.1.1.1.1.1 * instBEffUn r.1.1.1.1.1 +
            r.2 * instNUn r.1.1.1.1.1 + r.1.2)
        xor (codeIsNeg dc) (codeIsNeg ec)) :=
    pxor (hdc.comp computableInPolyTime_codeIsNeg) (hec.comp computableInPolyTime_codeIsNeg)
  have hprod : ComputableInPolyTime enc5 encodeBinaryNat
      (fun r ↦
        let dc := readWitnessNat r.1.1.1.1.2
          ((instM r.1.1.1.1.1 + r.1.1.1.2 * cellStride r.1.1.1.1.1) + 1 +
            r.1.1.2 * instBEffUn r.1.1.1.1.1 + r.2)
        let ec := readWitnessNat r.1.1.1.1.2
          ((instM r.1.1.1.1.1 + r.1.1.1.2 * cellStride r.1.1.1.1.1) + 1 +
            instRowSumUn r.1.1.1.1.1 * instBEffUn r.1.1.1.1.1 +
            r.2 * instNUn r.1.1.1.1.1 + r.1.2)
        codeAbs dc * codeAbs ec) :=
    pmulB (hdc.comp computableInPolyTime_codeAbs) (hec.comp computableInPolyTime_codeAbs)
  have hposSum : ComputableInPolyTime enc4 encodeBinaryNat
      (fun q ↦ ((List.range (instBEffUn q.1.1.1.1)).map fun k ↦
        let base := instM q.1.1.1.1 + q.1.1.2 * cellStride q.1.1.1.1
        let dc := readWitnessNat q.1.1.1.2 (base + 1 + q.1.2 * instBEffUn q.1.1.1.1 + k)
        let ec := readWitnessNat q.1.1.1.2
          (base + 1 + instRowSumUn q.1.1.1.1 * instBEffUn q.1.1.1.1 +
            k * instNUn q.1.1.1.1 + q.2)
        if !(xor (codeIsNeg dc) (codeIsNeg ec)) then codeAbs dc * codeAbs ec else 0).sum) :=
    (hBeff.build_binaryNatList (ComputableInPolyTime.ite hdiff.not hprod (pbin 0))).comp
      computableInPolyTime_sum_binaryNatList
  have hnegSum : ComputableInPolyTime enc4 encodeBinaryNat
      (fun q ↦ ((List.range (instBEffUn q.1.1.1.1)).map fun k ↦
        let base := instM q.1.1.1.1 + q.1.1.2 * cellStride q.1.1.1.1
        let dc := readWitnessNat q.1.1.1.2 (base + 1 + q.1.2 * instBEffUn q.1.1.1.1 + k)
        let ec := readWitnessNat q.1.1.1.2
          (base + 1 + instRowSumUn q.1.1.1.1 * instBEffUn q.1.1.1.1 +
            k * instNUn q.1.1.1.1 + q.2)
        if xor (codeIsNeg dc) (codeIsNeg ec) then codeAbs dc * codeAbs ec else 0).sum) :=
    (hBeff.build_binaryNatList (ComputableInPolyTime.ite hdiff hprod (pbin 0))).comp
      computableInPolyTime_sum_binaryNatList
  exact (peqB (paddB hLhsPos hnegSum) (paddB hLhsNeg hposSum)).of_eq fun q ↦ by
    dsimp only [checkCellEntry, Function.comp_apply]

private def exactTaskFrontierVerifier (p : LinearTaskFrontierInstance × List Bool) : Bool :=
  let I := p.1
  let w := p.2
  instWellFormed I &&
    (decide (instNUn I = 0) || decide (instRowSumUn I = 0) ||
      ((List.range (instM I)).all (fun u ↦ decide (readWitnessNat w u < instKEffUn I)) &&
       (List.range (instKEffUn I)).all (fun c ↦
         decide (1 ≤ readWitnessNat w (instM I + c * cellStride I))) &&
       (List.range (instKEffUn I)).all fun c ↦
         (List.range (instRowSumUn I)).all fun i ↦
           (List.range (instNUn I)).all fun j ↦
             checkCellEntry I w c i j))

private lemma exactTaskFrontierVerifier_poly :
    ComputableInPolyTime
      (encodeProdList encodeBinaryTaskFrontier (id : List Bool → List Bool))
      encodeBool exactTaskFrontierVerifier := by
  let enc := encodeProdList encodeBinaryTaskFrontier (id : List Bool → List Bool)
  have hI : ComputableInPolyTime enc encodeBinaryTaskFrontier Prod.fst := pfst
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.snd := psnd
  have hWF : ComputableInPolyTime enc encodeBool (fun p ↦ instWellFormed p.1) :=
    hI.comp instWellFormed_poly
  have hN0 : ComputableInPolyTime enc encodeBool (fun p ↦ decide (instNUn p.1 = 0)) :=
    peq (hI.comp instNUn_poly) (pnat 0)
  have hR0 : ComputableInPolyTime enc encodeBool (fun p ↦ decide (instRowSumUn p.1 = 0)) :=
    peq (hI.comp instRowSumUn_poly) (pnat 0)
  have hAssign : ComputableInPolyTime enc encodeBool
      (fun p ↦ (List.range (instM p.1)).all fun u ↦
        decide (readWitnessNat p.2 u < instKEffUn p.1)) :=
    (hI.comp instM_poly).forall_lt
      (pltB (((pfst.comp hw).prodMk psnd).comp computableInPolyTime_readWitnessNat)
        (ptoBin (pfst.comp (hI.comp instKEffUn_poly))))
  have hDelta : ComputableInPolyTime enc encodeBool
      (fun p ↦ (List.range (instKEffUn p.1)).all fun c ↦
        decide (1 ≤ readWitnessNat p.2 (instM p.1 + c * cellStride p.1))) :=
    (hI.comp instKEffUn_poly).forall_lt
      (pleB (pbin 1) (((pfst.comp hw).prodMk
        (padd (pfst.comp (hI.comp instM_poly))
          (pmul psnd (pfst.comp (hI.comp cellStride_poly))))).comp
        computableInPolyTime_readWitnessNat))
  have hMat : ComputableInPolyTime enc encodeBool
      (fun p ↦ (List.range (instKEffUn p.1)).all fun c ↦
        (List.range (instRowSumUn p.1)).all fun i ↦
          (List.range (instNUn p.1)).all fun j ↦ checkCellEntry p.1 p.2 c i j) :=
    (hI.comp instKEffUn_poly).forall_lt
      ((pfst.comp (hI.comp instRowSumUn_poly)).forall_lt
        ((pfst.comp (pfst.comp (hI.comp instNUn_poly))).forall_lt checkCellEntry_poly))
  exact (hWF.and ((hN0.or hR0).or ((hAssign.and hDelta).and hMat))).of_eq fun _ ↦ rfl

private lemma length_encodeBinaryNat_le_of_lt_pow {d M : ℕ} (hd : d < 2 ^ M) :
    (encodeBinaryNat d).length ≤ M := by
  rcases Nat.eq_zero_or_pos d with rfl | hpos
  · simp
  · have hlog : Nat.log 2 d < M := Nat.log_lt_of_lt_pow hpos.ne' hd
    exact (length_encodeBinaryNat_le d).trans hlog

private lemma length_encodeBinaryNatList_le_of_forall_lt {M : ℕ} (ws : List ℕ)
    (hws : ∀ d ∈ ws, d < 2 ^ M) :
    (encodeBinaryNatList ws).length ≤ ws.length * (2 * M + 2) := by
  induction ws with
  | nil => simp
  | cons d ds ih =>
    rw [encodeBinaryNatList_cons, List.length_append, List.length_append]
    have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
      intro bs; induction bs with | nil => rfl | cons _ _ ihb => simp; omega
    rw [hfm]
    have hd := length_encodeBinaryNat_le_of_lt_pow (hws d (List.mem_cons.mpr (Or.inl rfl)))
    have hds := ih fun x hx ↦ hws x (List.mem_cons.mpr (Or.inr hx))
    have hlist : ([false, false] : List Bool).length = 2 := rfl
    have hmul : (d :: ds).length * (2 * M + 2) = (2 * M + 2) + ds.length * (2 * M + 2) := by
      rw [List.length_cons, Nat.succ_mul, add_comm]
    rw [hlist, hmul]
    omega

private lemma flatMap_range_fixed_length {st : ℕ} (f : ℕ → List ℕ) :
    ∀ K, (∀ c < K, (f c).length = st) → ((List.range K).flatMap f).length = K * st
  | 0, _ => by simp
  | K + 1, hf => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append,
      flatMap_range_fixed_length f K (fun c hc ↦ hf c (Nat.lt_succ_of_lt hc)),
      hf K (Nat.lt_succ_self K), Nat.succ_mul]

private lemma getD_flatMap_range_fixed {st : ℕ} (f : ℕ → List ℕ) :
    ∀ K, (∀ c < K, (f c).length = st) → ∀ {c off : ℕ}, c < K → off < st →
      ((List.range K).flatMap f).getD (c * st + off) 0 = (f c).getD off 0
  | 0, _, _, _, hc, _ => by omega
  | K + 1, hf, c, off, hc, hoff => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hlen : ((List.range K).flatMap f).length = K * st :=
      flatMap_range_fixed_length f K fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hcK | rfl
    · have hlt : c * st + off < ((List.range K).flatMap f).length := by
        rw [hlen]
        have hmul : (c + 1) * st ≤ K * st := Nat.mul_le_mul_right st hcK
        rw [Nat.succ_mul] at hmul
        omega
      rw [List.getD_append _ _ _ _ hlt]
      exact getD_flatMap_range_fixed f K (fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)) hcK hoff
    · have hle : ((List.range c).flatMap f).length ≤ c * st + off := by
        rw [hlen]; exact Nat.le_add_right _ _
      rw [List.getD_append_right _ _ _ _ hle, hlen]
      simp

private def buildRankWitnessList (I : LinearTaskFrontierInstance) {K_eff B_eff : ℕ}
    (assign : Fin I.rowDims.length → Fin K_eff) (Δ : Fin K_eff → ℕ)
    (D : Fin K_eff → Matrix (Fin I.rowDims.sum) (Fin B_eff) ℤ)
    (E : Fin K_eff → Matrix (Fin B_eff) (Fin I.ambientDim) ℤ) : List ℕ :=
  let m := I.rowDims.length
  let n := I.ambientDim
  let rowSum := I.rowDims.sum
  let prefixAssign := (List.range m).map fun u ↦ if hu : u < m then (assign ⟨u, hu⟩).1 else 0
  let cellBlock (c : Fin K_eff) : List ℕ :=
    [Δ c] ++
      ((List.range (rowSum * B_eff)).map fun idx ↦
        if hi : idx / B_eff < rowSum then
          if hk : idx % B_eff < B_eff then
            intToNat (D c ⟨idx / B_eff, hi⟩ ⟨idx % B_eff, hk⟩)
          else 0
        else 0) ++
      ((List.range (B_eff * n)).map fun idx ↦
        if hk : idx / n < B_eff then
          if hj : idx % n < n then
            intToNat (E c ⟨idx / n, hk⟩ ⟨idx % n, hj⟩)
          else 0
        else 0)
  prefixAssign ++ (List.range K_eff).flatMap fun c ↦
    if hc : c < K_eff then cellBlock ⟨c, hc⟩ else []

/-- Exact NP membership for `exactTaskFrontierLanguage` (`cor:nphard`, NP containment). -/
theorem exactTaskFrontierLanguage_inNP :
    InNP encodeBinaryTaskFrontier exactTaskFrontierLanguage := by
  rw [inNP_iff]
  let q : Polynomial ℕ :=
    Polynomial.C 20 * Polynomial.X ^ 5 + Polynomial.C 40 * Polynomial.X ^ 3 +
      Polynomial.C 20 * Polynomial.X
  refine ⟨q, exactTaskFrontierVerifier, exactTaskFrontierVerifier_poly, fun I ↦ ?_⟩
  constructor
  · intro hI
    have hcert := (exactTaskFrontier_mem_iff_cert I).mp hI
    rcases hcert with ⟨hW, hcase⟩
    have hWF_true : instWellFormed I = true := (instWellFormed_eq_true_iff I).mpr hW
    have hW' := hW
    rw [LinearTaskFrontierInstance.isWellFormed_iff] at hW'
    rcases hcase with hn0 | hr0 | ⟨hn_pos, hr_pos, assign, Δ, D, E, hΔb, hDb, hEb, hfac⟩
    · refine ⟨[], by simp, ?_⟩
      have hN0 : instNUn I = 0 := by rw [instNUn_eq_min, hn0, Nat.zero_min]
      simp [exactTaskFrontierVerifier, hWF_true, hN0]
    · refine ⟨[], by simp, ?_⟩
      have hR0 : instRowSumUn I = 0 := by rw [instRowSumUn_eq_min, hr0, Nat.zero_min]
      simp [exactTaskFrontierVerifier, hWF_true, hR0]
    · let L := (encodeBinaryTaskFrontier I).length
      let K_eff := min I.adviceBudget I.rowDims.length
      let B_eff := min I.stateBound (min I.ambientDim I.rowDims.sum)
      let ws := buildRankWitnessList I assign Δ D E
      let w := encodeBinaryNatList ws
      have hm_le_L : I.rowDims.length ≤ L := by
        have h1 : I.rowDims.length ≤ I.toNatList.length := by
          simp [LinearTaskFrontierInstance.toNatList_def]; omega
        have h2 := length_le_length_encodeBinaryNatList I.toNatList
        rw [← encodeBinaryTaskFrontier_def] at h2
        exact h1.trans h2
      have hKeff_le_L : K_eff ≤ L := (min_le_right _ _).trans hm_le_L
      have hrow_le_L : I.rowDims.sum ≤ L := by
        have h1 : I.rowDims.sum ≤ I.entries.length := by
          rw [hW'.2.2]; exact Nat.le_mul_of_pos_right _ hn_pos
        have h2 : I.entries.length ≤ I.toNatList.length := by
          simp [LinearTaskFrontierInstance.toNatList_def]; omega
        have h3 := length_le_length_encodeBinaryNatList I.toNatList
        rw [← encodeBinaryTaskFrontier_def] at h3
        omega
      have hn_le_L : I.ambientDim ≤ L := by
        have h1 : I.ambientDim ≤ I.entries.length := by
          rw [hW'.2.2]; exact Nat.le_mul_of_pos_left _ hr_pos
        have h2 : I.entries.length ≤ I.toNatList.length := by
          simp [LinearTaskFrontierInstance.toNatList_def]; omega
        have h3 := length_le_length_encodeBinaryNatList I.toNatList
        rw [← encodeBinaryTaskFrontier_def] at h3
        omega
      have hBeff_le_L : B_eff ≤ L := (min_le_right _ _).trans ((min_le_left _ _).trans hn_le_L)
      have hL_pos : 1 ≤ L := by omega
      have hws_lt : ∀ d ∈ ws, d < 2 ^ (3 * L ^ 2 + 4) := by
        intro d hd
        simp only [ws, buildRankWitnessList, List.mem_append, List.mem_map, List.mem_range,
          List.mem_flatMap] at hd
        rcases hd with ⟨u, hu, rfl⟩ | ⟨c, hc, hd_in⟩
        · have hu' : u < I.rowDims.length := hu
          simp only [hu', ↓reduceDIte]
          have hlt : (assign ⟨u, hu'⟩).1 < K_eff := (assign ⟨u, hu'⟩).2
          have hpow : 2 ^ L ≤ 2 ^ (3 * L ^ 2 + 4) :=
            Nat.pow_le_pow_right (by decide) (by nlinarith)
          have h1 : (assign ⟨u, hu'⟩).1 < 2 ^ L :=
            lt_trans (lt_of_lt_of_le hlt hKeff_le_L) Nat.lt_two_pow_self
          exact h1.trans_le hpow
        · split_ifs at hd_in
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_map, List.mem_range] at hd_in
          rcases hd_in with (rfl | ⟨idx, _, rfl⟩) | ⟨idx, _, rfl⟩
          · exact (hΔb ⟨c, hc⟩).2
          · split_ifs
            · exact hDb ⟨c, hc⟩ _ _
            · exact Nat.two_pow_pos _
            · exact Nat.two_pow_pos _
          · split_ifs
            · exact hEb ⟨c, hc⟩ _ _
            · exact Nat.two_pow_pos _
            · exact Nat.two_pow_pos _
      have hws_len : ws.length ≤ 2 * L + 2 * L ^ 3 := by
        let st := 1 + I.rowDims.sum * B_eff + B_eff * I.ambientDim
        have hblk : ∀ c < K_eff,
            ((fun c' ↦ if hc' : c' < K_eff then
              [Δ ⟨c', hc'⟩] ++
                ((List.range (I.rowDims.sum * B_eff)).map fun idx ↦
                  if hi : idx / B_eff < I.rowDims.sum then
                    if hk : idx % B_eff < B_eff then
                      intToNat (D ⟨c', hc'⟩ ⟨idx / B_eff, hi⟩ ⟨idx % B_eff, hk⟩)
                    else 0
                  else 0) ++
                ((List.range (B_eff * I.ambientDim)).map fun idx ↦
                  if hk : idx / I.ambientDim < B_eff then
                    if hj : idx % I.ambientDim < I.ambientDim then
                      intToNat (E ⟨c', hc'⟩ ⟨idx / I.ambientDim, hk⟩ ⟨idx % I.ambientDim, hj⟩)
                    else 0
                  else 0)
            else []) c).length = st := fun c hc ↦ by
          simp [hc, st]; omega
        have htail_len := flatMap_range_fixed_length _ K_eff hblk
        have hwslen : ws.length = I.rowDims.length + K_eff * st := by
          simp only [ws, buildRankWitnessList, List.length_append, List.length_map,
            List.length_range]
          congr 1
        rw [hwslen]
        have hst_le : st ≤ 1 + L * L + L * L := by
          dsimp only [st]
          exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul hrow_le_L hBeff_le_L) 1)
            (Nat.mul_le_mul hBeff_le_L hn_le_L)
        have hmul_le : K_eff * st ≤ L * (1 + 2 * L ^ 2) := by
          calc K_eff * st ≤ L * (1 + L * L + L * L) := Nat.mul_le_mul hKeff_le_L hst_le
            _ = L * (1 + 2 * L ^ 2) := by ring
        nlinarith
      have hw_len : w.length ≤ q.eval L := by
        have h1 := length_encodeBinaryNatList_le_of_forall_lt ws hws_lt
        have h2 : ws.length * (2 * (3 * L ^ 2 + 4) + 2) ≤ (2 * L + 2 * L ^ 3) * (6 * L ^ 2 + 10) :=
          Nat.mul_le_mul hws_len (by omega)
        have hq : q.eval L = 20 * L ^ 5 + 40 * L ^ 3 + 20 * L := by simp [q]
        rw [hq]
        have hpoly : (2 * L + 2 * L ^ 3) * (6 * L ^ 2 + 10) ≤ 20 * L ^ 5 + 40 * L ^ 3 + 20 * L := by
          nlinarith
        exact h1.trans (h2.trans hpoly)
      refine ⟨w, hw_len, ?_⟩
      have hm_eq := instM_eq I
      have hn_eq := instNUn_eq hW hr_pos
      have hr_eq := instRowSumUn_eq hW hn_pos
      have hKeff_eq := instKEffUn_eq I
      have hBeff_eq := instBEffUn_eq hW hn_pos hr_pos
      have hst_eq : cellStride I = 1 + I.rowDims.sum * B_eff + B_eff * I.ambientDim := by
        rw [cellStride, hr_eq, hn_eq, hBeff_eq]
      let st := 1 + I.rowDims.sum * B_eff + B_eff * I.ambientDim
      let blk : ℕ → List ℕ := fun c ↦ if hc : c < K_eff then
        [Δ ⟨c, hc⟩] ++
          ((List.range (I.rowDims.sum * B_eff)).map fun idx ↦
            if hi : idx / B_eff < I.rowDims.sum then
              if hk : idx % B_eff < B_eff then
                intToNat (D ⟨c, hc⟩ ⟨idx / B_eff, hi⟩ ⟨idx % B_eff, hk⟩)
              else 0
            else 0) ++
          ((List.range (B_eff * I.ambientDim)).map fun idx ↦
            if hk : idx / I.ambientDim < B_eff then
              if hj : idx % I.ambientDim < I.ambientDim then
                intToNat (E ⟨c, hc⟩ ⟨idx / I.ambientDim, hk⟩ ⟨idx % I.ambientDim, hj⟩)
              else 0
            else 0)
      else []
      have hblk_len : ∀ c < K_eff, (blk c).length = st := fun c hc ↦ by
        simp [blk, hc, st]; omega
      have hpre_len : ((List.range I.rowDims.length).map fun u ↦
          if hu : u < I.rowDims.length then (assign ⟨u, hu⟩).1 else 0).length =
          I.rowDims.length := by
        simp
      have hread_assign : ∀ {u : ℕ} (hu : u < I.rowDims.length),
          readWitnessNat w u = (assign ⟨u, hu⟩).1 := fun {u} hu ↦ by
        rw [readWitnessNat_encodeBinaryNatList]
        simp only [ws, buildRankWitnessList]
        rw [List.getD_append _ _ _ _ (by rw [hpre_len]; exact hu), List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_range hu, Option.map_some, Option.getD_some]
        simp only [hu, ↓reduceDIte]
      have hread_blk : ∀ {c off : ℕ} (hc : c < K_eff) (hoff : off < st),
          readWitnessNat w (I.rowDims.length + c * st + off) = (blk c).getD off 0 := by
        intro c off hc hoff
        rw [readWitnessNat_encodeBinaryNatList, add_assoc (I.rowDims.length)]
        have hws_eq : ws = ((List.range I.rowDims.length).map fun u ↦
            if hu : u < I.rowDims.length then (assign ⟨u, hu⟩).1 else 0) ++
            (List.range K_eff).flatMap blk := rfl
        rw [hws_eq, List.getD_append_right _ _ _ _ (by rw [hpre_len]; omega), hpre_len,
          show I.rowDims.length + (c * st + off) - I.rowDims.length = c * st + off by omega]
        exact getD_flatMap_range_fixed blk K_eff hblk_len hc hoff
      have hread_Delta : ∀ {c : ℕ} (hc : c < K_eff),
          readWitnessNat w (I.rowDims.length + c * st) = Δ ⟨c, hc⟩ := fun hc ↦ by
        have hst_pos : 0 < st := by dsimp only [st]; omega
        have h := hread_blk hc hst_pos
        rw [add_zero] at h
        rw [h]
        simp [blk, hc]
      have hread_D : ∀ {c i k : ℕ} (hc : c < K_eff) (hi : i < I.rowDims.sum) (hk : k < B_eff),
          readWitnessNat w (I.rowDims.length + c * st + 1 + i * B_eff + k) =
            intToNat (D ⟨c, hc⟩ ⟨i, hi⟩ ⟨k, hk⟩) := by
        intro c i k hc hi hk
        have hB_pos : 0 < B_eff := Nat.lt_of_le_of_lt (Nat.zero_le _) hk
        have hidx_lt : i * B_eff + k < I.rowDims.sum * B_eff := by
          calc i * B_eff + k < i * B_eff + B_eff := Nat.add_lt_add_left hk _
            _ = (i + 1) * B_eff := by rw [Nat.succ_mul]
            _ ≤ I.rowDims.sum * B_eff := Nat.mul_le_mul_right _ hi
        have hoff_lt : 1 + i * B_eff + k < st := by dsimp only [st]; omega
        have h := hread_blk hc hoff_lt
        rw [show I.rowDims.length + c * st + (1 + i * B_eff + k) =
            I.rowDims.length + c * st + 1 + i * B_eff + k by omega] at h
        rw [h]
        simp only [blk, hc, ↓reduceDIte]
        rw [List.getD_append _ _ _ _ (by
            simp only [List.length_append, List.length_cons, List.length_nil,
              List.length_map, List.length_range]; omega),
          List.getD_append_right _ _ _ _ (by simp; omega)]
        simp only [List.length_cons, List.length_nil]
        rw [show 1 + i * B_eff + k - (0 + 1) = i * B_eff + k by omega,
          List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx_lt,
          Option.map_some, Option.getD_some]
        have hdiv : (i * B_eff + k) / B_eff = i := by
          rw [mul_comm, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt hk, add_zero]
        have hmod : (i * B_eff + k) % B_eff = k := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
        simp only [hdiv, hmod, hi, hk, ↓reduceDIte]
      have hread_E : ∀ {c k j : ℕ} (hc : c < K_eff) (hk : k < B_eff) (hj : j < I.ambientDim),
          readWitnessNat w (I.rowDims.length + c * st + 1 + I.rowDims.sum * B_eff +
              k * I.ambientDim + j) =
            intToNat (E ⟨c, hc⟩ ⟨k, hk⟩ ⟨j, hj⟩) := by
        intro c k j hc hk hj
        have hn_p : 0 < I.ambientDim := Nat.lt_of_le_of_lt (Nat.zero_le _) hj
        have hidx_lt : k * I.ambientDim + j < B_eff * I.ambientDim := by
          calc k * I.ambientDim + j < k * I.ambientDim + I.ambientDim :=
                Nat.add_lt_add_left hj _
            _ = (k + 1) * I.ambientDim := by rw [Nat.succ_mul]
            _ ≤ B_eff * I.ambientDim := Nat.mul_le_mul_right _ hk
        have hoff_lt : 1 + I.rowDims.sum * B_eff + k * I.ambientDim + j < st := by
          dsimp only [st]; omega
        have h := hread_blk hc hoff_lt
        rw [show I.rowDims.length + c * st + (1 + I.rowDims.sum * B_eff + k * I.ambientDim + j) =
            I.rowDims.length + c * st + 1 + I.rowDims.sum * B_eff + k * I.ambientDim + j
            by omega] at h
        rw [h]
        simp only [blk, hc, ↓reduceDIte]
        rw [List.getD_append_right _ _ _ _ (by
            simp only [List.length_append, List.length_cons, List.length_nil,
              List.length_map, List.length_range]; omega),
          List.length_append, List.length_cons, List.length_nil, List.length_map,
          List.length_range,
          show 1 + I.rowDims.sum * B_eff + k * I.ambientDim + j -
              (0 + 1 + I.rowDims.sum * B_eff) = k * I.ambientDim + j by omega,
          List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx_lt,
          Option.map_some, Option.getD_some]
        have hdiv : (k * I.ambientDim + j) / I.ambientDim = k := by
          rw [mul_comm, Nat.mul_add_div hn_p, Nat.div_eq_of_lt hj, add_zero]
        have hmod : (k * I.ambientDim + j) % I.ambientDim = j := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
        simp only [hdiv, hmod, hk, hj, ↓reduceDIte]
      simp only [exactTaskFrontierVerifier, hWF_true, Bool.true_and, Bool.or_eq_true, hm_eq, hn_eq,
        hr_eq, hKeff_eq]
      right
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
      refine ⟨⟨fun u hu ↦ ?_, fun c hc ↦ ?_⟩, fun c hc i hi j hj ↦ ?_⟩
      · rw [hread_assign hu]; exact (assign ⟨u, hu⟩).2
      · rw [hst_eq, hread_Delta hc]; exact (hΔb ⟨c, hc⟩).1
      · rw [checkCellEntry_eq_true_iff]
        dsimp only
        rw [hm_eq, hn_eq, hr_eq, hBeff_eq, hst_eq, instTaskOfRow_eq, hread_Delta hc]
        obtain ⟨u, _, htask_eq, _⟩ := taskOfRow_lt_and_bounds I hi
        rw [htask_eq, hread_assign u.2]
        have hidx_ent : i * I.ambientDim + j < I.entries.length := by
          rw [hW'.2.2]
          calc i * I.ambientDim + j < i * I.ambientDim + I.ambientDim := Nat.add_lt_add_left hj _
            _ = (i + 1) * I.ambientDim := by rw [Nat.succ_mul]
            _ ≤ I.rowDims.sum * I.ambientDim := Nat.mul_le_mul_right _ hi
        have hnat_ent :
            natToInt (I.toNatList.getD (4 + I.rowDims.length + i * I.ambientDim + j) 0) =
            I.entries.getD (i * I.ambientDim + j) 0 := by
          rw [show 4 + I.rowDims.length + i * I.ambientDim + j =
            4 + I.rowDims.length + (i * I.ambientDim + j) by omega,
            toNatList_getD_entry I hidx_ent, natToInt_intToNat]
        have hfac_ij := congrArg (fun M : Matrix (Fin I.rowDims.sum) (Fin I.ambientDim) ℤ ↦
          M ⟨i, hi⟩ ⟨j, hj⟩) (hfac ⟨c, hc⟩)
        simp only [Matrix.smul_apply, smul_eq_mul, cellMaskedIntMat_apply, htask_eq, u.2,
          ↓reduceDIte, Matrix.mul_apply, Fin.eta] at hfac_ij
        have hlhs_eq : (if (assign u).1 = c then
            natToInt (I.toNatList.getD (4 + I.rowDims.length + i * I.ambientDim + j) 0) else 0) =
            if assign u = ⟨c, hc⟩ then I.entries.getD (i * I.ambientDim + j) 0 else 0 := by
          by_cases huc : assign u = ⟨c, hc⟩
          · simp only [huc, ↓reduceIte, hnat_ent]
          · have hne : (assign u).1 ≠ c := fun h ↦ huc (Fin.ext h)
            simp only [huc, hne, ↓reduceIte]
        rw [hlhs_eq, hfac_ij]
        calc ∑ k : Fin B_eff, D ⟨c, hc⟩ ⟨i, hi⟩ k * E ⟨c, hc⟩ k ⟨j, hj⟩
            = ∑ k ∈ Finset.range B_eff,
                if hk : k < B_eff then
                  D ⟨c, hc⟩ ⟨i, hi⟩ ⟨k, hk⟩ * E ⟨c, hc⟩ ⟨k, hk⟩ ⟨j, hj⟩
                else 0 := by
              rw [← Fin.sum_univ_eq_sum_range]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp [k.2]
          _ = ∑ k ∈ Finset.range B_eff,
                natToInt (readWitnessNat w (I.rowDims.length + c * st + 1 + i * B_eff + k)) *
                  natToInt (readWitnessNat w (I.rowDims.length + c * st + 1 +
                    I.rowDims.sum * B_eff + k * I.ambientDim + j)) := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hk_lt : k < B_eff := Finset.mem_range.mp hk
              simp only [hk_lt, ↓reduceDIte]
              rw [hread_D hc hi hk_lt, hread_E hc hk_lt hj, natToInt_intToNat, natToInt_intToNat]
  · rintro ⟨w, _, hV⟩
    simp only [exactTaskFrontierVerifier, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at hV
    rcases hV with ⟨hWF_true, hcase⟩
    have hW : I.IsWellFormed := (instWellFormed_eq_true_iff I).mp hWF_true
    have hW' := hW
    rw [LinearTaskFrontierInstance.isWellFormed_iff] at hW'
    rcases hcase with (hn0 | hr0) | ⟨⟨hAssign, hDelta⟩, hMat⟩
    · have hn : I.ambientDim = 0 := by
        rw [instNUn_eq_min] at hn0
        omega
      exact (exactTaskFrontier_mem_iff_cert I).mpr ⟨hW, Or.inl hn⟩
    · have hr : I.rowDims.sum = 0 := by
        rw [instRowSumUn_eq_min] at hr0
        omega
      exact (exactTaskFrontier_mem_iff_cert I).mpr ⟨hW, Or.inr (Or.inl hr)⟩
    · by_cases hn0 : I.ambientDim = 0
      · exact (exactTaskFrontier_mem_iff_cert I).mpr ⟨hW, Or.inl hn0⟩
      by_cases hr0 : I.rowDims.sum = 0
      · exact (exactTaskFrontier_mem_iff_cert I).mpr ⟨hW, Or.inr (Or.inl hr0)⟩
      have hn_pos : 1 ≤ I.ambientDim := Nat.pos_of_ne_zero hn0
      have hr_pos : 1 ≤ I.rowDims.sum := Nat.pos_of_ne_zero hr0
      rw [mem_exactTaskFrontierLanguage_iff]
      refine ⟨hW, ?_⟩
      have hm_eq := instM_eq I
      have hn_eq := instNUn_eq hW hr_pos
      have hr_eq := instRowSumUn_eq hW hn_pos
      have hKeff_eq := instKEffUn_eq I
      have hBeff_eq := instBEffUn_eq hW hn_pos hr_pos
      let K_eff := min I.adviceBudget I.rowDims.length
      let B_eff := min I.stateBound (min I.ambientDim I.rowDims.sum)
      let st := 1 + I.rowDims.sum * B_eff + B_eff * I.ambientDim
      have hst_eq : cellStride I = st := by
        rw [cellStride, hr_eq, hn_eq, hBeff_eq]
      simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq, hm_eq, hKeff_eq, hst_eq,
        hr_eq, hn_eq] at hAssign hDelta hMat
      let assign : Fin I.rowDims.length → Fin K_eff :=
        fun u ↦ ⟨readWitnessNat w u.1, hAssign u.1 u.2⟩
      let Δ : Fin K_eff → ℕ := fun c ↦ readWitnessNat w (I.rowDims.length + c.1 * st)
      let D : Fin K_eff → Matrix (Fin I.rowDims.sum) (Fin B_eff) ℤ := fun c i k ↦
        natToInt (readWitnessNat w (I.rowDims.length + c.1 * st + 1 + i.1 * B_eff + k.1))
      let E : Fin K_eff → Matrix (Fin B_eff) (Fin I.ambientDim) ℤ := fun c k j ↦
        natToInt (readWitnessNat w
          (I.rowDims.length + c.1 * st + 1 + I.rowDims.sum * B_eff + k.1 * I.ambientDim + j.1))
      have hΔ : ∀ c, 1 ≤ Δ c := fun c ↦ hDelta c.1 c.2
      have hfac : ∀ c : Fin K_eff, (Δ c : ℤ) • cellMaskedIntMat I assign c = D c * E c := by
        intro c
        ext i j
        have hcell := (checkCellEntry_eq_true_iff I w c.1 i.1 j.1).mp
          (hMat c.1 c.2 i.1 i.2 j.1 j.2)
        dsimp only at hcell
        rw [hm_eq, hn_eq, hr_eq, hBeff_eq, hst_eq, instTaskOfRow_eq] at hcell
        obtain ⟨u, _, htask_eq, _⟩ := taskOfRow_lt_and_bounds I i.2
        rw [htask_eq] at hcell
        have hidx_ent : i.1 * I.ambientDim + j.1 < I.entries.length := by
          rw [hW'.2.2]
          calc i.1 * I.ambientDim + j.1
              < i.1 * I.ambientDim + I.ambientDim := Nat.add_lt_add_left j.2 _
            _ = (i.1 + 1) * I.ambientDim := by rw [Nat.succ_mul]
            _ ≤ I.rowDims.sum * I.ambientDim := Nat.mul_le_mul_right _ i.2
        have hnat_ent :
            natToInt (I.toNatList.getD (4 + I.rowDims.length + i.1 * I.ambientDim + j.1) 0) =
            I.entries.getD (i.1 * I.ambientDim + j.1) 0 := by
          rw [show 4 + I.rowDims.length + i.1 * I.ambientDim + j.1 =
            4 + I.rowDims.length + (i.1 * I.ambientDim + j.1) by omega,
            toNatList_getD_entry I hidx_ent, natToInt_intToNat]
        have hlhs : (if readWitnessNat w u.1 = c.1 then
            natToInt (I.toNatList.getD (4 + I.rowDims.length + i.1 * I.ambientDim + j.1) 0)
            else 0) =
            if assign u = c then I.entries.getD (i.1 * I.ambientDim + j.1) 0 else 0 := by
          by_cases huc : assign u = c
          · have hval : readWitnessNat w u.1 = c.1 := congrArg Fin.val huc
            simp only [huc, hval, ↓reduceIte, hnat_ent]
          · have hval : readWitnessNat w u.1 ≠ c.1 := fun h ↦ huc (Fin.ext h)
            simp only [huc, hval, ↓reduceIte]
        rw [hlhs] at hcell
        rw [Matrix.smul_apply, smul_eq_mul, cellMaskedIntMat_apply]
        simp only [htask_eq, u.2, ↓reduceDIte, Fin.eta]
        rw [Matrix.mul_apply]
        dsimp only [D, E]
        exact hcell.trans (Fin.sum_univ_eq_sum_range (fun k' ↦
          natToInt (readWitnessNat w (I.rowDims.length + c.1 * st + 1 + i.1 * B_eff + k')) *
            natToInt (readWitnessNat w (I.rowDims.length + c.1 * st + 1 + I.rowDims.sum * B_eff +
              k' * I.ambientDim + j.1))) B_eff).symm
      have hKeff_pos : 1 ≤ K_eff := le_min hW'.2.1 hW'.1
      have hK_le : K_eff ≤ I.adviceBudget := min_le_left _ _
      let assign' : Fin I.rowDims.length → Fin I.adviceBudget :=
        fun u ↦ Fin.castLE hK_le (assign u)
      let P := partitionOfAdvice assign'
      refine (exactFrontier_le_iff_finpartition I.toLinearMaps hW'.2.1).mpr
        ⟨P, card_partitionOfAdvice_le assign', fun C hC ↦ ?_⟩
      obtain ⟨_, j, hj⟩ := (mem_parts_partitionOfAdvice_iff assign' C).mp hC
      have hj_lt : j.1 < K_eff := by
        have hne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hC)
        obtain ⟨u, hu⟩ := hne
        rw [hj, Finset.mem_filter] at hu
        have heq : j.1 = (assign u).1 := by
          have := congrArg Fin.val hu.2.symm
          simpa [assign'] using this
        rw [heq]
        exact (assign u).2
      let c : Fin K_eff := ⟨j.1, hj_lt⟩
      have hC_eq : C = Finset.univ.filter (fun u ↦ assign u = c) := by
        rw [hj]
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, assign',
          Fin.val_castLE, c]
      rw [hC_eq, stackedRank_eq_rank_cellMaskedIntMat I assign c]
      have hrank_Beff : ((cellMaskedIntMat I assign c).map ((↑) : ℤ → ℝ)).rank ≤ B_eff :=
        rank_le_of_int_factor (cellMaskedIntMat I assign c) B_eff (hΔ c) (hfac c)
      exact hrank_Beff.trans (min_le_left _ _)

end ExactNP

/-! ### Section 2: Polynomial-Time Disjoint-Coordinate Decider (`cor:nphard`) -/

section DisjointCoordNP

private lemma filter_range_length_eq_sum_range (N : ℕ) (p : ℕ → Bool) :
    ((List.range N).filter p).length = ∑ i ∈ Finset.range N, if p i = true then 1 else 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.filter_append, List.length_append, Finset.sum_range_succ, ih]
    cases h : p N <;> simp [h]

private def disjointCoordDecider (I : LinearTaskFrontierInstance) : Bool :=
  let m := instM I
  let rSumBin := instRowSumBin I
  let nBin := I.toNatList.getD 0 0
  let rSum := instRowSumUn I
  let n := instNUn I
  let eLen := instEntriesLen I
  instWellFormed I && decide (2 ≤ m) &&
    (decide (rSumBin = 0) ||
      (decide (nBin ≠ 0) &&
        ((List.range eLen).all fun idx ↦
          let v := I.toNatList.getD (4 + m + idx) 0
          decide (v = 0) || decide (v = 2)) &&
        ((List.range rSum).all fun r ↦
          decide (((List.range n).filter fun j ↦
            decide (I.toNatList.getD (4 + m + r * n + j) 0 = 2)).length = 1)) &&
        ((List.range n).all fun j ↦
          decide (((List.range rSum).filter fun r ↦
            decide (I.toNatList.getD (4 + m + r * n + j) 0 = 2)).length ≤ 1))))

private lemma ite_decide_intToNat_eq_two (I : LinearTaskFrontierInstance) {r j : ℕ}
    (hr : r < I.rowDims.sum) (hj : j < I.ambientDim)
    (hW : I.entries.length = I.rowDims.sum * I.ambientDim) :
    (if decide (I.toNatList.getD (4 + I.rowDims.length + r * I.ambientDim + j) 0 = 2) = true
      then (1 : ℕ) else 0) =
      if I.entries.getD (r * I.ambientDim + j) 0 = 1 then 1 else 0 := by
  have hidx : r * I.ambientDim + j < I.entries.length := by
    rw [hW]
    calc r * I.ambientDim + j < r * I.ambientDim + I.ambientDim := Nat.add_lt_add_left hj _
      _ = (r + 1) * I.ambientDim := by rw [Nat.succ_mul]
      _ ≤ I.rowDims.sum * I.ambientDim := Nat.mul_le_mul_right _ hr
  have hnat : I.toNatList.getD (4 + I.rowDims.length + r * I.ambientDim + j) 0 =
      intToNat (I.entries.getD (r * I.ambientDim + j) 0) := by
    rw [show 4 + I.rowDims.length + r * I.ambientDim + j =
      4 + I.rowDims.length + (r * I.ambientDim + j) by omega,
      toNatList_getD_entry I hidx]
  rw [hnat]
  have h_iff : intToNat (I.entries.getD (r * I.ambientDim + j) 0) = 2 ↔
      I.entries.getD (r * I.ambientDim + j) 0 = 1 :=
    ⟨fun h2 ↦ intToNat_injective (h2.trans intToNat_one.symm), fun h1 ↦ h1 ▸ intToNat_one⟩
  by_cases h1 : I.entries.getD (r * I.ambientDim + j) 0 = 1
  · simp only [h1, intToNat_one, decide_true, ↓reduceIte]
  · simp only [h1, mt h_iff.mp h1, decide_false, Bool.false_eq_true, ↓reduceIte]

private lemma disjointCoordDecider_eq_true_iff (I : LinearTaskFrontierInstance) :
    disjointCoordDecider I = true ↔ I.IsWellFormed ∧ I.IsDisjointCoord := by
  have hget0 := toNatList_getD_0 I
  simp only [disjointCoordDecider, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.mem_range, instWellFormed_eq_true_iff,
    instM_eq, instRowSumBin_eq, instEntriesLen_eq, hget0, ne_eq]
  constructor
  · rintro ⟨⟨hW, hm2⟩, hr0 | ⟨⟨⟨hn0, hent⟩, hrow⟩, hcol⟩⟩
    · refine ⟨hW, ?_⟩
      rw [LinearTaskFrontierInstance.isDisjointCoord_def]
      refine ⟨hm2, ?_, ?_, ?_⟩
      · intro z hz
        rw [List.mem_iff_getElem] at hz
        obtain ⟨k, hk, _⟩ := hz
        have hlen : I.entries.length = 0 := by
          rw [LinearTaskFrontierInstance.isWellFormed_iff] at hW
          rw [hW.2.2, hr0, zero_mul]
        omega
      · intro r hr; omega
      · intro j _; simp [hr0]
    · have hn_pos : 1 ≤ I.ambientDim := Nat.pos_of_ne_zero hn0
      by_cases hr0' : I.rowDims.sum = 0
      · refine ⟨hW, ?_⟩
        rw [LinearTaskFrontierInstance.isDisjointCoord_def]
        refine ⟨hm2, ?_, ?_, ?_⟩
        · intro z hz
          rw [List.mem_iff_getElem] at hz
          obtain ⟨k, hk, _⟩ := hz
          have hlen : I.entries.length = 0 := by
            rw [LinearTaskFrontierInstance.isWellFormed_iff] at hW
            rw [hW.2.2, hr0', zero_mul]
          omega
        · intro r hr; omega
        · intro j _; simp [hr0']
      have hr_pos : 1 ≤ I.rowDims.sum := Nat.pos_of_ne_zero hr0'
      have hn_eq := instNUn_eq hW hr_pos
      have hr_eq := instRowSumUn_eq hW hn_pos
      rw [hn_eq, hr_eq] at hrow hcol
      have hW' := hW
      rw [LinearTaskFrontierInstance.isWellFormed_iff] at hW'
      refine ⟨hW, ?_⟩
      rw [LinearTaskFrontierInstance.isDisjointCoord_def]
      refine ⟨hm2, ?_, ?_, ?_⟩
      · intro z hz
        rw [List.mem_iff_getElem] at hz
        obtain ⟨idx, hidx, rfl⟩ := hz
        have h := hent idx hidx
        rw [toNatList_getD_entry I hidx] at h
        have hget : I.entries.getD idx 0 = I.entries[idx]'hidx := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
        rw [hget] at h
        rcases h with h0 | h2
        · left
          exact intToNat_injective (h0.trans intToNat_zero.symm)
        · right
          exact intToNat_injective (h2.trans intToNat_one.symm)
      · intro r hr
        have h := hrow r hr
        rw [filter_range_length_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at h
        calc (∑ j : Fin I.ambientDim,
              if I.entries.getD (r * I.ambientDim + j.1) 0 = 1 then 1 else 0)
            = ∑ j : Fin I.ambientDim,
                if decide (I.toNatList.getD (4 + I.rowDims.length + r * I.ambientDim + j.1) 0 = 2) =
                  true then 1 else 0 :=
              Finset.sum_congr rfl fun j _ ↦
                (ite_decide_intToNat_eq_two I hr j.2 hW'.2.2).symm
          _ = 1 := h
      · intro j hj
        have h := hcol j hj
        rw [filter_range_length_eq_sum_range] at h
        calc (∑ r ∈ Finset.range I.rowDims.sum,
              if I.entries.getD (r * I.ambientDim + j) 0 = 1 then 1 else 0)
            = ∑ r ∈ Finset.range I.rowDims.sum,
                if decide (I.toNatList.getD (4 + I.rowDims.length + r * I.ambientDim + j) 0 = 2) =
                  true then 1 else 0 :=
              Finset.sum_congr rfl fun r hr ↦
                (ite_decide_intToNat_eq_two I (Finset.mem_range.mp hr) hj hW'.2.2).symm
          _ ≤ 1 := h
  · rintro ⟨hW, hD⟩
    rw [LinearTaskFrontierInstance.isDisjointCoord_def] at hD
    rcases hD with ⟨hm2, hent, hrow, hcol⟩
    have hW' := hW
    rw [LinearTaskFrontierInstance.isWellFormed_iff] at hW'
    refine ⟨⟨hW, hm2⟩, ?_⟩
    by_cases hr0 : I.rowDims.sum = 0
    · exact Or.inl hr0
    · right
      have hr_pos : 1 ≤ I.rowDims.sum := Nat.pos_of_ne_zero hr0
      have hn_pos : 1 ≤ I.ambientDim := by
        by_contra! h0
        have hn0 : I.ambientDim = 0 := by omega
        have h0sum := hrow 0 hr_pos
        have hfin : (Finset.univ : Finset (Fin I.ambientDim)) = ∅ := by
          ext j; exact absurd j.2 (by omega)
        simp [hfin] at h0sum
      have hn_eq := instNUn_eq hW hr_pos
      have hr_eq := instRowSumUn_eq hW hn_pos
      rw [hn_eq, hr_eq]
      refine ⟨⟨⟨Nat.ne_of_gt hn_pos, fun idx hidx ↦ ?_⟩, fun r hr ↦ ?_⟩, fun j hj ↦ ?_⟩
      · rw [toNatList_getD_entry I hidx]
        have hmem : I.entries.getD idx 0 ∈ I.entries := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
          exact List.getElem_mem hidx
        rcases hent _ hmem with h0 | h1
        · left; rw [h0, intToNat_zero]
        · right; rw [h1, intToNat_one]
      · rw [filter_range_length_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
        calc (∑ j : Fin I.ambientDim,
              if decide (I.toNatList.getD (4 + I.rowDims.length + r * I.ambientDim + j.1) 0 = 2) =
                true then 1 else 0)
            = ∑ j : Fin I.ambientDim,
                if I.entries.getD (r * I.ambientDim + j.1) 0 = 1 then 1 else 0 :=
              Finset.sum_congr rfl fun j _ ↦ ite_decide_intToNat_eq_two I hr j.2 hW'.2.2
          _ = 1 := hrow r hr
      · rw [filter_range_length_eq_sum_range]
        calc (∑ r ∈ Finset.range I.rowDims.sum,
              if decide (I.toNatList.getD (4 + I.rowDims.length + r * I.ambientDim + j) 0 = 2) =
                true then 1 else 0)
            = ∑ r ∈ Finset.range I.rowDims.sum,
                if I.entries.getD (r * I.ambientDim + j) 0 = 1 then 1 else 0 :=
              Finset.sum_congr rfl fun r hr ↦
                ite_decide_intToNat_eq_two I (Finset.mem_range.mp hr) hj hW'.2.2
          _ ≤ 1 := hcol j hj

private lemma disjointCoordDecider_poly :
    ComputableInPolyTime encodeBinaryTaskFrontier encodeBool disjointCoordDecider := by
  let hWF := instWellFormed_poly
  let hm2 := ple (pnat 2) instM_poly
  let hr0 := peqB instRowSumBin_poly (pbin 0)
  let hn0 := (peqB (instListAt (computableInPolyTime_id encodeBinaryTaskFrontier) (pnat 0))
    (pbin 0)).not
  let hv := instListAt pfst (padd (padd (pnat 4) (pfst.comp instM_poly)) psnd)
  let hent := instEntriesLen_poly.forall_lt ((peqB hv (pbin 0)).or (peqB hv (pbin 2)))
  let hrowEntry := instListAt (pfst.comp pfst)
    (padd (padd (padd (pnat 4) ((pfst.comp pfst).comp instM_poly))
      (pmul (pfst.comp psnd) ((pfst.comp pfst).comp instNUn_poly))) psnd)
  let hrowCount := (pfst.comp instNUn_poly).count_lt (peqB hrowEntry (pbin 2))
  let hrow := instRowSumUn_poly.forall_lt (peq hrowCount (pnat 1))
  let hcolEntry := instListAt (pfst.comp pfst)
    (padd (padd (padd (pnat 4) ((pfst.comp pfst).comp instM_poly))
      (pmul psnd ((pfst.comp pfst).comp instNUn_poly))) (pfst.comp psnd))
  let hcolCount := (pfst.comp instRowSumUn_poly).count_lt (peqB hcolEntry (pbin 2))
  let hcol := instNUn_poly.forall_lt (ple hcolCount (pnat 1))
  exact ((hWF.and hm2).and (hr0.or (((hn0.and hent).and hrow).and hcol))).of_eq fun _ ↦ rfl

/-- Exact $\mathrm{NP}$ membership for the disjoint-coordinate restriction
`disjointCoordTaskFrontierLanguage` (`cor:nphard`, NP containment). -/
theorem disjointCoordTaskFrontierLanguage_inNP :
    InNP encodeBinaryTaskFrontier disjointCoordTaskFrontierLanguage := by
  have hP : InP encodeBinaryTaskFrontier
      {I : LinearTaskFrontierInstance | disjointCoordDecider I = true} :=
    InP.of_bool_computableInPolyTime disjointCoordDecider disjointCoordDecider_poly
  have hSet : disjointCoordTaskFrontierLanguage =
      exactTaskFrontierLanguage ∩
        {I : LinearTaskFrontierInstance | disjointCoordDecider I = true} := by
    ext I
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, disjointCoordDecider_eq_true_iff,
      mem_exactTaskFrontierLanguage_iff, mem_disjointCoordTaskFrontierLanguage_iff]
    tauto
  rw [hSet]
  exact exactTaskFrontierLanguage_inNP.inter_inP hP

end DisjointCoordNP

end Papers.arxiv_2609_21523
