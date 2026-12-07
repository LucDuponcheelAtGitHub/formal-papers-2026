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
public import Papers.arxiv_2609_21523.ComplexityRank
public import PaperLib.Computability.Complexity.BinaryNat

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Witness Tape Parser and Task-Frontier Instance Extractors

Provides the polynomial-time witness parser and `LinearTaskFrontierInstance` field extractors
used to construct the $\mathrm{NP}$ verifier for Corollary 2.5 (`cor:nphard`) of Katende
(arXiv:2609.21523v2):

- `readWitnessNat`: polynomial-time reader extracting the `idx`-th binary natural number from an
  arbitrary witness tape `w : List Bool` without validating list formatting, agreeing with
  `ws.getD idx 0` on `encodeBinaryNatList ws`.
- `codeIsNeg`, `codeAbs`: polynomial-time sign-magnitude extractors on zigzag integer codes.
- `instM`, `instEntriesLen`, `instRowDims`, `instRowSumBin`, `instWellFormed`, `instNUn`,
  `instRowSumUn`, `instKEffUn`, `instBEffUn`, `instTaskOfRow`: polynomial-time extractors on
  `encodeBinaryTaskFrontier`.

## Source correspondence

- `main.tex` (arXiv:2609.21523v2): Corollary 2.5 (`cor:nphard`,
  L225–235).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21523

open Computability

/-! ### Section 1: Polynomial-Time Combinators and Witness Reader -/

section WitnessReader

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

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

private lemma psub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pdiv {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma ple {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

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

private lemma ptoBin {α αΓ : Type} {ea : α → List αΓ} {f : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea encodeBinaryNat f :=
  hf.comp computableInPolyTime_unaryToBinaryNat

/-- Count of delimiter pairs strictly before bit-pair index `p` in `w`. -/
private def witnessElemIdx (w : List Bool) (p : ℕ) : ℕ :=
  ((List.range p).filter fun q ↦ !(w.getD (2 * q) false)).length

/-- Extracts payload bit `2 * p + 1` whenever pair `p` belongs to entry `idx`. -/
private def witnessPickPair (w : List Bool) (idx p : ℕ) : List Bool :=
  if w.getD (2 * p) false && decide (witnessElemIdx w p = idx) then
    [w.getD (2 * p + 1) false]
  else []

/-- Parses the `idx`-th binary natural number from an arbitrary witness tape `w : List Bool`. -/
def readWitnessNat (w : List Bool) (idx : ℕ) : ℕ :=
  natOfBits ((List.range (w.length / 2)).flatMap (witnessPickPair w idx))

private lemma enc_len_props_loc (ds : List ℕ) : (encodeBinaryNatList ds).length % 2 = 0 ∧
    ∀ d, (encodeBinaryNatList (d :: ds)).length / 2 =
      (encodeBinaryNat d).length + 1 + (encodeBinaryNatList ds).length / 2 := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := fun bs ↦ by
    induction bs with | nil => rfl | cons _ _ ih => simp; omega
  have hev : ∀ l, (encodeBinaryNatList l).length % 2 = 0 := fun l ↦ by
    induction l with | nil => simp | cons d ds ih =>
      rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]; simp; omega
  exact ⟨hev ds, fun d ↦ by
    have := hev ds; rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]
    simp; omega⟩

private lemma getD_enc_cons_loc (d : ℕ) (ds : List ℕ) (p : ℕ) :
    (p < (encodeBinaryNat d).length →
      (encodeBinaryNatList (d :: ds)).getD (2 * p) false = true ∧
      (encodeBinaryNatList (d :: ds)).getD (2 * p + 1) false = (encodeBinaryNat d).getD p false) ∧
    (encodeBinaryNatList (d :: ds)).getD (2 * (encodeBinaryNat d).length) false = false ∧
    (encodeBinaryNatList (d :: ds)).getD (2 * (encodeBinaryNat d).length + 1) false = false ∧
    ((encodeBinaryNatList (d :: ds)).getD (2 * ((encodeBinaryNat d).length + 1 + p)) false =
      (encodeBinaryNatList ds).getD (2 * p) false) ∧
    ((encodeBinaryNatList (d :: ds)).getD (2 * ((encodeBinaryNat d).length + 1 + p) + 1) false =
      (encodeBinaryNatList ds).getD (2 * p + 1) false) := by
  have haux : ∀ (bs r : List Bool) (q : ℕ),
      (q < bs.length → (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q) false = true ∧
        (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q + 1) false = bs.getD q false) ∧
      (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * bs.length + q) false = r.getD q false := by
    intro bs r; induction bs with
    | nil => intro q; exact ⟨fun h ↦ by simp at h, by simp⟩
    | cons b bs ih =>
      intro q; refine ⟨fun hq ↦ ?_, ?_⟩
      · cases q with | zero => simp | succ q' =>
          simpa [show 2 * (q' + 1) = 2 * q' + 2 by omega,
            show 2 * (q' + 1) + 1 = (2 * q' + 1) + 2 by omega] using (ih q').1 (by simpa using hq)
      · simpa [show 2 * (bs.length + 1) + q = (2 * bs.length + q) + 2 by omega] using (ih q).2
  rw [encodeBinaryNatList_cons, List.append_assoc]
  have h0 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) 0).2
  have h1 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) 1).2
  have hr1 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) (2 * p + 2)).2
  have hr2 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) (2 * p + 3)).2
  refine ⟨(haux _ _ p).1, by simpa using h0, by simpa using h1,
    by simpa [show 2 * ((encodeBinaryNat d).length + 1 + p) =
      2 * (encodeBinaryNat d).length + (2 * p + 2) by omega] using hr1,
    by simpa [show 2 * ((encodeBinaryNat d).length + 1 + p) + 1 =
      2 * (encodeBinaryNat d).length + (2 * p + 3) by omega] using hr2⟩

private lemma list_range_add_loc (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with | zero => simp | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]

private lemma witnessElemIdx_cons_lt (d : ℕ) (ds : List ℕ) (p : ℕ)
    (hp : p ≤ (encodeBinaryNat d).length) :
    witnessElemIdx (encodeBinaryNatList (d :: ds)) p = 0 := by
  rw [witnessElemIdx, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro q hq
  rw [((getD_enc_cons_loc d ds q).1 (by have := List.mem_range.mp hq; omega)).1]
  simp

private lemma witnessElemIdx_cons_shift (d : ℕ) (ds : List ℕ) (q : ℕ) :
    witnessElemIdx (encodeBinaryNatList (d :: ds)) ((encodeBinaryNat d).length + 1 + q) =
      1 + witnessElemIdx (encodeBinaryNatList ds) q := by
  let m := (encodeBinaryNat d).length
  let f (r : ℕ) := !((encodeBinaryNatList (d :: ds)).getD (2 * r) false)
  have h1 : ((List.range m).filter f).length = 0 := witnessElemIdx_cons_lt d ds m le_rfl
  have h2 : ([m].filter f).length = 1 := by
    simp only [List.filter_cons, List.filter_nil, f, m, (getD_enc_cons_loc d ds 0).2.1,
      Bool.not_false]; rfl
  have h3 : (((List.range q).map (m + 1 + ·)).filter f).length =
      witnessElemIdx (encodeBinaryNatList ds) q := by
    rw [witnessElemIdx, List.filter_map, List.length_map]; congr 1
    exact List.filter_congr fun r _ ↦ by
      dsimp only [Function.comp_def, f, m]; rw [(getD_enc_cons_loc d ds r).2.2.2.1]
  change ((List.range (m + 1 + q)).filter f).length = _
  rw [list_range_add_loc (m + 1), List.range_succ, List.filter_append, List.filter_append,
    List.length_append, List.length_append, h1, h2, h3]

theorem readWitnessNat_encodeBinaryNatList (ws : List ℕ) (idx : ℕ) :
    readWitnessNat (encodeBinaryNatList ws) idx = ws.getD idx 0 := by
  rw [readWitnessNat]
  suffices hbits : (List.range ((encodeBinaryNatList ws).length / 2)).flatMap
      (witnessPickPair (encodeBinaryNatList ws) idx) = encodeBinaryNat (ws.getD idx 0) by
    rw [hbits, natOfBits_encodeBinaryNat]
  induction ws generalizing idx with
  | nil => simp
  | cons d ds ih =>
    let m := (encodeBinaryNat d).length
    let B := (encodeBinaryNatList ds).length / 2
    let L := encodeBinaryNatList (d :: ds)
    rw [(enc_len_props_loc ds).2 d, list_range_add_loc (m + 1), List.range_succ,
      List.flatMap_append, List.flatMap_append]
    have hmid : [m].flatMap (witnessPickPair L idx) = [] := by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, witnessPickPair, L, m,
        (getD_enc_cons_loc d ds 0).2.1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases idx with
    | zero =>
      have hpre : (List.range m).flatMap (witnessPickPair L 0) = encodeBinaryNat d := by
        have hrb : encodeBinaryNat d =
            (List.range m).map fun p ↦ (encodeBinaryNat d).getD p false :=
          List.ext_getElem (by simp [m]) fun p hp _ ↦ by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [m] using hp)]
        have h1 : (List.range m).flatMap (witnessPickPair L 0) =
            (List.range m).flatMap fun p ↦ [(encodeBinaryNat d).getD p false] :=
          List.flatMap_congr fun p hp ↦ by
            have hpm : p < m := List.mem_range.mp hp
            simp only [witnessPickPair, L, ((getD_enc_cons_loc d ds p).1 hpm).1,
              witnessElemIdx_cons_lt d ds p (by omega), decide_true, Bool.and_self, ↓reduceIte,
              ((getD_enc_cons_loc d ds p).1 hpm).2]
        have h2 : ∀ l : List ℕ, l.flatMap (fun p ↦ [(encodeBinaryNat d).getD p false]) =
            l.map fun p ↦ (encodeBinaryNat d).getD p false := fun l ↦ by
          induction l with | nil => rfl | cons _ _ ihx =>
            simp only [List.flatMap_cons, List.map_cons, List.singleton_append, ihx]
        exact h1.trans ((h2 (List.range m)).trans hrb.symm)
      have hpost : ((List.range B).map (m + 1 + ·)).flatMap (witnessPickPair L 0) = [] := by
        rw [List.flatMap_map, List.flatMap_eq_nil_iff]; intro q _
        dsimp only [Function.comp_def, witnessPickPair, L, m]
        rw [witnessElemIdx_cons_shift]; simp
      rw [hpre, hmid, hpost, List.append_nil, List.append_nil]; rfl
    | succ idx' =>
      have hpre : (List.range m).flatMap (witnessPickPair L (idx' + 1)) = [] := by
        rw [List.flatMap_eq_nil_iff]; intro p hp
        have hpm : p < m := List.mem_range.mp hp
        dsimp only [witnessPickPair, L]
        rw [witnessElemIdx_cons_lt d ds p (by omega)]; simp
      have hpost : ((List.range B).map (m + 1 + ·)).flatMap (witnessPickPair L (idx' + 1)) =
          (List.range B).flatMap (witnessPickPair (encodeBinaryNatList ds) idx') := by
        rw [List.flatMap_map]; refine List.flatMap_congr fun q _ ↦ ?_
        dsimp only [Function.comp_def, witnessPickPair, L, m]
        rw [(getD_enc_cons_loc d ds q).2.2.2.1, (getD_enc_cons_loc d ds q).2.2.2.2,
          witnessElemIdx_cons_shift]
        simp [show (1 + witnessElemIdx (encodeBinaryNatList ds) q = idx' + 1) ↔
          (witnessElemIdx (encodeBinaryNatList ds) q = idx') by omega]
      rw [hpre, hmid, hpost, List.nil_append, List.nil_append, ih idx']; rfl

theorem computableInPolyTime_readWitnessNat :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) encodeBinaryNat
      (fun p ↦ readWitnessNat p.1 p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) unaryUnit
  let encP := encodeProdList enc unaryUnit
  have hB : ComputableInPolyTime enc unaryUnit (fun p : List Bool × ℕ ↦ p.1.length / 2) :=
    pdiv (pfst.comp (computableInPolyTime_length (id : List Bool → List Bool))) (pnat 2)
  have hW : ComputableInPolyTime encP id (fun q : (List Bool × ℕ) × ℕ ↦ q.1.1) := pfst.comp pfst
  have helemIdx : ComputableInPolyTime encP unaryUnit
      (fun q : (List Bool × ℕ) × ℕ ↦ witnessElemIdx q.1.1 q.2) :=
    psnd.count_lt (pgetD (pfst.comp hW) (pmul (pnat 2) psnd)).not
  have hcond := (pgetD hW (pmul (pnat 2) psnd)).and (peq helemIdx (pfst.comp psnd))
  have hbit := pgetD hW (padd (pmul (pnat 2) psnd) (pnat 1))
  have hbits := hB.build_flatMap_bool
    (ComputableInPolyTime.ite hcond (hbit.comp computableInPolyTime_list_encodeBool_to_list)
      (pconst []))
  have hnatOfBits : ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat natOfBits :=
    computableInPolyTime_stripTrailingFalse.reencode fun L ↦
      (stripTrailingFalse_eq_encodeBinaryNat L).symm
  exact (hbits.comp hnatOfBits).of_eq fun _ ↦ rfl

end WitnessReader

/-! ### Section 2: Sign-Magnitude Helpers and Instance Extractors -/

section Helpers

/-- Sign bit (`true` iff negative) of zigzag integer code `z`. -/
def codeIsNeg (z : ℕ) : Bool := decide (z % 2 = 1)

/-- Absolute value `(z + 1) / 2` decoded from zigzag integer code `z`. -/
def codeAbs (z : ℕ) : ℕ := z / 2 + if z % 2 = 1 then 1 else 0

theorem natToInt_eq_sign_abs (z : ℕ) :
    natToInt z = if codeIsNeg z then -(codeAbs z : ℤ) else (codeAbs z : ℤ) := by
  rw [natToInt_def, codeIsNeg, codeAbs]
  rcases Nat.mod_two_eq_zero_or_one z with h | h <;> simp [h]

theorem computableInPolyTime_codeIsNeg :
    ComputableInPolyTime encodeBinaryNat encodeBool codeIsNeg :=
  computableInPolyTime_modTwo_binary

theorem computableInPolyTime_codeAbs :
    ComputableInPolyTime encodeBinaryNat encodeBinaryNat codeAbs :=
  (paddB computableInPolyTime_divTwo_binary
    (ComputableInPolyTime.ite computableInPolyTime_modTwo_binary (pbin 1) (pbin 0))).of_eq
    fun z ↦ by simp [codeAbs]

lemma toNatList_getD_0 (I : LinearTaskFrontierInstance) :
    I.toNatList.getD 0 0 = I.ambientDim := by
  simp [LinearTaskFrontierInstance.toNatList_def]

lemma toNatList_getD_1 (I : LinearTaskFrontierInstance) :
    I.toNatList.getD 1 0 = I.adviceBudget := by
  simp [LinearTaskFrontierInstance.toNatList_def]

lemma toNatList_getD_2 (I : LinearTaskFrontierInstance) :
    I.toNatList.getD 2 0 = I.stateBound := by
  simp [LinearTaskFrontierInstance.toNatList_def]

lemma toNatList_getD_3 (I : LinearTaskFrontierInstance) :
    I.toNatList.getD 3 0 = I.rowDims.length := by
  simp [LinearTaskFrontierInstance.toNatList_def]

lemma toNatList_getD_entry (I : LinearTaskFrontierInstance) {idx : ℕ}
    (hidx : idx < I.entries.length) :
    I.toNatList.getD (4 + I.rowDims.length + idx) 0 = intToNat (I.entries.getD idx 0) := by
  have h1 : ([I.ambientDim, I.adviceBudget, I.stateBound, I.rowDims.length] ++
      I.rowDims).length = 4 + I.rowDims.length := by simp; omega
  rw [LinearTaskFrontierInstance.toNatList_def, List.getD_append_right _ _ _ _ (by rw [h1]; omega),
    h1, show 4 + I.rowDims.length + idx - (4 + I.rowDims.length) = idx by omega,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx, Option.map_some,
    Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]

private lemma filter_range_lt_const {N k : ℕ} (hk : k ≤ N) :
    ((List.range N).filter (fun i ↦ decide (i < k))).length = k := by
  induction N with
  | zero => simp [show k = 0 by omega]
  | succ N ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases hkN : k ≤ N
    · simp [show decide (N < k) = false from decide_eq_false (by omega), ih hkN]
    · have hEq : k = N + 1 := by omega
      subst hEq
      have hself : (List.range N).filter (fun i ↦ decide (i ≤ N)) = List.range N :=
        List.filter_eq_self.mpr fun i hi ↦ decide_eq_true (by
          have := List.mem_range.mp hi; omega)
      have hfilt : (List.range N).filter (fun i ↦ decide (i < N + 1)) = List.range N := by
        simpa [Nat.lt_succ_iff] using hself
      rw [hfilt, List.length_range]
      simp

/-- Task count `I.rowDims.length` extracted in unary directly from `I.toNatList`. -/
def instM (I : LinearTaskFrontierInstance) : ℕ :=
  ((List.range I.toNatList.length).filter (fun i ↦ decide (i < I.toNatList.getD 3 0))).length

lemma instM_eq (I : LinearTaskFrontierInstance) : instM I = I.rowDims.length := by
  rw [instM, toNatList_getD_3]
  have hle : I.rowDims.length ≤ I.toNatList.length := by
    rw [LinearTaskFrontierInstance.toNatList_def]
    simp; omega
  exact filter_range_lt_const hle

/-- Matrix entry list length extracted directly from `I.toNatList`. -/
def instEntriesLen (I : LinearTaskFrontierInstance) : ℕ :=
  I.toNatList.length - (4 + instM I)

lemma instEntriesLen_eq (I : LinearTaskFrontierInstance) :
    instEntriesLen I = I.entries.length := by
  rw [instEntriesLen, instM_eq, LinearTaskFrontierInstance.toNatList_def]
  simp; omega

/-- Row dimension list extracted directly from `I.toNatList`. -/
def instRowDims (I : LinearTaskFrontierInstance) : List ℕ :=
  (List.range (instM I)).map (fun i ↦ I.toNatList.getD (4 + i) 0)

lemma instRowDims_eq (I : LinearTaskFrontierInstance) : instRowDims I = I.rowDims := by
  rw [instRowDims, instM_eq]
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range, LinearTaskFrontierInstance.toNatList_def,
    List.getD_eq_getElem?_getD, List.append_assoc]
  have hpre : ([I.ambientDim, I.adviceBudget, I.stateBound, I.rowDims.length] : List ℕ).length =
      4 := rfl
  rw [List.getElem?_append_right (by rw [hpre]; omega), hpre, show 4 + i - 4 = i by omega,
    List.getElem?_append_left hi, List.getElem?_eq_getElem hi, Option.getD_some]

/-- Total stacked row dimension extracted directly from `I.toNatList`. -/
def instRowSumBin (I : LinearTaskFrontierInstance) : ℕ := (instRowDims I).sum

lemma instRowSumBin_eq (I : LinearTaskFrontierInstance) :
    instRowSumBin I = I.rowDims.sum := by
  rw [instRowSumBin, instRowDims_eq]

theorem toNatList_poly :
    ComputableInPolyTime encodeBinaryTaskFrontier encodeBinaryNatList
      LinearTaskFrontierInstance.toNatList :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun I ↦
    (encodeBinaryTaskFrontier_def I).symm

private lemma instListAt {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → LinearTaskFrontierInstance} {idx : α → ℕ}
    (hfI : ComputableInPolyTime ea encodeBinaryTaskFrontier fI)
    (hidx : ComputableInPolyTime ea unaryUnit idx) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ (fI x).toNatList.getD (idx x) 0) :=
  ((hfI.comp toNatList_poly).prodMk hidx).comp computableInPolyTime_getD_binaryNatList

theorem instM_poly :
    ComputableInPolyTime encodeBinaryTaskFrontier unaryUnit instM := by
  have hLen := toNatList_poly.comp computableInPolyTime_length_binaryNatList
  have hmVal := instListAt (computableInPolyTime_id encodeBinaryTaskFrontier) (pnat 3)
  exact hLen.count_lt (pltB (ptoBin psnd) (pfst.comp hmVal))

theorem instEntriesLen_poly :
    ComputableInPolyTime encodeBinaryTaskFrontier unaryUnit instEntriesLen :=
  psub (toNatList_poly.comp computableInPolyTime_length_binaryNatList) (padd (pnat 4) instM_poly)

theorem instRowDims_poly :
    ComputableInPolyTime encodeBinaryTaskFrontier encodeBinaryNatList instRowDims :=
  instM_poly.build_binaryNatList (instListAt pfst (padd (pnat 4) psnd))

theorem instRowSumBin_poly :
    ComputableInPolyTime encodeBinaryTaskFrontier encodeBinaryNat instRowSumBin :=
  instRowDims_poly.comp computableInPolyTime_sum_binaryNatList

/-- Boolean well-formedness checker computed directly from `I.toNatList`. -/
def instWellFormed (I : LinearTaskFrontierInstance) : Bool :=
  decide (1 ≤ instM I) && decide (0 < I.toNatList.getD 1 0) &&
    decide (instRowSumBin I * I.toNatList.getD 0 0 = instEntriesLen I)

lemma instWellFormed_eq_true_iff (I : LinearTaskFrontierInstance) :
    instWellFormed I = true ↔ I.IsWellFormed := by
  simp only [instWellFormed, Bool.and_eq_true, decide_eq_true_eq, instM_eq, instRowSumBin_eq,
    instEntriesLen_eq, LinearTaskFrontierInstance.isWellFormed_iff, toNatList_getD_0,
    toNatList_getD_1]
  omega

theorem instWellFormed_poly :
    ComputableInPolyTime encodeBinaryTaskFrontier encodeBool instWellFormed :=
  (ple (pnat 1) instM_poly).and
    (pltB (pbin 0) (instListAt (computableInPolyTime_id encodeBinaryTaskFrontier) (pnat 1)))
    |>.and (peqB (pmulB instRowSumBin_poly
      (instListAt (computableInPolyTime_id encodeBinaryTaskFrontier) (pnat 0)))
      (ptoBin instEntriesLen_poly))

/-- Unary count `min target bound` computed by counting `i < bound` satisfying `i < target`. -/
def countLtBin (bound : ℕ) (target : ℕ) : ℕ :=
  ((List.range bound).filter fun i ↦ decide (i < target)).length

lemma countLtBin_eq_min (bound target : ℕ) :
    countLtBin bound target = min target bound := by
  rw [countLtBin]
  induction bound with
  | zero => simp
  | succ b ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases hbt : b < target
    · simp [hbt]; omega
    · simp [hbt]; omega

/-- Clamped unary ambient dimension `min I.ambientDim (I.entries.length + 1)`. -/
def instNUn (I : LinearTaskFrontierInstance) : ℕ :=
  countLtBin (instEntriesLen I + 1) (I.toNatList.getD 0 0)

/-- Clamped unary total row dimension `min I.rowDims.sum (I.entries.length + 1)`. -/
def instRowSumUn (I : LinearTaskFrontierInstance) : ℕ :=
  countLtBin (instEntriesLen I + 1) (instRowSumBin I)

/-- Clamped unary effective advice budget `min I.adviceBudget I.rowDims.length`. -/
def instKEffUn (I : LinearTaskFrontierInstance) : ℕ :=
  countLtBin (instM I) (I.toNatList.getD 1 0)

/-- Clamped unary effective state bound `min I.stateBound (min (instNUn I) (instRowSumUn I))`. -/
def instBEffUn (I : LinearTaskFrontierInstance) : ℕ :=
  countLtBin (min (instNUn I) (instRowSumUn I)) (I.toNatList.getD 2 0)

lemma instNUn_eq_min (I : LinearTaskFrontierInstance) :
    instNUn I = min I.ambientDim (I.entries.length + 1) := by
  rw [instNUn, countLtBin_eq_min, instEntriesLen_eq, toNatList_getD_0]

lemma instRowSumUn_eq_min (I : LinearTaskFrontierInstance) :
    instRowSumUn I = min I.rowDims.sum (I.entries.length + 1) := by
  rw [instRowSumUn, countLtBin_eq_min, instEntriesLen_eq, instRowSumBin_eq]

lemma instNUn_eq {I : LinearTaskFrontierInstance} (hW : I.IsWellFormed)
    (hr : 1 ≤ I.rowDims.sum) : instNUn I = I.ambientDim := by
  rw [LinearTaskFrontierInstance.isWellFormed_iff] at hW
  rw [instNUn, countLtBin_eq_min, instEntriesLen_eq, toNatList_getD_0]
  have hle : I.ambientDim ≤ I.entries.length := by
    rw [hW.2.2]; exact Nat.le_mul_of_pos_left _ hr
  omega

lemma instRowSumUn_eq {I : LinearTaskFrontierInstance} (hW : I.IsWellFormed)
    (hn : 1 ≤ I.ambientDim) : instRowSumUn I = I.rowDims.sum := by
  rw [LinearTaskFrontierInstance.isWellFormed_iff] at hW
  rw [instRowSumUn, countLtBin_eq_min, instEntriesLen_eq, instRowSumBin_eq]
  have hle : I.rowDims.sum ≤ I.entries.length := by
    rw [hW.2.2]; exact Nat.le_mul_of_pos_right _ hn
  omega

lemma instKEffUn_eq (I : LinearTaskFrontierInstance) :
    instKEffUn I = min I.adviceBudget I.rowDims.length := by
  rw [instKEffUn, countLtBin_eq_min, instM_eq, toNatList_getD_1]

lemma instBEffUn_eq {I : LinearTaskFrontierInstance} (hW : I.IsWellFormed)
    (hn : 1 ≤ I.ambientDim) (hr : 1 ≤ I.rowDims.sum) :
    instBEffUn I = min I.stateBound (min I.ambientDim I.rowDims.sum) := by
  rw [instBEffUn, countLtBin_eq_min, instNUn_eq hW hr, instRowSumUn_eq hW hn, toNatList_getD_2]

private lemma countLtBin_poly {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fb ft : α → ℕ} (hb : ComputableInPolyTime ea unaryUnit fb)
    (ht : ComputableInPolyTime ea encodeBinaryNat ft) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ countLtBin (fb x) (ft x)) :=
  hb.count_lt (pltB (ptoBin psnd) (pfst.comp ht))

theorem instNUn_poly :
    ComputableInPolyTime encodeBinaryTaskFrontier unaryUnit instNUn :=
  countLtBin_poly (padd instEntriesLen_poly (pnat 1))
    (instListAt (computableInPolyTime_id encodeBinaryTaskFrontier) (pnat 0))

theorem instRowSumUn_poly :
    ComputableInPolyTime encodeBinaryTaskFrontier unaryUnit instRowSumUn :=
  countLtBin_poly (padd instEntriesLen_poly (pnat 1)) instRowSumBin_poly

theorem instKEffUn_poly :
    ComputableInPolyTime encodeBinaryTaskFrontier unaryUnit instKEffUn :=
  countLtBin_poly instM_poly
    (instListAt (computableInPolyTime_id encodeBinaryTaskFrontier) (pnat 1))

theorem instBEffUn_poly :
    ComputableInPolyTime encodeBinaryTaskFrontier unaryUnit instBEffUn :=
  countLtBin_poly
    (ComputableInPolyTime.ite (ple instNUn_poly instRowSumUn_poly) instNUn_poly instRowSumUn_poly
      |>.of_eq fun I ↦ by simp [min_def])
    (instListAt (computableInPolyTime_id encodeBinaryTaskFrontier) (pnat 2))

/-- Owning task index of global row `r` computed from `I.toNatList`. -/
def instTaskOfRow (I : LinearTaskFrontierInstance) (r : ℕ) : ℕ :=
  ((List.range (instM I)).filter (fun v ↦
    decide (((List.range (v + 1)).map (fun t ↦ I.toNatList.getD (4 + t) 0)).sum ≤ r))).length

lemma instTaskOfRow_eq (I : LinearTaskFrontierInstance) (r : ℕ) :
    instTaskOfRow I r = taskOfRow I r := by
  rw [instTaskOfRow, taskOfRow_def, instM_eq]
  congr 1
  refine List.filter_congr fun v hv ↦ ?_
  have hv_lt : v < I.rowDims.length := List.mem_range.mp hv
  have htake : (List.range (v + 1)).map (fun t ↦ I.toNatList.getD (4 + t) 0) =
      I.rowDims.take (v + 1) := by
    rw [← instRowDims_eq I]
    refine List.ext_getElem (by simp [instRowDims, instM_eq]; omega) fun t ht _ ↦ ?_
    simp [instRowDims, instM_eq]
  rw [htake, ← LinearTaskFrontierInstance.rowOffset_def]

theorem instTaskOfRow_poly :
    ComputableInPolyTime (encodeProdList encodeBinaryTaskFrontier unaryUnit) unaryUnit
      (fun p ↦ instTaskOfRow p.1 p.2) := by
  let enc := encodeProdList encodeBinaryTaskFrontier unaryUnit
  let encV := encodeProdList enc unaryUnit
  have hprefix : ComputableInPolyTime encV encodeBinaryNatList
      (fun q : (LinearTaskFrontierInstance × ℕ) × ℕ ↦
        (List.range (q.2 + 1)).map (fun t ↦ q.1.1.toNatList.getD (4 + t) 0)) :=
    (padd psnd (pnat 1)).build_binaryNatList (instListAt (pfst.comp (pfst.comp pfst))
      (padd (pnat 4) psnd))
  have hprefSum := hprefix.comp computableInPolyTime_sum_binaryNatList
  have hcmp := pleB hprefSum (ptoBin (pfst.comp psnd))
  exact (pfst.comp instM_poly).count_lt hcmp

end Helpers

end Papers.arxiv_2609_21523
