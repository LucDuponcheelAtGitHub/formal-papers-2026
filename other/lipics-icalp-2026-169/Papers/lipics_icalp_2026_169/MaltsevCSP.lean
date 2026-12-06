module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Bodirsky and Armin Weiß, "The
   Complexity of Finding Coset-Generating Polymorphisms and the Promise Metaproblem",
   lipics-icalp-2026-169, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2026.169. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2026_169.AbelianHeapCSP
public import Papers.lipics_icalp_2026_169.MaltsevLoop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Bulatov–Dalmau Semiuniform Maltsev CSP Algorithm and Corollary 11

This module assembles `solveMaltsevCSP` from the Bulatov–Dalmau compact-representation loop
`solveMaltsevCore` (`MaltsevLoop.lean`) and proves:
- `computableInPolyTime_solveMaltsevCSP`: `solveMaltsevCSP` runs in polynomial time;
- `semiuniformCSP_sigmaMaltsev_in_P`: `SemiuniformCSPInP sigmaMaltsev [()]`;
- `sigmaHeap_isIdempotent`: `sigmaHeap.IsIdempotent`;
- **Corollary 11** (`corollary11_pcmeta_iff_uniformCSP`):
  `PCMeta(sigmaHeap, sigmaMaltsev)` is in `P` if and only if there is a uniform polynomial-time
  algorithm for coset CSPs (`UniformCSP sigmaHeap ∈ PromiseP`).
-/

@[expose] public section

namespace Papers.lipics_icalp_2026_169

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- Decidable equality instance on `(singleSymSig 3).Sym`. -/
local instance instDecidableEqSingleSymSig3Maltsev : DecidableEq (singleSymSig 3).Sym :=
  inferInstanceAs (DecidableEq Unit)

/-! ### Top-Level Semiuniform Maltsev CSP Algorithm and Polynomial-Time Bound -/

/-- Polynomial-time semiuniform CSP solver for finite structures equipped with a Maltsev
polymorphism operation table. -/
def solveMaltsevCSP (p : (RelStructure × RelStructure) × List (List ℕ)) : Bool :=
  let A := p.1.1
  let B := p.1.2
  let tables := p.2
  if !emptyGuard A B then false
  else
    let cs := posConstraints A B
    if (A.card == 0) || cs.isEmpty then true
    else
      let par : BDParams := (B.card, (tables.getD 0 [], (A.card, cs.map Prod.snd)))
      !(solveMaltsevCore par (binConstraints A B)).isEmpty

@[fun_prop]
theorem computableInPolyTime_solveMaltsevCSP :
    ComputableInPolyTime solveMaltsevCSP
      (encPair (encPair encRelStructure encRelStructure) encOpTables) encBool := by
  unfold solveMaltsevCSP
  rw [encOpTables_eq]
  let encInst := encPair encRelStructure encRelStructure
  let encIn := encPair encInst (encList (encList encUnary))
  have hfst : ComputableInPolyTime
      (fun p : (RelStructure × RelStructure) × List (List ℕ) => p.1) encIn encInst := by
    fun_prop
  have hsnd : ComputableInPolyTime
      (fun p : (RelStructure × RelStructure) × List (List ℕ) => p.2)
      encIn (encList (encList encUnary)) := by fun_prop
  have hguard : ComputableInPolyTime
      (fun p : (RelStructure × RelStructure) × List (List ℕ) => !emptyGuard p.1.1 p.1.2)
      encIn encBool := by
    have hg := computableInPolyTime_emptyGuard.comp hfst
    fun_prop
  have hcs : ComputableInPolyTime
      (fun p : (RelStructure × RelStructure) × List (List ℕ) => posConstraints p.1.1 p.1.2)
      encIn (encList (encPair (encList encUnary) (encList (encList encUnary)))) :=
    computableInPolyTime_posConstraints.comp hfst
  have hAcard : ComputableInPolyTime
      (fun p : (RelStructure × RelStructure) × List (List ℕ) => p.1.1.card)
      encIn encUnary :=
    encRelStructure_card_polyTime ((fst encRelStructure encRelStructure).comp hfst)
  have hBcard : ComputableInPolyTime
      (fun p : (RelStructure × RelStructure) × List (List ℕ) => p.1.2.card)
      encIn encUnary :=
    encRelStructure_card_polyTime ((snd encRelStructure encRelStructure).comp hfst)
  have hcond2 : ComputableInPolyTime
      (fun p : (RelStructure × RelStructure) × List (List ℕ) =>
        (p.1.1.card == 0) || (posConstraints p.1.1 p.1.2).isEmpty)
      encIn encBool := by
    have h1 := unary_beq hAcard (const 0)
    have h2 : ComputableInPolyTime
        (fun p : (RelStructure × RelStructure) × List (List ℕ) =>
          (posConstraints p.1.1 p.1.2).length == 0) encIn encBool :=
      unary_beq ((length_list (encPair (encList encUnary) (encList (encList encUnary)))).comp hcs)
        (const 0)
    exact (bool_or' h1 h2).of_enc_eq fun p => by
      cases posConstraints p.1.1 p.1.2 <;> simp
  have htbl0 : ComputableInPolyTime
      (fun p : (RelStructure × RelStructure) × List (List ℕ) => p.2.getD 0 [])
      encIn (encList encUnary) :=
    listGetDWithInput hsnd (const 0) []
  have hQs : ComputableInPolyTime
      (fun p : (RelStructure × RelStructure) × List (List ℕ) =>
        (posConstraints p.1.1 p.1.2).map Prod.snd)
      encIn (encList (encList (encList encUnary))) := by
    refine mapWithInput hcs ?_
    fun_prop
  have hpar : ComputableInPolyTime
      (fun p : (RelStructure × RelStructure) × List (List ℕ) =>
        ((p.1.2.card, (p.2.getD 0 [], (p.1.1.card, (posConstraints p.1.1 p.1.2).map Prod.snd))) :
          BDParams))
      encIn encBD :=
    hBcard.prod (htbl0.prod (hAcard.prod hQs))
  have hbin : ComputableInPolyTime
      (fun p : (RelStructure × RelStructure) × List (List ℕ) => binConstraints p.1.1 p.1.2)
      encIn (encList encBin) :=
    computableInPolyTime_binConstraints.comp hfst
  have hcore := computableInPolyTime_solveMaltsevCore.comp (hpar.prod hbin)
  have hnonempty : ComputableInPolyTime
      (fun p : (RelStructure × RelStructure) × List (List ℕ) =>
        !(solveMaltsevCore
          (p.1.2.card, (p.2.getD 0 [], (p.1.1.card, (posConstraints p.1.1 p.1.2).map Prod.snd)))
          (binConstraints p.1.1 p.1.2)).isEmpty)
      encIn encBool := by
    have hzero : ComputableInPolyTime
        (fun p : (RelStructure × RelStructure) × List (List ℕ) =>
          !((solveMaltsevCore
            (p.1.2.card, (p.2.getD 0 [], (p.1.1.card, (posConstraints p.1.1 p.1.2).map Prod.snd)))
            (binConstraints p.1.1 p.1.2)).length == 0))
        encIn encBool := by
      have hl := unary_beq ((length_list (encList encUnary)).comp hcore) (const 0)
      fun_prop
    exact hzero.of_enc_eq fun p => by
      cases solveMaltsevCore
          (p.1.2.card, (p.2.getD 0 [], (p.1.1.card, (posConstraints p.1.1 p.1.2).map Prod.snd)))
          (binConstraints p.1.1 p.1.2) <;>
        simp
  exact ite' hguard (const false) (ite' hcond2 (const true) hnonempty)

/-! ### Maltsev Identities on `BDParams` and `mVec` -/

private theorem mBase_eq_decodeOpTable {d : ℕ} (hd : 0 < d) (tbl : List ℕ)
    {a b c : ℕ} (ha : a < d) (hb : b < d) (hc : c < d) :
    mBase d tbl a b c =
      (decodeOpTable d 3 hd tbl ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩]).1 := by
  simp [mBase_eq, decodeOpTable_apply, tupleIdxBounded_zero, tupleIdxBounded_succ,
    List.ofFn_succ, List.ofFn_zero]

private theorem mBase_aab {B : RelStructure} {tables : List (List ℕ)}
    (hW : OpWitness sigmaMaltsev [()] B tables) {a b : ℕ} (ha : a < B.card) (hb : b < B.card) :
    mBase B.card (tables.getD 0 []) a a b = b := by
  obtain ⟨hpos, _, _, _, _, hids⟩ := hW
  have hm := hids (Term.app (() : (singleSymSig 3).Sym) ![.var 0, .var 0, .var 1], .var 1)
    (by simp [mem_sigmaMaltsev_iff]) (fun v => if v = 0 then ⟨a, ha⟩ else ⟨b, hb⟩)
  have hl : Term.eval
      (fun f : (singleSymSig 3).Sym =>
        decodeOpTable B.card ((singleSymSig 3).arity f) hpos (tables.getD (List.idxOf f [()]) []))
      (fun v => if v = 0 then ⟨a, ha⟩ else ⟨b, hb⟩)
      (Term.app (() : (singleSymSig 3).Sym) ![.var 0, .var 0, .var 1]) =
      decodeOpTable B.card 3 hpos (tables.getD 0 []) ![⟨a, ha⟩, ⟨a, ha⟩, ⟨b, hb⟩] := by
    change decodeOpTable B.card 3 hpos (tables.getD (List.idxOf (() : Unit) [()]) []) _ = _
    have hidx : List.idxOf (() : Unit) [()] = 0 := by decide
    rw [hidx]
    congr 1
    ext i
    fin_cases i <;> rfl
  have hr : Term.eval
      (fun f : (singleSymSig 3).Sym =>
        decodeOpTable B.card ((singleSymSig 3).arity f) hpos (tables.getD (List.idxOf f [()]) []))
      (fun v => if v = 0 then ⟨a, ha⟩ else ⟨b, hb⟩)
      (.var 1) = ⟨b, hb⟩ := by
    simp [Term.eval_var]
  rw [mBase_eq_decodeOpTable hpos _ ha ha hb]
  exact congrArg Fin.val (hl.symm.trans (hm.trans hr))

private theorem mBase_abb {B : RelStructure} {tables : List (List ℕ)}
    (hW : OpWitness sigmaMaltsev [()] B tables) {a b : ℕ} (ha : a < B.card) (hb : b < B.card) :
    mBase B.card (tables.getD 0 []) a b b = a := by
  obtain ⟨hpos, _, _, _, _, hids⟩ := hW
  have hm := hids (Term.app (() : (singleSymSig 3).Sym) ![.var 1, .var 0, .var 0], .var 1)
    (by simp [mem_sigmaMaltsev_iff]) (fun v => if v = 0 then ⟨b, hb⟩ else ⟨a, ha⟩)
  have hl : Term.eval
      (fun f : (singleSymSig 3).Sym =>
        decodeOpTable B.card ((singleSymSig 3).arity f) hpos (tables.getD (List.idxOf f [()]) []))
      (fun v => if v = 0 then ⟨b, hb⟩ else ⟨a, ha⟩)
      (Term.app (() : (singleSymSig 3).Sym) ![.var 1, .var 0, .var 0]) =
      decodeOpTable B.card 3 hpos (tables.getD 0 []) ![⟨a, ha⟩, ⟨b, hb⟩, ⟨b, hb⟩] := by
    change decodeOpTable B.card 3 hpos (tables.getD (List.idxOf (() : Unit) [()]) []) _ = _
    have hidx : List.idxOf (() : Unit) [()] = 0 := by decide
    rw [hidx]
    congr 1
    ext i
    fin_cases i <;> rfl
  have hr : Term.eval
      (fun f : (singleSymSig 3).Sym =>
        decodeOpTable B.card ((singleSymSig 3).arity f) hpos (tables.getD (List.idxOf f [()]) []))
      (fun v => if v = 0 then ⟨b, hb⟩ else ⟨a, ha⟩)
      (.var 1) = ⟨a, ha⟩ := by
    simp [Term.eval_var]
  rw [mBase_eq_decodeOpTable hpos _ ha hb hb]
  exact congrArg Fin.val (hl.symm.trans (hm.trans hr))

private theorem mBase_lt {d : ℕ} (hd : 0 < d) (tbl : List ℕ) (a b c : ℕ) :
    mBase d tbl a b c < d :=
  Nat.mod_lt _ hd

private theorem mTuple_aab {B : RelStructure} {tables : List (List ℕ)}
    (hW : OpWitness sigmaMaltsev [()] B tables) {t1 t3 : List ℕ}
    (hlen : t1.length = t3.length)
    (hbd1 : ∀ x ∈ t1, x < B.card) (hbd3 : ∀ x ∈ t3, x < B.card) :
    mTuple B.card (tables.getD 0 []) t1 t1 t3 = t3 := by
  apply List.ext_getElem (by rw [mTuple_length (r := t3.length) hlen hlen rfl])
  intro p hp1 hp2
  rw [mTuple_getElem (r := t3.length) hlen hlen rfl hp2]
  exact mBase_aab hW (hbd1 _ (List.getElem_mem (hlen ▸ hp2))) (hbd3 _ (List.getElem_mem hp2))

private theorem mTuple_abb {B : RelStructure} {tables : List (List ℕ)}
    (hW : OpWitness sigmaMaltsev [()] B tables) {t1 t2 : List ℕ}
    (hlen : t1.length = t2.length)
    (hbd1 : ∀ x ∈ t1, x < B.card) (hbd2 : ∀ x ∈ t2, x < B.card) :
    mTuple B.card (tables.getD 0 []) t1 t2 t2 = t1 := by
  apply List.ext_getElem (by rw [mTuple_length (r := t1.length) rfl hlen.symm hlen.symm])
  intro p hp1 hp2
  rw [mTuple_getElem (r := t1.length) rfl hlen.symm hlen.symm hp2]
  exact mBase_abb hW (hbd1 _ (List.getElem_mem hp2)) (hbd2 _ (List.getElem_mem (hlen ▸ hp2)))

private theorem mTuple_mem_rel {B : RelStructure} {tables : List (List ℕ)}
    (hW : OpWitness sigmaMaltsev [()] B tables) {j : Fin B.rels.length}
    {t1 t2 t3 : List ℕ} (h1 : t1 ∈ B.rels[j.1].2) (h2 : t2 ∈ B.rels[j.1].2)
    (h3 : t3 ∈ B.rels[j.1].2) :
    mTuple B.card (tables.getD 0 []) t1 t2 t3 ∈ B.rels[j.1].2 := by
  obtain ⟨hpos, hBwf, _, _, hpoly, _⟩ := hW
  have hp := hpoly ()
  obtain ⟨hl1, hb1⟩ := hBwf _ (List.getElem_mem j.isLt) _ h1
  obtain ⟨hl2, hb2⟩ := hBwf _ (List.getElem_mem j.isLt) _ h2
  obtain ⟨hl3, hb3⟩ := hBwf _ (List.getElem_mem j.isLt) _ h3
  let r := B.rels[j.1].1
  let row : Fin 3 → Fin r → Fin B.card := fun q p =>
    match q with
    | 0 => ⟨t1[p.1]'(hl1.symm ▸ p.isLt), hb1 _ (List.getElem_mem _)⟩
    | 1 => ⟨t2[p.1]'(hl2.symm ▸ p.isLt), hb2 _ (List.getElem_mem _)⟩
    | 2 => ⟨t3[p.1]'(hl3.symm ▸ p.isLt), hb3 _ (List.getElem_mem _)⟩
  have hrows : ∀ q : Fin 3, List.ofFn (fun p => (row q p).1) ∈ B.rels[j.1].2 := by
    intro q
    have heq : List.ofFn (fun p : Fin r => (row q p).1) =
        match q with | 0 => t1 | 1 => t2 | 2 => t3 := by
      fin_cases q
      · apply List.ext_getElem (by simp [r, hl1])
        intro p hp1 hp2; simp [row]
      · apply List.ext_getElem (by simp [r, hl2])
        intro p hp1 hp2; simp [row]
      · apply List.ext_getElem (by simp [r, hl3])
        intro p hp1 hp2; simp [row]
    rw [heq]
    fin_cases q <;> assumption
  have hmem := (hp j (fun q p => row q p) hrows)
  change List.ofFn (fun p => (decodeOpTable B.card 3 hpos (tables.getD ([()].idxOf ()) [])
    (fun q => row q p)).1) ∈ B.rels[j.1].2 at hmem
  convert hmem using 1
  apply List.ext_getElem (by simp [mTuple_eq, hl1, hl2, hl3, r])
  intro p hp1 hp2
  simp only [List.getElem_ofFn, List.idxOf_cons_self]
  rw [mTuple_getElem hl1 hl2 hl3 (by simpa [r] using hp2)]
  have hfn : (fun q : Fin 3 => row q ⟨p, by simpa [r] using hp2⟩) =
      ![⟨t1[p]'(hl1.symm ▸ by simpa [r] using hp2), hb1 _ (List.getElem_mem _)⟩,
        ⟨t2[p]'(hl2.symm ▸ by simpa [r] using hp2), hb2 _ (List.getElem_mem _)⟩,
        ⟨t3[p]'(hl3.symm ▸ by simpa [r] using hp2), hb3 _ (List.getElem_mem _)⟩] := by
    ext q; fin_cases q <;> rfl
  rw [hfn, ← mBase_eq_decodeOpTable hpos _ _ _ _]

/-- Context invariant linking `par : BDParams` to structure `B` and Maltsev witness `tables`. -/
def BDFromMaltsev (B : RelStructure) (tables : List (List ℕ)) (par : BDParams) : Prop :=
  par.1 = B.card ∧ par.2.1 = tables.getD 0 [] ∧
  ∀ Q ∈ par.2.2.2, ∃ j : Fin B.rels.length,
    Q.Nodup ∧ (∀ t ∈ Q, t ∈ B.rels[j.1].2) ∧ (∀ t ∈ B.rels[j.1].2, t ∈ Q)

private theorem mCoord_aab {B : RelStructure} {tables : List (List ℕ)} {par : BDParams}
    (hW : OpWitness sigmaMaltsev [()] B tables) (hBD : BDFromMaltsev B tables par)
    {k a b : ℕ} (hk : k < bdN par) (ha : a < domSize par k) (hb : b < domSize par k) :
    mCoord par k a a b = b := by
  have hBwf := hW.2.1
  obtain ⟨hd, htbl, hQs⟩ := hBD
  by_cases hkn : k < par.2.2.1
  · simp only [domSize_eq, hkn, ↓reduceIte, hd] at ha hb
    simp only [mCoord_eq, hkn, ↓reduceIte, hd, htbl]
    exact mBase_aab hW ha hb
  · have hkm : k - par.2.2.1 < par.2.2.2.length := by simp [bdN_eq] at hk; omega
    simp only [domSize_eq, hkn, ↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hkm, Option.getD_some] at ha hb
    obtain ⟨j, hnd, hsubB, _⟩ := hQs _ (List.getElem_mem hkm)
    let Q := par.2.2.2[k - par.2.2.1]
    have haB : Q[a] ∈ B.rels[j.1].2 := hsubB _ (List.getElem_mem ha)
    have hbB : Q[b] ∈ B.rels[j.1].2 := hsubB _ (List.getElem_mem hb)
    obtain ⟨hla, hba⟩ := hBwf _ (List.getElem_mem j.isLt) _ haB
    obtain ⟨hlb, hbb⟩ := hBwf _ (List.getElem_mem j.isLt) _ hbB
    have hmt : mTuple par.1 par.2.1 Q[a] Q[a] Q[b] = Q[b] := by
      rw [hd, htbl]; exact mTuple_aab hW (hla.trans hlb.symm) hba hbb
    simp only [mCoord_eq, hkn, ↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hkm, Option.getD_some, List.getElem?_eq_getElem ha,
      List.getElem?_eq_getElem hb]
    change (if Q.idxOf (mTuple par.1 par.2.1 Q[a] Q[a] Q[b]) < Q.length then
      Q.idxOf (mTuple par.1 par.2.1 Q[a] Q[a] Q[b]) else 0) = b
    rw [hmt, hnd.idxOf_getElem b hb]
    simp [Q, hb]

private theorem mCoord_abb {B : RelStructure} {tables : List (List ℕ)} {par : BDParams}
    (hW : OpWitness sigmaMaltsev [()] B tables) (hBD : BDFromMaltsev B tables par)
    {k a b : ℕ} (hk : k < bdN par) (ha : a < domSize par k) (hb : b < domSize par k) :
    mCoord par k a b b = a := by
  have hBwf := hW.2.1
  obtain ⟨hd, htbl, hQs⟩ := hBD
  by_cases hkn : k < par.2.2.1
  · simp only [domSize_eq, hkn, ↓reduceIte, hd] at ha hb
    simp only [mCoord_eq, hkn, ↓reduceIte, hd, htbl]
    exact mBase_abb hW ha hb
  · have hkm : k - par.2.2.1 < par.2.2.2.length := by simp [bdN_eq] at hk; omega
    simp only [domSize_eq, hkn, ↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hkm, Option.getD_some] at ha hb
    obtain ⟨j, hnd, hsubB, _⟩ := hQs _ (List.getElem_mem hkm)
    let Q := par.2.2.2[k - par.2.2.1]
    have haB : Q[a] ∈ B.rels[j.1].2 := hsubB _ (List.getElem_mem ha)
    have hbB : Q[b] ∈ B.rels[j.1].2 := hsubB _ (List.getElem_mem hb)
    obtain ⟨hla, hba⟩ := hBwf _ (List.getElem_mem j.isLt) _ haB
    obtain ⟨hlb, hbb⟩ := hBwf _ (List.getElem_mem j.isLt) _ hbB
    have hmt : mTuple par.1 par.2.1 Q[a] Q[b] Q[b] = Q[a] := by
      rw [hd, htbl]; exact mTuple_abb hW (hla.trans hlb.symm) hba hbb
    simp only [mCoord_eq, hkn, ↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hkm, Option.getD_some, List.getElem?_eq_getElem ha,
      List.getElem?_eq_getElem hb]
    change (if Q.idxOf (mTuple par.1 par.2.1 Q[a] Q[b] Q[b]) < Q.length then
      Q.idxOf (mTuple par.1 par.2.1 Q[a] Q[b] Q[b]) else 0) = a
    rw [hmt, hnd.idxOf_getElem a ha]
    simp [Q, ha]

private theorem mVec_aab {B : RelStructure} {tables : List (List ℕ)} {par : BDParams}
    (hW : OpWitness sigmaMaltsev [()] B tables) (hBD : BDFromMaltsev B tables par)
    (hv : validBD par = true) {u v : List ℕ} (hu : ValidVec par u) (hv1 : ValidVec par v) :
    mVec par u u v = v := by
  have hm := validVec_mVec hv hu hu hv1
  apply List.ext_getElem (hm.1.trans hv1.1.symm)
  intro k hk1 hk2
  rw [mVec_getElem hu.1 hu.1 hv1.1 (hm.1 ▸ hk1)]
  exact mCoord_aab hW hBD (hm.1 ▸ hk1) (hu.2 k (hu.1 ▸ hm.1 ▸ hk1)) (hv1.2 k hk2)

private theorem mVec_abb {B : RelStructure} {tables : List (List ℕ)} {par : BDParams}
    (hW : OpWitness sigmaMaltsev [()] B tables) (hBD : BDFromMaltsev B tables par)
    (hv : validBD par = true) {u v : List ℕ} (hu : ValidVec par u) (hv1 : ValidVec par v) :
    mVec par u v v = u := by
  have hm := validVec_mVec hv hu hv1 hv1
  apply List.ext_getElem (hm.1.trans hu.1.symm)
  intro k hk1 hk2
  rw [mVec_getElem hu.1 hv1.1 hv1.1 (hm.1 ▸ hk1)]
  exact mCoord_abb hW hBD (hm.1 ▸ hk1) (hu.2 k hk2) (hv1.2 k (hv1.1 ▸ hm.1 ▸ hk1))

/-! ### Compact Representations and Representation / Pair-Generation Lemmas -/

/-- Bulatov–Dalmau compact representation predicate for a relation `S` over `ValidVec par`. -/
def IsCompactRep (par : BDParams) (R : List (List ℕ)) (S : List ℕ → Prop) : Prop :=
  (∀ r ∈ R, ValidVec par r ∧ S r) ∧
  ((∃ x, ValidVec par x ∧ S x) → R ≠ []) ∧
  (∀ i a b, ValidVec par a → ValidVec par b → S a → S b →
    a.take i = b.take i → a.getD i 0 ≠ b.getD i 0 →
    ∃ u' ∈ R, ∃ v' ∈ R, u'.take i = v'.take i ∧
      u'.getD i 0 = a.getD i 0 ∧ v'.getD i 0 = b.getD i 0)

private theorem inSubalg_mem {par : BDParams} {R : List (List ℕ)} {S : List ℕ → Prop}
    (hv : validBD par = true) (hR : ∀ r ∈ R, ValidVec par r ∧ S r)
    (hS : ∀ u v w, ValidVec par u → ValidVec par v → ValidVec par w →
      S u → S v → S w → S (mVec par u v w))
    {x : List ℕ} (hx : InSubalg par R x) : ValidVec par x ∧ S x := by
  induction hx with
  | base hr => exact hR _ hr
  | step _ _ _ iha ihb ihc =>
    exact ⟨validVec_mVec hv iha.1 ihb.1 ihc.1, hS _ _ _ iha.1 ihb.1 ihc.1 iha.2 ihb.2 ihc.2⟩

private theorem take_succ_eq_of_getD {par : BDParams} {x y : List ℕ} {i : ℕ}
    (hx : ValidVec par x) (hy : ValidVec par y) (hi : i < bdN par)
    (htake : x.take i = y.take i) (hget : x.getD i 0 = y.getD i 0) :
    x.take (i + 1) = y.take (i + 1) := by
  apply List.ext_getElem (by simp [hx.1, hy.1])
  intro k hk1 hk2
  rw [List.getElem_take, List.getElem_take]
  have hkt : k < i + 1 := by simp only [List.length_take] at hk1; exact (Nat.lt_min.1 hk1).1
  by_cases hki : k < i
  · have h1 := congrArg (fun l => l.getD k 0) htake
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hki,
      List.getElem?_eq_getElem (by rw [hx.1]; exact lt_trans hki hi),
      List.getElem?_eq_getElem (by rw [hy.1]; exact lt_trans hki hi), Option.getD_some] at h1
    exact h1
  · obtain rfl : k = i := by omega
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (hx.1 ▸ hi), List.getElem?_eq_getElem (hy.1 ▸ hi),
      Option.getD_some] at hget
    exact hget

private theorem eq_of_take_bdN {par : BDParams} {x y : List ℕ}
    (hx : ValidVec par x) (hy : ValidVec par y) (h : x.take (bdN par) = y.take (bdN par)) :
    x = y := by
  simpa [List.take_of_length_le hx.1.le, List.take_of_length_le hy.1.le] using h

private theorem mVec_step_take {B : RelStructure} {tables : List (List ℕ)} {par : BDParams}
    (hW : OpWitness sigmaMaltsev [()] B tables) (hBD : BDFromMaltsev B tables par)
    (hv : validBD par = true) {i : ℕ} (hi : i < bdN par)
    {y b u' v' : List ℕ} (hyV : ValidVec par y) (hbV : ValidVec par b)
    (huV : ValidVec par u') (hvV : ValidVec par v')
    (hyb : y.take i = b.take i) (huv : u'.take i = v'.take i)
    (huy : u'.getD i 0 = y.getD i 0) (hvb : v'.getD i 0 = b.getD i 0) :
    (mVec par y u' v').take (i + 1) = b.take (i + 1) := by
  have hmV := validVec_mVec hv hyV huV hvV
  apply List.ext_getElem (by simp [hmV.1, hbV.1])
  intro k hk1 hk2
  rw [List.getElem_take, List.getElem_take]
  have hkt : k < i + 1 := by simp only [List.length_take] at hk1; exact (Nat.lt_min.1 hk1).1
  have hkN : k < bdN par := lt_of_lt_of_le hkt (by omega)
  rw [mVec_getElem hyV.1 huV.1 hvV.1 hkN]
  by_cases hki : k < i
  · have h1 := congrArg (fun l => l.getD k 0) hyb
    have h2 := congrArg (fun l => l.getD k 0) huv
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hki,
      List.getElem?_eq_getElem (by rw [hyV.1]; exact hkN),
      List.getElem?_eq_getElem (by rw [hbV.1]; exact hkN),
      List.getElem?_eq_getElem (by rw [huV.1]; exact hkN),
      List.getElem?_eq_getElem (by rw [hvV.1]; exact hkN), Option.getD_some] at h1 h2
    rw [h2, mCoord_abb hW hBD hkN (hyV.2 k (hyV.1 ▸ hkN)) (hvV.2 k (hvV.1 ▸ hkN))]
    exact h1
  · obtain rfl : k = i := by omega
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (huV.1 ▸ hkN), List.getElem?_eq_getElem (hyV.1 ▸ hkN),
      List.getElem?_eq_getElem (hvV.1 ▸ hkN), List.getElem?_eq_getElem (hbV.1 ▸ hkN),
      Option.getD_some] at huy hvb
    rw [huy, mCoord_aab hW hBD hkN (hyV.2 _ (hyV.1 ▸ hkN)) (hvV.2 _ (hvV.1 ▸ hkN))]
    exact hvb

private theorem mem_inSubalg_of_compactRep {B : RelStructure} {tables : List (List ℕ)}
    {par : BDParams} (hW : OpWitness sigmaMaltsev [()] B tables)
    (hBD : BDFromMaltsev B tables par) (hv : validBD par = true)
    {R : List (List ℕ)} {S : List ℕ → Prop} (hRep : IsCompactRep par R S)
    (hS : ∀ u v w, ValidVec par u → ValidVec par v → ValidVec par w →
      S u → S v → S w → S (mVec par u v w))
    {x : List ℕ} (hxV : ValidVec par x) (hxS : S x) : InSubalg par R x := by
  have hprefix : ∀ m ≤ bdN par, ∃ z, ValidVec par z ∧ InSubalg par R z ∧ z.take m = x.take m := by
    intro m hm
    induction m with
    | zero =>
      have hRne := hRep.2.1 ⟨x, hxV, hxS⟩
      obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ hRne
      exact ⟨r, (hRep.1 r hr).1, InSubalg.base hr, by simp⟩
    | succ m ih =>
      obtain ⟨z, hzV, hzSub, hztake⟩ := ih (by omega)
      have hzS := (inSubalg_mem hv hRep.1 hS hzSub).2
      by_cases hget : z.getD m 0 = x.getD m 0
      · exact ⟨z, hzV, hzSub, take_succ_eq_of_getD hzV hxV hm hztake hget⟩
      · obtain ⟨u', hu', v', hv', huvt, huz, hvx⟩ :=
          hRep.2.2 m z x hzV hxV hzS hxS hztake hget
        have huV := (hRep.1 u' hu').1
        have hvV := (hRep.1 v' hv').1
        refine ⟨mVec par z u' v', validVec_mVec hv hzV huV hvV,
          InSubalg.step hzSub (InSubalg.base hu') (InSubalg.base hv'),
          mVec_step_take hW hBD hv hm hzV hxV huV hvV hztake huvt huz hvx⟩
  obtain ⟨z, hzV, hzSub, hzt⟩ := hprefix (bdN par) le_rfl
  rwa [← eq_of_take_bdN hzV hxV hzt]

private theorem inSubalgPair_diag {par : BDParams} {i : ℕ} {R : List (List ℕ)}
    {a : List ℕ} (ha : InSubalg par R a) : InSubalgPair par (buildGi i R) (a, a) := by
  induction ha with
  | base hr => exact InSubalgPair.base (mem_buildGi.2 ⟨hr, hr, rfl⟩)
  | step _ _ _ iha ihb ihc => exact InSubalgPair.step iha ihb ihc

private theorem inSubalgPair_of_compactRep {B : RelStructure} {tables : List (List ℕ)}
    {par : BDParams} (hW : OpWitness sigmaMaltsev [()] B tables)
    (hBD : BDFromMaltsev B tables par) (hv : validBD par = true)
    {R : List (List ℕ)} {S : List ℕ → Prop} (hRep : IsCompactRep par R S)
    (hS : ∀ u v w, ValidVec par u → ValidVec par v → ValidVec par w →
      S u → S v → S w → S (mVec par u v w))
    {i : ℕ} {a b : List ℕ} (haV : ValidVec par a) (hbV : ValidVec par b)
    (haS : S a) (hbS : S b) (htake : a.take i = b.take i) :
    InSubalgPair par (buildGi i R) (a, b) := by
  have haSub := mem_inSubalg_of_compactRep hW hBD hv hRep hS haV haS
  by_cases hi : i ≤ bdN par
  · have hprefix : ∀ d, i + d ≤ bdN par →
        ∃ y, ValidVec par y ∧ InSubalgPair par (buildGi i R) (a, y) ∧
          y.take (i + d) = b.take (i + d) := by
      intro d hd
      induction d with
      | zero => exact ⟨a, haV, inSubalgPair_diag haSub, htake⟩
      | succ d ih =>
        obtain ⟨y, hyV, hyPair, hytake⟩ := ih (by omega)
        have hyS := (inSubalg_mem hv hRep.1 hS (inSubalgPair_fst_snd hyPair).2).2
        by_cases hget : y.getD (i + d) 0 = b.getD (i + d) 0
        · exact ⟨y, hyV, hyPair, take_succ_eq_of_getD hyV hbV hd hytake hget⟩
        · obtain ⟨u', hu', v', hv', huvt, huy, hvb⟩ :=
            hRep.2.2 (i + d) y b hyV hbV hyS hbS hytake hget
          have huV := (hRep.1 u' hu').1
          have hvV := (hRep.1 v' hv').1
          have huv_i : u'.take i = v'.take i := by
            have hmin : min i (i + d) = i := Nat.min_eq_left (Nat.le_add_right i d)
            calc u'.take i = (u'.take (i + d)).take i := by rw [List.take_take, hmin]
              _ = (v'.take (i + d)).take i := by rw [huvt]
              _ = v'.take i := by rw [List.take_take, hmin]
          have hStep := InSubalgPair.step hyPair
            (InSubalgPair.base ((mem_buildGi (uv := (u', u'))).2 ⟨hu', hu', rfl⟩))
            (InSubalgPair.base ((mem_buildGi (uv := (u', v'))).2 ⟨hu', hv', huv_i⟩))
          rw [mVec_abb hW hBD hv haV huV] at hStep
          exact ⟨mVec par y u' v', validVec_mVec hv hyV huV hvV, hStep,
            mVec_step_take hW hBD hv hd hyV hbV huV hvV hytake huvt huy hvb⟩
    obtain ⟨y, hyV, hyPair, hyt⟩ := hprefix (bdN par - i) (by omega)
    have hyb : y = b := eq_of_take_bdN hyV hbV (by simpa [Nat.add_sub_of_le hi] using hyt)
    rwa [← hyb]
  · have ha_eq : a = b := by
      have hiN : bdN par ≤ i := by omega
      have h1 : a.take (bdN par) = a := List.take_of_length_le haV.1.le
      have h2 : b.take (bdN par) = b := List.take_of_length_le hbV.1.le
      have hmin : min (bdN par) i = bdN par := Nat.min_eq_left hiN
      calc a = (a.take i).take (bdN par) := by rw [List.take_take, hmin, h1]
        _ = (b.take i).take (bdN par) := by rw [htake]
        _ = b := by rw [List.take_take, hmin, h2]
    rw [← ha_eq]
    exact inSubalgPair_diag haSub

private theorem nextStep_preserves_compactRep {B : RelStructure} {tables : List (List ℕ)}
    {par : BDParams} (hW : OpWitness sigmaMaltsev [()] B tables)
    (hBD : BDFromMaltsev B tables par) (hv : validBD par = true)
    {R : List (List ℕ)} {S : List ℕ → Prop} (hRep : IsCompactRep par R S)
    (hS : ∀ u v w, ValidVec par u → ValidVec par v → ValidVec par w →
      S u → S v → S w → S (mVec par u v w))
    (w0 w1 : ℕ) (E : List (ℕ × ℕ))
    (_hE : ∀ u v w, ValidVec par u → ValidVec par v → ValidVec par w →
      S u → S v → S w →
      (u.getD w0 0, u.getD w1 0) ∈ E →
      (v.getD w0 0, v.getD w1 0) ∈ E →
      (w.getD w0 0, w.getD w1 0) ∈ E →
      ((mVec par u v w).getD w0 0, (mVec par u v w).getD w1 0) ∈ E) :
    IsCompactRep par (nextStep par w0 w1 E R)
      (fun x => S x ∧ (x.getD w0 0, x.getD w1 0) ∈ E) := by
  have hRV : ∀ r ∈ R, ValidVec par r := fun r hr => (hRep.1 r hr).1
  have hns := nextStep_spec hv (w0 := w0) (w1 := w1) (E := E) hRV
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨hrV, hrSub, hrE⟩ := hns.1 r hr
    exact ⟨hrV, (inSubalg_mem hv hRep.1 hS hrSub).2, hrE⟩
  · rintro ⟨x, hxV, hxS, hxE⟩
    have hxSub := mem_inSubalg_of_compactRep hW hBD hv hRep hS hxV hxS
    cases hfo : findOne par w0 w1 E R with
    | none => exact False.elim (findOne_none_spec hv hRV hfo x hxSub hxE)
    | some y0 => exact (hns.2.2 y0 hfo).1
  · intro i a b haV hbV ⟨haS, haE⟩ ⟨hbS, hbE⟩ htake hne
    have haSub := mem_inSubalg_of_compactRep hW hBD hv hRep hS haV haS
    have habPair := inSubalgPair_of_compactRep hW hBD hv hRep hS haV hbV haS hbS htake
    cases hfo : findOne par w0 w1 E R with
    | none => exact False.elim (findOne_none_spec hv hRV hfo a haSub haE)
    | some y0 =>
      obtain ⟨u', v', hu', hv', h1, h2, h3⟩ := (hns.2.2 y0 hfo).2 i a b habPair hne haE hbE
      exact ⟨u', hu', v', hv', h1, h2, h3⟩

private theorem initR_compactRep {par : BDParams} (hv : validBD par = true) :
    IsCompactRep par (initR par) (fun _ => True) := by
  refine ⟨fun r hr => ⟨initR_valid hv r hr, trivial⟩, fun _ => initR_ne_nil par, ?_⟩
  intro i a b haV hbV _ _ _ hne
  have hi : i < bdN par := by
    by_contra hge
    have ha0 : a.getD i 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [haV.1]; omega)]; rfl
    have hb0 : b.getD i 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hbV.1]; omega)]; rfl
    exact hne (ha0.trans hb0.symm)
  have witness_of_lt : ∀ c < domSize par i,
      ∃ u ∈ initR par, u.take i = List.replicate i 0 ∧ u.getD i 0 = c := by
    intro c hc
    by_cases hc0 : c = 0
    · subst hc0
      refine ⟨List.replicate (bdN par) 0, by simp [initR_eq], ?_, ?_⟩
      · rw [List.take_replicate, min_eq_left hi.le]
      · simp [List.getD_eq_getElem?_getD, hi]
    · have hmem : (List.range (bdN par)).map (fun k => if k == i then c else 0) ∈ initR par := by
        simp only [initR_eq, List.mem_cons, List.mem_flatMap, List.mem_zipIdx_iff_getElem?,
          List.mem_map]
        right
        refine ⟨(domSize par i, i), ?_, c, ?_, rfl⟩
        · rw [List.getElem?_eq_getElem (by rw [domSizes_length]; exact hi)]
          have hd := domSizes_getD par hi
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [domSizes_length]; exact hi), Option.getD_some] at hd
          simp [hd]
        · obtain ⟨d, hd_eq⟩ := Nat.exists_eq_succ_of_ne_zero
              (Nat.lt_of_le_of_lt (Nat.zero_le c) hc).ne'
          dsimp only
          rw [hd_eq, List.range_succ_eq_map, List.tail_cons, List.mem_map]
          refine ⟨c - 1, List.mem_range.2 (by omega), by omega⟩
      refine ⟨_, hmem, ?_, ?_⟩
      · apply List.ext_getElem (by simp [hi.le])
        intro k hk1 hk2
        have hki : k < i := by simp only [List.length_replicate] at hk2; exact hk2
        simp only [List.getElem_take, List.getElem_map, List.getElem_range, List.getElem_replicate]
        simp [Nat.ne_of_lt hki]
      · simp [List.getD_eq_getElem?_getD, hi]
  have hai : a.getD i 0 < domSize par i := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (haV.1 ▸ hi), Option.getD_some]
    exact haV.2 i (haV.1 ▸ hi)
  have hbi : b.getD i 0 < domSize par i := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hbV.1 ▸ hi), Option.getD_some]
    exact hbV.2 i (hbV.1 ▸ hi)
  obtain ⟨u', hu', hut, hug⟩ := witness_of_lt _ hai
  obtain ⟨v', hv', hvt, hvg⟩ := witness_of_lt _ hbi
  exact ⟨u', hu', v', hv', hut.trans hvt.symm, hug, hvg⟩

/-! ### Reduction from CSP Instance `(A, B)` to Multi-Sorted Maltsev Constraints -/

private theorem posConstraints_spec {A B : RelStructure} (hAwf : A.WellFormed)
    (hlen : A.rels.length = B.rels.length)
    {t : List ℕ} {Q : List (List ℕ)} (hp : (t, Q) ∈ posConstraints A B) :
    ∃ j : Fin A.rels.length, 0 < A.rels[j.1].1 ∧ t ∈ A.rels[j.1].2 ∧
      t.length = A.rels[j.1].1 ∧ (∀ v ∈ t, v < A.card) ∧
      Q = dedupTuples (B.rels[j.1]'(hlen ▸ j.isLt)).2 := by
  simp only [posConstraints_eq, List.mem_flatMap] at hp
  obtain ⟨q, hqzip, hqmem⟩ := hp
  obtain ⟨j, hj, hqeq⟩ := List.mem_iff_getElem.1 hqzip
  have hjA : j < A.rels.length := by
    rw [List.length_zip] at hj; exact lt_of_lt_of_le hj (Nat.min_le_left _ _)
  rw [List.getElem_zip] at hqeq
  rw [← hqeq] at hqmem
  split_ifs at hqmem with hpos
  · simp only [List.mem_map, Prod.mk.injEq] at hqmem
    obtain ⟨t', ht', rfl, rfl⟩ := hqmem
    obtain ⟨htlen, htbd⟩ := hAwf _ (List.getElem_mem hjA) _ ht'
    exact ⟨⟨j, hjA⟩, hpos, ht', htlen, htbd, rfl⟩
  · simp at hqmem

private theorem posConstraints_getElem {A B : RelStructure} (hAwf : A.WellFormed)
    (hlen : A.rels.length = B.rels.length) (cIdx : Fin (posConstraints A B).length) :
    ∃ j : Fin A.rels.length, 0 < A.rels[j.1].1 ∧
      (posConstraints A B)[cIdx.1].1 ∈ A.rels[j.1].2 ∧
      (posConstraints A B)[cIdx.1].1.length = A.rels[j.1].1 ∧
      (∀ v ∈ (posConstraints A B)[cIdx.1].1, v < A.card) ∧
      (posConstraints A B)[cIdx.1].2 = dedupTuples (B.rels[j.1]'(hlen ▸ j.isLt)).2 :=
  posConstraints_spec hAwf hlen
    (by simpa only [Prod.mk.eta] using List.getElem_mem cIdx.isLt)

private theorem validBD_of_posConstraints {A B : RelStructure} {tables : List (List ℕ)}
    (hBpos : 0 < B.card) (hAwf : A.WellFormed) (hlen : A.rels.length = B.rels.length)
    (hBne : ∀ j : Fin A.rels.length, A.rels[j.1].2 ≠ [] → (B.rels[j.1]'(hlen ▸ j.isLt)).2 ≠ []) :
    validBD (B.card, (tables.getD 0 [], (A.card, (posConstraints A B).map Prod.snd))) = true := by
  simp only [validBD_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', List.isEmpty_eq_false_iff, List.mem_map]
  refine ⟨hBpos, ?_⟩
  rintro Q ⟨⟨t, Q'⟩, hp, rfl⟩
  obtain ⟨j, _, ht, _, _, rfl⟩ := posConstraints_spec hAwf hlen hp
  have hneB := hBne j (List.ne_nil_of_mem ht)
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hneB
  exact List.ne_nil_of_mem (mem_dedupTuples.2 hs)

private theorem bdFromMaltsev_of_posConstraints {A B : RelStructure} {tables : List (List ℕ)}
    (hAwf : A.WellFormed) (hlen : A.rels.length = B.rels.length) :
    BDFromMaltsev B tables
      (B.card, (tables.getD 0 [], (A.card, (posConstraints A B).map Prod.snd))) := by
  refine ⟨rfl, rfl, fun Q hQ => ?_⟩
  rw [List.mem_map] at hQ
  obtain ⟨⟨t, Q'⟩, hp, rfl⟩ := hQ
  obtain ⟨j, _, _, _, _, rfl⟩ := posConstraints_spec hAwf hlen hp
  exact ⟨⟨j.1, hlen ▸ j.isLt⟩, nodup_dedupTuples _, fun _ h => mem_dedupTuples.1 h,
    fun _ h => mem_dedupTuples.2 h⟩

private theorem binConstraints_spec {A B : RelStructure} {c : ℕ × (ℕ × List (ℕ × ℕ))}
    (hc : c ∈ binConstraints A B) :
    ∃ cIdx : Fin (posConstraints A B).length,
      ∃ pos : Fin (posConstraints A B)[cIdx.1].1.length,
        c = (A.card + cIdx.1, ((posConstraints A B)[cIdx.1].1[pos.1],
          (posConstraints A B)[cIdx.1].2.zipIdx.map fun qidx =>
            (qidx.2, qidx.1.getD pos.1 0))) := by
  simp only [binConstraints_eq, List.mem_flatMap, List.mem_map,
    List.mem_zipIdx_iff_getElem?] at hc
  obtain ⟨⟨⟨t, Q⟩, cIdx⟩, hcIdx, ⟨v, pos⟩, hpos, rfl⟩ := hc
  obtain ⟨hcLt, hcEq⟩ := List.getElem?_eq_some_iff.1 hcIdx
  have hcEq' : (posConstraints A B)[cIdx] = (t, Q) := hcEq
  obtain ⟨hpLt, hpEq⟩ := List.getElem?_eq_some_iff.1 hpos
  have hpLt' : pos < (posConstraints A B)[cIdx].1.length := by rw [hcEq']; exact hpLt
  refine ⟨⟨cIdx, hcLt⟩, ⟨pos, hpLt'⟩, ?_⟩
  have hvEq : (posConstraints A B)[cIdx].1[pos] = v := by
    have := congrArg Prod.fst hcEq'; dsimp only at this
    simpa [this] using hpEq
  have hQEq : (posConstraints A B)[cIdx].2 = Q := congrArg Prod.snd hcEq'
  simp [hvEq, hQEq]

private theorem mem_binConstraint_E_iff {Q : List (List ℕ)} {pos a b : ℕ}
    (ha : a < Q.length) :
    (a, b) ∈ (Q.zipIdx.map fun qidx => (qidx.2, qidx.1.getD pos 0)) ↔ Q[a].getD pos 0 = b := by
  simp only [List.mem_map, List.mem_zipIdx_iff_getElem?, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨row, idx⟩, hget, rfl, rfl⟩
    obtain ⟨hlt, hrow⟩ := List.getElem?_eq_some_iff.1 hget
    rw [hrow]
  · intro heq
    exact ⟨⟨Q[a], a⟩, List.getElem?_eq_getElem ha, rfl, heq⟩

private theorem binConstraint_mVec_closed {A B : RelStructure} {tables : List (List ℕ)}
    (hW : OpWitness sigmaMaltsev [()] B tables) (hAwf : A.WellFormed)
    (hlen : A.rels.length = B.rels.length)
    (har : ∀ j : Fin A.rels.length, (A.rels[j.1]).1 = (B.rels[j.1]'(hlen ▸ j.isLt)).1)
    (hBne : ∀ j : Fin A.rels.length,
      A.rels[j.1].2 ≠ [] → (B.rels[j.1]'(hlen ▸ j.isLt)).2 ≠ [])
    {c : ℕ × (ℕ × List (ℕ × ℕ))} (hc : c ∈ binConstraints A B) :
    let par : BDParams :=
      (B.card, (tables.getD 0 [], (A.card, (posConstraints A B).map Prod.snd)))
    ∀ u v w, ValidVec par u → ValidVec par v → ValidVec par w →
      (u.getD c.1 0, u.getD c.2.1 0) ∈ c.2.2 →
      (v.getD c.1 0, v.getD c.2.1 0) ∈ c.2.2 →
      (w.getD c.1 0, w.getD c.2.1 0) ∈ c.2.2 →
      ((mVec par u v w).getD c.1 0, (mVec par u v w).getD c.2.1 0) ∈ c.2.2 := by
  intro par u v w hu hv hw huE hvE hwE
  obtain ⟨cIdx, pos, rfl⟩ := binConstraints_spec hc
  dsimp only at huE hvE hwE ⊢
  obtain ⟨j, _, _, htLen, htBd, hQeq⟩ := posConstraints_getElem hAwf hlen cIdx
  have hAcIdx_lt : A.card + cIdx.1 < bdN par := by simp [par, bdN_eq, cIdx.isLt]
  have hv_lt_A : (posConstraints A B)[cIdx.1].1[pos.1] < A.card :=
    htBd _ (List.getElem_mem pos.isLt)
  have hv_lt_N : (posConstraints A B)[cIdx.1].1[pos.1] < bdN par :=
    lt_of_lt_of_le hv_lt_A (by simp [par, bdN_eq])
  have hds_cIdx : domSize par (A.card + cIdx.1) = (posConstraints A B)[cIdx.1].2.length := by
    simp [par, domSize_eq, List.getD_eq_getElem?_getD, cIdx.isLt]
  have get_lt_Q (x : List ℕ) (hx : ValidVec par x) :
      x.getD (A.card + cIdx.1) 0 < (posConstraints A B)[cIdx.1].2.length := by
    rw [← hds_cIdx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hx.1 ▸ hAcIdx_lt),
      Option.getD_some]
    exact hx.2 _ (hx.1 ▸ hAcIdx_lt)
  have hValid := validBD_of_posConstraints (tables := tables) hW.1 hAwf hlen hBne
  let Q := (posConstraints A B)[cIdx.1].2
  have hQ : Q = dedupTuples (B.rels[j.1]'(hlen ▸ j.isLt)).2 := hQeq
  have huc := get_lt_Q u hu
  have hvc := get_lt_Q v hv
  have hwc := get_lt_Q w hw
  have huq := (mem_binConstraint_E_iff huc).1 huE
  have hvq := (mem_binConstraint_E_iff hvc).1 hvE
  have hwq := (mem_binConstraint_E_iff hwc).1 hwE
  have hB1 : Q[u.getD (A.card + cIdx.1) 0] ∈ (B.rels[j.1]'(hlen ▸ j.isLt)).2 := by
    refine mem_dedupTuples.1 ?_
    rw [← hQ]
    exact List.getElem_mem huc
  have hB2 : Q[v.getD (A.card + cIdx.1) 0] ∈ (B.rels[j.1]'(hlen ▸ j.isLt)).2 := by
    refine mem_dedupTuples.1 ?_
    rw [← hQ]
    exact List.getElem_mem hvc
  have hB3 : Q[w.getD (A.card + cIdx.1) 0] ∈ (B.rels[j.1]'(hlen ▸ j.isLt)).2 := by
    refine mem_dedupTuples.1 ?_
    rw [← hQ]
    exact List.getElem_mem hwc
  have hmtB : mTuple B.card (tables.getD 0 [])
      Q[u.getD (A.card + cIdx.1) 0] Q[v.getD (A.card + cIdx.1) 0]
      Q[w.getD (A.card + cIdx.1) 0] ∈ (B.rels[j.1]'(hlen ▸ j.isLt)).2 :=
    mTuple_mem_rel hW (j := ⟨j.1, hlen ▸ j.isLt⟩) hB1 hB2 hB3
  have hmtQ : mTuple B.card (tables.getD 0 [])
      Q[u.getD (A.card + cIdx.1) 0] Q[v.getD (A.card + cIdx.1) 0]
      Q[w.getD (A.card + cIdx.1) 0] ∈ Q := by
    have hm := mem_dedupTuples.2 hmtB
    rwa [← hQ] at hm
  have hmvLen : (mVec par u v w).length = bdN par := (validVec_mVec hValid hu hv hw).1
  have hu_get : u[A.card + cIdx.1]'(hu.1 ▸ hAcIdx_lt) = u.getD (A.card + cIdx.1) 0 := by
    simp [List.getD_eq_getElem?_getD, hu.1 ▸ hAcIdx_lt]
  have hv_get : v[A.card + cIdx.1]'(hv.1 ▸ hAcIdx_lt) = v.getD (A.card + cIdx.1) 0 := by
    simp [List.getD_eq_getElem?_getD, hv.1 ▸ hAcIdx_lt]
  have hw_get : w[A.card + cIdx.1]'(hw.1 ▸ hAcIdx_lt) = w.getD (A.card + cIdx.1) 0 := by
    simp [List.getD_eq_getElem?_getD, hw.1 ▸ hAcIdx_lt]
  have hmc_val : (mVec par u v w).getD (A.card + cIdx.1) 0 =
      Q.idxOf (mTuple B.card (tables.getD 0 []) Q[u.getD (A.card + cIdx.1) 0]
        Q[v.getD (A.card + cIdx.1) 0] Q[w.getD (A.card + cIdx.1) 0]) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hmvLen ▸ hAcIdx_lt),
      Option.getD_some, mVec_getElem hu.1 hv.1 hw.1 hAcIdx_lt, hu_get, hv_get, hw_get]
    have hnlt : ¬ (A.card + cIdx.1 < par.2.2.1) := by simp [par]
    have hQget : par.2.2.2.getD (A.card + cIdx.1 - par.2.2.1) [] = Q := by
      simp [par, Q, List.getD_eq_getElem?_getD, cIdx.isLt]
    have hidx_lt : Q.idxOf (mTuple B.card (tables.getD 0 []) Q[u.getD (A.card + cIdx.1) 0]
        Q[v.getD (A.card + cIdx.1) 0] Q[w.getD (A.card + cIdx.1) 0]) < Q.length :=
      List.idxOf_lt_length_iff.2 hmtQ
    simp only [mCoord_eq, hnlt, ↓reduceIte, hQget]
    have hq1 : Q.getD (u.getD (A.card + cIdx.1) 0) [] = Q[u.getD (A.card + cIdx.1) 0] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem huc, Option.getD_some]
    have hq2 : Q.getD (v.getD (A.card + cIdx.1) 0) [] = Q[v.getD (A.card + cIdx.1) 0] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvc, Option.getD_some]
    have hq3 : Q.getD (w.getD (A.card + cIdx.1) 0) [] = Q[w.getD (A.card + cIdx.1) 0] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hwc, Option.getD_some]
    rw [hq1, hq2, hq3]
    simp only [List.getD_eq_getElem?_getD] at hidx_lt ⊢
    split_ifs with h
    · rfl
    · exact absurd hidx_lt h
  have hmc_lt : (mVec par u v w).getD (A.card + cIdx.1) 0 < Q.length := by
    rw [hmc_val]; exact List.idxOf_lt_length_iff.2 hmtQ
  rw [mem_binConstraint_E_iff hmc_lt]
  have hQidx : Q[(mVec par u v w).getD (A.card + cIdx.1) 0] =
      mTuple B.card (tables.getD 0 []) Q[u.getD (A.card + cIdx.1) 0]
        Q[v.getD (A.card + cIdx.1) 0] Q[w.getD (A.card + cIdx.1) 0] := by
    simp only [hmc_val, List.getElem_idxOf]
  rw [hQidx]
  have hmv1 : (mVec par u v w).getD (posConstraints A B)[cIdx.1].1[pos.1] 0 =
      mBase B.card (tables.getD 0 []) (u.getD (posConstraints A B)[cIdx.1].1[pos.1] 0)
        (v.getD (posConstraints A B)[cIdx.1].1[pos.1] 0)
        (w.getD (posConstraints A B)[cIdx.1].1[pos.1] 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hmvLen ▸ hv_lt_N),
      Option.getD_some, mVec_getElem hu.1 hv.1 hw.1 hv_lt_N]
    simp [par, mCoord_eq, hv_lt_A, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (hu.1 ▸ hv_lt_N), List.getElem?_eq_getElem (hv.1 ▸ hv_lt_N),
      List.getElem?_eq_getElem (hw.1 ▸ hv_lt_N)]
  have hl1 := (hW.2.1 _ (List.getElem_mem (hlen ▸ j.isLt)) _ hB1).1
  have hl2 := (hW.2.1 _ (List.getElem_mem (hlen ▸ j.isLt)) _ hB2).1
  have hl3 := (hW.2.1 _ (List.getElem_mem (hlen ▸ j.isLt)) _ hB3).1
  have hpos_r : pos.1 < (B.rels[j.1]'(hlen ▸ j.isLt)).1 := by
    rw [← har j, ← htLen]; exact pos.isLt
  have hp1 : pos.1 < Q[u.getD (A.card + cIdx.1) 0].length := hl1.symm ▸ hpos_r
  have hp2 : pos.1 < Q[v.getD (A.card + cIdx.1) 0].length := hl2.symm ▸ hpos_r
  have hp3 : pos.1 < Q[w.getD (A.card + cIdx.1) 0].length := hl3.symm ▸ hpos_r
  have hlen_mt : pos.1 < (mTuple B.card (tables.getD 0 []) Q[u.getD (A.card + cIdx.1) 0]
      Q[v.getD (A.card + cIdx.1) 0] Q[w.getD (A.card + cIdx.1) 0]).length := by
    rw [mTuple_length hl1 hl2 hl3]; exact hpos_r
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_mt, Option.getD_some,
    mTuple_getElem hl1 hl2 hl3 hpos_r, hmv1]
  have huq' : Q[u.getD (A.card + cIdx.1) 0][pos.1]'hp1 =
      u.getD (posConstraints A B)[cIdx.1].1[pos.1] 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp1, Option.getD_some] at huq
    exact huq
  have hvq' : Q[v.getD (A.card + cIdx.1) 0][pos.1]'hp2 =
      v.getD (posConstraints A B)[cIdx.1].1[pos.1] 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp2, Option.getD_some] at hvq
    exact hvq
  have hwq' : Q[w.getD (A.card + cIdx.1) 0][pos.1]'hp3 =
      w.getD (posConstraints A B)[cIdx.1].1[pos.1] 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp3, Option.getD_some] at hwq
    exact hwq
  rw [huq', hvq', hwq']

private theorem mem_posConstraints_of_pos {A B : RelStructure}
    (hlen : A.rels.length = B.rels.length)
    {j : Fin A.rels.length} (hjpos : 0 < A.rels[j.1].1) {t : List ℕ} (ht : t ∈ A.rels[j.1].2) :
    (t, dedupTuples (B.rels[j.1]'(hlen ▸ j.isLt)).2) ∈ posConstraints A B := by
  simp only [posConstraints_eq, List.mem_flatMap]
  refine ⟨(A.rels[j.1], B.rels[j.1]'(hlen ▸ j.isLt)),
    List.mem_iff_getElem.2 ⟨j.1, by rw [List.length_zip]; exact lt_min j.isLt (hlen ▸ j.isLt),
      by simp⟩,
    ?_⟩
  simp [hjpos, ht]

private theorem hom_iff_exists_valid_sol {A B : RelStructure} {tables : List (List ℕ)}
    (hAwf : A.WellFormed) (hBwf : B.WellFormed) (_hBpos : 0 < B.card)
    (hlen : A.rels.length = B.rels.length)
    (har : ∀ j : Fin A.rels.length, (A.rels[j.1]).1 = (B.rels[j.1]'(hlen ▸ j.isLt)).1)
    (hBne : ∀ j : Fin A.rels.length,
      A.rels[j.1].2 ≠ [] → (B.rels[j.1]'(hlen ▸ j.isLt)).2 ≠ []) :
    let par : BDParams :=
      (B.card, (tables.getD 0 [], (A.card, (posConstraints A B).map Prod.snd)))
    A.HasHomomorphism B ↔
      ∃ x, ValidVec par x ∧
        ∀ c ∈ binConstraints A B, (x.getD c.1 0, x.getD c.2.1 0) ∈ c.2.2 := by
  intro par
  constructor
  · rintro ⟨h, _, hrel⟩
    let x1 : List ℕ := (List.finRange A.card).map fun v => (h v).1
    let x2 : List ℕ := (posConstraints A B).map fun cq =>
      cq.2.idxOf (cq.1.map fun v => if hv : v < A.card then (h ⟨v, hv⟩).1 else 0)
    have hx1_len : x1.length = A.card := by simp [x1]
    have hx2_len : x2.length = (posConstraints A B).length := by simp [x2]
    have hx2_lt : ∀ cIdx : Fin (posConstraints A B).length,
        let cq := (posConstraints A B)[cIdx.1]
        let s := cq.1.map fun v => if hv : v < A.card then (h ⟨v, hv⟩).1 else 0
        s ∈ cq.2 ∧ cq.2.idxOf s < cq.2.length := by
      intro cIdx
      obtain ⟨j, _, htMem, htLen, htBd, hQeq⟩ := posConstraints_getElem hAwf hlen cIdx
      let a : Fin A.rels[j.1].1 → Fin A.card := fun p =>
        ⟨(posConstraints A B)[cIdx.1].1[p.1]'(by rw [htLen]; exact p.isLt),
          htBd _ (List.getElem_mem _)⟩
      have ha_eq : List.ofFn (fun p => (a p).1) = (posConstraints A B)[cIdx.1].1 := by
        apply List.ext_getElem (by simp [htLen])
        intro m hm1 hm2; simp [a]
      have ha_mem : List.ofFn (fun p => (a p).1) ∈ A.rels[j.1].2 := by rwa [ha_eq]
      have hB_mem := (hrel j.1 j.isLt (hlen ▸ j.isLt)).2 a ha_mem
      have hs_eq : ((posConstraints A B)[cIdx.1].1.map
          fun v => if hv : v < A.card then (h ⟨v, hv⟩).1 else 0) =
          List.ofFn (fun p => (h (a p)).1) := by
        apply List.ext_getElem (by simp [htLen])
        intro m hm1 hm2
        have hm1' : m < (posConstraints A B)[cIdx.1].1.length := by simpa using hm1
        have hltA : (posConstraints A B)[cIdx.1].1[m] < A.card := htBd _ (List.getElem_mem _)
        simp [a, hltA]
      have hs_in_Q : ((posConstraints A B)[cIdx.1].1.map
          fun v => if hv : v < A.card then (h ⟨v, hv⟩).1 else 0) ∈
          (posConstraints A B)[cIdx.1].2 := by
        rw [hs_eq, hQeq]; exact mem_dedupTuples.2 hB_mem
      exact ⟨hs_in_Q, List.idxOf_lt_length_iff.2 hs_in_Q⟩
    refine ⟨x1 ++ x2, ⟨?_, ?_⟩, ?_⟩
    · simp [bdN_eq, par, hx1_len, hx2_len]
    · intro k hk
      by_cases hkn : k < A.card
      · have hget : (x1 ++ x2)[k] = (h ⟨k, hkn⟩).1 := by
          rw [List.getElem_append_left (hx1_len ▸ hkn)]
          simp [x1]
        simp [domSize_eq, par, hkn, hget]
      · have hk1 : k - A.card < (posConstraints A B).length := by
          simp only [List.length_append, hx1_len, hx2_len] at hk; omega
        have hget : (x1 ++ x2)[k] = x2[k - A.card] := by
          rw [List.getElem_append_right (by omega)]; simp [hx1_len]
        have hlt := (hx2_lt ⟨k - A.card, hk1⟩).2
        simp only [domSize_eq, par, hkn, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_eq_getElem hk1, Option.map_some, Option.getD_some]
        simpa [x2, hget] using hlt
    · intro c hc
      obtain ⟨cIdx, pos, rfl⟩ := binConstraints_spec hc
      obtain ⟨_, _, _, _, htBd, _⟩ := posConstraints_getElem hAwf hlen cIdx
      let t := (posConstraints A B)[cIdx.1].1
      let Q := (posConstraints A B)[cIdx.1].2
      let s := t.map fun v => if hv : v < A.card then (h ⟨v, hv⟩).1 else 0
      have hv_lt_A : t[pos.1] < A.card := htBd _ (List.getElem_mem pos.isLt)
      have hx_cIdx : (x1 ++ x2).getD (A.card + cIdx.1) 0 = Q.idxOf s := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp [hx1_len, hx2_len, cIdx.isLt]),
          Option.getD_some, List.getElem_append_right (by omega)]
        simp [hx1_len, x2, t, Q, s]
      have hx_v : (x1 ++ x2).getD t[pos.1] 0 = (h ⟨t[pos.1], hv_lt_A⟩).1 := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem
            (by
              rw [List.length_append, hx1_len]
              exact lt_of_lt_of_le hv_lt_A (Nat.le_add_right _ _)),
          Option.getD_some, List.getElem_append_left (hx1_len ▸ hv_lt_A)]
        simp [x1]
      have hidx_lt : Q.idxOf s < Q.length := (hx2_lt cIdx).2
      rw [hx_cIdx, mem_binConstraint_E_iff hidx_lt]
      have hQs : Q[Q.idxOf s] = s := List.getElem_idxOf hidx_lt
      rw [hQs, hx_v]
      simp [s, t, List.getD_eq_getElem?_getD, hv_lt_A]
  · rintro ⟨x, hxV, hxbin⟩
    let h : Fin A.card → Fin B.card := fun v =>
      ⟨x.getD v.1 0, by
        have hvN : v.1 < bdN par := lt_of_lt_of_le v.isLt (by simp [par, bdN_eq])
        have hd := hxV.2 v.1 (hxV.1 ▸ hvN)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hxV.1 ▸ hvN), Option.getD_some]
        simpa [domSize_eq, par, v.isLt] using hd⟩
    refine ⟨h, hlen, fun j hjA hjB => ⟨har ⟨j, hjA⟩, fun a ha => ?_⟩⟩
    by_cases hjpos : 0 < A.rels[j].1
    · let t := List.ofFn (fun p => (a p).1)
      let Q := dedupTuples (B.rels[j]'(hlen ▸ hjA)).2
      have hmemP : (t, Q) ∈ posConstraints A B :=
        mem_posConstraints_of_pos hlen (j := ⟨j, hjA⟩) hjpos ha
      obtain ⟨cIdx, hcIdx_lt, hcIdx_eq⟩ := List.mem_iff_getElem.1 hmemP
      have hAc_lt : A.card + cIdx < bdN par := by simp [par, bdN_eq, hcIdx_lt]
      have hcIdx_val_lt : x.getD (A.card + cIdx) 0 < Q.length := by
        have hx2 := hxV.2 (A.card + cIdx) (hxV.1 ▸ hAc_lt)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hxV.1 ▸ hAc_lt),
          Option.getD_some]
        have hds : domSize par (A.card + cIdx) = Q.length := by
          have hQ2 : (posConstraints A B)[cIdx].2 = Q := congrArg Prod.snd hcIdx_eq
          simp [domSize_eq, par, List.getD_eq_getElem?_getD, hcIdx_lt, hQ2]
        rwa [hds] at hx2
      let s := Q[x.getD (A.card + cIdx) 0]
      have hs_memB : s ∈ B.rels[j].2 := mem_dedupTuples.1 (List.getElem_mem hcIdx_val_lt)
      have hs_len : s.length = A.rels[j].1 := by
        rw [har ⟨j, hjA⟩]; exact (hBwf _ (List.getElem_mem hjB) _ hs_memB).1
      have hEq : List.ofFn (fun p => (h (a p)).1) = s := by
        apply List.ext_getElem (by simp [hs_len])
        intro p hp1 hp2
        have hpA : p < A.rels[j].1 := by simpa using hp1
        have hp_t : p < t.length := by simp [t, hpA]
        have hcBin : (A.card + cIdx, (t[p],
            Q.zipIdx.map fun qidx => (qidx.2, qidx.1.getD p 0))) ∈ binConstraints A B := by
          simp only [binConstraints_eq, List.mem_flatMap, List.mem_map,
            List.mem_zipIdx_iff_getElem?]
          refine ⟨((t, Q), cIdx), List.getElem?_eq_getElem hcIdx_lt |>.trans (by simp [hcIdx_eq]),
            (t[p], p), List.getElem?_eq_getElem hp_t, rfl⟩
        have hxE := hxbin _ hcBin
        dsimp only at hxE
        have hget_s := (mem_binConstraint_E_iff hcIdx_val_lt).1 hxE
        have htp : t[p] = (a ⟨p, hpA⟩).1 := by simp [t]
        rw [List.getElem_ofFn]
        dsimp only [h]
        rw [← htp, ← hget_s, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp2,
          Option.getD_some]
      rwa [hEq]
    · have hj0 : A.rels[j].1 = 0 := by omega
      have hjB0 : B.rels[j].1 = 0 := (har ⟨j, hjA⟩).symm.trans hj0
      have hBne_j : B.rels[j].2 ≠ [] := hBne ⟨j, hjA⟩ (List.ne_nil_of_mem ha)
      obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hBne_j
      have hslen : s.length = 0 := (hBwf _ (List.getElem_mem hjB) s hs).1.trans hjB0
      obtain rfl : s = [] := List.eq_nil_of_length_eq_zero hslen
      have hnil : (List.ofFn fun p : Fin A.rels[j].1 => (h (a p)).1) = [] :=
        List.eq_nil_of_length_eq_zero (by simp [hj0])
      rwa [hnil]

private theorem isCompactRep_iff {par : BDParams} {R : List (List ℕ)} {S₁ S₂ : List ℕ → Prop}
    (hRep : IsCompactRep par R S₁) (hiff : ∀ x, S₁ x ↔ S₂ x) :
    IsCompactRep par R S₂ := by
  refine ⟨fun r hr => ⟨(hRep.1 r hr).1, (hiff r).1 (hRep.1 r hr).2⟩,
    fun ⟨x, hxV, hx2⟩ => hRep.2.1 ⟨x, hxV, (hiff x).2 hx2⟩, ?_⟩
  intro i a b haV hbV ha2 hb2 htake hne
  exact hRep.2.2 i a b haV hbV ((hiff a).2 ha2) ((hiff b).2 hb2) htake hne

private theorem solveMaltsevCore_compactRep {A B : RelStructure} {tables : List (List ℕ)}
    (hW : OpWitness sigmaMaltsev [()] B tables) (hAwf : A.WellFormed)
    (hlen : A.rels.length = B.rels.length)
    (har : ∀ j : Fin A.rels.length, (A.rels[j.1]).1 = (B.rels[j.1]'(hlen ▸ j.isLt)).1)
    (hBne : ∀ j : Fin A.rels.length,
      A.rels[j.1].2 ≠ [] → (B.rels[j.1]'(hlen ▸ j.isLt)).2 ≠ []) :
    let par : BDParams :=
      (B.card, (tables.getD 0 [], (A.card, (posConstraints A B).map Prod.snd)))
    IsCompactRep par (solveMaltsevCore par (binConstraints A B))
      (fun x => ∀ c ∈ binConstraints A B, (x.getD c.1 0, x.getD c.2.1 0) ∈ c.2.2) := by
  intro par
  have hValid := validBD_of_posConstraints (tables := tables) hW.1 hAwf hlen hBne
  have hBD := bdFromMaltsev_of_posConstraints (tables := tables) hAwf hlen
  have hprefix : ∀ k ≤ (binConstraints A B).length,
      IsCompactRep par
        (((binConstraints A B).take k).foldl
          (fun acc c => nextStep par c.1 c.2.1 c.2.2 acc) (initR par))
        (fun x => ∀ c ∈ (binConstraints A B).take k, (x.getD c.1 0, x.getD c.2.1 0) ∈ c.2.2) ∧
      (∀ u v w, ValidVec par u → ValidVec par v → ValidVec par w →
        (∀ c ∈ (binConstraints A B).take k, (u.getD c.1 0, u.getD c.2.1 0) ∈ c.2.2) →
        (∀ c ∈ (binConstraints A B).take k, (v.getD c.1 0, v.getD c.2.1 0) ∈ c.2.2) →
        (∀ c ∈ (binConstraints A B).take k, (w.getD c.1 0, w.getD c.2.1 0) ∈ c.2.2) →
        ∀ c ∈ (binConstraints A B).take k,
          ((mVec par u v w).getD c.1 0, (mVec par u v w).getD c.2.1 0) ∈ c.2.2) := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.take_zero, List.foldl_nil, List.not_mem_nil, false_implies, implies_true]
      exact ⟨initR_compactRep hValid, trivial⟩
    | succ k ih =>
      obtain ⟨ihRep, ihClosed⟩ := ih (by omega)
      have hklt : k < (binConstraints A B).length := by omega
      let ck := (binConstraints A B)[k]
      have htake_eq : (binConstraints A B).take (k + 1) = (binConstraints A B).take k ++ [ck] :=
        List.take_succ_eq_append_getElem hklt
      have hclosed_ck := binConstraint_mVec_closed hW hAwf hlen har hBne (List.getElem_mem hklt)
      dsimp only at hclosed_ck
      have hiff : ∀ x : List ℕ,
          ((∀ c ∈ (binConstraints A B).take k, (x.getD c.1 0, x.getD c.2.1 0) ∈ c.2.2) ∧
            (x.getD ck.1 0, x.getD ck.2.1 0) ∈ ck.2.2) ↔
          (∀ c ∈ (binConstraints A B).take (k + 1), (x.getD c.1 0, x.getD c.2.1 0) ∈ c.2.2) := by
        intro x
        rw [htake_eq]
        constructor
        · rintro ⟨h1, h2⟩ c hc
          rw [List.mem_append, List.mem_singleton] at hc
          rcases hc with hc | rfl
          · exact h1 c hc
          · exact h2
        · intro h
          exact ⟨fun c hc => h c (List.mem_append_left _ hc),
            h ck (List.mem_append_right _ List.mem_cons_self)⟩
      have hnextRep := nextStep_preserves_compactRep hW hBD hValid ihRep ihClosed ck.1 ck.2.1
        ck.2.2 (fun u v w hu hv hw _ _ _ => hclosed_ck u v w hu hv hw)
      have hfold : ((binConstraints A B).take (k + 1)).foldl
            (fun acc c => nextStep par c.1 c.2.1 c.2.2 acc) (initR par) =
          nextStep par ck.1 ck.2.1 ck.2.2 (((binConstraints A B).take k).foldl
            (fun acc c => nextStep par c.1 c.2.1 c.2.2 acc) (initR par)) := by
        rw [htake_eq, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨?_, ?_⟩
      · rw [hfold]
        exact isCompactRep_iff hnextRep hiff
      · intro u v w hu hv hw hSu hSv hSw c hc
        rw [htake_eq, List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | rfl
        · exact ihClosed u v w hu hv hw
            (fun d hd => hSu d (by rw [htake_eq]; exact List.mem_append_left _ hd))
            (fun d hd => hSv d (by rw [htake_eq]; exact List.mem_append_left _ hd))
            (fun d hd => hSw d (by rw [htake_eq]; exact List.mem_append_left _ hd))
            c hc
        · exact hclosed_ck u v w hu hv hw
            (hSu ck (by rw [htake_eq]; exact List.mem_append_right _ List.mem_cons_self))
            (hSv ck (by rw [htake_eq]; exact List.mem_append_right _ List.mem_cons_self))
            (hSw ck (by rw [htake_eq]; exact List.mem_append_right _ List.mem_cons_self))
  have hinit : initRSafe par = initR par := by rw [initRSafe_eq, hValid]; rfl
  simpa [solveMaltsevCore_eq, hinit] using (hprefix (binConstraints A B).length le_rfl).1

theorem solveMaltsevCSP_eq_true_iff {A B : RelStructure} {tables : List (List ℕ)}
    (hAwf : A.WellFormed) (hBwf : B.WellFormed) (hBpos : 0 < B.card)
    (hsig : A.SameSignature B) (hW : OpWitness sigmaMaltsev [()] B tables) :
    solveMaltsevCSP ((A, B), tables) = true ↔ A.HasHomomorphism B := by
  have hlen : A.rels.length = B.rels.length := by
    have := congrArg List.length hsig; simpa [RelStructure.signature_eq_map] using this
  have har (j : Fin A.rels.length) : (A.rels[j.1]).1 = (B.rels[j.1]'(hlen ▸ j.isLt)).1 := by
    have := congrArg (·[j.1]?) hsig
    simp only [RelStructure.signature_eq_map, List.getElem?_map] at this
    rw [List.getElem?_eq_getElem j.isLt, List.getElem?_eq_getElem (hlen ▸ j.isLt)] at this
    exact Option.some.inj (by simpa using this)
  by_cases hguard : emptyGuard A B = true
  · have hBne := (emptyGuard_eq_true_iff hlen).1 hguard
    by_cases htriv : ((A.card == 0) || (posConstraints A B).isEmpty) = true
    · have hres : solveMaltsevCSP ((A, B), tables) = true := by
        simp [solveMaltsevCSP, hguard, htriv]
      rw [hres]
      refine iff_of_true rfl ⟨fun _ => ⟨0, hBpos⟩, hlen, fun j hjA hjB => ⟨har ⟨j, hjA⟩,
        fun a ha => ?_⟩⟩
      have hjpos0 : A.rels[j].1 = 0 := by
        rcases (Bool.or_eq_true _ _).mp htriv with hA0 | hcs0
        · rw [beq_iff_eq] at hA0
          by_contra hpos
          have hp : 0 < A.rels[j].1 := Nat.pos_of_ne_zero hpos
          have := (a ⟨0, hp⟩).isLt
          omega
        · by_contra hpos
          have hp : 0 < A.rels[j].1 := Nat.pos_of_ne_zero hpos
          have hmem := mem_posConstraints_of_pos hlen (j := ⟨j, hjA⟩) hp ha
          cases hcs : posConstraints A B with
          | nil => rw [hcs] at hmem; exact List.not_mem_nil hmem
          | cons _ _ => simp [hcs] at hcs0
      have hjB0 : B.rels[j].1 = 0 := (har ⟨j, hjA⟩).symm.trans hjpos0
      obtain ⟨s0, hs0⟩ := List.exists_mem_of_ne_nil _ (hBne ⟨j, hjA⟩ (List.ne_nil_of_mem ha))
      have hs0_len : s0.length = 0 := (hBwf _ (List.getElem_mem hjB) s0 hs0).1.trans hjB0
      obtain rfl : s0 = [] := List.eq_nil_of_length_eq_zero hs0_len
      have hnil : (List.ofFn fun _ : Fin A.rels[j].1 => (⟨0, hBpos⟩ : Fin B.card).1) = [] :=
        List.eq_nil_of_length_eq_zero (by simp [hjpos0])
      rwa [hnil]
    · have htriv_f : ((A.card == 0) || (posConstraints A B).isEmpty) = false :=
        Bool.eq_false_iff.2 htriv
      let par : BDParams :=
        (B.card, (tables.getD 0 [], (A.card, (posConstraints A B).map Prod.snd)))
      have hsol_eq : solveMaltsevCSP ((A, B), tables) =
          !(solveMaltsevCore par (binConstraints A B)).isEmpty := by
        simp [solveMaltsevCSP, hguard, htriv_f, par]
      have hhom := hom_iff_exists_valid_sol (tables := tables) hAwf hBwf hBpos hlen har hBne
      dsimp only at hhom
      rw [hsol_eq, hhom]
      have hRep := solveMaltsevCore_compactRep hW hAwf hlen har hBne
      dsimp only at hRep
      constructor
      · intro hne
        cases hcore : solveMaltsevCore par (binConstraints A B) with
        | nil => simp [hcore] at hne
        | cons r rs =>
          exact ⟨r, hRep.1 r (by rw [hcore]; exact List.mem_cons_self)⟩
      · intro hex
        have hne := hRep.2.1 hex
        cases hcore : solveMaltsevCore par (binConstraints A B) with
        | nil => exact False.elim (hne hcore)
        | cons r rs => rfl
  · have hguard_f : emptyGuard A B = false := Bool.eq_false_iff.2 hguard
    have hres : solveMaltsevCSP ((A, B), tables) = false := by simp [solveMaltsevCSP, hguard_f]
    rw [hres, Bool.false_eq_true, false_iff]
    rintro ⟨h, _, hrel⟩
    apply hguard
    rw [emptyGuard_eq_true_iff hlen]
    intro j hAne
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hAne
    obtain ⟨htlen, htbd⟩ := hAwf _ (List.getElem_mem j.isLt) t ht
    let a : Fin A.rels[j.1].1 → Fin A.card := fun pos =>
      ⟨t[pos.1]'(htlen.symm ▸ pos.isLt), htbd _ (List.getElem_mem _)⟩
    have ha_mem : List.ofFn (fun pos => (a pos).1) ∈ A.rels[j.1].2 := by
      rwa [show (List.ofFn fun pos : Fin A.rels[j.1].1 => (a pos).1) = t by
        apply List.ext_getElem (by simp [htlen])
        intro m hm1 hm2; simp [a]]
    exact List.ne_nil_of_mem ((hrel j.1 j.isLt (hlen ▸ j.isLt)).2 a ha_mem)

/-! ### Semiuniform Maltsev CSP Tractability and Corollary 11 -/

/-- **Bulatov–Dalmau Theorem (semiuniform)**: `SemiuniformCSPInP sigmaMaltsev [()]`. -/
theorem semiuniformCSP_sigmaMaltsev_in_P : SemiuniformCSPInP sigmaMaltsev [()] :=
  ⟨solveMaltsevCSP, computableInPolyTime_solveMaltsevCSP,
    fun _ _ _ hAwf hBwf hBpos hsig hW => solveMaltsevCSP_eq_true_iff hAwf hBwf hBpos hsig hW⟩

/-- `sigmaHeap` is an idempotent set of identities. -/
theorem sigmaHeap_isIdempotent : sigmaHeap.IsIdempotent := by
  intro f D _ C I hIC hI α
  cases f
  have h1 := hI _ (Set.mem_union_left _ (Set.mem_insert _ _)) (fun _ => α 0)
  change I () (fun i : Fin 3 =>
    Term.eval I (fun _ => α 0) (![Term.var 0, Term.var 0, Term.var 1] i)) = α 0 at h1
  have harg : (fun _ : Fin 3 => α 0) =
      fun i : Fin 3 => Term.eval I (fun _ => α 0) (![Term.var 0, Term.var 0, Term.var 1] i) := by
    funext i; fin_cases i <;> rfl
  change I () (fun _ => α 0) = α 0
  exact (congrArg (I ()) harg).trans h1

/-- **Corollary 11**: `PCMeta(sigmaHeap, sigmaMaltsev)` is in `P` if and only if the uniform CSP
for `sigmaHeap` (coset structures) is in `P`. -/
theorem corollary11_pcmeta_iff_uniformCSP :
    PCMetaInP sigmaHeap sigmaMaltsev ([()] : List (singleSymSig 3).Sym) ↔
      UniformCSPInP sigmaHeap := by
  constructor
  · intro hpc
    exact proposition8_uniform_of_pcmeta_semiuniform [()] hpc semiuniformCSP_sigmaMaltsev_in_P
  · intro hunif
    exact proposition7_pcmeta_in_P entails_sigmaHeap_sigmaMaltsev sigmaHeap_isIdempotent
      sigmaMaltsev_isLinear (fun f => by cases f; exact List.mem_cons_self)
      (List.nodup_singleton ()) (ids := sigmaMaltsevIds)
      (fun e => by simp [mem_sigmaMaltsev_iff, sigmaMaltsevIds_eq]) hunif

end Papers.lipics_icalp_2026_169
