module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Pratt, "Breaking the $2^n$ barrier
   for graph $k$-coloring", arXiv:2607.27159, https://arxiv.org/abs/2607.27159. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27159.ForcingTable

import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.ZipTransducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.WordTransducers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Forcing Lemma Core Algorithms and Correctness (`lem:forcing`, `main.tex:230-254`)

This module implements the preprocessing and query algorithms for `Lemma lem:forcing`
(`main.tex:230-254`), together with the preprocessing complexity bound and complete correctness,
soundness, and lookup-table equivalence proofs. Query complexity and the full `lemma_forcing`
theorem live in `Forcing.lean`.

## Main definitions

* `Papers.arxiv_2607_27159.ForcingTable`, `Papers.arxiv_2607_27159.encForcingTable`:
  flat lookup table of `(R_bits, S_mask)` tuples and its canonical encoding.
* `Papers.arxiv_2607_27159.preprocessForcing`: preprocessing algorithm of `lem:forcing`.
* `Papers.arxiv_2607_27159.queryForcingFromHits`, `Papers.arxiv_2607_27159.queryForcing`,
  `Papers.arxiv_2607_27159.ramLookupHits`, `Papers.arxiv_2607_27159.lookupForcingHits`:
  query algorithms of `lem:forcing`.

## Main results

* `Papers.arxiv_2607_27159.mem_preprocessForcing_iff`,
  `Papers.arxiv_2607_27159.computableInO_preprocessForcing`,
  `Papers.arxiv_2607_27159.computableInO_lookupForcingHits`: exact membership and
  multi-tape TM complexity of preprocessing and linear table lookup.
* `Papers.arxiv_2607_27159.queryForcingFromHits_correct`,
  `Papers.arxiv_2607_27159.queryForcing_correct`,
  `Papers.arxiv_2607_27159.queryForcing_sound`: exact query correctness and unconditional
  soundness.
-/

public section

namespace Papers.arxiv_2607_27159

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Lookup table representation and preprocessing -/

/-- Flat lookup table storing `(R_bits, S_mask)` tuples for all `η`-good palettes `R`
(`main.tex:239`). -/
abbrev ForcingTable := List (List Bool × List Bool)

/-- Canonical binary encoding of `ForcingTable`. -/
def encForcingTable : ForcingTable ↪ List Bool :=
  encList (encPair encBits encBits)

/-- Explicit encoding equality for `encForcingTable`. -/
theorem encForcingTable_apply (H : ForcingTable) :
    encForcingTable H = encList (encPair encBits encBits) H := by rfl

/-- Preprocess one fixed palette `R_bits`: if its profile mass is at most `s = (num * n) / den`,
emit `(R_bits, T)` for every `R`-realizable `T ∈ lexBounded n s`. -/
def preprocessPalette (k num den : ℕ) (x : ProfileInput k) (R_bits : List Bool) : ForcingTable :=
  let s := (num * x.G.n) / den
  if decide (paletteCountBits k (profileCountsList x.p) R_bits ≤ s) then
    (paletteRealTable k x.G (profileCountsList x.p) R_bits s).flatMap
      fun row => if row.2 then [(R_bits, row.1)] else []
  else []

/-- Full preprocessing step of `Lemma lem:forcing` (`main.tex:237-239`): iterate over all `2 ^ k`
palettes `R_bits ∈ lexBounded k k` and collect all `(R_bits, T)` tuples into `H`. -/
def preprocessForcing (k num den : ℕ) (x : ProfileInput k) : ForcingTable :=
  (lexBounded k k).flatMap (preprocessPalette k num den x)

/-- Exact membership characterization for `preprocessForcing`. -/
theorem mem_preprocessForcing_iff {k num den : ℕ} (x : ProfileInput k) (R : Finset (Fin k))
    (T : List Bool) :
    (paletteBits k R, T) ∈ preprocessForcing k num den x ↔
      x.p.paletteCount R ≤ (num * x.G.n) / den ∧
      T.length = x.G.n ∧
      IsRealizable x.G.toSimpleGraph x.p R (setOfBits x.G.n T) := by
  rw [preprocessForcing, List.mem_flatMap]
  have hR_in : paletteBits k R ∈ lexBounded k k :=
    mem_lexBounded_iff.mpr ⟨length_paletteBits k R, by
      have h1 := bitWeight_range_map_getD k (paletteBits k R)
      have hmap : (List.range k).map (fun i => (paletteBits k R).getD i false) =
          paletteBits k R := by
        refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
        rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ false hi2]
      rw [hmap] at h1; rw [h1]
      simpa using (Finset.card_le_univ (setOfBits k (paletteBits k R)))⟩
  have hcnt : paletteCountBits k (profileCountsList x.p) (paletteBits k R) =
      x.p.paletteCount R := by
    have hfull : (R.filter fun i : Fin k => i.val < k) = R :=
      Finset.filter_eq_self.mpr fun i _ => i.isLt
    simpa [hfull] using paletteCountBits_eq x.p R le_rfl
  obtain ⟨b, hb_eq, hb_iff⟩ := paletteRealTable_correct x.G x.p R ((num * x.G.n) / den)
  constructor
  · rintro ⟨R_bits, _, hmem⟩
    dsimp only [preprocessPalette] at hmem
    split_ifs at hmem with hle
    · rw [List.mem_flatMap] at hmem
      rcases hmem with ⟨row, hrow, hpair⟩
      split_ifs at hpair with hrow2
      · rw [List.mem_singleton] at hpair
        obtain ⟨hReq, hTeq⟩ := Prod.mk.inj hpair
        subst hReq; subst hTeq
        have hle' : x.p.paletteCount R ≤ (num * x.G.n) / den := by
          rw [← hcnt]; exact decide_eq_true_eq.mp hle
        rw [hb_eq, List.mem_map] at hrow
        rcases hrow with ⟨bs, hbs, hreq⟩
        have h1 : bs = row.1 := congrArg Prod.fst hreq
        have h2 : b bs = row.2 := congrArg Prod.snd hreq
        rw [hrow2] at h2
        rw [← h1]
        exact ⟨hle', (mem_lexBounded_iff.mp hbs).1, (hb_iff bs hbs).mp h2⟩
      · exact absurd hpair List.not_mem_nil
    · exact absurd hmem List.not_mem_nil
  · rintro ⟨hle, hTlen, hreal⟩
    refine ⟨paletteBits k R, hR_in, ?_⟩
    dsimp only [preprocessPalette]
    have hle' : paletteCountBits k (profileCountsList x.p) (paletteBits k R) ≤
        (num * x.G.n) / den := hcnt.symm ▸ hle
    simp only [hle', decide_true, ↓reduceIte, List.mem_flatMap]
    rw [hb_eq]
    have hT_wt : bitWeight T ≤ (num * x.G.n) / den := by
      rw [bitWeight_eq_card_setOfBits hTlen, isRealizable_card hreal]
      exact hle
    have hT_mem : T ∈ lexBounded x.G.n ((num * x.G.n) / den) :=
      mem_lexBounded_iff.mpr ⟨hTlen, hT_wt⟩
    have hbT : b T = true := (hb_iff T hT_mem).mpr hreal
    refine ⟨(T, b T), List.mem_map.mpr ⟨T, hT_mem, rfl⟩, ?_⟩
    simp [hbT]

/-- Length and entry-width bounds for `preprocessForcing`. -/
theorem preprocessForcing_bounds (k num den : ℕ) (x : ProfileInput k) :
    (preprocessForcing k num den x).length ≤
      2 ^ k * ∑ i ∈ Finset.range ((num * x.G.n) / den + 1), x.G.n.choose i ∧
    ∀ e ∈ preprocessForcing k num den x, e.1.length = k ∧ e.2.length = x.G.n := by
  have hpal : ∀ R_bits ∈ lexBounded k k,
      (preprocessPalette k num den x R_bits).length ≤
        ∑ i ∈ Finset.range ((num * x.G.n) / den + 1), x.G.n.choose i ∧
      ∀ e ∈ preprocessPalette k num den x R_bits, e.1.length = k ∧ e.2.length = x.G.n := by
    intro R_bits hR
    have hRlen := (mem_lexBounded_iff.mp hR).1
    dsimp only [preprocessPalette]
    split_ifs with hle
    · obtain ⟨b, hb, _⟩ := paletteRealTable_correct x.G x.p (finsetOfPalette k R_bits)
        ((num * x.G.n) / den)
      rw [paletteBits_finsetOfPalette hRlen] at hb
      rw [hb]
      have hflat_le : ∀ l : List (List Bool),
          ((l.map fun bs => (bs, b bs)).flatMap
            fun row => if row.2 then [(R_bits, row.1)] else []).length ≤ l.length := by
        intro l; induction l with
        | nil => simp
        | cons a l ih =>
          rw [List.map_cons, List.flatMap_cons, List.length_append, List.length_cons]
          cases b a <;>
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, List.length_singleton] <;>
            omega
      refine ⟨(hflat_le _).trans_eq (length_lexBounded _ _), fun e he => ?_⟩
      rw [List.mem_flatMap] at he
      rcases he with ⟨row, hrow, hmem⟩
      rw [List.mem_map] at hrow
      rcases hrow with ⟨bs, hbs, rfl⟩
      split_ifs at hmem
      · rw [List.mem_singleton.mp hmem]
        exact ⟨hRlen, (mem_lexBounded_iff.mp hbs).1⟩
      · exact absurd hmem List.not_mem_nil
    · exact ⟨Nat.zero_le _, fun _ h => absurd h List.not_mem_nil⟩
  have hsum_le : ∀ (Rs : List (List Bool)), (∀ r ∈ Rs, r ∈ lexBounded k k) →
      (Rs.flatMap (preprocessPalette k num den x)).length ≤
        Rs.length * ∑ i ∈ Finset.range ((num * x.G.n) / den + 1), x.G.n.choose i ∧
      ∀ e ∈ Rs.flatMap (preprocessPalette k num den x), e.1.length = k ∧ e.2.length = x.G.n := by
    intro Rs hRs
    induction Rs with
    | nil => simp
    | cons r rs ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      have h1 := hpal r (hRs r (List.mem_cons_self ..))
      have h2 := ih fun q hq => hRs q (List.mem_cons_of_mem r hq)
      refine ⟨?_, fun e he => ?_⟩
      · rw [Nat.succ_mul]; omega
      · rcases List.mem_append.mp he with h | h
        · exact h1.2 e h
        · exact h2.2 e h
  have hres := hsum_le (lexBounded k k) fun _ h => h
  have hlen_k : (lexBounded k k).length = 2 ^ k := by
    rw [length_lexBounded, Nat.sum_range_choose]
  rw [hlen_k] at hres
  exact hres

/-- Multi-tape TM complexity of `preprocessForcing k num den`. -/
theorem computableInO_preprocessForcing (k num den : ℕ) :
    ∃ d, ComputableInO (preprocessForcing k num den) (encProfileInput k) encForcingTable
      (fun x => ((∑ i ∈ Finset.range ((num * x.G.n) / den + 1), x.G.n.choose i) + 1) *
        (x.G.n + 1) ^ d)
      (fun x => ((∑ i ∈ Finset.range ((num * x.G.n) / den + 1), x.G.n.choose i) + 1) *
        (x.G.n + 1) ^ d) := by
  let encIn := encProfileInput k
  have hpair_in : ComputableInPolyTime (fun x : ProfileInput k => (x.G, profileCountsList x.p))
      encIn (encPair AdjGraph.encAdjGraph (encList encUnary)) :=
    ComputableInPolyTime.of_eq fun x => (encProfileInput_apply x).symm
  have hG : ComputableInPolyTime (fun x : ProfileInput k => x.G) encIn AdjGraph.encAdjGraph :=
    (fst _ _).comp hpair_in
  have hC : ComputableInPolyTime (fun x : ProfileInput k => profileCountsList x.p)
      encIn (encList encUnary) := (snd _ _).comp hpair_in
  have hn := computableInPolyTime_adjGraph_n_unary.comp hG
  have hs : ComputableInPolyTime (fun x : ProfileInput k => (num * x.G.n) / den) encIn encUnary :=
    (unary_div_const den).comp (unary_mul' (const num) hn)
  have hlen_in : ∀ x : ProfileInput k,
      (encIn x).length + 1 ≤ (4 * k + 32) * (x.G.n + 1) ^ 2 := by
    intro x
    have h1 := length_encProfileInput_le x
    have hsq : (x.G.n + 1) ^ 2 = x.G.n ^ 2 + 2 * x.G.n + 1 := by ring
    have hprod : (4 * k + 32) * (x.G.n + 1) ^ 2 =
        (4 * k + 32) * x.G.n ^ 2 + (8 * k + 64) * x.G.n + (4 * k + 32) := by ring
    have hmul : (2 * k + 5) * x.G.n ≤ (8 * k + 64) * x.G.n :=
      Nat.mul_le_mul_right _ (by omega)
    have hmul2 : 2 * x.G.n ^ 2 ≤ (4 * k + 32) * x.G.n ^ 2 :=
      Nat.mul_le_mul_right _ (by omega)
    dsimp only [encIn]; omega
  -- Helper for one fixed `R_bits` of length `k`
  have hone : ∀ R_bits : List Bool, R_bits.length = k → ∃ d,
      ComputableInO (fun x : ProfileInput k => preprocessPalette k num den x R_bits)
        encIn encForcingTable
        (fun x => ((∑ i ∈ Finset.range ((num * x.G.n) / den + 1), x.G.n.choose i) + 1) *
          (x.G.n + 1) ^ d)
        (fun x => ((∑ i ∈ Finset.range ((num * x.G.n) / den + 1), x.G.n.choose i) + 1) *
          (x.G.n + 1) ^ d) := by
    intro R_bits hRlen
    have hR : ComputableInPolyTime (fun _ : ProfileInput k => R_bits) encIn encBits := const R_bits
    obtain ⟨d_tab, htab⟩ := computableInO_paletteRealTable k hG hC hR hs
    have hcnt : ComputableInPolyTime
        (fun x : ProfileInput k =>
          decide (paletteCountBits k (profileCountsList x.p) R_bits ≤ (num * x.G.n) / den))
        encIn encBool :=
      unary_le' ((computableInPolyTime_paletteCountBits k).comp (hC.prod hR)) hs
    obtain ⟨d_cnt, _, hcnt_deg⟩ := hcnt.exists_degree
    have hflt_cb : ComputableInPolyTime
        (fun q : Unit × BoolKey => if q.2.2 then [(R_bits, q.2.1)] else [])
        (encPair encUnit encBoolKey) encForcingTable :=
      ((snd _ _).comp (snd _ _)).ite'
        (((const R_bits).prod ((fst _ _).comp (snd _ _))).cons' (const []))
        (const [])
    obtain ⟨d_f, hf⟩ := computableInO_streamFlatMap hflt_cb
    have hmap := hf.comp ((ComputableInO.const (encIn := encIn) (encMid := encUnit) ()).prod htab)
    have hnil := ComputableInO.const (α := ProfileInput k) (encIn := encIn)
      (encMid := encForcingTable) ([] : ForcingTable)
    have hraw : ComputableInO (fun x => preprocessPalette k num den x R_bits)
        encIn encForcingTable _ _ := ComputableInO.ite hcnt_deg.inO hmap hnil
    let d1 := max (2 * d_cnt) (max (2 * d_tab) (d_f + 2))
    let K1 := (4 * k + 32) ^ (d_cnt + d_tab + 2) * (R_bits.length + 16) ^ (d_f + 2) * 32 + 64
    refine ⟨d1, hraw.mono K1 (fun x => ?_) (fun x => ?_)⟩
    all_goals
      set Sx := ∑ i ∈ Finset.range ((num * x.G.n) / den + 1), x.G.n.choose i
      set L := (encIn x).length + 1
      have hn1 : 1 ≤ x.G.n + 1 := Nat.succ_pos _
      have hL_p : ∀ q, L ^ q ≤ (4 * k + 32) ^ q * (x.G.n + 1) ^ (2 * q) := fun q => by
        calc L ^ q ≤ ((4 * k + 32) * (x.G.n + 1) ^ 2) ^ q := Nat.pow_le_pow_left (hlen_in x) q
          _ = (4 * k + 32) ^ q * (x.G.n + 1) ^ (2 * q) := by rw [Nat.mul_pow, ← pow_mul]
      obtain ⟨bx, hbx, _⟩ := paletteRealTable_correct x.G x.p (finsetOfPalette k R_bits)
        ((num * x.G.n) / den)
      rw [paletteBits_finsetOfPalette hRlen] at hbx
      set tab := paletteRealTable k x.G (profileCountsList x.p) R_bits ((num * x.G.n) / den)
      have htab_len : tab.length = Sx := by
        rw [hbx, List.length_map, length_lexBounded]
      have htab_row : ∀ row ∈ tab, (encBoolKey row).length ≤ 2 * x.G.n + 4 := by
        intro row hr
        rw [hbx, List.mem_map] at hr; rcases hr with ⟨bs, hbs, rfl⟩
        rw [length_encBoolKey]; dsimp only
        rw [(mem_lexBounded_iff.mp hbs).1]; omega
      have htab_lm : listMax (fun row => (encBoolKey row).length) tab ≤ 2 * x.G.n + 4 :=
        listMax_le htab_row
      have htab_enc : (encList encBoolKey tab).length ≤ Sx * (4 * x.G.n + 9) := by
        have h1 := length_encList_le encBoolKey tab htab_row
        rw [htab_len] at h1
        exact h1.trans (Nat.mul_le_mul_left Sx (by omega))
      have hcnt_bd : L ^ d_cnt ≤ (4 * k + 32) ^ d_cnt * ((Sx + 1) * (x.G.n + 1) ^ d1) := by
        have hp : (x.G.n + 1) ^ (2 * d_cnt) ≤ (x.G.n + 1) ^ d1 :=
          Nat.pow_le_pow_right hn1 (le_max_left _ _)
        calc L ^ d_cnt ≤ (4 * k + 32) ^ d_cnt * (x.G.n + 1) ^ (2 * d_cnt) := hL_p d_cnt
          _ ≤ (4 * k + 32) ^ d_cnt * (x.G.n + 1) ^ d1 := Nat.mul_le_mul_left _ hp
          _ ≤ (4 * k + 32) ^ d_cnt * ((Sx + 1) * (x.G.n + 1) ^ d1) :=
              Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
      have htab_bd : (Sx + 1) * L ^ d_tab ≤
          (4 * k + 32) ^ d_tab * ((Sx + 1) * (x.G.n + 1) ^ d1) := by
        have hp : (x.G.n + 1) ^ (2 * d_tab) ≤ (x.G.n + 1) ^ d1 :=
          Nat.pow_le_pow_right hn1 (le_trans (le_max_left _ _) (le_max_right _ _))
        calc (Sx + 1) * L ^ d_tab
            ≤ (Sx + 1) * ((4 * k + 32) ^ d_tab * (x.G.n + 1) ^ d1) :=
              Nat.mul_le_mul_left _ ((hL_p d_tab).trans (Nat.mul_le_mul_left _ hp))
          _ = (4 * k + 32) ^ d_tab * ((Sx + 1) * (x.G.n + 1) ^ d1) := by ring
      have hflt_bd : (tab.length + 1) *
          ((encUnit ()).length + listMax (fun row => (encBoolKey row).length) tab + 1) ^ d_f ≤
          (R_bits.length + 16) ^ d_f * ((Sx + 1) * (x.G.n + 1) ^ d1) := by
        rw [htab_len, encUnit_apply, List.length_nil, zero_add]
        have h1 : listMax (fun row => (encBoolKey row).length) tab + 1 ≤
            (R_bits.length + 16) * (x.G.n + 1) := by nlinarith
        have hp : (listMax (fun row => (encBoolKey row).length) tab + 1) ^ d_f ≤
            (R_bits.length + 16) ^ d_f * (x.G.n + 1) ^ d1 := by
          calc _ ≤ ((R_bits.length + 16) * (x.G.n + 1)) ^ d_f := Nat.pow_le_pow_left h1 d_f
            _ = (R_bits.length + 16) ^ d_f * (x.G.n + 1) ^ d_f := Nat.mul_pow _ _ _
            _ ≤ (R_bits.length + 16) ^ d_f * (x.G.n + 1) ^ d1 :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (by omega))
        calc (Sx + 1) * _ ≤ (Sx + 1) * ((R_bits.length + 16) ^ d_f * (x.G.n + 1) ^ d1) :=
              Nat.mul_le_mul_left _ hp
          _ = (R_bits.length + 16) ^ d_f * ((Sx + 1) * (x.G.n + 1) ^ d1) := by ring
      have henc_bd : (encList encBoolKey tab).length ≤ 9 * ((Sx + 1) * (x.G.n + 1) ^ d1) := by
        have h1 : 4 * x.G.n + 9 ≤ 9 * (x.G.n + 1) ^ d1 := by
          have : x.G.n + 1 ≤ (x.G.n + 1) ^ d1 := Nat.le_self_pow (by omega) _
          omega
        calc (encList encBoolKey tab).length ≤ Sx * (4 * x.G.n + 9) := htab_enc
          _ ≤ (Sx + 1) * (9 * (x.G.n + 1) ^ d1) := Nat.mul_le_mul (Nat.le_succ _) h1
          _ = 9 * ((Sx + 1) * (x.G.n + 1) ^ d1) := by ring
      have h1_le : 1 ≤ (Sx + 1) * (x.G.n + 1) ^ d1 :=
        Nat.mul_pos (by omega) (Nat.one_le_pow _ _ hn1)
      have hK_ge : (4 * k + 32) ^ d_cnt + (4 * k + 32) ^ d_tab + (R_bits.length + 16) ^ d_f + 32 ≤
          K1 := by
        have hA : (4 * k + 32) ^ d_cnt ≤ (4 * k + 32) ^ (d_cnt + d_tab + 2) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hB : (4 * k + 32) ^ d_tab ≤ (4 * k + 32) ^ (d_cnt + d_tab + 2) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hC : (R_bits.length + 16) ^ d_f ≤ (R_bits.length + 16) ^ (d_f + 2) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hP1 : 1 ≤ (4 * k + 32) ^ (d_cnt + d_tab + 2) := Nat.one_le_pow _ _ (by omega)
        have hP2 : 1 ≤ (R_bits.length + 16) ^ (d_f + 2) := Nat.one_le_pow _ _ (by omega)
        dsimp only [K1]; nlinarith
      have hM : ((4 * k + 32) ^ d_cnt + (4 * k + 32) ^ d_tab + (R_bits.length + 16) ^ d_f + 32) *
          ((Sx + 1) * (x.G.n + 1) ^ d1) ≤ K1 * ((Sx + 1) * (x.G.n + 1) ^ d1 + 1) :=
        (Nat.mul_le_mul_right _ hK_ge).trans (Nat.mul_le_mul_left K1 (Nat.le_succ _))
      have hM_exp : ((4 * k + 32) ^ d_cnt + (4 * k + 32) ^ d_tab + (R_bits.length + 16) ^ d_f + 32)
          * ((Sx + 1) * (x.G.n + 1) ^ d1) =
          (4 * k + 32) ^ d_cnt * ((Sx + 1) * (x.G.n + 1) ^ d1) +
          (4 * k + 32) ^ d_tab * ((Sx + 1) * (x.G.n + 1) ^ d1) +
          (R_bits.length + 16) ^ d_f * ((Sx + 1) * (x.G.n + 1) ^ d1) +
          32 * ((Sx + 1) * (x.G.n + 1) ^ d1) := by ring
      have hlen_in_bd : (encIn x).length ≤ (4 * k + 32) * ((Sx + 1) * (x.G.n + 1) ^ d1) := by
        have hp2 : (x.G.n + 1) ^ 2 ≤ (x.G.n + 1) ^ d1 := Nat.pow_le_pow_right hn1 (by omega)
        have h1 : (encIn x).length ≤ (4 * k + 32) * (x.G.n + 1) ^ d1 :=
          (Nat.le_succ _).trans ((hlen_in x).trans (Nat.mul_le_mul_left _ hp2))
        exact h1.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega)))
      have hK_4k : (4 * k + 32) * ((Sx + 1) * (x.G.n + 1) ^ d1) ≤
          (4 * k + 32) ^ (d_cnt + d_tab + 2) * ((Sx + 1) * (x.G.n + 1) ^ d1) :=
        Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
      have hflt_bd' : (tab.length + 1) *
          (0 + listMax (fun row => (encBoolKey row).length) tab + 1) ^ d_f ≤
          (R_bits.length + 16) ^ d_f * ((Sx + 1) * (x.G.n + 1) ^ d1) := by
        simpa [encUnit_apply] using hflt_bd
      have hK_ge2 : (4 * k + 32) ^ d_cnt + (4 * k + 32) ^ d_tab + (R_bits.length + 16) ^ d_f +
          (4 * k + 32) ^ (d_cnt + d_tab + 2) + 32 ≤ K1 := by
        have hA : (4 * k + 32) ^ d_cnt ≤ (4 * k + 32) ^ (d_cnt + d_tab + 2) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hB : (4 * k + 32) ^ d_tab ≤ (4 * k + 32) ^ (d_cnt + d_tab + 2) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hC : (R_bits.length + 16) ^ d_f ≤ (R_bits.length + 16) ^ (d_f + 2) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hP1 : 1 ≤ (4 * k + 32) ^ (d_cnt + d_tab + 2) := Nat.one_le_pow _ _ (by omega)
        have hP2 : 1 ≤ (R_bits.length + 16) ^ (d_f + 2) := Nat.one_le_pow _ _ (by omega)
        dsimp only [K1]; nlinarith
      have hM2 : ((4 * k + 32) ^ d_cnt + (4 * k + 32) ^ d_tab + (R_bits.length + 16) ^ d_f +
          (4 * k + 32) ^ (d_cnt + d_tab + 2) + 32) * ((Sx + 1) * (x.G.n + 1) ^ d1) ≤
          K1 * ((Sx + 1) * (x.G.n + 1) ^ d1 + 1) :=
        (Nat.mul_le_mul_right _ hK_ge2).trans (Nat.mul_le_mul_left K1 (Nat.le_succ _))
      have hM2_exp : ((4 * k + 32) ^ d_cnt + (4 * k + 32) ^ d_tab + (R_bits.length + 16) ^ d_f +
          (4 * k + 32) ^ (d_cnt + d_tab + 2) + 32) * ((Sx + 1) * (x.G.n + 1) ^ d1) =
          (4 * k + 32) ^ d_cnt * ((Sx + 1) * (x.G.n + 1) ^ d1) +
          (4 * k + 32) ^ d_tab * ((Sx + 1) * (x.G.n + 1) ^ d1) +
          (R_bits.length + 16) ^ d_f * ((Sx + 1) * (x.G.n + 1) ^ d1) +
          (4 * k + 32) ^ (d_cnt + d_tab + 2) * ((Sx + 1) * (x.G.n + 1) ^ d1) +
          32 * ((Sx + 1) * (x.G.n + 1) ^ d1) := by ring
      dsimp only [Function.comp_apply]
      rw [length_encPair, encUnit_apply, List.length_nil]
      dsimp only
      split_ifs <;> omega
  -- Combine over any constant list `Rs : List (List Bool)` of length-`k` bitstrings
  have hmany : ∀ Rs : List (List Bool), (∀ r ∈ Rs, r.length = k) → ∃ d,
      ComputableInO (fun x : ProfileInput k => Rs.flatMap (preprocessPalette k num den x))
        encIn encForcingTable
        (fun x => ((∑ i ∈ Finset.range ((num * x.G.n) / den + 1), x.G.n.choose i) + 1) *
          (x.G.n + 1) ^ d)
        (fun x => ((∑ i ∈ Finset.range ((num * x.G.n) / den + 1), x.G.n.choose i) + 1) *
          (x.G.n + 1) ^ d) := by
    intro Rs hRs; induction Rs with
    | nil =>
      refine ⟨2, (ComputableInO.const (α := ProfileInput k) (encIn := encIn)
        (encMid := encForcingTable) ([] : ForcingTable)).mono (4 * k + 36) (fun x => ?_)
        (fun x => ?_)⟩
      all_goals
        have h1 := hlen_in x
        have h2 : 1 ≤ (∑ i ∈ Finset.range ((num * x.G.n) / den + 1), x.G.n.choose i) + 1 := by omega
        have h3 : (x.G.n + 1) ^ 2 ≤
            ((∑ i ∈ Finset.range ((num * x.G.n) / den + 1), x.G.n.choose i) + 1) *
              (x.G.n + 1) ^ 2 := Nat.le_mul_of_pos_left _ h2
        have h4 : (4 * k + 32) * (x.G.n + 1) ^ 2 ≤
            (4 * k + 36) * (((∑ i ∈ Finset.range ((num * x.G.n) / den + 1), x.G.n.choose i) + 1) *
              (x.G.n + 1) ^ 2 + 1) :=
          (Nat.mul_le_mul (by omega) h3).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
        omega
    | cons r rs ih =>
      obtain ⟨d1, h1⟩ := hone r (hRs r (List.mem_cons_self ..))
      obtain ⟨d2, h2⟩ := ih fun q hq => hRs q (List.mem_cons_of_mem r hq)
      have happ := ComputableInO.listAppend' h1 h2
      refine ⟨max (max d1 d2) 2, (happ.of_enc_eq fun _ => rfl).mono (4 * k + 40)
        (fun x => ?_) (fun x => ?_)⟩
      all_goals
        have hn1 : 1 ≤ x.G.n + 1 := Nat.succ_pos _
        set Sx := ∑ i ∈ Finset.range ((num * x.G.n) / den + 1), x.G.n.choose i
        set B := (Sx + 1) * (x.G.n + 1) ^ max (max d1 d2) 2
        have ha : (Sx + 1) * (x.G.n + 1) ^ d1 ≤ B :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (le_trans (le_max_left _ _)
            (le_max_left _ _)))
        have hb : (Sx + 1) * (x.G.n + 1) ^ d2 ≤ B :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (le_trans (le_max_right _ _)
            (le_max_left _ _)))
        have hlen_b : (encIn x).length ≤ (4 * k + 32) * B := by
          have hp2 : (x.G.n + 1) ^ 2 ≤ (x.G.n + 1) ^ max (max d1 d2) 2 :=
            Nat.pow_le_pow_right hn1 (le_max_right _ _)
          exact (Nat.le_succ _).trans ((hlen_in x).trans
            (Nat.mul_le_mul_left _ (hp2.trans (Nat.le_mul_of_pos_left _ (by omega)))))
        have h1B : 1 ≤ B := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ hn1)
        have hdist : (4 * k + 40) * (B + 1) = (4 * k + 32) * B + 8 * B + (4 * k + 40) := by ring
        omega
  exact hmany (lexBounded k k) fun r hr => (mem_lexBounded_iff.mp hr).1

/-! ### Querying: Word-RAM lookup list, MultiTape scan, and unified solver -/

/-- Exact Word-RAM / hash-table lookup list (`main.tex:243`): tests membership of `(R, A ∪ S)` in
`H` for each of the `2 ^ (n - |A|)` subsets `S ⊆ V \ A` (at most `2 ^ (n - |A|)` lookups). -/
def ramLookupHits (k : ℕ) (H : ForcingTable) (x : ForcingQueryInput k) : List (List Bool) :=
  let A_mask := bitsOfFinset x.A
  let R_bits := paletteBits k x.R
  let m := (complVerts x.G.n A_mask).length
  (lexBounded m m).flatMap fun bs =>
    if decide ((R_bits, embedMask x.G.n A_mask bs) ∈ H) then [bs] else []

/-- Multi-tape linear scan over `H`: extracts and projects every `(R, T) ∈ H` with `A ⊆ T`. -/
def lookupForcingHits (k : ℕ) (H : ForcingTable) (x : ForcingQueryInput k) : List (List Bool) :=
  let A_mask := bitsOfFinset x.A
  let R_bits := paletteBits k x.R
  H.flatMap fun e =>
    if (e.1 == R_bits) &&
        ((List.range x.G.n).all fun u => !A_mask.getD u false || e.2.getD u false) then
      [projectMask x.G.n A_mask e.2]
    else []

/-- Core query algorithm of `Lemma lem:forcing` (`main.tex:241-251`) given the hit list `hits`
(used only when `|R| > 2`). Decides whether `G` has a `p`-coloring with `A` colored in `R`. -/
def queryForcingFromHits (k : ℕ) (x : ForcingQueryInput k) (hits : List (List Bool)) : Bool :=
  let A_mask := bitsOfFinset x.A
  let R_bits := paletteBits k x.R
  let verts := complVerts x.G.n A_mask
  let m := verts.length
  let H_ind := induceAdjGraph x.G verts
  let counts := profileCountsList x.p
  let Rc_bits := (List.range k).map fun c => !R_bits.getD c false
  let F_Rc_tab := paletteRealTable k H_ind counts Rc_bits m
  let F_Rc_compl := F_Rc_tab.flatMap fun row =>
    if row.2 then [(List.range m).map fun j => !row.1.getD j false] else []
  let active := (List.range k).filter fun c => R_bits.getD c false
  let F_R' : List (List Bool) :=
    if decide (active.length = 0) then
      if decide (bitWeight A_mask = 0) then [List.replicate m false] else []
    else if decide (active.length = 1) then
      let c0 := active.getD 0 0
      (lexBounded m m).flatMap fun bs =>
        if decide (bitWeight bs + bitWeight A_mask = counts.getD c0 0) &&
            isIndepMask x.G (embedMask x.G.n A_mask bs) then [bs] else []
    else if decide (active.length = 2) then
      let c0 := active.getD 0 0
      let c1 := active.getD 1 0
      (lexBounded m m).flatMap fun bs =>
        if twoColorableExactSizes x.G (embedMask x.G.n A_mask bs)
            (counts.getD c0 0) (counts.getD c1 0) then [bs] else []
    else hits.flatMap fun bs => if decide (bs.length = m) then [bs] else []
  let aligned := alignFamilies m m F_R' F_Rc_compl
  (aligned.map fun row => row.2.1 && row.2.2).any id

/-- Standalone multi-tape TM query algorithm of `Lemma lem:forcing`: skips scanning `H` whenever
`|R| ≤ 2`, and uses `lookupForcingHits` otherwise. -/
def queryForcing (k : ℕ) (H : ForcingTable) (x : ForcingQueryInput k) : Bool :=
  let activeLen := ((List.range k).filter fun c => (paletteBits k x.R).getD c false).length
  let hits := if decide (activeLen ≤ 2) then [] else lookupForcingHits k H x
  queryForcingFromHits k x hits

/-- Unfolding lemma for `lookupForcingHits`. -/
theorem lookupForcingHits_eq (k : ℕ) (H : ForcingTable) (x : ForcingQueryInput k) :
    lookupForcingHits k H x =
      H.flatMap fun e =>
        if (e.1 == paletteBits k x.R) &&
            ((List.range x.G.n).all fun u =>
              !(bitsOfFinset x.A).getD u false || e.2.getD u false) then
          [projectMask x.G.n (bitsOfFinset x.A) e.2]
        else [] := by rfl

/-- Unfolding lemma for `queryForcingFromHits`. -/
theorem queryForcingFromHits_eq (k : ℕ) (x : ForcingQueryInput k) (hits : List (List Bool)) :
    queryForcingFromHits k x hits =
      let A_mask := bitsOfFinset x.A
      let R_bits := paletteBits k x.R
      let verts := complVerts x.G.n A_mask
      let m := verts.length
      let H_ind := induceAdjGraph x.G verts
      let counts := profileCountsList x.p
      let Rc_bits := (List.range k).map fun c => !R_bits.getD c false
      let F_Rc_tab := paletteRealTable k H_ind counts Rc_bits m
      let F_Rc_compl : List (List Bool) :=
        F_Rc_tab.flatMap fun row =>
          if row.2 then [(List.range m).map fun j => !row.1.getD j false] else []
      let active := (List.range k).filter fun c => R_bits.getD c false
      let F_R' : List (List Bool) :=
        if decide (active.length = 0) then
          if decide (bitWeight A_mask = 0) then [List.replicate m false] else []
        else if decide (active.length = 1) then
          let c0 := active.getD 0 0
          (lexBounded m m).flatMap fun bs =>
            if decide (bitWeight bs + bitWeight A_mask = counts.getD c0 0) &&
                isIndepMask x.G (embedMask x.G.n A_mask bs) then [bs] else []
        else if decide (active.length = 2) then
          let c0 := active.getD 0 0
          let c1 := active.getD 1 0
          (lexBounded m m).flatMap fun bs =>
            if twoColorableExactSizes x.G (embedMask x.G.n A_mask bs)
                (counts.getD c0 0) (counts.getD c1 0) then [bs] else []
        else hits.flatMap fun bs => if decide (bs.length = m) then [bs] else []
      let aligned := alignFamilies m m F_R' F_Rc_compl
      (aligned.map fun row => row.2.1 && row.2.2).any id := by rfl

/-- Unfolding lemma for `queryForcing`. -/
theorem queryForcing_eq (k : ℕ) (H : ForcingTable) (x : ForcingQueryInput k) :
    queryForcing k H x =
      queryForcingFromHits k x
        (if decide (((List.range k).filter fun c =>
            (paletteBits k x.R).getD c false).length ≤ 2) then []
         else lookupForcingHits k H x) := by rfl

/-! ### Correctness and soundness of `queryForcingFromHits` and `queryForcing` -/

/-- Exact equivalence between `twoColorableExactSizes` and `IsRealizable` for a 2-color palette
`{i, j}` with `i ≠ j`. -/
theorem twoColorableExactSizes_isRealizable_iff {k n : ℕ} (G : AdjGraph) (p : Profile k n)
    {i j : Fin k} (hij : i ≠ j) (S : List Bool) :
    twoColorableExactSizes G S (p.counts i) (p.counts j) = true ↔
      IsRealizable G.toSimpleGraph p {i, j} (setOfBits G.n S) := by
  rw [twoColorableExactSizes_iff, isRealizable_iff]
  set T := setOfBits G.n S
  have hpart_bool : ∀ (col : Fin G.n → Bool),
      (T.filter fun u => col u = false).card + (T.filter fun u => col u = true).card = T.card := by
    intro col
    have hu : (T.filter fun u => col u = false) ∪ (T.filter fun u => col u = true) = T := by
      ext u; cases h : col u <;> simp [h]
    have hd : Disjoint (T.filter fun u => col u = false) (T.filter fun u => col u = true) :=
      Finset.disjoint_left.mpr fun u h1 h2 => by
        have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2
        rw [a] at b; exact absurd b (by decide)
    rw [← Finset.card_union_of_disjoint hd, hu]
  constructor
  · rintro ⟨hcard, col, hprop, hci⟩
    refine ⟨fun v => if col v.1 then j else i, fun v => ?_, fun u v hadj => ?_, fun c hc => ?_⟩
    · cases h : col v.1 <;> simp [h]
    · have hne := hprop u.1 u.2 v.1 v.2 hadj
      cases hu : col u.1 <;> cases hv : col v.1 <;> simp_all [hij.symm]
    · have hbi : ∀ b : Bool,
          (Finset.univ.filter fun v : {v : Fin G.n // v ∈ T} => col v.1 = b).card =
            (T.filter fun u => col u = b).card := by
        intro b
        refine Finset.card_bij (fun (v : {v : Fin G.n // v ∈ T}) _ => v.1) ?_ ?_ ?_
        · intro v hv
          exact Finset.mem_filter.mpr ⟨v.2, (Finset.mem_filter.mp hv).2⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro u hu
          have hu' := Finset.mem_filter.mp hu
          exact ⟨⟨u, hu'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'.2⟩, rfl⟩
      rcases Finset.mem_insert.mp hc with hce | hcj
      · rw [hce]
        have hfilt : (Finset.univ.filter fun v : {v : Fin G.n // v ∈ T} =>
            (if col v.1 then j else i) = i) =
            Finset.univ.filter fun v : {v : Fin G.n // v ∈ T} => col v.1 = false := by
          ext v; cases h : col v.1 <;> simp [h, hij.symm]
        rw [hfilt, hbi false, hci]
      · rw [Finset.mem_singleton.mp hcj]
        have hfilt : (Finset.univ.filter fun v : {v : Fin G.n // v ∈ T} =>
            (if col v.1 then j else i) = j) =
            Finset.univ.filter fun v : {v : Fin G.n // v ∈ T} => col v.1 = true := by
          ext v; cases h : col v.1 <;> simp [h, hij]
        rw [hfilt, hbi true]
        have hpart := hpart_bool col
        omega
  · rintro ⟨c, hcR, hprop, hcnt⟩
    let col : Fin G.n → Bool := fun u => if hu : u ∈ T then decide (c ⟨u, hu⟩ = j) else false
    have hci : (T.filter fun u => col u = false).card = p.counts i := by
      have hbi : (Finset.univ.filter fun v : {v : Fin G.n // v ∈ T} => c v = i).card =
          (T.filter fun u => col u = false).card := by
        refine Finset.card_bij (fun (v : {v : Fin G.n // v ∈ T}) _ => v.1) ?_ ?_ ?_
        · intro v hv
          have hv' : c v = i := (Finset.mem_filter.mp hv).2
          exact Finset.mem_filter.mpr ⟨v.2, by simp [col, v.2, hv', hij]⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro u hu
          obtain ⟨huT, huC⟩ := Finset.mem_filter.mp hu
          simp only [col, huT, ↓reduceDIte, decide_eq_false_iff_not] at huC
          rcases Finset.mem_insert.mp (hcR ⟨u, huT⟩) with h | h
          · exact ⟨⟨u, huT⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
          · exact absurd (Finset.mem_singleton.mp h) huC
      rw [← hbi, hcnt i (Finset.mem_insert_self i _)]
    have hcj : (T.filter fun u => col u = true).card = p.counts j := by
      have hbi : (Finset.univ.filter fun v : {v : Fin G.n // v ∈ T} => c v = j).card =
          (T.filter fun u => col u = true).card := by
        refine Finset.card_bij (fun (v : {v : Fin G.n // v ∈ T}) _ => v.1) ?_ ?_ ?_
        · intro v hv
          have hv' : c v = j := (Finset.mem_filter.mp hv).2
          exact Finset.mem_filter.mpr ⟨v.2, by simp [col, v.2, hv']⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro u hu
          obtain ⟨huT, huC⟩ := Finset.mem_filter.mp hu
          simp only [col, huT, ↓reduceDIte, decide_eq_true_eq] at huC
          exact ⟨⟨u, huT⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huC⟩, rfl⟩
      rw [← hbi, hcnt j (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))]
    have hcard : T.card = p.counts i + p.counts j := by
      have hpart := hpart_bool col; omega
    refine ⟨hcard, col, fun u hu v hv hadj => ?_, hci⟩
    simp only [col, hu, hv, ↓reduceDIte]
    have hne := hprop ⟨u, hu⟩ ⟨v, hv⟩ hadj
    rcases Finset.mem_insert.mp (hcR ⟨u, hu⟩) with hu_i | hu_j <;>
      rcases Finset.mem_insert.mp (hcR ⟨v, hv⟩) with hv_i | hv_j
    · exact absurd (hu_i.trans hv_i.symm) hne
    · rw [hu_i, Finset.mem_singleton.mp hv_j]; simp [hij]
    · rw [Finset.mem_singleton.mp hu_j, hv_i]; simp [hij]
    · exact absurd ((Finset.mem_singleton.mp hu_j).trans (Finset.mem_singleton.mp hv_j).symm) hne

private theorem range_map_not_getD_eq_map_not {m : ℕ} {bs : List Bool} (hbs : bs.length = m) :
    ((List.range m).map fun j => !bs.getD j false) = bs.map (!·) := by
  refine List.ext_getElem (by simp [hbs]) fun j hj1 hj2 => ?_
  rw [List.getElem_map, List.getElem_range, List.getElem_map,
    List.getD_eq_getElem _ false (hbs.symm ▸ (by rwa [List.length_map, List.length_range] at hj1))]

/-- Complementing each entry of `paletteBits k R` yields `paletteBits k Rᶜ`. -/
theorem paletteBits_compl {k : ℕ} (R : Finset (Fin k)) :
    ((List.range k).map fun c => !(paletteBits k R).getD c false) = paletteBits k Rᶜ := by
  refine List.ext_getElem (by simp) fun c hc1 hc2 => ?_
  have hck : c < k := by rwa [List.length_map, List.length_range] at hc1
  rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ false hc2,
    getD_paletteBits R ⟨c, hck⟩, getD_paletteBits Rᶜ ⟨c, hck⟩]
  simp [Finset.mem_compl]

/-- Exact cardinality, duplicate-freeness, and membership specification for the list of active
color indices in `paletteBits k R`. -/
theorem active_colors_spec {k : ℕ} (R : Finset (Fin k)) :
    let active := (List.range k).filter fun c => (paletteBits k R).getD c false
    active.length = R.card ∧
    active.Nodup ∧
    ∀ c, c ∈ active ↔ ∃ hc : c < k, (⟨c, hc⟩ : Fin k) ∈ R := by
  intro active
  have hnodup : active.Nodup := List.Nodup.filter _ List.nodup_range
  have hmem : ∀ c, c ∈ active ↔ ∃ hc : c < k, (⟨c, hc⟩ : Fin k) ∈ R := by
    intro c; simp only [active, List.mem_filter, List.mem_range]
    constructor
    · intro ⟨hck, hbit⟩
      rw [getD_paletteBits R ⟨c, hck⟩, decide_eq_true_eq] at hbit
      exact ⟨hck, hbit⟩
    · rintro ⟨hck, hR⟩
      exact ⟨hck, by rw [getD_paletteBits R ⟨c, hck⟩]; simp [hR]⟩
  have hcard : active.length = R.card := by
    rw [← List.toFinset_card_of_nodup hnodup]
    refine Finset.card_bij (fun c hc => ⟨c, (hmem c).mp (List.mem_toFinset.mp hc) |>.choose⟩)
      ?_ ?_ ?_
    · intro c hc; exact ((hmem c).mp (List.mem_toFinset.mp hc)).choose_spec
    · intro _ _ _ _ h; exact congrArg Fin.val h
    · intro i hi
      exact ⟨i.val, List.mem_toFinset.mpr ((hmem i.val).mpr ⟨i.isLt, hi⟩), rfl⟩
  exact ⟨hcard, hnodup, hmem⟩

private theorem bitWeight_embedMask {n : ℕ} {A_mask bs : List Bool}
    (hA : A_mask.length = n) (hbs : bs.length = (complVerts n A_mask).length) :
    bitWeight (embedMask n A_mask bs) = bitWeight A_mask + bitWeight bs := by
  rw [bitWeight_eq_card_setOfBits (length_embedMask n A_mask bs),
    bitWeight_eq_card_setOfBits hA, bitWeight_eq_card_setOfBits hbs]
  set verts := complVerts n A_mask
  obtain ⟨hnodup, hspec⟩ := complVerts_spec n A_mask
  set S_A := setOfBits n A_mask
  set S_B : Finset (Fin n) :=
    (setOfBits verts.length bs).image fun j : Fin verts.length =>
      ⟨verts[j.val], (hspec _ (List.getElem_mem j.isLt)).1⟩
  have hun : setOfBits n (embedMask n A_mask bs) = S_A ∪ S_B := by
    ext u
    simp only [Finset.mem_union, Finset.mem_image, S_A, S_B, mem_setOfBits_iff,
      getD_embedMask u.isLt, Bool.or_eq_true]
    constructor
    · rintro (huA | huB)
      · exact Or.inl huA
      · cases hA_u : A_mask.getD u.val false
        · right
          obtain ⟨hlt, heq⟩ := getElem_complVerts_rank u.isLt hA_u
          refine ⟨⟨_, hlt⟩, huB, Fin.ext heq⟩
        · exact Or.inl rfl
    · rintro (huA | ⟨j, hj, hju⟩)
      · exact Or.inl huA
      · right
        have hval : verts[j.val] = u.val := congrArg Fin.val hju
        have hrk : ((List.range u.val).filter fun w => !A_mask.getD w false).length = j.val := by
          rw [← hval]; exact rank_getElem_complVerts j.isLt
        rw [hrk]; exact hj
  have hdj : Disjoint S_A S_B := by
    refine Finset.disjoint_left.mpr fun u huA huB => ?_
    rw [Finset.mem_image] at huB
    rcases huB with ⟨j, _, hju⟩
    have huA' : A_mask.getD u.val false = true := mem_setOfBits_iff.mp huA
    have huF : A_mask.getD verts[j.val] false = false := (hspec _ (List.getElem_mem j.isLt)).2
    have hval : verts[j.val] = u.val := congrArg Fin.val hju
    rw [hval, huA'] at huF; exact absurd huF (by decide)
  have hcardB : S_B.card = (setOfBits verts.length bs).card := by
    refine Finset.card_image_of_injective _ fun j₁ j₂ h => ?_
    have hval : verts[j₁.val] = verts[j₂.val] := congrArg Fin.val h
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hval)
  rw [hun, Finset.card_union_of_disjoint hdj, hcardB]

private theorem map_not_invol (bs : List Bool) : (bs.map (!·)).map (!·) = bs := by
  rw [List.map_map]
  have hf : ((!·) ∘ (!·)) = id := by funext b; cases b <;> rfl
  rw [hf, List.map_id]

private theorem setOfBits_embedMask_empty_iff {n : ℕ} {A : Finset (Fin n)} {bs : List Bool}
    (hbs : bs.length = (complVerts n (bitsOfFinset A)).length) :
    setOfBits n (embedMask n (bitsOfFinset A) bs) = ∅ ↔
      bitWeight (bitsOfFinset A) = 0 ∧ bs = List.replicate (complVerts n (bitsOfFinset A)).length
        false := by
  have hbw : bitWeight (embedMask n (bitsOfFinset A) bs) =
      bitWeight (bitsOfFinset A) + bitWeight bs :=
    bitWeight_embedMask (length_bitsOfFinset A) hbs
  rw [← Finset.card_eq_zero, ← bitWeight_eq_card_setOfBits (length_embedMask n _ bs), hbw,
    Nat.add_eq_zero_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h0
    refine List.ext_getElem (by simp [hbs]) fun j hj1 hj2 => ?_
    rw [List.getElem_replicate]
    cases hb : bs[j]
    · rfl
    · have hmem : (⟨j, hbs ▸ hj1⟩ : Fin (complVerts n (bitsOfFinset A)).length) ∈
          setOfBits (complVerts n (bitsOfFinset A)).length bs := by
        rw [mem_setOfBits_iff, List.getD_eq_getElem _ false hj1, hb]
      rw [bitWeight_eq_card_setOfBits hbs, Finset.card_eq_zero] at h0
      exact absurd (h0 ▸ hmem) (Finset.notMem_empty _)
  · intro heq
    rw [heq]
    have hrep : ∀ m, bitWeight (List.replicate m false) = 0 := by
      intro m; induction m with
      | zero => exact bitWeight_nil
      | succ m ih => rw [List.replicate_succ, bitWeight_cons]; simp [ih]
    exact hrep _

private theorem mem_filterLen_iff {m : ℕ} {hits : List (List Bool)} {bs : List Bool}
    (hbs : bs.length = m) :
    bs ∈ (hits.flatMap fun w => if decide (w.length = m) then [w] else []) ↔ bs ∈ hits := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨w, hw, hmem⟩
    split_ifs at hmem
    · rw [List.mem_singleton.mp hmem]; exact hw
    · exact absurd hmem List.not_mem_nil
  · intro h
    refine ⟨bs, h, ?_⟩
    simp [hbs]

private theorem queryForcingFromHits_core {k : ℕ} (x : ForcingQueryInput k)
    (hits : List (List Bool)) :
    let A_mask := bitsOfFinset x.A
    let R_bits := paletteBits k x.R
    let verts := complVerts x.G.n A_mask
    let m := verts.length
    let H_ind := induceAdjGraph x.G verts
    let counts := profileCountsList x.p
    let active := (List.range k).filter fun c => R_bits.getD c false
    let F_R' : List (List Bool) :=
      if decide (active.length = 0) then
        if decide (bitWeight A_mask = 0) then [List.replicate m false] else []
      else if decide (active.length = 1) then
        let c0 := active.getD 0 0
        (lexBounded m m).flatMap fun bs =>
          if decide (bitWeight bs + bitWeight A_mask = counts.getD c0 0) &&
              isIndepMask x.G (embedMask x.G.n A_mask bs) then [bs] else []
      else if decide (active.length = 2) then
        let c0 := active.getD 0 0
        let c1 := active.getD 1 0
        (lexBounded m m).flatMap fun bs =>
          if twoColorableExactSizes x.G (embedMask x.G.n A_mask bs)
              (counts.getD c0 0) (counts.getD c1 0) then [bs] else []
      else hits.flatMap fun bs => if decide (bs.length = m) then [bs] else []
    (queryForcingFromHits k x hits = true ↔
      ∃ bs : List Bool, bs.length = m ∧ bs ∈ F_R' ∧
        IsRealizable H_ind.toSimpleGraph x.p x.Rᶜ (setOfBits H_ind.n (bs.map (!·)))) ∧
    (x.R.card ≤ 2 → ∀ bs : List Bool, bs.length = m →
      (bs ∈ F_R' ↔ IsRealizable x.G.toSimpleGraph x.p x.R (setOfBits x.G.n
        (embedMask x.G.n A_mask bs)))) := by
  intro A_mask R_bits verts m H_ind counts active F_R'
  obtain ⟨hact_len, hact_nd, hact_mem⟩ := active_colors_spec x.R
  have hHn : H_ind.n = m := induceAdjGraph_n x.G verts
  have hRc_bits : ((List.range k).map fun c => !R_bits.getD c false) = paletteBits k x.Rᶜ :=
    paletteBits_compl x.R
  set F_Rc_tab :=
    paletteRealTable k H_ind counts ((List.range k).map fun c => !R_bits.getD c false) m
  set F_Rc_compl := F_Rc_tab.flatMap fun row =>
    if row.2 then [(List.range m).map fun j => !row.1.getD j false] else []
  have hmem_lex : ∀ bs : List Bool, bs.length = m → bs ∈ lexBounded m m := fun bs hlen =>
    mem_lexBounded_iff.mpr ⟨hlen, by
      rw [bitWeight_eq_card_setOfBits hlen]
      simpa using (Finset.card_le_univ (setOfBits m bs))⟩
  have hbw_le : ∀ bs : List Bool, bs.length = m → bitWeight bs ≤ m := fun bs hlen => by
    rw [bitWeight_eq_card_setOfBits hlen]
    simpa using (Finset.card_le_univ (setOfBits m bs))
  constructor
  · dsimp only [queryForcingFromHits]
    have hFR'_wf : ∀ bs ∈ F_R', bs.length = m ∧ bitWeight bs ≤ m := by
      intro bs hbs
      have hlen : bs.length = m := by
        dsimp only [F_R'] at hbs
        split_ifs at hbs
        · rw [List.mem_singleton.mp hbs, List.length_replicate]
        · exact absurd hbs List.not_mem_nil
        · rw [List.mem_flatMap] at hbs
          rcases hbs with ⟨w, hw, hm⟩
          split_ifs at hm
          · rw [List.mem_singleton.mp hm]; exact (mem_lexBounded_iff.mp hw).1
          · exact absurd hm List.not_mem_nil
        · rw [List.mem_flatMap] at hbs
          rcases hbs with ⟨w, hw, hm⟩
          split_ifs at hm
          · rw [List.mem_singleton.mp hm]; exact (mem_lexBounded_iff.mp hw).1
          · exact absurd hm List.not_mem_nil
        · rw [List.mem_flatMap] at hbs
          rcases hbs with ⟨w, _, hm⟩
          split_ifs at hm with hwl
          · rw [List.mem_singleton.mp hm]; exact decide_eq_true_eq.mp hwl
          · exact absurd hm List.not_mem_nil
      exact ⟨hlen, hbw_le bs hlen⟩
    have hFRc_wf : ∀ bs ∈ F_Rc_compl, bs.length = m ∧ bitWeight bs ≤ m := by
      intro bs hbs
      dsimp only [F_Rc_compl] at hbs
      rw [List.mem_flatMap] at hbs
      rcases hbs with ⟨row, _, hm⟩
      split_ifs at hm
      · have hlen : bs.length = m := by rw [List.mem_singleton.mp hm]; simp
        exact ⟨hlen, hbw_le bs hlen⟩
      · exact absurd hm List.not_mem_nil
    have halign := alignFamilies_eq hFR'_wf hFRc_wf
    have hbits : ((alignFamilies m m F_R' F_Rc_compl).map
        fun row => row.2.1 && row.2.2).any id = true ↔
        ∃ bs : List Bool, bs.length = m ∧ bs ∈ F_R' ∧ bs ∈ F_Rc_compl := by
      rw [halign, List.map_map, List.any_eq_true]
      simp only [List.mem_map, Function.comp_apply, id_eq, exists_exists_and_eq_and,
        Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨bs, hbs, h1, h2⟩; exact ⟨bs, (mem_lexBounded_iff.mp hbs).1, h1, h2⟩
      · rintro ⟨bs, hlen, h1, h2⟩; exact ⟨bs, hmem_lex bs hlen, h1, h2⟩
    rw [hbits]
    obtain ⟨b, hb_eq, hb_iff⟩ := paletteRealTable_correct H_ind x.p x.Rᶜ m
    have hFRc_tab_eq : F_Rc_tab = (lexBounded H_ind.n m).map (fun w => (w, b w)) := by
      dsimp only [F_Rc_tab]; rw [hRc_bits]; exact hb_eq
    have hFRc_iff : ∀ bs : List Bool, bs.length = m →
        (bs ∈ F_Rc_compl ↔
          IsRealizable H_ind.toSimpleGraph x.p x.Rᶜ (setOfBits H_ind.n (bs.map (!·)))) := by
      intro bs hbs
      dsimp only [F_Rc_compl]
      rw [List.mem_flatMap, hFRc_tab_eq]
      constructor
      · rintro ⟨row, hrow, hmem⟩
        rw [List.mem_map] at hrow
        rcases hrow with ⟨w, hw, rfl⟩
        split_ifs at hmem with hbw
        · rw [List.mem_singleton] at hmem
          have hwlen : w.length = m := (mem_lexBounded_iff.mp hw).1.trans hHn
          rw [range_map_not_getD_eq_map_not hwlen] at hmem
          have hw_eq : w = bs.map (!·) := by rw [hmem, map_not_invol]
          exact hw_eq ▸ (hb_iff w hw).mp hbw
        · exact absurd hmem List.not_mem_nil
      · intro hreal
        have hlen_c : (bs.map (!·)).length = H_ind.n := by rw [List.length_map, hbs, hHn]
        have hmem_c : bs.map (!·) ∈ lexBounded H_ind.n m :=
          mem_lexBounded_iff.mpr ⟨hlen_c, by
            rw [bitWeight_eq_card_setOfBits hlen_c]
            have := Finset.card_le_univ (setOfBits H_ind.n (bs.map (!·)))
            simpa [hHn] using this⟩
        have hb_true : b (bs.map (!·)) = true := (hb_iff _ hmem_c).mpr hreal
        refine ⟨(bs.map (!·), b (bs.map (!·))), List.mem_map.mpr ⟨_, hmem_c, rfl⟩, ?_⟩
        simp only [hb_true, ↓reduceIte, List.mem_singleton]
        rw [range_map_not_getD_eq_map_not (by simp [hbs]), map_not_invol]
    exact exists_congr fun bs => and_congr_right fun hbs => and_congr_right fun _ => hFRc_iff bs hbs
  · intro hle2 bs hbs
    dsimp only [F_R']
    by_cases h0 : active.length = 0
    · have h0d : decide (active.length = 0) = true := decide_eq_true h0
      simp only [h0d, ↓reduceIte]
      have hR_empty : x.R = ∅ := Finset.card_eq_zero.mp (hact_len.symm.trans h0)
      rw [hR_empty, isRealizable_empty_iff, setOfBits_embedMask_empty_iff hbs]
      split_ifs with hA0
      · have hA0' : bitWeight (bitsOfFinset x.A) = 0 := decide_eq_true_eq.mp hA0
        simp [hA0', A_mask, m, verts]
      · have hA0' : bitWeight (bitsOfFinset x.A) ≠ 0 := fun h => hA0 (decide_eq_true h)
        simp [hA0']
    · by_cases h1 : active.length = 1
      · have h0d : decide (active.length = 0) = false := decide_eq_false h0
        have h1d : decide (active.length = 1) = true := decide_eq_true h1
        simp only [h0d, h1d, Bool.false_eq_true, ↓reduceIte]
        have h0lt : 0 < active.length := by omega
        set c0 := active.getD 0 0
        have hc0_mem : c0 ∈ active := by
          dsimp only [c0]; rw [List.getD_eq_getElem _ 0 h0lt]; exact List.getElem_mem h0lt
        obtain ⟨hc0k, hc0R⟩ := (hact_mem c0).mp hc0_mem
        have hReq : x.R = {⟨c0, hc0k⟩} := by
          have hcard1 : x.R.card = 1 := hact_len.symm.trans h1
          exact (Finset.eq_singleton_iff_unique_mem.mpr ⟨hc0R, fun i hi => by
            obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
            rw [ha] at hc0R hi
            exact (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hc0R).symm⟩)
        rw [hReq, ← isIndepMask_isRealizable_iff x.G x.p ⟨c0, hc0k⟩ (embedMask x.G.n A_mask bs)]
        have hcnt0 : counts.getD c0 0 = x.p.counts ⟨c0, hc0k⟩ :=
          getD_profileCountsList x.p ⟨c0, hc0k⟩
        have hbw_eq : bitWeight ((List.range x.G.n).map fun u => (embedMask x.G.n A_mask bs).getD u
            false) = bitWeight bs + bitWeight A_mask := by
          have hmap : ((List.range x.G.n).map fun u => (embedMask x.G.n A_mask bs).getD u false) =
              embedMask x.G.n A_mask bs := by
            refine List.ext_getElem (by simp) fun u hu1 hu2 => ?_
            rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ false hu2]
          rw [hmap, bitWeight_embedMask (length_bitsOfFinset x.A) hbs, Nat.add_comm]
        rw [hcnt0, hbw_eq, List.mem_flatMap]
        constructor
        · rintro ⟨w, _, hmem⟩
          split_ifs at hmem with hcond
          · exact (List.mem_singleton.mp hmem).symm ▸ hcond
          · exact absurd hmem List.not_mem_nil
        · intro hcond
          refine ⟨bs, hmem_lex bs hbs, ?_⟩
          simp [hcond]
      · have h2 : active.length = 2 := by rw [hact_len] at *; omega
        have h0d : decide (active.length = 0) = false := decide_eq_false h0
        have h1d : decide (active.length = 1) = false := decide_eq_false h1
        have h2d : decide (active.length = 2) = true := decide_eq_true h2
        simp only [h0d, h1d, h2d, Bool.false_eq_true, ↓reduceIte]
        have h0lt : 0 < active.length := by omega
        have h1lt : 1 < active.length := by omega
        set c0 := active.getD 0 0
        set c1 := active.getD 1 0
        have hc0_eq : c0 = active[0]'h0lt := List.getD_eq_getElem active 0 h0lt
        have hc1_eq : c1 = active[1]'h1lt := List.getD_eq_getElem active 0 h1lt
        obtain ⟨hc0k, hc0R⟩ := (hact_mem c0).mp (hc0_eq ▸ List.getElem_mem h0lt)
        obtain ⟨hc1k, hc1R⟩ := (hact_mem c1).mp (hc1_eq ▸ List.getElem_mem h1lt)
        have hne : (⟨c0, hc0k⟩ : Fin k) ≠ ⟨c1, hc1k⟩ := by
          intro heq
          have hv : active[0]'h0lt = active[1]'h1lt := hc0_eq.symm.trans
            ((congrArg Fin.val heq).trans hc1_eq)
          have := (List.Nodup.getElem_inj_iff hact_nd).mp hv
          omega
        have hReq : x.R = {⟨c0, hc0k⟩, ⟨c1, hc1k⟩} := by
          have hsub : ({⟨c0, hc0k⟩, ⟨c1, hc1k⟩} : Finset (Fin k)) ⊆ x.R := by
            intro i hi; rcases Finset.mem_insert.mp hi with rfl | h
            · exact hc0R
            · rw [Finset.mem_singleton.mp h]; exact hc1R
          exact (Finset.eq_of_subset_of_card_le hsub (by
            rw [Finset.card_pair hne]; omega)).symm
        rw [hReq, ← twoColorableExactSizes_isRealizable_iff x.G x.p hne (embedMask x.G.n A_mask bs)]
        rw [getD_profileCountsList x.p ⟨c0, hc0k⟩, getD_profileCountsList x.p ⟨c1, hc1k⟩,
          List.mem_flatMap]
        constructor
        · rintro ⟨w, _, hmem⟩
          split_ifs at hmem with hcond
          · exact (List.mem_singleton.mp hmem).symm ▸ hcond
          · exact absurd hmem List.not_mem_nil
        · intro hcond
          refine ⟨bs, hmem_lex bs hbs, ?_⟩
          simp [hcond]

/-- Exact correctness of `queryForcingFromHits`: whenever `|R| ≤ 2` or `hits` matches the
`R`-realizable supersets of `A`, `queryForcingFromHits k x hits = true` iff
`HasConstrainedProfileColoring x.G.toSimpleGraph x.p x.A x.R`. -/
theorem queryForcingFromHits_correct {k : ℕ} (x : ForcingQueryInput k) (hits : List (List Bool))
    (hhits : x.R.card ≤ 2 ∨ ∀ bs : List Bool,
      bs.length = (complVerts x.G.n (bitsOfFinset x.A)).length →
      (bs ∈ hits ↔ IsRealizable x.G.toSimpleGraph x.p x.R
        (setOfBits x.G.n (embedMask x.G.n (bitsOfFinset x.A) bs)))) :
    queryForcingFromHits k x hits = true ↔
      HasConstrainedProfileColoring x.G.toSimpleGraph x.p x.A x.R := by
  obtain ⟨hcore, hle2⟩ := queryForcingFromHits_core x hits
  have hmain := hasConstrainedProfileColoring_iff_realizable x.G x.p x.A x.R
  dsimp only at hmain
  rw [hcore, hmain]
  obtain ⟨hact_len, _, _⟩ := active_colors_spec x.R
  refine exists_congr fun bs => and_congr_right fun hbs => and_congr_left fun _ => ?_
  rcases hhits with hcard | hall
  · exact hle2 hcard bs hbs
  · by_cases hle : x.R.card ≤ 2
    · exact hle2 hle bs hbs
    · have h0 : ((List.range k).filter fun c => (paletteBits k x.R).getD c false).length ≠ 0 := by
        omega
      have h1 : ((List.range k).filter fun c => (paletteBits k x.R).getD c false).length ≠ 1 := by
        omega
      have h2 : ((List.range k).filter fun c => (paletteBits k x.R).getD c false).length ≠ 2 := by
        omega
      simp only [h0, h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [mem_filterLen_iff hbs]
      exact hall bs hbs

/-- Unconditional soundness of `queryForcingFromHits`: whenever every entry of `hits` of length
`n - |A|` is `R`-realizable, a `true` output certifies `HasConstrainedProfileColoring`. -/
theorem queryForcingFromHits_sound {k : ℕ} (x : ForcingQueryInput k) (hits : List (List Bool))
    (hhits : ∀ bs ∈ hits, bs.length = (complVerts x.G.n (bitsOfFinset x.A)).length →
      IsRealizable x.G.toSimpleGraph x.p x.R
        (setOfBits x.G.n (embedMask x.G.n (bitsOfFinset x.A) bs))) :
    queryForcingFromHits k x hits = true →
      HasConstrainedProfileColoring x.G.toSimpleGraph x.p x.A x.R := by
  obtain ⟨hcore, hle2⟩ := queryForcingFromHits_core x hits
  have hmain := hasConstrainedProfileColoring_iff_realizable x.G x.p x.A x.R
  dsimp only at hmain
  rw [hcore, hmain]
  obtain ⟨hact_len, _, _⟩ := active_colors_spec x.R
  rintro ⟨bs, hbs, hmem, hRc⟩
  refine ⟨bs, hbs, ?_, hRc⟩
  by_cases hle : x.R.card ≤ 2
  · exact (hle2 hle bs hbs).mp hmem
  · have h0 : ((List.range k).filter fun c => (paletteBits k x.R).getD c false).length ≠ 0 := by
      omega
    have h1 : ((List.range k).filter fun c => (paletteBits k x.R).getD c false).length ≠ 1 := by
      omega
    have h2 : ((List.range k).filter fun c => (paletteBits k x.R).getD c false).length ≠ 2 := by
      omega
    simp only [h0, h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte] at hmem
    exact hhits bs ((mem_filterLen_iff hbs).mp hmem) hbs

/-- Exact membership characterization for `lookupForcingHits` on `preprocessForcing`. -/
theorem mem_lookupForcingHits_iff {k num den : ℕ} (x : ForcingQueryInput k) {bs : List Bool}
    (hbs : bs.length = (complVerts x.G.n (bitsOfFinset x.A)).length) :
    bs ∈ lookupForcingHits k (preprocessForcing k num den ⟨x.G, x.p⟩) x ↔
      x.p.paletteCount x.R ≤ (num * x.G.n) / den ∧
      IsRealizable x.G.toSimpleGraph x.p x.R
        (setOfBits x.G.n (embedMask x.G.n (bitsOfFinset x.A) bs)) := by
  rw [lookupForcingHits, List.mem_flatMap]
  constructor
  · rintro ⟨e, he, hmem⟩
    split_ifs at hmem with hcond
    · rw [List.mem_singleton] at hmem
      rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcond
      obtain ⟨he1, hAT⟩ := hcond
      have he_in : (paletteBits k x.R, e.2) ∈ preprocessForcing k num den ⟨x.G, x.p⟩ :=
        he1 ▸ he
      obtain ⟨hcnt, he2len, hreal⟩ := (mem_preprocessForcing_iff ⟨x.G, x.p⟩ x.R e.2).mp he_in
      have hAT' : ∀ u < x.G.n, (bitsOfFinset x.A).getD u false = true →
          e.2.getD u false = true := by
        intro u hu huA
        have h := hAT u (List.mem_range.mpr hu)
        rw [huA, Bool.not_true, Bool.false_or] at h
        exact h
      have heq : embedMask x.G.n (bitsOfFinset x.A) bs = e.2 := by
        rw [hmem]; exact embedMask_projectMask he2len hAT'
      exact ⟨hcnt, heq.symm ▸ hreal⟩
    · exact absurd hmem List.not_mem_nil
  · rintro ⟨hcnt, hreal⟩
    let e : List Bool × List Bool :=
      (paletteBits k x.R, embedMask x.G.n (bitsOfFinset x.A) bs)
    have he_in : e ∈ preprocessForcing k num den ⟨x.G, x.p⟩ :=
      (mem_preprocessForcing_iff ⟨x.G, x.p⟩ x.R e.2).mpr
        ⟨hcnt, length_embedMask _ _ _, hreal⟩
    refine ⟨e, he_in, ?_⟩
    have hcond : ((e.1 == paletteBits k x.R) &&
        (List.range x.G.n).all fun u =>
          !(bitsOfFinset x.A).getD u false || e.2.getD u false) = true := by
      rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
      refine ⟨rfl, fun u hu => ?_⟩
      have hun := List.mem_range.mp hu
      rw [getD_embedMask hun]
      cases (bitsOfFinset x.A).getD u false <;> simp
    simp only [hcond, ↓reduceIte, List.mem_singleton]
    exact (projectMask_embedMask hbs).symm

/-- Exact membership characterization for `ramLookupHits` on `preprocessForcing`. -/
theorem mem_ramLookupHits_iff {k num den : ℕ} (x : ForcingQueryInput k) {bs : List Bool}
    (hbs : bs.length = (complVerts x.G.n (bitsOfFinset x.A)).length) :
    bs ∈ ramLookupHits k (preprocessForcing k num den ⟨x.G, x.p⟩) x ↔
      x.p.paletteCount x.R ≤ (num * x.G.n) / den ∧
      IsRealizable x.G.toSimpleGraph x.p x.R
        (setOfBits x.G.n (embedMask x.G.n (bitsOfFinset x.A) bs)) := by
  rw [ramLookupHits, List.mem_flatMap]
  have hmem_lex : bs ∈ lexBounded (complVerts x.G.n (bitsOfFinset x.A)).length
      (complVerts x.G.n (bitsOfFinset x.A)).length :=
    mem_lexBounded_iff.mpr ⟨hbs, by
      rw [bitWeight_eq_card_setOfBits hbs]
      simpa using (Finset.card_le_univ (setOfBits _ bs))⟩
  constructor
  · rintro ⟨w, _, hmem⟩
    split_ifs at hmem with hcond
    · rw [← List.mem_singleton.mp hmem] at hcond
      have h := (mem_preprocessForcing_iff ⟨x.G, x.p⟩ x.R _).mp (decide_eq_true_eq.mp hcond)
      exact ⟨h.1, h.2.2⟩
    · exact absurd hmem List.not_mem_nil
  · rintro ⟨hcnt, hreal⟩
    refine ⟨bs, hmem_lex, ?_⟩
    have hmem : (paletteBits k x.R, embedMask x.G.n (bitsOfFinset x.A) bs) ∈
        preprocessForcing k num den ⟨x.G, x.p⟩ :=
      (mem_preprocessForcing_iff ⟨x.G, x.p⟩ x.R _).mpr ⟨hcnt, length_embedMask _ _ _, hreal⟩
    simp [hmem]

/-- Length and element-width bounds for `ramLookupHits` (`≤ 2 ^ (n - |A|)` entries of width
`n - |A|`). -/
theorem ramLookupHits_bounds (k : ℕ) (H : ForcingTable) (x : ForcingQueryInput k) :
    (ramLookupHits k H x).length ≤ 2 ^ (x.G.n - x.A.card) ∧
    ∀ bs ∈ ramLookupHits k H x, bs.length = x.G.n - x.A.card := by
  dsimp only [ramLookupHits]
  set m := (complVerts x.G.n (bitsOfFinset x.A)).length
  have hm_eq : m = x.G.n - x.A.card := by
    dsimp only [m]; rw [length_complVerts, setOfBits_bitsOfFinset]
  have hgen : ∀ l : List (List Bool),
      (∀ bs ∈ l, bs.length = m) →
      (l.flatMap fun bs =>
        if decide ((paletteBits k x.R, embedMask x.G.n (bitsOfFinset x.A) bs) ∈ H) then [bs]
        else []).length ≤ l.length ∧
      ∀ bs ∈ l.flatMap (fun bs =>
        if decide ((paletteBits k x.R, embedMask x.G.n (bitsOfFinset x.A) bs) ∈ H) then [bs]
        else []), bs.length = m := by
    intro l hl; induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      have hih := ih fun b hb => hl b (List.mem_cons_of_mem a hb)
      split_ifs
      · refine ⟨by simp only [List.length_singleton]; omega, fun b hb => ?_⟩
        rcases List.mem_append.mp hb with h | h
        · rw [List.mem_singleton.mp h]; exact hl a (List.mem_cons_self ..)
        · exact hih.2 b h
      · exact ⟨by simp only [List.length_nil]; omega, fun b hb => hih.2 b (by simpa using hb)⟩
  have hres := hgen (lexBounded m m) fun bs hbs => (mem_lexBounded_iff.mp hbs).1
  rw [length_lexBounded, Nat.sum_range_choose] at hres
  exact ⟨hm_eq ▸ hres.1, fun bs hbs => (hres.2 bs hbs).trans hm_eq⟩

/-- Length and element-width bounds for `lookupForcingHits`. -/
theorem lookupForcingHits_bounds (k : ℕ) (H : ForcingTable) (x : ForcingQueryInput k) :
    (lookupForcingHits k H x).length ≤ H.length ∧
    ∀ bs ∈ lookupForcingHits k H x, bs.length = x.G.n - x.A.card := by
  have hm_eq : (complVerts x.G.n (bitsOfFinset x.A)).length = x.G.n - x.A.card := by
    rw [length_complVerts, setOfBits_bitsOfFinset]
  dsimp only [lookupForcingHits]
  induction H with
  | nil => simp
  | cons e H ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    split_ifs
    · refine ⟨by simp only [List.length_singleton]; omega, fun bs hbs => ?_⟩
      rcases List.mem_append.mp hbs with h | h
      · rw [List.mem_singleton.mp h, length_projectMask, hm_eq]
      · exact ih.2 bs h
    · exact ⟨by simp only [List.length_nil]; omega, fun bs hbs => ih.2 bs (by simpa using hbs)⟩

/-- Exact correctness of `queryForcing` on `preprocessForcing` whenever
`p.paletteCount R ≤ (num * n) / den ∨ R.card ≤ 2`. -/
theorem queryForcing_correct {k num den : ℕ} (x : ForcingQueryInput k)
    (hdom : x.p.paletteCount x.R ≤ (num * x.G.n) / den ∨ x.R.card ≤ 2) :
    queryForcing k (preprocessForcing k num den ⟨x.G, x.p⟩) x = true ↔
      HasConstrainedProfileColoring x.G.toSimpleGraph x.p x.A x.R := by
  dsimp only [queryForcing]
  obtain ⟨hact_len, _, _⟩ := active_colors_spec x.R
  apply queryForcingFromHits_correct
  rcases hdom with hcnt | hle2
  · by_cases hcard : x.R.card ≤ 2
    · exact Or.inl hcard
    · right
      have hgt : ¬ ((List.range k).filter fun c =>
          (paletteBits k x.R).getD c false).length ≤ 2 := by omega
      simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
      intro bs hbs
      rw [mem_lookupForcingHits_iff x hbs]
      exact ⟨fun h => h.2, fun h => ⟨hcnt, h⟩⟩
  · exact Or.inl hle2

/-- Unconditional soundness of `queryForcing` on `preprocessForcing`: a `true` output always
certifies `HasConstrainedProfileColoring` (for arbitrary `A, R`). -/
theorem queryForcing_sound {k num den : ℕ} (x : ForcingQueryInput k) :
    queryForcing k (preprocessForcing k num den ⟨x.G, x.p⟩) x = true →
      HasConstrainedProfileColoring x.G.toSimpleGraph x.p x.A x.R := by
  dsimp only [queryForcing]
  apply queryForcingFromHits_sound
  intro bs hbs hlen
  split_ifs at hbs
  · exact absurd hbs List.not_mem_nil
  · exact ((mem_lookupForcingHits_iff x hlen).mp hbs).2

/-- Exact equivalence between the Word-RAM query `queryForcingFromHits k x (ramLookupHits ...)`
and the standalone multi-tape query `queryForcing` on `preprocessForcing`. -/
theorem queryForcingFromHits_ramLookupHits_eq {k num den : ℕ} (x : ForcingQueryInput k) :
    queryForcingFromHits k x (ramLookupHits k (preprocessForcing k num den ⟨x.G, x.p⟩) x) =
      queryForcing k (preprocessForcing k num den ⟨x.G, x.p⟩) x := by
  apply Bool.eq_iff_iff.mpr
  by_cases hdom : x.p.paletteCount x.R ≤ (num * x.G.n) / den ∨ x.R.card ≤ 2
  · rw [queryForcing_correct x hdom]
    apply queryForcingFromHits_correct
    rcases hdom with hcnt | hle2
    · right; intro bs hbs
      rw [mem_ramLookupHits_iff x hbs]
      exact ⟨fun h => h.2, fun h => ⟨hcnt, h⟩⟩
    · exact Or.inl hle2
  · push Not at hdom
    have hL : queryForcingFromHits k x
        (ramLookupHits k (preprocessForcing k num den ⟨x.G, x.p⟩) x) = false := by
      cases h : queryForcingFromHits k x
          (ramLookupHits k (preprocessForcing k num den ⟨x.G, x.p⟩) x)
      · rfl
      · obtain ⟨hcore, _⟩ := queryForcingFromHits_core x
          (ramLookupHits k (preprocessForcing k num den ⟨x.G, x.p⟩) x)
        obtain ⟨bs, hbs, hmem, _⟩ := hcore.mp h
        obtain ⟨hact_len, _, _⟩ := active_colors_spec x.R
        have h0 : ((List.range k).filter fun c => (paletteBits k x.R).getD c false).length ≠ 0 :=
          by omega
        have h1 : ((List.range k).filter fun c => (paletteBits k x.R).getD c false).length ≠ 1 :=
          by omega
        have h2 : ((List.range k).filter fun c => (paletteBits k x.R).getD c false).length ≠ 2 :=
          by omega
        simp only [h0, h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte] at hmem
        exact absurd ((mem_ramLookupHits_iff x hbs).mp ((mem_filterLen_iff hbs).mp hmem)).1
          (Nat.not_le.mpr hdom.1)
    have hR : queryForcing k (preprocessForcing k num den ⟨x.G, x.p⟩) x = false := by
      cases h : queryForcing k (preprocessForcing k num den ⟨x.G, x.p⟩) x
      · rfl
      · dsimp only [queryForcing] at h
        obtain ⟨hact_len, _, _⟩ := active_colors_spec x.R
        have hgt : ¬ ((List.range k).filter fun c => (paletteBits k x.R).getD c false).length ≤
            2 := by omega
        simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hcore, _⟩ := queryForcingFromHits_core x
          (lookupForcingHits k (preprocessForcing k num den ⟨x.G, x.p⟩) x)
        obtain ⟨bs, hbs, hmem, _⟩ := hcore.mp h
        obtain ⟨hact_len, _, _⟩ := active_colors_spec x.R
        have h0 : ((List.range k).filter fun c => (paletteBits k x.R).getD c false).length ≠ 0 :=
          by omega
        have h1 : ((List.range k).filter fun c => (paletteBits k x.R).getD c false).length ≠ 1 :=
          by omega
        have h2 : ((List.range k).filter fun c => (paletteBits k x.R).getD c false).length ≠ 2 :=
          by omega
        simp only [h0, h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte] at hmem
        exact absurd ((mem_lookupForcingHits_iff x hbs).mp ((mem_filterLen_iff hbs).mp hmem)).1
          (Nat.not_le.mpr hdom.1)
    rw [hL, hR]

/-! ### Linear-time `List.any id` on `encList encBool` -/

private def listBoolAnyTransducer : ZipTransducer (Fin 4) where
  q₀ := 0
  step q x := match q.val, x.2 with
    | 0, some _ => (1, [])
    | 1, some true => (3, [])
    | 1, some false => (2, [])
    | 2, some _ => (0, [])
    | 3, _ => (3, [])
    | _, _ => (q, [])
  final q := [decide (q.val = 3)]
  length_step_le q x := by
    rcases q with ⟨q, hq⟩
    rcases x with ⟨_, _ | b⟩ <;> interval_cases q <;> (try cases b) <;> simp
  length_final_le _ := by simp

private theorem listBoolAnyTransducer_run_three (w : List Bool) :
    listBoolAnyTransducer.run 3 [] w = [true] := by
  induction w with
  | nil => rw [ZipTransducer.run_nil_nil]; rfl
  | cons b w ih =>
    rw [ZipTransducer.run_nil_cons]
    simpa [listBoolAnyTransducer] using ih

private theorem listBoolAnyTransducer_run (l : List Bool) :
    listBoolAnyTransducer.run 0 [] (encList encBool l) = [l.any id] := by
  induction l with
  | nil =>
    rw [encList_nil, ZipTransducer.run_nil_nil]
    rfl
  | cons b l ih =>
    rw [encList_cons, encBool_apply, frame_cons, frame_nil]
    simp only [List.cons_append, List.nil_append]
    rw [ZipTransducer.run_nil_cons, ZipTransducer.run_nil_cons, ZipTransducer.run_nil_cons]
    cases b
    · simpa [listBoolAnyTransducer] using ih
    · simpa [listBoolAnyTransducer] using listBoolAnyTransducer_run_three (encList encBool l)

/-- Testing whether any entry of a framed `List Bool` is `true` takes linear time. -/
theorem computableInO_listBoolAny :
    ComputableInO (fun l : List Bool => l.any id) (encList encBool) encBool
      (fun l => (encList encBool l).length) (fun l => (encList encBool l).length) := by
  have hpair := (listBoolAnyTransducer.computableInDegree (enc₁ := encUnit)
    (enc₂ := encList encBool) (encOut := encBool)
    (f := fun p : Unit × List Bool => p.2.any id) (fun p => by
      rw [encBool_apply, encUnit_apply]
      exact (listBoolAnyTransducer_run p.2).symm)).inO_one
  have hwrap : ComputableInO (fun l : List Bool => ((), l))
      (encList encBool) (encPair encUnit (encList encBool))
      (fun l => (encList encBool l).length) (fun l => (encList encBool l).length) := by
    have hp := (ComputableInO.const (encIn := encList encBool) (encMid := encUnit) ()).prod
      (ComputableInO.id' (encMid := encList encBool))
    exact hp.mono 2 (fun _ => by omega) (fun _ => by omega)
  exact (hpair.comp hwrap).mono 4 (fun l => by
    simp only [length_encPair, encUnit_apply, List.length_nil]
    omega) (fun l => by
    simp only [length_encPair, encUnit_apply, List.length_nil]
    omega)

theorem length_encForcingQueryInput_poly (k : ℕ) (x : ForcingQueryInput k) :
    (encForcingQueryInput k x).length + 1 ≤ (5 * k + 32) * (x.G.n + 1) ^ 2 := by
  have h1 := length_encForcingQueryInput_le x
  have hsq : (x.G.n + 1) ^ 2 = x.G.n ^ 2 + 2 * x.G.n + 1 := by ring
  have hprod : (5 * k + 32) * (x.G.n + 1) ^ 2 =
      (5 * k + 32) * x.G.n ^ 2 + (10 * k + 64) * x.G.n + (5 * k + 32) := by ring
  have hm1 : 4 * x.G.n ^ 2 ≤ (5 * k + 32) * x.G.n ^ 2 := Nat.mul_le_mul_right _ (by omega)
  have hm2 : (4 * k + 12) * x.G.n ≤ (10 * k + 64) * x.G.n := Nat.mul_le_mul_right _ (by omega)
  omega

theorem computableInPolyTime_query_G (k : ℕ) :
    ComputableInPolyTime (fun x : ForcingQueryInput k => x.G)
      (encForcingQueryInput k) AdjGraph.encAdjGraph := by
  have h1 : ComputableInPolyTime (fun x : ForcingQueryInput k => (⟨x.G, x.p⟩ : ProfileInput k))
      (encForcingQueryInput k) (encProfileInput k) :=
    (fst _ _).comp (ComputableInPolyTime.of_eq fun x => (encForcingQueryInput_apply x).symm)
  exact (fst AdjGraph.encAdjGraph (encList encUnary)).comp
    (h1.of_enc_eq fun x => by rw [encProfileInput_apply])

theorem computableInPolyTime_query_A (k : ℕ) :
    ComputableInPolyTime (fun x : ForcingQueryInput k => bitsOfFinset x.A)
      (encForcingQueryInput k) encBits :=
  (fst _ _).comp ((snd _ _).comp
    (ComputableInPolyTime.of_eq fun x => (encForcingQueryInput_apply x).symm))

theorem computableInPolyTime_query_R (k : ℕ) :
    ComputableInPolyTime (fun x : ForcingQueryInput k => paletteBits k x.R)
      (encForcingQueryInput k) encBits :=
  (snd _ _).comp ((snd _ _).comp
    (ComputableInPolyTime.of_eq fun x => (encForcingQueryInput_apply x).symm))

/-- Multi-tape TM complexity of `lookupForcingHits`: scans `H` linearly in time and space
`O((|H| + 1) * (n + maxWidth(H) + 1) ^ d)`. -/
theorem computableInO_lookupForcingHits (k : ℕ) :
    ∃ d, ComputableInO
      (fun p : ForcingTable × ForcingQueryInput k => lookupForcingHits k p.1 p.2)
      (encPair encForcingTable (encForcingQueryInput k)) (encList encBits)
      (fun p => (p.1.length + 1) *
        (p.2.G.n + listMax (fun e => e.1.length + e.2.length) p.1 + 1) ^ d)
      (fun p => (p.1.length + 1) *
        (p.2.G.n + listMax (fun e => e.1.length + e.2.length) p.1 + 1) ^ d) := by
  let encE := encPair encBits encBits
  let encIn := encPair encForcingTable (encForcingQueryInput k)
  let encFlip := encPair (encForcingQueryInput k) (encList encE)
  have hcb : ComputableInPolyTime
      (fun q : ForcingQueryInput k × (List Bool × List Bool) =>
        if (q.2.1 == paletteBits k q.1.R) &&
            ((List.range q.1.G.n).all fun u =>
              !(bitsOfFinset q.1.A).getD u false || q.2.2.getD u false) then
          [projectMask q.1.G.n (bitsOfFinset q.1.A) q.2.2]
        else [])
      (encPair (encForcingQueryInput k) encE) (encList encBits) := by
    have hx : ComputableInPolyTime (fun q : ForcingQueryInput k × (List Bool × List Bool) => q.1)
        (encPair (encForcingQueryInput k) encE) (encForcingQueryInput k) := fst _ _
    have he1 : ComputableInPolyTime (fun q : ForcingQueryInput k × (List Bool × List Bool) => q.2.1)
        (encPair (encForcingQueryInput k) encE) encBits := (fst _ _).comp (snd _ _)
    have he2 : ComputableInPolyTime (fun q : ForcingQueryInput k × (List Bool × List Bool) => q.2.2)
        (encPair (encForcingQueryInput k) encE) encBits := (snd _ _).comp (snd _ _)
    have hG := (computableInPolyTime_query_G k).comp hx
    have hn := computableInPolyTime_adjGraph_n_unary.comp hG
    have hA := (computableInPolyTime_query_A k).comp hx
    have hR := (computableInPolyTime_query_R k).comp hx
    have heqR : ComputableInPolyTime
        (fun q : ForcingQueryInput k × (List Bool × List Bool) =>
          q.2.1 == paletteBits k q.1.R)
        (encPair (encForcingQueryInput k) encE) encBool :=
      ComputableInPolyTime.beq he1 hR
    have hall : ComputableInPolyTime
        (fun q : ForcingQueryInput k × (List Bool × List Bool) =>
          (List.range q.1.G.n).all fun u =>
            !(bitsOfFinset q.1.A).getD u false || q.2.2.getD u false)
        (encPair (encForcingQueryInput k) encE) encBool :=
      allWithInput (unary_range' hn)
        ((bool_or'
          (bool_not.comp (bitsGetDWithInput (hA.comp (fst _ _)) (snd _ _) false))
          (bitsGetDWithInput (he2.comp (fst _ _)) (snd _ _) false)).of_enc_eq fun _ => rfl)
    have hproj : ComputableInPolyTime
        (fun q : ForcingQueryInput k × (List Bool × List Bool) =>
          [projectMask q.1.G.n (bitsOfFinset q.1.A) q.2.2])
        (encPair (encForcingQueryInput k) encE) (encList encBits) :=
      (computableInPolyTime_projectMask.comp ((hn.prod hA).prod he2)).cons' (const [])
    exact ((bool_and' heqR hall).ite' hproj (const [])).of_enc_eq fun _ => rfl
  obtain ⟨d_f, hf⟩ := computableInO_streamFlatMap hcb
  have hflip : ComputableInO
      (fun p : ForcingTable × ForcingQueryInput k => (p.2, p.1)) encIn encFlip
      (fun p => (encIn p).length + (encIn p).length)
      (fun p => (encIn p).length + (encIn p).length) :=
    (ComputableInO.snd encForcingTable (encForcingQueryInput k)).prod
      ((ComputableInO.fst encForcingTable (encForcingQueryInput k)).of_enc_eq fun p =>
        (encForcingTable_apply p.1).symm)
  have hraw : ComputableInO
      (fun p : ForcingTable × ForcingQueryInput k => lookupForcingHits k p.1 p.2)
      encIn (encList encBits) _ _ :=
    (hf.comp hflip).of_enc_eq fun p => congrArg (encList encBits) (by
      dsimp only [Function.comp_apply]
      rw [lookupForcingHits_eq])
  let d := max (2 * d_f + 2) 3
  let K := (5 * k + 40) ^ (d_f + 2) * 32 + 64
  refine ⟨d, hraw.mono K (fun p => ?_) (fun p => ?_)⟩
  all_goals
    set W := p.2.G.n + listMax (fun e => e.1.length + e.2.length) p.1 + 1
    set B := (p.1.length + 1) * W ^ d
    have hW1 : 1 ≤ W := by omega
    have h1B : 1 ≤ B := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ hW1)
    have hlm_enc : listMax (fun e => (encE e).length) p.1 ≤ 2 * W := by
      refine listMax_le fun e he => ?_
      rw [length_encPair, encBits_apply, encBits_apply]
      have h1 : e.1.length + e.2.length ≤ listMax (fun e => e.1.length + e.2.length) p.1 :=
        le_listMax (f := fun e : List Bool × List Bool => e.1.length + e.2.length) he
      dsimp only [W]; omega
    have hH_enc : (encForcingTable p.1).length ≤ p.1.length * (4 * W + 1) := by
      rw [encForcingTable_apply]
      have h1 := length_encList_le encE p.1 (b := 2 * W) fun e he =>
        (le_listMax (f := fun e => (encE e).length) he).trans hlm_enc
      exact h1.trans (Nat.mul_le_mul_left _ (by omega))
    have hx_enc : (encForcingQueryInput k p.2).length + 1 ≤ (5 * k + 32) * W ^ 2 :=
      (length_encForcingQueryInput_poly k p.2).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [W]; omega) 2))
    have hW2 : W ^ 2 ≤ W ^ d := Nat.pow_le_pow_right hW1 (by omega)
    have hH_bd : (encForcingTable p.1).length ≤ 5 * B := by
      have h1 : 4 * W + 1 ≤ 5 * W ^ d := by
        have : W ≤ W ^ d := Nat.le_self_pow (by omega) W
        omega
      calc (encForcingTable p.1).length ≤ p.1.length * (4 * W + 1) := hH_enc
        _ ≤ (p.1.length + 1) * (5 * W ^ d) := Nat.mul_le_mul (Nat.le_succ _) h1
        _ = 5 * B := by dsimp only [B]; ring
    have hx_bd : (encForcingQueryInput k p.2).length ≤ (5 * k + 32) * B := by
      have h1 : (encForcingQueryInput k p.2).length ≤ (5 * k + 32) * W ^ d :=
        (Nat.le_succ _).trans (hx_enc.trans (Nat.mul_le_mul_left _ hW2))
      exact h1.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega)))
    have hin_bd : (encIn p).length ≤ (5 * k + 43) * B := by
      dsimp only [encIn]; rw [length_encPair]
      have hdist : (5 * k + 43) * B = (5 * k + 32) * B + 11 * B := by ring
      omega
    have hflip_bd : (encFlip (p.2, p.1)).length ≤ (10 * k + 70) * B := by
      dsimp only [encFlip]; rw [length_encPair]; dsimp only
      rw [← encForcingTable_apply]
      have hdist : (10 * k + 70) * B = 2 * ((5 * k + 32) * B) + 6 * B := by ring
      omega
    have harg : (encForcingQueryInput k p.2).length +
        listMax (fun e => (encE e).length) p.1 + 1 ≤ (5 * k + 40) * W ^ 2 := by
      have hW_sq : W ≤ W ^ 2 := Nat.le_self_pow (by decide) W
      have hdist : (5 * k + 40) * W ^ 2 = (5 * k + 32) * W ^ 2 + 8 * W ^ 2 := by ring
      omega
    have hsf_bd : (p.1.length + 1) *
        ((encForcingQueryInput k p.2).length +
          listMax (fun e => (encE e).length) p.1 + 1) ^ d_f ≤
        (5 * k + 40) ^ d_f * B := by
      have hp : ((encForcingQueryInput k p.2).length +
          listMax (fun e => (encE e).length) p.1 + 1) ^ d_f ≤ (5 * k + 40) ^ d_f * W ^ d := by
        calc _ ≤ ((5 * k + 40) * W ^ 2) ^ d_f := Nat.pow_le_pow_left harg d_f
          _ = (5 * k + 40) ^ d_f * W ^ (2 * d_f) := by rw [Nat.mul_pow, ← pow_mul]
          _ ≤ (5 * k + 40) ^ d_f * W ^ d :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by omega))
      calc (p.1.length + 1) * _ ≤ (p.1.length + 1) * ((5 * k + 40) ^ d_f * W ^ d) :=
            Nat.mul_le_mul_left _ hp
        _ = (5 * k + 40) ^ d_f * B := by dsimp only [B]; ring
    have hpow_le : (5 * k + 40) ^ d_f ≤ (5 * k + 40) ^ (d_f + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hlin_le : 5 * k + 40 ≤ (5 * k + 40) ^ (d_f + 2) := Nat.le_self_pow (by omega) _
    have hK_ge : (5 * k + 40) ^ d_f + 3 * (5 * k + 43) + (10 * k + 70) ≤ K := by
      dsimp only [K]; omega
    have hM : ((5 * k + 40) ^ d_f + 3 * (5 * k + 43) + (10 * k + 70)) * B ≤ K * (B + 1) :=
      (Nat.mul_le_mul_right B hK_ge).trans (Nat.mul_le_mul_left K (Nat.le_succ B))
    have hM_exp : ((5 * k + 40) ^ d_f + 3 * (5 * k + 43) + (10 * k + 70)) * B =
        (5 * k + 40) ^ d_f * B + 3 * ((5 * k + 43) * B) + (10 * k + 70) * B := by ring
    dsimp only [Function.comp_apply, encIn, encFlip] at hin_bd hflip_bd ⊢
    omega

end Papers.arxiv_2607_27159
