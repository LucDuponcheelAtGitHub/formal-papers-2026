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

public import PaperLib.Computability.Complexity.BinaryNat
public import Papers.arxiv_2609_21523.SchedulingDiv

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Configuration Dynamic Program for the Hochbaum--Shmoys PTAS

Defines the constant-size large-job configuration table (`ptasT`, `validConfigs`, `cfgEntry`),
the mixed-radix dynamic programming reachability table (`dpTables`, `dpLayer`) and witness
backtracking (`dpChooseCfg`, `dpConfigs`), proves their polynomial-time computability
(`cfgEntry_poly`, `dpTables_poly`, `dpConfigs_poly`), and proves soundness and completeness
(`dpLayer_iff`, `dpConfigs_spec`) supporting Proposition 2.6 (`prop:ptas`) of Katende
(arXiv:2609.21523v2).

## Source correspondence

- `main.tex` (arXiv:2609.21523v2): supporting DP machinery for
  Proposition 2.6 (`prop:ptas`, L239–257).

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
private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma pnat {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} (n : ℕ) :
    ComputableInPolyTime ea unaryUnit (fun _ ↦ n) := pconst n
private lemma pbin {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} (n : ℕ) :
    ComputableInPolyTime ea encodeBinaryNat (fun _ ↦ n) := pconst n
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
private lemma pmod {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma pgetD {α αΓ : Type} {ea : α → List αΓ}
    {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma pappend {α αΓ : Type} {ea : α → List αΓ}
    {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea id (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma natOfBitsPoly :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat natOfBits :=
  computableInPolyTime_stripTrailingFalse.reencode fun L ↦
    (stripTrailingFalse_eq_encodeBinaryNat L).symm
private lemma ptoBin {α αΓ : Type} {ea : α → List αΓ} {f : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) : ComputableInPolyTime ea encodeBinaryNat f :=
  hf.comp unaryToBinaryNat_poly

end PolyComb

/-! ### Section 1: Valid Large-Job Machine Configurations -/

section Configs

/-- Number of large-job buckets `s * s - s + 1` for scaling parameter `s`. -/
def ptasT (s : ℕ) : ℕ := s * s - s + 1

lemma ptasT_def (s : ℕ) : ptasT s = s * s - s + 1 := by rfl

private def genConfigsAux (s t : ℕ) : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | k + 1, rem =>
    (List.range (rem / (s + t) + 1)).flatMap fun c ↦
      (genConfigsAux s (t + 1) k (rem - c * (s + t))).map (c :: ·)

/-- Exhaustive list of valid large-job configuration vectors on a single machine at scale `s`. -/
def validConfigs (s : ℕ) : List (List ℕ) := genConfigsAux s 0 (ptasT s) (s * s)

/-- Entry `t` of configuration `c` in `validConfigs s` (defaulting to `0` out of bounds). -/
def cfgEntry (s c t : ℕ) : ℕ := ((validConfigs s).getD c []).getD t 0

lemma cfgEntry_def (s c t : ℕ) :
    cfgEntry s c t = ((validConfigs s).getD c []).getD t 0 := by rfl

private lemma genConfigsAux_mem (s : ℕ) (hs : 1 ≤ s) : ∀ t k rem v,
    v ∈ genConfigsAux s t k rem ↔
      v.length = k ∧ ∑ i : Fin k, (s + (t + i.1)) * v.getD i.1 0 ≤ rem := by
  intro t k; induction k generalizing t with
  | zero =>
    intro rem v; simp only [genConfigsAux, List.mem_singleton, Finset.univ_eq_empty,
      Finset.sum_empty, Nat.zero_le, and_true]
    exact ⟨fun h ↦ by subst h; rfl, fun h ↦ List.length_eq_zero_iff.mp h⟩
  | succ k ih =>
    intro rem v; have hst_pos : 0 < s + t := by omega
    simp only [genConfigsAux, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨c, hc, rest, hrest, rfl⟩
      obtain ⟨hlen, hsum⟩ := (ih (t + 1) (rem - c * (s + t)) rest).mp hrest
      have hmul : c * (s + t) ≤ rem :=
        (Nat.le_div_iff_mul_le hst_pos).mp (Nat.lt_succ_iff.mp hc)
      refine ⟨by simp [hlen], ?_⟩
      rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, add_zero, List.getD_cons_zero,
        Fin.val_succ, List.getD_cons_succ]
      rw [show ∑ i : Fin k, (s + (t + (i.1 + 1))) * rest.getD i.1 0 =
          ∑ i : Fin k, (s + (t + 1 + i.1)) * rest.getD i.1 0 from
        Finset.sum_congr rfl fun i _ ↦ by ring_nf]
      rw [mul_comm (s + t) c]; omega
    · rintro ⟨hlen, hsum⟩; cases v with
      | nil => simp at hlen
      | cons c rest =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        rw [Fin.sum_univ_succ] at hsum; simp only [Fin.val_zero, add_zero, List.getD_cons_zero,
          Fin.val_succ, List.getD_cons_succ] at hsum
        rw [show ∑ i : Fin k, (s + (t + (i.1 + 1))) * rest.getD i.1 0 =
            ∑ i : Fin k, (s + (t + 1 + i.1)) * rest.getD i.1 0 from
          Finset.sum_congr rfl fun i _ ↦ by ring_nf] at hsum
        have hmul : c * (s + t) ≤ rem := by
          rw [mul_comm]; exact le_trans (Nat.le_add_right _ _) hsum
        have hrest_sum :
            ∑ i : Fin k, (s + (t + 1 + i.1)) * rest.getD i.1 0 ≤ rem - c * (s + t) := by
          rw [mul_comm c (s + t)]; omega
        exact ⟨c, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hst_pos).mpr hmul), rest,
          (ih (t + 1) (rem - c * (s + t)) rest).mpr ⟨hlen, hrest_sum⟩, rfl⟩

lemma validConfigs_nonempty (s : ℕ) (hs : 1 ≤ s) : 0 < (validConfigs s).length := by
  have hmem : List.replicate (ptasT s) 0 ∈ validConfigs s := by
    rw [validConfigs, genConfigsAux_mem s hs]
    exact ⟨List.length_replicate, by simp [List.getD_eq_getElem?_getD]⟩
  exact List.length_pos_of_mem hmem

lemma cfgEntry_eq_zero_of_ge {s c t : ℕ} (hs : 1 ≤ s) (ht : ptasT s ≤ t) :
    cfgEntry s c t = 0 := by
  by_cases hc : c < (validConfigs s).length
  · have hlen := ((genConfigsAux_mem s hs 0 (ptasT s) (s * s) _).mp (List.getElem_mem hc)).1
    have hget : (validConfigs s).getD c [] = (validConfigs s)[c] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
    rw [cfgEntry, hget, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  · have hget : (validConfigs s).getD c [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [cfgEntry, hget]; simp

lemma mem_validConfigs_of_vec {s : ℕ} (hs : 1 ≤ s) (v : Fin (ptasT s) → ℕ)
    (hv : ∑ t : Fin (ptasT s), (s + t.1) * v t ≤ s * s) :
    ∃ c < (validConfigs s).length, ∀ t : Fin (ptasT s), cfgEntry s c t.1 = v t := by
  let L : List ℕ := List.ofFn v
  have hL : L ∈ validConfigs s := by
    rw [validConfigs, genConfigsAux_mem s hs]
    refine ⟨by simp [L], ?_⟩
    have hsum : ∑ i : Fin (ptasT s), (s + (0 + i.1)) * L.getD i.1 0 =
        ∑ i : Fin (ptasT s), (s + i.1) * v i :=
      Finset.sum_congr rfl fun i _ ↦ by simp [L, List.getD_eq_getElem?_getD, zero_add]
    rw [hsum]; exact hv
  obtain ⟨c, hc, hLc⟩ := List.mem_iff_getElem.mp hL
  refine ⟨c, hc, fun t ↦ ?_⟩
  have hget : (validConfigs s).getD c [] = L := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some, hLc]
  rw [cfgEntry, hget]; simp [L, List.getD_eq_getElem?_getD]

lemma cfgEntry_valid_sum {s c : ℕ} (hs : 1 ≤ s) (hc : c < (validConfigs s).length) :
    ∑ t : Fin (ptasT s), (s + t.1) * cfgEntry s c t.1 ≤ s * s := by
  have hsum := ((genConfigsAux_mem s hs 0 (ptasT s) (s * s) _).mp (List.getElem_mem hc)).2
  have hget : (validConfigs s).getD c [] = (validConfigs s)[c] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
  simpa only [cfgEntry, hget, zero_add] using hsum

lemma cfgEntry_eq_clamped {s c t : ℕ} (hs : 1 ≤ s) :
    cfgEntry s c t = cfgEntry s (ptasCountLtBin (validConfigs s).length c)
      (ptasCountLtBin (ptasT s) t) := by
  rw [ptasCountLtBin_eq_min, ptasCountLtBin_eq_min]
  by_cases hc : c < (validConfigs s).length <;> by_cases ht : t < ptasT s
  · simp [min_eq_left hc.le, min_eq_left ht.le]
  · have ht' : ptasT s ≤ t := Nat.le_of_not_lt ht
    simp only [min_eq_left hc.le, min_eq_right ht']
    rw [cfgEntry_eq_zero_of_ge hs ht', cfgEntry_eq_zero_of_ge hs le_rfl]
  · have hc' : (validConfigs s).length ≤ c := Nat.le_of_not_lt hc
    simp only [min_eq_right hc', min_eq_left ht.le]
    have h1 : (validConfigs s).getD c [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hc']; rfl
    have h2 : (validConfigs s).getD (validConfigs s).length [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none le_rfl]; rfl
    rw [cfgEntry, h1, cfgEntry, h2]
  · have ht' : ptasT s ≤ t := Nat.le_of_not_lt ht
    rw [cfgEntry_eq_zero_of_ge hs ht', cfgEntry_eq_zero_of_ge hs (by simp [ht'])]

lemma cfgEntry_poly (s : ℕ) (hs : 1 ≤ s) :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit
      (fun p ↦ cfgEntry s p.1 p.2) := by
  refine (bounded_2d_poly (validConfigs s).length (ptasT s) (cfgEntry s)).of_eq fun ⟨c, t⟩ ↦ ?_
  dsimp only; split_ifs with h
  · rfl
  · by_cases ht : ptasT s ≤ t
    · exact (cfgEntry_eq_zero_of_ge hs ht).symm
    · have hc : (validConfigs s).length ≤ c := by omega
      have hget : (validConfigs s).getD c [] = [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hc]; rfl
      rw [cfgEntry, hget]; simp

end Configs

/-! ### Section 2: DP Layers, Bit-Tables, and Witness Backtracking -/

section DPDefs

/-- Predicate checking whether configuration `c` can transition into packed state `idx` from
`prevLayer`. -/
def dpCanTrans (s m idx : ℕ) (prevLayer : List Bool) (c : ℕ) : Bool :=
  ((List.range (ptasT s)).all fun t ↦ decide (cfgEntry s c t ≤ unpackAt (m + 1) idx t)) &&
    prevLayer.getD (idx - packVec (m + 1) (cfgEntry s c) (ptasT s)) false

/-- Predicate testing whether packed state `idx` is reachable from `prevLayer`. -/
def dpCellReach (s m : ℕ) (prevLayer : List Bool) (idx : ℕ) : Bool :=
  (List.range (validConfigs s).length).any fun c ↦ dpCanTrans s m idx prevLayer c

private def dpNextLayer (s m : ℕ) (prevLayer : List Bool) : List Bool :=
  (List.range ((m + 1) ^ ptasT s)).map fun idx ↦ dpCellReach s m prevLayer idx

private def dpInitLayer (s m : ℕ) : List Bool :=
  (List.range ((m + 1) ^ ptasT s)).map fun idx ↦ decide (idx = 0)

private def dpStep (s m : ℕ) (q : (Unit × ℕ) × List Bool) : List Bool :=
  let tabSize := (m + 1) ^ ptasT s
  q.2 ++ dpNextLayer s m (sliceBits q.2 (q.1.2 * tabSize) tabSize)

/-- Concatenated `K + 1` boolean DP reachability layers of size `(m + 1) ^ ptasT s`. -/
def dpTables (s m K : ℕ) : List Bool :=
  iterUnary (dpStep s m) (fun _ ↦ dpInitLayer s m) () K

/-- Individual boolean DP reachability layer `k`. -/
def dpLayer (s m : ℕ) : ℕ → List Bool
  | 0 => dpInitLayer s m
  | k + 1 => dpNextLayer s m (dpLayer s m k)

lemma dpLayer_length (s m k : ℕ) : (dpLayer s m k).length = (m + 1) ^ ptasT s := by
  cases k <;> simp [dpLayer, dpInitLayer, dpNextLayer]

private lemma flatMap_dpLayer_length (s m k : ℕ) :
    ((List.range k).flatMap (dpLayer s m)).length = k * (m + 1) ^ ptasT s := by
  induction k with | zero => simp | succ j ihj =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, ihj, dpLayer_length]; ring

private lemma dpTables_eq_flatMap (s m k : ℕ) :
    dpTables s m k = (List.range (k + 1)).flatMap (dpLayer s m) := by
  induction k with
  | zero => simp [dpTables, dpLayer]
  | succ k ih =>
    rw [dpTables, iterUnary_succ]; change dpStep s m (((), k), dpTables s m k) = _
    rw [ih, dpStep]
    set tabSize := (m + 1) ^ ptasT s
    have hsplit : (List.range (k + 1)).flatMap (dpLayer s m) =
        (List.range k).flatMap (dpLayer s m) ++ dpLayer s m k := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
    have hprev : sliceBits ((List.range (k + 1)).flatMap (dpLayer s m)) (k * tabSize) tabSize =
        dpLayer s m k := by
      rw [hsplit]
      exact sliceBits_append_right _ _ (k * tabSize) tabSize (flatMap_dpLayer_length s m k)
        (dpLayer_length s m k)
    dsimp only; rw [hprev]
    conv_rhs => rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rfl

lemma dpTables_getD (s m K k idx : ℕ) (hk : k ≤ K) (hidx : idx < (m + 1) ^ ptasT s) :
    (dpTables s m K).getD (k * (m + 1) ^ ptasT s + idx) false = (dpLayer s m k).getD idx false := by
  rw [dpTables_eq_flatMap]
  set tabSize := (m + 1) ^ ptasT s
  have hadd : ∀ a b : ℕ, List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
    intro a b; induction b with | zero => simp | succ b ihb =>
      rw [show a + (b + 1) = a + b + 1 by omega, List.range_succ, ihb, List.range_succ,
        List.map_append, List.map_cons, List.map_nil, List.append_assoc]
  have hprefix : (List.range (K + 1)).flatMap (dpLayer s m) =
      (List.range k).flatMap (dpLayer s m) ++ dpLayer s m k ++
        ((List.range (K - k)).map (k + 1 + ·)).flatMap (dpLayer s m) := by
    rw [show K + 1 = (k + 1) + (K - k) by omega, hadd (k + 1) (K - k), List.range_succ,
      List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
  have hpre_len := flatMap_dpLayer_length s m k
  rw [hprefix, List.append_assoc,
    List.getD_append_right _ _ _ _ (by rw [hpre_len]; dsimp only [tabSize]; omega),
    hpre_len, show k * tabSize + idx - k * tabSize = idx by dsimp only [tabSize]; omega,
    List.getD_append _ _ _ _ (by rw [dpLayer_length]; exact hidx)]

private lemma sliceBits_dpTables (s m K k : ℕ) (hk : k ≤ K) :
    sliceBits (dpTables s m K) (k * (m + 1) ^ ptasT s) ((m + 1) ^ ptasT s) = dpLayer s m k := by
  refine List.ext_getElem (by simp [dpLayer_length]) fun i hi _ ↦ ?_
  simp only [sliceBits_length] at hi
  simp only [sliceBits_def, List.getElem_map, List.getElem_range]
  rw [dpTables_getD s m K k i hk hi, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [dpLayer_length]; exact hi), Option.getD_some]

private def dpChooseCfg (s m : ℕ) (layer : List Bool) (idx : ℕ) : ℕ :=
  ((List.range (validConfigs s).length).find? fun c ↦ dpCanTrans s m idx layer c).getD 0

/-- Backtracked sequence of `k` valid configurations reaching packed state `idx`. -/
def dpConfigs (s m : ℕ) (idx : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    let c := dpChooseCfg s m (dpLayer s m k) idx
    dpConfigs s m (idx - packVec (m + 1) (cfgEntry s c) (ptasT s)) k ++ [c]

private lemma dpChooseCfg_lt {s m : ℕ} (hs : 1 ≤ s) (layer : List Bool) (idx : ℕ) :
    dpChooseCfg s m layer idx < (validConfigs s).length := by
  rw [dpChooseCfg]
  cases h : (List.range (validConfigs s).length).find? (dpCanTrans s m idx layer) with
  | none => simpa using validConfigs_nonempty s hs
  | some c => exact List.mem_range.mp (List.mem_of_find?_eq_some h)

private def dpCfgSeq (s m K idx : ℕ) : ℕ → ℕ × List ℕ
  | 0 => (idx, [])
  | j + 1 =>
    let st := dpCfgSeq s m K idx j
    let c := dpChooseCfg s m (dpLayer s m (K - 1 - j)) st.1
    (st.1 - packVec (m + 1) (cfgEntry s c) (ptasT s), c :: st.2)

private lemma dpCfgSeq_spec {s m K idx : ℕ} (hs : 1 ≤ s) (hidx : idx < (m + 1) ^ ptasT s) :
    ∀ j ≤ K, (dpCfgSeq s m K idx j).1 < (m + 1) ^ ptasT s ∧
      (dpCfgSeq s m K idx j).2.length = j ∧
      ∀ c ∈ (dpCfgSeq s m K idx j).2, c < (validConfigs s).length
  | 0, _ => by simp [dpCfgSeq, hidx]
  | j + 1, hj => by
    obtain ⟨h1, h2, h3⟩ := dpCfgSeq_spec (K := K) hs hidx j (by omega)
    simp only [dpCfgSeq, List.length_cons, List.mem_cons]
    refine ⟨(Nat.sub_le _ _).trans_lt h1, by omega, ?_⟩
    rintro c (rfl | hc)
    · exact dpChooseCfg_lt hs _ _
    · exact h3 c hc

private lemma dpConfigs_eq_dpCfgSeq (s m K idx : ℕ) :
    ∀ k ≤ K, dpConfigs s m (dpCfgSeq s m K idx (K - k)).1 k ++ (dpCfgSeq s m K idx (K - k)).2 =
      (dpCfgSeq s m K idx K).2
  | 0, _ => by simp [dpConfigs]
  | k + 1, hk => by
    set j := K - (k + 1)
    have hj1 : j + 1 = K - k := by omega
    have hkj : K - 1 - j = k := by omega
    have hstep : dpConfigs s m (dpCfgSeq s m K idx j).1 (k + 1) ++ (dpCfgSeq s m K idx j).2 =
        dpConfigs s m (dpCfgSeq s m K idx (j + 1)).1 k ++ (dpCfgSeq s m K idx (j + 1)).2 := by
      simp only [dpConfigs, dpCfgSeq, hkj, List.append_assoc, List.cons_append, List.nil_append]
    rw [hstep, hj1]
    exact dpConfigs_eq_dpCfgSeq s m K idx k (by omega)

end DPDefs

/-! ### Section 3: Polynomial-Time Computability of DP Tables and Witness Extraction -/

section DPPolyTime

private lemma dpCanTrans_poly (s : ℕ) (hs : 1 ≤ s) :
    ComputableInPolyTime (encodeProdList
      (encodeProdList (encodeProdList unaryUnit id) unaryUnit) unaryUnit) encodeBool
      (fun y ↦ dpCanTrans s y.1.1.1 y.1.2 y.1.1.2 y.2) := by
  let eid := (id : List Bool → List Bool)
  let encPrev := encodeProdList unaryUnit eid
  let encIdx := encodeProdList encPrev unaryUnit
  let encC := encodeProdList encIdx unaryUnit
  let encT := encodeProdList encC unaryUnit
  have hmT : ComputableInPolyTime encT unaryUnit (fun x ↦ x.1.1.1.1 + 1) :=
    padd (pfst.comp (pfst.comp (pfst.comp pfst))) (pnat 1)
  have hpowT : ComputableInPolyTime encT unaryUnit
      (fun x ↦ if x.2 < ptasT s then (x.1.1.1.1 + 1) ^ x.2 else 0) :=
    (hmT.prodMk psnd).comp (pow_lt_const_poly (ptasT s))
  have hdivmod : ComputableInPolyTime encT unaryUnit
      (fun x ↦ (x.1.1.2 / (if x.2 < ptasT s then (x.1.1.1.1 + 1) ^ x.2 else 0)) %
        (x.1.1.1.1 + 1)) :=
    pmod (pdiv (pfst.comp (pfst.comp psnd)) hpowT) hmT
  have hcfgT : ComputableInPolyTime encT unaryUnit (fun x ↦ cfgEntry s x.1.2 x.2) :=
    ((pfst.comp psnd).prodMk psnd).comp (cfgEntry_poly s hs)
  have hforall : ComputableInPolyTime encC encodeBool
      (fun y ↦ (List.range (ptasT s)).all fun t ↦
        decide (cfgEntry s y.2 t ≤ unpackAt (y.1.1.1 + 1) y.1.2 t)) := by
    refine ((pnat (ptasT s)).forall_lt (ple hcfgT hdivmod)).of_eq fun y ↦ ?_
    have hcongr : ∀ (L : List ℕ) (f g : ℕ → Bool),
        (∀ a ∈ L, f a = g a) → L.all f = L.all g := fun L f g h ↦ by
      induction L with | nil => rfl | cons a L ih =>
        simp [h a List.mem_cons_self, ih (fun b hb ↦ h b (List.mem_cons_of_mem a hb))]
    refine hcongr _ _ _ fun t ht ↦ ?_
    simp only [List.mem_range.mp ht, ↓reduceIte, unpackAt_def]
  have hpack : ComputableInPolyTime encC unaryUnit
      (fun y ↦ packVec (y.1.1.1 + 1) (cfgEntry s y.2) (ptasT s)) :=
    packVec_poly (padd (pfst.comp (pfst.comp pfst)) (pnat 1))
      (((pfst.comp psnd).prodMk psnd).comp (cfgEntry_poly s hs)) (ptasT s)
  have hget : ComputableInPolyTime encC encodeBool
      (fun y ↦ y.1.1.2.getD (y.1.2 - packVec (y.1.1.1 + 1) (cfgEntry s y.2) (ptasT s)) false) :=
    pgetD (pfst.comp (pfst.comp psnd)) (psub (pfst.comp psnd) hpack)
  exact (hforall.and hget).of_eq fun _ ↦ rfl

private lemma dpNextLayer_poly (s : ℕ) (hs : 1 ≤ s) :
    ComputableInPolyTime (encodeProdList unaryUnit id) id
      (fun q : ℕ × List Bool ↦ dpNextLayer s q.1 q.2) := by
  have hcell : ComputableInPolyTime (encodeProdList (encodeProdList unaryUnit id) unaryUnit)
      encodeBool (fun y ↦ dpCellReach s y.1.1 y.1.2 y.2) :=
    ((pnat (validConfigs s).length).exists_lt (dpCanTrans_poly s hs)).of_eq fun _ ↦ rfl
  have hpow : ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool))
      unaryUnit (fun q ↦ (q.1 + 1) ^ ptasT s) :=
    (padd pfst (pnat 1)).comp (pow_const_poly (ptasT s))
  exact (hpow.build_bool_list hcell).of_eq fun _ ↦ rfl

private lemma dpInitLayer_poly (s : ℕ) :
    ComputableInPolyTime unaryUnit id (dpInitLayer s) := by
  have heq : ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) encodeBool
      (fun p ↦ decide (p.2 = 0)) :=
    (psnd.prodMk (pnat 0)).comp computableInPolyTime_eq_unary
  exact ((padd (computableInPolyTime_id unaryUnit) (pnat 1)).comp
    (pow_const_poly (ptasT s))).build_bool_list heq

/-- Building the entire `(K + 1)`-layer DP reachability table runs in polynomial time. -/
theorem dpTables_poly (s : ℕ) (hs : 1 ≤ s) :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) id
      (fun p ↦ dpTables s p.1 p.2) := by
  let eid := (id : List Bool → List Bool)
  let encMK := encodeProdList unaryUnit unaryUnit
  let encS := encodeProdList (encodeProdList encMK unaryUnit) eid
  let init : ℕ × ℕ → List Bool := dpInitLayer s ∘ Prod.fst
  let step : ((ℕ × ℕ) × ℕ) × List Bool → List Bool := fun q ↦
    let tab := (q.1.1.1 + 1) ^ ptasT s
    q.2 ++ dpNextLayer s q.1.1.1 (sliceBits q.2 (q.1.2 * tab) tab)
  have htab : ComputableInPolyTime encS unaryUnit (fun q ↦ (q.1.1.1 + 1) ^ ptasT s) :=
    (padd (pfst.comp (pfst.comp pfst)) (pnat 1)).comp (pow_const_poly (ptasT s))
  have hslice : ComputableInPolyTime encS eid
      (fun q ↦ sliceBits q.2 (q.1.2 * (q.1.1.1 + 1) ^ ptasT s) ((q.1.1.1 + 1) ^ ptasT s)) :=
    sliceBits_poly psnd (pmul (pfst.comp psnd) htab) htab
  have hnext : ComputableInPolyTime encS eid
      (fun q ↦ dpNextLayer s q.1.1.1
        (sliceBits q.2 (q.1.2 * (q.1.1.1 + 1) ^ ptasT s) ((q.1.1.1 + 1) ^ ptasT s))) :=
    ((pfst.comp (pfst.comp pfst)).prodMk hslice).comp (dpNextLayer_poly s hs)
  have hstep : ComputableInPolyTime encS eid step := pappend psnd hnext
  have hinv : ∀ p k, iterUnary step init p k = dpTables s p.1 k := by
    intro p k; induction k with
    | zero => rw [iterUnary_zero, dpTables, iterUnary_zero]; rfl
    | succ k ih =>
      rw [iterUnary_succ, ih]; conv_rhs => rw [dpTables, iterUnary_succ]
      rfl
  have hiter := psnd.iterate_unary (pfst.comp (dpInitLayer_poly s)) hstep
    ((Polynomial.X + 1) ^ (ptasT s + 1)) fun ⟨m, K⟩ j hj ↦ by
      rw [hinv (m, K) j, dpTables_eq_flatMap, flatMap_dpLayer_length]
      simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
        length_encodeProdList, length_unaryUnit]
      have h1 : j + 1 ≤ m + K + 1 := by omega
      have h2 : (m + 1) ^ ptasT s ≤ (m + K + 1) ^ ptasT s :=
        Nat.pow_le_pow_left (by omega) _
      rw [pow_succ']
      exact Nat.mul_le_mul h1 h2
  exact hiter.of_eq fun p ↦ hinv p p.2

/-- Backtracking DP configurations `dpConfigs` is computable in polynomial time. -/
theorem dpConfigs_poly (s : ℕ) (hs : 1 ≤ s) :
    ComputableInPolyTime (encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit)
      encodeBinaryNatList
      (fun q ↦ if q.2 < (q.1.1 + 1) ^ ptasT s then dpConfigs s q.1.1 q.2 q.1.2 else []) := by
  let eid := (id : List Bool → List Bool)
  let encQ := encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit
  let encX := encodeProdList (encodeProdList (encodeProdList unaryUnit unaryUnit) eid) unaryUnit
  let encS := encodeProdList (encodeProdList encX unaryUnit) eid
  let bIdx (m : ℕ) := (m + 1) * ptasT s
  let bCfg := (encodeBinaryNat (validConfigs s).length).length + 1
  let init : (((ℕ × ℕ) × List Bool) × ℕ) → List Bool := fun x ↦ padBits (bIdx x.1.1.1) x.2
  let step : (((((ℕ × ℕ) × List Bool) × ℕ) × ℕ) × List Bool) → List Bool := fun q ↦
    let m := q.1.1.1.1.1; let K := q.1.1.1.1.2; let tbl := q.1.1.1.2; let j := q.1.2
    let tab := (m + 1) ^ ptasT s
    let cur := ptasCountLtBin tab (natOfBits (sliceBits q.2 0 (bIdx m)))
    let layer := sliceBits tbl ((K - 1 - j) * tab) tab
    let c := dpChooseCfg s m layer cur
    let newCur := cur - packVec (m + 1) (cfgEntry s c) (ptasT s)
    padBits (bIdx m) newCur ++ padBits bCfg c ++ sliceBits q.2 (bIdx m) (j * bCfg)
  have hbIdx0 : ComputableInPolyTime encX unaryUnit (fun x ↦ bIdx x.1.1.1) :=
    pmul (padd (pfst.comp (pfst.comp pfst)) (pnat 1)) (pnat (ptasT s))
  have hinit : ComputableInPolyTime encX eid init := (hbIdx0.prodMk (ptoBin psnd)).comp padBits_poly
  have hmS : ComputableInPolyTime encS unaryUnit (fun q ↦ q.1.1.1.1.1) :=
    pfst.comp (pfst.comp (pfst.comp (pfst.comp pfst)))
  have hKS : ComputableInPolyTime encS unaryUnit (fun q ↦ q.1.1.1.1.2) :=
    pfst.comp (pfst.comp (pfst.comp (pfst.comp psnd)))
  have htblS : ComputableInPolyTime encS eid (fun q ↦ q.1.1.1.2) :=
    pfst.comp (pfst.comp (pfst.comp psnd))
  have hbIdxS : ComputableInPolyTime encS unaryUnit (fun q ↦ bIdx q.1.1.1.1.1) :=
    pmul (padd hmS (pnat 1)) (pnat (ptasT s))
  have htabS : ComputableInPolyTime encS unaryUnit (fun q ↦ (q.1.1.1.1.1 + 1) ^ ptasT s) :=
    (padd hmS (pnat 1)).comp (pow_const_poly (ptasT s))
  have hcurS : ComputableInPolyTime encS unaryUnit
      (fun q ↦ ptasCountLtBin ((q.1.1.1.1.1 + 1) ^ ptasT s)
        (natOfBits (sliceBits q.2 0 (bIdx q.1.1.1.1.1)))) :=
    ptasCountLtBin_poly htabS ((sliceBits_poly psnd (pnat 0) hbIdxS).comp natOfBitsPoly)
  have hlayerS : ComputableInPolyTime encS eid
      (fun q ↦ sliceBits q.1.1.1.2 ((q.1.1.1.1.2 - 1 - q.1.2) * (q.1.1.1.1.1 + 1) ^ ptasT s)
        ((q.1.1.1.1.1 + 1) ^ ptasT s)) :=
    sliceBits_poly htblS (pmul (psub (psub hKS (pnat 1)) (pfst.comp psnd)) htabS) htabS
  have hcS : ComputableInPolyTime encS unaryUnit
      (fun q ↦ dpChooseCfg s q.1.1.1.1.1
        (sliceBits q.1.1.1.2 ((q.1.1.1.1.2 - 1 - q.1.2) * (q.1.1.1.1.1 + 1) ^ ptasT s)
          ((q.1.1.1.1.1 + 1) ^ ptasT s))
        (ptasCountLtBin ((q.1.1.1.1.1 + 1) ^ ptasT s)
          (natOfBits (sliceBits q.2 0 (bIdx q.1.1.1.1.1))))) :=
    ((hmS.prodMk hlayerS).prodMk hcurS).comp
      (find?_range_const_poly (validConfigs s).length (dpCanTrans_poly s hs))
  have hpackS : ComputableInPolyTime encS unaryUnit
      (fun q ↦ packVec (q.1.1.1.1.1 + 1)
        (cfgEntry s (dpChooseCfg s q.1.1.1.1.1
          (sliceBits q.1.1.1.2 ((q.1.1.1.1.2 - 1 - q.1.2) * (q.1.1.1.1.1 + 1) ^ ptasT s)
            ((q.1.1.1.1.1 + 1) ^ ptasT s))
          (ptasCountLtBin ((q.1.1.1.1.1 + 1) ^ ptasT s)
            (natOfBits (sliceBits q.2 0 (bIdx q.1.1.1.1.1)))))) (ptasT s)) :=
    packVec_poly (padd hmS (pnat 1))
      (((pfst.comp hcS).prodMk psnd).comp (cfgEntry_poly s hs)) (ptasT s)
  have hstep : ComputableInPolyTime encS eid step :=
    pappend (pappend ((hbIdxS.prodMk (ptoBin (psub hcurS hpackS))).comp padBits_poly)
      (((pnat bCfg).prodMk (ptoBin hcS)).comp padBits_poly))
      (sliceBits_poly psnd hbIdxS (pmul (pfst.comp psnd) (pnat bCfg)))
  have hlen : ∀ x j, (iterUnary step init x j).length = bIdx x.1.1.1 + j * bCfg := fun x j ↦ by
    cases j with | zero => simp [init] | succ j =>
      rw [iterUnary_succ]; dsimp only [step]
      simp only [List.length_append, padBits_length, sliceBits_length]; rw [Nat.succ_mul]; omega
  have hiter : ComputableInPolyTime encX eid (fun x ↦ iterUnary step init x x.1.1.2) :=
    (pfst.comp (pfst.comp psnd)).iterate_unary hinit hstep
      ((Polynomial.X + 1) * Polynomial.C (ptasT s + bCfg)) fun x j hj ↦ by
        dsimp only [Function.comp_apply] at hj
        rw [hlen x j]
        simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_one, Polynomial.eval_C]
        have hm_le : x.1.1.1 ≤ (encX x).length := by
          simp only [encX, length_encodeProdList, length_unaryUnit]; omega
        have hK_le : x.1.1.2 ≤ (encX x).length := by
          simp only [encX, length_encodeProdList, length_unaryUnit]; omega
        have h1 : bIdx x.1.1.1 ≤ ((encX x).length + 1) * ptasT s :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : j * bCfg ≤ ((encX x).length + 1) * bCfg :=
          Nat.mul_le_mul_right _ (hj.trans (hK_le.trans (Nat.le_succ _)))
        have h12 := Nat.add_le_add h1 h2
        rw [← Nat.mul_add] at h12
        exact h12
  have hinv : ∀ m K tbl idx, idx < (m + 1) ^ ptasT s → tbl = dpTables s m K →
      ∀ j ≤ K, iterUnary step init (((m, K), tbl), idx) j =
        padBits (bIdx m) (dpCfgSeq s m K idx j).1 ++
          padList bCfg (dpCfgSeq s m K idx j).2 := by
    intro m K tbl idx hidx htbl j; induction j with
    | zero => intro _; rw [iterUnary_zero]; simp [init, dpCfgSeq]
    | succ j ih =>
      intro hj
      obtain ⟨hcur_lt, hcs_len, _⟩ := dpCfgSeq_spec (K := K) hs hidx j (by omega)
      rw [iterUnary_succ, ih (by omega)]; dsimp only [step]
      have hcur_pow : (dpCfgSeq s m K idx j).1 < 2 ^ bIdx m := by
        have h1 : m + 1 ≤ 2 ^ (m + 1) := (nat_lt_two_pow_self (m + 1)).le
        have h2 : (m + 1) ^ ptasT s ≤ (2 ^ (m + 1)) ^ ptasT s := Nat.pow_le_pow_left h1 _
        rw [← pow_mul] at h2; exact hcur_lt.trans_le h2
      have hslice0 : sliceBits (padBits (bIdx m) (dpCfgSeq s m K idx j).1 ++
          padList bCfg (dpCfgSeq s m K idx j).2) 0 (bIdx m) =
          padBits (bIdx m) (dpCfgSeq s m K idx j).1 :=
        sliceBits_append_left _ _ _ (padBits_length _ _)
      have hcur_eq : ptasCountLtBin ((m + 1) ^ ptasT s)
          (natOfBits (sliceBits (padBits (bIdx m) (dpCfgSeq s m K idx j).1 ++
            padList bCfg (dpCfgSeq s m K idx j).2) 0 (bIdx m))) =
          (dpCfgSeq s m K idx j).1 := by
        rw [hslice0, natOfBits_padBits_eq hcur_pow, ptasCountLtBin_eq_min,
          min_eq_left hcur_lt.le]
      have hlay : sliceBits tbl ((K - 1 - j) * (m + 1) ^ ptasT s) ((m + 1) ^ ptasT s) =
          dpLayer s m (K - 1 - j) := by
        rw [htbl]; exact sliceBits_dpTables s m K (K - 1 - j) (by omega)
      have hrest : sliceBits (padBits (bIdx m) (dpCfgSeq s m K idx j).1 ++
          padList bCfg (dpCfgSeq s m K idx j).2) (bIdx m) (j * bCfg) =
          padList bCfg (dpCfgSeq s m K idx j).2 :=
        sliceBits_append_right _ _ _ _ (padBits_length _ _)
          (by rw [padList_length, hcs_len])
      rw [hcur_eq, hlay, hrest]
      simp only [dpCfgSeq, padList_cons, List.append_assoc]
  have hdec : ComputableInPolyTime encX encodeBinaryNatList
      (fun x ↦ (List.range x.1.1.2).map fun i ↦
        natOfBits (sliceBits (iterUnary step init x x.1.1.2) (bIdx x.1.1.1 + i * bCfg) bCfg)) :=
    (pfst.comp (pfst.comp psnd)).build_binaryNatList
      ((sliceBits_poly (pfst.comp hiter)
        (padd (pfst.comp hbIdx0) (pmul psnd (pnat bCfg))) (pnat bCfg)).comp natOfBitsPoly)
  have hwith : ComputableInPolyTime encQ encodeBinaryNatList
      (fun q ↦ (List.range q.1.2).map fun i ↦
        natOfBits (sliceBits (iterUnary step init ((q.1, dpTables s q.1.1 q.1.2), q.2) q.1.2)
          (bIdx q.1.1 + i * bCfg) bCfg)) :=
    (((pfst.prodMk (pfst.comp (dpTables_poly s hs))).prodMk psnd).comp hdec).of_eq fun _ ↦ rfl
  have htabQ : ComputableInPolyTime encQ unaryUnit (fun q ↦ (q.1.1 + 1) ^ ptasT s) :=
    (padd (pfst.comp pfst) (pnat 1)).comp (pow_const_poly (ptasT s))
  refine (ComputableInPolyTime.ite (plt psnd htabQ) hwith (pconst [])).of_eq fun ⟨⟨m, K⟩, idx⟩ ↦ ?_
  dsimp only
  by_cases hlt : idx < (m + 1) ^ ptasT s
  · simp only [hlt, decide_true, ↓reduceIte]
    rw [hinv m K (dpTables s m K) idx hlt rfl K le_rfl]
    obtain ⟨_, hcs_len, hcs_lt⟩ := dpCfgSeq_spec (K := K) hs hlt K le_rfl
    set cs := (dpCfgSeq s m K idx K).2
    have hmap : (List.range K).map (fun i ↦
        natOfBits (sliceBits (padBits (bIdx m) (dpCfgSeq s m K idx K).1 ++ padList bCfg cs)
          (bIdx m + i * bCfg) bCfg)) = cs := by
      refine List.ext_getElem (by simp [hcs_len]) fun i hi _ ↦ ?_
      simp only [List.length_map, List.length_range] at hi
      have hi_cs : i < cs.length := by rw [hcs_len]; exact hi
      have hci_lt : cs.getD i 0 < 2 ^ bCfg := by
        have hget : cs.getD i 0 = cs[i] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_cs, Option.getD_some]
        rw [hget]
        have hpow : (validConfigs s).length <
            2 ^ (encodeBinaryNat (validConfigs s).length).length := by
          simpa using natOfBits_lt_two_pow (encodeBinaryNat (validConfigs s).length)
        exact (hcs_lt cs[i] (List.getElem_mem hi_cs)).trans
          (hpow.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      simp only [List.getElem_map, List.getElem_range]
      rw [sliceBits_append_right_gen _ _ _ _ (by rw [padBits_length]; omega), padBits_length,
        show bIdx m + i * bCfg - bIdx m = i * bCfg by omega, sliceBits_padList bCfg cs i hi_cs,
        natOfBits_padBits_eq hci_lt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_cs,
        Option.getD_some]
    rw [hmap]; dsimp only [cs]
    rw [← dpConfigs_eq_dpCfgSeq s m K idx K le_rfl, Nat.sub_self]; simp [dpCfgSeq]
  · simp [hlt]

end DPPolyTime

/-! ### Section 4: Correctness of `dpLayer` and `dpConfigs` -/

section DPCorrectness

/-- Layer `k` of the DP table marks `packVec (m + 1) vec (ptasT s)` reachable iff `vec` is the
sum of `k` valid configurations. -/
theorem dpLayer_iff (s m : ℕ) : ∀ k (vec : ℕ → ℕ),
    (∀ t < ptasT s, vec t ≤ m) →
    ((dpLayer s m k).getD (packVec (m + 1) vec (ptasT s)) false = true ↔
      ∃ cs : List ℕ, cs.length = k ∧ (∀ c ∈ cs, c < (validConfigs s).length) ∧
        ∀ t < ptasT s, (∑ j ∈ Finset.range k, cfgEntry s (cs.getD j 0) t) = vec t) := by
  intro k; induction k with
  | zero =>
    intro vec hvec
    have hidx := packVec_lt (by omega : 1 ≤ m + 1) vec (ptasT s) fun t ht ↦
      Nat.lt_succ_of_le (hvec t ht)
    rw [dpLayer, dpInitLayer, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [hidx] : _ < _), Option.getD_some,
      List.getElem_map, List.getElem_range, decide_eq_true_eq,
      packVec_eq_zero_iff (by omega : 1 ≤ m + 1) vec (ptasT s)
        fun t ht ↦ Nat.lt_succ_of_le (hvec t ht)]
    constructor
    · intro h0; exact ⟨[], rfl, by simp, fun t ht ↦ by simp [h0 t ht]⟩
    · rintro ⟨cs, _, _, hsum⟩ t ht; simpa using (hsum t ht).symm
  | succ k ih =>
    intro vec hvec
    set idx := packVec (m + 1) vec (ptasT s)
    have hidx : idx < (m + 1) ^ ptasT s :=
      packVec_lt (by omega : 1 ≤ m + 1) vec (ptasT s) fun t ht ↦ Nat.lt_succ_of_le (hvec t ht)
    have hget : (dpLayer s m (k + 1)).getD idx false = dpCellReach s m (dpLayer s m k) idx := by
      rw [dpLayer, dpNextLayer, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [hidx] : _ < _), Option.getD_some,
        List.getElem_map, List.getElem_range]
    rw [hget, dpCellReach, List.any_eq_true]
    have hcan : ∀ c, dpCanTrans s m idx (dpLayer s m k) c = true ↔
        (∀ t < ptasT s, cfgEntry s c t ≤ vec t) ∧
          (dpLayer s m k).getD (packVec (m + 1) (fun t ↦ vec t - cfgEntry s c t) (ptasT s))
            false = true := fun c ↦ by
      simp only [dpCanTrans, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨hle, hprev⟩
        have hle' : ∀ t < ptasT s, cfgEntry s c t ≤ vec t := fun t ht ↦ by
          have := hle t ht
          rwa [unpackAt_packVec (by omega : 1 ≤ m + 1) vec (ptasT s)
            (fun t' ht' ↦ Nat.lt_succ_of_le (hvec t' ht')) t ht] at this
        have hsub := (packVec_sub (base := m + 1) (cfgEntry s c) vec (ptasT s) hle').2
        dsimp only [idx] at hprev
        exact ⟨hle', by rwa [← hsub] at hprev⟩
      · rintro ⟨hle, hprev⟩
        have hsub := (packVec_sub (base := m + 1) (cfgEntry s c) vec (ptasT s) hle).2
        refine ⟨fun t ht ↦ ?_, ?_⟩
        · rw [unpackAt_packVec (by omega : 1 ≤ m + 1) vec (ptasT s)
            (fun t' ht' ↦ Nat.lt_succ_of_le (hvec t' ht')) t ht]
          exact hle t ht
        · dsimp only [idx]; rwa [← hsub]
    constructor
    · rintro ⟨c, hc_mem, htrans⟩
      rw [List.mem_range] at hc_mem
      obtain ⟨hle, hprev⟩ := (hcan c).mp htrans
      obtain ⟨cs', hlen', hcs', hsum'⟩ :=
        (ih (fun t ↦ vec t - cfgEntry s c t) fun t ht ↦ by have := hvec t ht; omega).mp hprev
      refine ⟨cs' ++ [c], by simp [hlen'], ?_, fun t ht ↦ ?_⟩
      · intro c' hc'; rcases List.mem_append.mp hc' with hc' | hc'
        · exact hcs' c' hc'
        · simp only [List.mem_singleton] at hc'; subst hc'; exact hc_mem
      · rw [Finset.sum_range_succ]
        have hsum_eq : ∑ j ∈ Finset.range k, cfgEntry s ((cs' ++ [c]).getD j 0) t =
            ∑ j ∈ Finset.range k, cfgEntry s (cs'.getD j 0) t := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by rw [hlen']; exact Finset.mem_range.mp hj)]
        have hlast : (cs' ++ [c]).getD k 0 = c := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen',
            Nat.sub_self]; rfl
        rw [hsum_eq, hlast, hsum' t ht]; have := hle t ht; omega
    · rintro ⟨cs, hlen, hcs, hsum⟩
      have hkl : k < cs.length := by omega
      let c := cs.getD k 0
      have hc_eq : c = cs[k] := by
        dsimp only [c]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl, Option.getD_some]
      have hc_lt : c < (validConfigs s).length := by
        rw [hc_eq]; exact hcs cs[k] (List.getElem_mem hkl)
      have hle : ∀ t < ptasT s, cfgEntry s c t ≤ vec t := fun t ht ↦ by
        have hsum_t := hsum t ht
        rw [Finset.sum_range_succ] at hsum_t
        change (∑ x ∈ Finset.range k, cfgEntry s (cs.getD x 0) t) + cfgEntry s c t = vec t at hsum_t
        omega
      have hprev_sum : ∀ t < ptasT s,
          ∑ j ∈ Finset.range k, cfgEntry s ((cs.take k).getD j 0) t = vec t - cfgEntry s c t := by
        intro t ht
        have htake_eq : ∑ j ∈ Finset.range k, cfgEntry s ((cs.take k).getD j 0) t =
            ∑ j ∈ Finset.range k, cfgEntry s (cs.getD j 0) t := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjk := Finset.mem_range.mp hj
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_take_of_lt hjk]
        have hsum_t := hsum t ht
        rw [Finset.sum_range_succ] at hsum_t
        change (∑ x ∈ Finset.range k, cfgEntry s (cs.getD x 0) t) + cfgEntry s c t = vec t at hsum_t
        rw [htake_eq]; omega
      have hprev := (ih (fun t ↦ vec t - cfgEntry s c t) fun t ht ↦ by
        have := hvec t ht; omega).mpr ⟨cs.take k, by simp [hlen],
          fun c' hc' ↦ hcs c' (List.mem_of_mem_take hc'), hprev_sum⟩
      exact ⟨c, List.mem_range.mpr hc_lt, (hcan c).mpr ⟨hle, hprev⟩⟩

/-- When `dpLayer s m k` marks `packVec (m + 1) vec (ptasT s)` true, `dpConfigs` recovers `k`
valid configurations summing to `vec`. -/
theorem dpConfigs_spec (s m : ℕ) : ∀ k (vec : ℕ → ℕ),
    (∀ t < ptasT s, vec t ≤ m) →
    (dpLayer s m k).getD (packVec (m + 1) vec (ptasT s)) false = true →
    let cs := dpConfigs s m (packVec (m + 1) vec (ptasT s)) k
    cs.length = k ∧ (∀ c ∈ cs, c < (validConfigs s).length) ∧
      ∀ t < ptasT s, (∑ j ∈ Finset.range k, cfgEntry s (cs.getD j 0) t) = vec t := by
  intro k; induction k with
  | zero =>
    intro vec hvec hdp
    have h0 := (dpLayer_iff s m 0 vec hvec).mp hdp
    obtain ⟨_, _, _, hsum⟩ := h0
    refine ⟨rfl, by simp [dpConfigs], fun t ht ↦ ?_⟩
    simpa [dpConfigs] using hsum t ht
  | succ k ih =>
    intro vec hvec hdp
    set idx := packVec (m + 1) vec (ptasT s)
    have hidx : idx < (m + 1) ^ ptasT s :=
      packVec_lt (by omega : 1 ≤ m + 1) vec (ptasT s) fun t ht ↦ Nat.lt_succ_of_le (hvec t ht)
    have hcell : dpCellReach s m (dpLayer s m k) idx = true := by
      rw [dpLayer, dpNextLayer, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [hidx] : _ < _), Option.getD_some,
        List.getElem_map, List.getElem_range] at hdp
      exact hdp
    obtain ⟨c₀, hc₀_mem, hc₀⟩ := List.any_eq_true.mp hcell
    have hfind : ∃ c, (List.range (validConfigs s).length).find?
        (dpCanTrans s m idx (dpLayer s m k)) = some c := by
      cases hf : (List.range (validConfigs s).length).find?
          (dpCanTrans s m idx (dpLayer s m k)) with
      | none =>
        have hbad := List.find?_eq_none.mp hf c₀ hc₀_mem
        simp [hc₀] at hbad
      | some c => exact ⟨c, rfl⟩
    obtain ⟨c, hc_find⟩ := hfind
    have hc_eq : dpChooseCfg s m (dpLayer s m k) idx = c := by simp [dpChooseCfg, hc_find]
    have hc_lt : c < (validConfigs s).length :=
      List.mem_range.mp (List.mem_of_find?_eq_some hc_find)
    have htrans : dpCanTrans s m idx (dpLayer s m k) c = true :=
      List.find?_some (p := dpCanTrans s m idx (dpLayer s m k)) hc_find
    simp only [dpCanTrans, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      decide_eq_true_eq] at htrans
    have hle : ∀ t < ptasT s, cfgEntry s c t ≤ vec t := fun t ht ↦ by
      have := htrans.1 t ht
      rwa [unpackAt_packVec (by omega : 1 ≤ m + 1) vec (ptasT s)
        (fun t' ht' ↦ Nat.lt_succ_of_le (hvec t' ht')) t ht] at this
    have hsub := (packVec_sub (base := m + 1) (cfgEntry s c) vec (ptasT s) hle).2
    have hprev : (dpLayer s m k).getD
        (packVec (m + 1) (fun t ↦ vec t - cfgEntry s c t) (ptasT s)) false = true := by
      dsimp only [idx] at htrans
      rw [hsub]; exact htrans.2
    obtain ⟨hlen', hcs', hsum'⟩ := ih (fun t ↦ vec t - cfgEntry s c t)
      (fun t ht ↦ by have := hvec t ht; omega) hprev
    dsimp only [dpConfigs]; rw [hc_eq]
    have hidx_sub : idx - packVec (m + 1) (cfgEntry s c) (ptasT s) =
        packVec (m + 1) (fun t ↦ vec t - cfgEntry s c t) (ptasT s) := by
      dsimp only [idx]; exact hsub.symm
    rw [hidx_sub]
    refine ⟨by simp [hlen'], ?_, fun t ht ↦ ?_⟩
    · intro c' hc'; rcases List.mem_append.mp hc' with hc' | hc'
      · exact hcs' c' hc'
      · simp only [List.mem_singleton] at hc'; subst hc'; exact hc_lt
    · rw [Finset.sum_range_succ]
      set rest := dpConfigs s m (packVec (m + 1) (fun t ↦ vec t - cfgEntry s c t) (ptasT s)) k
      have hsum_eq : ∑ j ∈ Finset.range k, cfgEntry s ((rest ++ [c]).getD j 0) t =
          ∑ j ∈ Finset.range k, cfgEntry s (rest.getD j 0) t := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by rw [hlen']; exact Finset.mem_range.mp hj)]
      have hlast : (rest ++ [c]).getD k 0 = c := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen',
          Nat.sub_self]; rfl
      rw [hsum_eq, hlast, hsum' t ht]; have := hle t ht; omega

end DPCorrectness

end Papers.arxiv_2609_21523
