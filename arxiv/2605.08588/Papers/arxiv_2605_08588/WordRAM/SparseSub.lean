module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyan Akmal, Nick Fischer, "Node-Weighted
   Triangles: Faster and Simpler", arXiv:2605.08588, https://arxiv.org/abs/2605.08588. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_08588.Extensions
public import Papers.arxiv_2605_08588.WordRAM.ExactNWT

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM Sparse Graph Encoding and Preprocessing (`SparseSub`)

Defines the Compressed Sparse Row (CSR) Word-RAM graph encoding `encodeSparseNWT` and the
preprocessing / matrix-construction phases of the Section 4 sparse-graph algorithm
(`main.tex:534-539`, [AYZ1997], [CL2009]):

1. **`encodeSparseNWT n Δ G wt`**: encodes `n`, `m`, `Δ`, signed vertex weights, vertex degrees,
   CSR offsets, and adjacency lists in `3 + 3 * n + 2 * m` words.
2. **`SparseNWT.parseAndShift`**: parses the CSR header and shifts signed `ℤ` weights via
   `ShiftWeights.code` in `O(n)` instructions.
3. **`SparseNWT.buildPartition`**: partitions vertices into low-degree (`deg ≤ Δ`) and
   high-degree (`deg > Δ`, count `h ≤ 2m/Δ`), clearing `mark[0..n)` and extracting `wtH[0..h)`.
4. **`SparseNWT.buildAdjH`**: constructs the `h × h` induced adjacency matrix `adjH` on high-degree
   vertices in `O(n + m + h^2)` instructions (using the counting-loop helper `loop_count_sum`).
-/

public section

namespace Papers.arxiv_2605_08588

open Cslib.WordRAM

/-! ### 1. Compressed Sparse Row (CSR) Word-RAM Encoding -/

/-- Exact degree of `v` in `G : SimpleGraph (Fin n)`. -/
@[expose] noncomputable def csrDeg {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  let _ := Classical.decRel G.Adj
  (Finset.univ.filter fun u : Fin n => G.Adj v u).card

/-- CSR starting offset of `v`'s neighbor list: `∑ u < v, csrDeg G u`. -/
@[expose] noncomputable def csrOff {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  ∑ u ∈ Finset.univ.filter (· < v), csrDeg G u

/-- Ordered list of neighbor indices of `v` in `G`. -/
@[expose] noncomputable def csrNbrs {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : List ℕ :=
  let _ := Classical.decRel G.Adj
  (List.finRange n).filterMap fun u => if G.Adj v u then some u.val else none

theorem csrDeg_eq_degree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    csrDeg G v = G.degree v := by
  classical
  unfold csrDeg
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine congrArg Finset.card (Finset.ext fun u => ?_)
  simp [SimpleGraph.mem_neighborFinset]

theorem csrNbrs_nodup {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : (csrNbrs G v).Nodup := by
  classical
  unfold csrNbrs
  refine (List.nodup_finRange n).filterMap ?_
  intro a b x ha hb
  split_ifs at ha hb <;> simp_all [Fin.ext_iff]

theorem mem_csrNbrs {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (x : ℕ) :
    x ∈ csrNbrs G v ↔ ∃ u : Fin n, u.val = x ∧ G.Adj v u := by
  classical
  unfold csrNbrs
  simp only [List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨u, hu⟩
    split_ifs at hu with hadj
    exact ⟨u, Option.some.inj hu, hadj⟩
  · rintro ⟨u, rfl, hadj⟩
    exact ⟨u, by simp [hadj]⟩

private theorem filterMap_length_eq {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    ((List.finRange n).filterMap fun u => if p u then some u.val else none).length =
      (Finset.univ.filter p).card := by
  have himg : ((List.finRange n).filterMap fun u => if p u then some u.val else none) =
      ((List.finRange n).filter (fun u => decide (p u))).map Fin.val := by
    induction List.finRange n with
    | nil => simp
    | cons a l ih =>
      simp only [List.filterMap_cons, List.filter_cons]
      by_cases h : p a <;> simp [h, ih]
  rw [himg, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1; ext u; simp

theorem csrNbrs_length {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    (csrNbrs G v).length = csrDeg G v := by
  classical
  unfold csrNbrs csrDeg
  exact filterMap_length_eq _

theorem sum_csrDeg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (∑ v : Fin n, csrDeg G v) = 2 * G.edgeFinset.card := by
  have h := SimpleGraph.sum_degrees_eq_twice_card_edges G
  simpa only [csrDeg_eq_degree] using h

theorem csrOff_add_deg_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    csrOff G v + csrDeg G v ≤ 2 * G.edgeFinset.card := by
  have hv : v ∉ Finset.univ.filter (· < v) := by simp
  have hsub : insert v (Finset.univ.filter (· < v)) ⊆ Finset.univ := Finset.subset_univ _
  have hsum : csrDeg G v + csrOff G v =
      ∑ u ∈ insert v (Finset.univ.filter (· < v)), csrDeg G u :=
    (Finset.sum_insert hv).symm
  have hle : ∑ u ∈ insert v (Finset.univ.filter (· < v)), csrDeg G u ≤ ∑ u : Fin n, csrDeg G u :=
    Finset.sum_le_sum_of_subset hsub
  rw [sum_csrDeg] at hle
  omega

/-- Flat CSR Word-RAM input encoding of `(n, m, Δ, wt, deg, off, nbrs)` in `3 + 3*n + 2*m`
words. -/
@[expose] noncomputable def encodeSparseNWT (n Δ : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (wt : Fin n → ℤ) : List ℕ :=
  [n, G.edgeFinset.card, Δ] ++
    (List.finRange n).map (fun v => Signed.encode (wt v)) ++
    (List.finRange n).map (csrDeg G) ++
    (List.finRange n).map (csrOff G) ++
    (List.finRange n).flatMap (csrNbrs G)

private theorem flatMap_csrNbrs_length {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ((List.finRange n).flatMap (csrNbrs G)).length = 2 * G.edgeFinset.card := by
  rw [List.length_flatMap]
  have heq : (List.finRange n).map (fun a => (csrNbrs G a).length) =
      (List.finRange n).map (csrDeg G) :=
    List.map_congr_left fun v _ => csrNbrs_length G v
  have hsum : ((List.finRange n).map (csrDeg G)).sum = ∑ v : Fin n, csrDeg G v := by
    rw [← List.ofFn_eq_map, List.sum_ofFn]
  rw [heq, hsum, sum_csrDeg G]

theorem encodeSparseNWT_length (n Δ : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (wt : Fin n → ℤ) :
    (encodeSparseNWT n Δ G wt).length = 3 + 3 * n + 2 * G.edgeFinset.card := by
  unfold encodeSparseNWT
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
    List.length_finRange, flatMap_csrNbrs_length]
  omega

private theorem sum_take_csrDeg_aux {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ k ≤ n, (((List.finRange n).take k).map fun u => (csrNbrs G u).length).sum =
      ∑ u ∈ Finset.univ.filter (fun u : Fin n => u.val < k), csrDeg G u
  | 0, _ => by simp
  | k + 1, hk => by
    rw [List.take_succ_eq_append_getElem (by simp; omega), List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      List.getElem_finRange, Fin.cast_mk, csrNbrs_length, sum_take_csrDeg_aux G k (by omega)]
    let vk : Fin n := ⟨k, by omega⟩
    have hvnot : vk ∉ Finset.univ.filter (fun u : Fin n => u.val < k) := by simp [vk]
    have hfilt : Finset.univ.filter (fun u : Fin n => u.val < k + 1) =
        insert vk (Finset.univ.filter (fun u : Fin n => u.val < k)) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, vk]
      omega
    rw [hfilt, Finset.sum_insert hvnot, add_comm]

private theorem sum_take_csrDeg {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    (((List.finRange n).take v.val).map fun u => (csrNbrs G u).length).sum = csrOff G v := by
  rw [sum_take_csrDeg_aux G v.val (le_of_lt v.isLt)]
  rfl

private theorem getElem_flatMap_csrNbrs {n : ℕ} (G : SimpleGraph (Fin n))
    (v : Fin n) (k : ℕ) (hk : k < csrDeg G v) :
    ((List.finRange n).flatMap (csrNbrs G))[csrOff G v + k]? =
      some ((csrNbrs G v)[k]'(by rw [csrNbrs_length]; exact hk)) := by
  have hsplit : List.finRange n =
      (List.finRange n).take v.val ++ v :: (List.finRange n).drop (v.val + 1) := by
    have htd := List.take_append_drop v.val (List.finRange n)
    rw [List.drop_eq_getElem_cons (by simp [v.isLt]), List.getElem_finRange] at htd
    exact htd.symm
  conv_lhs => rw [hsplit, List.flatMap_append, List.flatMap_cons]
  have hlen : (((List.finRange n).take v.val).flatMap (csrNbrs G)).length = csrOff G v := by
    rw [List.length_flatMap, sum_take_csrDeg G v]
  rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by rw [csrNbrs_length]; exact hk)]
  exact List.getElem?_eq_getElem (by rw [csrNbrs_length]; exact hk)

/-- Exact initial memory specification of `Data.init (encodeSparseNWT n Δ G wt)`. -/
theorem init_encodeSparseNWT {r : ℕ} (n Δ : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (wt : Fin n → ℤ) :
    let d : Data r := Data.init (encodeSparseNWT n Δ G wt)
    let m := G.edgeFinset.card
    d.mem 0 = 3 + 3 * n + 2 * m ∧
    d.mem 1 = n ∧
    d.mem 2 = m ∧
    d.mem 3 = Δ ∧
    (∀ v : Fin n, d.mem (4 + v.val) = Signed.encode (wt v)) ∧
    (∀ v : Fin n, d.mem (4 + n + v.val) = csrDeg G v) ∧
    (∀ v : Fin n, d.mem (4 + 2 * n + v.val) = csrOff G v) ∧
    (∀ v : Fin n, ∀ k (hk : k < csrDeg G v),
      d.mem (4 + 3 * n + csrOff G v + k) =
        (csrNbrs G v)[k]'(by rw [csrNbrs_length]; exact hk)) := by
  intro d m
  have hl := encodeSparseNWT_length n Δ G wt
  have hd : ∀ i, d.mem i =
      if h : i = 0 then (encodeSparseNWT n Δ G wt).length
      else (encodeSparseNWT n Δ G wt).getD (i - 1) 0 := by
    intro i; simp [d, Data.init]
  have hget : ∀ (j : ℕ) (hj : j < (encodeSparseNWT n Δ G wt).length),
      d.mem (j + 1) = (encodeSparseNWT n Δ G wt)[j] := by
    intro j hj; simp [hd, hj]
  refine ⟨by simp [hd, hl, m], by simpa [encodeSparseNWT] using hget 0 (by omega),
    by simpa [encodeSparseNWT, m] using hget 1 (by omega),
    by simpa [encodeSparseNWT] using hget 2 (by omega), ?_, ?_, ?_, ?_⟩
  · intro v
    have h1 := hget (3 + v.val) (by omega)
    rw [show 3 + v.val + 1 = 4 + v.val by omega] at h1
    rw [h1]
    have hget? : (encodeSparseNWT n Δ G wt)[3 + v.val]? = some (Signed.encode (wt v)) := by
      unfold encodeSparseNWT
      simp only [List.append_assoc]
      rw [show 3 + v.val = ([n, G.edgeFinset.card, Δ] : List ℕ).length + v.val by simp,
        List.getElem?_append_right (by simp), Nat.add_sub_cancel_left,
        List.getElem?_append_left (by simp [v.isLt])]
      simp [v.isLt]
    exact Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hget?)
  · intro v
    have h1 := hget (3 + n + v.val) (by omega)
    rw [show 3 + n + v.val + 1 = 4 + n + v.val by omega] at h1
    rw [h1]
    have hget? : (encodeSparseNWT n Δ G wt)[3 + n + v.val]? = some (csrDeg G v) := by
      unfold encodeSparseNWT
      simp only [List.append_assoc]
      rw [show 3 + n + v.val = ([n, G.edgeFinset.card, Δ] : List ℕ).length + (n + v.val) by
          simp; omega,
        List.getElem?_append_right (by simp), Nat.add_sub_cancel_left,
        List.getElem?_append_right (by simp)]
      simp only [List.length_map, List.length_finRange, Nat.add_sub_cancel_left]
      rw [List.getElem?_append_left (by simp [v.isLt])]
      simp [v.isLt]
    exact Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hget?)
  · intro v
    have h1 := hget (3 + 2 * n + v.val) (by omega)
    rw [show 3 + 2 * n + v.val + 1 = 4 + 2 * n + v.val by omega] at h1
    rw [h1]
    have hget? : (encodeSparseNWT n Δ G wt)[3 + 2 * n + v.val]? = some (csrOff G v) := by
      unfold encodeSparseNWT
      simp only [List.append_assoc]
      rw [show 3 + 2 * n + v.val =
          ([n, G.edgeFinset.card, Δ] : List ℕ).length + (2 * n + v.val) by simp; omega,
        List.getElem?_append_right (by simp), Nat.add_sub_cancel_left,
        List.getElem?_append_right (by simp; omega)]
      simp only [List.length_map, List.length_finRange]
      rw [show 2 * n + v.val - n = n + v.val by omega,
        List.getElem?_append_right (by simp)]
      simp only [List.length_map, List.length_finRange, Nat.add_sub_cancel_left]
      rw [List.getElem?_append_left (by simp [v.isLt])]
      simp [v.isLt]
    exact Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hget?)
  · intro v k hk
    have hle := csrOff_add_deg_le G v
    have h1 := hget (3 + 3 * n + csrOff G v + k) (by omega)
    rw [show 3 + 3 * n + csrOff G v + k + 1 = 4 + 3 * n + csrOff G v + k by omega] at h1
    rw [h1]
    have hget? : (encodeSparseNWT n Δ G wt)[3 + 3 * n + csrOff G v + k]? =
        some ((csrNbrs G v)[k]'(by rw [csrNbrs_length]; exact hk)) := by
      unfold encodeSparseNWT
      simp only [List.append_assoc]
      rw [show 3 + 3 * n + csrOff G v + k =
          ([n, G.edgeFinset.card, Δ] : List ℕ).length + (3 * n + csrOff G v + k) by simp; omega,
        List.getElem?_append_right (by simp), Nat.add_sub_cancel_left]
      rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_map, List.length_finRange]
      rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_map, List.length_finRange]
      rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_map, List.length_finRange]
      convert getElem_flatMap_csrNbrs G v k hk using 2
      omega
    exact Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hget?)

/-! ### 2. Register Layout and Preprocessing Code (`SparseNWT`) -/

namespace SparseNWT

/-- Number of caller registers (`0..35`). -/
abbrev callerRegs : ℕ := 36

/-- Total register count `callerRegs + UnsignedNWT.totalRegs (r + 16)`. -/
abbrev totalRegs (r : ℕ) : ℕ := callerRegs + UnsignedNWT.totalRegs (r + 16)

theorem callerRegs_eq : callerRegs = 36 := rfl

theorem totalRegs_eq (r : ℕ) : totalRegs r = callerRegs + UnsignedNWT.totalRegs (r + 16) := rfl

/-- Reg `0`. -/ abbrev rN {r : ℕ} : Fin (totalRegs r) := ⟨0, by unfold totalRegs callerRegs; omega⟩
/-- Reg `1`. -/ abbrev rM {r : ℕ} : Fin (totalRegs r) := ⟨1, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rDelta {r : ℕ} : Fin (totalRegs r) := ⟨2, by unfold totalRegs callerRegs; omega⟩
/-- Reg `3`. -/
abbrev rEnc {r : ℕ} : Fin (totalRegs r) := ⟨3, by unfold totalRegs callerRegs; omega⟩
/-- Reg `4`. -/
abbrev rDeg {r : ℕ} : Fin (totalRegs r) := ⟨4, by unfold totalRegs callerRegs; omega⟩
/-- Reg `5`. -/
abbrev rOff {r : ℕ} : Fin (totalRegs r) := ⟨5, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rNbrs {r : ℕ} : Fin (totalRegs r) := ⟨6, by unfold totalRegs callerRegs; omega⟩
/-- Reg `7`. -/ abbrev rWt {r : ℕ} : Fin (totalRegs r) := ⟨7, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rIdxH {r : ℕ} : Fin (totalRegs r) := ⟨8, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rMark {r : ℕ} : Fin (totalRegs r) := ⟨9, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rAdjH {r : ℕ} : Fin (totalRegs r) := ⟨10, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rWtH {r : ℕ} : Fin (totalRegs r) := ⟨11, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rWorkH {r : ℕ} : Fin (totalRegs r) := ⟨12, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rB {r : ℕ} : Fin (totalRegs r) := ⟨13, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rS {r : ℕ} : Fin (totalRegs r) := ⟨14, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rH {r : ℕ} : Fin (totalRegs r) := ⟨15, by unfold totalRegs callerRegs; omega⟩
/-- Output register `16`: holds `1` iff `(G, wt)` contains a zero-weight triangle. -/
abbrev rOut {r : ℕ} : Fin (totalRegs r) := ⟨16, by unfold totalRegs callerRegs; omega⟩

theorem rOut_val {r : ℕ} : (rOut (r := r)).val = 16 := rfl

/-- Reg. -/ abbrev rZero {r : ℕ} : Fin (totalRegs r) := ⟨17, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rOne {r : ℕ} : Fin (totalRegs r) := ⟨18, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rU {r : ℕ} : Fin (totalRegs r) := ⟨19, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rV {r : ℕ} : Fin (totalRegs r) := ⟨20, by unfold totalRegs callerRegs; omega⟩

theorem rV_val {r : ℕ} : (rV (r := r)).val = 20 := rfl

/-- Reg. -/ abbrev rW {r : ℕ} : Fin (totalRegs r) := ⟨21, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rI {r : ℕ} : Fin (totalRegs r) := ⟨22, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rJ {r : ℕ} : Fin (totalRegs r) := ⟨23, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rDegU {r : ℕ} : Fin (totalRegs r) := ⟨24, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rOffU {r : ℕ} : Fin (totalRegs r) := ⟨25, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rDegV {r : ℕ} : Fin (totalRegs r) := ⟨26, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rOffV {r : ℕ} : Fin (totalRegs r) := ⟨27, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rAddr {r : ℕ} : Fin (totalRegs r) := ⟨28, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rVal {r : ℕ} : Fin (totalRegs r) := ⟨29, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rTmp {r : ℕ} : Fin (totalRegs r) := ⟨30, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rHU {r : ℕ} : Fin (totalRegs r) := ⟨31, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rHW {r : ℕ} : Fin (totalRegs r) := ⟨32, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rEpoch {r : ℕ} : Fin (totalRegs r) := ⟨33, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/
abbrev rTarget {r : ℕ} : Fin (totalRegs r) := ⟨34, by unfold totalRegs callerRegs; omega⟩
/-- Reg. -/ abbrev rHH {r : ℕ} : Fin (totalRegs r) := ⟨35, by unfold totalRegs callerRegs; omega⟩

/-- Disjoint register bank for `ShiftWeights.code` (`Fin 10`). -/
abbrev swBank {r : ℕ} (k : Fin 10) : Fin (totalRegs r) :=
  ⟨callerRegs + k.val, by
    rw [totalRegs, callerRegs, UnsignedNWT.totalRegs_eq, UnsignedNWT.callerRegs_eq]
    have := k.isLt; omega⟩

/-- Disjoint register bank for `UnsignedNWT.code mm`. -/
abbrev unwtBank {r : ℕ} (k : Fin (UnsignedNWT.totalRegs (r + 16))) : Fin (totalRegs r) :=
  ⟨callerRegs + k.val, by unfold totalRegs callerRegs; have := k.isLt; omega⟩

theorem unwtBank_val {r : ℕ} (k : Fin (UnsignedNWT.totalRegs (r + 16))) :
    (unwtBank k).val = callerRegs + k.val := rfl

theorem swBank_injective {r : ℕ} : Function.Injective (swBank (r := r)) := by
  intro a b h; exact Fin.ext (by have := congrArg Fin.val h; dsimp only [swBank] at this; omega)

theorem unwtBank_injective {r : ℕ} : Function.Injective (unwtBank (r := r)) := by
  intro a b h; exact Fin.ext (by have := congrArg Fin.val h; dsimp only [unwtBank] at this; omega)

theorem caller_ne_swBank {r : ℕ} (i : Fin (totalRegs r)) (hi : i.val < callerRegs) (k : Fin 10) :
    swBank k ≠ i := by
  intro h; have := congrArg Fin.val h; dsimp only [swBank] at this; omega

theorem caller_ne_unwtBank {r : ℕ} (i : Fin (totalRegs r)) (hi : i.val < callerRegs)
    (k : Fin (UnsignedNWT.totalRegs (r + 16))) : unwtBank k ≠ i := by
  intro h; have := congrArg Fin.val h; dsimp only [unwtBank] at this; omega

/-- Parses the CSR header from `encodeSparseNWT` and computes pointer bases. -/
def parseHdr {r : ℕ} : Code .standard (totalRegs r) := ram[
  rZero ← #0;
  rOne ← #1;
  rN ← *rOne;
  rTmp ← #2;
  rM ← *rTmp;
  rTmp ← #3;
  rDelta ← *rTmp;
  rEnc ← #4;
  rDeg ← rEnc + rN;
  rOff ← rDeg + rN;
  rNbrs ← rOff + rN;
  rTmp ← rM + rM;
  rWt ← rNbrs + rTmp;
  rIdxH ← rWt + rN;
  rMark ← rIdxH + rN;
  rAdjH ← rMark + rN;
  ⟪.op (.copy (swBank ShiftWeights.rN) rN)⟫;
  ⟪.op (.copy (swBank ShiftWeights.rEnc) rEnc)⟫;
  ⟪.op (.copy (swBank ShiftWeights.rWt) rWt)⟫ ]

/-- Runs `ShiftWeights` and computes `S = 3 * B`. -/
def parseAndShift {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪parseHdr⟫;
  ⟪ShiftWeights.code.rename swBank⟫;
  ⟪.op (.copy rB (swBank ShiftWeights.rB))⟫;
  rS ← rB + rB;
  rS ← rS + rB;
  rOut ← #0;
  rH ← #0 ]

private def partBody {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rMark + rU;
  *rAddr ← rZero;
  rAddr ← rDeg + rU;
  rDegU ← *rAddr;
  if rDelta < rDegU then [
    rAddr ← rIdxH + rU;
    *rAddr ← rH;
    rH ← rH + rOne
  ] else [
    rAddr ← rIdxH + rU;
    *rAddr ← rN
  ];
  rU ← rU + rOne ]

private def wtHBody {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rIdxH + rU;
  rHU ← *rAddr;
  if rHU < rN then [
    rAddr ← rWt + rU;
    rVal ← *rAddr;
    rAddr ← rWtH + rHU;
    *rAddr ← rVal
  ] else [ rAddr ← rAddr ];
  rU ← rU + rOne ]

/-- Partitions vertices into `H` (`deg > Δ`) and `L` (`deg ≤ Δ`), initializes `mark = 0`, and
fills `wtH[0..h)`. -/
def buildPartition {r : ℕ} : Code .standard (totalRegs r) := ram[
  rU ← #0;
  while rU < rN do [ ⟪partBody⟫ ];
  rHH ← rH * rH;
  rWtH ← rAdjH + rHH;
  rWorkH ← rWtH + rH;
  rU ← #0;
  while rU < rN do [ ⟪wtHBody⟫ ] ]

private def zeroAdjBody {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rAdjH + rI;
  *rAddr ← rZero;
  rI ← rI + rOne ]

private def fillAdjInner {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rOffU + rI;
  rVal ← *rAddr;
  rAddr ← rIdxH + rVal;
  rHW ← *rAddr;
  if rHW < rN then [
    rAddr ← rTmp + rHW;
    *rAddr ← rOne
  ] else [ rAddr ← rAddr ];
  rI ← rI + rOne ]

private def fillAdjOuterSetup {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rIdxH + rU;
  rHU ← *rAddr ]

private def fillAdjOuterThenPrep {r : ℕ} : Code .standard (totalRegs r) := ram[
  rTmp ← rHU * rH;
  rTmp ← rAdjH + rTmp;
  rAddr ← rOff + rU;
  rVal ← *rAddr;
  rOffU ← rNbrs + rVal;
  rAddr ← rDeg + rU;
  rDegU ← *rAddr;
  rI ← #0 ]

private def fillAdjOuterThen {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪fillAdjOuterThenPrep⟫;
  while rI < rDegU do [ ⟪fillAdjInner⟫ ] ]

private def fillAdjOuter {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪fillAdjOuterSetup⟫;
  if rHU < rN then [ ⟪fillAdjOuterThen⟫ ] else [ rAddr ← rAddr ];
  rU ← rU + rOne ]

/-- Builds the `h × h` adjacency matrix `adjH` at `[rAdjH, rAdjH + h * h)`. -/
def buildAdjH {r : ℕ} : Code .standard (totalRegs r) := ram[
  rI ← #0;
  while rI < rHH do [ ⟪zeroAdjBody⟫ ];
  rU ← #0;
  while rU < rN do [ ⟪fillAdjOuter⟫ ] ]

/-- Read-only layout registers preserved throughout all `SparseNWT` phases after `parseAndShift`. -/
structure FixedRegs {r : ℕ} (n m Δ B h : ℕ) (u : Data (totalRegs r)) : Prop where
  hr0 : u.regs rZero = 0
  hr1 : u.regs rOne = 1
  hrN : u.regs rN = n
  hrM : u.regs rM = m
  hrDelta : u.regs rDelta = Δ
  hrEnc : u.regs rEnc = 4
  hrDeg : u.regs rDeg = 4 + n
  hrOff : u.regs rOff = 4 + 2 * n
  hrNbrs : u.regs rNbrs = 4 + 3 * n
  hrWt : u.regs rWt = 4 + 3 * n + 2 * m
  hrIdxH : u.regs rIdxH = 4 + 4 * n + 2 * m
  hrMark : u.regs rMark = 4 + 5 * n + 2 * m
  hrAdjH : u.regs rAdjH = 4 + 6 * n + 2 * m
  hrWtH : u.regs rWtH = 4 + 6 * n + 2 * m + h * h
  hrWorkH : u.regs rWorkH = 4 + 6 * n + 2 * m + h * h + h
  hrB : u.regs rB = B
  hrS : u.regs rS = 3 * B
  hrH : u.regs rH = h
  hrHH : u.regs rHH = h * h

theorem FixedRegs.of_agree {r n m Δ B h : ℕ} {u v : Data (totalRegs r)}
    (hf : FixedRegs n m Δ B h u)
    (hag : ∀ k : Fin (totalRegs r), k.val ≤ 15 ∨ k.val = 17 ∨ k.val = 18 ∨ k.val = 35 →
      v.regs k = u.regs k) :
    FixedRegs n m Δ B h v :=
  { hr0 := (hag _ (by simp)).trans hf.hr0, hr1 := (hag _ (by simp)).trans hf.hr1,
    hrN := (hag _ (by simp)).trans hf.hrN, hrM := (hag _ (by simp)).trans hf.hrM,
    hrDelta := (hag _ (by simp)).trans hf.hrDelta, hrEnc := (hag _ (by simp)).trans hf.hrEnc,
    hrDeg := (hag _ (by simp)).trans hf.hrDeg, hrOff := (hag _ (by simp)).trans hf.hrOff,
    hrNbrs := (hag _ (by simp)).trans hf.hrNbrs, hrWt := (hag _ (by simp)).trans hf.hrWt,
    hrIdxH := (hag _ (by simp)).trans hf.hrIdxH, hrMark := (hag _ (by simp)).trans hf.hrMark,
    hrAdjH := (hag _ (by simp)).trans hf.hrAdjH, hrWtH := (hag _ (by simp)).trans hf.hrWtH,
    hrWorkH := (hag _ (by simp)).trans hf.hrWorkH, hrB := (hag _ (by simp)).trans hf.hrB,
    hrS := (hag _ (by simp)).trans hf.hrS, hrH := (hag _ (by simp)).trans hf.hrH,
    hrHH := (hag _ (by simp)).trans hf.hrHH }

theorem FixedRegs.set_scratch_iff {r n m Δ B h : ℕ} {u : Data (totalRegs r)}
    {k : Fin (totalRegs r)} (hk : k.val = 16 ∨ (19 ≤ k.val ∧ k.val ≤ 34) ∨ 36 ≤ k.val)
    (val : ℕ) :
    FixedRegs n m Δ B h (u.set k val) ↔ FixedRegs n m Δ B h u := by
  have hne : ∀ j : Fin (totalRegs r),
      j.val ≤ 15 ∨ j.val = 17 ∨ j.val = 18 ∨ j.val = 35 → j ≠ k := fun j hj heq => by
    subst heq; omega
  exact ⟨fun hf => hf.of_agree fun j hj => by simp [Data.set_regs, hne j hj],
    fun hf => hf.of_agree fun j hj => by simp [Data.set_regs, hne j hj]⟩

theorem FixedRegs.write_iff {r n m Δ B h : ℕ} {u : Data (totalRegs r)} (a val : ℕ) :
    FixedRegs n m Δ B h (u.write a val) ↔ FixedRegs n m Δ B h u :=
  ⟨fun hf => hf.of_agree fun _ _ => rfl, fun hf => hf.of_agree fun _ _ => rfl⟩

private theorem sw_rN_val : ShiftWeights.rN.val = 0 := rfl
private theorem sw_rEnc_val : ShiftWeights.rEnc.val = 1 := rfl
private theorem sw_rWt_val : ShiftWeights.rWt.val = 2 := rfl

private theorem highDegVerts_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Δ : ℕ) : highDegVerts G Δ = Finset.univ.filter fun v => Δ < G.degree v := rfl

/-- Certified execution of `parseAndShift`: parses `encodeSparseNWT n Δ G wt` and shifts weights
into `[4 + 3n + 2m, 4 + 4n + 2m)` in `≤ 21 * n + 36` steps. -/
theorem exec_parseAndShift {r w n Δ W : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (wt : Fin n → ℤ) (hW : ∀ v, |wt v| ≤ W)
    (hfit_mem : Fits w (4 + 7 * n + 2 * G.edgeFinset.card + 2))
    (hfit_wt : Fits w (3 * W + 1)) :
    let m := G.edgeFinset.card
    let x : Data (totalRegs r) := Data.init (encodeSparseNWT n Δ G wt)
    ∃ (u : Data (totalRegs r)) (B : ℕ),
      ExecWithin w parseAndShift x u (21 * n + 36) ∧
      B ≤ W ∧ (∀ v, |wt v| ≤ B) ∧
      u.regs rZero = 0 ∧ u.regs rOne = 1 ∧ u.regs rN = n ∧ u.regs rM = m ∧
      u.regs rDelta = Δ ∧ u.regs rEnc = 4 ∧ u.regs rDeg = 4 + n ∧
      u.regs rOff = 4 + 2 * n ∧ u.regs rNbrs = 4 + 3 * n ∧
      u.regs rWt = 4 + 3 * n + 2 * m ∧ u.regs rIdxH = 4 + 4 * n + 2 * m ∧
      u.regs rMark = 4 + 5 * n + 2 * m ∧ u.regs rAdjH = 4 + 6 * n + 2 * m ∧
      u.regs rB = B ∧ u.regs rS = 3 * B ∧ u.regs rOut = 0 ∧ u.regs rH = 0 ∧
      (∀ v : Fin n, u.mem (4 + n + v.val) = csrDeg G v) ∧
      (∀ v : Fin n, u.mem (4 + 2 * n + v.val) = csrOff G v) ∧
      (∀ v : Fin n, ∀ k (hk : k < csrDeg G v),
        u.mem (4 + 3 * n + csrOff G v + k) =
          (csrNbrs G v)[k]'(by rw [csrNbrs_length]; exact hk)) ∧
      (∀ v : Fin n, u.mem (4 + 3 * n + 2 * m + v.val) = shiftedWeight wt B v) := by
  intro m x
  have hinit := init_encodeSparseNWT (r := totalRegs r) n Δ G wt
  have hx1 : x.mem 1 = n := hinit.2.1
  have hx2 : x.mem 2 = m := hinit.2.2.1
  have hx3 : x.mem 3 = Δ := hinit.2.2.2.1
  have hp1 : ∃ x1 : Data (totalRegs r), ExecWithin w parseHdr x x1 19 ∧
      x1.regs rZero = 0 ∧ x1.regs rOne = 1 ∧ x1.regs rN = n ∧ x1.regs rM = m ∧
      x1.regs rDelta = Δ ∧ x1.regs rEnc = 4 ∧ x1.regs rDeg = 4 + n ∧
      x1.regs rOff = 4 + 2 * n ∧ x1.regs rNbrs = 4 + 3 * n ∧
      x1.regs rWt = 4 + 3 * n + 2 * m ∧ x1.regs rIdxH = 4 + 4 * n + 2 * m ∧
      x1.regs rMark = 4 + 5 * n + 2 * m ∧ x1.regs rAdjH = 4 + 6 * n + 2 * m ∧
      x1.regs (swBank ShiftWeights.rN) = n ∧
      x1.regs (swBank ShiftWeights.rEnc) = 4 ∧
      x1.regs (swBank ShiftWeights.rWt) = 4 + 3 * n + 2 * m ∧
      x1.mem = x.mem := by
    have hf1 : Fits w 1 := hfit_mem.of_le (by omega)
    have hf2 : Fits w 2 := hfit_mem.of_le (by omega)
    have hf3 : Fits w 3 := hfit_mem.of_le (by omega)
    have hfDeg : Fits w (4 + n) := hfit_mem.of_le (by omega)
    have hfOff : Fits w (4 + 2 * n) := hfit_mem.of_le (by omega)
    have hfNbrs : Fits w (4 + 3 * n) := hfit_mem.of_le (by omega)
    have hf2m : Fits w (m + m) := hfit_mem.of_le (by omega)
    have hfWt : Fits w (4 + 3 * n + 2 * m) := hfit_mem.of_le (by omega)
    have hfIdx : Fits w (4 + 4 * n + 2 * m) := hfit_mem.of_le (by omega)
    have hfMark : Fits w (4 + 5 * n + 2 * m) := hfit_mem.of_le (by omega)
    have hfAdjH : Fits w (4 + 6 * n + 2 * m) := hfit_mem.of_le (by omega)
    refine WP.exists_execWithin ?_
    unfold parseHdr
    wram_exec [hx1, hx2, hx3, hf1, hf2, hf3, hfDeg, hfOff, hfNbrs, hf2m, hfWt, hfIdx,
      hfMark, hfAdjH]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;>
      simp only [Data.set_regs, Function.update, Fin.ext_iff, swBank, callerRegs,
        sw_rN_val, sw_rEnc_val, sw_rWt_val] <;> simp <;> ring
  obtain ⟨x1, ex1, h1Zero, h1One, h1N, h1M, h1Delta, h1Enc, h1Deg, h1Off, h1Nbrs, h1Wt,
    h1IdxH, h1Mark, h1AdjH, h1SWN, h1SWEnc, h1SWWt, h1Mem⟩ := hp1
  obtain ⟨ySW, B, eySW, _, _, _, hyB, hyBW, hyBall, hyWt, hyMod⟩ :=
    ShiftWeights.exec (x1.comap swBank) wt hW (by omega) (hfit_mem.of_le (by omega))
      (hfit_wt.of_le (by omega)) h1SWN h1SWEnc h1SWWt
      (fun v => by change x1.mem _ = _; rw [h1Mem]; exact hinit.2.2.2.2.1 v)
  obtain ⟨x2, ex2, hx2_eq, hx2_fr⟩ :=
    ExecWithin.rename_post (Q := fun d => d = ySW) swBank_injective ⟨ySW, eySW, rfl⟩
  have h2SWB : x2.regs (swBank ShiftWeights.rB) = B :=
    (congrArg (fun d => d.regs ShiftWeights.rB) hx2_eq).trans hyB
  have hBW : B ≤ W := hyBW
  have hBall : ∀ v, |wt v| ≤ B := hyBall
  have h2Wt : ∀ v : Fin n, x2.mem (4 + 3 * n + 2 * m + v.val) = shiftedWeight wt B v := fun v => by
    change (x2.comap swBank).mem _ = _; rw [hx2_eq]; exact hyWt v
  have h2Mod : Modifies (Block.mk (4 + 3 * n + 2 * m) n).footprint x1.mem x2.mem := fun a ha => by
    change (x2.comap swBank).mem a = x1.mem a; rw [hx2_eq]; exact hyMod a ha
  have h2Frame := hx2_fr
  have hf3B : Fits w (3 * B) := hfit_wt.of_le (by omega)
  have hf2B : Fits w (2 * B) := hf3B.of_le (by omega)
  have hf3B' : Fits w (B + B + B) := by rwa [show B + B + B = 3 * B by omega]
  have h2R : ∀ k : Fin (totalRegs r), k.val < callerRegs → x2.regs k = x1.regs k :=
    fun k hk => h2Frame k (caller_ne_swBank k hk)
  have hfin : ∃ u, ExecWithin w
      (ram[ ⟪.op (.copy rB (swBank ShiftWeights.rB))⟫;
            rS ← rB + rB; rS ← rS + rB; rOut ← #0; rH ← #0 ] : Code .standard (totalRegs r))
      x2 u 5 ∧
      u.regs rZero = 0 ∧ u.regs rOne = 1 ∧ u.regs rN = n ∧ u.regs rM = m ∧
      u.regs rDelta = Δ ∧ u.regs rEnc = 4 ∧ u.regs rDeg = 4 + n ∧
      u.regs rOff = 4 + 2 * n ∧ u.regs rNbrs = 4 + 3 * n ∧
      u.regs rWt = 4 + 3 * n + 2 * m ∧ u.regs rIdxH = 4 + 4 * n + 2 * m ∧
      u.regs rMark = 4 + 5 * n + 2 * m ∧ u.regs rAdjH = 4 + 6 * n + 2 * m ∧
      u.regs rB = B ∧ u.regs rS = 3 * B ∧ u.regs rOut = 0 ∧ u.regs rH = 0 ∧
      u.mem = x2.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [h2SWB, hf2B, hf3B']
    refine ⟨by wram_simp [h2R rZero (by simp [callerRegs]), h1Zero],
      by wram_simp [h2R rOne (by simp [callerRegs]), h1One],
      by wram_simp [h2R rN (by simp [callerRegs]), h1N],
      by wram_simp [h2R rM (by simp [callerRegs]), h1M],
      by wram_simp [h2R rDelta (by simp [callerRegs]), h1Delta],
      by wram_simp [h2R rEnc (by simp [callerRegs]), h1Enc],
      by wram_simp [h2R rDeg (by simp [callerRegs]), h1Deg],
      by wram_simp [h2R rOff (by simp [callerRegs]), h1Off],
      by wram_simp [h2R rNbrs (by simp [callerRegs]), h1Nbrs],
      by wram_simp [h2R rWt (by simp [callerRegs]), h1Wt],
      by wram_simp [h2R rIdxH (by simp [callerRegs]), h1IdxH],
      by wram_simp [h2R rMark (by simp [callerRegs]), h1Mark],
      by wram_simp [h2R rAdjH (by simp [callerRegs]), h1AdjH],
      by wram_simp, by wram_simp; omega, by wram_simp, by wram_simp, rfl⟩
  obtain ⟨u, eu, u0, u1, uN, uM, uD, uE, uDeg, uOff, uNb, uWt,
      uIdx, uMk, uAH, uB, uS, uO, uH, uMem⟩ := hfin
  have huPres : ∀ a, a < 4 + 3 * n + 2 * m → u.mem a = x.mem a := fun a ha => by
    rw [uMem, h2Mod a (fun hm => by simp [Block.footprint] at hm; omega), h1Mem]
  refine ⟨u, B, (ex1.seq (ex2.seq eu)).mono (by omega), hBW, hBall, u0, u1, uN, uM, uD, uE, uDeg,
    uOff, uNb, uWt, uIdx, uMk, uAH, uB, uS, uO, uH, ?_, ?_, ?_, ?_⟩
  · intro v; rw [huPres _ (by have := v.isLt; omega)]; exact hinit.2.2.2.2.2.1 v
  · intro v; rw [huPres _ (by have := v.isLt; omega)]; exact hinit.2.2.2.2.2.2.1 v
  · intro v k hk
    have hle := csrOff_add_deg_le G v
    rw [huPres _ (by omega)]; exact hinit.2.2.2.2.2.2.2 v k hk
  · intro v; rw [uMem]; exact h2Wt v

/-- Canonical ordered list of high-degree vertices `{v : Fin n | Δ < csrDeg G v}`. -/
@[expose] noncomputable def hiVerts {n : ℕ} (G : SimpleGraph (Fin n)) (Δ : ℕ) : List (Fin n) :=
  let _ := Classical.decRel G.Adj
  (List.finRange n).filter fun v => Δ < csrDeg G v

theorem hiVerts_nodup {n : ℕ} (G : SimpleGraph (Fin n)) (Δ : ℕ) : (hiVerts G Δ).Nodup := by
  classical
  exact (List.nodup_finRange n).filter _

theorem mem_hiVerts_iff {n : ℕ} (G : SimpleGraph (Fin n)) (Δ : ℕ) (v : Fin n) :
    v ∈ hiVerts G Δ ↔ Δ < csrDeg G v := by
  classical
  simp [hiVerts]

theorem hiVerts_length_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (Δ : ℕ) :
    (hiVerts G Δ).length = (highDegVerts G Δ).card := by
  classical
  rw [← List.toFinset_card_of_nodup (hiVerts_nodup G Δ), highDegVerts_eq]
  congr 1; ext v
  simp [mem_hiVerts_iff, csrDeg_eq_degree]

/-- Number of high-degree vertices with index `< u`. -/
@[expose] noncomputable def hiPrefix {n : ℕ} (G : SimpleGraph (Fin n)) (Δ u : ℕ) : ℕ :=
  let _ := Classical.decRel G.Adj
  ((List.finRange n).take u |>.filter fun v => Δ < csrDeg G v).length

theorem hiPrefix_zero {n : ℕ} (G : SimpleGraph (Fin n)) (Δ : ℕ) : hiPrefix G Δ 0 = 0 := by
  simp [hiPrefix]

theorem hiPrefix_n {n : ℕ} (G : SimpleGraph (Fin n)) (Δ : ℕ) :
    hiPrefix G Δ n = (hiVerts G Δ).length := by
  unfold hiPrefix hiVerts
  rw [List.take_of_length_le (by simp)]

theorem hiPrefix_succ {n : ℕ} (G : SimpleGraph (Fin n)) (Δ u : ℕ) (hu : u < n) :
    hiPrefix G Δ (u + 1) =
      hiPrefix G Δ u + if Δ < csrDeg G ⟨u, hu⟩ then 1 else 0 := by
  classical
  unfold hiPrefix
  rw [List.take_succ_eq_append_getElem (by simp [hu]), List.filter_append, List.length_append]
  simp only [List.getElem_finRange]
  split_ifs with h <;> simp [h]

theorem hiVerts_getElem_hiPrefix {n : ℕ} (G : SimpleGraph (Fin n)) (Δ : ℕ) (v : Fin n)
    (hv : Δ < csrDeg G v) :
    ∃ (hlt : hiPrefix G Δ v.val < (hiVerts G Δ).length),
      (hiVerts G Δ)[hiPrefix G Δ v.val]'hlt = v := by
  classical
  have htake : List.finRange n =
      (List.finRange n).take v.val ++ v :: (List.finRange n).drop (v.val + 1) := by
    have htd := List.take_append_drop v.val (List.finRange n)
    rw [List.drop_eq_getElem_cons (by simp [v.isLt]), List.getElem_finRange] at htd
    exact htd.symm
  have hflt : hiVerts G Δ =
      ((List.finRange n).take v.val).filter (fun x => decide (Δ < csrDeg G x)) ++
      v :: ((List.finRange n).drop (v.val + 1)).filter (fun x => decide (Δ < csrDeg G x)) := by
    unfold hiVerts
    conv_lhs => rw [htake]
    simp [List.filter_append, hv]
  have hlen : (((List.finRange n).take v.val).filter fun x => decide (Δ < csrDeg G x)).length =
      hiPrefix G Δ v.val := rfl
  have hlt : hiPrefix G Δ v.val < (hiVerts G Δ).length := by
    rw [hflt, List.length_append, List.length_cons, hlen]; omega
  refine ⟨hlt, ?_⟩
  have hq : (hiVerts G Δ)[hiPrefix G Δ v.val]? = some v := by
    rw [hflt, List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self,
      List.getElem?_cons_zero]
  exact Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hq)

theorem hiPrefix_inj_on_hi {n : ℕ} (G : SimpleGraph (Fin n)) (Δ : ℕ) {a b : Fin n}
    (ha : Δ < csrDeg G a) (hb : Δ < csrDeg G b)
    (heq : hiPrefix G Δ a.val = hiPrefix G Δ b.val) : a = b := by
  obtain ⟨haLt, haEq⟩ := hiVerts_getElem_hiPrefix G Δ a ha
  obtain ⟨hbLt, hbEq⟩ := hiVerts_getElem_hiPrefix G Δ b hb
  rw [← haEq, ← hbEq]
  congr 1

/-- Certified execution of `buildPartition`: partitions `Fin n` into `L` (`deg ≤ Δ`) and `H`
(`deg > Δ`), clears `mark`, populates `wtH[0..h)`, and establishes `FixedRegs n m Δ B h`. -/
theorem exec_buildPartition {r w n Δ B : ℕ} (u : Data (totalRegs r))
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (wt' : Fin n → ℕ)
    (hfit_mem : Fits w (4 + 6 * n + 2 * G.edgeFinset.card + n * n + n + 2))
    (hZero : u.regs rZero = 0) (hOne : u.regs rOne = 1) (hN : u.regs rN = n)
    (hM : u.regs rM = G.edgeFinset.card) (hDelta : u.regs rDelta = Δ)
    (hEnc : u.regs rEnc = 4) (hDeg : u.regs rDeg = 4 + n)
    (hOff : u.regs rOff = 4 + 2 * n) (hNbrs : u.regs rNbrs = 4 + 3 * n)
    (hWt : u.regs rWt = 4 + 3 * n + 2 * G.edgeFinset.card)
    (hIdxH : u.regs rIdxH = 4 + 4 * n + 2 * G.edgeFinset.card)
    (hMark : u.regs rMark = 4 + 5 * n + 2 * G.edgeFinset.card)
    (hAdjH : u.regs rAdjH = 4 + 6 * n + 2 * G.edgeFinset.card)
    (hB : u.regs rB = B) (hS : u.regs rS = 3 * B) (hH0 : u.regs rH = 0)
    (hmDeg : ∀ v : Fin n, u.mem (4 + n + v.val) = csrDeg G v)
    (hmWt : ∀ v : Fin n, u.mem (4 + 3 * n + 2 * G.edgeFinset.card + v.val) = wt' v) :
    let h := (hiVerts G Δ).length
    let m := G.edgeFinset.card
    ∃ v : Data (totalRegs r),
      ExecWithin w buildPartition u v (25 * n + 9) ∧
      FixedRegs n m Δ B h v ∧
      v.regs rOut = u.regs rOut ∧
      (∀ a < 4 + 4 * n + 2 * m, v.mem a = u.mem a) ∧
      (∀ a : Fin n, v.mem (4 + 5 * n + 2 * m + a.val) = 0) ∧
      (∀ a : Fin n,
        v.mem (4 + 4 * n + 2 * m + a.val) =
          if Δ < csrDeg G a then hiPrefix G Δ a.val else n) ∧
      (∀ k : Fin h,
        v.mem (4 + 6 * n + 2 * m + h * h + k.val) =
          wt' ((hiVerts G Δ)[k.val]'k.isLt)) := by
  classical
  intro h m
  have hn_le_h : h ≤ n := by
    dsimp only [h]; unfold hiVerts
    exact (List.length_filter_le _ _).trans_eq List.length_finRange
  let PInv (i : ℕ) (p : Data (totalRegs r)) : Prop :=
    p.regs rZero = 0 ∧ p.regs rOne = 1 ∧ p.regs rN = n ∧ p.regs rM = m ∧
    p.regs rDelta = Δ ∧ p.regs rEnc = 4 ∧ p.regs rDeg = 4 + n ∧
    p.regs rOff = 4 + 2 * n ∧ p.regs rNbrs = 4 + 3 * n ∧
    p.regs rWt = 4 + 3 * n + 2 * m ∧ p.regs rIdxH = 4 + 4 * n + 2 * m ∧
    p.regs rMark = 4 + 5 * n + 2 * m ∧ p.regs rAdjH = 4 + 6 * n + 2 * m ∧
    p.regs rB = B ∧ p.regs rS = 3 * B ∧ p.regs rOut = u.regs rOut ∧
    p.regs rH = hiPrefix G Δ (min i n) ∧
    (∀ a < 4 + 4 * n + 2 * m, p.mem a = u.mem a) ∧
    (∀ a : Fin n, a.val < i → p.mem (4 + 5 * n + 2 * m + a.val) = 0) ∧
    (∀ a : Fin n, a.val < i →
      p.mem (4 + 4 * n + 2 * m + a.val) = if Δ < csrDeg G a then hiPrefix G Δ a.val else n)
  have hP_step : ∀ p, PInv (p.regs rU) p → p.regs rU < n →
      ∃ q, ExecWithin w partBody p q 11 ∧ PInv (p.regs rU + 1) q ∧ q.regs rU = p.regs rU + 1 := by
    intro p hp hi_lt
    rcases hp with ⟨p0, p1, pN, pM, pD, pE, pDeg, pOff, pNb, pWt, pIdx, pMk, pAH,
      pB, pS, pOut, pH, pMem, pMark, pIdxMem⟩
    set iVal := p.regs rU
    have hpU : p.regs rU = iVal := rfl
    let ui : Fin n := ⟨iVal, hi_lt⟩
    have hfMk : Fits w (4 + 5 * n + 2 * m + iVal) := hfit_mem.of_le (by omega)
    have hfDeg : Fits w (4 + n + iVal) := hfit_mem.of_le (by omega)
    have hfIdx : Fits w (4 + 4 * n + 2 * m + iVal) := hfit_mem.of_le (by omega)
    have hfU1 : Fits w (iVal + 1) := hfit_mem.of_le (by omega)
    have hrDeg : p.mem (4 + n + iVal) = csrDeg G ui := by
      rw [pMem _ (by omega)]; exact hmDeg ui
    have hhi_le_n : hiPrefix G Δ iVal ≤ iVal := by
      unfold hiPrefix
      exact (List.length_filter_le _ _).trans (by rw [List.length_take]; exact Nat.min_le_left _ _)
    have hfH1 : Fits w (hiPrefix G Δ iVal + 1) := hfit_mem.of_le (by omega)
    have hmin0 : min iVal n = iVal := Nat.min_eq_left (le_of_lt hi_lt)
    have hmin1 : min (iVal + 1) n = iVal + 1 := Nat.min_eq_left hi_lt
    by_cases hgt : Δ < csrDeg G ui
    · refine WP.exists_execWithin ?_
      unfold partBody
      wram_exec [pMk, hpU, p0, pDeg, hrDeg, pD, hgt, pIdx, pH, hmin0, p1,
        hfMk, hfDeg, hfIdx, hfU1, hfH1]
      refine ⟨⟨by wram_simp [p0], by wram_simp [p1], by wram_simp [pN], by wram_simp [pM],
        by wram_simp [pD], by wram_simp [pE], by wram_simp [pDeg], by wram_simp [pOff],
        by wram_simp [pNb], by wram_simp [pWt], by wram_simp [pIdx], by wram_simp [pMk],
        by wram_simp [pAH], by wram_simp [pB], by wram_simp [pS], by wram_simp [pOut],
        ?_, ?_, ?_, ?_⟩, by wram_simp⟩
      · wram_simp; rw [hmin1, hiPrefix_succ G Δ iVal hi_lt]; simp [ui, hgt]
      · intro a ha; wram_simp [Data.set_mem, Data.write_mem]
        rw [Function.update_of_ne (show a ≠ 4 + 4 * n + 2 * m + iVal by omega),
          Function.update_of_ne (show a ≠ 4 + 5 * n + 2 * m + iVal by omega), pMem a ha]
      · intro a ha; wram_simp [Data.set_mem, Data.write_mem]
        rw [Function.update_of_ne (show 4 + 5 * n + 2 * m + a.val ≠ 4 + 4 * n + 2 * m + iVal by
          omega)]
        by_cases hai : a.val = iVal
        · have hsub : a = ui := Fin.ext hai
          subst hsub; simp [ui]
        · rw [Function.update_of_ne (show 4 + 5 * n + 2 * m + a.val ≠
            4 + 5 * n + 2 * m + iVal by omega)]
          exact pMark a (by omega)
      · intro a ha; wram_simp [Data.set_mem, Data.write_mem]
        by_cases hai : a.val = iVal
        · have hsub : a = ui := Fin.ext hai
          subst hsub; simp [ui, hgt]
        · rw [Function.update_of_ne (show 4 + 4 * n + 2 * m + a.val ≠
              4 + 4 * n + 2 * m + iVal by omega),
            Function.update_of_ne (show 4 + 4 * n + 2 * m + a.val ≠
              4 + 5 * n + 2 * m + iVal by omega)]
          exact pIdxMem a (by omega)
    · refine WP.exists_execWithin ?_
      unfold partBody
      wram_exec [pMk, hpU, p0, pDeg, hrDeg, pD, hgt, pIdx, pN, p1, hfMk, hfDeg, hfIdx, hfU1]
      refine ⟨⟨by wram_simp [p0], by wram_simp [p1], by wram_simp [pN], by wram_simp [pM],
        by wram_simp [pD], by wram_simp [pE], by wram_simp [pDeg], by wram_simp [pOff],
        by wram_simp [pNb], by wram_simp [pWt], by wram_simp [pIdx], by wram_simp [pMk],
        by wram_simp [pAH], by wram_simp [pB], by wram_simp [pS], by wram_simp [pOut],
        ?_, ?_, ?_, ?_⟩, by wram_simp⟩
      · wram_simp [pH]; rw [hmin0, hmin1, hiPrefix_succ G Δ iVal hi_lt]; simp [ui, hgt]
      · intro a ha; wram_simp [Data.set_mem, Data.write_mem]
        rw [Function.update_of_ne (show a ≠ 4 + 4 * n + 2 * m + iVal by omega),
          Function.update_of_ne (show a ≠ 4 + 5 * n + 2 * m + iVal by omega), pMem a ha]
      · intro a ha; wram_simp [Data.set_mem, Data.write_mem]
        rw [Function.update_of_ne (show 4 + 5 * n + 2 * m + a.val ≠ 4 + 4 * n + 2 * m + iVal by
          omega)]
        by_cases hai : a.val = iVal
        · have hsub : a = ui := Fin.ext hai
          subst hsub; simp [ui]
        · rw [Function.update_of_ne (show 4 + 5 * n + 2 * m + a.val ≠
            4 + 5 * n + 2 * m + iVal by omega)]
          exact pMark a (by omega)
      · intro a ha; wram_simp [Data.set_mem, Data.write_mem]
        by_cases hai : a.val = iVal
        · have hsub : a = ui := Fin.ext hai
          subst hsub; simp [ui, hgt]
        · rw [Function.update_of_ne (show 4 + 4 * n + 2 * m + a.val ≠
              4 + 4 * n + 2 * m + iVal by omega),
            Function.update_of_ne (show 4 + 4 * n + 2 * m + a.val ≠
              4 + 5 * n + 2 * m + iVal by omega)]
          exact pIdxMem a (by omega)
  have hP0 : ∃ q0, ExecWithin w (ram[ rU ← #0 ] : Code .standard (totalRegs r)) u q0 1 ∧
      PInv 0 q0 ∧ q0.regs rU = 0 := by
    refine WP.exists_execWithin ?_
    wram_exec []
    refine ⟨⟨by wram_simp [hZero], by wram_simp [hOne], by wram_simp [hN],
      by wram_simp [show m = G.edgeFinset.card from rfl, hM],
      by wram_simp [hDelta], by wram_simp [hEnc], by wram_simp [hDeg], by wram_simp [hOff],
      by wram_simp [show m = G.edgeFinset.card from rfl, hNbrs],
      by wram_simp [show m = G.edgeFinset.card from rfl, hWt],
      by wram_simp [show m = G.edgeFinset.card from rfl, hIdxH],
      by wram_simp [show m = G.edgeFinset.card from rfl, hMark],
      by wram_simp [show m = G.edgeFinset.card from rfl, hAdjH],
      by wram_simp [hB], by wram_simp [hS], by wram_simp,
      by wram_simp [hH0, Nat.min_eq_left (Nat.zero_le n), hiPrefix_zero],
      fun _ _ => rfl, fun _ ha => absurd ha (by omega),
      fun _ ha => absurd ha (by omega)⟩, by wram_simp⟩
  obtain ⟨q0, eq0, hq0, hq0U⟩ := hP0
  have hq0_le : q0.regs rU ≤ n := by rw [hq0U]; omega
  obtain ⟨q1, eq1, hq1⟩ := ExecWithin.loop_count PInv (fun _ hp => hp.2.2.1) hP_step
    hq0_le (by rw [hq0U]; exact hq0)
  rcases hq1 with ⟨⟨q0', q1', qN, qM, qD, qE, qDeg, qOff, qNb, qWt, qIdx, qMk, qAH, qB, qS, qOut,
    qH, qMem, qMark, qIdxMem⟩, -⟩
  rw [Nat.min_self, hiPrefix_n] at qH
  have hfHH : Fits w (h * h) := hfit_mem.of_le (by have := Nat.mul_le_mul hn_le_h hn_le_h; omega)
  have hfWtH : Fits w (4 + 6 * n + 2 * m + h * h) :=
    hfit_mem.of_le (by have := Nat.mul_le_mul hn_le_h hn_le_h; omega)
  have hfWorkH : Fits w (4 + 6 * n + 2 * m + h * h + h) :=
    hfit_mem.of_le (by have := Nat.mul_le_mul hn_le_h hn_le_h; omega)
  have hmid : ∃ q2, ExecWithin w
      (ram[ rHH ← rH * rH; rWtH ← rAdjH + rHH; rWorkH ← rWtH + rH; rU ← #0 ] :
        Code .standard (totalRegs r)) q1 q2 4 ∧
      FixedRegs n m Δ B h q2 ∧ q2.regs rOut = u.regs rOut ∧ q2.regs rU = 0 ∧
      q2.mem = q1.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [qH, qAH, hfHH, hfWtH, hfWorkH]
    refine ⟨⟨by wram_simp [q0'], by wram_simp [q1'], by wram_simp [qN], by wram_simp [qM],
      by wram_simp [qD], by wram_simp [qE], by wram_simp [qDeg], by wram_simp [qOff],
      by wram_simp [qNb], by wram_simp [qWt], by wram_simp [qIdx], by wram_simp [qMk],
      by wram_simp [qAH], by dsimp only [h]; wram_simp [qAH, qH],
      by dsimp only [h]; wram_simp [qAH, qH], by wram_simp [qB],
      by wram_simp [qS], by dsimp only [h]; wram_simp [qH], by dsimp only [h]; wram_simp [qH]⟩,
      by wram_simp [qOut], by wram_simp, rfl⟩
  obtain ⟨q2, eq2, h2Fix, h2Out, h2U, h2Mem⟩ := hmid
  let WInv (i : ℕ) (p : Data (totalRegs r)) : Prop :=
    FixedRegs n m Δ B h p ∧ p.regs rOut = u.regs rOut ∧
    (∀ a < 4 + 6 * n + 2 * m + h * h, p.mem a = q1.mem a) ∧
    (∀ a : Fin n, a.val < i → ∀ hlt : Δ < csrDeg G a,
      p.mem (4 + 6 * n + 2 * m + h * h + hiPrefix G Δ a.val) = wt' a)
  have hW_step : ∀ p, WInv (p.regs rU) p → p.regs rU < n →
      ∃ v, ExecWithin w wtHBody p v 10 ∧ WInv (p.regs rU + 1) v ∧ v.regs rU = p.regs rU + 1 := by
    intro p ⟨hpFix, hpOut, hpMem, hpWtH⟩ hi_lt
    set iVal := p.regs rU
    have hpU : p.regs rU = iVal := rfl
    let ui : Fin n := ⟨iVal, hi_lt⟩
    have hfIdx : Fits w (4 + 4 * n + 2 * m + iVal) := hfit_mem.of_le (by omega)
    have hfWt : Fits w (4 + 3 * n + 2 * m + iVal) := hfit_mem.of_le (by omega)
    have hfU1 : Fits w (iVal + 1) := hfit_mem.of_le (by omega)
    have hrIdx : p.mem (4 + 4 * n + 2 * m + iVal) =
        if Δ < csrDeg G ui then hiPrefix G Δ iVal else n := by
      rw [hpMem _ (by dsimp only [m]; omega)]; exact qIdxMem ui ui.isLt
    by_cases hgt : Δ < csrDeg G ui
    · obtain ⟨hpr_lt, _⟩ := hiVerts_getElem_hiPrefix G Δ ui hgt
      have hidx_val : p.mem (4 + 4 * n + 2 * m + iVal) = hiPrefix G Δ iVal := by
        simp [hrIdx, hgt]
      have hrWtV : p.mem (4 + 3 * n + 2 * m + iVal) = wt' ui := by
        rw [hpMem _ (by dsimp only [m]; omega), qMem _ (by dsimp only [m]; omega)]; exact hmWt ui
      have hpr_lt' : hiPrefix G Δ iVal < h := by dsimp only [ui, h] at hpr_lt ⊢; exact hpr_lt
      have hfWtH_i : Fits w (4 + 6 * n + 2 * m + h * h + hiPrefix G Δ iVal) :=
        hfit_mem.of_le (by have := Nat.mul_le_mul hn_le_h hn_le_h; omega)
      refine WP.exists_execWithin ?_
      unfold wtHBody
      wram_exec [hpFix.hrIdxH, hpU, hidx_val, hpFix.hrN, hpr_lt', hpFix.hrWt, hpFix.hrWtH,
        hpFix.hr1, hrWtV, hfIdx, hfWt, hfWtH_i, hfU1]
      refine ⟨⟨by simpa [FixedRegs.set_scratch_iff, FixedRegs.write_iff] using hpFix,
        by wram_simp [hpOut], ?_, ?_⟩, by wram_simp⟩
      · intro a ha; wram_simp [Data.write_mem]
        rw [Function.update_of_ne (by omega), hpMem a ha]
      · intro a ha hltA; wram_simp [Data.write_mem]
        by_cases hai : a.val = iVal
        · have hsub : a = ui := Fin.ext hai; subst hsub
          simp [Function.update_self, ui]
        · have hne : hiPrefix G Δ iVal ≠ hiPrefix G Δ a.val := fun heq =>
            hai (congrArg Fin.val (hiPrefix_inj_on_hi G Δ hgt hltA heq).symm)
          rw [Function.update_of_ne (show 4 + 6 * n + 2 * m + h * h + hiPrefix G Δ a.val ≠
              4 + 6 * n + 2 * m + h * h + hiPrefix G Δ iVal by omega)]
          exact hpWtH a (by omega) hltA
    · have hidx_val : p.mem (4 + 4 * n + 2 * m + iVal) = n := by simp [hrIdx, hgt]
      refine WP.exists_execWithin ?_
      unfold wtHBody
      wram_exec [hpFix.hrIdxH, hpU, hidx_val, hpFix.hrN, hpFix.hr1, hfIdx, hfU1]
      refine ⟨⟨by simpa [FixedRegs.set_scratch_iff] using hpFix, by wram_simp [hpOut], hpMem,
        fun a ha hltA => ?_⟩, by wram_simp⟩
      by_cases hai : a.val = iVal
      · have hsub : a = ui := Fin.ext hai; subst hsub; exact absurd hltA hgt
      · exact hpWtH a (by omega) hltA
  have hW0 : WInv 0 q2 := ⟨h2Fix, h2Out, fun _ _ => by rw [h2Mem], fun _ ha => absurd ha (by omega)⟩
  obtain ⟨v, ev, ⟨hvFix, hvOut, hvMem, hvWtH⟩, _⟩ :=
    ExecWithin.loop_count WInv (fun _ hp => hp.1.hrN) hW_step (x := q2)
      (by omega) (by rw [h2U]; exact hW0)
  have eq2v : ExecWithin w (ram[ rHH ← rH * rH; rWtH ← rAdjH + rHH; rWorkH ← rWtH + rH; rU ← #0;
      while rU < rN do [ ⟪wtHBody⟫ ] ] : Code .standard (totalRegs r)) q1 v
      (4 + ((n - q2.regs rU) * (10 + 2) + 2)) := by
    obtain ⟨t1, ht1, hE1⟩ := eq2
    obtain ⟨t2, ht2, hE2⟩ := ev
    match hE1 with
    | .seq hA (.seq hC (.seq hE hF)) =>
      exact ⟨_, by omega, .seq hA (.seq hC (.seq hE (.seq hF hE2)))⟩
  unfold buildPartition
  refine ⟨v, (eq0.seq (eq1.seq eq2v)).mono (by rw [hq0U, h2U]; simp only [Nat.sub_zero]; omega),
    hvFix, hvOut, fun a ha => by rw [hvMem a (by omega), qMem a ha],
    fun a => by rw [hvMem _ (by omega)]; exact qMark a a.isLt,
    fun a => by rw [hvMem _ (by omega)]; exact qIdxMem a a.isLt, ?_⟩
  intro k
  have hkMem : (hiVerts G Δ)[k.val]'k.isLt ∈ hiVerts G Δ := List.getElem_mem k.isLt
  have hkGt : Δ < csrDeg G ((hiVerts G Δ)[k.val]'k.isLt) := (mem_hiVerts_iff G Δ _).mp hkMem
  obtain ⟨hlt, heq⟩ := hiVerts_getElem_hiPrefix G Δ ((hiVerts G Δ)[k.val]'k.isLt) hkGt
  have hkEq : hiPrefix G Δ ((hiVerts G Δ)[k.val]'k.isLt).val = k.val :=
    (hiVerts_nodup G Δ).getElem_inj_iff.mp heq
  simpa [hkEq] using hvWtH ((hiVerts G Δ)[k.val]'k.isLt) ((hiVerts G Δ)[k.val]'k.isLt).isLt hkGt

private theorem loop_count_sum_aux {B : Basis} {r w N : ℕ} {index limit : Fin r}
    {body : Code B r} (P : ℕ → Data r → Prop) (cost : ℕ → ℕ)
    (hlimit : ∀ y, P (y.regs index) y → y.regs limit = N)
    (hbody : ∀ y, P (y.regs index) y → y.regs index < N →
      ∃ (z : Data r) (t : ℕ), ExecWithin w body y z t ∧ t ≤ cost (y.regs index) ∧
        P (y.regs index + 1) z ∧ z.regs index = y.regs index + 1) :
    ∀ m k (x : Data r), k + m = N → x.regs index = k → P k x →
      ∃ y, ExecWithin w (.loop (.lt index limit) body) x y
        ((∑ t ∈ Finset.range m, (cost (k + t) + 2)) + 2) ∧ P N y ∧ y.regs index = N
  | 0, k, x, hkm, hxk, hPx => by
    subst hkm
    have hstop : ¬Cond.Holds (.lt index limit) x := by
      simp [Cond.holds_lt, hxk, hlimit x (hxk.symm ▸ hPx)]
    simpa [Finset.sum_range_zero] using ⟨x, ExecWithin.loop_exit hstop, hPx, hxk⟩
  | m + 1, k, x, hkm, hxk, hPx => by
    have hkN : k < N := by omega
    have hgo : Cond.Holds (.lt index limit) x := by
      simp [Cond.holds_lt, hxk, hlimit x (hxk.symm ▸ hPx), hkN]
    obtain ⟨z, tStep, hz, ht_le, hPz, hzk⟩ := hbody x (hxk.symm ▸ hPx) (hxk.symm ▸ hkN)
    rw [hxk] at ht_le hPz hzk
    obtain ⟨y, hy, hPy, hyN⟩ :=
      loop_count_sum_aux P cost hlimit hbody m (k + 1) z (by omega) hzk hPz
    refine ⟨y, (ExecWithin.loop_iter hgo (hz.mono ht_le) hy).mono ?_, hPy, hyN⟩
    rw [Finset.sum_range_succ']
    have hsum : ∑ t ∈ Finset.range m, (cost (k + (t + 1)) + 2) =
        ∑ t ∈ Finset.range m, (cost (k + 1 + t) + 2) :=
      Finset.sum_congr rfl fun t _ => by congr 1; congr 1; omega
    have hk0 : cost (k + 0) = cost k := congrArg cost (Nat.add_zero k)
    omega

/-- Counting-loop helper summing a per-iteration upper bound `cost i` across `0 ≤ i < N`. -/
theorem loop_count_sum {B : Basis} {r w N : ℕ} {index limit : Fin r}
    {body : Code B r} (P : ℕ → Data r → Prop) (cost : ℕ → ℕ)
    (hlimit : ∀ y, P (y.regs index) y → y.regs limit = N)
    (hbody : ∀ y, P (y.regs index) y → y.regs index < N →
      ∃ (z : Data r) (t : ℕ), ExecWithin w body y z t ∧ t ≤ cost (y.regs index) ∧
        P (y.regs index + 1) z ∧ z.regs index = y.regs index + 1)
    {x : Data r} (hx0 : x.regs index = 0) (hx : P 0 x) :
    ∃ y, ExecWithin w (.loop (.lt index limit) body) x y
      ((∑ i ∈ Finset.range N, (cost i + 2)) + 2) ∧ P N y ∧ y.regs index = N := by
  simpa using loop_count_sum_aux P cost hlimit hbody N 0 x (Nat.zero_add N) hx0 hx

/-- Certified execution of `buildAdjH`: populates `adjH` (`h × h`) in
`≤ 6 * (h * h) + 20 * n + 26 * m + 12` steps, preserving all memory `< 4 + 6n + 2m` and
`>= 4 + 6n + 2m + h*h`. -/
theorem exec_buildAdjH {r w n Δ B : ℕ} (u : Data (totalRegs r)) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj]
    (hfit_mem : Fits w (4 + 6 * n + 2 * G.edgeFinset.card +
      (hiVerts G Δ).length * (hiVerts G Δ).length + 2))
    (hFix : FixedRegs n G.edgeFinset.card Δ B (hiVerts G Δ).length u)
    (hmDeg : ∀ a : Fin n, u.mem (4 + n + a.val) = csrDeg G a)
    (hmOff : ∀ a : Fin n, u.mem (4 + 2 * n + a.val) = csrOff G a)
    (hmNbrs : ∀ a : Fin n, ∀ k (hk : k < csrDeg G a),
      u.mem (4 + 3 * n + csrOff G a + k) = (csrNbrs G a)[k]'(by rw [csrNbrs_length]; exact hk))
    (hmIdx : ∀ a : Fin n, u.mem (4 + 4 * n + 2 * G.edgeFinset.card + a.val) =
      if Δ < csrDeg G a then hiPrefix G Δ a.val else n) :
    let h := (hiVerts G Δ).length
    let m := G.edgeFinset.card
    ∃ v : Data (totalRegs r),
      ExecWithin w buildAdjH u v (6 * (h * h) + 20 * n + 26 * m + 12) ∧
      FixedRegs n m Δ B h v ∧ v.regs rOut = u.regs rOut ∧
      (∀ a, a < 4 + 6 * n + 2 * m ∨ 4 + 6 * n + 2 * m + h * h ≤ a → v.mem a = u.mem a) ∧
      (∀ a b : Fin h,
        v.mem (4 + 6 * n + 2 * m + a.val * h + b.val) =
          let _ := Classical.decRel G.Adj
          if G.Adj ((hiVerts G Δ)[a.val]'a.isLt) ((hiVerts G Δ)[b.val]'b.isLt) then 1 else 0) := by
  classical
  intro h m
  have hh_def : h = (hiVerts G Δ).length := rfl
  have hm_def : m = G.edgeFinset.card := rfl
  have hn_le_h : h ≤ n := by
    dsimp only [h]; unfold hiVerts
    exact (List.length_filter_le _ _).trans_eq List.length_finRange
  let adjHBase := 4 + 6 * n + 2 * m
  have hfit_adjH : Fits w (adjHBase + h * h + 2) := by
    dsimp only [adjHBase, h, m]; exact hfit_mem
  let ZInv (i : ℕ) (p : Data (totalRegs r)) : Prop :=
    FixedRegs n m Δ B h p ∧ p.regs rOut = u.regs rOut ∧
    (∀ a, a < adjHBase ∨ adjHBase + h * h ≤ a → p.mem a = u.mem a) ∧
    (∀ k < i, p.mem (adjHBase + k) = 0)
  have hZ_step : ∀ p, ZInv (p.regs rI) p → p.regs rI < h * h →
      ∃ q, ExecWithin w zeroAdjBody p q 4 ∧ ZInv (p.regs rI + 1) q ∧ q.regs rI = p.regs rI + 1 := by
    intro p ⟨hpFix, hpOut, hpPres, hpZero⟩ hi_lt
    set iVal := p.regs rI
    have hpI : p.regs rI = iVal := rfl
    have hfAddr : Fits w (adjHBase + iVal) := hfit_adjH.of_le (by omega)
    have hfI1 : Fits w (iVal + 1) := hfit_adjH.of_le (by omega)
    refine WP.exists_execWithin ?_
    unfold zeroAdjBody
    wram_exec [hpFix.hrAdjH, hpI, hpFix.hr0, hpFix.hr1, hfAddr, hfI1]
    refine ⟨⟨by simpa [FixedRegs.set_scratch_iff, FixedRegs.write_iff] using hpFix,
      by wram_simp [hpOut], ?_, ?_⟩, by wram_simp⟩
    · intro a ha; wram_simp [Data.write_mem]
      rw [Function.update_of_ne (show a ≠ adjHBase + iVal by rcases ha with h1 | h2 <;> omega),
        hpPres a ha]
    · intro k hk; wram_simp [Data.write_mem]
      by_cases hki : k = iVal
      · subst hki; simp [adjHBase]
      · rw [Function.update_of_ne (show adjHBase + k ≠ adjHBase + iVal by omega)]
        exact hpZero k (by omega)
  have hZ0 : ∃ q0, ExecWithin w (ram[ rI ← #0 ] : Code .standard (totalRegs r)) u q0 1 ∧
      ZInv 0 q0 ∧ q0.regs rI = 0 := by
    refine WP.exists_execWithin ?_; wram_exec []
    exact ⟨⟨by simpa [FixedRegs.set_scratch_iff] using hFix, by wram_simp,
      fun _ _ => rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩, by wram_simp⟩
  obtain ⟨q0, eq0, hq0, hq0I⟩ := hZ0
  have hq0_le : q0.regs rI ≤ h * h := by rw [hq0I]; exact Nat.zero_le _
  obtain ⟨q1, eq1, hq1⟩ :=
    ExecWithin.loop_count ZInv (fun _ hp => hp.1.hrHH) hZ_step hq0_le (by rw [hq0I]; exact hq0)
  have h1Fix := hq1.1.1; have h1Out := hq1.1.2.1
  have h1Pres := hq1.1.2.2.1; have h1Zero := hq1.1.2.2.2
  have h1Adj0 : ∀ a b : Fin h, q1.mem (adjHBase + a.val * h + b.val) = 0 := fun a b => by
    have hlt : a.val * h + b.val < h * h := by
      have ha1 : (a.val + 1) * h ≤ h * h := Nat.mul_le_mul_right h a.isLt
      rw [Nat.add_mul, Nat.one_mul] at ha1; have := b.isLt; omega
    rw [Nat.add_assoc]; exact h1Zero _ hlt
  let FInv (uLim : ℕ) (p : Data (totalRegs r)) : Prop :=
    FixedRegs n m Δ B h p ∧ p.regs rOut = u.regs rOut ∧
    (∀ a, a < adjHBase ∨ adjHBase + h * h ≤ a → p.mem a = u.mem a) ∧
    (∀ a b : Fin h, p.mem (adjHBase + a.val * h + b.val) ≤ 1) ∧
    (∀ a b : Fin h, p.mem (adjHBase + a.val * h + b.val) = 1 ↔
      ((hiVerts G Δ)[a.val]'a.isLt).val < uLim ∧
        G.Adj ((hiVerts G Δ)[a.val]'a.isLt) ((hiVerts G Δ)[b.val]'b.isLt))
  let degAt (uVal : ℕ) : ℕ := if h : uVal < n then csrDeg G ⟨uVal, h⟩ else 0
  have hF_step : ∀ p, FInv (p.regs rU) p → p.regs rU < n →
      ∃ (v : Data (totalRegs r)) (t : ℕ),
        ExecWithin w fillAdjOuter p v t ∧ t ≤ 17 + 13 * degAt (p.regs rU) ∧
        FInv (p.regs rU + 1) v ∧ v.regs rU = p.regs rU + 1 := by
    intro p ⟨hpFix, hpOut, hpPres, hpLe, hpIff⟩ hu_lt
    set uVal := p.regs rU
    have hpU : p.regs rU = uVal := rfl
    let ui : Fin n := ⟨uVal, hu_lt⟩
    have hdeg_eq : degAt uVal = csrDeg G ui := by simp [degAt, hu_lt, ui]
    have hfIdxU : Fits w (4 + 4 * n + 2 * m + uVal) := hfit_adjH.of_le (by dsimp [adjHBase]; omega)
    have hfU1 : Fits w (uVal + 1) := hfit_adjH.of_le (by dsimp [adjHBase]; omega)
    have hrIdxU : p.mem (4 + 4 * n + 2 * m + uVal) =
        if Δ < csrDeg G ui then hiPrefix G Δ uVal else n := by
      rw [hpPres _ (Or.inl (by dsimp [adjHBase]; omega))]; exact hmIdx ui
    by_cases hgt : Δ < csrDeg G ui
    · obtain ⟨hhu_lt, hhu_eq⟩ := hiVerts_getElem_hiPrefix G Δ ui hgt
      let aU : Fin h := ⟨hiPrefix G Δ uVal, hhu_lt⟩
      have haU_vert : (hiVerts G Δ)[aU.val]'aU.isLt = ui := hhu_eq
      have hidx_val : p.mem (4 + 4 * n + 2 * m + uVal) = aU.val := by simp [hrIdxU, hgt, aU]
      have hrOffU : p.mem (4 + 2 * n + uVal) = csrOff G ui := by
        rw [hpPres _ (Or.inl (by dsimp [adjHBase]; omega))]; exact hmOff ui
      have hrDegU : p.mem (4 + n + uVal) = csrDeg G ui := by
        rw [hpPres _ (Or.inl (by dsimp [adjHBase]; omega))]; exact hmDeg ui
      have haU_h : aU.val * h ≤ h * h := by
        have := Nat.mul_le_mul_right h (le_of_lt aU.isLt); omega
      have hof_le : csrOff G ui + csrDeg G ui ≤ 2 * m := csrOff_add_deg_le G ui
      have hfOffU : Fits w (4 + 3 * n + csrOff G ui) :=
        hfit_adjH.of_le (by dsimp [adjHBase]; omega)
      have hfRow : Fits w (adjHBase + aU.val * h) := hfit_adjH.of_le (by omega)
      have hS : ∃ pS, ExecWithin w fillAdjOuterSetup p pS 2 ∧
          FixedRegs n m Δ B h pS ∧ pS.regs rOut = u.regs rOut ∧ pS.regs rU = uVal ∧
          pS.regs rHU = aU.val ∧ pS.mem = p.mem := by
        refine WP.exists_execWithin ?_
        unfold fillAdjOuterSetup
        wram_exec [hpFix.hrIdxH, hpU, hidx_val, hfIdxU]
        exact ⟨by simpa [FixedRegs.set_scratch_iff] using hpFix, by wram_simp [hpOut],
          by wram_simp [hpU], by wram_simp, rfl⟩
      obtain ⟨pS, epS, hSFix, hSOut, hSU, hSHU, hSMem⟩ := hS
      have hSOffU : pS.mem (4 + 2 * n + uVal) = csrOff G ui := by rw [hSMem]; exact hrOffU
      have hSDegU : pS.mem (4 + n + uVal) = csrDeg G ui := by rw [hSMem]; exact hrDegU
      have hp0 : ∃ p0, ExecWithin w fillAdjOuterThenPrep pS p0 8 ∧
          FixedRegs n m Δ B h p0 ∧ p0.regs rOut = u.regs rOut ∧ p0.regs rU = uVal ∧
          p0.regs rHU = aU.val ∧ p0.regs rTmp = adjHBase + aU.val * h ∧
          p0.regs rOffU = 4 + 3 * n + csrOff G ui ∧ p0.regs rDegU = csrDeg G ui ∧
          p0.regs rI = 0 ∧ p0.mem = p.mem := by
        have hfDegU : Fits w (4 + n + uVal) := hfit_adjH.of_le (by dsimp [adjHBase]; omega)
        have hfOffAddr : Fits w (4 + 2 * n + uVal) := hfit_adjH.of_le (by dsimp [adjHBase]; omega)
        have hfAuH : Fits w (aU.val * h) := hfit_adjH.of_le (by omega)
        refine WP.exists_execWithin ?_
        unfold fillAdjOuterThenPrep
        wram_exec [hSFix.hrH, hSHU, hSFix.hrAdjH, hSFix.hrOff, hSU, hSOffU,
          hSFix.hrNbrs, hSFix.hrDeg, hSDegU, hfDegU, hfOffAddr, hfAuH, hfRow, hfOffU]
        exact ⟨by simpa [FixedRegs.set_scratch_iff] using hSFix, by wram_simp [hSOut],
          by wram_simp [hSU], by wram_simp [hSHU], by dsimp only [adjHBase]; wram_simp,
          by wram_simp, by wram_simp, by wram_simp, hSMem⟩
      obtain ⟨p0, ep0, h0Fix, h0Out, h0U, h0HU, h0Tmp, h0OffU, h0DegU, h0I, h0Mem⟩ := hp0
      let IInv (iLim : ℕ) (q : Data (totalRegs r)) : Prop :=
        FixedRegs n m Δ B h q ∧ q.regs rOut = u.regs rOut ∧ q.regs rU = uVal ∧
        q.regs rHU = aU.val ∧ q.regs rTmp = adjHBase + aU.val * h ∧
        q.regs rOffU = 4 + 3 * n + csrOff G ui ∧ q.regs rDegU = csrDeg G ui ∧
        (∀ a, a < adjHBase ∨ adjHBase + h * h ≤ a → q.mem a = u.mem a) ∧
        (∀ a b : Fin h, q.mem (adjHBase + a.val * h + b.val) ≤ 1) ∧
        (∀ a b : Fin h, q.mem (adjHBase + a.val * h + b.val) = 1 ↔
          (((hiVerts G Δ)[a.val]'a.isLt).val < uVal ∧
              G.Adj ((hiVerts G Δ)[a.val]'a.isLt) ((hiVerts G Δ)[b.val]'b.isLt)) ∨
          (a = aU ∧ ∃ k < iLim, ∃ hk : k < csrDeg G ui,
            (csrNbrs G ui)[k]'(by rw [csrNbrs_length]; exact hk) =
              ((hiVerts G Δ)[b.val]'b.isLt).val))
      have hI_step : ∀ q, IInv (q.regs rI) q → q.regs rI < csrDeg G ui →
          ∃ q', ExecWithin w fillAdjInner q q' 11 ∧ IInv (q.regs rI + 1) q' ∧
            q'.regs rI = q.regs rI + 1 := by
        intro q ⟨hqFix, hqOut, hqU, hqHU, hqTmp, hqOffU, hqDegU, hqPres, hqLe, hqIff⟩ hk_lt
        set kVal := q.regs rI
        have hqI : q.regs rI = kVal := rfl
        have hk_nbr : kVal < (csrNbrs G ui).length := by rw [csrNbrs_length]; exact hk_lt
        have hrNbr : q.mem (4 + 3 * n + csrOff G ui + kVal) =
            (csrNbrs G ui)[kVal]'hk_nbr := by
          rw [hqPres _ (Or.inl (by dsimp [adjHBase]; omega))]; exact hmNbrs ui kVal hk_lt
        have hmem_in : (csrNbrs G ui)[kVal]'hk_nbr ∈ csrNbrs G ui :=
          List.getElem_mem hk_nbr
        obtain ⟨vi, hviEq, hviAdj⟩ := (mem_csrNbrs G ui _).mp hmem_in
        have hfKAddr : Fits w (4 + 3 * n + csrOff G ui + kVal) :=
          hfit_adjH.of_le (by dsimp [adjHBase]; omega)
        have hfIdxV : Fits w (4 + 4 * n + 2 * m + vi.val) :=
          hfit_adjH.of_le (by have := vi.isLt; dsimp [adjHBase]; omega)
        have hfK1 : Fits w (kVal + 1) := hfit_adjH.of_le (by dsimp [adjHBase]; omega)
        have hrIdxV : q.mem (4 + 4 * n + 2 * m + vi.val) =
            if Δ < csrDeg G vi then hiPrefix G Δ vi.val else n := by
          rw [hqPres _ (Or.inl (by have := vi.isLt; dsimp [adjHBase]; omega))]; exact hmIdx vi
        by_cases hgtV : Δ < csrDeg G vi
        · obtain ⟨hbV_lt, hbV_eq⟩ := hiVerts_getElem_hiPrefix G Δ vi hgtV
          let bV : Fin h := ⟨hiPrefix G Δ vi.val, hbV_lt⟩
          have haU_bV_lt : aU.val * h + bV.val < h * h := by
            have ha1 : (aU.val + 1) * h ≤ h * h := Nat.mul_le_mul_right h aU.isLt
            rw [Nat.add_mul, Nat.one_mul] at ha1; have := bV.isLt; omega
          have hfCell : Fits w (adjHBase + aU.val * h + bV.val) := hfit_adjH.of_le (by omega)
          have hidxV_val : q.mem (4 + 4 * n + 2 * m + vi.val) = bV.val := by
            simp [hrIdxV, hgtV, bV]
          have hmemV : q.mem (4 + 4 * n + 2 * m + (csrNbrs G ui)[kVal]'hk_nbr) = bV.val := by
            rw [← hviEq]; exact hidxV_val
          have hfIdxV' : Fits w (4 + 4 * n + 2 * m + (csrNbrs G ui)[kVal]'hk_nbr) :=
            hviEq ▸ hfIdxV
          have hbV_lt_n : bV.val < n := lt_of_lt_of_le bV.isLt hn_le_h
          refine WP.exists_execWithin ?_
          unfold fillAdjInner
          wram_exec [hqOffU, hqI, hrNbr, hmemV, hqFix.hrIdxH, hqFix.hrN,
            hbV_lt_n, hqTmp, hqFix.hr1, hfKAddr, hfIdxV', hfCell, hfK1]
          refine ⟨⟨by simpa [FixedRegs.set_scratch_iff, FixedRegs.write_iff] using hqFix,
            by wram_simp [hqOut], by wram_simp [hqU], by wram_simp [hqHU], by wram_simp [hqTmp],
            by wram_simp [hqOffU], by wram_simp [hqDegU], ?_, ?_, ?_⟩, by wram_simp⟩
          · intro a ha; wram_simp [Data.write_mem, Function.update_apply, hqTmp]
            split_ifs with heq
            · exfalso; rcases ha with h1 | h2 <;> omega
            · exact hqPres a ha
          · intro a b; wram_simp [Data.write_mem, Function.update_apply]
            split_ifs <;> [omega; exact hqLe a b]
          · intro a b; wram_simp [Data.write_mem, Function.update_apply, hqTmp]
            by_cases hab : a = aU ∧ b = bV
            · rcases hab with ⟨rfl, rfl⟩
              simp only [↓reduceIte]
              exact ⟨fun _ => Or.inr ⟨trivial, kVal, Nat.lt_succ_self _, hk_lt,
                hviEq.symm.trans (congrArg Fin.val hbV_eq.symm)⟩, fun _ => trivial⟩
            · have hne_cell : adjHBase + a.val * h + b.val ≠ adjHBase + aU.val * h + bV.val := by
                intro heq
                have hsub : aU.val * h + bV.val = a.val * h + b.val := by omega
                have hh_pos : 0 < h := Nat.zero_lt_of_lt aU.isLt
                have hdiv : (bV.val + aU.val * h) / h = (b.val + a.val * h) / h :=
                  congrArg (· / h) (by omega)
                have hmod : (bV.val + aU.val * h) % h = (b.val + a.val * h) % h :=
                  congrArg (· % h) (by omega)
                rw [Nat.add_mul_div_right _ _ hh_pos, Nat.add_mul_div_right _ _ hh_pos,
                  Nat.div_eq_of_lt bV.isLt, Nat.div_eq_of_lt b.isLt] at hdiv
                rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
                  Nat.mod_eq_of_lt bV.isLt, Nat.mod_eq_of_lt b.isLt] at hmod
                exact hab ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
              simp only [hne_cell, ↓reduceIte]
              rw [hqIff a b]
              constructor
              · rintro (h1 | ⟨rfl, k, hk, hkD, hkEq⟩)
                · left; exact h1
                · right; exact ⟨rfl, k, lt_of_lt_of_le hk (Nat.le_succ _), hkD, hkEq⟩
              · rintro (h1 | ⟨rfl, k, hk, hkD, hkEq⟩)
                · left; exact h1
                · by_cases hkK : k = kVal
                  · subst hkK
                    have hbe : b = bV := by
                      rw [← hviEq] at hkEq
                      exact Fin.ext ((hiVerts_nodup G Δ).getElem_inj_iff.mp
                        (Fin.ext (hkEq.symm.trans (congrArg Fin.val hbV_eq).symm)))
                    exact absurd ⟨rfl, hbe⟩ hab
                  · right; exact ⟨rfl, k, by omega, hkD, hkEq⟩
        · have hidxV_val : q.mem (4 + 4 * n + 2 * m + vi.val) = n := by simp [hrIdxV, hgtV]
          have hmemV : q.mem (4 + 4 * n + 2 * m + (csrNbrs G ui)[kVal]'hk_nbr) = n := by
            rw [← hviEq]; exact hidxV_val
          have hfIdxV' : Fits w (4 + 4 * n + 2 * m + (csrNbrs G ui)[kVal]'hk_nbr) :=
            hviEq ▸ hfIdxV
          refine WP.exists_execWithin ?_
          unfold fillAdjInner
          wram_exec [hqOffU, hqI, hrNbr, hmemV, hqFix.hrIdxH, hqFix.hrN,
            Nat.lt_irrefl n, hqTmp, hqFix.hr1, hfKAddr, hfIdxV', hfK1]
          refine ⟨⟨by simpa [FixedRegs.set_scratch_iff] using hqFix,
            by wram_simp [hqOut], by wram_simp [hqU], by wram_simp [hqHU], by wram_simp [hqTmp],
            by wram_simp [hqOffU], by wram_simp [hqDegU], hqPres, hqLe, fun a b => ?_⟩,
            by wram_simp⟩
          wram_simp [Data.set_mem]
          rw [hqIff a b]
          constructor
          · rintro (h1 | ⟨rfl, k, hk, hkD, hkEq⟩)
            · left; exact h1
            · right; exact ⟨rfl, k, lt_of_lt_of_le hk (Nat.le_succ _), hkD, hkEq⟩
          · rintro (h1 | ⟨rfl, k, hk, hkD, hkEq⟩)
            · left; exact h1
            · by_cases hkK : k = kVal
              · subst hkK
                have hmemB : (hiVerts G Δ)[b.val]'b.isLt ∈ hiVerts G Δ := List.getElem_mem b.isLt
                have hgtB : Δ < csrDeg G ((hiVerts G Δ)[b.val]'b.isLt) :=
                  (mem_hiVerts_iff G Δ _).mp hmemB
                have hveq : vi = (hiVerts G Δ)[b.val]'b.isLt := Fin.ext (hviEq.trans hkEq)
                exact absurd (hveq ▸ hgtB) hgtV
              · right; exact ⟨rfl, k, by omega, hkD, hkEq⟩
      have hI0 : IInv (p0.regs rI) p0 := by
        rw [h0I]
        exact ⟨h0Fix, h0Out, h0U, h0HU, h0Tmp, h0OffU, h0DegU,
          fun a ha => h0Mem ▸ hpPres a ha, fun a b => h0Mem ▸ hpLe a b,
          fun a b => by
            rw [h0Mem, hpIff a b]
            exact ⟨fun h1 => Or.inl h1, fun h1 => h1.elim id fun ⟨_, k, hk, _⟩ => by omega⟩⟩
      have h0I_le : p0.regs rI ≤ csrDeg G ui := by rw [h0I]; exact Nat.zero_le _
      obtain ⟨q, eq, hq⟩ := ExecWithin.loop_count IInv (fun _ hq => hq.2.2.2.2.2.2.1) hI_step
        h0I_le hI0
      rcases hq.1 with ⟨hqFix, hqOut, hqU, hqHU, hqTmp, hqOffU, hqDegU, hqPres, hqLe, hqIff⟩
      have hinc : ∃ v, ExecWithin w (ram[ rU ← rU + rOne ] : Code .standard (totalRegs r)) q v 1 ∧
          FInv (uVal + 1) v ∧ v.regs rU = uVal + 1 := by
        refine WP.exists_execWithin ?_
        wram_exec [hqU, hqFix.hr1, hfU1]
        refine ⟨⟨by simpa [FixedRegs.set_scratch_iff] using hqFix,
          by wram_simp [hqOut], hqPres, hqLe, fun a b => ?_⟩, by wram_simp⟩
        wram_simp [Data.set_mem]; rw [hqIff a b]
        by_cases ha : a = aU
        · subst ha; simp only [haU_vert, ui, true_and]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨k, hk, hkD, hkEq⟩)
            · exact ⟨Nat.lt_succ_self _, h2⟩
            · have hmemK := List.getElem_mem
                (by rw [csrNbrs_length]; exact hkD : k < (csrNbrs G ui).length)
              rw [hkEq] at hmemK
              obtain ⟨vj, hvjEq, hvjAdj⟩ := (mem_csrNbrs G ui _).mp hmemK
              have hvj : vj = (hiVerts G Δ)[b.val]'b.isLt := Fin.ext hvjEq
              exact ⟨Nat.lt_succ_self _, hvj ▸ hvjAdj⟩
          · rintro ⟨_, hAdj⟩
            right
            obtain ⟨k, hkLen, hkEq⟩ := List.mem_iff_getElem.mp
              ((mem_csrNbrs G ui _).mpr ⟨(hiVerts G Δ)[b.val]'b.isLt, rfl, hAdj⟩)
            have hkD : k < csrDeg G ui := by rw [← csrNbrs_length]; exact hkLen
            exact ⟨k, hkD, hkD, hkEq⟩
        · have hneVert : ((hiVerts G Δ)[a.val]'a.isLt).val ≠ uVal := by
            intro heq
            have hveq : (hiVerts G Δ)[a.val]'a.isLt = ui := Fin.ext heq
            exact ha (Fin.ext ((hiVerts_nodup G Δ).getElem_inj_iff.mp
              (hveq.trans haU_vert.symm)))
          simp only [ha, false_and, or_false, Nat.lt_succ_iff]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨le_of_lt h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨lt_of_le_of_ne h1 hneVert, h2⟩
      obtain ⟨v, ev, hv, hvU⟩ := hinc
      have hcond : (Cond.lt rHU rN).Holds pS := by
        simp only [Cond.holds_lt, hSHU, hSFix.hrN]
        exact lt_of_lt_of_le aU.isLt hn_le_h
      have hthen : ExecWithin w fillAdjOuterThen pS q
          (8 + ((csrDeg G ui - p0.regs rI) * (11 + 2) + 2)) := by
        unfold fillAdjOuterThen
        exact ep0.seq eq
      have ep1 : ExecWithin w fillAdjOuter p v
          (2 + (8 + ((csrDeg G ui - 0) * (11 + 2) + 2) + 1 + 1)) := by
        unfold fillAdjOuter
        rw [h0I] at hthen
        exact epS.seq ((ExecWithin.branch_pos hcond hthen).seq ev)
      refine ⟨v, _, ep1, ?_, hv, hvU⟩
      rw [hdeg_eq]; omega
    · have hidx_val : p.mem (4 + 4 * n + 2 * m + uVal) = n := by simp [hrIdxU, hgt]
      have hskip : ∃ v, ExecWithin w fillAdjOuter p v 6 ∧
          FInv (uVal + 1) v ∧ v.regs rU = uVal + 1 := by
        refine WP.exists_execWithin ?_
        unfold fillAdjOuter fillAdjOuterSetup
        wram_exec [hpFix.hrIdxH, hpU, hidx_val, hpFix.hrN, hpFix.hr1, hfIdxU, hfU1]
        refine ⟨⟨by simpa [FixedRegs.set_scratch_iff] using hpFix, by wram_simp [hpOut],
          hpPres, hpLe, fun a b => ?_⟩, by wram_simp⟩
        wram_simp [Data.set_mem]; rw [hpIff a b]
        have hneVert : ((hiVerts G Δ)[a.val]'a.isLt).val ≠ uVal := fun heq => by
          have hgtA : Δ < csrDeg G ((hiVerts G Δ)[a.val]'a.isLt) :=
            (mem_hiVerts_iff G Δ _).mp (List.getElem_mem a.isLt)
          rw [show (hiVerts G Δ)[a.val]'a.isLt = ui from Fin.ext heq] at hgtA
          exact hgt hgtA
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨Nat.lt_succ_of_lt h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) hneVert, h2⟩
      obtain ⟨v, ev, hv, hvU⟩ := hskip
      exact ⟨v, 6, ev, by omega, hv, hvU⟩
  have hF_0 : ∃ p0, ExecWithin w (ram[ rU ← #0 ] : Code .standard (totalRegs r)) q1 p0 1 ∧
      FInv 0 p0 ∧ p0.regs rU = 0 := by
    refine WP.exists_execWithin ?_; wram_exec []
    exact ⟨⟨by simpa [FixedRegs.set_scratch_iff] using h1Fix, by wram_simp [h1Out],
      h1Pres, fun a b => by wram_simp [Data.set_mem]; rw [h1Adj0 a b]; omega,
      fun a b => by
        wram_simp [Data.set_mem]; rw [h1Adj0 a b]
        exact ⟨fun h0 => by omega, fun ⟨h0, _⟩ => h0.elim⟩⟩,
      by wram_simp⟩
  obtain ⟨p0, epU0, hF0, hp0U⟩ := hF_0
  obtain ⟨v, ev, hvInv, _⟩ :=
    loop_count_sum FInv (fun i => 17 + 13 * degAt i) (fun _ hp => hp.1.hrN) hF_step hp0U hF0
  have hsum_deg : ∑ i ∈ Finset.range n, degAt i = 2 * m := by
    have h1 : ∑ i ∈ Finset.range n, degAt i = ∑ x : Fin n, csrDeg G x := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < n then csrDeg G ⟨i, h⟩ else 0) n]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [x.isLt]
    rw [h1, sum_csrDeg G]
  have hsum_bound : (∑ i ∈ Finset.range n, (17 + 13 * degAt i + 2)) + 2 = 19 * n + 26 * m + 2 := by
    have hsep : ∑ i ∈ Finset.range n, (17 + 13 * degAt i + 2) =
        (∑ _i ∈ Finset.range n, 19) + 13 * (∑ i ∈ Finset.range n, degAt i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by omega
    rw [hsep, Finset.sum_const, Finset.card_range, smul_eq_mul, hsum_deg]
    omega
  obtain ⟨hvFix, hvOut, hvPres, hvLe, hvIff⟩ := hvInv
  unfold buildAdjH
  refine ⟨v, (eq0.seq (eq1.seq (epU0.seq ev))).mono ?_, hvFix, hvOut, hvPres, fun a b => ?_⟩
  · rw [hq0I, Nat.sub_zero, hsum_bound]; omega
  · have ha_lt := ((hiVerts G Δ)[a.val]'a.isLt).isLt
    by_cases hadj : G.Adj ((hiVerts G Δ)[a.val]'a.isLt) ((hiVerts G Δ)[b.val]'b.isLt)
    · simp only [hadj, ↓reduceIte]
      exact (hvIff a b).mpr ⟨ha_lt, hadj⟩
    · simp only [hadj, ↓reduceIte]
      have hle : v.mem (4 + 6 * n + 2 * m + a.val * h + b.val) ≤ 1 := hvLe a b
      have hne : v.mem (4 + 6 * n + 2 * m + a.val * h + b.val) ≠ 1 := fun h1 =>
        hadj ((hvIff a b).mp h1).2
      omega

end SparseNWT

end Papers.arxiv_2605_08588
