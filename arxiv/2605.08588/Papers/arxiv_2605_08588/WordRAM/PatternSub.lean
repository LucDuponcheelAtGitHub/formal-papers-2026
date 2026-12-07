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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM Section 4 Extension: Larger Subgraph Patterns Building Blocks (`PatternSub`)

Provides the Word-RAM input encoding, combinatorial blowup graph bridge, frequency bound, and
core decoding/validation subroutines for **Section 4 — Larger Subgraph Patterns**
(`main.tex:527-532`):

* **`encodePatternNWT n k G wt H`**, **`init_encodePatternNWT`**: flat encoding
  `[n, k] ++ wtEnc ++ adjG ++ adjH`.
* **`decodeTuple`**, **`decodeTuple_equiv`**: explicit base-`n` bijection
  `Fin (n ^ q) ≃ (Fin q → Fin n)`.
* **`blowupSimpleGraph`**, **`blowupWt`**, **`hasTargetTriangle_blowup_iff`**: reduces the
  balanced tripartite blowup `patternBlowupTripartite G H fixed` to a `3 * m`-vertex simple-graph
  `UnsignedNWT` instance (`m = n ^ (k / 3)`) with disjoint part-weight intervals `[0, M)`,
  `[4M, 5M)`, `[16M, 17M)` (`M = 2 k B + 1`), guaranteeing `weightFreq wt'' w ≤ m` and total
  matrix-multiplication cost `≤ 9 * mm.time m` per choice of `fixed`.
* **`PatternNWT.parseAndShift`**, **`PatternNWT.decodeTup`**, **`PatternNWT.checkFixed`**:
  certified Word-RAM building blocks for `PatternNWT.code`.
-/

public section

namespace Papers.arxiv_2605_08588

open Cslib.WordRAM

/-! ### 1. Word-RAM Encoding of Node-Weighted `H`-Subgraph Detection -/

/-- Flat Word-RAM encoding of an `n`-vertex signed node-weighted host graph `(G, wt)` together
with a `k`-vertex pattern graph `H`:
* `mem[0]` = `2 + n + n * n + k * k` (input length header set by `Data.init`),
* `mem[1]` = `n`,
* `mem[2]` = `k`,
* `mem[3 + v]` = `Signed.encode (wt v)` for `v < n`,
* `mem[3 + n + u * n + v]` = `if G.Adj u v then 1 else 0` for `u, v < n`,
* `mem[3 + n + n * n + a * k + b]` = `if H.Adj a b then 1 else 0` for `a, b < k`. -/
@[expose] noncomputable def encodePatternNWT (n k : ℕ) (G : SimpleGraph (Fin n))
    (wt : Fin n → ℤ) (H : SimpleGraph (Fin k)) : List ℕ :=
  let _ := Classical.decRel G.Adj
  let _ := Classical.decRel H.Adj
  [n, k] ++
    (List.finRange n).map (fun v => Signed.encode (wt v)) ++
    ((List.finRange n).flatMap fun u =>
      (List.finRange n).map fun v => if G.Adj u v then 1 else 0) ++
    ((List.finRange k).flatMap fun a =>
      (List.finRange k).map fun b => if H.Adj a b then 1 else 0)

private theorem getElem_flatMap_finRange2 {n : ℕ} (f : Fin n → Fin n → ℕ)
    (u v : Fin n) :
    ((List.finRange n).flatMap fun a =>
        (List.finRange n).map fun b => f a b)[u.val * n + v.val]? =
      some (f u v) := by
  have hsplit : List.finRange n =
      (List.finRange n).take u.val ++ u :: (List.finRange n).drop (u.val + 1) := by
    have htd := List.take_append_drop u.val (List.finRange n)
    rw [List.drop_eq_getElem_cons (by simp [u.isLt]), List.getElem_finRange] at htd
    exact htd.symm
  conv_lhs =>
    arg 1; arg 2; rw [hsplit]
  rw [List.flatMap_append, List.flatMap_cons]
  have hlen : (((List.finRange n).take u.val).flatMap fun a =>
      (List.finRange n).map fun b => f a b).length = u.val * n := by
    rw [List.length_flatMap]
    simp only [List.length_map, List.length_finRange, List.map_const', List.sum_replicate,
      smul_eq_mul, List.length_take, Nat.min_eq_left (Nat.le_of_lt u.isLt)]
  rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simp [v.isLt])]
  simp [v.isLt]

theorem encodePatternNWT_length (n k : ℕ) (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ)
    (H : SimpleGraph (Fin k)) :
    (encodePatternNWT n k G wt H).length = 2 + n + n * n + k * k := by
  unfold encodePatternNWT
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
    List.length_finRange, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]

/-- Exact initial memory specification of `Data.init (encodePatternNWT n k G wt H)`. -/
theorem init_encodePatternNWT {r : ℕ} (n k : ℕ) (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ)
    (H : SimpleGraph (Fin k)) :
    let d : Data r := Data.init (encodePatternNWT n k G wt H)
    d.mem 0 = 2 + n + n * n + k * k ∧
    d.mem 1 = n ∧
    d.mem 2 = k ∧
    (∀ v : Fin n, d.mem (3 + v.val) = Signed.encode (wt v)) ∧
    (∀ u v : Fin n, d.mem (3 + n + u.val * n + v.val) =
      let _ := Classical.decRel G.Adj; if G.Adj u v then 1 else 0) ∧
    (∀ a b : Fin k, d.mem (3 + n + n * n + a.val * k + b.val) =
      let _ := Classical.decRel H.Adj; if H.Adj a b then 1 else 0) := by
  intro d
  have hl := encodePatternNWT_length n k G wt H
  have hd : ∀ i, d.mem i =
      if h : i = 0 then (encodePatternNWT n k G wt H).length
      else (encodePatternNWT n k G wt H).getD (i - 1) 0 := by
    intro i; simp [d, Data.init]
  have hget : ∀ (j : ℕ) (hj : j < (encodePatternNWT n k G wt H).length),
      d.mem (j + 1) = (encodePatternNWT n k G wt H)[j] := by
    intro j hj; simp [hd, hj]
  refine ⟨by simp [hd, hl], by simpa [encodePatternNWT] using hget 0 (by omega),
    by simpa [encodePatternNWT] using hget 1 (by omega), ?_, ?_, ?_⟩
  · intro v
    have h1 := hget (2 + v.val) (by omega)
    rw [show 2 + v.val + 1 = 3 + v.val by omega] at h1
    rw [h1]
    have hget? : (encodePatternNWT n k G wt H)[2 + v.val]? = some (Signed.encode (wt v)) := by
      unfold encodePatternNWT
      simp only [List.append_assoc]
      rw [show 2 + v.val = ([n, k] : List ℕ).length + v.val by simp,
        List.getElem?_append_right (by simp), Nat.add_sub_cancel_left,
        List.getElem?_append_left (by simp [v.isLt])]
      simp [v.isLt]
    exact Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hget?)
  · intro u v
    have huv_lt : u.val * n + v.val < n * n := by
      have hu1 : (u.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n u.isLt
      rw [Nat.add_mul, Nat.one_mul] at hu1; have := v.isLt; omega
    have h1 := hget (2 + n + u.val * n + v.val) (by omega)
    rw [show 2 + n + u.val * n + v.val + 1 = 3 + n + u.val * n + v.val by omega] at h1
    rw [h1]
    have hlenG : ((List.finRange n).flatMap fun a =>
        (List.finRange n).map fun b =>
          let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0).length = n * n := by
      rw [List.length_flatMap]
      simp [List.map_const']
    have hget? : (encodePatternNWT n k G wt H)[2 + n + u.val * n + v.val]? =
        some (let _ := Classical.decRel G.Adj; if G.Adj u v then 1 else 0) := by
      unfold encodePatternNWT
      simp only [List.append_assoc]
      rw [show 2 + n + u.val * n + v.val =
          ([n, k] : List ℕ).length + (n + (u.val * n + v.val)) by simp; omega,
        List.getElem?_append_right (by simp), Nat.add_sub_cancel_left,
        List.getElem?_append_right (by simp)]
      simp only [List.length_map, List.length_finRange, Nat.add_sub_cancel_left]
      rw [List.getElem?_append_left (by rw [hlenG]; exact huv_lt)]
      exact getElem_flatMap_finRange2 _ u v
    exact Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hget?)
  · intro a b
    have hab_lt : a.val * k + b.val < k * k := by
      have ha1 : (a.val + 1) * k ≤ k * k := Nat.mul_le_mul_right k a.isLt
      rw [Nat.add_mul, Nat.one_mul] at ha1; have := b.isLt; omega
    have h1 := hget (2 + n + n * n + a.val * k + b.val) (by omega)
    rw [show 2 + n + n * n + a.val * k + b.val + 1 = 3 + n + n * n + a.val * k + b.val by omega]
      at h1
    rw [h1]
    have hlenG : ((List.finRange n).flatMap fun u =>
        (List.finRange n).map fun v =>
          let _ := Classical.decRel G.Adj; if G.Adj u v then 1 else 0).length = n * n := by
      rw [List.length_flatMap]; simp [List.map_const']
    have hget? : (encodePatternNWT n k G wt H)[2 + n + n * n + a.val * k + b.val]? =
        some (let _ := Classical.decRel H.Adj; if H.Adj a b then 1 else 0) := by
      unfold encodePatternNWT
      simp only [List.append_assoc]
      rw [show 2 + n + n * n + a.val * k + b.val =
          ([n, k] : List ℕ).length + (n + (n * n + (a.val * k + b.val))) by simp; omega,
        List.getElem?_append_right (by simp), Nat.add_sub_cancel_left,
        List.getElem?_append_right (by simp)]
      simp only [List.length_map, List.length_finRange, Nat.add_sub_cancel_left]
      rw [List.getElem?_append_right (by rw [hlenG]; omega), hlenG, Nat.add_sub_cancel_left]
      exact getElem_flatMap_finRange2 _ a b
    exact Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hget?)

/-! ### 2. Base-`n` Tuple Bijection and Simple-Graph Blowup Bridge -/

/-- Decodes an integer `idx` into a `tLen`-tuple over `Fin n` (`1 ≤ n`) via base-`n` digits. -/
@[expose] def decodeTuple (n tLen : ℕ) (hn : 1 ≤ n) (idx : ℕ) (i : Fin tLen) : Fin n :=
  ⟨(idx / n ^ i.val) % n, Nat.mod_lt _ hn⟩

/-- Encodes a `tLen`-tuple `f : Fin tLen → Fin n` into a natural number `< n ^ tLen`. -/
@[expose] def encodeTuple {n tLen : ℕ} (f : Fin tLen → Fin n) : ℕ :=
  ∑ i : Fin tLen, (f i).val * n ^ i.val

theorem encodeTuple_lt {n : ℕ} (hn : 1 ≤ n) :
    ∀ (tLen : ℕ) (f : Fin tLen → Fin n), encodeTuple f < n ^ tLen
  | 0, _ => by simp [encodeTuple]
  | tLen + 1, f => by
    have ih := encodeTuple_lt hn tLen (fun i => f i.succ)
    have hhead : (f 0).val < n := (f 0).isLt
    have hsum : encodeTuple f = (f 0).val + n * encodeTuple (fun i : Fin tLen => f i.succ) := by
      unfold encodeTuple
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum, pow_succ']
    nlinarith

theorem decodeTuple_encodeTuple {n : ℕ} (hn : 1 ≤ n) :
    ∀ (tLen : ℕ) (f : Fin tLen → Fin n) (i : Fin tLen),
      decodeTuple n tLen hn (encodeTuple f) i = f i := by
  intro tLen
  induction tLen with
  | zero => intro _ i; exact Fin.elim0 i
  | succ tLen ih =>
    intro f i
    have hsum : encodeTuple f = (f 0).val + n * encodeTuple (fun j : Fin tLen => f j.succ) := by
      unfold encodeTuple
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    refine Fin.cases ?_ ?_ i
    · ext
      simp only [decodeTuple, Fin.val_zero, pow_zero, Nat.div_one, hsum,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f 0).isLt]
    · intro j
      have hdiv0 : encodeTuple f / n = encodeTuple (fun r : Fin tLen => f r.succ) := by
        rw [hsum, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt (f 0).isLt, Nat.zero_add]
      ext
      simp only [decodeTuple, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul, hdiv0]
      exact congrArg Fin.val (ih (fun r => f r.succ) j)

theorem encodeTuple_decodeTuple {n : ℕ} (hn : 1 ≤ n) :
    ∀ (tLen idx : ℕ), idx < n ^ tLen →
      encodeTuple (decodeTuple n tLen hn idx) = idx := by
  intro tLen
  induction tLen with
  | zero => intro idx hlt; simp at hlt; simp [encodeTuple, hlt]
  | succ tLen ih =>
    intro idx hlt
    have hq_lt : idx / n < n ^ tLen := by
      rw [pow_succ'] at hlt
      exact Nat.div_lt_of_lt_mul hlt
    have ihq := ih (idx / n) hq_lt
    have hsum : encodeTuple (decodeTuple n (tLen + 1) hn idx) =
        idx % n + n * encodeTuple (decodeTuple n tLen hn (idx / n)) := by
      unfold encodeTuple
      rw [Fin.sum_univ_succ]
      simp only [decodeTuple, Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ,
        pow_succ', ← Nat.div_div_eq_div_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum, ihq, Nat.mod_add_div]

/-- Explicit equivalence `Fin (n ^ tLen) ≃ (Fin tLen → Fin n)` realized by `decodeTuple`. -/
@[expose] def decodeTupleEquiv (n tLen : ℕ) (hn : 1 ≤ n) :
    Fin (n ^ tLen) ≃ (Fin tLen → Fin n) where
  toFun idx := decodeTuple n tLen hn idx.val
  invFun f := ⟨encodeTuple f, encodeTuple_lt hn tLen f⟩
  left_inv idx := Fin.ext (encodeTuple_decodeTuple hn tLen idx.val idx.isLt)
  right_inv f := funext (decodeTuple_encodeTuple hn tLen f)

/-- Simple-graph blowup on `3 * m` vertices (`m = n ^ (k / 3)`) encoding `patternBlowupTripartite`
with parts `0` (`[0, m)`), `1` (`[m, 2m)`), and `2` (`[2m, 3m)`). -/
@[expose] def blowupAdj {n k : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    (H : SimpleGraph (Fin k)) (fixed : Fin (k % 3) → Fin n)
    (u v : Fin (3 * n ^ (k / 3))) : Prop :=
  let m := n ^ (k / 3)
  let tri := patternBlowupTripartite G H fixed
  let pu := u.val / m
  let pv := v.val / m
  let fu := decodeTuple n (k / 3) hn (u.val % m)
  let fv := decodeTuple n (k / 3) hn (v.val % m)
  (pu = 0 ∧ pv = 1 ∧ tri.adjXY fu fv) ∨
  (pu = 1 ∧ pv = 0 ∧ tri.adjXY fv fu) ∨
  (pu = 1 ∧ pv = 2 ∧ tri.adjYZ fu fv) ∨
  (pu = 2 ∧ pv = 1 ∧ tri.adjYZ fv fu) ∨
  (pu = 0 ∧ pv = 2 ∧ tri.adjXZ fu fv) ∨
  (pu = 2 ∧ pv = 0 ∧ tri.adjXZ fv fu)

/-- Simple-graph wrapper for `blowupAdj`. -/
@[expose] def blowupSimpleGraph {n k : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    (H : SimpleGraph (Fin k)) (fixed : Fin (k % 3) → Fin n) :
    SimpleGraph (Fin (3 * n ^ (k / 3))) where
  Adj := blowupAdj hn G H fixed
  symm := ⟨fun _ _ huv => by
    rcases huv with ⟨h1, h2, h⟩ | ⟨h1, h2, h⟩ | ⟨h1, h2, h⟩ | ⟨h1, h2, h⟩ |
      ⟨h1, h2, h⟩ | ⟨h1, h2, h⟩
    · exact Or.inr (Or.inl ⟨h2, h1, h⟩)
    · exact Or.inl ⟨h2, h1, h⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1, h⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1, h⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1, h⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1, h⟩))))⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ |
      ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega⟩

/-- Unsigned shifted vertex weights on `Fin (3 * m)` with disjoint intervals `[0, M)`,
`[4M, 5M)`, `[16M, 17M)` (`M = 2 * k * B + 1`). -/
@[expose] def blowupWt {n k : ℕ} (hn : 1 ≤ n) (wt' : Fin n → ℕ) (B : ℕ)
    (fixed : Fin (k % 3) → Fin n) (u : Fin (3 * n ^ (k / 3))) : ℕ :=
  let m := n ^ (k / 3)
  let M := 2 * k * B + 1
  let f := decodeTuple n (k / 3) hn (u.val % m)
  let s := ∑ i : Fin (k / 3), wt' (f i)
  if u.val / m = 0 then s + ∑ r : Fin (k % 3), wt' (fixed r)
  else if u.val / m = 1 then 4 * M + s
  else 16 * M + s

theorem blowupWt_le {n k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k) {wt' : Fin n → ℕ} {B : ℕ}
    (hwt_le : ∀ v, wt' v ≤ 2 * B) (fixed : Fin (k % 3) → Fin n)
    (u : Fin (3 * n ^ (k / 3))) :
    blowupWt hn wt' B fixed u ≤ 17 * (2 * k * B + 1) := by
  have hs1 : ∑ i : Fin (k / 3), wt' (decodeTuple n (k / 3) hn (u.val % n ^ (k / 3)) i) ≤
      (k / 3) * (2 * B) :=
    (Finset.sum_le_sum fun i _ => hwt_le _).trans_eq (by simp)
  have hs2 : ∑ r : Fin (k % 3), wt' (fixed r) ≤ (k % 3) * (2 * B) :=
    (Finset.sum_le_sum fun r _ => hwt_le _).trans_eq (by simp)
  have hle : k / 3 + k % 3 ≤ k := by omega
  have hm1 : (k / 3 + k % 3) * (2 * B) ≤ k * (2 * B) := Nat.mul_le_mul_right _ hle
  have hm2 : (k / 3) * (2 * B) ≤ k * (2 * B) := Nat.mul_le_mul_right _ (Nat.div_le_self k 3)
  dsimp only [blowupWt]
  split_ifs <;> nlinarith

theorem blowupWt_part0 {n k : ℕ} (hn : 1 ≤ n) (wt' : Fin n → ℕ) (B : ℕ)
    (fixed : Fin (k % 3) → Fin n) (u : Fin (3 * n ^ (k / 3)))
    (hu : u.val / n ^ (k / 3) = 0) :
    blowupWt hn wt' B fixed u =
      (∑ i : Fin (k / 3), wt' (decodeTuple n (k / 3) hn (u.val % n ^ (k / 3)) i)) +
        ∑ r : Fin (k % 3), wt' (fixed r) := by
  dsimp only [blowupWt]
  simp only [hu, ↓reduceIte]

theorem blowupWt_part1 {n k : ℕ} (hn : 1 ≤ n) (wt' : Fin n → ℕ) (B : ℕ)
    (fixed : Fin (k % 3) → Fin n) (u : Fin (3 * n ^ (k / 3)))
    (hu : u.val / n ^ (k / 3) = 1) :
    blowupWt hn wt' B fixed u =
      4 * (2 * k * B + 1) +
        ∑ i : Fin (k / 3), wt' (decodeTuple n (k / 3) hn (u.val % n ^ (k / 3)) i) := by
  dsimp only [blowupWt]
  simp only [hu, Nat.one_ne_zero, ↓reduceIte]

theorem blowupWt_part2 {n k : ℕ} (hn : 1 ≤ n) (wt' : Fin n → ℕ) (B : ℕ)
    (fixed : Fin (k % 3) → Fin n) (u : Fin (3 * n ^ (k / 3)))
    (hu0 : u.val / n ^ (k / 3) ≠ 0) (hu1 : u.val / n ^ (k / 3) ≠ 1) :
    blowupWt hn wt' B fixed u =
      16 * (2 * k * B + 1) +
        ∑ i : Fin (k / 3), wt' (decodeTuple n (k / 3) hn (u.val % n ^ (k / 3)) i) := by
  dsimp only [blowupWt]
  simp only [hu0, hu1, ↓reduceIte]

theorem weightFreq_blowup_le {n k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k) {wt' : Fin n → ℕ} {B : ℕ}
    (hwt_le : ∀ v, wt' v ≤ 2 * B) (fixed : Fin (k % 3) → Fin n) (wVal : ℕ) :
    weightFreq (blowupWt hn wt' B fixed) wVal ≤ n ^ (k / 3) := by
  let m := n ^ (k / 3)
  have hm_pos : 0 < m := Nat.pow_pos hn
  let M := 2 * k * B + 1
  have hs1_lt : ∀ u : Fin (3 * m),
      ∑ i : Fin (k / 3), wt' (decodeTuple n (k / 3) hn (u.val % m) i) < M := fun u => by
    have h1 : ∑ i : Fin (k / 3), wt' (decodeTuple n (k / 3) hn (u.val % m) i) ≤
        (k / 3) * (2 * B) :=
      (Finset.sum_le_sum fun i _ => hwt_le _).trans_eq (by simp)
    have h2 : (k / 3) * (2 * B) ≤ k * (2 * B) := Nat.mul_le_mul_right _ (Nat.div_le_self k 3)
    dsimp only [M]; nlinarith
  have h0_lt : ∀ u : Fin (3 * m), u.val / m = 0 → blowupWt hn wt' B fixed u < M := fun u hu => by
    have h1 : ∑ i : Fin (k / 3), wt' (decodeTuple n (k / 3) hn (u.val % m) i) ≤
        (k / 3) * (2 * B) :=
      (Finset.sum_le_sum fun i _ => hwt_le _).trans_eq (by simp)
    have h2 : ∑ r : Fin (k % 3), wt' (fixed r) ≤ (k % 3) * (2 * B) :=
      (Finset.sum_le_sum fun r _ => hwt_le _).trans_eq (by simp)
    have h3 : (k / 3 + k % 3) * (2 * B) ≤ k * (2 * B) := Nat.mul_le_mul_right _ (by omega)
    rw [blowupWt_part0 hn wt' B fixed u hu]
    dsimp only [M]; nlinarith
  have h1_range : ∀ u : Fin (3 * m), u.val / m = 1 →
      4 * M ≤ blowupWt hn wt' B fixed u ∧ blowupWt hn wt' B fixed u < 5 * M := fun u hu => by
    have hlt := hs1_lt u
    rw [blowupWt_part1 hn wt' B fixed u hu]
    dsimp only [M, m] at *; omega
  have h2_ge : ∀ u : Fin (3 * m), u.val / m ≠ 0 → u.val / m ≠ 1 →
      16 * M ≤ blowupWt hn wt' B fixed u := fun u hu0 hu1 => by
    rw [blowupWt_part2 hn wt' B fixed u hu0 hu1]
    dsimp only [M]; omega
  let pVal : ℕ := if wVal < M then 0 else if wVal < 5 * M then 1 else 2
  have hsub : (Finset.univ.filter fun u : Fin (3 * m) => blowupWt hn wt' B fixed u = wVal) ⊆
      Finset.univ.image (fun j : Fin m => ⟨pVal * m + j.val, by
        have hp : pVal ≤ 2 := by dsimp only [pVal]; split_ifs <;> omega
        have := j.isLt; nlinarith⟩) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    have hu_eq : blowupWt hn wt' B fixed u = wVal := hu.2
    have hu_lt : u.val < m * 3 := Nat.lt_of_lt_of_eq u.isLt (Nat.mul_comm 3 m)
    have hdiv_lt : u.val / m < 3 := Nat.div_lt_of_lt_mul hu_lt
    have hdiv_cases : u.val / m = 0 ∨ u.val / m = 1 ∨ u.val / m = 2 := by
      generalize u.val / m = q at hdiv_lt; omega
    have hpu : u.val / m = pVal := by
      dsimp only [pVal]
      rcases hdiv_cases with h0 | h1 | h2
      · have := h0_lt u h0; rw [hu_eq] at this; simp [this, h0]
      · obtain ⟨ha, hb⟩ := h1_range u h1
        rw [hu_eq] at ha hb
        have hnot : ¬ wVal < M := by omega
        simp only [hnot, hb, ↓reduceIte]; exact h1
      · have := h2_ge u (by omega) (by omega)
        rw [hu_eq] at this
        have hnot1 : ¬ wVal < M := by omega
        have hnot2 : ¬ wVal < 5 * M := by omega
        simp only [hnot1, hnot2, ↓reduceIte]; exact h2
    refine Finset.mem_image.mpr ⟨⟨u.val % m, Nat.mod_lt _ hm_pos⟩, Finset.mem_univ _, ?_⟩
    ext; simp only [← hpu]
    have hdiv := Nat.div_add_mod u.val m
    rw [Nat.mul_comm] at hdiv; exact hdiv
  calc weightFreq (blowupWt hn wt' B fixed) wVal
      ≤ (Finset.univ.image fun j : Fin m =>
          (⟨pVal * m + j.val, by
            have hp : pVal ≤ 2 := by dsimp only [pVal]; split_ifs <;> omega
            have := j.isLt; nlinarith⟩ : Fin (3 * m))).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
    _ = m := Fintype.card_fin m

theorem hasTargetTriangle_blowup_iff {n k : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ) (B : ℕ) (hB : ∀ v, |wt v| ≤ B)
    (H : SimpleGraph (Fin k)) (fixed : Fin (k % 3) → Fin n) :
    HasTargetTriangle (blowupSimpleGraph hn G H fixed)
      (blowupWt hn (shiftedWeight wt B) B fixed)
      (k * B + 20 * (2 * k * B + 1)) ↔
    (patternBlowupTripartite G H fixed).HasZeroTriangle
      (fun fA => (∑ i : Fin (k / 3), wt (fA i)) + ∑ r : Fin (k % 3), wt (fixed r))
      (fun fB => ∑ i : Fin (k / 3), wt (fB i))
      (fun fC => ∑ i : Fin (k / 3), wt (fC i)) := by
  let m := n ^ (k / 3)
  have hm_pos : 0 < m := Nat.pow_pos hn
  let M := 2 * k * B + 1
  let eqv := decodeTupleEquiv n (k / 3) hn
  have hwt_shift : ∀ v, ((shiftedWeight wt B v : ℕ) : ℤ) = wt v + B :=
    fun v => shiftedWeight_eq_cast hB v
  have hsum_eq : ∀ fA fB fC : Fin (k / 3) → Fin n,
      (∑ i : Fin (k / 3), shiftedWeight wt B (fA i)) +
        (∑ r : Fin (k % 3), shiftedWeight wt B (fixed r)) +
        (4 * M + ∑ i : Fin (k / 3), shiftedWeight wt B (fB i)) +
        (16 * M + ∑ i : Fin (k / 3), shiftedWeight wt B (fC i)) = k * B + 20 * M ↔
      (∑ i : Fin (k / 3), wt (fA i)) + (∑ r : Fin (k % 3), wt (fixed r)) +
        (∑ i : Fin (k / 3), wt (fB i)) + (∑ i : Fin (k / 3), wt (fC i)) = 0 := by
    intro fA fB fC
    have hZ : ∀ s₁ s₂ : ℕ, s₁ = s₂ ↔ (s₁ : ℤ) = (s₂ : ℤ) := fun s₁ s₂ => Int.ofNat_inj.symm
    rw [hZ]
    push_cast
    simp only [hwt_shift, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hk_div_nat : (k / 3) * B + (k % 3) * B + (k / 3) * B + (k / 3) * B = k * B := by
      have : k / 3 * 3 + k % 3 = k := Nat.div_add_mod' k 3
      nlinarith
    have hk_div : ((k / 3 : ℕ) : ℤ) * B + ((k % 3 : ℕ) : ℤ) * B + ((k / 3 : ℕ) : ℤ) * B +
        ((k / 3 : ℕ) : ℤ) * B = (k : ℤ) * B := by exact_mod_cast hk_div_nat
    constructor <;> intro h <;> linarith
  have hpart_val : ∀ (p : ℕ) (hp : p < 3) (f : Fin (k / 3) → Fin n),
      let u : Fin (3 * m) := ⟨p * m + (eqv.symm f).val, by
        have hlt : (eqv.symm f).val < m := (eqv.symm f).isLt
        nlinarith⟩
      u.val / m = p ∧ decodeTuple n (k / 3) hn (u.val % m) = f := fun p hp f => by
    have heq_lt : (eqv.symm f).val < m := (eqv.symm f).isLt
    have hdiv : (p * m + (eqv.symm f).val) / m = p := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt heq_lt, Nat.zero_add]
    have hmod : (p * m + (eqv.symm f).val) % m = (eqv.symm f).val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt heq_lt]
    refine ⟨hdiv, ?_⟩
    change decodeTuple n (k / 3) hn ((p * m + (eqv.symm f).val) % m) = f
    rw [hmod]
    exact eqv.apply_symm_apply f
  constructor
  · rintro ⟨u, v, w, huv, hvw, huw, hsum⟩
    let tri := patternBlowupTripartite G H fixed
    let pu := u.val / m; let pv := v.val / m; let pw := w.val / m
    have hu_lt : u.val < m * 3 := Nat.lt_of_lt_of_eq u.isLt (Nat.mul_comm 3 m)
    have hv_lt : v.val < m * 3 := Nat.lt_of_lt_of_eq v.isLt (Nat.mul_comm 3 m)
    have hw_lt : w.val < m * 3 := Nat.lt_of_lt_of_eq w.isLt (Nat.mul_comm 3 m)
    have hpu_lt : pu < 3 := Nat.div_lt_of_lt_mul hu_lt
    have hpv_lt : pv < 3 := Nat.div_lt_of_lt_mul hv_lt
    have hpw_lt : pw < 3 := Nat.div_lt_of_lt_mul hw_lt
    have hadj_tri : ∀ a b : Fin (3 * m),
        (blowupSimpleGraph hn G H fixed).Adj a b →
        a.val / m ≠ b.val / m := fun a b hab => by
      dsimp only [blowupSimpleGraph, blowupAdj] at hab
      dsimp only [m]
      rcases hab with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ |
        ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega
    have huv_ne := hadj_tri u v huv
    have hvw_ne := hadj_tri v w hvw
    have huw_ne := hadj_tri u w huw
    obtain ⟨u0, v0, w0, hu0_div, hadj_ab, hadj_bc, hadj_ac, hw0⟩ :
        ∃ a b c : Fin (3 * m),
          a.val / m = 0 ∧ tri.adjXY (decodeTuple n (k / 3) hn (a.val % m))
              (decodeTuple n (k / 3) hn (b.val % m)) ∧
            tri.adjYZ (decodeTuple n (k / 3) hn (b.val % m))
              (decodeTuple n (k / 3) hn (c.val % m)) ∧
            tri.adjXZ (decodeTuple n (k / 3) hn (a.val % m))
              (decodeTuple n (k / 3) hn (c.val % m)) ∧
            blowupWt hn (shiftedWeight wt B) B fixed a +
              blowupWt hn (shiftedWeight wt B) B fixed b +
              blowupWt hn (shiftedWeight wt B) B fixed c = k * B + 20 * M ∧
            b.val / m = 1 ∧ c.val / m = 2 := by
      have extract_01 : ∀ x y : Fin (3 * m), (blowupSimpleGraph hn G H fixed).Adj x y →
          x.val / m = 0 → y.val / m = 1 →
          tri.adjXY (decodeTuple n (k / 3) hn (x.val % m))
            (decodeTuple n (k / 3) hn (y.val % m)) := fun x y h hx hy => by
        dsimp only [blowupSimpleGraph, blowupAdj] at h
        dsimp only [m] at hx hy
        rcases h with ⟨_, _, h'⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ |
          ⟨_, h2, _⟩ | ⟨h1, _, _⟩
        · exact h'
        all_goals omega
      have extract_12 : ∀ x y : Fin (3 * m), (blowupSimpleGraph hn G H fixed).Adj x y →
          x.val / m = 1 → y.val / m = 2 →
          tri.adjYZ (decodeTuple n (k / 3) hn (x.val % m))
            (decodeTuple n (k / 3) hn (y.val % m)) := fun x y h hx hy => by
        dsimp only [blowupSimpleGraph, blowupAdj] at h
        dsimp only [m] at hx hy
        rcases h with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h'⟩ | ⟨h1, _, _⟩ |
          ⟨h1, _, _⟩ | ⟨h1, _, _⟩
        · omega
        · omega
        · exact h'
        all_goals omega
      have extract_02 : ∀ x y : Fin (3 * m), (blowupSimpleGraph hn G H fixed).Adj x y →
          x.val / m = 0 → y.val / m = 2 →
          tri.adjXZ (decodeTuple n (k / 3) hn (x.val % m))
            (decodeTuple n (k / 3) hn (y.val % m)) := fun x y h hx hy => by
        dsimp only [blowupSimpleGraph, blowupAdj] at h
        dsimp only [m] at hx hy
        rcases h with ⟨_, h2, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ |
          ⟨_, _, h'⟩ | ⟨h1, _, _⟩
        · omega
        · omega
        · omega
        · omega
        · exact h'
        · omega
      have lt3 : ∀ x : ℕ, x < 3 → x = 0 ∨ x = 1 ∨ x = 2 := fun x hx => by omega
      have hadj_symm : ∀ {x y : Fin (3 * m)}, (blowupSimpleGraph hn G H fixed).Adj x y →
          (blowupSimpleGraph hn G H fixed).Adj y x := fun h =>
        ((blowupSimpleGraph hn G H fixed).adj_comm _ _).mp h
      rcases lt3 pu hpu_lt with hpu | hpu | hpu <;>
        rcases lt3 pv hpv_lt with hpv | hpv | hpv <;>
        rcases lt3 pw hpw_lt with hpw | hpw | hpw
      all_goals try exact False.elim (by dsimp only [pu, pv, pw] at *; omega)
      · exact ⟨u, v, w, hpu, extract_01 u v huv hpu hpv, extract_12 v w hvw hpv hpw,
          extract_02 u w huw hpu hpw, hsum, hpv, hpw⟩
      · exact ⟨u, w, v, hpu, extract_01 u w huw hpu hpw,
          extract_12 w v (hadj_symm hvw) hpw hpv,
          extract_02 u v huv hpu hpv, by omega, hpw, hpv⟩
      · exact ⟨v, u, w, hpv, extract_01 v u (hadj_symm huv) hpv hpu,
          extract_12 u w huw hpu hpw, extract_02 v w hvw hpv hpw, by omega, hpu, hpw⟩
      · exact ⟨w, u, v, hpw, extract_01 w u (hadj_symm huw) hpw hpu,
          extract_12 u v huv hpu hpv,
          extract_02 w v (hadj_symm hvw) hpw hpv, by omega, hpu, hpv⟩
      · exact ⟨v, w, u, hpv, extract_01 v w hvw hpv hpw,
          extract_12 w u (hadj_symm huw) hpw hpu,
          extract_02 v u (hadj_symm huv) hpv hpu, by omega, hpw, hpu⟩
      · exact ⟨w, v, u, hpw, extract_01 w v (hadj_symm hvw) hpw hpv,
          extract_12 v u (hadj_symm huv) hpv hpu,
          extract_02 w u (hadj_symm huw) hpw hpu, by omega, hpv, hpu⟩
    rcases hw0 with ⟨hwSum, hv1, hw2⟩
    dsimp only [m] at hu0_div hv1 hw2
    refine ⟨_, _, _, hadj_ab, hadj_bc, hadj_ac, ?_⟩
    apply (hsum_eq _ _ _).mp
    rw [blowupWt_part0 hn _ B fixed u0 hu0_div, blowupWt_part1 hn _ B fixed v0 hv1,
      blowupWt_part2 hn _ B fixed w0 (by omega) (by omega)] at hwSum
    exact hwSum
  · rintro ⟨fA, fB, fC, hadjAB, hadjBC, hadjAC, hw0⟩
    let uA : Fin (3 * m) := ⟨0 * m + (eqv.symm fA).val, by have := (eqv.symm fA).isLt; omega⟩
    let uB : Fin (3 * m) := ⟨1 * m + (eqv.symm fB).val, by have := (eqv.symm fB).isLt; omega⟩
    let uC : Fin (3 * m) := ⟨2 * m + (eqv.symm fC).val, by have := (eqv.symm fC).isLt; omega⟩
    have hA := hpart_val 0 (by omega) fA
    have hB' := hpart_val 1 (by omega) fB
    have hC := hpart_val 2 (by omega) fC
    have hA1 : uA.val / n ^ (k / 3) = 0 := hA.1
    have hA2 : decodeTuple n (k / 3) hn (uA.val % n ^ (k / 3)) = fA := hA.2
    have hB1 : uB.val / n ^ (k / 3) = 1 := hB'.1
    have hB2 : decodeTuple n (k / 3) hn (uB.val % n ^ (k / 3)) = fB := hB'.2
    have hC1 : uC.val / n ^ (k / 3) = 2 := hC.1
    have hC2 : decodeTuple n (k / 3) hn (uC.val % n ^ (k / 3)) = fC := hC.2
    refine ⟨uA, uB, uC, ?_, ?_, ?_, ?_⟩
    · dsimp only [blowupSimpleGraph, blowupAdj]
      exact Or.inl (And.intro hA1 (And.intro hB1 (by rw [hA2, hB2]; exact hadjAB)))
    · dsimp only [blowupSimpleGraph, blowupAdj]
      exact Or.inr (Or.inr (Or.inl
        (And.intro hB1 (And.intro hC1 (by rw [hB2, hC2]; exact hadjBC)))))
    · dsimp only [blowupSimpleGraph, blowupAdj]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (And.intro hA1 (And.intro hC1 (by rw [hA2, hC2]; exact hadjAC)))))))
    · rw [blowupWt_part0 hn _ B fixed uA hA1, blowupWt_part1 hn _ B fixed uB hB1,
        blowupWt_part2 hn _ B fixed uC (by rw [hC1]; decide) (by rw [hC1]; decide),
        hA2, hB2, hC2]
      exact (hsum_eq fA fB fC).mpr hw0

theorem sum_div_mm_blowup_le {r m d pb ub fb sb : ℕ} {mem : ℕ → ℕ} (mm : SquareMMCallee r)
    (hMM : IsMMMonotone mm.time) (hm : 1 ≤ m) {wt'' : Fin (3 * m) → ℕ}
    (wg : WeightGroups (3 * m) d wt'' pb ub fb sb mem)
    (hfreq_le : ∀ i (hi : i < d), wg.freq[i]'(by rw [wg.freq_len]; exact hi) ≤ m) :
    (Finset.range d).sum (fun i =>
      if hi : i < d then
        let f := wg.freq[i]'(by rw [wg.freq_len]; exact hi)
        ((3 * m) / f) * mm.time f
      else 0) ≤ 9 * mm.time m := by
  have hsum_mul : ((Finset.range d).sum fun i =>
      if hi : i < d then
        let f := wg.freq[i]'(by rw [wg.freq_len]; exact hi)
        ((3 * m) / f) * mm.time f
      else 0) * m ≤
      (Finset.range d).sum (fun i =>
        3 * ((if hi : i < d then wg.freq[i]'(by rw [wg.freq_len]; exact hi)
          else 0) * mm.time m)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hlt := Finset.mem_range.mp hi
    simp only [hlt, ↓reduceDIte]
    set f := wg.freq[i]'(by rw [wg.freq_len]; exact hlt)
    have hf_pos : 0 < f := wg.freq_pos i hlt
    have hf_le : f ≤ m := hfreq_le i hlt
    have hdiv : (3 * m / f) * f ≤ 3 * m := Nat.div_mul_le_self (3 * m) f
    have hmon : mm.time f * m ^ 2 ≤ mm.time m * f ^ 2 :=
      isMMMonotone_iff_nat.mp hMM hf_pos hf_le
    have hmul : ((3 * m / f) * mm.time f * m) * f ≤ (3 * (f * mm.time m)) * f := by
      calc ((3 * m / f) * mm.time f * m) * f
          = ((3 * m / f) * f) * (mm.time f * m) := by ring
        _ ≤ (3 * m) * (mm.time f * m) := Nat.mul_le_mul_right _ hdiv
        _ = 3 * (mm.time f * m ^ 2) := by ring
        _ ≤ 3 * (mm.time m * f ^ 2) := Nat.mul_le_mul_left 3 hmon
        _ = (3 * (f * mm.time m)) * f := by ring
    exact Nat.le_of_mul_le_mul_right hmul hf_pos
  have h3m : (Finset.range d).sum (fun i =>
      3 * ((if hi : i < d then wg.freq[i]'(by rw [wg.freq_len]; exact hi) else 0) * mm.time m)) =
      (9 * mm.time m) * m := by
    rw [← Finset.mul_sum, ← Finset.sum_mul, wg.sum_freq]
    ring
  exact Nat.le_of_mul_le_mul_right (hsum_mul.trans_eq h3m) hm

/-! ### 3. Word-RAM Register Layout and Core Subroutines (`PatternNWT`) -/

namespace PatternNWT

/-- Number of caller registers (`0..39`). -/
abbrev callerRegs : ℕ := 40
/-- Total register count `callerRegs + UnsignedNWT.totalRegs (r + 16)`. -/
abbrev totalRegs (r : ℕ) : ℕ := callerRegs + UnsignedNWT.totalRegs (r + 16)

theorem callerRegs_eq : callerRegs = 40 := rfl

theorem totalRegs_eq (r : ℕ) : totalRegs r = callerRegs + UnsignedNWT.totalRegs (r + 16) := rfl

theorem lt_tr {r k : ℕ} (hk : k < 40) : k < totalRegs r := by
  unfold totalRegs callerRegs; omega

/-- Reg `0`. -/ abbrev rZero {r : ℕ} : Fin (totalRegs r) := ⟨0, lt_tr (by omega)⟩
/-- Reg `1`. -/ abbrev rOne {r : ℕ} : Fin (totalRegs r) := ⟨1, lt_tr (by omega)⟩
/-- Reg `2`. -/ abbrev rThree {r : ℕ} : Fin (totalRegs r) := ⟨2, lt_tr (by omega)⟩
/-- Reg `3`. -/ abbrev rN {r : ℕ} : Fin (totalRegs r) := ⟨3, lt_tr (by omega)⟩
/-- Reg `4`. -/ abbrev rK {r : ℕ} : Fin (totalRegs r) := ⟨4, lt_tr (by omega)⟩
/-- Reg `5`. -/ abbrev rQ {r : ℕ} : Fin (totalRegs r) := ⟨5, lt_tr (by omega)⟩
/-- Reg `6`. -/ abbrev rRem {r : ℕ} : Fin (totalRegs r) := ⟨6, lt_tr (by omega)⟩
/-- Reg `7`. -/ abbrev rM {r : ℕ} : Fin (totalRegs r) := ⟨7, lt_tr (by omega)⟩
/-- Reg `8`. -/ abbrev rNRem {r : ℕ} : Fin (totalRegs r) := ⟨8, lt_tr (by omega)⟩
/-- Reg `9`. -/ abbrev rEnc {r : ℕ} : Fin (totalRegs r) := ⟨9, lt_tr (by omega)⟩
/-- Reg `10`. -/ abbrev rAdjG {r : ℕ} : Fin (totalRegs r) := ⟨10, lt_tr (by omega)⟩
/-- Reg `11`. -/ abbrev rAdjH {r : ℕ} : Fin (totalRegs r) := ⟨11, lt_tr (by omega)⟩
/-- Reg `12`. -/ abbrev rWt {r : ℕ} : Fin (totalRegs r) := ⟨12, lt_tr (by omega)⟩
/-- Reg `13`. -/ abbrev rFixBuf {r : ℕ} : Fin (totalRegs r) := ⟨13, lt_tr (by omega)⟩
/-- Reg `14`. -/ abbrev rTupA {r : ℕ} : Fin (totalRegs r) := ⟨14, lt_tr (by omega)⟩
/-- Reg `15`. -/ abbrev rTupB {r : ℕ} : Fin (totalRegs r) := ⟨15, lt_tr (by omega)⟩
/-- Reg `16`. -/ abbrev rOk0 {r : ℕ} : Fin (totalRegs r) := ⟨16, lt_tr (by omega)⟩
/-- Reg `17`. -/ abbrev rOk1 {r : ℕ} : Fin (totalRegs r) := ⟨17, lt_tr (by omega)⟩
/-- Reg `18`. -/ abbrev rOk2 {r : ℕ} : Fin (totalRegs r) := ⟨18, lt_tr (by omega)⟩
/-- Reg `19`. -/ abbrev rAdjBlow {r : ℕ} : Fin (totalRegs r) := ⟨19, lt_tr (by omega)⟩
/-- Reg `20`. -/ abbrev rWtBlow {r : ℕ} : Fin (totalRegs r) := ⟨20, lt_tr (by omega)⟩
/-- Reg `21`. -/ abbrev rWorkBlow {r : ℕ} : Fin (totalRegs r) := ⟨21, lt_tr (by omega)⟩
/-- Reg `22`. -/ abbrev rB {r : ℕ} : Fin (totalRegs r) := ⟨22, lt_tr (by omega)⟩
/-- Reg `23`. -/ abbrev rBigM {r : ℕ} : Fin (totalRegs r) := ⟨23, lt_tr (by omega)⟩
/-- Reg `24`. -/ abbrev rTarget {r : ℕ} : Fin (totalRegs r) := ⟨24, lt_tr (by omega)⟩
/-- Output register `25`: holds `1` iff `(G, wt)` contains a zero-weight `H`-subgraph. -/
abbrev rOut {r : ℕ} : Fin (totalRegs r) := ⟨25, lt_tr (by omega)⟩
/-- Reg `26`. -/ abbrev rFixIdx {r : ℕ} : Fin (totalRegs r) := ⟨26, lt_tr (by omega)⟩
/-- Reg `27`. -/ abbrev rCur {r : ℕ} : Fin (totalRegs r) := ⟨27, lt_tr (by omega)⟩
/-- Reg `28`. -/ abbrev rValid {r : ℕ} : Fin (totalRegs r) := ⟨28, lt_tr (by omega)⟩
/-- Reg `29`. -/ abbrev rI {r : ℕ} : Fin (totalRegs r) := ⟨29, lt_tr (by omega)⟩
/-- Reg `30`. -/ abbrev rJ {r : ℕ} : Fin (totalRegs r) := ⟨30, lt_tr (by omega)⟩
/-- Reg `31`. -/ abbrev rU {r : ℕ} : Fin (totalRegs r) := ⟨31, lt_tr (by omega)⟩
/-- Reg `32`. -/ abbrev rV {r : ℕ} : Fin (totalRegs r) := ⟨32, lt_tr (by omega)⟩
/-- Reg `33`. -/ abbrev rPU {r : ℕ} : Fin (totalRegs r) := ⟨33, lt_tr (by omega)⟩
/-- Reg `34`. -/ abbrev rPV {r : ℕ} : Fin (totalRegs r) := ⟨34, lt_tr (by omega)⟩
/-- Reg `35`. -/ abbrev rIU {r : ℕ} : Fin (totalRegs r) := ⟨35, lt_tr (by omega)⟩
/-- Reg `36`. -/ abbrev rIV {r : ℕ} : Fin (totalRegs r) := ⟨36, lt_tr (by omega)⟩
/-- Reg `37`. -/ abbrev rAddr {r : ℕ} : Fin (totalRegs r) := ⟨37, lt_tr (by omega)⟩
/-- Reg `38`. -/ abbrev rVal {r : ℕ} : Fin (totalRegs r) := ⟨38, lt_tr (by omega)⟩
/-- Reg `39`. -/ abbrev rTmp {r : ℕ} : Fin (totalRegs r) := ⟨39, lt_tr (by omega)⟩

/-- Disjoint register bank for `ShiftWeights.code` (`10` registers). -/
abbrev swBank {r : ℕ} (k : Fin 10) : Fin (totalRegs r) :=
  ⟨callerRegs + k.val, by
    rw [totalRegs_eq, UnsignedNWT.totalRegs_eq, UnsignedNWT.callerRegs_eq]
    have := k.isLt; omega⟩

/-- Disjoint register bank for `UnsignedNWT.code mm`. -/
abbrev unwtBank {r : ℕ} (k : Fin (UnsignedNWT.totalRegs (r + 16))) : Fin (totalRegs r) :=
  ⟨callerRegs + k.val, by unfold totalRegs callerRegs; have := k.isLt; omega⟩

theorem swBank_val {r : ℕ} (k : Fin 10) : (swBank (r := r) k).val = callerRegs + k.val := rfl

theorem unwtBank_val {r : ℕ} (k : Fin (UnsignedNWT.totalRegs (r + 16))) :
    (unwtBank (r := r) k).val = callerRegs + k.val := rfl

theorem swBank_injective {r : ℕ} : Function.Injective (swBank (r := r)) := by
  intro a b h; have hv := congrArg Fin.val h; rw [swBank_val, swBank_val] at hv
  exact Fin.ext (by omega)

theorem unwtBank_injective {r : ℕ} : Function.Injective (unwtBank (r := r)) := by
  intro a b h; have hv := congrArg Fin.val h; rw [unwtBank_val, unwtBank_val] at hv
  exact Fin.ext (by omega)

theorem caller_ne_swBank {r : ℕ} (i : Fin (totalRegs r)) (hi : i.val < callerRegs) (k : Fin 10) :
    swBank k ≠ i := by
  intro h; have hv := congrArg Fin.val h; rw [swBank_val] at hv; omega

theorem caller_ne_unwtBank {r : ℕ} (i : Fin (totalRegs r)) (hi : i.val < callerRegs)
    (k : Fin (UnsignedNWT.totalRegs (r + 16))) : unwtBank k ≠ i := by
  intro h; have hv := congrArg Fin.val h; rw [unwtBank_val] at hv; omega

/-- Persistent layout invariant for `PatternNWT` caller registers `0..25`. -/
structure FixedRegs {r : ℕ} (n k B : ℕ) (u : Data (totalRegs r)) : Prop where
  hr0 : u.regs rZero = 0
  hr1 : u.regs rOne = 1
  hr3 : u.regs rThree = 3
  hrN : u.regs rN = n
  hrK : u.regs rK = k
  hrQ : u.regs rQ = k / 3
  hrRem : u.regs rRem = k % 3
  hrM : u.regs rM = n ^ (k / 3)
  hrNRem : u.regs rNRem = n ^ (k % 3)
  hrEnc : u.regs rEnc = 3
  hrAdjG : u.regs rAdjG = 3 + n
  hrAdjH : u.regs rAdjH = 3 + n + n * n
  hrWt : u.regs rWt = 3 + n + n * n + k * k
  hrFixBuf : u.regs rFixBuf = 3 + 2 * n + n * n + k * k
  hrTupA : u.regs rTupA = 3 + 2 * n + n * n + k * k + k
  hrTupB : u.regs rTupB = 3 + 2 * n + n * n + k * k + k + k / 3
  hrOk0 : u.regs rOk0 = 3 + 2 * n + n * n + k * k + 2 * k
  hrOk1 : u.regs rOk1 = 3 + 2 * n + n * n + k * k + 2 * k + n ^ (k / 3)
  hrOk2 : u.regs rOk2 = 3 + 2 * n + n * n + k * k + 2 * k + 2 * n ^ (k / 3)
  hrAdjBlow : u.regs rAdjBlow = 3 + 2 * n + n * n + k * k + 2 * k + 3 * n ^ (k / 3)
  hrWtBlow : u.regs rWtBlow = 3 + 2 * n + n * n + k * k + 2 * k + 3 * n ^ (k / 3) +
    9 * (n ^ (k / 3) * n ^ (k / 3))
  hrWorkBlow : u.regs rWorkBlow = 3 + 2 * n + n * n + k * k + 2 * k + 6 * n ^ (k / 3) +
    9 * (n ^ (k / 3) * n ^ (k / 3))
  hrB : u.regs rB = B
  hrBigM : u.regs rBigM = 2 * k * B + 1
  hrTarget : u.regs rTarget = k * B + 20 * (2 * k * B + 1)

theorem FixedRegs.of_agree {r n k B : ℕ} {u v : Data (totalRegs r)}
    (hf : FixedRegs n k B u)
    (hag : ∀ j : Fin (totalRegs r), j.val ≤ 24 → v.regs j = u.regs j) :
    FixedRegs n k B v :=
  { hr0 := (hag _ (by simp)).trans hf.hr0, hr1 := (hag _ (by simp)).trans hf.hr1,
    hr3 := (hag _ (by simp)).trans hf.hr3, hrN := (hag _ (by simp)).trans hf.hrN,
    hrK := (hag _ (by simp)).trans hf.hrK, hrQ := (hag _ (by simp)).trans hf.hrQ,
    hrRem := (hag _ (by simp)).trans hf.hrRem, hrM := (hag _ (by simp)).trans hf.hrM,
    hrNRem := (hag _ (by simp)).trans hf.hrNRem, hrEnc := (hag _ (by simp)).trans hf.hrEnc,
    hrAdjG := (hag _ (by simp)).trans hf.hrAdjG, hrAdjH := (hag _ (by simp)).trans hf.hrAdjH,
    hrWt := (hag _ (by simp)).trans hf.hrWt, hrFixBuf := (hag _ (by simp)).trans hf.hrFixBuf,
    hrTupA := (hag _ (by simp)).trans hf.hrTupA, hrTupB := (hag _ (by simp)).trans hf.hrTupB,
    hrOk0 := (hag _ (by simp)).trans hf.hrOk0, hrOk1 := (hag _ (by simp)).trans hf.hrOk1,
    hrOk2 := (hag _ (by simp)).trans hf.hrOk2, hrAdjBlow := (hag _ (by simp)).trans hf.hrAdjBlow,
    hrWtBlow := (hag _ (by simp)).trans hf.hrWtBlow,
    hrWorkBlow := (hag _ (by simp)).trans hf.hrWorkBlow, hrB := (hag _ (by simp)).trans hf.hrB,
    hrBigM := (hag _ (by simp)).trans hf.hrBigM, hrTarget := (hag _ (by simp)).trans hf.hrTarget }

theorem FixedRegs.set_scratch_iff {r n k B : ℕ} {u : Data (totalRegs r)}
    {j : Fin (totalRegs r)} (hj : 25 ≤ j.val) (val : ℕ) :
    FixedRegs n k B (u.set j val) ↔ FixedRegs n k B u := by
  have hne : ∀ t : Fin (totalRegs r), t.val ≤ 24 → t ≠ j := fun t ht heq => by subst heq; omega
  exact ⟨fun hf => hf.of_agree fun t ht => by simp [Data.set_regs, hne t ht],
    fun hf => hf.of_agree fun t ht => by simp [Data.set_regs, hne t ht]⟩

theorem FixedRegs.write_iff {r n k B : ℕ} {u : Data (totalRegs r)} (a val : ℕ) :
    FixedRegs n k B (u.write a val) ↔ FixedRegs n k B u :=
  ⟨fun hf => hf.of_agree fun _ _ => rfl, fun hf => hf.of_agree fun _ _ => rfl⟩

/-! ### 4. Base-`n` Tuple Decoder and Remainder Checker -/

private def decodeBody {r : ℕ} (bufReg : Fin (totalRegs r)) : Code .standard (totalRegs r) := ram[
  rVal ← rCur / rN;
  rTmp ← rVal * rN;
  rTmp ← rCur - rTmp;
  rAddr ← bufReg + rI;
  *rAddr ← rTmp;
  rCur ← rVal;
  rI ← rI + rOne ]

/-- Decodes `rCur` into `[bufReg, bufReg + lenReg)` (`decodeTuple n len hn idx`), preserving all
memory outside `[bufReg, bufReg + len)` and all registers `≤ 25` plus `rFixIdx, rValid`. -/
def decodeTup {r : ℕ} (bufReg lenReg : Fin (totalRegs r)) : Code .standard (totalRegs r) := ram[
  rI ← #0;
  while rI < lenReg do [ ⟪decodeBody bufReg⟫ ] ]

theorem exec_decodeTup {r w n k B bufBase tLen idx : ℕ} (hn : 1 ≤ n)
    (bufReg lenReg : Fin (totalRegs r)) (u : Data (totalRegs r))
    (hBuf_le : bufReg.val ≤ 24) (hLen_le : lenReg.val ≤ 24)
    (hBuf_val : u.regs bufReg = bufBase)
    (hLen_val : u.regs lenReg = tLen)
    (hCur_val : u.regs rCur = idx)
    (hFix : FixedRegs n k B u)
    (hfit_idx : Fits w (idx + 1))
    (hfit_mem : Fits w (bufBase + tLen + 1)) :
    ∃ v : Data (totalRegs r),
      ExecWithin w (decodeTup bufReg lenReg) u v (9 * tLen + 3) ∧
      FixedRegs n k B v ∧
      v.regs rOut = u.regs rOut ∧ v.regs rFixIdx = u.regs rFixIdx ∧
      v.regs rValid = u.regs rValid ∧
      (∀ a, a < bufBase ∨ bufBase + tLen ≤ a → v.mem a = u.mem a) ∧
      (∀ i : Fin tLen, v.mem (bufBase + i.val) = (decodeTuple n tLen hn idx i).val) := by
  have hBuf_ne_I : bufReg ≠ rI := by intro h; rw [h] at hBuf_le; simp at hBuf_le
  have hBuf_ne_Val : bufReg ≠ rVal := by intro h; rw [h] at hBuf_le; simp at hBuf_le
  have hBuf_ne_Tmp : bufReg ≠ rTmp := by intro h; rw [h] at hBuf_le; simp at hBuf_le
  have hBuf_ne_Addr : bufReg ≠ rAddr := by intro h; rw [h] at hBuf_le; simp at hBuf_le
  have hBuf_ne_Cur : bufReg ≠ rCur := by intro h; rw [h] at hBuf_le; simp at hBuf_le
  have hLen_ne_I : lenReg ≠ rI := by intro h; rw [h] at hLen_le; simp at hLen_le
  have hLen_ne_Val : lenReg ≠ rVal := by intro h; rw [h] at hLen_le; simp at hLen_le
  have hLen_ne_Tmp : lenReg ≠ rTmp := by intro h; rw [h] at hLen_le; simp at hLen_le
  have hLen_ne_Addr : lenReg ≠ rAddr := by intro h; rw [h] at hLen_le; simp at hLen_le
  have hLen_ne_Cur : lenReg ≠ rCur := by intro h; rw [h] at hLen_le; simp at hLen_le
  let DInv (i : ℕ) (p : Data (totalRegs r)) : Prop :=
    FixedRegs n k B p ∧ p.regs rOut = u.regs rOut ∧
    p.regs rFixIdx = u.regs rFixIdx ∧ p.regs rValid = u.regs rValid ∧
    p.regs bufReg = bufBase ∧ p.regs lenReg = tLen ∧
    p.regs rCur = idx / n ^ i ∧
    (∀ a, a < bufBase ∨ bufBase + tLen ≤ a → p.mem a = u.mem a) ∧
    (∀ j : ℕ, j < i → p.mem (bufBase + j) = (idx / n ^ j) % n)
  have hD_step : ∀ p, DInv (p.regs rI) p → p.regs rI < tLen →
      ∃ q, ExecWithin w (decodeBody bufReg) p q 7 ∧ DInv (p.regs rI + 1) q ∧
        q.regs rI = p.regs rI + 1 := by
    intro p ⟨hpFix, hpOut, hpFI, hpVal, hpBuf, hpLen, hpCur, hpPres, hpDig⟩ hi_lt
    set iVal := p.regs rI
    have hpI : p.regs rI = iVal := rfl
    have hcur_le : idx / n ^ iVal ≤ idx := Nat.div_le_self _ _
    have hnext_eq : (idx / n ^ iVal) / n = idx / n ^ (iVal + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ]
    have hprod_le : ((idx / n ^ iVal) / n) * n ≤ idx / n ^ iVal := Nat.div_mul_le_self _ n
    have hdigit_eq : idx / n ^ iVal - ((idx / n ^ iVal) / n) * n = (idx / n ^ iVal) % n := by
      have hm := Nat.div_add_mod (idx / n ^ iVal) n
      rw [Nat.mul_comm] at hm; omega
    have hfNext : Fits w ((idx / n ^ iVal) / n) :=
      hfit_idx.of_le (le_trans (Nat.div_le_self _ _) (le_trans hcur_le (Nat.le_succ idx)))
    have hfProd : Fits w (((idx / n ^ iVal) / n) * n) :=
      hfit_idx.of_le (le_trans hprod_le (le_trans hcur_le (Nat.le_succ idx)))
    have hfSub : Fits w (idx / n ^ iVal - ((idx / n ^ iVal) / n) * n) := hfit_idx.of_le (by omega)
    have hfAddr : Fits w (bufBase + iVal) := hfit_mem.of_le (by omega)
    have hfI1 : Fits w (iVal + 1) := hfit_mem.of_le (by omega)
    refine WP.exists_execWithin ?_
    unfold decodeBody
    wram_exec [hpCur, hpFix.hrN, hn, hpBuf, hpI, hpFix.hr1, hBuf_ne_Val, hBuf_ne_Tmp,
      hfNext, hfProd, hfSub, hfAddr, hfI1]
    refine ⟨⟨by simpa [FixedRegs.set_scratch_iff, FixedRegs.write_iff] using hpFix,
      by wram_simp [hpOut], by wram_simp [hpFI], by wram_simp [hpVal],
      by wram_simp [hBuf_ne_Val, hBuf_ne_Tmp, hBuf_ne_Addr, hBuf_ne_Cur, hBuf_ne_I, hpBuf],
      by wram_simp [hLen_ne_Val, hLen_ne_Tmp, hLen_ne_Addr, hLen_ne_Cur, hLen_ne_I, hpLen],
      by wram_simp [hnext_eq], ?_, ?_⟩,
      by wram_simp⟩
    · intro a ha; wram_simp [Data.write_mem, hBuf_ne_Val, hBuf_ne_Tmp, hpBuf]
      rw [Function.update_of_ne (by rcases ha with h1 | h2 <;> omega), hpPres a ha]
    · intro j hj; wram_simp [Data.write_mem, hBuf_ne_Val, hBuf_ne_Tmp, hpBuf]
      by_cases hji : j = iVal
      · subst hji; simp [hdigit_eq]
      · rw [Function.update_of_ne (by omega)]; exact hpDig j (by omega)
  have hD0 : ∃ q0, ExecWithin w (ram[ rI ← #0 ] : Code .standard (totalRegs r)) u q0 1 ∧
      DInv 0 q0 ∧ q0.regs rI = 0 := by
    refine WP.exists_execWithin ?_; wram_exec []
    exact ⟨⟨by simpa [FixedRegs.set_scratch_iff] using hFix, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp [hBuf_ne_I, hBuf_val], by wram_simp [hLen_ne_I, hLen_val],
      by wram_simp [hCur_val, pow_zero, Nat.div_one], fun _ _ => rfl,
      fun _ h => absurd h (Nat.not_lt_zero _)⟩, by wram_simp⟩
  obtain ⟨q0, eq0, hq0, hq0I⟩ := hD0
  have hq0_le : q0.regs rI ≤ tLen := by rw [hq0I]; exact Nat.zero_le _
  obtain ⟨v, ev, hvInv⟩ := ExecWithin.loop_count DInv (fun _ h => h.2.2.2.2.2.1) hD_step
    hq0_le (by rw [hq0I]; exact hq0)
  rcases hvInv.1 with ⟨hvFix, hvOut, hvFI, hvVal, _, _, _, hvPres, hvDig⟩
  unfold decodeTup
  refine ⟨v, (eq0.seq ev).mono (by rw [hq0I]; simp only [Nat.sub_zero]; omega),
    hvFix, hvOut, hvFI, hvVal, hvPres, fun i => ?_⟩
  exact hvDig i.val i.isLt

/-! ### 5. Header Parsing, Weight Shifting, and Powers of `n` -/

private def mulPowLoop {r : ℕ} (limReg outReg : Fin (totalRegs r)) :
    Code .standard (totalRegs r) := ram[
  outReg ← #1;
  rI ← #0;
  while rI < limReg do [
    outReg ← outReg * rN;
    rI ← rI + rOne
  ] ]

private theorem exec_mulPowLoop {r w n base : ℕ} (hn : 1 ≤ n)
    (limReg outReg : Fin (totalRegs r)) (u : Data (totalRegs r))
    (hLim_ne_out : limReg ≠ outReg) (hLim_ne_I : limReg ≠ rI) (hOut_ne_I : outReg ≠ rI)
    (_hLim_ne_N : limReg ≠ rN) (hOut_ne_N : outReg ≠ rN) (hI_ne_N : (rI : Fin (totalRegs r)) ≠ rN)
    (_hLim_ne_1 : limReg ≠ rOne) (hOut_ne_1 : outReg ≠ rOne)
    (hI_ne_1 : (rI : Fin (totalRegs r)) ≠ rOne)
    (hN : u.regs rN = n) (h1 : u.regs rOne = 1) (hLim : u.regs limReg = base)
    (hfit : Fits w (n ^ base + base + 2)) :
    ∃ v : Data (totalRegs r),
      ExecWithin w (mulPowLoop limReg outReg) u v (4 * base + 4) ∧
      v.regs outReg = n ^ base ∧ v.mem = u.mem ∧
      (∀ j : Fin (totalRegs r), j ≠ outReg → j ≠ rI → v.regs j = u.regs j) := by
  let PInv (i : ℕ) (p : Data (totalRegs r)) : Prop :=
    p.regs outReg = n ^ i ∧ p.regs rN = n ∧ p.regs rOne = 1 ∧ p.regs limReg = base ∧
    p.mem = u.mem ∧ ∀ j : Fin (totalRegs r), j ≠ outReg → j ≠ rI → p.regs j = u.regs j
  have hP_step : ∀ p, PInv (p.regs rI) p → p.regs rI < base →
      ∃ q, ExecWithin w
          (ram[ outReg ← outReg * rN; rI ← rI + rOne ] : Code .standard (totalRegs r)) p q 2 ∧
        PInv (p.regs rI + 1) q ∧ q.regs rI = p.regs rI + 1 := by
    intro p ⟨hpOut, hpN, hp1, hpLim, hpMem, hpReg⟩ hi_lt
    set iVal := p.regs rI
    have hpI : p.regs rI = iVal := rfl
    have hpow_le : n ^ (iVal + 1) ≤ n ^ base := Nat.pow_le_pow_right hn hi_lt
    have hfProd : Fits w (n ^ iVal * n) := hfit.of_le (by rw [← pow_succ]; omega)
    have hfI1 : Fits w (iVal + 1) := hfit.of_le (by omega)
    refine WP.exists_execWithin ?_
    wram_exec [hpOut, hpN, hpI, hp1, hfProd, hfI1]
    refine ⟨⟨by wram_simp [pow_succ], by wram_simp [hpN], by wram_simp [hp1],
      by wram_simp [hpLim], hpMem, fun j hj1 hj2 => ?_⟩, by wram_simp⟩
    simp only [Data.set_regs, Function.update_of_ne hj2, Function.update_of_ne hj1]
    exact hpReg j hj1 hj2
  have hP0_1 : ∃ q0', ExecWithin w (ram[ outReg ← #1 ] : Code .standard (totalRegs r)) u q0' 1 ∧
      q0'.regs outReg = 1 ∧ q0'.regs rN = n ∧ q0'.regs rOne = 1 ∧ q0'.regs limReg = base ∧
      q0'.mem = u.mem ∧ ∀ j : Fin (totalRegs r), j ≠ outReg → q0'.regs j = u.regs j := by
    refine WP.exists_execWithin ?_; wram_exec []
    exact ⟨by wram_simp, by wram_simp [hN], by wram_simp [h1], by wram_simp [hLim], rfl,
      fun j hj => by simp [Data.set_regs, hj]⟩
  obtain ⟨q0', eq0_1, hq0'_out, hq0'_N, hq0'_1, hq0'_Lim, hq0'_mem, hq0'_reg⟩ := hP0_1
  have hP0_2 : ∃ q0, ExecWithin w (ram[ rI ← #0 ] : Code .standard (totalRegs r)) q0' q0 1 ∧
      PInv 0 q0 ∧ q0.regs rI = 0 := by
    refine WP.exists_execWithin ?_; wram_exec []
    refine ⟨⟨by wram_simp [pow_zero, hq0'_out], by wram_simp [hq0'_N], by wram_simp [hq0'_1],
      by wram_simp [hq0'_Lim], hq0'_mem, fun j hj1 hj2 => ?_⟩, by wram_simp⟩
    simp only [Data.set_regs, Function.update_of_ne hj2]
    exact hq0'_reg j hj1
  obtain ⟨q0, eq0_2, hq0, hq0I⟩ := hP0_2
  obtain ⟨v, ev, ⟨hvOut, _, _, _, hvMem, hvReg⟩, _⟩ :=
    ExecWithin.loop_count PInv (fun _ h => h.2.2.2.1) hP_step (by rw [hq0I]; exact Nat.zero_le _)
      (by rw [hq0I]; exact hq0)
  unfold mulPowLoop
  exact ⟨v, (eq0_1.seq (eq0_2.seq ev)).mono (by rw [hq0I]; simp only [Nat.sub_zero]; omega),
    hvOut, hvMem, hvReg⟩

private def parseHdrPre {r : ℕ} : Code .standard (totalRegs r) := ram[
  rZero ← #0; rOne ← #1; rThree ← #3; rAddr ← #1; rN ← *rAddr; rAddr ← #2; rK ← *rAddr;
  rQ ← rK / rThree; rTmp ← rThree * rQ; rRem ← rK - rTmp;
  rEnc ← #3; rAdjG ← rEnc + rN; rTmp ← rN * rN; rAdjH ← rAdjG + rTmp;
  rTmp ← rK * rK; rWt ← rAdjH + rTmp; rTmp ← rN + rN; rFixBuf ← rEnc + rTmp;
  rTmp ← rN * rN; rFixBuf ← rFixBuf + rTmp; rTmp ← rK * rK; rFixBuf ← rFixBuf + rTmp;
  rTupA ← rFixBuf + rK; rTupB ← rTupA + rQ; rTmp ← rK + rK; rOk0 ← rFixBuf + rTmp ]

private def parseHdrPost {r : ℕ} : Code .standard (totalRegs r) := ram[
  rOk1 ← rOk0 + rM; rOk2 ← rOk1 + rM; rAdjBlow ← rOk2 + rM; rTmp ← rM * rM; rVal ← #9;
  rTmp ← rVal * rTmp; rWtBlow ← rAdjBlow + rTmp; rTmp ← rM + rM; rTmp ← rTmp + rM;
  rWorkBlow ← rWtBlow + rTmp;
  ⟪.op (.copy (swBank ShiftWeights.rN) rN)⟫;
  ⟪.op (.copy (swBank ShiftWeights.rEnc) rEnc)⟫;
  ⟪.op (.copy (swBank ShiftWeights.rWt) rWt)⟫ ]

private def parseHdr {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪parseHdrPre⟫;
  ⟪mulPowLoop rQ rM⟫;
  ⟪mulPowLoop rRem rNRem⟫;
  ⟪parseHdrPost⟫ ]

private def initShiftFin {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪.op (.copy rB (swBank ShiftWeights.rB))⟫;
  rTmp ← rK + rK;
  rTmp ← rTmp * rB;
  rBigM ← rTmp + rOne;
  rTmp ← rK * rB;
  rVal ← #20;
  rVal ← rVal * rBigM;
  rTarget ← rTmp + rVal;
  rOut ← #0 ]

/-- Parses `[n, k, wtEnc, adjG, adjH]`, computes `q = k / 3`, `rem = k % 3`, `m = n ^ q`,
`nRem = n ^ rem`, shifts `wt` to `wt'`, and initializes `M = 2 k B + 1` and
`target = k B + 20 M`. -/
def parseAndShift {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪parseHdr⟫;
  ⟪ShiftWeights.code.rename swBank⟫;
  ⟪initShiftFin⟫ ]

private theorem sw_rN_val : ShiftWeights.rN.val = 0 := rfl
private theorem sw_rEnc_val : ShiftWeights.rEnc.val = 1 := rfl
private theorem sw_rWt_val : ShiftWeights.rWt.val = 2 := rfl

private theorem reg_ne_of_val {r : ℕ} {a b : Fin (totalRegs r)} (h : a.val ≠ b.val) : a ≠ b :=
  fun heq => h (congrArg Fin.val heq)

private theorem set_regs_of_ne {r : ℕ} (d : Data (totalRegs r)) (k : Fin (totalRegs r))
    (v : ℕ) {j : Fin (totalRegs r)} (h : j.val ≠ k.val) :
    (d.set k v).regs j = d.regs j := by
  simp [Data.set_regs, reg_ne_of_val h]

private theorem exec_parseHdrPre {r w n k : ℕ} (hk : 3 ≤ k)
    (x : Data (totalRegs r)) (hx1 : x.mem 1 = n) (hx2 : x.mem 2 = k)
    (hfit : Fits w (3 + 2 * n + n * n + k * k + 2 * k)) :
    ∃ p1, ExecWithin w parseHdrPre x p1 26 ∧
      p1.regs rZero = 0 ∧ p1.regs rOne = 1 ∧ p1.regs rThree = 3 ∧
      p1.regs rN = n ∧ p1.regs rK = k ∧ p1.regs rQ = k / 3 ∧ p1.regs rRem = k % 3 ∧
      p1.regs rEnc = 3 ∧ p1.regs rAdjG = 3 + n ∧ p1.regs rAdjH = 3 + n + n * n ∧
      p1.regs rWt = 3 + n + n * n + k * k ∧
      p1.regs rFixBuf = 3 + 2 * n + n * n + k * k ∧
      p1.regs rTupA = 3 + 2 * n + n * n + k * k + k ∧
      p1.regs rTupB = 3 + 2 * n + n * n + k * k + k + k / 3 ∧
      p1.regs rOk0 = 3 + 2 * n + n * n + k * k + 2 * k ∧
      p1.mem = x.mem := by
  have hf1 : Fits w 1 := hfit.of_le (by omega)
  have hf2 : Fits w 2 := hfit.of_le (by omega)
  have hfK : Fits w k := hfit.of_le (by omega)
  have hf3Q : Fits w (3 * (k / 3)) := hfit.of_le (by omega)
  have hfRem : Fits w (k - 3 * (k / 3)) := hfit.of_le (by omega)
  have hrem_eq : k - 3 * (k / 3) = k % 3 := by omega
  have hfAdjG : Fits w (3 + n) := hfit.of_le (by omega)
  have hfNN : Fits w (n * n) := hfit.of_le (by omega)
  have hfAdjH : Fits w (3 + n + n * n) := hfit.of_le (by omega)
  have hfKK : Fits w (k * k) := hfit.of_le (by omega)
  have hfWt : Fits w (3 + n + n * n + k * k) := hfit.of_le (by omega)
  have hf2N : Fits w (n + n) := hfit.of_le (by omega)
  have hf2N3 : Fits w (3 + (n + n)) := hfit.of_le (by omega)
  have hfFix1 : Fits w (3 + (n + n) + n * n) := hfit.of_le (by omega)
  have hfFix2 : Fits w (3 + (n + n) + n * n + k * k) := hfit.of_le (by omega)
  have hfTA : Fits w (3 + (n + n) + n * n + k * k + k) := hfit.of_le (by omega)
  have hfTB : Fits w (3 + (n + n) + n * n + k * k + k + k / 3) := hfit.of_le (by omega)
  have hf2K : Fits w (k + k) := hfit.of_le (by omega)
  have hfOk0 : Fits w (3 + (n + n) + n * n + k * k + (k + k)) := hfit.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold parseHdrPre
  wram_exec [hx1, hx2, hf1, hf2, hfK, hf3Q, hfRem, hfAdjG, hfNN, hfAdjH, hfKK, hfWt,
    hf2N, hf2N3, hfFix1, hfFix2, hfTA, hfTB, hf2K, hfOk0]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp [hrem_eq], by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, ?_, ?_, ?_, ?_, rfl⟩ <;>
  · wram_simp; ring

private theorem exec_parseHdrPost {r w n k : ℕ} (hm_pos : 1 ≤ n ^ (k / 3))
    (p1 p3 : Data (totalRegs r))
    (h1Zero : p1.regs rZero = 0) (h1One : p1.regs rOne = 1) (h1Three : p1.regs rThree = 3)
    (h1N : p1.regs rN = n) (h1K : p1.regs rK = k) (h1Q : p1.regs rQ = k / 3)
    (h1Enc : p1.regs rEnc = 3)
    (h1AdjG : p1.regs rAdjG = 3 + n) (h1AdjH : p1.regs rAdjH = 3 + n + n * n)
    (h1Wt : p1.regs rWt = 3 + n + n * n + k * k)
    (h1FixBuf : p1.regs rFixBuf = 3 + 2 * n + n * n + k * k)
    (h1TupA : p1.regs rTupA = 3 + 2 * n + n * n + k * k + k)
    (h1TupB : p1.regs rTupB = 3 + 2 * n + n * n + k * k + k + k / 3)
    (h1Ok0 : p1.regs rOk0 = 3 + 2 * n + n * n + k * k + 2 * k)
    (h2Rem : p3.regs rRem = k % 3) (h3M : p3.regs rM = n ^ (k / 3))
    (h3NRem : p3.regs rNRem = n ^ (k % 3))
    (h3Mem : p3.mem = p1.mem)
    (hr23 : ∀ j : Fin (totalRegs r), j ≠ rM → j ≠ rNRem → j ≠ rI → p3.regs j = p1.regs j)
    (hfit_mem : Fits w (3 + 2 * n + n * n + k * k + 2 * k + 6 * n ^ (k / 3) +
      9 * (n ^ (k / 3) * n ^ (k / 3)) + 2)) :
    ∃ p4, ExecWithin w parseHdrPost p3 p4 13 ∧
      p4.regs rZero = 0 ∧ p4.regs rOne = 1 ∧ p4.regs rThree = 3 ∧
      p4.regs rN = n ∧ p4.regs rK = k ∧ p4.regs rQ = k / 3 ∧ p4.regs rRem = k % 3 ∧
      p4.regs rM = n ^ (k / 3) ∧ p4.regs rNRem = n ^ (k % 3) ∧
      p4.regs rEnc = 3 ∧ p4.regs rAdjG = 3 + n ∧ p4.regs rAdjH = 3 + n + n * n ∧
      p4.regs rWt = 3 + n + n * n + k * k ∧
      p4.regs rFixBuf = 3 + 2 * n + n * n + k * k ∧
      p4.regs rTupA = 3 + 2 * n + n * n + k * k + k ∧
      p4.regs rTupB = 3 + 2 * n + n * n + k * k + k + k / 3 ∧
      p4.regs rOk0 = 3 + 2 * n + n * n + k * k + 2 * k ∧
      p4.regs rOk1 = 3 + 2 * n + n * n + k * k + 2 * k + n ^ (k / 3) ∧
      p4.regs rOk2 = 3 + 2 * n + n * n + k * k + 2 * k + 2 * n ^ (k / 3) ∧
      p4.regs rAdjBlow = 3 + 2 * n + n * n + k * k + 2 * k + 3 * n ^ (k / 3) ∧
      p4.regs rWtBlow = 3 + 2 * n + n * n + k * k + 2 * k + 3 * n ^ (k / 3) +
        9 * (n ^ (k / 3) * n ^ (k / 3)) ∧
      p4.regs rWorkBlow = 3 + 2 * n + n * n + k * k + 2 * k + 6 * n ^ (k / 3) +
        9 * (n ^ (k / 3) * n ^ (k / 3)) ∧
      p4.regs (swBank ShiftWeights.rN) = n ∧
      p4.regs (swBank ShiftWeights.rEnc) = 3 ∧
      p4.regs (swBank ShiftWeights.rWt) = 3 + n + n * n + k * k ∧
      p4.mem = p1.mem := by
  have hr23_ne : ∀ j : Fin (totalRegs r),
      j.val ≠ 7 → j.val ≠ 8 → j.val ≠ 29 → p3.regs j = p1.regs j := fun j h7 h8 h29 =>
    hr23 j (reg_ne_of_val h7) (reg_ne_of_val h8) (reg_ne_of_val h29)
  have h3_eq : ∀ j : Fin (totalRegs r),
      j.val ≤ 6 ∨ (9 ≤ j.val ∧ j.val ≤ 21) → p3.regs j = p1.regs j := fun j hj =>
    hr23_ne j (by omega) (by omega) (by omega)
  have h3Ok0 : p3.regs rOk0 = 3 + 2 * n + n * n + k * k + 2 * k :=
    (h3_eq _ (by dsimp only; decide)).trans h1Ok0
  have h3N : p3.regs rN = n := (h3_eq _ (by dsimp only; decide)).trans h1N
  have h3Enc : p3.regs rEnc = 3 := (h3_eq _ (by dsimp only; decide)).trans h1Enc
  have h3Wt : p3.regs rWt = 3 + n + n * n + k * k := (h3_eq _ (by dsimp only; decide)).trans h1Wt
  have hf9 : Fits w 9 := hfit_mem.of_le (by nlinarith)
  have hfOk1 : Fits w (3 + 2 * n + n * n + k * k + 2 * k + n ^ (k / 3)) :=
    hfit_mem.of_le (by omega)
  have hfOk2 : Fits w (3 + 2 * n + n * n + k * k + 2 * k + n ^ (k / 3) + n ^ (k / 3)) :=
    hfit_mem.of_le (by omega)
  have hfAB : Fits w (3 + 2 * n + n * n + k * k + 2 * k + n ^ (k / 3) + n ^ (k / 3) +
      n ^ (k / 3)) := hfit_mem.of_le (by omega)
  have hfMM : Fits w (n ^ (k / 3) * n ^ (k / 3)) := hfit_mem.of_le (by omega)
  have hf9MM : Fits w (9 * (n ^ (k / 3) * n ^ (k / 3))) := hfit_mem.of_le (by omega)
  have hfWB : Fits w (3 + 2 * n + n * n + k * k + 2 * k + n ^ (k / 3) + n ^ (k / 3) +
      n ^ (k / 3) + 9 * (n ^ (k / 3) * n ^ (k / 3))) := hfit_mem.of_le (by omega)
  have hf2M : Fits w (n ^ (k / 3) + n ^ (k / 3)) := hfit_mem.of_le (by omega)
  have hf3M : Fits w (n ^ (k / 3) + n ^ (k / 3) + n ^ (k / 3)) := hfit_mem.of_le (by omega)
  have hfWkB : Fits w (3 + 2 * n + n * n + k * k + 2 * k + n ^ (k / 3) + n ^ (k / 3) +
      n ^ (k / 3) + 9 * (n ^ (k / 3) * n ^ (k / 3)) +
      (n ^ (k / 3) + n ^ (k / 3) + n ^ (k / 3))) := hfit_mem.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold parseHdrPost
  wram_exec [h3Ok0, h3M, h3N, h3Enc, h3Wt, hf9, hfOk1, hfOk2, hfAB, hfMM, hf9MM, hfWB, hf2M, hf3M,
    hfWkB]
  refine ⟨(h3_eq _ (by dsimp only; decide)).trans h1Zero,
    (h3_eq _ (by dsimp only; decide)).trans h1One,
    (h3_eq _ (by dsimp only; decide)).trans h1Three, h3N,
    (h3_eq _ (by dsimp only; decide)).trans h1K,
    (h3_eq _ (by dsimp only; decide)).trans h1Q, h2Rem, h3M, h3NRem, h3Enc,
    (h3_eq _ (by dsimp only; decide)).trans h1AdjG,
    (h3_eq _ (by dsimp only; decide)).trans h1AdjH, h3Wt,
    (h3_eq _ (by dsimp only; decide)).trans h1FixBuf,
    (h3_eq _ (by dsimp only; decide)).trans h1TupA,
    (h3_eq _ (by dsimp only; decide)).trans h1TupB, h3Ok0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h3Mem⟩
  · wram_simp [h3Ok0, h3M]
  · wram_simp [h3Ok0, h3M]; ring
  · wram_simp [h3Ok0, h3M]; ring
  · wram_simp [h3Ok0, h3M]; ring
  · wram_simp [h3Ok0, h3M]; ring
  · simp only [Data.set_regs, Function.update, Fin.ext_iff, callerRegs_eq,
      sw_rN_val, sw_rEnc_val, sw_rWt_val]; simp
  · simp only [Data.set_regs, Function.update, Fin.ext_iff, callerRegs_eq,
      sw_rN_val, sw_rEnc_val, sw_rWt_val]; simp
  · simp only [Data.set_regs, Function.update, Fin.ext_iff, callerRegs_eq,
      sw_rN_val, sw_rEnc_val, sw_rWt_val]; simp

private theorem exec_initShiftFin {r w n k B W : ℕ}
    (p4 p5 : Data (totalRegs r))
    (h4Zero : p4.regs rZero = 0) (h4One : p4.regs rOne = 1) (h4Three : p4.regs rThree = 3)
    (h4N : p4.regs rN = n) (h4K : p4.regs rK = k) (h4Q : p4.regs rQ = k / 3)
    (h4Rem : p4.regs rRem = k % 3) (h4M : p4.regs rM = n ^ (k / 3))
    (h4NRem : p4.regs rNRem = n ^ (k % 3)) (h4Enc : p4.regs rEnc = 3)
    (h4AdjG : p4.regs rAdjG = 3 + n) (h4AdjH : p4.regs rAdjH = 3 + n + n * n)
    (h4Wt : p4.regs rWt = 3 + n + n * n + k * k)
    (h4FixBuf : p4.regs rFixBuf = 3 + 2 * n + n * n + k * k)
    (h4TupA : p4.regs rTupA = 3 + 2 * n + n * n + k * k + k)
    (h4TupB : p4.regs rTupB = 3 + 2 * n + n * n + k * k + k + k / 3)
    (h4Ok0 : p4.regs rOk0 = 3 + 2 * n + n * n + k * k + 2 * k)
    (h4Ok1 : p4.regs rOk1 = 3 + 2 * n + n * n + k * k + 2 * k + n ^ (k / 3))
    (h4Ok2 : p4.regs rOk2 = 3 + 2 * n + n * n + k * k + 2 * k + 2 * n ^ (k / 3))
    (h4AdjBlow : p4.regs rAdjBlow = 3 + 2 * n + n * n + k * k + 2 * k + 3 * n ^ (k / 3))
    (h4WtBlow : p4.regs rWtBlow = 3 + 2 * n + n * n + k * k + 2 * k + 3 * n ^ (k / 3) +
      9 * (n ^ (k / 3) * n ^ (k / 3)))
    (h4WorkBlow : p4.regs rWorkBlow = 3 + 2 * n + n * n + k * k + 2 * k + 6 * n ^ (k / 3) +
      9 * (n ^ (k / 3) * n ^ (k / 3)))
    (h5SWB : p5.regs (swBank ShiftWeights.rB) = B)
    (h5R : ∀ j : Fin (totalRegs r), j.val < callerRegs → p5.regs j = p4.regs j)
    (hyBW : B ≤ W) (hfit_mem : Fits w (k + k)) (hfit_wt : Fits w (41 * k * W + 25)) :
    ∃ y, ExecWithin w initShiftFin p5 y 9 ∧
      FixedRegs n k B y ∧ y.regs rOut = 0 ∧ y.mem = p5.mem := by
  have h5K : p5.regs rK = k := (h5R rK (by rw [callerRegs_eq]; dsimp only; decide)).trans h4K
  have h5One : p5.regs rOne = 1 :=
    (h5R rOne (by rw [callerRegs_eq]; dsimp only; decide)).trans h4One
  have hf2kB : Fits w (2 * k * B) := hfit_wt.of_le (by nlinarith only [hyBW])
  have hf2kB' : Fits w ((k + k) * B) := by rwa [show (k + k) * B = 2 * k * B by ring]
  have hfBigM : Fits w (2 * k * B + 1) := hfit_wt.of_le (by nlinarith only [hyBW])
  have hfBigM' : Fits w ((k + k) * B + 1) := by rwa [show (k + k) * B = 2 * k * B by ring]
  have hfkB : Fits w (k * B) := hfit_wt.of_le (by nlinarith only [hyBW])
  have hf20M : Fits w (20 * (2 * k * B + 1)) := hfit_wt.of_le (by nlinarith only [hyBW])
  have hf20M' : Fits w (20 * ((k + k) * B + 1)) := by rwa [show (k + k) * B = 2 * k * B by ring]
  have hfTgt : Fits w (k * B + 20 * (2 * k * B + 1)) := hfit_wt.of_le (by nlinarith only [hyBW])
  have hfTgt' : Fits w (k * B + 20 * ((k + k) * B + 1)) := by
    rwa [show (k + k) * B = 2 * k * B by ring]
  have hf20 : Fits w 20 := hfit_wt.of_le (by omega)
  have hy_le21 : ∀ j : Fin (totalRegs r), j.val ≤ 21 → ∀ a b c d e f g h,
      (((((((((p5.set rB a).set rTmp b).set rTmp c).set rBigM d).set rTmp e).set rVal f).set
        rVal g).set rTarget h).set rOut 0).regs j = p4.regs j := by
    intro j hj a b c d e f g h
    repeat rw [set_regs_of_ne _ _ _ (by dsimp only; omega)]
    exact h5R j (by rw [callerRegs_eq]; omega)
  refine WP.exists_execWithin ?_
  unfold initShiftFin
  wram_exec [h5SWB, h5K, h5One, hfit_mem, hf2kB', hfBigM', hfkB, hf20, hf20M', hfTgt']
  refine ⟨{
    hr0 := (hy_le21 rZero (by dsimp only; decide) _ _ _ _ _ _ _ _).trans h4Zero
    hr1 := (hy_le21 rOne (by dsimp only; decide) _ _ _ _ _ _ _ _).trans h4One
    hr3 := (hy_le21 rThree (by dsimp only; decide) _ _ _ _ _ _ _ _).trans h4Three
    hrN := (hy_le21 rN (by dsimp only; decide) _ _ _ _ _ _ _ _).trans h4N
    hrK := (hy_le21 rK (by dsimp only; decide) _ _ _ _ _ _ _ _).trans h4K
    hrQ := (hy_le21 rQ (by dsimp only; decide) _ _ _ _ _ _ _ _).trans h4Q
    hrRem := (hy_le21 rRem (by dsimp only; decide) _ _ _ _ _ _ _ _).trans h4Rem
    hrM := (hy_le21 rM (by dsimp only; decide) _ _ _ _ _ _ _ _).trans h4M
    hrNRem := (hy_le21 rNRem (by dsimp only; decide) _ _ _ _ _ _ _ _).trans h4NRem
    hrEnc := (hy_le21 rEnc (by dsimp only; decide) _ _ _ _ _ _ _ _).trans h4Enc
    hrAdjG := (hy_le21 rAdjG (by dsimp only; decide) _ _ _ _ _ _ _ _).trans h4AdjG
    hrAdjH := (hy_le21 rAdjH (by dsimp only; decide) _ _ _ _ _ _ _ _).trans h4AdjH
    hrWt := (hy_le21 rWt (by dsimp only; decide) _ _ _ _ _ _ _ _).trans h4Wt
    hrFixBuf := (hy_le21 rFixBuf (by dsimp only; decide) _ _ _ _ _ _ _ _).trans h4FixBuf
    hrTupA := (hy_le21 rTupA (by dsimp only; decide) _ _ _ _ _ _ _ _).trans h4TupA
    hrTupB := (hy_le21 rTupB (by dsimp only; decide) _ _ _ _ _ _ _ _).trans h4TupB
    hrOk0 := (hy_le21 rOk0 (by dsimp only; decide) _ _ _ _ _ _ _ _).trans h4Ok0
    hrOk1 := (hy_le21 rOk1 (by dsimp only; decide) _ _ _ _ _ _ _ _).trans h4Ok1
    hrOk2 := (hy_le21 rOk2 (by dsimp only; decide) _ _ _ _ _ _ _ _).trans h4Ok2
    hrAdjBlow := (hy_le21 rAdjBlow (by dsimp only; decide) _ _ _ _ _ _ _ _).trans h4AdjBlow
    hrWtBlow := (hy_le21 rWtBlow (by dsimp only; decide) _ _ _ _ _ _ _ _).trans h4WtBlow
    hrWorkBlow := (hy_le21 rWorkBlow (by dsimp only; decide) _ _ _ _ _ _ _ _).trans h4WorkBlow
    hrB := by wram_simp
    hrBigM := by wram_simp; ring
    hrTarget := by wram_simp; ring }, by wram_simp, rfl⟩

theorem exec_parseAndShift {r w n k W : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k)
    (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ) (H : SimpleGraph (Fin k))
    (hW : ∀ v, |wt v| ≤ W)
    (hfit_mem : Fits w (3 + 2 * n + n * n + k * k + 2 * k + 6 * n ^ (k / 3) +
      9 * (n ^ (k / 3) * n ^ (k / 3)) + 2))
    (hfit_wt : Fits w (41 * k * W + 25)) :
    let x : Data (totalRegs r) := Data.init (encodePatternNWT n k G wt H)
    ∃ (y : Data (totalRegs r)) (B : ℕ),
      ExecWithin w parseAndShift x y (21 * n + 4 * k + 70) ∧
      B ≤ W ∧ (∀ v, |wt v| ≤ B) ∧
      FixedRegs n k B y ∧ y.regs rOut = 0 ∧
      (∀ u v : Fin n, y.mem (3 + n + u.val * n + v.val) =
        let _ := Classical.decRel G.Adj; if G.Adj u v then 1 else 0) ∧
      (∀ a b : Fin k, y.mem (3 + n + n * n + a.val * k + b.val) =
        let _ := Classical.decRel H.Adj; if H.Adj a b then 1 else 0) ∧
      (∀ v : Fin n, y.mem (3 + n + n * n + k * k + v.val) = shiftedWeight wt B v) := by
  classical
  have hinit := init_encodePatternNWT (r := totalRegs r) n k G wt H
  dsimp only at hinit ⊢
  generalize (Data.init (encodePatternNWT n k G wt H) : Data (totalRegs r)) = x at hinit ⊢
  have hx1 : x.mem 1 = n := hinit.2.1
  have hx2 : x.mem 2 = k := hinit.2.2.1
  have hm_ge_n : n ≤ n ^ (k / 3) := by
    have hq : 1 ≤ k / 3 := by omega
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ (k / 3) := Nat.pow_le_pow_right hn hq
  have hnrem_le : n ^ (k % 3) ≤ n ^ (k / 3) * n ^ (k / 3) := by
    have hlt3 : k % 3 ≤ 2 := by omega
    calc n ^ (k % 3) ≤ n ^ 2 := Nat.pow_le_pow_right hn hlt3
      _ = n * n := by ring
      _ ≤ n ^ (k / 3) * n ^ (k / 3) := Nat.mul_le_mul hm_ge_n hm_ge_n
  have hn2_le : n * n ≤ n ^ (k / 3) * n ^ (k / 3) := Nat.mul_le_mul hm_ge_n hm_ge_n
  have hf_pre : Fits w (3 + 2 * n + n * n + k * k + 2 * k) := hfit_mem.of_le (by omega)
  have hf_m2 : Fits w (n ^ (k / 3) + k / 3 + 2) := hfit_mem.of_le (by
    have : n ^ (k / 3) ≤ n ^ (k / 3) * n ^ (k / 3) := Nat.le_mul_self _
    omega)
  have hf_nrem : Fits w (n ^ (k % 3) + k % 3 + 2) := hfit_mem.of_le (by omega)
  have hf_sw_mem : Fits w (3 + n + n * n + k * k + n + 1) := hfit_mem.of_le (by omega)
  have hf_sw_wt : Fits w (2 * W + 1) := hfit_wt.of_le (by nlinarith only [hk])
  have hf_2k : Fits w (k + k) := hfit_mem.of_le (by omega)
  have htime : 26 + ((4 * (k / 3) + 4) + ((4 * (k % 3) + 4) + 13)) + ((21 * n + 10) + 9) ≤
      21 * n + 4 * k + 70 := by omega
  obtain ⟨p1, ep1, h1Zero, h1One, h1Three, h1N, h1K, h1Q, h1Rem, h1Enc, h1AdjG, h1AdjH,
    h1Wt, h1FixBuf, h1TupA, h1TupB, h1Ok0, h1Mem⟩ :=
    exec_parseHdrPre hk x hx1 hx2 hf_pre
  obtain ⟨p2, ep2, h2M, h2Mem, h2Reg⟩ :=
    exec_mulPowLoop hn (r := r) rQ rM p1
      (reg_ne_of_val (by dsimp only; decide)) (reg_ne_of_val (by dsimp only; decide))
      (reg_ne_of_val (by dsimp only; decide)) (reg_ne_of_val (by dsimp only; decide))
      (reg_ne_of_val (by dsimp only; decide)) (reg_ne_of_val (by dsimp only; decide))
      (reg_ne_of_val (by dsimp only; decide)) (reg_ne_of_val (by dsimp only; decide))
      (reg_ne_of_val (by dsimp only; decide)) h1N h1One h1Q hf_m2
  have h2Rem : p2.regs rRem = k % 3 :=
    (h2Reg _ (reg_ne_of_val (by dsimp only; decide))
      (reg_ne_of_val (by dsimp only; decide))).trans h1Rem
  have h2N : p2.regs rN = n :=
    (h2Reg _ (reg_ne_of_val (by dsimp only; decide))
      (reg_ne_of_val (by dsimp only; decide))).trans h1N
  have h2One : p2.regs rOne = 1 :=
    (h2Reg _ (reg_ne_of_val (by dsimp only; decide))
      (reg_ne_of_val (by dsimp only; decide))).trans h1One
  obtain ⟨p3, ep3, h3NRem, h3Mem, h3Reg⟩ :=
    exec_mulPowLoop hn (r := r) rRem rNRem p2
      (reg_ne_of_val (by dsimp only; decide)) (reg_ne_of_val (by dsimp only; decide))
      (reg_ne_of_val (by dsimp only; decide)) (reg_ne_of_val (by dsimp only; decide))
      (reg_ne_of_val (by dsimp only; decide)) (reg_ne_of_val (by dsimp only; decide))
      (reg_ne_of_val (by dsimp only; decide)) (reg_ne_of_val (by dsimp only; decide))
      (reg_ne_of_val (by dsimp only; decide)) h2N h2One h2Rem hf_nrem
  have hr23 : ∀ (j : Fin (totalRegs r)), j ≠ rM → j ≠ rNRem → j ≠ rI → p3.regs j = p1.regs j :=
    fun j h1 h2 h3 => (h3Reg j h2 h3).trans (h2Reg j h1 h3)
  have h3M : p3.regs rM = n ^ (k / 3) :=
    (h3Reg _ (reg_ne_of_val (by dsimp only; decide))
      (reg_ne_of_val (by dsimp only; decide))).trans h2M
  have h2Rem' : p3.regs rRem = k % 3 :=
    (h3Reg _ (reg_ne_of_val (by dsimp only; decide))
      (reg_ne_of_val (by dsimp only; decide))).trans h2Rem
  obtain ⟨p4, ep4, h4Zero, h4One, h4Three, h4N, h4K, h4Q, h4Rem, h4M, h4NRem, h4Enc,
    h4AdjG, h4AdjH, h4Wt, h4FixBuf, h4TupA, h4TupB, h4Ok0, h4Ok1, h4Ok2, h4AdjBlow,
    h4WtBlow, h4WorkBlow, h4SWN, h4SWEnc, h4SWWt, h4Mem'⟩ :=
    exec_parseHdrPost (Nat.pow_pos hn) p1 p3 h1Zero h1One h1Three h1N h1K h1Q h1Enc h1AdjG h1AdjH
      h1Wt h1FixBuf h1TupA h1TupB h1Ok0 h2Rem' h3M h3NRem (h3Mem.trans h2Mem) hr23 hfit_mem
  have h4Mem : p4.mem = x.mem := h4Mem'.trans h1Mem
  have hsw_disj : 3 + n ≤ 3 + n + n * n + k * k :=
    (Nat.le_add_right (3 + n) (n * n)).trans (Nat.le_add_right _ _)
  obtain ⟨ySW, B, eySW, _, _, _, hyB, hyBW, hyBall, hyWt, hyMod⟩ :=
    ShiftWeights.exec (p4.comap swBank) wt hW hsw_disj hf_sw_mem hf_sw_wt h4SWN h4SWEnc h4SWWt
      (fun v => by change p4.mem _ = _; rw [h4Mem]; exact hinit.2.2.2.1 v)
  obtain ⟨p5, ep5, hp5_eq, hp5_fr⟩ :=
    ExecWithin.rename_post (Q := fun d => d = ySW) swBank_injective ⟨ySW, eySW, rfl⟩
  have h5SWB : p5.regs (swBank ShiftWeights.rB) = B :=
    (congrArg (fun d => d.regs ShiftWeights.rB) hp5_eq).trans hyB
  have h5R : ∀ j : Fin (totalRegs r), j.val < callerRegs → p5.regs j = p4.regs j :=
    fun j hj => hp5_fr j (caller_ne_swBank j hj)
  have h5Mod : Modifies (Block.mk (3 + n + n * n + k * k) n).footprint p4.mem p5.mem := by
    intro a ha
    change (p5.comap swBank).mem a = (p4.comap swBank).mem a
    rw [hp5_eq]; exact hyMod a ha
  have h5Wt : ∀ v : Fin n, p5.mem (3 + n + n * n + k * k + v.val) = shiftedWeight wt B v := by
    intro v; change (p5.comap swBank).mem _ = _; rw [hp5_eq]; exact hyWt v
  obtain ⟨y, ey, hyFix, hyOut, hyMem⟩ :=
    exec_initShiftFin p4 p5 h4Zero h4One h4Three h4N h4K h4Q h4Rem h4M h4NRem h4Enc
      h4AdjG h4AdjH h4Wt h4FixBuf h4TupA h4TupB h4Ok0 h4Ok1 h4Ok2 h4AdjBlow
      h4WtBlow h4WorkBlow h5SWB h5R hyBW hf_2k hfit_wt
  have hpres_lt : ∀ a < 3 + n + n * n + k * k, y.mem a = x.mem a := fun a ha => by
    rw [hyMem, Modifies.block_iff.mp h5Mod a (Or.inl ha), h4Mem]
  refine ⟨y, B, ?_, hyBW, hyBall, hyFix, hyOut, fun u v => ?_, fun a b => ?_, fun v => ?_⟩
  · unfold parseAndShift parseHdr
    have hp1_full : ExecWithin w parseHdr x p4 _ := ep1.seq (ep2.seq (ep3.seq ep4))
    exact (hp1_full.seq (ep5.seq ey)).mono htime
  · have hu1 : (u.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n u.isLt
    rw [Nat.add_mul, Nat.one_mul] at hu1
    have hlt : 3 + n + u.val * n + v.val < 3 + n + n * n + k * k :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left v.isLt _)
        (Nat.le_add_right_of_le (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hu1 _))
    rw [hpres_lt _ hlt]; exact hinit.2.2.2.2.1 u v
  · have ha1 : (a.val + 1) * k ≤ k * k := Nat.mul_le_mul_right k a.isLt
    rw [Nat.add_mul, Nat.one_mul] at ha1
    have hlt : 3 + n + n * n + a.val * k + b.val < 3 + n + n * n + k * k :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left b.isLt _)
        (by rw [Nat.add_assoc (3 + n + n * n)]; exact Nat.add_le_add_left ha1 _)
    rw [hpres_lt _ hlt]; exact hinit.2.2.2.2.2 a b
  · rw [hyMem]; exact h5Wt v

/-! ### 6. Fixed-Tuple Validator `checkFixed` -/

private def checkFixedPair {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rFixBuf;
  rU ← *rAddr;
  rAddr ← rFixBuf + rOne;
  rV ← *rAddr;
  if rU = rV then [ rValid ← #0 ] else [ rAddr ← rAddr ];
  rIU ← rThree * rQ;
  rIV ← rIU + rOne;
  rTmp ← rIU * rK;
  rTmp ← rTmp + rIV;
  rAddr ← rAdjH + rTmp;
  rVal ← *rAddr;
  if rVal = rOne then [
    rTmp ← rU * rN;
    rTmp ← rTmp + rV;
    rAddr ← rAdjG + rTmp;
    rVal ← *rAddr;
    if rVal = rOne then [ rAddr ← rAddr ] else [ rValid ← #0 ]
  ] else [ rAddr ← rAddr ] ]

/-- Checks whether the `rem`-tuple decoded in `[fixBuf, fixBuf + rem)` is injective and preserves
`H`-edges among the last `rem` pattern vertices, writing `1` or `0` to `rValid`. -/
def checkFixed {r : ℕ} : Code .standard (totalRegs r) := ram[
  rValid ← #1;
  rTmp ← #2;
  if rRem = rTmp then [ ⟪checkFixedPair⟫ ] else [ rAddr ← rAddr ] ]

theorem exec_checkFixed {r w n k B : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin k))
    (fixed : Fin (k % 3) → Fin n) (u : Data (totalRegs r))
    (hFix : FixedRegs n k B u)
    (hfit_mem : Fits w (3 + 2 * n + n * n + k * k + 2 * k + 2))
    (hmAdjG : ∀ a b : Fin n, u.mem (3 + n + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0)
    (hmAdjH : ∀ a b : Fin k, u.mem (3 + n + n * n + a.val * k + b.val) =
      let _ := Classical.decRel H.Adj; if H.Adj a b then 1 else 0)
    (hmFix : ∀ j : Fin (k % 3), u.mem (3 + 2 * n + n * n + k * k + j.val) = (fixed j).val) :
    ∃ v : Data (totalRegs r),
      ExecWithin w checkFixed u v 25 ∧
      FixedRegs n k B v ∧ v.regs rOut = u.regs rOut ∧ v.regs rFixIdx = u.regs rFixIdx ∧
      v.mem = u.mem ∧ v.regs rValid ≤ 1 ∧
      (v.regs rValid = 1 ↔
        Function.Injective fixed ∧
        ∀ i j : Fin (k % 3), H.Adj (patternIdxR i) (patternIdxR j) →
          G.Adj (fixed i) (fixed j)) := by
  classical
  have hfit2 : Fits w 2 := hfit_mem.of_le (by omega)
  by_cases hrem2 : k % 3 = 2
  · let f0 := fixed ⟨0, by omega⟩
    let f1 := fixed ⟨1, by omega⟩
    let i0 : Fin k := patternIdxR ⟨0, by omega⟩
    let i1 : Fin k := patternIdxR ⟨1, by omega⟩
    have hi0 : i0.val = 3 * (k / 3) := rfl
    have hi1 : i1.val = 3 * (k / 3) + 1 := rfl
    have hmF0 : u.mem (3 + 2 * n + n * n + k * k) = f0.val := by
      simpa using hmFix ⟨0, by omega⟩
    have hmF1 : u.mem (3 + 2 * n + n * n + k * k + 1) = f1.val := hmFix ⟨1, by omega⟩
    have hmH01 : u.mem (3 + n + n * n + (3 * (k / 3) * k + (3 * (k / 3) + 1))) =
        if H.Adj i0 i1 then 1 else 0 := by
      simpa [hi0, hi1, Nat.add_assoc] using hmAdjH i0 i1
    have hf01 : f0.val * n + f1.val < n * n := by
      have h1 : (f0.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n f0.isLt
      rw [Nat.add_mul, Nat.one_mul] at h1; have := f1.isLt; omega
    have hmG01 : u.mem (3 + n + (f0.val * n + f1.val)) = if G.Adj f0 f1 then 1 else 0 := by
      simpa [Nat.add_assoc] using hmAdjG f0 f1
    have hi01 : 3 * (k / 3) * k + (3 * (k / 3) + 1) < k * k := by
      have h1 : (3 * (k / 3) + 1) * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have hf1 : Fits w (3 + 2 * n + n * n + k * k + 1) := hfit_mem.of_le (by omega)
    have hfIU : Fits w (3 * (k / 3)) := hfit_mem.of_le (by omega)
    have hfIV : Fits w (3 * (k / 3) + 1) := hfit_mem.of_le (by omega)
    have hfIUK : Fits w (3 * (k / 3) * k) := hfit_mem.of_le (by omega)
    have hfIUKV : Fits w (3 * (k / 3) * k + (3 * (k / 3) + 1)) := hfit_mem.of_le (by omega)
    have hfAdjH : Fits w (3 + n + n * n + (3 * (k / 3) * k + (3 * (k / 3) + 1))) :=
      hfit_mem.of_le (by omega)
    have hfUN : Fits w (f0.val * n) := hfit_mem.of_le (by omega)
    have hfUNV : Fits w (f0.val * n + f1.val) := hfit_mem.of_le (by omega)
    have hfAdjG : Fits w (3 + n + (f0.val * n + f1.val)) := hfit_mem.of_le (by omega)
    have hequiv : (f0 ≠ f1 ∧ (H.Adj i0 i1 → G.Adj f0 f1)) ↔
        (Function.Injective fixed ∧
          ∀ i j : Fin (k % 3), H.Adj (patternIdxR i) (patternIdxR j) →
            G.Adj (fixed i) (fixed j)) := by
      constructor
      · rintro ⟨hne, hadj⟩
        refine ⟨fun a b hab => ?_, fun a b h => ?_⟩
        · rcases (by have := a.isLt; omega : a.val = 0 ∨ a.val = 1) with ha | ha <;>
            rcases (by have := b.isLt; omega : b.val = 0 ∨ b.val = 1) with hb | hb
          · exact Fin.ext (by omega)
          · rw [show a = ⟨0, by omega⟩ from Fin.ext ha,
              show b = ⟨1, by omega⟩ from Fin.ext hb] at hab; exact absurd hab hne
          · rw [show a = ⟨1, by omega⟩ from Fin.ext ha,
              show b = ⟨0, by omega⟩ from Fin.ext hb] at hab; exact absurd hab.symm hne
          · exact Fin.ext (by omega)
        · rcases (by have := a.isLt; omega : a.val = 0 ∨ a.val = 1) with ha | ha <;>
            rcases (by have := b.isLt; omega : b.val = 0 ∨ b.val = 1) with hb | hb
          · have hab : a = b := Fin.ext (by omega); exact absurd (hab ▸ h) (H.loopless.irrefl _)
          · rw [show a = ⟨0, by omega⟩ from Fin.ext ha,
              show b = ⟨1, by omega⟩ from Fin.ext hb] at h ⊢; exact hadj h
          · rw [show a = ⟨1, by omega⟩ from Fin.ext ha,
              show b = ⟨0, by omega⟩ from Fin.ext hb] at h ⊢
            exact (G.adj_comm _ _).mp (hadj ((H.adj_comm _ _).mp h))
          · have hab : a = b := Fin.ext (by omega); exact absurd (hab ▸ h) (H.loopless.irrefl _)
      · rintro ⟨hinj, hadj⟩
        exact ⟨fun h => by have := congrArg Fin.val (hinj h); simp at this,
          fun h => hadj ⟨0, by omega⟩ ⟨1, by omega⟩ h⟩
    refine WP.exists_execWithin ?_
    unfold checkFixed checkFixedPair
    by_cases hne : f0.val = f1.val
    · by_cases hH : H.Adj i0 i1 <;> by_cases hG : G.Adj f0 f1
      all_goals
        have hmH' : u.mem (3 + n + n * n + (3 * (k / 3) * k + (3 * (k / 3) + 1))) =
            if H.Adj i0 i1 then 1 else 0 := hmH01
        simp only [hH, ↓reduceIte] at hmH'
        have hmG' : u.mem (3 + n + (f0.val * n + f1.val)) = if G.Adj f0 f1 then 1 else 0 := hmG01
        simp only [hG, ↓reduceIte] at hmG'
        simp only [hne] at hmG' hfUN hfUNV hfAdjG
        wram_exec [hFix.hrRem, hrem2, hFix.hrFixBuf, hFix.hr1, hmF0, hmF1, hne, hFix.hr3,
          hFix.hrQ, hFix.hrK, hFix.hrAdjH, hmH', hFix.hrN, hFix.hrAdjG, hmG',
          hfit2, hf1, hfIU, hfIV, hfIUK, hfIUKV, hfAdjH, hfUN, hfUNV, hfAdjG]
        refine ⟨by simpa [FixedRegs.set_scratch_iff] using hFix, by wram_simp, by wram_simp, rfl,
          by wram_simp, ?_⟩
        wram_simp [← hequiv]
        have heq' : f0 = f1 := Fin.ext hne
        simp [heq', hH]
    · by_cases hH : H.Adj i0 i1 <;> by_cases hG : G.Adj f0 f1
      all_goals
        have hmH' : u.mem (3 + n + n * n + (3 * (k / 3) * k + (3 * (k / 3) + 1))) =
            if H.Adj i0 i1 then 1 else 0 := hmH01
        simp only [hH, ↓reduceIte] at hmH'
        have hmG' : u.mem (3 + n + (f0.val * n + f1.val)) = if G.Adj f0 f1 then 1 else 0 := hmG01
        simp only [hG, ↓reduceIte] at hmG'
        wram_exec [hFix.hrRem, hrem2, hFix.hrFixBuf, hFix.hr1, hmF0, hmF1, hne, hFix.hr3,
          hFix.hrQ, hFix.hrK, hFix.hrAdjH, hmH', hFix.hrN, hFix.hrAdjG, hmG',
          hfit2, hf1, hfIU, hfIV, hfIUK, hfIUKV, hfAdjH, hfUN, hfUNV, hfAdjG]
        refine ⟨by simpa [FixedRegs.set_scratch_iff] using hFix, by wram_simp, by wram_simp, rfl,
          by wram_simp, ?_⟩
        wram_simp [← hequiv]
        have hne' : f0 ≠ f1 := fun h => hne (congrArg Fin.val h)
        simp [hne', hH, hG]
  · have hrem_lt2 : k % 3 ≤ 1 := by omega
    have htriv : Function.Injective fixed ∧
        ∀ i j : Fin (k % 3), H.Adj (patternIdxR i) (patternIdxR j) → G.Adj (fixed i) (fixed j) := by
      refine ⟨fun a b _ => Fin.ext (by omega), fun a b h => ?_⟩
      have hab : a = b := Fin.ext (by omega)
      subst hab; exact absurd h (H.loopless.irrefl _)
    refine WP.exists_execWithin ?_
    unfold checkFixed
    wram_exec [hFix.hrRem, hrem2, hfit2]
    exact ⟨by simpa [FixedRegs.set_scratch_iff] using hFix, by wram_simp, by wram_simp, rfl,
      by wram_simp, by wram_simp; exact iff_of_true trivial htriv⟩

end PatternNWT

end Papers.arxiv_2605_08588
