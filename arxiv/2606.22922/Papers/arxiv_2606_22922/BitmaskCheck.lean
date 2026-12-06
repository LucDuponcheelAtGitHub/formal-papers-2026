module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgi Butbaia, Paul Orland, Coco Huang,
   Davide Passaro, Lucas Fagan, Michele Tarquini, Hailong Dao, David Eisenbud, Ali Shehper,
   Sergei Gukov, "Hierarchical Reinforcement Learning for Sparse-Reward Search in Commutative
   Algebra", arXiv:2606.22922 (v1), https://arxiv.org/abs/2606.22922v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22922.IdealOperations

import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.BitVec

/-!
# Bitmask Certificate Engine and Variable-Relabeling Transfer

This module provides the computable bitmask verification engine and variable-relabeling transfer
infrastructure used to kernel-verify concrete non-Hirsch equigenerated squarefree monomial ideals
in *Hierarchical Reinforcement Learning for Sparse-Reward Search in Commutative Algebra*
(`arXiv:2606.22922v1`):

1. **Bitmask certificate engine**: `bitPopcount`, `familyOfMasks`, `familyOfBitVecs`, `checkIdeal`,
   and soundness theorems establishing exact generator count, `SimpleGraph.inCalG`, exact
   generator-graph diameter, `MvPolynomial.IsLinearlyPresented` (via `dao2022linearity`), and
   `IsNonHirsch` over every field `k : Type`.
2. **Variable-relabeling transfer**: `optionFinEquiv : Option (Fin n) ≃ Fin (n + 1)`,
   `mapSubsetEquiv`, `mapFamilyEquiv`, `mapFamilyGraphIso`, `diam_mapFamilyEquiv`, and
   `inCalG_of_mapFamilyEquiv`.

## Main declarations

* `Papers.arxiv_2606_22922.familyOfMasks`, `Papers.arxiv_2606_22922.familyOfBitVecs`,
  `Papers.arxiv_2606_22922.checkIdeal`, `Papers.arxiv_2606_22922.checkIdeal_sound`,
  `Papers.arxiv_2606_22922.diam_familyOfMasks`,
  `Papers.arxiv_2606_22922.isNonHirsch_familyOfMasks`.
* `Papers.arxiv_2606_22922.optionFinEquiv`, `Papers.arxiv_2606_22922.mapFamilyEquiv`,
  `Papers.arxiv_2606_22922.diam_mapFamilyEquiv`,
  `Papers.arxiv_2606_22922.inCalG_of_mapFamilyEquiv`.

## Source correspondence

Supports concrete ideal verification for `arXiv:2606.22922v1` (`src/sconv.tex`, lines 22–26;
`src/appendices/linear_ideals.tex`; `src/appendices/new_ideals_from_old.tex`;
`src/appendices/rl_generated.tex`).

## Formalization notes

Variables `a, b, ..., j` are encoded as `0, 1, ..., 9 : Fin 10` (bit `i` corresponds to variable
`i`), and the lifted variable `x_{11}` in Appendix E is represented by `none : Option (Fin 10)`
(mapped to `Fin.last 10 : Fin 11` by `optionFinEquiv 10`). For `n ≤ d + 3`, every non-adjacent
pair of `d`-subsets with `|u ∪ v| < n` omits exactly one variable, so `inCalG` reduces to
connectedness of the full graph together with preconnectedness of the `n` variable-avoiding
induced subgraphs.
-/

public section

namespace Papers.arxiv_2606_22922

/-! ### 1. Bitmask Certificate Engine -/

section BitmaskEngine

/-- Number of set bits of `x` in positions `0, ..., n - 1`. -/
@[expose] def bitPopcount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => x % 2 + bitPopcount k (x / 2)

/-- Number of shared set bits of `x` and `y` in positions `0, ..., n - 1`. -/
@[expose] def interPopcount : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, x, y => (x % 2) * (y % 2) + interPopcount k (x / 2) (y / 2)

/-- Kernel-fast bit test using `Nat.pow`, `Nat.div`, `Nat.mod`, and `Nat.beq`. -/
@[expose] def testBitFast (s j : ℕ) : Bool := Nat.beq ((s / 2 ^ j) % 2) 1

/-- Kernel-fast membership test on `List ℕ`. -/
@[expose] def elemNat (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => Nat.beq x y || elemNat x ys

/-- Kernel-fast `Nodup` check on `List ℕ`. -/
@[expose] def listNodup : List ℕ → Bool
  | [] => true
  | x :: xs => !(elemNat x xs) && listNodup xs

/-- Adjacency list of mask `x` against `ys` indexed starting at `j`. -/
@[expose] def adjListOf (n d x : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | j, y :: ys =>
    if Nat.beq (interPopcount n x y + 1) d then j :: adjListOf n d x (j + 1) ys
    else adjListOf n d x (j + 1) ys

/-- Adjacency list representation for a list of degree-`d` masks on `n` variables. -/
@[expose] def buildAdjList (n d : ℕ) (L : List ℕ) : List (List ℕ) :=
  L.map fun x ↦ adjListOf n d x 0 L

/-- Bitmask encoding `{j < L.length | ¬ L[j].testBit v}` (generators avoiding variable `v`). -/
@[expose] def avoidVarMask (v : ℕ) : List ℕ → ℕ
  | [] => 0
  | z :: zs => (if testBitFast z v then 0 else 1) + 2 * avoidVarMask v zs

/-- First index `j + t` (`t < k`) with `s.testBit (j + t) = true`, if any. -/
@[expose] def firstSetBit : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | k + 1, j, s => if testBitFast s j then some j else firstSetBit k (j + 1) s

/-- Index lookup into an adjacency list. -/
@[expose] def getNbrs : List (List ℕ) → ℕ → List ℕ
  | [], _ => []
  | a :: _, 0 => a
  | _ :: rest, k + 1 => getNbrs rest k

/-- Expand a single vertex's neighbors against bitmask `allow` and visited bitset `vis`. -/
@[expose] def visitNbrs (allow : ℕ) : List ℕ → ℕ → List ℕ → ℕ × List ℕ
  | [], vis, acc => (vis, acc)
  | y :: ys, vis, acc =>
    if testBitFast allow y && !testBitFast vis y then
      visitNbrs allow ys (vis + 2 ^ y) (y :: acc)
    else
      visitNbrs allow ys vis acc

/-- One BFS layer over `front`, restricted to `allow`. -/
@[expose] def bfsStepList (adj : List (List ℕ)) (allow : ℕ) :
    List ℕ → ℕ → List ℕ → ℕ × List ℕ
  | [], vis, acc => (vis, acc)
  | x :: xs, vis, acc =>
    let p := visitNbrs allow (getNbrs adj x) vis acc
    bfsStepList adj allow xs p.1 p.2

/-- `k` rounds of BFS from `(vis, front)` restricted to `allow`. -/
@[expose] def bfsRounds (adj : List (List ℕ)) (allow : ℕ) : ℕ → ℕ → List ℕ → ℕ × List ℕ
  | 0, vis, front => (vis, front)
  | k + 1, vis, front =>
    match front with
    | [] => (vis, [])
    | _ :: _ =>
      let p := bfsStepList adj allow front vis []
      bfsRounds adj allow k p.1 p.2

/-- Check that every vertex `u < k` reaches `all` in `D` rounds and some vertex fails in
`D - 1`. -/
@[expose] def checkDiamList (adj : List (List ℕ)) (D all : ℕ) : ℕ → Bool → Bool
  | 0, hasFar => hasFar
  | u + 1, hasFar =>
    let prev := bfsRounds adj all (D - 1) (2 ^ u) [u]
    let full := bfsStepList adj all prev.2 prev.1 []
    if Nat.beq full.1 all then
      checkDiamList adj D all u (hasFar || !Nat.beq prev.1 all)
    else false

/-- Check preconnectedness of the induced subgraph avoiding variable `v` for all `v < k`. -/
@[expose] def checkAvoidVars (adj : List (List ℕ)) (L : List ℕ) (m : ℕ) : ℕ → Bool
  | 0 => true
  | v + 1 =>
    let allow := avoidVarMask v L
    let ok :=
      match firstSetBit m 0 allow with
      | none => true
      | some u => Nat.beq (bfsRounds adj allow m (2 ^ u) [u]).1 allow
    ok && checkAvoidVars adj L m v

/-- Check that all masks in `L` lie below `2 ^ n`, have `n`-bit popcount `d`, and are
distinct. -/
@[expose] def checkMasksValid (n d : ℕ) (L : List ℕ) : Bool :=
  L.all (fun x ↦ Nat.ble (x + 1) (2 ^ n) && Nat.beq (bitPopcount n x) d) && listNodup L

/-- Full computable bitmask certificate verifying that `familyOfMasks n d L` (with `n ≤ d + 3`)
is nonempty, has `L.length` distinct degree-`d` generators in `Fin n`, satisfies
`SimpleGraph.inCalG`, and has exact generator-graph diameter `D` (`0 < D`). -/
@[expose] def checkIdeal (n d D : ℕ) (L : List ℕ) : Bool :=
  if L.isEmpty || Nat.beq D 0 || !Nat.ble n (d + 3) then false
  else if !checkMasksValid n d L then false
  else
    let m := L.length
    let adj := buildAdjList n d L
    checkDiamList adj D (2 ^ m - 1) m false && checkAvoidVars adj L m n

/-- Definitional formula for `checkIdeal`. -/
theorem checkIdeal_def (n d D : ℕ) (L : List ℕ) :
    checkIdeal n d D L =
      (if L.isEmpty || Nat.beq D 0 || !Nat.ble n (d + 3) then false
       else if !checkMasksValid n d L then false
       else
         let m := L.length
         let adj := buildAdjList n d L
         checkDiamList adj D (2 ^ m - 1) m false && checkAvoidVars adj L m n) := (rfl)

/-- The cardinality of `bitVecToFinset (BitVec.ofNat n x)` equals `bitPopcount n x`. -/
theorem card_bitVecToFinset_ofNat :
    ∀ (n x : ℕ), (bitVecToFinset (BitVec.ofNat n x)).card = bitPopcount n x
  | 0, x => by simp [bitVecToFinset_def, bitPopcount]
  | k + 1, x => by
    rw [bitVecToFinset_def, Finset.card_filter, Fin.sum_univ_succ]
    have h0 : (if (BitVec.ofNat (k + 1) x).getLsbD ((0 : Fin (k + 1)) : ℕ) = true then 1 else 0) =
        x % 2 := by
      simp only [Fin.val_zero, BitVec.getLsbD_ofNat, Nat.zero_lt_succ, decide_true, Bool.true_and,
        Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
    have hrest :
        (∑ i : Fin k, if (BitVec.ofNat (k + 1) x).getLsbD (i.succ : ℕ) = true then 1 else 0) =
          (bitVecToFinset (BitVec.ofNat k (x / 2))).card := by
      rw [bitVecToFinset_def, Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi1 : (i : ℕ) + 1 < k + 1 := Nat.succ_lt_succ i.2
      simp only [Fin.val_succ, BitVec.getLsbD_ofNat, hi1, i.2, decide_true, Bool.true_and,
        Nat.testBit_succ]
    rw [h0, hrest, card_bitVecToFinset_ofNat k (x / 2), bitPopcount]

/-- Family of degree-`d` subsets of `Fin n` decoded from a list of integer bitmasks via
`bitVecToFinset (BitVec.ofNat n x)`. -/
def familyOfMasks (n d : ℕ) (L : List ℕ) : Finset {s : Finset (Fin n) // s.card = d} :=
  (L.filterMap fun x ↦
    if h : bitPopcount n x = d then
      some ⟨bitVecToFinset (BitVec.ofNat n x), (card_bitVecToFinset_ofNat n x).trans h⟩
    else none).toFinset

/-- Definitional formula for `familyOfMasks`. -/
theorem familyOfMasks_def (n d : ℕ) (L : List ℕ) :
    familyOfMasks n d L =
      (L.filterMap fun x ↦
        if h : bitPopcount n x = d then
          some ⟨bitVecToFinset (BitVec.ofNat n x), (card_bitVecToFinset_ofNat n x).trans h⟩
        else none).toFinset := (rfl)

/-- Reversing the mask list preserves `familyOfMasks`. -/
theorem familyOfMasks_reverse (n d : ℕ) (L : List ℕ) :
    familyOfMasks n d L.reverse = familyOfMasks n d L := by
  ext s
  simp [familyOfMasks_def, List.mem_filterMap]

/-- Family of degree-`d` subsets of `Fin n` decoded from `masks : Fin m → BitVec n`. -/
def familyOfBitVecs {n m : ℕ} (d : ℕ) (masks : Fin m → BitVec n) :
    Finset {s : Finset (Fin n) // s.card = d} :=
  familyOfMasks n d (List.ofFn fun i ↦ (masks i).toNat)

/-- Definitional formula for `familyOfBitVecs`. -/
theorem familyOfBitVecs_def {n m : ℕ} (d : ℕ) (masks : Fin m → BitVec n) :
    familyOfBitVecs d masks = familyOfMasks n d (List.ofFn fun i ↦ (masks i).toNat) := (rfl)

/-- Membership in `bitVecToFinset (BitVec.ofNat n x)` expressed via `Nat.testBit`. -/
theorem mem_bitVecToFinset_ofNat {n x : ℕ} (i : Fin n) :
    i ∈ bitVecToFinset (BitVec.ofNat n x) ↔ x.testBit i.1 = true := by
  rw [mem_bitVecToFinset, BitVec.getLsbD_ofNat]
  simp [i.2]

private lemma card_inter_bitVecToFinset_ofNat :
    ∀ (n x y : ℕ),
      (bitVecToFinset (BitVec.ofNat n x) ∩ bitVecToFinset (BitVec.ofNat n y)).card =
        interPopcount n x y
  | 0, _, _ => by simp [bitVecToFinset_def, interPopcount]
  | k + 1, x, y => by
    have hfilt : bitVecToFinset (BitVec.ofNat (k + 1) x) ∩
          bitVecToFinset (BitVec.ofNat (k + 1) y) =
        Finset.univ.filter fun i : Fin (k + 1) ↦ x.testBit i.1 = true ∧ y.testBit i.1 = true := by
      ext i
      rw [Finset.mem_inter, mem_bitVecToFinset_ofNat, mem_bitVecToFinset_ofNat, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨Finset.mem_univ i, h⟩, fun h ↦ h.2⟩
    rw [hfilt, Finset.card_filter, Fin.sum_univ_succ]
    have h0 :
        (if x.testBit ((0 : Fin (k + 1)) : ℕ) = true ∧
            y.testBit ((0 : Fin (k + 1)) : ℕ) = true then 1 else 0) =
          (x % 2) * (y % 2) := by
      simp only [Fin.val_zero, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
        rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;> simp [hx, hy]
    have hrest :
        (∑ i : Fin k, if x.testBit (i.succ : ℕ) = true ∧ y.testBit (i.succ : ℕ) = true then 1
          else 0) =
          (bitVecToFinset (BitVec.ofNat k (x / 2)) ∩
            bitVecToFinset (BitVec.ofNat k (y / 2))).card := by
      have hfilt' : bitVecToFinset (BitVec.ofNat k (x / 2)) ∩
            bitVecToFinset (BitVec.ofNat k (y / 2)) =
          Finset.univ.filter fun i : Fin k ↦
            (x / 2).testBit i.1 = true ∧ (y / 2).testBit i.1 = true := by
        ext i
        rw [Finset.mem_inter, mem_bitVecToFinset_ofNat, mem_bitVecToFinset_ofNat, Finset.mem_filter]
        exact ⟨fun h ↦ ⟨Finset.mem_univ i, h⟩, fun h ↦ h.2⟩
      rw [hfilt', Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Fin.val_succ, Nat.testBit_succ]
    rw [h0, hrest, card_inter_bitVecToFinset_ofNat k (x / 2) (y / 2), interPopcount]

private lemma bitVecToFinset_ofNat_inj {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h : bitVecToFinset (BitVec.ofNat n a) = bitVecToFinset (BitVec.ofNat n b)) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have hmem := congrArg (fun s : Finset (Fin n) ↦ (⟨i, hi⟩ : Fin n) ∈ s) h
    simp only [mem_bitVecToFinset_ofNat, eq_iff_iff] at hmem
    cases h1 : a.testBit i <;> cases h2 : b.testBit i <;> simp_all
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))]

private lemma testBitFast_eq_testBit : ∀ (j s : ℕ), testBitFast s j = s.testBit j
  | 0, s => by
    simp only [testBitFast, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one s with h | h <;> simp [h]
    rfl
  | j + 1, s => by
    have hdiv : s / 2 ^ (j + 1) = (s / 2) / 2 ^ j := by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [testBitFast, hdiv, ← testBitFast, testBitFast_eq_testBit j (s / 2), Nat.testBit_succ]

/-- Setting bit `y` (when initially false) sets bit `y` and preserves all other bits. -/
theorem testBit_add_two_pow_of_false :
    ∀ (y s k : ℕ), s.testBit y = false →
      (s + 2 ^ y).testBit k = (decide (k = y) || s.testBit k)
  | 0, s, 0, hs => by
    have h0 : s % 2 = 0 := by simpa [Nat.testBit_zero] using hs
    simp [Nat.testBit_zero, Nat.add_mod, h0]
  | 0, s, k + 1, hs => by
    have h0 : s % 2 = 0 := by simpa [Nat.testBit_zero] using hs
    have hdiv : (s + 1) / 2 = s / 2 := by omega
    simp [Nat.testBit_succ, hdiv]
  | y + 1, s, 0, _ => by
    have hmod : (s + 2 ^ (y + 1)) % 2 = s % 2 := by rw [pow_succ']; omega
    simp [Nat.testBit_zero, hmod]
  | y + 1, s, k + 1, hs => by
    have hs' : (s / 2).testBit y = false := by simpa [Nat.testBit_succ] using hs
    have hdiv : (s + 2 ^ (y + 1)) / 2 = s / 2 + 2 ^ y := by rw [pow_succ']; omega
    have ih := testBit_add_two_pow_of_false y (s / 2) k hs'
    simpa [Nat.testBit_succ, hdiv] using ih

private lemma add_two_pow_lt_two_pow :
    ∀ (m s y : ℕ), s < 2 ^ m → y < m → s.testBit y = false → s + 2 ^ y < 2 ^ m
  | 0, _, _, _, hy, _ => absurd hy (Nat.not_lt_zero _)
  | m + 1, s, 0, hs, _, hbit => by
    have h0 : s % 2 = 0 := by simpa [Nat.testBit_zero] using hbit
    rw [pow_succ'] at hs ⊢; omega
  | m + 1, s, y + 1, hs, hy, hbit => by
    rw [pow_succ'] at hs ⊢
    have hs' : s / 2 < 2 ^ m := by omega
    have hb' : (s / 2).testBit y = false := by simpa [Nat.testBit_succ] using hbit
    have ih := add_two_pow_lt_two_pow m (s / 2) y hs' (Nat.lt_of_succ_lt_succ hy) hb'
    omega

private lemma elemNat_eq_true_iff (x : ℕ) : ∀ (L : List ℕ), elemNat x L = true ↔ x ∈ L
  | [] => by simp [elemNat]
  | y :: ys => by simp [elemNat, elemNat_eq_true_iff x ys]

private lemma nodup_of_listNodup : ∀ {L : List ℕ}, listNodup L = true → L.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [listNodup, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hx : x ∉ xs := fun hm ↦ by
      have h1 := h.1
      rw [(elemNat_eq_true_iff x xs).mpr hm] at h1
      exact Bool.false_ne_true h1.symm
    exact List.nodup_cons.mpr ⟨hx, nodup_of_listNodup h.2⟩

private lemma mem_adjListOf_iff (n d x : ℕ) :
    ∀ (ys : List ℕ) (j w : ℕ),
      w ∈ adjListOf n d x j ys ↔
        ∃ (t : ℕ) (ht : t < ys.length), w = j + t ∧ interPopcount n x (ys[t]'ht) + 1 = d
  | [], _, _ => by simp [adjListOf]
  | y :: ys, j, w => by
    simp only [adjListOf]
    split_ifs with heq
    · have h1 : interPopcount n x y + 1 = d := Nat.beq_eq.mp heq
      rw [List.mem_cons, mem_adjListOf_iff n d x ys (j + 1) w]
      constructor
      · rintro (rfl | ⟨t, ht, rfl, hp⟩)
        · exact ⟨0, Nat.zero_lt_succ _, by simp, h1⟩
        · exact ⟨t + 1, Nat.succ_lt_succ ht, by omega, by simpa using hp⟩
      · rintro ⟨t, ht, rfl, hp⟩
        cases t with
        | zero => exact Or.inl (by simp)
        | succ t' => exact Or.inr ⟨t', Nat.lt_of_succ_lt_succ ht, by omega, by simpa using hp⟩
    · have h1 : interPopcount n x y + 1 ≠ d := fun h ↦ heq (Nat.beq_eq.mpr h)
      rw [mem_adjListOf_iff n d x ys (j + 1) w]
      constructor
      · rintro ⟨t, ht, rfl, hp⟩
        exact ⟨t + 1, Nat.succ_lt_succ ht, by omega, by simpa using hp⟩
      · rintro ⟨t, ht, rfl, hp⟩
        cases t with
        | zero => exact absurd (by simpa using hp) h1
        | succ t' => exact ⟨t', Nat.lt_of_succ_lt_succ ht, by omega, by simpa using hp⟩

private lemma getNbrs_eq :
    ∀ (adj : List (List ℕ)) (k : ℕ) (hk : k < adj.length), getNbrs adj k = adj[k]'hk
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: rest, k + 1, hk => getNbrs_eq rest k (Nat.lt_of_succ_lt_succ hk)

private lemma testBit_avoidVarMask (v : ℕ) :
    ∀ (L : List ℕ) (w : ℕ),
      (avoidVarMask v L).testBit w = true ↔
        ∃ (hw : w < L.length), (L[w]'hw).testBit v = false
  | [], _ => by simp [avoidVarMask]
  | z :: zs, 0 => by
    simp only [avoidVarMask, testBitFast_eq_testBit, Nat.testBit_zero, List.length_cons,
      Nat.zero_lt_succ, exists_true_left, List.getElem_cons_zero]
    cases z.testBit v <;> simp
  | z :: zs, w + 1 => by
    simp only [avoidVarMask, testBitFast_eq_testBit, Nat.testBit_succ]
    have hdiv : ((if z.testBit v = true then 0 else 1) + 2 * avoidVarMask v zs) / 2 =
        avoidVarMask v zs := by
      cases z.testBit v
      · simp; omega
      · simp
    rw [hdiv, testBit_avoidVarMask v zs w]
    constructor
    · rintro ⟨hw, hs⟩; exact ⟨Nat.succ_lt_succ hw, by simpa using hs⟩
    · rintro ⟨hw, hs⟩; exact ⟨Nat.lt_of_succ_lt_succ hw, by simpa using hs⟩

private lemma firstSetBit_none (s : ℕ) :
    ∀ (k j : ℕ), firstSetBit k j s = none → ∀ t < k, s.testBit (j + t) = false
  | 0, _, _, _, ht => absurd ht (Nat.not_lt_zero _)
  | k + 1, j, h, t, ht => by
    simp only [firstSetBit] at h
    split_ifs at h with hb
    rw [testBitFast_eq_testBit] at hb
    cases t with
    | zero => simpa using Bool.eq_false_iff.mpr hb
    | succ t' =>
      have ih := firstSetBit_none s k (j + 1) h t' (Nat.lt_of_succ_lt_succ ht)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

private lemma firstSetBit_some (s : ℕ) :
    ∀ (k j u : ℕ), firstSetBit k j s = some u → j ≤ u ∧ u < j + k ∧ s.testBit u = true
  | 0, _, _, h => by simp [firstSetBit] at h
  | k + 1, j, u, h => by
    simp only [firstSetBit] at h
    split_ifs at h with hb
    · have hu : j = u := Option.some.inj h
      subst hu
      exact ⟨le_rfl, by omega, by rwa [← testBitFast_eq_testBit]⟩
    · obtain ⟨h1, h2, h3⟩ := firstSetBit_some s k (j + 1) u h
      exact ⟨by omega, by omega, h3⟩

private lemma testBit_two_pow_sub_one (m v : ℕ) :
    (2 ^ m - 1).testBit v = decide (v < m) := by
  induction m generalizing v with
  | zero => simp
  | succ m ih =>
    cases v with
    | zero =>
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [Nat.testBit_zero, pow_succ']
      have hmod : (2 * 2 ^ m - 1) % 2 = 1 := by omega
      rw [hmod]
      simp
    | succ v' =>
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hdiv : (2 ^ (m + 1) - 1) / 2 = 2 ^ m - 1 := by rw [pow_succ']; omega
      rw [Nat.testBit_succ, hdiv, ih v']
      simp

private lemma exists_testBit_false_of_ne_two_pow_sub_one {m x : ℕ}
    (hx : x < 2 ^ m) (hne : x ≠ 2 ^ m - 1) : ∃ v < m, x.testBit v = false := by
  by_contra h
  push Not at h
  apply hne
  apply Nat.eq_of_testBit_eq
  intro v
  rw [testBit_two_pow_sub_one]
  by_cases hv : v < m
  · have ht : x.testBit v = true := Bool.eq_true_of_not_eq_false (h v hv)
    simp [ht, hv]
  · have hlt : x < 2 ^ v :=
      lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hv))
    simp [Nat.testBit_lt_two_pow hlt, hv]

private lemma visitNbrs_spec {m : ℕ} (allow : ℕ) :
    ∀ (nbrs : List ℕ) (vis : ℕ) (acc : List ℕ),
      vis < 2 ^ m → (∀ y ∈ nbrs, y < m) →
      (visitNbrs allow nbrs vis acc).1 < 2 ^ m ∧
      (∀ w, vis.testBit w = true → (visitNbrs allow nbrs vis acc).1.testBit w = true) ∧
      (∀ w, (visitNbrs allow nbrs vis acc).1.testBit w = true →
        vis.testBit w = true ∨ (w ∈ nbrs ∧ allow.testBit w = true)) ∧
      (∀ y ∈ nbrs, allow.testBit y = true → (visitNbrs allow nbrs vis acc).1.testBit y = true) ∧
      (∀ w, (visitNbrs allow nbrs vis acc).1.testBit w = true → vis.testBit w = false →
        w ∈ (visitNbrs allow nbrs vis acc).2) ∧
      (∀ w ∈ (visitNbrs allow nbrs vis acc).2,
        w ∈ acc ∨ (w ∈ nbrs ∧ allow.testBit w = true ∧
          (visitNbrs allow nbrs vis acc).1.testBit w = true)) ∧
      (∀ w ∈ acc, w ∈ (visitNbrs allow nbrs vis acc).2)
  | [], vis, acc, Hvis, _ =>
    ⟨Hvis, fun _ h ↦ h, fun _ h ↦ Or.inl h, fun _ hy ↦ absurd hy List.not_mem_nil,
      fun _ h1 h2 ↦ absurd (h2.symm.trans h1) Bool.false_ne_true,
      fun _ hw ↦ Or.inl hw, fun _ hw ↦ hw⟩
  | y :: ys, vis, acc, Hvis, Hnbrs => by
    have hym : y < m := Hnbrs y (by simp)
    have hysm : ∀ z ∈ ys, z < m := fun z hz ↦ Hnbrs z (by simp [hz])
    simp only [visitNbrs]
    split_ifs with hcond
    · rw [Bool.and_eq_true, Bool.not_eq_true', testBitFast_eq_testBit, testBitFast_eq_testBit]
        at hcond
      have hvis1 : vis + 2 ^ y < 2 ^ m := add_two_pow_lt_two_pow m vis y Hvis hym hcond.2
      have hbit1 : ∀ w, (vis + 2 ^ y).testBit w = (decide (w = y) || vis.testBit w) :=
        fun w ↦ testBit_add_two_pow_of_false y vis w hcond.2
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := visitNbrs_spec allow ys (vis + 2 ^ y) (y :: acc)
        hvis1 hysm
      refine ⟨h1, fun w hw ↦ h2 w (by rw [hbit1, hw, Bool.or_true]), ?_, ?_, ?_, ?_, ?_⟩
      · intro w hw
        rcases h3 w hw with hprev | ⟨hwys, hall⟩
        · rw [hbit1, Bool.or_eq_true, decide_eq_true_eq] at hprev
          rcases hprev with rfl | hvw
          · exact Or.inr ⟨by simp, hcond.1⟩
          · exact Or.inl hvw
        · exact Or.inr ⟨by simp [hwys], hall⟩
      · intro z hz hall
        rcases List.mem_cons.mp hz with rfl | hzys
        · exact h2 z (by rw [hbit1]; simp)
        · exact h4 z hzys hall
      · intro w hw1 hw0
        by_cases hwy : w = y
        · subst hwy; exact h7 w (by simp)
        · have hv1 : (vis + 2 ^ y).testBit w = false := by rw [hbit1]; simp [hwy, hw0]
          exact h5 w hw1 hv1
      · intro w hw
        rcases h6 w hw with hacc1 | ⟨hwys, hall, hvis'⟩
        · rcases List.mem_cons.mp hacc1 with rfl | hacc
          · exact Or.inr ⟨by simp, hcond.1, h2 w (by rw [hbit1]; simp)⟩
          · exact Or.inl hacc
        · exact Or.inr ⟨by simp [hwys], hall, hvis'⟩
      · intro w hw
        exact h7 w (by simp [hw])
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := visitNbrs_spec allow ys vis acc Hvis hysm
      refine ⟨h1, h2, ?_, ?_, h5, ?_, h7⟩
      · intro w hw
        rcases h3 w hw with hprev | ⟨hwys, hall⟩
        · exact Or.inl hprev
        · exact Or.inr ⟨by simp [hwys], hall⟩
      · intro z hz hall
        rcases List.mem_cons.mp hz with rfl | hzys
        · rw [Bool.and_eq_true, Bool.not_eq_true', testBitFast_eq_testBit, testBitFast_eq_testBit]
            at hcond
          have hvy : vis.testBit z = true :=
            Bool.eq_true_of_not_eq_false fun hf ↦ hcond ⟨hall, hf⟩
          exact h2 z hvy
        · exact h4 z hzys hall
      · intro w hw
        rcases h6 w hw with hacc | ⟨hwys, hall, hvis'⟩
        · exact Or.inl hacc
        · exact Or.inr ⟨by simp [hwys], hall, hvis'⟩

private lemma bfsStepList_spec {m : ℕ} (adj : List (List ℕ)) (allow : ℕ)
    (hadj : ∀ x, ∀ y ∈ getNbrs adj x, y < m) :
    ∀ (front : List ℕ) (vis : ℕ) (acc : List ℕ), vis < 2 ^ m →
      (bfsStepList adj allow front vis acc).1 < 2 ^ m ∧
      (∀ w, vis.testBit w = true → (bfsStepList adj allow front vis acc).1.testBit w = true) ∧
      (∀ w, (bfsStepList adj allow front vis acc).1.testBit w = true →
        vis.testBit w = true ∨ ∃ x ∈ front, w ∈ getNbrs adj x ∧ allow.testBit w = true) ∧
      (∀ x ∈ front, ∀ y ∈ getNbrs adj x, allow.testBit y = true →
        (bfsStepList adj allow front vis acc).1.testBit y = true) ∧
      (∀ w, (bfsStepList adj allow front vis acc).1.testBit w = true → vis.testBit w = false →
        w ∈ (bfsStepList adj allow front vis acc).2) ∧
      (∀ w ∈ (bfsStepList adj allow front vis acc).2,
        w ∈ acc ∨ (bfsStepList adj allow front vis acc).1.testBit w = true) ∧
      (∀ w ∈ acc, w ∈ (bfsStepList adj allow front vis acc).2)
  | [], vis, acc, Hvis =>
    ⟨Hvis, fun _ h ↦ h, fun _ h ↦ Or.inl h, fun _ hx ↦ absurd hx List.not_mem_nil,
      fun _ h1 h2 ↦ absurd (h2.symm.trans h1) Bool.false_ne_true,
      fun _ hw ↦ Or.inl hw, fun _ hw ↦ hw⟩
  | x :: xs, vis, acc, Hvis => by
    simp only [bfsStepList]
    have hv := visitNbrs_spec (m := m) allow (getNbrs adj x) vis acc Hvis (hadj x)
    have hr := bfsStepList_spec adj allow hadj xs
      (visitNbrs allow (getNbrs adj x) vis acc).1 (visitNbrs allow (getNbrs adj x) vis acc).2 hv.1
    refine ⟨hr.1, fun w hw ↦ hr.2.1 w (hv.2.1 w hw), ?_, ?_, ?_, ?_, ?_⟩
    · intro w hw
      rcases hr.2.2.1 w hw with hv1 | ⟨x', hx', hwx', hall⟩
      · rcases hv.2.2.1 w hv1 with hvis | ⟨hwx, hall⟩
        · exact Or.inl hvis
        · exact Or.inr ⟨x, by simp, hwx, hall⟩
      · exact Or.inr ⟨x', by simp [hx'], hwx', hall⟩
    · intro x' hx' y hy hall
      rcases List.mem_cons.mp hx' with rfl | hx's
      · exact hr.2.1 y (hv.2.2.2.1 y hy hall)
      · exact hr.2.2.2.1 x' hx's y hy hall
    · intro w hw1 hw0
      cases hv1 : (visitNbrs allow (getNbrs adj x) vis acc).1.testBit w with
      | true => exact hr.2.2.2.2.2.2 w (hv.2.2.2.2.1 w hv1 hw0)
      | false => exact hr.2.2.2.2.1 w hw1 hv1
    · intro w hw
      rcases hr.2.2.2.2.2.1 w hw with ha1 | hwv
      · rcases hv.2.2.2.2.2.1 w ha1 with hacc | ⟨_, _, hv1⟩
        · exact Or.inl hacc
        · exact Or.inr (hr.2.1 w hv1)
      · exact Or.inr hwv
    · intro w hw
      exact hr.2.2.2.2.2.2 w (hv.2.2.2.2.2.2 w hw)

private lemma checkDiamList_eq_true (adj : List (List ℕ)) (D all : ℕ) :
    ∀ (k : ℕ) (hasFar : Bool), checkDiamList adj D all k hasFar = true →
      (∀ u < k,
        let prev := bfsRounds adj all (D - 1) (2 ^ u) [u]
        (bfsStepList adj all prev.2 prev.1 []).1 = all) ∧
      (hasFar = true ∨ ∃ u < k, (bfsRounds adj all (D - 1) (2 ^ u) [u]).1 ≠ all)
  | 0, hasFar, h => ⟨fun _ hu ↦ absurd hu (Nat.not_lt_zero _), Or.inl h⟩
  | u + 1, hasFar, h => by
    simp only [checkDiamList] at h
    split_ifs at h with hfull
    have ⟨hall, hfar⟩ := checkDiamList_eq_true adj D all u _ h
    refine ⟨fun w hw ↦ ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hw with hlt | rfl
      · exact hall w hlt
      · exact Nat.beq_eq.mp hfull
    · rcases hfar with h1 | ⟨w, hw, hne⟩
      · simp only [Bool.or_eq_true, Bool.not_eq_true'] at h1
        rcases h1 with hhas | hne
        · exact Or.inl hhas
        · exact Or.inr ⟨u, Nat.lt_succ_self u, fun heq ↦ by
            rw [heq] at hne
            simp [Nat.beq_refl] at hne⟩
      · exact Or.inr ⟨w, Nat.lt_succ_of_lt hw, hne⟩

private lemma checkAvoidVars_eq_true (adj : List (List ℕ)) (L : List ℕ) (m : ℕ) :
    ∀ (k : ℕ), checkAvoidVars adj L m k = true →
      ∀ v < k,
        match firstSetBit m 0 (avoidVarMask v L) with
        | none => True
        | some u => (bfsRounds adj (avoidVarMask v L) m (2 ^ u) [u]).1 = avoidVarMask v L
  | 0, _, _, hv => absurd hv (Nat.not_lt_zero _)
  | k + 1, h, v, hv => by
    simp only [checkAvoidVars, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
    · exact checkAvoidVars_eq_true adj L m k h.2 v hlt
    · cases hf : firstSetBit m 0 (avoidVarMask v L) with
      | none => trivial
      | some u =>
        have h1 := h.1
        rw [hf] at h1
        exact Nat.beq_eq.mp h1

/-- Master soundness theorem for `checkIdeal`: if `checkIdeal n d D L = true`, then
`S := familyOfMasks n d L` has `S.card = L.length`, `S.Nonempty`, `inCalG`, and `diam = D`. -/
theorem checkIdeal_sound {n d D : ℕ} {L : List ℕ} (h : checkIdeal n d D L = true) :
    let S := familyOfMasks n d L
    S.card = L.length ∧
      S.Nonempty ∧
      SimpleGraph.inCalG (SimpleGraph.generatorGraph S) Subtype.val ∧
      (SimpleGraph.generatorGraph S).diam = D := by
  intro S
  simp only [checkIdeal] at h
  split_ifs at h with hpre hvalid
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hpre
  push Not at hpre
  have hne : L ≠ [] := by intro hnil; simp [hnil] at hpre
  have hDpos : 0 < D := by
    by_contra hD0
    have hDz : D = 0 := by omega
    exact absurd (Nat.beq_eq.mpr hDz) hpre.1.2
  have hn_le : n ≤ d + 3 := Nat.ble_eq.mp (Bool.eq_true_of_not_eq_false hpre.2)
  have hmpos : 0 < L.length := List.length_pos_of_ne_nil hne
  simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, not_not] at hvalid
  simp only [checkMasksValid, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, Nat.beq_eq] at hvalid
  have hlt : ∀ x ∈ L, x < 2 ^ n := fun x hx ↦ by have := (hvalid.1 x hx).1; omega
  have hpop : ∀ x ∈ L, bitPopcount n x = d := fun x hx ↦ (hvalid.1 x hx).2
  have hnodup : L.Nodup := nodup_of_listNodup hvalid.2
  simp only [Bool.and_eq_true] at h
  set m := L.length
  set adj := buildAdjList n d L
  have hadj_len : adj.length = m := List.length_map _
  have hadj_bound : ∀ x, ∀ y ∈ getNbrs adj x, y < m := by
    intro x y hy
    by_cases hx : x < adj.length
    · rw [getNbrs_eq adj x hx] at hy
      simp only [adj, buildAdjList, List.getElem_map, mem_adjListOf_iff] at hy
      obtain ⟨t, ht, rfl, _⟩ := hy
      simpa using ht
    · have hnil : ∀ (l : List (List ℕ)) (k : ℕ), l.length ≤ k → getNbrs l k = [] := by
        intro l
        induction l with
        | nil => intro _ _; rfl
        | cons a rest ih =>
          intro k hk
          cases k with
          | zero => simp at hk
          | succ k' => exact ih k' (Nat.le_of_succ_le_succ hk)
      rw [hnil adj x (Nat.le_of_not_lt hx)] at hy
      exact absurd hy List.not_mem_nil
  -- Bijection `v : Fin m → S`
  let mkSub : Fin m → {s : Finset (Fin n) // s.card = d} := fun i ↦
    ⟨bitVecToFinset (BitVec.ofNat n (L[i.1]'i.2)),
      (card_bitVecToFinset_ofNat n _).trans (hpop _ (List.getElem_mem i.2))⟩
  have hmkSub_mem : ∀ i : Fin m, mkSub i ∈ S := fun i ↦ by
    simp only [S, familyOfMasks_def, List.mem_toFinset, List.mem_filterMap]
    refine ⟨L[i.1]'i.2, List.getElem_mem i.2, ?_⟩
    simp [hpop _ (List.getElem_mem i.2), mkSub]
  have hmkSub_inj : Function.Injective mkSub := fun i j hij ↦ by
    have hval : bitVecToFinset (BitVec.ofNat n (L[i.1]'i.2)) =
        bitVecToFinset (BitVec.ofNat n (L[j.1]'j.2)) := congrArg Subtype.val hij
    have heq : L[i.1]'i.2 = L[j.1]'j.2 :=
      bitVecToFinset_ofNat_inj (hlt _ (List.getElem_mem i.2))
        (hlt _ (List.getElem_mem j.2)) hval
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp heq)
  let v : Fin m → S := fun i ↦ ⟨mkSub i, hmkSub_mem i⟩
  have hv_inj : Function.Injective v := fun i j hij ↦ hmkSub_inj (congrArg Subtype.val hij)
  have hv_surj : Function.Surjective v := fun u ↦ by
    have hu := u.2
    simp only [S, familyOfMasks_def, List.mem_toFinset, List.mem_filterMap] at hu
    obtain ⟨x, hxL, hx⟩ := hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxL
    refine ⟨⟨i, hi⟩, Subtype.ext ?_⟩
    simp only [hpop _ (List.getElem_mem hi), ↓reduceDIte, Option.some.injEq] at hx
    exact hx
  have hcard : S.card = m := by
    have h1 : Fintype.card (Fin m) = Fintype.card S :=
      Fintype.card_of_bijective ⟨hv_inj, hv_surj⟩
    simpa [Fintype.card_fin, Fintype.card_coe] using h1.symm
  have hSne : S.Nonempty := ⟨mkSub ⟨0, hmpos⟩, hmkSub_mem ⟨0, hmpos⟩⟩
  have hadj_iff : ∀ (i j : Fin m),
      (SimpleGraph.generatorGraph S).Adj (v i) (v j) ↔ j.1 ∈ getNbrs adj i.1 := fun i j ↦ by
    rw [SimpleGraph.generatorGraph_adj]
    change (bitVecToFinset (BitVec.ofNat n (L[i.1]'i.2)) ∩
        bitVecToFinset (BitVec.ofNat n (L[j.1]'j.2))).card + 1 = d ↔ _
    rw [card_inter_bitVecToFinset_ofNat, getNbrs_eq adj i.1 (hadj_len.symm ▸ i.2)]
    simp only [adj, buildAdjList, List.getElem_map, mem_adjListOf_iff, Nat.zero_add]
    exact ⟨fun hEq ↦ ⟨j.1, j.2, rfl, hEq⟩, fun ⟨_, _, hEq, hp⟩ ↦ hEq ▸ hp⟩
  -- BFS upper bound (with `allow` constraint on intermediate vertices)
  have hbfs_upper : ∀ (allow : ℕ) (i : Fin m) (k : ℕ) (c vis : ℕ) (front : List ℕ),
      vis < 2 ^ m →
      (∀ w, vis.testBit w = true →
        ∃ (hw : w < m), ∃ p : (SimpleGraph.generatorGraph S).Walk (v i) (v ⟨w, hw⟩),
          p.length ≤ c ∧ ∀ z ∈ p.support, ∃ j : Fin m, z = v j ∧ allow.testBit j.1 = true) →
      (∀ x ∈ front, vis.testBit x = true) →
      (bfsRounds adj allow k vis front).1 < 2 ^ m ∧
      (∀ w, (bfsRounds adj allow k vis front).1.testBit w = true →
        ∃ (hw : w < m), ∃ p : (SimpleGraph.generatorGraph S).Walk (v i) (v ⟨w, hw⟩),
          p.length ≤ c + k ∧ ∀ z ∈ p.support, ∃ j : Fin m, z = v j ∧ allow.testBit j.1 = true) ∧
      (∀ x ∈ (bfsRounds adj allow k vis front).2,
        (bfsRounds adj allow k vis front).1.testBit x = true) := by
    intro allow i k
    induction k with
    | zero =>
      intro c vis front Hvis Hwalk Hfr
      exact ⟨Hvis, fun w hw ↦ by simpa using Hwalk w hw, Hfr⟩
    | succ k ih =>
      intro c vis front Hvis Hwalk Hfr
      cases front with
      | nil =>
        refine ⟨Hvis, fun w hw ↦ ?_, fun _ hx ↦ absurd hx List.not_mem_nil⟩
        obtain ⟨hw', p, hp, hsup⟩ := Hwalk w hw
        exact ⟨hw', p, by omega, hsup⟩
      | cons a as =>
        simp only [bfsRounds]
        have hs := bfsStepList_spec adj allow hadj_bound (a :: as) vis [] Hvis
        have hstep_walk : ∀ w, (bfsStepList adj allow (a :: as) vis []).1.testBit w = true →
            ∃ (hw : w < m), ∃ p : (SimpleGraph.generatorGraph S).Walk (v i) (v ⟨w, hw⟩),
              p.length ≤ c + 1 ∧
              ∀ z ∈ p.support, ∃ j : Fin m, z = v j ∧ allow.testBit j.1 = true := by
          intro w hw
          rcases hs.2.2.1 w hw with hvis | ⟨x, hx, hwx, hallw⟩
          · obtain ⟨hw', p, hp, hsup⟩ := Hwalk w hvis
            exact ⟨hw', p, by omega, hsup⟩
          · obtain ⟨hxm, p, hp, hsup⟩ := Hwalk x (Hfr x hx)
            have hwm : w < m := hadj_bound x w hwx
            have hadj_xw : (SimpleGraph.generatorGraph S).Adj (v ⟨x, hxm⟩) (v ⟨w, hwm⟩) :=
              (hadj_iff ⟨x, hxm⟩ ⟨w, hwm⟩).mpr hwx
            refine ⟨hwm, p.concat hadj_xw, by rw [SimpleGraph.Walk.length_concat]; omega,
              fun z hz ↦ ?_⟩
            rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
            rcases hz with hz' | rfl
            · exact hsup z hz'
            · exact ⟨⟨w, hwm⟩, rfl, hallw⟩
        have hstep_fr : ∀ x ∈ (bfsStepList adj allow (a :: as) vis []).2,
            (bfsStepList adj allow (a :: as) vis []).1.testBit x = true := fun x hx ↦
          (hs.2.2.2.2.2.1 x hx).resolve_left List.not_mem_nil
        obtain ⟨h1, h2, h3⟩ := ih (c + 1) _ _ hs.1 hstep_walk hstep_fr
        refine ⟨h1, fun w hw ↦ ?_, h3⟩
        obtain ⟨hw', p, hp, hsup⟩ := h2 w hw
        exact ⟨hw', p, by omega, hsup⟩
  -- BFS lower bound (unrestricted, `allow = 2 ^ m - 1`)
  have hbfs_lower : ∀ (i : Fin m) (k : ℕ),
      let res := bfsRounds adj (2 ^ m - 1) k (2 ^ i.1) [i.1]
      res.1 < 2 ^ m ∧
      (∀ x < m, res.1.testBit x = true → x ∉ res.2 →
        ∀ y ∈ getNbrs adj x, res.1.testBit y = true) ∧
      (∀ (j : Fin m) (p : (SimpleGraph.generatorGraph S).Walk (v i) (v j)),
        p.length ≤ k → res.1.testBit j.1 = true) := by
    intro i k
    induction k with
    | zero =>
      dsimp only [bfsRounds]
      refine ⟨Nat.pow_lt_pow_right (by omega) i.2, ?_, ?_⟩
      · intro x _ hx hnot
        rw [Nat.testBit_two_pow, decide_eq_true_eq] at hx
        exact absurd (by simp [hx]) hnot
      · intro j p hp
        have hp0 : p.length = 0 := by omega
        have heq : v i = v j := SimpleGraph.Walk.eq_of_length_eq_zero hp0
        have hij : i = j := hv_inj heq
        rw [hij, Nat.testBit_two_pow, decide_eq_true_eq]
    | succ k ih =>
      obtain ⟨h_lt, h_closed, h_dist⟩ := ih
      have hround_succ : ∀ (r vis : ℕ) (fr : List ℕ),
          bfsRounds adj (2 ^ m - 1) (r + 1) vis fr =
            let p := bfsRounds adj (2 ^ m - 1) r vis fr
            match p.2 with
            | [] => (p.1, [])
            | _ :: _ => bfsStepList adj (2 ^ m - 1) p.2 p.1 [] := by
        intro r
        induction r with
        | zero => intro vis fr; cases fr <;> rfl
        | succ r ihr =>
          intro vis fr
          cases fr with
          | nil => rfl
          | cons a as => exact ihr _ _
      dsimp only
      rw [hround_succ]
      rcases hprev_eq : bfsRounds adj (2 ^ m - 1) k (2 ^ i.1) [i.1] with ⟨p1, p2⟩
      rw [hprev_eq] at h_lt h_closed h_dist
      dsimp only at h_lt h_closed h_dist ⊢
      cases p2 with
      | nil =>
        dsimp only
        refine ⟨h_lt, fun x hx hbit _ y hy ↦ h_closed x hx hbit (by simp) y hy, ?_⟩
        intro j p hp
        generalize hvi : v i = vi at p
        generalize hvj : v j = vj at p
        cases p with
        | nil =>
          have hij : i = j := hv_inj (hvi.trans hvj.symm)
          rw [← hij]
          exact h_dist i .nil (by simp)
        | @cons x y z hxy p' =>
          have hstep_stay : ∀ {a b : Fin m}
              (q : (SimpleGraph.generatorGraph S).Walk (v a) (v b)),
              p1.testBit a.1 = true → p1.testBit b.1 = true := by
            intro a b q
            generalize hva : v a = va at q
            generalize hvb : v b = vb at q
            induction q generalizing a b with
            | nil =>
              intro ha
              have heqab : a = b := hv_inj (hva.trans hvb.symm)
              rw [← heqab]
              exact ha
            | @cons x₁ y₁ z₁ h₁ q' ihq =>
              intro ha
              obtain ⟨c, rfl⟩ := hv_surj y₁
              have hax : x₁ = v a := hva.symm; subst hax
              have hc : p1.testBit c.1 = true :=
                h_closed a.1 a.2 ha (by simp) c.1 ((hadj_iff a c).mp h₁)
              exact ihq rfl hvb hc
          rw [← hvi] at hxy
          rw [← hvj] at p'
          exact hstep_stay (SimpleGraph.Walk.cons hxy p') (h_dist i .nil (by simp))
      | cons a as =>
        dsimp only
        have hs := bfsStepList_spec adj (2 ^ m - 1) hadj_bound (a :: as) p1 [] h_lt
        refine ⟨hs.1, ?_, ?_⟩
        · intro x hx hbit hnot y hy
          have hall_y : (2 ^ m - 1).testBit y = true := by
            rw [testBit_two_pow_sub_one, decide_eq_true (hadj_bound x y hy)]
          cases hprevx : p1.testBit x with
          | false => exact absurd (hs.2.2.2.2.1 x hbit hprevx) hnot
          | true =>
            by_cases hxin : x ∈ a :: as
            · exact hs.2.2.2.1 x hxin y hy hall_y
            · exact hs.2.1 y (h_closed x hx hprevx hxin y hy)
        · intro j p hp
          rcases Nat.le_iff_lt_or_eq.mp hp with hltp | heqp
          · exact hs.2.1 j.1 (h_dist j p (by omega))
          · have hrev_len : p.reverse.length = k + 1 := by
              rw [SimpleGraph.Walk.length_reverse, heqp]
            generalize hvj_eq : v j = vj at p hrev_len
            generalize hvi_eq : v i = vi at p hrev_len
            cases hrev : p.reverse with
            | nil => rw [hrev] at hrev_len; simp at hrev_len
            | @cons u₁ u₂ u₃ hu q' =>
              obtain ⟨c, rfl⟩ := hv_surj u₂
              let hq' : (SimpleGraph.generatorGraph S).Walk (v c) (v i) := hvi_eq ▸ q'
              let hq_rev : (SimpleGraph.generatorGraph S).Walk (v i) (v c) := hq'.reverse
              have hq_len : hq_rev.length ≤ k := by
                have hlen1 : (SimpleGraph.Walk.cons hu q').length = k + 1 := hrev ▸ hrev_len
                rw [SimpleGraph.Walk.length_cons] at hlen1
                have hlen2 : hq_rev.length = q'.length := by
                  dsimp [hq_rev, hq']
                  rw [SimpleGraph.Walk.length_reverse]
                  cases hvi_eq
                  rfl
                omega
              have hc : p1.testBit c.1 = true := h_dist c hq_rev hq_len
              have hu' : (SimpleGraph.generatorGraph S).Adj (v c) (v j) := by
                have hu1 : (SimpleGraph.generatorGraph S).Adj (v j) (v c) := hvj_eq ▸ hu
                exact hu1.symm
              have hadj_cj : j.1 ∈ getNbrs adj c.1 := (hadj_iff c j).mp hu'
              have hall_j : (2 ^ m - 1).testBit j.1 = true := by
                rw [testBit_two_pow_sub_one, decide_eq_true j.2]
              by_cases hcin : c.1 ∈ a :: as
              · exact hs.2.2.2.1 c.1 hcin j.1 hadj_cj hall_j
              · exact hs.2.1 j.1 (h_closed c.1 c.2 hc hcin j.1 hadj_cj)
  -- Step 3: Diameter `= D` and Connectedness
  have ⟨hdiamAll, hdiamFar⟩ := checkDiamList_eq_true adj D (2 ^ m - 1) m false h.1
  have hfar : ∃ u < m, (bfsRounds adj (2 ^ m - 1) (D - 1) (2 ^ u) [u]).1 ≠ 2 ^ m - 1 :=
    hdiamFar.resolve_left (by decide)
  have hreachD : ∀ i j : Fin m,
      ∃ p : (SimpleGraph.generatorGraph S).Walk (v i) (v j), p.length ≤ D := fun i j ↦ by
    have hall_i : (2 ^ m - 1).testBit i.1 = true := by
      rw [testBit_two_pow_sub_one, decide_eq_true i.2]
    have hinit : ∀ w, (2 ^ i.1).testBit w = true →
        ∃ (hw : w < m), ∃ p : (SimpleGraph.generatorGraph S).Walk (v i) (v ⟨w, hw⟩),
          p.length ≤ 0 ∧
          ∀ z ∈ p.support, ∃ r : Fin m, z = v r ∧ (2 ^ m - 1).testBit r.1 = true := by
      intro w hw
      rw [Nat.testBit_two_pow, decide_eq_true_eq] at hw
      subst hw
      refine ⟨i.2, .nil, le_rfl, fun z hz ↦ ?_⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      exact ⟨i, hz, hall_i⟩
    have hfr0 : ∀ x ∈ ([i.1] : List ℕ), (2 ^ i.1).testBit x = true := by
      intro x hx
      simp only [List.mem_singleton] at hx
      rw [hx, Nat.testBit_two_pow, decide_eq_true_eq]
    obtain ⟨hprev_lt, hprev_walk, hprev_fr⟩ :=
      hbfs_upper (2 ^ m - 1) i (D - 1) 0 (2 ^ i.1) [i.1]
        (Nat.pow_lt_pow_right (by omega) i.2) hinit hfr0
    set prev := bfsRounds adj (2 ^ m - 1) (D - 1) (2 ^ i.1) [i.1]
    have hs := bfsStepList_spec adj (2 ^ m - 1) hadj_bound prev.2 prev.1 [] hprev_lt
    have hfull_eq : (bfsStepList adj (2 ^ m - 1) prev.2 prev.1 []).1 = 2 ^ m - 1 :=
      hdiamAll i.1 i.2
    have hj_bit : (bfsStepList adj (2 ^ m - 1) prev.2 prev.1 []).1.testBit j.1 = true := by
      rw [hfull_eq, testBit_two_pow_sub_one, decide_eq_true j.2]
    rcases hs.2.2.1 j.1 hj_bit with hprevj | ⟨x, hx, hjx, _⟩
    · obtain ⟨_, p, hp, _⟩ := hprev_walk j.1 hprevj
      exact ⟨p, by omega⟩
    · obtain ⟨hxm, p, hp, _⟩ := hprev_walk x (hprev_fr x hx)
      have hadj_xj : (SimpleGraph.generatorGraph S).Adj (v ⟨x, hxm⟩) (v j) :=
        (hadj_iff ⟨x, hxm⟩ j).mpr hjx
      exact ⟨p.concat hadj_xj, by rw [SimpleGraph.Walk.length_concat]; omega⟩
  have hconn : (SimpleGraph.generatorGraph S).Connected := by
    let _ : Nonempty S := ⟨v ⟨0, hmpos⟩⟩
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨i, rfl⟩ := hv_surj x
    obtain ⟨j, rfl⟩ := hv_surj y
    obtain ⟨p, _⟩ := hreachD i j
    exact ⟨p⟩
  have hediam_le : (SimpleGraph.generatorGraph S).ediam ≤ (D : ℕ∞) := by
    refine SimpleGraph.ediam_le_of_edist_le fun x y ↦ ?_
    obtain ⟨i, rfl⟩ := hv_surj x
    obtain ⟨j, rfl⟩ := hv_surj y
    obtain ⟨p, hp⟩ := hreachD i j
    exact le_trans (SimpleGraph.edist_le p) (Nat.cast_le.mpr hp)
  have hediam_ne_top : (SimpleGraph.generatorGraph S).ediam ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top D) hediam_le
  have hdiam_le : (SimpleGraph.generatorGraph S).diam ≤ D := by
    rw [SimpleGraph.diam]; exact ENat.toNat_le_of_le_natCast hediam_le
  have hdiam_ge : D ≤ (SimpleGraph.generatorGraph S).diam := by
    obtain ⟨u, hu, hne_all⟩ := hfar
    obtain ⟨hlt_u, _, hdist_u⟩ := hbfs_lower ⟨u, hu⟩ (D - 1)
    obtain ⟨w, hw, hw_false⟩ := exists_testBit_false_of_ne_two_pow_sub_one hlt_u hne_all
    have hdist_ge : D ≤ (SimpleGraph.generatorGraph S).dist (v ⟨u, hu⟩) (v ⟨w, hw⟩) := by
      obtain ⟨p, hp⟩ := (hconn.preconnected (v ⟨u, hu⟩) (v ⟨w, hw⟩)).exists_walk_length_eq_dist
      rw [← hp]
      by_contra hlt_p
      have htrue := hdist_u ⟨w, hw⟩ p (by omega)
      rw [hw_false] at htrue
      exact Bool.false_ne_true htrue
    exact le_trans hdist_ge (SimpleGraph.dist_le_diam hediam_ne_top)
  have hdiam : (SimpleGraph.generatorGraph S).diam = D := le_antisymm hdiam_le hdiam_ge
  -- Step 4: `inCalG` from `checkAvoidVars` (using `n ≤ d + 3`)
  have havoid := checkAvoidVars_eq_true adj L m n h.2
  have havoid_walk : ∀ (a : Fin n) (x y : S), a ∉ x.1.1 → a ∉ y.1.1 →
      ∃ p : (SimpleGraph.generatorGraph S).Walk x y, ∀ z ∈ p.support, a ∉ z.1.1 := by
    intro a x y hax hay
    obtain ⟨i, rfl⟩ := hv_surj x
    obtain ⟨j, rfl⟩ := hv_surj y
    set allow := avoidVarMask a.1 L
    have hallow_i : allow.testBit i.1 = true := by
      rw [testBit_avoidVarMask]
      refine ⟨i.2, Bool.eq_false_iff.mpr fun ht ↦ hax ?_⟩
      exact (mem_bitVecToFinset_ofNat a).mpr ht
    have hallow_j : allow.testBit j.1 = true := by
      rw [testBit_avoidVarMask]
      refine ⟨j.2, Bool.eq_false_iff.mpr fun ht ↦ hay ?_⟩
      exact (mem_bitVecToFinset_ofNat a).mpr ht
    have hav_a := havoid a.1 a.2
    cases hfs : firstSetBit m 0 allow with
    | none =>
      have hfalse := firstSetBit_none allow m 0 hfs i.1 i.2
      simp only [Nat.zero_add] at hfalse
      rw [hallow_i] at hfalse
      exact absurd hfalse (by decide)
    | some u =>
      rw [hfs] at hav_a
      obtain ⟨_, hum, hall_u⟩ := firstSetBit_some allow m 0 u hfs
      simp only [Nat.zero_add] at hum
      have hinit : ∀ w, (2 ^ u).testBit w = true →
          ∃ (hw : w < m), ∃ p : (SimpleGraph.generatorGraph S).Walk (v ⟨u, hum⟩) (v ⟨w, hw⟩),
            p.length ≤ 0 ∧
            ∀ z ∈ p.support, ∃ r : Fin m, z = v r ∧ allow.testBit r.1 = true := by
        intro w hw
        rw [Nat.testBit_two_pow, decide_eq_true_eq] at hw
        subst hw
        refine ⟨hum, .nil, le_rfl, fun z hz ↦ ?_⟩
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        exact ⟨⟨u, hum⟩, hz, hall_u⟩
      have hfr0 : ∀ w ∈ ([u] : List ℕ), (2 ^ u).testBit w = true := by
        intro w hw
        simp only [List.mem_singleton] at hw
        rw [hw, Nat.testBit_two_pow, decide_eq_true_eq]
      obtain ⟨_, hwalk_u, _⟩ := hbfs_upper allow ⟨u, hum⟩ m 0 (2 ^ u) [u]
        (Nat.pow_lt_pow_right (by omega) hum) hinit hfr0
      rw [hav_a] at hwalk_u
      obtain ⟨_, pi, _, hpi⟩ := hwalk_u i.1 hallow_i
      obtain ⟨_, pj, _, hpj⟩ := hwalk_u j.1 hallow_j
      refine ⟨pi.reverse.append pj, fun z hz ↦ ?_⟩
      have hmem_allow : ∃ r : Fin m, z = v r ∧ allow.testBit r.1 = true := by
        rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
        rcases hz with hzi | hzj
        · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hzi
          exact hpi z hzi
        · exact hpj z (List.mem_of_mem_tail hzj)
      obtain ⟨r, rfl, hr⟩ := hmem_allow
      rw [testBit_avoidVarMask] at hr
      obtain ⟨_, hrf⟩ := hr
      intro ha_mem
      have ht := (mem_bitVecToFinset_ofNat a).mp ha_mem
      rw [hrf] at ht
      exact Bool.false_ne_true ht
  have hinCalG : SimpleGraph.inCalG (SimpleGraph.generatorGraph S) Subtype.val := by
    rw [SimpleGraph.inCalG_iff]
    refine ⟨hconn, Subtype.val_injective, (SimpleGraph.isSubsetLocallyConnected_iff _ _).mpr ?_⟩
    intro x y _
    have hcard_ge : d ≤ (x.1.1 ∪ y.1.1).card :=
      le_of_eq_of_le x.1.2.symm (Finset.card_le_card Finset.subset_union_left)
    have hcard_le : (x.1.1 ∪ y.1.1).card ≤ n := by
      simpa using Finset.card_le_univ (x.1.1 ∪ y.1.1)
    by_cases h0 : (x.1.1 ∪ y.1.1).card = d
    · have hxy : x = y := by
        have hx_eq : x.1.1 = x.1.1 ∪ y.1.1 :=
          Finset.eq_of_subset_of_card_le Finset.subset_union_left (by rw [h0, x.1.2])
        have hy_eq : y.1.1 = x.1.1 ∪ y.1.1 :=
          Finset.eq_of_subset_of_card_le Finset.subset_union_right (by rw [h0, y.1.2])
        exact Subtype.ext (Subtype.ext (hx_eq.trans hy_eq.symm))
      subst hxy
      refine ⟨.nil, fun z hz ↦ ?_⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      subst hz; exact Finset.subset_union_left
    · by_cases h1 : (x.1.1 ∪ y.1.1).card = d + 1
      · have hadj : (SimpleGraph.generatorGraph S).Adj x y :=
          (SimpleGraph.generatorGraph_adj_iff_card_union S x y).mpr h1
        refine ⟨.cons hadj .nil, fun z hz ↦ ?_⟩
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact Finset.subset_union_left
        · exact Finset.subset_union_right
      · by_cases hfull : (x.1.1 ∪ y.1.1).card = n
        · have huniv : x.1.1 ∪ y.1.1 = Finset.univ :=
            Finset.eq_univ_of_card _ (by simpa using hfull)
          obtain ⟨p⟩ := hconn.preconnected x y
          exact ⟨p, fun z _ ↦ huniv ▸ Finset.subset_univ _⟩
        · have hcompl_card : (x.1.1 ∪ y.1.1)ᶜ.card = 1 := by
            rw [Finset.card_compl, Fintype.card_fin]; omega
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcompl_card
          have ha_not : a ∉ x.1.1 ∪ y.1.1 := by
            have : a ∈ (x.1.1 ∪ y.1.1)ᶜ := ha ▸ Finset.mem_singleton_self a
            exact Finset.mem_compl.mp this
          obtain ⟨p, hp⟩ := havoid_walk a x y (fun h ↦ ha_not (Finset.mem_union_left _ h))
            (fun h ↦ ha_not (Finset.mem_union_right _ h))
          refine ⟨p, fun z hz b hb ↦ ?_⟩
          by_contra hbu
          have hbc : b ∈ (x.1.1 ∪ y.1.1)ᶜ := Finset.mem_compl.mpr hbu
          rw [ha, Finset.mem_singleton] at hbc
          subst hbc
          exact hp z hz hb
  exact ⟨hcard, hSne, hinCalG, hdiam⟩

/-- Generator count of a `checkIdeal`-verified family. -/
theorem card_familyOfMasks {n d D : ℕ} {L : List ℕ} (h : checkIdeal n d D L = true) :
    (familyOfMasks n d L).card = L.length := (checkIdeal_sound h).1

/-- `inCalG` membership of a `checkIdeal`-verified family. -/
theorem inCalG_familyOfMasks {n d D : ℕ} {L : List ℕ} (h : checkIdeal n d D L = true) :
    SimpleGraph.inCalG (SimpleGraph.generatorGraph (familyOfMasks n d L)) Subtype.val :=
  (checkIdeal_sound h).2.2.1

/-- Exact diameter of a `checkIdeal`-verified family. -/
theorem diam_familyOfMasks {n d D : ℕ} {L : List ℕ} (h : checkIdeal n d D L = true) :
    (SimpleGraph.generatorGraph (familyOfMasks n d L)).diam = D :=
  (checkIdeal_sound h).2.2.2

/-- Linear presentation over every field `k : Type` for a `checkIdeal`-verified family. -/
theorem isLinearlyPresented_familyOfMasks {n d D : ℕ} {L : List ℕ} (h : checkIdeal n d D L = true)
    (k : Type) [Field k] :
    MvPolynomial.IsLinearlyPresented
      (TauCeti.ofIdealObj (Fin n) k (MvPolynomial.squarefreeMonomialIdeal k (familyOfMasks n d L))
        (MvPolynomial.isHomogeneous_squarefreeMonomialIdeal k (familyOfMasks n d L))) d :=
  (dao2022linearity (familyOfMasks n d L) (checkIdeal_sound h).2.1).mp (inCalG_familyOfMasks h)

/-- Non-Hirsch property over every field `k : Type` for a `checkIdeal`-verified family with
`d < D`. -/
theorem isNonHirsch_familyOfMasks {n d D : ℕ} {L : List ℕ} (h : checkIdeal n d D L = true)
    (hd : d < D) (k : Type) [Field k] : IsNonHirsch k (familyOfMasks n d L) :=
  (isNonHirsch_iff k _).mpr ⟨isLinearlyPresented_familyOfMasks h k,
    by rw [diam_familyOfMasks h]; exact hd⟩

/-- BitVec-indexed soundness theorem for `familyOfBitVecs`. -/
theorem isNonHirsch_familyOfBitVecs {n m d D : ℕ} {masks : Fin m → BitVec n}
    (h : checkIdeal n d D (List.ofFn fun i ↦ (masks i).toNat) = true) (hd : d < D)
    (k : Type) [Field k] :
    (familyOfBitVecs d masks).card = m ∧
      (SimpleGraph.generatorGraph (familyOfBitVecs d masks)).diam = D ∧
      IsNonHirsch k (familyOfBitVecs d masks) := by
  rw [familyOfBitVecs_def]
  exact ⟨by simpa using card_familyOfMasks h, diam_familyOfMasks h,
    isNonHirsch_familyOfMasks h hd k⟩

end BitmaskEngine

/-! ### 2. Variable-Relabeling Transfer and `Option (Fin n) ≃ Fin (n + 1)` -/

section VariableTransfer

/-- Canonical bijection `Option (Fin n) ≃ Fin (n + 1)` sending `none ↦ Fin.last n` and
`some i ↦ i.castSucc`. -/
def optionFinEquiv (n : ℕ) : Option (Fin n) ≃ Fin (n + 1) where
  toFun
    | none => Fin.last n
    | some i => i.castSucc
  invFun j := Fin.lastCases none some j
  left_inv o := by cases o <;> simp
  right_inv j := by refine Fin.lastCases ?_ ?_ j <;> simp

/-- Evaluation of `optionFinEquiv` at `none`. -/
@[simp, grind =]
theorem optionFinEquiv_none (n : ℕ) : optionFinEquiv n none = Fin.last n := (rfl)

/-- Evaluation of `optionFinEquiv` at `some i`. -/
@[simp, grind =]
theorem optionFinEquiv_some {n : ℕ} (i : Fin n) : optionFinEquiv n (some i) = i.castSucc := (rfl)

/-- Push a `d`-element subset forward along an equivalence `e : V ≃ W`. -/
def mapSubsetEquiv {V W : Type*} {d : ℕ} (e : V ≃ W) (s : {s : Finset V // s.card = d}) :
    {t : Finset W // t.card = d} :=
  ⟨s.1.map e.toEmbedding, by rw [Finset.card_map, s.2]⟩

/-- Underlying finset of `mapSubsetEquiv`. -/
@[simp, grind =]
theorem mapSubsetEquiv_apply_val {V W : Type*} {d : ℕ} (e : V ≃ W)
    (s : {s : Finset V // s.card = d}) :
    (mapSubsetEquiv e s).1 = s.1.map e.toEmbedding := (rfl)

private lemma mapSubsetEquiv_injective {V W : Type*} {d : ℕ} (e : V ≃ W) :
    Function.Injective (mapSubsetEquiv (d := d) e) := fun s₁ s₂ h ↦ by
  refine Subtype.ext (Finset.ext fun v ↦ ?_)
  have hv := congrArg (fun t : {t : Finset W // t.card = d} ↦ e v ∈ t.1) h
  simpa [mapSubsetEquiv_apply_val] using hv

/-- Push a family of `d`-element subsets forward along an equivalence `e : V ≃ W`. -/
def mapFamilyEquiv {V W : Type*} [DecidableEq W] {d : ℕ} (e : V ≃ W)
    (S : Finset {s : Finset V // s.card = d}) : Finset {t : Finset W // t.card = d} :=
  S.image (mapSubsetEquiv e)

/-- Definitional formula for `mapFamilyEquiv`. -/
theorem mapFamilyEquiv_def {V W : Type*} [DecidableEq W] {d : ℕ} (e : V ≃ W)
    (S : Finset {s : Finset V // s.card = d}) :
    mapFamilyEquiv e S = S.image (mapSubsetEquiv e) := (rfl)

/-- `mapFamilyEquiv` preserves generator count. -/
theorem card_mapFamilyEquiv {V W : Type*} [DecidableEq W] {d : ℕ} (e : V ≃ W)
    (S : Finset {s : Finset V // s.card = d}) :
    (mapFamilyEquiv e S).card = S.card :=
  Finset.card_image_of_injective S (mapSubsetEquiv_injective e)

/-- Graph isomorphism induced by relabeling variables along `e : V ≃ W`. -/
noncomputable def mapFamilyGraphIso {V W : Type*} [DecidableEq V] [DecidableEq W] {d : ℕ}
    (e : V ≃ W) (S : Finset {s : Finset V // s.card = d}) :
    SimpleGraph.generatorGraph S ≃g SimpleGraph.generatorGraph (mapFamilyEquiv e S) where
  toEquiv := Equiv.ofBijective
    (fun u ↦ ⟨mapSubsetEquiv e u.1, Finset.mem_image_of_mem _ u.2⟩)
    ⟨fun u₁ u₂ h ↦ Subtype.ext (mapSubsetEquiv_injective e (congrArg Subtype.val h)),
     fun w ↦ by
      obtain ⟨s, hs, hst⟩ := Finset.mem_image.mp w.2
      exact ⟨⟨s, hs⟩, Subtype.ext hst⟩⟩
  map_rel_iff' {u v} := by
    rw [SimpleGraph.generatorGraph_adj, SimpleGraph.generatorGraph_adj]
    change ((u.1.1.map e.toEmbedding) ∩ (v.1.1.map e.toEmbedding)).card + 1 = d ↔ _
    rw [← Finset.map_inter, Finset.card_map]

/-- Relabeling variables along `e : V ≃ W` preserves generator-graph diameter. -/
theorem diam_mapFamilyEquiv {V W : Type*} [DecidableEq V] [DecidableEq W] {d : ℕ} (e : V ≃ W)
    (S : Finset {s : Finset V // s.card = d}) :
    (SimpleGraph.generatorGraph (mapFamilyEquiv e S)).diam =
      (SimpleGraph.generatorGraph S).diam := by
  classical
  let iso := mapFamilyGraphIso e S
  have hed : (SimpleGraph.generatorGraph (mapFamilyEquiv e S)).ediam =
      (SimpleGraph.generatorGraph S).ediam := by
    apply le_antisymm
    · refine SimpleGraph.ediam_le_of_edist_le fun x y ↦ ?_
      have hle := @SimpleGraph.edist_le_ediam _ (SimpleGraph.generatorGraph S)
        (iso.symm x) (iso.symm y)
      rwa [iso.symm.edist_eq] at hle
    · refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
      have hle := @SimpleGraph.edist_le_ediam _ (SimpleGraph.generatorGraph (mapFamilyEquiv e S))
        (iso u) (iso v)
      rwa [iso.edist_eq] at hle
  simp only [SimpleGraph.diam, hed]

/-- Relabeling variables along `e : V ≃ W` reflects `SimpleGraph.inCalG`. -/
theorem inCalG_of_mapFamilyEquiv {V W : Type*} [DecidableEq V] [DecidableEq W] {d : ℕ} (e : V ≃ W)
    {S : Finset {s : Finset V // s.card = d}}
    (h : SimpleGraph.inCalG (SimpleGraph.generatorGraph (mapFamilyEquiv e S)) Subtype.val) :
    SimpleGraph.inCalG (SimpleGraph.generatorGraph S) Subtype.val := by
  let iso := mapFamilyGraphIso e S
  rw [SimpleGraph.inCalG_iff] at h ⊢
  obtain ⟨hconn, -, hsub⟩ := h
  rw [SimpleGraph.isSubsetLocallyConnected_iff] at hsub ⊢
  have hconnS : (SimpleGraph.generatorGraph S).Connected := by
    let _ : Nonempty S := ⟨iso.symm hconn.nonempty.some⟩
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨w⟩ := hconn.preconnected (iso u) (iso v)
    exact ⟨(w.map iso.symm.toHom).copy (iso.symm_apply_apply u) (iso.symm_apply_apply v)⟩
  refine ⟨hconnS, Subtype.val_injective, fun u v _ ↦ ?_⟩
  obtain ⟨w, hw⟩ := hsub (iso u) (iso v) (hconn.preconnected (iso u) (iso v))
  refine ⟨(w.map iso.symm.toHom).copy (iso.symm_apply_apply u) (iso.symm_apply_apply v),
    fun x hx ↦ ?_⟩
  rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hsub_y := hw y hy
  have hy_eq : iso (iso.symm y) = y := iso.apply_symm_apply y
  rw [← hy_eq] at hsub_y
  intro a ha
  have hmem : e a ∈ (iso u).1.1 ∪ (iso v).1.1 :=
    hsub_y (Finset.mem_map_of_mem e.toEmbedding ha)
  have hu_val : (iso u).1.1 = u.1.1.map e.toEmbedding := rfl
  have hv_val : (iso v).1.1 = v.1.1.map e.toEmbedding := rfl
  rcases Finset.mem_union.mp hmem with hu | hv
  · rw [hu_val, Finset.mem_map] at hu
    obtain ⟨a', ha', hae⟩ := hu
    exact Finset.mem_union_left _ (e.injective hae ▸ ha')
  · rw [hv_val, Finset.mem_map] at hv
    obtain ⟨a', ha', hae⟩ := hv
    exact Finset.mem_union_right _ (e.injective hae ▸ ha')

end VariableTransfer

end Papers.arxiv_2606_22922
