module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami, Xuandi Ren, Shaoxuan
   Tang, "Strong Inapproximability for a Promise Rank Problem", arXiv:2605.11545,
   https://arxiv.org/abs/2605.11545. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11545.Defs
public import Papers.arxiv_2605_11545.RankGapChar2
public import Papers.arxiv_2605_11545.SubsetEnum
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
public import CslibFrontier.Logics.Propositional.CNF.Encoding
import Papers.arxiv_2605_11545.MomentMatrix
import Papers.arxiv_2605_11545.ReedMuller
import Papers.arxiv_2605_11545.Superposition
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair

/-!
# Computable $n^{O(\log k)}$ Characteristic-2 Reduction (Theorems 3.1 and 3.11)

This module constructs the deterministic computable reduction from `ThreeSAT` to `gapMinRank K`
over any finite field `K` of characteristic `2` (`[Field K] [Fintype K] [Algebra (ZMod 2) K]`),
realizing the linearized superposition matrix subspace `linSuperposSubspace K n d φ` as a sparse
`MatrixSubspaceInstance K` padded to dimension at least `32`.

## Main definitions

* `normalizeCNFVarCount`, `normalizeCNF`: variable-index normalization of `CNF ℕ` to `[0, n)`
  with `n ≤ (encCNF φ).length`.
* `buildChar2Instance`: explicit sparse `MatrixSubspaceInstance K` realizing
  `linSuperposSubspace K n d (normalizeCNF φ)` zero-padded to dimension `max 32 |U_{n, d}|`.
* `char2PadExp`: exponent `d(φ) * (Nat.log 2 (n + 2) + 1)` guaranteeing `(n + 2) ^ d(φ) ≤ 2 ^ ν`.

## Main results

* `buildChar2Instance_completeness`, `buildChar2Instance_soundness`: exact completeness and
  soundness of `buildChar2Instance` over any finite characteristic-2 field `K`.
* `computableInPolyTime_buildChar2Instance`: polynomial-time computability in `(φ, d, B)` with
  unary `(d, B)`.
* `char2Reduction_polyTime`: **Theorem 3.1 / Theorem 3.11** for constant `k ≥ 1` (polynomial-time
  reduction from `ThreeSAT` to `gapMinRank K (fun _ => k)`).
* `char2Reduction_computableInO`: **Theorem 3.1 / Theorem 3.11** general `2 ^ O(d log M)` timed
  reduction for any polynomial-time unary degree schedule `dFn`.
-/

public section

namespace Papers.arxiv_2605_11545

open Finset Submodule Matrix Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open scoped BigOperators

/-! ### 1. CNF variable normalization and 3-CNF guard -/

/-- Number of variable occurrences (upper bound on normalized variable indices) in `φ`. -/
@[expose] def normalizeCNFVarCount (φ : CNF ℕ) : ℕ :=
  φ.vars.length

/-- Reindex every variable `v` in `φ` to its first occurrence index `listIdx φ.vars v`. -/
@[expose] def normalizeCNF (φ : CNF ℕ) : CNF ℕ :=
  φ.relabel (listIdx φ.vars)

/-- Boolean check that every clause of `φ` has length at most `3`. -/
@[expose] def isThreeCNFB (φ : CNF ℕ) : Bool :=
  φ.all fun c => decide (c.length ≤ 3)

theorem isThreeCNFB_eq_true_iff {φ : CNF ℕ} :
    isThreeCNFB φ = true ↔ ∀ c ∈ φ, c.length ≤ 3 := by
  simp only [isThreeCNFB, List.all_eq_true, decide_eq_true_eq]

theorem normalizeCNF_length_le {φ : CNF ℕ} (h3 : ∀ c ∈ φ, c.length ≤ 3) :
    ∀ c ∈ normalizeCNF φ, c.length ≤ 3 := by
  intro c hc
  rcases List.mem_map.1 hc with ⟨c₀, hc₀, rfl⟩
  simpa using h3 c₀ hc₀

theorem normalizeCNF_vars_lt (φ : CNF ℕ) :
    ∀ c ∈ normalizeCNF φ, ∀ l ∈ c, l.1 < normalizeCNFVarCount φ := by
  intro c hc l hl
  rcases List.mem_map.1 hc with ⟨c₀, hc₀, rfl⟩
  rcases List.mem_map.1 hl with ⟨l₀, hl₀, rfl⟩
  exact listIdx_lt (CNF.mem_vars.2 ⟨c₀, hc₀, l₀.2, hl₀⟩)

theorem normalizeCNF_satisfiable_iff (φ : CNF ℕ) :
    (normalizeCNF φ).Satisfiable ↔ φ.Satisfiable := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ ∘ listIdx φ.vars, by simpa [normalizeCNF] using hσ⟩
  · rintro ⟨σ, hσ⟩
    let σ' : ℕ → Bool := fun i => σ (φ.vars.getD i 0)
    refine ⟨σ', ?_⟩
    rw [normalizeCNF, CNF.eval_relabel]
    rw [CNF.eval_congr (τ := σ) fun v hv => ?_]
    · exact hσ
    · dsimp only [Function.comp_apply, σ']
      rw [getD_listIdx hv]

theorem normalizeCNFVarCount_le_enc (φ : CNF ℕ) :
    normalizeCNFVarCount φ ≤ (encCNF φ).length := by
  dsimp only [normalizeCNFVarCount]
  rw [CNF.length_vars]
  change (φ.map List.length).sum ≤ (encList (encList (encPair encNat encBool)) φ).length
  induction φ with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons, List.sum_cons, length_encList, List.map_cons, List.sum_cons,
      ← length_encList]
    have hc : c.length ≤ (encList (encPair encNat encBool) c).length :=
      length_le_length_encList _ _
    omega

theorem computableInPolyTime_normalizeCNFVarCount :
    ComputableInPolyTime normalizeCNFVarCount encCNF encUnary :=
  Cslib.Complexity.SAT.computableInPolyTime_vars_length .id'

theorem computableInPolyTime_isThreeCNFB :
    ComputableInPolyTime isThreeCNFB encCNF encBool :=
  Cslib.Complexity.computableInPolyTime_all_length_le 3

/-- Unary-variable encoding of `CNF ℕ` (used internally after normalization). -/
@[expose] def encUnaryCNF : CNF ℕ ↪ List Bool :=
  Cslib.Logic.PL.encCNFOver encUnary

theorem computableInPolyTime_normalizeCNF_unary :
    ComputableInPolyTime normalizeCNF encCNF encUnaryCNF := by
  let encL := encPair encNat encBool
  let encLU := encPair encUnary encBool
  let encC := encList encL
  let encCU := encList encLU
  let encP1 := encPair (encList encNat) encCNF
  let encP2 := encPair encP1 encC
  let encP3 := encPair encP2 encL
  have hvs3 : ComputableInPolyTime (fun z : ((List ℕ × CNF ℕ) × Clause ℕ) × Literal ℕ => z.1.1.1)
      encP3 (encList encNat) :=
    (ComputableInPolyTime.fst (encList encNat) encCNF).comp
      ((ComputableInPolyTime.fst encP1 encC).comp (ComputableInPolyTime.fst encP2 encL))
  have hl_v : ComputableInPolyTime (fun z : ((List ℕ × CNF ℕ) × Clause ℕ) × Literal ℕ => z.2.1)
      encP3 encNat :=
    (ComputableInPolyTime.fst encNat encBool).comp (ComputableInPolyTime.snd encP2 encL)
  have hl_b : ComputableInPolyTime (fun z : ((List ℕ × CNF ℕ) × Clause ℕ) × Literal ℕ => z.2.2)
      encP3 encBool :=
    (ComputableInPolyTime.snd encNat encBool).comp (ComputableInPolyTime.snd encP2 encL)
  have hmapC : ComputableInPolyTime
      (fun z : (List ℕ × CNF ℕ) × Clause ℕ => z.2.map fun l => (listIdx z.1.1 l.1, l.2))
      encP2 encCU :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.snd encP1 encC)
      ((computableInPolyTime_listIdx hvs3 hl_v).prod hl_b)
  have hmapF : ComputableInPolyTime
      (fun q : List ℕ × CNF ℕ => q.2.map fun c => c.map fun l => (listIdx q.1 l.1, l.2))
      encP1 (encList encCU) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.snd (encList encNat) encCNF) hmapC
  have hpair : ComputableInPolyTime (fun φ : CNF ℕ => (φ.vars, φ)) encCNF encP1 :=
    Cslib.Complexity.SAT.computableInPolyTime_vars.prod .id'
  exact (hmapF.comp hpair).of_enc_eq fun φ => by
    change encList (encList (encPair encUnary encBool)) (normalizeCNF φ) =
      encList (encList (encPair encUnary encBool)) _
    congr 1

/-! ### 2. Characteristic-2 monomial list expansion without deduplication -/

/-- Monomial list for `falseLitPoly` (shifted by `+1` so `0` is the homogenizing variable $x_0$). -/
@[expose] def falseLitMonoms (l : Literal ℕ) : List (List ℕ) :=
  if l.2 then [[0], [l.1 + 1]] else [[l.1 + 1]]

/-- Product of two monomial lists using `sortedUnion` (without deduplication). -/
@[expose] def prodMonomLists (a b : List (List ℕ)) : List (List ℕ) :=
  a.flatMap fun s => b.map fun t => sortedUnion s t

/-- Explicit unrolled monomial list for a clause of length `≤ 3`. -/
@[expose] def threeClauseMonoms (c : Clause ℕ) : List (List ℕ) :=
  let c0 := c.headD (0, false)
  let c1 := c.tail.headD (0, false)
  let c2 := c.tail.tail.headD (0, false)
  if c.length == 0 then [[0]]
  else if c.length == 1 then falseLitMonoms c0
  else if c.length == 2 then prodMonomLists (falseLitMonoms c0) (falseLitMonoms c1)
  else if c.length == 3 then
    prodMonomLists (falseLitMonoms c0) (prodMonomLists (falseLitMonoms c1) (falseLitMonoms c2))
  else []

/-- Monomial list for `boolPoly n i = x_{i+1} + x_0 x_{i+1}`. -/
@[expose] def boolMonoms (i : ℕ) : List (List ℕ) :=
  [[i + 1], [0, i + 1]]

/-- Canonical pair `(r₁, r₂)` in `nonemptySubsetsLE n d` whose union is `r` (when
`1 ≤ r.length ≤ 2 * d` and `1 ≤ d`). -/
@[expose] def canonPair (d : ℕ) (r : List ℕ) : List ℕ × List ℕ :=
  if r.length ≤ d then (r, r) else (r.take d, r.drop d)

/-- Sum of `rmMonom (n + 1)` over a list of sorted index lists. -/
private def monomListPoly (n : ℕ) (ms : List (List ℕ)) : (Fin (n + 1) → ZMod 2) → ZMod 2 :=
  (ms.map fun t => rmMonom (n + 1) (listToFinsetFin (n + 1) t)).sum

private theorem monomListPoly_nil (n : ℕ) : monomListPoly n [] = 0 := rfl

private theorem monomListPoly_cons (n : ℕ) (t : List ℕ) (ts : List (List ℕ)) :
    monomListPoly n (t :: ts) =
      rmMonom (n + 1) (listToFinsetFin (n + 1) t) + monomListPoly n ts := rfl

private theorem monomListPoly_append (n : ℕ) (a b : List (List ℕ)) :
    monomListPoly n (a ++ b) = monomListPoly n a + monomListPoly n b := by
  simp [monomListPoly]

private theorem listToFinsetFin_sortedUnion {m : ℕ} (s t : List ℕ) :
    listToFinsetFin m (sortedUnion s t) = listToFinsetFin m s ∪ listToFinsetFin m t := by
  ext i
  simp [listToFinsetFin_eq_filter, mem_sortedUnion]

private theorem monomListPoly_map_sortedUnion (n : ℕ) (s : List ℕ) (ms : List (List ℕ)) :
    monomListPoly n (ms.map (sortedUnion s)) =
      rmMonom (n + 1) (listToFinsetFin (n + 1) s) * monomListPoly n ms := by
  induction ms with
  | nil => simp [monomListPoly]
  | cons t ts ih =>
    rw [List.map_cons, monomListPoly_cons, monomListPoly_cons, mul_add, ih,
      listToFinsetFin_sortedUnion, rmMonom_mul]

private theorem monomListPoly_prodMonomLists (n : ℕ) (a b : List (List ℕ)) :
    monomListPoly n (prodMonomLists a b) = monomListPoly n a * monomListPoly n b := by
  induction a with
  | nil => simp [prodMonomLists, monomListPoly]
  | cons s ss ih =>
    rw [prodMonomLists, List.flatMap_cons, monomListPoly_append, monomListPoly_cons, add_mul,
      monomListPoly_map_sortedUnion]
    exact congrArg _ ih

private theorem valid_sortedUnion {m : ℕ} {s t : List ℕ}
    (hs : s.Pairwise (· < ·) ∧ ∀ x ∈ s, x < m)
    (ht : t.Pairwise (· < ·) ∧ 1 ≤ t.length ∧ ∀ x ∈ t, x < m) :
    (sortedUnion s t).Pairwise (· < ·) ∧
      1 ≤ (sortedUnion s t).length ∧
      (sortedUnion s t).length ≤ s.length + t.length ∧
      ∀ x ∈ sortedUnion s t, x < m := by
  have hp := pairwise_sortedUnion (t := t) hs.1
  have hlt : ∀ x ∈ sortedUnion s t, x < m := fun x hx => by
    rcases mem_sortedUnion.1 hx with h | h
    · exact hs.2 x h
    · exact ht.2.2 x h
  have hpos : 1 ≤ (sortedUnion s t).length := by
    have hne : t ≠ [] := List.ne_nil_of_length_pos (by omega)
    rcases List.exists_mem_of_ne_nil t hne with ⟨x, hx⟩
    have hx' : x ∈ sortedUnion s t := mem_sortedUnion.2 (Or.inr hx)
    exact List.length_pos_of_mem hx'
  have hle : (sortedUnion s t).length ≤ s.length + t.length := by
    have hcard := Finset.card_union_le (listToFinsetFin m s) (listToFinsetFin m t)
    rw [← listToFinsetFin_sortedUnion, ← length_finsetFinToList,
      finsetFinToList_listToFinsetFin hp hlt,
      ← length_finsetFinToList, finsetFinToList_listToFinsetFin hs.1 hs.2,
      ← length_finsetFinToList, finsetFinToList_listToFinsetFin ht.1 ht.2.2] at hcard
    exact hcard
  exact ⟨hp, hpos, hle, hlt⟩

private theorem falseLitMonoms_valid {n : ℕ} {l : Literal ℕ} (hl : l.1 < n) :
    ∀ t ∈ falseLitMonoms l,
      t.Pairwise (· < ·) ∧ 1 ≤ t.length ∧ t.length ≤ 1 ∧ ∀ x ∈ t, x < n + 1 := by
  intro t ht
  dsimp only [falseLitMonoms] at ht
  split_ifs at ht
  · rcases List.mem_cons.1 ht with rfl | ht'
    · refine ⟨by simp, by simp, by simp, fun x hx => ?_⟩
      rw [List.mem_singleton.1 hx]; omega
    · rw [List.mem_singleton.1 ht']
      refine ⟨by simp, by simp, by simp, fun x hx => ?_⟩
      rw [List.mem_singleton.1 hx]; omega
  · rw [List.mem_singleton.1 ht]
    refine ⟨by simp, by simp, by simp, fun x hx => ?_⟩
    rw [List.mem_singleton.1 hx]; omega

private theorem monomListPoly_falseLitMonoms {n : ℕ} {l : Literal ℕ} (hl : l.1 < n) :
    monomListPoly n (falseLitMonoms l) = falseLitPoly n l := by
  funext x
  have h0 : listToFinsetFin (n + 1) [0] = {0} := by
    ext i
    simp only [listToFinsetFin_eq_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, Fin.val_zero]
  have h1 : listToFinsetFin (n + 1) [l.1 + 1] = {⟨l.1 + 1, Nat.succ_lt_succ hl⟩} := by
    ext i
    simp only [listToFinsetFin_eq_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]
  dsimp only [falseLitMonoms]
  rw [falseLitPoly_apply, dite_eq_left hl]
  cases l.2
  · simp [monomListPoly, h1, rmMonom_apply]
  · simp [monomListPoly, h0, h1, rmMonom_apply]

private theorem threeClauseMonoms_spec {n : ℕ} {c : Clause ℕ} (hc3 : c.length ≤ 3)
    (hvars : ∀ l ∈ c, l.1 < n) :
    monomListPoly n (threeClauseMonoms c) = clausePoly n c ∧
    ∀ t ∈ threeClauseMonoms c,
      t.Pairwise (· < ·) ∧ 1 ≤ t.length ∧ t.length ≤ 3 ∧ ∀ x ∈ t, x < n + 1 := by
  have hprod_valid : ∀ {a b : List (List ℕ)} {k₁ k₂ : ℕ},
      (∀ t ∈ a, t.Pairwise (· < ·) ∧ 1 ≤ t.length ∧ t.length ≤ k₁ ∧ ∀ x ∈ t, x < n + 1) →
      (∀ t ∈ b, t.Pairwise (· < ·) ∧ 1 ≤ t.length ∧ t.length ≤ k₂ ∧ ∀ x ∈ t, x < n + 1) →
      ∀ t ∈ prodMonomLists a b,
        t.Pairwise (· < ·) ∧ 1 ≤ t.length ∧ t.length ≤ k₁ + k₂ ∧ ∀ x ∈ t, x < n + 1 := by
    intro a b k₁ k₂ ha hb t ht
    rcases List.mem_flatMap.1 ht with ⟨u, hu, ht'⟩
    rcases List.mem_map.1 ht' with ⟨v, hv, rfl⟩
    obtain ⟨hp1, _, hl1, hlt1⟩ := ha u hu
    obtain ⟨hp2, hpos2, hl2, hlt2⟩ := hb v hv
    obtain ⟨hp, hpos, hle, hlt⟩ := valid_sortedUnion ⟨hp1, hlt1⟩ ⟨hp2, hpos2, hlt2⟩
    exact ⟨hp, hpos, hle.trans (Nat.add_le_add hl1 hl2), hlt⟩
  match c with
  | [] =>
    have h0 : listToFinsetFin (n + 1) [0] = {0} := by
      ext i
      simp only [listToFinsetFin_eq_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, Fin.val_zero]
    refine ⟨?_, fun t ht => ?_⟩
    · funext x; simp [threeClauseMonoms, monomListPoly, h0, rmMonom_apply, clausePoly_nil]
    · simp only [threeClauseMonoms, List.length_nil, beq_self_eq_true, ↓reduceIte,
        List.mem_singleton] at ht
      subst ht
      refine ⟨by simp, by simp, by simp, fun x hx => ?_⟩
      rw [List.mem_singleton.1 hx]; omega
  | [l₁] =>
    have h1 := hvars l₁ (List.mem_cons_self ..)
    have heq : threeClauseMonoms [l₁] = falseLitMonoms l₁ := by simp [threeClauseMonoms]
    rw [heq]
    refine ⟨by
      funext x; rw [clausePoly_singleton]; exact congrFun (monomListPoly_falseLitMonoms h1) x,
      fun t ht => ?_⟩
    obtain ⟨hp, hpos, hle, hlt⟩ := falseLitMonoms_valid h1 t ht
    exact ⟨hp, hpos, hle.trans (by omega), hlt⟩
  | [l₁, l₂] =>
    have h1 := hvars l₁ (by simp)
    have h2 := hvars l₂ (by simp)
    have heq : threeClauseMonoms [l₁, l₂] =
        prodMonomLists (falseLitMonoms l₁) (falseLitMonoms l₂) := by simp [threeClauseMonoms]
    rw [heq]
    refine ⟨?_, fun t ht => ?_⟩
    · rw [monomListPoly_prodMonomLists, monomListPoly_falseLitMonoms h1,
        monomListPoly_falseLitMonoms h2]
      funext x; rfl
    · obtain ⟨hp, hpos, hle, hlt⟩ :=
        hprod_valid (falseLitMonoms_valid h1) (falseLitMonoms_valid h2) t ht
      exact ⟨hp, hpos, hle.trans (by omega), hlt⟩
  | [l₁, l₂, l₃] =>
    have h1 := hvars l₁ (by simp)
    have h2 := hvars l₂ (by simp)
    have h3 := hvars l₃ (by simp)
    have heq : threeClauseMonoms [l₁, l₂, l₃] =
        prodMonomLists (falseLitMonoms l₁)
          (prodMonomLists (falseLitMonoms l₂) (falseLitMonoms l₃)) := by
      simp [threeClauseMonoms]
    rw [heq]
    refine ⟨?_, fun t ht => ?_⟩
    · rw [monomListPoly_prodMonomLists, monomListPoly_prodMonomLists,
        monomListPoly_falseLitMonoms h1, monomListPoly_falseLitMonoms h2,
        monomListPoly_falseLitMonoms h3]
      funext x; rfl
    · exact hprod_valid (falseLitMonoms_valid h1)
        (hprod_valid (falseLitMonoms_valid h2) (falseLitMonoms_valid h3)) t ht
  | _ :: _ :: _ :: _ :: _ =>
    simp only [List.length_cons] at hc3; omega

private theorem boolMonoms_spec {n i : ℕ} (hi : i < n) :
    monomListPoly n (boolMonoms i) = boolPoly n ⟨i, hi⟩ ∧
    ∀ t ∈ boolMonoms i,
      t.Pairwise (· < ·) ∧ 1 ≤ t.length ∧ t.length ≤ 2 ∧ ∀ x ∈ t, x < n + 1 := by
  have h1 : listToFinsetFin (n + 1) [i + 1] = {(⟨i, hi⟩ : Fin n).succ} := by
    ext x
    simp only [listToFinsetFin_eq_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, Fin.val_succ]
  have h2 : listToFinsetFin (n + 1) [0, i + 1] = {0, (⟨i, hi⟩ : Fin n).succ} := by
    ext x
    simp only [listToFinsetFin_eq_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false,
      Fin.ext_iff, Fin.val_zero, Fin.val_succ]
  refine ⟨?_, fun t ht => ?_⟩
  · rw [boolPoly_eq_monoms]
    simp [boolMonoms, monomListPoly, h1, h2]
  · simp only [boolMonoms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · refine ⟨by simp, by simp, by simp, fun x hx => ?_⟩
      rw [List.mem_singleton.1 hx]; omega
    · refine ⟨by simp, by simp, by simp, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx'
      · omega
      · rw [List.mem_singleton.1 hx']; omega

/-- Characteristic-2 linear evaluation identity: for any field `K` with `[Algebra (ZMod 2) K]` and
any list `ms` of nonempty sorted lists in `{0, ..., n}` of length `≤ d`, the linearized equation
`∑ R, ((repr (monomListPoly n ms) R.1).val : K) * M R R` equals the raw (un-deduplicated) sum of
diagonal entries `M T T` over `t ∈ ms`. -/
private theorem char2_monomList_eval {K : Type*} [Field K] [Algebra (ZMod 2) K] {n d : ℕ}
    (M : Matrix (nonemptySubsetsLE n d) (nonemptySubsetsLE n d) K) (ms : List (List ℕ))
    (hms : ∀ t ∈ ms, t.Pairwise (· < ·) ∧ 1 ≤ t.length ∧ t.length ≤ d ∧ ∀ x ∈ t, x < n + 1) :
    (∑ R : nonemptySubsetsLE n d,
      (((rmMonomBasis (n + 1)).repr (monomListPoly n ms) R.1).val : K) * M R R) =
    (ms.map fun t =>
      if h : listToFinsetFin (n + 1) t ∈ nonemptySubsetsLE n d then
        M ⟨listToFinsetFin (n + 1) t, h⟩ ⟨listToFinsetFin (n + 1) t, h⟩
      else 0).sum := by
  have hcast : ∀ z : ZMod 2, ((z.val : ℕ) : K) = algebraMap (ZMod 2) K z := fun z => by
    rw [← map_natCast (algebraMap (ZMod 2) K) z.val, ZMod.natCast_zmod_val]
  induction ms with
  | nil =>
    simp [monomListPoly]
  | cons t ts ih =>
    obtain ⟨hp, hpos, hle, hlt⟩ := hms t (List.mem_cons_self ..)
    have hTmem : listToFinsetFin (n + 1) t ∈ nonemptySubsetsLE n d := by
      rw [mem_nonemptySubsetsLE, ← length_finsetFinToList, finsetFinToList_listToFinsetFin hp hlt]
      exact ⟨hpos, hle⟩
    rw [monomListPoly_cons, List.map_cons, List.sum_cons, dite_eq_left hTmem]
    have hsplit : ∀ R : nonemptySubsetsLE n d,
        (((rmMonomBasis (n + 1)).repr
          (rmMonom (n + 1) (listToFinsetFin (n + 1) t) + monomListPoly n ts) R.1).val : K) *
            M R R =
        (((rmMonomBasis (n + 1)).repr
          (rmMonom (n + 1) (listToFinsetFin (n + 1) t)) R.1).val : K) * M R R +
        (((rmMonomBasis (n + 1)).repr (monomListPoly n ts) R.1).val : K) * M R R := by
      intro R
      rw [hcast, hcast, hcast, map_add, Finsupp.add_apply, map_add, add_mul]
    rw [Finset.sum_congr rfl fun R _ => hsplit R, Finset.sum_add_distrib,
      ih fun u hu => hms u (List.mem_cons_of_mem _ hu)]
    congr 1
    let T : nonemptySubsetsLE n d := ⟨listToFinsetFin (n + 1) t, hTmem⟩
    rw [Finset.sum_eq_single T]
    · rw [← rmMonomBasis_apply (n + 1) T.1, Module.Basis.repr_self, Finsupp.single_eq_same]
      simp [T, ZMod.val_one]
    · intro R _ hRT
      have hne : T.1 ≠ R.1 := fun h => hRT (Subtype.ext h.symm)
      rw [← rmMonomBasis_apply (n + 1) T.1, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne hne.symm]
      simp
    · intro hnot; exact False.elim (hnot (Finset.mem_univ T))

/-! ### 3. Sparse `MatrixSubspaceInstance K` realizing `linSuperposSubspace` -/

/-- Equal-union constraints on `U = enumNonemptySubsetsLE n d B`:
`A_{i, j} - A_{i₀, j₀} = 0` where `(r₁, r₂) = canonPair d (sortedUnion s t)`. -/
def char2EqUnionConstraints (K : Type*) [Ring K] (d : ℕ) (U : List (List ℕ)) :
    List (List (ℕ × ℕ × K)) :=
  U.zipIdx.flatMap fun p =>
    U.zipIdx.map fun q =>
      let r := sortedUnion p.1 q.1
      let cp := canonPair d r
      [(p.2, q.2, (1 : K)), (listIdx U cp.1, listIdx U cp.2, (-1 : K))]

/-- Multiplicativity constraints `A_{S, T} + A_{S ∪ T, S ∪ T} = 0` for `|S ∪ T| ≤ d`. -/
def char2MultConstraints (K : Type*) [One K] (d : ℕ) (U : List (List ℕ)) :
    List (List (ℕ × ℕ × K)) :=
  U.zipIdx.flatMap fun p =>
    U.zipIdx.flatMap fun q =>
      let r := sortedUnion p.1 q.1
      if r.length ≤ d then
        [[(p.2, q.2, (1 : K)), (listIdx U r, listIdx U r, (1 : K))]]
      else []

/-- Linearized clause-polynomial constraints `x^S p_c(x)` for `c ∈ φ'` and `s ∈ S₃`. -/
def char2HomogClauseConstraints (K : Type*) [One K] (U S₃ : List (List ℕ)) (φ' : CNF ℕ) :
    List (List (ℕ × ℕ × K)) :=
  φ'.flatMap fun c =>
    S₃.map fun s =>
      (threeClauseMonoms c).map fun t =>
        let r := sortedUnion s t
        (listIdx U r, listIdx U r, (1 : K))

/-- Linearized Booleanity-polynomial constraints `x^S b_i(x)` for `i < n` and `s ∈ S₂`. -/
def char2HomogBoolConstraints (K : Type*) [One K] (n : ℕ) (U S₂ : List (List ℕ)) :
    List (List (ℕ × ℕ × K)) :=
  (List.range n).flatMap fun i =>
    S₂.map fun s =>
      (boolMonoms i).map fun t =>
        let r := sortedUnion s t
        (listIdx U r, listIdx U r, (1 : K))

/-- Explicit computable characteristic-2 matrix-subspace instance for `(φ, d, B)`, zero-padded to
dimension `max 32 |U_{n, d}|`. Invalid (non-3-CNF or `d < 4`) inputs map to the `{0}` subspace of
dimension `32`. -/
def buildChar2Instance (K : Type*) [Ring K] (φ : CNF ℕ) (d B : ℕ) :
    MatrixSubspaceInstance K :=
  if isThreeCNFB φ && decide (4 ≤ d) then
    let n := normalizeCNFVarCount φ
    let φ' := normalizeCNF φ
    let U := enumNonemptySubsetsLE n d B
    let S₃ := enumSubsetsLE (n + 1) (d - 3) B
    let S₂ := enumSubsetsLE (n + 1) (d - 2) B
    let N₀ := U.length
    let N := max 32 N₀
    ⟨N, padConstraints K N₀ N ++ char2EqUnionConstraints K d U ++
      char2MultConstraints K d U ++ char2HomogClauseConstraints K U S₃ φ' ++
      char2HomogBoolConstraints K n U S₂⟩
  else
    ⟨32, padConstraints K 0 32⟩

theorem dim_buildChar2Instance_ge (K : Type*) [Ring K] (φ : CNF ℕ) (d B : ℕ) :
    32 ≤ (buildChar2Instance K φ d B).dim := by
  dsimp only [buildChar2Instance]
  split_ifs
  · exact le_max_left 32 _
  · exact le_rfl

theorem dim_buildChar2Instance_le (K : Type*) [Ring K] (φ : CNF ℕ) {d B : ℕ}
    (hB : (normalizeCNFVarCount φ + 2) ^ d ≤ B) :
    (buildChar2Instance K φ d B).dim ≤
      max 32 (nonemptySubsetsLE (normalizeCNFVarCount φ) d).card := by
  dsimp only [buildChar2Instance]
  split_ifs
  · have hcard : (enumNonemptySubsetsLE (normalizeCNFVarCount φ) d B).length =
        (nonemptySubsetsLE (normalizeCNFVarCount φ) d).card := by
      have he := Fintype.card_congr (enumNonemptySubsetsLEEquiv hB)
      simpa using he
    rw [hcard]
  · exact le_max_left 32 _

/-- Cardinality upper bound `|U_{n, d}| ≤ (n + 2) ^ d`. -/
theorem card_nonemptySubsetsLE_le (n d : ℕ) :
    (nonemptySubsetsLE n d).card ≤ (n + 2) ^ d := by
  by_cases hd0 : d = 0
  · subst hd0
    have hempty : nonemptySubsetsLE n 0 = ∅ := by
      ext S
      simp only [mem_nonemptySubsetsLE, Finset.notMem_empty, iff_false, not_and]
      omega
    simp [hempty]
  · have h1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
    have he := Fintype.card_congr (enumNonemptySubsetsLEEquiv (n := n) (d := d)
      (B := (n + 2) ^ d) le_rfl)
    have hcard : (nonemptySubsetsLE n d).card =
        (enumNonemptySubsetsLE n d ((n + 2) ^ d)).length := by
      simpa using he.symm
    rw [hcard]
    exact enumNonemptySubsetsLE_length_le_of_pos h1

/-- Exact subspace correspondence between `buildChar2Instance` (on valid 3-CNF `φ` with `4 ≤ d`
and sufficient budget) and `linSuperposSubspace`. -/
theorem buildChar2Instance_mem_subspace_iff {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {φ : CNF ℕ} (h3 : ∀ c ∈ φ, c.length ≤ 3) {d B : ℕ} (hd : 4 ≤ d)
    (hB : (normalizeCNFVarCount φ + 2) ^ d ≤ B)
    (hle : (enumNonemptySubsetsLE (normalizeCNFVarCount φ) d B).length ≤
      (buildChar2Instance K φ d B).dim)
    (A : Matrix (Fin (buildChar2Instance K φ d B).dim)
      (Fin (buildChar2Instance K φ d B).dim) K) :
    A ∈ (buildChar2Instance K φ d B).subspace ↔
      (∀ i j : Fin (buildChar2Instance K φ d B).dim,
        ((enumNonemptySubsetsLE (normalizeCNFVarCount φ) d B).length ≤ i.val ∨
          (enumNonemptySubsetsLE (normalizeCNFVarCount φ) d B).length ≤ j.val) → A i j = 0) ∧
      Matrix.reindex (enumNonemptySubsetsLEEquiv hB) (enumNonemptySubsetsLEEquiv hB)
        (unpadMatrix hle A) ∈
        linSuperposSubspace K (normalizeCNFVarCount φ) d (normalizeCNF φ) := by
  let n := normalizeCNFVarCount φ
  let φ' := normalizeCNF φ
  let U := enumNonemptySubsetsLE n d B
  let S₃ := enumSubsetsLE (n + 1) (d - 3) B
  let S₂ := enumSubsetsLE (n + 1) (d - 2) B
  let N₀ := U.length
  have hg : (isThreeCNFB φ && decide (4 ≤ d)) = true := by
    simp [isThreeCNFB_eq_true_iff.2 h3, hd]
  have hB3 : ((n + 1) + 1) ^ (d - 3) ≤ B :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans hB
  have hB2 : ((n + 1) + 1) ^ (d - 2) ≤ B :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans hB
  let e := enumNonemptySubsetsLEEquiv hB
  let M : Matrix (nonemptySubsetsLE n d) (nonemptySubsetsLE n d) K :=
    Matrix.reindex e e (unpadMatrix hle A)
  have hM_idx : ∀ (i j : Fin N₀) (hi : i.val < (buildChar2Instance K φ d B).dim)
      (hj : j.val < (buildChar2Instance K φ d B).dim),
      A ⟨i.val, hi⟩ ⟨j.val, hj⟩ = M (e i) (e j) := by
    intro i j _ _
    simp only [M, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      unpadMatrix_apply]
    rfl
  have he_symm_val : ∀ S : nonemptySubsetsLE n d,
      (e.symm S).val = listIdx U (finsetFinToList S.1) :=
    enumNonemptySubsetsLEEquiv_symm_val hB
  have he_val : ∀ i : Fin N₀, finsetFinToList (e i).1 = U[i.val]'i.isLt := by
    intro i
    have hs := (mem_enumNonemptySubsetsLE_iff hB).1 (List.getElem_mem i.isLt)
    rw [enumNonemptySubsetsLEEquiv_apply_val]
    exact finsetFinToList_listToFinsetFin hs.1 hs.2.2.2
  have hsub_iff : A ∈ (buildChar2Instance K φ d B).subspace ↔
      (∀ c ∈ padConstraints K N₀ (buildChar2Instance K φ d B).dim,
        MatrixSubspaceInstance.evalConstraint _ c A = 0) ∧
      (∀ c ∈ char2EqUnionConstraints K d U,
        MatrixSubspaceInstance.evalConstraint _ c A = 0) ∧
      (∀ c ∈ char2MultConstraints K d U,
        MatrixSubspaceInstance.evalConstraint _ c A = 0) ∧
      (∀ c ∈ char2HomogClauseConstraints K U S₃ φ',
        MatrixSubspaceInstance.evalConstraint _ c A = 0) ∧
      (∀ c ∈ char2HomogBoolConstraints K n U S₂,
        MatrixSubspaceInstance.evalConstraint _ c A = 0) := by
    rw [MatrixSubspaceInstance.mem_subspace]
    have hcon : (buildChar2Instance K φ d B).constraints =
        padConstraints K N₀ (buildChar2Instance K φ d B).dim ++
          char2EqUnionConstraints K d U ++ char2MultConstraints K d U ++
          char2HomogClauseConstraints K U S₃ φ' ++ char2HomogBoolConstraints K n U S₂ := by
      simp [buildChar2Instance, hg, n, φ', U, S₃, S₂, N₀]
    rw [hcon]
    simp only [List.mem_append, or_imp, forall_and, and_assoc]
  -- Canonical pair helper for nonempty `R ⊆ Fin (n + 1)` with `1 ≤ |R| ≤ 2 * d`.
  have hcanon : ∀ (R : Finset (Fin (n + 1))) (hR1 : 1 ≤ R.card) (hR2 : R.card ≤ 2 * d),
      let cp := canonPair d (finsetFinToList R)
      ∃ (R₁ R₂ : nonemptySubsetsLE n d),
        R₁.1 ∪ R₂.1 = R ∧
        listIdx U cp.1 = (e.symm R₁).val ∧
        listIdx U cp.2 = (e.symm R₂).val := by
    intro R hR1 hR2
    dsimp only [canonPair]
    rw [length_finsetFinToList]
    by_cases hRd : R.card ≤ d
    · rw [ite_eq_left hRd]
      let R' : nonemptySubsetsLE n d := ⟨R, mem_nonemptySubsetsLE.2 ⟨hR1, hRd⟩⟩
      refine ⟨R', R', Finset.union_idempotent R, ?_, ?_⟩
      · exact (he_symm_val R').symm
      · exact (he_symm_val R').symm
    · rw [ite_eq_right hRd]
      have hL_eq : (finsetFinToList R).take d = finsetFinToList (splitLeft d R) := by
        refine pairwise_eq_of_mem_iff ((pairwise_finsetFinToList R).sublist (List.take_sublist d _))
          (pairwise_finsetFinToList _) fun x => ?_
        simp only [finsetFinToList_eq_map, ← List.map_take, List.mem_map, Finset.mem_sort,
          splitLeft_eq_toFinset,
          List.mem_toFinset]
      have hR_eq : (finsetFinToList R).drop d = finsetFinToList (splitRight d R) := by
        refine pairwise_eq_of_mem_iff ((pairwise_finsetFinToList R).sublist (List.drop_sublist d _))
          (pairwise_finsetFinToList _) fun x => ?_
        simp only [finsetFinToList_eq_map, ← List.map_drop, List.mem_map, Finset.mem_sort,
          splitRight_eq_toFinset,
          List.mem_toFinset]
      have hlen1 : (splitLeft d R).card = d := by
        rw [← length_finsetFinToList, ← hL_eq, List.length_take, length_finsetFinToList]; omega
      have hlen2 : (splitRight d R).card = R.card - d := by
        rw [← length_finsetFinToList, ← hR_eq, List.length_drop, length_finsetFinToList]
      let R₁ : nonemptySubsetsLE n d :=
        ⟨splitLeft d R, mem_nonemptySubsetsLE.2 ⟨by omega, by omega⟩⟩
      let R₂ : nonemptySubsetsLE n d :=
        ⟨splitRight d R, mem_nonemptySubsetsLE.2 ⟨by omega, by omega⟩⟩
      refine ⟨R₁, R₂, splitLeft_union_splitRight d R, ?_, ?_⟩
      · rw [hL_eq]; exact (he_symm_val R₁).symm
      · rw [hR_eq]; exact (he_symm_val R₂).symm
  -- 1. Equal-union constraints ↔ `IsEqualUnion M`
  have heq_iff : (∀ c ∈ char2EqUnionConstraints K d U,
      MatrixSubspaceInstance.evalConstraint _ c A = 0) ↔ IsEqualUnion M := by
    simp only [char2EqUnionConstraints, List.mem_flatMap, List.mem_map]
    constructor
    · intro h S T S' T' hST
      have hpair : ∀ P Q : nonemptySubsetsLE n d,
          ∀ (R₁ R₂ : nonemptySubsetsLE n d),
            listIdx U (canonPair d (finsetFinToList (P.1 ∪ Q.1))).1 = (e.symm R₁).val →
            listIdx U (canonPair d (finsetFinToList (P.1 ∪ Q.1))).2 = (e.symm R₂).val →
            M P Q = M R₁ R₂ := by
        intro P Q R₁ R₂ h1 h2
        let iP : Fin N₀ := e.symm P
        let iQ : Fin N₀ := e.symm Q
        let i1 : Fin N₀ := e.symm R₁
        let i2 : Fin N₀ := e.symm R₂
        have hiP_mem : (finsetFinToList P.1, iP.val) ∈ U.zipIdx := by
          rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem iP.isLt]
          congr 1; rw [← he_val iP, e.apply_symm_apply]
        have hiQ_mem : (finsetFinToList Q.1, iQ.val) ∈ U.zipIdx := by
          rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem iQ.isLt]
          congr 1; rw [← he_val iQ, e.apply_symm_apply]
        have hc := h _ ⟨(finsetFinToList P.1, iP.val), hiP_mem,
          (finsetFinToList Q.1, iQ.val), hiQ_mem, rfl⟩
        rw [finsetFinToList_union] at hc
        have hlt1 : iP.val < (buildChar2Instance K φ d B).dim := lt_of_lt_of_le iP.isLt hle
        have hlt2 : iQ.val < (buildChar2Instance K φ d B).dim := lt_of_lt_of_le iQ.isLt hle
        have hlt3 : i1.val < (buildChar2Instance K φ d B).dim := lt_of_lt_of_le i1.isLt hle
        have hlt4 : i2.val < (buildChar2Instance K φ d B).dim := lt_of_lt_of_le i2.isLt hle
        simp only [MatrixSubspaceInstance.evalConstraint_eq_sum, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, h1, h2] at hc
        change (if h : iP.val < _ ∧ iQ.val < _ then
            (1 : K) * A ⟨iP.val, h.1⟩ ⟨iQ.val, h.2⟩ else 0) +
          (if h : i1.val < _ ∧ i2.val < _ then
            (-1 : K) * A ⟨i1.val, h.1⟩ ⟨i2.val, h.2⟩ else 0) = 0 at hc
        rw [dite_eq_left (And.intro hlt1 hlt2), dite_eq_left (And.intro hlt3 hlt4),
          one_mul, neg_one_mul] at hc
        rw [hM_idx iP iQ hlt1 hlt2, hM_idx i1 i2 hlt3 hlt4] at hc
        simp only [iP, iQ, i1, i2, e.apply_symm_apply] at hc
        exact sub_eq_zero.1 (by linear_combination hc)
      have hpos : 1 ≤ (S.1 ∪ T.1).card :=
        (mem_nonemptySubsetsLE.1 S.2).1.trans (Finset.card_le_card Finset.subset_union_left)
      have hle2 : (S.1 ∪ T.1).card ≤ 2 * d := by
        have := Finset.card_union_le S.1 T.1
        have h1 := (mem_nonemptySubsetsLE.1 S.2).2
        have h2 := (mem_nonemptySubsetsLE.1 T.2).2
        omega
      obtain ⟨R₁, R₂, _, h1, h2⟩ := hcanon (S.1 ∪ T.1) hpos hle2
      have hS := hpair S T R₁ R₂ h1 h2
      have hS' := hpair S' T' R₁ R₂ (by rw [← hST]; exact h1) (by rw [← hST]; exact h2)
      rw [hS, hS']
    · rintro hEq c ⟨⟨s, i⟩, hsi, ⟨t, j⟩, htj, rfl⟩
      obtain ⟨hi, hsi_eq⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hsi)
      obtain ⟨hj, htj_eq⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 htj)
      let iF : Fin N₀ := ⟨i, hi⟩
      let jF : Fin N₀ := ⟨j, hj⟩
      have hs_eq : s = finsetFinToList (e iF).1 := by rw [he_val iF, hsi_eq]
      have ht_eq : t = finsetFinToList (e jF).1 := by rw [he_val jF, htj_eq]
      have hpos : 1 ≤ ((e iF).1 ∪ (e jF).1).card :=
        (mem_nonemptySubsetsLE.1 (e iF).2).1.trans (Finset.card_le_card Finset.subset_union_left)
      have hle2 : ((e iF).1 ∪ (e jF).1).card ≤ 2 * d := by
        have := Finset.card_union_le (e iF).1 (e jF).1
        have h1 := (mem_nonemptySubsetsLE.1 (e iF).2).2
        have h2 := (mem_nonemptySubsetsLE.1 (e jF).2).2
        omega
      obtain ⟨R₁, R₂, hunion, h1, h2⟩ := hcanon ((e iF).1 ∪ (e jF).1) hpos hle2
      let i1 : Fin N₀ := e.symm R₁
      let i2 : Fin N₀ := e.symm R₂
      have hlt1 : i < (buildChar2Instance K φ d B).dim := lt_of_lt_of_le hi hle
      have hlt2 : j < (buildChar2Instance K φ d B).dim := lt_of_lt_of_le hj hle
      have hlt3 : i1.val < (buildChar2Instance K φ d B).dim := lt_of_lt_of_le i1.isLt hle
      have hlt4 : i2.val < (buildChar2Instance K φ d B).dim := lt_of_lt_of_le i2.isLt hle
      simp only [hs_eq, ht_eq, finsetFinToList_union, MatrixSubspaceInstance.evalConstraint_eq_sum,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, h1, h2]
      change (if h : i < _ ∧ j < _ then (1 : K) * A ⟨i, h.1⟩ ⟨j, h.2⟩ else 0) +
        (if h : i1.val < _ ∧ i2.val < _ then (-1 : K) * A ⟨i1.val, h.1⟩ ⟨i2.val, h.2⟩ else 0) = 0
      rw [dite_eq_left (And.intro hlt1 hlt2), dite_eq_left (And.intro hlt3 hlt4),
        one_mul, neg_one_mul, hM_idx iF jF hlt1 hlt2, hM_idx i1 i2 hlt3 hlt4]
      simp only [i1, i2, e.apply_symm_apply]
      rw [hEq (e iF) (e jF) R₁ R₂ hunion.symm]
      ring
  -- 2. Multiplicativity constraints ↔ `multQuadPoly` constraints
  have hmult_iff : (∀ c ∈ char2MultConstraints K d U,
      MatrixSubspaceInstance.evalConstraint _ c A = 0) ↔
      ∀ (S T : nonemptySubsetsLE n d) (hST : (S.1 ∪ T.1).card ≤ d),
        (∑ u : nonemptySubsetsLE n d, ∑ v : nonemptySubsetsLE n d,
          (((multQuadPoly S T hST).quad u v).val : K) * M u v) +
        (∑ w : nonemptySubsetsLE n d,
          (((multQuadPoly S T hST).lin w).val : K) * M w w) = 0 := by
    have hmult_eval : ∀ (S T : nonemptySubsetsLE n d) (hST : (S.1 ∪ T.1).card ≤ d),
        let ST : nonemptySubsetsLE n d :=
          ⟨S.1 ∪ T.1, mem_nonemptySubsetsLE.2
            ⟨(mem_nonemptySubsetsLE.1 S.2).1.trans (Finset.card_le_card Finset.subset_union_left),
              hST⟩⟩
        (∑ u : nonemptySubsetsLE n d, ∑ v : nonemptySubsetsLE n d,
          (((multQuadPoly S T hST).quad u v).val : K) * M u v) +
        (∑ w : nonemptySubsetsLE n d,
          (((multQuadPoly S T hST).lin w).val : K) * M w w) = M S T + M ST ST := by
      intro S T hST
      let ST : nonemptySubsetsLE n d :=
        ⟨S.1 ∪ T.1, mem_nonemptySubsetsLE.2
          ⟨(mem_nonemptySubsetsLE.1 S.2).1.trans (Finset.card_le_card Finset.subset_union_left),
            hST⟩⟩
      congr 1
      · rw [Finset.sum_eq_single S]
        · rw [Finset.sum_eq_single T]
          · simp [multQuadPoly_quad, ZMod.val_one]
          · intro v _ hv; simp [multQuadPoly_quad, hv]
          · intro hnot; exact False.elim (hnot (Finset.mem_univ T))
        · intro u _ hu
          exact Finset.sum_eq_zero fun v _ => by simp [multQuadPoly_quad, hu]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ S))
      · rw [Finset.sum_eq_single ST]
        · simp [multQuadPoly_lin, ST, ZMod.val_one]
        · intro w _ hw
          have hne : w.1 ≠ S.1 ∪ T.1 := fun h => hw (Subtype.ext h)
          simp [multQuadPoly_lin, hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ ST))
    simp only [char2MultConstraints, List.mem_flatMap]
    constructor
    · intro h S T hST
      rw [hmult_eval S T hST]
      let ST : nonemptySubsetsLE n d :=
        ⟨S.1 ∪ T.1, mem_nonemptySubsetsLE.2
          ⟨(mem_nonemptySubsetsLE.1 S.2).1.trans (Finset.card_le_card Finset.subset_union_left),
            hST⟩⟩
      let iS : Fin N₀ := e.symm S
      let iT : Fin N₀ := e.symm T
      let iST : Fin N₀ := e.symm ST
      have hiS : (finsetFinToList S.1, iS.val) ∈ U.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem iS.isLt]
        congr 1; rw [← he_val iS, e.apply_symm_apply]
      have hiT : (finsetFinToList T.1, iT.val) ∈ U.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem iT.isLt]
        congr 1; rw [← he_val iT, e.apply_symm_apply]
      have hc := h [(iS.val, iT.val, (1 : K)), (listIdx U (finsetFinToList ST.1),
          listIdx U (finsetFinToList ST.1), (1 : K))]
        ⟨(finsetFinToList S.1, iS.val), hiS, (finsetFinToList T.1, iT.val), hiT, by
          simp [finsetFinToList_union, ST, length_finsetFinToList, hST]⟩
      have hlt1 : iS.val < (buildChar2Instance K φ d B).dim := lt_of_lt_of_le iS.isLt hle
      have hlt2 : iT.val < (buildChar2Instance K φ d B).dim := lt_of_lt_of_le iT.isLt hle
      have hlt3 : iST.val < (buildChar2Instance K φ d B).dim := lt_of_lt_of_le iST.isLt hle
      simp only [MatrixSubspaceInstance.evalConstraint_eq_sum, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, ← he_symm_val ST] at hc
      change (if h : iS.val < _ ∧ iT.val < _ then (1 : K) * A ⟨iS.val, h.1⟩ ⟨iT.val, h.2⟩ else 0) +
        (if h : iST.val < _ ∧ iST.val < _ then (1 : K) * A ⟨iST.val, h.1⟩ ⟨iST.val, h.2⟩ else 0) =
        0 at hc
      rw [dite_eq_left (And.intro hlt1 hlt2), dite_eq_left (And.intro hlt3 hlt3),
        one_mul, one_mul, hM_idx iS iT hlt1 hlt2, hM_idx iST iST hlt3 hlt3] at hc
      simpa [iS, iT, iST] using hc
    · rintro h c ⟨⟨s, i⟩, hsi, ⟨t, j⟩, htj, hc⟩
      obtain ⟨hi, hsi_eq⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hsi)
      obtain ⟨hj, htj_eq⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 htj)
      let iF : Fin N₀ := ⟨i, hi⟩
      let jF : Fin N₀ := ⟨j, hj⟩
      have hs_eq : s = finsetFinToList (e iF).1 := by rw [he_val iF, hsi_eq]
      have ht_eq : t = finsetFinToList (e jF).1 := by rw [he_val jF, htj_eq]
      by_cases hlen : (sortedUnion s t).length ≤ d
      · simp only [ite_eq_left hlen, List.mem_singleton] at hc
        subst hc
        have hST : ((e iF).1 ∪ (e jF).1).card ≤ d := by
          rw [← length_finsetFinToList, ← finsetFinToList_union, ← hs_eq, ← ht_eq]; exact hlen
        let ST : nonemptySubsetsLE n d :=
          ⟨(e iF).1 ∪ (e jF).1, mem_nonemptySubsetsLE.2
            ⟨(mem_nonemptySubsetsLE.1 (e iF).2).1.trans
              (Finset.card_le_card Finset.subset_union_left), hST⟩⟩
        let iST : Fin N₀ := e.symm ST
        have hlt1 : i < (buildChar2Instance K φ d B).dim := lt_of_lt_of_le hi hle
        have hlt2 : j < (buildChar2Instance K φ d B).dim := lt_of_lt_of_le hj hle
        have hlt3 : iST.val < (buildChar2Instance K φ d B).dim := lt_of_lt_of_le iST.isLt hle
        have hidx : listIdx U (sortedUnion s t) = iST.val := by
          rw [hs_eq, ht_eq, finsetFinToList_union]; exact (he_symm_val ST).symm
        simp only [MatrixSubspaceInstance.evalConstraint_eq_sum, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, hidx]
        change (if h : i < _ ∧ j < _ then (1 : K) * A ⟨i, h.1⟩ ⟨j, h.2⟩ else 0) +
          (if h : iST.val < _ ∧ iST.val < _ then (1 : K) * A ⟨iST.val, h.1⟩ ⟨iST.val, h.2⟩ else 0)
          = 0
        rw [dite_eq_left (And.intro hlt1 hlt2), dite_eq_left (And.intro hlt3 hlt3),
          one_mul, one_mul, hM_idx iF jF hlt1 hlt2, hM_idx iST iST hlt3 hlt3]
        simp only [iST, e.apply_symm_apply]
        have hEq := h (e iF) (e jF) hST
        rwa [hmult_eval (e iF) (e jF) hST] at hEq
      · simp [hlen] at hc
  -- 3. Linearized `homogPolySystem` constraint evaluation helper
  have hdiag_eval : ∀ (ms : List (List ℕ)),
      (∀ t ∈ ms, t.Pairwise (· < ·) ∧ 1 ≤ t.length ∧ t.length ≤ d ∧ ∀ x ∈ t, x < n + 1) →
      MatrixSubspaceInstance.evalConstraint (buildChar2Instance K φ d B).dim
        (ms.map fun r => (listIdx U r, listIdx U r, (1 : K))) A =
      (∑ u : nonemptySubsetsLE n d, ∑ v : nonemptySubsetsLE n d,
        (((linearizeHomogPoly n d (monomListPoly n ms)).quad u v).val : K) * M u v) +
      (∑ R : nonemptySubsetsLE n d,
        (((linearizeHomogPoly n d (monomListPoly n ms)).lin R).val : K) * M R R) := by
    intro ms hms
    simp only [linearizeHomogPoly_quad, linearizeHomogPoly_lin, ZMod.val_zero, Nat.cast_zero,
      zero_mul, Finset.sum_const_zero, zero_add]
    rw [char2_monomList_eval M ms hms]
    simp only [MatrixSubspaceInstance.evalConstraint_eq_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun t ht => ?_
    obtain ⟨hp, hpos, hle_t, hlt_t⟩ := hms t ht
    have hTmem : listToFinsetFin (n + 1) t ∈ nonemptySubsetsLE n d := by
      rw [mem_nonemptySubsetsLE, ← length_finsetFinToList, finsetFinToList_listToFinsetFin hp hlt_t]
      exact ⟨hpos, hle_t⟩
    let T : nonemptySubsetsLE n d := ⟨listToFinsetFin (n + 1) t, hTmem⟩
    let iT : Fin N₀ := e.symm T
    have hidx : listIdx U t = iT.val := by
      have ht_eq : finsetFinToList T.1 = t := finsetFinToList_listToFinsetFin hp hlt_t
      rw [← ht_eq]; exact (he_symm_val T).symm
    have hltT : iT.val < (buildChar2Instance K φ d B).dim := lt_of_lt_of_le iT.isLt hle
    simp only [Function.comp_apply, hidx, dite_eq_left hTmem]
    change (if h : iT.val < _ ∧ iT.val < _ then (1 : K) * A ⟨iT.val, h.1⟩ ⟨iT.val, h.2⟩ else 0) = _
    rw [dite_eq_left (And.intro hltT hltT), one_mul, hM_idx iT iT hltT hltT]
    simp [iT, T]
  -- 3a. Clause constraints ↔ clause branch of `homogPolySystem`
  have hclause_iff : (∀ c ∈ char2HomogClauseConstraints K U S₃ φ',
      MatrixSubspaceInstance.evalConstraint _ c A = 0) ↔
      ∀ c ∈ φ', ∀ S ∈ subsetsLE (n + 1) (d - 3),
        (∑ u : nonemptySubsetsLE n d, ∑ v : nonemptySubsetsLE n d,
          (((linearizeHomogPoly n d (rmMonom (n + 1) S * clausePoly n c)).quad u v).val : K) *
            M u v) +
        (∑ R : nonemptySubsetsLE n d,
          (((linearizeHomogPoly n d (rmMonom (n + 1) S * clausePoly n c)).lin R).val : K) *
            M R R) = 0 := by
    have h3' := normalizeCNF_length_le h3
    have hvars' := normalizeCNF_vars_lt φ
    have hms_eq : ∀ c ∈ φ', ∀ s ∈ S₃,
        let ms := (threeClauseMonoms c).map (sortedUnion s)
        (∀ r ∈ ms, r.Pairwise (· < ·) ∧ 1 ≤ r.length ∧ r.length ≤ d ∧ ∀ x ∈ r, x < n + 1) ∧
        monomListPoly n ms = rmMonom (n + 1) (listToFinsetFin (n + 1) s) * clausePoly n c := by
      intro c hc s hs
      have hss := (mem_enumSubsetsLE_iff hB3).1 hs
      obtain ⟨hpoly, hval⟩ := threeClauseMonoms_spec (h3' c hc) (hvars' c hc)
      refine ⟨fun r hr => ?_, ?_⟩
      · rcases List.mem_map.1 hr with ⟨t, ht, rfl⟩
        obtain ⟨hp2, hpos2, hl2, hlt2⟩ := hval t ht
        obtain ⟨hp, hpos, hle_r, hlt_r⟩ := valid_sortedUnion ⟨hss.1, hss.2.2⟩ ⟨hp2, hpos2, hlt2⟩
        exact ⟨hp, hpos, hle_r.trans (by omega), hlt_r⟩
      · rw [monomListPoly_map_sortedUnion, hpoly]
    simp only [char2HomogClauseConstraints, List.mem_flatMap, List.mem_map]
    constructor
    · intro h c hc S hS
      let s := finsetFinToList S
      have hs_mem : s ∈ S₃ :=
        (mem_enumSubsetsLE_iff hB3).2 ⟨pairwise_finsetFinToList S,
          by rw [length_finsetFinToList]; exact mem_subsetsLE.1 hS,
          fun _ hx => finsetFinToList_lt S hx⟩
      obtain ⟨hms_v, hms_p⟩ := hms_eq c hc s hs_mem
      have hSp : listToFinsetFin (n + 1) s = S := listToFinsetFin_finsetFinToList S
      rw [hSp] at hms_p
      have hcon := h _ ⟨c, hc, s, hs_mem, rfl⟩
      have hev := hdiag_eval ((threeClauseMonoms c).map (sortedUnion s)) hms_v
      rw [hms_p, List.map_map] at hev
      rw [← hev]
      exact hcon
    · rintro h c ⟨cl, hcl, s, hs, rfl⟩
      obtain ⟨hms_v, hms_p⟩ := hms_eq cl hcl s hs
      have hss := (mem_enumSubsetsLE_iff hB3).1 hs
      have hSmem : listToFinsetFin (n + 1) s ∈ subsetsLE (n + 1) (d - 3) := by
        rw [mem_subsetsLE, ← length_finsetFinToList, finsetFinToList_listToFinsetFin hss.1 hss.2.2]
        exact hss.2.1
      have hev := hdiag_eval ((threeClauseMonoms cl).map (sortedUnion s)) hms_v
      rw [hms_p] at hev
      have hmap : ((threeClauseMonoms cl).map fun t =>
          (listIdx U (sortedUnion s t), listIdx U (sortedUnion s t), (1 : K))) =
          ((threeClauseMonoms cl).map (sortedUnion s)).map fun r =>
            (listIdx U r, listIdx U r, (1 : K)) := by
        rw [List.map_map]; rfl
      rw [hmap, hev]
      exact h cl hcl (listToFinsetFin (n + 1) s) hSmem
  -- 3b. Booleanity constraints ↔ bool branch of `homogPolySystem`
  have hbool_iff : (∀ c ∈ char2HomogBoolConstraints K n U S₂,
      MatrixSubspaceInstance.evalConstraint _ c A = 0) ↔
      ∀ (i : Fin n), ∀ S ∈ subsetsLE (n + 1) (d - 2),
        (∑ u : nonemptySubsetsLE n d, ∑ v : nonemptySubsetsLE n d,
          (((linearizeHomogPoly n d (rmMonom (n + 1) S * boolPoly n i)).quad u v).val : K) *
            M u v) +
        (∑ R : nonemptySubsetsLE n d,
          (((linearizeHomogPoly n d (rmMonom (n + 1) S * boolPoly n i)).lin R).val : K) *
            M R R) = 0 := by
    have hms_eq : ∀ (i : Fin n), ∀ s ∈ S₂,
        let ms := (boolMonoms i.val).map (sortedUnion s)
        (∀ r ∈ ms, r.Pairwise (· < ·) ∧ 1 ≤ r.length ∧ r.length ≤ d ∧ ∀ x ∈ r, x < n + 1) ∧
        monomListPoly n ms = rmMonom (n + 1) (listToFinsetFin (n + 1) s) * boolPoly n i := by
      intro i s hs
      have hss := (mem_enumSubsetsLE_iff hB2).1 hs
      obtain ⟨hpoly, hval⟩ := boolMonoms_spec i.isLt
      refine ⟨fun r hr => ?_, ?_⟩
      · rcases List.mem_map.1 hr with ⟨t, ht, rfl⟩
        obtain ⟨hp2, hpos2, hl2, hlt2⟩ := hval t ht
        obtain ⟨hp, hpos, hle_r, hlt_r⟩ := valid_sortedUnion ⟨hss.1, hss.2.2⟩ ⟨hp2, hpos2, hlt2⟩
        exact ⟨hp, hpos, hle_r.trans (by omega), hlt_r⟩
      · rw [monomListPoly_map_sortedUnion, hpoly]
    simp only [char2HomogBoolConstraints, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · intro h i S hS
      let s := finsetFinToList S
      have hs_mem : s ∈ S₂ :=
        (mem_enumSubsetsLE_iff hB2).2 ⟨pairwise_finsetFinToList S,
          by rw [length_finsetFinToList]; exact mem_subsetsLE.1 hS,
          fun _ hx => finsetFinToList_lt S hx⟩
      obtain ⟨hms_v, hms_p⟩ := hms_eq i s hs_mem
      have hSp : listToFinsetFin (n + 1) s = S := listToFinsetFin_finsetFinToList S
      rw [hSp] at hms_p
      have hcon := h _ ⟨i.val, i.isLt, s, hs_mem, rfl⟩
      have hev := hdiag_eval ((boolMonoms i.val).map (sortedUnion s)) hms_v
      rw [hms_p, List.map_map] at hev
      rw [← hev]
      exact hcon
    · rintro h c ⟨i, hi, s, hs, rfl⟩
      obtain ⟨hms_v, hms_p⟩ := hms_eq ⟨i, hi⟩ s hs
      have hss := (mem_enumSubsetsLE_iff hB2).1 hs
      have hSmem : listToFinsetFin (n + 1) s ∈ subsetsLE (n + 1) (d - 2) := by
        rw [mem_subsetsLE, ← length_finsetFinToList, finsetFinToList_listToFinsetFin hss.1 hss.2.2]
        exact hss.2.1
      have hev := hdiag_eval ((boolMonoms i).map (sortedUnion s)) hms_v
      rw [hms_p] at hev
      have hmap : ((boolMonoms i).map fun t =>
          (listIdx U (sortedUnion s t), listIdx U (sortedUnion s t), (1 : K))) =
          ((boolMonoms i).map (sortedUnion s)).map fun r =>
            (listIdx U r, listIdx U r, (1 : K)) := by
        rw [List.map_map]; rfl
      rw [hmap, hev]
      exact h ⟨i, hi⟩ (listToFinsetFin (n + 1) s) hSmem
  rw [hsub_iff, evalConstraint_padConstraints_iff, mem_linSuperposSubspace, heq_iff, hmult_iff,
    hclause_iff, hbool_iff]
  constructor
  · rintro ⟨hpad, hEq, hMult, hCl, hBool⟩
    refine ⟨hpad, hEq, fun g hg => ?_⟩
    rcases mem_superposQuadSystem.1 hg with ⟨p, hp, rfl⟩ | ⟨S, T, hST, rfl⟩
    · rcases mem_homogPolySystem.1 hp with ⟨c, hc, S, hS, rfl⟩ | ⟨i, S, hS, rfl⟩
      · exact hCl c hc S hS
      · exact hBool i S hS
    · exact hMult S T hST
  · rintro ⟨hpad, hEq, hQ⟩
    refine ⟨hpad, hEq, fun S T hST => hQ _ (mem_superposQuadSystem.2 (Or.inr ⟨S, T, hST, rfl⟩)),
      fun c hc S hS => hQ _ (mem_superposQuadSystem.2
        (Or.inl ⟨_, mem_homogPolySystem.2 (Or.inl ⟨c, hc, S, hS, rfl⟩), rfl⟩)),
      fun i S hS => hQ _ (mem_superposQuadSystem.2
        (Or.inl ⟨_, mem_homogPolySystem.2 (Or.inr ⟨i, S, hS, rfl⟩), rfl⟩))⟩

/-- **Theorem 3.1 / 3.11 (Completeness of `buildChar2Instance`)**: if `φ ∈ ThreeSAT`, `4 ≤ d`,
and `(n + 2) ^ d ≤ B`, then `minRank (buildChar2Instance K φ d B).subspace = 1`. -/
theorem buildChar2Instance_completeness {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {φ : CNF ℕ} (hφ : φ ∈ ThreeSAT) {d B : ℕ} (hd : 4 ≤ d)
    (hB : (normalizeCNFVarCount φ + 2) ^ d ≤ B) :
    minRank (buildChar2Instance K φ d B).subspace = 1 := by
  obtain ⟨h3, hsat⟩ := hφ
  have hsat' : (normalizeCNF φ).Satisfiable := (normalizeCNF_satisfiable_iff φ).2 hsat
  obtain ⟨M, hM, _, hMrank⟩ :=
    linSuperposSubspace_completeness_ext (K := K) hd (normalizeCNF_length_le h3)
      (normalizeCNF_vars_lt φ) hsat'
  let n := normalizeCNFVarCount φ
  let e := enumNonemptySubsetsLEEquiv hB
  let N₀ := (enumNonemptySubsetsLE n d B).length
  have hle : N₀ ≤ (buildChar2Instance K φ d B).dim := by
    have hg : (isThreeCNFB φ && decide (4 ≤ d)) = true := by
      simp [isThreeCNFB_eq_true_iff.2 h3, hd]
    simp [buildChar2Instance, hg, N₀, n]
  let Bmat : Matrix (Fin N₀) (Fin N₀) K := Matrix.reindex e.symm e.symm M
  let A := padMatrix hle Bmat
  have hA_mem : A ∈ (buildChar2Instance K φ d B).subspace := by
    rw [buildChar2Instance_mem_subspace_iff h3 hd hB hle A]
    refine ⟨fun i j hij => ?_, ?_⟩
    · dsimp only [A]
      rw [padMatrix_apply]
      rcases hij with hi | hj
      · rw [dite_eq_right (Nat.not_lt.2 hi)]
      · by_cases hi : i.val < N₀
        · rw [dite_eq_left hi, dite_eq_right (Nat.not_lt.2 hj)]
        · rw [dite_eq_right hi]
    · have hMeq : Matrix.reindex e e (unpadMatrix hle A) = M := by
        rw [unpadMatrix_padMatrix]
        ext S T; simp [Bmat]
      rw [hMeq]; exact hM
  have hBmat_rank : Bmat.rank = 1 := by rw [← hMrank]; exact rank_reindex_eq e.symm M
  have hA_rank : A.rank = 1 := by rw [rank_padMatrix, hBmat_rank]
  have hA0 : A ≠ 0 := by
    intro h0; rw [h0, Matrix.rank_zero] at hA_rank; exact absurd hA_rank (by decide)
  exact minRank_eq_one_iff.2 ⟨A, hA_mem, hA0, hA_rank⟩

/-- **Theorem 3.1 / 3.11 (Soundness of `buildChar2Instance`)**: if `φ ∉ ThreeSAT`, `4 ∣ d`,
`char2Degree ([K : 𝔽₂] * k) ≤ d`, and `(n + 2) ^ d ≤ B`, then every nonzero matrix in
`(buildChar2Instance K φ d B).subspace` has rank strictly greater than `k`. -/
theorem buildChar2Instance_soundness {K : Type*} [Field K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] {φ : CNF ℕ} (hφ : φ ∉ ThreeSAT) {k d B : ℕ}
    (hd4 : 4 ∣ d) (hle_deg : char2Degree (Module.finrank (ZMod 2) K * k) ≤ d)
    (hB : (normalizeCNFVarCount φ + 2) ^ d ≤ B) :
    ∀ A ∈ (buildChar2Instance K φ d B).subspace, A ≠ 0 → k < A.rank := by
  have hd : 4 ≤ d := (by omega : 4 ≤ 8).trans ((eight_le_char2Degree _).trans hle_deg)
  by_cases h3 : ∀ c ∈ φ, c.length ≤ 3
  · intro A hA hA0
    let n := normalizeCNFVarCount φ
    let e := enumNonemptySubsetsLEEquiv hB
    let N₀ := (enumNonemptySubsetsLE n d B).length
    have hle : N₀ ≤ (buildChar2Instance K φ d B).dim := by
      have hg : (isThreeCNFB φ && decide (4 ≤ d)) = true := by
        simp [isThreeCNFB_eq_true_iff.2 h3, hd]
      simp [buildChar2Instance, hg, N₀, n]
    rw [buildChar2Instance_mem_subspace_iff h3 hd hB hle A] at hA
    obtain ⟨hzero, hM⟩ := hA
    let M := Matrix.reindex e e (unpadMatrix hle A)
    have hM0 : M ≠ 0 := by
      intro h0
      apply hA0
      rw [← padMatrix_unpadMatrix hle hzero]
      have hu0 : unpadMatrix hle A = 0 := by
        ext i j
        have h := congrFun (congrFun h0 (e i)) (e j)
        simpa [M] using h
      rw [hu0]
      exact (padMatrix_eq_zero_iff hle 0).2 rfl
    have hMrank : M.rank = A.rank := by
      have h1 : M.rank = (unpadMatrix hle A).rank := rank_reindex_eq e (unpadMatrix hle A)
      rw [h1, ← rank_padMatrix hle, padMatrix_unpadMatrix hle hzero]
    have hunsat' : ¬ (normalizeCNF φ).Satisfiable := fun hs =>
      hφ ⟨h3, (normalizeCNF_satisfiable_iff φ).1 hs⟩
    rw [← hMrank]
    exact linSuperposSubspace_soundness_ext_of_le hd4 hle_deg (normalizeCNF_length_le h3)
      (normalizeCNF_vars_lt φ) hunsat' hM hM0
  · intro A hA hA0
    have h3b : isThreeCNFB φ = false := by
      cases h : isThreeCNFB φ
      · rfl
      · exact False.elim (h3 (isThreeCNFB_eq_true_iff.1 h))
    exfalso
    apply hA0
    ext i j
    have hc : ∀ c ∈ padConstraints K 0 (buildChar2Instance K φ d B).dim,
        MatrixSubspaceInstance.evalConstraint _ c A = 0 := by
      have hcon : (buildChar2Instance K φ d B).constraints =
          padConstraints K 0 (buildChar2Instance K φ d B).dim := by
        simp [buildChar2Instance, h3b]
      rw [← hcon]
      exact MatrixSubspaceInstance.mem_subspace.1 hA
    exact (evalConstraint_padConstraints_iff A).1 hc i j (Or.inl (Nat.zero_le _))

/-! ### 4. Polynomial-time computability of `buildChar2Instance` and Theorems 3.1 & 3.11 -/

private theorem computableInPolyTime_falseLitMonoms :
    ComputableInPolyTime falseLitMonoms (encPair encUnary encBool)
      (encList (encList encUnary)) := by
  let encL := encPair encUnary encBool
  let encS := encList encUnary
  let encLS := encList encS
  have hv1 : ComputableInPolyTime (fun l : Literal ℕ => l.1 + 1) encL encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.fst encUnary encBool) (.const 1)
  have hsing : ComputableInPolyTime (fun l : Literal ℕ => [l.1 + 1]) encL encS :=
    ComputableInPolyTime.cons' hv1 (.const [])
  have hneg : ComputableInPolyTime (fun l : Literal ℕ => [[l.1 + 1]]) encL encLS :=
    ComputableInPolyTime.cons' hsing (.const [])
  have hpos : ComputableInPolyTime (fun l : Literal ℕ => [[0], [l.1 + 1]]) encL encLS :=
    ComputableInPolyTime.cons' (.const [0]) hneg
  exact (ComputableInPolyTime.snd encUnary encBool).ite' hpos hneg

private theorem computableInPolyTime_prodMonomLists :
    ComputableInPolyTime (fun p : List (List ℕ) × List (List ℕ) => prodMonomLists p.1 p.2)
      (encPair (encList (encList encUnary)) (encList (encList encUnary)))
      (encList (encList encUnary)) := by
  let encS := encList encUnary
  let encLS := encList encS
  let encP := encPair encLS encLS
  let encP1 := encPair encP encS
  let encP2 := encPair encP1 encS
  have hb : ComputableInPolyTime (fun q : (List (List ℕ) × List (List ℕ)) × List ℕ => q.1.2)
      encP1 encLS :=
    (ComputableInPolyTime.snd encLS encLS).comp (ComputableInPolyTime.fst encP encS)
  have hs : ComputableInPolyTime
      (fun z : ((List (List ℕ) × List (List ℕ)) × List ℕ) × List ℕ => z.1.2) encP2 encS :=
    (ComputableInPolyTime.snd encP encS).comp (ComputableInPolyTime.fst encP1 encS)
  have ht : ComputableInPolyTime
      (fun z : ((List (List ℕ) × List (List ℕ)) × List ℕ) × List ℕ => z.2) encP2 encS :=
    ComputableInPolyTime.snd encP1 encS
  have hunion : ComputableInPolyTime
      (fun z : ((List (List ℕ) × List (List ℕ)) × List ℕ) × List ℕ => sortedUnion z.1.2 z.2)
      (encPair encP1 encS) encS :=
    (computableInPolyTime_sortedUnion.comp (hs.prod ht)).of_enc_eq fun _ => rfl
  have hmap := ComputableInPolyTime.mapWithInput (f := fun q t => sortedUnion q.2 t) hb hunion
  exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.fst encLS encLS) hmap

private theorem computableInPolyTime_threeClauseMonoms :
    ComputableInPolyTime threeClauseMonoms (encClause encUnary) (encList (encList encUnary)) := by
  let encL := encPair encUnary encBool
  let encC := encClause encUnary
  let encS := encList encUnary
  let encLS := encList encS
  have htail1 : ComputableInPolyTime (fun c : Clause ℕ => c.tail) encC encC :=
    ComputableInPolyTime.listTail encL
  have htail2 : ComputableInPolyTime (fun c : Clause ℕ => c.tail.tail) encC encC :=
    htail1.comp htail1
  have hc0 : ComputableInPolyTime (fun c : Clause ℕ => c.headD (0, false)) encC encL :=
    ComputableInPolyTime.headD (encA := encL) (encL := encC) (0, false)
  have hc1 : ComputableInPolyTime (fun c : Clause ℕ => c.tail.headD (0, false)) encC encL :=
    (ComputableInPolyTime.headD (encA := encL) (encL := encC) (0, false)).comp htail1
  have hc2 : ComputableInPolyTime (fun c : Clause ℕ => c.tail.tail.headD (0, false)) encC encL :=
    (ComputableInPolyTime.headD (encA := encL) (encL := encC) (0, false)).comp htail2
  have hm0 := computableInPolyTime_falseLitMonoms.comp hc0
  have hm1 := computableInPolyTime_falseLitMonoms.comp hc1
  have hm2 := computableInPolyTime_falseLitMonoms.comp hc2
  have hp12 := computableInPolyTime_prodMonomLists.comp (hm1.prod hm2)
  have hp01 := computableInPolyTime_prodMonomLists.comp (hm0.prod hm1)
  have hp012 := computableInPolyTime_prodMonomLists.comp (hm0.prod hp12)
  have hlen : ComputableInPolyTime (fun c : Clause ℕ => c.length) encC encUnary :=
    ComputableInPolyTime.length encL
  have hb0 := ComputableInPolyTime.beq hlen (.const 0)
  have hb1 := ComputableInPolyTime.beq hlen (.const 1)
  have hb2 := ComputableInPolyTime.beq hlen (.const 2)
  have hb3 := ComputableInPolyTime.beq hlen (.const 3)
  exact hb0.ite' (.const [[0]]) (hb1.ite' hm0 (hb2.ite' hp01 (hb3.ite' hp012 (.const []))))

private theorem computableInPolyTime_boolMonoms :
    ComputableInPolyTime boolMonoms encUnary (encList (encList encUnary)) := by
  let encS := encList encUnary
  have h1 : ComputableInPolyTime (fun i : ℕ => i + 1) encUnary encUnary :=
    ComputableInPolyTime.unary_add' .id' (.const 1)
  have hs1 : ComputableInPolyTime (fun i : ℕ => [i + 1]) encUnary encS :=
    ComputableInPolyTime.cons' h1 (.const [])
  have hs2 : ComputableInPolyTime (fun i : ℕ => [0, i + 1]) encUnary encS :=
    ComputableInPolyTime.cons' (.const 0) hs1
  exact ComputableInPolyTime.cons' hs1 (ComputableInPolyTime.cons' hs2 (.const []))

private theorem computableInPolyTime_canonPair :
    ComputableInPolyTime (fun p : ℕ × List ℕ => canonPair p.1 p.2)
      (encPair encUnary (encList encUnary))
      (encPair (encList encUnary) (encList encUnary)) := by
  let encS := encList encUnary
  let encP := encPair encUnary encS
  have hd := ComputableInPolyTime.fst encUnary encS
  have hr := ComputableInPolyTime.snd encUnary encS
  have hlen : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.length) encP encUnary :=
    (ComputableInPolyTime.length encUnary).comp hr
  have hcond := ComputableInPolyTime.unary_le' hlen hd
  have htake := ComputableInPolyTime.listTakeWithInput hr hd
  have hdrop := ComputableInPolyTime.listDropWithInput hr hd
  exact (hcond.ite' (hr.prod hr) (htake.prod hdrop)).of_enc_eq fun p => by
    simp [canonPair, encS]

theorem computableInPolyTime_buildChar2Instance (K : Type) [Field K] [Fintype K] :
    ComputableInPolyTime
      (fun p : CNF ℕ × ℕ × ℕ => buildChar2Instance K p.1 p.2.1 p.2.2)
      (encPair encCNF (encPair encUnary encUnary))
      (encMatrixSubspaceInstance (encFinField K)) := by
  let encK := encFinField K
  let encIn := encPair encCNF (encPair encUnary encUnary)
  let encS := encList encUnary
  let encLS := encList encS
  let encE := encPair encNat (encPair encNat encK)
  let encC := encList encE
  let encLC := encList encC
  let encCU := encClause encUnary
  have hφ : ComputableInPolyTime (fun p : CNF ℕ × ℕ × ℕ => p.1) encIn encCNF :=
    ComputableInPolyTime.fst encCNF (encPair encUnary encUnary)
  have hd : ComputableInPolyTime (fun p : CNF ℕ × ℕ × ℕ => p.2.1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp (ComputableInPolyTime.snd _ _)
  have hB : ComputableInPolyTime (fun p : CNF ℕ × ℕ × ℕ => p.2.2) encIn encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp (ComputableInPolyTime.snd _ _)
  have hn : ComputableInPolyTime (fun p : CNF ℕ × ℕ × ℕ => normalizeCNFVarCount p.1)
      encIn encUnary :=
    computableInPolyTime_normalizeCNFVarCount.comp hφ
  have hφ' : ComputableInPolyTime (fun p : CNF ℕ × ℕ × ℕ => normalizeCNF p.1)
      encIn encUnaryCNF :=
    computableInPolyTime_normalizeCNF_unary.comp hφ
  have hn1 := ComputableInPolyTime.unary_add' hn (.const 1)
  have hd3 := ComputableInPolyTime.unary_sub' hd (.const 3)
  have hd2 := ComputableInPolyTime.unary_sub' hd (.const 2)
  have hU : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ × ℕ => enumNonemptySubsetsLE (normalizeCNFVarCount p.1) p.2.1 p.2.2)
      encIn encLS :=
    computableInPolyTime_enumNonemptySubsetsLE.comp ((hn.prod hd).prod hB)
  have hS3 : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ × ℕ => enumSubsetsLE (normalizeCNFVarCount p.1 + 1) (p.2.1 - 3) p.2.2)
      encIn encLS :=
    computableInPolyTime_enumSubsetsLE.comp ((hn1.prod hd3).prod hB)
  have hS2 : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ × ℕ => enumSubsetsLE (normalizeCNFVarCount p.1 + 1) (p.2.1 - 2) p.2.2)
      encIn encLS :=
    computableInPolyTime_enumSubsetsLE.comp ((hn1.prod hd2).prod hB)
  have hN0 : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ × ℕ =>
        (enumNonemptySubsetsLE (normalizeCNFVarCount p.1) p.2.1 p.2.2).length) encIn encUnary :=
    (ComputableInPolyTime.length encS).comp hU
  have hN : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ × ℕ =>
        max 32 (enumNonemptySubsetsLE (normalizeCNFVarCount p.1) p.2.1 p.2.2).length)
      encIn encUnary :=
    ComputableInPolyTime.unary_max.comp ((ComputableInPolyTime.const 32).prod hN0)
  -- 1. Pad constraints
  have hPad := (computableInPolyTime_padConstraints K).comp (hN0.prod hN)
  -- 2 & 3. Equal-union and multiplicativity constraints (shared `zipIdx` pair setup)
  let encQ := encPair encUnary encLS
  let encIdxS := encPair encS encUnary
  let encQ1 := encPair encQ encIdxS
  let encQ2 := encPair encQ1 encIdxS
  have hzip : ComputableInPolyTime (fun q : ℕ × List (List ℕ) => q.2.zipIdx)
      encQ (encList encIdxS) :=
    (ComputableInPolyTime.zipIdx encS).comp (ComputableInPolyTime.snd _ _)
  have hzQ : ComputableInPolyTime
      (fun z : ((ℕ × List (List ℕ)) × (List ℕ × ℕ)) × (List ℕ × ℕ) => z.1.1) encQ2 encQ :=
    (ComputableInPolyTime.fst encQ encIdxS).comp (ComputableInPolyTime.fst encQ1 encIdxS)
  have hzD := (ComputableInPolyTime.fst encUnary encLS).comp hzQ
  have hzU := (ComputableInPolyTime.snd encUnary encLS).comp hzQ
  have hzp := (ComputableInPolyTime.snd encQ encIdxS).comp (ComputableInPolyTime.fst encQ1 encIdxS)
  have hzq := ComputableInPolyTime.snd encQ1 encIdxS
  have hpi := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.snd encS encUnary).comp hzp)
  have hqi := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.snd encS encUnary).comp hzq)
  have hr := computableInPolyTime_sortedUnion.comp
    (((ComputableInPolyTime.fst encS encUnary).comp hzp).prod
      ((ComputableInPolyTime.fst encS encUnary).comp hzq))
  have hEqU : ComputableInPolyTime
      (fun q : ℕ × List (List ℕ) => char2EqUnionConstraints K q.1 q.2) encQ encLC := by
    have hcp := computableInPolyTime_canonPair.comp (hzD.prod hr)
    have hi1 := ComputableInPolyTime.unary_to_binary.comp
      (computableInPolyTime_listIdx hzU ((ComputableInPolyTime.fst encS encS).comp hcp))
    have hi2 := ComputableInPolyTime.unary_to_binary.comp
      (computableInPolyTime_listIdx hzU ((ComputableInPolyTime.snd encS encS).comp hcp))
    have he1 := hpi.prod (hqi.prod (ComputableInPolyTime.const (encOut := encK) (1 : K)))
    have he2 := hi1.prod (hi2.prod (ComputableInPolyTime.const (encOut := encK) (-1 : K)))
    have hinner : ComputableInPolyTime
        (fun z : ((ℕ × List (List ℕ)) × (List ℕ × ℕ)) × (List ℕ × ℕ) =>
          let r := sortedUnion z.1.2.1 z.2.1
          let cp := canonPair z.1.1.1 r
          [(z.1.2.2, z.2.2, (1 : K)), (listIdx z.1.1.2 cp.1, listIdx z.1.1.2 cp.2, (-1 : K))])
        encQ2 encC :=
      (ComputableInPolyTime.cons' he1 (ComputableInPolyTime.cons' he2 (.const []))).of_enc_eq
        fun _ => rfl
    exact ComputableInPolyTime.flatMapWithInput hzip
      (ComputableInPolyTime.mapWithInput (hzip.comp (ComputableInPolyTime.fst encQ encIdxS)) hinner)
  have hEqU_in := hEqU.comp (hd.prod hU)
  have hMult : ComputableInPolyTime
      (fun q : ℕ × List (List ℕ) => char2MultConstraints K q.1 q.2) encQ encLC := by
    have hcond := ComputableInPolyTime.unary_le'
      ((ComputableInPolyTime.length encUnary).comp hr) hzD
    have hri := ComputableInPolyTime.unary_to_binary.comp (computableInPolyTime_listIdx hzU hr)
    have he1 := hpi.prod (hqi.prod (ComputableInPolyTime.const (encOut := encK) (1 : K)))
    have he2 := hri.prod (hri.prod (ComputableInPolyTime.const (encOut := encK) (1 : K)))
    have hrow := ComputableInPolyTime.cons' he1 (ComputableInPolyTime.cons' he2 (.const []))
    have hinner : ComputableInPolyTime
        (fun z : ((ℕ × List (List ℕ)) × (List ℕ × ℕ)) × (List ℕ × ℕ) =>
          let r := sortedUnion z.1.2.1 z.2.1
          if r.length ≤ z.1.1.1 then
            [[(z.1.2.2, z.2.2, (1 : K)), (listIdx z.1.1.2 r, listIdx z.1.1.2 r, (1 : K))]]
          else []) encQ2 encLC :=
      (hcond.ite' (ComputableInPolyTime.cons' hrow (.const [])) (.const [])).of_enc_eq fun z => by
        simp [Function.comp_apply, encLC, encC, encE]
    exact ComputableInPolyTime.flatMapWithInput hzip
      (ComputableInPolyTime.flatMapWithInput (hzip.comp (ComputableInPolyTime.fst encQ encIdxS))
        hinner)
  have hMult_in := hMult.comp (hd.prod hU)
  -- 4 & 5. Diagonal row builder shared by clause and Booleanity constraints
  have hDiagMap : ComputableInPolyTime
      (fun q : (List (List ℕ) × List ℕ) × List (List ℕ) =>
        q.2.map fun t => let r := sortedUnion q.1.2 t; (listIdx q.1.1 r, listIdx q.1.1 r, (1 : K)))
      (encPair (encPair encLS encS) encLS) encC := by
    let encA := encPair (encPair encLS encS) encLS
    have hU' := (ComputableInPolyTime.fst encLS encS).comp
      ((ComputableInPolyTime.fst _ encLS).comp (ComputableInPolyTime.fst encA encS))
    have hs' := (ComputableInPolyTime.snd encLS encS).comp
      ((ComputableInPolyTime.fst _ encLS).comp (ComputableInPolyTime.fst encA encS))
    have hr' := computableInPolyTime_sortedUnion.comp
      (hs'.prod (ComputableInPolyTime.snd encA encS))
    have hidx := ComputableInPolyTime.unary_to_binary.comp (computableInPolyTime_listIdx hU' hr')
    have helem : ComputableInPolyTime
        (fun w : ((List (List ℕ) × List ℕ) × List (List ℕ)) × List ℕ =>
          let r := sortedUnion w.1.1.2 w.2
          (listIdx w.1.1.1 r, listIdx w.1.1.1 r, (1 : K)))
        (encPair encA (encList encUnary)) encE :=
      (hidx.prod (hidx.prod (ComputableInPolyTime.const (encOut := encK) (1 : K)))).of_enc_eq
        fun _ => rfl
    exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.snd _ encLS) helem
  -- 4. Clause homogeneous constraints
  have hClause : ComputableInPolyTime
      (fun q : (List (List ℕ) × List (List ℕ)) × CNF ℕ =>
        char2HomogClauseConstraints K q.1.1 q.1.2 q.2)
      (encPair (encPair encLS encLS) encUnaryCNF) encLC := by
    let encP1 := encPair (encPair encLS encLS) encUnaryCNF
    let encP2 := encPair encP1 encCU
    let encP3 := encPair encP2 encS
    have hP3_U : ComputableInPolyTime
        (fun z : (((List (List ℕ) × List (List ℕ)) × CNF ℕ) × Clause ℕ) × List ℕ => z.1.1.1.1)
        encP3 encLS :=
      (ComputableInPolyTime.fst encLS encLS).comp
        ((ComputableInPolyTime.fst _ encUnaryCNF).comp
          ((ComputableInPolyTime.fst encP1 encCU).comp (ComputableInPolyTime.fst encP2 encS)))
    have hP3_c := (ComputableInPolyTime.snd encP1 encCU).comp (ComputableInPolyTime.fst encP2 encS)
    have hP3_s := ComputableInPolyTime.snd encP2 encS
    have hRow : ComputableInPolyTime
        (fun z : (((List (List ℕ) × List (List ℕ)) × CNF ℕ) × Clause ℕ) × List ℕ =>
          (threeClauseMonoms z.1.2).map fun t =>
            let r := sortedUnion z.2 t; (listIdx z.1.1.1.1 r, listIdx z.1.1.1.1 r, (1 : K)))
        (encPair encP2 encS) encC :=
      (hDiagMap.comp ((hP3_U.prod hP3_s).prod (computableInPolyTime_threeClauseMonoms.comp hP3_c)))
        |>.of_enc_eq fun _ => rfl
    have hP2_S3 : ComputableInPolyTime
        (fun z : ((List (List ℕ) × List (List ℕ)) × CNF ℕ) × Clause ℕ => z.1.1.2) encP2 encLS :=
      (ComputableInPolyTime.snd encLS encLS).comp
        ((ComputableInPolyTime.fst _ encUnaryCNF).comp (ComputableInPolyTime.fst encP1 encCU))
    exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.snd _ encUnaryCNF)
      (ComputableInPolyTime.mapWithInput hP2_S3 hRow)
  have hClause_in := hClause.comp ((hU.prod hS3).prod hφ')
  -- 5. Booleanity homogeneous constraints
  have hBool : ComputableInPolyTime
      (fun q : (ℕ × List (List ℕ)) × List (List ℕ) =>
        char2HomogBoolConstraints K q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encLS) encLS) encLC := by
    let encP1 := encPair (encPair encUnary encLS) encLS
    let encP2 := encPair encP1 encUnary
    let encP3 := encPair encP2 encS
    have hP3_U : ComputableInPolyTime
        (fun z : (((ℕ × List (List ℕ)) × List (List ℕ)) × ℕ) × List ℕ => z.1.1.1.2)
        encP3 encLS :=
      (ComputableInPolyTime.snd encUnary encLS).comp
        ((ComputableInPolyTime.fst _ encLS).comp
          ((ComputableInPolyTime.fst encP1 encUnary).comp (ComputableInPolyTime.fst encP2 encS)))
    have hP3_i := (ComputableInPolyTime.snd encP1 encUnary).comp
      (ComputableInPolyTime.fst encP2 encS)
    have hP3_s := ComputableInPolyTime.snd encP2 encS
    have hRow : ComputableInPolyTime
        (fun z : (((ℕ × List (List ℕ)) × List (List ℕ)) × ℕ) × List ℕ =>
          (boolMonoms z.1.2).map fun t =>
            let r := sortedUnion z.2 t; (listIdx z.1.1.1.2 r, listIdx z.1.1.1.2 r, (1 : K)))
        (encPair encP2 encS) encC :=
      (hDiagMap.comp ((hP3_U.prod hP3_s).prod (computableInPolyTime_boolMonoms.comp hP3_i)))
        |>.of_enc_eq fun _ => rfl
    have hP2_S2 : ComputableInPolyTime
        (fun z : ((ℕ × List (List ℕ)) × List (List ℕ)) × ℕ => z.1.2) encP2 encLS :=
      (ComputableInPolyTime.snd _ encLS).comp (ComputableInPolyTime.fst encP1 encUnary)
    have hrange : ComputableInPolyTime
        (fun q : (ℕ × List (List ℕ)) × List (List ℕ) => List.range q.1.1)
        encP1 (encList encUnary) :=
      ComputableInPolyTime.range.comp
        ((ComputableInPolyTime.fst encUnary encLS).comp (ComputableInPolyTime.fst _ encLS))
    exact ComputableInPolyTime.flatMapWithInput hrange
      (ComputableInPolyTime.mapWithInput hP2_S2 hRow)
  have hBool_in := hBool.comp ((hn.prod hU).prod hS2)
  -- Combine guard + both branches
  have hGuard : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ × ℕ => isThreeCNFB p.1 && decide (4 ≤ p.2.1)) encIn encBool :=
    ComputableInPolyTime.bool_and.comp
      ((computableInPolyTime_isThreeCNFB.comp hφ).prod
        (ComputableInPolyTime.unary_le' (.const 4) hd))
  have hApp1 := (ComputableInPolyTime.listAppend encC).comp (hPad.prod hEqU_in)
  have hApp2 := (ComputableInPolyTime.listAppend encC).comp (hApp1.prod hMult_in)
  have hApp3 := (ComputableInPolyTime.listAppend encC).comp (hApp2.prod hClause_in)
  have hAllC := (ComputableInPolyTime.listAppend encC).comp (hApp3.prod hBool_in)
  have hYesBranch : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ × ℕ =>
        (⟨max 32 (enumNonemptySubsetsLE (normalizeCNFVarCount p.1) p.2.1 p.2.2).length,
          padConstraints K (enumNonemptySubsetsLE (normalizeCNFVarCount p.1) p.2.1 p.2.2).length
            (max 32 (enumNonemptySubsetsLE (normalizeCNFVarCount p.1) p.2.1 p.2.2).length) ++
          char2EqUnionConstraints K p.2.1
            (enumNonemptySubsetsLE (normalizeCNFVarCount p.1) p.2.1 p.2.2) ++
          char2MultConstraints K p.2.1
            (enumNonemptySubsetsLE (normalizeCNFVarCount p.1) p.2.1 p.2.2) ++
          char2HomogClauseConstraints K
            (enumNonemptySubsetsLE (normalizeCNFVarCount p.1) p.2.1 p.2.2)
            (enumSubsetsLE (normalizeCNFVarCount p.1 + 1) (p.2.1 - 3) p.2.2)
            (normalizeCNF p.1) ++
          char2HomogBoolConstraints K (normalizeCNFVarCount p.1)
            (enumNonemptySubsetsLE (normalizeCNFVarCount p.1) p.2.1 p.2.2)
            (enumSubsetsLE (normalizeCNFVarCount p.1 + 1) (p.2.1 - 2) p.2.2)⟩ :
          MatrixSubspaceInstance K))
      encIn (encMatrixSubspaceInstance encK) :=
    ((ComputableInPolyTime.unary_to_binary.comp hN).prod hAllC).of_enc_eq fun _ => rfl
  exact hGuard.ite' hYesBranch
    (ComputableInPolyTime.const (⟨32, padConstraints K 0 32⟩ : MatrixSubspaceInstance K))

/-- **Theorem 3.1 / Theorem 3.11 (Constant-`k` polynomial-time reduction over any finite
characteristic-2 field `K`)**: for every fixed `k ≥ 1`, `ThreeSAT` reduces in deterministic
polynomial time to `gapMinRank K (fun _ => (k : ℝ))`. -/
theorem char2Reduction_polyTime (K : Type) [Field K] [Fintype K] [Algebra (ZMod 2) K]
    {k : ℕ} (hk : 1 ≤ k) :
    PromiseProblem.PolyTimeReducible encCNF (encMatrixSubspaceInstance (encFinField K))
      (PromiseProblem.ofSet ThreeSAT) (gapMinRank K (fun _ => (k : ℝ))) := by
  let d := char2Degree (Module.finrank (ZMod 2) K * k)
  let g : CNF ℕ → MatrixSubspaceInstance K := fun φ =>
    buildChar2Instance K φ d ((normalizeCNFVarCount φ + 2) ^ d)
  have hg : ComputableInPolyTime g encCNF (encMatrixSubspaceInstance (encFinField K)) := by
    have hB : ComputableInPolyTime (fun φ : CNF ℕ => (normalizeCNFVarCount φ + 2) ^ d)
        encCNF encUnary :=
      (ComputableInPolyTime.unary_pow d).comp
        (ComputableInPolyTime.unary_add' computableInPolyTime_normalizeCNFVarCount
          (ComputableInPolyTime.const 2))
    have harg : ComputableInPolyTime
        (fun φ : CNF ℕ => (φ, (d, (normalizeCNFVarCount φ + 2) ^ d)))
        encCNF (encPair encCNF (encPair encUnary encUnary)) :=
      (ComputableInPolyTime.id' (encIn := encCNF)).prod ((ComputableInPolyTime.const d).prod hB)
    exact ((computableInPolyTime_buildChar2Instance K).comp harg).of_enc_eq fun _ => rfl
  have hd4 : 4 ∣ d := four_dvd_char2Degree _
  have hd_ge : 4 ≤ d := (by omega : 4 ≤ 8).trans (eight_le_char2Degree _)
  refine ⟨g, hg, fun φ hφ => ?_, fun φ hφ => ?_⟩
  · exact buildChar2Instance_completeness hφ hd_ge le_rfl
  · refine ⟨by dsimp only; exact_mod_cast hk, fun A hA hA0 => ?_⟩
    dsimp only
    exact_mod_cast buildChar2Instance_soundness hφ hd4 le_rfl le_rfl A hA hA0

/-- Sufficient bit-length exponent `ν(φ) = d(φ) * (Nat.log 2 (n + 2) + 1)` so that
`(n + 2) ^ d(φ) ≤ 2 ^ ν(φ)`. -/
@[expose] def char2PadExp (dFn : CNF ℕ → ℕ) (φ : CNF ℕ) : ℕ :=
  dFn φ * (Nat.log 2 (normalizeCNFVarCount φ + 2) + 1)

theorem char2PadExp_eq_mul (dFn : CNF ℕ → ℕ) (φ : CNF ℕ) :
    char2PadExp dFn φ = dFn φ * (Nat.log 2 (normalizeCNFVarCount φ + 2) + 1) :=
  rfl

theorem pow_le_two_pow_char2PadExp (dFn : CNF ℕ → ℕ) (φ : CNF ℕ) :
    (normalizeCNFVarCount φ + 2) ^ dFn φ ≤ 2 ^ char2PadExp dFn φ := by
  have h1 : normalizeCNFVarCount φ + 2 ≤ 2 ^ (Nat.log 2 (normalizeCNFVarCount φ + 2) + 1) :=
    (Nat.lt_pow_succ_log_self (by omega : 1 < 2) _).le
  calc (normalizeCNFVarCount φ + 2) ^ dFn φ
      ≤ (2 ^ (Nat.log 2 (normalizeCNFVarCount φ + 2) + 1)) ^ dFn φ :=
        Nat.pow_le_pow_left h1 _
    _ = 2 ^ ((Nat.log 2 (normalizeCNFVarCount φ + 2) + 1) * dFn φ) := (pow_mul _ _ _).symm
    _ = 2 ^ char2PadExp dFn φ := by rw [mul_comm]; rfl

/-- **Theorem 3.1 / Theorem 3.11 (General `2 ^ O(d log M)` timed reduction over any finite
characteristic-2 field `K`)**: given any polynomial-time unary degree schedule `dFn : CNF ℕ → ℕ`,
the reduction `φ ↦ buildChar2Instance K φ (dFn φ) (2 ^ char2PadExp dFn φ)` is computable in
deterministic time and space `C * 2 ^ (D * char2PadExp dFn φ) * (|enc φ| + 1) ^ D`. -/
theorem char2Reduction_computableInO (K : Type) [Field K] [Fintype K]
    (dFn : CNF ℕ → ℕ) (hdFn : ComputableInPolyTime dFn encCNF encUnary) :
    ∃ C D : ℕ,
      ComputableInO
        (fun φ : CNF ℕ => buildChar2Instance K φ (dFn φ) (2 ^ char2PadExp dFn φ))
        encCNF (encMatrixSubspaceInstance (encFinField K))
        (fun φ => C * 2 ^ (D * char2PadExp dFn φ) * ((encCNF φ).length + 1) ^ D)
        (fun φ => C * 2 ^ (D * char2PadExp dFn φ) * ((encCNF φ).length + 1) ^ D) := by
  have harg : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => (p.1, (dFn p.1, p.2)))
      (encPair encCNF encUnary) (encPair encCNF (encPair encUnary encUnary)) :=
    (ComputableInPolyTime.fst encCNF encUnary).prod
      ((hdFn.comp (ComputableInPolyTime.fst encCNF encUnary)).prod
        (ComputableInPolyTime.snd encCNF encUnary))
  have hf : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => buildChar2Instance K p.1 (dFn p.1) p.2)
      (encPair encCNF encUnary) (encMatrixSubspaceInstance (encFinField K)) :=
    ((computableInPolyTime_buildChar2Instance K).comp harg).of_enc_eq fun _ => rfl
  have hν : ComputableInPolyTime (char2PadExp dFn) encCNF encUnary := by
    have hlog := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_log_two.comp
        (ComputableInPolyTime.unary_add' computableInPolyTime_normalizeCNFVarCount
          (ComputableInPolyTime.const 2)))
      (ComputableInPolyTime.const 1)
    exact (ComputableInPolyTime.unary_mul' hdFn hlog).of_enc_eq fun φ => rfl
  exact hf.exists_computableInO_pad hν

end Papers.arxiv_2605_11545
