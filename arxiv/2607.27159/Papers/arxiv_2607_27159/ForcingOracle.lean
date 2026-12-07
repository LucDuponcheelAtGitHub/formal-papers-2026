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

public import Papers.arxiv_2607_27159.ForcingOracleCore
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Tidy

import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.ZipTransducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Oracle Multi-Tape TM Realization of the Forcing Lemma (`lem:forcing`, `main.tex:230-254`)

This module completes the oracle-TM formalization of `Lemma lem:forcing` (`main.tex:230-254`) using
`Turing.MultiTapePTM` with external oracle channels (`runOracle`):

* **Preprocessing** (`preprocessForcing`) runs in deterministic multi-tape TM time and space
  `O((∑_{i ≤ ⌊(1/2-η)n⌋} C(n, i) + 1) * (n + 1) ^ d_p) ≤ O*(2 ^ (H(1/2 - η) * n))`, producing
  a lookup table `H` of size at most `2 ^ k * 2 ^ (H(1/2 - η) * n)`.
* **Oracle Query Machine**: a fixed finite-control oracle multi-tape TM (`MultiTapePTM`) running in
  **unconditional** time `O((2 ^ (n - |A|) + 1) * (n + 1) ^ d_q)` for every `A ⊆ V(G)` and
  `R ⊆ [k]` (with zero `|H|` or `|enc H|` query overhead). When `|R| ≤ 2`, it makes `0` oracle
  calls; when `|R| > 2`, it makes exactly `2 ^ (n - |A|)` membership queries to `forcingTableOracle`
  (one per subset `S ⊆ V(G) \ A`) in a single streaming pass, agreeing identically with
  `queryForcing k H x` on `H = preprocessForcing k num den ⟨x.G, x.p⟩`.

## Main results

* `Papers.arxiv_2607_27159.exists_queryOracleMachine`: fixed finite-control oracle TM achieving
  unconditional `O((2 ^ (n - |A|) + 1) * (n + 1) ^ d_q)` query complexity.
* `Papers.arxiv_2607_27159.lemma_forcing_oracle`: full oracle-TM `Lemma lem:forcing` for
  rational `η ∈ (0, 1 / 2)`.
* `Papers.arxiv_2607_27159.lemma_forcing_real_oracle`: arbitrary real `η > 0` extension with
  arbitrarily small entropy slack `δ > 0`.
-/

public section

namespace Papers.arxiv_2607_27159

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Turing.MultiTapePTM Turing.MultiTapeMachine Cslib Cslib.Probability

/-! ### Oracle query definitions and program specification -/

/-- Complement-subset cardinality `n - |A| = (complVerts G.n (bitsOfFinset A)).length`. -/
def queryComplLen (k : ℕ) (x : ForcingQueryInput k) : ℕ :=
  (complVerts x.G.n (bitsOfFinset x.A)).length

theorem queryComplLen_eq {k : ℕ} (x : ForcingQueryInput k) :
    queryComplLen k x = x.G.n - x.A.card := by
  dsimp only [queryComplLen]; rw [length_complVerts, setOfBits_bitsOfFinset]

/-- The `(x, keys)` pair prepared before calling `oraclePairFilterPTM`. -/
def queryPairKeys (k : ℕ) (x : ForcingQueryInput k) :
    ForcingQueryInput k × List (List Bool) :=
  let m := queryComplLen k x
  (x, (lexBounded m m).map (forcingOracleKey k x))

/-- Select elements of `keys` whose paired bit in `hitBits` is `true`. -/
def maskSelectedKeys (keys : List (List Bool)) (hitBits : List Bool) : List (List Bool) :=
  (keys.zip hitBits).flatMap fun q => if q.2 then [q.1] else []

/-- Run `queryForcingFromHits` on the subset-complement hits selected by `hitBits`. -/
def queryFromHitBits (k : ℕ) (x : ForcingQueryInput k) (hitBits : List Bool) : Bool :=
  let m := queryComplLen k x
  queryForcingFromHits k x (maskSelectedKeys (lexBounded m m) hitBits)

/-- Guard word `[true]` when `|R| ≤ 2` and `[]` otherwise (`ComputesTidily.ite` condition). -/
def isLe2Word (k : ℕ) (x : ForcingQueryInput k) : List Bool :=
  if decide (x.R.card ≤ 2) then [true] else []

/-- Oracle reply bitvector on `ForcingTable` `H` for `x`. -/
def oracleBits (k : ℕ) (H : ForcingTable) (x : ForcingQueryInput k) : List Bool :=
  let m := queryComplLen k x
  (lexBounded m m).map fun bs =>
    decide ((paletteBits k x.R, embedMask x.G.n (bitsOfFinset x.A) bs) ∈ H)

/-- Oracle-branch program executed when `|R| ≤ 2` vs `|R| > 2`. -/
noncomputable def queryOracleProg (k : ℕ) (x : ForcingQueryInput k) :
    ProbOracleComp (fun _ : Unit × List Bool => List Bool) (List Bool) :=
  if x.R.card ≤ 2 then
    pure (encBool (queryForcingFromHits k x []))
  else
    (fun hitBits => encBool (queryFromHitBits k x hitBits)) <$>
      OraclePairFilterCore.queryKeysComp
        ((lexBounded (queryComplLen k x) (queryComplLen k x)).map (forcingOracleKey k x))

/-! ### Deterministic preprocessing and linear-pass mask-extraction wrappers -/

private theorem computableInPolyTime_queryComplLen (k : ℕ) :
    ComputableInPolyTime (queryComplLen k) (encForcingQueryInput k) encUnary :=
  (ComputableInPolyTime.length (enc := encUnary)).comp
    (computableInPolyTime_complVerts.comp
      ((computableInPolyTime_adjGraph_n_unary.comp (computableInPolyTime_query_G k)).prod
        (computableInPolyTime_query_A k)))

private theorem computableInPolyTime_isLe2Word (k : ℕ) :
    ComputableInPolyTime (isLe2Word k) (encForcingQueryInput k) encBits := by
  have hget := bitsGetDWithInput ((computableInPolyTime_query_R k).comp (fst _ _)) (snd _ _) false
  have hle2 : ComputableInPolyTime
      (fun x : ForcingQueryInput k =>
        decide (((List.range k).filter fun c => (paletteBits k x.R).getD c false).length ≤ 2))
      (encForcingQueryInput k) encBool :=
    unary_le' ((ComputableInPolyTime.length (enc := encUnary)).comp
      (filterWithInput (const (List.range k)) (hget.of_enc_eq fun _ => rfl)))
      (const 2)
  exact (hle2.ite' (const (encOut := encBits) [true]) (const (encOut := encBits) [])).of_enc_eq
    fun x => by simp only [isLe2Word, encBits_apply, (active_colors_spec x.R).1]

private theorem computableInO_queryLe2 (k : ℕ) :
    ∃ d, ComputableInO (fun x : ForcingQueryInput k => queryForcingFromHits k x [])
      (encForcingQueryInput k) encBool
      (fun x => (2 ^ (x.G.n - x.A.card) + 1) * (x.G.n + 1) ^ d)
      (fun x => (2 ^ (x.G.n - x.A.card) + 1) * (x.G.n + 1) ^ d) := by
  obtain ⟨d, hd⟩ := computableInO_queryForcingFromHits k
  have hwrap : ComputableInO (fun x : ForcingQueryInput k => (x, ([] : List (List Bool))))
      (encForcingQueryInput k) (encPair (encForcingQueryInput k) (encList encBits))
      (fun x => (encForcingQueryInput k x).length) (fun x => (encForcingQueryInput k x).length) :=
    ((ComputableInO.id' (encMid := encForcingQueryInput k)).prod
      (ComputableInO.const (encIn := encForcingQueryInput k)
        (encMid := encList encBits) [])).mono 2
      (fun _ => by omega)
      (fun _ => by omega)
  refine ⟨max d 2, (hd.comp hwrap).mono (5 * k + 34) (fun x => ?_) (fun x => ?_)⟩
  all_goals
    dsimp only [Function.comp_apply]
    have hLx := length_encForcingQueryInput_poly k x
    have hn1 : 1 ≤ x.G.n + 1 := Nat.succ_pos _
    have h2p : 1 ≤ 2 ^ (x.G.n - x.A.card) := Nat.one_le_two_pow
    let B := (2 ^ (x.G.n - x.A.card) + 1) * (x.G.n + 1) ^ max d 2
    have h1B : 1 ≤ B := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ hn1)
    have hlen_bd : (encForcingQueryInput k x).length ≤ (5 * k + 32) * B :=
      (Nat.le_succ _).trans (hLx.trans (Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_right hn1 (le_max_right _ _)).trans
          (Nat.le_mul_of_pos_left _ (by omega)))))
    have hsub_bd : (2 ^ (x.G.n - x.A.card) + ([] : List (List Bool)).length + 1) *
        (x.G.n + listMax List.length ([] : List (List Bool)) + 1) ^ d ≤ B := by
      simp only [List.length_nil, Nat.add_zero, listMax, List.map_nil, List.foldr_nil]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (le_max_left _ _))
    dsimp only [B] at hlen_bd hsub_bd h1B
    have hdist : (5 * k + 34) * ((2 ^ (x.G.n - x.A.card) + 1) * (x.G.n + 1) ^ max d 2 + 1) =
        (5 * k + 32) * ((2 ^ (x.G.n - x.A.card) + 1) * (x.G.n + 1) ^ max d 2) +
          2 * ((2 ^ (x.G.n - x.A.card) + 1) * (x.G.n + 1) ^ max d 2) + (5 * k + 34) := by ring
    omega

private theorem computableInPolyTime_forcingOracleKey (k : ℕ) :
    ComputableInPolyTime (fun q : ForcingQueryInput k × List Bool => forcingOracleKey k q.1 q.2)
      (encPair (encForcingQueryInput k) encBits) encBits := by
  have hR := (computableInPolyTime_query_R k).comp (fst (encForcingQueryInput k) encBits)
  have hG := computableInPolyTime_adjGraph_n_unary.comp
    ((computableInPolyTime_query_G k).comp (fst (encForcingQueryInput k) encBits))
  have hA := (computableInPolyTime_query_A k).comp (fst (encForcingQueryInput k) encBits)
  have hEmb := computableInPolyTime_embedMask.comp
    ((hG.prod hA).prod (snd (encForcingQueryInput k) encBits))
  exact (hR.bitsAppend hEmb).of_enc_eq fun q =>
    congrArg encBits (by dsimp only [Function.comp_apply]; exact forcingOracleKey_eq k q.1 q.2)

private theorem computableInO_queryPairKeys (k : ℕ) :
    ∃ d_1, ComputableInO (queryPairKeys k) (encForcingQueryInput k)
      (encPair (encForcingQueryInput k) (encList encBits))
      (fun x => (2 ^ (x.G.n - x.A.card) + 1) * (x.G.n + 1) ^ d_1)
      (fun x => (2 ^ (x.G.n - x.A.card) + 1) * (x.G.n + 1) ^ d_1) := by
  obtain ⟨d_m, _, hm_deg⟩ := (computableInPolyTime_queryComplLen k).exists_degree
  obtain ⟨d_lex, hlex⟩ := computableInO_lexBounded
  obtain ⟨d_mp, hmp⟩ := computableInO_streamMap (computableInPolyTime_forcingOracleKey k)
  have hcomp := (ComputableInO.id' (encMid := encForcingQueryInput k)).prod
    (hmp.comp ((ComputableInO.id' (encMid := encForcingQueryInput k)).prod
      (hlex.comp (hm_deg.inO.prod hm_deg.inO))))
  refine ⟨max (2 * d_m + 2) (d_lex + 2 * d_mp + 4),
    (hcomp.of_enc_eq fun _ => rfl).mono ((5 * k + 36) ^ (d_m + d_lex + d_mp + 2) * 8 + 16)
      (fun x => ?_) (fun x => ?_)⟩
  all_goals
    dsimp only [Function.comp_apply]
    set m := queryComplLen k x
    have hm_eq : m = x.G.n - x.A.card := queryComplLen_eq x
    have hm_le : m ≤ x.G.n := by omega
    have hn1 : 1 ≤ x.G.n + 1 := Nat.succ_pos _
    have h2m : 1 ≤ 2 ^ (x.G.n - x.A.card) := Nat.one_le_two_pow
    let d := max (2 * d_m + 2) (d_lex + 2 * d_mp + 4)
    let B := (2 ^ (x.G.n - x.A.card) + 1) * (x.G.n + 1) ^ d
    have h1B : 1 ≤ B := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ hn1)
    have hLx := length_encForcingQueryInput_poly k x
    have hLm_bd : ((encForcingQueryInput k x).length + 1) ^ d_m ≤ (5 * k + 32) ^ d_m * B := by
      have hp1 : ((encForcingQueryInput k x).length + 1) ^ d_m ≤
          (5 * k + 32) ^ d_m * (x.G.n + 1) ^ (2 * d_m) := by
        calc _ ≤ ((5 * k + 32) * (x.G.n + 1) ^ 2) ^ d_m := Nat.pow_le_pow_left hLx d_m
          _ = (5 * k + 32) ^ d_m * (x.G.n + 1) ^ (2 * d_m) := by rw [Nat.mul_pow, ← pow_mul]
      exact hp1.trans (Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_right hn1 (by dsimp only [d]; omega)).trans
          (Nat.le_mul_of_pos_left _ (by omega))))
    have hx_bd : (encForcingQueryInput k x).length ≤ (5 * k + 32) * B :=
      (Nat.le_succ _).trans (hLx.trans (Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_right hn1 (by dsimp only [d]; omega)).trans
          (Nat.le_mul_of_pos_left _ (by omega)))))
    have hsum : ∑ i ∈ Finset.range (m + 1), m.choose i = 2 ^ (x.G.n - x.A.card) := by
      rw [Nat.sum_range_choose m, hm_eq]
    have hlex_len : (lexBounded m m).length = 2 ^ (x.G.n - x.A.card) := by
      rw [length_lexBounded, hsum]
    have hlex_max : listMax (fun a => (encBits a).length) (lexBounded m m) ≤ x.G.n :=
      listMax_le fun bs hbs => by
        rw [encBits_apply, (mem_lexBounded_iff.mp hbs).1]; exact hm_le
    have hlex_bd : (∑ i ∈ Finset.range (m + 1), m.choose i) * (m + m + 1) ^ d_lex ≤
        2 ^ d_lex * B := by
      rw [hsum]
      have harg : m + m + 1 ≤ 2 * (x.G.n + 1) := by omega
      have hp : (m + m + 1) ^ d_lex ≤ 2 ^ d_lex * (x.G.n + 1) ^ d := by
        calc (m + m + 1) ^ d_lex ≤ (2 * (x.G.n + 1)) ^ d_lex := Nat.pow_le_pow_left harg d_lex
          _ = 2 ^ d_lex * (x.G.n + 1) ^ d_lex := Nat.mul_pow _ _ _
          _ ≤ 2 ^ d_lex * (x.G.n + 1) ^ d :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (by dsimp only [d]; omega))
      calc 2 ^ (x.G.n - x.A.card) * (m + m + 1) ^ d_lex
          ≤ (2 ^ (x.G.n - x.A.card) + 1) * (2 ^ d_lex * (x.G.n + 1) ^ d) :=
            Nat.mul_le_mul (Nat.le_succ _) hp
        _ = 2 ^ d_lex * B := by dsimp only [B]; ring
    have hmp_bd : ((lexBounded m m).length + 1) *
        ((encForcingQueryInput k x).length +
          listMax (fun a => (encBits a).length) (lexBounded m m) + 1) ^ d_mp ≤
        (5 * k + 34) ^ d_mp * B := by
      rw [hlex_len]
      have hn_sq : x.G.n ≤ (x.G.n + 1) ^ 2 := by nlinarith
      have harg : (encForcingQueryInput k x).length +
          listMax (fun a => (encBits a).length) (lexBounded m m) + 1 ≤
          (5 * k + 34) * (x.G.n + 1) ^ 2 := by nlinarith
      have hp : ((encForcingQueryInput k x).length +
            listMax (fun a => (encBits a).length) (lexBounded m m) + 1) ^ d_mp ≤
          (5 * k + 34) ^ d_mp * (x.G.n + 1) ^ d := by
        calc _ ≤ ((5 * k + 34) * (x.G.n + 1) ^ 2) ^ d_mp := Nat.pow_le_pow_left harg d_mp
          _ = (5 * k + 34) ^ d_mp * (x.G.n + 1) ^ (2 * d_mp) := by rw [Nat.mul_pow, ← pow_mul]
          _ ≤ (5 * k + 34) ^ d_mp * (x.G.n + 1) ^ d :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (by dsimp only [d]; omega))
      calc _ ≤ (2 ^ (x.G.n - x.A.card) + 1) * ((5 * k + 34) ^ d_mp * (x.G.n + 1) ^ d) :=
            Nat.mul_le_mul_left _ hp
        _ = (5 * k + 34) ^ d_mp * B := by dsimp only [B]; ring
    have hp_pair_len : (encPair (encForcingQueryInput k) (encList encBits)
        (x, lexBounded m m)).length ≤ (10 * k + 68) * B := by
      have hlex_enc : (encList encBits (lexBounded m m)).length ≤ 2 * B := by
        have h1 := length_encList_le encBits (lexBounded m m) (b := m) fun bs hbs => by
          rw [encBits_apply, (mem_lexBounded_iff.mp hbs).1]
        have h2 : 2 * m + 1 ≤ 2 * (x.G.n + 1) ^ d := by
          have : x.G.n + 1 ≤ (x.G.n + 1) ^ d := Nat.le_self_pow (by dsimp only [d]; omega) _
          omega
        calc _ ≤ (lexBounded m m).length * (2 * m + 1) := h1
          _ ≤ (2 ^ (x.G.n - x.A.card) + 1) * (2 * (x.G.n + 1) ^ d) := by
            rw [hlex_len]; exact Nat.mul_le_mul (Nat.le_succ _) h2
          _ = 2 * B := by dsimp only [B]; ring
      rw [length_encPair]; dsimp only
      have hdist : (10 * k + 68) * B = 2 * ((5 * k + 32) * B) + 4 * B := by ring
      omega
    have hK_le : 2 * (5 * k + 32) + (2 * (5 * k + 32) ^ d_m + 2 ^ d_lex + (10 * k + 68) +
        (5 * k + 34) ^ d_mp) ≤ (5 * k + 36) ^ (d_m + d_lex + d_mp + 2) * 8 := by
      have hC1 : (5 * k + 32) ^ d_m ≤ (5 * k + 36) ^ (d_m + d_lex + d_mp + 2) :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      have hC2 : 2 ^ d_lex ≤ (5 * k + 36) ^ (d_m + d_lex + d_mp + 2) :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      have hC3 : (5 * k + 34) ^ d_mp ≤ (5 * k + 36) ^ (d_m + d_lex + d_mp + 2) :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      have hC4 : 5 * k + 36 ≤ (5 * k + 36) ^ (d_m + d_lex + d_mp + 2) :=
        Nat.le_self_pow (by omega) _
      omega
    have hmul : (2 * (5 * k + 32) + (2 * (5 * k + 32) ^ d_m + 2 ^ d_lex + (10 * k + 68) +
        (5 * k + 34) ^ d_mp)) * B ≤
        ((5 * k + 36) ^ (d_m + d_lex + d_mp + 2) * 8 + 16) * (B + 1) :=
      (Nat.mul_le_mul_right B hK_le).trans
        (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_succ _))
    have hdist_l : (2 * (5 * k + 32) + (2 * (5 * k + 32) ^ d_m + 2 ^ d_lex + (10 * k + 68) +
        (5 * k + 34) ^ d_mp)) * B =
        2 * ((5 * k + 32) * B) + 2 * ((5 * k + 32) ^ d_m * B) + 2 ^ d_lex * B +
          (10 * k + 68) * B + (5 * k + 34) ^ d_mp * B := by ring
    change _ ≤ ((5 * k + 36) ^ (d_m + d_lex + d_mp + 2) * 8 + 16) * (B + 1)
    omega

private def frameStep1Transducer : ZipTransducer Unit where
  q₀ := ()
  step _ x := match x.2 with
    | some b => ((), [true, b])
    | none => ((), [])
  final _ := []
  length_step_le _ x := by rcases x with ⟨_, _ | b⟩ <;> simp
  length_final_le _ := by simp

private theorem frameStep1Transducer_run (l : List Bool) :
    frameStep1Transducer.run () [] l = l.flatMap fun b => [true, b] := by
  induction l with
  | nil => rw [ZipTransducer.run_nil_nil]; rfl
  | cons b l ih =>
    rw [ZipTransducer.run_nil_cons]
    simpa [frameStep1Transducer] using ih

private def frameStep2Transducer : ZipTransducer Bool where
  q₀ := false
  step q x := match q, x.2 with
    | false, some a => (true, [a])
    | true, some b => (false, [b, false])
    | q, none => (q, [])
  final _ := []
  length_step_le q x := by rcases q <;> rcases x with ⟨_, _ | b⟩ <;> simp
  length_final_le _ := by simp

private theorem frameStep2Transducer_run (l : List Bool) :
    frameStep2Transducer.run false [] (l.flatMap fun b => [true, b]) = encList encBool l := by
  induction l with
  | nil => rw [List.flatMap_nil, ZipTransducer.run_nil_nil, encList_nil]; rfl
  | cons b l ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append]
    rw [ZipTransducer.run_nil_cons, ZipTransducer.run_nil_cons]
    change true :: b :: false :: frameStep2Transducer.run false []
      (l.flatMap fun b => [true, b]) = encList encBool (b :: l)
    rw [ih, encList_cons, encBool_apply, frame_cons, frame_nil]
    simp

private theorem computableInO_bitsToListBool :
    ComputableInO (fun l : List Bool => l) encBits (encList encBool)
      (fun l => l.length) (fun l => l.length) := by
  have h1pair := (frameStep1Transducer.computableInDegree (enc₁ := encUnit) (enc₂ := encBits)
    (encOut := encBits) (f := fun p : Unit × List Bool => p.2.flatMap fun b => [true, b])
    (fun p => by
      rw [encBits_apply, encUnit_apply, encBits_apply, frameStep1Transducer_run])).inO_one
  have h2pair := (frameStep2Transducer.computableInDegree (enc₁ := encUnit) (enc₂ := encBits)
    (encOut := encBits)
    (f := fun p : Unit × List Bool => frameStep2Transducer.run false [] p.2)
    (fun p => by rw [encBits_apply, encUnit_apply, encBits_apply]; rfl)).inO_one
  have hwrap1 : ComputableInO (fun l : List Bool => ((), l)) encBits (encPair encUnit encBits)
      (fun l => l.length) (fun l => l.length) :=
    ((ComputableInO.const (encIn := encBits) (encMid := encUnit) ()).prod
      (ComputableInO.id' (encMid := encBits))).mono 2
      (fun _ => by simp only [encBits_apply]; omega)
      (fun _ => by simp only [encBits_apply]; omega)
  have h1 : ComputableInO (fun l : List Bool => l.flatMap fun b => [true, b]) encBits encBits
      (fun l => l.length) (fun l => l.length) :=
    (h1pair.comp hwrap1).mono 4
      (fun _ => by simp [encUnit_apply]; omega)
      (fun _ => by simp [encUnit_apply]; omega)
  have h2 : ComputableInO (fun l : List Bool => frameStep2Transducer.run false [] l)
      encBits encBits (fun l => l.length) (fun l => l.length) :=
    (h2pair.comp ((ComputableInO.const (encIn := encBits) (encMid := encUnit) ()).prod
      (ComputableInO.id' (encMid := encBits)))).mono 4
      (fun _ => by simp [encUnit_apply]; omega)
      (fun _ => by simp [encUnit_apply]; omega)
  exact ((h2.comp h1).of_enc_eq fun l => by
    dsimp only [Function.comp_apply]
    exact (frameStep2Transducer_run l).symm).mono 4
    (fun l => by
      have hl : (l.flatMap fun b => [true, b]).length = 2 * l.length := by
        induction l with | nil => simp | cons _ _ ih => simp; omega
      rw [hl]; omega)
    (fun l => by
      have hl : (l.flatMap fun b => [true, b]).length = 2 * l.length := by
        induction l with | nil => simp | cons _ _ ih => simp; omega
      rw [hl]; omega)

private def localUnframeTransducer : ZipTransducer (Fin 3) where
  q₀ := 0
  step q x := match q.val, x.2 with
    | 0, some _ => (1, [])
    | 1, some b => (2, [b])
    | _, _ => (0, [])
  final _ := []
  length_step_le q x := by
    rcases q with ⟨q, hq⟩
    rcases x with ⟨_, _ | b⟩ <;> interval_cases q <;> simp
  length_final_le _ := by simp

private theorem localUnframeTransducer_run (l : List Bool) :
    localUnframeTransducer.run 0 [] (encList encBool l) = l := by
  induction l with
  | nil => rw [encList_nil, ZipTransducer.run_nil_nil]; rfl
  | cons b l ih =>
    rw [encList_cons, encBool_apply, frame_cons, frame_nil]
    simp only [List.cons_append, List.nil_append]
    rw [ZipTransducer.run_nil_cons, ZipTransducer.run_nil_cons, ZipTransducer.run_nil_cons]
    simpa [localUnframeTransducer] using ih

private theorem computableInO_listBoolId :
    ComputableInO (fun l : List Bool => l) (encList encBool) encBits
      (fun l => (encList encBool l).length) (fun l => (encList encBool l).length) := by
  have hpair := (localUnframeTransducer.computableInDegree (enc₁ := encUnit)
    (enc₂ := encList encBool) (encOut := encBits) (f := fun p : Unit × List Bool => p.2)
    (fun p => by
      rw [encBits_apply, encUnit_apply]
      exact (localUnframeTransducer_run p.2).symm)).inO_one
  have hwrap : ComputableInO (fun l : List Bool => ((), l))
      (encList encBool) (encPair encUnit (encList encBool))
      (fun l => (encList encBool l).length) (fun l => (encList encBool l).length) :=
    ((ComputableInO.const (encIn := encList encBool) (encMid := encUnit) ()).prod
      (ComputableInO.id' (encMid := encList encBool))).mono 2
      (fun _ => by omega) (fun _ => by omega)
  exact (hpair.comp hwrap).mono 4
    (fun l => by simp only [length_encPair, encUnit_apply, List.length_nil]; omega)
    (fun l => by simp only [length_encPair, encUnit_apply, List.length_nil]; omega)

private def maskFilterTransducer : ZipTransducer Unit where
  q₀ := ()
  step _ x := match x with
    | (some u, some true) => ((), [u])
    | _ => ((), [])
  final _ := []
  length_step_le _ x := by
    rcases x with ⟨_ | u, _ | b⟩
    · simp
    · simp
    · simp
    · cases b <;> simp
  length_final_le _ := by simp

private theorem maskFilterTransducer_run_nil_left (v : List Bool) :
    maskFilterTransducer.run () [] v = [] := by
  induction v with
  | nil => rw [ZipTransducer.run_nil_nil]; rfl
  | cons _ _ ih => rw [ZipTransducer.run_nil_cons]; simpa [maskFilterTransducer] using ih

private theorem maskFilterTransducer_run_nil_right (u : List Bool) :
    maskFilterTransducer.run () u [] = [] := by
  induction u with
  | nil => rw [ZipTransducer.run_nil_nil]; rfl
  | cons _ _ ih => rw [ZipTransducer.run_cons_nil]; simpa [maskFilterTransducer] using ih

private theorem maskFilterTransducer_run_replicate_true (w u v : List Bool) :
    maskFilterTransducer.run () (w ++ u) (List.replicate w.length true ++ v) =
      w ++ maskFilterTransducer.run () u v := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.length_cons, List.replicate_succ, List.cons_append]
    rw [ZipTransducer.run_cons_cons]
    simpa [maskFilterTransducer] using ih

private theorem maskFilterTransducer_run_replicate_false (w u v : List Bool) :
    maskFilterTransducer.run () (w ++ u) (List.replicate w.length false ++ v) =
      maskFilterTransducer.run () u v := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.length_cons, List.replicate_succ, List.cons_append]
    rw [ZipTransducer.run_cons_cons]
    simpa [maskFilterTransducer] using ih

private theorem maskFilterTransducer_run_eq {m : ℕ} (keys : List (List Bool))
    (hkeys : ∀ a ∈ keys, a.length = m) (bits : List Bool) :
    maskFilterTransducer.run () (encList encBits keys)
      (bits.flatMap (List.replicate (2 * m + 1))) =
      encList encBits (maskSelectedKeys keys bits) := by
  induction keys generalizing bits with
  | nil =>
    rw [encList_nil, maskFilterTransducer_run_nil_left]
    rfl
  | cons a keys ih =>
    have ha : a.length = m := hkeys a (List.mem_cons_self ..)
    have hrest : ∀ x ∈ keys, x.length = m := fun x hx => hkeys x (List.mem_cons_of_mem _ hx)
    cases bits with
    | nil =>
      simp only [List.flatMap_nil, maskFilterTransducer_run_nil_right, maskSelectedKeys,
        List.zip_nil_right, encList_nil]
    | cons b bits =>
      rw [encList_cons, List.flatMap_cons]
      have hlen : (frame (encBits a)).length = 2 * m + 1 := by
        rw [length_frame, encBits_apply, ha]
      rw [← hlen]
      cases b
      · rw [maskFilterTransducer_run_replicate_false, hlen, ih hrest bits]
        rfl
      · rw [maskFilterTransducer_run_replicate_true, hlen, ih hrest bits, ← encList_cons]
        rfl

private theorem length_maskFilterTransducer_run_le (u v : List Bool) :
    (maskFilterTransducer.run () u v).length ≤ u.length := by
  induction u generalizing v with
  | nil => rw [maskFilterTransducer_run_nil_left]
  | cons a u ih =>
    cases v with
    | nil => rw [maskFilterTransducer_run_nil_right]; exact Nat.zero_le _
    | cons b v =>
      rw [ZipTransducer.run_cons_cons]
      cases b
      · simpa [maskFilterTransducer] using (ih v).trans (Nat.le_succ _)
      · simpa [maskFilterTransducer] using ih v

private theorem computableInO_maskFilterRaw :
    ComputableInO
      (fun q : List (List Bool) × List Bool =>
        maskFilterTransducer.run () (encList encBits q.1) q.2)
      (encPair (encList encBits) encBits) encBits
      (fun q => (encPair (encList encBits) encBits q).length)
      (fun q => (encList encBits q.1).length) := by
  have hraw : ComputableInO (fun q : List Bool × List Bool => maskFilterTransducer.run () q.1 q.2)
      (encPair encBits encBits) encBits
      (fun q => (encPair encBits encBits q).length) (fun q => q.1.length) :=
    ComputableInO.of_bounds maskFilterTransducer.computableInTimeAndSpace_run 3
      (fun q => by simp)
      (fun q => by omega)
      (fun q => by
        rw [encBits_apply]
        have hle := length_maskFilterTransducer_run_le q.1 q.2
        omega)
  exact hraw.of_encIn_eq (fun q : List (List Bool) × List Bool => (encList encBits q.1, q.2))
    (fun q => by simp [encPair_apply])

private theorem maskSelectedKeys_bounds {m : ℕ} (keys : List (List Bool))
    (hkeys : ∀ a ∈ keys, a.length = m) (bits : List Bool) :
    (maskSelectedKeys keys bits).length ≤ keys.length ∧
    ∀ bs ∈ maskSelectedKeys keys bits, bs.length = m := by
  have hsub : ∀ (l1 : List (List Bool)) (l2 : List Bool),
      (maskSelectedKeys l1 l2).length ≤ l1.length ∧
      ∀ bs ∈ maskSelectedKeys l1 l2, bs ∈ l1 := by
    intro l1 l2
    induction l1 generalizing l2 with
    | nil => simp [maskSelectedKeys]
    | cons a l1 ih =>
      cases l2 with
      | nil => simp [maskSelectedKeys]
      | cons b l2 =>
        simp only [maskSelectedKeys, List.zip_cons_cons, List.flatMap_cons, List.length_cons] at *
        obtain ⟨hl, hm⟩ := ih l2
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
          exact ⟨by omega, fun bs hbs => List.mem_cons_of_mem a (hm bs hbs)⟩
        · simp only [↓reduceIte, List.cons_append, List.nil_append, List.length_cons]
          refine ⟨by omega, fun bs hbs => ?_⟩
          rcases List.mem_cons.mp hbs with rfl | hbs
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem a (hm bs hbs)
  obtain ⟨hl, hm⟩ := hsub keys bits
  exact ⟨hl, fun bs hbs => hkeys bs (hm bs hbs)⟩

private theorem computableInO_queryFromHitBits (k : ℕ) :
    ∃ d_2, ComputableInO
      (fun p : ForcingQueryInput k × List Bool => queryFromHitBits k p.1 p.2)
      (encPair (encForcingQueryInput k) encBits) encBool
      (fun p => (2 ^ (p.1.G.n - p.1.A.card) + p.2.length + 1) * (p.1.G.n + 1) ^ d_2)
      (fun p => (2 ^ (p.1.G.n - p.1.A.card) + p.2.length + 1) * (p.1.G.n + 1) ^ d_2) := by
  obtain ⟨d_m, _, hm_deg⟩ := (computableInPolyTime_queryComplLen k).exists_degree
  obtain ⟨d_lex, hlex⟩ := computableInO_lexBounded
  obtain ⟨d_qf, hqf⟩ := computableInO_queryForcingFromHits k
  have hm_p := hm_deg.inO.comp (ComputableInO.fst (encForcingQueryInput k) encBits)
  have hlex_p := hlex.comp (hm_p.prod hm_p)
  have hm2 : ComputableInPolyTime (fun x : ForcingQueryInput k => 2 * queryComplLen k x + 1)
      (encForcingQueryInput k) encUnary :=
    (unary_add.comp ((unary_add.comp ((computableInPolyTime_queryComplLen k).prod
      (computableInPolyTime_queryComplLen k))).prod (const 1))).of_enc_eq fun _ =>
        congrArg encUnary (by dsimp only [Function.comp_apply]; ring)
  obtain ⟨d_m2, _, hm2_deg⟩ := hm2.exists_degree
  have hrep : ComputableInPolyTime (fun q : ℕ × Bool => List.replicate q.1 q.2)
      (encPair encUnary encBool) (encList encBool) :=
    ComputableInPolyTime.replicate (fst _ _) (snd _ _)
  obtain ⟨d_rep, hflat⟩ := computableInO_streamFlatMap hrep
  have hbits_p := computableInO_bitsToListBool.comp
    (ComputableInO.snd (encForcingQueryInput k) encBits)
  have hpad := computableInO_listBoolId.comp (hflat.comp
    ((hm2_deg.inO.comp (ComputableInO.fst (encForcingQueryInput k) encBits)).prod hbits_p))
  have hmask_raw := computableInO_maskFilterRaw.comp (hlex_p.prod hpad)
  have hmask : ComputableInO
      (fun p : ForcingQueryInput k × List Bool =>
        maskSelectedKeys (lexBounded (queryComplLen k p.1) (queryComplLen k p.1)) p.2)
      (encPair (encForcingQueryInput k) encBits) (encList encBits) _ _ :=
    hmask_raw.of_enc_eq fun p => by
      dsimp only [Function.comp_apply, encBits_apply]
      exact (maskFilterTransducer_run_eq (lexBounded (queryComplLen k p.1) (queryComplLen k p.1))
        (fun a ha => (mem_lexBounded_iff.mp ha).1) p.2).symm
  have hfinal := (hqf.comp
    ((ComputableInO.fst (encForcingQueryInput k) encBits).prod hmask)).of_enc_eq fun _ => rfl
  let d := max (max (2 * d_m + 2) (2 * d_m2 + 2)) (max (d_lex + 4) (max (d_rep + 4) (d_qf + 2)))
  let K := (5 * k + 36) ^ (d_m + d_m2 + d_lex + d_rep + d_qf + 2) * 32 + 64
  have hK_le : 6 * (10 * k + 66) + 2 * (5 * k + 32) ^ d_m + 2 ^ d_lex + (5 * k + 32) ^ d_m2 +
      3 ^ d_rep + 2 * 2 ^ d_qf + (10 * k + 67) + 27 ≤ K := by
    have hP : (5 * k + 36) ^ 2 ≤ (5 * k + 36) ^ (d_m + d_m2 + d_lex + d_rep + d_qf + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hLin : 70 * k + 490 ≤ 16 * (5 * k + 36) ^ 2 := by nlinarith only []
    have hC1 : (5 * k + 32) ^ d_m ≤ (5 * k + 36) ^ (d_m + d_m2 + d_lex + d_rep + d_qf + 2) :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hC2 : (5 * k + 32) ^ d_m2 ≤ (5 * k + 36) ^ (d_m + d_m2 + d_lex + d_rep + d_qf + 2) :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hC3 : 2 ^ d_lex ≤ (5 * k + 36) ^ (d_m + d_m2 + d_lex + d_rep + d_qf + 2) :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hC4 : 3 ^ d_rep ≤ (5 * k + 36) ^ (d_m + d_m2 + d_lex + d_rep + d_qf + 2) :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hC5 : 2 ^ d_qf ≤ (5 * k + 36) ^ (d_m + d_m2 + d_lex + d_rep + d_qf + 2) :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    dsimp only [K]; omega
  have hper : ∀ p : ForcingQueryInput k × List Bool,
      let m := queryComplLen k p.1
      let B := (2 ^ (p.1.G.n - p.1.A.card) + p.2.length + 1) * (p.1.G.n + 1) ^ d
      let padded := p.2.flatMap fun b => List.replicate (2 * m + 1) b
      let hits := maskSelectedKeys (lexBounded m m) p.2
      (encPair (encForcingQueryInput k) encBits p).length ≤ (10 * k + 66) * B ∧
      (encForcingQueryInput k p.1).length ≤ (5 * k + 32) * B ∧
      p.2.length ≤ B ∧
      ((encForcingQueryInput k p.1).length + 1) ^ d_m ≤ (5 * k + 32) ^ d_m * B ∧
      ((encForcingQueryInput k p.1).length + 1) ^ d_m2 ≤ (5 * k + 32) ^ d_m2 * B ∧
      (∑ i ∈ Finset.range (m + 1), m.choose i) * (m + m + 1) ^ d_lex ≤ 2 ^ d_lex * B ∧
      (encList encBits (lexBounded m m)).length ≤ 2 * B ∧
      (encPair encUnary (encList encBool) (2 * m + 1, p.2)).length ≤ 10 * B ∧
      (p.2.length + 1) * ((encUnary (2 * m + 1)).length +
        listMax (fun b : Bool => (encBool b).length) p.2 + 1) ^ d_rep ≤ 3 ^ d_rep * B ∧
      (encList encBool padded).length ≤ 6 * B ∧
      padded.length ≤ 2 * B ∧
      (encPair (encList encBits) encBits (lexBounded m m, padded)).length ≤ 7 * B ∧
      (encList encBits hits).length ≤ 2 * B ∧
      (encPair (encForcingQueryInput k) (encList encBits) (p.1, hits)).length ≤ (10 * k + 67) * B ∧
      (2 ^ (p.1.G.n - p.1.A.card) + hits.length + 1) *
        (p.1.G.n + listMax List.length hits + 1) ^ d_qf ≤ 2 * 2 ^ d_qf * B ∧
      1 ≤ B := by
    intro p
    set m := queryComplLen k p.1
    have hm_eq : m = p.1.G.n - p.1.A.card := queryComplLen_eq p.1
    have hm_le : m ≤ p.1.G.n := by omega
    have hn1 : 1 ≤ p.1.G.n + 1 := Nat.succ_pos _
    have h2m : 1 ≤ 2 ^ (p.1.G.n - p.1.A.card) := Nat.one_le_two_pow
    let S := 2 ^ (p.1.G.n - p.1.A.card) + p.2.length + 1
    let B := S * (p.1.G.n + 1) ^ d
    have h1S : 1 ≤ S := by dsimp only [S]; omega
    have h1B : 1 ≤ B := Nat.mul_pos h1S (Nat.one_le_pow _ _ hn1)
    have hLx := length_encForcingQueryInput_poly k p.1
    have hx_bd : (encForcingQueryInput k p.1).length ≤ (5 * k + 32) * B :=
      (Nat.le_succ _).trans (hLx.trans (Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_right hn1 (by dsimp only [d]; omega)).trans
          (Nat.le_mul_of_pos_left _ h1S))))
    have hp2_bd : p.2.length ≤ B :=
      (by dsimp only [S]; omega : p.2.length ≤ S).trans
        (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hn1))
    have hp_enc : (encPair (encForcingQueryInput k) encBits p).length ≤ (10 * k + 66) * B := by
      rw [length_encPair, encBits_apply]
      have hdist : (10 * k + 66) * B = 2 * ((5 * k + 32) * B) + 2 * B := by ring
      omega
    have hm_bd : ((encForcingQueryInput k p.1).length + 1) ^ d_m ≤ (5 * k + 32) ^ d_m * B := by
      have hp1 : ((encForcingQueryInput k p.1).length + 1) ^ d_m ≤
          (5 * k + 32) ^ d_m * (p.1.G.n + 1) ^ (2 * d_m) := by
        calc _ ≤ ((5 * k + 32) * (p.1.G.n + 1) ^ 2) ^ d_m := Nat.pow_le_pow_left hLx d_m
          _ = (5 * k + 32) ^ d_m * (p.1.G.n + 1) ^ (2 * d_m) := by rw [Nat.mul_pow, ← pow_mul]
      exact hp1.trans (Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_right hn1 (by dsimp only [d]; omega)).trans
          (Nat.le_mul_of_pos_left _ h1S)))
    have hm2_bd : ((encForcingQueryInput k p.1).length + 1) ^ d_m2 ≤ (5 * k + 32) ^ d_m2 * B := by
      have hp1 : ((encForcingQueryInput k p.1).length + 1) ^ d_m2 ≤
          (5 * k + 32) ^ d_m2 * (p.1.G.n + 1) ^ (2 * d_m2) := by
        calc _ ≤ ((5 * k + 32) * (p.1.G.n + 1) ^ 2) ^ d_m2 := Nat.pow_le_pow_left hLx d_m2
          _ = (5 * k + 32) ^ d_m2 * (p.1.G.n + 1) ^ (2 * d_m2) := by rw [Nat.mul_pow, ← pow_mul]
      exact hp1.trans (Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_right hn1 (by dsimp only [d]; omega)).trans
          (Nat.le_mul_of_pos_left _ h1S)))
    have hsum : ∑ i ∈ Finset.range (m + 1), m.choose i = 2 ^ (p.1.G.n - p.1.A.card) := by
      rw [Nat.sum_range_choose m, hm_eq]
    have hlex_len : (lexBounded m m).length = 2 ^ (p.1.G.n - p.1.A.card) := by
      rw [length_lexBounded, hsum]
    have hlex_bd : (∑ i ∈ Finset.range (m + 1), m.choose i) * (m + m + 1) ^ d_lex ≤
        2 ^ d_lex * B := by
      rw [hsum]
      have hp : (m + m + 1) ^ d_lex ≤ 2 ^ d_lex * (p.1.G.n + 1) ^ d := by
        calc (m + m + 1) ^ d_lex ≤ (2 * (p.1.G.n + 1)) ^ d_lex :=
              Nat.pow_le_pow_left (by omega) d_lex
          _ = 2 ^ d_lex * (p.1.G.n + 1) ^ d_lex := Nat.mul_pow _ _ _
          _ ≤ 2 ^ d_lex * (p.1.G.n + 1) ^ d :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (by dsimp only [d]; omega))
      calc 2 ^ (p.1.G.n - p.1.A.card) * (m + m + 1) ^ d_lex
          ≤ S * (2 ^ d_lex * (p.1.G.n + 1) ^ d) := Nat.mul_le_mul (by dsimp only [S]; omega) hp
        _ = 2 ^ d_lex * B := by dsimp only [B]; ring
    have hlex_enc : (encList encBits (lexBounded m m)).length ≤ 2 * B := by
      have h1 := length_encList_le encBits (lexBounded m m) (b := m) fun bs hbs => by
        rw [encBits_apply, (mem_lexBounded_iff.mp hbs).1]
      have h2 : 2 * m + 1 ≤ 2 * (p.1.G.n + 1) ^ d := by
        have : p.1.G.n + 1 ≤ (p.1.G.n + 1) ^ d := Nat.le_self_pow (by dsimp only [d]; omega) _
        omega
      calc _ ≤ (lexBounded m m).length * (2 * m + 1) := h1
        _ ≤ S * (2 * (p.1.G.n + 1) ^ d) := by
          rw [hlex_len]; exact Nat.mul_le_mul (by dsimp only [S]; omega) h2
        _ = 2 * B := by dsimp only [B]; ring
    have henc_u2 : (encUnary (2 * m + 1)).length ≤ 2 * p.1.G.n + 1 := by
      rw [encUnary_apply, List.length_replicate]; omega
    have henc_l2 : (encList encBool p.2).length ≤ 3 * p.2.length := by
      have h1 := length_encList_le encBool p.2 (b := 1) fun b _ => by rw [encBool_apply]; simp
      omega
    have hlmax_b : listMax (fun b : Bool => (encBool b).length) p.2 ≤ 1 :=
      listMax_le fun b _ => by rw [encBool_apply]; simp
    have hpad_pair : (encPair encUnary (encList encBool) (2 * m + 1, p.2)).length ≤ 10 * B := by
      rw [length_encPair]; dsimp only
      have henc_u2_bd : (encUnary (2 * m + 1)).length ≤ 2 * B := by
        have : p.1.G.n + 1 ≤ B := (Nat.le_self_pow (by dsimp only [d]; omega) _).trans
          (Nat.le_mul_of_pos_left _ h1S)
        omega
      omega
    have hflat_bd : (p.2.length + 1) *
        ((encUnary (2 * m + 1)).length + listMax (fun b : Bool => (encBool b).length) p.2 + 1) ^
          d_rep ≤ 3 ^ d_rep * B := by
      have harg : (encUnary (2 * m + 1)).length +
          listMax (fun b : Bool => (encBool b).length) p.2 + 1 ≤ 3 * (p.1.G.n + 1) := by omega
      have hp : ((encUnary (2 * m + 1)).length +
            listMax (fun b : Bool => (encBool b).length) p.2 + 1) ^ d_rep ≤
          3 ^ d_rep * (p.1.G.n + 1) ^ d := by
        calc _ ≤ (3 * (p.1.G.n + 1)) ^ d_rep := Nat.pow_le_pow_left harg d_rep
          _ = 3 ^ d_rep * (p.1.G.n + 1) ^ d_rep := Nat.mul_pow _ _ _
          _ ≤ 3 ^ d_rep * (p.1.G.n + 1) ^ d :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (by dsimp only [d]; omega))
      calc _ ≤ S * (3 ^ d_rep * (p.1.G.n + 1) ^ d) :=
            Nat.mul_le_mul (by dsimp only [S]; omega) hp
        _ = 3 ^ d_rep * B := by dsimp only [B]; ring
    let padded := p.2.flatMap fun b => List.replicate (2 * m + 1) b
    have hpad_len : padded.length = (2 * m + 1) * p.2.length := by
      dsimp only [padded]
      induction p.2 with
      | nil => simp
      | cons _ _ ih => simp [List.flatMap_cons, ih]; ring
    have hpad_enc : (encList encBool padded).length ≤ 6 * B := by
      have h1 := length_encList_le encBool padded (b := 1) fun b _ => by rw [encBool_apply]; simp
      have h2 : 3 * (2 * m + 1) ≤ 6 * (p.1.G.n + 1) ^ d := by
        have : p.1.G.n + 1 ≤ (p.1.G.n + 1) ^ d := Nat.le_self_pow (by dsimp only [d]; omega) _
        omega
      calc _ ≤ padded.length * 3 := by simpa using h1
        _ = p.2.length * (3 * (2 * m + 1)) := by rw [hpad_len]; ring
        _ ≤ S * (6 * (p.1.G.n + 1) ^ d) := Nat.mul_le_mul (by dsimp only [S]; omega) h2
        _ = 6 * B := by dsimp only [B]; ring
    have hpad_raw : padded.length ≤ 2 * B := by
      have h2 : 2 * m + 1 ≤ 2 * (p.1.G.n + 1) ^ d := by
        have : p.1.G.n + 1 ≤ (p.1.G.n + 1) ^ d := Nat.le_self_pow (by dsimp only [d]; omega) _
        omega
      calc _ = p.2.length * (2 * m + 1) := by rw [hpad_len]; ring
        _ ≤ S * (2 * (p.1.G.n + 1) ^ d) := Nat.mul_le_mul (by dsimp only [S]; omega) h2
        _ = 2 * B := by dsimp only [B]; ring
    have hmask_pair : (encPair (encList encBits) encBits (lexBounded m m, padded)).length ≤
        7 * B := by
      rw [length_encPair]; dsimp only; rw [encBits_apply]
      omega
    let hits := maskSelectedKeys (lexBounded m m) p.2
    obtain ⟨hhits_len, hhits_w⟩ := maskSelectedKeys_bounds (lexBounded m m)
      (fun a ha => (mem_lexBounded_iff.mp ha).1) p.2
    have hhits_len' : hits.length ≤ 2 ^ (p.1.G.n - p.1.A.card) := hhits_len.trans hlex_len.le
    have hhits_enc : (encList encBits hits).length ≤ 2 * B := by
      have h1 := length_encList_le encBits hits (b := m) fun bs hbs => by
        rw [encBits_apply, hhits_w bs hbs]
      have h2 : 2 * m + 1 ≤ 2 * (p.1.G.n + 1) ^ d := by
        have : p.1.G.n + 1 ≤ (p.1.G.n + 1) ^ d := Nat.le_self_pow (by dsimp only [d]; omega) _
        omega
      calc _ ≤ hits.length * (2 * m + 1) := h1
        _ ≤ S * (2 * (p.1.G.n + 1) ^ d) :=
          Nat.mul_le_mul (by dsimp only [S]; omega) h2
        _ = 2 * B := by dsimp only [B]; ring
    have hqf_pair : (encPair (encForcingQueryInput k) (encList encBits) (p.1, hits)).length ≤
        (10 * k + 67) * B := by
      rw [length_encPair]; dsimp only
      have hdist : (10 * k + 67) * B = 2 * ((5 * k + 32) * B) + 3 * B := by ring
      omega
    have hqf_bd : (2 ^ (p.1.G.n - p.1.A.card) + hits.length + 1) *
        (p.1.G.n + listMax List.length hits + 1) ^ d_qf ≤ 2 * 2 ^ d_qf * B := by
      have hS_bd : 2 ^ (p.1.G.n - p.1.A.card) + hits.length + 1 ≤ 2 * S := by
        dsimp only [S]; omega
      have hlm_h : listMax List.length hits ≤ p.1.G.n :=
        listMax_le fun bs hbs => (hhits_w bs hbs).le.trans hm_le
      have hp : (p.1.G.n + listMax List.length hits + 1) ^ d_qf ≤
          2 ^ d_qf * (p.1.G.n + 1) ^ d := by
        calc _ ≤ (2 * (p.1.G.n + 1)) ^ d_qf := Nat.pow_le_pow_left (by omega) d_qf
          _ = 2 ^ d_qf * (p.1.G.n + 1) ^ d_qf := Nat.mul_pow _ _ _
          _ ≤ 2 ^ d_qf * (p.1.G.n + 1) ^ d :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (by dsimp only [d]; omega))
      calc _ ≤ (2 * S) * (2 ^ d_qf * (p.1.G.n + 1) ^ d) := Nat.mul_le_mul hS_bd hp
        _ = 2 * 2 ^ d_qf * B := by dsimp only [B]; ring
    exact ⟨hp_enc, hx_bd, hp2_bd, hm_bd, hm2_bd, hlex_bd, hlex_enc, hpad_pair, hflat_bd,
      hpad_enc, hpad_raw, hmask_pair, hhits_enc, hqf_pair, hqf_bd, h1B⟩
  refine ⟨d, hfinal.mono K (fun p => ?_) (fun p => ?_)⟩
  all_goals
    dsimp only [Function.comp_apply]
    obtain ⟨hp_enc, hx_bd, hp2_bd, hm_bd, hm2_bd, hlex_bd, hlex_enc, hpad_pair, hflat_bd,
      hpad_enc, hpad_raw, hmask_pair, hhits_enc, hqf_pair, hqf_bd, h1B⟩ := hper p
    set B := (2 ^ (p.1.G.n - p.1.A.card) + p.2.length + 1) * (p.1.G.n + 1) ^ d
    have hmul : (6 * (10 * k + 66) + 2 * (5 * k + 32) ^ d_m + 2 ^ d_lex + (5 * k + 32) ^ d_m2 +
        3 ^ d_rep + 2 * 2 ^ d_qf + (10 * k + 67) + 27) * B ≤ K * (B + 1) :=
      (Nat.mul_le_mul_right B hK_le).trans (Nat.mul_le_mul_left K (Nat.le_succ B))
    have hdist_rhs : (6 * (10 * k + 66) + 2 * (5 * k + 32) ^ d_m + 2 ^ d_lex +
        (5 * k + 32) ^ d_m2 + 3 ^ d_rep + 2 * 2 ^ d_qf + (10 * k + 67) + 27) * B =
        6 * ((10 * k + 66) * B) + 2 * ((5 * k + 32) ^ d_m * B) + 2 ^ d_lex * B +
        (5 * k + 32) ^ d_m2 * B + 3 ^ d_rep * B + 2 * 2 ^ d_qf * B +
        (10 * k + 67) * B + 27 * B := by ring
    change _ ≤ K * (B + 1)
    omega

/-! ### Exact oracle-stream equivalence and uniform oracle TM compilation -/

private theorem maskSelectedKeys_map_eq (l : List (List Bool)) (f : List Bool → Bool) :
    maskSelectedKeys l (l.map f) = l.flatMap fun bs => if f bs then [bs] else [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [maskSelectedKeys, List.map_cons, List.zip_cons_cons, List.flatMap_cons]
    exact congrArg ((if f a then [a] else []) ++ ·) ih

private theorem queryFromHitBits_oracleBits_eq_preprocess {k num den : ℕ}
    (x : ForcingQueryInput k) :
    let H := preprocessForcing k num den ⟨x.G, x.p⟩
    queryFromHitBits k x (oracleBits k H x) = queryForcing k H x := by
  intro H
  dsimp only [queryFromHitBits]
  let m := queryComplLen k x
  let hits := maskSelectedKeys (lexBounded m m) (oracleBits k H x)
  have hmem : ∀ bs, bs ∈ hits ↔
      bs ∈ lexBounded m m ∧ (paletteBits k x.R, embedMask x.G.n (bitsOfFinset x.A) bs) ∈ H := by
    intro bs
    have heq : hits = (lexBounded m m).flatMap fun w =>
        if decide ((paletteBits k x.R, embedMask x.G.n (bitsOfFinset x.A) w) ∈ H) then [w]
        else [] := maskSelectedKeys_map_eq _ _
    rw [heq, List.mem_flatMap]
    constructor
    · rintro ⟨w, hw, hbw⟩
      split_ifs at hbw with hc
      · rw [List.mem_singleton.mp hbw]
        exact ⟨hw, decide_eq_true_eq.mp hc⟩
      · exact absurd hbw List.not_mem_nil
    · rintro ⟨hw, hc⟩
      refine ⟨bs, hw, ?_⟩
      simp [hc]
  by_cases hdom : x.p.paletteCount x.R ≤ (num * x.G.n) / den ∨ x.R.card ≤ 2
  · apply Bool.eq_iff_iff.mpr
    rw [queryForcing_correct x hdom]
    apply queryForcingFromHits_correct
    rcases hdom with hcnt | hle2
    · right; intro bs hbs
      rw [hmem bs]
      constructor
      · rintro ⟨_, he⟩
        exact ((mem_preprocessForcing_iff ⟨x.G, x.p⟩ x.R _).mp he).2.2
      · intro hreal
        refine ⟨mem_lexBounded_iff.mpr ⟨hbs, ?_⟩, ?_⟩
        · rw [bitWeight_eq_card_setOfBits hbs]
          exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
        · exact (mem_preprocessForcing_iff ⟨x.G, x.p⟩ x.R _).mpr
            ⟨hcnt, length_embedMask _ _ _, hreal⟩
    · exact Or.inl hle2
  · push Not at hdom
    have hhits_nil : hits = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro bs hbs
      have hcnt := ((mem_preprocessForcing_iff ⟨x.G, x.p⟩ x.R _).mp (hmem bs |>.mp hbs).2).1
      dsimp only at hcnt
      omega
    have hlook_nil : lookupForcingHits k H x = [] := by
      rw [lookupForcingHits_eq, List.eq_nil_iff_forall_not_mem]
      intro bs hbs
      rw [List.mem_flatMap] at hbs
      rcases hbs with ⟨⟨Rbits, T⟩, hmem_H, hb⟩
      split_ifs at hb with hc
      · have hReq : Rbits = paletteBits k x.R :=
          beq_iff_eq.mp (Bool.and_eq_true_iff.mp hc).1
        rw [hReq] at hmem_H
        have hcnt := ((mem_preprocessForcing_iff ⟨x.G, x.p⟩ x.R T).mp hmem_H).1
        dsimp only at hcnt
        omega
      · exact absurd hb List.not_mem_nil
    obtain ⟨hact_len, _, _⟩ := active_colors_spec x.R
    have hgt :
        ¬ ((List.range k).filter fun c => (paletteBits k x.R).getD c false).length ≤ 2 := by
      omega
    change queryForcingFromHits k x hits = queryForcing k H x
    rw [hhits_nil, queryForcing_eq]
    simp only [decide_eq_false hgt, Bool.false_eq_true, ↓reduceIte, hlook_nil]

/-- Streaming `queryKeysComp` against `forcingTableOracle H` yields `oracleBits` and charges
one oracle query per key. -/
theorem runWith_forcingTableOracle_queryKeysComp {k : ℕ} {H : ForcingTable}
    (hH : ∀ e ∈ H, e.1.length = k) (x : ForcingQueryInput k) :
    ∀ (ls : List (List Bool)) (c : ℕ),
      ProbOracleComp.runWith (forcingTableOracle H)
        (OraclePairFilterCore.queryKeysComp (ls.map (forcingOracleKey k x))) c =
        PMF.pure
          (ls.map fun bs =>
            decide ((paletteBits k x.R, embedMask x.G.n (bitsOfFinset x.A) bs) ∈ H),
           c + ls.length) := by
  intro ls
  induction ls with
  | nil =>
    intro c
    rw [List.map_nil, OraclePairFilterCore.queryKeysComp_nil, ProbOracleComp.runWith_pure]
    simp
  | cons bs rest ih =>
    intro c
    rw [List.map_cons, OraclePairFilterCore.queryKeysComp_cons]
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, forcingTableOracle_key_eq hH x bs c, PMF.pure_bind,
      List.head?_cons, Option.getD_some, ih (c + 1), List.map_cons, List.length_cons]
    congr 2; omega

private theorem mem_support_queryKeysComp_length {OracleState : Type}
    (oracle : Unit × List Bool → StateT OracleState PMF (List Bool))
    (keys : List (List Bool)) :
    ∀ (s : OracleState) {bits : List Bool} {s' : OracleState},
      (bits, s') ∈ (ProbOracleComp.runWith oracle
        (OraclePairFilterCore.queryKeysComp keys) s).support →
        bits.length = keys.length := by
  induction keys with
  | nil =>
    intro s bits s' hmem
    rw [OraclePairFilterCore.queryKeysComp_nil, ProbOracleComp.runWith_pure] at hmem
    simp only [PMF.mem_support_iff, PMF.pure_apply, ne_eq, ite_eq_right_iff, one_ne_zero,
      imp_false, not_not, Prod.mk.injEq] at hmem
    rw [hmem.1]; rfl
  | cons key keys ih =>
    intro s bits s' hmem
    rw [OraclePairFilterCore.queryKeysComp_cons, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, PMF.mem_support_bind_iff] at hmem
    rcases hmem with ⟨⟨ans, s1⟩, _, hmem2⟩
    rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hmem2
    rcases hmem2 with ⟨⟨tail, s2⟩, htail, hmem3⟩
    rw [ProbOracleComp.runWith_pure, PMF.mem_support_iff, PMF.pure_apply] at hmem3
    simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not, Prod.mk.injEq] at hmem3
    obtain ⟨rfl, _⟩ := hmem3
    simp [ih s1 htail]

/-- Exact joint output and query-count behavior of `queryOracleProg` against `forcingTableOracle H`:
makes `0` oracle calls when `|R| ≤ 2` and `2 ^ (n - |A|)` calls when `|R| > 2`. -/
theorem queryOracleProg_runWith_forcingTable {k : ℕ} {H : ForcingTable}
    (hH : ∀ e ∈ H, e.1.length = k) (x : ForcingQueryInput k) (c : ℕ) :
    ProbOracleComp.runWith (forcingTableOracle H) (queryOracleProg k x) c =
      PMF.pure
        (encBool (if x.R.card ≤ 2 then queryForcingFromHits k x []
          else queryFromHitBits k x (oracleBits k H x)),
         c + (if x.R.card ≤ 2 then 0 else 2 ^ (x.G.n - x.A.card))) := by
  dsimp only [queryOracleProg]
  by_cases hle2 : x.R.card ≤ 2
  · simp [hle2, ProbOracleComp.runWith_pure]
  · simp only [hle2, ↓reduceIte, ProbOracleComp.runWith_map,
      runWith_forcingTableOracle_queryKeysComp hH x, PMF.pure_map, Prod.map_apply, id_eq,
      length_lexBounded, Nat.sum_range_choose, queryComplLen_eq]
    dsimp only [oracleBits]
    rw [queryComplLen_eq]

/-- **Fixed finite-control oracle TM for `lem:forcing`**: for each `k : ℕ`, there exist constants
`C_q, d_q : ℕ` and a single finite-control oracle `MultiTapePTM` solving every query `x` tidily
within budget `C_q * ((2 ^ (n - |A|) + 1) * (n + 1) ^ d_q)` (with `0` `|H|` or `|enc H|` overhead),
making `0` oracle calls when `|R| ≤ 2` and `2 ^ (n - |A|)` membership queries otherwise. -/
theorem exists_queryOracleMachine (k : ℕ) :
    ∃ (m_q : ℕ) (State_q : Type) (_ : Finite State_q)
      (M : MultiTapePTM m_q Bool State_q Unit) (C_q d_q : ℕ),
      (∀ x : ForcingQueryInput k,
        Turing.MultiTapePTM.ComputesTidily M (encForcingQueryInput k x)
          (C_q * ((2 ^ (x.G.n - x.A.card) + 1) * (x.G.n + 1) ^ d_q))
          (queryOracleProg k x)) ∧
      (∀ (H : ForcingTable), (∀ e ∈ H, e.1.length = k) →
        ∀ (x : ForcingQueryInput k) (c : ℕ),
          let budget := C_q * ((2 ^ (x.G.n - x.A.card) + 1) * (x.G.n + 1) ^ d_q)
          ProbOracleComp.runWith (forcingTableOracle H)
            (M.runOracle budget (encForcingQueryInput k x)) c =
            PMF.pure
              (encBool (if x.R.card ≤ 2 then queryForcingFromHits k x []
                else queryFromHitBits k x (oracleBits k H x)),
               c + (if x.R.card ≤ 2 then 0 else 2 ^ (x.G.n - x.A.card)))) := by
  obtain ⟨d_c, _, hc_deg⟩ := (computableInPolyTime_isLe2Word k).exists_degree
  obtain ⟨c_c, ⟨k_c, S_c, _, tm_c, htm_c⟩, _⟩ := Internal.NormalForm.inO hc_deg.inO
  obtain ⟨d_0, hq0⟩ := computableInO_queryLe2 k
  obtain ⟨c_0, ⟨k_0, S_0, _, tm_0, htm_0⟩, _⟩ := Internal.NormalForm.inO hq0
  obtain ⟨d_1, hq1⟩ := computableInO_queryPairKeys k
  obtain ⟨c_1, ⟨k_1, S_1, _, tm_1, htm_1⟩, hl_1⟩ := Internal.NormalForm.inO hq1
  obtain ⟨d_2, hq2⟩ := computableInO_queryFromHitBits k
  obtain ⟨c_2, ⟨k_2, S_2, _, tm_2, htm_2⟩, _⟩ := Internal.NormalForm.inO hq2
  let tm12 := oraclePairFilterPTM.tidyComp
    (ofDeterministic tm_1 : MultiTapePTM k_1 Bool S_1 Unit) true
  let tm_branch := (ofDeterministic tm_2 : MultiTapePTM k_2 Bool S_2 Unit).tidyComp tm12 true
  let M := itePTM (ofDeterministic tm_c : MultiTapePTM k_c Bool S_c Unit)
    (ofDeterministic tm_0 : MultiTapePTM k_0 Bool S_0 Unit) tm_branch
  let d_q := max (2 * d_c + 2) (max d_0 (max d_1 (max d_2 2)))
  let C_q := c_c * ((5 * k + 32) ^ d_c + 1) + c_0 * 2 + 14 * c_1 + 3 * c_2 + 40 * k + 301
  have htidy : ∀ x : ForcingQueryInput k,
      Turing.MultiTapePTM.ComputesTidily M (encForcingQueryInput k x)
        (C_q * ((2 ^ (x.G.n - x.A.card) + 1) * (x.G.n + 1) ^ d_q))
        (queryOracleProg k x) := by
    intro x
    let m := queryComplLen k x
    let keys := (lexBounded m m).map (forcingOracleKey k x)
    have hkeys_len : keys.length = 2 ^ (x.G.n - x.A.card) := by
      dsimp only [keys, m]
      rw [List.length_map, length_lexBounded, Nat.sum_range_choose, queryComplLen_eq]
    let B := (2 ^ (x.G.n - x.A.card) + 1) * (x.G.n + 1) ^ d_q
    have hn1 : 1 ≤ x.G.n + 1 := Nat.succ_pos _
    have h2p : 1 ≤ 2 ^ (x.G.n - x.A.card) := Nat.one_le_two_pow
    have h1B : 1 ≤ B := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ hn1)
    have hLx := length_encForcingQueryInput_poly k x
    have hc : (ofDeterministic tm_c : MultiTapePTM k_c Bool S_c Unit).ComputesTidily
        (encForcingQueryInput k x) (c_c * (((encForcingQueryInput k x).length + 1) ^ d_c + 1))
        (pure (isLe2Word k x)) :=
      Turing.MultiTapePTM.ComputesTidily.of_deterministic (htm_c x)
    have h0 : (ofDeterministic tm_0 : MultiTapePTM k_0 Bool S_0 Unit).ComputesTidily
        (encForcingQueryInput k x)
        (c_0 * ((2 ^ (x.G.n - x.A.card) + 1) * (x.G.n + 1) ^ d_0 + 1))
        (pure (encBool (queryForcingFromHits k x []))) :=
      Turing.MultiTapePTM.ComputesTidily.of_deterministic (htm_0 x)
    let t₁ := c_1 * ((2 ^ (x.G.n - x.A.card) + 1) * (x.G.n + 1) ^ d_1 + 1)
    let t₂_f := 2 * t₁ + 2 * 2 ^ (x.G.n - x.A.card) + 3
    have h1_det : (ofDeterministic tm_1 : MultiTapePTM k_1 Bool S_1 Unit).ComputesTidily
        (encForcingQueryInput k x) t₁
        (encPair (encForcingQueryInput k) (encList encBits) <$> pure (queryPairKeys k x)) :=
      (Turing.MultiTapePTM.ComputesTidily.of_deterministic (htm_1 x)).congr
        fun _ oracle s => by
          simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure, PMF.pure_map]
          rfl
    have h12 : tm12.ComputesTidily (encForcingQueryInput k x) (t₁ + t₂_f + 4 * t₁ + 9)
        (encPair (encForcingQueryInput k) encBits <$>
          ((x, ·) <$> OraclePairFilterCore.queryKeysComp keys)) := by
      have hraw := Turing.MultiTapePTM.ComputesTidily.comp_encoded_of_le
        (encPair (encForcingQueryInput k) (encList encBits)) true h1_det
        (prog₂ := fun p => encPair (encForcingQueryInput k) encBits <$>
          ((p.1, ·) <$> OraclePairFilterCore.queryKeysComp p.2))
        (t₂ := t₂_f) (l := t₁)
        (fun OracleState oracle s a s' hsupp => by
          simp only [ProbOracleComp.runWith_pure, PMF.mem_support_iff, PMF.pure_apply,
            ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not, Prod.mk.injEq] at hsupp
          obtain ⟨rfl, _⟩ := hsupp
          exact hl_1 x)
        (fun a OracleState oracle s s' hsupp => by
          simp only [ProbOracleComp.runWith_pure, PMF.mem_support_iff, PMF.pure_apply,
            ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not, Prod.mk.injEq] at hsupp
          obtain ⟨ha_eq, _⟩ := hsupp
          have ha_x : a = (x, keys) := ha_eq
          rw [ha_x]
          dsimp only
          refine (computesTidily_oraclePairFilterPTM (encForcingQueryInput k) x keys).mono ?_
          have hle : (encPair (encForcingQueryInput k) (encList encBits) (x, keys)).length ≤ t₁ :=
            hl_1 x
          have hkl : keys.length = 2 ^ (x.G.n - x.A.card) := hkeys_len
          dsimp only [t₂_f]; omega)
      refine hraw.congr fun _ oracle s => by
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.pure_bind]
        rfl
    let l₂ := 2 * (5 * k + 32) * (x.G.n + 1) ^ 2 + 2 + 2 ^ (x.G.n - x.A.card)
    let t₂ := c_2 * ((2 ^ (x.G.n - x.A.card) + 2 ^ (x.G.n - x.A.card) + 1) * (x.G.n + 1) ^ d_2 + 1)
    have hbranch : tm_branch.ComputesTidily (encForcingQueryInput k x)
        ((t₁ + t₂_f + 4 * t₁ + 9) + t₂ + 4 * l₂ + 9)
        ((fun hitBits => encBool (queryFromHitBits k x hitBits)) <$>
          OraclePairFilterCore.queryKeysComp keys) := by
      have hraw := Turing.MultiTapePTM.ComputesTidily.comp_encoded_of_le
        (encPair (encForcingQueryInput k) encBits) true h12
        (prog₂ := fun p => pure (encBool (queryFromHitBits k p.1 p.2)))
        (t₂ := t₂) (l := l₂)
        (fun OracleState oracle s a s' hsupp => by
          simp only [ProbOracleComp.runWith_map, PMF.mem_support_map_iff] at hsupp
          rcases hsupp with ⟨⟨bits, sb⟩, hbits, heq⟩
          obtain ⟨ha_eq, _⟩ := Prod.mk.inj heq
          have hbl := mem_support_queryKeysComp_length oracle keys s hbits
          change (x, bits) = a at ha_eq
          rw [← ha_eq, length_encPair]; dsimp only; rw [encBits_apply, hbl, hkeys_len]
          have hdist_l : 2 * (5 * k + 32) * (x.G.n + 1) ^ 2 =
              2 * ((5 * k + 32) * (x.G.n + 1) ^ 2) := by ring
          dsimp only [l₂]; omega)
        (fun a OracleState oracle s s' hsupp => by
          simp only [ProbOracleComp.runWith_map, PMF.mem_support_map_iff] at hsupp
          rcases hsupp with ⟨⟨bits, sb⟩, hbits, heq⟩
          obtain ⟨ha_eq, _⟩ := Prod.mk.inj heq
          have hbl := mem_support_queryKeysComp_length oracle keys s hbits
          change (x, bits) = a at ha_eq
          rw [← ha_eq]
          refine (Turing.MultiTapePTM.ComputesTidily.of_deterministic (Operation := Unit)
            (htm_2 (x, bits))).mono ?_
          dsimp only; rw [hbl, hkeys_len])
      refine hraw.congr fun _ oracle s => by
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_pure, PMF.bind_map, Function.comp_def]
        rfl
    have hite := Turing.MultiTapePTM.ComputesTidily.ite hc
      (fun _ => h0)
      (fun _ => hbranch)
    have hprog_eq : (if isLe2Word k x = [] then
          ((fun hitBits => encBool (queryFromHitBits k x hitBits)) <$>
            OraclePairFilterCore.queryKeysComp keys)
        else pure (encBool (queryForcingFromHits k x []))) = queryOracleProg k x := by
      dsimp only [isLe2Word, queryOracleProg, keys, m]
      by_cases h : x.R.card ≤ 2 <;> simp [h]
    have hbudget : c_c * (((encForcingQueryInput k x).length + 1) ^ d_c + 1) +
        (if isLe2Word k x = [] then (t₁ + t₂_f + 4 * t₁ + 9) + t₂ + 4 * l₂ + 9
          else c_0 * ((2 ^ (x.G.n - x.A.card) + 1) * (x.G.n + 1) ^ d_0 + 1)) +
        4 * (isLe2Word k x).length + 6 ≤ C_q * B := by
      have hpow_c : ((encForcingQueryInput k x).length + 1) ^ d_c ≤
          (5 * k + 32) ^ d_c * B := by
        have hp1 : ((encForcingQueryInput k x).length + 1) ^ d_c ≤
            (5 * k + 32) ^ d_c * (x.G.n + 1) ^ (2 * d_c) := by
          calc _ ≤ ((5 * k + 32) * (x.G.n + 1) ^ 2) ^ d_c := Nat.pow_le_pow_left hLx d_c
            _ = (5 * k + 32) ^ d_c * (x.G.n + 1) ^ (2 * d_c) := by rw [Nat.mul_pow, ← pow_mul]
        exact hp1.trans (Nat.mul_le_mul_left _
          ((Nat.pow_le_pow_right hn1 (by dsimp only [d_q]; omega)).trans
            (Nat.le_mul_of_pos_left _ (by omega))))
      have hB0 : (2 ^ (x.G.n - x.A.card) + 1) * (x.G.n + 1) ^ d_0 + 1 ≤ 2 * B := by
        have hp : (x.G.n + 1) ^ d_0 ≤ (x.G.n + 1) ^ d_q :=
          Nat.pow_le_pow_right hn1 (by dsimp only [d_q]; omega)
        have hm := Nat.mul_le_mul_left (2 ^ (x.G.n - x.A.card) + 1) hp
        omega
      have hB1 : (2 ^ (x.G.n - x.A.card) + 1) * (x.G.n + 1) ^ d_1 + 1 ≤ 2 * B := by
        have hp : (x.G.n + 1) ^ d_1 ≤ (x.G.n + 1) ^ d_q :=
          Nat.pow_le_pow_right hn1 (by dsimp only [d_q]; omega)
        have hm := Nat.mul_le_mul_left (2 ^ (x.G.n - x.A.card) + 1) hp
        omega
      have hB2 : (2 ^ (x.G.n - x.A.card) + 2 ^ (x.G.n - x.A.card) + 1) *
          (x.G.n + 1) ^ d_2 + 1 ≤ 3 * B := by
        have hp : (x.G.n + 1) ^ d_2 ≤ (x.G.n + 1) ^ d_q :=
          Nat.pow_le_pow_right hn1 (by dsimp only [d_q]; omega)
        have hS2 : 2 ^ (x.G.n - x.A.card) + 2 ^ (x.G.n - x.A.card) + 1 ≤
            2 * (2 ^ (x.G.n - x.A.card) + 1) := by omega
        calc _ ≤ (2 * (2 ^ (x.G.n - x.A.card) + 1)) * (x.G.n + 1) ^ d_q + 1 :=
              by gcongr
          _ = 2 * B + 1 := by dsimp only [B]; ring
          _ ≤ 3 * B := by omega
      have hL2_bd : l₂ ≤ (10 * k + 67) * B := by
        have hsq : (x.G.n + 1) ^ 2 ≤ B :=
          (Nat.pow_le_pow_right hn1 (by dsimp only [d_q]; omega)).trans
            (Nat.le_mul_of_pos_left _ (by omega))
        have h2B : 2 ^ (x.G.n - x.A.card) ≤ B :=
          (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hn1))
        have hdist : (10 * k + 67) * B = 2 * (5 * k + 32) * B + 3 * B := by ring
        have hle_mul : 2 * (5 * k + 32) * (x.G.n + 1) ^ 2 ≤ 2 * (5 * k + 32) * B :=
          Nat.mul_le_mul_left _ hsq
        dsimp only [l₂]; omega
      have hw_len : (isLe2Word k x).length ≤ 1 := by
        dsimp only [isLe2Word]; split_ifs <;> simp
      have ht1_bd : t₁ ≤ c_1 * 2 * B := by
        have := Nat.mul_le_mul_left c_1 hB1
        dsimp only [t₁]; nlinarith
      have ht2_bd : t₂ ≤ c_2 * 3 * B := by
        have := Nat.mul_le_mul_left c_2 hB2
        dsimp only [t₂]; nlinarith
      have ht0_bd : c_0 * ((2 ^ (x.G.n - x.A.card) + 1) * (x.G.n + 1) ^ d_0 + 1) ≤ c_0 * 2 * B := by
        have := Nat.mul_le_mul_left c_0 hB0; nlinarith
      have htc_bd : c_c * (((encForcingQueryInput k x).length + 1) ^ d_c + 1) ≤
          c_c * ((5 * k + 32) ^ d_c + 1) * B := by
        have := Nat.mul_le_mul_left c_c (Nat.add_le_add hpow_c h1B)
        nlinarith
      have h2B_p : 2 ^ (x.G.n - x.A.card) ≤ B :=
        (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hn1))
      have htb_bd : (t₁ + t₂_f + 4 * t₁ + 9) + t₂ + 4 * l₂ + 9 ≤
          (14 * c_1 + 3 * c_2 + 40 * k + 291) * B := by
        dsimp only [t₂_f]
        have hdist : 4 * ((10 * k + 67) * B) = (40 * k + 268) * B := by ring
        have hsum_bd : (14 * c_1 + 3 * c_2 + 40 * k + 291) * B =
            7 * (c_1 * 2 * B) + c_2 * 3 * B + 4 * ((10 * k + 67) * B) + 23 * B := by ring
        omega
      dsimp only [C_q]
      have hsum_all : (c_c * ((5 * k + 32) ^ d_c + 1) + c_0 * 2 + 14 * c_1 + 3 * c_2 +
            40 * k + 301) * B =
          c_c * ((5 * k + 32) ^ d_c + 1) * B + c_0 * 2 * B +
            (14 * c_1 + 3 * c_2 + 40 * k + 291) * B + 10 * B := by ring
      split_ifs <;> omega
    rw [hprog_eq] at hite
    exact hite.mono hbudget
  refine ⟨_, _, inferInstance, M, C_q, d_q, htidy, fun H hH x c => ?_⟩
  dsimp only
  rw [Turing.MultiTapePTM.ComputesTidily.runOracle (htidy x)]
  exact queryOracleProg_runWith_forcingTable hH x c

/-! ### Full Oracle-TM Forcing Lemma (`lemma_forcing_oracle` and `lemma_forcing_real_oracle`) -/

/-- **Oracle-TM Forcing Lemma (`lem:forcing`, `main.tex:230-254`)**:
for every `k : ℕ` and rational `η ∈ (0, 1 / 2)`, there exist deterministic `O*(2 ^ (H(1/2-η) n))`
preprocessing `preprocessForcing` producing table `H` of size `≤ 2 ^ k * 2 ^ (H(1/2 - η) n)` and a
fixed finite-control oracle multi-tape TM `M` running in unconditional time
`O((2 ^ (n - |A|) + 1) * (n + 1) ^ d_q)` (with `0` `|H|` or `|enc H|` query overhead), issuing
`0` calls to `forcingTableOracle H` when `|R| ≤ 2` and `2 ^ (n - |A|)` calls otherwise, computing
`queryForcing k H x` identically and deciding `HasConstrainedProfileColoring` soundly for all
`(A, R)` and completely whenever `p.IsEtaGood η R ∨ |R| ≤ 2`. -/
theorem lemma_forcing_oracle (k : ℕ) {η : ℚ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    let q : ℚ := 1 / 2 - η
    let num := q.num.toNat
    let den := q.den
    ∃ (d_p d_q C_q m_q : ℕ) (State_q : Type) (_ : Finite State_q)
      (M : MultiTapePTM m_q Bool State_q Unit),
      ComputableInO (preprocessForcing k num den) (encProfileInput k) encForcingTable
        (fun x => ((∑ i ∈ Finset.range ((num * x.G.n) / den + 1), x.G.n.choose i) + 1) *
          (x.G.n + 1) ^ d_p)
        (fun x => ((∑ i ∈ Finset.range ((num * x.G.n) / den + 1), x.G.n.choose i) + 1) *
          (x.G.n + 1) ^ d_p) ∧
      (∀ x : ProfileInput k,
        ((∑ i ∈ Finset.range ((num * x.G.n) / den + 1), x.G.n.choose i : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (binEntropyBits (1 / 2 - (η : ℝ)) * x.G.n)) ∧
      (∀ x : ProfileInput k,
        ((preprocessForcing k num den x).length : ℝ) ≤
          (2 : ℝ) ^ k * (2 : ℝ) ^ (binEntropyBits (1 / 2 - (η : ℝ)) * x.G.n)) ∧
      (∀ x : ForcingQueryInput k,
        Turing.MultiTapePTM.ComputesTidily M (encForcingQueryInput k x)
          (C_q * ((2 ^ (x.G.n - x.A.card) + 1) * (x.G.n + 1) ^ d_q))
          (queryOracleProg k x)) ∧
      (∀ (x : ForcingQueryInput k) (c : ℕ),
        let H := preprocessForcing k num den ⟨x.G, x.p⟩
        let budget := C_q * ((2 ^ (x.G.n - x.A.card) + 1) * (x.G.n + 1) ^ d_q)
        ProbOracleComp.runWith (forcingTableOracle H)
          (M.runOracle budget (encForcingQueryInput k x)) c =
          PMF.pure (encBool (queryForcing k H x),
            c + (if x.R.card ≤ 2 then 0 else 2 ^ (x.G.n - x.A.card)))) ∧
      (∀ x : ForcingQueryInput k,
        queryForcing k (preprocessForcing k num den ⟨x.G, x.p⟩) x = true →
          HasConstrainedProfileColoring x.G.toSimpleGraph x.p x.A x.R) ∧
      (∀ x : ForcingQueryInput k,
        (x.p.IsEtaGood (η : ℝ) x.R ∨ x.R.card ≤ 2) →
        (queryForcing k (preprocessForcing k num den ⟨x.G, x.p⟩) x = true ↔
          HasConstrainedProfileColoring x.G.toSimpleGraph x.p x.A x.R)) := by
  intro q num den
  obtain ⟨d_p, _, _, hprep, htail, htab, _, _, _, _, hsound, hcomp⟩ := lemma_forcing k hη0 hη1
  obtain ⟨m_q, State_q, instFin, M, C_q, d_q, hM_tidy, hM_run⟩ := exists_queryOracleMachine k
  refine ⟨d_p, d_q, C_q, m_q, State_q, instFin, M, hprep, htail, htab, hM_tidy, fun x c => ?_,
    hsound, hcomp⟩
  have hH_w : ∀ e ∈ preprocessForcing k num den ⟨x.G, x.p⟩, e.1.length = k :=
    fun e he => ((preprocessForcing_bounds k num den ⟨x.G, x.p⟩).2 e he).1
  dsimp only
  rw [hM_run (preprocessForcing k num den ⟨x.G, x.p⟩) hH_w x c]
  refine congrArg (fun b => PMF.pure (encBool b,
    c + if x.R.card ≤ 2 then 0 else 2 ^ (x.G.n - x.A.card))) ?_
  by_cases hle2 : x.R.card ≤ 2
  · simp only [hle2, ↓reduceIte]
    rw [queryForcing_eq]
    have hact : ((List.range k).filter fun j => (paletteBits k x.R).getD j false).length ≤ 2 := by
      rw [(active_colors_spec x.R).1]; exact hle2
    simp only [decide_eq_true hact, ↓reduceIte]
  · simp only [hle2, ↓reduceIte]
    exact queryFromHitBits_oracleBits_eq_preprocess x

/-- **Arbitrary real `η > 0` extension of the Oracle-TM Forcing Lemma (`lem:forcing`)**:
for every `k : ℕ`, arbitrary real `η > 0`, and arbitrary entropy slack `δ > 0`, there exist
rational preprocessing parameters `(num, den)` and a fixed finite-control oracle TM `M` satisfying
all preprocessing, table-size, unconditional `O((2 ^ (n - |A|) + 1) * (n + 1) ^ d_q)` oracle-TM
query-time, exact query-count, soundness, and completeness conclusions of `lemma_forcing_oracle`,
with preprocessing runtime and table size bounded using `binEntropyBits (max 0 (1 / 2 - η)) + δ`. -/
theorem lemma_forcing_real_oracle (k : ℕ) {η : ℝ} (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (num den d_p d_q C_q m_q : ℕ) (State_q : Type) (_ : Finite State_q)
      (M : MultiTapePTM m_q Bool State_q Unit),
      0 < den ∧
      ComputableInO (preprocessForcing k num den) (encProfileInput k) encForcingTable
        (fun x => ((∑ i ∈ Finset.range ((num * x.G.n) / den + 1), x.G.n.choose i) + 1) *
          (x.G.n + 1) ^ d_p)
        (fun x => ((∑ i ∈ Finset.range ((num * x.G.n) / den + 1), x.G.n.choose i) + 1) *
          (x.G.n + 1) ^ d_p) ∧
      (∀ x : ProfileInput k,
        ((∑ i ∈ Finset.range ((num * x.G.n) / den + 1), x.G.n.choose i : ℕ) : ℝ) ≤
          (2 : ℝ) ^ ((binEntropyBits (max 0 (1 / 2 - η)) + δ) * x.G.n)) ∧
      (∀ x : ProfileInput k,
        ((preprocessForcing k num den x).length : ℝ) ≤
          (2 : ℝ) ^ k * (2 : ℝ) ^ ((binEntropyBits (max 0 (1 / 2 - η)) + δ) * x.G.n)) ∧
      (∀ x : ForcingQueryInput k,
        Turing.MultiTapePTM.ComputesTidily M (encForcingQueryInput k x)
          (C_q * ((2 ^ (x.G.n - x.A.card) + 1) * (x.G.n + 1) ^ d_q))
          (queryOracleProg k x)) ∧
      (∀ (x : ForcingQueryInput k) (c : ℕ),
        let H := preprocessForcing k num den ⟨x.G, x.p⟩
        let budget := C_q * ((2 ^ (x.G.n - x.A.card) + 1) * (x.G.n + 1) ^ d_q)
        ProbOracleComp.runWith (forcingTableOracle H)
          (M.runOracle budget (encForcingQueryInput k x)) c =
          PMF.pure (encBool (queryForcing k H x),
            c + (if x.R.card ≤ 2 then 0 else 2 ^ (x.G.n - x.A.card)))) ∧
      (∀ x : ForcingQueryInput k,
        queryForcing k (preprocessForcing k num den ⟨x.G, x.p⟩) x = true →
          HasConstrainedProfileColoring x.G.toSimpleGraph x.p x.A x.R) ∧
      (∀ x : ForcingQueryInput k,
        (x.p.IsEtaGood η x.R ∨ x.R.card ≤ 2) →
        (queryForcing k (preprocessForcing k num den ⟨x.G, x.p⟩) x = true ↔
          HasConstrainedProfileColoring x.G.toSimpleGraph x.p x.A x.R)) := by
  obtain ⟨num, den, d_p, _, _, hden, hprep, htail, htab, _, _, _, _, hsound, hcomp⟩ :=
    lemma_forcing_real k hη hδ
  obtain ⟨m_q, State_q, instFin, M, C_q, d_q, hM_tidy, hM_run⟩ := exists_queryOracleMachine k
  refine ⟨num, den, d_p, d_q, C_q, m_q, State_q, instFin, M, hden, hprep, htail, htab,
    hM_tidy, fun x c => ?_, hsound, hcomp⟩
  have hH_w : ∀ e ∈ preprocessForcing k num den ⟨x.G, x.p⟩, e.1.length = k :=
    fun e he => ((preprocessForcing_bounds k num den ⟨x.G, x.p⟩).2 e he).1
  dsimp only
  rw [hM_run (preprocessForcing k num den ⟨x.G, x.p⟩) hH_w x c]
  refine congrArg (fun b => PMF.pure (encBool b,
    c + if x.R.card ≤ 2 then 0 else 2 ^ (x.G.n - x.A.card))) ?_
  by_cases hle2 : x.R.card ≤ 2
  · simp only [hle2, ↓reduceIte]
    rw [queryForcing_eq]
    have hact : ((List.range k).filter fun j => (paletteBits k x.R).getD j false).length ≤ 2 := by
      rw [(active_colors_spec x.R).1]; exact hle2
    simp only [decide_eq_true hact, ↓reduceIte]
  · simp only [hle2, ↓reduceIte]
    exact queryFromHitBits_oracleBits_eq_preprocess x

end Papers.arxiv_2607_27159
