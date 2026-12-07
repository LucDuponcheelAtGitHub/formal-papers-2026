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

public import CslibFrontier.Computability.Complexity.FineGrained.Randomized
public import Papers.arxiv_2607_27159.ZamirBase

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zamir's bounded-degree `k`-list-coloring theorem (`thm:zamir`)

This module proves Theorem 5 of Zamir (2021), cited as `thm:zamir` (`main.tex:212-220`):
for every fixed `k, Δ : ℕ` and `α > 0`, there exists `μ ∈ (0, 1)` such that `k`-List Coloring on
`(α, Δ)`-bounded `n`-vertex graphs can be solved deterministically in time `O((2 - μ) ^ n)` on a
multi-tape Turing machine.

## Main definitions

* `Papers.arxiv_2607_27159.kListColorPromise`: the promise problem for `k`-list coloring on
  `(α, Δ)`-bounded `n`-vertex adjacency graphs.

## Main results

* `Papers.arxiv_2607_27159.zamir_induction`: deterministic `ComputableInO` solver on
  `isFracBounded M Δ` graphs by induction on `Δ`.
* `Papers.arxiv_2607_27159.theorem_zamir`: `thm:zamir` (`main.tex:212-220`) in
  `Cslib.Complexity.SolvesPromiseInTimeO` with literal time bound `(2 - μ) ^ x.G.n`.
-/

public section

namespace Papers.arxiv_2607_27159

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Cslib.Complexity

/-- Default `AdjGraph` witness for local `ComputableInO.iterate` invocations. -/
local instance instInhabitedAdjGraphZamir : Inhabited AdjGraph :=
  ⟨⟨0, [], rfl, fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩

/-- Default `ListColorInstance` witness for local `ComputableInO.iterate` invocations. -/
local instance instInhabitedListColorInstanceZamir : Inhabited ListColorInstance :=
  ⟨⟨default, []⟩⟩

/-! ### Inductive-step subroutines and modular `ComputableInO` certificates -/

/-- Single branch-leaf check in Zamir's inductive step. -/
private def zamirBranchCheck (k Δ M_β D b : ℕ) (alg₁ : ListColorInstance → Bool)
    (p : (ListColorInstance × List Bool) × ℕ) : Bool :=
  let inst₀ := p.1.1
  let I_mask := p.1.2
  let idx := p.2
  let st := zamirWalk k Δ M_β D b inst₀ I_mask idx
  if st.2.2 then
    let inst' := walkInducedInstance inst₀.G st
    if isWalkType1 M_β Δ inst₀.G I_mask st.1.1 then alg₁ inst'
    else if allNonempty k inst' then
      let iStar := greedyDist2IS inst'.G (walkInducedICur Δ inst₀.G I_mask st)
      blockListColorDecide k (Δ + 2)
        (induceListColor inst' (buildBlockPerm inst'.G iStar)) (bitWeight iStar)
    else false
  else false

/-- One round of the binary-counted loop over branch indices `0, …, N - 1`. -/
private def zamirIterStep (k Δ M_β D b : ℕ) (alg₁ : ListColorInstance → Bool)
    (s : (ListColorInstance × List Bool) × (ℕ × Bool)) :
    (ListColorInstance × List Bool) × (ℕ × Bool) :=
  (s.1, (s.2.1 + 1, s.2.2 || zamirBranchCheck k Δ M_β D b alg₁ (s.1, s.2.1)))

private theorem zamirIterStep_iterate (k Δ M_β D b : ℕ) (alg₁ : ListColorInstance → Bool)
    (par : ListColorInstance × List Bool) :
    ∀ t, ((zamirIterStep k Δ M_β D b alg₁)^[t] (par, (0, false))).1 = par ∧
      ((zamirIterStep k Δ M_β D b alg₁)^[t] (par, (0, false))).2.1 = t ∧
      (((zamirIterStep k Δ M_β D b alg₁)^[t] (par, (0, false))).2.2 = true ↔
        ∃ idx < t, zamirBranchCheck k Δ M_β D b alg₁ (par, idx) = true) := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [Function.iterate_succ_apply']
    dsimp only [zamirIterStep]
    rw [h1, h2]
    refine ⟨rfl, rfl, ?_⟩
    rw [Bool.or_eq_true, h3]
    constructor
    · rintro (⟨idx, hlt, hok⟩ | hok)
      · exact ⟨idx, by omega, hok⟩
      · exact ⟨t, Nat.lt_succ_self t, hok⟩
    · rintro ⟨idx, hlt, hok⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
      · exact Or.inl ⟨idx, hlt', hok⟩
      · exact Or.inr hok

/-- Full inductive-step decision algorithm at `(Δ + 1, M)`. -/
private def zamirStepAlg (k Δ M M_β D b : ℕ) (alg₁ : ListColorInstance → Bool)
    (inst : ListColorInstance) : Bool :=
  let inst₀ := normListColor k inst
  if !isFracBounded M (Δ + 1) inst₀.G then false
  else if isFracBounded (2 * M) Δ inst₀.G then alg₁ inst₀
  else
    let I_mask := greedyIS inst₀.G (exactDegMask (Δ + 1) inst₀.G)
    let N := 2 ^ (b * (inst₀.G.n / (M_β * D) + 1))
    ((zamirIterStep k Δ M_β D b alg₁)^[N] ((inst₀, I_mask), (0, false))).2.2

/-- Conditional time/space upper bound for `zamirBranchCheck`. -/
private def zamirBranchBound (k Δ M_β D b e_bc e_blk : ℕ) (T₁ S₁ : ListColorInstance → ℕ)
    (p : (ListColorInstance × List Bool) × ℕ) : ℕ :=
  let encBC := encPair (encPair encListColorInstance encBits) encNat
  let st := zamirWalk k Δ M_β D b p.1.1 p.1.2 p.2
  let inst' := walkInducedInstance p.1.1.G st
  let iStar := greedyDist2IS inst'.G (walkInducedICur Δ p.1.1.G p.1.2 st)
  let instP := induceListColor inst' (buildBlockPerm inst'.G iStar)
  let m := bitWeight iStar
  ((encBC p).length + 1) ^ e_bc +
  if st.2.2 then
    if isWalkType1 M_β Δ p.1.1.G p.1.2 st.1.1 then T₁ inst' + S₁ inst'
    else if allNonempty k inst' then
      (2 ^ (Δ + 2) - 1) ^ effBlocks (Δ + 2) instP m *
        2 ^ (instP.G.n - effBlocks (Δ + 2) instP m * (Δ + 2)) *
        ((encListColorInstance instP).length + m + 1) ^ e_blk
    else 0
  else 0

private theorem computableInO_zamirBranchCheck (k Δ M_β D b : ℕ)
    {alg₁ : ListColorInstance → Bool} {T₁ S₁ : ListColorInstance → ℕ}
    (halg₁ : ComputableInO alg₁ encListColorInstance encBool T₁ S₁) :
    ∃ e_bc e_blk,
      ComputableInO (zamirBranchCheck k Δ M_β D b alg₁)
        (encPair (encPair encListColorInstance encBits) encNat) encBool
        (zamirBranchBound k Δ M_β D b e_bc e_blk T₁ S₁)
        (zamirBranchBound k Δ M_β D b e_bc e_blk T₁ S₁) := by
  let encPar := encPair encListColorInstance encBits
  let encBC := encPair encPar encNat
  have hbc_inst0 : ComputableInPolyTime (fun p : (ListColorInstance × List Bool) × ℕ => p.1.1)
      encBC encListColorInstance := (fst _ _).comp (fst _ _)
  have hbc_I : ComputableInPolyTime (fun p : (ListColorInstance × List Bool) × ℕ => p.1.2)
      encBC encBits := (snd _ _).comp (fst _ _)
  have hbc_G0 := computableInPolyTime_listColor_G.comp hbc_inst0
  have hbc_walk := computableInPolyTime_zamirWalk k Δ M_β D b
  have hbc_ok : ComputableInPolyTime
      (fun p : (ListColorInstance × List Bool) × ℕ => (zamirWalk k Δ M_β D b p.1.1 p.1.2 p.2).2.2)
      encBC encBool :=
    ((snd encBits encBool).comp (snd (encPair encBits (encList encBits))
      (encPair encBits encBool))).comp (hbc_walk.of_enc_eq fun _ => (encWalkState_apply _).symm)
  have hbc_act : ComputableInPolyTime
      (fun p : (ListColorInstance × List Bool) × ℕ =>
        (zamirWalk k Δ M_β D b p.1.1 p.1.2 p.2).1.1) encBC encBits :=
    ((fst encBits (encList encBits)).comp (fst (encPair encBits (encList encBits))
      (encPair encBits encBool))).comp (hbc_walk.of_enc_eq fun _ => (encWalkState_apply _).symm)
  have hbc_t1 : ComputableInPolyTime
      (fun p : (ListColorInstance × List Bool) × ℕ =>
        isWalkType1 M_β Δ p.1.1.G p.1.2 (zamirWalk k Δ M_β D b p.1.1 p.1.2 p.2).1.1)
      encBC encBool :=
    (computableInPolyTime_isWalkType1 M_β Δ).comp ((hbc_G0.prod hbc_I).prod hbc_act)
  have hbc_inst' : ComputableInPolyTime
      (fun p : (ListColorInstance × List Bool) × ℕ =>
        walkInducedInstance p.1.1.G (zamirWalk k Δ M_β D b p.1.1 p.1.2 p.2))
      encBC encListColorInstance :=
    computableInPolyTime_walkInducedInstance.comp (hbc_G0.prod hbc_walk)
  have hbc_nonemp := (computableInPolyTime_allNonempty k).comp hbc_inst'
  have hbc_G' := computableInPolyTime_listColor_G.comp hbc_inst'
  have hbc_iCur' : ComputableInPolyTime
      (fun p : (ListColorInstance × List Bool) × ℕ =>
        walkInducedICur Δ p.1.1.G p.1.2 (zamirWalk k Δ M_β D b p.1.1 p.1.2 p.2))
      encBC encBits :=
    (computableInPolyTime_walkInducedICur Δ).comp ((hbc_G0.prod hbc_I).prod hbc_walk)
  have hbc_iStar : ComputableInPolyTime
      (fun p : (ListColorInstance × List Bool) × ℕ =>
        greedyDist2IS (walkInducedInstance p.1.1.G (zamirWalk k Δ M_β D b p.1.1 p.1.2 p.2)).G
          (walkInducedICur Δ p.1.1.G p.1.2 (zamirWalk k Δ M_β D b p.1.1 p.1.2 p.2)))
      encBC encBits :=
    computableInPolyTime_greedyDist2IS.comp (hbc_G'.prod hbc_iCur')
  have hbc_blkIn : ComputableInPolyTime
      (fun p : (ListColorInstance × List Bool) × ℕ =>
        let st := zamirWalk k Δ M_β D b p.1.1 p.1.2 p.2
        let inst' := walkInducedInstance p.1.1.G st
        let iStar := greedyDist2IS inst'.G (walkInducedICur Δ p.1.1.G p.1.2 st)
        (induceListColor inst' (buildBlockPerm inst'.G iStar), bitWeight iStar))
      encBC (encPair encListColorInstance encUnary) :=
    (computableInPolyTime_induceListColor.comp
      (hbc_inst'.prod (computableInPolyTime_buildBlockPerm.comp (hbc_G'.prod hbc_iStar)))).prod
      (computableInPolyTime_bitWeight.comp hbc_iStar)
  obtain ⟨e_blk, hblk⟩ := computableInO_blockListColorDecide k (Δ + 2) (by omega)
  obtain ⟨d_ok, _, hok_deg⟩ := hbc_ok.exists_degree
  obtain ⟨d_t1, _, ht1_deg⟩ := hbc_t1.exists_degree
  obtain ⟨d_ne, _, hne_deg⟩ := hbc_nonemp.exists_degree
  obtain ⟨d_i', _, hi'_deg⟩ := hbc_inst'.exists_degree
  obtain ⟨d_bi, _, hbi_deg⟩ := hbc_blkIn.exists_degree
  obtain ⟨d_f0, _, hf0_deg⟩ :=
    (ComputableInPolyTime.const (α := (ListColorInstance × List Bool) × ℕ)
      (encIn := encBC) false).exists_degree
  have hbc_alg1 := halg₁.comp hi'_deg.inO
  have hbc_blk := hblk.comp hbi_deg.inO
  have hbc_inner2 := ComputableInO.ite hne_deg.inO hbc_blk hf0_deg.inO
  have hbc_inner1 := ComputableInO.ite ht1_deg.inO hbc_alg1 hbc_inner2
  have hbc_raw : ComputableInO (zamirBranchCheck k Δ M_β D b alg₁) encBC encBool _ _ :=
    ComputableInO.ite hok_deg.inO hbc_inner1 hf0_deg.inO
  let e_bc := max (max d_ok d_t1) (max (max d_ne d_i') (max d_bi d_f0))
  refine ⟨e_bc, e_blk, hbc_raw.mono 8 (fun p => ?_) (fun p => ?_)⟩
  all_goals
    dsimp only [zamirBranchBound, Function.comp_apply]
    set Lp := (encBC p).length + 1
    have hLp : 1 ≤ Lp := by omega
    have hpow : ∀ q ≤ e_bc, Lp ^ q ≤ Lp ^ e_bc := fun q hq => Nat.pow_le_pow_right hLp hq
    have h1 := hpow d_ok (le_trans (le_max_left _ _) (le_max_left _ _))
    have h2 := hpow d_t1 (le_trans (le_max_right _ _) (le_max_left _ _))
    have h3 := hpow d_ne
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
    have h4 := hpow d_i'
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
    have h5 := hpow d_bi
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have h6 := hpow d_f0
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    split_ifs <;> omega

private theorem computableInO_zamirIterStep (k Δ M_β D b e_bc e_blk : ℕ)
    {alg₁ : ListColorInstance → Bool} {T₁ S₁ : ListColorInstance → ℕ}
    (hbc : ComputableInO (zamirBranchCheck k Δ M_β D b alg₁)
      (encPair (encPair encListColorInstance encBits) encNat) encBool
      (zamirBranchBound k Δ M_β D b e_bc e_blk T₁ S₁)
      (zamirBranchBound k Δ M_β D b e_bc e_blk T₁ S₁)) :
    ∃ e_st,
      ComputableInO (zamirIterStep k Δ M_β D b alg₁)
        (encPair (encPair encListColorInstance encBits) (encPair encNat encBool))
        (encPair (encPair encListColorInstance encBits) (encPair encNat encBool))
        (fun s => ((encPair (encPair encListColorInstance encBits)
            (encPair encNat encBool) s).length + 1) ^ e_st +
          zamirBranchBound k Δ M_β D b e_bc e_blk T₁ S₁ (s.1, s.2.1) + 1)
        (fun s => ((encPair (encPair encListColorInstance encBits)
            (encPair encNat encBool) s).length + 1) ^ e_st +
          zamirBranchBound k Δ M_β D b e_bc e_blk T₁ S₁ (s.1, s.2.1) + 1) := by
  let encPar := encPair encListColorInstance encBits
  let encSt := encPair encPar (encPair encNat encBool)
  have hst_par : ComputableInPolyTime
      (fun s : (ListColorInstance × List Bool) × (ℕ × Bool) => s.1) encSt encPar := fst _ _
  have hst_idx : ComputableInPolyTime
      (fun s : (ListColorInstance × List Bool) × (ℕ × Bool) => s.2.1) encSt encNat :=
    (fst _ _).comp (snd _ _)
  have hst_acc : ComputableInPolyTime
      (fun s : (ListColorInstance × List Bool) × (ℕ × Bool) => s.2.2) encSt encBool :=
    (snd _ _).comp (snd _ _)
  have hst_succ : ComputableInPolyTime
      (fun s : (ListColorInstance × List Bool) × (ℕ × Bool) => s.2.1 + 1) encSt encNat :=
    (binary_add' hst_idx (const 1)).of_enc_eq fun _ => rfl
  obtain ⟨d_sp, _, hsp_deg⟩ := hst_par.exists_degree
  obtain ⟨d_ss, _, hss_deg⟩ := hst_succ.exists_degree
  obtain ⟨d_sa, _, hsa_deg⟩ := hst_acc.exists_degree
  obtain ⟨d_si, _, hsi_deg⟩ := (hst_par.prod hst_idx).exists_degree
  obtain ⟨d_or, _, hor_deg⟩ := ComputableInPolyTime.bool_or.exists_degree
  have hst_bc := hbc.comp hsi_deg.inO
  have hst_or := hor_deg.inO.comp (hsa_deg.inO.prod hst_bc)
  have hst_raw : ComputableInO (zamirIterStep k Δ M_β D b alg₁) encSt encSt _ _ :=
    hsp_deg.inO.prod (hss_deg.inO.prod hst_or)
  let e_st := max (max d_sp d_ss) (max d_sa d_si)
  refine ⟨e_st, hst_raw.mono (8 ^ d_or + 16) (fun s => ?_) (fun s => ?_)⟩
  all_goals
    set Ls := (encSt s).length + 1
    have hLs : 1 ≤ Ls := by omega
    have hpow : ∀ q ≤ e_st, Ls ^ q ≤ Ls ^ e_st := fun q hq => Nat.pow_le_pow_right hLs hq
    have h1 := hpow d_sp (le_trans (le_max_left _ _) (le_max_left _ _))
    have h2 := hpow d_ss (le_trans (le_max_right _ _) (le_max_left _ _))
    have h3 := hpow d_sa (le_trans (le_max_left _ _) (le_max_right _ _))
    have h4 := hpow d_si (le_trans (le_max_right _ _) (le_max_right _ _))
    have hpair_len : (encPair encBool encBool
        (s.2.2, zamirBranchCheck k Δ M_β D b alg₁ (s.1, s.2.1))).length + 1 ≤ 8 := by
      rw [length_encPair, encBool_apply, encBool_apply]; simp
    have hor_le : ((encPair encBool encBool
        (s.2.2, zamirBranchCheck k Δ M_β D b alg₁ (s.1, s.2.1))).length + 1) ^ d_or ≤ 8 ^ d_or :=
      Nat.pow_le_pow_left hpair_len d_or
    have h1_le : 1 ≤ Ls ^ e_st := Nat.one_le_pow _ _ hLs
    dsimp only [Function.comp_apply]
    set Z := zamirBranchBound k Δ M_β D b e_bc e_blk T₁ S₁ (s.1, s.2.1)
    have h5 : 16 * (Ls ^ e_st + Z) + 8 ^ d_or ≤ (8 ^ d_or + 16) * (Ls ^ e_st + Z + 1 + 1) := by
      calc 16 * (Ls ^ e_st + Z) + 8 ^ d_or
          ≤ 16 * (Ls ^ e_st + Z + 2) + 8 ^ d_or * (Ls ^ e_st + Z + 2) :=
            Nat.add_le_add (by omega) (Nat.le_mul_of_pos_right _ (by omega))
        _ = (8 ^ d_or + 16) * (Ls ^ e_st + Z + 1 + 1) := by ring
    omega

private theorem bitWeight_eq_filter_range {n : ℕ} {bs : List Bool} (hlen : bs.length = n) :
    bitWeight bs = ((List.range n).filter fun v => bs.getD v false).length := by
  have hbw_flt : ∀ (l : List ℕ) (p : ℕ → Bool),
      (l.filter p).length = bitWeight (l.map p) := by
    intro l p; induction l with
    | nil => simp [bitWeight_nil]
    | cons a l ih =>
      rw [List.filter_cons, List.map_cons, bitWeight_cons]
      cases p a <;> simp [ih]; omega
  rw [hbw_flt]
  have hmap : ((List.range n).map fun v => bs.getD v false) = bs := by
    refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
    rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ false hi2]
  rw [hmap]

private theorem zamirStepAlg_correct_and_sound {k Δ M M_β D b : ℕ}
    (hM_β : 4 * M * (Δ + 2) ≤ M_β) (hM : 1 ≤ M) (hD : 1 ≤ D) (hk2b : k ≤ 2 ^ b)
    {alg₁ : ListColorInstance → Bool}
    (hcorr₁ : ∀ inst, isFracBounded M_β Δ inst.G = true →
      (alg₁ inst = true ↔ HasListColoringAdj k inst))
    (hsnd₁ : ∀ inst, alg₁ inst = true → HasListColoringAdj k inst) :
    (∀ inst, isFracBounded M (Δ + 1) inst.G = true →
      (zamirStepAlg k Δ M M_β D b alg₁ inst = true ↔ HasListColoringAdj k inst)) ∧
    (∀ inst, zamirStepAlg k Δ M M_β D b alg₁ inst = true → HasListColoringAdj k inst) := by
  have hd : 1 ≤ Δ + 2 := by omega
  have hbranch_snd : ∀ inst idx,
      isFracBounded M (Δ + 1) inst.G = true →
      isFracBounded (2 * M) Δ inst.G = false →
      let inst₀ := normListColor k inst
      let I_mask := greedyIS inst₀.G (exactDegMask (Δ + 1) inst₀.G)
      zamirBranchCheck k Δ M_β D b alg₁ ((inst₀, I_mask), idx) = true →
      HasListColoringAdj k inst₀ := by
    intro inst idx hbdd h2f inst₀ I_mask hbc
    have hwf0 := normListColor_wf k inst
    have hL0 : inst₀.lists.length = inst₀.G.n := by rw [hwf0.1, normListColor_G]
    have hLw0 : ∀ l ∈ inst₀.lists, l.length ≤ k := fun l hl => (hwf0.2 l hl).le
    have hbdd0 : isFracBounded M (Δ + 1) inst₀.G = true := by rw [normListColor_G]; exact hbdd
    have h2f0 : isFracBounded (2 * M) Δ inst₀.G = false := by rw [normListColor_G]; exact h2f
    dsimp only [zamirBranchCheck] at hbc
    split_ifs at hbc with hok ht1 hne
    · exact zamirWalk_sound hL0 hLw0 hok (hsnd₁ _ hbc)
    · have hnt1 : isWalkType1 M_β Δ inst₀.G I_mask
          (zamirWalk k Δ M_β D b inst₀ I_mask idx).1.1 = false := by
        cases h : isWalkType1 M_β Δ inst₀.G I_mask
            (zamirWalk k Δ M_β D b inst₀ I_mask idx).1.1 <;> simp_all
      have hdich := zamirWalk_dichotomy (k := k) (Δ := Δ) (M := M) (M_β := M_β) (D := D)
        (b := b) (idx := idx) hM_β hM hD hL0 hLw0 hbdd0 h2f0 hok hnt1
      dsimp only at hdich
      obtain ⟨_, _, _, hiStar_len, hiStar_d2, hiStar_deg, _⟩ := hdich
      set inst' := walkInducedInstance inst₀.G (zamirWalk k Δ M_β D b inst₀ I_mask idx)
      set iStar := greedyDist2IS inst'.G
        (walkInducedICur Δ inst₀.G I_mask (zamirWalk k Δ M_β D b inst₀ I_mask idx))
      have hlay := buildBlockPerm_validBlockLayout (k := k) (d := Δ + 2) hd
        hiStar_d2 hiStar_deg ((allNonempty_eq_true_iff k inst').mp hne)
      dsimp only at hlay
      rw [← bitWeight_eq_filter_range hiStar_len] at hlay
      exact zamirWalk_sound hL0 hLw0 hok
        ((hasListColoringAdj_induce_of_perm hlay.1).mp
          ((blockListColorDecide_eq_true_iff hd hlay.2).mp hbc))
  constructor
  · intro inst hbdd
    dsimp only [zamirStepAlg]
    set inst₀ := normListColor k inst
    have hbdd0 : isFracBounded M (Δ + 1) inst₀.G = true := by rw [normListColor_G]; exact hbdd
    rw [hbdd0]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [← hasListColoringAdj_normListColor_iff k inst]
    by_cases h2 : isFracBounded (2 * M) Δ inst₀.G = true
    · simp only [h2, ↓reduceIte]
      exact hcorr₁ inst₀ (isFracBounded_mono_M (by nlinarith) h2)
    · have h2f : isFracBounded (2 * M) Δ inst₀.G = false := by
        cases h : isFracBounded (2 * M) Δ inst₀.G <;> simp_all
      have h2f' : isFracBounded (2 * M) Δ inst.G = false := by rwa [normListColor_G] at h2f
      simp only [h2f, Bool.false_eq_true, ↓reduceIte]
      set I_mask := greedyIS inst₀.G (exactDegMask (Δ + 1) inst₀.G)
      set N := 2 ^ (b * (inst₀.G.n / (M_β * D) + 1))
      rw [(zamirIterStep_iterate k Δ M_β D b alg₁ (inst₀, I_mask) N).2.2]
      have hwf0 := normListColor_wf k inst
      have hL0 : inst₀.lists.length = inst₀.G.n := by rw [hwf0.1, normListColor_G]
      have hLw0 : ∀ l ∈ inst₀.lists, l.length = k := hwf0.2
      constructor
      · rintro ⟨idx, _, hbc⟩
        exact hbranch_snd inst idx hbdd h2f' hbc
      · intro hcol0
        obtain ⟨idx, hidx, hok, hcol'⟩ := zamirWalk_complete hk2b hL0 hLw0 I_mask hcol0
        have hM_β_pos : 1 ≤ M_β := le_trans (by nlinarith) hM_β
        have hidxN : idx < N := lt_of_lt_of_le hidx
          (Nat.pow_le_pow_right (by omega)
            (Nat.mul_le_mul_left b (zamirMaxDepth_le hM_β_pos hD inst₀.G.n)))
        refine ⟨idx, hidxN, ?_⟩
        dsimp only [zamirBranchCheck]
        rw [hok]; simp only [↓reduceIte]
        by_cases ht1 : isWalkType1 M_β Δ inst₀.G I_mask
            (zamirWalk k Δ M_β D b inst₀ I_mask idx).1.1 = true
        · simp only [ht1, ↓reduceIte]
          exact (hcorr₁ _ (zamirWalk_type1_isFracBounded ht1)).mpr hcol'
        · have hnt1 : isWalkType1 M_β Δ inst₀.G I_mask
              (zamirWalk k Δ M_β D b inst₀ I_mask idx).1.1 = false := by
            cases h : isWalkType1 M_β Δ inst₀.G I_mask
                (zamirWalk k Δ M_β D b inst₀ I_mask idx).1.1 <;> simp_all
          simp only [hnt1, Bool.false_eq_true, ↓reduceIte]
          set inst' := walkInducedInstance inst₀.G (zamirWalk k Δ M_β D b inst₀ I_mask idx)
          have hne : allNonempty k inst' = true := by
            rw [allNonempty_eq_true_iff]
            rw [hasListColoringAdj_iff, hasListColoring_iff] at hcol'
            rcases hcol' with ⟨col', hcol'⟩
            intro u hu
            exact ⟨(col' ⟨u, hu⟩).val, (col' ⟨u, hu⟩).isLt,
              mem_colorListOf_iff.mp (hcol' ⟨u, hu⟩)⟩
          simp only [hne, ↓reduceIte]
          have hdich := zamirWalk_dichotomy (k := k) (Δ := Δ) (M := M) (M_β := M_β) (D := D)
            (b := b) (idx := idx) hM_β hM hD hL0 (fun l hl => (hLw0 l hl).le) hbdd0 h2f hok hnt1
          dsimp only at hdich
          obtain ⟨_, _, _, hiStar_len, hiStar_d2, hiStar_deg, _⟩ := hdich
          set iStar := greedyDist2IS inst'.G
            (walkInducedICur Δ inst₀.G I_mask (zamirWalk k Δ M_β D b inst₀ I_mask idx))
          have hlay := buildBlockPerm_validBlockLayout (k := k) (d := Δ + 2) hd
            hiStar_d2 hiStar_deg ((allNonempty_eq_true_iff k inst').mp hne)
          dsimp only at hlay
          rw [← bitWeight_eq_filter_range hiStar_len] at hlay
          exact (blockListColorDecide_eq_true_iff hd hlay.2).mpr
            ((hasListColoringAdj_induce_of_perm hlay.1).mpr hcol')
  · intro inst htrue
    dsimp only [zamirStepAlg] at htrue
    split_ifs at htrue with hnot1 h2
    · rw [← hasListColoringAdj_normListColor_iff k inst]
      exact hsnd₁ _ htrue
    · have hbdd : isFracBounded M (Δ + 1) inst.G = true := by
        rw [normListColor_G] at hnot1
        cases h : isFracBounded M (Δ + 1) inst.G <;> simp_all
      have h2f : isFracBounded (2 * M) Δ inst.G = false := by
        rw [normListColor_G] at h2
        cases h : isFracBounded (2 * M) Δ inst.G <;> simp_all
      rw [← hasListColoringAdj_normListColor_iff k inst]
      set inst₀ := normListColor k inst
      set I_mask := greedyIS inst₀.G (exactDegMask (Δ + 1) inst₀.G)
      set N := 2 ^ (b * (inst₀.G.n / (M_β * D) + 1))
      rw [(zamirIterStep_iterate k Δ M_β D b alg₁ (inst₀, I_mask) N).2.2] at htrue
      rcases htrue with ⟨idx, _, hbc⟩
      exact hbranch_snd inst idx hbdd h2f hbc

/-- Encoded-state length bound for every iterate of `zamirIterStep`. -/
private theorem zamirIterStep_encSt_len_le {k Δ M_β D b K_wf : ℕ}
    {alg₁ : ListColorInstance → Bool}
    (hK_wf : ∀ inst, inst.lists.length ≤ inst.G.n →
      (∀ l ∈ inst.lists, l.length ≤ k) →
      (encListColorInstance inst).length + 1 ≤ K_wf * (inst.G.n + 1) ^ 2)
    (inst : ListColorInstance) (r : ℕ)
    (hr : r ≤ 2 ^ (b * ((normListColor k inst).G.n / (M_β * D) + 1))) :
    let inst₀ := normListColor k inst
    let I_mask := greedyIS inst₀.G (exactDegMask (Δ + 1) inst₀.G)
    let sr := (zamirIterStep k Δ M_β D b alg₁)^[r] ((inst₀, I_mask), (0, false))
    let encSt := encPair (encPair encListColorInstance encBits) (encPair encNat encBool)
    (encSt sr).length ≤ (4 * K_wf + 2 * b + 32) * (inst.G.n + 1) ^ 2 := by
  intro inst₀ I_mask sr encSt
  have hit := zamirIterStep_iterate k Δ M_β D b alg₁ (inst₀, I_mask) r
  have hsr_eq : sr = ((inst₀, I_mask), (r, sr.2.2)) :=
    Prod.ext hit.1 (Prod.ext hit.2.1 rfl)
  rw [hsr_eq]; dsimp only [encSt]
  rw [length_encPair, length_encPair, length_encPair, encBits_apply, encBool_apply,
    List.length_singleton]
  dsimp only
  have hwf0 := normListColor_wf k inst
  have h1 := hK_wf inst₀ (by rw [normListColor_G]; exact hwf0.1.le) fun l hl => (hwf0.2 l hl).le
  rw [normListColor_G] at h1
  have h2 : I_mask.length = inst.G.n := by rw [(greedyIS_spec _ _).1, normListColor_G]
  have hdep : inst.G.n / (M_β * D) + 1 ≤ inst.G.n + 1 :=
    Nat.succ_le_succ (Nat.div_le_self inst.G.n (M_β * D))
  have hlt2 : r < 2 ^ (b * (inst.G.n + 1) + 1) := by
    rw [normListColor_G] at hr
    have hpow : 2 ^ (b * (inst.G.n / (M_β * D) + 1)) ≤ 2 ^ (b * (inst.G.n + 1)) :=
      Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left b hdep)
    have hlt : 2 ^ (b * (inst.G.n + 1)) < 2 ^ (b * (inst.G.n + 1) + 1) := by
      rw [pow_succ']; have := Nat.two_pow_pos (b * (inst.G.n + 1)); omega
    omega
  have h3 := length_encNat_le_of_lt_two_pow hlt2
  have hsq : (inst.G.n + 1) ^ 2 = inst.G.n ^ 2 + 2 * inst.G.n + 1 := by ring
  have hb_le : b * (inst.G.n + 1) ≤ b * (inst.G.n + 1) ^ 2 :=
    Nat.mul_le_mul_left b (by rw [sq]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hdist : (4 * K_wf + 2 * b + 32) * (inst.G.n + 1) ^ 2 =
      4 * (K_wf * (inst.G.n + 1) ^ 2) + 2 * (b * (inst.G.n + 1) ^ 2) +
        32 * (inst.G.n + 1) ^ 2 := by ring
  omega

/-- Per-round bound for `zamirIterStep` on a normalized `(1/M, Δ+1)`-bounded non-`(1/(2M), Δ)`
graph. -/
private theorem zamir_round_bound {k Δ M M_β D b e_bc e_blk e_st C₁ e₁ : ℕ}
    {μ₁ : ℝ} (hμ₁0 : 0 < μ₁) (hμ₁1 : μ₁ < 1)
    (hM_β : 4 * M * (Δ + 2) ≤ M_β) (hM : 1 ≤ M) (hD : 1 ≤ D)
    {alg₁ : ListColorInstance → Bool} {T₁ S₁ : ListColorInstance → ℕ}
    (hbd₁ : ∀ inst, (T₁ inst + S₁ inst : ℝ) ≤
      (C₁ : ℝ) * ((encListColorInstance inst).length + 1 : ℝ) ^ e₁ +
      (C₁ : ℝ) * (2 - μ₁) ^ inst.G.n)
    {K_wf : ℕ} (hK_wf : ∀ inst, inst.lists.length ≤ inst.G.n →
      (∀ l ∈ inst.lists, l.length ≤ k) →
      (encListColorInstance inst).length + 1 ≤ K_wf * (inst.G.n + 1) ^ 2) :
    let d : ℕ := Δ + 2
    let c_d : ℝ := -Real.logb 2 ((2 ^ d - 1 : ℝ) / (2 : ℝ) ^ d)
    let γ₁ : ℝ := 1 - Real.logb 2 (2 - μ₁)
    let δ_rd : ℝ := max (1 - γ₁) (1 - c_d / (4 * (M : ℝ) * (d : ℝ) ^ 2 * (D : ℝ)))
    let K_st : ℕ := 4 * K_wf + 2 * b + 32
    let eM : ℕ := max 1 (max e_st (max e_bc (max e₁ e_blk)))
    let K_rd : ℕ := (K_st + K_wf + C₁ + 8) ^ eM * (2 * C₁ + 16) + 16
    ∀ (inst : ListColorInstance) (r : ℕ),
      r ≤ 2 ^ (b * ((normListColor k inst).G.n / (M_β * D) + 1)) →
      isFracBounded M (Δ + 1) inst.G = true →
      isFracBounded (2 * M) Δ inst.G = false →
      let inst₀ := normListColor k inst
      let I_mask := greedyIS inst₀.G (exactDegMask (Δ + 1) inst₀.G)
      let sr := (zamirIterStep k Δ M_β D b alg₁)^[r] ((inst₀, I_mask), (0, false))
      let encSt := encPair (encPair encListColorInstance encBits) (encPair encNat encBool)
      (encSt sr).length ≤ K_st * (inst.G.n + 1) ^ 2 ∧
      (((encSt sr).length + 1) ^ e_st +
          zamirBranchBound k Δ M_β D b e_bc e_blk T₁ S₁ (sr.1, sr.2.1) + 1 : ℝ) ≤
        (K_rd : ℝ) * ((inst.G.n : ℝ) + 1) ^ (2 * eM) * (2 : ℝ) ^ (δ_rd * (inst.G.n : ℝ)) := by
  intro d c_d γ₁ δ_rd K_st eM K_rd inst r hr hbdd_g hnot_g inst₀ I_mask sr encSt
  have hM_β_pos : 1 ≤ M_β := le_trans (by nlinarith) hM_β
  have hd : 1 ≤ d := by omega
  have hr_pos : 0 < (2 ^ d - 1 : ℝ) / (2 : ℝ) ^ d := by
    have h2d : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by simp
        _ ≤ (2 : ℝ) ^ d := by exact_mod_cast Nat.pow_le_pow_right (by omega) hd
    exact div_pos (by linarith) (by positivity)
  have hc_d_pos : 0 < c_d := by
    dsimp only [c_d]
    have hlt : (2 ^ d - 1 : ℝ) / (2 : ℝ) ^ d < 1 := by rw [div_lt_one (by positivity)]; linarith
    have hneg : Real.logb 2 ((2 ^ d - 1 : ℝ) / (2 : ℝ) ^ d) < 0 :=
      Real.logb_neg (by norm_num) hr_pos hlt
    linarith
  have hit := zamirIterStep_iterate k Δ M_β D b alg₁ (inst₀, I_mask) r
  have hsr_eq : sr = ((inst₀, I_mask), (r, sr.2.2)) :=
    Prod.ext hit.1 (Prod.ext hit.2.1 rfl)
  have hwf0 := normListColor_wf k inst
  have hst_len : (encSt sr).length ≤ K_st * (inst.G.n + 1) ^ 2 :=
    zamirIterStep_encSt_len_le hK_wf inst r hr
  refine ⟨hst_len, ?_⟩
  let encBC := encPair (encPair encListColorInstance encBits) encNat
  have hbc_len : (encBC (sr.1, sr.2.1)).length ≤ K_st * (inst.G.n + 1) ^ 2 := by
    have h1 : (encBC (sr.1, sr.2.1)).length ≤ (encSt sr).length := by
      rw [hsr_eq]; dsimp only [encBC, encSt]
      simp only [length_encPair]; omega
    exact h1.trans hst_len
  have heM_st : e_st ≤ eM := le_trans (le_max_left _ _) (le_max_right _ _)
  have heM_bc : e_bc ≤ eM :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have heM_1 : e₁ ≤ eM :=
    le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have heM_blk : e_blk ≤ eM :=
    le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hpoly_le : ∀ (q : ℕ) (hq : q ≤ eM) (A : ℕ),
      A ≤ (K_st + K_wf + C₁ + 8) * (inst.G.n + 1) ^ 2 →
      (A : ℝ) ^ q ≤ ((K_st + K_wf + C₁ + 8 : ℕ) : ℝ) ^ eM * ((inst.G.n : ℝ) + 1) ^ (2 * eM) := by
    intro q hq A hA
    have hA_r : (A : ℝ) ≤ ((K_st + K_wf + C₁ + 8 : ℕ) : ℝ) * ((inst.G.n : ℝ) + 1) ^ 2 := by
      exact_mod_cast hA
    have hbase1 : (1 : ℝ) ≤ ((K_st + K_wf + C₁ + 8 : ℕ) : ℝ) * ((inst.G.n : ℝ) + 1) ^ 2 := by
      have : 1 ≤ (K_st + K_wf + C₁ + 8) * (inst.G.n + 1) ^ 2 := by nlinarith
      exact_mod_cast this
    calc (A : ℝ) ^ q ≤ (((K_st + K_wf + C₁ + 8 : ℕ) : ℝ) * ((inst.G.n : ℝ) + 1) ^ 2) ^ q :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hA_r q
      _ ≤ (((K_st + K_wf + C₁ + 8 : ℕ) : ℝ) * ((inst.G.n : ℝ) + 1) ^ 2) ^ eM :=
          pow_le_pow_right₀ hbase1 hq
      _ = ((K_st + K_wf + C₁ + 8 : ℕ) : ℝ) ^ eM * (((inst.G.n : ℝ) + 1) ^ 2) ^ eM :=
          mul_pow _ _ _
      _ = ((K_st + K_wf + C₁ + 8 : ℕ) : ℝ) ^ eM * ((inst.G.n : ℝ) + 1) ^ (2 * eM) := by
          rw [← pow_mul]
  have hst_p := hpoly_le e_st heM_st ((encSt sr).length + 1) (by nlinarith)
  have hbc_p := hpoly_le e_bc heM_bc ((encBC (sr.1, sr.2.1)).length + 1) (by nlinarith)
  set st := zamirWalk k Δ M_β D b sr.1.1 sr.1.2 sr.2.1
  have hsr1 : sr.1 = (inst₀, I_mask) := hit.1
  have hst_wf : (walkInducedInstance sr.1.1.G st).G.n ≤ inst.G.n ∧
      (walkInducedInstance sr.1.1.G st).lists.length = (walkInducedInstance sr.1.1.G st).G.n ∧
      (∀ l ∈ (walkInducedInstance sr.1.1.G st).lists, l.length ≤ k) := by
    have hpres_t : ∀ t,
        let st_t := (zamirWalkStep k Δ M_β D b (inst₀.G, I_mask))^[t]
          ((List.replicate inst₀.G.n true, inst₀.lists), (Nat.bits sr.2.1, true))
        st_t.1.1.length = inst₀.G.n ∧ st_t.1.2.length = inst₀.G.n ∧
        (∀ l ∈ st_t.1.2, l.length ≤ k) ∧
        (∀ v < inst₀.G.n, I_mask.getD v false = true → st_t.1.1.getD v false = true) := by
      intro t; induction t with
      | zero =>
        simp only [Function.iterate_zero_apply]
        refine ⟨by simp, by dsimp only [inst₀]; rw [hwf0.1, normListColor_G],
          fun l hl => (hwf0.2 l hl).le, fun v hv _ => ?_⟩
        rw [List.getD_eq_getElem _ false (by simp [hv]), List.getElem_replicate]
      | succ t ih =>
        obtain ⟨hA, hLt, hLwt, hIt⟩ := ih
        rw [Function.iterate_succ_apply']
        have hp := zamirWalkStep_preserves (k := k) (Δ := Δ) (M_β := M_β) (D := D) (b := b)
          (G := inst₀.G) (I_mask := I_mask) (remLen := ((zamirWalkStep k Δ M_β D b
            (inst₀.G, I_mask))^[t] _).2.1.length) hA hLt hLwt le_rfl hIt
        exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.2.1⟩
    have hst_it : st =
        (zamirWalkStep k Δ M_β D b (inst₀.G, I_mask))^[zamirMaxDepth M_β D inst₀.G.n]
          ((List.replicate inst₀.G.n true, inst₀.lists), (Nat.bits sr.2.1, true)) := by
      dsimp only [st]; rw [hsr1]; exact zamirWalk_iterate k Δ M_β D b inst₀ I_mask sr.2.1
    have hpL := hpres_t (zamirMaxDepth M_β D inst₀.G.n)
    rw [← hst_it] at hpL
    have hw := walkInducedInstance_wf (G := inst₀.G) (st := st) hpL.2.1 hpL.2.2.1
    rw [hsr1]; dsimp only
    exact ⟨hw.1.trans_eq (congrArg AdjGraph.n (normListColor_G k inst)), hw.2.1, hw.2.2⟩
  have hδ_rd_nn : 0 ≤ δ_rd := by
    have h1 : 0 ≤ 1 - γ₁ := by
      dsimp only [γ₁]
      have : 0 ≤ Real.logb 2 (2 - μ₁) := Real.logb_nonneg (by norm_num) (by linarith)
      linarith
    exact le_trans h1 (le_max_left _ _)
  have h2_drd_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (δ_rd * (inst.G.n : ℝ)) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg hδ_rd_nn (Nat.cast_nonneg _))
  have hpoly_ge1 : (1 : ℝ) ≤ ((inst.G.n : ℝ) + 1) ^ (2 * eM) :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) inst.G.n])
  have hKrd_ge : (((K_st + K_wf + C₁ + 8 : ℕ) : ℝ) ^ eM) * (2 * (C₁ : ℝ) + 16) + 16 ≤
      (K_rd : ℝ) := by
    dsimp only [K_rd]; push_cast; rfl
  dsimp only [zamirBranchBound]
  set inst' := walkInducedInstance sr.1.1.G st
  set iStar := greedyDist2IS inst'.G (walkInducedICur Δ sr.1.1.G sr.1.2 st)
  set instP := induceListColor inst' (buildBlockPerm inst'.G iStar)
  set m := bitWeight iStar
  have hbranch_le : ((if st.2.2 = true then
      if isWalkType1 M_β Δ sr.1.1.G sr.1.2 st.1.1 = true then T₁ inst' + S₁ inst'
      else if allNonempty k inst' = true then
        (2 ^ d - 1) ^ effBlocks d instP m * 2 ^ (instP.G.n - effBlocks d instP m * d) *
          ((encListColorInstance instP).length + m + 1) ^ e_blk
      else 0
    else 0 : ℕ) : ℝ) ≤
      (2 * (C₁ : ℝ) + 2) * (((K_st + K_wf + C₁ + 8 : ℕ) : ℝ) ^ eM) *
        ((inst.G.n : ℝ) + 1) ^ (2 * eM) * (2 : ℝ) ^ (δ_rd * (inst.G.n : ℝ)) := by
    split_ifs with hok_s ht1_s hne_s
    · have h1 := hbd₁ inst'
      have henc' := hK_wf inst' hst_wf.2.1.le hst_wf.2.2
      have hsq' : (inst'.G.n + 1) ^ 2 ≤ (inst.G.n + 1) ^ 2 :=
        Nat.pow_le_pow_left (Nat.succ_le_succ hst_wf.1) 2
      have hp' := hpoly_le e₁ heM_1 ((encListColorInstance inst').length + 1)
        (henc'.trans (Nat.mul_le_mul (by omega) hsq'))
      have h2m_le : (2 - μ₁) ^ inst'.G.n ≤ (2 : ℝ) ^ (δ_rd * (inst.G.n : ℝ)) := by
        have hle1 : (2 - μ₁) ^ inst'.G.n ≤ (2 - μ₁) ^ inst.G.n :=
          pow_le_pow_right₀ (by linarith) hst_wf.1
        have heq : (2 - μ₁) ^ inst.G.n = (2 : ℝ) ^ ((1 - γ₁) * (inst.G.n : ℝ)) := by
          rw [show 1 - γ₁ = Real.logb 2 (2 - μ₁) by dsimp only [γ₁]; ring]
          conv_lhs =>
            rw [← Real.rpow_logb (b := 2) (x := 2 - μ₁) (by norm_num) (by norm_num) (by linarith)]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        exact hle1.trans (heq ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)))
      have hBase_ge1 : (1 : ℝ) ≤ ((K_st + K_wf + C₁ + 8 : ℕ) : ℝ) ^ eM :=
        one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ K_st + K_wf + C₁ + 8))
      have hC1_mul_p : (C₁ : ℝ) * (((encListColorInstance inst').length + 1 : ℕ) : ℝ) ^ e₁ ≤
          (C₁ : ℝ) * (((K_st + K_wf + C₁ + 8 : ℕ) : ℝ) ^ eM) *
            ((inst.G.n : ℝ) + 1) ^ (2 * eM) * (2 : ℝ) ^ (δ_rd * (inst.G.n : ℝ)) := by
        have hA := mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg C₁)
        have hB : (C₁ : ℝ) * (((K_st + K_wf + C₁ + 8 : ℕ) : ℝ) ^ eM *
            ((inst.G.n : ℝ) + 1) ^ (2 * eM)) ≤
            (C₁ : ℝ) * (((K_st + K_wf + C₁ + 8 : ℕ) : ℝ) ^ eM *
              ((inst.G.n : ℝ) + 1) ^ (2 * eM)) * (2 : ℝ) ^ (δ_rd * (inst.G.n : ℝ)) :=
          le_mul_of_one_le_right (by positivity) h2_drd_ge1
        linarith
      have hC1_mul_e : (C₁ : ℝ) * (2 - μ₁) ^ inst'.G.n ≤
          (C₁ : ℝ) * (((K_st + K_wf + C₁ + 8 : ℕ) : ℝ) ^ eM) *
            ((inst.G.n : ℝ) + 1) ^ (2 * eM) * (2 : ℝ) ^ (δ_rd * (inst.G.n : ℝ)) := by
        have hA := mul_le_mul_of_nonneg_left h2m_le (Nat.cast_nonneg C₁)
        have hB : (1 : ℝ) ≤ (((K_st + K_wf + C₁ + 8 : ℕ) : ℝ) ^ eM) *
            ((inst.G.n : ℝ) + 1) ^ (2 * eM) :=
          one_le_mul_of_one_le_of_one_le hBase_ge1 hpoly_ge1
        calc (C₁ : ℝ) * (2 - μ₁) ^ inst'.G.n
            ≤ (C₁ : ℝ) * (2 : ℝ) ^ (δ_rd * (inst.G.n : ℝ)) := hA
          _ = 1 * ((C₁ : ℝ) * (2 : ℝ) ^ (δ_rd * (inst.G.n : ℝ))) := (one_mul _).symm
          _ ≤ ((((K_st + K_wf + C₁ + 8 : ℕ) : ℝ) ^ eM) * ((inst.G.n : ℝ) + 1) ^ (2 * eM)) *
                ((C₁ : ℝ) * (2 : ℝ) ^ (δ_rd * (inst.G.n : ℝ))) :=
              mul_le_mul_of_nonneg_right hB (by positivity)
          _ = (C₁ : ℝ) * (((K_st + K_wf + C₁ + 8 : ℕ) : ℝ) ^ eM) *
                ((inst.G.n : ℝ) + 1) ^ (2 * eM) * (2 : ℝ) ^ (δ_rd * (inst.G.n : ℝ)) := by ring
      have hnn_ex : (0 : ℝ) ≤ (((K_st + K_wf + C₁ + 8 : ℕ) : ℝ) ^ eM) *
          ((inst.G.n : ℝ) + 1) ^ (2 * eM) * (2 : ℝ) ^ (δ_rd * (inst.G.n : ℝ)) := by positivity
      have h1' : (T₁ inst' : ℝ) + (S₁ inst' : ℝ) ≤
          (C₁ : ℝ) * (((encListColorInstance inst').length + 1 : ℕ) : ℝ) ^ e₁ +
          (C₁ : ℝ) * (2 - μ₁) ^ inst'.G.n := by simpa using h1
      rw [Nat.cast_add]
      linarith
    · have hbdd0 : isFracBounded M (Δ + 1) inst₀.G = true := by rw [normListColor_G]; exact hbdd_g
      have hnot0 : isFracBounded (2 * M) Δ inst₀.G = false := by rw [normListColor_G]; exact hnot_g
      have hok0 : (zamirWalk k Δ M_β D b inst₀ I_mask sr.2.1).2.2 = true := by
        dsimp only [st] at hok_s; rwa [hsr1] at hok_s
      have hnt10 : isWalkType1 M_β Δ inst₀.G I_mask
          (zamirWalk k Δ M_β D b inst₀ I_mask sr.2.1).1.1 = false := by
        cases h : isWalkType1 M_β Δ inst₀.G I_mask
            (zamirWalk k Δ M_β D b inst₀ I_mask sr.2.1).1.1
        · rfl
        · exfalso; apply ht1_s; dsimp only [st]; rw [hsr1]; exact h
      have hdich := zamirWalk_dichotomy (k := k) (Δ := Δ) (M := M) (M_β := M_β) (D := D)
        (b := b) (idx := sr.2.1) hM_β hM hD
        (by rw [hwf0.1, normListColor_G]) (fun l hl => (hwf0.2 l hl).le) hbdd0 hnot0 hok0 hnt10
      dsimp only at hdich
      have hst_eq' : st = zamirWalk k Δ M_β D b inst₀ I_mask sr.2.1 := by
        dsimp only [st]; rw [hsr1]
      have hinst'_eq : inst' = walkInducedInstance inst₀.G
          (zamirWalk k Δ M_β D b inst₀ I_mask sr.2.1) := by
        dsimp only [inst']; rw [hsr1, hst_eq']
      have hiStar_eq : iStar = greedyDist2IS inst'.G
          (walkInducedICur Δ inst₀.G I_mask (zamirWalk k Δ M_β D b inst₀ I_mask sr.2.1)) := by
        dsimp only [iStar]; rw [hsr1, hst_eq']
      rw [← hinst'_eq, ← hiStar_eq, normListColor_G] at hdich
      obtain ⟨hn'_le, hL'_len, hLw', hiStar_len, hiStar_d2, hiStar_deg, hcard_m⟩ := hdich
      have hlay := buildBlockPerm_validBlockLayout (k := k) (d := d) hd
        hiStar_d2 hiStar_deg ((allNonempty_eq_true_iff k inst').mp hne_s)
      dsimp only at hlay
      rw [← bitWeight_eq_filter_range hiStar_len] at hlay
      obtain ⟨hperm, hvalid⟩ := hlay
      obtain ⟨hmd_le, _, _, _⟩ := validBlockLayout_iff.mp hvalid
      have heff : effBlocks d instP m = m := by
        rw [effBlocks_eq, ite_eq_left_iff]; intro h; exact absurd hmd_le h
      have hPn : instP.G.n = inst'.G.n := by
        dsimp only [instP]
        rw [induceListColor_G, induceAdjGraph_n, hperm.length_eq, List.length_range]
      have hP_wf : instP.lists.length ≤ instP.G.n ∧ ∀ l ∈ instP.lists, l.length ≤ k := by
        refine ⟨by simp [instP, induceListColor_lists, induceListColor_G, induceAdjGraph_n],
          fun l hl => ?_⟩
        dsimp only [instP] at hl; rw [induceListColor_lists, List.mem_map] at hl
        rcases hl with ⟨u, hu, rfl⟩
        have hult : u < inst'.G.n := List.mem_range.mp (hperm.subset hu)
        rw [List.getD_eq_getElem _ [] (hL'_len.symm ▸ hult)]
        exact hLw' _ (List.getElem_mem (hL'_len.symm ▸ hult))
      have hm_le : m ≤ inst.G.n :=
        (Nat.le_mul_of_pos_right m hd).trans (hmd_le.trans (hPn.symm ▸ hn'_le))
      have hencP := hK_wf instP hP_wf.1 hP_wf.2
      have hsqP : (instP.G.n + 1) ^ 2 ≤ (inst.G.n + 1) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      have hpowP := hpoly_le e_blk heM_blk ((encListColorInstance instP).length + m + 1)
        (by
          have h1 : (encListColorInstance instP).length + 1 ≤ K_wf * (inst.G.n + 1) ^ 2 :=
            hencP.trans (Nat.mul_le_mul_left K_wf hsqP)
          have h2 : m ≤ (inst.G.n + 1) ^ 2 := by
            rw [sq]
            exact hm_le.trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
          have h3 : (K_wf + 1) * (inst.G.n + 1) ^ 2 ≤
              (K_st + K_wf + C₁ + 8) * (inst.G.n + 1) ^ 2 :=
            Nat.mul_le_mul_right _ (by omega)
          calc (encListColorInstance instP).length + m + 1
              = ((encListColorInstance instP).length + 1) + m := by omega
            _ ≤ K_wf * (inst.G.n + 1) ^ 2 + (inst.G.n + 1) ^ 2 := Nat.add_le_add h1 h2
            _ = (K_wf + 1) * (inst.G.n + 1) ^ 2 := by ring
            _ ≤ (K_st + K_wf + C₁ + 8) * (inst.G.n + 1) ^ 2 := h3)
      have hblk_exp := block_rpow_le hd hmd_le (hPn.symm ▸ hn'_le)
      have hm_real : (inst.G.n : ℝ) / (4 * (M : ℝ) * (d : ℝ) ^ 2 * (D : ℝ)) ≤ (m : ℝ) := by
        have hden_pos : (0 : ℝ) < 4 * (M : ℝ) * (d : ℝ) ^ 2 * (D : ℝ) := by positivity
        rw [div_le_iff₀ hden_pos]
        have hD_step : (Δ + 1) * D + 1 ≤ d * D :=
          calc (Δ + 1) * D + 1 ≤ (Δ + 1) * D + D := by omega
            _ = d * D := by dsimp only [d]; ring
        have hnat : inst.G.n ≤ 4 * M * d ^ 2 * D * m := by
          calc inst.G.n ≤ 4 * M * d * ((Δ + 1) * D + 1) * m := hcard_m
            _ ≤ 4 * M * d * (d * D) * m :=
                Nat.mul_le_mul_right m (Nat.mul_le_mul_left (4 * M * d) hD_step)
            _ = 4 * M * d ^ 2 * D * m := by ring
        have hcast : (inst.G.n : ℝ) ≤ (4 * (M : ℝ) * (d : ℝ) ^ 2 * (D : ℝ)) * (m : ℝ) := by
          exact_mod_cast hnat
        linarith
      have hexp_le : (inst.G.n : ℝ) - c_d * (m : ℝ) ≤ δ_rd * (inst.G.n : ℝ) := by
        have h1 : c_d * ((inst.G.n : ℝ) / (4 * (M : ℝ) * (d : ℝ) ^ 2 * (D : ℝ))) ≤
            c_d * (m : ℝ) := mul_le_mul_of_nonneg_left hm_real hc_d_pos.le
        have h2 : (inst.G.n : ℝ) -
            c_d * ((inst.G.n : ℝ) / (4 * (M : ℝ) * (d : ℝ) ^ 2 * (D : ℝ))) =
            (1 - c_d / (4 * (M : ℝ) * (d : ℝ) ^ 2 * (D : ℝ))) * (inst.G.n : ℝ) := by ring
        have h3 : (1 - c_d / (4 * (M : ℝ) * (d : ℝ) ^ 2 * (D : ℝ))) * (inst.G.n : ℝ) ≤
            δ_rd * (inst.G.n : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
        linarith
      have h2_le : (((2 ^ d - 1) ^ m * 2 ^ (instP.G.n - m * d) : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (δ_rd * (inst.G.n : ℝ)) :=
        hblk_exp.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le)
      rw [heff]
      have hprod : ((((2 ^ d - 1) ^ m * 2 ^ (instP.G.n - m * d) *
          ((encListColorInstance instP).length + m + 1) ^ e_blk : ℕ) : ℝ)) =
          (((2 ^ d - 1) ^ m * 2 ^ (instP.G.n - m * d) : ℕ) : ℝ) *
          (((encListColorInstance instP).length + m + 1 : ℕ) : ℝ) ^ e_blk := by
        push_cast; ring
      rw [hprod]
      have hmul := mul_le_mul h2_le hpowP (by positivity) (by positivity)
      have hnn : (0 : ℝ) ≤ (((K_st + K_wf + C₁ + 8 : ℕ) : ℝ) ^ eM) *
          ((inst.G.n : ℝ) + 1) ^ (2 * eM) * (2 : ℝ) ^ (δ_rd * (inst.G.n : ℝ)) := by positivity
      have hcoef : (1 : ℝ) ≤ 2 * (C₁ : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) C₁]
      calc (((2 ^ d - 1) ^ m * 2 ^ (instP.G.n - m * d) : ℕ) : ℝ) *
            (((encListColorInstance instP).length + m + 1 : ℕ) : ℝ) ^ e_blk
          ≤ (2 : ℝ) ^ (δ_rd * (inst.G.n : ℝ)) *
              (((K_st + K_wf + C₁ + 8 : ℕ) : ℝ) ^ eM * ((inst.G.n : ℝ) + 1) ^ (2 * eM)) := hmul
        _ = 1 * ((((K_st + K_wf + C₁ + 8 : ℕ) : ℝ) ^ eM) *
              ((inst.G.n : ℝ) + 1) ^ (2 * eM) * (2 : ℝ) ^ (δ_rd * (inst.G.n : ℝ))) := by ring
        _ ≤ (2 * (C₁ : ℝ) + 2) * ((((K_st + K_wf + C₁ + 8 : ℕ) : ℝ) ^ eM) *
              ((inst.G.n : ℝ) + 1) ^ (2 * eM) * (2 : ℝ) ^ (δ_rd * (inst.G.n : ℝ))) :=
            mul_le_mul_of_nonneg_right hcoef hnn
        _ = (2 * (C₁ : ℝ) + 2) * (((K_st + K_wf + C₁ + 8 : ℕ) : ℝ) ^ eM) *
              ((inst.G.n : ℝ) + 1) ^ (2 * eM) * (2 : ℝ) ^ (δ_rd * (inst.G.n : ℝ)) := by ring
    · rw [Nat.cast_zero]; positivity
    · rw [Nat.cast_zero]; positivity
  have h1_le : (1 : ℝ) ≤ ((inst.G.n : ℝ) + 1) ^ (2 * eM) * (2 : ℝ) ^ (δ_rd * (inst.G.n : ℝ)) :=
    one_le_mul_of_one_le_of_one_le hpoly_ge1 h2_drd_ge1
  have hst_p' : (((encSt sr).length : ℝ) + 1) ^ e_st ≤
      ((K_st + K_wf + C₁ + 8 : ℕ) : ℝ) ^ eM * ((inst.G.n : ℝ) + 1) ^ (2 * eM) := by
    simpa using hst_p
  have hbc_p' : (((encBC (sr.1, sr.2.1)).length : ℝ) + 1) ^ e_bc ≤
      ((K_st + K_wf + C₁ + 8 : ℕ) : ℝ) ^ eM * ((inst.G.n : ℝ) + 1) ^ (2 * eM) := by
    simpa using hbc_p
  set B_nat : ℕ := if st.2.2 = true then
      if isWalkType1 M_β Δ sr.1.1.G sr.1.2 st.1.1 = true then T₁ inst' + S₁ inst'
      else if allNonempty k inst' = true then
        (2 ^ d - 1) ^ effBlocks d instP m * 2 ^ (instP.G.n - effBlocks d instP m * d) *
          ((encListColorInstance instP).length + m + 1) ^ e_blk
      else 0
    else 0
  have hnn_p : (0 : ℝ) ≤ ((K_st + K_wf + C₁ + 8 : ℕ) : ℝ) ^ eM * ((inst.G.n : ℝ) + 1) ^ (2 * eM) :=
    by positivity
  have htot_eq : (((encSt sr).length : ℝ) + 1) ^ e_st +
      ((((encBC (sr.1, sr.2.1)).length + 1) ^ e_bc + B_nat : ℕ) : ℝ) + 1 =
      (((encSt sr).length : ℝ) + 1) ^ e_st +
      (((encBC (sr.1, sr.2.1)).length : ℝ) + 1) ^ e_bc + (B_nat : ℝ) + 1 := by
    push_cast; ring
  change (((encSt sr).length : ℝ) + 1) ^ e_st +
      ((((encBC (sr.1, sr.2.1)).length + 1) ^ e_bc + B_nat : ℕ) : ℝ) + 1 ≤ _
  rw [htot_eq]
  have hst_p2 : (((encSt sr).length : ℝ) + 1) ^ e_st ≤
      ((K_st + K_wf + C₁ + 8 : ℕ) : ℝ) ^ eM * ((inst.G.n : ℝ) + 1) ^ (2 * eM) *
        (2 : ℝ) ^ (δ_rd * (inst.G.n : ℝ)) :=
    hst_p'.trans (le_mul_of_one_le_right hnn_p h2_drd_ge1)
  have hbc_p2 : (((encBC (sr.1, sr.2.1)).length : ℝ) + 1) ^ e_bc ≤
      ((K_st + K_wf + C₁ + 8 : ℕ) : ℝ) ^ eM * ((inst.G.n : ℝ) + 1) ^ (2 * eM) *
        (2 : ℝ) ^ (δ_rd * (inst.G.n : ℝ)) :=
    hbc_p'.trans (le_mul_of_one_le_right hnn_p h2_drd_ge1)
  have hB_le : (B_nat : ℝ) ≤
      (2 * (C₁ : ℝ) + 2) * (((K_st + K_wf + C₁ + 8 : ℕ) : ℝ) ^ eM) *
        ((inst.G.n : ℝ) + 1) ^ (2 * eM) * (2 : ℝ) ^ (δ_rd * (inst.G.n : ℝ)) := hbranch_le
  have hnn_M : (0 : ℝ) ≤ ((inst.G.n : ℝ) + 1) ^ (2 * eM) * (2 : ℝ) ^ (δ_rd * (inst.G.n : ℝ)) := by
    positivity
  have hK_mul : ((((K_st + K_wf + C₁ + 8 : ℕ) : ℝ) ^ eM) * (2 * (C₁ : ℝ) + 16) + 16) *
      (((inst.G.n : ℝ) + 1) ^ (2 * eM) * (2 : ℝ) ^ (δ_rd * (inst.G.n : ℝ))) ≤
      (K_rd : ℝ) * (((inst.G.n : ℝ) + 1) ^ (2 * eM) * (2 : ℝ) ^ (δ_rd * (inst.G.n : ℝ))) :=
    mul_le_mul_of_nonneg_right hKrd_ge hnn_M
  have hbase_nn : (0 : ℝ) ≤ ((K_st + K_wf + C₁ + 8 : ℕ) : ℝ) ^ eM *
      (((inst.G.n : ℝ) + 1) ^ (2 * eM) * (2 : ℝ) ^ (δ_rd * (inst.G.n : ℝ))) := by positivity
  linarith

private theorem zamir_step (k Δ M : ℕ) (hM : 1 ≤ M)
    (ih : ∀ M' : ℕ, 1 ≤ M' →
      ∃ (μ : ℝ) (alg : ListColorInstance → Bool) (T S : ListColorInstance → ℕ) (C e : ℕ),
        0 < μ ∧ μ < 1 ∧
        ComputableInO alg encListColorInstance encBool T S ∧
        (∀ inst, isFracBounded M' Δ inst.G = true →
          (alg inst = true ↔ HasListColoringAdj k inst)) ∧
        (∀ inst, alg inst = true → HasListColoringAdj k inst) ∧
        (∀ inst, (T inst + S inst : ℝ) ≤
          (C : ℝ) * ((encListColorInstance inst).length + 1 : ℝ) ^ e +
          (C : ℝ) * (2 - μ) ^ inst.G.n)) :
    ∃ (μ : ℝ) (alg : ListColorInstance → Bool) (T S : ListColorInstance → ℕ) (C e : ℕ),
      0 < μ ∧ μ < 1 ∧
      ComputableInO alg encListColorInstance encBool T S ∧
      (∀ inst, isFracBounded M (Δ + 1) inst.G = true →
        (alg inst = true ↔ HasListColoringAdj k inst)) ∧
      (∀ inst, alg inst = true → HasListColoringAdj k inst) ∧
      (∀ inst, (T inst + S inst : ℝ) ≤
        (C : ℝ) * ((encListColorInstance inst).length + 1 : ℝ) ^ e +
        (C : ℝ) * (2 - μ) ^ inst.G.n) := by
  let d : ℕ := Δ + 2
  have hd : 1 ≤ d := by omega
  let b : ℕ := max 1 k.size
  have hk_le_2b : k ≤ 2 ^ b :=
    (Nat.lt_size_self k).le.trans (Nat.pow_le_pow_right (by omega) (le_max_right 1 k.size))
  let r_d : ℝ := (2 ^ d - 1 : ℝ) / (2 : ℝ) ^ d
  have hr_pos : 0 < r_d := by
    dsimp only [r_d]
    have h2d : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by simp
        _ ≤ (2 : ℝ) ^ d := by exact_mod_cast Nat.pow_le_pow_right (by omega) hd
    exact div_pos (by linarith) (by positivity)
  let c_d : ℝ := -Real.logb 2 r_d
  have hc_d_pos : 0 < c_d := by
    dsimp only [c_d]
    have hr_lt1 : r_d < 1 := by dsimp only [r_d]; rw [div_lt_one (by positivity)]; linarith
    have hneg : Real.logb 2 r_d < 0 := Real.logb_neg (by norm_num) hr_pos hr_lt1
    linarith
  obtain ⟨M_β0, hM_β0_pos, hM_β0_div⟩ :=
    exists_nat_pos_div_le (a := (b : ℝ)) (b := c_d / (8 * (M : ℝ) * (d : ℝ) ^ 2)) (by positivity)
  let M_β : ℕ := max (4 * M * d) M_β0
  have hM_β_ge : 4 * M * (Δ + 2) ≤ M_β := le_max_left _ _
  have hM_β_pos : 1 ≤ M_β := le_trans (by nlinarith) hM_β_ge
  have hb_div_Mβ : (b : ℝ) / (M_β : ℝ) ≤ c_d / (8 * (M : ℝ) * (d : ℝ) ^ 2) :=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg b) (by exact_mod_cast hM_β0_pos)
      (by exact_mod_cast le_max_right (4 * M * d) M_β0)).trans hM_β0_div
  obtain ⟨μ₁, alg₁, T₁, S₁, C₁, e₁, hμ₁0, hμ₁1, halg₁, hcorr₁, hsnd₁, hbd₁⟩ := ih M_β hM_β_pos
  let γ₁ : ℝ := 1 - Real.logb 2 (2 - μ₁)
  have hγ₁_pos : 0 < γ₁ := by
    dsimp only [γ₁]
    have hlt : Real.logb 2 (2 - μ₁) < 1 := by
      calc Real.logb 2 (2 - μ₁) < Real.logb 2 2 :=
            Real.logb_lt_logb (by norm_num) (by linarith) (by linarith)
        _ = 1 := Real.logb_self_eq_one (by norm_num)
    linarith
  obtain ⟨D, hD_pos, hD_div⟩ :=
    exists_nat_pos_div_le (a := (b : ℝ) / (M_β : ℝ)) (b := γ₁ / 2) (by linarith)
  have hb_div_MD : (b : ℝ) / ((M_β : ℝ) * (D : ℝ)) ≤ γ₁ / 2 := by rwa [div_div] at hD_div
  obtain ⟨e_bc, e_blk, hbc_O⟩ := computableInO_zamirBranchCheck k Δ M_β D b halg₁
  obtain ⟨e_st, hst_O⟩ := computableInO_zamirIterStep k Δ M_β D b e_bc e_blk hbc_O
  let encPar := encPair encListColorInstance encBits
  let encSt := encPair encPar (encPair encNat encBool)
  have hnorm := computableInPolyTime_normListColor k
  have hG0 := computableInPolyTime_listColor_G.comp hnorm
  have hn0 := computableInPolyTime_adjGraph_n_unary.comp hG0
  have hI0 : ComputableInPolyTime
      (fun inst : ListColorInstance =>
        greedyIS (normListColor k inst).G (exactDegMask (Δ + 1) (normListColor k inst).G))
      encListColorInstance encBits :=
    computableInPolyTime_greedyIS.comp
      (hG0.prod ((computableInPolyTime_exactDegMask (Δ + 1)).comp hG0))
  have hdepth0 : ComputableInPolyTime
      (fun inst : ListColorInstance => (normListColor k inst).G.n / (M_β * D) + 1)
      encListColorInstance encUnary :=
    (unary_add' ((unary_div_const (M_β * D)).comp hn0) (const 1)).of_enc_eq fun _ => rfl
  have hN0 : ComputableInPolyTime
      (fun inst : ListColorInstance => 2 ^ (b * ((normListColor k inst).G.n / (M_β * D) + 1)))
      encListColorInstance encNat :=
    binary_two_pow.comp (unary_mul.comp ((const b).prod hdepth0))
  have hinit0 : ComputableInPolyTime
      (fun inst : ListColorInstance =>
        ((normListColor k inst,
          greedyIS (normListColor k inst).G (exactDegMask (Δ + 1) (normListColor k inst).G)),
          ((0 : ℕ), false)))
      encListColorInstance encSt :=
    (hnorm.prod hI0).prod ((const (0 : ℕ)).prod (const false))
  obtain ⟨d_N0, _, hN0_deg⟩ := hN0.exists_degree
  obtain ⟨d_in0, _, hin0_deg⟩ := hinit0.exists_degree
  obtain ⟨K_wf, _, hK_wf⟩ := encLen_wf_poly k
  let K_st : ℕ := 4 * K_wf + 2 * b + 32
  let eM : ℕ := max 1 (max e_st (max e_bc (max e₁ e_blk)))
  let e_rd : ℕ := 2 * eM
  let K_rd : ℕ := (K_st + K_wf + C₁ + 8) ^ eM * (2 * C₁ + 16) + 16
  let δ_rd : ℝ := max (1 - γ₁) (1 - c_d / (4 * (M : ℝ) * (d : ℝ) ^ 2 * (D : ℝ)))
  let δ : ℝ := max (1 - γ₁ / 2) (1 - c_d / (8 * (M : ℝ) * (d : ℝ) ^ 2 * (D : ℝ)))
  have hδ_lt : δ < 1 := by
    have : 0 < c_d / (8 * (M : ℝ) * (d : ℝ) ^ 2 * (D : ℝ)) := by positivity
    exact max_lt (by linarith) (by linarith)
  have hδ_sum : (b : ℝ) / ((M_β : ℝ) * (D : ℝ)) + δ_rd ≤ δ := by
    dsimp only [δ_rd, δ]
    rw [add_max]
    refine max_le (le_trans (by linarith) (le_max_left _ _)) (le_trans ?_ (le_max_right _ _))
    have hD_cast : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
    have hdiv := div_le_div_of_nonneg_right hb_div_Mβ hD_cast.le
    rw [div_div, div_div] at hdiv
    have hhalf : c_d / (4 * (M : ℝ) * (d : ℝ) ^ 2 * (D : ℝ)) =
        2 * (c_d / (8 * (M : ℝ) * (d : ℝ) ^ 2 * (D : ℝ))) := by ring
    linarith
  let goodRoundReal : ListColorInstance → ℝ := fun inst =>
    (K_rd : ℝ) * ((inst.G.n : ℝ) + 1) ^ e_rd * (2 : ℝ) ^ (δ_rd * (inst.G.n : ℝ))
  let Tst : (ListColorInstance × List Bool) × (ℕ × Bool) → ℕ := fun s =>
    ((encSt s).length + 1) ^ e_st + zamirBranchBound k Δ M_β D b e_bc e_blk T₁ S₁ (s.1, s.2.1) + 1
  let R_fun : ListColorInstance → ℕ := fun inst =>
    if isFracBounded M (Δ + 1) inst.G && !isFracBounded (2 * M) Δ inst.G then
      Nat.ceil (goodRoundReal inst)
    else
      listMax (fun r => Tst ((zamirIterStep k Δ M_β D b alg₁)^[r]
        ((normListColor k inst,
          greedyIS (normListColor k inst).G (exactDegMask (Δ + 1) (normListColor k inst).G)),
          (0, false))))
        (List.range (2 ^ (b * ((normListColor k inst).G.n / (M_β * D) + 1)) + 1))
  have hB_bound : ∀ inst r,
      r ≤ 2 ^ (b * ((normListColor k inst).G.n / (M_β * D) + 1)) →
      (encSt ((zamirIterStep k Δ M_β D b alg₁)^[r]
        ((normListColor k inst,
          greedyIS (normListColor k inst).G (exactDegMask (Δ + 1) (normListColor k inst).G)),
          (0, false)))).length ≤ K_st * (inst.G.n + 1) ^ 2 := fun inst r hr =>
    zamirIterStep_encSt_len_le hK_wf inst r hr
  have hround_all : ∀ inst r,
      r ≤ 2 ^ (b * ((normListColor k inst).G.n / (M_β * D) + 1)) →
      Tst ((zamirIterStep k Δ M_β D b alg₁)^[r]
        ((normListColor k inst,
          greedyIS (normListColor k inst).G (exactDegMask (Δ + 1) (normListColor k inst).G)),
          (0, false))) ≤ R_fun inst := by
    intro inst r hr
    dsimp only [R_fun]
    split_ifs with hgood
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hgood
      have hrb := zamir_round_bound (k := k) (Δ := Δ) (M := M) (M_β := M_β) (D := D) (b := b)
        (e_bc := e_bc) (e_blk := e_blk) (e_st := e_st) (alg₁ := alg₁)
        hμ₁0 hμ₁1 hM_β_ge hM hD_pos hbd₁ hK_wf inst r hr hgood.1 hgood.2
      rw [← @Nat.cast_le ℝ]
      set sr := (zamirIterStep k Δ M_β D b alg₁)^[r]
        ((normListColor k inst,
          greedyIS (normListColor k inst).G (exactDegMask (Δ + 1) (normListColor k inst).G)),
          (0, false))
      have hlhs : (Tst sr : ℝ) = (((encSt sr).length : ℝ) + 1) ^ e_st +
          (zamirBranchBound k Δ M_β D b e_bc e_blk T₁ S₁ (sr.1, sr.2.1) : ℝ) + 1 := by
        dsimp only [Tst]; push_cast; rfl
      rw [hlhs]
      have hrb' : (((encSt sr).length : ℝ) + 1) ^ e_st +
          (zamirBranchBound k Δ M_β D b e_bc e_blk T₁ S₁ (sr.1, sr.2.1) : ℝ) + 1 ≤
          goodRoundReal inst := by
        simpa only [sr, d, r_d, c_d, γ₁, δ_rd, K_st, eM, e_rd, K_rd, goodRoundReal, encSt,
          encPar] using hrb.2
      exact hrb'.trans (Nat.le_ceil (goodRoundReal inst))
    · exact le_listMax (f := fun r => Tst ((zamirIterStep k Δ M_β D b alg₁)^[r]
        ((normListColor k inst,
          greedyIS (normListColor k inst).G (exactDegMask (Δ + 1) (normListColor k inst).G)),
          (0, false)))) (List.mem_range.mpr (Nat.lt_succ_of_le hr))
  have hloop_st := ComputableInO.iterate hN0_deg.inO hin0_deg.inO hst_O
    hround_all hround_all hB_bound
  have hst_acc : ComputableInPolyTime
      (fun s : (ListColorInstance × List Bool) × (ℕ × Bool) => s.2.2) encSt encBool :=
    (snd _ _).comp (snd _ _)
  obtain ⟨d_ext, _, hext_deg⟩ := hst_acc.exists_degree
  have hloop_O := hext_deg.inO.comp hloop_st
  have hc1 := (computableInPolyTime_isFracBounded M (Δ + 1)).comp hG0
  have hc2 := (computableInPolyTime_isFracBounded (2 * M) Δ).comp hG0
  obtain ⟨d_c1, _, hc1_deg⟩ := (bool_not.comp hc1).exists_degree
  obtain ⟨d_c2, _, hc2_deg⟩ := hc2.exists_degree
  obtain ⟨d_nm, _, hnm_deg⟩ := hnorm.exists_degree
  obtain ⟨d_fl, _, hfl_deg⟩ :=
    (ComputableInPolyTime.const (α := ListColorInstance) (encIn := encListColorInstance)
      false).exists_degree
  have halg1_norm := halg₁.comp hnm_deg.inO
  have hinner_alg := ComputableInO.ite hc2_deg.inO halg1_norm hloop_O
  have halg_O : ComputableInO (zamirStepAlg k Δ M M_β D b alg₁) encListColorInstance encBool _ _ :=
    ComputableInO.ite hc1_deg.inO hfl_deg.inO hinner_alg
  let e_exp : ℕ := max (max (e_rd + 4) (2 * e₁)) (2 * d_ext)
  obtain ⟨μ, hμ0, hμ1, C_sub, hC_sub_pos, hsub⟩ := exists_subtwo_of_exp_lt_one hδ_lt e_exp
  let e_poly_top : ℕ := max (max d_c1 d_c2) (max (max d_nm d_fl) (max (max d_N0 d_in0) d_ext))
  let K_loop : ℕ := 2 ^ (b + 2) * (K_st + K_rd + (b + 2) ^ 2 + C₁ + 16) +
    (K_wf + 8) ^ e₁ * (2 * C₁ + 4) + (K_st + b + 32) ^ d_ext + 32
  let C_tot : ℕ := Nat.ceil (C_sub * (K_loop : ℝ) * 16 + 32) + 32
  obtain ⟨hcorr_top, hsnd_top⟩ :=
    zamirStepAlg_correct_and_sound hM_β_ge hM hD_pos hk_le_2b hcorr₁ hsnd₁
  refine ⟨μ, zamirStepAlg k Δ M M_β D b alg₁, _, _, C_tot, e_poly_top, hμ0, hμ1, halg_O,
    hcorr_top, hsnd_top, ?_⟩
  intro inst
  set L := (encListColorInstance inst).length + 1
  have hL_pos : 1 ≤ L := by omega
  have hL_cast : ((encListColorInstance inst).length : ℝ) + 1 = (L : ℝ) := by
    dsimp only [L]; push_cast; rfl
  have hpowL : ∀ q ≤ e_poly_top, (L ^ q : ℝ) ≤ (L : ℝ) ^ e_poly_top := fun q hq => by
    exact_mod_cast Nat.pow_le_pow_right hL_pos hq
  have hC_ge32 : (32 : ℝ) ≤ (C_tot : ℝ) := by
    dsimp only [C_tot]; push_cast
    linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil (C_sub * (K_loop : ℝ) * 16 + 32))]
  have hC_ge_K : C_sub * (K_loop : ℝ) * 16 + 32 ≤ (C_tot : ℝ) := by
    have := Nat.le_ceil (C_sub * (K_loop : ℝ) * 16 + 32)
    dsimp only [C_tot]; push_cast; linarith
  have h2m_nn : (0 : ℝ) ≤ (2 - μ) ^ inst.G.n := pow_nonneg (by linarith) _
  have hLp_nn : (0 : ℝ) ≤ (L : ℝ) ^ e_poly_top := by positivity
  have hsub_n := hsub inst.G.n
  have hδ_nn : 0 ≤ δ := by
    have h1 : 0 < 1 - γ₁ / 2 := by
      dsimp only [γ₁]
      have : 0 ≤ Real.logb 2 (2 - μ₁) := Real.logb_nonneg (by norm_num) (by linarith)
      linarith
    exact le_trans h1.le (le_max_left _ _)
  have h2δ_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (δ * (inst.G.n : ℝ)) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg hδ_nn (Nat.cast_nonneg _))
  have hpoly_n_ge1 : (1 : ℝ) ≤ ((inst.G.n : ℝ) + 1) ^ e_exp :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) inst.G.n])
  have hc1_p := hpowL d_c1 (le_trans (le_max_left _ _) (le_max_left _ _))
  have hc2_p := hpowL d_c2 (le_trans (le_max_right _ _) (le_max_left _ _))
  have hnm_p := hpowL d_nm
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hfl_p := hpowL d_fl
    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hN0_p := hpowL d_N0 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hin_p := hpowL d_in0 (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hC_L : 32 * (L : ℝ) ^ e_poly_top ≤ (C_tot : ℝ) * (L : ℝ) ^ e_poly_top :=
    mul_le_mul_of_nonneg_right hC_ge32 hLp_nn
  have hC_E : 16 * ((K_loop : ℝ) * (C_sub * (2 - μ) ^ inst.G.n)) ≤
      (C_tot : ℝ) * (2 - μ) ^ inst.G.n := by
    have h1 : 16 * ((K_loop : ℝ) * C_sub) ≤ (C_tot : ℝ) := by linarith
    calc 16 * ((K_loop : ℝ) * (C_sub * (2 - μ) ^ inst.G.n))
        = (16 * ((K_loop : ℝ) * C_sub)) * (2 - μ) ^ inst.G.n := by ring
      _ ≤ (C_tot : ℝ) * (2 - μ) ^ inst.G.n := mul_le_mul_of_nonneg_right h1 h2m_nn
  have hC_2m_nn : (0 : ℝ) ≤ (C_tot : ℝ) * (2 - μ) ^ inst.G.n := by positivity
  split_ifs with hnot1 h2
  · push_cast; rw [hL_cast]; linarith
  · have h1 := hbd₁ (normListColor k inst)
    rw [normListColor_G] at h1
    have hwf0 := normListColor_wf k inst
    have henc0 := hK_wf (normListColor k inst)
      (by rw [normListColor_G]; exact hwf0.1.le) fun l hl => (hwf0.2 l hl).le
    rw [normListColor_G] at henc0
    have hpow0 : (((encListColorInstance (normListColor k inst)).length + 1 : ℕ) : ℝ) ^ e₁ ≤
        (K_wf : ℝ) ^ e₁ * ((inst.G.n : ℝ) + 1) ^ e_exp := by
      have hbase : (((encListColorInstance (normListColor k inst)).length + 1 : ℕ) : ℝ) ≤
          (K_wf : ℝ) * ((inst.G.n : ℝ) + 1) ^ 2 := by exact_mod_cast henc0
      have hp_le : ((inst.G.n : ℝ) + 1) ^ (2 * e₁) ≤ ((inst.G.n : ℝ) + 1) ^ e_exp :=
        pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) inst.G.n])
          (le_trans (le_max_right _ _) (le_max_left _ _))
      calc _ ≤ ((K_wf : ℝ) * ((inst.G.n : ℝ) + 1) ^ 2) ^ e₁ :=
            pow_le_pow_left₀ (by positivity) hbase e₁
        _ = (K_wf : ℝ) ^ e₁ * ((inst.G.n : ℝ) + 1) ^ (2 * e₁) := by rw [mul_pow, ← pow_mul]
        _ ≤ (K_wf : ℝ) ^ e₁ * ((inst.G.n : ℝ) + 1) ^ e_exp :=
            mul_le_mul_of_nonneg_left hp_le (by positivity)
    have h2m1_le : (2 - μ₁) ^ inst.G.n ≤ (2 : ℝ) ^ (δ * (inst.G.n : ℝ)) := by
      have heq : (2 - μ₁) ^ inst.G.n = (2 : ℝ) ^ ((1 - γ₁) * (inst.G.n : ℝ)) := by
        rw [show 1 - γ₁ = Real.logb 2 (2 - μ₁) by dsimp only [γ₁]; ring]
        conv_lhs =>
          rw [← Real.rpow_logb (b := 2) (x := 2 - μ₁) (by norm_num) (by norm_num) (by linarith)]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      rw [heq]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
      have : 1 - γ₁ ≤ 1 - γ₁ / 2 := by linarith
      exact this.trans (le_max_left _ _)
    have hK_ge : (C₁ : ℝ) * (K_wf : ℝ) ^ e₁ + (C₁ : ℝ) ≤ (K_loop : ℝ) := by
      have hnat : C₁ * K_wf ^ e₁ + C₁ ≤ K_loop := by
        have h1' : K_wf ^ e₁ ≤ (K_wf + 8) ^ e₁ := Nat.pow_le_pow_left (by omega) e₁
        have h2' : 1 ≤ (K_wf + 8) ^ e₁ := Nat.one_le_pow _ _ (by omega)
        have h3' : C₁ * K_wf ^ e₁ + C₁ ≤ (K_wf + 8) ^ e₁ * (2 * C₁ + 4) := by
          calc C₁ * K_wf ^ e₁ + C₁
              ≤ C₁ * (K_wf + 8) ^ e₁ + C₁ * (K_wf + 8) ^ e₁ :=
                Nat.add_le_add (Nat.mul_le_mul_left C₁ h1') (Nat.le_mul_of_pos_right C₁ h2')
            _ = (K_wf + 8) ^ e₁ * (2 * C₁) := by ring
            _ ≤ (K_wf + 8) ^ e₁ * (2 * C₁ + 4) := Nat.mul_le_mul_left _ (by omega)
        have h4' : (K_wf + 8) ^ e₁ * (2 * C₁ + 4) ≤ K_loop := by dsimp only [K_loop]; omega
        exact h3'.trans h4'
      exact_mod_cast hnat
    have hTS1 : (T₁ (normListColor k inst) : ℝ) + (S₁ (normListColor k inst) : ℝ) ≤
        (K_loop : ℝ) * (C_sub * (2 - μ) ^ inst.G.n) := by
      have h1_c : (T₁ (normListColor k inst) : ℝ) + (S₁ (normListColor k inst) : ℝ) ≤
          (C₁ : ℝ) * (((encListColorInstance (normListColor k inst)).length + 1 : ℕ) : ℝ) ^ e₁ +
          (C₁ : ℝ) * (2 - μ₁) ^ inst.G.n := by simpa using h1
      have hA : (T₁ (normListColor k inst) : ℝ) + (S₁ (normListColor k inst) : ℝ) ≤
          ((C₁ : ℝ) * (K_wf : ℝ) ^ e₁ + (C₁ : ℝ)) *
            ((2 : ℝ) ^ (δ * (inst.G.n : ℝ)) * ((inst.G.n : ℝ) + 1) ^ e_exp) := by
        have h1' : (C₁ : ℝ) *
            (((encListColorInstance (normListColor k inst)).length + 1 : ℕ) : ℝ) ^ e₁ ≤
            ((C₁ : ℝ) * (K_wf : ℝ) ^ e₁) *
              ((2 : ℝ) ^ (δ * (inst.G.n : ℝ)) * ((inst.G.n : ℝ) + 1) ^ e_exp) := by
          have ha := mul_le_mul_of_nonneg_left hpow0 (Nat.cast_nonneg C₁)
          have hb := le_mul_of_one_le_left
            (by positivity : (0 : ℝ) ≤ ((inst.G.n : ℝ) + 1) ^ e_exp) h2δ_ge1
          have hc := mul_le_mul_of_nonneg_left hb
            (by positivity : (0 : ℝ) ≤ (C₁ : ℝ) * (K_wf : ℝ) ^ e₁)
          linarith
        have h2' : (C₁ : ℝ) * (2 - μ₁) ^ inst.G.n ≤
            (C₁ : ℝ) * ((2 : ℝ) ^ (δ * (inst.G.n : ℝ)) * ((inst.G.n : ℝ) + 1) ^ e_exp) := by
          have ha := mul_le_mul_of_nonneg_left h2m1_le (Nat.cast_nonneg C₁)
          have hb := le_mul_of_one_le_right
            (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (δ * (inst.G.n : ℝ))) hpoly_n_ge1
          have hc := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg C₁)
          linarith
        linarith
      exact hA.trans (mul_le_mul hK_ge hsub_n (by positivity) (Nat.cast_nonneg _))
    have hK_sub_nn : (0 : ℝ) ≤ (K_loop : ℝ) * (C_sub * (2 - μ) ^ inst.G.n) := by positivity
    push_cast; rw [hL_cast]
    linarith
  · have hbdd_g : isFracBounded M (Δ + 1) inst.G = true := by
      rw [normListColor_G] at hnot1
      cases h : isFracBounded M (Δ + 1) inst.G with
      | false => exfalso; exact hnot1 (by simp [h])
      | true => rfl
    have hnot_g : isFracBounded (2 * M) Δ inst.G = false := by
      dsimp only [Function.comp_apply] at h2
      rw [normListColor_G] at h2
      cases h : isFracBounded (2 * M) Δ inst.G with
      | false => rfl
      | true => exact absurd h h2
    have hgood : (isFracBounded M (Δ + 1) inst.G && !isFracBounded (2 * M) Δ inst.G) = true := by
      simp [hbdd_g, hnot_g]
    have hR_le : (R_fun inst : ℝ) ≤ goodRoundReal inst + 1 := by
      have hR_eq : R_fun inst = Nat.ceil (goodRoundReal inst) := by
        dsimp only [R_fun]; simp [hgood]
      rw [hR_eq]
      exact (Nat.ceil_lt_add_one (by dsimp only [goodRoundReal]; positivity)).le
    set N := 2 ^ (b * ((normListColor k inst).G.n / (M_β * D) + 1))
    have hN_real : (N : ℝ) + 1 ≤ (2 : ℝ) ^ (b + 1) *
        (2 : ℝ) ^ (((b : ℝ) / ((M_β : ℝ) * (D : ℝ))) * (inst.G.n : ℝ)) := by
      have hdep_r : ((inst.G.n / (M_β * D) + 1 : ℕ) : ℝ) ≤
          (inst.G.n : ℝ) / ((M_β : ℝ) * (D : ℝ)) + 1 := by
        have h1 : ((inst.G.n / (M_β * D) : ℕ) : ℝ) ≤ (inst.G.n : ℝ) / ((M_β : ℝ) * (D : ℝ)) := by
          have hmul : (inst.G.n / (M_β * D)) * (M_β * D) ≤ inst.G.n := Nat.div_mul_le_self _ _
          have hpos : (0 : ℝ) < (M_β : ℝ) * (D : ℝ) := by positivity
          rw [le_div_iff₀ hpos]; exact_mod_cast hmul
        push_cast; linarith
      have hN_le : (N : ℝ) ≤ (2 : ℝ) ^ b *
          (2 : ℝ) ^ (((b : ℝ) / ((M_β : ℝ) * (D : ℝ))) * (inst.G.n : ℝ)) := by
        dsimp only [N]
        rw [normListColor_G, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
          ← Real.rpow_natCast (2 : ℝ) b, ← Real.rpow_add (by norm_num)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hmul := mul_le_mul_of_nonneg_left hdep_r (Nat.cast_nonneg b)
        have heq : (b : ℝ) * ((inst.G.n : ℝ) / ((M_β : ℝ) * (D : ℝ)) + 1) =
            (b : ℝ) + (b : ℝ) / ((M_β : ℝ) * (D : ℝ)) * (inst.G.n : ℝ) := by ring
        have hcast : ((b * (inst.G.n / (M_β * D) + 1) : ℕ) : ℝ) =
            (b : ℝ) * ((inst.G.n / (M_β * D) + 1 : ℕ) : ℝ) := by push_cast; rfl
        linarith
      have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ b *
          (2 : ℝ) ^ (((b : ℝ) / ((M_β : ℝ) * (D : ℝ))) * (inst.G.n : ℝ)) :=
        one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.one_le_two_pow)
          (Real.one_le_rpow (by norm_num) (by positivity))
      rw [pow_succ]; linarith
    have hN_len : (encNat N).length ≤ b * (inst.G.n + 1) + 1 := by
      have hdep : inst.G.n / (M_β * D) + 1 ≤ inst.G.n + 1 :=
        Nat.succ_le_succ (Nat.div_le_self inst.G.n (M_β * D))
      have hlt : N < 2 ^ (b * (inst.G.n + 1) + 1) := by
        dsimp only [N]; rw [normListColor_G]
        have h1 : 2 ^ (b * (inst.G.n / (M_β * D) + 1)) ≤ 2 ^ (b * (inst.G.n + 1)) :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left b hdep)
        have h2 : 2 ^ (b * (inst.G.n + 1)) < 2 ^ (b * (inst.G.n + 1) + 1) := by
          rw [pow_succ']; have := Nat.two_pow_pos (b * (inst.G.n + 1)); omega
        omega
      exact length_encNat_le_of_lt_two_pow hlt
    have hfin_len := hB_bound inst N le_rfl
    have hδ_rd_nn : 0 ≤ δ_rd := by
      have h1 : 0 ≤ 1 - γ₁ := by
        dsimp only [γ₁]
        have : 0 ≤ Real.logb 2 (2 - μ₁) := Real.logb_nonneg (by norm_num) (by linarith)
        linarith
      exact le_trans h1 (le_max_left _ _)
    have h2_drd_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (δ_rd * (inst.G.n : ℝ)) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg hδ_rd_nn (Nat.cast_nonneg _))
    have hnr_ge1 : (1 : ℝ) ≤ (inst.G.n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) inst.G.n]
    have hB_r : ((K_st * (inst.G.n + 1) ^ 2 : ℕ) : ℝ) ≤
        (K_st : ℝ) * ((inst.G.n : ℝ) + 1) ^ (e_rd + 4) * (2 : ℝ) ^ (δ_rd * (inst.G.n : ℝ)) := by
      have hp : ((inst.G.n : ℝ) + 1) ^ 2 ≤ ((inst.G.n : ℝ) + 1) ^ (e_rd + 4) :=
        pow_le_pow_right₀ hnr_ge1 (by omega)
      push_cast
      exact (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)).trans
        (le_mul_of_one_le_right (by positivity) h2_drd_ge1)
    have hNsq_r : (((encNat N).length + 1 : ℕ) : ℝ) ^ 2 ≤
        ((b + 2 : ℕ) : ℝ) ^ 2 * ((inst.G.n : ℝ) + 1) ^ (e_rd + 4) *
          (2 : ℝ) ^ (δ_rd * (inst.G.n : ℝ)) := by
      have h1 : (((encNat N).length + 1 : ℕ) : ℝ) ≤ ((b + 2 : ℕ) : ℝ) * ((inst.G.n : ℝ) + 1) := by
        have : (encNat N).length + 1 ≤ (b + 2) * (inst.G.n + 1) := by
          rw [Nat.add_mul]; omega
        exact_mod_cast this
      have h2 : (((encNat N).length + 1 : ℕ) : ℝ) ^ 2 ≤
          ((b + 2 : ℕ) : ℝ) ^ 2 * ((inst.G.n : ℝ) + 1) ^ 2 := by
        calc _ ≤ (((b + 2 : ℕ) : ℝ) * ((inst.G.n : ℝ) + 1)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h1 2
          _ = ((b + 2 : ℕ) : ℝ) ^ 2 * ((inst.G.n : ℝ) + 1) ^ 2 := mul_pow _ _ _
      have hp : ((inst.G.n : ℝ) + 1) ^ 2 ≤ ((inst.G.n : ℝ) + 1) ^ (e_rd + 4) :=
        pow_le_pow_right₀ hnr_ge1 (by omega)
      exact (h2.trans (mul_le_mul_of_nonneg_left hp (by positivity))).trans
        (le_mul_of_one_le_right (by positivity) h2_drd_ge1)
    have hgood_r : goodRoundReal inst + 1 ≤
        ((K_rd + 1 : ℕ) : ℝ) * ((inst.G.n : ℝ) + 1) ^ (e_rd + 4) *
          (2 : ℝ) ^ (δ_rd * (inst.G.n : ℝ)) := by
      dsimp only [goodRoundReal]
      have hp : ((inst.G.n : ℝ) + 1) ^ e_rd ≤ ((inst.G.n : ℝ) + 1) ^ (e_rd + 4) :=
        pow_le_pow_right₀ hnr_ge1 (by omega)
      have h1 : (1 : ℝ) ≤ ((inst.G.n : ℝ) + 1) ^ (e_rd + 4) * (2 : ℝ) ^ (δ_rd * (inst.G.n : ℝ)) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hnr_ge1) h2_drd_ge1
      push_cast
      have h2 := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg K_rd)
      have h3 := mul_le_mul_of_nonneg_right h2
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (δ_rd * (inst.G.n : ℝ)))
      linarith
    have hinner_sum : (R_fun inst : ℝ) + (K_st : ℝ) * ((inst.G.n : ℝ) + 1) ^ 2 +
        (((encNat N).length : ℝ) + 1) ^ 2 ≤
        ((K_st + K_rd + (b + 2) ^ 2 + 2 : ℕ) : ℝ) * ((inst.G.n : ℝ) + 1) ^ (e_rd + 4) *
          (2 : ℝ) ^ (δ_rd * (inst.G.n : ℝ)) := by
      have hpos_m : (0 : ℝ) ≤ ((inst.G.n : ℝ) + 1) ^ (e_rd + 4) *
          (2 : ℝ) ^ (δ_rd * (inst.G.n : ℝ)) := by positivity
      push_cast at hB_r hNsq_r hgood_r ⊢; linarith
    have hprod_loop : ((N : ℝ) + 1) *
        ((R_fun inst : ℝ) + (K_st : ℝ) * ((inst.G.n : ℝ) + 1) ^ 2 +
          (((encNat N).length : ℝ) + 1) ^ 2) ≤
        (2 : ℝ) ^ (b + 1) * ((K_st + K_rd + (b + 2) ^ 2 + 2 : ℕ) : ℝ) *
          ((2 : ℝ) ^ (δ * (inst.G.n : ℝ)) * ((inst.G.n : ℝ) + 1) ^ e_exp) := by
      have hmul := mul_le_mul hN_real hinner_sum (by positivity) (by positivity)
      have hexp : (2 : ℝ) ^ (((b : ℝ) / ((M_β : ℝ) * (D : ℝ))) * (inst.G.n : ℝ)) *
          (2 : ℝ) ^ (δ_rd * (inst.G.n : ℝ)) ≤ (2 : ℝ) ^ (δ * (inst.G.n : ℝ)) := by
        rw [← Real.rpow_add (by norm_num)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right hδ_sum (Nat.cast_nonneg _)
      have hp_exp : ((inst.G.n : ℝ) + 1) ^ (e_rd + 4) ≤ ((inst.G.n : ℝ) + 1) ^ e_exp :=
        pow_le_pow_right₀ hnr_ge1 (le_trans (le_max_left _ _) (le_max_left _ _))
      calc ((N : ℝ) + 1) * _ ≤ _ := hmul
        _ = (2 : ℝ) ^ (b + 1) * ((K_st + K_rd + (b + 2) ^ 2 + 2 : ℕ) : ℝ) *
              (((2 : ℝ) ^ (((b : ℝ) / ((M_β : ℝ) * (D : ℝ))) * (inst.G.n : ℝ)) *
                (2 : ℝ) ^ (δ_rd * (inst.G.n : ℝ))) * ((inst.G.n : ℝ) + 1) ^ (e_rd + 4)) := by
            ring
        _ ≤ (2 : ℝ) ^ (b + 1) * ((K_st + K_rd + (b + 2) ^ 2 + 2 : ℕ) : ℝ) *
              ((2 : ℝ) ^ (δ * (inst.G.n : ℝ)) * ((inst.G.n : ℝ) + 1) ^ e_exp) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hexp hp_exp (by positivity) (by positivity))
              (by positivity)
    set srN := (zamirIterStep k Δ M_β D b alg₁)^[N]
      ((normListColor k inst,
        greedyIS (normListColor k inst).G (exactDegMask (Δ + 1) (normListColor k inst).G)),
        (0, false))
    have hext_r : (((encSt srN).length : ℝ) + 1) ^ d_ext ≤
        ((K_st + 1 : ℕ) : ℝ) ^ d_ext * ((inst.G.n : ℝ) + 1) ^ (2 * d_ext) := by
      have h1 : (((encSt srN).length : ℝ) + 1) ≤
          ((K_st + 1 : ℕ) : ℝ) * ((inst.G.n : ℝ) + 1) ^ 2 := by
        have : (encSt srN).length + 1 ≤ (K_st + 1) * (inst.G.n + 1) ^ 2 := by
          have hsq1 : 1 ≤ (inst.G.n + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
          rw [Nat.add_mul, one_mul]; omega
        exact_mod_cast this
      calc _ ≤ (((K_st + 1 : ℕ) : ℝ) * ((inst.G.n : ℝ) + 1) ^ 2) ^ d_ext :=
            pow_le_pow_left₀ (by positivity) h1 d_ext
        _ = ((K_st + 1 : ℕ) : ℝ) ^ d_ext * ((inst.G.n : ℝ) + 1) ^ (2 * d_ext) := by
            rw [mul_pow, ← pow_mul]
    have hK_ext : ((K_st + 1 : ℕ) : ℝ) ^ d_ext * ((inst.G.n : ℝ) + 1) ^ (2 * d_ext) ≤
        (K_loop : ℝ) * ((2 : ℝ) ^ (δ * (inst.G.n : ℝ)) * ((inst.G.n : ℝ) + 1) ^ e_exp) := by
      have h1 : ((K_st + 1 : ℕ) : ℝ) ^ d_ext ≤ (K_loop : ℝ) := by
        have hle : (K_st + 1) ^ d_ext ≤ (K_st + b + 32) ^ d_ext :=
          Nat.pow_le_pow_left (by omega) d_ext
        have : (K_st + b + 32) ^ d_ext ≤ K_loop := by dsimp only [K_loop]; omega
        exact_mod_cast hle.trans this
      have h2 : ((inst.G.n : ℝ) + 1) ^ (2 * d_ext) ≤
          (2 : ℝ) ^ (δ * (inst.G.n : ℝ)) * ((inst.G.n : ℝ) + 1) ^ e_exp := by
        have hp : ((inst.G.n : ℝ) + 1) ^ (2 * d_ext) ≤ ((inst.G.n : ℝ) + 1) ^ e_exp :=
          pow_le_pow_right₀ hnr_ge1 (le_max_right _ _)
        exact hp.trans (le_mul_of_one_le_left (by positivity) h2δ_ge1)
      exact mul_le_mul h1 h2 (by positivity) (Nat.cast_nonneg _)
    have hcoeff : (2 : ℝ) ^ (b + 1) * ((K_st + K_rd + (b + 2) ^ 2 + 2 : ℕ) : ℝ) ≤
        (K_loop : ℝ) := by
      have h1 : 2 ^ (b + 1) * (K_st + K_rd + (b + 2) ^ 2 + 2) ≤ K_loop := by
        have h2le : 2 ^ (b + 1) ≤ 2 ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        have hm := Nat.mul_le_mul h2le (by omega : K_st + K_rd + (b + 2) ^ 2 + 2 ≤
          K_st + K_rd + (b + 2) ^ 2 + C₁ + 16)
        dsimp only [K_loop]; omega
      exact_mod_cast h1
    have hN_len_r : ((encNat N).length : ℝ) ≤ (((encNat N).length : ℝ) + 1) ^ 2 := by
      have : (encNat N).length ≤ ((encNat N).length + 1) ^ 2 := by
        rw [sq]; exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      exact_mod_cast this
    have h1_le_N : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have hsum_nn : (0 : ℝ) ≤ (R_fun inst : ℝ) + (K_st : ℝ) * ((inst.G.n : ℝ) + 1) ^ 2 +
        (((encNat N).length : ℝ) + 1) ^ 2 := by positivity
    have hspace_le : (R_fun inst : ℝ) + (K_st : ℝ) * ((inst.G.n : ℝ) + 1) ^ 2 +
        ((encNat N).length : ℝ) ≤
        ((N : ℝ) + 1) * ((R_fun inst : ℝ) + (K_st : ℝ) * ((inst.G.n : ℝ) + 1) ^ 2 +
          (((encNat N).length : ℝ) + 1) ^ 2) :=
      (by linarith : _ ≤ (R_fun inst : ℝ) + (K_st : ℝ) * ((inst.G.n : ℝ) + 1) ^ 2 +
        (((encNat N).length : ℝ) + 1) ^ 2).trans (le_mul_of_one_le_left hsum_nn h1_le_N)
    have hloop_sub : ((N : ℝ) + 1) *
        ((R_fun inst : ℝ) + (K_st : ℝ) * ((inst.G.n : ℝ) + 1) ^ 2 +
          (((encNat N).length : ℝ) + 1) ^ 2) ≤
        (K_loop : ℝ) * (C_sub * (2 - μ) ^ inst.G.n) := by
      have h1 := hprod_loop.trans
        (mul_le_mul_of_nonneg_right hcoeff (by positivity))
      exact h1.trans (mul_le_mul_of_nonneg_left hsub_n (Nat.cast_nonneg _))
    have hext_sub : (((encSt ((zamirIterStep k Δ M_β D b alg₁)^[N]
        ((normListColor k inst,
          greedyIS (normListColor k inst).G (exactDegMask (Δ + 1) (normListColor k inst).G)),
          (0, false)))).length : ℝ) + 1) ^ d_ext ≤
        (K_loop : ℝ) * (C_sub * (2 - μ) ^ inst.G.n) :=
      (hext_r.trans hK_ext).trans (mul_le_mul_of_nonneg_left hsub_n (Nat.cast_nonneg _))
    have hK_sub_nn : (0 : ℝ) ≤ (K_loop : ℝ) * (C_sub * (2 - μ) ^ inst.G.n) := by positivity
    push_cast; rw [hL_cast]
    linarith

/-! ### Induction over `Δ` and main `thm:zamir` theorem -/

/-- Inductive form of Zamir's Theorem 5: for every `k, Δ : ℕ` and `1 ≤ M`, there is `μ ∈ (0, 1)`
and a multi-tape TM deciding `HasListColoringAdj k` on `(1/M, Δ)`-bounded graphs in time and space
`O((encLen + 1)^e + (2 - μ)^n)`, and always sound on arbitrary inputs. -/
theorem zamir_induction (k Δ M : ℕ) (hM : 1 ≤ M) :
    ∃ (μ : ℝ) (alg : ListColorInstance → Bool) (T S : ListColorInstance → ℕ) (C e : ℕ),
      0 < μ ∧ μ < 1 ∧
      ComputableInO alg encListColorInstance encBool T S ∧
      (∀ inst, isFracBounded M Δ inst.G = true → (alg inst = true ↔ HasListColoringAdj k inst)) ∧
      (∀ inst, alg inst = true → HasListColoringAdj k inst) ∧
      (∀ inst, (T inst + S inst : ℝ) ≤
        (C : ℝ) * ((encListColorInstance inst).length + 1 : ℝ) ^ e +
        (C : ℝ) * (2 - μ) ^ inst.G.n) := by
  induction Δ generalizing M with
  | zero =>
    obtain ⟨μ, alg, T, S, C, e, h⟩ := zamir_base k M hM
    exact ⟨μ, alg, T, S, C, e, h⟩
  | succ Δ ih => exact zamir_step k Δ M hM ih

/-- Promise problem for `k`-list coloring on `(α, Δ)`-bounded `n`-vertex adjacency graphs. -/
@[expose]
def kListColorPromise (k Δ : ℕ) (α : ℝ) : PromiseProblem (KListColorInput k) where
  yes := {x | IsAlphaDeltaBounded x.G.toSimpleGraph α Δ ∧
    HasListColoringAdj k x.toListColorInstance}
  no := {x | IsAlphaDeltaBounded x.G.toSimpleGraph α Δ ∧
    ¬ HasListColoringAdj k x.toListColorInstance}
  disjoint := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2

/-- **Theorem 5 of Zamir (2021)** (`thm:zamir`, `main.tex:212-220`):
for every fixed `k, Δ : ℕ` and `α > 0`, there exists `μ ∈ (0, 1)` such that `k`-List Coloring on
`(α, Δ)`-bounded `n`-vertex graphs can be solved deterministically in time `O((2 - μ)^n)`. -/
theorem theorem_zamir (k Δ : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧
      SolvesPromiseInTimeO (kListColorPromise k Δ α) (encKListColorInput k)
        (fun x => (2 - μ) ^ x.G.n) := by
  obtain ⟨M, hM, hM_inv⟩ := exists_nat_pos_div_le (a := (1 : ℝ)) hα
  obtain ⟨μ₀, alg, T, S, C, e, hμ₀0, hμ₀1, halg, hcorr, _, hbd⟩ := zamir_induction k Δ M hM
  have h2m_lt2 : 2 - μ₀ < 2 := by linarith
  have hδ : Real.logb 2 (2 - μ₀) < 1 := by
    calc Real.logb 2 (2 - μ₀) < Real.logb 2 2 :=
          Real.logb_lt_logb (by norm_num) (by linarith) h2m_lt2
      _ = 1 := Real.logb_self_eq_one (by norm_num)
  let e_fin := max (2 * e) 2
  obtain ⟨μ, hμ0, hμ1, C_sub, hC_sub_pos, hsub⟩ :=
    exists_subtwo_of_exp_lt_one (max_lt hδ (by norm_num : (0 : ℝ) < 1)) e_fin
  refine ⟨μ, hμ0, hμ1, fun x => alg x.toListColorInstance, ?_, ?_⟩
  · constructor
    · intro x ⟨hbdd, hcol⟩
      have hf : isFracBounded M Δ x.toListColorInstance.G = true := by
        rw [KListColorInput.toListColorInstance_G]
        exact isFracBounded_of_isAlphaDeltaBounded hM hM_inv hbdd
      exact (hcorr x.toListColorInstance hf).mpr hcol
    · intro x ⟨hbdd, hncol⟩
      have hf : isFracBounded M Δ x.toListColorInstance.G = true := by
        rw [KListColorInput.toListColorInstance_G]
        exact isFracBounded_of_isAlphaDeltaBounded hM hM_inv hbdd
      cases h : alg x.toListColorInstance
      · exact h
      · exact absurd ((hcorr x.toListColorInstance hf).mp h) hncol
  · have halg_K : ComputableInO (fun x : KListColorInput k => alg x.toListColorInstance)
        (encKListColorInput k) encBool
        (fun x => (encKListColorInput k x).length + T x.toListColorInstance)
        (fun x => (encKListColorInput k x).length + S x.toListColorInstance) :=
      halg.comp (ComputableInO.of_eq fun x => (encKListColorInput_apply x).symm)
    obtain ⟨K_wf, _, hK_wf⟩ := encLen_wf_poly k
    let C_fin : ℕ := Nat.ceil (C_sub * ((C : ℝ) * (K_wf : ℝ) ^ e + (C : ℝ) + (K_wf : ℝ) + 4)) + 4
    have htime : ComputableInTimeO (fun x : KListColorInput k => alg x.toListColorInstance)
        (encKListColorInput k) encBool (fun x => (C_fin : ℝ) * (2 - μ) ^ x.G.n) := by
      refine ComputableInTimeO.of_computableInO halg_K fun x => ?_
      have hlen := hK_wf x.toListColorInstance
        (by rw [KListColorInput.toListColorInstance_lists, KListColorInput.toListColorInstance_G]
            exact x.lists_length.le)
        (fun l hl =>
          (x.lists_width l (by rwa [KListColorInput.toListColorInstance_lists] at hl)).le)
      rw [KListColorInput.toListColorInstance_G] at hlen
      have hbdx := hbd x.toListColorInstance; rw [KListColorInput.toListColorInstance_G] at hbdx
      have hnr1 : (1 : ℝ) ≤ (x.G.n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) x.G.n]
      have hpow_enc : (((encListColorInstance x.toListColorInstance).length + 1 : ℕ) : ℝ) ^ e ≤
          (K_wf : ℝ) ^ e * ((x.G.n : ℝ) + 1) ^ e_fin := by
        have h1 : (((encListColorInstance x.toListColorInstance).length + 1 : ℕ) : ℝ) ≤
            (K_wf : ℝ) * ((x.G.n : ℝ) + 1) ^ 2 := by exact_mod_cast hlen
        have hp2 : ((x.G.n : ℝ) + 1) ^ (2 * e) ≤ ((x.G.n : ℝ) + 1) ^ e_fin :=
          pow_le_pow_right₀ hnr1 (le_max_left _ _)
        calc _ ≤ ((K_wf : ℝ) * ((x.G.n : ℝ) + 1) ^ 2) ^ e := pow_le_pow_left₀ (by positivity) h1 e
          _ = (K_wf : ℝ) ^ e * ((x.G.n : ℝ) + 1) ^ (2 * e) := by rw [mul_pow, ← pow_mul]
          _ ≤ (K_wf : ℝ) ^ e * ((x.G.n : ℝ) + 1) ^ e_fin :=
              mul_le_mul_of_nonneg_left hp2 (by positivity)
      have h2m_le : (2 - μ₀) ^ x.G.n ≤
          (2 : ℝ) ^ (max (Real.logb 2 (2 - μ₀)) 0 * (x.G.n : ℝ)) := by
        have heq : (2 - μ₀) ^ x.G.n = (2 : ℝ) ^ (Real.logb 2 (2 - μ₀) * (x.G.n : ℝ)) := by
          conv_lhs =>
            rw [← Real.rpow_logb (b := 2) (x := 2 - μ₀) (by norm_num) (by norm_num) (by linarith)]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        exact heq ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
      have h1_le_2m : (1 : ℝ) ≤ (2 : ℝ) ^ (max (Real.logb 2 (2 - μ₀)) 0 * (x.G.n : ℝ)) :=
        Real.one_le_rpow (by norm_num) (mul_nonneg (le_max_right _ _) (Nat.cast_nonneg _))
      have hlen_le_poly : ((encKListColorInput k x).length : ℝ) ≤
          (K_wf : ℝ) * ((x.G.n : ℝ) + 1) ^ e_fin := by
        rw [encKListColorInput_apply]
        have hlen' : ((encListColorInstance x.toListColorInstance).length : ℝ) ≤
            (K_wf : ℝ) * ((x.G.n : ℝ) + 1) ^ 2 := by
          have : ((encListColorInstance x.toListColorInstance).length + 1 : ℝ) ≤
              (K_wf : ℝ) * ((x.G.n : ℝ) + 1) ^ 2 := by exact_mod_cast hlen
          linarith
        exact hlen'.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hnr1 (le_max_right _ _)) (Nat.cast_nonneg _))
      set M_env := (2 : ℝ) ^ (max (Real.logb 2 (2 - μ₀)) 0 * (x.G.n : ℝ)) *
        ((x.G.n : ℝ) + 1) ^ e_fin
      have hM_ge_poly : ((x.G.n : ℝ) + 1) ^ e_fin ≤ M_env :=
        le_mul_of_one_le_left (by positivity) h1_le_2m
      have hM_ge_exp : (2 - μ₀) ^ x.G.n ≤ M_env :=
        h2m_le.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hnr1))
      have hT_le : ((encKListColorInput k x).length : ℝ) + (T x.toListColorInstance : ℝ) ≤
          ((C : ℝ) * (K_wf : ℝ) ^ e + (C : ℝ) + (K_wf : ℝ)) * M_env := by
        have hS_nn : (0 : ℝ) ≤ (S x.toListColorInstance : ℝ) := Nat.cast_nonneg _
        have hbdx' : (T x.toListColorInstance : ℝ) + (S x.toListColorInstance : ℝ) ≤
            (C : ℝ) * (((encListColorInstance x.toListColorInstance).length + 1 : ℕ) : ℝ) ^ e +
            (C : ℝ) * (2 - μ₀) ^ x.G.n := by simpa using hbdx
        have h1 := mul_le_mul_of_nonneg_left hpow_enc (Nat.cast_nonneg C)
        have h2 : (C : ℝ) * ((K_wf : ℝ) ^ e * ((x.G.n : ℝ) + 1) ^ e_fin) ≤
            (C : ℝ) * (K_wf : ℝ) ^ e * M_env := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hM_ge_poly (by positivity)) (Nat.cast_nonneg C)
        have h3 := mul_le_mul_of_nonneg_left hM_ge_exp (Nat.cast_nonneg C)
        have h4 := hlen_le_poly.trans (mul_le_mul_of_nonneg_left hM_ge_poly (Nat.cast_nonneg _))
        linarith
      have hC_fin_ge : C_sub * ((C : ℝ) * (K_wf : ℝ) ^ e + (C : ℝ) + (K_wf : ℝ) + 4) ≤
          (C_fin : ℝ) := by
        have := Nat.le_ceil (C_sub * ((C : ℝ) * (K_wf : ℝ) ^ e + (C : ℝ) + (K_wf : ℝ) + 4))
        dsimp only [C_fin]; push_cast; linarith
      have h2m_nn : (0 : ℝ) ≤ (2 - μ) ^ x.G.n := pow_nonneg (by linarith) _
      calc (((encKListColorInput k x).length + T x.toListColorInstance : ℕ) : ℝ)
          = ((encKListColorInput k x).length : ℝ) + (T x.toListColorInstance : ℝ) := by
              push_cast; rfl
        _ ≤ ((C : ℝ) * (K_wf : ℝ) ^ e + (C : ℝ) + (K_wf : ℝ)) * M_env := hT_le
        _ ≤ ((C : ℝ) * (K_wf : ℝ) ^ e + (C : ℝ) + (K_wf : ℝ) + 4) * (C_sub * (2 - μ) ^ x.G.n) := by
            have := mul_le_mul_of_nonneg_left (hsub x.G.n) (by positivity :
              (0 : ℝ) ≤ (C : ℝ) * (K_wf : ℝ) ^ e + (C : ℝ) + (K_wf : ℝ) + 4)
            have hM_nn : (0 : ℝ) ≤ M_env := by positivity
            linarith
        _ = C_sub * ((C : ℝ) * (K_wf : ℝ) ^ e + (C : ℝ) + (K_wf : ℝ) + 4) * (2 - μ) ^ x.G.n := by
            ring
        _ ≤ (C_fin : ℝ) * (2 - μ) ^ x.G.n := mul_le_mul_of_nonneg_right hC_fin_ge h2m_nn
    exact htime.mono C_fin (fun x => le_add_of_nonneg_right (Nat.cast_nonneg _))
      (fun x => pow_nonneg (by linarith) _)

end Papers.arxiv_2607_27159
