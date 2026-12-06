module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Lauerbach, Konstanty
   Junosza-Szaniawski, Marie Diana Sieper, Alexander Wolff, "The Parameterized Complexity of
   Coloring Mixed Graphs", arXiv:2604.15274, https://arxiv.org/abs/2604.15274. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15274.TractabilityTwDPJoin

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Ring

/-!
# Complexity Certificates for `bvProjectAndLift` (`arXiv:2604.15274`)

This module proves linear-in-table-size `ComputableInO` time and space certificates for the three
phases (`bvProjectPhase`, `bvLiftPhase`, `bvAlignPhase`) and their composition `bvProjectAndLift`,
under standard Lean axioms.

## Main results

* `Papers.«arxiv-2604.15274».computableInO_bvProjectAndLift`: `bvProjectAndLift k Bc Bt tab` runs
  in `O((k ^ |Bc| + k ^ |Bt| + |tab| + 1) · (k + |enc Bc| + |enc Bt| + 1) ^ D)` time and space.
-/

public section

namespace Papers.arxiv_2604_15274

open Cslib.Complexity PaperLib Turing.MultiTapeTM

private theorem computableInO_bvProjectPhase :
    ∃ D : ℕ, ComputableInO
      (fun q : ((ℕ × List ℕ) × List ℕ) × List Bool ↦
        bvProjectPhase q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary (encList encNat)) (encList encNat)) encBits)
      (encPair (encList encNat) encBits)
      (fun q ↦ (q.1.1.1 ^ q.1.1.2.length + q.2.length + 1) *
        (q.1.1.1 + (encList encNat q.1.1.2).length + (encList encNat q.1.2).length + 1) ^ D)
      (fun q ↦ (q.1.1.1 ^ q.1.1.2.length + q.2.length + 1) *
        (q.1.1.1 + (encList encNat q.1.1.2).length + (encList encNat q.1.2).length + 1) ^ D) := by
  obtain ⟨Df, hforg⟩ := computableInO_bvForgetSafe
  obtain ⟨Dm, hmove⟩ := computableInO_bvMoveToEndSafe
  let encP := encPair (encPair encUnary (encList encNat)) (encList encNat)
  let encQ := encPair encP encBits
  let encS := encPair (encList encNat) encBits
  let Q := ((ℕ × List ℕ) × List ℕ) × List Bool
  let encPar := encPair encUnary (encList encNat)
  have hpar : ComputableInO (fun q : Q ↦ (q.1.1.1, q.1.2)) encQ encPar
      (fun q ↦ (encQ q).length) (fun q ↦ (encQ q).length) := by
    have hP := ComputableInO.fst encP encBits
    have hk := (ComputableInO.fst encUnary (encList encNat)).comp_linear
      ((ComputableInO.fst (encPair encUnary (encList encNat)) (encList encNat)).comp_linear hP)
    have hBt :=
      (ComputableInO.snd (encPair encUnary (encList encNat)) (encList encNat)).comp_linear hP
    exact (hk.prod hBt).mono 4 (fun _ ↦ by dsimp only [encQ]; omega)
      (fun _ ↦ by dsimp only [encQ]; omega)
  have hBc_proj : ComputableInO (fun q : Q ↦ q.1.1.2) encQ (encList encNat)
      (fun q ↦ (encQ q).length) (fun q ↦ (encQ q).length) :=
    (ComputableInO.snd encUnary (encList encNat)).comp_linear
      ((ComputableInO.fst (encPair encUnary (encList encNat)) (encList encNat)).comp_linear
        (ComputableInO.fst encP encBits))
  have hrange_poly : ComputableInPolyTime (fun l : List ℕ ↦ List.range l.length)
      (encList encNat) (encList encUnary) :=
    ComputableInPolyTime.range.comp (ComputableInPolyTime.length_list encNat)
  obtain ⟨Dr, hrangeO⟩ := computableInO_comp_poly hrange_poly hBc_proj
  have hpow_poly : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ ↦ p.1.1 ^ p.1.2.length)
      encP encNat := by fun_prop
  obtain ⟨Dc, hones⟩ := computableInO_bvRepeat_proj (ComputableInO.fst encP encBits)
    (ComputableInO.const (encIn := encQ) (encMid := encBits) [true]) hpow_poly
  have hinit : ComputableInO (fun q : Q ↦ (q.1.1.2, bvClamp q.2 (q.1.1.1 ^ q.1.1.2.length)))
      encQ encS
      (fun q ↦ (q.1.1.1 ^ q.1.1.2.length + q.2.length + 1) *
        ((encP q.1).length + 1) ^ (Dc + 2))
      (fun q ↦ (q.1.1.1 ^ q.1.1.2.length + q.2.length + 1) *
        ((encP q.1).length + 1) ^ (Dc + 2)) := by
    have hcl := computableInO_bvAnd.comp ((ComputableInO.snd encP encBits).prod hones)
    have hinit_bd : ∀ q : Q,
        (encQ q).length +
          ((encQ q).length +
            (q.1.1.1 ^ q.1.1.2.length * [true].length + [true].length + (encQ q).length +
              (encPair encP encBits q).length + 1) * ((encP q.1).length + 1) ^ Dc +
            (q.2.length + (bvRepeat [true] (q.1.1.1 ^ q.1.1.2.length)).length)) ≤
        32 * ((q.1.1.1 ^ q.1.1.2.length + q.2.length + 1) *
          ((encP q.1).length + 1) ^ (Dc + 2) + 1) := by
      rintro ⟨⟨⟨k, Bc⟩, Bt⟩, tab⟩
      set q : Q := (((k, Bc), Bt), tab)
      set L := (encP q.1).length + 1
      have hEncQ : (encQ q).length ≤ 2 * L + tab.length := by
        have h1 : (encQ q).length ≤ 2 * (encP q.1).length + tab.length + 2 := by
          simp only [encQ, length_encPair, encBits_apply]; dsimp only [q]; omega
        omega
      have hL1 : 1 ≤ L := Nat.succ_pos _
      have hL_pow : L ^ Dc ≤ L ^ (Dc + 2) := Nat.pow_le_pow_right hL1 (by omega)
      have hL1_pow : L * L ^ Dc ≤ L ^ (Dc + 2) := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right hL1 (by omega)
      have hL_le : L ≤ L ^ (Dc + 2) := Nat.le_self_pow (by omega) L
      have h1_le : 1 ≤ L ^ (Dc + 2) := Nat.one_le_pow _ _ hL1
      set M := k ^ Bc.length + tab.length + 1
      have hrep : (bvRepeat [true] (k ^ Bc.length)).length = k ^ Bc.length := by
        rw [bvRepeat_length, List.length_singleton, mul_one]
      have hEq : (encPair encP encBits q).length = (encQ q).length := rfl
      have hSing : ([true] : List Bool).length = 1 := rfl
      have hA : (k ^ Bc.length + 1 + (encQ q).length + (encQ q).length + 1) * L ^ Dc ≤
          4 * (M * L ^ (Dc + 2)) + 4 * (M * L ^ (Dc + 2)) := by
        have h1 : (k ^ Bc.length + 1 + (encQ q).length + (encQ q).length + 1) * L ^ Dc ≤
            (4 * M + 4 * L) * L ^ Dc := Nat.mul_le_mul_right _ (by dsimp only [M]; omega)
        have h2 : 4 * M * L ^ Dc ≤ 4 * (M * L ^ (Dc + 2)) := by
          calc 4 * M * L ^ Dc ≤ 4 * M * L ^ (Dc + 2) := Nat.mul_le_mul_left _ hL_pow
            _ = 4 * (M * L ^ (Dc + 2)) := by ring
        have h3 : 4 * L * L ^ Dc ≤ 4 * (M * L ^ (Dc + 2)) := by
          calc 4 * L * L ^ Dc = 4 * (L * L ^ Dc) := by ring
            _ ≤ 4 * L ^ (Dc + 2) := Nat.mul_le_mul_left 4 hL1_pow
            _ ≤ 4 * (M * L ^ (Dc + 2)) :=
                Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left _ (by dsimp only [M]; omega))
        have hsp : (4 * M + 4 * L) * L ^ Dc = 4 * M * L ^ Dc + 4 * L * L ^ Dc := by ring
        omega
      have hD : L ≤ M * L ^ (Dc + 2) :=
        hL_le.trans (Nat.le_mul_of_pos_left _ (by dsimp only [M]; omega))
      have hE : M ≤ M * L ^ (Dc + 2) := Nat.le_mul_of_pos_right _ h1_le
      change (encQ q).length +
          ((encQ q).length +
            (k ^ Bc.length * ([true] : List Bool).length + ([true] : List Bool).length +
              (encQ q).length + (encPair encP encBits q).length + 1) * L ^ Dc +
            (tab.length + (bvRepeat [true] (k ^ Bc.length)).length)) ≤
        32 * (M * L ^ (Dc + 2) + 1)
      rw [hEq, hSing, mul_one, hrep]
      omega
    exact (hBc_proj.prod hcl).mono 32 hinit_bd hinit_bd
  let encStep := encPair (encPair encPar encS) encUnary
  let StepIn := ((ℕ × List ℕ) × (List ℕ × List Bool)) × ℕ
  have hsmall : ComputableInO (fun s : StepIn ↦ (s.1.1, s.1.2.1)) encStep
      (encPair encPar (encList encNat)) (fun s ↦ (encStep s).length) (fun s ↦ (encStep s).length)
        := by
    have h1 := ComputableInO.fst (encPair encPar encS) encUnary
    have hp := (ComputableInO.fst encPar encS).comp_linear h1
    have hB := (ComputableInO.fst (encList encNat) encBits).comp_linear
      ((ComputableInO.snd encPar encS).comp_linear h1)
    exact (hp.prod hB).mono 4 (fun _ ↦ by dsimp only [encStep]; omega)
      (fun _ ↦ by dsimp only [encStep]; omega)
  have htabS : ComputableInO (fun s : StepIn ↦ s.1.2.2) encStep encBits
      (fun s ↦ (encStep s).length) (fun s ↦ (encStep s).length) :=
    (ComputableInO.snd (encList encNat) encBits).comp_linear
      ((ComputableInO.snd encPar encS).comp_linear
        (ComputableInO.fst (encPair encPar encS) encUnary))
  have hsS : ComputableInO (fun s : StepIn ↦ s.1.2) encStep encS
      (fun s ↦ (encStep s).length) (fun s ↦ (encStep s).length) :=
    (ComputableInO.snd encPar encS).comp_linear (ComputableInO.fst (encPair encPar encS) encUnary)
  have hempty_poly : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ ↦ p.2.isEmpty)
      (encPair encPar (encList encNat)) encBool := by fun_prop
  have hmem_poly : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × List ℕ ↦ decide (p.2.headD 0 ∈ p.1.2))
      (encPair encPar (encList encNat)) encBool := by fun_prop
  have hsnoc_poly : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ ↦ p.2.tail ++ [p.2.headD 0])
      (encPair encPar (encList encNat)) (encList encNat) := by fun_prop
  have htail_poly : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ ↦ p.2.tail)
      (encPair encPar (encList encNat)) (encList encNat) := by fun_prop
  have hklp_poly : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ ↦ ((p.1.1, p.2.length), 0))
      (encPair encPar (encList encNat)) (encPair (encPair encUnary encUnary) encUnary) := by
        fun_prop
  obtain ⟨D1, hemptyO⟩ := computableInO_comp_poly hempty_poly hsmall
  obtain ⟨D2, hmemO⟩ := computableInO_comp_poly hmem_poly hsmall
  obtain ⟨D3, hsnocO⟩ := computableInO_comp_poly hsnoc_poly hsmall
  obtain ⟨D4, htailO⟩ := computableInO_comp_poly htail_poly hsmall
  obtain ⟨D5, hklpO⟩ := computableInO_comp_poly hklp_poly hsmall
  have hmove_s := hmove.comp (hklpO.prod htabS)
  have hforg_s := hforg.comp (hklpO.prod htabS)
  have hstep := hemptyO.ite hsS (hmemO.ite (hsnocO.prod hmove_s) (htailO.prod hforg_s))
  set Ds := max (max Df Dm) (max (max D1 D2) (max D3 (max D4 D5))) + 3
  have hstep_bd : ∀ (q : Q) (i : ℕ) (hi : i < (List.range q.1.1.2.length).length),
      let st := ((List.range q.1.1.2.length).take i).foldl
        (fun s _ ↦ bvProjectStep q.1.1.1 q.1.2 s)
        (q.1.1.2, bvClamp q.2 (q.1.1.1 ^ q.1.1.2.length))
      let sIn : StepIn := (((q.1.1.1, q.1.2), st), (List.range q.1.1.2.length)[i])
      (encStep sIn).length + ((encPair encPar (encList encNat) ((q.1.1.1, q.1.2), st.1)).length +
        1) ^ D1 +
        (if st.1.isEmpty = true then (encStep sIn).length
        else
          (encStep sIn).length +
            ((encPair encPar (encList encNat) ((q.1.1.1, q.1.2), st.1)).length + 1) ^ D2 +
          if decide (st.1.headD 0 ∈ q.1.2) = true then
            (encStep sIn).length +
              ((encPair encPar (encList encNat) ((q.1.1.1, q.1.2), st.1)).length + 1) ^ D3 +
              ((encStep sIn).length +
                ((encPair encPar (encList encNat) ((q.1.1.1, q.1.2), st.1)).length + 1) ^ D5 +
                (encStep sIn).length +
                (q.1.1.1 ^ st.1.length + st.2.length + 1) * (q.1.1.1 + st.1.length + 0 + 1) ^ Dm)
          else
            (encStep sIn).length +
              ((encPair encPar (encList encNat) ((q.1.1.1, q.1.2), st.1)).length + 1) ^ D4 +
              ((encStep sIn).length +
                ((encPair encPar (encList encNat) ((q.1.1.1, q.1.2), st.1)).length + 1) ^ D5 +
                (encStep sIn).length +
                (q.1.1.1 ^ st.1.length + st.2.length + 1) * (q.1.1.1 + st.1.length + 0 + 1) ^ Df)) ≤
      200 * (q.1.1.1 ^ q.1.1.2.length + 1) *
        (16 * (q.1.1.1 + (encList encNat q.1.1.2).length + (encList encNat q.1.2).length +
          1)) ^ Ds := by
    rintro ⟨⟨⟨k, Bc⟩, Bt⟩, tab⟩ i hi
    obtain ⟨hbl, hbenc, hbt⟩ :=
      bvProjectPhase_fold_bounds k Bc Bt tab ((List.range Bc.length).take i)
    generalize ((List.range Bc.length).take i).foldl (fun s _ ↦ bvProjectStep k Bt s)
      (Bc, bvClamp tab (k ^ Bc.length)) = st at hbl hbenc hbt ⊢
    set S := k + (encList encNat Bc).length + (encList encNat Bt).length + 1
    have hr_lt : (List.range Bc.length)[i] < Bc.length := by
      rw [List.getElem_range]; simpa [List.length_range] using hi
    have hBc_len : Bc.length ≤ (encList encNat Bc).length := length_le_length_encList encNat Bc
    have hS1 : 1 ≤ S := by dsimp only [S]; omega
    have h16S1 : 1 ≤ 16 * S := by omega
    have hSmall : (encPair encPar (encList encNat) ((k, Bt), st.1)).length + 1 ≤ 16 * S := by
      simp only [encPar, length_encPair, encUnary_apply, List.length_replicate, S]; omega
    have hStepL : (encStep (((k, Bt), st), (List.range Bc.length)[i])).length ≤
        32 * S + 4 * (k ^ Bc.length + 1) := by
      simp only [encStep, encPar, encS, length_encPair, encUnary_apply, encBits_apply,
        List.length_replicate, S]; omega
    have hpow_st : k ^ st.1.length ≤ k ^ Bc.length + 1 := pow_le_pow_add_one k _ _ hbl
    have hpow_e : ∀ e ≤ Ds, ((encPair encPar (encList encNat) ((k, Bt), st.1)).length + 1) ^ e ≤
        (16 * S) ^ Ds := fun e he ↦
      (Nat.pow_le_pow_left hSmall e).trans (Nat.pow_le_pow_right h16S1 he)
    have hpow_f : (k + st.1.length + 0 + 1) ^ Df ≤ (16 * S) ^ Ds :=
      (Nat.pow_le_pow_left (by dsimp only [S]; omega) Df).trans
        (Nat.pow_le_pow_right h16S1 (by omega))
    have hpow_m : (k + st.1.length + 0 + 1) ^ Dm ≤ (16 * S) ^ Ds :=
      (Nat.pow_le_pow_left (by dsimp only [S]; omega) Dm).trans
        (Nat.pow_le_pow_right h16S1 (by omega))
    have h16_le : 16 * S ≤ (16 * S) ^ Ds := Nat.le_self_pow (by omega) _
    have h1_le : 1 ≤ (16 * S) ^ Ds := Nat.one_le_pow _ _ h16S1
    have hM : 1 ≤ k ^ Bc.length + 1 := Nat.succ_pos _
    have hA1 := hpow_e D1 (by omega); have hA2 := hpow_e D2 (by omega)
    have hA3 := hpow_e D3 (by omega); have hA4 := hpow_e D4 (by omega)
    have hA5 := hpow_e D5 (by omega)
    have hP1 : (16 * S) ^ Ds ≤ (k ^ Bc.length + 1) * (16 * S) ^ Ds := Nat.le_mul_of_pos_left _ hM
    have hP2 : k ^ Bc.length + 1 ≤ (k ^ Bc.length + 1) * (16 * S) ^ Ds :=
      Nat.le_mul_of_pos_right _ h1_le
    have hPm : (k ^ st.1.length + st.2.length + 1) * (k + st.1.length + 0 + 1) ^ Dm ≤
        3 * ((k ^ Bc.length + 1) * (16 * S) ^ Ds) := by
      calc _ ≤ (3 * (k ^ Bc.length + 1)) * (16 * S) ^ Ds := Nat.mul_le_mul (by omega) hpow_m
        _ = 3 * ((k ^ Bc.length + 1) * (16 * S) ^ Ds) := by ring
    have hPf : (k ^ st.1.length + st.2.length + 1) * (k + st.1.length + 0 + 1) ^ Df ≤
        3 * ((k ^ Bc.length + 1) * (16 * S) ^ Ds) := by
      calc _ ≤ (3 * (k ^ Bc.length + 1)) * (16 * S) ^ Ds := Nat.mul_le_mul (by omega) hpow_f
        _ = 3 * ((k ^ Bc.length + 1) * (16 * S) ^ Ds) := by ring
    have h200 : 200 * (k ^ Bc.length + 1) * (16 * S) ^ Ds =
        200 * ((k ^ Bc.length + 1) * (16 * S) ^ Ds) := by ring
    dsimp only
    rw [h200]
    split_ifs <;> omega
  have hfold := ComputableInO.foldlWith
    (par := fun q : Q ↦ (q.1.1.1, q.1.2))
    (list := fun q : Q ↦ List.range q.1.1.2.length)
    (init := fun q : Q ↦ (q.1.1.2, bvClamp q.2 (q.1.1.1 ^ q.1.1.2.length)))
    (step := fun p s _ ↦ bvProjectStep p.1 p.2 s)
    hpar hrangeO hinit (hstep.of_enc_eq fun _ ↦ rfl)
    (R := fun q ↦ 200 * (q.1.1.1 ^ q.1.1.2.length + 1) *
      (16 * (q.1.1.1 + (encList encNat q.1.1.2).length + (encList encNat q.1.2).length + 1)) ^ Ds)
    (Q := fun q ↦ 200 * (q.1.1.1 ^ q.1.1.2.length + 1) *
      (16 * (q.1.1.1 + (encList encNat q.1.1.2).length + (encList encNat q.1.2).length + 1)) ^ Ds)
    (B := fun q ↦ 2 * (encList encNat q.1.1.2).length + q.1.1.1 ^ q.1.1.2.length + 4)
    (fun q i hi ↦ hstep_bd q i hi)
    (fun q i hi ↦ hstep_bd q i hi)
    (fun q i _ ↦ by
      obtain ⟨_, hbenc, hbt⟩ := bvProjectPhase_fold_bounds q.1.1.1 q.1.1.2 q.1.2 q.2
        ((List.range q.1.1.2.length).take i)
      simp only [encS, length_encPair, encBits_apply]; omega)
  set D := max (Ds + 3) (max Dr (Dc + 2) + 2) + 1
  have hts : ∀ q : Q,
      (encQ q).length + ((encQ q).length + ((encList encNat q.1.1.2).length + 1) ^ Dr) +
        (q.1.1.1 ^ q.1.1.2.length + q.2.length + 1) * ((encP q.1).length + 1) ^ (Dc + 2) +
        ((List.range q.1.1.2.length).length + 1) *
          (200 * (q.1.1.1 ^ q.1.1.2.length + 1) *
              (16 * (q.1.1.1 + (encList encNat q.1.1.2).length + (encList encNat q.1.2).length +
                1)) ^ Ds +
            (2 * (encList encNat q.1.1.2).length + q.1.1.1 ^ q.1.1.2.length + 4) +
            (encPar (q.1.1.1, q.1.2)).length +
            (encList encUnary (List.range q.1.1.2.length)).length) ≤
      500 * 16 ^ D * ((q.1.1.1 ^ q.1.1.2.length + q.2.length + 1) *
        (q.1.1.1 + (encList encNat q.1.1.2).length + (encList encNat q.1.2).length + 1) ^ D +
          1) := by
    rintro ⟨⟨⟨k, Bc⟩, Bt⟩, tab⟩
    set q : Q := (((k, Bc), Bt), tab)
    set S := k + (encList encNat Bc).length + (encList encNat Bt).length + 1
    set M := k ^ Bc.length + tab.length + 1
    have hS1 : 1 ≤ S := by dsimp only [S]; omega
    have hM1 : 1 ≤ M := by dsimp only [M]; omega
    have hBc_len : Bc.length ≤ (encList encNat Bc).length := length_le_length_encList encNat Bc
    have hEncP : (encP q.1).length + 1 ≤ 16 * S := by
      simp only [encP, q, length_encPair, encUnary_apply, List.length_replicate, S]; omega
    have hEncQ : (encQ q).length ≤ 32 * S + tab.length := by
      have h1 : (encQ q).length ≤ 2 * (encP q.1).length + tab.length + 2 := by
        simp only [encQ, length_encPair, encBits_apply]; dsimp only [q]; omega
      omega
    have hEncPar : (encPar (k, Bt)).length ≤ 4 * S := by
      simp only [encPar, length_encPair, encUnary_apply, List.length_replicate, S]; omega
    have hRange : (encList encUnary (List.range Bc.length)).length ≤ 2 * S ^ 2 + 4 := by
      have h1 := length_encList_range_unary Bc.length
      have h2 : Bc.length * (Bc.length + 1) ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
      have h3 : 2 * Bc.length * (Bc.length + 1) = 2 * (Bc.length * (Bc.length + 1)) := by ring
      rw [← pow_two] at h2; omega
    have h16D : 16 ^ Ds ≤ 16 ^ D := Nat.pow_le_pow_right (by decide) (by omega)
    have h16Dc : 16 ^ (Dc + 2) ≤ 16 ^ D := Nat.pow_le_pow_right (by decide) (by omega)
    have h16_pos : 1 ≤ 16 ^ D := Nat.one_le_pow _ _ (by decide)
    have hSD : ∀ e ≤ D, S ^ e ≤ S ^ D := fun e he ↦ Nat.pow_le_pow_right hS1 he
    have hS1D : 1 ≤ S ^ D := Nat.one_le_pow _ _ hS1
    have hS1_le : S ≤ S ^ D := Nat.le_self_pow (by omega) S
    have hS2_le : S ^ 2 ≤ S ^ D := hSD 2 (by omega)
    have hS3_le : (Bc.length + 1) * S ^ 2 ≤ S ^ D := by
      calc (Bc.length + 1) * S ^ 2 ≤ S * S ^ 2 := Nat.mul_le_mul_right _ (by omega)
        _ = S ^ 3 := by ring
        _ ≤ S ^ D := hSD 3 (by omega)
    have hMS_pos : S ^ D ≤ M * S ^ D := Nat.le_mul_of_pos_left _ hM1
    have hM_le : M ≤ M * S ^ D := Nat.le_mul_of_pos_right _ hS1D
    have h16MS : M * S ^ D ≤ 16 ^ D * (M * S ^ D) := Nat.le_mul_of_pos_left _ h16_pos
    have hDr_le : ((encList encNat Bc).length + 1) ^ Dr ≤ S ^ D :=
      (Nat.pow_le_pow_left (by dsimp only [S]; omega) Dr).trans (hSD Dr (by omega))
    have hDc_le : M * ((encP q.1).length + 1) ^ (Dc + 2) ≤ 16 ^ D * (M * S ^ D) := by
      calc M * ((encP q.1).length + 1) ^ (Dc + 2)
          ≤ M * (16 * S) ^ (Dc + 2) := Nat.mul_le_mul_left M (Nat.pow_le_pow_left hEncP _)
        _ = M * (16 ^ (Dc + 2) * S ^ (Dc + 2)) := by rw [Nat.mul_pow]
        _ ≤ M * (16 ^ D * S ^ D) := Nat.mul_le_mul_left M (Nat.mul_le_mul h16Dc (hSD _ (by omega)))
        _ = 16 ^ D * (M * S ^ D) := by ring
    have hDs_prod : (Bc.length + 1) * (200 * (k ^ Bc.length + 1) * (16 * S) ^ Ds) ≤
        200 * (16 ^ D * (M * S ^ D)) := by
      have h1 : (Bc.length + 1) * (16 * S) ^ Ds ≤ 16 ^ D * S ^ D := by
        rw [Nat.mul_pow]
        calc (Bc.length + 1) * (16 ^ Ds * S ^ Ds)
            ≤ S * (16 ^ Ds * S ^ Ds) := Nat.mul_le_mul_right _ (by omega)
          _ = 16 ^ Ds * (S * S ^ Ds) := by ring
          _ = 16 ^ Ds * S ^ (Ds + 1) := by rw [← pow_succ']
          _ ≤ 16 ^ D * S ^ D := Nat.mul_le_mul h16D (hSD _ (by omega))
      calc (Bc.length + 1) * (200 * (k ^ Bc.length + 1) * (16 * S) ^ Ds)
          = 200 * (k ^ Bc.length + 1) * ((Bc.length + 1) * (16 * S) ^ Ds) := by ring
        _ ≤ 200 * M * (16 ^ D * S ^ D) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 200 (by dsimp only [M]; omega)) h1
        _ = 200 * (16 ^ D * (M * S ^ D)) := by ring
    have hrest : (Bc.length + 1) * (2 * (encList encNat Bc).length + k ^ Bc.length + 4 +
        (encPar (k, Bt)).length + (encList encUnary (List.range Bc.length)).length) ≤
        20 * (M * S ^ D) := by
      have h1 : (Bc.length + 1) * k ^ Bc.length ≤ M * S ^ D := by
        calc (Bc.length + 1) * k ^ Bc.length ≤ S * M :=
          Nat.mul_le_mul (by omega) (by dsimp only [M]; omega)
          _ = M * S := by ring
          _ ≤ M * S ^ D := Nat.mul_le_mul_left M hS1_le
      have hSS : (Bc.length + 1) * S ≤ S ^ D :=
        (Nat.mul_le_mul_right S (by omega : Bc.length + 1 ≤
          S)).trans (by rw [← pow_two]; exact hS2_le)
      have hS1' : Bc.length + 1 ≤ S ^ D := (by omega : Bc.length + 1 ≤ S).trans hS1_le
      have h2 : (Bc.length + 1) * (2 * (encList encNat Bc).length + 4 + (encPar (k, Bt)).length +
          (encList encUnary (List.range Bc.length)).length) ≤ 18 * S ^ D := by
        have hBcS : (encList encNat Bc).length ≤ S := by dsimp only [S]; omega
        have hsum : 2 * (encList encNat Bc).length + 4 + (encPar (k, Bt)).length +
            (encList encUnary (List.range Bc.length)).length ≤ 6 * S + 2 * S ^ 2 + 8 := by
          omega
        have hmul := Nat.mul_le_mul_left (Bc.length + 1) hsum
        have hlin : (Bc.length + 1) * (6 * S + 2 * S ^ 2 + 8) =
            6 * ((Bc.length + 1) * S) + 2 * ((Bc.length + 1) * S ^ 2) + 8 * (Bc.length + 1) := by
              ring
        omega
      have h2' := h2.trans (Nat.mul_le_mul_left 18 hMS_pos)
      have hsp : (Bc.length + 1) * (2 * (encList encNat Bc).length + k ^ Bc.length + 4 +
          (encPar (k, Bt)).length + (encList encUnary (List.range Bc.length)).length) =
          (Bc.length + 1) * k ^ Bc.length + (Bc.length + 1) * (2 * (encList encNat Bc).length + 4 +
          (encPar (k, Bt)).length + (encList encUnary (List.range Bc.length)).length) := by ring
      omega
    have hRHS : 500 * (16 ^ D * (M * S ^ D)) ≤ 500 * 16 ^ D * (M * S ^ D + 1) := by
      have : 500 * (16 ^ D * (M * S ^ D)) = 500 * 16 ^ D * (M * S ^ D) := by ring
      rw [this]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    have hmul_split : (Bc.length + 1) * (200 * (k ^ Bc.length + 1) * (16 * S) ^ Ds +
        (2 * (encList encNat Bc).length + k ^ Bc.length + 4) + (encPar (k, Bt)).length +
        (encList encUnary (List.range Bc.length)).length) =
        (Bc.length + 1) * (200 * (k ^ Bc.length + 1) * (16 * S) ^ Ds) +
        (Bc.length + 1) * (2 * (encList encNat Bc).length + k ^ Bc.length + 4 +
        (encPar (k, Bt)).length + (encList encUnary (List.range Bc.length)).length) := by ring
    have hS_MSD : S ≤ M * S ^ D := hS1_le.trans hMS_pos
    have hRng : (List.range Bc.length).length = Bc.length := List.length_range
    change (encQ q).length + ((encQ q).length + ((encList encNat Bc).length + 1) ^ Dr) +
        M * ((encP q.1).length + 1) ^ (Dc + 2) +
        ((List.range Bc.length).length + 1) *
          (200 * (k ^ Bc.length + 1) * (16 * S) ^ Ds +
            (2 * (encList encNat Bc).length + k ^ Bc.length + 4) +
            (encPar (k, Bt)).length +
            (encList encUnary (List.range Bc.length)).length) ≤
      500 * 16 ^ D * (M * S ^ D + 1)
    rw [hRng, hmul_split]
    omega
  refine ⟨D, (hfold.of_enc_eq fun _ ↦ rfl).mono (500 * 16 ^ D) (fun q ↦ hts q) (fun q ↦ ?_)⟩
  have h1 := hts q
  have hle : 200 * (q.1.1.1 ^ q.1.1.2.length + 1) *
        (16 * (q.1.1.1 + (encList encNat q.1.1.2).length + (encList encNat q.1.2).length +
          1)) ^ Ds +
      (2 * (encList encNat q.1.1.2).length + q.1.1.1 ^ q.1.1.2.length + 4) +
      (encPar (q.1.1.1, q.1.2)).length +
      (encList encUnary (List.range q.1.1.2.length)).length ≤
      ((List.range q.1.1.2.length).length + 1) *
        (200 * (q.1.1.1 ^ q.1.1.2.length + 1) *
            (16 * (q.1.1.1 + (encList encNat q.1.1.2).length + (encList encNat q.1.2).length +
              1)) ^ Ds +
          (2 * (encList encNat q.1.1.2).length + q.1.1.1 ^ q.1.1.2.length + 4) +
          (encPar (q.1.1.1, q.1.2)).length +
          (encList encUnary (List.range q.1.1.2.length)).length) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  omega

private theorem computableInO_bvLiftStep :
    let encPar := encPair encUnary (encList encNat)
    let encS := encPair (encList encNat) encBits
    let encStep := encPair (encPair encPar encS) encNat
    let encSm := encPair (encPair encPar (encList encNat)) encNat
    ∃ D1 D2 D3 D4 : ℕ, ComputableInO
      (fun s : ((ℕ × List ℕ) × (List ℕ × List Bool)) × ℕ ↦
        bvLiftStep s.1.1.1 s.1.1.2 s.1.2 s.2)
      encStep encS
      (fun s ↦
        let Lsm := (encSm ((s.1.1, s.1.2.1), s.2)).length + 1
        (encStep s).length + Lsm ^ D1 +
          (if (decide (s.2 ∈ s.1.2.1) || decide (s.1.1.2.length ≤ s.1.2.1.length)) = true then
            (encStep s).length
          else
            (encStep s).length + Lsm ^ D2 +
              ((s.1.1.1 * s.1.2.2.length + s.1.2.2.length + (encStep s).length +
                  (encStep s).length + 1) * Lsm ^ D3 +
                (s.1.1.1 ^ (s.1.2.1.length + 1) * [true].length + [true].length +
                  (encStep s).length + (encStep s).length + 1) * Lsm ^ D4 +
                ((bvRepeat s.1.2.2 s.1.1.1).length +
                  (bvRepeat [true] (s.1.1.1 ^ (s.1.2.1.length + 1))).length))))
      (fun s ↦
        let Lsm := (encSm ((s.1.1, s.1.2.1), s.2)).length + 1
        (encStep s).length + Lsm ^ D1 +
          (if (decide (s.2 ∈ s.1.2.1) || decide (s.1.1.2.length ≤ s.1.2.1.length)) = true then
            (encStep s).length
          else
            (encStep s).length + Lsm ^ D2 +
              ((s.1.1.1 * s.1.2.2.length + s.1.2.2.length + (encStep s).length +
                  (encStep s).length + 1) * Lsm ^ D3 +
                (s.1.1.1 ^ (s.1.2.1.length + 1) * [true].length + [true].length +
                  (encStep s).length + (encStep s).length + 1) * Lsm ^ D4 +
                ((bvRepeat s.1.2.2 s.1.1.1).length +
                  (bvRepeat [true] (s.1.1.1 ^ (s.1.2.1.length + 1))).length)))) := by
  let encPar := encPair encUnary (encList encNat)
  let encS := encPair (encList encNat) encBits
  let encStep := encPair (encPair encPar encS) encNat
  let StepIn := ((ℕ × List ℕ) × (List ℕ × List Bool)) × ℕ
  let encSm := encPair (encPair encPar (encList encNat)) encNat
  let Sm := ((ℕ × List ℕ) × List ℕ) × ℕ
  have hsmall : ComputableInO (fun s : StepIn ↦ ((s.1.1, s.1.2.1), s.2)) encStep encSm
      (fun s ↦ (encStep s).length) (fun s ↦ (encStep s).length) := by
    have h1 := ComputableInO.fst (encPair encPar encS) encNat
    have hp := (ComputableInO.fst encPar encS).comp_linear h1
    have hB := (ComputableInO.fst (encList encNat) encBits).comp_linear
      ((ComputableInO.snd encPar encS).comp_linear h1)
    have hv := ComputableInO.snd (encPair encPar encS) encNat
    exact ((hp.prod hB).prod hv).mono 4 (fun _ ↦ by dsimp only [encStep]; omega)
      (fun _ ↦ by dsimp only [encStep]; omega)
  have htabS : ComputableInO (fun s : StepIn ↦ s.1.2.2) encStep encBits
      (fun s ↦ (encStep s).length) (fun s ↦ (encStep s).length) :=
    (ComputableInO.snd (encList encNat) encBits).comp_linear
      ((ComputableInO.snd encPar encS).comp_linear (ComputableInO.fst (encPair encPar encS) encNat))
  have hsS : ComputableInO (fun s : StepIn ↦ s.1.2) encStep encS
      (fun s ↦ (encStep s).length) (fun s ↦ (encStep s).length) :=
    (ComputableInO.snd encPar encS).comp_linear (ComputableInO.fst (encPair encPar encS) encNat)
  have hskip_poly : ComputableInPolyTime
      (fun p : Sm ↦ decide (p.2 ∈ p.1.2) || decide (p.1.1.2.length ≤
        p.1.2.length)) encSm encBool := by
    have h1 : ComputableInPolyTime (fun p : Sm ↦ decide (p.2 ∈ p.1.2)) encSm encBool := by fun_prop
    have h2 : ComputableInPolyTime (fun p : Sm ↦ decide (p.1.1.2.length ≤
      p.1.2.length)) encSm encBool :=
      ComputableInPolyTime.unary_le' (by fun_prop) (by fun_prop)
    exact ComputableInPolyTime.bool_or' h1 h2
  have happ_poly : ComputableInPolyTime (fun p : Sm ↦ p.1.2 ++ [p.2]) encSm (encList encNat) :=
    ComputableInPolyTime.listAppend'
      ((ComputableInPolyTime.snd encPar (encList encNat)).comp (ComputableInPolyTime.fst _ _))
      ((ComputableInPolyTime.snd _ _).cons' (ComputableInPolyTime.const []))
  have hk_poly : ComputableInPolyTime (fun p : Sm ↦ p.1.1.1) encSm encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hpow_poly : ComputableInPolyTime (fun p : Sm ↦ p.1.1.1 ^ (p.1.2.length +
    1)) encSm encNat := by
    have hexp : ComputableInPolyTime (fun p : Sm ↦ p.1.2.length + 1) encSm encUnary :=
      ComputableInPolyTime.unary_add' (by fun_prop) (ComputableInPolyTime.const 1)
    exact computableInPolyTime_natPowUnaryPair.comp ((by fun_prop : ComputableInPolyTime
      (fun p : Sm ↦ p.1.1.1) encSm encUnary).prod hexp)
  obtain ⟨D1, hskipO⟩ := computableInO_comp_poly hskip_poly hsmall
  obtain ⟨D2, happO⟩ := computableInO_comp_poly happ_poly hsmall
  obtain ⟨D3, hrepO⟩ := computableInO_bvRepeat_proj hsmall htabS hk_poly
  obtain ⟨D4, honesO⟩ := computableInO_bvRepeat_proj hsmall
    (ComputableInO.const (encIn := encStep) (encMid := encBits) [true]) hpow_poly
  have hclampO := computableInO_bvAnd.comp (hrepO.prod honesO)
  exact ⟨D1, D2, D3, D4, (hskipO.ite hsS (happO.prod hclampO)).of_enc_eq fun _ ↦ rfl⟩

private theorem bvLiftPhase_step_bound (D1 D2 D3 D4 : ℕ) :
    let encPar := encPair encUnary (encList encNat)
    let encS := encPair (encList encNat) encBits
    let encStep := encPair (encPair encPar encS) encNat
    let encSm := encPair (encPair encPar (encList encNat)) encNat
    let Ds := max (max D1 D2) (max D3 D4) + 3
    ∀ (q : (ℕ × List ℕ) × (List ℕ × List Bool)) (i : ℕ) (hi : i < q.1.2.length),
      let st := (q.1.2.take i).foldl (bvLiftStep q.1.1 q.1.2) q.2
      let sIn := ((q.1, st), q.1.2[i])
      let Lsm := (encSm ((q.1, st.1), q.1.2[i])).length + 1
      (encStep sIn).length + Lsm ^ D1 +
        (if (decide (q.1.2[i] ∈ st.1) || decide (q.1.2.length ≤ st.1.length)) = true then
          (encStep sIn).length
        else
          (encStep sIn).length + Lsm ^ D2 +
            ((q.1.1 * st.2.length + st.2.length + (encStep sIn).length + (encStep sIn).length + 1) *
                Lsm ^ D3 +
              (q.1.1 ^ (st.1.length + 1) * [true].length + [true].length +
                (encStep sIn).length + (encStep sIn).length + 1) * Lsm ^ D4 +
              ((bvRepeat st.2 q.1.1).length + (bvRepeat [true] (q.1.1 ^ (st.1.length +
                1))).length))) ≤
      200 * (q.1.1 ^ q.2.1.length + q.1.1 ^ q.1.2.length + q.2.2.length + 1) *
        (32 * (q.1.1 + (encList encNat q.1.2).length + (encList encNat q.2.1).length +
          1)) ^ Ds := by
  intro encPar encS encStep encSm Ds
  rintro ⟨⟨k, Bt⟩, ⟨B0, tab0⟩⟩ i hi
  set M := k ^ B0.length + k ^ Bt.length + tab0.length + 1
  set S := k + (encList encNat Bt).length + (encList encNat B0).length + 1
  obtain ⟨hbl, hbenc, hbt⟩ := bvLiftPhase_fold_bounds k Bt (Bt.take i) (B0, tab0)
    (M1 := B0.length) (Mtab :=
      M) (le_max_left _ _) (by dsimp only [M]; omega) (by dsimp only [M]; omega)
  dsimp only at hbl hbenc hbt
  generalize (Bt.take i).foldl (bvLiftStep k Bt) (B0, tab0) = st at hbl hbenc hbt ⊢
  have htake : (encList encNat (Bt.take i)).length ≤ (encList encNat Bt).length :=
    encList_take_le Bt i
  have hv_len : (encNat Bt[i]).length ≤ (encList encNat Bt).length :=
    encNat_getElem_le_encList Bt hi
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  have h32S1 : 1 ≤ 32 * S := by omega
  have hSm_le : (encSm (((k, Bt), st.1), Bt[i])).length + 1 ≤ 32 * S := by
    simp only [encSm, encPar, length_encPair, encUnary_apply, List.length_replicate, S]; omega
  have hStepL : (encStep (((k, Bt), st), Bt[i])).length ≤ 64 * S + 4 * M := by
    simp only [encStep, encPar, encS, length_encPair, encUnary_apply, encBits_apply,
      List.length_replicate, S]; omega
  set Lsm := (encSm (((k, Bt), st.1), Bt[i])).length + 1
  have hpow_e : ∀ e ≤ Ds, Lsm ^ e ≤ (32 * S) ^ Ds := fun e he ↦
    (Nat.pow_le_pow_left hSm_le e).trans (Nat.pow_le_pow_right h32S1 he)
  have hpow_eS : ∀ e, e + 1 ≤ Ds → S * Lsm ^ e ≤ (32 * S) ^ Ds := fun e he ↦ by
    calc S * Lsm ^ e ≤ (32 * S) * (32 * S) ^ e :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hSm_le e)
      _ = (32 * S) ^ (e + 1) := by rw [← pow_succ']
      _ ≤ (32 * S) ^ Ds := Nat.pow_le_pow_right h32S1 he
  have h32_le : 32 * S ≤ (32 * S) ^ Ds := Nat.le_self_pow (by omega) _
  have h1_le : 1 ≤ (32 * S) ^ Ds := Nat.one_le_pow _ _ h32S1
  have hP1 : (32 * S) ^ Ds ≤ M * (32 * S) ^ Ds := Nat.le_mul_of_pos_left _ hM1
  have hP2 : M ≤ M * (32 * S) ^ Ds := Nat.le_mul_of_pos_right _ h1_le
  have h32M : 32 * S ≤ M * (32 * S) ^ Ds := h32_le.trans hP1
  have h200 : 200 * M * (32 * S) ^ Ds = 200 * (M * (32 * S) ^ Ds) := by ring
  dsimp only
  rw [h200]
  split_ifs with hskip
  · have hA1 := hpow_e D1 (by omega)
    dsimp only [Lsm] at hA1
    omega
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hskip
    have hpow_next : k ^ (st.1.length + 1) ≤ M :=
      (pow_le_pow_add_one k (st.1.length + 1) Bt.length hskip.2).trans (by dsimp only [M]; omega)
    have hrep_len : (bvRepeat st.2 k).length = k * st.2.length := bvRepeat_length st.2 k
    have hones_len : (bvRepeat [true] (k ^ (st.1.length + 1))).length =
      k ^ (st.1.length + 1) := by
      rw [bvRepeat_length, List.length_singleton, mul_one]
    have hkM : k * st.2.length ≤ S * M := Nat.mul_le_mul (by dsimp only [S]; omega) hbt
    have hT3 : (k * st.2.length + st.2.length + (encStep (((k, Bt), st), Bt[i])).length +
        (encStep (((k, Bt), st), Bt[i])).length + 1) * Lsm ^ D3 ≤ 150 * (M * (32 * S) ^ Ds) := by
      have h1 : k * st.2.length + st.2.length + (encStep (((k, Bt), st), Bt[i])).length +
          (encStep (((k, Bt), st), Bt[i])).length + 1 ≤ S * M + 10 * M + 128 * S := by omega
      have ha : (S * M) * Lsm ^ D3 ≤ M * (32 * S) ^ Ds := by
        calc (S * M) * Lsm ^ D3 = M * (S * Lsm ^ D3) := by ring
          _ ≤ M * (32 * S) ^ Ds := Nat.mul_le_mul_left M (hpow_eS D3 (by omega))
      have hb : (10 * M) * Lsm ^ D3 ≤ 10 * (M * (32 * S) ^ Ds) := by
        calc (10 * M) * Lsm ^ D3 = 10 * (M * Lsm ^ D3) := by ring
          _ ≤ 10 * (M * (32 * S) ^ Ds) :=
              Nat.mul_le_mul_left 10 (Nat.mul_le_mul_left M (hpow_e D3 (by omega)))
      have hc : (128 * S) * Lsm ^ D3 ≤ 128 * (M * (32 * S) ^ Ds) := by
        calc (128 * S) * Lsm ^ D3 = 128 * (S * Lsm ^ D3) := by ring
          _ ≤ 128 * (32 * S) ^ Ds := Nat.mul_le_mul_left 128 (hpow_eS D3 (by omega))
          _ ≤ 128 * (M * (32 * S) ^ Ds) := Nat.mul_le_mul_left 128 hP1
      have hsp : (S * M + 10 * M + 128 * S) * Lsm ^ D3 =
          (S * M) * Lsm ^ D3 + (10 * M) * Lsm ^ D3 + (128 * S) * Lsm ^ D3 := by ring
      have hmul := Nat.mul_le_mul_right (Lsm ^ D3) h1
      omega
    have hT4 : (k ^ (st.1.length + 1) * [true].length + [true].length +
        (encStep (((k, Bt), st), Bt[i])).length + (encStep (((k, Bt), st), Bt[i])).length + 1) *
        Lsm ^ D4 ≤ 20 * (M * (32 * S) ^ Ds) := by
      have h1 : k ^ (st.1.length + 1) * [true].length + [true].length +
          (encStep (((k, Bt), st), Bt[i])).length + (encStep (((k, Bt), st), Bt[i])).length + 1 ≤
          12 * M + 4 * (32 * S) := by simp only [List.length_singleton, mul_one]; omega
      have ha : (12 * M) * Lsm ^ D4 ≤ 12 * (M * (32 * S) ^ Ds) := by
        calc (12 * M) * Lsm ^ D4 = 12 * (M * Lsm ^ D4) := by ring
          _ ≤ 12 * (M * (32 * S) ^ Ds) :=
              Nat.mul_le_mul_left 12 (Nat.mul_le_mul_left M (hpow_e D4 (by omega)))
      have hb : (4 * (32 * S)) * Lsm ^ D4 ≤ 4 * (M * (32 * S) ^ Ds) := by
        have h32p : (32 * S) * Lsm ^ D4 ≤ (32 * S) ^ Ds := by
          calc (32 * S) * Lsm ^ D4 ≤ (32 * S) * (32 * S) ^ D4 :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSm_le D4)
            _ = (32 * S) ^ (D4 + 1) := by rw [← pow_succ']
            _ ≤ (32 * S) ^ Ds := Nat.pow_le_pow_right h32S1 (by omega)
        calc (4 * (32 * S)) * Lsm ^ D4 = 4 * ((32 * S) * Lsm ^ D4) := by ring
          _ ≤ 4 * (32 * S) ^ Ds := Nat.mul_le_mul_left 4 h32p
          _ ≤ 4 * (M * (32 * S) ^ Ds) := Nat.mul_le_mul_left 4 hP1
      have hsp : (12 * M + 4 * (32 * S)) * Lsm ^ D4 =
          (12 * M) * Lsm ^ D4 + (4 * (32 * S)) * Lsm ^ D4 := by ring
      have hmul := Nat.mul_le_mul_right (Lsm ^ D4) h1
      omega
    have hSM_le : S * M ≤ M * (32 * S) ^ Ds := by
      calc S * M = M * S := by ring
        _ ≤ M * (32 * S) ^ Ds := Nat.mul_le_mul_left M (by omega)
    have hA1 := hpow_e D1 (by omega); have hA2 := hpow_e D2 (by omega)
    dsimp only [Lsm] at hA1 hA2 hT3 hT4
    rw [hrep_len, hones_len]
    omega

private theorem bvLiftPhase_total_bound (Ds : ℕ) :
    let encPar := encPair encUnary (encList encNat)
    let encS := encPair (encList encNat) encBits
    let encQ := encPair encPar encS
    let D := Ds + 4
    ∀ q : (ℕ × List ℕ) × (List ℕ × List Bool),
      (encQ q).length + (encQ q).length + (encQ q).length +
        (q.1.2.length + 1) *
          (200 * (q.1.1 ^ q.2.1.length + q.1.1 ^ q.1.2.length + q.2.2.length + 1) *
              (32 * (q.1.1 + (encList encNat q.1.2).length + (encList encNat q.2.1).length +
                1)) ^ Ds +
            (2 * ((encList encNat q.2.1).length + (encList encNat q.1.2).length) +
              (q.1.1 ^ q.2.1.length + q.1.1 ^ q.1.2.length + q.2.2.length + 1) + 4) +
            (encPar q.1).length + (encList encNat q.1.2).length) ≤
      500 * 32 ^ D * ((q.1.1 ^ q.2.1.length + q.1.1 ^ q.1.2.length + q.2.2.length + 1) *
        (q.1.1 + (encList encNat q.1.2).length + (encList encNat q.2.1).length + 1) ^ D + 1) := by
  intro encPar encS encQ D
  rintro ⟨⟨k, Bt⟩, ⟨B0, tab0⟩⟩
  set q : (ℕ × List ℕ) × (List ℕ × List Bool) := ((k, Bt), (B0, tab0))
  set S := k + (encList encNat Bt).length + (encList encNat B0).length + 1
  set M := k ^ B0.length + k ^ Bt.length + tab0.length + 1
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  have hBt_len : Bt.length ≤ (encList encNat Bt).length := length_le_length_encList encNat Bt
  have hEncPar : (encPar q.1).length ≤ 4 * S := by
    simp only [encPar, q, length_encPair, encUnary_apply, List.length_replicate, S]; omega
  have hEncQ : (encQ q).length ≤ 16 * S + tab0.length := by
    simp only [encQ, encPar, encS, q, length_encPair, encUnary_apply, encBits_apply,
      List.length_replicate, S]; omega
  have h32D : 32 ^ Ds ≤ 32 ^ D := Nat.pow_le_pow_right (by decide) (by omega)
  have h32_pos : 1 ≤ 32 ^ D := Nat.one_le_pow _ _ (by decide)
  have hSD : ∀ e ≤ D, S ^ e ≤ S ^ D := fun e he ↦ Nat.pow_le_pow_right hS1 he
  have hS1_le : S ≤ S ^ D := Nat.le_self_pow (by omega) S
  have hS2_le : S ^ 2 ≤ S ^ D := hSD 2 (by omega)
  have hMS_pos : S ^ D ≤ M * S ^ D := Nat.le_mul_of_pos_left _ hM1
  have hM_le : M ≤ M * S ^ D := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hS1)
  have h32MS : M * S ^ D ≤ 32 ^ D * (M * S ^ D) := Nat.le_mul_of_pos_left _ h32_pos
  have hDs_prod : (Bt.length + 1) * (200 * M * (32 * S) ^ Ds) ≤ 200 * (32 ^ D * (M * S ^ D)) := by
    have h1 : (Bt.length + 1) * (32 * S) ^ Ds ≤ 32 ^ D * S ^ D := by
      rw [Nat.mul_pow]
      calc (Bt.length + 1) * (32 ^ Ds * S ^ Ds)
          ≤ S * (32 ^ Ds * S ^ Ds) := Nat.mul_le_mul_right _ (by omega)
        _ = 32 ^ Ds * (S * S ^ Ds) := by ring
        _ = 32 ^ Ds * S ^ (Ds + 1) := by rw [← pow_succ']
        _ ≤ 32 ^ D * S ^ D := Nat.mul_le_mul h32D (hSD _ (by omega))
    calc (Bt.length + 1) * (200 * M * (32 * S) ^ Ds)
        = 200 * M * ((Bt.length + 1) * (32 * S) ^ Ds) := by ring
      _ ≤ 200 * M * (32 ^ D * S ^ D) := Nat.mul_le_mul_left _ h1
      _ = 200 * (32 ^ D * (M * S ^ D)) := by ring
  have hrest : (Bt.length + 1) * (2 * ((encList encNat B0).length + (encList encNat Bt).length) +
      M + 4 + (encPar q.1).length + (encList encNat Bt).length) ≤ 16 * (M * S ^ D) := by
    have hB0Bt : (encList encNat B0).length + (encList encNat Bt).length ≤ S := by
      dsimp only [S]; omega
    have h1 : 2 * ((encList encNat B0).length + (encList encNat Bt).length) + M + 4 +
        (encPar q.1).length + (encList encNat Bt).length ≤ M + 12 * S := by omega
    have h2 : (Bt.length + 1) * M ≤ M * S ^ D := by
      calc (Bt.length + 1) * M ≤ S * M := Nat.mul_le_mul_right M (by omega)
        _ = M * S := Nat.mul_comm _ _
        _ ≤ M * S ^ D := Nat.mul_le_mul_left M hS1_le
    have h3 : (Bt.length + 1) * (12 * S) ≤ 12 * (M * S ^ D) := by
      calc (Bt.length + 1) * (12 * S) ≤ S * (12 * S) := Nat.mul_le_mul_right _ (by omega)
        _ = 12 * S ^ 2 := by ring
        _ ≤ 12 * S ^ D := Nat.mul_le_mul_left 12 hS2_le
        _ ≤ 12 * (M * S ^ D) := Nat.mul_le_mul_left 12 hMS_pos
    have hsp : (Bt.length + 1) * (M + 12 * S) =
        (Bt.length + 1) * M + (Bt.length + 1) * (12 * S) := Nat.mul_add _ _ _
    have hmul := Nat.mul_le_mul_left (Bt.length + 1) h1
    omega
  have hRHS : 500 * (32 ^ D * (M * S ^ D)) ≤ 500 * 32 ^ D * (M * S ^ D + 1) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hmul_split : (Bt.length + 1) * (200 * M * (32 * S) ^ Ds +
      (2 * ((encList encNat B0).length + (encList encNat Bt).length) + M + 4) +
      (encPar q.1).length + (encList encNat Bt).length) =
      (Bt.length + 1) * (200 * M * (32 * S) ^ Ds) +
      (Bt.length + 1) * (2 * ((encList encNat B0).length + (encList encNat Bt).length) +
        M + 4 + (encPar q.1).length + (encList encNat Bt).length) := by ring
  have hS_MSD : S ≤ M * S ^ D := hS1_le.trans hMS_pos
  change (encQ q).length + (encQ q).length + (encQ q).length +
      (Bt.length + 1) * (200 * M * (32 * S) ^ Ds +
        (2 * ((encList encNat B0).length + (encList encNat Bt).length) + M + 4) +
        (encPar q.1).length + (encList encNat Bt).length) ≤
    500 * 32 ^ D * (M * S ^ D + 1)
  rw [hmul_split]
  omega

private theorem computableInO_bvLiftPhase :
    ∃ D : ℕ, ComputableInO
      (fun q : (ℕ × List ℕ) × (List ℕ × List Bool) ↦ bvLiftPhase q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary (encList encNat)) (encPair (encList encNat) encBits))
      (encPair (encList encNat) encBits)
      (fun q ↦ (q.1.1 ^ q.2.1.length + q.1.1 ^ q.1.2.length + q.2.2.length + 1) *
        (q.1.1 + (encList encNat q.1.2).length + (encList encNat q.2.1).length + 1) ^ D)
      (fun q ↦ (q.1.1 ^ q.2.1.length + q.1.1 ^ q.1.2.length + q.2.2.length + 1) *
        (q.1.1 + (encList encNat q.1.2).length + (encList encNat q.2.1).length + 1) ^ D) := by
  let encPar := encPair encUnary (encList encNat)
  let encS := encPair (encList encNat) encBits
  let encQ := encPair encPar encS
  let Q := (ℕ × List ℕ) × (List ℕ × List Bool)
  obtain ⟨D1, D2, D3, D4, hstep⟩ := computableInO_bvLiftStep
  set Ds := max (max D1 D2) (max D3 D4) + 3
  have hstep_bd := bvLiftPhase_step_bound D1 D2 D3 D4
  have hfold := ComputableInO.foldlWith
    (par := fun q : Q ↦ q.1)
    (list := fun q : Q ↦ q.1.2)
    (init := fun q : Q ↦ q.2)
    (step := fun p ↦ bvLiftStep p.1 p.2)
    (ComputableInO.fst encPar encS)
    ((ComputableInO.snd encUnary (encList encNat)).comp_linear (ComputableInO.fst encPar encS))
    (ComputableInO.snd encPar encS)
    (hstep.of_enc_eq fun _ ↦ rfl)
    (R := fun q ↦ 200 * (q.1.1 ^ q.2.1.length + q.1.1 ^ q.1.2.length + q.2.2.length + 1) *
      (32 * (q.1.1 + (encList encNat q.1.2).length + (encList encNat q.2.1).length + 1)) ^ Ds)
    (Q := fun q ↦ 200 * (q.1.1 ^ q.2.1.length + q.1.1 ^ q.1.2.length + q.2.2.length + 1) *
      (32 * (q.1.1 + (encList encNat q.1.2).length + (encList encNat q.2.1).length + 1)) ^ Ds)
    (B := fun q ↦ 2 * ((encList encNat q.2.1).length + (encList encNat q.1.2).length) +
      (q.1.1 ^ q.2.1.length + q.1.1 ^ q.1.2.length + q.2.2.length + 1) + 4)
    (fun q i hi ↦ hstep_bd q i hi)
    (fun q i hi ↦ hstep_bd q i hi)
    (fun q i _ ↦ by
      obtain ⟨_, hbenc, hbt⟩ := bvLiftPhase_fold_bounds q.1.1 q.1.2 (q.1.2.take i) q.2
        (M1 := q.2.1.length) (Mtab :=
          q.1.1 ^ q.2.1.length + q.1.1 ^ q.1.2.length + q.2.2.length + 1)
        (le_max_left _ _) (by omega) (by omega)
      have htk := encList_take_le q.1.2 i
      simp only [encS, length_encPair, encBits_apply]; omega)
  set D := Ds + 4
  have hts := bvLiftPhase_total_bound Ds
  refine ⟨D, (hfold.of_enc_eq fun _ ↦ rfl).mono (500 * 32 ^ D) (fun q ↦ hts q) (fun q ↦ ?_)⟩
  have h1 := hts q
  have hle : 200 * (q.1.1 ^ q.2.1.length + q.1.1 ^ q.1.2.length + q.2.2.length + 1) *
        (32 * (q.1.1 + (encList encNat q.1.2).length + (encList encNat q.2.1).length + 1)) ^ Ds +
      (2 * ((encList encNat q.2.1).length + (encList encNat q.1.2).length) +
        (q.1.1 ^ q.2.1.length + q.1.1 ^ q.1.2.length + q.2.2.length + 1) + 4) +
      (encPar q.1).length + (encList encNat q.1.2).length ≤
      (q.1.2.length + 1) *
        (200 * (q.1.1 ^ q.2.1.length + q.1.1 ^ q.1.2.length + q.2.2.length + 1) *
            (32 * (q.1.1 + (encList encNat q.1.2).length + (encList encNat q.2.1).length +
              1)) ^ Ds +
          (2 * ((encList encNat q.2.1).length + (encList encNat q.1.2).length) +
            (q.1.1 ^ q.2.1.length + q.1.1 ^ q.1.2.length + q.2.2.length + 1) + 4) +
          (encPar q.1).length + (encList encNat q.1.2).length) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hEq : (encPair encPar encS q).length = (encQ q).length := rfl
  rw [hEq]
  dsimp only [encQ, encPar, encS, D] at h1 hle ⊢
  omega

private theorem computableInO_bvAlignPhase :
    ∃ D : ℕ, ComputableInO
      (fun q : (ℕ × List ℕ) × (List ℕ × List Bool) ↦ bvAlignPhase q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary (encList encNat)) (encPair (encList encNat) encBits))
      (encPair (encList encNat) encBits)
      (fun q ↦ (q.1.1 ^ q.2.1.length + q.2.2.length + 1) *
        (q.1.1 + (encList encNat q.1.2).length + (encList encNat q.2.1).length + 1) ^ D)
      (fun q ↦ (q.1.1 ^ q.2.1.length + q.2.2.length + 1) *
        (q.1.1 + (encList encNat q.1.2).length + (encList encNat q.2.1).length + 1) ^ D) := by
  obtain ⟨Dm, hmove⟩ := computableInO_bvMoveToEndSafe
  let encPar := encPair encUnary (encList encNat)
  let encS := encPair (encList encNat) encBits
  let encQ := encPair encPar encS
  let Q := (ℕ × List ℕ) × (List ℕ × List Bool)
  let encStep := encPair (encPair encUnary encS) encNat
  let StepIn := (ℕ × (List ℕ × List Bool)) × ℕ
  let encSm := encPair (encPair encUnary (encList encNat)) encNat
  let Sm := (ℕ × List ℕ) × ℕ
  have hsmall : ComputableInO (fun s : StepIn ↦ ((s.1.1, s.1.2.1), s.2)) encStep encSm
      (fun s ↦ (encStep s).length) (fun s ↦ (encStep s).length) := by
    have h1 := ComputableInO.fst (encPair encUnary encS) encNat
    have hk := (ComputableInO.fst encUnary encS).comp_linear h1
    have hB := (ComputableInO.fst (encList encNat) encBits).comp_linear
      ((ComputableInO.snd encUnary encS).comp_linear h1)
    have hv := ComputableInO.snd (encPair encUnary encS) encNat
    exact ((hk.prod hB).prod hv).mono 4 (fun _ ↦ by dsimp only [encStep]; omega)
      (fun _ ↦ by dsimp only [encStep]; omega)
  have htabS : ComputableInO (fun s : StepIn ↦ s.1.2.2) encStep encBits
      (fun s ↦ (encStep s).length) (fun s ↦ (encStep s).length) :=
    (ComputableInO.snd (encList encNat) encBits).comp_linear
      ((ComputableInO.snd encUnary encS).comp_linear
        (ComputableInO.fst (encPair encUnary encS) encNat))
  have hsS : ComputableInO (fun s : StepIn ↦ s.1.2) encStep encS
      (fun s ↦ (encStep s).length) (fun s ↦ (encStep s).length) :=
    (ComputableInO.snd encUnary encS).comp_linear (ComputableInO.fst (encPair encUnary encS) encNat)
  have hidx_poly : ComputableInPolyTime (fun p : Sm ↦ p.1.2.idxOf p.2) encSm encUnary :=
    (ComputableInPolyTime.idxOf encNat).comp
      (((ComputableInPolyTime.snd encUnary (encList encNat)).comp
        (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
  have hcond_poly : ComputableInPolyTime (fun p : Sm ↦ decide (p.1.2.idxOf p.2 < p.1.2.length))
      encSm encBool :=
    ComputableInPolyTime.unary_lt' hidx_poly (by fun_prop)
  have hrot_poly : ComputableInPolyTime
      (fun p : Sm ↦ p.1.2.take (p.1.2.idxOf p.2) ++ p.1.2.drop (p.1.2.idxOf p.2 + 1) ++ [p.2])
      encSm (encList encNat) := by
    have hB : ComputableInPolyTime (fun p : Sm ↦ p.1.2) encSm (encList encNat) := by fun_prop
    have ht := ComputableInPolyTime.listTakeWithInput hB hidx_poly
    have hd := ComputableInPolyTime.listDropWithInput hB
      (ComputableInPolyTime.unary_add' hidx_poly (ComputableInPolyTime.const 1))
    have hsing : ComputableInPolyTime (fun p : Sm ↦ [p.2]) encSm (encList encNat) :=
      (ComputableInPolyTime.snd (encPair encUnary (encList encNat)) encNat).cons'
        (ComputableInPolyTime.const [])
    exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' ht hd) hsing
  have hklp_poly : ComputableInPolyTime (fun p : Sm ↦ ((p.1.1, p.1.2.length), p.1.2.idxOf p.2))
      encSm (encPair (encPair encUnary encUnary) encUnary) :=
    ((by fun_prop : ComputableInPolyTime (fun p : Sm ↦ p.1.1) encSm encUnary).prod
      (by fun_prop : ComputableInPolyTime (fun p : Sm ↦ p.1.2.length) encSm encUnary)).prod
        hidx_poly
  obtain ⟨D1, hcondO⟩ := computableInO_comp_poly hcond_poly hsmall
  obtain ⟨D2, hrotO⟩ := computableInO_comp_poly hrot_poly hsmall
  obtain ⟨D3, hklpO⟩ := computableInO_comp_poly hklp_poly hsmall
  have hmove_s := hmove.comp (hklpO.prod htabS)
  have hstep := hcondO.ite (hrotO.prod hmove_s) hsS
  set Ds := max Dm (max D1 (max D2 D3)) + 3
  have hstep_bd : ∀ (q : Q) (i : ℕ) (hi : i < q.1.2.length),
      let st := (q.1.2.take i).foldl (bvAlignStep q.1.1) q.2
      let sIn : StepIn := ((q.1.1, st), q.1.2[i])
      let Lsm := (encSm ((q.1.1, st.1), q.1.2[i])).length + 1
      (encStep sIn).length + Lsm ^ D1 +
        (if decide (st.1.idxOf q.1.2[i] < st.1.length) = true then
          (encStep sIn).length + Lsm ^ D2 +
            ((encStep sIn).length + Lsm ^ D3 + (encStep sIn).length +
              (q.1.1 ^ st.1.length + st.2.length + 1) *
                (q.1.1 + st.1.length + st.1.idxOf q.1.2[i] + 1) ^ Dm)
        else (encStep sIn).length) ≤
      200 * (q.1.1 ^ q.2.1.length + q.2.2.length + 1) *
        (16 * (q.1.1 + (encList encNat q.1.2).length + (encList encNat q.2.1).length +
          1)) ^ Ds := by
    rintro ⟨⟨k, Bt⟩, ⟨B0, tab0⟩⟩ i hi
    set M := k ^ B0.length + tab0.length + 1
    set S := k + (encList encNat Bt).length + (encList encNat B0).length + 1
    obtain ⟨hbl, hbenc, hbt⟩ := bvAlignPhase_fold_bounds k (Bt.take i) (B0, tab0)
      (M1 := B0.length) (Mtab := M) le_rfl (by dsimp only [M]; omega) (by dsimp only [M]; omega)
    dsimp only at hbl hbenc hbt
    generalize (Bt.take i).foldl (bvAlignStep k) (B0, tab0) = st at hbl hbenc hbt ⊢
    have hv_len : (encNat Bt[i]).length ≤ (encList encNat Bt).length :=
      encNat_getElem_le_encList Bt hi
    have hB0_len : B0.length ≤ (encList encNat B0).length := length_le_length_encList encNat B0
    have hS1 : 1 ≤ S := by dsimp only [S]; omega
    have hM1 : 1 ≤ M := by dsimp only [M]; omega
    have h16S1 : 1 ≤ 16 * S := by omega
    have hSm_le : (encSm ((k, st.1), Bt[i])).length + 1 ≤ 16 * S := by
      simp only [encSm, length_encPair, encUnary_apply, List.length_replicate, S]; omega
    have hStepL : (encStep ((k, st), Bt[i])).length ≤ 32 * S + 4 * M := by
      simp only [encStep, encS, length_encPair, encUnary_apply, encBits_apply,
        List.length_replicate, S]; omega
    have hpow_st : k ^ st.1.length ≤ M :=
      (pow_le_pow_add_one k st.1.length B0.length hbl).trans (by dsimp only [M]; omega)
    have hpow_e : ∀ e ≤ Ds, ((encSm ((k, st.1), Bt[i])).length + 1) ^ e ≤ (16 * S) ^ Ds :=
      fun e he ↦ (Nat.pow_le_pow_left hSm_le e).trans (Nat.pow_le_pow_right h16S1 he)
    have h16_le : 16 * S ≤ (16 * S) ^ Ds := Nat.le_self_pow (by omega) _
    have h1_le : 1 ≤ (16 * S) ^ Ds := Nat.one_le_pow _ _ h16S1
    have hP1 : (16 * S) ^ Ds ≤ M * (16 * S) ^ Ds := Nat.le_mul_of_pos_left _ hM1
    have hP2 : M ≤ M * (16 * S) ^ Ds := Nat.le_mul_of_pos_right _ h1_le
    have h200 : 200 * M * (16 * S) ^ Ds = 200 * (M * (16 * S) ^ Ds) := by ring
    dsimp only
    rw [h200]
    split_ifs with hp
    · simp only [decide_eq_true_eq] at hp
      have hpow_m : (k + st.1.length + st.1.idxOf Bt[i] + 1) ^ Dm ≤ (16 * S) ^ Ds :=
        (Nat.pow_le_pow_left (by dsimp only [S]; omega) Dm).trans
          (Nat.pow_le_pow_right h16S1 (by omega))
      have hPm : (k ^ st.1.length + st.2.length + 1) * (k + st.1.length + st.1.idxOf Bt[i] +
        1) ^ Dm ≤
          3 * (M * (16 * S) ^ Ds) := by
        calc _ ≤ (3 * M) * (16 * S) ^ Ds := Nat.mul_le_mul (by omega) hpow_m
          _ = 3 * (M * (16 * S) ^ Ds) := by ring
      have hA1 := hpow_e D1 (by omega); have hA2 := hpow_e D2 (by omega)
      have hA3 := hpow_e D3 (by omega)
      omega
    · have hA1 := hpow_e D1 (by omega)
      omega
  have hfold := ComputableInO.foldlWith
    (par := fun q : Q ↦ q.1.1)
    (list := fun q : Q ↦ q.1.2)
    (init := fun q : Q ↦ q.2)
    (step := bvAlignStep)
    ((ComputableInO.fst encUnary (encList encNat)).comp_linear (ComputableInO.fst encPar encS))
    ((ComputableInO.snd encUnary (encList encNat)).comp_linear (ComputableInO.fst encPar encS))
    (ComputableInO.snd encPar encS)
    (hstep.of_enc_eq fun _ ↦ rfl)
    (R := fun q ↦ 200 * (q.1.1 ^ q.2.1.length + q.2.2.length + 1) *
      (16 * (q.1.1 + (encList encNat q.1.2).length + (encList encNat q.2.1).length + 1)) ^ Ds)
    (Q := fun q ↦ 200 * (q.1.1 ^ q.2.1.length + q.2.2.length + 1) *
      (16 * (q.1.1 + (encList encNat q.1.2).length + (encList encNat q.2.1).length + 1)) ^ Ds)
    (B := fun q ↦ 2 * (encList encNat q.2.1).length + (q.1.1 ^ q.2.1.length + q.2.2.length + 1) + 4)
    (fun q i hi ↦ hstep_bd q i hi)
    (fun q i hi ↦ hstep_bd q i hi)
    (fun q i _ ↦ by
      obtain ⟨_, hbenc, hbt⟩ := bvAlignPhase_fold_bounds q.1.1 (q.1.2.take i) q.2
        (M1 := q.2.1.length) (Mtab := q.1.1 ^ q.2.1.length + q.2.2.length + 1)
        le_rfl (by omega) (by omega)
      simp only [encS, length_encPair, encBits_apply]; omega)
  set D := Ds + 4
  have hts : ∀ q : Q,
      (encQ q).length + (encQ q).length + (encQ q).length +
        (q.1.2.length + 1) *
          (200 * (q.1.1 ^ q.2.1.length + q.2.2.length + 1) *
              (16 * (q.1.1 + (encList encNat q.1.2).length + (encList encNat q.2.1).length +
                1)) ^ Ds +
            (2 * (encList encNat q.2.1).length + (q.1.1 ^ q.2.1.length + q.2.2.length + 1) + 4) +
            (encUnary q.1.1).length + (encList encNat q.1.2).length) ≤
      500 * 16 ^ D * ((q.1.1 ^ q.2.1.length + q.2.2.length + 1) *
        (q.1.1 + (encList encNat q.1.2).length + (encList encNat q.2.1).length + 1) ^ D + 1) := by
    rintro ⟨⟨k, Bt⟩, ⟨B0, tab0⟩⟩
    set q : Q := ((k, Bt), (B0, tab0))
    set S := k + (encList encNat Bt).length + (encList encNat B0).length + 1
    set M := k ^ B0.length + tab0.length + 1
    have hS1 : 1 ≤ S := by dsimp only [S]; omega
    have hM1 : 1 ≤ M := by dsimp only [M]; omega
    have hBt_len : Bt.length ≤ (encList encNat Bt).length := length_le_length_encList encNat Bt
    have hEncQ : (encQ q).length ≤ 16 * S + tab0.length := by
      simp only [encQ, encPar, encS, q, length_encPair, encUnary_apply, encBits_apply,
        List.length_replicate, S]; omega
    have hUk : (encUnary k).length = k := by simp [encUnary_apply]
    have h16D : 16 ^ Ds ≤ 16 ^ D := Nat.pow_le_pow_right (by decide) (by omega)
    have h16_pos : 1 ≤ 16 ^ D := Nat.one_le_pow _ _ (by decide)
    have hSD : ∀ e ≤ D, S ^ e ≤ S ^ D := fun e he ↦ Nat.pow_le_pow_right hS1 he
    have hS1_le : S ≤ S ^ D := Nat.le_self_pow (by omega) S
    have hS2_le : S ^ 2 ≤ S ^ D := hSD 2 (by omega)
    have hMS_pos : S ^ D ≤ M * S ^ D := Nat.le_mul_of_pos_left _ hM1
    have hM_le : M ≤ M * S ^ D := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hS1)
    have h16MS : M * S ^ D ≤ 16 ^ D * (M * S ^ D) := Nat.le_mul_of_pos_left _ h16_pos
    have hDs_prod : (Bt.length + 1) * (200 * M * (16 * S) ^ Ds) ≤ 200 * (16 ^ D * (M * S ^ D)) := by
      have h1 : (Bt.length + 1) * (16 * S) ^ Ds ≤ 16 ^ D * S ^ D := by
        rw [Nat.mul_pow]
        calc (Bt.length + 1) * (16 ^ Ds * S ^ Ds)
            ≤ S * (16 ^ Ds * S ^ Ds) := Nat.mul_le_mul_right _ (by omega)
          _ = 16 ^ Ds * (S * S ^ Ds) := by ring
          _ = 16 ^ Ds * S ^ (Ds + 1) := by rw [← pow_succ']
          _ ≤ 16 ^ D * S ^ D := Nat.mul_le_mul h16D (hSD _ (by omega))
      calc (Bt.length + 1) * (200 * M * (16 * S) ^ Ds)
          = 200 * M * ((Bt.length + 1) * (16 * S) ^ Ds) := by ring
        _ ≤ 200 * M * (16 ^ D * S ^ D) := Nat.mul_le_mul_left _ h1
        _ = 200 * (16 ^ D * (M * S ^ D)) := by ring
    have hrest : (Bt.length + 1) * (2 * (encList encNat B0).length + M + 4 + k +
        (encList encNat Bt).length) ≤ 12 * (M * S ^ D) := by
      have h1 : 2 * (encList encNat B0).length + M + 4 + k + (encList encNat Bt).length ≤
          M + 8 * S := by dsimp only [S]; omega
      have h2 : (Bt.length + 1) * M ≤ M * S ^ D := by
        calc (Bt.length + 1) * M ≤ S * M := Nat.mul_le_mul_right M (by omega)
          _ = M * S := by ring
          _ ≤ M * S ^ D := Nat.mul_le_mul_left M hS1_le
      have h3 : (Bt.length + 1) * (8 * S) ≤ 8 * (M * S ^ D) := by
        calc (Bt.length + 1) * (8 * S) ≤ S * (8 * S) := Nat.mul_le_mul_right _ (by omega)
          _ = 8 * S ^ 2 := by ring
          _ ≤ 8 * S ^ D := Nat.mul_le_mul_left 8 hS2_le
          _ ≤ 8 * (M * S ^ D) := Nat.mul_le_mul_left 8 hMS_pos
      have hsp : (Bt.length + 1) * (M + 8 * S) =
        (Bt.length + 1) * M + (Bt.length + 1) * (8 * S) := by
        ring
      have hmul := Nat.mul_le_mul_left (Bt.length + 1) h1
      omega
    have hRHS : 500 * (16 ^ D * (M * S ^ D)) ≤ 500 * 16 ^ D * (M * S ^ D + 1) := by
      have : 500 * (16 ^ D * (M * S ^ D)) = 500 * 16 ^ D * (M * S ^ D) := by ring
      rw [this]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    have hmul_split : (Bt.length + 1) * (200 * M * (16 * S) ^ Ds +
        (2 * (encList encNat B0).length + M + 4) + k + (encList encNat Bt).length) =
        (Bt.length + 1) * (200 * M * (16 * S) ^ Ds) +
        (Bt.length + 1) * (2 * (encList encNat B0).length + M + 4 + k +
          (encList encNat Bt).length) := by ring
    have hS_MSD : S ≤ M * S ^ D := hS1_le.trans hMS_pos
    change (encQ q).length + (encQ q).length + (encQ q).length +
        (Bt.length + 1) * (200 * M * (16 * S) ^ Ds +
          (2 * (encList encNat B0).length + M + 4) + (encUnary k).length +
          (encList encNat Bt).length) ≤
      500 * 16 ^ D * (M * S ^ D + 1)
    rw [hUk, hmul_split]
    omega
  refine ⟨D, (hfold.of_enc_eq fun _ ↦ rfl).mono (500 * 16 ^ D) (fun q ↦ hts q) (fun q ↦ ?_)⟩
  have h1 := hts q
  have hle : 200 * (q.1.1 ^ q.2.1.length + q.2.2.length + 1) *
        (16 * (q.1.1 + (encList encNat q.1.2).length + (encList encNat q.2.1).length + 1)) ^ Ds +
      (2 * (encList encNat q.2.1).length + (q.1.1 ^ q.2.1.length + q.2.2.length + 1) + 4) +
      (encUnary q.1.1).length + (encList encNat q.1.2).length ≤
      (q.1.2.length + 1) *
        (200 * (q.1.1 ^ q.2.1.length + q.2.2.length + 1) *
            (16 * (q.1.1 + (encList encNat q.1.2).length + (encList encNat q.2.1).length +
              1)) ^ Ds +
          (2 * (encList encNat q.2.1).length + (q.1.1 ^ q.2.1.length + q.2.2.length + 1) + 4) +
          (encUnary q.1.1).length + (encList encNat q.1.2).length) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hEq : (encPair encPar encS q).length = (encQ q).length := rfl
  rw [hEq]
  dsimp only [encQ, encPar, encS, D] at h1 hle ⊢
  omega

/-- Linear-in-table-size `ComputableInO` certificate for `bvProjectAndLift`. -/
theorem computableInO_bvProjectAndLift :
    ∃ D : ℕ, ComputableInO
      (fun q : ((ℕ × List ℕ) × List ℕ) × List Bool ↦
        bvProjectAndLift q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary (encList encNat)) (encList encNat)) encBits)
      encBits
      (fun q ↦ (q.1.1.1 ^ q.1.1.2.length + q.1.1.1 ^ q.1.2.length + q.2.length + 1) *
        (q.1.1.1 + (encList encNat q.1.1.2).length + (encList encNat q.1.2).length + 1) ^ D)
      (fun q ↦ (q.1.1.1 ^ q.1.1.2.length + q.1.1.1 ^ q.1.2.length + q.2.length + 1) *
        (q.1.1.1 + (encList encNat q.1.1.2).length + (encList encNat q.1.2).length + 1) ^ D) := by
  obtain ⟨D1, hproj⟩ := computableInO_bvProjectPhase
  obtain ⟨D2, hlift⟩ := computableInO_bvLiftPhase
  obtain ⟨D3, halign⟩ := computableInO_bvAlignPhase
  let encP := encPair (encPair encUnary (encList encNat)) (encList encNat)
  let encQ := encPair encP encBits
  let encS := encPair (encList encNat) encBits
  let encPar := encPair encUnary (encList encNat)
  let Q := ((ℕ × List ℕ) × List ℕ) × List Bool
  have hpar : ComputableInO (fun q : Q ↦ (q.1.1.1, q.1.2)) encQ encPar
      (fun q ↦ (encQ q).length) (fun q ↦ (encQ q).length) := by
    have hP := ComputableInO.fst encP encBits
    have hk := (ComputableInO.fst encUnary (encList encNat)).comp_linear
      ((ComputableInO.fst (encPair encUnary (encList encNat)) (encList encNat)).comp_linear hP)
    have hBt :=
      (ComputableInO.snd (encPair encUnary (encList encNat)) (encList encNat)).comp_linear hP
    exact (hk.prod hBt).mono 4 (fun _ ↦ by dsimp only [encQ]; omega)
      (fun _ ↦ by dsimp only [encQ]; omega)
  have h12 := hlift.comp (hpar.prod hproj)
  have h123 := halign.comp (hpar.prod h12)
  have hall := (ComputableInO.snd (encList encNat) encBits).comp h123
  set D := max D1 (max D2 D3) + 2
  have hts : ∀ q : Q,
      (encQ q).length +
        ((encQ q).length +
          ((q.1.1.1 ^ q.1.1.2.length + q.2.length + 1) *
            (q.1.1.1 + (encList encNat q.1.1.2).length + (encList encNat q.1.2).length + 1) ^ D1) +
          ((q.1.1.1 ^ (bvProjectPhase q.1.1.1 q.1.1.2 q.1.2 q.2).1.length +
              q.1.1.1 ^ q.1.2.length + (bvProjectPhase q.1.1.1 q.1.1.2 q.1.2 q.2).2.length + 1) *
            (q.1.1.1 + (encList encNat q.1.2).length +
              (encList encNat (bvProjectPhase q.1.1.1 q.1.1.2 q.1.2 q.2).1).length + 1) ^ D2)) +
        ((q.1.1.1 ^
              (bvLiftPhase q.1.1.1 q.1.2 (bvProjectPhase q.1.1.1 q.1.1.2 q.1.2 q.2)).1.length +
            (bvLiftPhase q.1.1.1 q.1.2 (bvProjectPhase q.1.1.1 q.1.1.2 q.1.2 q.2)).2.length + 1) *
          (q.1.1.1 + (encList encNat q.1.2).length +
            (encList encNat (bvLiftPhase q.1.1.1 q.1.2
              (bvProjectPhase q.1.1.1 q.1.1.2 q.1.2 q.2)).1).length + 1) ^ D3) +
        (encS (bvAlignPhase q.1.1.1 q.1.2
          (bvLiftPhase q.1.1.1 q.1.2 (bvProjectPhase q.1.1.1 q.1.1.2 q.1.2 q.2)))).length ≤
      128 * 2 ^ D * ((q.1.1.1 ^ q.1.1.2.length + q.1.1.1 ^ q.1.2.length + q.2.length + 1) *
        (q.1.1.1 + (encList encNat q.1.1.2).length + (encList encNat q.1.2).length + 1) ^ D +
          1) := by
    rintro ⟨⟨⟨k, Bc⟩, Bt⟩, tab⟩
    set q : Q := (((k, Bc), Bt), tab)
    set S := k + (encList encNat Bc).length + (encList encNat Bt).length + 1
    set M := k ^ Bc.length + k ^ Bt.length + tab.length + 1
    obtain ⟨h1l0, h1enc0, h1t0⟩ := bvProjectPhase_fold_bounds k Bc Bt tab (List.range Bc.length)
    have h1l : (bvProjectPhase k Bc Bt tab).1.length ≤ Bc.length := h1l0
    have h1enc : (encList encNat (bvProjectPhase k Bc Bt tab).1).length ≤
        (encList encNat Bc).length := h1enc0
    have h1t : (bvProjectPhase k Bc Bt tab).2.length ≤ k ^ Bc.length + 1 := h1t0
    obtain ⟨h2l0, h2enc0, h2t0⟩ := bvLiftPhase_fold_bounds k Bt Bt (bvProjectPhase k Bc Bt tab)
      (M1 := Bc.length) (Mtab := M) (h1l.trans (le_max_left _ _))
      (by dsimp only [M]; omega) (by dsimp only [M]; omega)
    have h2l : (bvLiftPhase k Bt (bvProjectPhase k Bc Bt tab)).1.length ≤
        max Bc.length Bt.length := h2l0
    have h2enc : (encList encNat (bvLiftPhase k Bt (bvProjectPhase k Bc Bt tab)).1).length ≤
        (encList encNat (bvProjectPhase k Bc Bt tab).1).length + (encList encNat Bt).length :=
      h2enc0
    have h2t : (bvLiftPhase k Bt (bvProjectPhase k Bc Bt tab)).2.length ≤ M := h2t0
    have hpow_max : k ^ max Bc.length Bt.length + 1 ≤ M := by
      rcases le_total Bc.length Bt.length with h | h
      · rw [max_eq_right h]; dsimp only [M]; omega
      · rw [max_eq_left h]; dsimp only [M]; omega
    obtain ⟨_, h3enc0, h3t0⟩ := bvAlignPhase_fold_bounds k Bt
      (bvLiftPhase k Bt (bvProjectPhase k Bc Bt tab))
      (M1 := max Bc.length Bt.length) (Mtab := M) h2l h2t hpow_max
    have h3enc : (encList encNat (bvAlignPhase k Bt
        (bvLiftPhase k Bt (bvProjectPhase k Bc Bt tab))).1).length ≤
        (encList encNat (bvLiftPhase k Bt (bvProjectPhase k Bc Bt tab)).1).length := h3enc0
    have h3t : (bvAlignPhase k Bt (bvLiftPhase k Bt (bvProjectPhase k Bc Bt tab))).2.length ≤ M :=
      h3t0
    have hpow1 : k ^ (bvProjectPhase k Bc Bt tab).1.length ≤ k ^ Bc.length + 1 :=
      pow_le_pow_add_one k _ _ h1l
    have hpow2 : k ^ (bvLiftPhase k Bt (bvProjectPhase k Bc Bt tab)).1.length ≤ M :=
      (pow_le_pow_add_one k _ _ h2l).trans hpow_max
    have hS1 : 1 ≤ S := by dsimp only [S]; omega
    have hM1 : 1 ≤ M := by dsimp only [M]; omega
    have hSD : ∀ e ≤ D, S ^ e ≤ S ^ D := fun e he ↦ Nat.pow_le_pow_right hS1 he
    have hS1_le : S ≤ S ^ D := Nat.le_self_pow (by omega) S
    have h2D : 1 ≤ 2 ^ D := Nat.one_le_pow _ _ (by decide)
    have hMS_pos : S ^ D ≤ M * S ^ D := Nat.le_mul_of_pos_left _ hM1
    have hM_le : M ≤ M * S ^ D := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hS1)
    have h2MS : M * S ^ D ≤ 2 ^ D * (M * S ^ D) := Nat.le_mul_of_pos_left _ h2D
    have hEncQ : (encQ q).length ≤ 32 * S + tab.length := by
      simp only [encQ, encP, q, length_encPair, encUnary_apply, encBits_apply,
        List.length_replicate, S]; omega
    have hEncS3 :
        (encS (bvAlignPhase k Bt (bvLiftPhase k Bt (bvProjectPhase k Bc Bt tab)))).length ≤
        4 * S + M := by
      simp only [encS, length_encPair, encBits_apply]; dsimp only [S]; omega
    have hT1 : (k ^ Bc.length + tab.length + 1) * S ^ D1 ≤ M * S ^ D :=
      Nat.mul_le_mul (by dsimp only [M]; omega) (hSD D1 (by omega))
    have hT2 : (k ^ (bvProjectPhase k Bc Bt tab).1.length + k ^ Bt.length +
        (bvProjectPhase k Bc Bt tab).2.length + 1) *
        (k + (encList encNat Bt).length +
          (encList encNat (bvProjectPhase k Bc Bt tab).1).length + 1) ^ D2 ≤ 4 * (M * S ^ D) := by
      have hpow : (k + (encList encNat Bt).length +
          (encList encNat (bvProjectPhase k Bc Bt tab).1).length + 1) ^ D2 ≤ S ^ D :=
        (Nat.pow_le_pow_left (by dsimp only [S]; omega) D2).trans (hSD D2 (by omega))
      calc _ ≤ (4 * M) * S ^ D := Nat.mul_le_mul (by dsimp only [M]; omega) hpow
        _ = 4 * (M * S ^ D) := by ring
    have hT3 : (k ^ (bvLiftPhase k Bt (bvProjectPhase k Bc Bt tab)).1.length +
        (bvLiftPhase k Bt (bvProjectPhase k Bc Bt tab)).2.length + 1) *
        (k + (encList encNat Bt).length +
          (encList encNat (bvLiftPhase k Bt (bvProjectPhase k Bc Bt tab)).1).length + 1) ^ D3 ≤
        3 * (2 ^ D * (M * S ^ D)) := by
      have hbase : k + (encList encNat Bt).length +
          (encList encNat (bvLiftPhase k Bt (bvProjectPhase k Bc Bt tab)).1).length + 1 ≤
            2 * S := by
        dsimp only [S]; omega
      have hpow : (k + (encList encNat Bt).length +
          (encList encNat (bvLiftPhase k Bt (bvProjectPhase k Bc Bt tab)).1).length + 1) ^ D3 ≤
          2 ^ D * S ^ D := by
        calc _ ≤ (2 * S) ^ D3 := Nat.pow_le_pow_left hbase D3
          _ = 2 ^ D3 * S ^ D3 := Nat.mul_pow _ _ _
          _ ≤ 2 ^ D * S ^ D := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
              (hSD D3 (by omega))
      calc _ ≤ (3 * M) * (2 ^ D * S ^ D) := Nat.mul_le_mul (by omega) hpow
        _ = 3 * (2 ^ D * (M * S ^ D)) := by ring
    have hRHS : 128 * (2 ^ D * (M * S ^ D)) ≤ 128 * 2 ^ D * (M * S ^ D + 1) := by
      have : 128 * (2 ^ D * (M * S ^ D)) = 128 * 2 ^ D * (M * S ^ D) := by ring
      rw [this]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    have hS_MSD : S ≤ M * S ^ D := hS1_le.trans hMS_pos
    have htab_M : tab.length ≤ M := by dsimp only [M]; omega
    change (encQ q).length +
        ((encQ q).length + (k ^ Bc.length + tab.length + 1) * S ^ D1 +
          (k ^ (bvProjectPhase k Bc Bt tab).1.length + k ^ Bt.length +
            (bvProjectPhase k Bc Bt tab).2.length + 1) *
            (k + (encList encNat Bt).length +
              (encList encNat (bvProjectPhase k Bc Bt tab).1).length + 1) ^ D2) +
        (k ^ (bvLiftPhase k Bt (bvProjectPhase k Bc Bt tab)).1.length +
          (bvLiftPhase k Bt (bvProjectPhase k Bc Bt tab)).2.length + 1) *
          (k + (encList encNat Bt).length +
            (encList encNat (bvLiftPhase k Bt (bvProjectPhase k Bc Bt tab)).1).length + 1) ^ D3 +
        (encS (bvAlignPhase k Bt (bvLiftPhase k Bt (bvProjectPhase k Bc Bt tab)))).length ≤
      128 * 2 ^ D * (M * S ^ D + 1)
    omega
  exact ⟨D, (hall.of_enc_eq fun _ ↦ rfl).mono (128 * 2 ^ D) hts hts⟩

end Papers.arxiv_2604_15274
