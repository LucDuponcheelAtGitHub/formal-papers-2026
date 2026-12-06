module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Moeller, "Gelfand and sampling
   numbers of weighted Wiener spaces", arXiv:2611.12558 (v1), https://arxiv.org/abs/2611.12558.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2611_12558.Embeddings

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Hyperbolic Layer Combinatorics and Hausdorff–Young on the Torus

This file formalizes Section 2 combinatorics (`hypLayer`, `hypCross`, `layerCard`,
`invLayerIndex`) and Proposition `prop:Haus_young` (Hausdorff–Young between
`WeightedWienerSpace d 0 q` and `Lp ℂ q' volume`) from arXiv:2611.12558v1.
-/

public section

noncomputable section

open MeasureTheory Filter Finset
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2611_12558


/-- Exact cardinality of the signed dyadic segment `I_n ⊂ ℤ`. -/
theorem card_dyadicIntSegment (n : ℤ) :
    (UnitAddTorus.dyadicIntSegment n).card = if n = 0 then 1 else 2 ^ (n.natAbs - 1) := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have hne : n ≠ 0 := hn.ne
    have hnot : ¬ 0 < n := hn.not_gt
    simp only [UnitAddTorus.dyadicIntSegment_def, hne, ↓reduceIte, hnot]
    rw [Finset.card_image_of_injective _ neg_injective, Int.card_Ico]
    have hsub : (2 : ℤ) ^ n.natAbs - (2 : ℤ) ^ (n.natAbs - 1) = (2 : ℤ) ^ (n.natAbs - 1) := by
      conv_lhs => congr; rw [show n.natAbs = (n.natAbs - 1) + 1 by omega, pow_succ]
      ring
    rw [show (-n).toNat = n.natAbs by omega, hsub]; exact Int.toNat_natCast _
  · simp
  · simp only [UnitAddTorus.dyadicIntSegment_def, hn.ne', ↓reduceIte, hn, Int.card_Ico]
    have hsub : (2 : ℤ) ^ n.natAbs - (2 : ℤ) ^ (n.natAbs - 1) = (2 : ℤ) ^ (n.natAbs - 1) := by
      conv_lhs => congr; rw [show n.natAbs = (n.natAbs - 1) + 1 by omega, pow_succ]
      ring
    rw [show n.toNat = n.natAbs by omega, hsub]; exact Int.toNat_natCast _

/-- Exact cardinality `#I_k = 2 ^ (‖k‖₁ - #{i | k_i ≠ 0})` of a dyadic box `I_k ⊂ ℤ^d`. -/
theorem card_dyadicIntBox {d : ℕ} (k : Fin d → ℤ) :
    (UnitAddTorus.dyadicIntBox k).card =
      2 ^ (UnitAddTorus.dyadicIndexNorm k -
        (Finset.univ.filter fun i : Fin d ↦ k i ≠ 0).card) := by
  rw [UnitAddTorus.dyadicIntBox_def, Fintype.card_piFinset]
  simp_rw [card_dyadicIntSegment]
  set S : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ k i ≠ 0
  have hprod : ∏ i : Fin d, (if k i = 0 then 1 else 2 ^ ((k i).natAbs - 1)) =
      ∏ i ∈ S, 2 ^ ((k i).natAbs - 1) := by
    have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬k i ≠ 0),
        (if k i = 0 then 1 else 2 ^ ((k i).natAbs - 1)) = 1 := Finset.prod_eq_one fun i hi ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (not_not.mp (Finset.mem_filter.mp hi).2) h
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin d ↦ k i ≠ 0), h1, mul_one]
    exact Finset.prod_congr rfl fun i hi ↦
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_filter.mp hi).2)
  rw [hprod, Finset.prod_pow_eq_pow_sum]
  congr 1
  have h1 : ∑ i ∈ S, ((k i).natAbs - 1) + S.card = ∑ i ∈ S, (k i).natAbs := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have := Int.natAbs_pos.mpr (Finset.mem_filter.mp hi).2; omega
  have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬k i ≠ 0), (k i).natAbs = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [not_not.mp (Finset.mem_filter.mp hi).2, Int.natAbs_zero]
  have hnorm : UnitAddTorus.dyadicIndexNorm k = ∑ i ∈ S, (k i).natAbs := by
    rw [UnitAddTorus.dyadicIndexNorm_def,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d ↦ k i ≠ 0),
      hzero, add_zero]
  omega

/-- Source erratum check (`eq:Vol_Ik`): at `k = 0` and `1 ≤ d`, `#I_0 = 1 ≠ 2^(0 - d)`. -/
theorem card_dyadicIntBox_zero_ne {d : ℕ} (hd : 1 ≤ d) :
    ((UnitAddTorus.dyadicIntBox (0 : Fin d → ℤ)).card : ℝ) ≠
      (2 : ℝ) ^ ((UnitAddTorus.dyadicIndexNorm (0 : Fin d → ℤ) : ℝ) - (d : ℝ)) := by
  rw [card_dyadicIntBox]
  have hn0 : UnitAddTorus.dyadicIndexNorm (0 : Fin d → ℤ) = 0 := by
    simp [UnitAddTorus.dyadicIndexNorm_def]
  simp only [hn0, Nat.zero_sub, pow_zero, Nat.cast_one, Nat.cast_zero, zero_sub]
  have hlt : (2 : ℝ) ^ (-(d : ℝ)) < 1 := by
    rw [Real.rpow_neg zero_le_two]
    exact inv_lt_one_of_one_lt₀ (lt_of_lt_of_le (by norm_num : (1 : ℝ) < (2 : ℝ) ^ (1 : ℝ))
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by exact_mod_cast hd)))
  exact hlt.ne'

theorem mem_dyadicIntSegment_iff {n k : ℤ} :
    k ∈ UnitAddTorus.dyadicIntSegment n ↔
      (n = 0 ∧ k = 0) ∨
      (0 < n ∧ (2 : ℤ) ^ (n.natAbs - 1) ≤ k ∧ k < (2 : ℤ) ^ n.natAbs) ∨
      (n < 0 ∧ (2 : ℤ) ^ (n.natAbs - 1) ≤ -k ∧ -k < (2 : ℤ) ^ n.natAbs) := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · simp only [UnitAddTorus.dyadicIntSegment_def, hn.ne, ↓reduceIte, hn.not_gt, Finset.mem_image,
      Finset.mem_Ico, show (-n).toNat = n.natAbs by omega, false_and, false_or, hn, true_and]
    exact ⟨fun ⟨a, ha, ha'⟩ ↦ by subst ha'; simpa using ha, fun h ↦ ⟨-k, h, neg_neg k⟩⟩
  · simp
  · simp only [UnitAddTorus.dyadicIntSegment_def, hn.ne', ↓reduceIte, hn, Finset.mem_Ico,
      show n.toNat = n.natAbs by omega, false_and, false_or, not_lt_of_gt hn, true_and, or_false]

private theorem pairwiseDisjoint_dyadicIntSegment :
    Set.PairwiseDisjoint (Set.univ : Set ℤ) UnitAddTorus.dyadicIntSegment := by
  intro m _ n _ hmn
  change Disjoint (UnitAddTorus.dyadicIntSegment m) (UnitAddTorus.dyadicIntSegment n)
  rw [Finset.disjoint_left]; intro k hm kn
  rw [mem_dyadicIntSegment_iff] at hm kn
  have hseg : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a ≠ b →
      ¬ ((2 : ℤ) ^ (a - 1) < (2 : ℤ) ^ b ∧ (2 : ℤ) ^ (b - 1) < (2 : ℤ) ^ a) := by
    intro a b _ _ hab ⟨h1, h2⟩
    rcases lt_or_gt_of_ne hab with h | h
    · have : (2 : ℤ) ^ a ≤ (2 : ℤ) ^ (b - 1) := pow_le_pow_right₀ (by norm_num) (by omega); omega
    · have : (2 : ℤ) ^ b ≤ (2 : ℤ) ^ (a - 1) := pow_le_pow_right₀ (by norm_num) (by omega); omega
  rcases hm with ⟨rfl, rfl⟩ | ⟨hm, hm1, hm2⟩ | ⟨hm, hm1, hm2⟩ <;>
    rcases kn with ⟨rfl, _⟩ | ⟨hn, hn1, hn2⟩ | ⟨hn, hn1, hn2⟩
  · exact hmn rfl
  · have : (0 : ℤ) < 2 ^ (n.natAbs - 1) := by positivity
    omega
  · have : (0 : ℤ) < 2 ^ (n.natAbs - 1) := by positivity
    omega
  · have : (0 : ℤ) < 2 ^ (m.natAbs - 1) := by positivity
    omega
  · exact hseg m.natAbs n.natAbs (by omega) (by omega) (fun h ↦ hmn (by omega))
      ⟨hm1.trans_lt hn2, hn1.trans_lt hm2⟩
  · have : (0 : ℤ) < 2 ^ (m.natAbs - 1) := by positivity
    have : (0 : ℤ) < 2 ^ (n.natAbs - 1) := by positivity
    omega
  · have : (0 : ℤ) < 2 ^ (m.natAbs - 1) := by positivity
    omega
  · have : (0 : ℤ) < 2 ^ (m.natAbs - 1) := by positivity
    have : (0 : ℤ) < 2 ^ (n.natAbs - 1) := by positivity
    omega
  · exact hseg m.natAbs n.natAbs (by omega) (by omega) (fun h ↦ hmn (by omega))
      ⟨hm1.trans_lt hn2, hn1.trans_lt hm2⟩

/-- Signed dyadic boxes `I_m` (`m ∈ ℤ^d`) are pairwise disjoint. -/
theorem pairwiseDisjoint_dyadicIntBox (d : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin d → ℤ)) (UnitAddTorus.dyadicIntBox (d := d)) := by
  intro m _ n _ hmn
  change Disjoint (UnitAddTorus.dyadicIntBox m) (UnitAddTorus.dyadicIntBox n)
  rw [Finset.disjoint_left]; intro k hm kn; apply hmn; ext i
  rw [UnitAddTorus.mem_dyadicIntBox] at hm kn; by_contra hne
  exact Finset.disjoint_left.mp
    (pairwiseDisjoint_dyadicIntSegment (Set.mem_univ (m i)) (Set.mem_univ (n i)) hne) (hm i) (kn i)

private theorem existsUnique_dyadicIntSegment (k : ℤ) :
    ∃! m : ℤ, k ∈ UnitAddTorus.dyadicIntSegment m := by
  have hex : ∃ m : ℤ, k ∈ UnitAddTorus.dyadicIntSegment m := by
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · refine ⟨-((Nat.log 2 (-k).toNat + 1 : ℕ) : ℤ), mem_dyadicIntSegment_iff.mpr <|
        Or.inr (Or.inr ⟨by omega, ?_, ?_⟩)⟩
      · rw [show (-((Nat.log 2 (-k).toNat + 1 : ℕ) : ℤ)).natAbs - 1 = Nat.log 2 (-k).toNat by omega]
        exact (Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega : (-k).toNat ≠ 0))).trans (by omega)
      · rw [show (-((Nat.log 2 (-k).toNat + 1 : ℕ) : ℤ)).natAbs = Nat.log 2 (-k).toNat + 1 by omega]
        exact (by omega : -k ≤ ((-k).toNat : ℤ)).trans_lt
          (Nat.cast_lt.mpr (Nat.lt_pow_succ_log_self one_lt_two (-k).toNat))
    · exact ⟨0, by simp⟩
    · refine ⟨(Nat.log 2 k.toNat + 1 : ℕ), mem_dyadicIntSegment_iff.mpr <|
        Or.inr (Or.inl ⟨by omega, ?_, ?_⟩)⟩
      · rw [show (((Nat.log 2 k.toNat + 1 : ℕ) : ℤ)).natAbs - 1 = Nat.log 2 k.toNat by omega]
        exact (Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega : k.toNat ≠ 0))).trans (by omega)
      · rw [show (((Nat.log 2 k.toNat + 1 : ℕ) : ℤ)).natAbs = Nat.log 2 k.toNat + 1 by omega]
        exact (by omega : k ≤ (k.toNat : ℤ)).trans_lt
          (Nat.cast_lt.mpr (Nat.lt_pow_succ_log_self one_lt_two k.toNat))
  obtain ⟨m, hm⟩ := hex
  refine ⟨m, hm, fun m' hm' ↦ by_contra fun hne ↦ Finset.disjoint_left.mp
    (pairwiseDisjoint_dyadicIntSegment (Set.mem_univ m') (Set.mem_univ m) hne) hm' hm⟩

/-- Every frequency `k ∈ ℤ^d` lies in a unique dyadic box `I_m`. -/
theorem existsUnique_dyadicIntBox (d : ℕ) (k : Fin d → ℤ) :
    ∃! m : Fin d → ℤ, k ∈ UnitAddTorus.dyadicIntBox m := by
  choose m hm huniq using fun i : Fin d ↦ existsUnique_dyadicIntSegment (k i)
  exact ⟨m, UnitAddTorus.mem_dyadicIntBox.mpr hm, fun m' hm' ↦ funext fun i ↦
    huniq i (m' i) ((UnitAddTorus.mem_dyadicIntBox.mp hm') i)⟩

private def natSumFinset (d j : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ ↦ Finset.range (j + 1)).filter fun a ↦ ∑ i, a i = j

private theorem sum_range_add_choose (d j : ℕ) :
    ∑ t ∈ Finset.range (j + 1), Nat.choose (t + d) t = Nat.choose (j + d + 1) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, show j + 1 + d = j + d + 1 by omega,
      ← Nat.choose_succ_succ (j + d + 1) j]

private theorem card_natSumFinset (d j : ℕ) :
    (natSumFinset d j).card = Nat.choose (j + d - 1) j := by
  induction d generalizing j with
  | zero =>
    rcases j with _ | j
    · have h1 : natSumFinset 0 0 = {0} := by
        ext a
        simp only [natSumFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
          Finset.mem_singleton, Fin.sum_univ_zero, and_true]
        exact ⟨fun _ ↦ Subsingleton.elim _ _, fun _ i ↦ Fin.elim0 i⟩
      simp [h1]
    · have h0 : natSumFinset 0 (j + 1) = ∅ := by ext a; simp [natSumFinset]
      simp [h0]
  | succ d ih =>
    let T := (Finset.range (j + 1)).sigma fun k ↦ natSumFinset d (j - k)
    have hbij : (natSumFinset (d + 1) j).card = T.card := by
      refine Finset.card_bij (fun a _ ↦ ⟨a 0, Fin.tail a⟩) (fun a ha ↦ ?_) (fun a _ b _ hab ↦ ?_)
        (fun ⟨k, b⟩ hkb ↦ ?_)
      · simp only [natSumFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
          Nat.lt_succ_iff] at ha
        have hsum := ha.2; rw [Fin.sum_univ_succ] at hsum
        simp only [T, Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff, natSumFinset,
          Finset.mem_filter, Fintype.mem_piFinset]
        exact ⟨by omega, fun i ↦ by
          dsimp [Fin.tail]
          have hle_i := Finset.single_le_sum (f := fun i' : Fin d ↦ a i'.succ)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          omega, by dsimp [Fin.tail]; omega⟩
      · simp only [Sigma.mk.inj_iff, heq_eq_eq] at hab
        ext i; exact Fin.cases hab.1 (fun i' ↦ congrFun hab.2 i') i
      · simp only [T, Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff, natSumFinset,
          Finset.mem_filter, Fintype.mem_piFinset] at hkb
        refine ⟨Fin.cons k b, ?_, by ext <;> simp⟩
        simp only [natSumFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
          Nat.lt_succ_iff]
        refine ⟨fun i ↦ Fin.cases (by simp; omega) (fun i' ↦ by
          have := hkb.2.1 i'; simp only [Fin.cons_succ]; omega) i, ?_⟩
        rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, hkb.2.2]; omega
    rw [hbij, Finset.card_sigma]; simp_rw [ih]
    have hrefl : ∑ x ∈ Finset.range (j + 1), Nat.choose (j - x + d - 1) (j - x) =
        ∑ k ∈ Finset.range (j + 1), Nat.choose (k + d - 1) k := by
      rw [← Finset.sum_range_reflect (fun k ↦ Nat.choose (k + d - 1) k) (j + 1)]
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mem_range] at hk; rw [show j + 1 - 1 - k = j - k by omega]
    rw [hrefl]
    cases d with
    | zero =>
      rw [Finset.sum_eq_single 0
        (fun k _ hne ↦ by simp [Nat.choose_eq_zero_of_lt (by omega : k - 1 < k)]) (by simp)]
      simp
    | succ d' =>
      simp only [show ∀ k, k + (d' + 1) - 1 = k + d' from fun k ↦ by omega]
      rw [sum_range_add_choose d' j, show j + d' + 1 = j + (d' + 1 + 1) - 1 by omega]

/-- Exact cardinality `#hyp_j = layerCard d j = 2^j * binom(j + d - 1, j)`. -/
theorem card_hypLayer (d j : ℕ) : (hypLayer d j).card = layerCard d j := by
  let S := (PaperLib.UnitAddTorus.cubeFinset d j).filter fun m ↦ UnitAddTorus.dyadicIndexNorm m = j
  rw [hypLayer_def, Finset.card_biUnion (fun m _ n _ hmn ↦
    pairwiseDisjoint_dyadicIntBox d (Set.mem_univ m) (Set.mem_univ n) hmn)]
  have hfib : ∑ m ∈ S, (UnitAddTorus.dyadicIntBox m).card =
      ∑ a ∈ natSumFinset d j,
        ∑ m ∈ S.filter (fun m : Fin d → ℤ ↦ (fun i ↦ (m i).natAbs) = a),
          (UnitAddTorus.dyadicIntBox m).card := by
    refine (Finset.sum_fiberwise_of_maps_to (s := S) (t := natSumFinset d j)
      (g := fun m i ↦ (m i).natAbs) (f := fun m ↦ (UnitAddTorus.dyadicIntBox m).card)
      (fun m hm ↦ ?_)).symm
    simp only [S, Finset.mem_filter, PaperLib.UnitAddTorus.mem_cubeFinset] at hm
    simp only [natSumFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      Nat.lt_succ_iff]
    exact ⟨fun i ↦ by have := hm.1 i; omega, by rw [← hm.2, UnitAddTorus.dyadicIndexNorm_def]⟩
  rw [hfib, layerCard_def]
  have hterm : ∀ a ∈ natSumFinset d j,
      ∑ m ∈ S.filter (fun m : Fin d → ℤ ↦ (fun i ↦ (m i).natAbs) = a),
        (UnitAddTorus.dyadicIntBox m).card = 2 ^ j := by
    intro a ha
    simp only [natSumFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      Nat.lt_succ_iff] at ha
    let P : Finset (Fin d → ℤ) := Fintype.piFinset fun i ↦ ({-(a i : ℤ), (a i : ℤ)} : Finset ℤ)
    have hP_eq : S.filter (fun m : Fin d → ℤ ↦ (fun i ↦ (m i).natAbs) = a) = P := by
      ext m
      simp only [S, P, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_insert,
        Finset.mem_singleton, PaperLib.UnitAddTorus.mem_cubeFinset]
      constructor
      · rintro ⟨_, rfl⟩ i
        rcases Int.natAbs_eq (m i) with h | h <;> [exact Or.inr h; exact Or.inl h]
      · intro hm
        have hnat : (fun i ↦ (m i).natAbs) = a := funext fun i ↦ by
          rcases hm i with h | h <;> simp [h]
        exact ⟨⟨fun i ↦ by have := ha.1 i; rcases hm i with h | h <;> omega,
          by rw [UnitAddTorus.dyadicIndexNorm_def]; simp [hnat, ha.2]⟩, hnat⟩
    rw [hP_eq]
    have hconst : ∀ m ∈ P, (UnitAddTorus.dyadicIntBox m).card =
        2 ^ (j - (Finset.univ.filter fun i : Fin d ↦ a i ≠ 0).card) := fun m hm ↦ by
      rw [card_dyadicIntBox]
      have hnat : ∀ i, (m i).natAbs = a i := fun i ↦ by
        have hm' := Fintype.mem_piFinset.mp hm i
        rw [Finset.mem_insert, Finset.mem_singleton] at hm'
        rcases hm' with h | h <;> simp [h]
      have hn : UnitAddTorus.dyadicIndexNorm m = j := by
        simp [UnitAddTorus.dyadicIndexNorm_def, hnat, ha.2]
      have hsupp : (Finset.univ.filter fun i : Fin d ↦ m i ≠ 0) =
          Finset.univ.filter fun i : Fin d ↦ a i ≠ 0 := by
        ext i; simp [← hnat i]
      rw [hn, hsupp]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    have hPcard : P.card = 2 ^ (Finset.univ.filter fun i : Fin d ↦ a i ≠ 0).card := by
      have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬a i ≠ 0),
          ({-(a i : ℤ), (a i : ℤ)} : Finset ℤ).card = 1 := Finset.prod_eq_one fun i hi ↦ by
        have ha0 : a i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
        simp [ha0]
      rw [Fintype.card_piFinset,
        ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin d ↦ a i ≠ 0),
        h1, mul_one]
      have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ a i ≠ 0),
          ({-(a i : ℤ), (a i : ℤ)} : Finset ℤ).card =
          ∏ _i ∈ Finset.univ.filter (fun i : Fin d ↦ a i ≠ 0), 2 :=
        Finset.prod_congr rfl fun i hi ↦
          Finset.card_pair (by have := (Finset.mem_filter.mp hi).2; omega)
      rw [h2, Finset.prod_const]
    have hle : (Finset.univ.filter fun i : Fin d ↦ a i ≠ 0).card ≤ j := by
      calc (Finset.univ.filter fun i : Fin d ↦ a i ≠ 0).card
          = ∑ _i ∈ Finset.univ.filter (fun i : Fin d ↦ a i ≠ 0), 1 := Finset.card_eq_sum_ones _
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ a i ≠ 0), a i :=
            Finset.sum_le_sum fun i hi ↦ Nat.pos_of_ne_zero (Finset.mem_filter.mp hi).2
        _ ≤ ∑ i : Fin d, a i := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = j := ha.2
    rw [hPcard, ← pow_add, Nat.add_sub_cancel' hle]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, card_natSumFinset, mul_comm]

theorem two_mul_layerCard_le_succ (d j : ℕ) (hd : 1 ≤ d) :
    2 * layerCard d j ≤ layerCard d (j + 1) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
  simp only [layerCard_def, show j + (d' + 1) - 1 = j + d' by omega,
    show j + 1 + (d' + 1) - 1 = (j + d') + 1 by omega]
  rw [pow_succ', mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (by rw [Nat.choose_succ_succ]; exact Nat.le_add_right _ _))

/-- Total layer sizes up to `M` satisfy `∑_{j ≤ M} C(j) ≤ 2 * C(M)` for `d ≥ 1`. -/
theorem sum_layerCard_le (d M : ℕ) (hd : 1 ≤ d) :
    ∑ j ∈ Finset.range (M + 1), layerCard d j ≤ 2 * layerCard d M := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ]; have := two_mul_layerCard_le_succ d M hd; omega

/-- The hyperbolic cross `hyp^M` has at most `2 * C(M)` frequencies for `d ≥ 1`. -/
theorem card_hypCross_le (d M : ℕ) (hd : 1 ≤ d) : (hypCross d M).card ≤ 2 * layerCard d M := by
  rw [hypCross_def]
  exact Finset.card_biUnion_le.trans (by simp_rw [card_hypLayer]; exact sum_layerCard_le d M hd)

/-- Asymptotic formula `C(j) ≍ 2^j * j^(d - 1)` for `j ≥ 1` and `d ≥ 1`. -/
theorem layerCard_asymp (d : ℕ) (hd : 1 ≤ d) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ j : ℕ, 1 ≤ j →
        c₁ * ((2 : ℝ) ^ j * (j : ℝ) ^ (d - 1)) ≤ (layerCard d j : ℝ) ∧
        (layerCard d j : ℝ) ≤ c₂ * ((2 : ℝ) ^ j * (j : ℝ) ^ (d - 1)) := by
  refine ⟨1 / ((Nat.factorial (d - 1) : ℕ) : ℝ),
    (d : ℝ) ^ (d - 1) / ((Nat.factorial (d - 1) : ℕ) : ℝ),
    by positivity, by positivity, fun j hj ↦ ?_⟩
  rw [layerCard_def, ← Nat.choose_symm (by omega : j ≤ j + d - 1),
    show j + d - 1 - j = d - 1 by omega]
  push_cast
  constructor
  · have hlow := Nat.pow_le_choose (α := ℝ) (d - 1) (j + d - 1)
    rw [show j + d - 1 + 1 - (d - 1) = j + 1 by omega] at hlow
    have hlow' := (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg j)
      (by exact_mod_cast Nat.le_succ j) _) (by positivity)).trans hlow
    calc (1 / ((Nat.factorial (d - 1) : ℕ) : ℝ)) * ((2 : ℝ) ^ j * (j : ℝ) ^ (d - 1))
        = (2 : ℝ) ^ j * ((j : ℝ) ^ (d - 1) / ((Nat.factorial (d - 1) : ℕ) : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow' (by positivity)
  · have hup := Nat.choose_le_pow_div (α := ℝ) (d - 1) (j + d - 1)
    have hpow_le : ((j + d - 1 : ℕ) : ℝ) ^ (d - 1) ≤ (d : ℝ) ^ (d - 1) * (j : ℝ) ^ (d - 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast (by
          zify [hd, hj, show 1 ≤ j + d by omega]; nlinarith : j + d - 1 ≤ d * j)) _
    have hup' : (Nat.choose (j + d - 1) (d - 1) : ℝ) ≤
        ((d : ℝ) ^ (d - 1) / ((Nat.factorial (d - 1) : ℕ) : ℝ)) * (j : ℝ) ^ (d - 1) := by
      rw [div_mul_eq_mul_div]
      exact hup.trans (div_le_div_of_nonneg_right hpow_le (by positivity))
    calc (2 : ℝ) ^ j * (Nat.choose (j + d - 1) (d - 1) : ℝ)
        ≤ (2 : ℝ) ^ j * (((d : ℝ) ^ (d - 1) / ((Nat.factorial (d - 1) : ℕ) : ℝ)) *
            (j : ℝ) ^ (d - 1)) := mul_le_mul_of_nonneg_left hup' (by positivity)
      _ = _ := by ring

/-- Asymptotic equivalence `C(L(n)) ≍ 2^n` and shift `c_d` with `C(L(n) + c_d) ≥ 2^(n + 1)`. -/
theorem invLayerIndex_asymp (d : ℕ) (hd : 1 ≤ d) :
    AsympEq (fun n ↦ (layerCard d (invLayerIndex d n) : ℝ)) (fun n ↦ (2 : ℝ) ^ n) ∧
    ∃ c_d n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 2 ^ (n + 1) ≤ layerCard d (invLayerIndex d n + c_d) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hC⟩ := layerCard_asymp d hd
  set A : ℝ := ((d - 1 : ℕ) : ℝ) / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (64 * A ^ 2 + 4)
  have hL_bounds : ∀ n : ℕ, n₀ ≤ n →
      1 ≤ invLayerIndex d n ∧
      (n : ℝ) / 2 ≤ (invLayerIndex d n : ℝ) ∧
      (invLayerIndex d n : ℝ) ≤ (n : ℝ) - ((d - 1 : ℕ) : ℝ) * Real.logb 2 n ∧
      ((d - 1 : ℕ) : ℝ) * Real.logb 2 n ≤ (n : ℝ) / 2 - 1 ∧
      (n : ℝ) > 4 := by
    intro n hn
    have hn_gt : 64 * A ^ 2 + 4 < (n : ℝ) := hn₀.trans_le (by exact_mod_cast hn)
    have hlog_le := Real.log_le_rpow_div
      (by positivity : (0 : ℝ) ≤ n) (by norm_num : (0 : ℝ) < 1 / 2)
    have hle_sqrt : 8 * A ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      simpa [Real.sqrt_sq (by positivity : 0 ≤ 8 * A)] using
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg A] : (8 * A) ^ 2 ≤ (n : ℝ))
    have hsub_le : ((d - 1 : ℕ) : ℝ) * Real.logb 2 n ≤ (n : ℝ) / 2 - 1 := by
      rw [Real.logb, mul_div_left_comm, show ((d - 1 : ℕ) : ℝ) / Real.log 2 = A from rfl]
      have h1 : A * Real.log n ≤ 2 * A * (n : ℝ) ^ (1 / 2 : ℝ) := by
        calc A * Real.log n ≤ A * ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog_le (by positivity)
          _ = 2 * A * (n : ℝ) ^ (1 / 2 : ℝ) := by ring
      have hs2 : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = n := by
        rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
      have hA_nn : 0 ≤ A := by positivity
      have hs_nn : 0 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by positivity
      nlinarith [sq_nonneg ((n : ℝ) ^ (1 / 2 : ℝ) - 4 * A)]
    have hx_nn : 0 ≤ (n : ℝ) - ((d - 1 : ℕ) : ℝ) * Real.logb 2 n := by linarith
    have h1_le : 1 ≤ Nat.floor ((n : ℝ) - ((d - 1 : ℕ) : ℝ) * Real.logb 2 n) :=
      Nat.le_floor (by exact_mod_cast (by linarith : (1 : ℝ) ≤
        (n : ℝ) - ((d - 1 : ℕ) : ℝ) * Real.logb 2 n))
    have hfl := Nat.lt_floor_add_one ((n : ℝ) - ((d - 1 : ℕ) : ℝ) * Real.logb 2 n)
    rw [invLayerIndex_def]
    exact ⟨h1_le, by linarith, Nat.floor_le hx_nn, hsub_le, by nlinarith [sq_nonneg A]⟩
  have h2_eq : ∀ n : ℕ, n₀ ≤ n →
      (2 : ℝ) ^ ((n : ℝ) - ((d - 1 : ℕ) : ℝ) * Real.logb 2 n) =
        (2 : ℝ) ^ n / (n : ℝ) ^ (d - 1) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := by linarith [(hL_bounds n hn).2.2.2.2]
    rw [Real.rpow_sub two_pos, Real.rpow_natCast, mul_comm ((d - 1 : ℕ) : ℝ),
      Real.rpow_mul zero_le_two, Real.rpow_logb two_pos (by norm_num) hn_pos, Real.rpow_natCast]
  have hasymp : AsympEq (fun n ↦ (layerCard d (invLayerIndex d n) : ℝ)) (fun n ↦ (2 : ℝ) ^ n) := by
    rw [asympEq_iff]
    refine ⟨(asympLe_iff _ _).mpr ⟨c₂, hc₂, n₀, fun n hn ↦ ?_⟩,
      (asympLe_iff _ _).mpr ⟨(2 : ℝ) ^ d / c₁, by positivity, n₀, fun n hn ↦ ?_⟩⟩
    · obtain ⟨hL1, _, hL_le, _, hn4⟩ := hL_bounds n hn
      have hlogb_nn : 0 ≤ ((d - 1 : ℕ) : ℝ) * Real.logb 2 n :=
        mul_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg one_lt_two (by linarith))
      have hLn : (invLayerIndex d n : ℝ) ≤ n := by linarith
      have hpow_le : (2 : ℝ) ^ (invLayerIndex d n) ≤ (2 : ℝ) ^ n / (n : ℝ) ^ (d - 1) := by
        rw [← h2_eq n hn, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two hL_le
      calc (layerCard d (invLayerIndex d n) : ℝ)
          ≤ c₂ * ((2 : ℝ) ^ (invLayerIndex d n) * (invLayerIndex d n : ℝ) ^ (d - 1)) :=
              (hC (invLayerIndex d n) hL1).2
        _ ≤ c₂ * (((2 : ℝ) ^ n / (n : ℝ) ^ (d - 1)) * (n : ℝ) ^ (d - 1)) := by gcongr
        _ = c₂ * (2 : ℝ) ^ n := by rw [div_mul_cancel₀ _ (pow_ne_zero _ (by linarith))]
    · obtain ⟨hL1, hLn2, _, _, hn4⟩ := hL_bounds n hn
      have hfl := Nat.lt_floor_add_one ((n : ℝ) - ((d - 1 : ℕ) : ℝ) * Real.logb 2 n)
      have hpow_ge : (1 / 2 : ℝ) * ((2 : ℝ) ^ n / (n : ℝ) ^ (d - 1)) ≤
          (2 : ℝ) ^ (invLayerIndex d n) := by
        rw [← h2_eq n hn, ← Real.rpow_natCast]
        calc (1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) - ((d - 1 : ℕ) : ℝ) * Real.logb 2 n)
            = (2 : ℝ) ^ (((n : ℝ) - ((d - 1 : ℕ) : ℝ) * Real.logb 2 n) - 1) := by
              have hsub := Real.rpow_sub two_pos ((n : ℝ) - ((d - 1 : ℕ) : ℝ) * Real.logb 2 n) 1
              rw [Real.rpow_one] at hsub
              rw [hsub]; ring
          _ ≤ (2 : ℝ) ^ (invLayerIndex d n : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by rw [invLayerIndex_def]; linarith)
      have hLpow := pow_le_pow_left₀ (by linarith : 0 ≤ (n : ℝ) / 2) hLn2 (d - 1)
      have hlow : (2 : ℝ) ^ n ≤
          (2 : ℝ) ^ d * ((2 : ℝ) ^ (invLayerIndex d n) * (invLayerIndex d n : ℝ) ^ (d - 1)) := by
        calc (2 : ℝ) ^ n = (2 : ℝ) ^ d * ((1 / 2 : ℝ) * ((2 : ℝ) ^ n / (n : ℝ) ^ (d - 1)) *
              ((n : ℝ) / 2) ^ (d - 1)) := by
              rw [div_pow, show (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) by
                rw [← pow_succ', Nat.sub_add_cancel hd]]; field_simp
          _ ≤ _ := by gcongr
      calc (2 : ℝ) ^ n ≤ (2 : ℝ) ^ d * ((2 : ℝ) ^ (invLayerIndex d n) *
            (invLayerIndex d n : ℝ) ^ (d - 1)) := hlow
        _ ≤ (2 : ℝ) ^ d * ((layerCard d (invLayerIndex d n) : ℝ) / c₁) := by
              gcongr; rw [le_div_iff₀ hc₁, mul_comm]; exact (hC (invLayerIndex d n) hL1).1
        _ = ((2 : ℝ) ^ d / c₁) * (layerCard d (invLayerIndex d n) : ℝ) := by ring
  refine ⟨hasymp, ?_⟩
  obtain ⟨c_low, _, n₁, hlow⟩ := (asympLe_iff _ _).mp ((asympEq_iff _ _).mp hasymp).2
  obtain ⟨c_d, hcd⟩ := exists_nat_gt (Real.logb 2 (2 * c_low))
  refine ⟨c_d, n₁, fun n hn ↦ ?_⟩
  have h2pow : ∀ k j : ℕ, 2 ^ k * layerCard d j ≤ layerCard d (j + k) := fun k ↦ by
    induction k with
    | zero => intro j; simp
    | succ k ih =>
      intro j
      calc 2 ^ (k + 1) * layerCard d j = 2 * (2 ^ k * layerCard d j) := by ring
        _ ≤ 2 * layerCard d (j + k) := Nat.mul_le_mul_left 2 (ih j)
        _ ≤ layerCard d (j + k + 1) := two_mul_layerCard_le_succ d (j + k) hd
  have h2cd : 2 * c_low ≤ (2 : ℝ) ^ c_d := by
    by_cases hle : 2 * c_low ≤ 1
    · exact hle.trans (by exact_mod_cast Nat.one_le_pow c_d 2 two_pos)
    · calc 2 * c_low = (2 : ℝ) ^ Real.logb 2 (2 * c_low) :=
            (Real.rpow_logb two_pos (by norm_num) (by positivity)).symm
        _ ≤ (2 : ℝ) ^ (c_d : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hcd.le
        _ = (2 : ℝ) ^ c_d := Real.rpow_natCast 2 c_d
  exact_mod_cast (calc (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
    _ ≤ 2 * (c_low * (layerCard d (invLayerIndex d n) : ℝ)) :=
        mul_le_mul_of_nonneg_left (hlow n hn) zero_le_two
    _ = (2 * c_low) * (layerCard d (invLayerIndex d n) : ℝ) := by ring
    _ ≤ (2 : ℝ) ^ c_d * (layerCard d (invLayerIndex d n) : ℝ) :=
        mul_le_mul_of_nonneg_right h2cd (Nat.cast_nonneg _)
    _ ≤ (layerCard d (invLayerIndex d n + c_d) : ℝ) := by
        exact_mod_cast h2pow c_d (invLayerIndex d n))

/-! ### 2. Hausdorff–Young Inequality on `UnitAddTorus (Fin d)` (`prop:Haus_young`) -/

private theorem eLpNorm_lp_eq_ofReal {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : ℝ≥0∞} (hp0 : 0 < p) (y : lp (fun _ : α ↦ ℂ) p) :
    eLpNorm (y : α → ℂ) p Measure.count = ENNReal.ofReal ‖y‖ := by
  rcases eq_or_ne p ⊤ with rfl | hptop
  · rw [eLpNorm_exponent_top, eLpNormEssSup_count, lp.norm_eq_ciSup]
    · rcases isEmpty_or_nonempty α with hE | hNE
      · simp
      · have hb : BddAbove (Set.range fun k : α ↦ ‖y k‖) := (lp.memℓp y).bddAbove
        refine le_antisymm (iSup_le fun k ↦ ?_) ?_
        · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (le_ciSup hb k)
        · have hne : (⨆ k : α, ‖y k‖ₑ) ≠ ⊤ := ne_top_of_lt <| by
            rw [iSup_lt_iff]; exact ⟨ENNReal.ofReal ‖y‖, ENNReal.ofReal_lt_top, fun k ↦
              by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (le_ciSup hb k)⟩
          refine ENNReal.ofReal_le_iff_le_toReal hne |>.mpr (ciSup_le fun k ↦ ?_)
          refine (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp ?_
          rw [ofReal_norm]
          exact (le_iSup (fun m ↦ ‖y m‖ₑ) k).trans (ENNReal.ofReal_toReal hne).ge
    · exact (measurable_of_countable _).aestronglyMeasurable
  · have hpt : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hptop
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0.ne' hptop
      (measurable_of_countable _).aestronglyMeasurable, lintegral_count]
    simp_rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpt.le]
    have hsum : Summable (fun k : α ↦ ‖y k‖ ^ p.toReal) := (lp.memℓp y).summable hpt
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum,
      ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ ↦ by positivity) (by positivity)]
    congr 1; exact (lp.norm_eq_tsum_rpow hpt y).symm

private theorem eq_of_ae_count {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {f g : α → ℂ} (h : f =ᵐ[Measure.count] g) (k : α) : f k = g k := by
  by_contra hne
  have h1 : (Measure.count : Measure α) {k} ≤ Measure.count {x | f x ≠ g x} :=
    measure_mono (Set.singleton_subset_iff.mpr hne)
  rw [ae_iff.mp h, Measure.count_singleton] at h1
  exact one_ne_zero (le_antisymm h1 bot_le)

private theorem lpToMemLp {d : ℕ} (x : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) :
    MemLp (x : (Fin d → ℤ) → ℂ) 2 Measure.count := by
  rw [memLp_iff, eLpNorm_lp_eq_ofReal (by norm_num) x]; exact ENNReal.ofReal_lt_top

private def lpToLpCount (d : ℕ) :
    lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] Lp ℂ 2 (Measure.count : Measure (Fin d → ℤ)) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ (lpToMemLp x).toLp (x : (Fin d → ℤ) → ℂ)
      map_add' := fun x y ↦ Lp.ext <| Filter.Eventually.of_forall fun k ↦ by
        rw [eq_of_ae_count ((lpToMemLp _).coeFn_toLp) k,
          eq_of_ae_count (Lp.coeFn_add ((lpToMemLp x).toLp _) ((lpToMemLp y).toLp _)) k,
          Pi.add_apply, eq_of_ae_count ((lpToMemLp x).coeFn_toLp) k,
          eq_of_ae_count ((lpToMemLp y).coeFn_toLp) k]; rfl
      map_smul' := fun c x ↦ Lp.ext <| Filter.Eventually.of_forall fun k ↦ by
        rw [eq_of_ae_count ((lpToMemLp _).coeFn_toLp) k, RingHom.id_apply,
          eq_of_ae_count (Lp.coeFn_smul c ((lpToMemLp x).toLp _)) k,
          Pi.smul_apply, eq_of_ae_count ((lpToMemLp x).coeFn_toLp) k]; rfl }
    1 (fun x ↦ by
      change ‖(lpToMemLp x).toLp (x : (Fin d → ℤ) → ℂ)‖ ≤ 1 * ‖x‖
      rw [one_mul, Lp.norm_def, eLpNorm_congr_ae (lpToMemLp x).coeFn_toLp,
        eLpNorm_lp_eq_ofReal (by norm_num) x, ENNReal.toReal_ofReal (lp.norm_nonneg' x)])

private theorem lpToLpCount_apply (d : ℕ) (x : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) :
    (lpToLpCount d x : (Fin d → ℤ) → ℂ) = x :=
  funext fun k ↦ eq_of_ae_count (lpToMemLp x).coeFn_toLp k

private theorem memℓp_of_Lp_count {d : ℕ} (f : Lp ℂ 2 (Measure.count : Measure (Fin d → ℤ))) :
    Memℓp (f : (Fin d → ℤ) → ℂ) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have hlt := Lp.eLpNorm_lt_top f
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (measurable_of_countable _).aestronglyMeasurable, lintegral_count] at hlt
  have hsum_ne : ∑' k : Fin d → ℤ, ‖f k‖ₑ ^ (2 : ℝ≥0∞).toReal ≠ ⊤ := fun htop ↦ by
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt; exact lt_irrefl _ hlt
  refine (ENNReal.summable_toReal hsum_ne).congr fun k ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat]

private def lpCountToLp (d : ℕ) :
    Lp ℂ 2 (Measure.count : Measure (Fin d → ℤ)) →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨(f : (Fin d → ℤ) → ℂ), memℓp_of_Lp_count f⟩
      map_add' := fun f g ↦ lp.ext (funext fun k ↦ eq_of_ae_count (Lp.coeFn_add f g) k)
      map_smul' := fun c f ↦ lp.ext (funext fun k ↦ eq_of_ae_count (Lp.coeFn_smul c f) k) }
    1 (fun f ↦ by
      rw [one_mul, Lp.norm_def]
      have h1 := eLpNorm_lp_eq_ofReal (by norm_num : (0 : ℝ≥0∞) < 2)
        (⟨(f : (Fin d → ℤ) → ℂ), memℓp_of_Lp_count f⟩ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
      change ‖(⟨(f : (Fin d → ℤ) → ℂ), memℓp_of_Lp_count f⟩ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2)‖ ≤ _
      rw [← ENNReal.toReal_ofReal (lp.norm_nonneg' _), ← h1])

theorem norm_mFourier_eval {d : ℕ} (k : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    ‖UnitAddTorus.mFourier k x‖ ≤ 1 :=
  (ContinuousMap.norm_coe_le_norm (UnitAddTorus.mFourier k) x).trans_eq
    (UnitAddTorus.mFourier_norm (n := k))

theorem mFourierCoeff_sub_eq {d : ℕ} {f g : UnitAddTorus (Fin d) → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (f - g) k =
      UnitAddTorus.mFourierCoeff f k - UnitAddTorus.mFourierCoeff g k := by
  simp_rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, Pi.sub_apply, smul_sub]
  exact integral_sub
    (hf.bdd_mul (UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ norm_mFourier_eval (-k) x))
    (hg.bdd_mul (UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ norm_mFourier_eval (-k) x))

private noncomputable abbrev torusHaarPi (d : ℕ) : Measure (UnitAddTorus (Fin d)) :=
  Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle

private def fourierBwdL2 (d : ℕ) :
    Lp ℂ 2 (Measure.count : Measure (Fin d → ℤ)) →L[ℂ] Lp ℂ 2 (torusHaarPi d) :=
  ((UnitAddTorus.mFourierBasis
    (d := Fin d)).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (lpCountToLp d)

private theorem norm_fourierBwdL2_le (d : ℕ) : ‖fourierBwdL2 d‖ ≤ (1 : ℝ≥0) := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ ?_
  rw [NNReal.coe_one, one_mul, fourierBwdL2, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.norm_map]
  exact (ContinuousLinearMap.le_opNorm (lpCountToLp d) c).trans
    (mul_le_of_le_one_left (norm_nonneg c) (LinearMap.mkContinuous_norm_le _ zero_le_one _))

private theorem eLpNorm_fourierBwdL2_top_le (d : ℕ)
    (c : Lp ℂ 2 (Measure.count : Measure (Fin d → ℤ)))
    (hc : Integrable (c : (Fin d → ℤ) → ℂ) Measure.count) :
    eLpNorm (fourierBwdL2 d c) ∞ (torusHaarPi d) ≤
      (1 : ℝ≥0) * eLpNorm (c : (Fin d → ℤ) → ℂ) 1 Measure.count := by
  rw [ENNReal.coe_one, one_mul]
  have hsum : Summable (fun k : Fin d → ℤ ↦ ‖c k‖) := by
    simpa using (integrable_count_iff.mp hc).norm
  let g : C(UnitAddTorus (Fin d), ℂ) := ∑' k : Fin d → ℤ, c k • UnitAddTorus.mFourier k
  have hsum_g : Summable (fun k : Fin d → ℤ ↦ c k • UnitAddTorus.mFourier k) :=
    Summable.of_norm (hsum.congr fun k ↦ by
      rw [norm_smul, UnitAddTorus.mFourier_norm (n := k), mul_one])
  have hg_apply (x : UnitAddTorus (Fin d)) :
      g x = ∑' k : Fin d → ℤ, c k • UnitAddTorus.mFourier k x :=
    (ContinuousMap.tsum_apply hsum_g x).symm
  have hg_coeff (k : Fin d → ℤ) : UnitAddTorus.mFourierCoeff (g : _ → ℂ) k = c k := by
    rw [show (g : UnitAddTorus (Fin d) → ℂ) =
      fun x ↦ ∑' n, c n • UnitAddTorus.mFourier n x from funext hg_apply]
    exact TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier hsum k
  have h_eq : fourierBwdL2 d c = ContinuousMap.toLp 2 (torusHaarPi d) ℂ g := by
    apply (UnitAddTorus.mFourierBasis (d := Fin d)).repr.injective
    ext k
    have hlhs : (UnitAddTorus.mFourierBasis (d := Fin d)).repr (fourierBwdL2 d c) k = c k := by
      rw [fourierBwdL2, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.apply_symm_apply]
      rfl
    have hcoe : (ContinuousMap.toLp 2 (torusHaarPi d) ℂ g : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
        g := by
      rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
      exact ContinuousMap.coeFn_toLp (torusHaarPi d) g
    rw [hlhs, UnitAddTorus.mFourierBasis_repr,
      WeightedWienerSpace.mFourierCoeff_ae_eq hcoe k, hg_coeff]
  rw [eLpNorm_congr_ae (h_eq ▸ ContinuousMap.coeFn_toLp (torusHaarPi d) g),
    eLpNorm_exponent_top g.continuous.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [hg_apply x, eLpNorm_one_eq_lintegral_eNorm (measurable_of_countable _).aestronglyMeasurable,
    lintegral_count]
  have hle_k (k : Fin d → ℤ) : ‖c k • UnitAddTorus.mFourier k x‖ ≤ ‖c k‖ := by
    rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_mFourier_eval k x)
  have hnorm_le := (norm_tsum_le_tsum_norm
    (hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_k)).trans
    ((hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_k).tsum_le_tsum hle_k hsum)
  have hle_e := ENNReal.ofReal_le_ofReal hnorm_le
  rwa [ofReal_norm, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum,
    show (fun a : Fin d → ℤ ↦ ENNReal.ofReal ‖c a‖) = fun a ↦ ‖c a‖ₑ from
      funext fun a ↦ ofReal_norm (c a)] at hle_e

private theorem two_le_of_holder_le_two {q q' : ℝ≥0∞} (hq2 : q ≤ 2) [hc : q.HolderConjugate q'] :
    2 ≤ q' := by
  have hinv_add : q⁻¹ + q'⁻¹ = 1 := hc.inv_add_inv_eq_one
  have h2_le : (2 : ℝ≥0∞)⁻¹ ≤ q⁻¹ := ENNReal.inv_le_inv.mpr hq2
  have hq'_inv : q'⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := by
    have h1 : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
      rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top]
    by_contra hlt
    have hlt' : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ < q⁻¹ + q'⁻¹ :=
      ENNReal.add_lt_add_of_le_of_lt (by simp) h2_le (lt_of_not_ge hlt)
    rw [hinv_add, h1] at hlt'
    exact lt_irrefl _ hlt'
  exact ENNReal.inv_le_inv.mp hq'_inv

/-- **Hausdorff–Young inequality (`prop:Haus_young`, first half)**: for `1 ≤ q ≤ 2` and
`1/q + 1/q' = 1`, `‖f‖_{L^{q'}(𝕋^d)} ≤ ‖f‖_{A^0_q}` for every `f : WeightedWienerSpace d 0 q`. -/
theorem eLpNorm_lp_le_wiener_zero (d : ℕ) {q q' : ℝ≥0∞} (hq1 : 1 ≤ q) (hq2 : q ≤ 2)
    [q.HolderConjugate q'] (f : WeightedWienerSpace d 0 q) :
    eLpNorm (f.toLpOne : UnitAddTorus (Fin d) → ℂ) q' volume ≤ ENNReal.ofReal ‖f‖ := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hq'2 : 2 ≤ q' := two_le_of_holder_le_two hq2
  let cSeq : (Fin d → ℤ) → ℂ := fun k ↦ UnitAddTorus.mFourierCoeff f.toLpOne k
  have hmem_q : Memℓp cSeq q := by
    have hc_eq : cSeq = (WeightedWienerSpace.coeffMap d 0 hq0 f : (Fin d → ℤ) → ℂ) :=
      funext fun k ↦ by
        simp [cSeq, WeightedWienerSpace.coeffMap_apply, Real.rpow_zero]
    rw [hc_eq]
    exact lp.memℓp (WeightedWienerSpace.coeffMap d 0 hq0 f)
  let c2 : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 := ⟨cSeq, hmem_q.of_exponent_ge hq2⟩
  let cLp2 : Lp ℂ 2 (Measure.count : Measure (Fin d → ℤ)) := lpToLpCount d c2
  have hmem_Lp_q : MemLp (cLp2 : (Fin d → ℤ) → ℂ) q Measure.count := by
    rw [memLp_iff, lpToLpCount_apply, eLpNorm_lp_eq_ofReal hq0 ⟨cSeq, hmem_q⟩]
    exact ENNReal.ofReal_lt_top
  have hRT := ContinuousLinearMap.eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm
    (fourierBwdL2 d) (eLpNorm_fourierBwdL2_top_le d) (norm_fourierBwdL2_le d) hq'2 cLp2 hmem_Lp_q
  rw [NNReal.one_rpow, NNReal.one_rpow, mul_one, ENNReal.coe_one, one_mul] at hRT
  have heq_norm : eLpNorm (cLp2 : (Fin d → ℤ) → ℂ) q Measure.count = ENNReal.ofReal ‖f‖ := by
    rw [lpToLpCount_apply, eLpNorm_lp_eq_ofReal hq0 ⟨cSeq, hmem_q⟩,
      ← WeightedWienerSpace.norm_coeffMap hq0 f]
    congr 1
    rcases eq_or_ne q ⊤ with rfl | hqtop
    · simp [lp.norm_eq_ciSup, cSeq, WeightedWienerSpace.coeffMap_apply, Real.rpow_zero]
    · simp [lp.norm_eq_tsum_rpow (ENNReal.toReal_pos hq0.ne' hqtop), cSeq,
        WeightedWienerSpace.coeffMap_apply, Real.rpow_zero]
  have hvol : (volume : Measure (UnitAddTorus (Fin d))) = torusHaarPi d :=
    TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle
  have hf2_vol : MemLp (fourierBwdL2 d cLp2 : UnitAddTorus (Fin d) → ℂ) 2 volume := by
    rw [memLp_iff, congrArg (fun μ ↦ eLpNorm (fourierBwdL2 d cLp2 : _ → ℂ) 2 μ) hvol]
    exact (Lp.memLp (fourierBwdL2 d cLp2)).eLpNorm_lt_top
  have hae : (fourierBwdL2 d cLp2 : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] f.toLpOne := by
    let g1 : Lp ℂ 1 (volume : Measure (UnitAddTorus (Fin d))) :=
      (hf2_vol.mono_exponent one_le_two).toLp (fourierBwdL2 d cLp2)
    have hcoeff : ∀ k : Fin d → ℤ,
        UnitAddTorus.mFourierCoeff (g1 - f.toLpOne : Lp ℂ 1 volume) k = 0 := fun k ↦ by
      have hsub : ((g1 - f.toLpOne : Lp ℂ 1 volume) : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
          (fourierBwdL2 d cLp2 : _ → ℂ) - (f.toLpOne : _ → ℂ) := by
        filter_upwards [Lp.coeFn_sub g1 f.toLpOne,
          (hf2_vol.mono_exponent one_le_two).coeFn_toLp] with x h1 h2
        rw [h1, Pi.sub_apply, h2, Pi.sub_apply]
      rw [WeightedWienerSpace.mFourierCoeff_ae_eq hsub k,
        mFourierCoeff_sub_eq (hf2_vol.integrable one_le_two)
          ((Lp.memLp f.toLpOne).integrable le_rfl)]
      have hc2k : UnitAddTorus.mFourierCoeff (fourierBwdL2 d cLp2 : _ → ℂ) k = cSeq k := by
        rw [← UnitAddTorus.mFourierBasis_repr]
        simpa [fourierBwdL2, lpCountToLp, c2] using congrFun (lpToLpCount_apply d c2) k
      rw [hc2k, sub_self]
    have heq1 : g1 = f.toLpOne :=
      sub_eq_zero.mp ((mFourierCoeff_eq_zero_iff (g1 - f.toLpOne)).mp hcoeff)
    filter_upwards [(hf2_vol.mono_exponent one_le_two).coeFn_toLp] with x hx
    dsimp only [g1] at heq1
    rw [← hx, heq1]
  rw [eLpNorm_congr_ae hae.symm,
    congrArg (fun μ ↦ eLpNorm (fourierBwdL2 d cLp2 : _ → ℂ) q' μ) hvol, ← heq_norm]
  exact hRT

private theorem wienerZeroMemLp (d : ℕ) {q q' : ℝ≥0∞} (hq1 : 1 ≤ q) (hq2 : q ≤ 2)
    [q.HolderConjugate q'] (f : WeightedWienerSpace d 0 q) :
    MemLp (f.toLpOne : UnitAddTorus (Fin d) → ℂ) q' volume := by
  rw [memLp_iff]; exact (eLpNorm_lp_le_wiener_zero d hq1 hq2 f).trans_lt ENNReal.ofReal_lt_top

/-- Linear Hausdorff–Young embedding `WeightedWienerSpace d 0 q →ₗ[ℂ] Lp ℂ q' volume`
for `1 ≤ q ≤ 2`. -/
def wienerZeroToLp (d : ℕ) {q q' : ℝ≥0∞} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) [q.HolderConjugate q'] :
    WeightedWienerSpace d 0 q →ₗ[ℂ] Lp ℂ q' (volume : Measure (UnitAddTorus (Fin d))) where
  toFun f := (wienerZeroMemLp d (q' := q') hq1 hq2 f).toLp (f.toLpOne : UnitAddTorus (Fin d) → ℂ)
  map_add' f g := Lp.ext <| by
    filter_upwards [(wienerZeroMemLp d (q' := q') hq1 hq2 (f + g)).coeFn_toLp,
      Lp.coeFn_add ((wienerZeroMemLp d (q' := q') hq1 hq2 f).toLp _)
        ((wienerZeroMemLp d (q' := q') hq1 hq2 g).toLp _),
      (wienerZeroMemLp d (q' := q') hq1 hq2 f).coeFn_toLp,
      (wienerZeroMemLp d (q' := q') hq1 hq2 g).coeFn_toLp,
      Lp.coeFn_add f.toLpOne g.toLpOne] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, WeightedWienerSpace.toLpOne_add, h5, Pi.add_apply]
  map_smul' c f := Lp.ext <| by
    filter_upwards [(wienerZeroMemLp d (q' := q') hq1 hq2 (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((wienerZeroMemLp d (q' := q') hq1 hq2 f).toLp _),
      (wienerZeroMemLp d (q' := q') hq1 hq2 f).coeFn_toLp,
      Lp.coeFn_smul c f.toLpOne] with x h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, WeightedWienerSpace.toLpOne_smul, h4,
      Pi.smul_apply]

theorem norm_wienerZeroToLp_le (d : ℕ) {q q' : ℝ≥0∞} (hq1 : 1 ≤ q) (hq2 : q ≤ 2)
    [q.HolderConjugate q'] (f : WeightedWienerSpace d 0 q) :
    ‖wienerZeroToLp d (q' := q') hq1 hq2 f‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, wienerZeroToLp]
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [eLpNorm_congr_ae (wienerZeroMemLp d (q' := q') hq1 hq2 f).coeFn_toLp]
  exact ENNReal.toReal_le_of_le_ofReal ENNReal.toReal_nonneg
    (eLpNorm_lp_le_wiener_zero d (q' := q') hq1 hq2 f)

private def fourierFwdL2 (d : ℕ) :
    Lp ℂ 2 (torusHaarPi d) →L[ℂ] Lp ℂ 2 (Measure.count : Measure (Fin d → ℤ)) :=
  (lpToLpCount d).comp
    (UnitAddTorus.mFourierBasis (d := Fin d)).repr.toContinuousLinearEquiv.toContinuousLinearMap

private theorem norm_fourierFwdL2_le (d : ℕ) : ‖fourierFwdL2 d‖ ≤ (1 : ℝ≥0) := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [NNReal.coe_one, one_mul, fourierFwdL2, ContinuousLinearMap.comp_apply, Lp.norm_def,
    lpToLpCount_apply, eLpNorm_lp_eq_ofReal (by norm_num : (0 : ℝ≥0∞) < 2),
    ENNReal.toReal_ofReal (lp.norm_nonneg' _)]
  simp

private theorem eLpNorm_fourierFwdL2_top_le (d : ℕ)
    (f : Lp ℂ 2 (torusHaarPi d))
    (_ : Integrable (f : UnitAddTorus (Fin d) → ℂ) (torusHaarPi d)) :
    eLpNorm (fourierFwdL2 d f) ∞ Measure.count ≤
      (1 : ℝ≥0) * eLpNorm (f : UnitAddTorus (Fin d) → ℂ) 1 (torusHaarPi d) := by
  rw [ENNReal.coe_one, one_mul, fourierFwdL2, ContinuousLinearMap.comp_apply,
    lpToLpCount_apply, eLpNorm_exponent_top, eLpNormEssSup_count]
  · refine iSup_le fun k ↦ ?_
    change ‖(UnitAddTorus.mFourierBasis (d := Fin d)).repr f k‖ₑ ≤
      eLpNorm (f : UnitAddTorus (Fin d) → ℂ) 1 (torusHaarPi d)
    rw [UnitAddTorus.mFourierBasis_repr, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle,
      eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)]
    calc ‖∫ x : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-k) x • f x ∂(torusHaarPi d)‖ₑ
        ≤ ∫⁻ x : UnitAddTorus (Fin d),
            ‖UnitAddTorus.mFourier (-k) x • f x‖ₑ ∂(torusHaarPi d) :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ x : UnitAddTorus (Fin d), ‖f x‖ₑ ∂(torusHaarPi d) := lintegral_mono fun x ↦ by
          rw [← ofReal_norm, ← ofReal_norm, norm_smul]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_of_le_one_left (norm_nonneg _) (norm_mFourier_eval (-k) x))
  · exact (measurable_of_countable _).aestronglyMeasurable

private theorem eLpNorm_mFourierCoeff_le_of_memLp_two (d : ℕ) {q q' : ℝ≥0∞}
    (hq2 : q ≤ 2) [q.HolderConjugate q'] {f : UnitAddTorus (Fin d) → ℂ}
    (hf2 : MemLp f 2 volume) :
    eLpNorm (UnitAddTorus.mFourierCoeff f) q' Measure.count ≤ eLpNorm f q volume := by
  have hq'2 : 2 ≤ q' := two_le_of_holder_le_two hq2
  have hvol : (volume : Measure (UnitAddTorus (Fin d))) = torusHaarPi d :=
    TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle
  have hf2' : MemLp f 2 (torusHaarPi d) := by
    rw [memLp_iff, ← congrArg (fun μ ↦ eLpNorm f 2 μ) hvol]; exact hf2.eLpNorm_lt_top
  let g := hf2'.toLp f
  have hRT := ContinuousLinearMap.eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm
    (fourierFwdL2 d) (eLpNorm_fourierFwdL2_top_le d) (norm_fourierFwdL2_le d) hq'2 g
    ((Lp.memLp g).mono_exponent hq2)
  rw [NNReal.one_rpow, NNReal.one_rpow, mul_one, ENNReal.coe_one, one_mul, fourierFwdL2,
    ContinuousLinearMap.comp_apply, lpToLpCount_apply] at hRT
  have hfg : UnitAddTorus.mFourierCoeff f =
      ((UnitAddTorus.mFourierBasis (d := Fin d)).repr g : (Fin d → ℤ) → ℂ) := funext fun k ↦ by
    rw [UnitAddTorus.mFourierBasis_repr]
    have hcoe : (g : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] f := by
      rw [hvol]; exact hf2'.coeFn_toLp
    exact WeightedWienerSpace.mFourierCoeff_ae_eq hcoe.symm k
  rw [eLpNorm_congr_ae hf2'.coeFn_toLp, ← congrArg (fun μ ↦ eLpNorm f q μ) hvol] at hRT
  simpa [hfg] using hRT

/-- **Hausdorff–Young inequality (`prop:Haus_young`, second half)**: for `1 ≤ q ≤ 2` and
`1/q + 1/q' = 1`, every `f : Lp ℂ q volume` belongs to `WeightedWienerSpace d 0 q'` with
`‖f‖_{A^0_{q'}} ≤ ‖f‖_{L^q(𝕋^d)}`. -/
theorem wiener_zero_norm_le_eLpNorm (d : ℕ) {q q' : ℝ≥0∞} (hq1 : 1 ≤ q) (hq2 : q ≤ 2)
    [q.HolderConjugate q'] (f : Lp ℂ q (volume : Measure (UnitAddTorus (Fin d)))) :
    ∃ g : WeightedWienerSpace d 0 q',
      g.toLpOne = ((Lp.memLp f).mono_exponent hq1).toLp f ∧
        ENNReal.ofReal ‖g‖ ≤ eLpNorm (f : UnitAddTorus (Fin d) → ℂ) q volume := by
  have hfm := (Lp.memLp f).aestronglyMeasurable
  set f' := hfm.mk (f : UnitAddTorus (Fin d) → ℂ)
  have hff' : (f : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] f' := hfm.ae_eq_mk
  have hf'q : MemLp f' q volume := (Lp.memLp f).ae_eq hff'
  have hf'1 : Integrable f' volume := hf'q.integrable hq1
  have hf'm : StronglyMeasurable f' := hfm.stronglyMeasurable_mk
  let s : ℕ → SimpleFunc (UnitAddTorus (Fin d)) ℂ := fun n ↦
    SimpleFunc.approxOn f' hf'm.measurable (Set.range f' ∪ {0}) 0 (by simp) n
  have hcl : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))), f' x ∈ closure (Set.range f' ∪ {0}) :=
    Filter.Eventually.of_forall fun x ↦ subset_closure (Or.inl (Set.mem_range_self x))
  have hs1 := SimpleFunc.tendsto_approxOn_Lp_eLpNorm hf'm.measurable (y₀ := (0 : ℂ)) (by simp)
    ENNReal.one_ne_top hcl (by simpa using (hf'q.mono_exponent hq1).eLpNorm_lt_top)
  have hsq := SimpleFunc.tendsto_approxOn_Lp_eLpNorm hf'm.measurable (y₀ := (0 : ℂ)) (by simp)
    (hq2.trans_lt ENNReal.ofNat_lt_top).ne hcl (by simpa using hf'q.eLpNorm_lt_top)
  have hlim : ∀ k : Fin d → ℤ,
      Tendsto (fun n ↦ UnitAddTorus.mFourierCoeff (s n) k) atTop
        (nhds (UnitAddTorus.mFourierCoeff f' k)) := fun k ↦ by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp hs1 (ENNReal.ofReal (ε / 2))
      (ENNReal.ofReal_pos.mpr (half_pos hε))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm, ← mFourierCoeff_sub_eq (s n).integrable_of_isFiniteMeasure hf'1 k]
    have hle : ‖UnitAddTorus.mFourierCoeff (⇑(s n) - f') k‖ₑ ≤ ENNReal.ofReal (ε / 2) := by
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      calc ‖∫ x : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-k) x • (⇑(s n) - f') x‖ₑ
          ≤ ∫⁻ x : UnitAddTorus (Fin d), ‖UnitAddTorus.mFourier (-k) x • (⇑(s n) - f') x‖ₑ :=
            eNorm_integral_le_lintegral_eNorm _
        _ ≤ ∫⁻ x : UnitAddTorus (Fin d), ‖(⇑(s n) - f') x‖ₑ := lintegral_mono fun x ↦ by
            rw [← ofReal_norm, ← ofReal_norm, norm_smul]
            exact ENNReal.ofReal_le_ofReal
              (mul_le_of_le_one_left (norm_nonneg _) (norm_mFourier_eval (-k) x))
        _ ≤ ENNReal.ofReal (ε / 2) := by
            rw [← eLpNorm_one_eq_lintegral_eNorm
              ((s n).aestronglyMeasurable.sub hf'm.aestronglyMeasurable)]
            exact hN n hn
    rw [← ofReal_norm] at hle
    exact ((ENNReal.ofReal_le_ofReal_iff (half_pos hε).le).mp hle).trans_lt (by linarith)
  have hm : ∀ u : (Fin d → ℤ) → ℂ, AEStronglyMeasurable u Measure.count :=
    fun u ↦ (measurable_of_countable u).aestronglyMeasurable
  have hhy : eLpNorm (UnitAddTorus.mFourierCoeff (f : _ → ℂ)) q' Measure.count ≤
      eLpNorm (f : UnitAddTorus (Fin d) → ℂ) q volume := by
    rw [show UnitAddTorus.mFourierCoeff (f : _ → ℂ) = UnitAddTorus.mFourierCoeff f' from
        funext fun k ↦ WeightedWienerSpace.mFourierCoeff_ae_eq hff' k, eLpNorm_congr_ae hff']
    calc eLpNorm (UnitAddTorus.mFourierCoeff f') q' Measure.count
        ≤ atTop.liminf fun n ↦ eLpNorm (UnitAddTorus.mFourierCoeff (s n)) q' Measure.count :=
          Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n ↦ hm _) _ (hm _)
            (Filter.Eventually.of_forall hlim)
      _ ≤ atTop.liminf fun n ↦ eLpNorm f' q volume + eLpNorm (⇑(s n) - f') q volume :=
          liminf_le_liminf (Filter.Eventually.of_forall fun n ↦
            (eLpNorm_mFourierCoeff_le_of_memLp_two d hq2
              (((s n).memLp_top volume).mono_exponent le_top)).trans
              (by simpa [add_sub_cancel] using eLpNorm_add_le (f := f') (g := ⇑(s n) - f') hq1))
      _ = eLpNorm f' q volume := by
          rw [(tendsto_const_nhds.add hsq).liminf_eq, add_zero]
  let f1 := ((Lp.memLp f).mono_exponent hq1).toLp f
  have hnorm_eq : wienerWeightedENorm 0 q' f1 =
      eLpNorm (UnitAddTorus.mFourierCoeff (f : _ → ℂ)) q' Measure.count := by
    rw [wienerWeightedENorm_def]
    have hfun : (fun k : Fin d → ℤ ↦ omegaWeight k ^ (0 : ℝ) * ‖UnitAddTorus.mFourierCoeff
        (f1 : UnitAddTorus (Fin d) → ℂ) k‖) =
        fun k ↦ ‖UnitAddTorus.mFourierCoeff (f : _ → ℂ) k‖ := funext fun k ↦ by
      rw [WeightedWienerSpace.mFourierCoeff_ae_eq
        (MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent hq1)) k, Real.rpow_zero, one_mul]
    rw [hfun, eLpNorm_norm (hf := hm _)]
  exact ⟨⟨f1, by rw [hnorm_eq]; exact ne_top_of_le_ne_top (Lp.eLpNorm_lt_top f).ne hhy⟩, rfl,
    by rw [WeightedWienerSpace.ofReal_norm_eq, hnorm_eq]; exact hhy⟩


end Papers.arxiv_2611_12558
