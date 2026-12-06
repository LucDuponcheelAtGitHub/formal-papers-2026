module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théo Borém Fabris, Nutan Limaye, Srikanth
   Srinivasan, and Amir Yehudayoff, "Multilinear Algebraic Branching Programs and the
   Min-Partition Rank Method", lipics-ccc-2026-22, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2026.22. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.lipics_ccc_2026_22.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_ccc_2026_22.BalancedChain
import Papers.lipics_ccc_2026_22.BridgeExcursion

/-!
# Gluing and the `n^{O(ln n / ln ln n)}` Balanced-Chain Upper Bound (Section 3)

This module formalizes the gluing lemma and main upper bound of Section 3 of
*Multilinear Algebraic Branching Programs and the Min-Partition Rank Method*
(Fabris, Limaye, Srinivasan, Yehudayoff; LIPIcs CCC 2026, `doi:10.4230/LIPIcs.CCC.2026.22`),
entirely under standard Lean axioms (`0` megatheorems, `0` external axioms).

## Main results

* `lemma19_gluing`: gluing `1`-balanced-chain set systems along zeros of a balanced partition
  with longest excursion at most `m`.
* `theorem18_balanced_chain_upper_bound` (Theorem 18 / Theorem 7): for all sufficiently large
  even `n`, there exists a `1`-balanced-chain set system over `Fin n` of size at most
  `n ^ (C * log n / log (log n))`.
-/

public section

namespace Papers.lipics_ccc_2026_22

open Finset

/-! ### 3. Lemma 19 (Gluing) and Theorem 18 / Theorem 7 (`n^{O(ln n / ln ln n)}` Upper Bound) -/

section Theorem18

/-- Half-open interval `{x : Fin n | a ≤ x.val ∧ x.val < b}`. -/
private def icoFinsetU (n a b : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n => a ≤ x.val ∧ x.val < b

private theorem card_icoFinsetU {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
    (icoFinsetU n a b).card = b - a := by
  rw [← Finset.card_fin (b - a)]
  refine Finset.card_bij
    (fun x hx => ⟨x.val - a, by have := (Finset.mem_filter.mp hx).2; omega⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun x₁ hx₁ x₂ hx₂ h => by
      have h1 := (Finset.mem_filter.mp hx₁).2
      have h2 := (Finset.mem_filter.mp hx₂).2
      have hv : x₁.val - a = x₂.val - a := congrArg Fin.val h
      exact Fin.ext (by omega))
    (fun y _ => ⟨⟨a + y.val, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, by simp; omega⟩, by ext; simp⟩)

/-- Embedding `Fin t ↪ Fin n` sending `u ↦ i + u`. -/
private def shiftEmb (n i t : ℕ) (hit : i + t ≤ n) : Fin t ↪ Fin n :=
  ⟨fun u => ⟨i + u.val, by omega⟩,
   fun u v h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩

private theorem shiftEmb_val (n i t : ℕ) (hit : i + t ≤ n) (u : Fin t) :
    (shiftEmb n i t hit u).val = i + u.val := rfl

/-- Translate a subset `R ⊆ Fin t` onto `[i, i + t)` and prepend `[0, i)` (`[1, i] ⊙ R` in
Section 3). -/
@[nolint defsWithUnderscore]
def shiftPrefix (n i t : ℕ) (hit : i + t ≤ n) (R : Finset (Fin t)) : Finset (Fin n) :=
  icoFinsetU n 0 i ∪ R.map (shiftEmb n i t hit)

/-- The glued set system `B_m := ⋃_{t ≤ m even, i ≤ n - t} ([0, i) ⊙ A_t)` of Section 3. -/
@[nolint defsWithUnderscore]
noncomputable def gluedSetSystem (n m : ℕ) (A : (t : ℕ) → Finset (Finset (Fin t))) :
    Finset (Finset (Fin n)) := by
  classical
  exact ((Finset.range (m + 1)).filter Even).biUnion fun t =>
    (Finset.range (n + 1)).biUnion fun i =>
      if h : i + t ≤ n then (A t).image (shiftPrefix n i t h) else ∅

theorem card_gluedSetSystem_le (n m : ℕ) (A : (t : ℕ) → Finset (Finset (Fin t))) (M : ℕ)
    (hM : ∀ t ≤ m, Even t → (A t).card ≤ M) :
    (gluedSetSystem n m A).card ≤ (m + 1) * (n + 1) * M := by
  classical
  unfold gluedSetSystem
  calc _ ≤ ∑ t ∈ (Finset.range (m + 1)).filter Even,
            ∑ i ∈ Finset.range (n + 1),
              (if h : i + t ≤ n then (A t).image (shiftPrefix n i t h) else ∅).card := by
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t _ => Finset.card_biUnion_le)
    _ ≤ ∑ _t ∈ (Finset.range (m + 1)).filter Even, ∑ _i ∈ Finset.range (n + 1), M := by
          refine Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun i _ => ?_
          rw [Finset.mem_filter, Finset.mem_range] at ht
          split_ifs
          · exact Finset.card_image_le.trans (hM t (by omega) ht.2)
          · simp
    _ = ((Finset.range (m + 1)).filter Even).card * ((n + 1) * M) := by
          simp [Finset.sum_const, smul_eq_mul]
    _ ≤ (m + 1) * (n + 1) * M := by
          have h1 : ((Finset.range (m + 1)).filter Even).card ≤ m + 1 :=
            (Finset.card_filter_le _ _).trans (by simp)
          rw [mul_assoc]
          exact Nat.mul_le_mul_right ((n + 1) * M) h1

/-- **Lemma 19 (gluing along zeros)**: if `A t` is a `1`-balanced-chain set system for every even
`t ≤ m`, and `f : Fin n → Bool` is a balanced partition whose longest excursion is at most `m`,
then `gluedSetSystem n m A` has a `1`-balanced maximal chain for `f`. -/
theorem lemma19_gluing {n m : ℕ} {A : (t : ℕ) → Finset (Finset (Fin t))}
    (hA : ∀ t ≤ m, Even t → IsBalancedChain 1 (A t))
    {f : Fin n → Bool} (hf : IsBalanced f) (hexc : longestExcursion f ≤ m) :
    HasBalancedChain (gluedSetSystem n m A) f 1 := by
  classical
  -- Prove by strong induction on `z ≤ n` with `walk f z = 0` that there is a 1-balanced partial
  -- chain from `∅` to `[0, z)` inside `gluedSetSystem n m A`.
  have hpartial : ∀ z : ℕ, ∀ hz : z ≤ n, walk f ⟨z, Nat.lt_succ_of_le hz⟩ = 0 →
      ∃ C : Fin (z + 1) → Finset (Fin n),
        (∀ k, C k ∈ gluedSetSystem n m A) ∧
        (∀ k, (C k).card = k.val) ∧
        Monotone C ∧
        C (Fin.last z) = icoFinsetU n 0 z ∧
        ∀ k, (partSum f (C k)).natAbs ≤ 1 := by
    intro z
    induction z using Nat.strong_induction_on with
    | ind z ih =>
      intro hz hwalk_z
      by_cases hz0 : z = 0
      · subst hz0
        -- `∅ ∈ A 0` since `A 0` is a `1`-balanced-chain set system on `Fin 0`.
        have h0_bal : IsBalanced (Fin.elim0 : Fin 0 → Bool) := isBalanced_of_isEmpty _
        obtain ⟨C0, hC0, _⟩ := isBalancedChain_iff.mp (hA 0 (Nat.zero_le m) ⟨0, rfl⟩) _ h0_bal
        have hemp_A0 : (∅ : Finset (Fin 0)) ∈ A 0 := by
          have := hC0.1 0; rwa [hC0.zero_eq_empty] at this
        have hemp_B : (∅ : Finset (Fin n)) ∈ gluedSetSystem n m A := by
          unfold gluedSetSystem
          rw [Finset.mem_biUnion]
          refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos m), ⟨0, rfl⟩⟩, ?_⟩
          rw [Finset.mem_biUnion]
          refine ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), ?_⟩
          have hle : 0 + 0 ≤ n := Nat.zero_le n
          simp only [hle, ↓reduceDIte, Finset.mem_image]
          exact ⟨∅, hemp_A0, by ext x; simp [shiftPrefix, icoFinsetU]⟩
        refine ⟨fun _ => ∅, fun _ => hemp_B, fun k => by fin_cases k; simp,
          fun _ _ _ => Subset.rfl, by ext x; simp [icoFinsetU], fun _ => by simp⟩
      · -- Find the largest zero `z₀ < z` of `walk f`.
        let prevZeros : Finset (Fin (n + 1)) :=
          Finset.univ.filter fun k : Fin (n + 1) => k.val < z ∧ walk f k = 0
        have hne : prevZeros.Nonempty := ⟨0, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by change 0 < z; omega, walk_zero f⟩⟩
        let z₀_fin : Fin (n + 1) := prevZeros.max' hne
        have hz₀_mem := Finset.mem_filter.mp (Finset.max'_mem prevZeros hne)
        set z₀ := z₀_fin.val
        have hz₀_lt : z₀ < z := hz₀_mem.2.1
        have hz₀_walk : walk f ⟨z₀, Nat.lt_succ_of_le (by omega)⟩ = 0 := hz₀_mem.2.2
        have hno_mid : ∀ k : Fin (n + 1), z₀_fin < k → k < ⟨z, Nat.lt_succ_of_le hz⟩ →
            walk f k ≠ 0 := by
          intro k hk1 hk2 hkz
          have hmem : k ∈ prevZeros := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk2, hkz⟩
          have hle := Finset.le_max' prevZeros k hmem
          exact not_lt_of_ge hle hk1
        set t := z - z₀
        have ht_le_m : t ≤ m := by
          exact (longestExcursion_le_iff f m).mp hexc z₀_fin ⟨z, Nat.lt_succ_of_le hz⟩
            hz₀_lt hz₀_walk hwalk_z hno_mid
        -- Restrict `f` to `[z₀, z)`.
        let g : Fin t → Bool := fun u => f ⟨z₀ + u.val, by omega⟩
        have hg_bal : IsBalanced g := by
          rw [isBalanced_iff_partSum_univ, partSum_eq_sum]
          have hsub := walk_sub_eq_sum f (a := z₀_fin) (b :=
            ⟨z, Nat.lt_succ_of_le hz⟩) (le_of_lt hz₀_lt)
          rw [hwalk_z, hz₀_walk, sub_self] at hsub
          rw [← hsub.symm]
          refine Finset.sum_bij (fun u _ => ⟨z₀ + u.val, by omega⟩)
            (fun u _ => Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by change z₀ ≤ z₀ + u.val; omega,
               by change z₀ + u.val < z; omega⟩)
            (fun u₁ _ u₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
            (fun x hx => ⟨⟨x.val - z₀, by
                have := (Finset.mem_filter.mp hx).2; dsimp only at this; omega⟩,
              Finset.mem_univ _, Fin.ext (by
                have := (Finset.mem_filter.mp hx).2; dsimp only at this ⊢; omega)⟩)
            (fun _ _ => rfl)
        have ht_even : Even t := by
          have := isBalanced_iff_card_filter g |>.mp hg_bal
          rw [Fintype.card_fin] at this
          exact ⟨(Finset.univ.filter fun x : Fin t => g x = true).card, by omega⟩
        obtain ⟨C₀, hC₀_mem, hC₀_card, hC₀_mono, hC₀_last, hC₀_bal⟩ :=
          ih z₀ hz₀_lt (by omega) hz₀_walk
        obtain ⟨Cg, hCg, hCg_bal⟩ := isBalancedChain_iff.mp (hA t ht_le_m ht_even) g hg_bal
        have hhit : z₀ + t ≤ n := by omega
        let C : Fin (z + 1) → Finset (Fin n) := fun k =>
          if hk : k.val ≤ z₀ then
            C₀ ⟨k.val, by omega⟩
          else
            shiftPrefix n z₀ t hhit (Cg ⟨k.val - z₀, by simp; omega⟩)
        have hdisj_shift : ∀ R : Finset (Fin t),
            Disjoint (icoFinsetU n 0 z₀) (R.map (shiftEmb n z₀ t hhit)) := by
          intro R
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [icoFinsetU, Finset.mem_filter, Finset.mem_univ, true_and] at hx1
          obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx2
          rw [shiftEmb_val] at hx1
          omega
        refine ⟨C, fun k => ?_, fun k => ?_, fun k₁ k₂ hle => ?_, ?_, fun k => ?_⟩
        · by_cases hk : k.val ≤ z₀
          · simp only [C, hk, ↓reduceDIte]; exact hC₀_mem _
          · simp only [C, hk, ↓reduceDIte]
            unfold gluedSetSystem
            rw [Finset.mem_biUnion]
            refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht_even⟩, ?_⟩
            rw [Finset.mem_biUnion]
            refine ⟨z₀, Finset.mem_range.mpr (by omega), ?_⟩
            simp only [hhit, ↓reduceDIte, Finset.mem_image]
            exact ⟨Cg ⟨k.val - z₀, by simp; omega⟩, hCg.1 _, rfl⟩
        · by_cases hk : k.val ≤ z₀
          · simp only [C, hk, ↓reduceDIte]; exact hC₀_card _
          · simp only [C, hk, ↓reduceDIte, shiftPrefix]
            rw [Finset.card_union_of_disjoint (hdisj_shift _),
              card_icoFinsetU (Nat.zero_le _) (by omega), Finset.card_map, hCg.2.1 _]
            simp; omega
        · by_cases h1 : k₁.val ≤ z₀
          · by_cases h2 : k₂.val ≤ z₀
            · simp only [C, h1, h2, ↓reduceDIte]
              exact hC₀_mono (by change k₁.val ≤ k₂.val; exact hle)
            · simp only [C, h1, h2, ↓reduceDIte, shiftPrefix]
              have hsub : C₀ ⟨k₁.val, by omega⟩ ⊆ C₀ (Fin.last z₀) :=
                hC₀_mono (Fin.le_last _)
              rw [hC₀_last] at hsub
              exact hsub.trans Finset.subset_union_left
          · have h2 : ¬ k₂.val ≤ z₀ := by have : k₁.val ≤ k₂.val := hle; omega
            simp only [C, h1, h2, ↓reduceDIte, shiftPrefix]
            exact Finset.union_subset_union_right
              (Finset.map_subset_map.mpr
                (hCg.2.2 _ _ (by change k₁.val - z₀ ≤ k₂.val - z₀; omega)))
        · have hnot : ¬ (Fin.last z).val ≤ z₀ := by simp; omega
          simp only [C, hnot, ↓reduceDIte, shiftPrefix]
          have hlast_g : (⟨(Fin.last z).val - z₀, by simp; omega⟩ :
              Fin (Fintype.card (Fin t) + 1)) = Fin.last (Fintype.card (Fin t)) := by
            ext; simp [t]
          rw [hlast_g, hCg.last_eq_univ]
          ext x
          simp only [Finset.mem_union, icoFinsetU, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_map, Nat.zero_le]
          constructor
          · rintro (h | ⟨u, rfl⟩)
            · omega
            · rw [shiftEmb_val]; omega
          · intro hx
            by_cases hxz : x.val < z₀
            · exact Or.inl hxz
            · exact Or.inr
                ⟨⟨x.val - z₀, by omega⟩, Fin.ext (by rw [shiftEmb_val]; dsimp only; omega)⟩
        · by_cases hk : k.val ≤ z₀
          · simp only [C, hk, ↓reduceDIte]; exact hC₀_bal _
          · simp only [C, hk, ↓reduceDIte, shiftPrefix]
            rw [partSum_union (hdisj_shift _)]
            have hpref0 : partSum f (icoFinsetU n 0 z₀) = 0 := by
              have hsub := walk_sub_eq_sum f (a := (0 : Fin (n + 1))) (b := z₀_fin) (Fin.zero_le _)
              rw [hz₀_walk, walk_zero, sub_self] at hsub
              exact hsub.symm
            rw [hpref0, zero_add]
            have hmap : partSum f ((Cg ⟨k.val - z₀, by simp; omega⟩).map
                (shiftEmb n z₀ t hhit)) =
                partSum g (Cg ⟨k.val - z₀, by simp; omega⟩) :=
              partSum_map f _ _
            rw [hmap]
            exact hCg_bal _
  have hwalk_n : walk f ⟨n, Nat.lt_succ_self n⟩ = 0 := by
    have : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
    rw [this, walk_last]; exact hf
  obtain ⟨C, hC_mem, hC_card, hC_mono, _, hC_bal⟩ := hpartial n le_rfl hwalk_n
  refine ⟨fun i => C ⟨i.val, by have := i.isLt; simp at this; omega⟩,
    ⟨fun i => hC_mem _, fun i => hC_card _, fun i j hij => hC_mono hij⟩, fun i => hC_bal _⟩

/-- Minimum cardinality of a `1`-balanced-chain set system over `Fin n` (for even `n`). -/
private noncomputable def minBalChainSize (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ 𝒳 : Finset (Finset (Fin n)), IsBalancedChain 1 𝒳 then
    Nat.find (show ∃ s, ∃ 𝒳 : Finset (Finset (Fin n)), IsBalancedChain 1 𝒳 ∧ 𝒳.card = s from
      let ⟨𝒳, h𝒳⟩ := h; ⟨𝒳.card, 𝒳, h𝒳, rfl⟩)
  else 0

private theorem exists_one_balanced_fin (n : ℕ) (heven : Even n) :
    ∃ 𝒳 : Finset (Finset (Fin n)), IsBalancedChain 1 𝒳 :=
  ⟨intervalSetSystem n (Nat.clog 2 n), isBalancedChain_intervalSetSystem_clog n heven⟩

private theorem minBalChainSize_spec {n : ℕ} (heven : Even n) :
    ∃ 𝒳 : Finset (Finset (Fin n)), IsBalancedChain 1 𝒳 ∧ 𝒳.card = minBalChainSize n := by
  classical
  have h := exists_one_balanced_fin n heven
  have heq : minBalChainSize n =
      Nat.find (show ∃ s, ∃ 𝒳 : Finset (Finset (Fin n)), IsBalancedChain 1 𝒳 ∧ 𝒳.card = s from
        let ⟨𝒳, h𝒳⟩ := h; ⟨𝒳.card, 𝒳, h𝒳, rfl⟩) := by
    unfold minBalChainSize
    simp only [h, ↓reduceDIte]
  rw [heq]
  exact Nat.find_spec (show ∃ s, ∃ 𝒳 : Finset (Finset (Fin n)), IsBalancedChain 1 𝒳 ∧
    𝒳.card = s from let ⟨𝒳, h𝒳⟩ := h; ⟨𝒳.card, 𝒳, h𝒳, rfl⟩)

private theorem minBalChainSize_le {n : ℕ} {𝒳 : Finset (Finset (Fin n))}
    (h𝒳 : IsBalancedChain 1 𝒳) : minBalChainSize n ≤ 𝒳.card := by
  classical
  have h : ∃ 𝒳' : Finset (Finset (Fin n)), IsBalancedChain 1 𝒳' := ⟨𝒳, h𝒳⟩
  have heq : minBalChainSize n =
      Nat.find (show ∃ s, ∃ 𝒳 : Finset (Finset (Fin n)), IsBalancedChain 1 𝒳 ∧ 𝒳.card = s from
        let ⟨𝒳, h𝒳⟩ := h; ⟨𝒳.card, 𝒳, h𝒳, rfl⟩) := by
    unfold minBalChainSize
    simp only [h, ↓reduceDIte]
  rw [heq]
  exact Nat.find_min' _ ⟨𝒳, h𝒳, rfl⟩

/-- Monotone envelope `M(n) = max_{even t ≤ n} minBalChainSize(t)`. -/
private noncomputable def maxBalChainSize (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter Even).sup minBalChainSize

private theorem maxBalChainSize_mono : Monotone maxBalChainSize := by
  intro a b hab
  unfold maxBalChainSize
  exact Finset.sup_mono (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))

private theorem minBalChainSize_le_maxBalChainSize {t n : ℕ} (ht : t ≤ n) (heven : Even t) :
    minBalChainSize t ≤ maxBalChainSize n :=
  Finset.le_sup (f := minBalChainSize)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heven⟩)

private theorem maxBalChainSize_pos (n : ℕ) : 1 ≤ maxBalChainSize n := by
  have h0 : minBalChainSize 0 ≤ maxBalChainSize n :=
    minBalChainSize_le_maxBalChainSize (Nat.zero_le n) ⟨0, rfl⟩
  obtain ⟨𝒳, h𝒳, hcard⟩ := minBalChainSize_spec (n := 0) ⟨0, rfl⟩
  have hne : 𝒳.Nonempty := by
    obtain ⟨C, hC, _⟩ := isBalancedChain_iff.mp h𝒳 Fin.elim0 (isBalanced_of_isEmpty _)
    exact ⟨C 0, hC.1 0⟩
  have hpos := hne.card_pos
  omega

private theorem exp_eight_lt_3000 : Real.exp 8 < (3000 : ℝ) := by
  have h1 : Real.exp 1 < 2.7183 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 : Real.exp 2 < 7.39 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    calc Real.exp 1 * Real.exp 1 < 2.7183 * 2.7183 :=
          mul_lt_mul'' h1 h1 (Real.exp_pos 1).le (Real.exp_pos 1).le
      _ < 7.39 := by norm_num
  have h4 : Real.exp 4 < 54.62 := by
    rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]
    calc Real.exp 2 * Real.exp 2 < 7.39 * 7.39 :=
          mul_lt_mul'' h2 h2 (Real.exp_pos 2).le (Real.exp_pos 2).le
      _ < 54.62 := by norm_num
  rw [show (8 : ℝ) = 4 + 4 by norm_num, Real.exp_add]
  calc Real.exp 4 * Real.exp 4 < 54.62 * 54.62 :=
        mul_lt_mul'' h4 h4 (Real.exp_pos 4).le (Real.exp_pos 4).le
    _ < 3000 := by norm_num

private theorem rpow_log_sq_div_log_log_mono {C : ℝ} (hC_pos : 0 < C) {a b : ℕ}
    (ha16 : 16 ≤ a) (hab : a ≤ b) :
    (a : ℝ) ^ (C * Real.log a / Real.log (Real.log a)) ≤
      (b : ℝ) ^ (C * Real.log b / Real.log (Real.log b)) := by
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  rw [Real.rpow_def_of_pos ha_pos, Real.rpow_def_of_pos hb_pos]
  refine Real.exp_le_exp.mpr ?_
  set ua := Real.log a
  set ub := Real.log b
  have hua_ge : (2.7 : ℝ) < ua := by
    have h1 : Real.exp 2.7 < (16 : ℝ) := by
      have h2 := Real.log_two_gt_d9
      have h16 : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
      have h27 : (2.7 : ℝ) < Real.log 16 := by linarith
      exact (Real.exp_lt_exp.mpr h27).trans_eq (Real.exp_log (by norm_num))
    have h2 : Real.exp 2.7 < (a : ℝ) := lt_of_lt_of_le h1 (by exact_mod_cast ha16)
    calc (2.7 : ℝ) = Real.log (Real.exp 2.7) := (Real.log_exp 2.7).symm
      _ < ua := Real.log_lt_log (Real.exp_pos _) h2
  have hab_log : ua ≤ ub := Real.log_le_log ha_pos (by exact_mod_cast hab)
  have hlla_pos : 0 < Real.log ua := Real.log_pos (by linarith)
  have hllb_pos : 0 < Real.log ub := Real.log_pos (by linarith)
  have hlla_half : (1 / 2 : ℝ) ≤ Real.log ua := by
    have h1 : Real.exp (1 / 2) < 2.7 := by
      have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
      have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith [Real.exp_pos (1 / 2)]
    calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
      _ ≤ Real.log ua := Real.log_le_log (Real.exp_pos _) (by linarith)
  have hlog_diff : Real.log ub - Real.log ua ≤ (ub - ua) / ua := by
    have hdiv : Real.log ub - Real.log ua = Real.log (ub / ua) :=
      (Real.log_div (by linarith) (by linarith)).symm
    rw [hdiv]
    have := Real.log_le_sub_one_of_pos
      (div_pos (show 0 < ub by linarith) (show 0 < ua by linarith))
    have hrw : ub / ua - 1 = (ub - ua) / ua := by field_simp
    linarith
  have hkey : ua ^ 2 / Real.log ua ≤ ub ^ 2 / Real.log ub := by
    rw [div_le_div_iff₀ hlla_pos hllb_pos]
    have hmul : ua ^ 2 * (Real.log ub - Real.log ua) ≤ ua * (ub - ua) := by
      calc ua ^ 2 * (Real.log ub - Real.log ua)
          ≤ ua ^ 2 * ((ub - ua) / ua) := mul_le_mul_of_nonneg_left hlog_diff (sq_nonneg _)
        _ = ua * (ub - ua) := by field_simp
    have hmul2 : ua * (ub - ua) ≤ (ub ^ 2 - ua ^ 2) * Real.log ua := by
      have : ua * (ub - ua) ≤ (ub + ua) * (ub - ua) * (1 / 2) := by nlinarith
      have : (ub + ua) * (ub - ua) * (1 / 2) ≤ (ub + ua) * (ub - ua) * Real.log ua :=
        mul_le_mul_of_nonneg_left hlla_half (by nlinarith)
      linarith
    nlinarith
  have hrew1 : ua * (C * ua / Real.log ua) = C * (ua ^ 2 / Real.log ua) := by ring
  have hrew2 : ub * (C * ub / Real.log ub) = C * (ub ^ 2 / Real.log ub) := by ring
  rw [hrew1, hrew2]
  exact mul_le_mul_of_nonneg_left hkey hC_pos.le

private theorem theorem18_exp_step {D C u v : ℝ} (hD_pos : 0 < D) (hC_ge_4D : 4 * D ≤ C)
    (hu_ge : 6000 ≤ u) (hv_lo : u - Real.log u ≤ v) (hv_hi : v ≤ u - Real.log u + Real.log 2) :
    D * u + v * (C * v / Real.log v) ≤ u * (C * u / Real.log u) := by
  have hlog_u_ge : (8 : ℝ) < Real.log u := by
    calc (8 : ℝ) = Real.log (Real.exp 8) := (Real.log_exp 8).symm
      _ < Real.log u := Real.log_lt_log (Real.exp_pos 8)
          (lt_of_lt_of_le exp_eight_lt_3000 (by linarith))
  have hlog_u_le : Real.log u ≤ u / 2 := by
    have hlt := Real.log_le_sub_one_of_pos (show 0 < u / 4 by linarith)
    have hdiv : Real.log (u / 4) = Real.log u - Real.log 4 :=
      Real.log_div (by linarith) (by norm_num)
    have h4 : Real.log 4 < 2 := by
      have h2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
      linarith
    linarith
  have hv_ge_half : u / 2 ≤ v := by linarith
  have hv_le_sub : v ≤ u - (1 / 2) * Real.log u := by
    have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    linarith
  have hlog_v_ge : (8 : ℝ) ≤ Real.log v := by
    calc (8 : ℝ) = Real.log (Real.exp 8) := (Real.log_exp 8).symm
      _ ≤ Real.log v :=
        Real.log_le_log (Real.exp_pos 8) (le_trans exp_eight_lt_3000.le (by linarith))
  have hlog_diff : Real.log u - Real.log v ≤ 2 * Real.log u / u := by
    have hdiv : Real.log u - Real.log v = Real.log (u / v) :=
      (Real.log_div (by linarith) (by linarith)).symm
    rw [hdiv]
    have h1 := Real.log_le_sub_one_of_pos
      (div_pos (show 0 < u by linarith) (show 0 < v by linarith))
    have hv0 : v ≠ 0 := by linarith
    have h2 : u / v - 1 = (u - v) / v := by field_simp
    have h3 : (u - v) / v ≤ Real.log u / (u / 2) :=
      div_le_div₀ (by linarith) (by linarith) (by linarith) hv_ge_half
    have h4 : Real.log u / (u / 2) = 2 * Real.log u / u := by field_simp
    linarith
  have hpart1 : v ^ 2 / Real.log v - v ^ 2 / Real.log u ≤ u / 4 := by
    have heq : v ^ 2 / Real.log v - v ^ 2 / Real.log u =
        v ^ 2 * (Real.log u - Real.log v) / (Real.log u * Real.log v) := by field_simp
    rw [heq]
    have hnum : v ^ 2 * (Real.log u - Real.log v) ≤ 2 * u * Real.log u := by
      have h1 : v ^ 2 * (Real.log u - Real.log v) ≤ u ^ 2 * (2 * Real.log u / u) := by
        refine mul_le_mul ?_ hlog_diff
          (sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))) (sq_nonneg u)
        nlinarith
      have h2 : u ^ 2 * (2 * Real.log u / u) = 2 * u * Real.log u := by field_simp
      linarith
    rw [div_le_iff₀ (by positivity)]
    calc v ^ 2 * (Real.log u - Real.log v)
        ≤ 2 * u * Real.log u := hnum
      _ = (u / 4) * (Real.log u * 8) := by ring
      _ ≤ (u / 4) * (Real.log u * Real.log v) := by gcongr
  have hpart2 : u / 2 ≤ u ^ 2 / Real.log u - v ^ 2 / Real.log u := by
    have heq : u ^ 2 / Real.log u - v ^ 2 / Real.log u = (u - v) * (u + v) / Real.log u := by ring
    rw [heq, le_div_iff₀ (by linarith)]
    have h1 : (1 / 2) * Real.log u ≤ u - v := by linarith
    have h2 : u ≤ u + v := by linarith
    nlinarith
  have hgap_main : u / 4 ≤ u ^ 2 / Real.log u - v ^ 2 / Real.log v := by linarith
  have h1 : u * (C * u / Real.log u) - v * (C * v / Real.log v) =
      C * (u ^ 2 / Real.log u - v ^ 2 / Real.log v) := by ring
  nlinarith

/-- **Theorem 18 (Theorem 7)**: There exists a universal constant `C > 0` such that for all
sufficiently large even `n`, there is a `1`-balanced-chain set system over `Fin n` of size at most
`n ^ (C * log n / log (log n))`. -/
theorem theorem18_balanced_chain_upper_bound :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧
      ∀ n : ℕ, N₀ ≤ n → Even n →
        ∃ 𝒳 : Finset (Finset (Fin n)), IsBalancedChain 1 𝒳 ∧
          (𝒳.card : ℝ) ≤ (n : ℝ) ^ (C * Real.log n / Real.log (Real.log n)) := by
  obtain ⟨c, β, hc, hβ, hlem17⟩ := lemma17_repaired_lower_bound
  let D : ℝ := β + 6
  have hD_pos : 0 < D := by positivity
  let N₁ : ℕ := max (Nat.ceil (Real.exp 6000) + 1) (Nat.ceil (4 / c) + 20)
  have hN₁_ge : 20 ≤ N₁ := le_trans (by omega) (le_max_right _ _)
  have hstep : ∀ n : ℕ, N₁ ≤ n → Even n →
      ∃ m : ℕ, m ≤ n ∧ Even m ∧
        (n : ℝ) / Real.log n ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * (n : ℝ) / Real.log n ∧
        (minBalChainSize n : ℝ) ≤ (n : ℝ) ^ D * (maxBalChainSize m : ℝ) := by
    intro n hn heven
    obtain ⟨k, hk_eq⟩ := heven
    have hn_eq : n = 2 * k := by omega
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_ge : (6000 : ℝ) ≤ Real.log n := by
      have h1 : Real.exp 6000 ≤ (n : ℝ) := by
        have : Nat.ceil (Real.exp 6000) ≤ n := by omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast this)
      calc (6000 : ℝ) = Real.log (Real.exp 6000) := (Real.log_exp 6000).symm
        _ ≤ Real.log n := Real.log_le_log (Real.exp_pos _) h1
    have hlog_pos : 0 < Real.log n := by linarith
    set a : ℕ := Nat.ceil ((n : ℝ) / (2 * Real.log n))
    set m : ℕ := 2 * a
    have ha_pos : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have hceil : (n : ℝ) / (2 * Real.log n) ≤ (a : ℝ) := Nat.le_ceil _
      rw [h0, Nat.cast_zero] at hceil
      have : (0 : ℝ) < (n : ℝ) / (2 * Real.log n) := by positivity
      linarith)
    have hm_lo : (n : ℝ) / Real.log n ≤ (m : ℝ) := by
      have h1 : (n : ℝ) / (2 * Real.log n) ≤ (a : ℝ) := Nat.le_ceil _
      have hm_cast : (m : ℝ) = 2 * (a : ℝ) := by simp [m]
      have h2 : (n : ℝ) / Real.log n = 2 * ((n : ℝ) / (2 * Real.log n)) := by ring
      linarith
    have hn_ge_log : 4 * Real.log n ≤ (n : ℝ) := by
      have hlt := Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) / 8 by positivity)
      have hdiv : Real.log ((n : ℝ) / 8) = Real.log n - Real.log 8 :=
        Real.log_div hn_pos.ne' (by norm_num)
      have h8 : Real.log 8 < 4 := by
        have h2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
        have : Real.log 8 = 3 * Real.log 2 := by
          rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; ring
        linarith
      have hn_ge24 : (24 : ℝ) ≤ (n : ℝ) := by
        have := Real.log_le_sub_one_of_pos hn_pos; linarith
      linarith
    have hm_hi : (m : ℝ) ≤ 2 * (n : ℝ) / Real.log n := by
      have h1 : (a : ℝ) < (n : ℝ) / (2 * Real.log n) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (2 : ℝ) ≤ (n : ℝ) / Real.log n := by rw [le_div_iff₀ hlog_pos]; linarith
      have hm_cast : (m : ℝ) = 2 * (a : ℝ) := by simp [m]
      have h3 : 2 * ((n : ℝ) / (2 * Real.log n)) = (n : ℝ) / Real.log n := by ring
      have h4 : 2 * (n : ℝ) / Real.log n = 2 * ((n : ℝ) / Real.log n) := by ring
      linarith
    have hm_le_n : m ≤ n := by
      have : (m : ℝ) ≤ (n : ℝ) := by
        calc (m : ℝ) ≤ 2 * (n : ℝ) / Real.log n := hm_hi
          _ ≤ (n : ℝ) := by rw [div_le_iff₀ hlog_pos]; nlinarith
      exact_mod_cast this
    let A : (t : ℕ) → Finset (Finset (Fin t)) := fun t =>
      if h : Even t then Classical.choose (minBalChainSize_spec h) else ∅
    have hA_bal : ∀ t ≤ m, Even t → IsBalancedChain 1 (A t) := fun t _ ht => by
      simp only [A, ht, ↓reduceDIte]; exact (Classical.choose_spec (minBalChainSize_spec ht)).1
    have hA_card : ∀ t ≤ m, Even t → (A t).card ≤ maxBalChainSize m := fun t ht he => by
      simp only [A, he, ↓reduceDIte]
      rw [(Classical.choose_spec (minBalChainSize_spec he)).2]
      exact minBalChainSize_le_maxBalChainSize ht he
    let B := gluedSetSystem n m A
    have hB_card : B.card ≤ (m + 1) * (n + 1) * maxBalChainSize m :=
      card_gluedSetSystem_le n m A (maxBalChainSize m) hA_card
    have hk_pos : 1 ≤ k := by omega
    have h17 := hlem17 k a hk_pos ha_pos
    have hprob_eq : balancedProb (Fin (2 * k)) (fun f => longestExcursion f ≤ 2 * a) =
        balancedProb (Fin n) (fun f => longestExcursion f ≤ m) := by
      subst hn_eq; rfl
    have havg : c * Real.exp (-β * (k : ℝ) / (a : ℝ)) ≤
        balancedProb (Fin n) (fun f => HasBalancedChainReal B f 1) := by
      calc c * Real.exp (-β * (k : ℝ) / (a : ℝ))
          ≤ balancedProb (Fin (2 * k)) (fun f => longestExcursion f ≤ 2 * a) := h17
        _ = balancedProb (Fin n) (fun f => longestExcursion f ≤ m) := hprob_eq
        _ ≤ balancedProb (Fin n) (fun f => HasBalancedChainReal B f 1) := by
            refine balancedProb_mono fun f hf hle => ?_
            rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, hasBalancedChainReal_natCast_iff]
            exact lemma19_gluing hA_bal hf hle
    have hka : (k : ℝ) / (a : ℝ) ≤ Real.log n := by
      have hm_cast : (m : ℝ) = 2 * (a : ℝ) := by simp [m]
      have hn_cast : (n : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hn_eq
      rw [div_le_iff₀ (by positivity)]
      have h1 := (div_le_iff₀ hlog_pos).mp hm_lo
      nlinarith
    have hδ_le : c * (n : ℝ) ^ (-β) ≤ c * Real.exp (-β * (k : ℝ) / (a : ℝ)) := by
      rw [Real.rpow_def_of_pos hn_pos]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc.le
      have : -β * (k : ℝ) / (a : ℝ) = -(β * ((k : ℝ) / (a : ℝ))) := by ring
      rw [this]; nlinarith
    have havg' : IsAvgBalancedChain (c * (n : ℝ) ^ (-β)) ((1 : ℕ) : ℝ) B := by
      change c * (n : ℝ) ^ (-β) ≤
        balancedProb (Fin n) (fun f => HasBalancedChainReal B f ((1 : ℕ) : ℝ))
      simpa using hδ_le.trans havg
    have hδ_pos : 0 < c * (n : ℝ) ^ (-β) := mul_pos hc (Real.rpow_pos_of_pos hn_pos _)
    have heven_fin : Even (Fintype.card (Fin n)) := by rw [Fintype.card_fin]; exact ⟨k, hk_eq⟩
    obtain ⟨𝒴, h𝒴_bal, h𝒴_card⟩ :=
      lemma14_worst_case_to_avg_case heven_fin hδ_pos havg'
    have hmin_le : (minBalChainSize n : ℝ) ≤ (𝒴.card : ℝ) := by
      exact_mod_cast minBalChainSize_le h𝒴_bal
    refine ⟨m, hm_le_n, ⟨a, by omega⟩, hm_lo, hm_hi, ?_⟩
    have hfactor : (1 + (n : ℝ) * Real.log 2) * ((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) /
        (c * (n : ℝ) ^ (-β)) ≤ (n : ℝ) ^ D := by
      have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
      have h1 : 1 + (n : ℝ) * Real.log 2 ≤ 2 * (n : ℝ) := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        nlinarith
      have h2 : ((m + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
        have : m + 1 ≤ 2 * n := by omega
        exact_mod_cast this
      have h3 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
        have : n + 1 ≤ 2 * n := by omega
        exact_mod_cast this
      have hc_le : 4 / c ≤ (n : ℝ) := by
        have : Nat.ceil (4 / c) ≤ n := by omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast this)
      have hnum : (1 + (n : ℝ) * Real.log 2) * ((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ≤
          8 * (n : ℝ) ^ 3 := by
        have : (1 + (n : ℝ) * Real.log 2) * ((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ≤
            (2 * (n : ℝ)) * (2 * (n : ℝ)) * (2 * (n : ℝ)) := by gcongr
        linarith
      have h8c : 8 / c ≤ (n : ℝ) ^ 2 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
        have h4c : 4 ≤ c * (n : ℝ) := by linarith [(div_le_iff₀ hc).mp hc_le]
        rw [div_le_iff₀ hc]; nlinarith
      have hpow_eq : (n : ℝ) ^ D = (n : ℝ) ^ β * (n : ℝ) ^ (6 : ℕ) := by
        simp only [D]
        rw [Real.rpow_add hn_pos]
        norm_cast
      rw [div_le_iff₀ hδ_pos]
      have hRHS : (n : ℝ) ^ D * (c * (n : ℝ) ^ (-β)) = c * (n : ℝ) ^ 6 := by
        rw [hpow_eq]
        have : (n : ℝ) ^ β * (n : ℝ) ^ (-β) = 1 := by
          rw [← Real.rpow_add hn_pos]; simp
        calc (n : ℝ) ^ β * (n : ℝ) ^ 6 * (c * (n : ℝ) ^ (-β))
            = c * ((n : ℝ) ^ β * (n : ℝ) ^ (-β)) * (n : ℝ) ^ 6 := by ring
          _ = c * (n : ℝ) ^ 6 := by rw [this, mul_one]
      rw [hRHS]
      have h8 : 8 ≤ c * (n : ℝ) ^ 2 := by linarith [(div_le_iff₀ hc).mp h8c]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      calc (1 + (n : ℝ) * Real.log 2) * ((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)
          ≤ 8 * (n : ℝ) ^ 3 := hnum
        _ ≤ (c * (n : ℝ) ^ 2) * (n : ℝ) ^ 3 := mul_le_mul_of_nonneg_right h8 (by positivity)
        _ = c * (n : ℝ) ^ 5 := by ring
        _ ≤ c * (n : ℝ) ^ 6 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 (by omega)) hc.le
    calc (minBalChainSize n : ℝ)
        ≤ (𝒴.card : ℝ) := hmin_le
      _ ≤ (1 + (Fintype.card (Fin n) : ℝ) * Real.log 2) * (B.card : ℝ) / (c * (n : ℝ) ^ (-β)) :=
          h𝒴_card
      _ ≤ (1 + (n : ℝ) * Real.log 2) * (((m + 1) * (n + 1) * maxBalChainSize m : ℕ) : ℝ) /
            (c * (n : ℝ) ^ (-β)) := by
          rw [Fintype.card_fin]; gcongr
      _ = ((1 + (n : ℝ) * Real.log 2) * ((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) /
            (c * (n : ℝ) ^ (-β))) * (maxBalChainSize m : ℝ) := by push_cast; ring
      _ ≤ (n : ℝ) ^ D * (maxBalChainSize m : ℝ) :=
          mul_le_mul_of_nonneg_right hfactor (Nat.cast_nonneg _)
  let baseBound : ℝ := ((maxBalChainSize N₁ : ℝ) + 1) * (N₁ : ℝ)
  let C : ℝ := max (4 * D) (Real.log baseBound + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hC_ge_4D : 4 * D ≤ C := le_max_left _ _
  have hmain : ∀ n : ℕ, 16 ≤ n →
      (maxBalChainSize n : ℝ) ≤ (n : ℝ) ^ (C * Real.log n / Real.log (Real.log n)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn16
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hlogn_gt : (1 : ℝ) < Real.log n := by
        have h1 : Real.exp 1 < (16 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h2 : Real.exp 1 < (n : ℝ) := lt_of_lt_of_le h1 (by exact_mod_cast hn16)
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ < Real.log n := Real.log_lt_log (Real.exp_pos 1) h2
      have hll_pos : 0 < Real.log (Real.log n) := Real.log_pos hlogn_gt
      by_cases hbase : n ≤ N₁
      · have hM_le : (maxBalChainSize n : ℝ) ≤ baseBound := by
          have h1 : (maxBalChainSize n : ℝ) ≤ (maxBalChainSize N₁ : ℝ) := by
            exact_mod_cast maxBalChainSize_mono hbase
          have h2 : (1 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ N₁)
          simp only [baseBound]; nlinarith
        have hll_le : Real.log (Real.log n) ≤ Real.log n := by
          linarith [Real.log_le_sub_one_of_pos (show 0 < Real.log n by linarith)]
        have hratio1 : (1 : ℝ) ≤ Real.log n / Real.log (Real.log n) :=
          (one_le_div hll_pos).mpr hll_le
        have hexp_ge : C ≤ Real.log n * (C * Real.log n / Real.log (Real.log n)) := by
          have : C ≤ C * (Real.log n / Real.log (Real.log n)) := by nlinarith
          have : C * (Real.log n / Real.log (Real.log n)) ≤
              Real.log n * (C * Real.log n / Real.log (Real.log n)) := by
            have h1 : C * (Real.log n / Real.log (Real.log n)) =
                C * Real.log n / Real.log (Real.log n) := by ring
            rw [h1]; nlinarith [div_nonneg (mul_nonneg hC_pos.le (by linarith)) hll_pos.le]
          linarith
        have hbase_pos : 0 < baseBound := by
          have : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (by omega : 0 < N₁)
          simp only [baseBound]; positivity
        calc (maxBalChainSize n : ℝ)
            ≤ baseBound := hM_le
          _ = Real.exp (Real.log baseBound) := (Real.exp_log hbase_pos).symm
          _ ≤ Real.exp C :=
            Real.exp_le_exp.mpr (by linarith [le_max_right (4 * D) (Real.log baseBound + 1)])
          _ ≤ Real.exp (Real.log n * (C * Real.log n / Real.log (Real.log n))) :=
              Real.exp_le_exp.mpr hexp_ge
          _ = (n : ℝ) ^ (C * Real.log n / Real.log (Real.log n)) :=
              (Real.rpow_def_of_pos hn_pos _).symm
      · push Not at hbase
        have hbound_each : ∀ t ∈ (Finset.range (n + 1)).filter Even,
            (minBalChainSize t : ℝ) ≤ (n : ℝ) ^ (C * Real.log n / Real.log (Real.log n)) := by
          intro t ht
          rw [Finset.mem_filter, Finset.mem_range] at ht
          by_cases htl : t < n
          · have ht_le : (minBalChainSize t : ℝ) ≤ (maxBalChainSize (n - 1) : ℝ) := by
              exact_mod_cast minBalChainSize_le_maxBalChainSize (by omega) ht.2
            exact ht_le.trans ((ih (n - 1) (by omega) (by omega)).trans
              (rpow_log_sq_div_log_log_mono hC_pos (by omega) (by omega)))
          · have htn : t = n := by omega
            subst htn
            obtain ⟨m, hm_le, hm_even, hm_lo, hm_hi, hrec⟩ := hstep t (by omega) ht.2
            set u := Real.log t
            set v := Real.log m
            have hu_ge : (6000 : ℝ) ≤ u := by
              have h1 : Real.exp 6000 ≤ (t : ℝ) := by
                have : Nat.ceil (Real.exp 6000) ≤ t := by omega
                exact (Nat.le_ceil _).trans (by exact_mod_cast this)
              calc (6000 : ℝ) = Real.log (Real.exp 6000) := (Real.log_exp 6000).symm
                _ ≤ u := Real.log_le_log (Real.exp_pos _) h1
            have hm_ge16 : 16 ≤ m := by
              have h1 : (16 : ℝ) ≤ (t : ℝ) / u := by
                rw [le_div_iff₀ (by linarith)]
                have hlt := Real.log_le_sub_one_of_pos (show 0 < (t : ℝ) / 32 by positivity)
                have hdiv : Real.log ((t : ℝ) / 32) = u - Real.log 32 :=
                  Real.log_div (by positivity) (by norm_num)
                have h32 : Real.log 32 < 5 := by
                  have h2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
                  have : Real.log 32 = 5 * Real.log 2 := by
                    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; ring
                  linarith
                linarith
              exact_mod_cast (h1.trans hm_lo)
            have hm_lt : m < t := by
              have : (m : ℝ) < (t : ℝ) := by
                calc (m : ℝ) ≤ 2 * (t : ℝ) / u := hm_hi
                  _ < (t : ℝ) := by rw [div_lt_iff₀ (by linarith)]; nlinarith
              exact_mod_cast this
            have ihm := ih m hm_lt hm_ge16
            have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
            have hv_lo : u - Real.log u ≤ v := by
              have := Real.log_le_log (by positivity) hm_lo
              rwa [Real.log_div (by positivity) (by linarith)] at this
            have hv_hi : v ≤ u - Real.log u + Real.log 2 := by
              have := Real.log_le_log hm_pos hm_hi
              rw [Real.log_div (by positivity) (by linarith),
                Real.log_mul (by norm_num) (by positivity)] at this
              linarith
            have hexp_step := theorem18_exp_step hD_pos hC_ge_4D hu_ge hv_lo hv_hi
            calc (minBalChainSize t : ℝ)
                ≤ (t : ℝ) ^ D * (maxBalChainSize m : ℝ) := hrec
              _ ≤ (t : ℝ) ^ D * (m : ℝ) ^ (C * v / Real.log v) :=
                  mul_le_mul_of_nonneg_left ihm (Real.rpow_nonneg (Nat.cast_nonneg _) _)
              _ = Real.exp (D * u) * Real.exp (v * (C * v / Real.log v)) := by
                  rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos hm_pos,
                    mul_comm u D]
              _ = Real.exp (D * u + v * (C * v / Real.log v)) := (Real.exp_add _ _).symm
              _ ≤ Real.exp (u * (C * u / Real.log u)) := Real.exp_le_exp.mpr hexp_step
              _ = (t : ℝ) ^ (C * u / Real.log u) := (Real.rpow_def_of_pos (by positivity) _).symm
        have hne : ((Finset.range (n + 1)).filter Even).Nonempty :=
          ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), ⟨0, rfl⟩⟩⟩
        obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := Finset.exists_mem_eq_sup _ hne minBalChainSize
        unfold maxBalChainSize
        rw [ht₀_eq]
        exact hbound_each t₀ ht₀_mem
  refine ⟨C, 16, hC_pos, fun n hn heven => ?_⟩
  obtain ⟨𝒳, h𝒳_bal, h𝒳_card⟩ := minBalChainSize_spec heven
  refine ⟨𝒳, h𝒳_bal, ?_⟩
  rw [h𝒳_card]
  exact (show (minBalChainSize n : ℝ) ≤ (maxBalChainSize n : ℝ) by
    exact_mod_cast minBalChainSize_le_maxBalChainSize le_rfl heven).trans (hmain n hn)

end Theorem18

end Papers.lipics_ccc_2026_22
