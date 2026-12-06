module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Gábriel, Máté Jánosik, Dávid
   Melján, Benedek Nádor, "The extensible no-$(k(n)+1)$-in-line problem", arXiv:2606.02843v1,
   https://arxiv.org/abs/2606.02843v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02843.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reduction from No-Three-in-Line to Sublinear Limiters

This module formalizes the reduction from Erde's extensible no-three-in-line problem ($k = 2$) to
general sublinear limiter functions $k(n)$ under standard Lean axioms:

1. Structural properties motivating the sublinear limiter axioms: bounded monotone $\mathbb{N}$-
   valued sequences stabilize eventually, deleting a bounded initial square $[1, n_0]^2$ preserves
   `pointSetDensity` whenever $k(n) \cdot n \to \infty$, and $\liminf_{n \to \infty}
   (\sum_{i=1}^n 2 k(i)) / (n k(n))$ bounds `pointSetDensity` from above.
2. The universal lower-bound construction shifting and truncating copies of a general-position set
   $L \subseteq \mathbb{Z}^2$ of density $H > 0$ (relative to $2n$) to produce an extensible
   no-$(k(n)+1)$-in-line set $S$ of density at least $H^2 / 4$ for every sublinear limiter $k$
   (and parameterized by any sharper `sublin5` lower bound $\rho(\lambda)$).

## Main declarations

- `Papers.arxiv_2606_02843.exists_eventually_const_of_monotone_bddAbove`,
  `Papers.arxiv_2606_02843.pointSetDensity_diff_gridSquareSet`,
  `Papers.arxiv_2606_02843.pointSetDensity_le_liminf_sum_two_mul`: foundational properties of
  bounded limiters, finite deletions, and shell-sum upper bounds.
- `Papers.arxiv_2606_02843.exists_noKPlusOneInLine_of_noThreeInLine_of_liminf_ge`: parameterized
  universal lower bound for shifted general-position constructions.
- `Papers.arxiv_2606_02843.exists_noKPlusOneInLine_of_noThreeInLine_of_le`,
  `Papers.arxiv_2606_02843.exists_noKPlusOneInLine_of_noThreeInLine`: universal lower bound
  $H^2 / 4$ for every sublinear limiter $k$.

## Source correspondence

- `toarxiv.tex` (`arXiv:2606.02843v1`):
  - Remark 4.2 (lines 1104–1117): `exists_eventually_const_of_monotone_bddAbove`,
    `pointSetDensity_diff_gridSquareSet`, `pointSetDensity_le_liminf_sum_two_mul`.
  - Theorem 4.3 (lines 1121–1270):
    `exists_noKPlusOneInLine_of_noThreeInLine_of_le`,
    `exists_noKPlusOneInLine_of_noThreeInLine`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2606_02843

open Filter Finset Set
open scoped Asymptotics Topology

/-! ### Bounded Monotone Sequences, Finite Deletions, and Shell-Sum Bounds -/

private lemma exists_const_of_monotone_slack :
    ∀ (d : ℕ) {k : ℕ → ℕ}, Monotone k → ∀ (N₀ : ℕ),
      (∀ n : ℕ, k n ≤ k N₀ + d) → ∃ N c : ℕ, ∀ n : ℕ, N ≤ n → k n = c
  | 0, k, hmono, N₀, hbound => by
      refine ⟨N₀, k N₀, fun n hn ↦ ?_⟩
      have h1 : k N₀ ≤ k n := hmono hn
      have h2 : k n ≤ k N₀ := by simpa using hbound n
      omega
  | d + 1, k, hmono, N₀, hbound => by
      by_cases hall : ∀ n : ℕ, N₀ ≤ n → k n = k N₀
      · exact ⟨N₀, k N₀, hall⟩
      · push Not at hall
        obtain ⟨N₁, hN₁, hne⟩ := hall
        have hlt : k N₀ < k N₁ := lt_of_le_of_ne (hmono hN₁) (Ne.symm hne)
        exact exists_const_of_monotone_slack d hmono N₁ fun n ↦ by
          have := hbound n
          omega

/-- Every monotone $\mathbb{N}$-valued sequence bounded above is eventually constant. -/
theorem exists_eventually_const_of_monotone_bddAbove {k : ℕ → ℕ}
    (hmono : Monotone k) (hbdd : BddAbove (Set.range k)) :
    ∃ N c : ℕ, ∀ n : ℕ, N ≤ n → k n = c := by
  obtain ⟨B, hB⟩ := hbdd
  have hk0 : k 0 ≤ B := hB ⟨0, rfl⟩
  refine exists_const_of_monotone_slack (B - k 0) hmono 0 fun n ↦ ?_
  have hkn : k n ≤ B := hB ⟨n, rfl⟩
  omega

/-- Deleting all points inside a fixed bounded subgrid $[1, n_0]^2$ leaves `pointSetDensity`
unchanged whenever $k(n) > 0$ eventually and $k(n) \cdot n \to \infty$. -/
theorem pointSetDensity_diff_gridSquareSet {S : Set (ℤ × ℤ)} {k : ℕ → ℝ} (n₀ : ℕ)
    (hk_pos : ∀ᶠ n : ℕ in Filter.atTop, 0 < k n)
    (hk_top : Filter.Tendsto (fun n : ℕ ↦ k n * (n : ℝ)) Filter.atTop Filter.atTop) :
    pointSetDensity (S \ gridSquareSet n₀) k = pointSetDensity S k := by
  apply le_antisymm
  · rw [pointSetDensity_def, pointSetDensity_def]
    refine Filter.liminf_le_liminf ?_
    filter_upwards [hk_pos, Filter.eventually_ge_atTop 1] with n hkn _hn1
    rw [EReal.coe_le_coe_iff]
    have hden : 0 ≤ k n * (n : ℝ) := mul_nonneg hkn.le (Nat.cast_nonneg n)
    have hsub : gridCount (S \ gridSquareSet n₀) n ≤ gridCount S n :=
      gridCount_mono_set Set.sdiff_subset n
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hsub) hden
  · rw [pointSetDensity_def, pointSetDensity_def, le_liminf_iff]
    intro y hy
    induction y with
    | bot => exact Filter.Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
    | top => exact absurd hy (not_lt_of_ge le_top)
    | coe c =>
      obtain ⟨z, hyz, hzt⟩ := exists_between hy
      induction z with
      | bot => exact absurd hyz (not_lt_of_ge bot_le)
      | top => exact absurd hzt (not_lt_of_ge le_top)
      | coe c₁ =>
        have hc_lt : c < c₁ := EReal.coe_lt_coe_iff.mp hyz
        have hsmall := hk_top.eventually_gt_atTop (((n₀ ^ 2 : ℕ) : ℝ) / ((c₁ - c) / 2))
        filter_upwards [eventually_lt_of_lt_liminf hzt, hk_pos, Filter.eventually_ge_atTop 1,
          hsmall] with n hgt hkn _hn1 hbig
        rw [EReal.coe_lt_coe_iff] at hgt ⊢
        have hunion : S ∩ gridSquareSet n ⊆
            ((S \ gridSquareSet n₀) ∩ gridSquareSet n) ∪ gridSquareSet n₀ :=
          fun p ⟨hpS, hpn⟩ ↦ by_cases (fun hp0 : p ∈ gridSquareSet n₀ ↦ Or.inr hp0)
            (fun hp0 ↦ Or.inl ⟨⟨hpS, hp0⟩, hpn⟩)
        have hfin : (((S \ gridSquareSet n₀) ∩ gridSquareSet n) ∪ gridSquareSet n₀).Finite :=
          ((finite_gridSquareSet n).subset Set.inter_subset_right).union (finite_gridSquareSet n₀)
        have hcard0 : Set.ncard (gridSquareSet n₀) = n₀ ^ 2 := by
          rw [gridSquareSet_def, Set.ncard_coe_finset, card_gridSquare]
        have hncard : gridCount S n ≤ gridCount (S \ gridSquareSet n₀) n + n₀ ^ 2 := by
          rw [gridCount_def, gridCount_def]
          exact (Set.ncard_le_ncard hunion hfin).trans ((Set.ncard_union_le _ _).trans (by omega))
        have hden_pos : 0 < k n * (n : ℝ) := mul_pos hkn (by positivity)
        have herr : ((n₀ ^ 2 : ℕ) : ℝ) / (k n * (n : ℝ)) < (c₁ - c) / 2 := by
          rw [div_lt_iff₀ hden_pos]
          have := (div_lt_iff₀' (by linarith : 0 < (c₁ - c) / 2)).mp hbig
          linarith
        have hsplit :
            (gridCount S n : ℝ) ≤
              (gridCount (S \ gridSquareSet n₀) n : ℝ) + ((n₀ ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast hncard
        linarith [(div_le_div_of_nonneg_right hsplit hden_pos.le).trans_eq (add_div _ _ _)]

/-- Decomposing $[1, n]^2$ into the L-shaped shells $[1, i]^2 \setminus [1, i - 1]^2$ bounds
`pointSetDensity S k` above by $\liminf_{n \to \infty} (\sum_{i=1}^n 2 k(i)) / (n k(n))$. -/
theorem pointSetDensity_le_liminf_sum_two_mul {S : Set (ℤ × ℤ)} {k : ℕ → ℝ}
    (hS : IsNoKPlusOneInLine S k) (hk_pos : ∀ᶠ n : ℕ in Filter.atTop, 0 < k n) :
    pointSetDensity S k ≤
      Filter.liminf
        (fun n : ℕ ↦ ((((∑ i ∈ Finset.Icc 1 n, 2 * k i) / ((n : ℝ) * k n)) : ℝ) : EReal))
        Filter.atTop := by
  have hshell : ∀ n : ℕ, (gridCount S n : ℝ) ≤ ∑ i ∈ Finset.Icc 1 n, 2 * k i := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      classical
      let prev := (gridSquare m).filter (· ∈ S)
      let colTop := (gridSquare (m + 1)).filter fun p ↦
        p ∈ S ∧ toRealPlane p ∈ verticalLine ((m + 1 : ℕ) : ℝ)
      let rowTop := (gridSquare (m + 1)).filter fun p ↦
        p ∈ S ∧ toRealPlane p ∈ slopeInterceptLine 0 ((m + 1 : ℕ) : ℝ)
      have hsub : (gridSquare (m + 1)).filter (· ∈ S) ⊆ (prev ∪ colTop) ∪ rowTop := by
        intro p hp
        simp only [Finset.mem_filter, mem_gridSquare] at hp
        rcases hp with ⟨⟨hx1, hx2, hy1, hy2⟩, hpS⟩
        simp only [prev, colTop, rowTop, Finset.mem_union, Finset.mem_filter, mem_gridSquare,
          mem_verticalLine, mem_slopeInterceptLine, toRealPlane_fst, toRealPlane_snd, zero_mul,
          zero_add]
        by_cases hxm : p.1 ≤ (m : ℤ)
        · by_cases hym : p.2 ≤ (m : ℤ)
          · exact Or.inl (Or.inl ⟨⟨hx1, hxm, hy1, hym⟩, hpS⟩)
          · exact Or.inr ⟨⟨hx1, hx2, hy1, hy2⟩, hpS, by exact_mod_cast (by omega : p.2 = m + 1)⟩
        · exact Or.inl (Or.inr ⟨⟨hx1, hx2, hy1, hy2⟩, hpS,
            by exact_mod_cast (by omega : p.1 = m + 1)⟩)
      have hcard_nat : gridCount S (m + 1) ≤ prev.card + colTop.card + rowTop.card := by
        rw [gridCount_eq_card_filter]
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have hprev : (prev.card : ℝ) = (gridCount S m : ℝ) := by
        dsimp [prev]; rw [← gridCount_eq_card_filter]
      have hcol : (colTop.card : ℝ) ≤ k (m + 1) := by
        dsimp [colTop]; rw [← lineGridCount_eq_card_filter]
        exact (isNoKPlusOneInLine_iff.mp hS) (m + 1) (by omega) _ (isPlaneLine_verticalLine _)
      have hrow : (rowTop.card : ℝ) ≤ k (m + 1) := by
        dsimp [rowTop]; rw [← lineGridCount_eq_card_filter]
        exact (isNoKPlusOneInLine_iff.mp hS) (m + 1) (by omega) _
          (isPlaneLine_slopeInterceptLine _ _)
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      have hcard_real : (gridCount S (m + 1) : ℝ) ≤ prev.card + colTop.card + rowTop.card := by
        exact_mod_cast hcard_nat
      linarith
  rw [pointSetDensity_def]
  refine Filter.liminf_le_liminf ?_
  filter_upwards [hk_pos, Filter.eventually_ge_atTop 1] with n hkn _hn1
  rw [EReal.coe_le_coe_iff, mul_comm (k n) (n : ℝ)]
  exact div_le_div_of_nonneg_right (hshell n) (mul_nonneg (Nat.cast_nonneg n) hkn.le)

/-! ### Shifted General-Position Copies and Universal Lower Bound -/

private noncomputable def halfFloorLimiter (k : ℕ → ℝ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else ⌊k n / 2⌋₊

private lemma monotone_halfFloorLimiter {k : ℕ → ℝ}
    (hmono : MonotoneOnPosNat k) : Monotone (halfFloorLimiter k) := by
  intro a b hab
  by_cases ha : a = 0
  · subst ha
    simp [halfFloorLimiter]
  · have ha1 : 1 ≤ a := by omega
    have hb0 : b ≠ 0 := by omega
    simp only [halfFloorLimiter, ha, hb0, ↓reduceIte]
    exact Nat.floor_mono
      (div_le_div_of_nonneg_right ((monotoneOnPosNat_iff.mp hmono) ha1 hab) (by norm_num))

private noncomputable def shiftedPiece (L' : Set (ℤ × ℤ)) (K : ℕ → ℕ) (i j : ℕ) :
    Set (ℤ × ℤ) :=
  ((· + ((0 : ℤ), ((j + K (i - 1) : ℕ) : ℤ))) '' L') \ gridSquareSet (i - 1)

private noncomputable def sublinearShiftedSet (L : Set (ℤ × ℤ)) (k : ℕ → ℝ) : Set (ℤ × ℤ) :=
  let L' : Set (ℤ × ℤ) := L ∩ {p : ℤ × ℤ | 1 ≤ p.1 ∧ 1 ≤ p.2}
  let K : ℕ → ℕ := halfFloorLimiter k
  ⋃ i ∈ Set.Ici (1 : ℕ), ⋃ j < K i - K (i - 1), shiftedPiece L' K i j

private lemma sum_diff_halfFloorLimiter {K : ℕ → ℕ} (hK0 : K 0 = 0) (hmono : Monotone K)
    (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, (K i - K (i - 1)) = K n := by
  induction n with
  | zero => simp [hK0]
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have hm : m + 1 - 1 = m := by omega
    rw [hm, ih]
    exact Nat.add_sub_of_le (hmono (Nat.le_succ m))

private lemma shift_index_inj {K : ℕ → ℕ} (hmono : Monotone K)
    {i₁ j₁ i₂ j₂ : ℕ} (hi₁ : 1 ≤ i₁) (hj₁ : j₁ < K i₁ - K (i₁ - 1))
    (hi₂ : 1 ≤ i₂) (hj₂ : j₂ < K i₂ - K (i₂ - 1))
    (heq : j₁ + K (i₁ - 1) = j₂ + K (i₂ - 1)) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hno_lt : ∀ {a b ja jb : ℕ}, 1 ≤ a → ja < K a - K (a - 1) → a < b →
      ja + K (a - 1) < jb + K (b - 1) := by
    intro a b ja jb ha hja hab
    have hle1 : K (a - 1) ≤ K a := hmono (by omega)
    have hlt1 : ja + K (a - 1) < K a := by omega
    have hle2 : K a ≤ K (b - 1) := hmono (by omega)
    omega
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · exact absurd heq (hno_lt hi₁ hj₁ hlt).ne
  · exact ⟨rfl, by omega⟩
  · exact absurd heq.symm (hno_lt hi₂ hj₂ hgt).ne

private lemma isNoKPlusOneInLine_sublinearShiftedSet {L : Set (ℤ × ℤ)} (hL : NoThreeInLine L)
    {k : ℕ → ℝ} (hk_nonneg : ∀ ⦃n : ℕ⦄, 1 ≤ n → 0 ≤ k n) (hmono : MonotoneOnPosNat k) :
    IsNoKPlusOneInLine (sublinearShiftedSet L k) k := by
  classical
  let L' : Set (ℤ × ℤ) := L ∩ {p : ℤ × ℤ | 1 ≤ p.1 ∧ 1 ≤ p.2}
  let K : ℕ → ℕ := halfFloorLimiter k
  have hL' : NoThreeInLine L' := hL.mono Set.inter_subset_left
  have hK_mono : Monotone K := monotone_halfFloorLimiter hmono
  rw [isNoKPlusOneInLine_iff]
  intro n hn1 ℓ hℓ
  let pieceFn (i j : ℕ) : Finset (ℤ × ℤ) :=
    (gridSquare n).filter fun p ↦ p ∈ shiftedPiece L' K i j ∧ toRealPlane p ∈ ℓ
  have hsub :
      (gridSquare n).filter (fun p ↦ p ∈ sublinearShiftedSet L k ∧ toRealPlane p ∈ ℓ) ⊆
        (Finset.Icc 1 n).biUnion fun i ↦ (Finset.range (K i - K (i - 1))).biUnion (pieceFn i) := by
    intro p hp
    simp only [Finset.mem_filter, sublinearShiftedSet, Set.mem_iUnion, Set.mem_Ici] at hp
    rcases hp with ⟨hpsq, ⟨i, hi1, j, hj, hppiece⟩, hpℓ⟩
    have hin : i ≤ n := by
      by_contra hgt
      exact hppiece.2
        (gridSquareSet_mono (by omega) (mem_gridSquareSet.mpr (mem_gridSquare.mp hpsq)))
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi1, hin⟩, Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_range.mpr hj, Finset.mem_filter.mpr ⟨hpsq, hppiece, hpℓ⟩⟩⟩
  have hpiece_le : ∀ i j : ℕ, (pieceFn i j).card ≤ 2 := fun i j ↦ by
    dsimp [pieceFn]; rw [← lineGridCount_eq_card_filter, lineGridCount_def]
    exact (hL'.translate _).ncard_le_two_of_planeLine (fun _ hp ↦ hp.1.1.1) hℓ (fun _ hp ↦ hp.2)
  have hcard_nat : lineGridCount (sublinearShiftedSet L k) ℓ n ≤ 2 * K n := by
    rw [lineGridCount_eq_card_filter]
    calc
      ((gridSquare n).filter (fun p ↦ p ∈ sublinearShiftedSet L k ∧ toRealPlane p ∈ ℓ)).card
        ≤ ((Finset.Icc 1 n).biUnion fun i ↦
            (Finset.range (K i - K (i - 1))).biUnion (pieceFn i)).card := Finset.card_le_card hsub
      _ ≤ ∑ i ∈ Finset.Icc 1 n,
            ((Finset.range (K i - K (i - 1))).biUnion (pieceFn i)).card := Finset.card_biUnion_le
      _ ≤ ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range (K i - K (i - 1)), (pieceFn i j).card :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
      _ ≤ ∑ i ∈ Finset.Icc 1 n, ∑ _j ∈ Finset.range (K i - K (i - 1)), 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpiece_le i j
      _ = 2 * ∑ i ∈ Finset.Icc 1 n, (K i - K (i - 1)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [Finset.sum_const, mul_comm]
      _ = 2 * K n := by rw [sum_diff_halfFloorLimiter rfl hK_mono]
  have hKn_eq : K n = ⌊k n / 2⌋₊ := by
    have hn0 : n ≠ 0 := by omega
    simp [K, halfFloorLimiter, hn0]
  calc
    (lineGridCount (sublinearShiftedSet L k) ℓ n : ℝ) ≤ ((2 * K n : ℕ) : ℝ) := by
      exact_mod_cast hcard_nat
    _ = 2 * (⌊k n / 2⌋₊ : ℝ) := by rw [hKn_eq]; push_cast; rfl
    _ ≤ 2 * (k n / 2) :=
      mul_le_mul_of_nonneg_left (Nat.floor_le (div_nonneg (hk_nonneg hn1) (by norm_num)))
        (by norm_num)
    _ = k n := by ring

private lemma sum_Icc_sub_eq {f : ℕ → ℝ} (hf0 : f 0 = 0) (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, (f i - f (i - 1)) = f m := by
  induction m with
  | zero => simp [hf0]
  | succ t ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ t + 1), show t + 1 - 1 = t by omega, ih]
    ring

private lemma sum_Icc_sub_mul_eq {f g : ℕ → ℝ} (hf0 : f 0 = 0) (n : ℕ) :
    (∑ i ∈ Finset.Icc 1 n, (f i - f (i - 1)) * (g n - g (i - 1))) =
      ∑ i ∈ Finset.Icc 1 n, f i * (g i - g (i - 1)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), show m + 1 - 1 = m by omega]
    have hsplit :
        (∑ i ∈ Finset.Icc 1 m, (f i - f (i - 1)) * (g (m + 1) - g (i - 1))) =
          (∑ i ∈ Finset.Icc 1 m, (f i - f (i - 1)) * (g m - g (i - 1))) +
            (g (m + 1) - g m) * ∑ i ∈ Finset.Icc 1 m, (f i - f (i - 1)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit, ih, sum_Icc_sub_eq hf0 m]
    ring

private lemma gridCount_sublinearShiftedSet_step {L : Set (ℤ × ℤ)} (hL : NoThreeInLine L)
    {k : ℕ → ℝ} (hmono : MonotoneOnPosNat k) (n : ℕ) :
    let L' : Set (ℤ × ℤ) := L ∩ {p : ℤ × ℤ | 1 ≤ p.1 ∧ 1 ≤ p.2}
    let K : ℕ → ℕ := halfFloorLimiter k
    (∑ i ∈ Finset.Icc 1 n,
      (((K i : ℝ) - (K (i - 1) : ℝ)) *
        ((gridCount L' n : ℝ) - (gridCount L' (i - 1) : ℝ)))) ≤
      2 * (gridCount (sublinearShiftedSet L k) (n + K n) : ℝ) := by
  classical
  intro L' K
  have hL' : NoThreeInLine L' := hL.mono Set.inter_subset_left
  have hK_mono : Monotone K := monotone_halfFloorLimiter hmono
  let Idx : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 n).biUnion fun i ↦ (Finset.range (K i - K (i - 1))).image fun j ↦ (i, j)
  let A (u : ℕ × ℕ) := (gridSquare (n + K n)).filter (· ∈ shiftedPiece L' K u.1 u.2)
  let B := (gridSquare (n + K n)).filter (· ∈ sublinearShiftedSet L k)
  have hA_sub_B : ∀ u ∈ Idx, A u ⊆ B := fun u hu p hp ↦ by
    rcases Finset.mem_biUnion.mp hu with ⟨i, hi, hui⟩
    rcases Finset.mem_image.mp hui with ⟨j, hj, rfl⟩
    simp only [A, B, Finset.mem_filter, sublinearShiftedSet, Set.mem_iUnion, Set.mem_Ici] at hp ⊢
    exact ⟨hp.1, i, (Finset.mem_Icc.mp hi).1, j, Finset.mem_range.mp hj, hp.2⟩
  have hmult_le_two : ∀ z ∈ B, (Idx.filter fun u ↦ z ∈ A u).card ≤ 2 := fun z _ ↦ by
    let f_pt (u : ℕ × ℕ) : ℤ × ℤ := (z.1, z.2 - ((u.2 + K (u.1 - 1) : ℕ) : ℤ))
    let F := f_pt '' ((Idx.filter fun u ↦ z ∈ A u : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))
    have hF_sub : F ⊆ L' := by
      rintro _ ⟨u, hu, rfl⟩
      rcases ((Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_coe.mp hu)).2).2).1 with ⟨p, hpL', hpz⟩
      have hp_eq : p = f_pt u := by
        have hfst := congrArg Prod.fst hpz
        have hsnd := congrArg Prod.snd hpz
        simp only [Prod.fst_add, add_zero, Prod.snd_add] at hfst hsnd
        ext <;> dsimp [f_pt] <;> omega
      exact hp_eq ▸ hpL'
    have hF_card : Set.ncard F ≤ 2 := hL'.ncard_le_two_of_planeLine
      hF_sub (isPlaneLine_verticalLine (z.1 : ℝ)) (by rintro _ ⟨u, _, rfl⟩; simp [f_pt])
    have hinj :
        Set.InjOn f_pt ((Idx.filter fun u ↦ z ∈ A u : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro u₁ hu₁ u₂ hu₂ hfeq
      rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hu₁)).1 with
        ⟨i₁, hi₁, hm₁⟩
      rcases Finset.mem_image.mp hm₁ with ⟨j₁, hj₁, rfl⟩
      rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hu₂)).1 with
        ⟨i₂, hi₂, hm₂⟩
      rcases Finset.mem_image.mp hm₂ with ⟨j₂, hj₂, rfl⟩
      have hsnd := congrArg Prod.snd hfeq
      dsimp [f_pt] at hsnd
      obtain ⟨rfl, rfl⟩ := shift_index_inj hK_mono (Finset.mem_Icc.mp hi₁).1
        (Finset.mem_range.mp hj₁) (Finset.mem_Icc.mp hi₂).1 (Finset.mem_range.mp hj₂) (by omega)
      rfl
    have hncard_eq : Set.ncard F = (Idx.filter fun u ↦ z ∈ A u).card := by
      dsimp [F]; rw [hinj.ncard_image, Set.ncard_coe_finset]
    omega
  have hdouble_count : ∑ u ∈ Idx, (A u).card ≤ 2 * B.card := by
    have h1 : ∀ u ∈ Idx, (A u).card = ∑ z ∈ B, if z ∈ A u then (1 : ℕ) else 0 := fun u hu ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext z; simp only [Finset.mem_filter]
      exact ⟨fun hz ↦ ⟨hA_sub_B u hu hz, hz⟩, (·.2)⟩
    calc
      ∑ u ∈ Idx, (A u).card = ∑ u ∈ Idx, ∑ z ∈ B, if z ∈ A u then (1 : ℕ) else 0 :=
        Finset.sum_congr rfl h1
      _ = ∑ z ∈ B, (Idx.filter fun u ↦ z ∈ A u).card := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ _z ∈ B, 2 := Finset.sum_le_sum fun z hz ↦ hmult_le_two z hz
      _ = 2 * B.card := by simp [Finset.sum_const, mul_comm]
  have hpiece_lb : ∀ i ∈ Finset.Icc 1 n, ∀ j ∈ Finset.range (K i - K (i - 1)),
      gridCount L' n - gridCount L' (i - 1) ≤ (A (i, j)).card := by
    intro i hi j hj
    have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
    have hj_lt : j < K i - K (i - 1) := Finset.mem_range.mp hj
    let v : ℤ × ℤ := (0, ((j + K (i - 1) : ℕ) : ℤ))
    let T := ((gridSquare n).filter (· ∈ L')) \ ((gridSquare (i - 1)).filter (· ∈ L'))
    have hT_card : T.card = gridCount L' n - gridCount L' (i - 1) := by
      dsimp [T]
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ (gridSquare_mono (by omega))),
        gridCount_eq_card_filter, gridCount_eq_card_filter]
    have himg_sub : T.image (· + v) ⊆ A (i, j) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hpT, rfl⟩
      simp only [T, Finset.mem_sdiff, Finset.mem_filter, mem_gridSquare] at hpT
      rcases hpT with ⟨⟨⟨hx1, hxn, hy1, hyn⟩, hpL'⟩, hp_not⟩
      have hK_le : K i ≤ K n := hK_mono hin
      simp only [A, Finset.mem_filter, mem_gridSquare]
      refine ⟨by simp only [v, Prod.fst_add, add_zero, Prod.snd_add]; omega, ⟨p, hpL', rfl⟩, ?_⟩
      intro hsq
      rw [mem_gridSquareSet] at hsq
      simp only [v, Prod.fst_add, add_zero, Prod.snd_add] at hsq
      exact hp_not ⟨⟨hx1, hsq.2.1, hy1, by omega⟩, hpL'⟩
    have hcard_le : T.card ≤ (A (i, j)).card :=
      (Finset.card_image_of_injective T (add_left_injective v)).symm.trans_le
        (Finset.card_le_card himg_sub)
    omega
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 n : Set ℕ) fun i ↦
      (Finset.range (K i - K (i - 1))).image fun j ↦ (i, j) := by
    intro i₁ _ i₂ _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    rcases Finset.mem_image.mp hu₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hu₂ with ⟨_, _, h2⟩
    exact hne (congrArg Prod.fst h2).symm
  have hsum_idx :
      ∑ i ∈ Finset.Icc 1 n, (K i - K (i - 1)) * (gridCount L' n - gridCount L' (i - 1)) ≤
        ∑ u ∈ Idx, (A u).card := by
    dsimp [Idx]; rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).2]
    calc
      (K i - K (i - 1)) * (gridCount L' n - gridCount L' (i - 1))
        = ∑ _j ∈ Finset.range (K i - K (i - 1)), (gridCount L' n - gridCount L' (i - 1)) := by
          simp [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range (K i - K (i - 1)), (A (i, j)).card :=
          Finset.sum_le_sum fun j hj ↦ hpiece_lb i hi j hj
  have hB_eq : B.card = gridCount (sublinearShiftedSet L k) (n + K n) := by
    dsimp [B]; rw [← gridCount_eq_card_filter]
  have hreal_total :
      (((∑ i ∈ Finset.Icc 1 n,
          (K i - K (i - 1)) * (gridCount L' n - gridCount L' (i - 1)) : ℕ) : ℝ)) ≤
        2 * (gridCount (sublinearShiftedSet L k) (n + K n) : ℝ) := by
    exact_mod_cast (by omega :
      ∑ i ∈ Finset.Icc 1 n, (K i - K (i - 1)) * (gridCount L' n - gridCount L' (i - 1)) ≤
        2 * gridCount (sublinearShiftedSet L k) (n + K n))
  refine le_trans (le_of_eq ?_) hreal_total
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
  rw [Nat.cast_mul, Nat.cast_sub (hK_mono (by omega)), Nat.cast_sub (gridCount_mono L' (by omega))]

private lemma isPositiveQuadrant_sublinearShiftedSet (L : Set (ℤ × ℤ)) (k : ℕ → ℝ) :
    IsPositiveQuadrant (sublinearShiftedSet L k) := by
  rw [isPositiveQuadrant_iff]
  intro p hp
  simp only [sublinearShiftedSet, Set.mem_iUnion, Set.mem_Ici] at hp
  rcases hp with ⟨_, _, _, _, ⟨⟨q, hqL, rfl⟩, _⟩⟩
  obtain ⟨hq1, hq2⟩ := hqL.2
  simp only [Prod.fst_add, Prod.snd_add]; omega

private lemma sum_halfFloorLimiter_le_gridCount {L : Set (ℤ × ℤ)} (hL : NoThreeInLine L)
    {k : ℕ → ℝ} (hmono : MonotoneOnPosNat k) (n r : ℕ)
    (hr : 2 * r ≤ gridCount (L ∩ {p : ℤ × ℤ | 1 ≤ p.1 ∧ 1 ≤ p.2}) n) :
    ∑ i ∈ Finset.Icc 1 r, (halfFloorLimiter k i : ℝ) ≤
      (gridCount (sublinearShiftedSet L k) (n + halfFloorLimiter k n) : ℝ) := by
  let L' : Set (ℤ × ℤ) := L ∩ {p : ℤ × ℤ | 1 ≤ p.1 ∧ 1 ≤ p.2}
  let K : ℕ → ℕ := halfFloorLimiter k
  change ∑ i ∈ Finset.Icc 1 r, (K i : ℝ) ≤ (gridCount (sublinearShiftedSet L k) (n + K n) : ℝ)
  have hL' : NoThreeInLine L' := hL.mono Set.inter_subset_left
  have hK_mono : Monotone K := monotone_halfFloorLimiter hmono
  let h : ℕ → ℕ := fun i ↦ gridCount L' i
  change 2 * r ≤ h n at hr
  have hh_le_two : ∀ i : ℕ, h i ≤ 2 * i := fun i ↦ by
    cases i with
    | zero => simp [h]
    | succ m =>
      have hreal : (h (m + 1) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * 2 :=
        gridCount_le_mul_of_isNoKPlusOneInLine hL'.isNoKPlusOneInLine_two (by omega : 1 ≤ m + 1)
      exact Nat.cast_le.mp (show ((h (m + 1) : ℕ) : ℝ) ≤ ((2 * (m + 1) : ℕ) : ℝ) by
        push_cast at hreal ⊢; linarith)
  let U : ℕ → ℕ := fun i ↦ min (2 * i) (h n)
  have hU_mono : Monotone U := fun _ _ hab ↦ min_le_min (by omega) le_rfl
  have hstep := gridCount_sublinearShiftedSet_step hL hmono n
  have hU_le_h :
      (∑ i ∈ Finset.Icc 1 n,
        ((K i : ℝ) - (K (i - 1) : ℝ)) * ((U n : ℝ) - (U (i - 1) : ℝ))) ≤
        (∑ i ∈ Finset.Icc 1 n,
          ((K i : ℝ) - (K (i - 1) : ℝ)) * ((h n : ℝ) - (h (i - 1) : ℝ))) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
    have hKdiff : 0 ≤ (K i : ℝ) - (K (i - 1) : ℝ) :=
      sub_nonneg.mpr (Nat.cast_le.mpr (hK_mono (by omega)))
    have hU_eq : (U n : ℝ) = (h n : ℝ) := by exact_mod_cast min_eq_right (hh_le_two n)
    have hhi_le : (h (i - 1) : ℝ) ≤ (U (i - 1) : ℝ) :=
      Nat.cast_le.mpr (le_min (hh_le_two _) (gridCount_mono L' (by omega)))
    rw [hU_eq]
    exact mul_le_mul_of_nonneg_left (by linarith) hKdiff
  have habel := sum_Icc_sub_mul_eq (f := fun i ↦ (K i : ℝ)) (g := fun i ↦ (U i : ℝ))
    (by simp [K, halfFloorLimiter]) n
  have hsum_U :
      ∑ i ∈ Finset.Icc 1 n, (K i : ℝ) * ((U i : ℝ) - (U (i - 1) : ℝ)) ≤
        2 * (gridCount (sublinearShiftedSet L k) (n + K n) : ℝ) := by linarith
  have hrn : r ≤ n := by have := hh_le_two n; omega
  have hsub_r :
      ∑ i ∈ Finset.Icc 1 r, (K i : ℝ) * ((U i : ℝ) - (U (i - 1) : ℝ)) ≤
        ∑ i ∈ Finset.Icc 1 n, (K i : ℝ) * ((U i : ℝ) - (U (i - 1) : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hrn) fun i _ _ ↦
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr (hU_mono (by omega))))
  have hsum_r_eq :
      ∑ i ∈ Finset.Icc 1 r, (K i : ℝ) * ((U i : ℝ) - (U (i - 1) : ℝ)) =
        2 * ∑ i ∈ Finset.Icc 1 r, (K i : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hir : i ≤ r := (Finset.mem_Icc.mp hi).2
    dsimp [U]
    rw [min_eq_left (by omega : 2 * i ≤ h n), min_eq_left (by omega : 2 * (i - 1) ≤ h n)]
    have hdiff : ((2 * i : ℕ) : ℝ) - ((2 * (i - 1) : ℕ) : ℝ) = 2 := by
      have : ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by exact_mod_cast Nat.sub_add_cancel hi1
      push_cast; linarith
    rw [hdiff]; ring
  linarith

private lemma ereal_coe_le_of_forall_lt_le {D : ℝ} {X : EReal}
    (h : ∀ d : ℝ, d < D → (d : EReal) ≤ X) :
    (D : EReal) ≤ X := by
  induction X with
  | bot => exact absurd (h (D - 1) (by linarith)) (not_le_of_gt (EReal.bot_lt_coe _))
  | top => exact le_top
  | coe v =>
    rw [EReal.coe_le_coe_iff]
    by_contra hlt
    push Not at hlt
    have hv := EReal.coe_le_coe_iff.mp (h ((v + D) / 2) (by linarith))
    linarith

private lemma exists_pow_six_gt {d A : ℝ} (hd : 0 < d) (hdA : d < A) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ d ≤ θ ^ 6 * A := by
  have hA : 0 < A := hd.trans hdA
  have hq_pos : 0 < d / A := div_pos hd hA
  have hq_lt : d / A < 1 := (div_lt_one hA).mpr hdA
  refine ⟨1 - (1 - d / A) / 7, by linarith, by linarith, ?_⟩
  have hbern : 1 + (6 : ℝ) * (-((1 - d / A) / 7)) ≤ (1 + (-((1 - d / A) / 7))) ^ 6 :=
    one_add_mul_le_pow (by linarith) 6
  have hpow : d / A ≤ (1 - (1 - d / A) / 7) ^ 6 := by
    have heq : (1 + (-((1 - d / A) / 7))) ^ 6 = (1 - (1 - d / A) / 7) ^ 6 := by ring
    linarith
  have hmul : (d / A) * A ≤ (1 - (1 - d / A) / 7) ^ 6 * A :=
    mul_le_mul_of_nonneg_right hpow hA.le
  rwa [div_mul_cancel₀ d hA.ne'] at hmul

private lemma tendsto_mul_floor_atTop {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun n : ℕ ↦ ⌊c * (n : ℝ)⌋₊) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  refine ⟨⌈(B : ℝ) / c⌉₊, fun n hn ↦ ?_⟩
  exact Nat.le_floor ((div_le_iff₀' hc).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)))

private lemma le_pointSetDensity_sublinearShiftedSet_of_liminf_floor
    {L : Set (ℤ × ℤ)} (hL : NoThreeInLine L) {H : ℝ} (hH : 0 < H)
    (hHL : (H : EReal) ≤ pointSetDensity L (fun _ ↦ 2))
    {k : ℕ → ℝ} (hk : IsSublinearLimiter k)
    {ε c : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hc : (c : EReal) ≤ Filter.liminf
      (fun n : ℕ ↦
        ((((if ⌊(1 - ε) * H * (n : ℝ)⌋₊ = 0 then (0 : ℝ)
            else k ⌊(1 - ε) * H * (n : ℝ)⌋₊) / k n) : ℝ) : EReal))
      Filter.atTop) :
    (((1 - ε) * H / 4 * c : ℝ) : EReal) ≤ pointSetDensity (sublinearShiftedSet L k) k := by
  obtain ⟨hk_nonneg, hk_o, _hk_unb, hk_mono, hk_sublin1, hk_sublin5⟩ :=
    isSublinearLimiter_iff.mp hk
  have hk_top : Filter.Tendsto k Filter.atTop Filter.atTop := hk.tendsto_atTop
  let S : Set (ℤ × ℤ) := sublinearShiftedSet L k
  let L' : Set (ℤ × ℤ) := L ∩ {p : ℤ × ℤ | 1 ≤ p.1 ∧ 1 ≤ p.2}
  let K : ℕ → ℕ := halfFloorLimiter k
  have hK_mono : Monotone K := monotone_halfFloorLimiter hk_mono
  have hk_pos : ∀ᶠ n : ℕ in Filter.atTop, 0 < k n := hk_top.eventually_gt_atTop 0
  by_cases hc0 : c ≤ 0
  · have hprod_le : (1 - ε) * H / 4 * c ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (mul_nonneg (by linarith) hH.le) (by norm_num)) hc0
    exact (EReal.coe_le_coe_iff.mpr hprod_le).trans
      (pointSetDensity_nonneg ((Filter.eventually_ge_atTop 1).mono fun _ hn ↦ hk_nonneg hn))
  · have hc_pos : 0 < c := lt_of_not_ge hc0
    rw [coe_le_pointSetDensity_iff]
    intro d hd
    by_cases hd0 : d ≤ 0
    · filter_upwards [hk_pos, Filter.eventually_ge_atTop 1] with m hkm _hm1
      exact hd0.trans (div_nonneg (Nat.cast_nonneg _) (mul_nonneg hkm.le (Nat.cast_nonneg _)))
    · have hd_pos : 0 < d := lt_of_not_ge hd0
      let lam : ℝ := (1 - ε) * H
      have hlam_pos : 0 < lam := mul_pos (by linarith) hH
      let A : ℝ := lam / 4 * c
      obtain ⟨θ, hθ0, hθ1, hd_le_θ6A⟩ := exists_pow_six_gt hd_pos hd
      let a : ℕ → ℕ := fun n ↦ n + K n
      have ha0 : a 0 = 0 := by simp [a, K, halfFloorLimiter]
      have ha_strict : StrictMono a := fun _ _ hxy ↦ add_lt_add_of_lt_of_le hxy (hK_mono hxy.le)
      have ha_top : Filter.Tendsto a Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_mono (fun n ↦ Nat.le_add_right n (K n)) Filter.tendsto_id
      have ha1_top : Filter.Tendsto (fun n ↦ a (n + 1)) Filter.atTop Filter.atTop :=
        ha_top.comp (Filter.tendsto_add_atTop_nat 1)
      let r : ℕ → ℕ := fun n ↦ ⌊lam * (n : ℝ)⌋₊
      have hr_top : Filter.Tendsto r Filter.atTop Filter.atTop := tendsto_mul_floor_atTop hlam_pos
      have hHL' : (H : EReal) ≤ pointSetDensity L' (fun _ ↦ 2) := by
        rwa [pointSetDensity_inter_positiveQuadrant]
      have hev_hL' : ∀ᶠ n : ℕ in Filter.atTop, 2 * r n ≤ gridCount L' n := by
        have hlam_lt_H : lam < H := by dsimp [lam]; nlinarith
        filter_upwards [(coe_le_pointSetDensity_iff.mp hHL') lam hlam_lt_H,
          Filter.eventually_ge_atTop 1] with n hn _hn1
        have hn_real : 2 * (lam * (n : ℝ)) ≤ (gridCount L' n : ℝ) := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < (fun _ : ℕ ↦ (2 : ℝ)) n * (n : ℝ))).mp hn
          dsimp at this; linarith
        have hr_le : (r n : ℝ) ≤ lam * (n : ℝ) := Nat.floor_le (by positivity)
        exact Nat.cast_le.mp (show ((2 * r n : ℕ) : ℝ) ≤ (gridCount L' n : ℝ) by
          push_cast; linarith)
      have hev_sublin1 :
          ∀ᶠ n : ℕ in Filter.atTop,
            (1 + θ) / 2 ≤ (∑ i ∈ Finset.Icc 1 (r n), 2 * k i) / ((r n : ℝ) * k (r n)) :=
        hr_top.eventually ((eventually_lt_of_lt_liminf
          ((EReal.coe_lt_coe_iff.mpr (by linarith : (1 + θ) / 2 < 1)).trans_le hk_sublin1)).mono
            fun _ hm ↦ (EReal.coe_lt_coe_iff.mp hm).le)
      have hev_kr_big : ∀ᶠ n : ℕ in Filter.atTop, 8 / (1 - θ) ≤ k (r n) :=
        hr_top.eventually (hk_top.eventually_ge_atTop (8 / (1 - θ)))
      have hev_rn_lb : ∀ᶠ n : ℕ in Filter.atTop, θ * lam * (n : ℝ) ≤ (r n : ℝ) := by
        have hC : 0 < (1 - θ) * lam := mul_pos (by linarith) hlam_pos
        filter_upwards [Filter.eventually_ge_atTop ⌈1 / ((1 - θ) * lam)⌉₊] with n hn
        have hmul : 1 ≤ (1 - θ) * lam * (n : ℝ) := by
          have := (div_le_iff₀' hC).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)); linarith
        linarith [Nat.sub_one_lt_floor (lam * (n : ℝ))]
      have hev_hc : ∀ᶠ n : ℕ in Filter.atTop, r n ≠ 0 ∧ θ * c ≤ k (r n) / k n := by
        have hlt_c : ((θ * c : ℝ) : EReal) <
            Filter.liminf
              (fun n : ℕ ↦ ((((if r n = 0 then (0 : ℝ) else k (r n)) / k n) : ℝ) : EReal))
              Filter.atTop :=
          (EReal.coe_lt_coe_iff.mpr (by nlinarith)).trans_le hc
        filter_upwards [eventually_lt_of_lt_liminf hlt_c, hr_top.eventually_ge_atTop 1] with n hn
          hr1
        have hr0 : r n ≠ 0 := by omega
        have hn_lt := EReal.coe_lt_coe_iff.mp hn
        simp only [hr0, ↓reduceIte] at hn_lt
        exact ⟨hr0, hn_lt.le⟩
      have hev_a1_le_n : ∀ᶠ n : ℕ in Filter.atTop, θ * ((a (n + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by
        have h1θ_pos : 0 < 1 - θ := by linarith
        have ho := (Filter.tendsto_add_atTop_nat 1).eventually
          (hk_o.bound (by positivity : 0 < (1 - θ) / 2))
        filter_upwards [ho, Filter.eventually_ge_atTop 1,
          Filter.eventually_ge_atTop ⌈(2 : ℝ) / (1 - θ)⌉₊] with n hko _hn1 hbig
        have hn0 : n + 1 ≠ 0 := by omega
        have hK_le : (K (n + 1) : ℝ) ≤ k (n + 1) / 2 := by
          simp only [K, halfFloorLimiter, hn0, ↓reduceIte]
          exact Nat.floor_le (div_nonneg (hk_nonneg (by omega)) (by norm_num))
        rw [Real.norm_of_nonneg (hk_nonneg (by omega)), Real.norm_of_nonneg (by positivity)] at hko
        have hK_bound : (K (n + 1) : ℝ) ≤ ((1 - θ) / 4) * ((n : ℝ) + 1) := by
          push_cast at hko; linarith
        have hbig_mul : 2 ≤ (1 - θ) * (n : ℝ) :=
          (div_le_iff₀' h1θ_pos).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hbig))
        have ha_cast : ((a (n + 1) : ℕ) : ℝ) = (n : ℝ) + 1 + (K (n + 1) : ℝ) := by
          dsimp [a]; push_cast; ring
        have hθK : θ * (K (n + 1) : ℝ) ≤ (K (n + 1) : ℝ) :=
          mul_le_of_le_one_left (Nat.cast_nonneg _) hθ1.le
        rw [ha_cast, mul_add]
        linarith [show θ * ((n : ℝ) + 1) = (n : ℝ) + θ - (1 - θ) * (n : ℝ) by ring,
          show ((1 - θ) / 4) * ((n : ℝ) + 1) = (1 / 4) * ((1 - θ) * (n : ℝ)) + (1 - θ) / 4 by
            ring]
      have hev_θ_a1_ratio :
          ∀ᶠ n : ℕ in Filter.atTop,
            1 ≤ ⌊θ * ((a (n + 1) : ℕ) : ℝ)⌋₊ ∧
              θ ^ 2 * k (a (n + 1)) ≤ k ⌊θ * ((a (n + 1) : ℕ) : ℝ)⌋₊ := by
        have hlt_θ : ((θ ^ 2 : ℝ) : EReal) <
            Filter.liminf
              (fun N : ℕ ↦
                ((((if ⌊θ * (N : ℝ)⌋₊ = 0 then (0 : ℝ) else k ⌊θ * (N : ℝ)⌋₊) / k N) : ℝ) :
                  EReal))
              Filter.atTop :=
          (EReal.coe_lt_coe_iff.mpr (by nlinarith)).trans_le (hk_sublin5 θ ⟨hθ0.le, hθ1.le⟩)
        filter_upwards [ha1_top.eventually (eventually_lt_of_lt_liminf hlt_θ),
          ha1_top.eventually ((tendsto_mul_floor_atTop hθ0).eventually_ge_atTop 1),
          ha1_top.eventually hk_pos] with n hn hfl1 hk_a1
        have hfl0 : ⌊θ * ((a (n + 1) : ℕ) : ℝ)⌋₊ ≠ 0 := by omega
        have hn_lt := EReal.coe_lt_coe_iff.mp hn
        simp only [hfl0, ↓reduceIte] at hn_lt
        exact ⟨hfl1, (le_div_iff₀ hk_a1).mp hn_lt.le⟩
      have hev_n_good :
          ∀ᶠ n : ℕ in Filter.atTop,
            (θ ^ 6 * A) * (((a (n + 1) : ℕ) : ℝ) * k (a (n + 1))) ≤
              (gridCount S (a n) : ℝ) := by
        filter_upwards [Filter.eventually_ge_atTop 1, hev_hL', hr_top.eventually_ge_atTop 1,
          hr_top.eventually hk_pos, hk_pos, hev_sublin1, hev_kr_big, hev_rn_lb, hev_hc,
          hev_a1_le_n, hev_θ_a1_ratio] with n hn1 hL'n hr1 hkr_pos hkn_pos hsub1 hkr_big hrn_lb
          ⟨_hr0, hkc_ratio⟩ ha1_n ⟨hfl1, hθ2_le⟩
        have hstep_sum := sum_halfFloorLimiter_le_gridCount hL hk_mono n (r n) hL'n
        have hK_floor :
            (1 / 4 : ℝ) * (∑ i ∈ Finset.Icc 1 (r n), 2 * k i) - (r n : ℝ) ≤
              ∑ i ∈ Finset.Icc 1 (r n), (K i : ℝ) := by
          have hsum_term :
              ∑ i ∈ Finset.Icc 1 (r n), ((1 / 4 : ℝ) * (2 * k i) - 1) ≤
                ∑ i ∈ Finset.Icc 1 (r n), (K i : ℝ) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi0 : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
            simp only [K, halfFloorLimiter, hi0, ↓reduceIte]
            linarith [Nat.lt_floor_add_one (k i / 2)]
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
            show r n + 1 - 1 = r n by omega, nsmul_eq_mul, mul_one] at hsum_term
          exact hsum_term
        have hR_pos : 0 < (r n : ℝ) * k (r n) := mul_pos (by exact_mod_cast hr1) hkr_pos
        have hkr_inv : 1 / k (r n) ≤ (1 - θ) / 8 := by
          have hmul_kr : 8 ≤ (1 - θ) * k (r n) := by
            have h8 : (1 - θ) * (8 / (1 - θ)) = 8 := by field_simp [sub_ne_zero.mpr hθ1.ne']
            linarith [mul_le_mul_of_nonneg_left hkr_big (by linarith : 0 ≤ 1 - θ)]
          rw [div_le_iff₀ hkr_pos]; linarith
        have hfactor :
            (θ / 4) * ((r n : ℝ) * k (r n)) ≤
              (1 / 4 : ℝ) * (∑ i ∈ Finset.Icc 1 (r n), 2 * k i) - (r n : ℝ) := by
          have hid :
              (1 / 4 : ℝ) * (∑ i ∈ Finset.Icc 1 (r n), 2 * k i) - (r n : ℝ) =
                ((1 / 4 : ℝ) *
                    ((∑ i ∈ Finset.Icc 1 (r n), 2 * k i) / ((r n : ℝ) * k (r n))) -
                  1 / k (r n)) * ((r n : ℝ) * k (r n)) := by
            have hr_ne : (r n : ℝ) ≠ 0 := by exact_mod_cast (by omega : r n ≠ 0)
            field_simp [hr_ne, hkr_pos.ne']
          rw [hid]
          exact mul_le_mul_of_nonneg_right (by linarith) hR_pos.le
        have hkr_lb : θ * c * k n ≤ k (r n) := by
          have := (le_div_iff₀ hkn_pos).mp hkc_ratio; linarith
        have hkn_lb : θ ^ 2 * k (a (n + 1)) ≤ k n :=
          hθ2_le.trans ((monotoneOnPosNat_iff.mp hk_mono) hfl1
            (Nat.cast_le.mp ((Nat.floor_le (by positivity)).trans ha1_n)))
        have hcomb :
            (θ ^ 6 * A) * (((a (n + 1) : ℕ) : ℝ) * k (a (n + 1))) ≤
              (θ / 4) * ((r n : ℝ) * k (r n)) := by
          rw [show (θ ^ 6 * A) * (((a (n + 1) : ℕ) : ℝ) * k (a (n + 1))) =
              (θ / 4) * ((θ * lam * (θ * ((a (n + 1) : ℕ) : ℝ))) *
                (θ * c * (θ ^ 2 * k (a (n + 1))))) by dsimp [A]; ring]
          have hka1_nonneg : 0 ≤ k (a (n + 1)) :=
            hk_nonneg (Nat.le_trans (by omega : 1 ≤ n + 1) (Nat.le_add_right _ _))
          refine mul_le_mul_of_nonneg_left (mul_le_mul
            ((mul_le_mul_of_nonneg_left ha1_n (by positivity)).trans hrn_lb)
            ((mul_le_mul_of_nonneg_left hkn_lb (by positivity)).trans hkr_lb)
            (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg θ) hka1_nonneg)) (by positivity))
            (by positivity)
        exact hcomb.trans (hfactor.trans (hK_floor.trans hstep_sum))
      have h_ex : ∀ m : ℕ, ∃ t : ℕ, m < a t := fun m ↦
        ⟨m + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_add_right _ _)⟩
      let n_of (m : ℕ) : ℕ := Nat.find (h_ex m) - 1
      have hn1_pos : ∀ m : ℕ, 0 < Nat.find (h_ex m) := fun m ↦ by
        by_contra h0
        have hspec : m < a (Nat.find (h_ex m)) := Nat.find_spec (h_ex m)
        rw [show Nat.find (h_ex m) = 0 by omega, ha0] at hspec; omega
      have ha_n_le : ∀ m : ℕ, a (n_of m) ≤ m :=
        fun m ↦ not_lt.mp (Nat.find_min (h_ex m) (Nat.sub_lt (hn1_pos m) one_pos))
      have hm_lt_a1 : ∀ m : ℕ, m < a (n_of m + 1) := fun m ↦ by
        rw [show n_of m + 1 = Nat.find (h_ex m) from Nat.sub_add_cancel (hn1_pos m)]
        exact Nat.find_spec (h_ex m)
      have hn_of_top : Filter.Tendsto n_of Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro N
        refine ⟨a N, fun m hm ↦ ?_⟩
        have hN_lt : N < n_of m + 1 := ha_strict.lt_iff_lt.mp (hm.trans_lt (hm_lt_a1 m))
        omega
      filter_upwards [hn_of_top.eventually hev_n_good, hk_pos,
        Filter.eventually_ge_atTop 1] with m hgrid_lb hkm hm1
      have hmn_le : m ≤ a (n_of m + 1) := (hm_lt_a1 m).le
      have hcount_mono : (gridCount S (a (n_of m)) : ℝ) ≤ (gridCount S m : ℝ) :=
        Nat.cast_le.mpr (gridCount_mono S (ha_n_le m))
      have hmk_le : (m : ℝ) * k m ≤ ((a (n_of m + 1) : ℕ) : ℝ) * k (a (n_of m + 1)) :=
        mul_le_mul (Nat.cast_le.mpr hmn_le) ((monotoneOnPosNat_iff.mp hk_mono) hm1 hmn_le)
          hkm.le (by positivity)
      have hA_nonneg : 0 ≤ A := by dsimp [A]; positivity
      have hprod_lb :
          d * (k m * (m : ℝ)) ≤
            (θ ^ 6 * A) * (((a (n_of m + 1) : ℕ) : ℝ) * k (a (n_of m + 1))) := by
        calc
          d * (k m * (m : ℝ)) = d * ((m : ℝ) * k m) := by ring
          _ ≤ (θ ^ 6 * A) * ((m : ℝ) * k m) :=
            mul_le_mul_of_nonneg_right hd_le_θ6A (mul_nonneg (Nat.cast_nonneg m) hkm.le)
          _ ≤ (θ ^ 6 * A) * (((a (n_of m + 1) : ℕ) : ℝ) * k (a (n_of m + 1))) :=
            mul_le_mul_of_nonneg_left hmk_le (mul_nonneg (pow_nonneg hθ0.le 6) hA_nonneg)
      exact (le_div_iff₀ (mul_pos hkm (by exact_mod_cast hm1))).mpr
        (hprod_lb.trans (hgrid_lb.trans hcount_mono))

/-- Generalized universal lower bound parameterized by a lower bound $\rho(\lambda)$ on
$\liminf_{n \to \infty} k(\lfloor \lambda n \rfloor) / k(n)$ for $\lambda \in (0, 1)$. -/
theorem exists_noKPlusOneInLine_of_noThreeInLine_of_liminf_ge
    {L : Set (ℤ × ℤ)} (hL : NoThreeInLine L) {H : ℝ} (hH : 0 < H)
    (hHL : (H : EReal) ≤ pointSetDensity L (fun _ ↦ 2))
    {k : ℕ → ℝ} (hk : IsSublinearLimiter k)
    {ρ : ℝ → ℝ}
    (hρ : ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
      (ρ lam : EReal) ≤ Filter.liminf
        (fun n : ℕ ↦
          ((((if ⌊lam * (n : ℝ)⌋₊ = 0 then (0 : ℝ) else k ⌊lam * (n : ℝ)⌋₊) / k n) : ℝ) :
            EReal))
        Filter.atTop)
    {D : ℝ}
    (hD : ∀ d : ℝ, d < D → ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      d ≤ (1 - ε) * H / 4 * ρ ((1 - ε) * H)) :
    ∃ S : Set (ℤ × ℤ), IsPositiveQuadrant S ∧ IsNoKPlusOneInLine S k ∧
      (D : EReal) ≤ pointSetDensity S k := by
  obtain ⟨hk_nonneg, _hk_o, _hk_unb, hk_mono, _hk_sublin1, _hk_sublin5⟩ :=
    isSublinearLimiter_iff.mp hk
  have hH_le_one : H ≤ 1 := EReal.coe_le_coe_iff.mp (hHL.trans
    (pointSetDensity_le_one_of_isNoKPlusOneInLine hL.isNoKPlusOneInLine_two
      (Filter.Eventually.of_forall fun _ ↦ by norm_num)))
  refine ⟨sublinearShiftedSet L k, isPositiveQuadrant_sublinearShiftedSet L k,
    isNoKPlusOneInLine_sublinearShiftedSet hL hk_nonneg hk_mono,
    ereal_coe_le_of_forall_lt_le fun d hd ↦ ?_⟩
  obtain ⟨ε, hε0, hε1, hd_le⟩ := hD d hd
  have hlam_mem : (1 - ε) * H ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨mul_pos (by linarith) hH, by nlinarith⟩
  exact (EReal.coe_le_coe_iff.mpr hd_le).trans
    (le_pointSetDensity_sublinearShiftedSet_of_liminf_floor hL hH hHL hk hε0 hε1
      (hρ ((1 - ε) * H) hlam_mem))

/-- Universal lower bound (inequality version): if a general-position set $L \subseteq
\mathbb{Z}^2$ satisfies $\liminf_{n \to \infty} |L \cap [1, n]^2| / (2n) \ge H > 0$, then for
every sublinear limiter $k$, there exists an extensible no-$(k(n)+1)$-in-line set $S$ in the
positive quadrant with density at least $H^2 / 4$. -/
theorem exists_noKPlusOneInLine_of_noThreeInLine_of_le
    {L : Set (ℤ × ℤ)} (hL : NoThreeInLine L) {H : ℝ} (hH : 0 < H)
    (hHL : (H : EReal) ≤ pointSetDensity L (fun _ ↦ 2))
    {k : ℕ → ℝ} (hk : IsSublinearLimiter k) :
    ∃ S : Set (ℤ × ℤ), IsPositiveQuadrant S ∧ IsNoKPlusOneInLine S k ∧
      ((H ^ 2 / 4 : ℝ) : EReal) ≤ pointSetDensity S k := by
  have hk_sublin5 := (isSublinearLimiter_iff.mp hk).2.2.2.2.2
  refine exists_noKPlusOneInLine_of_noThreeInLine_of_liminf_ge hL hH hHL hk
    (fun lam hlam ↦ hk_sublin5 lam ⟨hlam.1.le, hlam.2.le⟩) fun d hd ↦ ?_
  by_cases hd0 : d ≤ 0
  · exact ⟨1 / 2, by norm_num, by norm_num, hd0.trans (by positivity)⟩
  · have hA_pos : 0 < H ^ 2 / 4 := by positivity
    have hq_pos : 0 < d / (H ^ 2 / 4) := div_pos (lt_of_not_ge hd0) hA_pos
    have hq_lt : d / (H ^ 2 / 4) < 1 := (div_lt_one hA_pos).mpr hd
    refine ⟨(1 - d / (H ^ 2 / 4)) / 3, by linarith, by linarith, ?_⟩
    have hsq : d / (H ^ 2 / 4) ≤ (1 - (1 - d / (H ^ 2 / 4)) / 3) ^ 2 := by
      nlinarith [sq_nonneg ((1 - d / (H ^ 2 / 4)) / 3)]
    have hmul := mul_le_mul_of_nonneg_right hsq hA_pos.le
    rw [div_mul_cancel₀ d hA_pos.ne'] at hmul
    linarith [show (1 - (1 - d / (H ^ 2 / 4)) / 3) ^ 2 * (H ^ 2 / 4) =
      (1 - (1 - d / (H ^ 2 / 4)) / 3) * H / 4 * ((1 - (1 - d / (H ^ 2 / 4)) / 3) * H) by ring]

/-- Universal lower bound (exact equality version): if $L \subseteq \mathbb{Z}^2$ is in general
position with $\liminf_{n \to \infty} |L \cap [1, n]^2| / (2n) = H > 0$, then for every sublinear
limiter $k$, there exists an extensible no-$(k(n)+1)$-in-line set $S$ in the positive quadrant with
density at least $H^2 / 4$. -/
theorem exists_noKPlusOneInLine_of_noThreeInLine
    {L : Set (ℤ × ℤ)} (hL : NoThreeInLine L) {H : ℝ} (hH : 0 < H)
    (hHL : pointSetDensity L (fun _ ↦ 2) = (H : EReal))
    {k : ℕ → ℝ} (hk : IsSublinearLimiter k) :
    ∃ S : Set (ℤ × ℤ), IsPositiveQuadrant S ∧ IsNoKPlusOneInLine S k ∧
      ((H ^ 2 / 4 : ℝ) : EReal) ≤ pointSetDensity S k :=
  exists_noKPlusOneInLine_of_noThreeInLine_of_le hL hH hHL.ge hk

end Papers.arxiv_2606_02843
