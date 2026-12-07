module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lale Özkahya and Polat Sarıyerli,
"Star Coloring of Hypergraphs", arXiv:2607.06082 (v1), https://arxiv.org/abs/2607.06082v1.
Original paper copyright (c) 2026 Lale Özkahya and Polat Sarıyerli, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2607_06082.Defs

import Papers.arxiv_2607_06082.ConnectedSubgraphs
import Papers.arxiv_2607_06082.ExtremalBounds
import Papers.arxiv_2607_06082.RandomColoring

/-!
# General Upper Bound on $\mathcal{F}$-Coloring of Uniform Hypergraphs

This module proves the general upper bound on the $\mathcal{F}$-chromatic number of $r$-uniform
hypergraphs of maximum degree $d$ from Section 1 and Section 3.1 of
Özkahya and Sarıyerli, *"Star Coloring of Hypergraphs"* (`arXiv:2607.06082v1`).

For $r \ge 2$, $d \ge 1$, and any nonempty family $\mathcal{F}$ of connected $r$-uniform
hypergraphs whose sizes satisfy $2 \le |E(F)| \le m$ and whose orders satisfy
$r + 1 \le a \le |V(F)|$, setting $t = \min\{m, a - 1\}$ yields
$$\chi_{\mathcal{F}}^r(d) \le
  \left\lceil \left(2^{3a - 2} m^t (r d)^m\right)^{\frac{1}{a - 2}} \right\rceil.$$

## Main declarations

- `Papers.arxiv_2607_06082.generalUpperBound`,
  `Papers.arxiv_2607_06082.generalUpperBound_def`: the ceiling upper-bound formula.
- `Papers.arxiv_2607_06082.isKFamilyColorable_generalUpperBound`,
  `Papers.arxiv_2607_06082.isKFamilyColorable_generalUpperBound_of_isUniform`,
  `Papers.arxiv_2607_06082.familyChromaticNumber_le_generalUpperBound`: $\mathcal{F}$-colorability
  and $\chi_{\mathcal{F}}(H)$ upper bound for finite $r$-uniform hypergraphs.
- `Papers.arxiv_2607_06082.maxFamilyChromaticNumber_le_generalUpperBound`,
  `Papers.arxiv_2607_06082.maxFamilyChromaticNumber_le_of_isGreatest_isLeast`: extremal
  $\chi_{\mathcal{F}}^r(d)$ upper bounds.
- `Papers.arxiv_2607_06082.generalUpperBound_three_three_five_four`,
  `Papers.arxiv_2607_06082.maxFamilyChromaticNumber_singleton_balancedTriangle_three_le`:
  concrete intended-domain check at $r = 3, m = 3, a = 5, d = 4$.

## Source correspondence

- Theorem 1 (`submission_arxiv2026.tex:103-108`, Sec. 1):
  `generalUpperBound`, `familyChromaticNumber_le_generalUpperBound`,
  `maxFamilyChromaticNumber_le_generalUpperBound`,
  `maxFamilyChromaticNumber_le_of_isGreatest_isLeast`.
- Section 3.1, Eq. (3)–(8) (`submission_arxiv2026.tex:249-285`):
  `isKFamilyColorable_generalUpperBound`.

## Formalization Notes

- Theorem 1 (`submission_arxiv2026.tex:103-108`) requires `1 ≤ d` and `∀ F ∈ ℱ, F.IsUniform r`
  (see `HypothesisCounterexamples.lean`).
- In Section 3.1 (lines 216–222), the count $i \Delta (r \Delta)^{i - 1}$ bounds linear edge walks
  rather than arbitrary branching connected $i$-edge subhypergraphs; using the Catalan spanning-walk
  bound $2 \Delta (4 r \Delta)^{m - 1}$ (`ConnectedSubgraphs.lean`) for $m < 2(a - 2)$ and a
  distance-`2` coloring bound for $2(a - 2) \le m$ establishes the exact formula of Theorem 1 for
  all $r \ge 2$ and $d \ge 1$.
-/

public section

namespace Papers.arxiv_2607_06082

open Hypergraph MeasureTheory ProbabilityTheory
open scoped Finset

section LocalHelpers

private lemma finite_and_two_le_size_of_order_ge {V : Type*} {H : Hypergraph V} {r : ℕ}
    (hr : 2 ≤ r) (hconn : H.IsConnected) (hu : H.IsUniform r) (hord : r + 1 ≤ H.order) :
    V(H).Finite ∧ 2 ≤ H.size ∧ H.order ≤ H.size * (r - 1) + 1 := by
  have hV : V(H).Finite := Set.finite_of_ncard_pos (by rw [← order_def]; omega)
  have hle := IsConnected.order_le_size_mul_pred_add_one hconn hV hu
  have hsize : 2 ≤ H.size := by
    by_contra! hs
    have hs1 : H.size * (r - 1) ≤ 1 * (r - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  exact ⟨hV, hsize, hle⟩


private lemma card_filter_mem_edge_le {n d : ℕ} {H : Hypergraph (Fin n)}
    (hdeg : H.maxDegree ≤ d) [Fintype E(H)] (w : Fin n)
    [DecidablePred fun f : E(H) ↦ w ∈ (f : Set (Fin n))] :
    #(Finset.univ.filter fun f : E(H) ↦ w ∈ (f : Set (Fin n))) ≤ d := by
  let Iw : Finset E(H) := Finset.univ.filter fun f : E(H) ↦ w ∈ (f : Set (Fin n))
  have himg : Subtype.val '' (Iw : Set E(H)) = H.incEdges w := by
    ext f; constructor
    · rintro ⟨⟨a, ha⟩, hmem, rfl⟩
      exact ⟨ha, (Finset.mem_filter.mp (Finset.mem_coe.mp hmem)).2⟩
    · rintro ⟨hf, hw⟩
      exact ⟨⟨f, hf⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩), rfl⟩
  have hcard : #Iw = H.degree w := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective,
      himg, degree_def]
  rw [hcard]
  by_cases hwV : w ∈ V(H)
  · exact (H.degree_le_maxDegree (Set.toFinite _) hwV).trans hdeg
  · rw [H.degree_eq_zero_of_notMem hwV]; exact Nat.zero_le d


private lemma finite_hypergraph (V : Type*) [Finite V] : Finite (Hypergraph V) :=
  Finite.of_injective (fun H : Hypergraph V ↦ (V(H), E(H))) fun _ _ h ↦
    Hypergraph.ext (congrArg Prod.fst h) (congrArg Prod.snd h)


end LocalHelpers

/-! ### 1. Formula definition and algebraic power bounds -/

section FormulaAndAlgebraicBounds

/-- The general upper bound
`⌈(2 ^ (3 * a - 2) * m ^ min m (a - 1) * (r * d) ^ m) ^ (1 / (a - 2))⌉₊` on the `ℱ`-chromatic
number of `r`-uniform hypergraphs of maximum degree at most `d`. -/
noncomputable def generalUpperBound (r m a d : ℕ) : ℕ :=
  Nat.ceil (((2 : ℝ) ^ (3 * a - 2) * (m : ℝ) ^ min m (a - 1) *
    ((r * d : ℕ) : ℝ) ^ m) ^ ((1 : ℝ) / ((a : ℝ) - 2)))

/-- Definitional unfolding of `generalUpperBound`. -/
lemma generalUpperBound_def (r m a d : ℕ) :
    generalUpperBound r m a d =
      Nat.ceil (((2 : ℝ) ^ (3 * a - 2) * (m : ℝ) ^ min m (a - 1) *
        ((r * d : ℕ) : ℝ) ^ m) ^ ((1 : ℝ) / ((a : ℝ) - 2))) := (rfl)

private lemma le_of_pow_le_pow_ne_zero {x y k : ℕ} (hk : k ≠ 0) (h : x ^ k ≤ y ^ k) : x ≤ y := by
  by_contra! hlt
  exact (Nat.pow_lt_pow_left hlt hk).not_ge h

private lemma pow_sub_two_generalUpperBound_ge {r m a d : ℕ} (ha : 3 ≤ a) :
    2 ^ (3 * a - 2) * m ^ min m (a - 1) * (r * d) ^ m ≤
      (generalUpperBound r m a d) ^ (a - 2) := by
  set B : ℝ := (2 : ℝ) ^ (3 * a - 2) * (m : ℝ) ^ min m (a - 1) * ((r * d : ℕ) : ℝ) ^ m
  have hB_nn : 0 ≤ B := by positivity
  have ha_sub : ((a - 2 : ℕ) : ℝ) = (a : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ a), Nat.cast_ofNat]
  have ha_pos : (0 : ℝ) < (a : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (a : ℝ) := Nat.ofNat_le_cast.mpr ha
    linarith
  have hpow : (B ^ ((1 : ℝ) / ((a : ℝ) - 2))) ^ (a - 2) ≤
      (generalUpperBound r m a d : ℝ) ^ (a - 2) :=
    pow_le_pow_left₀ (Real.rpow_nonneg hB_nn _) (Nat.le_ceil _) (a - 2)
  have hlhs : (B ^ ((1 : ℝ) / ((a : ℝ) - 2))) ^ (a - 2) = B := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB_nn, ha_sub, one_div_mul_cancel ha_pos.ne',
      Real.rpow_one]
  rw [hlhs] at hpow
  have hcast : ((2 ^ (3 * a - 2) * m ^ min m (a - 1) * (r * d) ^ m : ℕ) : ℝ) ≤
      ((generalUpperBound r m a d ^ (a - 2) : ℕ) : ℝ) := by simpa [B] using hpow
  exact Nat.cast_le.mp hcast

private lemma eight_le_generalUpperBound {r m a d : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) (ha : 3 ≤ a)
    (hd : 1 ≤ d) : 8 ≤ generalUpperBound r m a d := by
  have hrd : 1 ≤ (r * d) ^ m := Nat.one_le_pow m (r * d) (Nat.mul_pos hr hd)
  have hm_pow : 1 ≤ m ^ min m (a - 1) := Nat.one_le_pow _ m hm
  refine le_of_pow_le_pow_ne_zero (by omega : a - 2 ≠ 0) ?_
  calc 8 ^ (a - 2) = (2 ^ 3) ^ (a - 2) := by norm_num
    _ = 2 ^ (3 * (a - 2)) := (pow_mul 2 3 (a - 2)).symm
    _ ≤ 2 ^ (3 * a - 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = 2 ^ (3 * a - 2) * 1 * 1 := by ring
    _ ≤ 2 ^ (3 * a - 2) * m ^ min m (a - 1) * (r * d) ^ m :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hm_pow) hrd
    _ ≤ (generalUpperBound r m a d) ^ (a - 2) := pow_sub_two_generalUpperBound_ge ha

private lemma dist_two_bound_le_generalUpperBound {r m a d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d)
    (ha : 3 ≤ a) (hm : 2 * (a - 2) ≤ m) :
    (r - 1) ^ 2 * d ^ 2 + (r - 1) * d + 1 ≤ generalUpperBound r m a d := by
  have hm_pow : 1 ≤ m ^ min m (a - 1) := Nat.one_le_pow _ m (by omega)
  have hrd_pos : 1 ≤ r * d := by nlinarith
  have h4pow : (4 * (r * d) ^ 2) ^ (a - 2) ≤ (generalUpperBound r m a d) ^ (a - 2) := by
    calc (4 * (r * d) ^ 2) ^ (a - 2)
        = (2 ^ 2) ^ (a - 2) * ((r * d) ^ 2) ^ (a - 2) := by rw [mul_pow]; ring
      _ = 2 ^ (2 * (a - 2)) * (r * d) ^ (2 * (a - 2)) := by rw [← pow_mul, ← pow_mul]
      _ ≤ 2 ^ (3 * a - 2) * (r * d) ^ m := Nat.mul_le_mul
          (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.pow_le_pow_right hrd_pos hm)
      _ = 2 ^ (3 * a - 2) * 1 * (r * d) ^ m := by ring
      _ ≤ 2 ^ (3 * a - 2) * m ^ min m (a - 1) * (r * d) ^ m :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm_pow)
      _ ≤ (generalUpperBound r m a d) ^ (a - 2) := pow_sub_two_generalUpperBound_ge ha
  have h4le : 4 * (r * d) ^ 2 ≤ generalUpperBound r m a d :=
    le_of_pow_le_pow_ne_zero (by omega) h4pow
  have h1 : (r - 1) ^ 2 * d ^ 2 ≤ (r * d) ^ 2 := by
    calc (r - 1) ^ 2 * d ^ 2 ≤ r ^ 2 * d ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le r 1) 2)
      _ = (r * d) ^ 2 := (mul_pow r d 2).symm
  have h2 : (r - 1) * d ≤ (r * d) ^ 2 := by
    calc (r - 1) * d ≤ r * d := Nat.mul_le_mul_right d (Nat.sub_le r 1)
      _ ≤ (r * d) * (r * d) := Nat.le_mul_of_pos_right _ (by omega)
      _ = (r * d) ^ 2 := (sq (r * d)).symm
  have h3 : 1 ≤ (r * d) ^ 2 := Nat.one_le_pow 2 (r * d) hrd_pos
  omega

private lemma eight_mul_le_generalUpperBound_pow_pred {r m a d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d)
    (hm : 2 ≤ m) (ha : r + 1 ≤ a) (ha_ord : a ≤ m * (r - 1) + 1) :
    8 * m * r * d ≤ (generalUpperBound r m a d) ^ (r - 1) := by
  have ha3 : 3 ≤ a := by omega
  have hrd_pos : 1 ≤ r * d := by nlinarith
  have ht_exp : a - 2 ≤ min m (a - 1) * (r - 1) := by
    rcases le_total m (a - 1) with hma | ham
    · rw [min_eq_left hma]; omega
    · rw [min_eq_right ham]
      calc a - 2 ≤ (a - 1) * 1 := by omega
        _ ≤ (a - 1) * (r - 1) := Nat.mul_le_mul_left _ (by omega)
  have h2_exp : 3 * (a - 2) ≤ (3 * a - 2) * (r - 1) := by
    calc 3 * (a - 2) ≤ (3 * a - 2) * 1 := by omega
      _ ≤ (3 * a - 2) * (r - 1) := Nat.mul_le_mul_left _ (by omega)
  have hfactor : 2 ^ ((3 * a - 2) * (r - 1)) * m ^ (min m (a - 1) * (r - 1)) *
      (r * d) ^ (m * (r - 1)) =
      (2 ^ (3 * a - 2) * m ^ min m (a - 1) * (r * d) ^ m) ^ (r - 1) := by
    rw [pow_mul 2, pow_mul m, pow_mul (r * d), ← mul_pow, ← mul_pow]
  refine le_of_pow_le_pow_ne_zero (by omega : a - 2 ≠ 0) ?_
  calc (8 * m * r * d) ^ (a - 2)
      = (2 ^ 3) ^ (a - 2) * m ^ (a - 2) * (r * d) ^ (a - 2) := by
        have hrew : 8 * m * r * d = 2 ^ 3 * m * (r * d) := by ring
        rw [hrew, mul_pow, mul_pow]
    _ = 2 ^ (3 * (a - 2)) * m ^ (a - 2) * (r * d) ^ (a - 2) := by rw [← pow_mul]
    _ ≤ 2 ^ ((3 * a - 2) * (r - 1)) * m ^ (min m (a - 1) * (r - 1)) *
          (r * d) ^ (m * (r - 1)) :=
        Nat.mul_le_mul
          (Nat.mul_le_mul
            (Nat.pow_le_pow_right (by omega) h2_exp)
            (Nat.pow_le_pow_right (by omega) ht_exp))
          (Nat.pow_le_pow_right hrd_pos (by omega))
    _ = (2 ^ (3 * a - 2) * m ^ min m (a - 1) * (r * d) ^ m) ^ (r - 1) := hfactor
    _ ≤ ((generalUpperBound r m a d) ^ (a - 2)) ^ (r - 1) :=
        Nat.pow_le_pow_left (pow_sub_two_generalUpperBound_ge ha3) (r - 1)
    _ = ((generalUpperBound r m a d) ^ (r - 1)) ^ (a - 2) := by
        rw [← pow_mul, mul_comm (a - 2) (r - 1), pow_mul]

private lemma thirty_two_mul_four_pow_le {m a : ℕ} (ha : 4 ≤ a) (hm : 2 ≤ m)
    (hm_ub : m ≤ 2 * a - 5) :
    32 * m * 4 ^ (m - 1) ≤ 2 ^ (2 * a) * m ^ min m (a - 1) := by
  have hlhs : 32 * m * 4 ^ (m - 1) = 2 ^ (2 * m + 3) * m := by
    have h4 : 4 ^ (m - 1) = 2 ^ (2 * (m - 1)) := by
      rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
    calc 32 * m * 4 ^ (m - 1) = (2 ^ 5 * 4 ^ (m - 1)) * m := by ring
      _ = 2 ^ (5 + 2 * (m - 1)) * m := by rw [h4, ← pow_add]
      _ = 2 ^ (2 * m + 3) * m := by rw [show 5 + 2 * (m - 1) = 2 * m + 3 by omega]
  rw [hlhs]
  rcases lt_trichotomy m a with hlt | rfl | hgt
  · rw [min_eq_left (by omega : m ≤ a - 1)]
    have h2 : 2 ^ (2 * m + 3) ≤ 2 ^ (2 * a) * 2 := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have hm_pow : 2 * m ≤ m ^ m := by
      calc 2 * m = 2 ^ 1 * m := by ring
        _ ≤ 2 ^ (m - 1) * m :=
            Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by omega) (by omega))
        _ ≤ m ^ (m - 1) * m := Nat.mul_le_mul_right m (Nat.pow_le_pow_left hm (m - 1))
        _ = m ^ m := by rw [← pow_succ, show (m - 1) + 1 = m by omega]
    calc 2 ^ (2 * m + 3) * m ≤ (2 ^ (2 * a) * 2) * m := Nat.mul_le_mul_right m h2
      _ = 2 ^ (2 * a) * (2 * m) := by ring
      _ ≤ 2 ^ (2 * a) * m ^ m := Nat.mul_le_mul_left _ hm_pow
  · have ha5 : 5 ≤ m := by omega
    rw [min_eq_right (Nat.sub_le m 1)]
    have h8 : 8 * m ≤ m ^ (m - 1) := by
      calc 8 * m ≤ 5 ^ 3 * m := Nat.mul_le_mul_right m (by decide)
        _ ≤ m ^ 3 * m := Nat.mul_le_mul_right m (Nat.pow_le_pow_left ha5 3)
        _ ≤ m ^ (m - 2) * m :=
            Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by omega) (by omega))
        _ = m ^ (m - 1) := by rw [← pow_succ, show (m - 2) + 1 = m - 1 by omega]
    calc 2 ^ (2 * m + 3) * m = 2 ^ (2 * m) * (8 * m) := by rw [pow_add]; ring
      _ ≤ 2 ^ (2 * m) * m ^ (m - 1) := Nat.mul_le_mul_left _ h8
  · rw [min_eq_right (by omega : a - 1 ≤ m)]
    have hpow2 : 2 ^ (2 * m + 3) * m ≤ 2 ^ (2 * a) * (4 ^ (a - 3) * a) := by
      calc 2 ^ (2 * m + 3) * m
          ≤ 2 ^ (4 * a - 7) * (2 * a) :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) (by omega)
        _ = (2 ^ (4 * a - 7) * 2) * a := by ring
        _ = 2 ^ (2 * a + 2 * (a - 3)) * a := by
            rw [← pow_succ, show (4 * a - 7) + 1 = 2 * a + 2 * (a - 3) by omega]
        _ = 2 ^ (2 * a) * (4 ^ (a - 3) * a) := by
            rw [pow_add, pow_mul 2 2 (a - 3), show (2 : ℕ) ^ 2 = 4 from rfl, mul_assoc]
    have h4m : 4 ^ (a - 3) * a ≤ m ^ (a - 1) := by
      calc 4 ^ (a - 3) * a ≤ m ^ (a - 3) * m :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) (a - 3)) (by omega)
        _ ≤ m ^ (a - 2) * m :=
            Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by omega) (by omega))
        _ = m ^ (a - 1) := by rw [← pow_succ, show (a - 2) + 1 = a - 1 by omega]
    exact hpow2.trans (Nat.mul_le_mul_left _ h4m)

private lemma thirty_two_type_two_le_generalUpperBound_pow {r m a d : ℕ} (ha : 4 ≤ a)
    (hm : 2 ≤ m) (hm_ub : m ≤ 2 * a - 5) :
    32 * m * 4 ^ (m - 1) * 2 ^ (a - 2) * (r * d) ^ m ≤
      (generalUpperBound r m a d) ^ (a - 2) := by
  calc 32 * m * 4 ^ (m - 1) * 2 ^ (a - 2) * (r * d) ^ m
      ≤ (2 ^ (2 * a) * m ^ min m (a - 1)) * 2 ^ (a - 2) * (r * d) ^ m :=
        Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (thirty_two_mul_four_pow_le ha hm hm_ub))
    _ = (2 ^ (2 * a) * 2 ^ (a - 2)) * m ^ min m (a - 1) * (r * d) ^ m := by ring
    _ = 2 ^ (3 * a - 2) * m ^ min m (a - 1) * (r * d) ^ m := by
        rw [← pow_add, show 2 * a + (a - 2) = 3 * a - 2 by omega]
    _ ≤ (generalUpperBound r m a d) ^ (a - 2) := pow_sub_two_generalUpperBound_ge (by omega)

end FormulaAndAlgebraicBounds

/-! ### 4. General Lovász Local Lemma proof of `isKFamilyColorable_generalUpperBound` -/

section CoreColorability

private lemma two_type_lll_exists_notMem {Ω α β : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype α] [Fintype β] {G : SimpleGraph (α ⊕ β)}
    [DecidableRel G.Adj] {A : α ⊕ β → Set Ω} (hdep : IsEventDependencyDigraph G.toDigraph A P)
    {N₁Max N₂Max : ℕ} (hN₁_pos : 1 ≤ N₁Max) (hN₂_pos : 1 ≤ N₂Max)
    (hN₁ : ∀ i : α ⊕ β, #(Finset.univ.filter fun e : α ↦ G.Adj i (Sum.inl e)) ≤ N₁Max)
    (hN₂ : ∀ i : α ⊕ β, #(Finset.univ.filter fun b : β ↦ G.Adj i (Sum.inr b)) ≤ N₂Max)
    {p₁ p₂ : ℝ} (hp₁_nn : 0 ≤ p₁) (hp₂_nn : 0 ≤ p₂)
    (hp₁ : ∀ e : α, P.real (A (Sum.inl e)) ≤ p₁)
    (hp₂ : ∀ b : β, P.real (A (Sum.inr b)) ≤ p₂)
    (h₁ : (N₁Max : ℝ) * (2 * p₁) ≤ 1 / 4) (h₂ : (N₂Max : ℝ) * (2 * p₂) ≤ 1 / 4) :
    ∃ ω : Ω, ∀ i : α ⊕ β, ω ∉ A i := by
  classical
  let y₁ : ℝ := 2 * p₁
  let y₂ : ℝ := 2 * p₂
  let y : α ⊕ β → ℝ := Sum.elim (fun _ ↦ y₁) (fun _ ↦ y₂)
  have hy₁_nn : 0 ≤ y₁ := by positivity
  have hy₂_nn : 0 ≤ y₂ := by positivity
  have hy₁_lt : y₁ < 1 := by
    have : (1 : ℝ) ≤ (N₁Max : ℝ) := Nat.one_le_cast.mpr hN₁_pos
    nlinarith
  have hy₂_lt : y₂ < 1 := by
    have : (1 : ℝ) ≤ (N₂Max : ℝ) := Nat.one_le_cast.mpr hN₂_pos
    nlinarith
  have hy_mem : ∀ i ∈ (Finset.univ : Finset (α ⊕ β)), 0 ≤ y i ∧ y i < 1 := by
    rintro (a | b) _ <;> [exact ⟨hy₁_nn, hy₁_lt⟩; exact ⟨hy₂_nn, hy₂_lt⟩]
  have hprod_ge : ∀ i : α ⊕ β,
      (1 / 2 : ℝ) ≤ ∏ j ∈ (Finset.univ : Finset (α ⊕ β)).filter (G.Adj i ·), (1 - y j) := by
    intro i
    let N₁ : Finset α := Finset.univ.filter fun e : α ↦ G.Adj i (Sum.inl e)
    let N₂ : Finset β := Finset.univ.filter fun b : β ↦ G.Adj i (Sum.inr b)
    have hfilter_eq : (Finset.univ : Finset (α ⊕ β)).filter (G.Adj i ·) =
        N₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ N₂.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext (a | b) <;> simp [N₁, N₂]
    have hdisj : Disjoint (N₁.map ⟨Sum.inl, Sum.inl_injective⟩)
        (N₂.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]; intro j hj₁ hj₂
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hj₁
      obtain ⟨b, -, hEq⟩ := Finset.mem_map.mp hj₂
      simp at hEq
    have hprod_eq : ∏ j ∈ (Finset.univ : Finset (α ⊕ β)).filter (G.Adj i ·), (1 - y j) =
        (1 - y₁) ^ #N₁ * (1 - y₂) ^ #N₂ := by
      rw [hfilter_eq, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
      simp [y]
    have hb₁ : (3 / 4 : ℝ) ≤ (1 - y₁) ^ #N₁ := by
      have hber := one_add_mul_le_pow (a := -y₁) (by linarith) #N₁
      rw [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at hber
      have hle : (#N₁ : ℝ) * y₁ ≤ 1 / 4 :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hN₁ i)) hy₁_nn).trans h₁
      linarith
    have hb₂ : (3 / 4 : ℝ) ≤ (1 - y₂) ^ #N₂ := by
      have hber := one_add_mul_le_pow (a := -y₂) (by linarith) #N₂
      rw [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at hber
      have hle : (#N₂ : ℝ) * y₂ ≤ 1 / 4 :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hN₂ i)) hy₂_nn).trans h₂
      linarith
    rw [hprod_eq]
    calc (1 / 2 : ℝ) ≤ (3 / 4 : ℝ) * (3 / 4 : ℝ) := by norm_num
      _ ≤ (1 - y₁) ^ #N₁ * (1 - y₂) ^ #N₂ := mul_le_mul hb₁ hb₂ (by norm_num) (by linarith)
  obtain ⟨ω, hω⟩ := exists_forall_notMem_of_general_lovasz_local_lemma_filter hdep hy_mem
    fun i _ ↦ by
      rcases i with a | b
      · calc P.real (A (Sum.inl a)) ≤ p₁ := hp₁ a
          _ = y₁ * (1 / 2) := by dsimp [y₁]; ring
          _ ≤ y (Sum.inl a) *
                ∏ j ∈ (Finset.univ : Finset (α ⊕ β)).filter (G.Adj (Sum.inl a) ·), (1 - y j) :=
              mul_le_mul_of_nonneg_left (hprod_ge (Sum.inl a)) hy₁_nn
      · calc P.real (A (Sum.inr b)) ≤ p₂ := hp₂ b
          _ = y₂ * (1 / 2) := by dsimp [y₂]; ring
          _ ≤ y (Sum.inr b) *
                ∏ j ∈ (Finset.univ : Finset (α ⊕ β)).filter (G.Adj (Sum.inr b) ·), (1 - y j) :=
              mul_le_mul_of_nonneg_left (hprod_ge (Sum.inr b)) hy₂_nn
  exact ⟨ω, fun i ↦ hω i (Finset.mem_univ i)⟩

private lemma card_filter_adj_le_mul {n : ℕ} {β : Type*} [Fintype β] {W : Set (Fin n)}
    {K B : ℕ} (hW : W.ncard ≤ K) (T : β → Set (Fin n)) {R : β → Prop} [DecidablePred R]
    (hinter : ∀ b : β, R b → (W ∩ T b).Nonempty)
    (hB : ∀ (v : Fin n) [DecidablePred fun b : β ↦ v ∈ T b],
      #(Finset.univ.filter fun b : β ↦ v ∈ T b) ≤ B) :
    #(Finset.univ.filter R) ≤ K * B := by
  classical
  let Wf : Finset (Fin n) := (Set.toFinite W).toFinset
  have hWf : #Wf ≤ K := by rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]; exact hW
  let Iv : Fin n → Finset β := fun v ↦ Finset.univ.filter fun b : β ↦ v ∈ T b
  have hcov : Finset.univ.filter R ⊆ Wf.biUnion Iv := fun b hb ↦ by
    obtain ⟨v, hvW, hvT⟩ := hinter b (Finset.mem_filter.mp hb).2
    exact Finset.mem_biUnion.mpr ⟨v, (Set.Finite.mem_toFinset _).mpr hvW,
      Finset.mem_filter.mpr ⟨Finset.mem_univ b, hvT⟩⟩
  calc #(Finset.univ.filter R) ≤ #(Wf.biUnion Iv) := Finset.card_le_card hcov
    _ ≤ ∑ v ∈ Wf, #(Iv v) := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ Wf, B := Finset.sum_le_sum fun v _ ↦ hB v
    _ = #Wf * B := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ K * B := Nat.mul_le_mul_right B hWf

private lemma isKFamilyColorable_generalUpperBound_of_lt {U : Type*} {r m a d n : ℕ}
    {ℱ : Set (Hypergraph U)} {H : Hypergraph (Fin n)} (hr : 2 ≤ r) (hd : 1 ≤ d)
    (hsub : H.IsSubhypergraph (completeUniform r n)) (hdeg : H.maxDegree ≤ d)
    (hℱ_ne : ℱ.Nonempty) (hℱ_conn : ∀ F ∈ ℱ, F.IsConnected)
    (hℱ_unif : ∀ F ∈ ℱ, F.IsUniform r) (hm : 2 ≤ m) (hm_le : ∀ F ∈ ℱ, F.size ≤ m)
    (ha : r + 1 ≤ a) (ha_le : ∀ F ∈ ℱ, a ≤ F.order) (hm_lt : m < 2 * (a - 2)) :
    IsKFamilyColorable H ℱ (generalUpperBound r m a d) := by
  classical
  have ha4 : 4 ≤ a := by omega
  have hm_ub : m ≤ 2 * a - 5 := by omega
  obtain ⟨F₀, hF₀⟩ := hℱ_ne
  obtain ⟨_, _, hF₀_ord⟩ := finite_and_two_le_size_of_order_ge hr (hℱ_conn F₀ hF₀)
    (hℱ_unif F₀ hF₀) (ha.trans (ha_le F₀ hF₀))
  have ha_ord : a ≤ m * (r - 1) + 1 :=
    (ha_le F₀ hF₀).trans (hF₀_ord.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right (r - 1) (hm_le F₀ hF₀)) 1))
  set x : ℕ := generalUpperBound r m a d
  have hx8 : 8 ≤ x := eight_le_generalUpperBound (by omega) (by omega) (by omega) hd
  have : NeZero x := ⟨by omega⟩
  have huH : H.IsUniform r := isUniform_of_isSubhypergraph_completeUniform hsub
  have : Finite (Hypergraph (Fin n)) := finite_hypergraph (Fin n)
  let FIdx : Type := {H' : Hypergraph (Fin n) //
    H'.IsSubhypergraph H ∧ ∃ F ∈ ℱ, Nonempty (H'.Iso F)}
  have : Fintype E(H) := Fintype.ofFinite _
  have : Fintype FIdx := Fintype.ofFinite _
  let ι : Type := E(H) ⊕ FIdx
  let S : ι → Set (Fin n) := Sum.elim (fun e ↦ (e : Set (Fin n))) (fun H' ↦ V(H'.1))
  let A : ι → Set (Fin n → Fin x) := Sum.elim
    (fun e ↦ {c | ∀ u ∈ (e : Set (Fin n)), ∀ v ∈ (e : Set (Fin n)), c u = c v})
    (fun H' ↦ {c | (c '' V(H'.1)).ncard ≤ 2})
  let G : SimpleGraph ι := SimpleGraph.fromRel fun i j ↦ ¬ Disjoint (S i) (S j)
  have hdep : IsEventDependencyDigraph G.toDigraph A (uniformColoringMeasure (Fin n) x) :=
    isEventDependencyDigraph_uniformColoringMeasure S (fun _ ↦ Set.toFinite _) fun i c₁ c₂ heq ↦ by
      rcases i with e | H'
      · simp only [A, S, Sum.elim_inl, Set.mem_ofPred_eq] at heq ⊢
        exact ⟨fun h u hu v hv ↦ (heq hu).symm.trans ((h u hu v hv).trans (heq hv)),
          fun h u hu v hv ↦ (heq hu).trans ((h u hu v hv).trans (heq hv).symm)⟩
      · dsimp only [A, S, Sum.elim_inr] at heq ⊢
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, heq.image_eq]
  have hS_card : ∀ i : ι, (S i).ncard ≤ m * r := fun i ↦ by
    rcases i with e | ⟨H', _, F, hF, ⟨φ⟩⟩
    · simp only [S, Sum.elim_inl, huH.ncard_eq e.2]
      exact Nat.le_mul_of_pos_left r (by omega)
    · simp only [S, Sum.elim_inr, ← order_def, φ.order_eq]
      obtain ⟨_, _, hle⟩ := finite_and_two_le_size_of_order_ge hr (hℱ_conn F hF) (hℱ_unif F hF)
        (ha.trans (ha_le F hF))
      have h1 : F.size * (r - 1) + 1 ≤ m * (r - 1) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (hm_le F hF)) 1
      have h2 : m * r = m * (r - 1) + m := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, mul_add, mul_one]
      omega
  let N₁Max : ℕ := m * r * d
  let N₂Max : ℕ := 2 * m * 4 ^ (m - 1) * (r * d) ^ m
  have hAdj_inter : ∀ {i j : ι}, G.Adj i j → (S i ∩ S j).Nonempty := fun {i j} hadj ↦ by
    rw [SimpleGraph.fromRel_adj] at hadj
    rcases hadj.2 with h | h <;>
      [exact Set.not_disjoint_iff_nonempty_inter.mp h;
       exact Set.inter_comm _ _ ▸ Set.not_disjoint_iff_nonempty_inter.mp h]
  have hN₁_le : ∀ i : ι, #(Finset.univ.filter fun e : E(H) ↦ G.Adj i (Sum.inl e)) ≤ N₁Max :=
    fun i ↦ card_filter_adj_le_mul (hS_card i) (fun e : E(H) ↦ (e : Set (Fin n)))
      (fun _ hadj ↦ hAdj_inter hadj) fun v _ ↦ card_filter_mem_edge_le hdeg v
  have hJv_card : ∀ (v : Fin n) [DecidablePred fun H' : FIdx ↦ v ∈ V(H'.1)],
      #(Finset.univ.filter fun H' : FIdx ↦ v ∈ V(H'.1)) ≤ 2 * d * (4 * r * d) ^ (m - 1) := by
    intro v _
    let Jv : Finset FIdx := Finset.univ.filter fun H' : FIdx ↦ v ∈ V(H'.1)
    let Mv : Set (Hypergraph (Fin n)) :=
      {K | K.IsSubhypergraph H ∧ K.IsConnected ∧ 2 ≤ K.size ∧ K.size ≤ m ∧ v ∈ V(K)}
    have hsub_fin : Jv.image Subtype.val ⊆ (Set.toFinite Mv).toFinset := fun K hK ↦ by
      obtain ⟨⟨H', hH'sub, F, hF, ⟨φ⟩⟩, hmem, rfl⟩ := Finset.mem_image.mp hK
      obtain ⟨_, hs2, _⟩ := finite_and_two_le_size_of_order_ge hr (hℱ_conn F hF) (hℱ_unif F hF)
        (ha.trans (ha_le F hF))
      exact (Set.Finite.mem_toFinset _).mpr ⟨hH'sub, φ.isConnected_iff.mpr (hℱ_conn F hF),
        φ.size_eq.symm ▸ hs2, φ.size_eq ▸ hm_le F hF, (Finset.mem_filter.mp hmem).2⟩
    calc #Jv = #(Jv.image Subtype.val) :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ #((Set.toFinite Mv).toFinset) := Finset.card_le_card hsub_fin
      _ = Mv.ncard := (Set.ncard_eq_toFinset_card Mv (Set.toFinite Mv)).symm
      _ ≤ 2 * d * (4 * r * d) ^ (m - 1) :=
          ncard_connected_subhypergraphs_mem_le hr hd hm hsub hdeg v
  have hN₂_le : ∀ i : ι, #(Finset.univ.filter fun H' : FIdx ↦ G.Adj i (Sum.inr H')) ≤ N₂Max :=
    fun i ↦ (card_filter_adj_le_mul (hS_card i) (fun H' : FIdx ↦ V(H'.1))
      (fun _ hadj ↦ hAdj_inter hadj) hJv_card).trans_eq (by
        calc (m * r) * (2 * d * (4 * r * d) ^ (m - 1))
            = 2 * m * (4 * (r * d)) ^ (m - 1) * (r * d) := by
                rw [show 4 * r * d = 4 * (r * d) by ring]; ring
          _ = 2 * m * 4 ^ (m - 1) * ((r * d) ^ (m - 1) * (r * d)) := by rw [mul_pow]; ring
          _ = N₂Max := by rw [← pow_succ, show (m - 1) + 1 = m by omega])
  let p₁ : ℝ := (1 / (x : ℝ)) ^ (r - 1)
  let p₂ : ℝ := 2 * (2 / (x : ℝ)) ^ (a - 2)
  have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (N₁Max : ℝ) * (2 * p₁) ≤ 1 / 4 := by
    have hnat := eight_mul_le_generalUpperBound_pow_pred hr hd hm ha ha_ord
    have hreal : (8 : ℝ) * (N₁Max : ℝ) ≤ (x : ℝ) ^ (r - 1) := by
      have hc : ((8 * m * r * d : ℕ) : ℝ) ≤ ((x ^ (r - 1) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      push_cast [N₁Max] at hc ⊢; linarith
    have hrw : (N₁Max : ℝ) * (2 * p₁) = (2 * (N₁Max : ℝ)) / (x : ℝ) ^ (r - 1) := by
      dsimp only [p₁]; rw [one_div_pow]; ring
    rw [hrw, div_le_iff₀ (pow_pos hx_pos (r - 1))]; linarith
  have h2 : (N₂Max : ℝ) * (2 * p₂) ≤ 1 / 4 := by
    have hnat := thirty_two_type_two_le_generalUpperBound_pow ha4 hm hm_ub (r := r) (d := d)
    have hreal : (32 : ℝ) * (m : ℝ) * (4 : ℝ) ^ (m - 1) * (2 : ℝ) ^ (a - 2) *
        ((r * d : ℕ) : ℝ) ^ m ≤ (x : ℝ) ^ (a - 2) := by
      have hc := Nat.cast_le (α := ℝ).mpr hnat; simpa using hc
    have hrw : (N₂Max : ℝ) * (2 * p₂) =
        (8 * (m : ℝ) * (4 : ℝ) ^ (m - 1) * (2 : ℝ) ^ (a - 2) * ((r * d : ℕ) : ℝ) ^ m) /
          (x : ℝ) ^ (a - 2) := by
      dsimp only [N₂Max, p₂]; push_cast; rw [div_pow]; ring
    rw [hrw, div_le_iff₀ (pow_pos hx_pos (a - 2))]; linarith
  obtain ⟨c, hc⟩ := two_type_lll_exists_notMem hdep
    (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hd)
    (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.one_le_pow _ 4 (by omega)))
      (Nat.one_le_pow m (r * d) (by nlinarith)))
    hN₁_le hN₂_le (by positivity) (by positivity)
    (fun e ↦ (uniformColoringMeasure_real_monochromatic (x := x) (Set.toFinite _)
      (huH.ncard_eq e.2) (by omega)).le)
    (fun H' ↦ by
      obtain ⟨_, F, hF, ⟨φ⟩⟩ := H'.2
      have hk : a ≤ V(H'.1).ncard := by rw [← order_def, φ.order_eq]; exact ha_le F hF
      have hp := uniformColoringMeasure_real_ncard_image_le_two (x := x) (Set.toFinite V(H'.1))
        rfl (by omega)
      have h2x_le : 2 / (x : ℝ) ≤ 1 := by
        rw [div_le_one hx_pos]
        have : (8 : ℝ) ≤ (x : ℝ) := Nat.ofNat_le_cast.mpr hx8; linarith
      exact hp.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by positivity) h2x_le (by omega)) (by norm_num)))
    h1 h2
  refine (isKFamilyColorable_iff_fin (by omega : 1 ≤ x)).mpr ⟨c, ?_⟩
  rw [isFamilyColoring_def]
  refine ⟨?_, fun H' hH'sub hiso hbi ↦ ?_⟩
  · rw [isProperColoring_def]; intro e he
    have hnot := hc (Sum.inl ⟨e, he⟩)
    simp only [A, Sum.elim_inl, Set.mem_ofPred_eq] at hnot
    push Not at hnot; exact hnot
  · exact hc (Sum.inr ⟨H', hH'sub, hiso⟩) ((isBicolored_def H' c).mp hbi).2.le

/-- **General `ℱ`-colorability upper bound on `completeUniform r n` subhypergraphs.** For `2 ≤ r`,
`1 ≤ d`, any subhypergraph `H` of `completeUniform r n` with `H.maxDegree ≤ d`, and any nonempty
family `ℱ` of connected `r`-uniform hypergraphs of size at most `m` (`2 ≤ m`) and order at least
`a` (`r + 1 ≤ a`), `H` is `(generalUpperBound r m a d)`-`ℱ`-colorable. -/
theorem isKFamilyColorable_generalUpperBound {U : Type*} {r m a d n : ℕ}
    {ℱ : Set (Hypergraph U)} {H : Hypergraph (Fin n)} (hr : 2 ≤ r) (hd : 1 ≤ d)
    (hsub : H.IsSubhypergraph (completeUniform r n)) (hdeg : H.maxDegree ≤ d)
    (hℱ_ne : ℱ.Nonempty) (hℱ_conn : ∀ F ∈ ℱ, F.IsConnected)
    (hℱ_unif : ∀ F ∈ ℱ, F.IsUniform r) (hm : 2 ≤ m) (hm_le : ∀ F ∈ ℱ, F.size ≤ m)
    (ha : r + 1 ≤ a) (ha_le : ∀ F ∈ ℱ, a ≤ F.order) :
    IsKFamilyColorable H ℱ (generalUpperBound r m a d) := by
  by_cases hcase : 2 * (a - 2) ≤ m
  · have hℱ3 : ∀ F ∈ ℱ, F.IsConnected ∧ 3 ≤ F.order := fun F hF ↦
      ⟨hℱ_conn F hF, by have := ha_le F hF; omega⟩
    exact (isKFamilyColorable_of_isSubhypergraph_completeUniform hr hℱ3 hsub hdeg).mono
      (dist_two_bound_le_generalUpperBound hr hd (by omega) hcase)
  · exact isKFamilyColorable_generalUpperBound_of_lt hr hd hsub hdeg hℱ_ne hℱ_conn hℱ_unif hm
      hm_le ha ha_le (Nat.lt_of_not_ge hcase)

end CoreColorability

/-! ### 5. Carrier transport, headline extremal bounds, and concrete sanity check -/

section HeadlineTheorems

private lemma iso_degree_eq {α β : Type*} {G : Hypergraph α} {K : Hypergraph β} (φ : G.Iso K)
    (x : V(G)) : G.degree x.1 = K.degree (φ.toEquiv x).1 := by
  have hinj : Set.InjOn (mapSet φ.toEquiv) (G.incEdges x.1) := fun e₁ he₁ e₂ he₂ heq ↦ by
    have hs₁ := G.subset_vertexSet_of_mem_edgeSet he₁.1
    have hs₂ := G.subset_vertexSet_of_mem_edgeSet he₂.1
    rw [← mapSet_symm_mapSet φ.toEquiv hs₁, ← mapSet_symm_mapSet φ.toEquiv hs₂, heq]
  have himg : mapSet φ.toEquiv '' G.incEdges x.1 = K.incEdges (φ.toEquiv x).1 := by
    ext g; simp only [Set.mem_image, mem_incEdges_iff]
    constructor
    · rintro ⟨f, ⟨hfE, hxf⟩, rfl⟩
      exact ⟨φ.map_edgeSet ▸ Set.mem_image_of_mem _ hfE, (val_mem_mapSet_iff φ.toEquiv x).mpr hxf⟩
    · rintro ⟨hgE, hxg⟩
      rw [← φ.map_edgeSet] at hgE
      obtain ⟨f, hfE, rfl⟩ := hgE
      exact ⟨f, ⟨hfE, (val_mem_mapSet_iff φ.toEquiv x).mp hxg⟩, rfl⟩
  rw [degree_def, degree_def, ← himg, hinj.ncard_image]

private lemma iso_maxDegree_eq {α β : Type*} {G : Hypergraph α} {K : Hypergraph β} (φ : G.Iso K) :
    G.maxDegree = K.maxDegree := by
  have himg : G.degree '' V(G) = K.degree '' V(K) := by
    ext k; simp only [Set.mem_image]
    refine ⟨fun ⟨u, hu, hk⟩ ↦ ⟨(φ.toEquiv ⟨u, hu⟩).1, (φ.toEquiv ⟨u, hu⟩).2,
      (iso_degree_eq φ ⟨u, hu⟩).symm.trans hk⟩, fun ⟨w, hw, hk⟩ ↦ ?_⟩
    let x := φ.toEquiv.symm ⟨w, hw⟩
    refine ⟨x.1, x.2, ?_⟩
    have hval : (φ.toEquiv x).1 = w := congrArg Subtype.val (φ.toEquiv.apply_symm_apply ⟨w, hw⟩)
    rw [iso_degree_eq φ x, hval, hk]
  rw [maxDegree_def, maxDegree_def, himg]

private lemma iso_isKFamilyColorable {α β U : Type*} {G : Hypergraph α} {K : Hypergraph β}
    {ℱ : Set (Hypergraph U)} {k : ℕ} (φ : G.Iso K) (hK : IsKFamilyColorable K ℱ k) :
    IsKFamilyColorable G ℱ k := by
  classical
  obtain ⟨cK, hlt, hcK⟩ := (isKFamilyColorable_def K ℱ k).mp hK
  rw [isFamilyColoring_def] at hcK
  let cG : α → ℕ := fun v ↦ if hv : v ∈ V(G) then cK (φ.toEquiv ⟨v, hv⟩).1 else 0
  refine (isKFamilyColorable_def G ℱ k).mpr ⟨cG, fun v hv ↦ ?_, ?_⟩
  · simp only [cG, hv, ↓reduceDIte]; exact hlt _ (φ.toEquiv ⟨v, hv⟩).2
  · rw [isFamilyColoring_def]
    refine ⟨?_, fun G' hG'sub ⟨F, hF, ⟨ψ⟩⟩ hbi ↦ ?_⟩
    · rw [isProperColoring_def]; intro f hf
      have hfK : mapSet φ.toEquiv f ∈ E(K) := φ.map_edgeSet ▸ Set.mem_image_of_mem _ hf
      obtain ⟨u', hu', v', hv', huv'⟩ := (isProperColoring_def K cK).mp hcK.1 _ hfK
      obtain ⟨xu, hxu, rfl⟩ := (mem_mapSet_iff φ.toEquiv).mp hu'
      obtain ⟨xv, hxv, rfl⟩ := (mem_mapSet_iff φ.toEquiv).mp hv'
      refine ⟨xu.1, hxu, xv.1, hxv, ?_⟩
      simp only [cG, xu.2, xv.2, ↓reduceDIte]; exact huv'
    · let K' : Hypergraph β :=
        { vertexSet := mapSet φ.toEquiv V(G')
          edgeSet := mapSet φ.toEquiv '' E(G')
          subset_vertexSet_of_mem_edgeSet' := by
            rintro _ ⟨f, hf, rfl⟩ z hz
            obtain ⟨x, hxf, rfl⟩ := (mem_mapSet_iff φ.toEquiv).mp hz
            exact (mem_mapSet_iff φ.toEquiv).mpr
              ⟨x, G'.mem_vertexSet_of_mem_edgeSet hf hxf, rfl⟩ }
      have hK'sub : K'.IsSubhypergraph K := isSubhypergraph_iff.mpr
        ⟨mapSet_subset_vertexSet φ.toEquiv V(G'), by
          rw [← φ.map_edgeSet]; exact Set.image_mono (isSubhypergraph_iff.mp hG'sub).2⟩
      have hVsub : V(G') ⊆ V(G) := (isSubhypergraph_iff.mp hG'sub).1
      let eqv' : V(G') ≃ V(K') :=
        { toFun := fun x ↦ ⟨(φ.toEquiv ⟨x.1, hVsub x.2⟩).1,
            (mem_mapSet_iff φ.toEquiv).mpr ⟨⟨x.1, hVsub x.2⟩, x.2, rfl⟩⟩
          invFun := fun y ↦
            let x := φ.toEquiv.symm ⟨y.1, mapSet_subset_vertexSet φ.toEquiv V(G') y.2⟩
            ⟨x.1, by
              obtain ⟨x', hx', hx_eq⟩ := (mem_mapSet_iff φ.toEquiv).mp y.2
              have hxx' : x = x' := φ.toEquiv.symm_apply_eq.mpr (Subtype.ext hx_eq.symm)
              exact hxx' ▸ hx'⟩
          left_inv := fun x ↦ by
            ext; dsimp only
            exact congrArg Subtype.val (φ.toEquiv.symm_apply_apply ⟨x.1, hVsub x.2⟩)
          right_inv := fun y ↦ by
            ext; dsimp only
            exact congrArg Subtype.val
              (φ.toEquiv.apply_symm_apply ⟨y.1, mapSet_subset_vertexSet φ.toEquiv V(G') y.2⟩) }
      have hmap_eq : ∀ s : Set α, s ⊆ V(G') → mapSet eqv' s = mapSet φ.toEquiv s :=
        fun s hs ↦ by
          ext z; simp only [mem_mapSet_iff, eqv', Equiv.coe_fn_mk]
          exact ⟨fun ⟨x, hxs, hzx⟩ ↦ ⟨⟨x.1, hVsub x.2⟩, hxs, hzx⟩,
            fun ⟨x, hxs, hzx⟩ ↦ ⟨⟨x.1, hs hxs⟩, hxs, hzx⟩⟩
      let θ : G'.Iso K' :=
        { toEquiv := eqv'
          map_edgeSet' := Set.image_congr fun f hf ↦
            hmap_eq f (G'.subset_vertexSet_of_mem_edgeSet hf) }
      have hcompat : ∀ v : V(G'), cG v.1 = cK (θ.toEquiv v).1 := fun v ↦ by
        simp [cG, hVsub v.2, θ, eqv']
      exact hcK.2 hK'sub ⟨F, hF, ⟨θ.symm.trans ψ⟩⟩ ((Iso.isBicolored_iff θ hcompat).mp hbi)

/-- **General `ℱ`-colorability upper bound for arbitrary finite `r`-uniform hypergraphs.** For
`2 ≤ r`, `1 ≤ d`, any `r`-uniform hypergraph `H : Hypergraph V` with finite vertex set `V(H)` and
`H.maxDegree ≤ d`, and any nonempty family `ℱ` of connected `r`-uniform hypergraphs of size at
most `m` (`2 ≤ m`) and order at least `a` (`r + 1 ≤ a`), `H` is
`(generalUpperBound r m a d)`-`ℱ`-colorable. -/
theorem isKFamilyColorable_generalUpperBound_of_isUniform {V U : Type*} {r m a d : ℕ}
    {ℱ : Set (Hypergraph U)} {H : Hypergraph V} (hr : 2 ≤ r) (hd : 1 ≤ d)
    (hV : V(H).Finite) (hu : H.IsUniform r) (hdeg : H.maxDegree ≤ d)
    (hℱ_ne : ℱ.Nonempty) (hℱ_conn : ∀ F ∈ ℱ, F.IsConnected)
    (hℱ_unif : ∀ F ∈ ℱ, F.IsUniform r) (hm : 2 ≤ m) (hm_le : ∀ F ∈ ℱ, F.size ≤ m)
    (ha : r + 1 ≤ a) (ha_le : ∀ F ∈ ℱ, a ≤ F.order) :
    IsKFamilyColorable H ℱ (generalUpperBound r m a d) := by
  let e := hV.equivFin
  let H₀ := H.transportToUniv e
  let φ : H.Iso H₀ := H.transportToUnivIso e
  have hu₀ : H₀.IsUniform r := φ.isUniform hu
  have hsub₀ : H₀.IsSubhypergraph (completeUniform r _) := isSubhypergraph_iff.mpr
    ⟨by rw [completeUniform_vertexSet]; exact Set.subset_univ _,
     fun f hf ↦ mem_completeUniform_edgeSet_iff.mpr (hu₀.ncard_eq hf)⟩
  have hdeg₀ : H₀.maxDegree ≤ d := (iso_maxDegree_eq φ).symm.trans_le hdeg
  exact iso_isKFamilyColorable φ
    (isKFamilyColorable_generalUpperBound hr hd hsub₀ hdeg₀ hℱ_ne hℱ_conn hℱ_unif hm hm_le ha
      ha_le)

/-- **General `ℱ`-chromatic number upper bound for arbitrary finite `r`-uniform hypergraphs.**
For `2 ≤ r`, `1 ≤ d`, any finite `r`-uniform hypergraph `H : Hypergraph V` with `H.maxDegree ≤ d`,
and any nonempty family `ℱ` of connected `r`-uniform hypergraphs of size at most `m` (`2 ≤ m`) and
order at least `a` (`r + 1 ≤ a`), `familyChromaticNumber H ℱ ≤ generalUpperBound r m a d`. -/
theorem familyChromaticNumber_le_generalUpperBound {V U : Type*} {r m a d : ℕ}
    {ℱ : Set (Hypergraph U)} {H : Hypergraph V} (hr : 2 ≤ r) (hd : 1 ≤ d)
    (hV : V(H).Finite) (hu : H.IsUniform r) (hdeg : H.maxDegree ≤ d)
    (hℱ_ne : ℱ.Nonempty) (hℱ_conn : ∀ F ∈ ℱ, F.IsConnected)
    (hℱ_unif : ∀ F ∈ ℱ, F.IsUniform r) (hm : 2 ≤ m) (hm_le : ∀ F ∈ ℱ, F.size ≤ m)
    (ha : r + 1 ≤ a) (ha_le : ∀ F ∈ ℱ, a ≤ F.order) :
    familyChromaticNumber H ℱ ≤ generalUpperBound r m a d :=
  familyChromaticNumber_le (isKFamilyColorable_generalUpperBound_of_isUniform hr hd hV hu hdeg
    hℱ_ne hℱ_conn hℱ_unif hm hm_le ha ha_le)

/-- **Extremal `ℱ`-chromatic number upper bound (inequality-bound form).** For `2 ≤ r`, `1 ≤ d`,
and any nonempty family `ℱ` of connected `r`-uniform hypergraphs with `∀ F ∈ ℱ, F.size ≤ m`
(`2 ≤ m`) and `∀ F ∈ ℱ, a ≤ F.order` (`r + 1 ≤ a`),
`maxFamilyChromaticNumber r ℱ d ≤ generalUpperBound r m a d`. -/
theorem maxFamilyChromaticNumber_le_generalUpperBound {U : Type*} {r m a d : ℕ}
    {ℱ : Set (Hypergraph U)} (hr : 2 ≤ r) (hd : 1 ≤ d)
    (hℱ_ne : ℱ.Nonempty) (hℱ_conn : ∀ F ∈ ℱ, F.IsConnected)
    (hℱ_unif : ∀ F ∈ ℱ, F.IsUniform r) (hm : 2 ≤ m) (hm_le : ∀ F ∈ ℱ, F.size ≤ m)
    (ha : r + 1 ≤ a) (ha_le : ∀ F ∈ ℱ, a ≤ F.order) :
    maxFamilyChromaticNumber r ℱ d ≤ generalUpperBound r m a d := by
  have hℱ3 : ∀ F ∈ ℱ, F.IsConnected ∧ 3 ≤ F.order := fun F hF ↦
    ⟨hℱ_conn F hF, by have := ha_le F hF; omega⟩
  obtain ⟨n, H, hsub, hdeg, heq⟩ := exists_maxFamilyChromaticNumber_eq hr hℱ3 d
  rw [← heq]
  exact familyChromaticNumber_le (isKFamilyColorable_generalUpperBound hr hd hsub hdeg.le
    hℱ_ne hℱ_conn hℱ_unif hm hm_le ha ha_le)

/-- **Extremal `ℱ`-chromatic number upper bound (`IsGreatest` / `IsLeast` form).** For `2 ≤ r`,
`1 ≤ d`, and a family `ℱ` of connected `r`-uniform hypergraphs with maximum hyperedge count
`2 ≤ m` (`IsGreatest (Hypergraph.size '' ℱ) m`) and minimum vertex count `r + 1 ≤ a`
(`IsLeast (Hypergraph.order '' ℱ) a`),
`maxFamilyChromaticNumber r ℱ d ≤ generalUpperBound r m a d`. -/
theorem maxFamilyChromaticNumber_le_of_isGreatest_isLeast {U : Type*} {r m a d : ℕ}
    {ℱ : Set (Hypergraph U)} (hr : 2 ≤ r) (hd : 1 ≤ d)
    (hℱ_conn : ∀ F ∈ ℱ, F.IsConnected) (hℱ_unif : ∀ F ∈ ℱ, F.IsUniform r)
    (hm : 2 ≤ m) (hm_max : IsGreatest (Hypergraph.size '' ℱ) m)
    (ha : r + 1 ≤ a) (ha_min : IsLeast (Hypergraph.order '' ℱ) a) :
    maxFamilyChromaticNumber r ℱ d ≤ generalUpperBound r m a d := by
  obtain ⟨F₀, hF₀, -⟩ := hm_max.1
  exact maxFamilyChromaticNumber_le_generalUpperBound hr hd ⟨F₀, hF₀⟩ hℱ_conn hℱ_unif hm
    (fun F hF ↦ hm_max.2 (Set.mem_image_of_mem Hypergraph.size hF)) ha
    (fun F hF ↦ ha_min.2 (Set.mem_image_of_mem Hypergraph.order hF))

/-- Exact evaluation `generalUpperBound 3 3 5 4 = 726` at `r = 3, m = 3, a = 5, d = 4`. -/
theorem generalUpperBound_three_three_five_four : generalUpperBound 3 3 5 4 = 726 := by
  rw [generalUpperBound_def]
  set B : ℝ := (2 : ℝ) ^ (3 * 5 - 2) * ((3 : ℕ) : ℝ) ^ min 3 (5 - 1) * ((3 * 4 : ℕ) : ℝ) ^ 3
  have hB : B = 382205952 := by norm_num [B]
  have hexp : (1 : ℝ) / (((5 : ℕ) : ℝ) - 2) = 1 / 3 := by norm_num
  have hle : B ^ (1 / 3 : ℝ) ≤ (726 : ℝ) := by
    have h726 : B ≤ (726 : ℝ) ^ (3 : ℕ) := by rw [hB]; norm_num
    calc B ^ (1 / 3 : ℝ) ≤ ((726 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (by rw [hB]; norm_num) h726 (by norm_num)
      _ = 726 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hgt : (725 : ℝ) < B ^ (1 / 3 : ℝ) := by
    have h725 : (725 : ℝ) ^ (3 : ℕ) < B := by rw [hB]; norm_num
    calc (725 : ℝ) = ((725 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ < B ^ (1 / 3 : ℝ) := Real.rpow_lt_rpow (by norm_num) h725 (by norm_num)
  change Nat.ceil (B ^ ((1 : ℝ) / (((5 : ℕ) : ℝ) - 2))) = 726
  rw [hexp]
  exact le_antisymm (Nat.ceil_le.mpr hle) (Nat.lt_ceil.mpr hgt)

/-- Concrete intended-domain instantiation of `maxFamilyChromaticNumber_le_of_isGreatest_isLeast`
on the singleton balanced-triangle family `{balancedTriangle 3}` at `r = 3, m = 3, a = 5, d = 4`. -/
theorem maxFamilyChromaticNumber_singleton_balancedTriangle_three_le :
    maxFamilyChromaticNumber 3 {balancedTriangle 3} 4 ≤ generalUpperBound 3 3 5 4 := by
  refine maxFamilyChromaticNumber_le_of_isGreatest_isLeast (by decide) (by decide) ?_ ?_
    (by decide) ?_ (by decide) ?_
  · rintro F rfl; exact isConnected_balancedTriangle (by decide)
  · rintro F rfl; exact isUniform_balancedTriangle (by decide)
  · rw [Set.image_singleton, balancedTriangle_size (by decide)]
    exact isGreatest_singleton
  · rw [Set.image_singleton, balancedTriangle_order]
    exact isLeast_singleton

end HeadlineTheorems

end Papers.arxiv_2607_06082
