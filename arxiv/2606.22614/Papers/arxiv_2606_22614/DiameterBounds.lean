module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chakshu Gupta, "Height functions on the $m
   \times n$ Miura-ori flip graph: degree sequence and diameter", arXiv:2606.22614,
   https://arxiv.org/abs/2606.22614. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22614.Defs
public import Mathlib.Combinatorics.SimpleGraph.Diam

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Flip-Graph Distance, 1-Lipschitz Reduction, and Diameter Lower Bounds

This module formalizes the distance formula, the $1$-Lipschitz reduction of the diameter upper
bound, and the lower bound and four closed-form specializations of $D(m, n)$ on the height-flip
graph `Combinatorics.Grid.heightFlipGraph` under standard Lean axioms.

## Main declarations

- **Halved difference and distance formula**: `Papers.«arxiv-2606.22614».halvedDiff`,
  `Papers.«arxiv-2606.22614».isIntOneLipschitz_halvedDiff`,
  `Papers.«arxiv-2606.22614».dist_heightFlipGraph_eq_l1MedianDisp_halvedDiff`.
- **Diameter reduction**: `Papers.«arxiv-2606.22614».maxLipschitzDisp`,
  `Papers.«arxiv-2606.22614».ediam_heightFlipGraph_ne_top`,
  `Papers.«arxiv-2606.22614».dist_heightFlipGraph_le_diam`,
  `Papers.«arxiv-2606.22614».diam_heightFlipGraph_eq_sup_realizable`,
  `Papers.«arxiv-2606.22614».diam_heightFlipGraph_le_maxLipschitzDisp`,
  `Papers.«arxiv-2606.22614».diam_heightFlipGraph_le_of_forall_lipschitz`.
- **Diameter lower bound and closed forms**:
  `Papers.«arxiv-2606.22614».dist_heightFlipGraph_standard_neg`,
  `Papers.«arxiv-2606.22614».diagDispSum_le_diam_heightFlipGraph`,
  `Papers.«arxiv-2606.22614».diagDispSum_two_left`,
  `Papers.«arxiv-2606.22614».diagDispSum_three_left`,
  `Papers.«arxiv-2606.22614».diagDispSum_four_left`,
  `Papers.«arxiv-2606.22614».diagDispSum_diag`.

## Source correspondence

- `main.tex` (`arXiv:2606.22614v2`, Section 4):
  - Equation (3): `dist_heightFlipGraph_eq_l1MedianDisp_halvedDiff`.
  - Theorem 4.1: `dist_heightFlipGraph_standard_neg`,
    `diagDispSum_le_diam_heightFlipGraph`, `diagDispSum_two_left`, `diagDispSum_three_left`,
    `diagDispSum_four_left`, `diagDispSum_diag`.
  - Proposition 4.2: `isIntOneLipschitz_halvedDiff`,
    `diam_heightFlipGraph_eq_sup_realizable`, `diam_heightFlipGraph_le_maxLipschitzDisp`.
-/

public section

namespace Papers.arxiv_2606_22614

open Combinatorics.Grid

section DistanceAndReduction

/-- The halved height difference $\phi(v) = (h'(v) - h(v)) / 2$ between two origin-normalized
grid height functions $h, h' \in \mathrm{Combinatorics.Grid.RectGridHeightFn}$ $m$ $n$. -/
def halvedDiff {m n : ℕ} (h h' : RectGridHeightFn m n) (v : Fin m × Fin n) : ℤ :=
  (h' v - h v) / 2

/-- Definitional expansion of `halvedDiff`. -/
lemma halvedDiff_def {m n : ℕ} (h h' : RectGridHeightFn m n) :
    halvedDiff h h' = fun v ↦ (h' v - h v) / 2 := by rfl

/-- Pointwise evaluation of `halvedDiff`. -/
@[simp] lemma halvedDiff_apply {m n : ℕ} (h h' : RectGridHeightFn m n) (v : Fin m × Fin n) :
    halvedDiff h h' v = (h' v - h v) / 2 := by rfl

/-- Doubling `halvedDiff` $h$ $h'$ recovers the exact pointwise difference $h' - h$. -/
lemma two_mul_halvedDiff {m n : ℕ} (h h' : RectGridHeightFn m n) (v : Fin m × Fin n) :
    2 * halvedDiff h h' v = h' v - h v := by
  obtain ⟨k, hk⟩ := h.even_sub h' v
  rw [halvedDiff_apply]
  omega

/-- The halved difference between any two grid height functions is integer $1$-Lipschitz. -/
theorem isIntOneLipschitz_halvedDiff {m n : ℕ} (h h' : RectGridHeightFn m n) :
    IsIntOneLipschitz (halvedDiff h h') := by
  rw [isIntOneLipschitz_iff]
  intro u v huv
  have hu := two_mul_halvedDiff h h' u
  have hv := two_mul_halvedDiff h h' v
  have h1 := isHeightFn_iff.mp h.isHeight huv
  have h2 := isHeightFn_iff.mp h'.isHeight huv
  omega

/-- **Distance Formula**: shortest-path distance in `Combinatorics.Grid.heightFlipGraph` $m$ $n$
equals `Combinatorics.Grid.l1MedianDisp` of `halvedDiff` $h$ $h'$. -/
theorem dist_heightFlipGraph_eq_l1MedianDisp_halvedDiff {m n : ℕ}
    (h h' : RectGridHeightFn m n) :
    (heightFlipGraph m n).dist h h' = l1MedianDisp (halvedDiff h h') := by
  have htwo := two_mul_dist_heightFlipGraph h h'
  have hev := l1MedianDisp_two_mul_of_even (h.even_sub h')
  rw [← halvedDiff_def] at hev
  omega

/-- The extended diameter of `Combinatorics.Grid.heightFlipGraph` $m$ $n$ is finite. -/
lemma ediam_heightFlipGraph_ne_top (m n : ℕ) : (heightFlipGraph m n).ediam ≠ ⊤ :=
  SimpleGraph.connected_iff_ediam_ne_top.mp (heightFlipGraph_connected m n)

/-- Every pairwise distance in `Combinatorics.Grid.heightFlipGraph` $m$ $n$ is at most its
diameter. -/
lemma dist_heightFlipGraph_le_diam {m n : ℕ} (h h' : RectGridHeightFn m n) :
    (heightFlipGraph m n).dist h h' ≤ (heightFlipGraph m n).diam :=
  SimpleGraph.dist_le_diam (ediam_heightFlipGraph_ne_top m n)

private lemma isIntOneLipschitz_zero (m n : ℕ) :
    IsIntOneLipschitz (fun _ : Fin m × Fin n ↦ (0 : ℤ)) := by
  rw [isIntOneLipschitz_iff]
  intro _ _ _
  simp

private lemma l1MedianDisp_le_of_isIntOneLipschitz {m n : ℕ} {φ : Fin m × Fin n → ℤ}
    (hφ : IsIntOneLipschitz φ) : l1MedianDisp φ ≤ m * n * (m + n) := by
  by_cases hpos : 0 < m ∧ 0 < n
  · obtain ⟨hm, hn⟩ := hpos
    refine (l1MedianDisp_le φ (φ (⟨0, hm⟩, ⟨0, hn⟩))).trans ?_
    calc
      ∑ v : Fin m × Fin n, (φ v - φ (⟨0, hm⟩, ⟨0, hn⟩)).natAbs
          ≤ ∑ _ : Fin m × Fin n, (m + n) := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            have hdist := hφ.natAbs_sub_le_dist v (⟨0, hm⟩, ⟨0, hn⟩)
            rw [rectGridDist_def] at hdist
            have h1 := v.1.isLt
            have h2 := v.2.isLt
            omega
      _ = m * n * (m + n) := by simp
  · have hemp : IsEmpty (Fin m × Fin n) := by
      rcases not_and_or.mp hpos with hm | hn
      · have h0 : m = 0 := by omega
        subst h0; infer_instance
      · have h0 : n = 0 := by omega
        subst h0; infer_instance
    have hdisp0 : l1MedianDisp φ = 0 :=
      Nat.eq_zero_of_le_zero ((l1MedianDisp_le φ 0).trans_eq (by simp [Finset.univ_eq_empty]))
    omega

/-- The maximum $\ell_1$ median dispersion among all integer $1$-Lipschitz functions on
$\mathrm{Fin}\,m \times \mathrm{Fin}\,n$. -/
noncomputable def maxLipschitzDisp (m n : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ φ : Fin m × Fin n → ℤ, IsIntOneLipschitz φ ∧ l1MedianDisp φ = d}

/-- Definitional expansion of `maxLipschitzDisp`. -/
lemma maxLipschitzDisp_def (m n : ℕ) :
    maxLipschitzDisp m n =
      sSup {d : ℕ | ∃ φ : Fin m × Fin n → ℤ, IsIntOneLipschitz φ ∧ l1MedianDisp φ = d} := by
  rfl

/-- The set of median dispersions of integer $1$-Lipschitz grid functions is bounded above. -/
lemma bddAbove_lipschitzDisp (m n : ℕ) :
    BddAbove {d : ℕ | ∃ φ : Fin m × Fin n → ℤ, IsIntOneLipschitz φ ∧ l1MedianDisp φ = d} :=
  ⟨m * n * (m + n), by rintro d ⟨φ, hφ, rfl⟩; exact l1MedianDisp_le_of_isIntOneLipschitz hφ⟩

/-- The set of median dispersions of integer $1$-Lipschitz grid functions is nonempty. -/
lemma nonempty_lipschitzDisp (m n : ℕ) :
    {d : ℕ | ∃ φ : Fin m × Fin n → ℤ, IsIntOneLipschitz φ ∧ l1MedianDisp φ = d}.Nonempty :=
  ⟨0, fun _ ↦ 0, isIntOneLipschitz_zero m n, l1MedianDisp_const 0⟩

/-- `maxLipschitzDisp` $m$ $n$ is attained by an integer $1$-Lipschitz function on
$\mathrm{Fin}\,m \times \mathrm{Fin}\,n$. -/
theorem exists_maxLipschitzDisp_eq (m n : ℕ) :
    ∃ φ : Fin m × Fin n → ℤ, IsIntOneLipschitz φ ∧ l1MedianDisp φ = maxLipschitzDisp m n :=
  Nat.sSup_mem (nonempty_lipschitzDisp m n) (bddAbove_lipschitzDisp m n)

/-- Every integer $1$-Lipschitz function has median dispersion at most `maxLipschitzDisp`. -/
lemma l1MedianDisp_le_maxLipschitzDisp {m n : ℕ} {φ : Fin m × Fin n → ℤ}
    (hφ : IsIntOneLipschitz φ) : l1MedianDisp φ ≤ maxLipschitzDisp m n :=
  le_csSup (bddAbove_lipschitzDisp m n) ⟨φ, hφ, rfl⟩

/-- If every integer $1$-Lipschitz function has median dispersion at most $B$, then
`maxLipschitzDisp` $m$ $n \le B$. -/
lemma maxLipschitzDisp_le_of_forall {m n B : ℕ}
    (hB : ∀ φ : Fin m × Fin n → ℤ, IsIntOneLipschitz φ → l1MedianDisp φ ≤ B) :
    maxLipschitzDisp m n ≤ B :=
  csSup_le (nonempty_lipschitzDisp m n) (by rintro d ⟨φ, hφ, rfl⟩; exact hB φ hφ)

/-- **Diameter as Supremum over Realizable Differences**: the diameter of
`Combinatorics.Grid.heightFlipGraph` $m$ $n$ equals the supremum of `l1MedianDisp` over all
realizable halved height differences. -/
theorem diam_heightFlipGraph_eq_sup_realizable (m n : ℕ) :
    (heightFlipGraph m n).diam =
      sSup {d : ℕ | ∃ h h' : RectGridHeightFn m n, l1MedianDisp (halvedDiff h h') = d} := by
  let S : Set ℕ := {d : ℕ | ∃ h h' : RectGridHeightFn m n, l1MedianDisp (halvedDiff h h') = d}
  have hbdd : BddAbove S := ⟨(heightFlipGraph m n).diam, by
    rintro d ⟨h, h', rfl⟩
    rw [← dist_heightFlipGraph_eq_l1MedianDisp_halvedDiff h h']
    exact dist_heightFlipGraph_le_diam h h'⟩
  have hne : S.Nonempty := ⟨_, RectGridHeightFn.standard m n, RectGridHeightFn.standard m n, rfl⟩
  obtain ⟨h₀, h₁, hdiam⟩ := (heightFlipGraph m n).exists_dist_eq_diam
  apply le_antisymm
  · rw [← hdiam, dist_heightFlipGraph_eq_l1MedianDisp_halvedDiff h₀ h₁]
    exact le_csSup hbdd ⟨h₀, h₁, rfl⟩
  · refine csSup_le hne ?_
    rintro d ⟨h, h', rfl⟩
    rw [← dist_heightFlipGraph_eq_l1MedianDisp_halvedDiff h h']
    exact dist_heightFlipGraph_le_diam h h'

/-- **Reduction Upper Bound**: the diameter of `Combinatorics.Grid.heightFlipGraph` $m$ $n$ is at
most `maxLipschitzDisp` $m$ $n$. -/
theorem diam_heightFlipGraph_le_maxLipschitzDisp (m n : ℕ) :
    (heightFlipGraph m n).diam ≤ maxLipschitzDisp m n := by
  rw [diam_heightFlipGraph_eq_sup_realizable]
  refine csSup_le
    ⟨_, RectGridHeightFn.standard m n, RectGridHeightFn.standard m n, rfl⟩ ?_
  rintro d ⟨h, h', rfl⟩
  exact l1MedianDisp_le_maxLipschitzDisp (isIntOneLipschitz_halvedDiff h h')

/-- Any uniform upper bound on `Combinatorics.Grid.l1MedianDisp` over all integer $1$-Lipschitz
functions on $\mathrm{Fin}\,m \times \mathrm{Fin}\,n$ bounds the diameter of
`Combinatorics.Grid.heightFlipGraph` $m$ $n$. -/
theorem diam_heightFlipGraph_le_of_forall_lipschitz {m n B : ℕ}
    (hB : ∀ φ : Fin m × Fin n → ℤ, IsIntOneLipschitz φ → l1MedianDisp φ ≤ B) :
    (heightFlipGraph m n).diam ≤ B :=
  (diam_heightFlipGraph_le_maxLipschitzDisp m n).trans (maxLipschitzDisp_le_of_forall hB)

end DistanceAndReduction

section DiameterLowerBoundAndClosedForms

/-- **Opposite Corner-Gradient Distance**: the standard gradient $(i, j) \mapsto i + j$ and its
negation have flip distance equal to `diagDispSum` $m$ $n$. -/
theorem dist_heightFlipGraph_standard_neg (m n : ℕ) :
    (heightFlipGraph m n).dist (RectGridHeightFn.standard m n) (-RectGridHeightFn.standard m n) =
      diagDispSum m n := by
  rw [dist_heightFlipGraph_eq_l1MedianDisp_halvedDiff]
  have heq : halvedDiff (RectGridHeightFn.standard m n) (-RectGridHeightFn.standard m n) =
      fun v ↦ -(RectGridHeightFn.standard m n v) := by
    ext v
    rw [halvedDiff_apply, RectGridHeightFn.neg_apply]
    omega
  rw [heq, l1MedianDisp_neg, diagDispSum_def]

/-- **Diameter Lower Bound**: `diagDispSum` $m$ $n$ bounds the diameter of
`Combinatorics.Grid.heightFlipGraph` $m$ $n$ from below for all $m, n \in \mathbb{N}$. -/
theorem diagDispSum_le_diam_heightFlipGraph (m n : ℕ) :
    diagDispSum m n ≤ (heightFlipGraph m n).diam := by
  rw [← dist_heightFlipGraph_standard_neg m n]
  exact dist_heightFlipGraph_le_diam _ _

private def diagCount (m n k : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Fin m × Fin n ↦ (p.1 : ℕ) + p.2 ≤ k).card

private lemma diagDispSum_eq_sum_range {m n : ℕ} (_ : 0 < m) (_ : 0 < n) :
    diagDispSum m n =
      ∑ k ∈ Finset.range (m + n - 1),
        min (diagCount m n k) (m * n - diagCount m n k) := by
  rw [diagDispSum_def]
  have hbound : ∀ v : Fin m × Fin n,
      (0 : ℤ) ≤ RectGridHeightFn.standard m n v ∧
        (RectGridHeightFn.standard m n v : ℤ) ≤ (m : ℤ) + n - 1 := by
    intro v
    rw [RectGridHeightFn.standard_apply]
    have h1 := v.1.isLt
    have h2 := v.2.isLt
    omega
  rw [l1MedianDisp_eq_sum_levelCrossing (RectGridHeightFn.standard m n) hbound]
  have hcard : Fintype.card (Fin m × Fin n) = m * n := by simp
  rw [hcard]
  refine Finset.sum_bij (fun ℓ _ ↦ ℓ.toNat) ?_ ?_ ?_ ?_
  · intro ℓ hℓ
    rw [Finset.mem_Ico] at hℓ
    exact Finset.mem_range.mpr (by omega)
  · intro a ha b hb hab
    rw [Finset.mem_Ico] at ha hb
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    refine ⟨(k : ℤ), Finset.mem_Ico.mpr ⟨Int.natCast_nonneg k, by omega⟩, Int.toNat_natCast k⟩
  · intro ℓ hℓ
    rw [Finset.mem_Ico] at hℓ
    have hfilt : (Finset.univ.filter fun v : Fin m × Fin n ↦
        RectGridHeightFn.standard m n v ≤ ℓ) =
        (Finset.univ.filter fun v : Fin m × Fin n ↦ (v.1 : ℕ) + v.2 ≤ ℓ.toNat) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, RectGridHeightFn.standard_apply]
      omega
    dsimp only [diagCount]
    rw [hfilt]

private lemma diagCount_eq_sum_fin (m n k : ℕ) :
    diagCount m n k = ∑ i : Fin m, min (k + 1 - i.1) n := by
  dsimp only [diagCount]
  have hpart :
      (Finset.univ.filter fun p : Fin m × Fin n ↦ (p.1 : ℕ) + p.2 ≤ k).card =
        ∑ i : Fin m, (Finset.univ.filter fun j : Fin n ↦ i.1 + j.1 ≤ k).card := by
    have hsum :
        (Finset.univ.filter fun p : Fin m × Fin n ↦ (p.1 : ℕ) + p.2 ≤ k).card =
          ∑ p : Fin m × Fin n, if (p.1 : ℕ) + p.2 ≤ k then 1 else 0 :=
      Finset.card_filter _ _
    rw [hsum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_filter]
  rw [hpart]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfilt : (Finset.univ.filter fun j : Fin n ↦ i.1 + j.1 ≤ k) =
      Finset.univ.filter fun j : Fin n ↦ j.1 < min (k + 1 - i.1) n := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hj := j.isLt
    omega
  rw [hfilt]
  refine Finset.card_eq_of_bijective
    (fun r hr ↦ (⟨r, lt_of_lt_of_le hr (min_le_right _ _)⟩ : Fin n)) ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter] at hj
    exact ⟨j.1, hj.2, Fin.ext rfl⟩
  · intro r hr
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hr⟩
  · intro r₁ r₂ _ _ h
    exact congrArg Fin.val h

private lemma sum_two_mul_add_one (q : ℕ) :
    ∑ k ∈ Finset.range q, (2 * k + 1) = q ^ 2 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma three_mul_sum_min_eq (n : ℕ) :
    3 * ∑ k ∈ Finset.range n, min k (n - k) = 3 * n ^ 2 / 4 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | n + 2 =>
      have hrec : ∑ k ∈ Finset.range (n + 2), min k (n + 2 - k) =
          (∑ k ∈ Finset.range n, min k (n - k)) + n + 1 := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [Nat.sub_zero, zero_le, min_eq_left]
        have hcongr : ∑ x ∈ Finset.range n, min (x + 1) (n + 2 - (x + 1)) =
            ∑ x ∈ Finset.range n, (min x (n - x) + 1) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [Finset.mem_range] at hx
          omega
        have hlast : min (n + 1) (n + 2 - (n + 1)) = 1 := by omega
        rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
          mul_one, hlast, add_zero]
      have hih := ih n (by omega)
      rw [hrec]
      rcases Nat.even_or_odd n with ⟨q, hq⟩ | ⟨q, hq⟩
      · subst hq
        have h1 : 3 * (q + q) ^ 2 / 4 = 3 * q ^ 2 := by
          have : 3 * (q + q) ^ 2 = 4 * (3 * q ^ 2) := by ring
          omega
        have h2 : 3 * (q + q + 2) ^ 2 / 4 = 3 * (q + 1) ^ 2 := by
          have : 3 * (q + q + 2) ^ 2 = 4 * (3 * (q + 1) ^ 2) := by ring
          omega
        rw [h1] at hih
        rw [h2]
        nlinarith
      · subst hq
        have h1 : 3 * (2 * q + 1) ^ 2 / 4 = 3 * q ^ 2 + 3 * q := by
          have : 3 * (2 * q + 1) ^ 2 = 4 * (3 * q ^ 2 + 3 * q) + 3 := by ring
          omega
        have h2 : 3 * (2 * q + 1 + 2) ^ 2 / 4 = 3 * q ^ 2 + 9 * q + 6 := by
          have : 3 * (2 * q + 1 + 2) ^ 2 = 4 * (3 * q ^ 2 + 9 * q + 6) + 3 := by ring
          omega
        rw [h1] at hih
        rw [h2]
        nlinarith

private lemma sum_four_band_eq (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Ico 1 (n + 1), min (4 * k - 2) (4 * n + 2 - 4 * k) =
      n ^ 2 + (if n % 2 = 1 then 1 else 0) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => simp
    | 2 =>
      rw [show Finset.Ico 1 3 = {1, 2} by decide, Finset.sum_pair (by omega)]
      norm_num
    | k + 3 =>
      have hrec :
          ∑ j ∈ Finset.Ico 1 (k + 4), min (4 * j - 2) (4 * (k + 3) + 2 - 4 * j) =
            (∑ j ∈ Finset.Ico 1 (k + 2), min (4 * j - 2) (4 * (k + 1) + 2 - 4 * j)) +
              4 * (k + 1) + 4 := by
        have hsplit1 :
            ∑ j ∈ Finset.Ico 1 (k + 4), min (4 * j - 2) (4 * (k + 3) + 2 - 4 * j) =
              (∑ j ∈ Finset.Ico 1 (k + 3), min (4 * j - 2) (4 * (k + 3) + 2 - 4 * j)) +
                min (4 * (k + 3) - 2) (4 * (k + 3) + 2 - 4 * (k + 3)) := by
          rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ k + 3) (by omega : k + 3 ≤ k + 4),
            Nat.Ico_succ_singleton, Finset.sum_singleton]
        have hsplit2 :
            ∑ j ∈ Finset.Ico 1 (k + 3), min (4 * j - 2) (4 * (k + 3) + 2 - 4 * j) =
              min (4 * 1 - 2) (4 * (k + 3) + 2 - 4 * 1) +
                ∑ j ∈ Finset.Ico 2 (k + 3), min (4 * j - 2) (4 * (k + 3) + 2 - 4 * j) := by
          rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ 2) (by omega : 2 ≤ k + 3),
            Nat.Ico_succ_singleton, Finset.sum_singleton]
        have hshift :
            ∑ j ∈ Finset.Ico 2 (k + 3), min (4 * j - 2) (4 * (k + 3) + 2 - 4 * j) =
              ∑ r ∈ Finset.Ico 1 (k + 2),
                (min (4 * r - 2) (4 * (k + 1) + 2 - 4 * r) + 4) := by
          refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
          · intro j hj
            rw [Finset.mem_Ico] at hj ⊢
            omega
          · intro a ha b hb hab
            rw [Finset.mem_Ico] at ha hb
            omega
          · intro r hr
            rw [Finset.mem_Ico] at hr
            exact ⟨r + 1, Finset.mem_Ico.mpr (by omega), by omega⟩
          · intro j hj
            rw [Finset.mem_Ico] at hj
            omega
        have hadd :
            ∑ r ∈ Finset.Ico 1 (k + 2), (min (4 * r - 2) (4 * (k + 1) + 2 - 4 * r) + 4) =
              (∑ r ∈ Finset.Ico 1 (k + 2), min (4 * r - 2) (4 * (k + 1) + 2 - 4 * r)) +
                4 * (k + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul,
            show k + 2 - 1 = k + 1 from by omega]
          ring
        have hfirst : min (4 * 1 - 2) (4 * (k + 3) + 2 - 4 * 1) = 2 := by omega
        have hlast : min (4 * (k + 3) - 2) (4 * (k + 3) + 2 - 4 * (k + 3)) = 2 := by omega
        rw [hsplit1, hsplit2, hshift, hadd, hfirst, hlast]
        omega
      have hih := ih (k + 1) (by omega) (by omega)
      rw [show k + 3 + 1 = k + 4 from by omega]
      rw [hrec, hih]
      have hmod : (k + 3) % 2 = (k + 1) % 2 := by omega
      rw [hmod]
      ring

private lemma six_mul_sum_tri (r : ℕ) :
    3 * ∑ k ∈ Finset.range r, (k + 1) * (k + 2) = (r + 1) ^ 3 - (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hge1 : r + 1 ≤ (r + 1) ^ 3 := Nat.le_self_pow (by omega) (r + 1)
    have hge2 : r + 2 ≤ (r + 2) ^ 3 := Nat.le_self_pow (by omega) (r + 2)
    zify [hge1, hge2]
    ring

private lemma two_mul_sum_range_succ (k : ℕ) :
    2 * ∑ r ∈ Finset.range (k + 1), (r + 1) = (k + 1) * (k + 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- **Two-row closed form**: $D(2, n) = \lceil n^2 / 2 \rceil = (n^2 + 1) / 2$ for all $n$. -/
theorem diagDispSum_two_left (n : ℕ) : diagDispSum 2 n = (n ^ 2 + 1) / 2 := by
  cases n with
  | zero =>
    have h0 : diagDispSum 2 0 = 0 := by
      rw [diagDispSum_def]
      exact Nat.eq_zero_of_le_zero
        ((l1MedianDisp_le _ 0).trans_eq (by simp [Finset.univ_eq_empty]))
    simp [h0]
  | succ n' =>
    have hm : 0 < n' + 1 := Nat.succ_pos n'
    rw [diagDispSum_eq_sum_range (by omega) hm]
    have hadd : 2 + (n' + 1) - 1 = (n' + 1) + 1 := by omega
    rw [hadd]
    have hlast : diagCount 2 (n' + 1) (n' + 1) = 2 * (n' + 1) := by
      rw [diagCount_eq_sum_fin, Fin.sum_univ_two]
      dsimp only [Fin.val_zero, Fin.val_one]
      omega
    rw [Finset.sum_range_succ, hlast, Nat.sub_self, min_eq_right (Nat.zero_le _), add_zero]
    have hcount : ∀ k ∈ Finset.range (n' + 1), diagCount 2 (n' + 1) k = 2 * k + 1 := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [diagCount_eq_sum_fin, Fin.sum_univ_two]
      dsimp only [Fin.val_zero, Fin.val_one]
      omega
    have hsum :
        ∑ k ∈ Finset.range (n' + 1),
          min (diagCount 2 (n' + 1) k) (2 * (n' + 1) - diagCount 2 (n' + 1) k) =
            ∑ k ∈ Finset.range (n' + 1), min (2 * k + 1) (2 * (n' + 1) - (2 * k + 1)) :=
      Finset.sum_congr rfl fun k hk ↦ by rw [hcount k hk]
    rw [hsum]
    rcases Nat.even_or_odd (n' + 1) with ⟨q, hq⟩ | ⟨q, hq⟩
    · rw [hq, show q + q = 2 * q from by ring]
      have hsplit := Finset.sum_range_add
        (fun k ↦ min (2 * k + 1) (2 * (2 * q) - (2 * k + 1))) q q
      have hleft : ∑ k ∈ Finset.range q, min (2 * k + 1) (2 * (2 * q) - (2 * k + 1)) =
          ∑ k ∈ Finset.range q, (2 * k + 1) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        omega
      have hright : ∑ k ∈ Finset.range q,
          min (2 * (q + k) + 1) (2 * (2 * q) - (2 * (q + k) + 1)) =
          ∑ k ∈ Finset.range q, (2 * (q - 1 - k) + 1) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        omega
      have hrev : ∑ k ∈ Finset.range q, (2 * (q - 1 - k) + 1) =
          ∑ k ∈ Finset.range q, (2 * k + 1) := by
        refine Finset.sum_bij (fun k _ ↦ q - 1 - k) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
        · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
        · intro r hr; rw [Finset.mem_range] at hr
          exact ⟨q - 1 - r, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k _; rfl
      have hsum_q := sum_two_mul_add_one q
      have hdiv : ((2 * q) ^ 2 + 1) / 2 = 2 * q ^ 2 := by
        have : (2 * q) ^ 2 + 1 = 2 * (2 * q ^ 2) + 1 := by ring
        omega
      rw [← two_mul] at hsplit
      rw [hsplit, hleft, hright, hrev, hsum_q, hdiv, two_mul]
    · rw [hq]
      have hsplit :
          ∑ k ∈ Finset.range (2 * q + 1), min (2 * k + 1) (2 * (2 * q + 1) - (2 * k + 1)) =
            (∑ k ∈ Finset.range q, min (2 * k + 1) (2 * (2 * q + 1) - (2 * k + 1))) +
              min (2 * q + 1) (2 * (2 * q + 1) - (2 * q + 1)) +
              ∑ k ∈ Finset.range q,
                min (2 * (q + 1 + k) + 1) (2 * (2 * q + 1) - (2 * (q + 1 + k) + 1)) := by
        have h1 := Finset.sum_range_add
          (fun k ↦ min (2 * k + 1) (2 * (2 * q + 1) - (2 * k + 1))) (q + 1) q
        rw [show (q + 1) + q = 2 * q + 1 from by ring] at h1
        rw [h1, Finset.sum_range_succ]
      have hleft : ∑ k ∈ Finset.range q, min (2 * k + 1) (2 * (2 * q + 1) - (2 * k + 1)) =
          ∑ k ∈ Finset.range q, (2 * k + 1) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        omega
      have hmid : min (2 * q + 1) (2 * (2 * q + 1) - (2 * q + 1)) = 2 * q + 1 := by omega
      have hright : ∑ k ∈ Finset.range q,
          min (2 * (q + 1 + k) + 1) (2 * (2 * q + 1) - (2 * (q + 1 + k) + 1)) =
          ∑ k ∈ Finset.range q, (2 * (q - 1 - k) + 1) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        omega
      have hrev : ∑ k ∈ Finset.range q, (2 * (q - 1 - k) + 1) =
          ∑ k ∈ Finset.range q, (2 * k + 1) := by
        refine Finset.sum_bij (fun k _ ↦ q - 1 - k) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
        · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
        · intro r hr; rw [Finset.mem_range] at hr
          exact ⟨q - 1 - r, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k _; rfl
      have hsum_q := sum_two_mul_add_one q
      have hdiv : ((2 * q + 1) ^ 2 + 1) / 2 = 2 * q ^ 2 + 2 * q + 1 := by
        have : (2 * q + 1) ^ 2 + 1 = 2 * (2 * q ^ 2 + 2 * q + 1) := by ring
        omega
      rw [hsplit, hleft, hmid, hright, hrev, hsum_q, hdiv]
      ring

/-- **Three-row closed form**: $D(3, n) = \lfloor 3n^2 / 4 \rfloor + 2$ for all $n \ge 1$. -/
theorem diagDispSum_three_left {n : ℕ} (hn : 1 ≤ n) :
    diagDispSum 3 n = 3 * n ^ 2 / 4 + 2 := by
  by_cases hn1 : n = 1
  · subst hn1
    rw [diagDispSum_eq_sum_range (by omega) (by omega)]
    rw [show 3 + 1 - 1 = 3 by rfl]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
    have h0 : diagCount 3 1 0 = 1 := by rw [diagCount_eq_sum_fin, Fin.sum_univ_three]; simp
    have h1 : diagCount 3 1 1 = 2 := by rw [diagCount_eq_sum_fin, Fin.sum_univ_three]; simp
    have h2 : diagCount 3 1 2 = 3 := by rw [diagCount_eq_sum_fin, Fin.sum_univ_three]; simp
    rw [h0, h1, h2]
    norm_num
  have hn2 : 2 ≤ n := by omega
  rw [diagDispSum_eq_sum_range (by omega) (by omega)]
  have hadd : 3 + n - 1 = (n + 1) + 1 := by omega
  rw [hadd]
  have hlast : diagCount 3 n (n + 1) = 3 * n := by
    rw [diagCount_eq_sum_fin, Fin.sum_univ_three]
    dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    omega
  rw [Finset.sum_range_succ, hlast, Nat.sub_self, min_eq_right (Nat.zero_le _), add_zero]
  have hsplit_last :
      ∑ k ∈ Finset.range (n + 1), min (diagCount 3 n k) (3 * n - diagCount 3 n k) =
        (∑ k ∈ Finset.range n, min (diagCount 3 n k) (3 * n - diagCount 3 n k)) +
          min (diagCount 3 n n) (3 * n - diagCount 3 n n) :=
    Finset.sum_range_succ _ n
  have hsplit_first :
      ∑ k ∈ Finset.range n, min (diagCount 3 n k) (3 * n - diagCount 3 n k) =
        min (diagCount 3 n 0) (3 * n - diagCount 3 n 0) +
          ∑ x ∈ Finset.range (n - 1),
            min (diagCount 3 n (x + 1)) (3 * n - diagCount 3 n (x + 1)) := by
    have h := Finset.sum_range_succ'
      (fun k ↦ min (diagCount 3 n k) (3 * n - diagCount 3 n k)) (n - 1)
    rw [show (n - 1) + 1 = n from by omega] at h
    rw [h, add_comm]
  have hc0 : diagCount 3 n 0 = 1 := by
    rw [diagCount_eq_sum_fin, Fin.sum_univ_three]
    dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    omega
  have hcn : diagCount 3 n n = 3 * n - 1 := by
    rw [diagCount_eq_sum_fin, Fin.sum_univ_three]
    dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    omega
  have hm0 : min (diagCount 3 n 0) (3 * n - diagCount 3 n 0) = 1 := by rw [hc0]; omega
  have hmn : min (diagCount 3 n n) (3 * n - diagCount 3 n n) = 1 := by rw [hcn]; omega
  have hmid :
      ∑ x ∈ Finset.range (n - 1),
        min (diagCount 3 n (x + 1)) (3 * n - diagCount 3 n (x + 1)) =
        3 * ∑ k ∈ Finset.range n, min k (n - k) := by
    have hshift :
        ∑ k ∈ Finset.range n, min k (n - k) =
          ∑ x ∈ Finset.range (n - 1), min (x + 1) (n - (x + 1)) := by
      have h := Finset.sum_range_succ' (fun k ↦ min k (n - k)) (n - 1)
      rw [show (n - 1) + 1 = n from by omega] at h
      rw [h]
      simp only [Nat.sub_zero, zero_le, min_eq_left, add_zero]
    rw [hshift, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.mem_range] at hx
    have hcx : diagCount 3 n (x + 1) = 3 * (x + 1) := by
      rw [diagCount_eq_sum_fin, Fin.sum_univ_three]
      dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
      omega
    rw [hcx]
    omega
  have h3 := three_mul_sum_min_eq n
  rw [hsplit_last, hsplit_first, hm0, hmn, hmid, h3]
  omega

/-- **Four-row closed form**: $D(4, n) = n^2 + 4 + [n \text{ odd}]$ for all $n \ge 2$. -/
theorem diagDispSum_four_left {n : ℕ} (hn : 2 ≤ n) :
    diagDispSum 4 n = n ^ 2 + 4 + (if n % 2 = 1 then 1 else 0) := by
  by_cases hn2 : n = 2
  · subst hn2
    rw [diagDispSum_comm, diagDispSum_two_left]
    norm_num
  have hn3 : 3 ≤ n := by omega
  rw [diagDispSum_eq_sum_range (by omega) (by omega)]
  have hadd : 4 + n - 1 = (n + 2) + 1 := by omega
  rw [hadd]
  have hlast : diagCount 4 n (n + 2) = 4 * n := by
    rw [diagCount_eq_sum_fin, Fin.sum_univ_four]
    dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    omega
  rw [Finset.sum_range_succ, hlast, Nat.sub_self, min_eq_right (Nat.zero_le _), add_zero]
  have hdecomp :
      ∑ k ∈ Finset.range (n + 2), min (diagCount 4 n k) (4 * n - diagCount 4 n k) =
        min (diagCount 4 n 0) (4 * n - diagCount 4 n 0) +
          min (diagCount 4 n 1) (4 * n - diagCount 4 n 1) +
          (∑ k ∈ Finset.Ico 2 n, min (diagCount 4 n k) (4 * n - diagCount 4 n k)) +
          min (diagCount 4 n n) (4 * n - diagCount 4 n n) +
          min (diagCount 4 n (n + 1)) (4 * n - diagCount 4 n (n + 1)) := by
    rw [Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ n + 1) (by omega : n + 1 ≤ n + 2),
      Nat.Ico_succ_singleton, Finset.sum_singleton,
      ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ n) (by omega : n ≤ n + 1),
      Nat.Ico_succ_singleton, Finset.sum_singleton,
      ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 2) (by omega : 2 ≤ n),
      ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 1) (by omega : 1 ≤ 2),
      Nat.Ico_succ_singleton, Nat.Ico_succ_singleton, Finset.sum_singleton, Finset.sum_singleton]
  have hc0 : diagCount 4 n 0 = 1 := by
    rw [diagCount_eq_sum_fin, Fin.sum_univ_four]; simp; omega
  have hc1 : diagCount 4 n 1 = 3 := by
    rw [diagCount_eq_sum_fin, Fin.sum_univ_four]; simp; omega
  have hcn : diagCount 4 n n = 4 * n - 3 := by
    rw [diagCount_eq_sum_fin, Fin.sum_univ_four]
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, tsub_zero]
    omega
  have hcn1 : diagCount 4 n (n + 1) = 4 * n - 1 := by
    rw [diagCount_eq_sum_fin, Fin.sum_univ_four]
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, tsub_zero]
    omega
  have hmid :
      ∑ k ∈ Finset.Ico 2 n, min (diagCount 4 n k) (4 * n - diagCount 4 n k) =
        ∑ k ∈ Finset.Ico 2 n, min (4 * k - 2) (4 * n + 2 - 4 * k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    have hck : diagCount 4 n k = 4 * k - 2 := by
      rw [diagCount_eq_sum_fin, Fin.sum_univ_four]
      simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, tsub_zero]
      omega
    rw [hck]
    omega
  have hband := sum_four_band_eq n (by omega)
  have hband_split :
      ∑ k ∈ Finset.Ico 1 (n + 1), min (4 * k - 2) (4 * n + 2 - 4 * k) =
        min (4 * 1 - 2) (4 * n + 2 - 4 * 1) +
          (∑ k ∈ Finset.Ico 2 n, min (4 * k - 2) (4 * n + 2 - 4 * k)) +
          min (4 * n - 2) (4 * n + 2 - 4 * n) := by
    rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ n) (by omega : n ≤ n + 1),
      Nat.Ico_succ_singleton, Finset.sum_singleton,
      ← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ 2) (by omega : 2 ≤ n),
      Nat.Ico_succ_singleton, Finset.sum_singleton]
  have hf1 : min (4 * 1 - 2) (4 * n + 2 - 4 * 1) = 2 := by omega
  have hfn : min (4 * n - 2) (4 * n + 2 - 4 * n) = 2 := by omega
  rw [hband_split, hf1, hfn] at hband
  rw [hdecomp, hc0, hc1, hcn, hcn1, hmid]
  omega

/-- **Square-grid closed form**: $D(m, m) = (m^3 - m) / 3$ for all $m \in \mathbb{N}$. -/
theorem diagDispSum_diag (m : ℕ) : diagDispSum m m = (m ^ 3 - m) / 3 := by
  cases m with
  | zero =>
    have h0 : diagDispSum 0 0 = 0 := by
      rw [diagDispSum_def]
      exact Nat.eq_zero_of_le_zero
        ((l1MedianDisp_le _ 0).trans_eq (by simp [Finset.univ_eq_empty]))
    simp [h0]
  | succ m' =>
    cases m' with
    | zero =>
      have h1 : diagDispSum 1 1 = 0 := by
        rw [diagDispSum_def]
        exact Nat.eq_zero_of_le_zero ((l1MedianDisp_le _ 0).trans_eq (by simp))
      simp [h1]
    | succ m'' =>
      have hm : 2 ≤ m'' + 2 := by omega
      rw [diagDispSum_eq_sum_range (by omega) (by omega)]
      have hadd : (m'' + 2) + (m'' + 2) - 1 = (2 * (m'' + 2) - 2) + 1 := by omega
      rw [hadd]
      have hlast : diagCount (m'' + 2) (m'' + 2) (2 * (m'' + 2) - 2) = (m'' + 2) * (m'' + 2) := by
        dsimp only [diagCount]
        have hfilt : (Finset.univ.filter fun p : Fin (m'' + 2) × Fin (m'' + 2) ↦
            (p.1 : ℕ) + p.2 ≤ 2 * (m'' + 2) - 2) = Finset.univ := by
          rw [Finset.filter_eq_self]
          intro p _
          have h1 := p.1.isLt
          have h2 := p.2.isLt
          omega
        rw [hfilt]; simp
      rw [Finset.sum_range_succ, hlast, Nat.sub_self, min_eq_right (Nat.zero_le _), add_zero]
      have hsym : ∀ k < m'' + 2 - 1,
          diagCount (m'' + 2) (m'' + 2) (2 * (m'' + 2) - 3 - k) =
            (m'' + 2) * (m'' + 2) - diagCount (m'' + 2) (m'' + 2) k := by
        intro k hk
        dsimp only [diagCount]
        have hrev :
            (Finset.univ.filter fun p : Fin (m'' + 2) × Fin (m'' + 2) ↦
              (p.1 : ℕ) + p.2 ≤ 2 * (m'' + 2) - 3 - k).card =
            (Finset.univ.filter fun p : Fin (m'' + 2) × Fin (m'' + 2) ↦
              ¬ ((p.1 : ℕ) + p.2 ≤ k)).card := by
          refine Finset.card_bij (fun p _ ↦ (p.1.rev, p.2.rev)) ?_ ?_ ?_
          · intro p hp
            rw [Finset.mem_filter] at hp ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            simp only [Fin.val_rev]
            have h1 := p.1.isLt
            have h2 := p.2.isLt
            omega
          · intro p₁ _ p₂ _ hp
            simp only [Prod.mk.injEq] at hp
            exact Prod.ext (Fin.rev_inj.mp hp.1) (Fin.rev_inj.mp hp.2)
          · intro q hq
            rw [Finset.mem_filter] at hq
            refine ⟨(q.1.rev, q.2.rev), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · simp only [Fin.val_rev]
              have h1 := q.1.isLt
              have h2 := q.2.isLt
              omega
            · ext <;> simp
        rw [hrev]
        have hcomp := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (m'' + 2) × Fin (m'' + 2))))
          (p := fun p ↦ (p.1 : ℕ) + p.2 ≤ k)
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hcomp
        omega
      have hcount : ∀ k < m'' + 2 - 1,
          diagCount (m'' + 2) (m'' + 2) k = (k + 1) * (k + 2) / 2 := by
        intro k hk
        rw [diagCount_eq_sum_fin,
          Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ min (k + 1 - i) (m'' + 2)) (m'' + 2)]
        have hsub :
            ∑ i ∈ Finset.range (m'' + 2), min (k + 1 - i) (m'' + 2) =
              ∑ i ∈ Finset.range (k + 1), (k + 1 - i) := by
          rw [Finset.range_eq_Ico,
            ← Finset.sum_Ico_consecutive _ (Nat.zero_le (k + 1)) (by omega : k + 1 ≤ m'' + 2)]
          have htail : ∑ i ∈ Finset.Ico (k + 1) (m'' + 2), min (k + 1 - i) (m'' + 2) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              rw [Finset.mem_Ico] at hi
              omega
          rw [htail, add_zero, ← Finset.range_eq_Ico]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          omega
        rw [hsub]
        have hrev : ∑ i ∈ Finset.range (k + 1), (k + 1 - i) =
            ∑ r ∈ Finset.range (k + 1), (r + 1) := by
          refine Finset.sum_bij (fun i _ ↦ k - i) ?_ ?_ ?_ ?_
          · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
          · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
          · intro r hr; rw [Finset.mem_range] at hr
            exact ⟨k - r, Finset.mem_range.mpr (by omega), by omega⟩
          · intro i hi; rw [Finset.mem_range] at hi; omega
        rw [hrev]
        have hsum_r := two_mul_sum_range_succ k
        omega
      have hle_half : ∀ k < m'' + 2 - 1,
          diagCount (m'' + 2) (m'' + 2) k ≤
            (m'' + 2) * (m'' + 2) - diagCount (m'' + 2) (m'' + 2) k := by
        intro k hk
        rw [hcount k hk]
        have h2 : (k + 1) * (k + 2) ≤ (m'' + 2 - 1) * (m'' + 2) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h3 : (m'' + 2 - 1) * (m'' + 2) ≤ (m'' + 2) * (m'' + 2) :=
          Nat.mul_le_mul_right (m'' + 2) (by omega)
        omega
      have hsplit := Finset.sum_range_add
        (fun k ↦ min (diagCount (m'' + 2) (m'' + 2) k)
          ((m'' + 2) * (m'' + 2) - diagCount (m'' + 2) (m'' + 2) k))
        (m'' + 2 - 1) (m'' + 2 - 1)
      rw [show (m'' + 2 - 1) + (m'' + 2 - 1) = 2 * (m'' + 2) - 2 from by omega] at hsplit
      have hright :
          ∑ k ∈ Finset.range (m'' + 2 - 1),
            min (diagCount (m'' + 2) (m'' + 2) (m'' + 2 - 1 + k))
              ((m'' + 2) * (m'' + 2) - diagCount (m'' + 2) (m'' + 2) (m'' + 2 - 1 + k)) =
            ∑ k ∈ Finset.range (m'' + 2 - 1),
              min (diagCount (m'' + 2) (m'' + 2) k)
                ((m'' + 2) * (m'' + 2) - diagCount (m'' + 2) (m'' + 2) k) := by
        refine Finset.sum_bij (fun k _ ↦ m'' + 2 - 2 - k) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
        · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
        · intro r hr; rw [Finset.mem_range] at hr
          exact ⟨m'' + 2 - 2 - r, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k hk
          rw [Finset.mem_range] at hk
          have hk' : m'' + 2 - 2 - k < m'' + 2 - 1 := by omega
          have heq_idx : m'' + 2 - 1 + k = 2 * (m'' + 2) - 3 - (m'' + 2 - 2 - k) := by omega
          have hle_tot : diagCount (m'' + 2) (m'' + 2) (m'' + 2 - 2 - k) ≤
              (m'' + 2) * (m'' + 2) := by
            have := hle_half (m'' + 2 - 2 - k) hk'
            omega
          rw [heq_idx, hsym (m'' + 2 - 2 - k) hk', Nat.sub_sub_self hle_tot]
          exact min_comm _ _
      rw [hsplit, hright, ← two_mul]
      have hleft_sum :
          2 * ∑ k ∈ Finset.range (m'' + 2 - 1),
              min (diagCount (m'' + 2) (m'' + 2) k)
                ((m'' + 2) * (m'' + 2) - diagCount (m'' + 2) (m'' + 2) k) =
            ∑ k ∈ Finset.range (m'' + 2 - 1), (k + 1) * (k + 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rw [min_eq_left (hle_half k hk), hcount k hk]
        have heven : 2 ∣ (k + 1) * (k + 2) := by
          rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
          · refine ⟨r * (2 * r + 1) + (2 * r + 1), ?_⟩; subst hr; ring
          · refine ⟨(r + 1) * (2 * r + 3), ?_⟩; subst hr; ring
        exact Nat.mul_div_cancel' heven
      rw [show m'' + 2 - 1 = m'' + 1 from by omega] at hleft_sum ⊢
      rw [hleft_sum]
      have htri : 3 * ∑ k ∈ Finset.range (m'' + 1), (k + 1) * (k + 2) =
          (m'' + 2) ^ 3 - (m'' + 2) := six_mul_sum_tri (m'' + 1)
      have hge : m'' + 2 ≤ (m'' + 2) ^ 3 := Nat.le_self_pow (by omega) (m'' + 2)
      rw [show m'' + 1 + 1 = m'' + 2 from rfl]
      omega

end DiameterLowerBoundAndClosedForms

end Papers.arxiv_2606_22614
