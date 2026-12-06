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

public import Papers.arxiv_2606_02843.UnitFracBound

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Limiter Constructions and Buffered-Box Bounds ($c = 1 / m$ and $c = p / q$)

This module establishes the buffered-box collinearity bound for arbitrary translates of
`rationalPattern`, proves `IsNoKPlusOneInLine` and optimal asymptotic grid density `1` for both
`unitFracSet` and `rationalLinearSet`, and concludes the existence theorems for unit-fraction
limiters $k(n) = n / m$ ($m \ge 1$) and rational linear limiters $k(n) = (p / q) n$
($1 \le p \le q$) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_02843.ncard_rationalPattern_box_le`: buffered-box line intersection bound
  showing every plane line meets at most $(p / q)(L + 2 q^2)$ pattern points in any
  $L \times L$ lattice square.
- `Papers.arxiv_2606_02843.isNoKPlusOneInLine_rationalLinearSet`,
  `Papers.arxiv_2606_02843.isNoKPlusOneInLine_unitFracSet`: extensible no-$(k(n)+1)$-in-line
  properties for $k(n) = (p / q) n$ and $k(n) = n / m$.
- `Papers.arxiv_2606_02843.pointSetDensity_rationalLinearSet`,
  `Papers.arxiv_2606_02843.pointSetDensity_unitFracSet`: optimal asymptotic density $1$.
- `Papers.arxiv_2606_02843.exists_unitFrac_linear_set`,
  `Papers.arxiv_2606_02843.exists_rational_linear_set`: positive-quadrant configurations of
  density $1$ for unit-fraction and rational linear limiters.

## Source correspondence

- `toarxiv.tex` (`arXiv:2606.02843v1`):
  - Claim 2.1 (lines 266–344): `isNoKPlusOneInLine_unitFracSet`,
    `pointSetDensity_unitFracSet`, `exists_unitFrac_linear_set`.
  - Claim 2.5 (lines 346–357): `ncard_rationalPattern_box_le`,
    `isNoKPlusOneInLine_rationalLinearSet`, `pointSetDensity_rationalLinearSet`,
    `exists_rational_linear_set`.

## Formalization Notes

Claim 2.5 (lines 346–351) prints an unbound $n / m$ typo in the collinearity bound and writes
$p, q \in \mathbb{N}$; `exists_rational_linear_set` formalizes the intended $(p \cdot n) / q$
bound for $1 \le p \le q$ (excluding $p = 0$, where the density denominator vanishes, and
dropping redundant coprimality). See `README.md` and `ErrataCounterexamples.lean`.
-/

public section

namespace Papers.arxiv_2606_02843

open Filter Finset Set

/-! ### Buffered-Box Collinearity Bound for Translated Rational Patterns -/

private lemma isPlaneLine_translate (ℓ : AffineSubspace ℝ (ℝ × ℝ)) (hℓ : IsPlaneLine ℓ)
    (v : ℝ × ℝ) :
    ∃ ℓ' : AffineSubspace ℝ (ℝ × ℝ), IsPlaneLine ℓ' ∧
      ∀ q : ℝ × ℝ, q ∈ ℓ ↔ q + v ∈ ℓ' := by
  obtain ⟨a, b, c, hab, hmem⟩ := isPlaneLine_iff_exists_linear_eq.mp hℓ
  by_cases hb : b = 0
  · have ha : a ≠ 0 := hab.resolve_right (not_not.mpr hb)
    refine ⟨verticalLine ((c + a * v.1) / a), isPlaneLine_verticalLine _, fun q ↦ ?_⟩
    rw [hmem, mem_verticalLine, hb]
    simp only [Prod.fst_add, zero_mul, add_zero]
    constructor
    · intro hq
      field_simp [ha]
      linarith
    · intro hq
      have hmul : a * (q.1 + v.1) = c + a * v.1 := by
        rw [hq]
        field_simp [ha]
      linarith
  · refine ⟨slopeInterceptLine (-a / b) ((c + a * v.1 + b * v.2) / b),
      isPlaneLine_slopeInterceptLine _ _, fun q ↦ ?_⟩
    rw [hmem, mem_slopeInterceptLine]
    simp only [Prod.fst_add, Prod.snd_add]
    constructor
    · intro hq
      field_simp [hb]
      linarith
    · intro hq
      have hmul : b * (q.2 + v.2) = -a * (q.1 + v.1) + (c + a * v.1 + b * v.2) := by
        rw [hq]
        field_simp [hb]
      linarith

/-- Arbitrary-shift buffered-box collinearity bound: inside any lattice square $(x_0, x_0 + L]
\times (y_0, y_0 + L]$, every plane line $\ell$ meets at most $(p / q) (L + 2 q^2)$ points of
`rationalPattern p q` whenever $1 \le q$. -/
theorem ncard_rationalPattern_box_le {p q : ℕ} (hq : 1 ≤ q)
    (x₀ y₀ : ℤ) (L : ℕ) {ℓ : AffineSubspace ℝ (ℝ × ℝ)} (hℓ : IsPlaneLine ℓ) :
    ({z : ℤ × ℤ | x₀ < z.1 ∧ z.1 ≤ x₀ + (L : ℤ) ∧
        y₀ < z.2 ∧ z.2 ≤ y₀ + (L : ℤ) ∧
        z ∈ rationalPattern p q ∧ toRealPlane z ∈ ℓ}.ncard : ℝ) ≤
      ((p : ℝ) / (q : ℝ)) * ((L + 2 * q ^ 2 : ℕ) : ℝ) := by
  classical
  let h : ℕ := L + 2 * q ^ 2
  set B : Set (ℤ × ℤ) :=
    {z : ℤ × ℤ | x₀ < z.1 ∧ z.1 ≤ x₀ + (L : ℤ) ∧
      y₀ < z.2 ∧ z.2 ≤ y₀ + (L : ℤ) ∧
      z ∈ rationalPattern p q ∧ toRealPlane z ∈ ℓ}
  have hB_fin : B.Finite := by
    refine ((Finset.Icc (x₀ + 1) (x₀ + (L : ℤ)) ×ˢ
        Finset.Icc (y₀ + 1) (y₀ + (L : ℤ))).finite_toSet).subset ?_
    rintro ⟨x, y⟩ ⟨hx1, hx2, hy1, hy2, _⟩
    simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
    exact ⟨⟨by omega, hx2⟩, ⟨by omega, hy2⟩⟩
  let slice (r : ℕ) : Set (ℤ × ℤ) :=
    {z ∈ B | ((z.1 - (q : ℤ) * z.2) % ((q : ℤ) ^ 2)) / (q : ℤ) = (r : ℤ)}
  have hq_pos : (0 : ℤ) < (q : ℤ) := by positivity
  have hq2_pos : (0 : ℤ) < (q : ℤ) ^ 2 := by positivity
  have hcov : B ⊆ ⋃ r ∈ Finset.range p, slice r := by
    intro z hz
    let u := (z.1 - (q : ℤ) * z.2) % ((q : ℤ) ^ 2)
    have hu_nn : 0 ≤ u := Int.emod_nonneg _ hq2_pos.ne'
    have hu_lt : u < (p : ℤ) * (q : ℤ) := mem_rationalPattern.mp hz.2.2.2.2.1
    have hdiv_u := Int.mul_ediv_add_emod u (q : ℤ)
    have hnn_u := Int.emod_nonneg u hq_pos.ne'
    have hlt_u := Int.emod_lt_of_pos u hq_pos
    have hq_u_nn : 0 ≤ u / (q : ℤ) := Int.ediv_nonneg hu_nn hq_pos.le
    let r : ℕ := (u / (q : ℤ)).toNat
    have hr_coe : (r : ℤ) = u / (q : ℤ) := Int.toNat_of_nonneg hq_u_nn
    have hr_lt : r < p := by
      by_contra hge
      push Not at hge
      have hge_z : (p : ℤ) ≤ u / (q : ℤ) := by
        rw [← hr_coe]
        exact_mod_cast hge
      have hmul : (q : ℤ) * (p : ℤ) ≤ (q : ℤ) * (u / (q : ℤ)) :=
        mul_le_mul_of_nonneg_left hge_z hq_pos.le
      linarith
    simp only [Set.mem_iUnion, Finset.mem_range]
    exact ⟨r, hr_lt, hz, hr_coe.symm⟩
  have hslice_le : ∀ r ∈ Finset.range p, (slice r).ncard ≤ h / q := by
    intro r _
    let dx : ℤ := ((r : ℤ) * (q : ℤ) - x₀) % ((q : ℤ) ^ 2)
    let dy : ℤ := (-y₀) % ((q : ℤ) ^ 2)
    have hdx_nn : 0 ≤ dx := Int.emod_nonneg _ hq2_pos.ne'
    have hdx_lt : dx < (q : ℤ) ^ 2 := Int.emod_lt_of_pos _ hq2_pos
    have hdy_nn : 0 ≤ dy := Int.emod_nonneg _ hq2_pos.ne'
    have hdy_lt : dy < (q : ℤ) ^ 2 := Int.emod_lt_of_pos _ hq2_pos
    let v : ℤ × ℤ := (-x₀ + (2 * q ^ 2 : ℤ) - dx, -y₀ + (2 * q ^ 2 : ℤ) - dy)
    obtain ⟨ℓ', hℓ', hmem_ℓ'⟩ := isPlaneLine_translate ℓ hℓ (toRealPlane v)
    let core : Set (ℤ × ℤ) :=
      {w : ℤ × ℤ | (q : ℤ) ^ 2 < w.1 ∧ w.1 ≤ (h : ℤ) ∧
        (q : ℤ) ^ 2 < w.2 ∧ w.2 ≤ (h : ℤ) ∧
        (w.1 - (q : ℤ) * w.2) % ((q : ℤ) ^ 2) < (q : ℤ) ∧
        toRealPlane w ∈ ℓ'}
    have hcore_fin : core.Finite := by
      refine (finite_gridSquareSet h).subset ?_
      rintro w ⟨hw1, hw2, hw3, hw4, _⟩
      rw [mem_gridSquareSet]
      have hsq_nn : (0 : ℤ) ≤ (q : ℤ) ^ 2 := sq_nonneg _
      exact ⟨by omega, hw2, by omega, hw4⟩
    have hmap : ∀ z ∈ slice r, z + v ∈ core := by
      intro z ⟨hzB, hzr⟩
      have hz_x1 : x₀ < z.1 := hzB.1
      have hz_x2 : z.1 ≤ x₀ + (L : ℤ) := hzB.2.1
      have hz_y1 : y₀ < z.2 := hzB.2.2.1
      have hz_y2 : z.2 ≤ y₀ + (L : ℤ) := hzB.2.2.2.1
      have hh_coe : (h : ℤ) = (L : ℤ) + 2 * (q : ℤ) ^ 2 := by
        simp [h]
      have hw_x1 : (q : ℤ) ^ 2 < (z + v).1 := by
        change (q : ℤ) ^ 2 < z.1 + (-x₀ + 2 * (q : ℤ) ^ 2 - dx)
        omega
      have hw_x2 : (z + v).1 ≤ (h : ℤ) := by
        change z.1 + (-x₀ + 2 * (q : ℤ) ^ 2 - dx) ≤ (h : ℤ)
        omega
      have hw_y1 : (q : ℤ) ^ 2 < (z + v).2 := by
        change (q : ℤ) ^ 2 < z.2 + (-y₀ + 2 * (q : ℤ) ^ 2 - dy)
        omega
      have hw_y2 : (z + v).2 ≤ (h : ℤ) := by
        change z.2 + (-y₀ + 2 * (q : ℤ) ^ 2 - dy) ≤ (h : ℤ)
        omega
      let kx := ((r : ℤ) * (q : ℤ) - x₀) / ((q : ℤ) ^ 2)
      let ky := (-y₀) / ((q : ℤ) ^ 2)
      have hdiv_dx : ((q : ℤ) ^ 2) * kx + dx = (r : ℤ) * (q : ℤ) - x₀ :=
        Int.mul_ediv_add_emod ((r : ℤ) * (q : ℤ) - x₀) ((q : ℤ) ^ 2)
      have hdiv_dy : ((q : ℤ) ^ 2) * ky + dy = -y₀ :=
        Int.mul_ediv_add_emod (-y₀) ((q : ℤ) ^ 2)
      let qz := (z.1 - (q : ℤ) * z.2) / ((q : ℤ) ^ 2)
      let u := (z.1 - (q : ℤ) * z.2) % ((q : ℤ) ^ 2)
      let rem := u % (q : ℤ)
      have hdiv_z : ((q : ℤ) ^ 2) * qz + u = z.1 - (q : ℤ) * z.2 :=
        Int.mul_ediv_add_emod (z.1 - (q : ℤ) * z.2) ((q : ℤ) ^ 2)
      have hdiv_u : (q : ℤ) * (u / (q : ℤ)) + rem = u :=
        Int.mul_ediv_add_emod u (q : ℤ)
      have hu_nn : 0 ≤ rem := Int.emod_nonneg u hq_pos.ne'
      have hu_lt : rem < (q : ℤ) := Int.emod_lt_of_pos u hq_pos
      have hu_lt_q2 : rem < (q : ℤ) ^ 2 := by nlinarith
      have hzr' : u / (q : ℤ) = (r : ℤ) := hzr
      rw [hzr'] at hdiv_u
      have hw_mod : ((z + v).1 - (q : ℤ) * (z + v).2) % ((q : ℤ) ^ 2) < (q : ℤ) := by
        have hrew2 :
            (z + v).1 - (q : ℤ) * (z + v).2 =
              rem + ((q : ℤ) ^ 2) * (qz + 2 + kx - 2 * (q : ℤ) - (q : ℤ) * ky) := by
          change (z.1 + (-x₀ + 2 * (q : ℤ) ^ 2 - dx)) -
              (q : ℤ) * (z.2 + (-y₀ + 2 * (q : ℤ) ^ 2 - dy)) = _
          nlinarith
        rw [hrew2, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hu_nn hu_lt_q2]
        exact hu_lt
      have hw_line : toRealPlane (z + v) ∈ ℓ' := by
        rw [toRealPlane_add]
        exact (hmem_ℓ' (toRealPlane z)).mp hzB.2.2.2.2.2
      exact ⟨hw_x1, hw_x2, hw_y1, hw_y2, hw_mod, hw_line⟩
    have hinj : Set.InjOn (fun z : ℤ × ℤ ↦ z + v) (slice r) :=
      fun _ _ _ _ h ↦ add_right_cancel h
    have hle_core : (slice r).ncard ≤ core.ncard :=
      Set.ncard_le_ncard_of_injOn (fun z ↦ z + v) hmap hinj hcore_fin
    exact hle_core.trans (ncard_unitFracCore_inter_line_le hq h hℓ')
  have hfin_s : ∀ r ∈ Finset.range p, (slice r).Finite :=
    fun r _ ↦ hB_fin.subset (fun _ hz ↦ hz.1)
  have hdisj : PairwiseDisjoint (Finset.range p : Set ℕ) slice := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    exact hne (Int.ofNat.inj (hz₁.2.symm.trans hz₂.2))
  have hB_nat : B.ncard ≤ p * (h / q) := by
    calc
      B.ncard ≤ (⋃ r ∈ Finset.range p, slice r).ncard :=
        Set.ncard_le_ncard hcov ((Finset.range p).finite_toSet.biUnion hfin_s)
      _ = ∑ r ∈ Finset.range p, (slice r).ncard :=
        ncard_biUnion_finset_disjoint (Finset.range p) slice hdisj hfin_s
      _ ≤ ∑ _r ∈ Finset.range p, h / q :=
        Finset.sum_le_sum hslice_le
      _ = p * (h / q) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hdiv_real : ((h / q : ℕ) : ℝ) ≤ (h : ℝ) / (q : ℝ) := by
    have hq_r : (0 : ℝ) < (q : ℝ) := by positivity
    rw [le_div_iff₀ hq_r]
    have hmul : (h / q) * q ≤ h := Nat.div_mul_le_self h q
    exact_mod_cast hmul
  calc
    (B.ncard : ℝ) ≤ ((p * (h / q) : ℕ) : ℝ) := by exact_mod_cast hB_nat
    _ = (p : ℝ) * ((h / q : ℕ) : ℝ) := by push_cast; ring
    _ ≤ (p : ℝ) * ((h : ℝ) / (q : ℝ)) :=
      mul_le_mul_of_nonneg_left hdiv_real (Nat.cast_nonneg p)
    _ = ((p : ℝ) / (q : ℝ)) * ((L + 2 * q ^ 2 : ℕ) : ℝ) := by ring

/-! ### Claims 2.1 and 2.5: Collinearity and Optimal Density $1$ -/

/-- `rationalLinearSet p q` is an extensible no-$((p n / q) + 1)$-in-line set whenever
$1 \le q$. -/
theorem isNoKPlusOneInLine_rationalLinearSet {p q : ℕ} (hq : 1 ≤ q) :
    IsNoKPlusOneInLine (rationalLinearSet p q)
      (fun n : ℕ ↦ (p : ℝ) * (n : ℝ) / (q : ℝ)) := by
  rw [isNoKPlusOneInLine_iff]
  intro n _ ℓ hℓ
  rw [lineGridCount_def]
  by_cases hn_gt : unitFracGap q < n
  · let L : ℕ := n - unitFracGap q
    have hL_eq : L + 2 * q ^ 2 = n := by
      simp only [L, unitFracGap_eq] at hn_gt ⊢
      omega
    have hset :
        {z ∈ rationalLinearSet p q ∩ gridSquareSet n | toRealPlane z ∈ ℓ} =
          {z : ℤ × ℤ | (unitFracGap q : ℤ) < z.1 ∧ z.1 ≤ (unitFracGap q : ℤ) + (L : ℤ) ∧
            (unitFracGap q : ℤ) < z.2 ∧ z.2 ≤ (unitFracGap q : ℤ) + (L : ℤ) ∧
            z ∈ rationalPattern p q ∧ toRealPlane z ∈ ℓ} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_rationalLinearSet, mem_gridSquareSet]
      have hnL : (unitFracGap q : ℤ) + (L : ℤ) = (n : ℤ) := by
        simp only [L]
        omega
      rw [hnL]
      have h0 : (0 : ℤ) ≤ (unitFracGap q : ℤ) := Nat.cast_nonneg _
      constructor
      · rintro ⟨⟨⟨hx1, hy1, hpat⟩, ⟨_, hx2, _, hy2⟩⟩, hline⟩
        exact ⟨hx1, hx2, hy1, hy2, hpat, hline⟩
      · rintro ⟨hx1, hx2, hy1, hy2, hpat, hline⟩
        exact ⟨⟨⟨hx1, hy1, hpat⟩, ⟨by omega, hx2, by omega, hy2⟩⟩, hline⟩
    rw [hset]
    have hbound := ncard_rationalPattern_box_le (p := p) hq
      (unitFracGap q : ℤ) (unitFracGap q : ℤ) L hℓ
    rw [hL_eq] at hbound
    have hrew : ((p : ℝ) / (q : ℝ)) * (n : ℝ) = (p : ℝ) * (n : ℝ) / (q : ℝ) := by ring
    rwa [hrew] at hbound
  · have hemp : {z ∈ rationalLinearSet p q ∩ gridSquareSet n | toRealPlane z ∈ ℓ} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_rationalLinearSet, mem_gridSquareSet,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨⟨hx1, _, _⟩, ⟨_, hx2, _, _⟩⟩, _⟩
      have hle : (n : ℤ) ≤ (unitFracGap q : ℤ) := by exact_mod_cast (not_lt.mp hn_gt)
      omega
    rw [hemp, Set.ncard_empty, Nat.cast_zero]
    positivity

/-- `unitFracSet m` is an extensible no-$((n / m) + 1)$-in-line set for every $m \ge 1$. -/
theorem isNoKPlusOneInLine_unitFracSet {m : ℕ} (hm : 1 ≤ m) :
    IsNoKPlusOneInLine (unitFracSet m) (fun n : ℕ ↦ (n : ℝ) / (m : ℝ)) := by
  rw [← rationalLinearSet_one m]
  simpa [one_mul] using isNoKPlusOneInLine_rationalLinearSet (p := 1) hm

/-- `rationalLinearSet p q` achieves asymptotic density $1$ for the linear limiter
$k(n) = (p n) / q$ whenever $1 \le p$ and $p \le q$. -/
theorem pointSetDensity_rationalLinearSet {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    pointSetDensity (rationalLinearSet p q)
      (fun n : ℕ ↦ (p : ℝ) * (n : ℝ) / (q : ℝ)) = 1 := by
  have hq : 1 ≤ q := hp.trans hpq
  have hle1 :
      pointSetDensity (rationalLinearSet p q)
        (fun n : ℕ ↦ (p : ℝ) * (n : ℝ) / (q : ℝ)) ≤ 1 := by
    refine pointSetDensity_le_one_of_isNoKPlusOneInLine
      (isNoKPlusOneInLine_rationalLinearSet hq) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    positivity
  have hge1 :
      ((1 : ℝ) : EReal) ≤
        pointSetDensity (rationalLinearSet p q)
          (fun n : ℕ ↦ (p : ℝ) * (n : ℝ) / (q : ℝ)) := by
    rw [coe_le_pointSetDensity_iff]
    intro c' hc'
    have hε : 0 < 1 - c' := by linarith
    obtain ⟨N, hN⟩ := exists_nat_gt ((6 * (q : ℝ) ^ 2) / (1 - c'))
    filter_upwards [Filter.eventually_ge_atTop (max N (3 * q ^ 2 + 1))] with n hn
    have hn_N : N ≤ n := (le_max_left _ _).trans hn
    have hn_3q : 3 * q ^ 2 + 1 ≤ n := (le_max_right _ _).trans hn
    let L : ℕ := n - 2 * q ^ 2
    have hrect_sub :
        {z : ℤ × ℤ | (2 * q ^ 2 : ℤ) < z.1 ∧ z.1 ≤ (2 * q ^ 2 : ℤ) + (L : ℤ) ∧
          (2 * q ^ 2 : ℤ) < z.2 ∧ z.2 ≤ (2 * q ^ 2 : ℤ) + (L : ℤ) ∧
          z ∈ rationalPattern p q} ⊆
          rationalLinearSet p q ∩ gridSquareSet n := by
      rintro z ⟨hx1, hx2, hy1, hy2, hpat⟩
      rw [Set.mem_inter_iff, mem_rationalLinearSet, mem_gridSquareSet, unitFracGap_eq]
      have h2q_le : 2 * q ^ 2 ≤ n := by omega
      have hnL : (2 * q ^ 2 : ℤ) + (L : ℤ) = (n : ℤ) := by
        simp only [L]
        exact_mod_cast Nat.add_sub_of_le h2q_le
      rw [hnL] at hx2 hy2
      have hsq_nn : (0 : ℤ) ≤ (q : ℤ) ^ 2 := sq_nonneg _
      exact ⟨⟨by exact_mod_cast hx1, by exact_mod_cast hy1, hpat⟩,
        ⟨by linarith, hx2, by linarith, hy2⟩⟩
    have hcount_nat : L * ((L / (q ^ 2)) * (p * q)) ≤ gridCount (rationalLinearSet p q) n := by
      rw [gridCount_def]
      exact (ncard_rationalPattern_rect_ge hq hpq (2 * q ^ 2 : ℤ) (2 * q ^ 2 : ℤ) L L).trans
        (Set.ncard_le_ncard hrect_sub
          ((finite_gridSquareSet n).subset Set.inter_subset_right))
    have hLq_le : q ^ 2 ≤ L := by
      dsimp only [L]
      omega
    have hL_mul : L - q ^ 2 ≤ (L / (q ^ 2)) * q ^ 2 := by
      have h1 : q ^ 2 * (L / (q ^ 2)) + L % (q ^ 2) = L := Nat.div_add_mod L (q ^ 2)
      have h2 : L % (q ^ 2) < q ^ 2 := Nat.mod_lt L (by positivity)
      have hsub : L - q ^ 2 + q ^ 2 = L := Nat.sub_add_cancel hLq_le
      nlinarith
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hpq_nn : (0 : ℝ) ≤ (p : ℝ) / (q : ℝ) := div_nonneg hp_pos.le hq_pos.le
    have hcount_real :
        ((n : ℝ) - 2 * (q : ℝ) ^ 2) * ((n : ℝ) - 3 * (q : ℝ) ^ 2) * ((p : ℝ) / (q : ℝ)) ≤
          (gridCount (rationalLinearSet p q) n : ℝ) := by
      have hL_real : (L : ℝ) = (n : ℝ) - 2 * (q : ℝ) ^ 2 := by
        have hle : 2 * q ^ 2 ≤ n := by omega
        simp [L, Nat.cast_sub hle]
      have hL_mul_real : ((L : ℝ) - (q : ℝ) ^ 2) ≤ ((L / (q ^ 2) : ℕ) : ℝ) * (q : ℝ) ^ 2 := by
        have hcast : ((L - q ^ 2 : ℕ) : ℝ) ≤ (((L / (q ^ 2)) * q ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast hL_mul
        simpa [Nat.cast_sub hLq_le] using hcast
      have hcast_count :
          ((L * ((L / (q ^ 2)) * (p * q)) : ℕ) : ℝ) ≤
            (gridCount (rationalLinearSet p q) n : ℝ) := by
        exact_mod_cast hcount_nat
      calc
        ((n : ℝ) - 2 * (q : ℝ) ^ 2) * ((n : ℝ) - 3 * (q : ℝ) ^ 2) * ((p : ℝ) / (q : ℝ)) =
            (L : ℝ) * ((L : ℝ) - (q : ℝ) ^ 2) * ((p : ℝ) / (q : ℝ)) := by
          rw [hL_real]; ring
        _ ≤ (L : ℝ) * (((L / (q ^ 2) : ℕ) : ℝ) * (q : ℝ) ^ 2) * ((p : ℝ) / (q : ℝ)) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hL_mul_real (Nat.cast_nonneg L)) hpq_nn
        _ = ((L * ((L / (q ^ 2)) * (p * q)) : ℕ) : ℝ) := by
          push_cast
          field_simp [hq_pos.ne']
        _ ≤ (gridCount (rationalLinearSet p q) n : ℝ) := hcast_count
    have hdenom_pos : 0 < ((p : ℝ) * (n : ℝ) / (q : ℝ)) * (n : ℝ) := by positivity
    rw [le_div_iff₀ hdenom_pos]
    have hn_gt_bound : 6 * (q : ℝ) ^ 2 < (1 - c') * (n : ℝ) := by
      have hlt_n : (6 * (q : ℝ) ^ 2) / (1 - c') < (n : ℝ) :=
        hN.trans_le (by exact_mod_cast hn_N)
      rw [div_lt_iff₀ hε] at hlt_n
      linarith
    have hquad :
        c' * (((p : ℝ) * (n : ℝ) / (q : ℝ)) * (n : ℝ)) ≤
          ((n : ℝ) - 2 * (q : ℝ) ^ 2) * ((n : ℝ) - 3 * (q : ℝ) ^ 2) * ((p : ℝ) / (q : ℝ)) := by
      have hfactor :
          c' * (n : ℝ) ^ 2 ≤ ((n : ℝ) - 2 * (q : ℝ) ^ 2) * ((n : ℝ) - 3 * (q : ℝ) ^ 2) := by
        nlinarith [sq_nonneg (q : ℝ)]
      have hrew1 :
          c' * (((p : ℝ) * (n : ℝ) / (q : ℝ)) * (n : ℝ)) =
            (c' * (n : ℝ) ^ 2) * ((p : ℝ) / (q : ℝ)) := by ring
      rw [hrew1]
      exact mul_le_mul_of_nonneg_right hfactor hpq_nn
    exact hquad.trans hcount_real
  exact le_antisymm hle1 hge1

/-- `unitFracSet m` achieves asymptotic density $1$ for the linear limiter $k(n) = n / m$ for
every $m \ge 1$. -/
theorem pointSetDensity_unitFracSet {m : ℕ} (hm : 1 ≤ m) :
    pointSetDensity (unitFracSet m) (fun n : ℕ ↦ (n : ℝ) / (m : ℝ)) = 1 := by
  rw [← rationalLinearSet_one m]
  simpa [one_mul] using pointSetDensity_rationalLinearSet le_rfl hm

/-- Existence of a positive-quadrant lattice point set of optimal density $1$ for the unit-fraction
linear limiter $k(n) = n / m$ ($m \ge 1$). -/
theorem exists_unitFrac_linear_set {m : ℕ} (hm : 1 ≤ m) :
    ∃ S : Set (ℤ × ℤ), IsPositiveQuadrant S ∧
      IsNoKPlusOneInLine S (fun n : ℕ ↦ (n : ℝ) / (m : ℝ)) ∧
      pointSetDensity S (fun n : ℕ ↦ (n : ℝ) / (m : ℝ)) = 1 :=
  ⟨unitFracSet m, isPositiveQuadrant_unitFracSet m, isNoKPlusOneInLine_unitFracSet hm,
    pointSetDensity_unitFracSet hm⟩

/-- Existence of a positive-quadrant lattice point set of optimal density $1$ for the rational
linear limiter $k(n) = (p n) / q$ ($1 \le p \le q$). -/
theorem exists_rational_linear_set {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    ∃ S : Set (ℤ × ℤ), IsPositiveQuadrant S ∧
      IsNoKPlusOneInLine S (fun n : ℕ ↦ (p : ℝ) * (n : ℝ) / (q : ℝ)) ∧
      pointSetDensity S (fun n : ℕ ↦ (p : ℝ) * (n : ℝ) / (q : ℝ)) = 1 :=
  ⟨rationalLinearSet p q, isPositiveQuadrant_rationalLinearSet p q,
    isNoKPlusOneInLine_rationalLinearSet (hp.trans hpq),
    pointSetDensity_rationalLinearSet hp hpq⟩

end Papers.arxiv_2606_02843
