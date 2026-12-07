module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Wang, "Local Stability and
   Quantitative Bounds for the Betke-Henk-Wills Conjecture", arXiv:2603.00007,
   https://arxiv.org/abs/2603.00007v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2603_00007.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Asymptotic Stability for `L_p` Deformations

This module formalizes Section 6 of Chao Wang's preprint *Quantitative Stability of the
Betke-Henk-Wills Conjecture* (`arXiv:2603.00007v2`, March 2026), identifying the threshold
`p_0` above which the weighted `L_p`-ball `K_p(α)` has the exact same integer hull as the
limit box `K_∞ = ∏_{i=1}^d [-α_i, α_i]`. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_00007.lpWeightedBall`: the weighted `L_p`-ball
  `K_p(α) = { x ∈ ℝ^d : ∑_{i=1}^d |x_i / α_i|^p ≤ 1 }` for `p ≥ 1`.
* `Papers.arxiv_2603_00007.integerHullThreshold`: the threshold
  `p_0 = ln d / min_{1 ≤ ⌊α_i⌋} ln(α_i / ⌊α_i⌋)`, with unfolding lemma
  `integerHullThreshold_def`, exact-formula lemma `integerHullThreshold_eq_of_one_le` (when
  `α_i ≥ 1` for all `i`), and lower bound `one_lt_integerHullThreshold` (`1 < p_0` for `d ≥ 2`).
* `Papers.arxiv_2603_00007.inter_lpWeightedBall_stdLattice_eq`: set-level invariance
  `K_p(α) ∩ ℤ^d = K_∞ ∩ ℤ^d` for `p ≥ max 1 p_0` when `α_i ∉ ℤ`.
* `Papers.arxiv_2603_00007.latticePointCount_lpWeightedBall_eq` and
  `Papers.arxiv_2603_00007.latticePointCount_lpWeightedBall_eq_of_ge_threshold`: invariance
  of the lattice point enumerator `G(K_p, ℤ^d) = G(K_∞, ℤ^d)` for `p ≥ max 1 p_0` (and for
  `p ≥ p_0` directly when `d ≥ 2` and some `⌊α_i⌋ ≥ 1`), with non-vacuity witness
  `latticePointCount_lpWeightedBall_eq_nonvacuous`.
* `Papers.arxiv_2603_00007.latticePointCount_lpWeightedBall_lt_of_int_axis`: strict
  drop `G(K_p, ℤ^d) < G(K_∞, ℤ^d)` when some `α_k ∈ ℤ` and another `α_j ≥ 1`.

## Source correspondence

* Section 6, Theorem 7: `lpWeightedBall`, `integerHullThreshold`,
  `inter_lpWeightedBall_stdLattice_eq`, `latticePointCount_lpWeightedBall_eq`,
  `one_lt_integerHullThreshold`, `latticePointCount_lpWeightedBall_eq_of_ge_threshold`,
  `latticePointCount_lpWeightedBall_lt_of_int_axis`.

## Formalization notes

* Eq. (4) (`main.tex:194`) takes `min_i ln(α_i / ⌊α_i⌋)` over all `i` (requiring `⌊α_i⌋ ≥ 1`),
  and `main.tex:199` states `G(K_p, ℤ^d) < G(K_∞, ℤ^d)` whenever `α_k ∈ ℤ` (which requires
  `d ≥ 2` and `∃ j ≠ k, α_j ≥ 1`, see `integerHullThreshold_edge_counterexample`). See
  `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2603_00007

open Module Set
open scoped Pointwise Topology

/-- The weighted `L_p`-ball `K_p(α) = { x ∈ ℝ^d : ∑_{i=1}^d |x_i / α_i|^p ≤ 1 }` for
`p ≥ 1` and positive semi-axes `α_i > 0`. -/
def lpWeightedBall {d : ℕ} (α : Fin d → ℝ) (hα : ∀ i, 0 < α i) {p : ℝ} (hp : 1 ≤ p) :
    ConvexBody (EuclideanSpace ℝ (Fin d)) where
  carrier := {x : EuclideanSpace ℝ (Fin d) | ∑ i : Fin d, (|x i| / α i) ^ p ≤ 1}
  convex' := by
    have hp_nonneg : 0 ≤ p := zero_le_one.trans hp
    have hterm_conv : ∀ i : Fin d, ConvexOn ℝ Set.univ
        (fun x : EuclideanSpace ℝ (Fin d) ↦ (|x i| / α i) ^ p) := by
      intro i
      have hlin_abs : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin d) ↦ |x i| / α i) := by
        refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc
          |a * x i + b * y i| / α i
              ≤ (|a * x i| + |b * y i|) / α i :=
              div_le_div_of_nonneg_right (abs_add_le _ _) (hα i).le
          _ = a * (|x i| / α i) + b * (|y i| / α i) := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
              ring
      have hrpow : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ p) := convexOn_rpow hp
      have hmono : MonotoneOn (fun t : ℝ ↦ t ^ p) (Set.Ici (0 : ℝ)) := by
        intro u hu v _ huv
        exact Real.rpow_le_rpow hu huv hp_nonneg
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have hlin := hlin_abs.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
      have hx0 : 0 ≤ |x i| / α i := div_nonneg (abs_nonneg _) (hα i).le
      have hy0 : 0 ≤ |y i| / α i := div_nonneg (abs_nonneg _) (hα i).le
      have hxy0 : 0 ≤ |(a • x + b • y) i| / α i := div_nonneg (abs_nonneg _) (hα i).le
      calc
        (|(a • x + b • y) i| / α i) ^ p
            ≤ (a * (|x i| / α i) + b * (|y i| / α i)) ^ p :=
            hmono hxy0 (add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0)) hlin
        _ ≤ a * (|x i| / α i) ^ p + b * (|y i| / α i) ^ p :=
            hrpow.2 hx0 hy0 ha hb hab
    intro x hx y hy a b ha hb hab
    change ∑ i : Fin d, (|(a • x + b • y) i| / α i) ^ p ≤ 1
    calc
      ∑ i : Fin d, (|(a • x + b • y) i| / α i) ^ p
          ≤ ∑ i : Fin d, (a * (|x i| / α i) ^ p + b * (|y i| / α i) ^ p) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact (hterm_conv i).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
      _ = a * (∑ i : Fin d, (|x i| / α i) ^ p) + b * (∑ i : Fin d, (|y i| / α i) ^ p) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ a * 1 + b * 1 := by
            gcongr
            · exact hx
            · exact hy
      _ = 1 := by linarith
  isCompact' := by
    have hp_pos : 0 < p := zero_lt_one.trans_le hp
    have hclosed :
        IsClosed {x : EuclideanSpace ℝ (Fin d) | ∑ i : Fin d, (|x i| / α i) ^ p ≤ 1} := by
      refine isClosed_le ?_ continuous_const
      fun_prop
    have hsub : {x : EuclideanSpace ℝ (Fin d) | ∑ i : Fin d, (|x i| / α i) ^ p ≤ 1} ⊆
        (axisBox α hα : Set (EuclideanSpace ℝ (Fin d))) := by
      intro x hx
      rw [SetLike.mem_coe, mem_axisBox_iff]
      intro i
      have hterm_le : (|x i| / α i) ^ p ≤ 1 := by
        calc
          (|x i| / α i) ^ p ≤ ∑ j : Fin d, (|x j| / α j) ^ p :=
            Finset.single_le_sum
              (fun j _ ↦ Real.rpow_nonneg (div_nonneg (abs_nonneg _) (hα j).le) p)
              (Finset.mem_univ i)
          _ ≤ 1 := hx
      have hdiv_le : |x i| / α i ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have : (1 : ℝ) < (|x i| / α i) ^ p := Real.one_lt_rpow hgt hp_pos
        linarith
      rwa [div_le_one (hα i)] at hdiv_le
    exact (axisBox α hα).isCompact.of_isClosed_subset hclosed hsub
  nonempty' := by
    refine ⟨0, ?_⟩
    have hp_ne : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    simp [hp_ne]

/-- Membership criterion for `lpWeightedBall`. -/
@[simp]
theorem mem_lpWeightedBall_iff {d : ℕ} {α : Fin d → ℝ} {hα : ∀ i, 0 < α i} {p : ℝ}
    {hp : 1 ≤ p} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ lpWeightedBall α hα hp ↔ ∑ i : Fin d, (|x i| / α i) ^ p ≤ 1 :=
  Iff.rfl

/-- Every `lpWeightedBall` is contained in `axisBox α hα`. -/
theorem lpWeightedBall_le_axisBox {d : ℕ} (α : Fin d → ℝ) (hα : ∀ i, 0 < α i)
    {p : ℝ} (hp : 1 ≤ p) :
    lpWeightedBall α hα hp ≤ axisBox α hα := by
  intro x hx
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rw [mem_axisBox_iff]
  intro i
  have hterm_le : (|x i| / α i) ^ p ≤ 1 :=
    (Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (div_nonneg (abs_nonneg _) (hα j).le) p)
      (Finset.mem_univ i)).trans (mem_lpWeightedBall_iff.1 hx)
  have hdiv_le : |x i| / α i ≤ 1 := by
    by_contra hgt
    push Not at hgt
    linarith [Real.one_lt_rpow hgt hp_pos]
  rwa [div_le_one (hα i)] at hdiv_le

/-- The integer-hull threshold `p_0 = ln d / min_{1 ≤ ⌊α_i⌋} ln(α_i / ⌊α_i⌋)` (equal to
`ln d / min_i ln(α_i / ⌊α_i⌋)` whenever `α_i > 1` for all `i`, and `0` when all `α_i < 1`). -/
noncomputable def integerHullThreshold {d : ℕ} (α : Fin d → ℝ) : ℝ :=
  if ∃ i : Fin d, 1 ≤ ⌊α i⌋ then
    Real.log d / sInf ((fun i : Fin d ↦ Real.log (α i / (⌊α i⌋ : ℝ))) ''
      {i : Fin d | 1 ≤ ⌊α i⌋})
  else 0

/-- Unfolding formula for `integerHullThreshold`. -/
theorem integerHullThreshold_def {d : ℕ} (α : Fin d → ℝ) :
    integerHullThreshold α =
      if ∃ i : Fin d, 1 ≤ ⌊α i⌋ then
        Real.log d / sInf ((fun i : Fin d ↦ Real.log (α i / (⌊α i⌋ : ℝ))) ''
          {i : Fin d | 1 ≤ ⌊α i⌋})
      else 0 := by
  unfold integerHullThreshold
  rfl

/-- When `d > 0` and every semi-axis satisfies `1 ≤ α i`, `integerHullThreshold α` agrees
literally with Eq. (4): `ln d / min_i ln(α_i / ⌊α_i⌋)` over all `i : Fin d`. -/
theorem integerHullThreshold_eq_of_one_le {d : ℕ} (hd : 0 < d) (α : Fin d → ℝ)
    (hα : ∀ i, 1 ≤ α i) :
    integerHullThreshold α =
      Real.log d / sInf (Set.range fun i : Fin d ↦ Real.log (α i / (⌊α i⌋ : ℝ))) := by
  have hex : ∃ i : Fin d, 1 ≤ ⌊α i⌋ := ⟨⟨0, hd⟩, Int.le_floor.2 (by exact_mod_cast hα ⟨0, hd⟩)⟩
  have hset : {i : Fin d | 1 ≤ ⌊α i⌋} = Set.univ := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact Int.le_floor.2 (by exact_mod_cast hα i)
  rw [integerHullThreshold_def, ite_eq_left_iff.mpr fun h ↦ absurd hex h, hset, Set.image_univ]

private lemma sInf_log_ratio_pos {d : ℕ} {α : Fin d → ℝ}
    (hex : ∃ i : Fin d, 1 ≤ ⌊α i⌋)
    (hnotInt : ∀ (i : Fin d) (z : ℤ), α i ≠ (z : ℝ)) :
    0 < sInf ((fun i : Fin d ↦ Real.log (α i / (⌊α i⌋ : ℝ))) ''
      {i : Fin d | 1 ≤ ⌊α i⌋}) := by
  let S_log : Set ℝ := (fun i : Fin d ↦ Real.log (α i / (⌊α i⌋ : ℝ))) ''
    {i : Fin d | 1 ≤ ⌊α i⌋}
  have hS_fin : S_log.Finite := (Set.toFinite _).image _
  have hS_ne : S_log.Nonempty := by
    obtain ⟨i, hi⟩ := hex
    exact ⟨_, i, hi, rfl⟩
  have hS_pos : ∀ r ∈ S_log, 0 < r := by
    rintro _ ⟨i, hi, rfl⟩
    have hfl_pos : (0 : ℝ) < (⌊α i⌋ : ℝ) :=
      Int.cast_pos.2 (lt_of_lt_of_le zero_lt_one hi)
    have hfl_lt : (⌊α i⌋ : ℝ) < α i :=
      lt_of_le_of_ne (Int.floor_le (α i)) (hnotInt i ⌊α i⌋).symm
    exact Real.log_pos ((one_lt_div hfl_pos).2 hfl_lt)
  let F : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ 1 ≤ ⌊α i⌋
  have hF_ne : F.Nonempty := by
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨i₀, hi₀_mem, hi₀_min⟩ :=
    Finset.exists_min_image F (fun i : Fin d ↦ Real.log (α i / (⌊α i⌋ : ℝ))) hF_ne
  have hi₀_cond : 1 ≤ ⌊α i₀⌋ := (Finset.mem_filter.1 hi₀_mem).2
  have heq : sInf S_log = Real.log (α i₀ / (⌊α i₀⌋ : ℝ)) := by
    refine le_antisymm (csInf_le hS_fin.bddBelow ⟨i₀, hi₀_cond, rfl⟩) ?_
    refine le_csInf hS_ne ?_
    rintro _ ⟨i, hi, rfl⟩
    exact hi₀_min i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
  change 0 < sInf S_log
  rw [heq]
  exact hS_pos _ ⟨i₀, hi₀_cond, rfl⟩

/-- **Integer Hull Set Invariance**: if `α_i > 0` and `α_i ∉ ℤ` for all `1 ≤ i ≤ d`, then for
every `p ≥ max 1 p_0`, the weighted `L_p`-ball `K_p(α)` and the box `K_∞ = ∏_{i=1}^d [-α_i, α_i]`
have the exact same intersection with `ℤ^d`. -/
theorem inter_lpWeightedBall_stdLattice_eq {d : ℕ} (α : Fin d → ℝ) (hα : ∀ i, 0 < α i)
    (hnotInt : ∀ (i : Fin d) (z : ℤ), α i ≠ (z : ℝ)) {p : ℝ} (hp : 1 ≤ p)
    (hp0 : integerHullThreshold α ≤ p) :
    ((lpWeightedBall α hα hp : ConvexBody _) : Set (EuclideanSpace ℝ (Fin d))) ∩
        (stdLattice d : Set (EuclideanSpace ℝ (Fin d))) =
      ((axisBox α hα : ConvexBody _) : Set (EuclideanSpace ℝ (Fin d))) ∩
        (stdLattice d : Set (EuclideanSpace ℝ (Fin d))) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  refine Set.Subset.antisymm
    (fun x ⟨hxKp, hxLat⟩ ↦ ⟨lpWeightedBall_le_axisBox α hα hp hxKp, hxLat⟩) ?_
  rintro x ⟨hxBox, hxLat⟩
  refine ⟨?_, hxLat⟩
  rw [SetLike.mem_coe, mem_lpWeightedBall_iff]
  by_cases hex : ∃ i : Fin d, 1 ≤ ⌊α i⌋
  · have hd_pos : 0 < d := by
      obtain ⟨i, _⟩ := hex
      exact Fin.pos i
    let S_log : Set ℝ := (fun i : Fin d ↦ Real.log (α i / (⌊α i⌋ : ℝ))) ''
      {i : Fin d | 1 ≤ ⌊α i⌋}
    have hS_fin : S_log.Finite := (Set.toFinite _).image _
    have hsInf_pos : 0 < sInf S_log := sInf_log_ratio_pos hex hnotInt
    have hp_ge : Real.log d / sInf S_log ≤ p := by
      simpa [integerHullThreshold_def, hex, S_log] using hp0
    have hd_mul : (d : ℝ) * Real.exp (-p * sInf S_log) ≤ 1 := by
      have hmul : Real.log d ≤ p * sInf S_log := (div_le_iff₀ hsInf_pos).1 hp_ge
      have hexp : Real.exp (Real.log d) ≤ Real.exp (p * sInf S_log) := Real.exp_le_exp.2 hmul
      rw [Real.exp_log (Nat.cast_pos.2 hd_pos)] at hexp
      calc
        (d : ℝ) * Real.exp (-p * sInf S_log)
            ≤ Real.exp (p * sInf S_log) * Real.exp (-p * sInf S_log) :=
            mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
        _ = Real.exp (p * sInf S_log + (-p * sInf S_log)) := (Real.exp_add _ _).symm
        _ = 1 := by simp
    calc
      ∑ i : Fin d, (|x i| / α i) ^ p
          ≤ ∑ _ : Fin d, Real.exp (-p * sInf S_log) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            obtain ⟨z, hz⟩ := mem_stdLattice_iff.1 (SetLike.mem_coe.1 hxLat) i
            have hxi := (mem_axisBox_iff.1 hxBox) i
            rw [hz] at hxi ⊢
            have hz_le_fl : |z| ≤ ⌊α i⌋ := by
              have hpos : (z : ℝ) ≤ α i := (abs_le.1 hxi).2
              have hneg : ((-z : ℤ) : ℝ) ≤ α i := by
                push_cast
                linarith [(abs_le.1 hxi).1]
              have h1 := Int.le_floor.2 hpos
              have h2 := Int.le_floor.2 hneg
              exact abs_le.2 ⟨by omega, h1⟩
            by_cases hfl1 : 1 ≤ ⌊α i⌋
            · have hfl_pos : (0 : ℝ) < (⌊α i⌋ : ℝ) :=
                Int.cast_pos.2 (lt_of_lt_of_le zero_lt_one hfl1)
              have hz_real_le : |(z : ℝ)| ≤ (⌊α i⌋ : ℝ) := by exact_mod_cast hz_le_fl
              have hbase_le : |(z : ℝ)| / α i ≤ (⌊α i⌋ : ℝ) / α i :=
                div_le_div_of_nonneg_right hz_real_le (hα i).le
              have hrpow_le : (|(z : ℝ)| / α i) ^ p ≤ ((⌊α i⌋ : ℝ) / α i) ^ p :=
                Real.rpow_le_rpow (div_nonneg (abs_nonneg _) (hα i).le) hbase_le hp_pos.le
              have hlog_ge : sInf S_log ≤ Real.log (α i / (⌊α i⌋ : ℝ)) :=
                csInf_le hS_fin.bddBelow ⟨i, hfl1, rfl⟩
              have hratio_eq : (⌊α i⌋ : ℝ) / α i = (α i / (⌊α i⌋ : ℝ))⁻¹ :=
                (inv_div (α i) (⌊α i⌋ : ℝ)).symm
              rw [hratio_eq, Real.rpow_def_of_pos (inv_pos.2 (div_pos (hα i) hfl_pos)),
                Real.log_inv] at hrpow_le
              refine hrpow_le.trans (Real.exp_le_exp.2 ?_)
              nlinarith
            · have hfl_nonneg : 0 ≤ ⌊α i⌋ := Int.floor_nonneg.2 (hα i).le
              obtain ⟨hz_neg_le, hz_pos_le⟩ := abs_le.1 hz_le_fl
              have hz0 : z = 0 := by omega
              simp only [hz0, Int.cast_zero, abs_zero, zero_div, Real.zero_rpow hp_pos.ne']
              exact (Real.exp_pos _).le
      _ = (d : ℝ) * Real.exp (-p * sInf S_log) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 := hd_mul
  · push Not at hex
    have hsum0 : ∑ i : Fin d, (|x i| / α i) ^ p = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      obtain ⟨z, hz⟩ := mem_stdLattice_iff.1 (SetLike.mem_coe.1 hxLat) i
      have hxi := (mem_axisBox_iff.1 hxBox) i
      rw [hz] at hxi ⊢
      have h1 : z ≤ ⌊α i⌋ := Int.le_floor.2 (abs_le.1 hxi).2
      have h2 : -z ≤ ⌊α i⌋ := Int.le_floor.2 (by push_cast; linarith [(abs_le.1 hxi).1])
      have hfl_nonneg : 0 ≤ ⌊α i⌋ := Int.floor_nonneg.2 (hα i).le
      have hfl_lt1 : ⌊α i⌋ < 1 := hex i
      have hz0 : z = 0 := by omega
      simp [hz0, Real.zero_rpow hp_pos.ne']
    linarith

/-- **Integer Hull Threshold**: if `α_i > 0` and `α_i ∉ ℤ` for all `1 ≤ i ≤ d`, then for
every `p ≥ max 1 p_0`, the weighted `L_p`-ball `K_p(α)` contains the exact same integer lattice
points as `K_∞ = ∏_{i=1}^d [-α_i, α_i]`, so `G(K_p, ℤ^d) = G(K_∞, ℤ^d)`. -/
theorem latticePointCount_lpWeightedBall_eq {d : ℕ} (α : Fin d → ℝ) (hα : ∀ i, 0 < α i)
    (hnotInt : ∀ (i : Fin d) (z : ℤ), α i ≠ (z : ℝ)) {p : ℝ} (hp : 1 ≤ p)
    (hp0 : integerHullThreshold α ≤ p) :
    latticePointCount (stdLattice d) (lpWeightedBall α hα hp) =
      latticePointCount (stdLattice d) (axisBox α hα) := by
  rw [latticePointCount_def, latticePointCount_def,
    inter_lpWeightedBall_stdLattice_eq α hα hnotInt hp hp0]

/-- In dimension `d ≥ 2`, if at least one semi-axis has `⌊α_i⌋ ≥ 1` and all semi-axes are
non-integral, then `1 < integerHullThreshold α`. -/
theorem one_lt_integerHullThreshold {d : ℕ} {α : Fin d → ℝ} (hd : 2 ≤ d)
    (hex : ∃ i : Fin d, 1 ≤ ⌊α i⌋)
    (hnotInt : ∀ (i : Fin d) (z : ℤ), α i ≠ (z : ℝ)) :
    1 < integerHullThreshold α := by
  let S_log : Set ℝ := (fun i : Fin d ↦ Real.log (α i / (⌊α i⌋ : ℝ))) ''
    {i : Fin d | 1 ≤ ⌊α i⌋}
  have hS_fin : S_log.Finite := (Set.toFinite _).image _
  have hsInf_pos : 0 < sInf S_log := sInf_log_ratio_pos hex hnotInt
  obtain ⟨i, hi⟩ := hex
  have hfl_ge_one : (1 : ℝ) ≤ (⌊α i⌋ : ℝ) := by exact_mod_cast hi
  have hfl_pos : (0 : ℝ) < (⌊α i⌋ : ℝ) := zero_lt_one.trans_le hfl_ge_one
  have hα_pos : 0 < α i := hfl_pos.trans_le (Int.floor_le (α i))
  have hratio_lt_two : α i / (⌊α i⌋ : ℝ) < 2 := by
    rw [div_lt_iff₀ hfl_pos]
    linarith [Int.lt_floor_add_one (α i)]
  have hlog_lt_log2 : Real.log (α i / (⌊α i⌋ : ℝ)) < Real.log 2 :=
    Real.log_lt_log (div_pos hα_pos hfl_pos) hratio_lt_two
  have hlog2_le_logd : Real.log 2 ≤ Real.log d :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hd)
  have hsInf_lt_logd : sInf S_log < Real.log d :=
    (csInf_le hS_fin.bddBelow ⟨i, hi, rfl⟩).trans_lt (hlog_lt_log2.trans_le hlog2_le_logd)
  rw [integerHullThreshold_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨i, hi⟩ h]
  exact (one_lt_div hsInf_pos).2 hsInf_lt_logd

/-- **Integer Hull Threshold (Dimension `d ≥ 2`)**: when `d ≥ 2`, some semi-axis satisfies
`⌊α_i⌋ ≥ 1`, and all semi-axes are positive and non-integral, `p ≥ p_0` automatically implies
`1 < p` and hence `G(K_p, ℤ^d) = G(K_∞, ℤ^d)`. -/
theorem latticePointCount_lpWeightedBall_eq_of_ge_threshold {d : ℕ} (hd : 2 ≤ d)
    (α : Fin d → ℝ) (hα : ∀ i, 0 < α i) (hex : ∃ i : Fin d, 1 ≤ ⌊α i⌋)
    (hnotInt : ∀ (i : Fin d) (z : ℤ), α i ≠ (z : ℝ)) {p : ℝ}
    (hp0 : integerHullThreshold α ≤ p) :
    latticePointCount (stdLattice d)
      (lpWeightedBall α hα ((one_lt_integerHullThreshold hd hex hnotInt).le.trans hp0)) =
      latticePointCount (stdLattice d) (axisBox α hα) :=
  latticePointCount_lpWeightedBall_eq α hα hnotInt
    ((one_lt_integerHullThreshold hd hex hnotInt).le.trans hp0) hp0

/-- Non-degenerate `d = 2` non-vacuity witness (`α = (5 / 2, 3 / 2)`): at the threshold
`p = p_0(α)`, we have `1 < p_0(α)` and `G(K_{p_0}, ℤ^2) = G(K_∞, ℤ^2)`. -/
theorem latticePointCount_lpWeightedBall_eq_nonvacuous :
    let α : Fin 2 → ℝ := ![5 / 2, 3 / 2]
    ∃ (hα : ∀ i : Fin 2, 0 < α i) (hp : 1 < integerHullThreshold α),
      latticePointCount (stdLattice 2) (lpWeightedBall α hα hp.le) =
        latticePointCount (stdLattice 2) (axisBox α hα) := by
  intro α
  have hα : ∀ i : Fin 2, 0 < α i := by
    intro i; fin_cases i <;> norm_num [α]
  have hex : ∃ i : Fin 2, 1 ≤ ⌊α i⌋ :=
    ⟨0, Int.le_floor.2 (by simp only [α, Matrix.cons_val_zero]; norm_num)⟩
  have hnotInt : ∀ (i : Fin 2) (z : ℤ), α i ≠ (z : ℝ) := by
    intro i z hz
    fin_cases i
    · dsimp [α] at hz
      have h2z : (2 * z : ℤ) = 5 := by
        rw [← @Int.cast_inj ℝ]
        push_cast
        linarith
      omega
    · dsimp [α] at hz
      have h2z : (2 * z : ℤ) = 3 := by
        rw [← @Int.cast_inj ℝ]
        push_cast
        linarith
      omega
  have hp : 1 < integerHullThreshold α := one_lt_integerHullThreshold (by decide) hex hnotInt
  exact ⟨hα, hp, latticePointCount_lpWeightedBall_eq α hα hnotInt hp.le le_rfl⟩


/-- **Necessity of Non-Integral Semi-Axes**: whenever some semi-axis `α_k` is an integer and
at least one other semi-axis `α_j` (`j ≠ k`) satisfies `α_j ≥ 1`, every finite `L_p`-ball
(`p ≥ 1`) strictly excludes the integer point `α_k e_k + e_j ∈ K_∞ ∩ ℤ^d`, so
`G(K_p, ℤ^d) < G(K_∞, ℤ^d)`. -/
theorem latticePointCount_lpWeightedBall_lt_of_int_axis {d : ℕ} (α : Fin d → ℝ)
    (hα : ∀ i, 0 < α i) {k j : Fin d} (hjk : j ≠ k) {m : ℤ} (hm : α k = (m : ℝ))
    (hαj : 1 ≤ α j) {p : ℝ} (hp : 1 ≤ p) :
    latticePointCount (stdLattice d) (lpWeightedBall α hα hp) <
      latticePointCount (stdLattice d) (axisBox α hα) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hm_pos : 0 < m := Int.cast_pos.1 (hm ▸ hα k)
  have hsub : ((lpWeightedBall α hα hp : ConvexBody _) : Set (EuclideanSpace ℝ (Fin d))) ∩
      (stdLattice d : Set (EuclideanSpace ℝ (Fin d))) ⊆
      ((axisBox α hα : ConvexBody _) : Set (EuclideanSpace ℝ (Fin d))) ∩
      (stdLattice d : Set (EuclideanSpace ℝ (Fin d))) :=
    fun _ ⟨hxKp, hxLat⟩ ↦ ⟨lpWeightedBall_le_axisBox α hα hp hxKp, hxLat⟩
  refine latticePointCount_lt_of_inter_ssubset ⟨hsub, ?_⟩
  intro hsup
  let z : EuclideanSpace ℝ (Fin d) :=
    (m : ℝ) • EuclideanSpace.basisFun (Fin d) ℝ k +
      (1 : ℝ) • EuclideanSpace.basisFun (Fin d) ℝ j
  have hz_box : z ∈ axisBox α hα := by
    rw [mem_axisBox_iff]
    intro i
    by_cases hik : i = k
    · have hzk : z k = (m : ℝ) := by simp [z, EuclideanSpace.basisFun_apply, hjk]
      rw [hik, hzk, hm, abs_of_pos (Int.cast_pos.2 hm_pos)]
    · by_cases hij : i = j
      · simp [z, hij, EuclideanSpace.basisFun_apply, Ne.symm hjk, hαj]
      · simp [z, EuclideanSpace.basisFun_apply, hik, hij, (hα i).le]
  have hz_lat : z ∈ stdLattice d := by
    have hk_mem : (m : ℝ) • EuclideanSpace.basisFun (Fin d) ℝ k ∈ stdLattice d := by
      simpa [Int.cast_smul_eq_zsmul] using Submodule.smul_mem (stdLattice d) m
        (basisFun_mem_stdLattice k)
    have hj_mem : (1 : ℝ) • EuclideanSpace.basisFun (Fin d) ℝ j ∈ stdLattice d := by
      simpa [Int.cast_smul_eq_zsmul] using Submodule.smul_mem (stdLattice d) (1 : ℤ)
        (basisFun_mem_stdLattice j)
    exact Submodule.add_mem _ hk_mem hj_mem
  have hz_Kp : z ∈ lpWeightedBall α hα hp := (hsup ⟨hz_box, hz_lat⟩).1
  rw [mem_lpWeightedBall_iff] at hz_Kp
  have hk_term : (|z k| / α k) ^ p = 1 := by
    have hk_coord : |z k| = α k := by
      have hzk : z k = (m : ℝ) := by simp [z, EuclideanSpace.basisFun_apply, hjk]
      rw [hzk, hm, abs_of_pos (Int.cast_pos.2 hm_pos)]
    rw [hk_coord, div_self (hα k).ne', Real.one_rpow]
  have hj_term_pos : 0 < (|z j| / α j) ^ p := by
    have hj_coord : |z j| = 1 := by
      simp [z, EuclideanSpace.basisFun_apply, Ne.symm hjk]
    rw [hj_coord]
    exact Real.rpow_pos_of_pos (div_pos zero_lt_one (hα j)) p
  have hsum_gt : 1 < ∑ i : Fin d, (|z i| / α i) ^ p := by
    have hpair : (|z k| / α k) ^ p + (|z j| / α j) ^ p ≤
        ∑ i : Fin d, (|z i| / α i) ^ p :=
      Finset.add_le_sum (fun i _ ↦ Real.rpow_nonneg (div_nonneg (abs_nonneg _) (hα i).le) p)
        (Finset.mem_univ k) (Finset.mem_univ j) (Ne.symm hjk)
    linarith
  linarith

/-- Explicit 2-dimensional edge case (`α = (1, 1 / 2)`) showing that having an integer semi-axis
`α_0 = 1 ∈ ℤ` does not by itself force `G(K_p, ℤ^d) < G(K_∞, ℤ^d)` when all other semi-axes
satisfy `α_j < 1`: for every `p ≥ 1`, `G(K_p, ℤ^2) = G(K_∞, ℤ^2)`. -/
theorem integerHullThreshold_edge_counterexample :
    let α : Fin 2 → ℝ := ![1, 1 / 2]
    let hα : ∀ i : Fin 2, 0 < α i := by
      intro i; fin_cases i <;> norm_num [α]
    ∀ (p : ℝ) (hp : 1 ≤ p),
      latticePointCount (stdLattice 2) (lpWeightedBall α hα hp) =
        latticePointCount (stdLattice 2) (axisBox α hα) := by
  intro α hα p hp
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hset_eq : ((lpWeightedBall α hα hp : ConvexBody _) : Set (EuclideanSpace ℝ (Fin 2))) ∩
      (stdLattice 2 : Set (EuclideanSpace ℝ (Fin 2))) =
      ((axisBox α hα : ConvexBody _) : Set (EuclideanSpace ℝ (Fin 2))) ∩
      (stdLattice 2 : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine Set.Subset.antisymm
      (fun _ ⟨hxKp, hxLat⟩ ↦ ⟨lpWeightedBall_le_axisBox α hα hp hxKp, hxLat⟩) ?_
    rintro x ⟨hxBox, hxLat⟩
    refine ⟨?_, hxLat⟩
    rw [SetLike.mem_coe, mem_lpWeightedBall_iff, Fin.sum_univ_two]
    obtain ⟨z₀, hz₀⟩ := mem_stdLattice_iff.1 (SetLike.mem_coe.1 hxLat) 0
    obtain ⟨z₁, hz₁⟩ := mem_stdLattice_iff.1 (SetLike.mem_coe.1 hxLat) 1
    have hx0 : |(z₀ : ℝ)| ≤ 1 := by
      simpa [hz₀, α] using (mem_axisBox_iff.1 hxBox) 0
    have hx1 : |(z₁ : ℝ)| ≤ 1 / 2 := by
      simpa [hz₁, α] using (mem_axisBox_iff.1 hxBox) 1
    have hz₁_int : |z₁| < 1 := by
      have : |(z₁ : ℝ)| < 1 := by linarith
      exact_mod_cast this
    obtain ⟨hz₁_gt, hz₁_lt⟩ := abs_lt.1 hz₁_int
    have hz₁0 : z₁ = 0 := by omega
    have hterm0 : (|x 0| / α 0) ^ p ≤ 1 := by
      have hdiv : |x 0| / α 0 ≤ 1 := by
        simp only [hz₀, α, Matrix.cons_val_zero, div_one]
        exact hx0
      exact Real.rpow_le_one (div_nonneg (abs_nonneg _) (hα 0).le) hdiv hp_pos.le
    have hterm1 : (|x 1| / α 1) ^ p = 0 := by
      simp [hz₁, hz₁0, Real.zero_rpow hp_pos.ne']
    linarith
  rw [latticePointCount_def, latticePointCount_def, hset_eq]

end Papers.arxiv_2603_00007
