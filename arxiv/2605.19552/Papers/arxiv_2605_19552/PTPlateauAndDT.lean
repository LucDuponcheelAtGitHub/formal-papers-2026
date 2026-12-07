module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Alexandrov, Albrecht Klemm, Boris
   Pioline, "Large Order Enumerative Geometry, Black Holes and Black Rings", arXiv:2605.19552
   (v3), https://arxiv.org/abs/2605.19552, DOI: https://doi.org/10.21468/SciPostPhys.21.5.118.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19552.PTInvariants

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.Geometric
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Plateau, Halo, and Donaldson–Thomas Regimes

Formalizes Sections 4.3, 4.4, and 5 (`DTgrowthpap_v1.tex:2901–3145`) of `arXiv:2605.19552v3`
(*Large Order Enumerative Geometry, Black Holes and Black Rings*):

1. **§4.3 Plateau (`\eqref{2937}`–`\eqref{genplateau2}`)**:
   - Plateau generating series `ptPlateauSeries` derived by cancelling `(1 + q)²` between the
     `k = 2, d₁ = 1` genus-`0` plethystic mode and `g ≥ 2` degree-`(d - 2)` core states
     (`ptPlateauSeries_eq_k2_halo_mul_core_ge_two`).
   - Exact `[q^m]` expansion `coeff_ptPlateauSeries_eq_sum` (`\eqref{genplateau}`).
   - Exact linear growth formula `coeff_ptPlateauSeries_eq_linear_of_ge` for `m ≥ g_d`
     (`\eqref{genplateau2}`).
2. **§4.4 After the Plateau (`\eqref{genfunhalo}`–`\eqref{asymphalo}`)**:
   - Halo degree-`d` generating series `ptHaloDegreeSeries` derived from the `k = 1, g = 0` MNOP
     exponential (`coeff_exp_subst_halo_eq_ptHaloDegreeSeries`, `\eqref{genfunhalo}`).
   - Exact factorial coefficient `ptHaloCoeffC` (`\eqref{2988}`), large-`m` scaling
     `ptHaloCoeffC_signed_isEquivalent` (`\eqref{2995}`), dominant `(d₁ = 1, k₁ = d)` asymptotic
     `coeff_ptHaloDegreeSeries_signed_isEquivalent` (`\eqref{asymphalo}`), and logarithmic slope
     `2d - 1` (`log_abs_coeff_ptHaloDegreeSeries_div_log_tendsto`).
3. **§5 Donaldson–Thomas Invariants (`\eqref{eqn:DTPTrelation}`–`\eqref{asDT}`)**:
   - `macMahonSignedLaurent`, `dtPartitionSeries = M(-q)^{χ_X} Z_{PT}` (`\eqref{eqn:DTPTrelation}`),
     `dtInvariant`, and Castelnuovo lower bound `dtInvariant_eq_zero_of_lt_min`.
   - Core MacMahon convolution `dtCoreApproxCoeff` (`\eqref{genDTap}`), alternating sum evaluation
     `alternating_sum_ptShellSum_one_eq_gv_one`, and `m^{2/3}` logarithmic growth transfer
     `log_abs_dtCoreEnvelopeApprox_div_rpow_tendsto` (`\eqref{asomchi}` → `\eqref{asDT}`).

## Source correspondence

- `DTgrowthpap_v1.tex` (`arXiv:2605.19552v3`), §§4.3–5: `\eqref{2937}`–`\eqref{asDT}`.
-/

public section

namespace Papers.arxiv_2605_19552

open Asymptotics Filter
open scoped LaurentSeries PowerSeries Topology

/-! ### 1. Plateau Regime (`\eqref{2937}`–`\eqref{genplateau2}`) -/

section Plateau

/-- Plateau generating Laurent series
`Z_{pl}^{(d)}(q) = -(1/2) GV_1^{(0)} ∑_{g = 2}^{g_max(d - 2)} GV_{d - 2}^{(g)} (1 + q)^{2g - 4}
q^{3 - g} (1 - q)⁻²` (`\eqref{2937}`, `DTgrowthpap_v1.tex:2938`). -/
@[expose] noncomputable def ptPlateauSeries (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) (d : ℕ) :
    LaurentSeries ℚ :=
  (-(1 / 2 : ℚ) * (gv 1 0 : ℚ)) •
    ∑ g ∈ Finset.Icc 2 (gmax (d - 2)),
      (gv (d - 2) g : ℚ) •
        ((1 + HahnSeries.single (1 : ℤ) (1 : ℚ)) ^ (2 * g - 4) *
          HahnSeries.single (3 - (g : ℤ)) (1 : ℚ) * laurentInvOneSubSq)

/-- **Derivation of `ptPlateauSeries` from the MNOP plethystic formula
(`DTgrowthpap_v1.tex:2905–2939`)**: multiplying the `k = 2` Adams mode
`(1/2) ψ_2(GV_1^{(0)} ptGenusFactor 0)|_{q → -q}` by the `g ≥ 2` core degree-`(d - 2)` series
cancels `(1 + q)²` identically and yields `ptPlateauSeries`. -/
theorem ptPlateauSeries_eq_k2_halo_mul_core_ge_two (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) (d : ℕ) :
    ((1 / 2 : ℚ) • laurentNegQ ℚ (laurentAdams ℚ 2 ((gv 1 0 : ℚ) • ptGenusFactor 0))) *
      (∑ g ∈ Finset.Icc 2 (gmax (d - 2)),
        (gv (d - 2) g : ℚ) •
          ((1 + HahnSeries.single (1 : ℤ) (1 : ℚ)) ^ (2 * g - 2) *
            HahnSeries.single (1 - (g : ℤ)) (1 : ℚ))) =
      ptPlateauSeries gmax gv d := by
  set q : LaurentSeries ℚ := HahnSeries.single (1 : ℤ) (1 : ℚ)
  let ψ2 : LaurentSeries ℚ →+* LaurentSeries ℚ := laurentAdamsRingHom ℚ 2 (by decide)
  have hψ2_eq : ∀ x, laurentAdams ℚ 2 x = ψ2 x := fun x ↦
    laurentAdams_apply_of_pos (by decide) x
  have hψ2_q : ψ2 q = q ^ 2 := by
    rw [← hψ2_eq, laurentAdams_single (by decide), sq, HahnSeries.single_mul_single]; norm_num
  have hneg_q : laurentNegQ ℚ q = -q := by
    ext m; simp [q, HahnSeries.coeff_single]
  have hA_mul : laurentNegQ ℚ (ψ2 (ptGenusFactor 0)) * ((1 + q) ^ 2 * (1 - q) ^ 2) = -q ^ 2 := by
    have hbase : ptGenusFactor 0 * (1 - q) ^ 2 = -q := by
      rw [ptGenusFactor_def, ite_eq_left rfl, neg_mul, mul_assoc, laurentInvOneSubSq_mul_one_sub_sq,
        mul_one]
    have hmap := congrArg (laurentNegQ ℚ ∘ ψ2) hbase
    simp only [Function.comp_apply, map_mul, map_pow, map_sub, map_one, map_neg, hψ2_q, hneg_q,
      neg_sq] at hmap
    calc laurentNegQ ℚ (ψ2 (ptGenusFactor 0)) * ((1 + q) ^ 2 * (1 - q) ^ 2)
        = laurentNegQ ℚ (ψ2 (ptGenusFactor 0)) * (1 - q ^ 2) ^ 2 := by ring
      _ = -(q ^ 2) := hmap
  have hA_cancel : laurentNegQ ℚ (ψ2 (ptGenusFactor 0)) * (1 + q) ^ 2 =
      -(q ^ 2 * laurentInvOneSubSq) := by
    calc laurentNegQ ℚ (ψ2 (ptGenusFactor 0)) * (1 + q) ^ 2
        = laurentNegQ ℚ (ψ2 (ptGenusFactor 0)) * (1 + q) ^ 2 *
            (laurentInvOneSubSq * (1 - q) ^ 2) := by
          rw [laurentInvOneSubSq_mul_one_sub_sq, mul_one]
      _ = (laurentNegQ ℚ (ψ2 (ptGenusFactor 0)) * ((1 + q) ^ 2 * (1 - q) ^ 2)) *
            laurentInvOneSubSq := by ring
      _ = -(q ^ 2 * laurentInvOneSubSq) := by rw [hA_mul]; ring
  rw [laurentAdams_smul, hψ2_eq, laurentNegQ_smul, smul_smul, ptPlateauSeries,
    smul_mul_assoc, Finset.mul_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  have hg2 : 2 ≤ g := (Finset.mem_Icc.mp hg).1
  rw [mul_smul_comm, smul_smul, smul_smul, show 2 * g - 2 = 2 + (2 * g - 4) by omega,
    pow_add (1 + q) 2]
  have hq_shift : q ^ 2 * HahnSeries.single (1 - (g : ℤ)) (1 : ℚ) =
      HahnSeries.single (3 - (g : ℤ)) (1 : ℚ) := by
    rw [sq, HahnSeries.single_mul_single, HahnSeries.single_mul_single,
      show (1 : ℤ) + 1 + (1 - (g : ℤ)) = 3 - (g : ℤ) by ring, mul_one, mul_one]
  have hterm : laurentNegQ ℚ (ψ2 (ptGenusFactor 0)) *
      (((1 + q) ^ 2 * (1 + q) ^ (2 * g - 4)) * HahnSeries.single (1 - (g : ℤ)) 1) =
      -((1 + q) ^ (2 * g - 4) * HahnSeries.single (3 - (g : ℤ)) 1 * laurentInvOneSubSq) := by
    calc laurentNegQ ℚ (ψ2 (ptGenusFactor 0)) *
            (((1 + q) ^ 2 * (1 + q) ^ (2 * g - 4)) * HahnSeries.single (1 - (g : ℤ)) 1)
        = (laurentNegQ ℚ (ψ2 (ptGenusFactor 0)) * (1 + q) ^ 2) *
            (1 + q) ^ (2 * g - 4) * HahnSeries.single (1 - (g : ℤ)) 1 := by ring
      _ = -((1 + q) ^ (2 * g - 4) * (q ^ 2 * HahnSeries.single (1 - (g : ℤ)) 1) *
            laurentInvOneSubSq) := by rw [hA_cancel]; ring
      _ = -((1 + q) ^ (2 * g - 4) * HahnSeries.single (3 - (g : ℤ)) 1 * laurentInvOneSubSq) := by
            rw [hq_shift]
  rw [hterm, smul_neg, ← neg_smul]
  congr 1
  ring

/-- **Coefficient expansion on the plateau (`\eqref{genplateau}`, `DTgrowthpap_v1.tex:2943`)**:
with `g_d = g_max(d - 2) - 1`, `[q^m] Z_{pl}^{(d)}(q) = -(1/2) GV_1^{(0)}
∑_{k = 1 - g_d}^{\min(m, g_d) - 1} (m - k) S_2(d - 2, k)`. -/
theorem coeff_ptPlateauSeries_eq_sum (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) (d : ℕ) (m : ℤ) :
    let gd : ℤ := (gmax (d - 2) : ℤ) - 1
    (ptPlateauSeries gmax gv d).coeff m =
      -(1 / 2 : ℚ) * (gv 1 0 : ℚ) *
        ∑ k ∈ Finset.Icc (1 - gd) (min m gd - 1),
          ((m - k : ℤ) : ℚ) * (ptShellSum 2 gmax gv (d - 2) k : ℚ) := by
  intro gd
  set S2series : LaurentSeries ℚ :=
    ∑ g ∈ Finset.Icc 2 (gmax (d - 2)),
      (gv (d - 2) g : ℚ) •
        ((1 + HahnSeries.single (1 : ℤ) (1 : ℚ)) ^ (2 * g - 4) *
          HahnSeries.single (2 - (g : ℤ)) (1 : ℚ))
  have hS2_coeff : ∀ k : ℤ, S2series.coeff k = (ptShellSum 2 gmax gv (d - 2) k : ℚ) := by
    intro k
    rw [HahnSeries.coeff_sum, ptShellSum_def, Int.cast_sum]
    have hsplit : Finset.range (gmax (d - 2) + 1) =
        Finset.range (min 2 (gmax (d - 2) + 1)) ∪ Finset.Icc 2 (gmax (d - 2)) := by
      ext g; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_union (by
      rw [Finset.disjoint_left]; intro g hg1 hg2
      simp only [Finset.mem_range, Finset.mem_Icc] at hg1 hg2; omega)]
    have hlow : (∑ x ∈ Finset.range (min 2 (gmax (d - 2) + 1)),
        ((if (k.natAbs : ℤ) + 2 ≤ (x : ℤ) then
          gv (d - 2) x * (Nat.choose (Int.toNat (2 * ((x : ℤ) - 2)))
            (Int.toNat ((x : ℤ) - 2 - k)) : ℤ) else 0 : ℤ) : ℚ)) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.mem_range] at hx
      rw [ite_eq_right (by omega), Int.cast_zero]
    rw [hlow, zero_add]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    have hg2 : 2 ≤ g := (Finset.mem_Icc.mp hg).1
    rw [HahnSeries.coeff_smul, HahnSeries.coeff_mul_single, mul_one, smul_eq_mul]
    have hpow : (1 + HahnSeries.single (1 : ℤ) (1 : ℚ)) ^ (2 * g - 4) =
        ∑ j ∈ Finset.range (2 * g - 4 + 1),
          HahnSeries.single (j : ℤ) (Nat.choose (2 * g - 4) j : ℚ) := by
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_pow, mul_one, HahnSeries.single_pow, one_pow, nsmul_one,
        mul_comm (HahnSeries.single (j : ℤ) (1 : ℚ)),
        ← map_natCast (algebraMap ℚ (LaurentSeries ℚ)), algebraMap_laurent_mul_eq_smul]
      ext n; simp [HahnSeries.coeff_smul, HahnSeries.coeff_single]
    rw [hpow, HahnSeries.coeff_sum]
    by_cases hcond : (k.natAbs : ℤ) + 2 ≤ (g : ℤ)
    · rw [ite_eq_left hcond, Int.cast_mul, Int.cast_natCast]
      congr 1
      set j : ℕ := (k - (2 - (g : ℤ))).toNat
      have hj_le : j ≤ 2 * g - 4 := by omega
      have hj_eq : k - (2 - (g : ℤ)) = (j : ℤ) := by omega
      rw [Finset.sum_eq_single j]
      · rw [hj_eq, HahnSeries.coeff_single_same]
        congr 1; rw [← Nat.choose_symm hj_le]; congr 1 <;> omega
      · intro i _ hij; exact HahnSeries.coeff_single_of_ne (by omega)
      · exact fun hj_not ↦ absurd (Finset.mem_range.mpr (by omega)) hj_not
    · rw [ite_eq_right hcond, Int.cast_zero]
      suffices hzero : ∑ i ∈ Finset.range (2 * g - 4 + 1),
          (HahnSeries.single (i : ℤ) (Nat.choose (2 * g - 4) i : ℚ)).coeff (k - (2 - (g : ℤ))) =
            0 by rw [hzero, mul_zero]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi; exact HahnSeries.coeff_single_of_ne (by omega)
  have hS2_supp : ∀ k : ℤ, k < 1 - gd ∨ gd - 1 < k → S2series.coeff k = 0 := by
    intro k hk
    rw [hS2_coeff, ptShellSum_def, Int.cast_eq_zero]
    refine Finset.sum_eq_zero fun g hg ↦ ?_
    rw [Finset.mem_range] at hg
    have habs : gd - 1 < (k.natAbs : ℤ) := by omega
    exact ite_eq_right (by dsimp [gd] at habs; omega)
  have hplat_eq : ptPlateauSeries gmax gv d =
      (-(1 / 2 : ℚ) * (gv 1 0 : ℚ)) •
        (S2series * (HahnSeries.single (1 : ℤ) (1 : ℚ) * laurentInvOneSubSq)) := by
    rw [ptPlateauSeries]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [smul_mul_assoc]
    congr 1
    have hq_split : HahnSeries.single (3 - (g : ℤ)) (1 : ℚ) =
        HahnSeries.single (2 - (g : ℤ)) (1 : ℚ) * HahnSeries.single (1 : ℤ) (1 : ℚ) := by
      rw [HahnSeries.single_mul_single, show 2 - (g : ℤ) + 1 = 3 - (g : ℤ) by ring, mul_one]
    rw [hq_split]; ring
  rw [hplat_eq, HahnSeries.coeff_smul, smul_eq_mul]
  congr 1
  rw [HahnSeries.coeff_mul]
  set Qseries : LaurentSeries ℚ := HahnSeries.single (1 : ℤ) (1 : ℚ) * laurentInvOneSubSq
  let f : ℤ → ℚ := fun k ↦ S2series.coeff k * Qseries.coeff (m - k)
  have hterm : ∀ k : ℤ, f k =
      if k ∈ Finset.Icc (1 - gd) (min m gd - 1) then
        ((m - k : ℤ) : ℚ) * (ptShellSum 2 gmax gv (d - 2) k : ℚ)
      else 0 := by
    intro k
    dsimp only [f, Qseries]
    rw [HahnSeries.coeff_single_mul, one_mul, coeff_laurentInvOneSubSq]
    by_cases hk_mem : k ∈ Finset.Icc (1 - gd) (min m gd - 1)
    · rw [ite_eq_left hk_mem]
      rw [Finset.mem_Icc] at hk_mem
      rw [ite_eq_left (by omega : 0 ≤ m - k - 1), hS2_coeff]
      push_cast; ring
    · rw [ite_eq_right hk_mem]
      rw [Finset.mem_Icc] at hk_mem
      by_cases hmk : 0 ≤ m - k - 1
      · rw [hS2_supp k (by omega), zero_mul]
      · rw [ite_eq_right hmk, mul_zero]
  set ad := Finset.antidiagonal S2series.isPWO_support Qseries.isPWO_support m
  calc ∑ pq ∈ ad, S2series.coeff pq.1 * Qseries.coeff pq.2
      = ∑ k ∈ ad.image Prod.fst, f k := by
        rw [Finset.sum_image (fun p hp q hq hpq ↦ by
          rw [Finset.mem_coe, Finset.mem_antidiagonal] at hp hq; ext <;> omega)]
        refine Finset.sum_congr rfl fun pq hpq ↦ ?_
        rw [Finset.mem_antidiagonal] at hpq
        dsimp [f]; rw [show m - pq.1 = pq.2 by omega]
    _ = ∑ k ∈ ad.image Prod.fst ∪ Finset.Icc (1 - gd) (min m gd - 1), f k := by
        refine Finset.sum_subset Finset.subset_union_left fun k _ hk_not ↦ ?_
        by_contra hfk
        dsimp [f] at hfk
        refine hk_not (Finset.mem_image.mpr ⟨(k, m - k), ?_, rfl⟩)
        rw [Finset.mem_antidiagonal]
        exact ⟨left_ne_zero_of_mul hfk, right_ne_zero_of_mul hfk, by omega⟩
    _ = ∑ k ∈ Finset.Icc (1 - gd) (min m gd - 1),
          ((m - k : ℤ) : ℚ) * (ptShellSum 2 gmax gv (d - 2) k : ℚ) := by
        rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_ite_mem,
          Finset.union_inter_cancel_right]

/-- **Exact linear formula on the plateau (`\eqref{genplateau2}`, `DTgrowthpap_v1.tex:2953`)**:
for `m ≥ g_d = g_max(d - 2) - 1`, `[q^m] Z_{pl}^{(d)}(q) = -(m / 32) GV_1^{(0)}
∑_{g = 2}^{g_max(d - 2)} 2^{2g} GV_{d - 2}^{(g)}`. -/
theorem coeff_ptPlateauSeries_eq_linear_of_ge (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) (d : ℕ) {m : ℤ}
    (hm : ((gmax (d - 2) : ℤ) - 1) ≤ m) :
    (ptPlateauSeries gmax gv d).coeff m =
      -((m : ℚ) / 32) * (gv 1 0 : ℚ) *
        ∑ g ∈ Finset.Icc 2 (gmax (d - 2)), (2 : ℚ) ^ (2 * g) * (gv (d - 2) g : ℚ) := by
  rw [coeff_ptPlateauSeries_eq_sum]
  set gd : ℤ := (gmax (d - 2) : ℤ) - 1
  rw [min_eq_right hm]
  have hlin_split : (∑ k ∈ Finset.Icc (1 - gd) (gd - 1),
        ((m - k : ℤ) : ℚ) * (ptShellSum 2 gmax gv (d - 2) k : ℚ)) =
      (m : ℚ) * (∑ k ∈ Finset.Icc (1 - gd) (gd - 1), (ptShellSum 2 gmax gv (d - 2) k : ℚ)) -
        ∑ k ∈ Finset.Icc (1 - gd) (gd - 1),
          (k : ℚ) * (ptShellSum 2 gmax gv (d - 2) k : ℚ) := by
    simp_rw [Int.cast_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hodd : (∑ k ∈ Finset.Icc (1 - gd) (gd - 1),
        (k : ℚ) * (ptShellSum 2 gmax gv (d - 2) k : ℚ)) = 0 := by
    have hbij : (∑ k ∈ Finset.Icc (1 - gd) (gd - 1),
          (k : ℚ) * (ptShellSum 2 gmax gv (d - 2) k : ℚ)) =
        -(∑ k ∈ Finset.Icc (1 - gd) (gd - 1),
          (k : ℚ) * (ptShellSum 2 gmax gv (d - 2) k : ℚ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun k _ ↦ -k)
        (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
        (fun _ _ _ _ h ↦ neg_inj.mp h)
        (fun k hk ↦ ⟨-k, by rw [Finset.mem_Icc] at hk ⊢; omega, neg_neg k⟩)
        (fun k _ ↦ by rw [ptShellSum_neg_eq, Int.cast_neg]; ring)
    linarith
  have hsum_S2 : (∑ k ∈ Finset.Icc (1 - gd) (gd - 1),
        (ptShellSum 2 gmax gv (d - 2) k : ℚ)) =
      (1 / 16 : ℚ) *
        ∑ g ∈ Finset.Icc 2 (gmax (d - 2)), (2 : ℚ) ^ (2 * g) * (gv (d - 2) g : ℚ) := by
    simp_rw [ptShellSum_def, Int.cast_sum]
    rw [Finset.sum_comm]
    have hsplit : Finset.range (gmax (d - 2) + 1) =
        Finset.range (min 2 (gmax (d - 2) + 1)) ∪ Finset.Icc 2 (gmax (d - 2)) := by
      ext g; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_union (by
      rw [Finset.disjoint_left]; intro g hg1 hg2
      simp only [Finset.mem_range, Finset.mem_Icc] at hg1 hg2; omega)]
    have hlow : (∑ g ∈ Finset.range (min 2 (gmax (d - 2) + 1)),
        ∑ k ∈ Finset.Icc (1 - gd) (gd - 1),
          ((if (k.natAbs : ℤ) + 2 ≤ (g : ℤ) then
            gv (d - 2) g * (Nat.choose (Int.toNat (2 * ((g : ℤ) - 2)))
              (Int.toNat ((g : ℤ) - 2 - k)) : ℤ) else 0 : ℤ) : ℚ)) = 0 :=
      Finset.sum_eq_zero fun g hg ↦ Finset.sum_eq_zero fun k _ ↦ by
        rw [Finset.mem_range] at hg; rw [ite_eq_right (by omega), Int.cast_zero]
    rw [hlow, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    rw [Finset.mem_Icc] at hg
    have hsub : Finset.Icc (-((g : ℤ) - 2)) ((g : ℤ) - 2) ⊆ Finset.Icc (1 - gd) (gd - 1) :=
      Finset.Icc_subset_Icc (by dsimp [gd]; omega) (by dsimp [gd]; omega)
    rw [← Finset.sum_subset hsub (fun k _ hk_not ↦ by
      rw [Finset.mem_Icc] at hk_not
      rw [ite_eq_right (by omega), Int.cast_zero])]
    have hbin : (∑ k ∈ Finset.Icc (-((g : ℤ) - 2)) ((g : ℤ) - 2),
          ((if (k.natAbs : ℤ) + 2 ≤ (g : ℤ) then
            gv (d - 2) g * (Nat.choose (Int.toNat (2 * ((g : ℤ) - 2)))
              (Int.toNat ((g : ℤ) - 2 - k)) : ℤ) else 0 : ℤ) : ℚ)) =
        (gv (d - 2) g : ℚ) * ∑ j ∈ Finset.range (2 * g - 4 + 1),
          (Nat.choose (2 * g - 4) j : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ ↦ Int.toNat ((g : ℤ) - 2 - k))
        (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
        (fun k₁ hk₁ k₂ hk₂ heq ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
        (fun j hj ↦ ⟨(g : ℤ) - 2 - (j : ℤ),
          by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega,
          by rw [Finset.mem_range] at hj; omega⟩)
        (fun k hk ↦ by
          rw [Finset.mem_Icc] at hk
          rw [ite_eq_left (by omega), Int.cast_mul, Int.cast_natCast,
            show Int.toNat (2 * ((g : ℤ) - 2)) = 2 * g - 4 by omega])
    have h2pow : (∑ j ∈ Finset.range (2 * g - 4 + 1), (Nat.choose (2 * g - 4) j : ℚ)) =
        (2 : ℚ) ^ (2 * g - 4) := by
      exact_mod_cast Nat.sum_range_choose (2 * g - 4)
    have hpow2g : (2 : ℚ) ^ (2 * g) = (2 : ℚ) ^ (2 * g - 4) * 16 := by
      have heq : 2 * g = (2 * g - 4) + 4 := by omega
      conv_lhs => rw [heq, pow_add]
      norm_num
    rw [hbin, h2pow, hpow2g]
    ring
  rw [hlin_split, hodd, sub_zero, hsum_S2]
  ring

end Plateau

/-! ### 2. After the Plateau (`\eqref{genfunhalo}`–`\eqref{asymphalo}`) -/

section AfterPlateau

/-- Single-mode halo Laurent series `q / (1 + q)² = laurentNegQ ℚ (ptGenusFactor 0)`
(`DTgrowthpap_v1.tex:2979`). -/
@[expose] noncomputable def laurentHaloBase : LaurentSeries ℚ :=
  laurentNegQ ℚ (ptGenusFactor 0)

/-- Halo coefficient `C(r, m) = (-1)^{m - r} binom(m + r - 1, 2r - 1)` (`r ≥ 1, m ≥ r`; `0`
otherwise) from `\eqref{2988}` (`DTgrowthpap_v1.tex:2988`). -/
@[expose] noncomputable def ptHaloCoeffC (r : ℕ) (m : ℤ) : ℚ :=
  if 1 ≤ r ∧ (r : ℤ) ≤ m then
    (-1 : ℚ) ^ (m - (r : ℤ)).toNat *
      (Nat.choose ((m + (r : ℤ) - 1).toNat) (2 * r - 1) : ℚ)
  else 0

/-- Exact factorial representation
`C(d, m) = (-1)^{m - d} (m + d - 1)! / ((2d - 1)! (m - d)!)` (`\eqref{2988}`,
`DTgrowthpap_v1.tex:2988`) for `d ≥ 1` and `m ≥ d` (`m : ℕ`). -/
theorem ptHaloCoeffC_factorial_eq {d m : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m) :
    ptHaloCoeffC d (m : ℤ) =
      (-1 : ℚ) ^ (m - d) * ((m + d - 1).factorial : ℚ) /
        (((2 * d - 1).factorial : ℚ) * ((m - d).factorial : ℚ)) := by
  rw [ptHaloCoeffC, ite_eq_left ⟨hd, Int.ofNat_le.mpr hdm⟩]
  have h1 : ((m : ℤ) - (d : ℤ)).toNat = m - d := by omega
  have h2 : ((m : ℤ) + (d : ℤ) - 1).toNat = m + d - 1 := by omega
  rw [h1, h2]
  have hle : 2 * d - 1 ≤ m + d - 1 := by omega
  have hsub : m + d - 1 - (2 * d - 1) = m - d := by omega
  have hch := congrArg (Nat.cast (R := ℚ)) (Nat.choose_mul_factorial_mul_factorial hle)
  rw [hsub, Nat.cast_mul, Nat.cast_mul] at hch
  have hf1 : ((2 * d - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : ((m - d).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [eq_div_iff (mul_ne_zero hf1 hf2)]
  linear_combination ((-1 : ℚ) ^ (m - d)) * hch

/-- Coefficient expansion `[q^m] (q / (1 + q)²)^r = C(r, m)` (`r ≥ 1`, `\eqref{genfunhalo}`). -/
theorem coeff_laurentHaloBase_pow_eq_ptHaloCoeffC {r : ℕ} (hr : 1 ≤ r) (m : ℤ) :
    (laurentHaloBase ^ r).coeff m = ptHaloCoeffC r m := by
  have hbase_pow : laurentHaloBase ^ r =
      laurentNegQ ℚ
        (HahnSeries.single (r : ℤ) ((-1 : ℚ) ^ r) * laurentInvOneSubSq ^ r) := by
    rw [laurentHaloBase, ← map_pow, ptGenusFactor_def, ite_eq_left rfl, neg_eq_neg_one_mul,
      mul_pow, mul_pow, HahnSeries.single_pow, one_pow, nsmul_one]
    have hneg1 : (-1 : LaurentSeries ℚ) ^ r = HahnSeries.single 0 ((-1 : ℚ) ^ r) := by
      have hm1 : (-1 : LaurentSeries ℚ) = HahnSeries.single 0 (-1 : ℚ) := by
        rw [← HahnSeries.single_zero_one]; ext k; simp
      rw [hm1, HahnSeries.single_pow, nsmul_zero]
    rw [hneg1, ← mul_assoc, HahnSeries.single_mul_single, zero_add, mul_one]
  have hinv_pow : laurentInvOneSubSq ^ r =
      HahnSeries.ofPowerSeries ℤ ℚ
        (PowerSeries.mk fun k ↦ (Nat.choose (2 * r - 1 + k) (2 * r - 1) : ℚ)) := by
    set K : ℕ := 2 * r - 1
    rw [laurentInvOneSubSq_def, ← map_pow, ← Units.val_pow_eq_pow_val, ← pow_mul,
      Units.val_pow_eq_pow_val, PowerSeries.val_inv_oneSubXPowUnit, PowerSeries.expand_one,
      AlgHom.id_apply, show 2 * r = K + 1 by dsimp [K]; omega,
      PowerSeries.mk_one_pow_eq_mk_choose_add]
  rw [hbase_pow, coeff_laurentNegQ, hinv_pow, HahnSeries.coeff_single_mul, ptHaloCoeffC]
  by_cases hrm : (r : ℤ) ≤ m
  · rw [ite_eq_left ⟨hr, hrm⟩]
    set k : ℕ := (m - (r : ℤ)).toNat
    have hmk : m - (r : ℤ) = (k : ℤ) := by omega
    rw [hmk, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk,
      show 2 * r - 1 + k = (m + (r : ℤ) - 1).toNat by omega]
    have hm_nn : m.natAbs = k + r := by omega
    rw [hm_nn, pow_add]
    calc (-1 : ℚ) ^ k * (-1 : ℚ) ^ r * ((-1 : ℚ) ^ r * (Nat.choose _ (2 * r - 1) : ℚ))
        = (-1 : ℚ) ^ k * ((-1 : ℚ) ^ (2 * r)) * (Nat.choose _ (2 * r - 1) : ℚ) := by
          rw [two_mul, pow_add]; ring
      _ = (-1 : ℚ) ^ k * (Nat.choose _ (2 * r - 1) : ℚ) := by
          rw [Even.neg_one_pow ⟨r, two_mul r⟩, mul_one]
  · rw [ite_eq_right (fun h ↦ hrm h.2)]
    have hneg : m - (r : ℤ) < 0 := by omega
    obtain ⟨n, hn⟩ := Int.eq_negSucc_of_lt_zero hneg
    have hnot : Int.negSucc n ∉ Set.range (Nat.castOrderEmbedding (α := ℤ)) := by
      rintro ⟨k, hk⟩; exact (Int.negSucc_not_nonneg n).mp (hk ▸ Nat.cast_nonneg k)
    rw [hn, HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range hnot, mul_zero,
      mul_zero]

/-- Multiplicity partitions `k : Fin d → ℕ` satisfying `∑_{i = 1}^d i · k_i = d` indexing
`\eqref{genfunhalo}` (`DTgrowthpap_v1.tex:2978`). -/
@[expose] def haloPartitions (d : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (d + 1)).filter fun k ↦
    ∑ i : Fin d, (i.1 + 1) * k i = d

/-- Halo degree-`d` generating series `Z_0^{(d)}(q)` (`\eqref{genfunhalo}`,
`DTgrowthpap_v1.tex:2978`). -/
@[expose] noncomputable def ptHaloDegreeSeries (gv : ℕ → ℕ → ℤ) (d : ℕ) : LaurentSeries ℚ :=
  ∑ k ∈ haloPartitions d,
    (∏ i : Fin d, ((gv (i.1 + 1) 0 : ℚ) ^ (k i) / ((k i).factorial : ℚ))) •
      laurentHaloBase ^ (∑ i : Fin d, k i)

private lemma X_pow_dvd_prod_sub_prod {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (N : ℕ) (f g : ι → PowerSeries R)
    (hdvd : ∀ i ∈ s, (PowerSeries.X : PowerSeries R) ^ N ∣ f i - g i) :
    (PowerSeries.X : PowerSeries R) ^ N ∣ (∏ i ∈ s, f i) - (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      show f a * ∏ x ∈ s, f x - g a * ∏ x ∈ s, g x =
        (f a - g a) * (∏ x ∈ s, f x) + g a * ((∏ x ∈ s, f x) - ∏ x ∈ s, g x) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (hdvd a (Finset.mem_insert_self a s)) _)
      (dvd_mul_of_dvd_right (ih fun i hi ↦ hdvd i (Finset.mem_insert_of_mem hi)) _)

/-- **Derivation of `ptHaloDegreeSeries` from the `k = 1, g = 0` MNOP exponential
(`DTgrowthpap_v1.tex:2972–2980`)**: replacing `\PE` by `exp` on `map (laurentNegQ ℚ)
(ptHaloSingleParticle gv)` yields `[y^d] = ptHaloDegreeSeries gv d` for every `d ≥ 1`. -/
theorem coeff_exp_subst_halo_eq_ptHaloDegreeSeries (gv : ℕ → ℕ → ℤ) {d : ℕ} (hd : 1 ≤ d) :
    PowerSeries.coeff d
      ((PowerSeries.exp (LaurentSeries ℚ)).subst
        (PowerSeries.map (laurentNegQ ℚ) (ptHaloSingleParticle gv))) =
      ptHaloDegreeSeries gv d := by
  let a : ℕ → LaurentSeries ℚ := fun j ↦ (gv j 0 : ℚ) • laurentHaloBase
  let F := PowerSeries.map (laurentNegQ ℚ) (ptHaloSingleParticle gv)
  let Fd : PowerSeries (LaurentSeries ℚ) :=
    ∑ i : Fin d, PowerSeries.C (a (i.1 + 1)) * PowerSeries.X ^ (i.1 + 1)
  have hF0 : PowerSeries.constantCoeff F = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      coeff_ptHaloSingleParticle, ite_eq_left rfl, map_zero]
  have hdvd_F : PowerSeries.X ^ (d + 1) ∣ F - Fd := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    rw [map_sub, PowerSeries.coeff_map, coeff_ptHaloSingleParticle]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [Fd]
    · rw [ite_eq_right hn0, laurentNegQ_smul, ← laurentHaloBase]
      dsimp only [Fd, a]
      rw [map_sum]
      let i0 : Fin d := ⟨n - 1, by omega⟩
      rw [Finset.sum_eq_single i0]
      · rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_left (by dsimp [i0]; omega),
          show i0.1 + 1 = n by dsimp [i0]; omega, sub_self]
      · intro j _ hji
        have hne : n ≠ j.1 + 1 := fun h ↦ hji (Fin.ext (by dsimp [i0]; omega))
        rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right hne]
      · exact fun hi0 ↦ absurd (Finset.mem_univ i0) hi0
  have hexp_eq1 : PowerSeries.coeff d ((PowerSeries.exp (LaurentSeries ℚ)).subst F) =
      PowerSeries.coeff d ((PowerSeries.exp (LaurentSeries ℚ)).subst Fd) :=
    sub_eq_zero.mp (by
      simpa [map_sub] using PowerSeries.X_pow_dvd_iff.mp
        (PowerSeries.X_pow_dvd_subst_sub_subst hF0 hdvd_F (PowerSeries.exp (LaurentSeries ℚ))) d
        (Nat.lt_succ_self d))
  have hexp_sum : ∀ s : Finset (Fin d),
      (PowerSeries.exp (LaurentSeries ℚ)).subst
        (∑ i ∈ s, PowerSeries.C (a (i.1 + 1)) * PowerSeries.X ^ (i.1 + 1)) =
      ∏ i ∈ s, (PowerSeries.exp (LaurentSeries ℚ)).subst
        (PowerSeries.C (a (i.1 + 1)) * PowerSeries.X ^ (i.1 + 1)) := by
    intro s; induction s using Finset.induction with
    | empty =>
      rw [Finset.sum_empty, Finset.prod_empty]
      apply PowerSeries.ext; intro n
      rw [PowerSeries.coeff_subst_eq_sum_range _ (by simp), PowerSeries.coeff_one]
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · rw [ite_eq_right hn]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rcases eq_or_ne r 0 with rfl | hr0
        · simp [PowerSeries.coeff_one, hn]
        · simp [zero_pow hr0]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.prod_insert hj, ← ih]
      exact PowerSeries.subst_exp_add (by simp) (by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sum]
        exact Finset.sum_eq_zero fun i _ ↦ by simp)
  let E : Fin d → PowerSeries (LaurentSeries ℚ) := fun i ↦
    (PowerSeries.exp (LaurentSeries ℚ)).subst
      (PowerSeries.C (a (i.1 + 1)) * PowerSeries.X ^ (i.1 + 1))
  let P : Fin d → PowerSeries (LaurentSeries ℚ) := fun i ↦
    ∑ k ∈ Finset.range (d + 1),
      PowerSeries.C ((1 / (k.factorial : ℚ)) • (a (i.1 + 1)) ^ k) *
        PowerSeries.X ^ ((i.1 + 1) * k)
  have hdvd_EP : ∀ i ∈ (Finset.univ : Finset (Fin d)), PowerSeries.X ^ (d + 1) ∣ E i - P i := by
    intro i _
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    have hc0 : PowerSeries.constantCoeff
        (PowerSeries.C (a (i.1 + 1)) * PowerSeries.X ^ (i.1 + 1)) = 0 := by simp
    dsimp only [E]
    rw [map_sub, PowerSeries.coeff_subst_eq_sum_range _ hc0]
    have hsub_r : Finset.range (n + 1) ⊆ Finset.range (d + 1) := Finset.range_mono (by omega)
    have hextend : (∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff k (PowerSeries.exp (LaurentSeries ℚ)) •
            PowerSeries.coeff n
              ((PowerSeries.C (a (i.1 + 1)) * PowerSeries.X ^ (i.1 + 1)) ^ k)) =
        ∑ k ∈ Finset.range (d + 1),
          PowerSeries.coeff n
            (PowerSeries.C ((1 / (k.factorial : ℚ)) • (a (i.1 + 1)) ^ k) *
              PowerSeries.X ^ ((i.1 + 1) * k)) := by
      rw [← Finset.sum_subset hsub_r (fun k _ hk_not ↦ by
        rw [Finset.mem_range] at hk_not
        rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right (by nlinarith)])]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pow, ← map_pow, ← pow_mul, PowerSeries.coeff_C_mul_X_pow,
        PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_exp]
      split_ifs
      · rw [smul_eq_mul, algebraMap_laurent_mul_eq_smul]
      · simp
    rw [hextend, ← map_sum]; exact sub_self _
  have hexp_eq2 : PowerSeries.coeff d ((PowerSeries.exp (LaurentSeries ℚ)).subst Fd) =
      PowerSeries.coeff d (∏ i : Fin d, P i) := by
    dsimp only [Fd]
    rw [hexp_sum Finset.univ]
    have hdvd_prod := X_pow_dvd_prod_sub_prod Finset.univ (d + 1) E P hdvd_EP
    rw [PowerSeries.X_pow_dvd_iff] at hdvd_prod
    have h0 := hdvd_prod d (Nat.lt_succ_self d)
    rwa [map_sub, sub_eq_zero] at h0
  rw [hexp_eq1, hexp_eq2]
  dsimp only [P]
  rw [Finset.prod_univ_sum, map_sum]
  have hprod_term : ∀ k : Fin d → ℕ,
      (∏ i : Fin d,
        PowerSeries.C ((1 / ((k i).factorial : ℚ)) • a (i.1 + 1) ^ k i) *
          PowerSeries.X ^ ((i.1 + 1) * k i)) =
      PowerSeries.C
        ((∏ i : Fin d, ((gv (i.1 + 1) 0 : ℚ) ^ k i / ((k i).factorial : ℚ))) •
          laurentHaloBase ^ (∑ i : Fin d, k i)) *
        PowerSeries.X ^ (∑ i : Fin d, (i.1 + 1) * k i) := by
    intro k
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
    congr 2
    have hsmul : ∀ i : Fin d, (1 / ((k i).factorial : ℚ)) • a (i.1 + 1) ^ k i =
        (((gv (i.1 + 1) 0 : ℚ) ^ k i / ((k i).factorial : ℚ))) • laurentHaloBase ^ k i := by
      intro i
      dsimp [a]
      rw [smul_pow, smul_smul]
      congr 1; ring
    simp_rw [hsmul, ← algebraMap_laurent_mul_eq_smul, Finset.prod_mul_distrib, ← map_prod,
      Finset.prod_pow_eq_pow_sum]
  simp_rw [hprod_term, PowerSeries.coeff_C_mul_X_pow]
  have heq_cond : ∀ k : Fin d → ℕ,
      (if d = ∑ i : Fin d, (i.1 + 1) * k i then
        (∏ i : Fin d, ((gv (i.1 + 1) 0 : ℚ) ^ k i / ((k i).factorial : ℚ))) •
          laurentHaloBase ^ (∑ i : Fin d, k i)
      else 0) =
      if (∑ i : Fin d, (i.1 + 1) * k i) = d then
        (∏ i : Fin d, ((gv (i.1 + 1) 0 : ℚ) ^ k i / ((k i).factorial : ℚ))) •
          laurentHaloBase ^ (∑ i : Fin d, k i)
      else 0 := fun k ↦ by split_ifs <;> [rfl; omega; omega; rfl]
  simp_rw [heq_cond]
  rw [← Finset.sum_filter, ptHaloDegreeSeries, haloPartitions]

/-- **Coefficient expansion after the plateau (`\eqref{genfunhalo}`, `DTgrowthpap_v1.tex:2982`)**:
for `d ≥ 1`, `[q^m] Z_0^{(d)}(q)` equals the partition sum weighted by `C(∑ k_i, m)` (vanishing
for `m < d`). -/
theorem coeff_ptHaloDegreeSeries_eq_sum_ptHaloCoeffC (gv : ℕ → ℕ → ℤ) {d : ℕ} (hd : 1 ≤ d)
    (m : ℤ) :
    (ptHaloDegreeSeries gv d).coeff m =
      ∑ k ∈ haloPartitions d,
        (∏ i : Fin d, ((gv (i.1 + 1) 0 : ℚ) ^ (k i) / ((k i).factorial : ℚ))) *
          ptHaloCoeffC (∑ i : Fin d, k i) m := by
  rw [ptHaloDegreeSeries, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [haloPartitions, Finset.mem_filter] at hk
  have hr_pos : 1 ≤ ∑ i : Fin d, k i := by
    by_contra h0
    have hsum0 : ∑ i : Fin d, k i = 0 := by omega
    have hall0 : ∀ i ∈ (Finset.univ : Finset (Fin d)), k i = 0 :=
      Finset.sum_eq_zero_iff.mp hsum0
    have hd0 : ∑ i : Fin d, (i.1 + 1) * k i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hall0 i hi, mul_zero]
    omega
  rw [HahnSeries.coeff_smul, smul_eq_mul, coeff_laurentHaloBase_pow_eq_ptHaloCoeffC hr_pos]

private lemma tendsto_finset_prod_nhds {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun m ↦ ∏ i ∈ s, f i m) atTop (𝓝 (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum_nhds {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun m ↦ ∑ i ∈ s, f i m) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Large-`m` scaling of `C(r, m)` (`\eqref{2995}`, `DTgrowthpap_v1.tex:2995`)**: for `r ≥ 1`,
`(-1)^{m - r} C(r, m) ~ m^{2r - 1} / (2r - 1)!` as `m → ∞` (`m : ℕ`). -/
theorem ptHaloCoeffC_signed_isEquivalent {r : ℕ} (hr : 1 ≤ r) :
    (fun m : ℕ ↦ (-1 : ℝ) ^ (m - r) * (ptHaloCoeffC r (m : ℤ) : ℝ)) ~[atTop]
      (fun m : ℕ ↦ ((m : ℝ) ^ (2 * r - 1)) / ((2 * r - 1).factorial : ℝ)) := by
  set K : ℕ := 2 * r - 1
  have hK1 : 1 ≤ K := by omega
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hrat : ∀ᶠ m : ℕ in atTop,
        ((-1 : ℝ) ^ (m - r) * (ptHaloCoeffC r (m : ℤ) : ℝ)) /
            ((m : ℝ) ^ K / (K.factorial : ℝ)) =
          ∏ j ∈ Finset.range K, (1 + (((r : ℝ) - 1 - (j : ℝ)) * (m : ℝ)⁻¹)) := by
      filter_upwards [Filter.eventually_ge_atTop r] with m hmr
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [ptHaloCoeffC, ite_eq_left ⟨hr, Int.ofNat_le.mpr hmr⟩,
        show ((m : ℤ) - (r : ℤ)).toNat = m - r by omega,
        show ((m : ℤ) + (r : ℤ) - 1).toNat = m - r + K by omega]
      push_cast
      rw [← mul_assoc, ← pow_add, ← two_mul, Even.neg_one_pow ⟨m - r, two_mul _⟩, one_mul]
      have hdesc : (Nat.choose (m - r + K) K : ℝ) * (K.factorial : ℝ) =
          ∏ j ∈ Finset.range K, ((m : ℝ) + (r : ℝ) - 1 - (j : ℝ)) := by
        have hnat := Nat.descFactorial_eq_factorial_mul_choose (m - r + K) K
        have hprod : ((m - r + K).descFactorial K : ℝ) =
            ∏ j ∈ Finset.range K, ((m : ℝ) + (r : ℝ) - 1 - (j : ℝ)) := by
          rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          have hle : j ≤ m - r + K := by omega
          have h2r : 1 ≤ 2 * r := by omega
          rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_sub hmr, show K = 2 * r - 1 from rfl,
            Nat.cast_sub h2r]
          push_cast; ring
        have hcast := congrArg (Nat.cast (R := ℝ)) hnat
        rw [Nat.cast_mul, hprod] at hcast
        linarith
      have hpow_prod : ∏ _j ∈ Finset.range K, (m : ℝ) = (m : ℝ) ^ K := by simp
      rw [div_div_eq_mul_div, div_eq_iff (pow_ne_zero K hm_pos.ne'), hdesc, ← hpow_prod,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      field_simp; ring
    refine Tendsto.congr' (EventuallyEq.symm hrat) ?_
    have hlim : Tendsto
        (fun m : ℕ ↦ ∏ j ∈ Finset.range K, (1 + (((r : ℝ) - 1 - (j : ℝ)) * (m : ℝ)⁻¹)))
        atTop (𝓝 (∏ _j ∈ Finset.range K, (1 : ℝ))) :=
      tendsto_finset_prod_nhds _ _ _ fun j _ ↦ by
        have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) + ((r : ℝ) - 1 - (j : ℝ)) * (m : ℝ)⁻¹)
            atTop (𝓝 ((1 : ℝ) + ((r : ℝ) - 1 - (j : ℝ)) * 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.mul
            ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun _ ↦ rfl))
        simpa only [mul_zero, add_zero] using h0
    simpa only [Finset.prod_const_one] using hlim
  · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    exact div_ne_zero (pow_ne_zero K (Nat.cast_ne_zero.mpr (by omega)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K))

/-- **Asymptotics of the halo degree-`d` series (`\eqref{asymphalo}`, `DTgrowthpap_v1.tex:3003`)**:
for `d ≥ 1` and `GV_1^{(0)} ≠ 0`, the single `(d₁ = 1, k₁ = d)` mode dominates `Z_0^{(d)}(q)` with
`(-1)^{m - d} [q^m] Z_0^{(d)}(q) ~ (GV_1^{(0)})^d / (d! (2d - 1)!) · m^{2d - 1}` as `m → ∞`. -/
theorem coeff_ptHaloDegreeSeries_signed_isEquivalent (gv : ℕ → ℕ → ℤ) {d : ℕ} (hd : 1 ≤ d)
    (hgv1 : gv 1 0 ≠ 0) :
    (fun m : ℕ ↦ (-1 : ℝ) ^ (m - d) * ((ptHaloDegreeSeries gv d).coeff (m : ℤ) : ℝ)) ~[atTop]
      (fun m : ℕ ↦
        ((gv 1 0 : ℝ) ^ d / ((d.factorial : ℝ) * ((2 * d - 1).factorial : ℝ))) *
          (m : ℝ) ^ (2 * d - 1)) := by
  let kDom : Fin d → ℕ := fun i ↦ if i.1 = 0 then d else 0
  have hkDom_mem : kDom ∈ haloPartitions d := by
    rw [haloPartitions, Finset.mem_filter]
    refine ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr ?_, ?_⟩
    · dsimp [kDom]; split_ifs <;> omega
    · rw [Finset.sum_eq_single ⟨0, hd⟩]
      · simp [kDom]
      · intro j _ hj0
        have hj_ne : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
        simp [kDom, hj_ne]
      · simp
  have hsum_kDom : ∑ i : Fin d, kDom i = d := by
    rw [Finset.sum_eq_single ⟨0, hd⟩]
    · simp [kDom]
    · intro j _ hj0
      have hj_ne : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
      simp [kDom, hj_ne]
    · simp
  have hprod_kDom : (∏ i : Fin d, ((gv (i.1 + 1) 0 : ℚ) ^ kDom i / ((kDom i).factorial : ℚ)) :
      ℚ) = (gv 1 0 : ℚ) ^ d / (d.factorial : ℚ) := by
    rw [Finset.prod_eq_single ⟨0, hd⟩]
    · simp [kDom]
    · intro j _ hj0
      have hj_ne : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
      simp [kDom, hj_ne]
    · simp
  have hk_lt_of_ne : ∀ k ∈ haloPartitions d, k ≠ kDom → ∑ i : Fin d, k i < d := by
    intro k hk hne
    rw [haloPartitions, Finset.mem_filter] at hk
    have hle : ∑ i : Fin d, k i ≤ ∑ i : Fin d, (i.1 + 1) * k i :=
      Finset.sum_le_sum fun i _ ↦ Nat.le_mul_of_pos_left (k i) (Nat.succ_pos i.1)
    rw [hk.2] at hle
    refine lt_of_le_of_ne hle fun heq ↦ hne ?_
    have hdiff : ∑ i : Fin d, ((i.1 + 1) * k i - k i) = 0 := by
      rw [Finset.sum_tsub_distrib _ fun i _ ↦ Nat.le_mul_of_pos_left (k i) (Nat.succ_pos i.1),
        hk.2, heq, Nat.sub_self]
    have hall := Finset.sum_eq_zero_iff.mp hdiff
    have hpos0 : ∀ i : Fin d, i.1 ≠ 0 → k i = 0 := fun i hi0 ↦ by
      have hi := hall i (Finset.mem_univ i)
      have heq_i : (i.1 + 1) * k i - k i = i.1 * k i := by
        rw [add_mul, one_mul, Nat.add_sub_cancel]
      exact (mul_eq_zero.mp (heq_i ▸ hi)).resolve_left hi0
    ext i
    dsimp [kDom]
    split_ifs with hi0
    · have hk0_eq : ∑ j : Fin d, k j = k i := by
        rw [Finset.sum_eq_single i]
        · intro j _ hji; exact hpos0 j fun hj0 ↦ hji (Fin.ext (hj0.trans hi0.symm))
        · simp
      omega
    · exact hpos0 i hi0
  set cDom : ℝ := (gv 1 0 : ℝ) ^ d / ((d.factorial : ℝ) * ((2 * d - 1).factorial : ℝ))
  have hcDom_ne : cDom ≠ 0 := by
    dsimp [cDom]
    exact div_ne_zero (pow_ne_zero d (Int.cast_ne_zero.mpr hgv1))
      (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * d - 1))))
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hsplit : ∀ᶠ m : ℕ in atTop,
        ((-1 : ℝ) ^ (m - d) * ((ptHaloDegreeSeries gv d).coeff (m : ℤ) : ℝ)) /
          (cDom * (m : ℝ) ^ (2 * d - 1)) =
        ((-1 : ℝ) ^ (m - d) * (ptHaloCoeffC d (m : ℤ) : ℝ)) /
          ((m : ℝ) ^ (2 * d - 1) / ((2 * d - 1).factorial : ℝ)) +
        ∑ k ∈ (haloPartitions d).erase kDom,
          (((∏ i : Fin d, ((gv (i.1 + 1) 0 : ℚ) ^ k i / ((k i).factorial : ℚ)) : ℚ) : ℝ) / cDom) *
            ((-1 : ℝ) ^ (m - d) * (-1 : ℝ) ^ (m - ∑ i : Fin d, k i)) *
            (((-1 : ℝ) ^ (m - ∑ i : Fin d, k i) *
              (ptHaloCoeffC (∑ i : Fin d, k i) (m : ℤ) : ℝ)) /
              (m : ℝ) ^ (2 * d - 1)) := by
      filter_upwards [Filter.eventually_ge_atTop (d + 1)] with m hm
      rw [coeff_ptHaloDegreeSeries_eq_sum_ptHaloCoeffC gv hd, Rat.cast_sum, Finset.mul_sum,
        ← Finset.add_sum_erase _ _ hkDom_mem, add_div, Finset.sum_div]
      congr 1
      · rw [hsum_kDom, hprod_kDom]
        push_cast
        have hgv_ne : (gv 1 0 : ℝ) ^ d ≠ 0 := pow_ne_zero d (Int.cast_ne_zero.mpr hgv1)
        have hdf_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
        have h2df_ne : ((2 * d - 1).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hm_ne : (m : ℝ) ^ (2 * d - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
        dsimp [cDom]
        field_simp
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Rat.cast_mul]
        set B_val : ℝ :=
          ((∏ i : Fin d, ((gv (i.1 + 1) 0 : ℚ) ^ k i / ((k i).factorial : ℚ)) : ℚ) : ℝ)
        set s1 : ℝ := (-1 : ℝ) ^ (m - d)
        set s2 : ℝ := (-1 : ℝ) ^ (m - ∑ i : Fin d, k i)
        set P_val : ℝ := (ptHaloCoeffC (∑ i : Fin d, k i) (m : ℤ) : ℝ)
        set M_val : ℝ := (m : ℝ) ^ (2 * d - 1)
        have hsq : s2 * s2 = 1 := by
          dsimp [s2]; rw [← pow_add, ← two_mul, Even.neg_one_pow ⟨_, two_mul _⟩]
        calc s1 * (B_val * P_val) / (cDom * M_val)
            = (B_val * ((s1 * (s2 * s2)) * P_val)) / (cDom * M_val) := by
              rw [hsq, mul_one]; ring
          _ = ((B_val * (s1 * s2)) / cDom) * ((s2 * P_val) / M_val) := by
              rw [div_mul_div_comm]; congr 1; ring
          _ = (B_val / cDom) * (s1 * s2) * ((s2 * P_val) / M_val) := by ring
    refine Tendsto.congr' (EventuallyEq.symm hsplit) ?_
    have hdom_lim : Tendsto
        (fun m : ℕ ↦ ((-1 : ℝ) ^ (m - d) * (ptHaloCoeffC d (m : ℤ) : ℝ)) /
          ((m : ℝ) ^ (2 * d - 1) / ((2 * d - 1).factorial : ℝ))) atTop (𝓝 1) :=
      (Asymptotics.isEquivalent_iff_tendsto_one (by
        filter_upwards [Filter.eventually_ge_atTop 1] with m hm
        exact div_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))).mp
        (ptHaloCoeffC_signed_isEquivalent hd)
    have hsub_lim : Tendsto
        (fun m : ℕ ↦ ∑ k ∈ (haloPartitions d).erase kDom,
          (((∏ i : Fin d, ((gv (i.1 + 1) 0 : ℚ) ^ k i / ((k i).factorial : ℚ)) : ℚ) : ℝ) / cDom) *
            ((-1 : ℝ) ^ (m - d) * (-1 : ℝ) ^ (m - ∑ i : Fin d, k i)) *
            (((-1 : ℝ) ^ (m - ∑ i : Fin d, k i) *
              (ptHaloCoeffC (∑ i : Fin d, k i) (m : ℤ) : ℝ)) /
              (m : ℝ) ^ (2 * d - 1))) atTop (𝓝 0) := by
      have h0 := tendsto_finset_sum_nhds ((haloPartitions d).erase kDom)
        (fun k m ↦
          (((∏ i : Fin d, ((gv (i.1 + 1) 0 : ℚ) ^ k i / ((k i).factorial : ℚ)) : ℚ) : ℝ) / cDom) *
            ((-1 : ℝ) ^ (m - d) * (-1 : ℝ) ^ (m - ∑ i : Fin d, k i)) *
            (((-1 : ℝ) ^ (m - ∑ i : Fin d, k i) *
              (ptHaloCoeffC (∑ i : Fin d, k i) (m : ℤ) : ℝ)) /
              (m : ℝ) ^ (2 * d - 1)))
        (fun _ ↦ (0 : ℝ)) fun k hk ↦ by
        obtain ⟨hne, hk_mem⟩ := Finset.mem_erase.mp hk
        set r : ℕ := ∑ i : Fin d, k i
        have hr_lt : r < d := hk_lt_of_ne k hk_mem hne
        have hr_pos : 1 ≤ r := by
          rw [haloPartitions, Finset.mem_filter] at hk_mem
          by_contra h0
          have hall0 := Finset.sum_eq_zero_iff.mp (show r = 0 by omega)
          have : ∑ i : Fin d, (i.1 + 1) * k i = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by rw [hall0 i hi, mul_zero]
          omega
        have heq_r := (Asymptotics.isEquivalent_iff_tendsto_one (by
          filter_upwards [Filter.eventually_ge_atTop 1] with m hm
          exact div_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))).mp
          (ptHaloCoeffC_signed_isEquivalent hr_pos)
        set diff : ℕ := (2 * d - 1) - (2 * r - 1)
        have hdiff_ne : diff ≠ 0 := by dsimp [diff]; omega
        have hpow_zero : Tendsto
            (fun m : ℕ ↦ ((m : ℝ) ^ (2 * r - 1) / ((2 * r - 1).factorial : ℝ)) /
              (m : ℝ) ^ (2 * d - 1)) atTop (𝓝 0) := by
          have hinv_p : Tendsto (fun m : ℕ ↦ ((2 * r - 1).factorial : ℝ)⁻¹ *
              ((m : ℝ) ^ diff)⁻¹) atTop
              (𝓝 (((2 * r - 1).factorial : ℝ)⁻¹ * 0)) :=
            tendsto_const_nhds.mul
              ((tendsto_inv_atTop_zero.comp
                ((tendsto_pow_atTop hdiff_ne).comp
                  tendsto_natCast_atTop_atTop)).congr fun _ ↦ rfl)
          rw [mul_zero] at hinv_p
          refine hinv_p.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop 1] with m hm
          have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [show 2 * d - 1 = (2 * r - 1) + diff by dsimp [diff]; omega, pow_add]
          field_simp
        have hprod0 : Tendsto (fun m : ℕ ↦
            ((-1 : ℝ) ^ (m - r) * (ptHaloCoeffC r (m : ℤ) : ℝ)) / (m : ℝ) ^ (2 * d - 1))
            atTop (𝓝 0) := by
          have hm := heq_r.mul hpow_zero
          rw [mul_zero] at hm
          refine hm.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop 1] with m hm1
          have hden_ne : (m : ℝ) ^ (2 * r - 1) / ((2 * r - 1).factorial : ℝ) ≠ 0 :=
            div_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))
              (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
          dsimp only [Pi.div_apply]
          exact div_mul_div_cancel₀ hden_ne
        have hbd := hprod0.norm.const_mul
          |(((∏ i : Fin d, ((gv (i.1 + 1) 0 : ℚ) ^ k i / ((k i).factorial : ℚ)) : ℚ) : ℝ) / cDom)|
        simp only [norm_zero, mul_zero] at hbd
        refine squeeze_zero_norm' ?_ hbd
        filter_upwards with m
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg_one_pow, abs_neg_one_pow, mul_one,
          mul_one, Real.norm_eq_abs]
      simpa only [Finset.sum_const_zero] using h0
    have htot := hdom_lim.add hsub_lim
    rwa [add_zero] at htot
  · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    exact mul_ne_zero hcDom_ne (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))

/-- Logarithmic slope `(log |[q^m] Z_0^{(d)}(q)|) / log m → 2d - 1` as `m → ∞`
(`DTgrowthpap_v1.tex:3006`). -/
theorem log_abs_coeff_ptHaloDegreeSeries_div_log_tendsto (gv : ℕ → ℕ → ℤ) {d : ℕ} (hd : 1 ≤ d)
    (hgv1 : gv 1 0 ≠ 0) :
    Tendsto (fun m : ℕ ↦ Real.log |((ptHaloDegreeSeries gv d).coeff (m : ℤ) : ℝ)| /
      Real.log (m : ℝ)) atTop (𝓝 ((2 * d - 1 : ℕ) : ℝ)) := by
  set cDom : ℝ := (gv 1 0 : ℝ) ^ d / ((d.factorial : ℝ) * ((2 * d - 1).factorial : ℝ))
  have hcDom_pos : 0 < |cDom| := abs_pos.mpr <|
    div_ne_zero (pow_ne_zero d (Int.cast_ne_zero.mpr hgv1))
      (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * d - 1))))
  have hratio : Tendsto (fun m : ℕ ↦
      |(-1 : ℝ) ^ (m - d) * ((ptHaloDegreeSeries gv d).coeff (m : ℤ) : ℝ) /
        (cDom * (m : ℝ) ^ (2 * d - 1))|) atTop (𝓝 1) := by
    have h0 := ((Asymptotics.isEquivalent_iff_tendsto_one (by
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      exact mul_ne_zero (abs_pos.mp hcDom_pos)
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))))).mp
      (coeff_ptHaloDegreeSeries_signed_isEquivalent gv hd hgv1)).abs
    rw [abs_one] at h0
    exact h0.congr fun _ ↦ rfl
  have hlog_r : Tendsto (fun m : ℕ ↦ Real.log
      (|(-1 : ℝ) ^ (m - d) * ((ptHaloDegreeSeries gv d).coeff (m : ℤ) : ℝ) /
        (cDom * (m : ℝ) ^ (2 * d - 1))|)) atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    rw [Real.log_one] at h
    exact h.congr fun _ ↦ rfl
  have hlog_inv : Tendsto (fun m : ℕ ↦ (Real.log (m : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun m : ℕ ↦
      Real.log (|(-1 : ℝ) ^ (m - d) * ((ptHaloDegreeSeries gv d).coeff (m : ℤ) : ℝ) /
        (cDom * (m : ℝ) ^ (2 * d - 1))|) * (Real.log (m : ℝ))⁻¹ +
      Real.log |cDom| * (Real.log (m : ℝ))⁻¹ + ((2 * d - 1 : ℕ) : ℝ)) atTop
      (𝓝 (0 * 0 + Real.log |cDom| * 0 + ((2 * d - 1 : ℕ) : ℝ))) :=
    ((hlog_r.mul hlog_inv).add (tendsto_const_nhds.mul hlog_inv)).add tendsto_const_nhds
  simp only [mul_zero, zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2, hratio.eventually (Ioi_mem_nhds zero_lt_one)]
    with m hm hpos
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_ne : Real.log (m : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hm)).ne'
  rw [abs_div, abs_mul, abs_neg_one_pow, one_mul, abs_mul, abs_of_pos (pow_pos hm_pos _)] at hpos ⊢
  have hf_pos : 0 < |((ptHaloDegreeSeries gv d).coeff (m : ℤ) : ℝ)| := by
    by_contra hle; push Not at hle
    have h0 : |((ptHaloDegreeSeries gv d).coeff (m : ℤ) : ℝ)| = 0 :=
      le_antisymm hle (abs_nonneg _)
    rw [h0, zero_div] at hpos; exact lt_irrefl 0 hpos
  rw [Real.log_div hf_pos.ne' (mul_pos hcDom_pos (pow_pos hm_pos _)).ne',
    Real.log_mul hcDom_pos.ne' (pow_pos hm_pos _).ne', Real.log_pow]
  field_simp
  ring

end AfterPlateau

/-! ### 3. Donaldson–Thomas Invariants (`\eqref{eqn:DTPTrelation}`–`\eqref{asDT}`) -/

section DTInvariants

/-- Signed MacMahon Laurent series `M(-q)^χ` in `LaurentSeries ℚ` (`\eqref{eqn:DTPTrelation}`,
`DTgrowthpap_v1.tex:3036`). -/
@[expose] noncomputable def macMahonSignedLaurent (chi : ℤ) : LaurentSeries ℚ :=
  laurentNegQ ℚ
    (HahnSeries.ofPowerSeries ℤ ℚ
      (((PowerSeries.macMahonUnit ℚ) ^ chi : (PowerSeries ℚ)ˣ) : PowerSeries ℚ))

/-- Coefficient formula `[q^n] M(-q)^χ = (-1)^n ω_χ(n)` for `n ≥ 0` (`0` for `n < 0`). -/
theorem coeff_macMahonSignedLaurent (chi : ℤ) (m : ℤ) :
    (macMahonSignedLaurent chi).coeff m =
      if 0 ≤ m then (-1 : ℚ) ^ m.toNat * (macMahonPowerCoeff chi m.toNat : ℚ) else 0 := by
  rw [macMahonSignedLaurent, coeff_laurentNegQ]
  cases m with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast,
      Int.natAbs_natCast, HahnSeries.ofPowerSeries_apply_coeff,
      ← macMahonPowerCoeff_eq_coeff_zpow ℚ chi n]
  | negSucc n =>
    have hnot : Int.negSucc n ∉ Set.range (Nat.castOrderEmbedding (α := ℤ)) := by
      rintro ⟨k, hk⟩; exact (Int.negSucc_not_nonneg n).mp (hk ▸ Nat.cast_nonneg k)
    simp only [Int.negSucc_not_nonneg, ↓reduceIte, HahnSeries.ofPowerSeries_apply,
      HahnSeries.embDomain_of_notMem_range hnot, mul_zero]

/-- Donaldson–Thomas partition function `Z_{DT}(y, q) = M(-q)^{χ_X} · Z_{PT}(y, q)`
(`\eqref{eqn:DTPTrelation}`, `DTgrowthpap_v1.tex:3036`). -/
@[expose] noncomputable def dtPartitionSeries (chi : ℤ) (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) :
    PowerSeries (LaurentSeries ℚ) :=
  PowerSeries.C (macMahonSignedLaurent chi) * ptPartitionSeries gmax gv

/-- Donaldson–Thomas invariant `DT(d, m) = [q^m][y^d] Z_{DT}(y, q)`. -/
@[expose] noncomputable def dtInvariant (chi : ℤ) (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ)
    (d : ℕ) (m : ℤ) : ℚ :=
  (PowerSeries.coeff d (dtPartitionSeries chi gmax gv)).coeff m

/-- Degree-zero DT invariants `DT(0, n) = (-1)^n ω_χ(n)` (`n ≥ 0`). -/
@[simp] theorem dtInvariant_zero (chi : ℤ) (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) (n : ℕ) :
    dtInvariant chi gmax gv 0 (n : ℤ) = (-1 : ℚ) ^ n * (macMahonPowerCoeff chi n : ℚ) := by
  rw [dtInvariant, dtPartitionSeries, PowerSeries.coeff_C_mul, ptPartitionSeries_def,
    PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.constantCoeff_plethysticExpWith, map_one, mul_one, coeff_macMahonSignedLaurent,
    ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast]

/-- **Castelnuovo lower bound for DT invariants (`DTgrowthpap_v1.tex:3033`)**: `DT(d, m) = 0` for
all `m < m_min(d)` (`κ > 0`). -/
theorem dtInvariant_eq_zero_of_lt_min (chi : ℤ) {kappa : ℕ} (hk : 0 < kappa)
    (gv : ℕ → ℕ → ℤ) (d : ℕ) {m : ℤ} (hm : m < ptMinD0Charge kappa d) :
    dtInvariant chi (castelnuovoMaxGenus kappa) gv d m = 0 := by
  rw [dtInvariant, dtPartitionSeries, PowerSeries.coeff_C_mul]
  refine laurent_mul_eq_zero_of_lt (B₁ := 0) (B₂ := ptMinD0Charge kappa d)
    (fun j hj ↦ by rw [coeff_macMahonSignedLaurent, ite_eq_right (by omega)])
    (fun j hj ↦ ptInvariant_eq_zero_of_lt_min hk gv d hj) (by omega)

/-- Core MacMahon convolution approximation
`DT_{ap}(d, m) = ∑_{k = 1 - g_max(d)}^{\min(m, g_max(d) - 1)} (-1)^{m - k} ω_χ(m - k) S_1(d, k)`
(`\eqref{genDTap}`, `DTgrowthpap_v1.tex:3095`). -/
@[expose] noncomputable def dtCoreApproxCoeff (chi : ℤ) (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ)
    (d : ℕ) (m : ℤ) : ℤ :=
  ∑ k ∈ Finset.Icc (1 - (gmax d : ℤ)) (min m ((gmax d : ℤ) - 1)),
    (-1 : ℤ) ^ (m - k).toNat * macMahonPowerCoeff chi (m - k).toNat * ptShellSum 1 gmax gv d k

/-- **Exact generating identity for `\eqref{genDTap}` (`DTgrowthpap_v1.tex:3091–3097`)**:
`[q^m] (M(-q)^χ · Z_{≥ 1}^{(d)}(q)) = dtCoreApproxCoeff χ gmax gv d m`. -/
theorem coeff_macMahonSignedLaurent_mul_ptCoreDegreeSeries (chi : ℤ) (gmax : ℕ → ℕ)
    (gv : ℕ → ℕ → ℤ) (d : ℕ) (m : ℤ) :
    (macMahonSignedLaurent chi * ptCoreDegreeSeries gmax gv d).coeff m =
      (dtCoreApproxCoeff chi gmax gv d m : ℚ) := by
  have hsupp : ∀ k : ℤ, k < 1 - (gmax d : ℤ) ∨ (gmax d : ℤ) - 1 < k →
      (ptCoreDegreeSeries gmax gv d).coeff k = 0 := by
    intro k hk
    rw [coeff_ptCoreDegreeSeries_eq_ptShellSum, ptShellSum_def, Int.cast_eq_zero]
    refine Finset.sum_eq_zero fun g hg ↦ ?_
    rw [Finset.mem_range] at hg
    exact ite_eq_right (by omega)
  rw [HahnSeries.coeff_mul, dtCoreApproxCoeff, Int.cast_sum]
  let f : ℤ → ℚ := fun k ↦ (macMahonSignedLaurent chi).coeff (m - k) *
    (ptCoreDegreeSeries gmax gv d).coeff k
  have hterm : ∀ k : ℤ, f k =
      if k ∈ Finset.Icc (1 - (gmax d : ℤ)) (min m ((gmax d : ℤ) - 1)) then
        ((-1 : ℤ) ^ (m - k).toNat * macMahonPowerCoeff chi (m - k).toNat *
          ptShellSum 1 gmax gv d k : ℚ)
      else 0 := by
    intro k
    dsimp only [f]
    rw [coeff_macMahonSignedLaurent]
    by_cases hk_mem : k ∈ Finset.Icc (1 - (gmax d : ℤ)) (min m ((gmax d : ℤ) - 1))
    · rw [ite_eq_left hk_mem]
      rw [Finset.mem_Icc] at hk_mem
      rw [ite_eq_left (by omega : 0 ≤ m - k), coeff_ptCoreDegreeSeries_eq_ptShellSum]
      push_cast; ring
    · rw [ite_eq_right hk_mem]
      rw [Finset.mem_Icc] at hk_mem
      by_cases hmk : 0 ≤ m - k
      · rw [hsupp k (by omega), mul_zero]
      · rw [ite_eq_right hmk, zero_mul]
  set ad := Finset.antidiagonal (macMahonSignedLaurent chi).isPWO_support
    (ptCoreDegreeSeries gmax gv d).isPWO_support m
  calc ∑ pq ∈ ad, (macMahonSignedLaurent chi).coeff pq.1 * (ptCoreDegreeSeries gmax gv d).coeff pq.2
      = ∑ k ∈ ad.image Prod.snd, f k := by
        rw [Finset.sum_image (fun p hp q hq hpq ↦ by
          rw [Finset.mem_coe, Finset.mem_antidiagonal] at hp hq; ext <;> omega)]
        refine Finset.sum_congr rfl fun pq hpq ↦ ?_
        rw [Finset.mem_antidiagonal] at hpq
        dsimp [f]; rw [show m - pq.2 = pq.1 by omega]
    _ = ∑ k ∈ ad.image Prod.snd ∪ Finset.Icc (1 - (gmax d : ℤ)) (min m ((gmax d : ℤ) - 1)),
          f k := by
        refine Finset.sum_subset Finset.subset_union_left fun k _ hk_not ↦ ?_
        by_contra hfk
        dsimp [f] at hfk
        refine hk_not (Finset.mem_image.mpr ⟨(m - k, k), ?_, rfl⟩)
        rw [Finset.mem_antidiagonal]
        exact ⟨left_ne_zero_of_mul hfk, right_ne_zero_of_mul hfk, by omega⟩
    _ = _ := by
        rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_ite_mem,
          Finset.union_inter_cancel_right]
        push_cast; rfl

/-- Exact alternating sum evaluation
`∑_{k = 1 - g_max(d)}^{g_max(d) - 1} (-1)^k S_1(d, k) = GV_d^{(1)}`
(`Z_{≥ 1}^{(d)}(-1) = GV_d^{(1)}` since `(1 + (-1))^{2g - 2} = δ_{g, 1}`). -/
theorem alternating_sum_ptShellSum_one_eq_gv_one (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) (d : ℕ)
    (hg1 : 1 ≤ gmax d) :
    (∑ k ∈ Finset.Icc (1 - (gmax d : ℤ)) ((gmax d : ℤ) - 1),
      ((-1 : ℤ) ^ k.natAbs) * ptShellSum 1 gmax gv d k) = gv d 1 := by
  simp_rw [ptShellSum_def, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_eq_single 1]
  · have hsub : {(0 : ℤ)} ⊆ Finset.Icc (1 - (gmax d : ℤ)) ((gmax d : ℤ) - 1) :=
      Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [← Finset.sum_subset hsub (fun k _ hk0 ↦ by
      rw [Finset.mem_singleton] at hk0
      exact mul_eq_zero_of_right _ (ite_eq_right (by omega))), Finset.sum_singleton]
    simp
  · intro g hg_mem hg_ne1
    rw [Finset.mem_range] at hg_mem
    rcases eq_or_ne g 0 with rfl | hg0
    · exact Finset.sum_eq_zero fun k _ ↦ mul_eq_zero_of_right _ (ite_eq_right (by omega))
    · have hg2 : 2 ≤ g := by omega
      have hsub : Finset.Icc (1 - (g : ℤ)) ((g : ℤ) - 1) ⊆
          Finset.Icc (1 - (gmax d : ℤ)) ((gmax d : ℤ) - 1) :=
        Finset.Icc_subset_Icc (by omega) (by omega)
      rw [← Finset.sum_subset hsub (fun k _ hk_not ↦ by
        rw [Finset.mem_Icc] at hk_not
        exact mul_eq_zero_of_right _ (ite_eq_right (by omega)))]
      have halt : (∑ k ∈ Finset.Icc (1 - (g : ℤ)) ((g : ℤ) - 1),
            (-1 : ℤ) ^ k.natAbs *
              (if (k.natAbs : ℤ) + 1 ≤ (g : ℤ) then
                gv d g * (Nat.choose (Int.toNat (2 * ((g : ℤ) - 1)))
                  (Int.toNat ((g : ℤ) - 1 - k)) : ℤ) else 0)) =
          (-1 : ℤ) ^ (g - 1) * gv d g *
            ∑ j ∈ Finset.range (2 * g - 2 + 1),
              (-1 : ℤ) ^ j * (Nat.choose (2 * g - 2) j : ℤ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ ↦ Int.toNat ((g : ℤ) - 1 - k))
          (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
          (fun k₁ hk₁ k₂ hk₂ heq ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
          (fun j hj ↦ ⟨(g : ℤ) - 1 - (j : ℤ),
            by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega,
            by rw [Finset.mem_range] at hj; omega⟩)
          (fun k hk ↦ ?_)
        rw [Finset.mem_Icc] at hk
        rw [ite_eq_left (by omega), show Int.toNat (2 * ((g : ℤ) - 1)) = 2 * g - 2 by omega]
        have hpar : Even (k.natAbs + ((g - 1) + Int.toNat ((g : ℤ) - 1 - k))) := by
          have htonat : (Int.toNat ((g : ℤ) - 1 - k) : ℤ) = (g : ℤ) - 1 - k :=
            Int.toNat_of_nonneg (by omega)
          by_cases hk0 : 0 ≤ k
          · have habs : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk0
            refine ⟨g - 1, ?_⟩; omega
          · have habs : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos (by omega)
            refine ⟨g - 1 + k.natAbs, ?_⟩; omega
        have hpow_eq : (-1 : ℤ) ^ k.natAbs =
            (-1 : ℤ) ^ (g - 1) * (-1 : ℤ) ^ Int.toNat ((g : ℤ) - 1 - k) := by
          have h1 := hpar.neg_one_pow (α := ℤ)
          rw [pow_add, pow_add] at h1
          have hsq : ((-1 : ℤ) ^ k.natAbs) * ((-1 : ℤ) ^ k.natAbs) = 1 := by
            rw [← pow_add, ← two_mul, Even.neg_one_pow ⟨_, two_mul _⟩]
          calc (-1 : ℤ) ^ k.natAbs
              = (-1 : ℤ) ^ k.natAbs *
                  ((-1 : ℤ) ^ k.natAbs *
                    ((-1 : ℤ) ^ (g - 1) * (-1 : ℤ) ^ Int.toNat ((g : ℤ) - 1 - k))) := by
                rw [h1, mul_one]
            _ = ((-1 : ℤ) ^ k.natAbs * (-1 : ℤ) ^ k.natAbs) *
                  ((-1 : ℤ) ^ (g - 1) * (-1 : ℤ) ^ Int.toNat ((g : ℤ) - 1 - k)) := by ring
            _ = (-1 : ℤ) ^ (g - 1) * (-1 : ℤ) ^ Int.toNat ((g : ℤ) - 1 - k) := by
                rw [hsq, one_mul]
        rw [hpow_eq]; ring
      rw [halt, Int.alternating_sum_range_choose_of_ne (by omega : 2 * g - 2 ≠ 0), mul_zero]
  · exact fun h1_not ↦ absurd (Finset.mem_range.mpr (by omega)) h1_not

/-- Non-oscillatory MacMahon envelope
`E_χ(n) = exp((3 / 2) (|χ| ζ(3) n² / 4)^{1/3} + ((|χ| - 24) / 36) log n)` (`\eqref{asomchi}`,
`DTgrowthpap_v1.tex:3113`). -/
@[expose] noncomputable def macMahonNegEnvelope (chi : ℤ) (n : ℕ) : ℝ :=
  Real.exp ((3 / 2 : ℝ) *
      (|(chi : ℝ)| * (∑' k : ℕ, (1 / ((k + 1 : ℝ) ^ 3))) * (n : ℝ) ^ 2 / 4) ^ (1 / 3 : ℝ) +
    ((|(chi : ℝ)| - 24) / 36) * Real.log (n : ℝ))

/-- Envelope-substituted DT core convolution (`DTgrowthpap_v1.tex:3118`, substituting
`\eqref{asomchi}` into `\eqref{genDTap}`). -/
@[expose] noncomputable def dtCoreEnvelopeApprox (chi : ℤ) (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ)
    (d : ℕ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc (1 - (gmax d : ℤ)) (min (m : ℤ) ((gmax d : ℤ) - 1)),
    (-1 : ℝ) ^ ((m : ℤ) - k).toNat * macMahonNegEnvelope chi ((m : ℤ) - k).toNat *
      (ptShellSum 1 gmax gv d k : ℝ)

/-- **Logarithmic `m^{2/3}` growth of the envelope-substituted DT core formula
(`\eqref{asomchi}` → `\eqref{asDT}`, `DTgrowthpap_v1.tex:3118–3123`)**: for `χ ≠ 0`, `g_max(d) ≥ 1`,
and `GV_d^{(1)} ≠ 0`, `(log |dtCoreEnvelopeApprox χ gmax gv d m|) / m^{2/3} →
(3 / 2) (|χ| ζ(3) / 4)^{1/3} > 0` as `m → ∞`. -/
theorem log_abs_dtCoreEnvelopeApprox_div_rpow_tendsto {chi : ℤ} (hchi : chi ≠ 0)
    (gmax : ℕ → ℕ) (gv : ℕ → ℕ → ℤ) (d : ℕ) (hg1 : 1 ≤ gmax d) (hgv1 : gv d 1 ≠ 0) :
    let zeta3 : ℝ := ∑' k : ℕ, (1 / ((k + 1 : ℝ) ^ 3))
    0 < (3 / 2 : ℝ) * (|(chi : ℝ)| * zeta3 / 4) ^ (1 / 3 : ℝ) ∧
    Tendsto (fun m : ℕ ↦ Real.log |dtCoreEnvelopeApprox chi gmax gv d m| / (m : ℝ) ^ (2 / 3 : ℝ))
      atTop (𝓝 ((3 / 2 : ℝ) * (|(chi : ℝ)| * zeta3 / 4) ^ (1 / 3 : ℝ))) := by
  intro zeta3
  set cExp : ℝ := (3 / 2 : ℝ) * (|(chi : ℝ)| * zeta3 / 4) ^ (1 / 3 : ℝ)
  set cLog : ℝ := (|(chi : ℝ)| - 24) / 36
  have hzeta3_pos : 0 < zeta3 := by
    have hp : Summable fun n : ℕ ↦ 1 / (n : ℝ) ^ 3 :=
      Real.summable_one_div_nat_pow.mpr (by decide)
    have hsum : Summable fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 3 :=
      ((summable_nat_add_iff 1).mpr hp).congr fun k ↦ by push_cast; rfl
    have hle := hsum.le_tsum 0 fun k _ ↦ by positivity
    have h0_pos : (0 : ℝ) < 1 / (((0 : ℕ) : ℝ) + 1) ^ 3 := by norm_num
    dsimp only [zeta3]
    exact lt_of_lt_of_le h0_pos hle
  have hcExp_pos : 0 < cExp := by
    dsimp [cExp]
    have hchi_pos : (0 : ℝ) < |(chi : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hchi)
    positivity
  refine ⟨hcExp_pos, ?_⟩
  have henv_pos : ∀ n : ℕ, 0 < macMahonNegEnvelope chi n := fun n ↦ by
    rw [macMahonNegEnvelope]; exact Real.exp_pos _
  have hshift_one : ∀ k : ℤ, Tendsto (fun m : ℕ ↦
      macMahonNegEnvelope chi ((m : ℤ) - k).toNat / macMahonNegEnvelope chi m) atTop (𝓝 1) := by
    intro k
    have hexp0 : Tendsto (fun m : ℕ ↦
        cExp * ((((m : ℤ) - k).toNat : ℝ) ^ (2 / 3 : ℝ) - (m : ℝ) ^ (2 / 3 : ℝ)) +
        cLog * Real.log ((((m : ℤ) - k).toNat : ℝ) / (m : ℝ))) atTop (𝓝 0) := by
      have h1_ratio : Tendsto (fun m : ℕ ↦ (((m : ℤ) - k).toNat : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun m : ℕ ↦ (1 : ℝ) - (k : ℝ) * (m : ℝ)⁻¹) atTop
            (𝓝 ((1 : ℝ) - (k : ℝ) * 0)) :=
          tendsto_const_nhds.sub
            (tendsto_const_nhds.mul
              ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun _ ↦ rfl))
        simp only [mul_zero, sub_zero] at hinv
        refine hinv.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (k.natAbs + 1)] with m hm
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hcast : (((m : ℤ) - k).toNat : ℝ) = (m : ℝ) - (k : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ (m : ℤ) - k)
        rw [hcast]; field_simp
      have hlog_0 : Tendsto (fun m : ℕ ↦ Real.log ((((m : ℤ) - k).toNat : ℝ) / (m : ℝ)))
          atTop (𝓝 0) := by
        have h := (Real.continuousAt_log one_ne_zero).tendsto.comp h1_ratio
        rw [Real.log_one] at h
        exact h.congr fun _ ↦ rfl
      have hdiff_0 : Tendsto (fun m : ℕ ↦
          (((m : ℤ) - k).toNat : ℝ) ^ (2 / 3 : ℝ) - (m : ℝ) ^ (2 / 3 : ℝ)) atTop (𝓝 0) := by
        have hmvt : Tendsto (fun m : ℕ ↦
            ((1 - (k : ℝ) * (m : ℝ)⁻¹) ^ (2 / 3 : ℝ) - 1) / ((m : ℝ)⁻¹) *
              ((m : ℝ) ^ (-1 / 3 : ℝ))) atTop (𝓝 ((-(k : ℝ) * (2 / 3 : ℝ)) * 0)) := by
          have hd : HasDerivAt (fun x : ℝ ↦ (1 - (k : ℝ) * x) ^ (2 / 3 : ℝ))
              (-(k : ℝ) * (2 / 3 : ℝ)) 0 := by
            have h1 : HasDerivAt (fun x : ℝ ↦ 1 - (k : ℝ) * x) (-(k : ℝ)) 0 :=
              (((hasDerivAt_id (0 : ℝ)).const_mul (k : ℝ)).const_sub (1 : ℝ)).congr_deriv
                (by ring)
            refine (h1.rpow_const (p := (2 / 3 : ℝ)) (Or.inl (by norm_num))).congr_deriv ?_
            simp only [mul_zero, sub_zero, Real.one_rpow]
            ring
          have hinv_gt : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (𝓝[>] 0) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun _ ↦ rfl)
              (by filter_upwards [Filter.eventually_ge_atTop 1] with m hm
                  exact Set.mem_Ioi.mpr (by positivity))
          have hslope : Tendsto (fun m : ℕ ↦
              ((1 - (k : ℝ) * (m : ℝ)⁻¹) ^ (2 / 3 : ℝ) - 1) / ((m : ℝ)⁻¹)) atTop
              (𝓝 (-(k : ℝ) * (2 / 3 : ℝ))) := by
            refine (hd.tendsto_slope_zero_right.comp hinv_gt).congr fun m ↦ ?_
            dsimp only [Function.comp_def]
            simp only [zero_add, smul_eq_mul, inv_inv, div_eq_mul_inv, mul_zero, sub_zero,
              Real.one_rpow]
            ring
          have hrpow_neg : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (-1 / 3 : ℝ)) atTop (𝓝 0) := by
            refine ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
              tendsto_natCast_atTop_atTop).congr fun m ↦ ?_
            dsimp only [Function.comp_def]
            norm_num
          exact hslope.mul hrpow_neg
        rw [mul_zero] at hmvt
        refine hmvt.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (k.natAbs + 1)] with m hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hmk_nn : 0 ≤ 1 - (k : ℝ) * (m : ℝ)⁻¹ := by
          rw [sub_nonneg, ← div_eq_mul_inv, div_le_one hm_pos]
          have : (k : ℤ) ≤ (m : ℤ) := by omega
          exact_mod_cast this
        have hcast : (((m : ℤ) - k).toNat : ℝ) = (m : ℝ) * (1 - (k : ℝ) * (m : ℝ)⁻¹) := by
          have h1 : (((m : ℤ) - k).toNat : ℝ) = (m : ℝ) - (k : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ (m : ℤ) - k)
          rw [h1]; field_simp
        rw [div_inv_eq_mul, mul_assoc, mul_comm (m : ℝ) ((m : ℝ) ^ (-1 / 3 : ℝ)),
          ← Real.rpow_add_one hm_pos.ne', show (-1 / 3 : ℝ) + 1 = 2 / 3 by norm_num, sub_mul,
          one_mul, mul_comm ((1 - (k : ℝ) * (m : ℝ)⁻¹) ^ (2 / 3 : ℝ)) ((m : ℝ) ^ (2 / 3 : ℝ)),
          ← Real.mul_rpow hm_pos.le hmk_nn, ← hcast]
      have htot := (hdiff_0.const_mul cExp).add (hlog_0.const_mul cLog)
      simpa only [mul_zero, add_zero] using htot
    have hexp1 : Tendsto (fun m : ℕ ↦ Real.exp
        (cExp * ((((m : ℤ) - k).toNat : ℝ) ^ (2 / 3 : ℝ) - (m : ℝ) ^ (2 / 3 : ℝ)) +
          cLog * Real.log ((((m : ℤ) - k).toNat : ℝ) / (m : ℝ)))) atTop (𝓝 1) := by
      have h := (Real.continuous_exp.continuousAt (x := (0 : ℝ))).tendsto.comp hexp0
      rw [Real.exp_zero] at h
      exact h.congr fun _ ↦ rfl
    refine hexp1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (k.natAbs + 1)] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmk_pos : (0 : ℝ) < (((m : ℤ) - k).toNat : ℝ) :=
      Nat.cast_pos.mpr (by omega)
    have hrpow_eq : ∀ x : ℝ, 0 ≤ x →
        (3 / 2 : ℝ) * (|(chi : ℝ)| * zeta3 * x ^ 2 / 4) ^ (1 / 3 : ℝ) = cExp * x ^ (2 / 3 : ℝ) :=
      fun x hx ↦ by
        have hz_nn : 0 ≤ |(chi : ℝ)| * zeta3 / 4 := by positivity
        rw [show |(chi : ℝ)| * zeta3 * x ^ 2 / 4 = (|(chi : ℝ)| * zeta3 / 4) * x ^ 2 by ring,
          Real.mul_rpow hz_nn (sq_nonneg x), ← Real.rpow_natCast x 2, ← Real.rpow_mul hx]
        dsimp [cExp]; norm_num; ring
    rw [macMahonNegEnvelope, macMahonNegEnvelope, ← Real.exp_sub, hrpow_eq _ hmk_pos.le,
      hrpow_eq _ hm_pos.le, Real.log_div hmk_pos.ne' hm_pos.ne']
    congr 1; dsimp [cLog]; ring
  have hsum_lim : Tendsto (fun m : ℕ ↦
      ((-1 : ℝ) ^ m * dtCoreEnvelopeApprox chi gmax gv d m) / macMahonNegEnvelope chi m) atTop
      (𝓝 (gv d 1 : ℝ)) := by
    have hfin := tendsto_finset_sum_nhds (Finset.Icc (1 - (gmax d : ℤ)) ((gmax d : ℤ) - 1)) _ _
      fun k _ ↦ (hshift_one k).mul_const ((-1 : ℝ) ^ k.natAbs * (ptShellSum 1 gmax gv d k : ℝ))
    have heval : (∑ k ∈ Finset.Icc (1 - (gmax d : ℤ)) ((gmax d : ℤ) - 1),
          (1 : ℝ) * ((-1 : ℝ) ^ k.natAbs * (ptShellSum 1 gmax gv d k : ℝ))) = (gv d 1 : ℝ) := by
      simp_rw [one_mul]
      exact_mod_cast alternating_sum_ptShellSum_one_eq_gv_one gmax gv d hg1
    rw [heval] at hfin
    refine hfin.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (gmax d)] with m hm
    rw [dtCoreEnvelopeApprox, min_eq_right (by omega : (gmax d : ℤ) - 1 ≤ (m : ℤ)),
      Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hpar : Even (m + ((m : ℤ) - k).toNat + k.natAbs) := by
      have htonat : (((m : ℤ) - k).toNat : ℤ) = (m : ℤ) - k := Int.toNat_of_nonneg (by omega)
      by_cases hk0 : 0 ≤ k
      · have habs : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk0
        refine ⟨m, ?_⟩; omega
      · have habs : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos (by omega)
        refine ⟨m + k.natAbs, ?_⟩; omega
    have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ ((m : ℤ) - k).toNat = (-1 : ℝ) ^ k.natAbs := by
      have h1 := hpar.neg_one_pow (α := ℝ)
      rw [pow_add, pow_add] at h1
      have hsq : ((-1 : ℝ) ^ k.natAbs) * ((-1 : ℝ) ^ k.natAbs) = 1 := by
        rw [← pow_add, ← two_mul, Even.neg_one_pow ⟨_, two_mul _⟩]
      calc (-1 : ℝ) ^ m * (-1 : ℝ) ^ ((m : ℤ) - k).toNat
          = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ ((m : ℤ) - k).toNat * (-1 : ℝ) ^ k.natAbs) *
              (-1 : ℝ) ^ k.natAbs := by
            rw [mul_assoc, hsq, mul_one]
        _ = (-1 : ℝ) ^ k.natAbs := by rw [h1, one_mul]
    exact (calc (-1 : ℝ) ^ m * ((-1 : ℝ) ^ ((m : ℤ) - k).toNat *
            macMahonNegEnvelope chi ((m : ℤ) - k).toNat * (ptShellSum 1 gmax gv d k : ℝ)) /
          macMahonNegEnvelope chi m
        = (macMahonNegEnvelope chi ((m : ℤ) - k).toNat / macMahonNegEnvelope chi m) *
            (((-1 : ℝ) ^ m * (-1 : ℝ) ^ ((m : ℤ) - k).toNat) *
              (ptShellSum 1 gmax gv d k : ℝ)) := by ring
      _ = _ := by rw [hsign]).symm
  have habs_lim : Tendsto (fun m : ℕ ↦
      |dtCoreEnvelopeApprox chi gmax gv d m| / macMahonNegEnvelope chi m) atTop
      (𝓝 |(gv d 1 : ℝ)|) := by
    refine hsum_lim.abs.congr fun m ↦ ?_
    rw [abs_div, abs_mul, abs_neg_one_pow, one_mul, abs_of_pos (henv_pos m)]
  have hgv1_pos : (0 : ℝ) < |(gv d 1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hgv1)
  have hlog_q : Tendsto (fun m : ℕ ↦
      Real.log (|dtCoreEnvelopeApprox chi gmax gv d m| / macMahonNegEnvelope chi m)) atTop
      (𝓝 (Real.log |(gv d 1 : ℝ)|)) :=
    ((Real.continuousAt_log hgv1_pos.ne').tendsto.comp habs_lim).congr fun _ ↦ rfl
  have hinv_23 : Tendsto (fun m : ℕ ↦ ((m : ℝ) ^ (2 / 3 : ℝ))⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
        tendsto_natCast_atTop_atTop)).congr fun _ ↦ rfl
  have hlog_div_23 : Tendsto (fun m : ℕ ↦ Real.log (m : ℝ) / (m : ℝ) ^ (2 / 3 : ℝ)) atTop
      (𝓝 0) := by
    have hdom : Tendsto (fun m : ℕ ↦ 3 * ((m : ℝ) ^ (1 / 3 : ℝ))⁻¹) atTop (𝓝 (3 * 0)) :=
      ((tendsto_inv_atTop_zero.comp
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
          tendsto_natCast_atTop_atTop)).congr fun _ ↦ rfl).const_mul 3
    rw [mul_zero] at hdom
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      exact div_nonneg (Real.log_nonneg hm1) (Real.rpow_nonneg (by positivity) _)
    · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have h13_pos : (0 : ℝ) < (m : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hm_pos _
      have hlog_le : Real.log (m : ℝ) ≤ 3 * (m : ℝ) ^ (1 / 3 : ℝ) := by
        have hl := Real.log_le_sub_one_of_pos h13_pos
        rw [Real.log_rpow hm_pos] at hl
        linarith
      have h23_eq : (m : ℝ) ^ (2 / 3 : ℝ) = (m : ℝ) ^ (1 / 3 : ℝ) * (m : ℝ) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_add hm_pos]; norm_num
      calc Real.log (m : ℝ) / (m : ℝ) ^ (2 / 3 : ℝ)
          ≤ (3 * (m : ℝ) ^ (1 / 3 : ℝ)) / ((m : ℝ) ^ (1 / 3 : ℝ) * (m : ℝ) ^ (1 / 3 : ℝ)) := by
            rw [← h23_eq]
            exact div_le_div_of_nonneg_right hlog_le (Real.rpow_nonneg hm_pos.le _)
        _ = 3 * ((m : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by field_simp [h13_pos.ne']
  have hcomb : Tendsto (fun m : ℕ ↦
      Real.log (|dtCoreEnvelopeApprox chi gmax gv d m| / macMahonNegEnvelope chi m) *
        ((m : ℝ) ^ (2 / 3 : ℝ))⁻¹ + cExp + cLog * (Real.log (m : ℝ) / (m : ℝ) ^ (2 / 3 : ℝ)))
      atTop (𝓝 (Real.log |(gv d 1 : ℝ)| * 0 + cExp + cLog * 0)) :=
    ((hlog_q.mul hinv_23).add tendsto_const_nhds).add (tendsto_const_nhds.mul hlog_div_23)
  simp only [mul_zero, zero_add, add_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1,
    habs_lim.eventually (Ioi_mem_nhds hgv1_pos)] with m hm hpos
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm23_ne : (m : ℝ) ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
  have hf_pos : 0 < |dtCoreEnvelopeApprox chi gmax gv d m| := by
    by_contra hle; push Not at hle
    have h0 : |dtCoreEnvelopeApprox chi gmax gv d m| = 0 := le_antisymm hle (abs_nonneg _)
    rw [h0, zero_div] at hpos; exact lt_irrefl 0 hpos
  have henv_log : Real.log (macMahonNegEnvelope chi m) =
      cExp * (m : ℝ) ^ (2 / 3 : ℝ) + cLog * Real.log (m : ℝ) := by
    rw [macMahonNegEnvelope, Real.log_exp]
    have hz_nn : 0 ≤ |(chi : ℝ)| * zeta3 / 4 := by positivity
    rw [show |(chi : ℝ)| * zeta3 * (m : ℝ) ^ 2 / 4 =
        (|(chi : ℝ)| * zeta3 / 4) * (m : ℝ) ^ 2 by ring,
      Real.mul_rpow hz_nn (sq_nonneg _), ← Real.rpow_natCast (m : ℝ) 2,
      ← Real.rpow_mul hm_pos.le]
    dsimp [cExp, cLog]; norm_num; ring
  rw [Real.log_div hf_pos.ne' (henv_pos m).ne', henv_log]
  field_simp
  ring

end DTInvariants

end Papers.arxiv_2605_19552
