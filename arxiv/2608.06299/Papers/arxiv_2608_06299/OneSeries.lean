module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanghoon Kwon, "Exact renewal laws for
   minimal common-denominator profiles in simultaneous Laurent-series approximation",
   arXiv:2608.06299 (v1), https://arxiv.org/abs/2608.06299. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.LaurentSeries.ContinuedFraction
public import PaperLib.RingTheory.LaurentSeries.ContinuedFractionAlg
public import PaperLib.RingTheory.LaurentSeries.ContinuedFractionMetric
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2608_06299.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Nth

/-!
# Classical One-Series Continued-Fraction Dictionary and Khinchin Spacing Law

This module establishes the classical single-series ($r = 1$) continued-fraction dictionary for
minimal denominator profiles, jump indicators, renewal epochs, plateau lengths, and
partial-quotient laws over formal Laurent series, together with the positive-characteristic
Khinchin spacing law for attained denominator lengths, adapted from Sanghoon Kwon, *Exact Renewal
Laws for Minimal Common-Denominator Profiles in Simultaneous Laurent-Series Approximation*
(`arXiv:2608.06299v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Deterministic one-series continued-fraction dictionary ($r = 1$)**:
  `cfPartialQuot_zero_of_tailCutoffProj_eq`, `cancelLen_cfDen_mul_of_irrational`,
  `cancelLen_polyAtInf_mul_le_of_natDegree_lt`, `minDenomLen_one_eq`, `minDenomPoly_one_eq`,
  `range_minDenomLen_one`, `infinite_range_minDenomLen_one`,
  `attainedLen_one_eq_cfDenDegSum_add_one`, `attainedLen_one_eq_one_add_sum`,
  `jumpInd_one_eq_one_iff`, `jumpInd_one_eq_ite`, `renewalEpoch_one_eq`,
  `plateauLen_one_eq_sub`, `plateauLen_one_eq_natDegree`, and `one_series_zmodTwo_X_witness`.
- **Probabilistic Haar dictionary and partial-quotient geometric law**:
  `ae_one_series_dictionary`, `haarFracIdeal_real_cfCylinder_eq_zpow_and_prod`,
  `cfPartialQuot_indep_and_marginal`, `natDegree_geom_law_eq`,
  `haarFracIdeal_real_natDegree_cfPartialQuot_geom`, `haarFracIdeal_plateauLen_one_eq`,
  `haarFracIdeal_real_plateauLen_one_eq`, `haarFracIdeal_real_plateauLen_one_eq'`,
  `iIndepFun_plateauLen_one`, and `identDistrib_plateauLen_one`.
- **Khinchin strong law and spacing of attained lengths ($r = 1$)**:
  `ae_tendsto_attainedLen_one_div`, `ae_tendsto_attainedLen_one_div_atTop`, and
  `ae_tendsto_div_attainedLen_one`.

## Source correspondence (`arXiv:2608.06299v1`)

- Section 1, Proposition 1.2 (`\label{prop:one-series}`): deterministic convergent cancellation
  identities, best-approximation bound, exact formulas for $L_1(n)$, $Q_n$, $d_j^{(1)}$,
  $J_n^{(1)}$, $S_j$, and $H_j = s_j - s_{j-1} = \deg A_j$, plus Haar continued-fraction
  cylinder law, partial-quotient independence, and geometric degree law
  $(q - 1) q^{-h} = (1 - q^{-1}) q^{-(h - 1)}$.
- Section 5, Remark 5.2: derivation of $d_j^{(1)} / j \to q / (q - 1)$ and
  $j / d_j^{(1)} \to 1 - q^{-1}$ from $d_j^{(1)} = 1 + \sum_{k=1}^{j-1} \deg A_k$ and the
  classical partial-quotient degree strong law.
-/

public section

open scoped Polynomial ENNReal Topology
open Filter MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2608_06299

section DeterministicOneSeries

variable {F : Type*} [Field F]

/-- Every fractional Laurent series $\alpha \in \mathfrak{p}$ has vanishing initial partial
quotient $A_0(\alpha) = 0$. -/
theorem cfPartialQuot_zero_of_tailCutoffProj_eq {α : LaurentSeries F}
    (hfrac : LaurentSeries.tailCutoffProj F 1 α = α) :
    LaurentSeries.cfPartialQuot α 0 = 0 := by
  rw [LaurentSeries.cfPartialQuot_zero, ← hfrac, LaurentSeries.polyPartAtInf_tailCutoffProj]
/-- Every irrational fractional Laurent series expands as $\alpha = [0; A_1, A_2, \dots]$ with
$A_0(\alpha) = 0$. -/
theorem cfPartialQuot_zero_and_cfLimit_eq {α : LaurentSeries F}
    (hfrac : LaurentSeries.tailCutoffProj F 1 α = α)
    (hirr : α ∉ Set.range (LaurentSeries.ratFuncAtInf (K := F))) :
    LaurentSeries.cfPartialQuot α 0 = 0 ∧
      LaurentSeries.cfLimit (LaurentSeries.cfPartialQuot α) = α :=
  ⟨cfPartialQuot_zero_of_tailCutoffProj_eq hfrac,
    LaurentSeries.cfLimit_cfPartialQuot_eq_of_irrational hirr⟩
/-- For a single Laurent series ($r = 1$), common cancellation depth reduces to single-series
cancellation length. -/
@[simp] theorem commonCancelDepth_one (α : LaurentSeries F) (Q : Polynomial F) :
    commonCancelDepth (fun _ : Fin 1 ↦ α) Q = cancelLen (LaurentSeries.polyAtInf Q * α) := by
  simp [commonCancelDepth_def]
private theorem one_le_cfDenDegSum_of_irrational {α : LaurentSeries F}
    (hirr : α ∉ Set.range (LaurentSeries.ratFuncAtInf (K := F))) {j : ℕ} (hj : 1 ≤ j) :
    1 ≤ LaurentSeries.cfDenDegSum α j := by
  have hlt := LaurentSeries.cfDenDegSum_strictMono hirr (show 0 < j by omega)
  rw [LaurentSeries.cfDenDegSum_zero] at hlt; omega
private theorem cancelLen_eq_coe_of_infFracAbs_two_eq {x : LaurentSeries F} {s : ℕ}
    (hs : 1 ≤ s) (habs : LaurentSeries.infFracAbs (2 : ℝ) x = (2 : ℝ) ^ (-(s : ℤ))) :
    cancelLen x = ((s - 1 : ℕ) : ℕ∞) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hge : ((s - 1 : ℕ) : ℕ∞) ≤ cancelLen x := by
    rw [coe_le_cancelLen_iff_infFracAbs h2, habs]
    rw [show -(((s - 1 : ℕ) : ℤ) + 1) = -(s : ℤ) by omega]
  have hnot : ¬ (((s : ℕ) : ℕ∞) ≤ cancelLen x) := by
    rw [coe_le_cancelLen_iff_infFracAbs h2, habs, zpow_le_zpow_iff_right₀ h2]; omega
  cases hc : cancelLen x with
  | top => rw [hc] at hnot; exact absurd le_top hnot
  | coe m => rw [hc, Nat.cast_le] at hge hnot; exact congrArg Nat.cast (by omega)
/-- Convergent cancellation-depth identity: for an irrational Laurent series $\alpha$ and every
$j \ge 1$, the $(j-1)$-st convergent denominator $Q_{j-1}$ achieves exact cancellation length
$c(Q_{j-1} \alpha) = s_j - 1$. -/
theorem cancelLen_cfDen_mul_of_irrational {α : LaurentSeries F}
    (hirr : α ∉ Set.range (LaurentSeries.ratFuncAtInf (K := F))) {j : ℕ} (hj : 1 ≤ j) :
    cancelLen (LaurentSeries.polyAtInf
        (LaurentSeries.cfDen (LaurentSeries.cfPartialQuot α) (j - 1)) * α) =
      ((LaurentSeries.cfDenDegSum α j - 1 : ℕ) : ℕ∞) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have ha := LaurentSeries.one_le_natDegree_cfPartialQuot_of_irrational hirr
  have hlim := LaurentSeries.cfLimit_cfPartialQuot_eq_of_irrational hirr
  have hmul : LaurentSeries.polyAtInf
      (LaurentSeries.cfDen (LaurentSeries.cfPartialQuot α) (j - 1)) * α =
      LaurentSeries.polyAtInf (LaurentSeries.cfDen (LaurentSeries.cfPartialQuot α) (j - 1)) *
        LaurentSeries.cfLimit (LaurentSeries.cfPartialQuot α) := by rw [hlim]
  refine cancelLen_eq_coe_of_infFracAbs_two_eq (one_le_cfDenDegSum_of_irrational hirr hj) ?_
  rw [hmul, LaurentSeries.infFracAbs_cfDen_mul_cfLimit h2 ha (j - 1), Nat.sub_add_cancel hj,
    LaurentSeries.infAbs_polyAtInf (LaurentSeries.cfDen_ne_zero ha j),
    LaurentSeries.natDegree_cfDen_cfPartialQuot hirr j, ← zpow_natCast, ← zpow_neg]
/-- Degree-form convergent cancellation identity $c(Q_{j-1} \alpha) = \deg Q_j - 1$ for
$j \ge 1$. -/
theorem cancelLen_cfDen_mul_eq_natDegree_sub_one {α : LaurentSeries F}
    (hirr : α ∉ Set.range (LaurentSeries.ratFuncAtInf (K := F))) {j : ℕ} (hj : 1 ≤ j) :
    cancelLen (LaurentSeries.polyAtInf
        (LaurentSeries.cfDen (LaurentSeries.cfPartialQuot α) (j - 1)) * α) =
      (((LaurentSeries.cfDen (LaurentSeries.cfPartialQuot α) j).natDegree - 1 : ℕ) : ℕ∞) := by
  rw [cancelLen_cfDen_mul_of_irrational hirr hj,
    LaurentSeries.natDegree_cfDen_cfPartialQuot hirr j]
/-- Best-approximation upper bound on cancellation depth: for an irrational series $\alpha$,
every $j \ge 2$, and every nonzero polynomial $Q$ with $\deg Q < \deg Q_{j-1}$, one has
$c(Q \alpha) \le s_{j-1} - 1$. -/
theorem cancelLen_polyAtInf_mul_le_of_natDegree_lt {α : LaurentSeries F}
    (hirr : α ∉ Set.range (LaurentSeries.ratFuncAtInf (K := F))) {j : ℕ} (hj : 2 ≤ j)
    {Q : Polynomial F} (hQ : Q ≠ 0)
    (hdeg : Q.natDegree <
      (LaurentSeries.cfDen (LaurentSeries.cfPartialQuot α) (j - 1)).natDegree) :
    cancelLen (LaurentSeries.polyAtInf Q * α) ≤
      ((LaurentSeries.cfDenDegSum α (j - 1) - 1 : ℕ) : ℕ∞) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have ha := LaurentSeries.one_le_natDegree_cfPartialQuot_of_irrational hirr
  have hj_eq : j - 2 + 1 = j - 1 := by omega
  have hdeg' : Q.natDegree <
      (LaurentSeries.cfDen (LaurentSeries.cfPartialQuot α) (j - 2 + 1)).natDegree := by
    rwa [hj_eq]
  have hge_abs := LaurentSeries.infFracAbs_mul_cfLimit_ge_of_natDegree_lt h2 ha (j - 2) hQ hdeg'
  rw [hj_eq, LaurentSeries.cfLimit_cfPartialQuot_eq_of_irrational hirr,
    LaurentSeries.infAbs_polyAtInf (LaurentSeries.cfDen_ne_zero ha (j - 1)),
    LaurentSeries.natDegree_cfDen_cfPartialQuot hirr (j - 1), ← zpow_natCast, ← zpow_neg]
    at hge_abs
  have hs : 1 ≤ LaurentSeries.cfDenDegSum α (j - 1) :=
    one_le_cfDenDegSum_of_irrational hirr (by omega)
  have hnot : ¬ (((LaurentSeries.cfDenDegSum α (j - 1) : ℕ) : ℕ∞) ≤
      cancelLen (LaurentSeries.polyAtInf Q * α)) := by
    rw [coe_le_cancelLen_iff_infFracAbs h2]; intro hle
    have hexp := (zpow_le_zpow_iff_right₀ h2).mp (hge_abs.trans hle); omega
  cases hc : cancelLen (LaurentSeries.polyAtInf Q * α) with
  | top => rw [hc] at hnot; exact absurd le_top hnot
  | coe m => rw [hc, Nat.cast_le] at hnot; rw [Nat.cast_le]; omega
private theorem cfDen_mem_hankelKernel_one {α : LaurentSeries F}
    (hirr : α ∉ Set.range (LaurentSeries.ratFuncAtInf (K := F))) {j n : ℕ} (hj : 1 ≤ j)
    (hhi : n ≤ LaurentSeries.cfDenDegSum α j - 1) :
    LaurentSeries.cfDen (LaurentSeries.cfPartialQuot α) (j - 1) ∈
      hankelKernel (fun _ : Fin 1 ↦ α) n (LaurentSeries.cfDenDegSum α (j - 1) + 1) := by
  have ha := LaurentSeries.one_le_natDegree_cfPartialQuot_of_irrational hirr
  have hQlen : denomLen (LaurentSeries.cfDen (LaurentSeries.cfPartialQuot α) (j - 1)) ≤
      LaurentSeries.cfDenDegSum α (j - 1) + 1 := by
    rw [denomLen_apply, LaurentSeries.natDegree_cfDen_cfPartialQuot hirr (j - 1)]
  rwa [mem_hankelKernel_iff_commonCancelDepth_of_ne_zero (LaurentSeries.cfDen_ne_zero ha (j - 1))
    hQlen, commonCancelDepth_one, cancelLen_cfDen_mul_of_irrational hirr hj, Nat.cast_le]
/-- Exact plateau formula for the single-series minimal denominator profile: for $j \ge 1$ and
$s_{j-1} \le n \le s_j - 1$, one has $L_1(n) = s_{j-1} + 1$. -/
theorem minDenomLen_one_eq {α : LaurentSeries F}
    (hirr : α ∉ Set.range (LaurentSeries.ratFuncAtInf (K := F))) {j n : ℕ} (hj : 1 ≤ j)
    (hlo : LaurentSeries.cfDenDegSum α (j - 1) ≤ n)
    (hhi : n ≤ LaurentSeries.cfDenDegSum α j - 1) :
    minDenomLen (fun _ : Fin 1 ↦ α) n = LaurentSeries.cfDenDegSum α (j - 1) + 1 := by
  have ha := LaurentSeries.one_le_natDegree_cfPartialQuot_of_irrational hirr
  refine le_antisymm ?_ ?_
  · rw [minDenomLen_le_iff]; intro hbot
    have hQmem := cfDen_mem_hankelKernel_one hirr hj hhi
    rw [hbot, Submodule.mem_bot] at hQmem; exact LaurentSeries.cfDen_ne_zero ha (j - 1) hQmem
  · by_cases hj2 : 2 ≤ j
    · by_contra hlt; push Not at hlt
      let Q := minDenomPoly (fun _ : Fin 1 ↦ α) n
      have hQdeg : Q.natDegree <
          (LaurentSeries.cfDen (LaurentSeries.cfPartialQuot α) (j - 1)).natDegree := by
        have hpos := one_le_minDenomLen (fun _ : Fin 1 ↦ α) n
        rw [natDegree_minDenomPoly, LaurentSeries.natDegree_cfDen_cfPartialQuot hirr (j - 1)]
        omega
      have hub := cancelLen_polyAtInf_mul_le_of_natDegree_lt hirr hj2
        (minDenomPoly_ne_zero (fun _ : Fin 1 ↦ α) n) hQdeg
      have hlb : ((n : ℕ) : ℕ∞) ≤ cancelLen (LaurentSeries.polyAtInf Q * α) := by
        have hcc := coe_le_commonCancelDepth_minDenomPoly (fun _ : Fin 1 ↦ α) n
        rwa [commonCancelDepth_one] at hcc
      have hn_le : n ≤ LaurentSeries.cfDenDegSum α (j - 1) - 1 := Nat.cast_le.mp (hlb.trans hub)
      have hs_pos := one_le_cfDenDegSum_of_irrational hirr (show 1 ≤ j - 1 by omega)
      omega
    · obtain rfl : j = 1 := by omega
      rw [Nat.sub_self, LaurentSeries.cfDenDegSum_zero, zero_add]
      exact one_le_minDenomLen (fun _ : Fin 1 ↦ α) n
/-- On each plateau $s_{j-1} \le n \le s_j - 1$ ($j \ge 1$), the unique monic minimal
denominator equals the monic normalization of the convergent denominator $Q_{j-1}$. -/
theorem minDenomPoly_one_eq {α : LaurentSeries F}
    (hirr : α ∉ Set.range (LaurentSeries.ratFuncAtInf (K := F))) {j n : ℕ} (hj : 1 ≤ j)
    (hlo : LaurentSeries.cfDenDegSum α (j - 1) ≤ n)
    (hhi : n ≤ LaurentSeries.cfDenDegSum α j - 1) :
    minDenomPoly (fun _ : Fin 1 ↦ α) n =
      (LaurentSeries.cfDen (LaurentSeries.cfPartialQuot α) (j - 1)).leadingCoeff⁻¹ •
        LaurentSeries.cfDen (LaurentSeries.cfPartialQuot α) (j - 1) := by
  have ha := LaurentSeries.one_le_natDegree_cfPartialQuot_of_irrational hirr
  set Q := LaurentSeries.cfDen (LaurentSeries.cfPartialQuot α) (j - 1)
  have hlc := Polynomial.leadingCoeff_ne_zero.mpr (LaurentSeries.cfDen_ne_zero ha (j - 1))
  have hmon : (Q.leadingCoeff⁻¹ • Q).Monic := by
    rw [Polynomial.Monic.def, Polynomial.smul_eq_C_mul, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_C, inv_mul_cancel₀ hlc]
  symm; refine minDenomPoly_unique (fun _ : Fin 1 ↦ α) n hmon ?_
  rw [minDenomLen_one_eq hirr hj hlo hhi]
  exact Submodule.smul_mem _ _ (cfDen_mem_hankelKernel_one hirr hj hhi)
/-- At every cumulative degree sum $s_k$, the minimal denominator length equals $s_k + 1$. -/
theorem minDenomLen_one_cfDenDegSum {α : LaurentSeries F}
    (hirr : α ∉ Set.range (LaurentSeries.ratFuncAtInf (K := F))) (k : ℕ) :
    minDenomLen (fun _ : Fin 1 ↦ α) (LaurentSeries.cfDenDegSum α k) =
      LaurentSeries.cfDenDegSum α k + 1 := by
  have hlt := LaurentSeries.cfDenDegSum_strictMono hirr (Nat.lt_add_one k)
  have h := minDenomLen_one_eq hirr (j := k + 1) (n := LaurentSeries.cfDenDegSum α k)
    (by omega) (by rw [Nat.add_sub_cancel]) (by omega)
  rwa [Nat.add_sub_cancel] at h
private theorem exists_cfDenDegSum_interval {α : LaurentSeries F}
    (hirr : α ∉ Set.range (LaurentSeries.ratFuncAtInf (K := F))) (n : ℕ) :
    ∃ j : ℕ, 1 ≤ j ∧ LaurentSeries.cfDenDegSum α (j - 1) ≤ n ∧
      n ≤ LaurentSeries.cfDenDegSum α j - 1 := by
  have hsm := LaurentSeries.cfDenDegSum_strictMono hirr
  have hex : ∃ j : ℕ, n < LaurentSeries.cfDenDegSum α j :=
    ⟨n + 1, Nat.lt_of_lt_of_le (Nat.lt_add_one n) (hsm.id_le (n + 1))⟩
  let j := Nat.find hex
  have hj_spec : n < LaurentSeries.cfDenDegSum α j := Nat.find_spec hex
  have hj_pos : 1 ≤ j := by
    by_contra h0; have hj0 : j = 0 := by omega
    rw [hj0, LaurentSeries.cfDenDegSum_zero] at hj_spec; omega
  exact ⟨j, hj_pos, not_lt.mp (Nat.find_min hex (by omega)), by omega⟩
/-- The range of $L_1$ for an irrational series $\alpha$ equals $\{s_k + 1 : k \ge 0\}$. -/
theorem range_minDenomLen_one {α : LaurentSeries F}
    (hirr : α ∉ Set.range (LaurentSeries.ratFuncAtInf (K := F))) :
    Set.range (minDenomLen (fun _ : Fin 1 ↦ α)) =
      Set.range fun k : ℕ ↦ LaurentSeries.cfDenDegSum α k + 1 := by
  ext d; constructor
  · rintro ⟨n, rfl⟩
    obtain ⟨j, hj1, hlo, hhi⟩ := exists_cfDenDegSum_interval hirr n
    exact ⟨j - 1, (minDenomLen_one_eq hirr hj1 hlo hhi).symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨LaurentSeries.cfDenDegSum α k, minDenomLen_one_cfDenDegSum hirr k⟩
/-- For any irrational Laurent series $\alpha$, $L_1$ attains infinitely many distinct values. -/
theorem infinite_range_minDenomLen_one {α : LaurentSeries F}
    (hirr : α ∉ Set.range (LaurentSeries.ratFuncAtInf (K := F))) :
    (Set.range (minDenomLen (fun _ : Fin 1 ↦ α))).Infinite := by
  rw [range_minDenomLen_one hirr]
  exact Set.infinite_range_of_injective fun _ _ heq ↦
    (LaurentSeries.cfDenDegSum_strictMono hirr).injective (by omega)
private theorem strictMono_le_of_range_subset {f g : ℕ → ℕ} (hf : StrictMono f)
    (hg : StrictMono g) (hr : Set.range g ⊆ Set.range f) (k : ℕ) : f k ≤ g k := by
  induction k with
  | zero =>
    obtain ⟨j, hj⟩ := hr ⟨0, rfl⟩; exact hj ▸ hf.monotone (Nat.zero_le j)
  | succ k ih =>
    obtain ⟨j, hj⟩ := hr ⟨k + 1, rfl⟩
    exact hj ▸ hf.monotone (hf.lt_iff_lt.mp (lt_of_le_of_lt ih (hj ▸ hg (Nat.lt_add_one k))))
private theorem nat_nth_mem_range_of_strictMono {f : ℕ → ℕ} (hf : StrictMono f) (m : ℕ) :
    Nat.nth (· ∈ Set.range f) m = f m := by
  classical
  have hinf : (Set.ofPred (· ∈ Set.range f)).Infinite :=
    Set.infinite_range_of_injective hf.injective
  have hg : StrictMono (Nat.nth (· ∈ Set.range f)) := Nat.nth_strictMono hinf
  have hrange : Set.range (Nat.nth (· ∈ Set.range f)) = Set.range f := by
    ext x; refine ⟨fun ⟨k, hk⟩ ↦ hk ▸ Nat.nth_mem_of_infinite hinf k, ?_⟩
    exact fun hx ↦ ⟨Nat.count (· ∈ Set.range f) x, Nat.nth_count hx⟩
  exact le_antisymm (strictMono_le_of_range_subset hg hf hrange.ge m)
    (strictMono_le_of_range_subset hf hg hrange.le m)
/-- Exact formula $d_j^{(1)} = s_{j-1} + 1$ ($j \ge 1$) for the $j$-th attained denominator
length of an irrational Laurent series. -/
theorem attainedLen_one_eq_cfDenDegSum_add_one {α : LaurentSeries F}
    (hirr : α ∉ Set.range (LaurentSeries.ratFuncAtInf (K := F))) {j : ℕ} (hj : 1 ≤ j) :
    attainedLen (fun _ : Fin 1 ↦ α) j = LaurentSeries.cfDenDegSum α (j - 1) + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 1 := ⟨j - 1, by omega⟩
  rw [attainedLen_def, Nat.add_sub_cancel, range_minDenomLen_one hirr]
  exact nat_nth_mem_range_of_strictMono
    (fun _ _ hab ↦ Nat.add_lt_add_right (LaurentSeries.cfDenDegSum_strictMono hirr hab) 1) k
/-- Partial-quotient degree sum formula $d_j^{(1)} = 1 + \sum_{k=1}^{j-1} \deg A_k$ for
$j \ge 1$. -/
theorem attainedLen_one_eq_one_add_sum {α : LaurentSeries F}
    (hirr : α ∉ Set.range (LaurentSeries.ratFuncAtInf (K := F))) {j : ℕ} (hj : 1 ≤ j) :
    attainedLen (fun _ : Fin 1 ↦ α) j =
      1 + ∑ k ∈ Finset.Icc 1 (j - 1), (LaurentSeries.cfPartialQuot α k).natDegree := by
  rw [attainedLen_one_eq_cfDenDegSum_add_one hirr hj, LaurentSeries.cfDenDegSum_def, add_comm]
/-- Jump characterization for $r = 1$: $J_n^{(1)} = 1$ if and only if $n + 1 = s_j$ for some
$j \ge 1$. -/
theorem jumpInd_one_eq_one_iff {α : LaurentSeries F}
    (hirr : α ∉ Set.range (LaurentSeries.ratFuncAtInf (K := F))) {n : ℕ} :
    jumpInd (fun _ : Fin 1 ↦ α) n = 1 ↔
      ∃ j : ℕ, 1 ≤ j ∧ n + 1 = LaurentSeries.cfDenDegSum α j := by
  have hsm := LaurentSeries.cfDenDegSum_strictMono hirr
  obtain ⟨j, hj1, hlo, hhi⟩ := exists_cfDenDegSum_interval hirr n
  have hn_eq := minDenomLen_one_eq hirr hj1 hlo hhi
  have hs_lt := hsm (show j - 1 < j by omega)
  rw [jumpInd_def]
  by_cases hhit : n + 1 = LaurentSeries.cfDenDegSum α j
  · have hn1_eq : minDenomLen (fun _ : Fin 1 ↦ α) (n + 1) =
        LaurentSeries.cfDenDegSum α j + 1 := by rw [hhit, minDenomLen_one_cfDenDegSum hirr j]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
    exact iff_of_true rfl ⟨j, hj1, hhit⟩
  · have hn1_eq := minDenomLen_one_eq hirr hj1 (show LaurentSeries.cfDenDegSum α (j - 1) ≤ n + 1
      by omega) (by omega)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    refine iff_of_false (by decide) fun ⟨k, _, hk⟩ ↦ ?_
    by_cases hkj : k ≤ j - 1
    · have hle := hsm.monotone hkj; omega
    · have hge := hsm.monotone (show j ≤ k by omega); omega
/-- Vanishing characterization for $r = 1$: $J_n^{(1)} = 0$ if and only if
$n + 1 \notin \{s_j : j \ge 1\}$. -/
theorem jumpInd_one_eq_zero_iff {α : LaurentSeries F}
    (hirr : α ∉ Set.range (LaurentSeries.ratFuncAtInf (K := F))) {n : ℕ} :
    jumpInd (fun _ : Fin 1 ↦ α) n = 0 ↔
      ∀ j : ℕ, 1 ≤ j → n + 1 ≠ LaurentSeries.cfDenDegSum α j := by
  have hle := jumpInd_le_one (fun _ : Fin 1 ↦ α) n
  have h01 : jumpInd (fun _ : Fin 1 ↦ α) n = 0 ↔ ¬ (jumpInd (fun _ : Fin 1 ↦ α) n = 1) := by omega
  rw [h01, jumpInd_one_eq_one_iff hirr]; push Not; rfl
/-- Indicator formula $J_n^{(1)} = \mathbf{1}_{\{n + 1 \in \{s_1, s_2, \dots\}\}}$ for an
irrational Laurent series. -/
theorem jumpInd_one_eq_ite {α : LaurentSeries F}
    (hirr : α ∉ Set.range (LaurentSeries.ratFuncAtInf (K := F))) (n : ℕ)
    [Decidable (∃ j : ℕ, 1 ≤ j ∧ n + 1 = LaurentSeries.cfDenDegSum α j)] :
    jumpInd (fun _ : Fin 1 ↦ α) n =
      if ∃ j : ℕ, 1 ≤ j ∧ n + 1 = LaurentSeries.cfDenDegSum α j then 1 else 0 := by
  split_ifs with h
  · exact (jumpInd_one_eq_one_iff hirr).mpr h
  · push Not at h; exact (jumpInd_one_eq_zero_iff hirr).mpr h
/-- Exact renewal-epoch identity $S_j = s_j$ for every $j \ge 0$ in the single-series case. -/
theorem renewalEpoch_one_eq {α : LaurentSeries F}
    (hirr : α ∉ Set.range (LaurentSeries.ratFuncAtInf (K := F))) (j : ℕ) :
    renewalEpoch (fun _ : Fin 1 ↦ α) j = (LaurentSeries.cfDenDegSum α j : ℕ∞) := by
  have hsm := LaurentSeries.cfDenDegSum_strictMono hirr
  induction j with
  | zero => rw [renewalEpoch_zero, LaurentSeries.cfDenDegSum_zero, Nat.cast_zero]
  | succ j ih =>
    rw [renewalEpoch_succ_eq_coe_iff ih]
    have hs_lt := hsm (Nat.lt_add_one j)
    refine ⟨hs_lt, (jumpInd_one_eq_one_iff hirr).mpr ⟨j + 1, by omega, by omega⟩, fun m _ _ ↦ ?_⟩
    rw [jumpInd_one_eq_zero_iff hirr]; intro k _ _
    by_cases hkj : k ≤ j
    · have hle := hsm.monotone hkj; omega
    · have hge := hsm.monotone (show j + 1 ≤ k by omega); omega
/-- Plateau-length difference identity $H_j = s_j - s_{j-1}$ for every $j \ge 1$. -/
theorem plateauLen_one_eq_sub {α : LaurentSeries F}
    (hirr : α ∉ Set.range (LaurentSeries.ratFuncAtInf (K := F))) {j : ℕ} (hj : 1 ≤ j) :
    plateauLen (fun _ : Fin 1 ↦ α) j =
      LaurentSeries.cfDenDegSum α j - LaurentSeries.cfDenDegSum α (j - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 1 := ⟨j - 1, by omega⟩
  rw [plateauLen_def, Nat.add_sub_cancel, renewalEpoch_one_eq hirr (k + 1),
    renewalEpoch_one_eq hirr k, ← ENat.natCast_sub, ENat.toNat_natCast]
/-- Exact plateau-length degree identity $H_j = \deg A_j$ for every $j \ge 1$. -/
theorem plateauLen_one_eq_natDegree {α : LaurentSeries F}
    (hirr : α ∉ Set.range (LaurentSeries.ratFuncAtInf (K := F))) {j : ℕ} (hj : 1 ≤ j) :
    plateauLen (fun _ : Fin 1 ↦ α) j = (LaurentSeries.cfPartialQuot α j).natDegree := by
  have hsucc : LaurentSeries.cfDenDegSum α j =
      LaurentSeries.cfDenDegSum α (j - 1) + (LaurentSeries.cfPartialQuot α j).natDegree := by
    simpa only [Nat.sub_add_cancel hj] using LaurentSeries.cfDenDegSum_succ α (j - 1)
  rw [plateauLen_one_eq_sub hirr hj, hsucc]; omega
/-- At each renewal step $n = s_j - 1$ ($j \ge 1$), the jump size $\Delta_n^{(1)}$ equals
$\deg A_j$. -/
theorem profileJump_one_pred_cfDenDegSum {α : LaurentSeries F}
    (hirr : α ∉ Set.range (LaurentSeries.ratFuncAtInf (K := F))) {j : ℕ} (hj : 1 ≤ j) :
    profileJump (fun _ : Fin 1 ↦ α) (LaurentSeries.cfDenDegSum α j - 1) =
      (LaurentSeries.cfPartialQuot α j).natDegree := by
  have hs_lt := LaurentSeries.cfDenDegSum_strictMono hirr (show j - 1 < j by omega)
  have hsucc : LaurentSeries.cfDenDegSum α j =
      LaurentSeries.cfDenDegSum α (j - 1) + (LaurentSeries.cfPartialQuot α j).natDegree := by
    simpa only [Nat.sub_add_cancel hj] using LaurentSeries.cfDenDegSum_succ α (j - 1)
  rw [profileJump_eq, Nat.sub_add_cancel (by omega), minDenomLen_one_cfDenDegSum hirr j,
    minDenomLen_one_eq hirr hj (by omega) le_rfl, hsucc]; omega
/-- Concrete intended-domain witness over $\mathbb{F}_2$: the quadratic irrational
$\xi = [0; t, t, \dots] \in \mathfrak{p} \setminus \mathbb{F}_2(t)$ satisfies $L_1(n) = n + 1$,
$d_j^{(1)} = j$, $J_n^{(1)} = 1$, $S_j = j$, and $H_j = 1$. -/
theorem one_series_zmodTwo_X_witness :
    let ξ := LaurentSeries.cfLimit LaurentSeries.cfSeqZModTwoX
    LaurentSeries.tailCutoffProj (ZMod 2) 1 ξ = ξ ∧
      ξ ∉ Set.range (LaurentSeries.ratFuncAtInf (K := ZMod 2)) ∧
      (∀ n : ℕ, minDenomLen (fun _ : Fin 1 ↦ ξ) n = n + 1) ∧
      (∀ j : ℕ, 1 ≤ j → attainedLen (fun _ : Fin 1 ↦ ξ) j = j) ∧
      (∀ n : ℕ, jumpInd (fun _ : Fin 1 ↦ ξ) n = 1) ∧
      (∀ j : ℕ, renewalEpoch (fun _ : Fin 1 ↦ ξ) j = (j : ℕ∞)) ∧
      (∀ j : ℕ, 1 ≤ j → plateauLen (fun _ : Fin 1 ↦ ξ) j = 1) := by
  dsimp only
  let ξ := LaurentSeries.cfLimit LaurentSeries.cfSeqZModTwoX
  obtain ⟨hirr, hcf⟩ := LaurentSeries.cfPartialQuot_zmodTwo_X
  have hdegsum : ∀ k : ℕ, LaurentSeries.cfDenDegSum ξ k = k :=
    LaurentSeries.cfDenDegSum_zmodTwo_X
  have hfrac : LaurentSeries.tailCutoffProj (ZMod 2) 1 ξ = ξ := by
    have h0 : LaurentSeries.polyPartAtInf ξ = 0 := by
      rw [← LaurentSeries.cfPartialQuot_zero, hcf]; rfl
    have hsub := LaurentSeries.cfRem_eq_sub_polyAtInf ξ
    rwa [LaurentSeries.cfRem_zero, h0, map_zero, sub_zero] at hsub
  refine ⟨hfrac, hirr, ?_, ?_, ?_, ?_, ?_⟩
  · intro n; have h := minDenomLen_one_cfDenDegSum hirr n; rwa [hdegsum n] at h
  · intro j hj; rw [attainedLen_one_eq_cfDenDegSum_add_one hirr hj, hdegsum]; omega
  · intro n; exact (jumpInd_one_eq_one_iff hirr).mpr ⟨n + 1, by omega, by rw [hdegsum]⟩
  · intro j; rw [renewalEpoch_one_eq hirr j, hdegsum]
  · intro j hj; rw [plateauLen_one_eq_sub hirr hj, hdegsum, hdegsum]; omega

end DeterministicOneSeries

section ProbabilisticOneSeries

variable {F : Type*} [Field F] [Fintype F]

/-- Haar-almost-sure one-series dictionary on $\mathfrak{p} = t^{-1} F[\![t^{-1}]\!]$: for
almost every $\alpha \in \mathfrak{p}$, the continued-fraction convergent cancellation depths,
best-approximation bounds, minimal denominator profile $L_1$, attained lengths $d_j^{(1)}$, jump
indicators $J_n^{(1)}$, renewal epochs $S_j$, and plateau lengths $H_j = \deg A_j$ all hold. -/
theorem ae_one_series_dictionary :
    ∀ᵐ (α : LaurentSeries.FracIdeal F) ∂(LaurentSeries.haarFracIdeal F),
      (LaurentSeries.cfPartialQuot (α : LaurentSeries F) 0 = 0 ∧
        LaurentSeries.cfLimit (LaurentSeries.cfPartialQuot (α : LaurentSeries F)) =
          (α : LaurentSeries F)) ∧
      (∀ j : ℕ, 1 ≤ j → cancelLen (LaurentSeries.polyAtInf
          (LaurentSeries.cfDen (LaurentSeries.cfPartialQuot (α : LaurentSeries F)) (j - 1)) *
          (α : LaurentSeries F)) =
        ((LaurentSeries.cfDenDegSum (α : LaurentSeries F) j - 1 : ℕ) : ℕ∞)) ∧
      (∀ j : ℕ, 2 ≤ j → ∀ Q : Polynomial F, Q ≠ 0 →
        Q.natDegree < (LaurentSeries.cfDen
          (LaurentSeries.cfPartialQuot (α : LaurentSeries F)) (j - 1)).natDegree →
        cancelLen (LaurentSeries.polyAtInf Q * (α : LaurentSeries F)) ≤
          ((LaurentSeries.cfDenDegSum (α : LaurentSeries F) (j - 1) - 1 : ℕ) : ℕ∞)) ∧
      (∀ j n : ℕ, 1 ≤ j → LaurentSeries.cfDenDegSum (α : LaurentSeries F) (j - 1) ≤ n →
        n ≤ LaurentSeries.cfDenDegSum (α : LaurentSeries F) j - 1 →
        minDenomLen (fun _ : Fin 1 ↦ (α : LaurentSeries F)) n =
          LaurentSeries.cfDenDegSum (α : LaurentSeries F) (j - 1) + 1) ∧
      ((Set.range (minDenomLen (fun _ : Fin 1 ↦ (α : LaurentSeries F)))).Infinite ∧
        ∀ j : ℕ, 1 ≤ j →
          attainedLen (fun _ : Fin 1 ↦ (α : LaurentSeries F)) j =
            LaurentSeries.cfDenDegSum (α : LaurentSeries F) (j - 1) + 1 ∧
          attainedLen (fun _ : Fin 1 ↦ (α : LaurentSeries F)) j = 1 + ∑ k ∈ Finset.Icc 1 (j - 1),
            (LaurentSeries.cfPartialQuot (α : LaurentSeries F) k).natDegree) ∧
      ((∀ n : ℕ, (jumpInd (fun _ : Fin 1 ↦ (α : LaurentSeries F)) n = 1 ↔
            ∃ j : ℕ, 1 ≤ j ∧ n + 1 = LaurentSeries.cfDenDegSum (α : LaurentSeries F) j) ∧
          (jumpInd (fun _ : Fin 1 ↦ (α : LaurentSeries F)) n = 0 ↔
            ∀ j : ℕ, 1 ≤ j → n + 1 ≠ LaurentSeries.cfDenDegSum (α : LaurentSeries F) j)) ∧
        (∀ j : ℕ, renewalEpoch (fun _ : Fin 1 ↦ (α : LaurentSeries F)) j =
          (LaurentSeries.cfDenDegSum (α : LaurentSeries F) j : ℕ∞)) ∧
        (∀ j : ℕ, 1 ≤ j →
          plateauLen (fun _ : Fin 1 ↦ (α : LaurentSeries F)) j =
            LaurentSeries.cfDenDegSum (α : LaurentSeries F) j -
              LaurentSeries.cfDenDegSum (α : LaurentSeries F) (j - 1) ∧
          plateauLen (fun _ : Fin 1 ↦ (α : LaurentSeries F)) j =
            (LaurentSeries.cfPartialQuot (α : LaurentSeries F) j).natDegree)) := by
  filter_upwards [LaurentSeries.ae_not_mem_range_ratFuncAtInf (F := F)] with α hirr
  refine ⟨cfPartialQuot_zero_and_cfLimit_eq α.tailCutoffProj_coe hirr,
    fun j hj ↦ cancelLen_cfDen_mul_of_irrational hirr hj,
    fun j hj Q hQ hdeg ↦ cancelLen_polyAtInf_mul_le_of_natDegree_lt hirr hj hQ hdeg,
    fun j n hj hlo hhi ↦ minDenomLen_one_eq hirr hj hlo hhi,
    ⟨infinite_range_minDenomLen_one hirr, fun j hj ↦
      ⟨attainedLen_one_eq_cfDenDegSum_add_one hirr hj, attainedLen_one_eq_one_add_sum hirr hj⟩⟩,
    ⟨fun n ↦ ⟨jumpInd_one_eq_one_iff hirr, jumpInd_one_eq_zero_iff hirr⟩,
      fun j ↦ renewalEpoch_one_eq hirr j,
      fun j hj ↦ ⟨plateauLen_one_eq_sub hirr hj, plateauLen_one_eq_natDegree hirr hj⟩⟩⟩
omit [Fintype F] in
private theorem zpow_neg_two_mul_sum_eq_prod {q : ℝ} (hq : q ≠ 0) (m : ℕ) (B : ℕ → Polynomial F) :
    q ^ (-(2 * ∑ k ∈ Finset.Icc 1 m, ((B k).natDegree : ℤ))) =
      ∏ k ∈ Finset.Icc 1 m, q ^ (-(2 * ((B k).natDegree : ℤ))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnot, Finset.prod_insert hnot, ← ih, mul_add, neg_add,
      zpow_add₀ hq]
/-- Continued-fraction cylinder measure formula on $\mathfrak{p}$ in both additive-exponent and
multiplicative product forms:
$\mu(\Delta_{B_1, \dots, B_m}) = q^{-2 \sum_{k=1}^m \deg B_k} = \prod_{k=1}^m q^{-2 \deg B_k}$. -/
theorem haarFracIdeal_real_cfCylinder_eq_zpow_and_prod (m : ℕ) (B : ℕ → Polynomial F)
    (hB : ∀ k ∈ Finset.Icc 1 m, 1 ≤ (B k).natDegree) :
    (LaurentSeries.haarFracIdeal F).real (LaurentSeries.cfCylinder m B) =
        (Fintype.card F : ℝ) ^ (-(2 * ∑ k ∈ Finset.Icc 1 m, ((B k).natDegree : ℤ))) ∧
      (LaurentSeries.haarFracIdeal F).real (LaurentSeries.cfCylinder m B) =
        ∏ k ∈ Finset.Icc 1 m, (Fintype.card F : ℝ) ^ (-(2 * ((B k).natDegree : ℤ))) := by
  have h1 := LaurentSeries.haarFracIdeal_real_cfCylinder m B hB
  have hq : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact ⟨h1, h1.trans (zpow_neg_two_mul_sum_eq_prod hq m B)⟩
/-- Mutual independence and marginal distribution $\mathbb{P}(A_j = B) = q^{-2 \deg B}$ of the
continued-fraction partial quotients $(A_k)_{k \ge 1}$ under `haarFracIdeal F`. -/
theorem cfPartialQuot_indep_and_marginal :
    iIndep (fun k : ℕ ↦ MeasurableSpace.comap (fun α : LaurentSeries.FracIdeal F ↦
        LaurentSeries.cfPartialQuot (α : LaurentSeries F) (k + 1)) ⊤)
        (LaurentSeries.haarFracIdeal F) ∧
      ∀ {j : ℕ}, 1 ≤ j → ∀ {B : Polynomial F}, 1 ≤ B.natDegree →
        (LaurentSeries.haarFracIdeal F).real
          {α | LaurentSeries.cfPartialQuot (α : LaurentSeries F) j = B} =
          (Fintype.card F : ℝ) ^ (-(2 * (B.natDegree : ℤ))) :=
  ⟨LaurentSeries.iIndep_comap_cfPartialQuot (F := F),
    fun {_} hj {_} hB ↦ LaurentSeries.haarFracIdeal_real_cfPartialQuot_eq hj hB⟩
/-- Algebraic equivalence $(q - 1) q^{-h} = (1 - q^{-1}) q^{-(h - 1)}$ of the two geometric-law
expressions for any nonzero real parameter $q$ and integer exponent $h$. -/
theorem natDegree_geom_law_eq {q : ℝ} (hq : q ≠ 0) (h : ℕ) :
    (q - 1) * q ^ (-(h : ℤ)) = (1 - q⁻¹) * q ^ (-((h : ℤ) - 1)) := by
  rw [show -((h : ℤ) - 1) = -(h : ℤ) + 1 by ring, zpow_add₀ hq, zpow_one]; field_simp [hq]
/-- Exact geometric distribution of partial-quotient degrees $\deg A_j$ ($j \ge 1$, $h \ge 1$)
in both forms $(q - 1) q^{-h}$ and $(1 - q^{-1}) q^{-(h - 1)}$. -/
theorem haarFracIdeal_real_natDegree_cfPartialQuot_geom {j h : ℕ} (hj : 1 ≤ j) (hh : 1 ≤ h) :
    (LaurentSeries.haarFracIdeal F).real
        {α | (LaurentSeries.cfPartialQuot (α : LaurentSeries F) j).natDegree = h} =
      ((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) ^ (-(h : ℤ)) ∧
    (LaurentSeries.haarFracIdeal F).real
        {α | (LaurentSeries.cfPartialQuot (α : LaurentSeries F) j).natDegree = h} =
      (1 - (Fintype.card F : ℝ)⁻¹) * (Fintype.card F : ℝ) ^ (-((h : ℤ) - 1)) :=
  ⟨LaurentSeries.haarFracIdeal_real_natDegree_cfPartialQuot_eq hj hh,
    LaurentSeries.haarFracIdeal_real_natDegree_cfPartialQuot_eq' hj hh⟩
private theorem ae_eq_plateauLen_one_natDegree {j : ℕ} (hj : 1 ≤ j) :
    (fun α : LaurentSeries.FracIdeal F ↦
        plateauLen (fun _ : Fin 1 ↦ (α : LaurentSeries F)) j) =ᵐ[LaurentSeries.haarFracIdeal F]
      fun α ↦ (LaurentSeries.cfPartialQuot (α : LaurentSeries F) j).natDegree := by
  filter_upwards [ae_one_series_dictionary (F := F)] with α hdict
  exact (hdict.2.2.2.2.2.2.2 j hj).2
private theorem set_plateauLen_one_ae_eq {j h : ℕ} (hj : 1 ≤ j) :
    ({α : LaurentSeries.FracIdeal F |
        plateauLen (fun _ : Fin 1 ↦ (α : LaurentSeries F)) j = h} : Set _)
      =ᵐ[LaurentSeries.haarFracIdeal F]
    {α | (LaurentSeries.cfPartialQuot (α : LaurentSeries F) j).natDegree = h} := by
  filter_upwards [ae_eq_plateauLen_one_natDegree (F := F) hj] with α hα
  exact eq_iff_iff.mp (congrArg (· = h) hα)
/-- `ℝ≥0∞`-valued Haar probability that the $j$-th single-series plateau length $H_j$ equals $h$
($j \ge 1$, $h \ge 1$). -/
theorem haarFracIdeal_plateauLen_one_eq {j h : ℕ} (hj : 1 ≤ j) (hh : 1 ≤ h) :
    LaurentSeries.haarFracIdeal F {α | plateauLen (fun _ : Fin 1 ↦ (α : LaurentSeries F)) j = h} =
      ((Fintype.card F - 1 : ℕ) : ℝ≥0∞) * ((Fintype.card F : ℝ≥0∞) ^ h)⁻¹ := by
  rw [measure_congr (set_plateauLen_one_ae_eq hj)]
  exact LaurentSeries.haarFracIdeal_natDegree_cfPartialQuot_eq hj hh
/-- Real-valued geometric law $\mathbb{P}(H_j = h) = (q - 1) q^{-h}$ ($j \ge 1$, $h \ge 1$) for
the $j$-th single-series inter-renewal plateau length under `haarFracIdeal F`. -/
theorem haarFracIdeal_real_plateauLen_one_eq {j h : ℕ} (hj : 1 ≤ j) (hh : 1 ≤ h) :
    (LaurentSeries.haarFracIdeal F).real
        {α | plateauLen (fun _ : Fin 1 ↦ (α : LaurentSeries F)) j = h} =
      ((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) ^ (-(h : ℤ)) := by
  rw [Measure.real_def, measure_congr (set_plateauLen_one_ae_eq hj), ← Measure.real_def]
  exact LaurentSeries.haarFracIdeal_real_natDegree_cfPartialQuot_eq hj hh
/-- Equivalent geometric form $\mathbb{P}(H_j = h) = (1 - q^{-1}) q^{-(h - 1)}$ ($j \ge 1$,
$h \ge 1$) for the $j$-th single-series plateau length. -/
theorem haarFracIdeal_real_plateauLen_one_eq' {j h : ℕ} (hj : 1 ≤ j) (hh : 1 ≤ h) :
    (LaurentSeries.haarFracIdeal F).real
        {α | plateauLen (fun _ : Fin 1 ↦ (α : LaurentSeries F)) j = h} =
      (1 - (Fintype.card F : ℝ)⁻¹) * (Fintype.card F : ℝ) ^ (-((h : ℤ) - 1)) := by
  rw [haarFracIdeal_real_plateauLen_one_eq hj hh]
  exact natDegree_geom_law_eq (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) h
/-- Mutual independence of the single-series inter-renewal plateau lengths $(H_{k+1})_{k \ge 0}$
under `haarFracIdeal F`. -/
theorem iIndepFun_plateauLen_one :
    iIndepFun (fun (k : ℕ) (α : LaurentSeries.FracIdeal F) ↦
        plateauLen (fun _ : Fin 1 ↦ (α : LaurentSeries F)) (k + 1))
      (LaurentSeries.haarFracIdeal F) :=
  (LaurentSeries.iIndepFun_natDegree_cfPartialQuot (F := F)).congr fun k ↦
    (ae_eq_plateauLen_one_natDegree (Nat.succ_pos k)).symm
/-- Identical distribution of the single-series inter-renewal plateau lengths $H_{j+1}$ and
$H_{k+1}$ under `haarFracIdeal F`. -/
theorem identDistrib_plateauLen_one (j k : ℕ) :
    IdentDistrib
      (fun α : LaurentSeries.FracIdeal F ↦
        plateauLen (fun _ : Fin 1 ↦ (α : LaurentSeries F)) (j + 1))
      (fun α : LaurentSeries.FracIdeal F ↦
        plateauLen (fun _ : Fin 1 ↦ (α : LaurentSeries F)) (k + 1))
      (LaurentSeries.haarFracIdeal F) (LaurentSeries.haarFracIdeal F) := by
  have hj := IdentDistrib.of_ae_eq
    (LaurentSeries.identDistrib_natDegree_cfPartialQuot (F := F) j j).aemeasurable_fst
    (ae_eq_plateauLen_one_natDegree (F := F) (Nat.succ_pos j)).symm
  have hk := IdentDistrib.of_ae_eq
    (LaurentSeries.identDistrib_natDegree_cfPartialQuot (F := F) k k).aemeasurable_fst
    (ae_eq_plateauLen_one_natDegree (F := F) (Nat.succ_pos k)).symm
  exact hj.symm.trans ((LaurentSeries.identDistrib_natDegree_cfPartialQuot j k).trans hk)
private theorem tendsto_one_add_shift_div {u : ℕ → ℝ} {L : ℝ}
    (hu : Tendsto (fun j : ℕ ↦ u j / (j : ℝ)) atTop (nhds L)) :
    Tendsto (fun j : ℕ ↦ (1 + u (j - 1)) / (j : ℝ)) atTop (nhds L) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h1 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hratio : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((m : ℝ) + 1)) atTop (nhds 1) := by
    have hrew : (fun m : ℕ ↦ (m : ℝ) / ((m : ℝ) + 1)) = fun m : ℕ ↦ 1 - 1 / ((m : ℝ) + 1) := by
      funext m; have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      field_simp [hpos.ne']; ring
    rw [hrew]; have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub h1; rwa [sub_zero] at hsub
  have hcomb : Tendsto
      (fun m : ℕ ↦ 1 / ((m : ℝ) + 1) + (u m / (m : ℝ)) * ((m : ℝ) / ((m : ℝ) + 1)))
      atTop (nhds L) := by
    have h := h1.add (hu.mul hratio); rwa [mul_one, zero_add] at h
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; field_simp [hm0, hm1]
/-- Khinchin partial-quotient degree strong law and one-series attained-length spacing law on
$\mathfrak{p}$: for `haarFracIdeal F`-almost every $\alpha$, both
$j^{-1} \sum_{k=1}^j \deg A_k(\alpha)$ and $d_j^{(1)}(\alpha) / j$ converge to $q / (q - 1)$. -/
theorem ae_tendsto_attainedLen_one_div :
    ∀ᵐ (α : LaurentSeries.FracIdeal F) ∂(LaurentSeries.haarFracIdeal F),
      Tendsto (fun j : ℕ ↦ (∑ k ∈ Finset.Icc 1 j,
          ((LaurentSeries.cfPartialQuot (α : LaurentSeries F) k).natDegree : ℝ)) / (j : ℝ))
        atTop (nhds ((Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1))) ∧
      Tendsto (fun j : ℕ ↦
          (attainedLen (fun _ : Fin 1 ↦ (α : LaurentSeries F)) j : ℝ) / (j : ℝ))
        atTop (nhds ((Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1))) := by
  filter_upwards [ae_one_series_dictionary (F := F),
    LaurentSeries.ae_tendsto_sum_natDegree_cfPartialQuot_div (F := F)] with α hdict hslln
  refine ⟨hslln, (tendsto_one_add_shift_div hslln).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with j hj
  rw [(hdict.2.2.2.2.1.2 j hj).2]; push_cast; rfl
/-- Almost-sure asymptotic spacing $d_j^{(1)} / j \to q / (q - 1)$ for single-series attained
minimal denominator lengths under `haarFracIdeal F`. -/
theorem ae_tendsto_attainedLen_one_div_atTop :
    ∀ᵐ (α : LaurentSeries.FracIdeal F) ∂(LaurentSeries.haarFracIdeal F),
      Tendsto (fun j : ℕ ↦
          (attainedLen (fun _ : Fin 1 ↦ (α : LaurentSeries F)) j : ℝ) / (j : ℝ))
        atTop (nhds ((Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1))) := by
  filter_upwards [ae_tendsto_attainedLen_one_div (F := F)] with α hα; exact hα.2
/-- Almost-sure inverse-spacing density $j / d_j^{(1)} \to 1 - q^{-1}$ for single-series
attained minimal denominator lengths under `haarFracIdeal F`. -/
theorem ae_tendsto_div_attainedLen_one :
    ∀ᵐ (α : LaurentSeries.FracIdeal F) ∂(LaurentSeries.haarFracIdeal F),
      Tendsto (fun j : ℕ ↦
          (j : ℝ) / (attainedLen (fun _ : Fin 1 ↦ (α : LaurentSeries F)) j : ℝ))
        atTop (nhds (1 - (Fintype.card F : ℝ)⁻¹)) := by
  have hq1 : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 : (Fintype.card F : ℝ) ≠ 0 := by linarith
  have hq_sub : (Fintype.card F : ℝ) - 1 ≠ 0 := by linarith
  have hlim_ne : (Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1) ≠ 0 := div_ne_zero hq0 hq_sub
  have hinv_eq : ((Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1))⁻¹ =
      1 - (Fintype.card F : ℝ)⁻¹ := by field_simp [hq0, hq_sub]
  filter_upwards [ae_tendsto_attainedLen_one_div_atTop (F := F)] with α hα
  have hinv := hα.inv₀ hlim_ne; rw [hinv_eq] at hinv; simpa only [inv_div] using hinv

end ProbabilisticOneSeries

end Papers.arxiv_2608_06299
