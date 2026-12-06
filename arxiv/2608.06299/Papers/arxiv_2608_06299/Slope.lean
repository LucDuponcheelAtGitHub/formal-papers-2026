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

public import PaperLib.RingTheory.LaurentSeries.ContinuedFractionMetric
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2608_06299.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Fixed-Denominator Cancellation, Slack Tail Bounds, and Best-Depth Slope

This module formalizes the probabilistic fixed-denominator cancellation law, almost-sure
finiteness of common cancellation depths, expected Hankel-kernel counts, the dimension-slack tail
estimate, and the best-depth asymptotic slope for Haar-random Laurent-series tuples over a finite
field, adapted from Sanghoon Kwon, *Exact Renewal Laws for Minimal Common-Denominator Profiles in
Simultaneous Laurent-Series Approximation* (`arXiv:2608.06299v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Product Haar uniqueness**: `isProbabilityMeasure_pi_haarFracIdeal`,
  `isAddHaarMeasure_pi_haarFracIdeal`, `eq_pi_haarFracIdeal_of_isAddHaarMeasure`.
- **Fixed-denominator cancellation**: `fixed_denom_cancellation_single`,
  `fixed_denom_cancellation`, `fixed_denom_cancellation_real`.
- **Almost-sure finiteness**: `pi_haarFracIdeal_commonCancelDepth_eq_top`,
  `ae_forall_commonCancelDepth_ne_top`, `ae_forall_bestDepth_ne_top`.
- **Kernel expectation and slack tail**: `integral_card_hankelKernel_sub_one`,
  `measureReal_bestDepth_ge_le`, `measureReal_hankelKernel_ne_bot_le`,
  `measureReal_dimSlack_ge_lt`, `measureReal_dimSlack_ge_le`.
- **Best-depth asymptotic slope and profile infinitude**: `ae_tendsto_bestDepth_div`,
  `ae_tendsto_toNat_bestDepth_atTop`, `ae_infinite_range_minDenomLen`.

## Source correspondence (`arXiv:2608.06299v1`)

- Section 3.4 (`\label{prop:fixedQ}`, `\label{prop:slope}`): fixed-denominator cancellation law
  (`fixed_denom_cancellation`, `fixed_denom_cancellation_real`), expected nonzero kernel count
  (`integral_card_hankelKernel_sub_one`), Markov tail bound (`measureReal_bestDepth_ge_le`), and
  best-depth slope (`ae_tendsto_bestDepth_div`).
- Section 4 (`\label{eq:slack-tail}`): projective union bound (`measureReal_hankelKernel_ne_bot_le`)
  and dimension-slack tail estimate (`measureReal_dimSlack_ge_lt`, `measureReal_dimSlack_ge_le`).
- Section 5 (`\label{sec:density}`): almost-sure finiteness of $m_r(Q)$ and $M_D^{(r)}$
  (`pi_haarFracIdeal_commonCancelDepth_eq_top`, `ae_forall_commonCancelDepth_ne_top`,
  `ae_forall_bestDepth_ne_top`) and almost-sure infinitude of attained minimal denominator lengths
  (`ae_tendsto_toNat_bestDepth_atTop`, `ae_infinite_range_minDenomLen`).
-/

public section

open scoped ENNReal Polynomial
open Filter MeasureTheory

namespace Papers.arxiv_2608_06299

section ProductHaar

variable {F : Type*} [Field F] [Fintype F]

/-- The product measure of `LaurentSeries.haarFracIdeal F` on `Fin r → LaurentSeries.FracIdeal F`
is a probability measure. -/
theorem isProbabilityMeasure_pi_haarFracIdeal (r : ℕ) :
    IsProbabilityMeasure
      (Measure.pi fun _ : Fin r ↦ LaurentSeries.haarFracIdeal F) :=
  inferInstance

/-- The product measure of `LaurentSeries.haarFracIdeal F` on `Fin r → LaurentSeries.FracIdeal F`
is a left-invariant additive Haar measure. -/
theorem isAddHaarMeasure_pi_haarFracIdeal (r : ℕ) :
    (Measure.pi fun _ : Fin r ↦ LaurentSeries.haarFracIdeal F).IsAddHaarMeasure :=
  inferInstance

/-- Uniqueness of the normalized additive Haar probability measure on $\mathfrak{p}^r$. -/
theorem eq_pi_haarFracIdeal_of_isAddHaarMeasure {r : ℕ}
    (ν : Measure (Fin r → LaurentSeries.FracIdeal F))
    [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν] :
    ν = Measure.pi fun _ : Fin r ↦ LaurentSeries.haarFracIdeal F :=
  Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure ν _

end ProductHaar

section FixedDenominatorCancellation

section AlgebraicTriangle

variable {F : Type*} [Field F]

private noncomputable def solveCancelSeq (Q : Polynomial F) (u : Fin Q.natDegree → F) : ℕ → F
  | m =>
    if hm : m < Q.natDegree then u ⟨m, hm⟩
    else
      -(Q.leadingCoeff)⁻¹ *
        ∑ k : Fin Q.natDegree,
          have : m - Q.natDegree + k.1 < m := by omega
          Q.coeff k.1 * solveCancelSeq Q u (m - Q.natDegree + k.1)
termination_by m => m

private theorem solveCancelSeq_lt (Q : Polynomial F) (u : Fin Q.natDegree → F) {m : ℕ}
    (hm : m < Q.natDegree) :
    solveCancelSeq Q u m = u ⟨m, hm⟩ := by
  rw [solveCancelSeq]
  split_ifs
  rfl

private theorem solveCancelSeq_ge (Q : Polynomial F) (u : Fin Q.natDegree → F) {m : ℕ}
    (hm : Q.natDegree ≤ m) :
    solveCancelSeq Q u m =
      -(Q.leadingCoeff)⁻¹ *
        ∑ k : Fin Q.natDegree, Q.coeff k.1 * solveCancelSeq Q u (m - Q.natDegree + k.1) := by
  have hnot : ¬ m < Q.natDegree := not_lt.mpr hm
  conv_lhs => rw [solveCancelSeq]
  split_ifs
  rfl

private theorem sum_solveCancelSeq_eq_zero {Q : Polynomial F} (hQ : Q ≠ 0)
    (u : Fin Q.natDegree → F) (j : ℕ) :
    ∑ k : Fin (Q.natDegree + 1), Q.coeff k.1 * solveCancelSeq Q u (j + k.1) = 0 := by
  have hlc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  rw [solveCancelSeq_ge Q u (Nat.le_add_left Q.natDegree j)]
  have hsub : j + Q.natDegree - Q.natDegree = j := Nat.add_sub_cancel j Q.natDegree
  simp_rw [hsub]
  rw [← Polynomial.leadingCoeff, neg_mul, mul_neg, mul_inv_cancel_left₀ hlc, add_neg_cancel]

private theorem eq_solveCancelSeq_of_cancel {Q : Polynomial F} (hQ : Q ≠ 0) {n : ℕ}
    {w : Fin (Q.natDegree + n) → F}
    (hw : ∀ j : Fin n,
      ∑ k : Fin (Q.natDegree + 1), Q.coeff k.1 * w ⟨j.1 + k.1, by omega⟩ = 0) :
    ∀ (m : ℕ) (hm : m < Q.natDegree + n),
      w ⟨m, hm⟩ = solveCancelSeq Q (fun i ↦ w ⟨i.1, by omega⟩) m := by
  have hlc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    by_cases hlt : m < Q.natDegree
    · rw [solveCancelSeq_lt Q _ hlt]
    · have hge : Q.natDegree ≤ m := not_lt.mp hlt
      rw [solveCancelSeq_ge Q _ hge]
      let j : Fin n := ⟨m - Q.natDegree, by omega⟩
      have hrow := hw j
      rw [Fin.sum_univ_castSucc] at hrow
      simp only [Fin.val_castSucc, Fin.val_last] at hrow
      have hlast : (⟨j.1 + Q.natDegree, by omega⟩ : Fin (Q.natDegree + n)) = ⟨m, hm⟩ := by
        ext; dsimp [j]; omega
      rw [hlast, ← Polynomial.leadingCoeff] at hrow
      have hsum_eq :
          (∑ k : Fin Q.natDegree, Q.coeff k.1 * w ⟨j.1 + k.1, by omega⟩) =
            ∑ k : Fin Q.natDegree,
              Q.coeff k.1 *
                solveCancelSeq Q (fun i ↦ w ⟨i.1, by omega⟩) (m - Q.natDegree + k.1) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ih (m - Q.natDegree + k.1) (by omega) (by omega)]
      rw [← hsum_eq]
      have hmul : Q.leadingCoeff * w ⟨m, hm⟩ =
          -(∑ k : Fin Q.natDegree, Q.coeff k.1 * w ⟨j.1 + k.1, by omega⟩) :=
        eq_neg_of_add_eq_zero_right hrow
      calc
        w ⟨m, hm⟩ = Q.leadingCoeff⁻¹ * (Q.leadingCoeff * w ⟨m, hm⟩) := by
          rw [inv_mul_cancel_left₀ hlc]
        _ = -Q.leadingCoeff⁻¹ *
              ∑ k : Fin Q.natDegree, Q.coeff k.1 * w ⟨j.1 + k.1, by omega⟩ := by
          rw [hmul, mul_neg, neg_mul]

private def isCancelWord (Q : Polynomial F) (n : ℕ) (w : Fin (Q.natDegree + n) → F) : Prop :=
  ∀ j : Fin n, ∑ k : Fin (Q.natDegree + 1), Q.coeff k.1 * w ⟨j.1 + k.1, by omega⟩ = 0

private theorem coe_le_cancelLen_polyAtInf_mul_iff {Q : Polynomial F} (hQ : Q ≠ 0) (n : ℕ)
    (x : LaurentSeries.FracIdeal F) :
    ((n : ℕ) : ℕ∞) ≤ cancelLen (LaurentSeries.polyAtInf Q * (x : LaurentSeries F)) ↔
      isCancelWord Q n (fun m : Fin (Q.natDegree + n) ↦ x.coeffNat m.1) := by
  have hdeg : Q ∈ Polynomial.degreeLT F (Q.natDegree + 1) := by
    rw [mem_degreeLT_iff_denomLen_le hQ, denomLen_apply]
  rw [coe_le_cancelLen_iff, isCancelWord]
  constructor
  · intro h j
    have hj := h (j.1 + 1) (by omega) (by omega)
    rw [negCoeff_polyAtInf_mul hdeg (x : LaurentSeries F) (j.1 + 1)] at hj
    convert hj using 2 with k
    rw [LaurentSeries.FracIdeal.coeffNat_def]
    congr 2
    dsimp
    omega
  · intro h a ha1 han
    rw [negCoeff_polyAtInf_mul hdeg (x : LaurentSeries F) a]
    have hj := h ⟨a - 1, by omega⟩
    convert hj using 2 with k
    rw [LaurentSeries.FracIdeal.coeffNat_def]
    congr 2
    dsimp
    omega

private theorem measurableSet_cylinder (N : ℕ) (w : Fin N → F) :
    MeasurableSet {x : LaurentSeries.FracIdeal F | ∀ m : Fin N, x.coeffNat m.1 = w m} := by
  have heq : {x : LaurentSeries.FracIdeal F | ∀ m : Fin N, x.coeffNat m.1 = w m} =
      ⋂ m : Fin N, {x : LaurentSeries.FracIdeal F | x.coeffNat m.1 = w m} := by
    ext x; simp
  rw [heq]
  exact MeasurableSet.iInter fun m ↦ LaurentSeries.FracIdeal.measurableSet_coeffNat_eq m.1 (w m)

end AlgebraicTriangle

variable {F : Type*} [Field F] {r : ℕ}

/-- Single-coordinate fixed-denominator cancellation law: for any nonzero polynomial $Q \in F[t]$
and $n \ge 0$, the Haar probability that $Q x$ cancels to depth at least $n$ equals $q^{-n}$. -/
theorem fixed_denom_cancellation_single [Fintype F] {Q : Polynomial F} (hQ : Q ≠ 0) (n : ℕ) :
    LaurentSeries.haarFracIdeal F
      {x : LaurentSeries.FracIdeal F |
        ((n : ℕ) : ℕ∞) ≤ cancelLen (LaurentSeries.polyAtInf Q * (x : LaurentSeries F))} =
      ((Fintype.card F : ℝ≥0∞) ^ n)⁻¹ := by
  classical
  set ℓ := Q.natDegree
  let S : Finset (Fin (ℓ + n) → F) := Finset.univ.filter (isCancelWord Q n)
  let cyl : (Fin (ℓ + n) → F) → Set (LaurentSeries.FracIdeal F) :=
    fun w ↦ {x : LaurentSeries.FracIdeal F | ∀ m : Fin (ℓ + n), x.coeffNat m.1 = w m}
  have hpart :
      {x : LaurentSeries.FracIdeal F |
        ((n : ℕ) : ℕ∞) ≤ cancelLen (LaurentSeries.polyAtInf Q * (x : LaurentSeries F))} =
        ⋃ w ∈ S, cyl w := by
    ext x
    simp only [Set.mem_ofPred, coe_le_cancelLen_polyAtInf_mul_iff hQ n x, Set.mem_iUnion,
      Finset.mem_filter, Finset.mem_univ, true_and, S, cyl]
    exact ⟨fun hx ↦ ⟨fun m ↦ x.coeffNat m.1, hx, fun _ ↦ rfl⟩,
      fun ⟨w, hw, hxw⟩ ↦ funext hxw ▸ hw⟩
  have hdisj : (S : Set (Fin (ℓ + n) → F)).PairwiseDisjoint cyl := by
    intro w₁ _ w₂ _ hne
    change Disjoint (cyl w₁) (cyl w₂)
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact hne (funext fun m ↦ (hx₁ m).symm.trans (hx₂ m))
  have hcard : S.card = Fintype.card F ^ ℓ := by
    have hbij : S.card = (Finset.univ : Finset (Fin ℓ → F)).card := by
      refine Finset.card_bij (fun w _ i ↦ w ⟨i.1, by omega⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro w₁ hw₁ w₂ hw₂ heq
        have hw₁' : isCancelWord Q n w₁ := (Finset.mem_filter.mp hw₁).2
        have hw₂' : isCancelWord Q n w₂ := (Finset.mem_filter.mp hw₂).2
        ext ⟨m, hm⟩
        rw [eq_solveCancelSeq_of_cancel hQ hw₁' m hm,
          eq_solveCancelSeq_of_cancel hQ hw₂' m hm, heq]
      · intro u _
        refine ⟨fun m ↦ solveCancelSeq Q u m.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · exact fun j ↦ sum_solveCancelSeq_eq_zero hQ u j.1
        · exact funext fun i ↦ solveCancelSeq_lt Q u i.2
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  rw [hpart, measure_biUnion_finset hdisj (fun w _ ↦ measurableSet_cylinder (ℓ + n) w)]
  simp_rw [cyl, LaurentSeries.haarFracIdeal_cylinder]
  rw [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_pow]
  have hq0 : ((Fintype.card F : ℝ≥0∞) ^ ℓ) ≠ 0 :=
    pow_ne_zero ℓ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  have hqtop : ((Fintype.card F : ℝ≥0∞) ^ ℓ) ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  rw [pow_add, ENNReal.mul_inv (Or.inl hq0) (Or.inl hqtop), ← mul_assoc,
    ENNReal.mul_inv_cancel hq0 hqtop, one_mul]

private theorem measurableSet_coe_le_cancelLen_single [Finite F] (Q : Polynomial F) (n : ℕ) :
    MeasurableSet
      {x : LaurentSeries.FracIdeal F |
        ((n : ℕ) : ℕ∞) ≤ cancelLen (LaurentSeries.polyAtInf Q * (x : LaurentSeries F))} := by
  classical
  let _ := Fintype.ofFinite F
  by_cases hQ : Q = 0
  · subst hQ
    have huniv :
        {x : LaurentSeries.FracIdeal F |
          ((n : ℕ) : ℕ∞) ≤ cancelLen (LaurentSeries.polyAtInf 0 * (x : LaurentSeries F))} =
          Set.univ := by ext x; simp
    rw [huniv]
    exact MeasurableSet.univ
  · let S : Finset (Fin (Q.natDegree + n) → F) := Finset.univ.filter (isCancelWord Q n)
    have hpart :
        {x : LaurentSeries.FracIdeal F |
          ((n : ℕ) : ℕ∞) ≤ cancelLen (LaurentSeries.polyAtInf Q * (x : LaurentSeries F))} =
          ⋃ w ∈ S, {x : LaurentSeries.FracIdeal F |
            ∀ m : Fin (Q.natDegree + n), x.coeffNat m.1 = w m} := by
      ext x
      simp only [Set.mem_ofPred, coe_le_cancelLen_polyAtInf_mul_iff hQ n x, Set.mem_iUnion,
        Finset.mem_filter, Finset.mem_univ, true_and, S]
      exact ⟨fun hx ↦ ⟨fun m ↦ x.coeffNat m.1, hx, fun _ ↦ rfl⟩,
        fun ⟨w, hw, hxw⟩ ↦ funext hxw ▸ hw⟩
    rw [hpart]
    exact Finset.measurableSet_biUnion S fun w _ ↦ measurableSet_cylinder _ w

private theorem measurableSet_coe_le_commonCancelDepth [Finite F] (Q : Polynomial F) (n : ℕ) :
    MeasurableSet
      {α : Fin r → LaurentSeries.FracIdeal F |
        ((n : ℕ) : ℕ∞) ≤ commonCancelDepth (fun i ↦ (α i : LaurentSeries F)) Q} := by
  have hpi :
      {α : Fin r → LaurentSeries.FracIdeal F |
        ((n : ℕ) : ℕ∞) ≤ commonCancelDepth (fun i ↦ (α i : LaurentSeries F)) Q} =
        Set.univ.pi fun _ : Fin r ↦
          {x : LaurentSeries.FracIdeal F |
            ((n : ℕ) : ℕ∞) ≤ cancelLen (LaurentSeries.polyAtInf Q * (x : LaurentSeries F))} := by
    ext α; simp [coe_le_commonCancelDepth_iff]
  rw [hpi]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_coe_le_cancelLen_single Q n

/-- Fixed-denominator common cancellation law: for any nonzero polynomial $Q \in F[t]$ and
$n \ge 0$, a Haar-random tuple $\alpha \in \mathfrak{p}^r$ satisfies
$\mathbb{P}(m_r(Q) \ge n) = q^{-rn}$. -/
theorem fixed_denom_cancellation [Fintype F] {Q : Polynomial F} (hQ : Q ≠ 0) (n : ℕ) :
    (Measure.pi fun _ : Fin r ↦ LaurentSeries.haarFracIdeal F)
      {α : Fin r → LaurentSeries.FracIdeal F |
        ((n : ℕ) : ℕ∞) ≤ commonCancelDepth (fun i ↦ (α i : LaurentSeries F)) Q} =
      ((Fintype.card F : ℝ≥0∞) ^ (r * n))⁻¹ := by
  have hpi :
      {α : Fin r → LaurentSeries.FracIdeal F |
        ((n : ℕ) : ℕ∞) ≤ commonCancelDepth (fun i ↦ (α i : LaurentSeries F)) Q} =
        Set.univ.pi fun _ : Fin r ↦
          {x : LaurentSeries.FracIdeal F |
            ((n : ℕ) : ℕ∞) ≤ cancelLen (LaurentSeries.polyAtInf Q * (x : LaurentSeries F))} := by
    ext α; simp [coe_le_commonCancelDepth_iff]
  rw [hpi, Measure.pi_pi]
  simp_rw [fixed_denom_cancellation_single hQ n]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.inv_pow, ← pow_mul,
    mul_comm]

/-- Real-valued fixed-denominator common cancellation law $\mathbb{P}(m_r(Q) \ge n) = q^{-rn}$. -/
theorem fixed_denom_cancellation_real [Fintype F] {Q : Polynomial F} (hQ : Q ≠ 0) (n : ℕ) :
    (Measure.pi fun _ : Fin r ↦ LaurentSeries.haarFracIdeal F).real
      {α : Fin r → LaurentSeries.FracIdeal F |
        ((n : ℕ) : ℕ∞) ≤ commonCancelDepth (fun i ↦ (α i : LaurentSeries F)) Q} =
      (Fintype.card F : ℝ) ^ (-((r * n : ℕ) : ℤ)) := by
  rw [measureReal_def, fixed_denom_cancellation hQ n, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, zpow_neg, zpow_natCast]

end FixedDenominatorCancellation

section AlmostSureFiniteness

variable {F : Type*} [Field F] [Fintype F] {r : ℕ}

/-- For $r \ge 1$ and any nonzero polynomial $Q \in F[t]$, the event $\{m_r(Q) = \infty\}$ has
product Haar measure zero. -/
theorem pi_haarFracIdeal_commonCancelDepth_eq_top (hr : 1 ≤ r) {Q : Polynomial F} (hQ : Q ≠ 0) :
    (Measure.pi fun _ : Fin r ↦ LaurentSeries.haarFracIdeal F)
      {α : Fin r → LaurentSeries.FracIdeal F |
        commonCancelDepth (fun i ↦ (α i : LaurentSeries F)) Q = ⊤} = 0 := by
  set μ := Measure.pi fun _ : Fin r ↦ LaurentSeries.haarFracIdeal F
  set E := {α : Fin r → LaurentSeries.FracIdeal F |
    commonCancelDepth (fun i ↦ (α i : LaurentSeries F)) Q = ⊤}
  have hle_real : ∀ n : ℕ, μ.real E ≤ (((Fintype.card F : ℝ) ^ r)⁻¹) ^ n := by
    intro n
    have hsub : E ⊆ {α : Fin r → LaurentSeries.FracIdeal F |
        ((n : ℕ) : ℕ∞) ≤ commonCancelDepth (fun i ↦ (α i : LaurentSeries F)) Q} := by
      intro α hα
      change ((n : ℕ) : ℕ∞) ≤ commonCancelDepth (fun i ↦ (α i : LaurentSeries F)) Q
      have htop : commonCancelDepth (fun i ↦ (α i : LaurentSeries F)) Q = ⊤ := hα
      rw [htop]
      exact le_top
    have hmono : μ.real E ≤ μ.real {α : Fin r → LaurentSeries.FracIdeal F |
        ((n : ℕ) : ℕ∞) ≤ commonCancelDepth (fun i ↦ (α i : LaurentSeries F)) Q} :=
      measureReal_mono hsub (measure_ne_top μ _)
    rw [fixed_denom_cancellation_real hQ n, zpow_neg, zpow_natCast, pow_mul, ← inv_pow] at hmono
    exact hmono
  have hq_nat : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq_gt : 1 < (Fintype.card F : ℝ) := by
    have : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq_nat
    linarith
  have hqr_gt : 1 < (Fintype.card F : ℝ) ^ r := one_lt_pow₀ hq_gt (by omega)
  have hinv_nonneg : 0 ≤ ((Fintype.card F : ℝ) ^ r)⁻¹ := by positivity
  have hinv_lt : ((Fintype.card F : ℝ) ^ r)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hqr_gt
  have htend : Tendsto (fun n : ℕ ↦ (((Fintype.card F : ℝ) ^ r)⁻¹) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nonneg hinv_lt
  have hreal_le : μ.real E ≤ 0 :=
    ge_of_tendsto htend (Eventually.of_forall hle_real)
  have hreal_zero : μ.real E = 0 := le_antisymm hreal_le measureReal_nonneg
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal_zero
  exact hreal_zero.resolve_right (measure_ne_top μ E)

/-- Almost surely under the product Haar measure ($r \ge 1$), every nonzero polynomial $Q \in F[t]$
has finite common cancellation depth $m_r(Q) < \infty$. -/
theorem ae_forall_commonCancelDepth_ne_top (hr : 1 ≤ r) :
    ∀ᵐ α ∂(Measure.pi fun _ : Fin r ↦ LaurentSeries.haarFracIdeal F),
      ∀ Q : Polynomial F, Q ≠ 0 →
        commonCancelDepth (fun i ↦ (α i : LaurentSeries F)) Q ≠ ⊤ := by
  have _ : ∀ D : ℕ, Fintype ↥(Polynomial.degreeLT F D) := fun D ↦
    Fintype.ofEquiv (Fin D → F) (Polynomial.degreeLTEquiv F D).symm.toEquiv
  have hae_deg :
      ∀ᵐ α ∂(Measure.pi fun _ : Fin r ↦ LaurentSeries.haarFracIdeal F),
        ∀ D : ℕ, ∀ p : ↥(Polynomial.degreeLT F D), p.1 ≠ 0 →
          commonCancelDepth (fun i ↦ (α i : LaurentSeries F)) p.1 ≠ ⊤ := by
    rw [ae_all_iff]
    intro D
    rw [ae_all_iff]
    intro p
    by_cases hp : p.1 = 0
    · exact Eventually.of_forall fun _ hne ↦ (hne hp).elim
    · rw [ae_iff]
      have hsub :
          {α : Fin r → LaurentSeries.FracIdeal F |
            ¬ (p.1 ≠ 0 → commonCancelDepth (fun i ↦ (α i : LaurentSeries F)) p.1 ≠ ⊤)} =
            {α : Fin r → LaurentSeries.FracIdeal F |
              commonCancelDepth (fun i ↦ (α i : LaurentSeries F)) p.1 = ⊤} := by
        ext α; simp [hp]
      rw [hsub]
      exact pi_haarFracIdeal_commonCancelDepth_eq_top hr hp
  filter_upwards [hae_deg] with α hα Q hQ
  exact hα (denomLen Q) ⟨Q, (mem_degreeLT_iff_denomLen_le hQ).mpr le_rfl⟩ hQ

/-- Almost surely under the product Haar measure ($r \ge 1$), the best common cancellation depth
$M_D^{(r)}$ is finite for every $D \ge 0$. -/
theorem ae_forall_bestDepth_ne_top (hr : 1 ≤ r) :
    ∀ᵐ α ∂(Measure.pi fun _ : Fin r ↦ LaurentSeries.haarFracIdeal F),
      ∀ D : ℕ, bestDepth (fun i ↦ (α i : LaurentSeries F)) D ≠ ⊤ := by
  classical
  have _ : ∀ D : ℕ, Fintype ↥(Polynomial.degreeLT F D) := fun D ↦
    Fintype.ofEquiv (Fin D → F) (Polynomial.degreeLTEquiv F D).symm.toEquiv
  filter_upwards [ae_forall_commonCancelDepth_ne_top hr] with α hα D
  set α' : Fin r → LaurentSeries F := fun i ↦ (α i : LaurentSeries F)
  set f : ↥(Polynomial.degreeLT F D) → ℕ :=
    fun p ↦ if p.1 = 0 then 0 else (commonCancelDepth α' p.1).toNat
  set B : ℕ := Finset.univ.sup f
  have hle : bestDepth α' D ≤ (B : ℕ∞) := by
    rw [bestDepth_def]
    refine iSup_le fun Q ↦ iSup_le fun hQ ↦ iSup_le fun hQ0 ↦ ?_
    have hfin : commonCancelDepth α' Q ≠ ⊤ := hα Q hQ0
    rw [← ENat.natCast_toNat hfin, Nat.cast_le]
    have hsup : f ⟨Q, hQ⟩ ≤ B :=
      Finset.le_sup (Finset.mem_univ (⟨Q, hQ⟩ : ↥(Polynomial.degreeLT F D)))
    have hfeq : f ⟨Q, hQ⟩ = (commonCancelDepth α' Q).toNat :=
      ite_eq_right_iff.mpr fun h0 ↦ (hQ0 h0).elim
    rwa [hfeq] at hsup
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top B) hle

end AlmostSureFiniteness

section KernelCountAndSlackTail

section FiniteSumIntegral

private theorem integrable_finset_sum' {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ Finset.cons a t ha, f i x) =
        fun x ↦ f a x + ∑ i ∈ t, f i x := funext fun _ ↦ Finset.sum_cons ha
    rw [hfun]
    exact (hf a (Finset.mem_cons_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private theorem integral_finset_sum' {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    have hrest : Integrable (fun x ↦ ∑ i ∈ t, f i x) μ :=
      integrable_finset_sum' t fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have hfun : (fun x ↦ ∑ i ∈ Finset.cons a t ha, f i x) =
        fun x ↦ f a x + ∑ i ∈ t, f i x := funext fun _ ↦ Finset.sum_cons ha
    rw [hfun, Finset.sum_cons, integral_add (hf a (Finset.mem_cons_self a t)) hrest,
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

end FiniteSumIntegral

private theorem monic_inv_leadingCoeff_smul {F : Type*} [Field F] {P : Polynomial F}
    (hP : P ≠ 0) : (P.leadingCoeff⁻¹ • P).Monic := by
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  rw [Polynomial.Monic.def, Polynomial.smul_eq_C_mul, Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_C, inv_mul_cancel₀ hlc]

variable {F : Type*} [Field F] [Fintype F] {r : ℕ}

private noncomputable def nonzeroDegreeLT (D : ℕ) : Finset (Polynomial F) := by
  classical
  exact ((Finset.univ : Finset (Fin D → F)).erase 0).map
    ⟨fun v ↦ ((Polynomial.degreeLTEquiv F D).symm v : Polynomial F),
      fun _ _ h ↦ (Polynomial.degreeLTEquiv F D).symm.injective (Subtype.ext h)⟩

private theorem mem_nonzeroDegreeLT_iff {D : ℕ} {Q : Polynomial F} :
    Q ∈ nonzeroDegreeLT (F := F) D ↔ Q ∈ Polynomial.degreeLT F D ∧ Q ≠ 0 := by
  classical
  simp only [nonzeroDegreeLT, Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨v, hv0, hQeq⟩
    have hval : ((Polynomial.degreeLTEquiv F D).symm v : Polynomial F) = Q := hQeq
    refine ⟨hval ▸ Subtype.prop _, fun h0 ↦ hv0 ?_⟩
    apply (Polynomial.degreeLTEquiv F D).symm.injective
    apply Subtype.ext
    simp [hval, h0]
  · rintro ⟨hQ, hQ0⟩
    refine ⟨Polynomial.degreeLTEquiv F D ⟨Q, hQ⟩, fun hv0 ↦ hQ0 ?_, ?_⟩
    · exact congrArg (fun p : ↥(Polynomial.degreeLT F D) ↦ p.1)
        ((Polynomial.degreeLTEquiv F D).injective (hv0.trans (map_zero _).symm))
    · exact congrArg Subtype.val ((Polynomial.degreeLTEquiv F D).symm_apply_apply ⟨Q, hQ⟩)

private theorem card_nonzeroDegreeLT (D : ℕ) :
    (nonzeroDegreeLT (F := F) D).card = Fintype.card F ^ D - 1 := by
  classical
  simp only [nonzeroDegreeLT, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

private theorem natCard_hankelKernel_eq (α : Fin r → LaurentSeries F) (n D : ℕ) :
    Nat.card ↥(hankelKernel α n D) =
      1 + (by
        classical
        exact ((nonzeroDegreeLT (F := F) D).filter (· ∈ hankelKernel α n D)).card) := by
  classical
  let K := (nonzeroDegreeLT (F := F) D).filter (· ∈ hankelKernel α n D)
  have h0not : (0 : Polynomial F) ∉ K := fun h0 ↦
    (mem_nonzeroDegreeLT_iff.mp (Finset.mem_filter.mp h0).1).2 rfl
  let T : Finset (Polynomial F) := insert 0 K
  have hequiv : ↥T ≃ ↥(hankelKernel α n D) :=
    { toFun := fun p ↦ ⟨p.1, by
        rcases Finset.mem_insert.mp p.2 with hp0 | hp
        · rw [hp0]; exact Submodule.zero_mem _
        · exact (Finset.mem_filter.mp hp).2⟩
      invFun := fun q ↦ ⟨q.1, by
        by_cases hq0 : q.1 = 0
        · exact hq0 ▸ Finset.mem_insert_self 0 K
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
            ⟨mem_nonzeroDegreeLT_iff.mpr ⟨hankelKernel_le_degreeLT α n D q.2, hq0⟩, q.2⟩)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_insert_of_notMem h0not, add_comm]

private theorem card_hankelKernel_sub_one_eq_sum_indicator (D n : ℕ)
    (α : Fin r → LaurentSeries.FracIdeal F) :
    ((Nat.card ↥(hankelKernel (fun i ↦ (α i : LaurentSeries F)) n D) : ℝ) - 1) =
      ∑ Q ∈ nonzeroDegreeLT (F := F) D,
        {β : Fin r → LaurentSeries.FracIdeal F |
          ((n : ℕ) : ℕ∞) ≤ commonCancelDepth (fun i ↦ (β i : LaurentSeries F)) Q}.indicator
          (1 : (Fin r → LaurentSeries.FracIdeal F) → ℝ) α := by
  classical
  rw [natCard_hankelKernel_eq (fun i ↦ (α i : LaurentSeries F)) n D]
  push_cast
  rw [add_sub_cancel_left, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun Q hQ ↦ ?_
  have hQdeg : Q ∈ Polynomial.degreeLT F D := (mem_nonzeroDegreeLT_iff.mp hQ).1
  set E : Set (Fin r → LaurentSeries.FracIdeal F) :=
    {β : Fin r → LaurentSeries.FracIdeal F |
      ((n : ℕ) : ℕ∞) ≤ commonCancelDepth (fun i ↦ (β i : LaurentSeries F)) Q}
  by_cases hmem : Q ∈ hankelKernel (fun i ↦ (α i : LaurentSeries F)) n D
  · have hcc : α ∈ E := (mem_hankelKernel_iff_commonCancelDepth hQdeg).mp hmem
    rw [ite_eq_left_iff.mpr fun h ↦ (h hmem).elim, Set.indicator_of_mem hcc]
    rfl
  · have hcc : α ∉ E := fun h ↦ hmem ((mem_hankelKernel_iff_commonCancelDepth hQdeg).mpr h)
    rw [ite_eq_right_iff.mpr fun h ↦ (hmem h).elim, Set.indicator_of_notMem hcc]

/-- Expected count of nonzero elements in the stacked Hankel kernel $\mathcal{K}_D^{(r)}(n)$:
$\mathbb{E}(\# \mathcal{K}_D^{(r)}(n) - 1) = (q^D - 1) q^{-rn}$. -/
theorem integral_card_hankelKernel_sub_one (D n : ℕ) :
    ∫ α, ((Nat.card ↥(hankelKernel (fun i ↦ (α i : LaurentSeries F)) n D) : ℝ) - 1)
      ∂(Measure.pi fun _ : Fin r ↦ LaurentSeries.haarFracIdeal F) =
      ((Fintype.card F : ℝ) ^ D - 1) * (Fintype.card F : ℝ) ^ (-((r * n : ℕ) : ℤ)) := by
  set μ := Measure.pi fun _ : Fin r ↦ LaurentSeries.haarFracIdeal F
  set S := nonzeroDegreeLT (F := F) D
  let E : Polynomial F → Set (Fin r → LaurentSeries.FracIdeal F) := fun Q ↦
    {α : Fin r → LaurentSeries.FracIdeal F |
      ((n : ℕ) : ℕ∞) ≤ commonCancelDepth (fun i ↦ (α i : LaurentSeries F)) Q}
  simp_rw [card_hankelKernel_sub_one_eq_sum_indicator (r := r) D n]
  rw [integral_finset_sum' S (f := fun Q α ↦
      (E Q).indicator (1 : (Fin r → LaurentSeries.FracIdeal F) → ℝ) α) fun Q _ ↦
    (integrable_indicator_iff (measurableSet_coe_le_commonCancelDepth Q n)).mpr
      (integrableOn_const (hs := measure_ne_top μ _))]
  have hterm : ∀ Q ∈ S,
      ∫ α, (E Q).indicator (1 : (Fin r → LaurentSeries.FracIdeal F) → ℝ) α ∂μ =
        (Fintype.card F : ℝ) ^ (-((r * n : ℕ) : ℤ)) := fun Q hQ ↦ by
    rw [integral_indicator_one (measurableSet_coe_le_commonCancelDepth Q n),
      fixed_denom_cancellation_real (mem_nonzeroDegreeLT_iff.mp hQ).2 n]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have h1le : 1 ≤ Fintype.card F ^ D := Nat.one_le_pow D _ Fintype.card_pos
  rw [card_nonzeroDegreeLT, Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_one]

/-- First-moment / Markov upper bound $\mathbb{P}(M_D^{(r)} \ge n) \le (q^D - 1) q^{-rn}$ for
$D \ge 1$. -/
theorem measureReal_bestDepth_ge_le {D : ℕ} (hD : 1 ≤ D) (n : ℕ) :
    (Measure.pi fun _ : Fin r ↦ LaurentSeries.haarFracIdeal F).real
      {α : Fin r → LaurentSeries.FracIdeal F |
        ((n : ℕ) : ℕ∞) ≤ bestDepth (fun i ↦ (α i : LaurentSeries F)) D} ≤
      ((Fintype.card F : ℝ) ^ D - 1) * (Fintype.card F : ℝ) ^ (-((r * n : ℕ) : ℤ)) := by
  classical
  set μ := Measure.pi fun _ : Fin r ↦ LaurentSeries.haarFracIdeal F
  let S := nonzeroDegreeLT (F := F) D
  let E : Polynomial F → Set (Fin r → LaurentSeries.FracIdeal F) := fun Q ↦
    {α : Fin r → LaurentSeries.FracIdeal F |
      ((n : ℕ) : ℕ∞) ≤ commonCancelDepth (fun i ↦ (α i : LaurentSeries F)) Q}
  have heq :
      {α : Fin r → LaurentSeries.FracIdeal F |
        ((n : ℕ) : ℕ∞) ≤ bestDepth (fun i ↦ (α i : LaurentSeries F)) D} =
        ⋃ Q ∈ S, E Q := by
    ext α
    simp only [Set.mem_ofPred, coe_le_bestDepth_iff hD, minDenomLen_le_iff, Set.mem_iUnion, E]
    constructor
    · intro hne
      obtain ⟨Q, hQmem, hQ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      rw [mem_hankelKernel_iff_degreeLT_and_commonCancelDepth] at hQmem
      exact ⟨Q, mem_nonzeroDegreeLT_iff.mpr ⟨hQmem.1, hQ0⟩, hQmem.2⟩
    · rintro ⟨Q, hQ, hcc⟩ hbot
      obtain ⟨hQdeg, hQ0⟩ := mem_nonzeroDegreeLT_iff.mp hQ
      have hmem := (mem_hankelKernel_iff_commonCancelDepth hQdeg).mpr hcc
      rw [hbot, Submodule.mem_bot] at hmem
      exact hQ0 hmem
  have hmeas_union : MeasurableSet (⋃ Q ∈ S, E Q) :=
    Finset.measurableSet_biUnion S fun Q _ ↦ measurableSet_coe_le_commonCancelDepth Q n
  rw [heq, ← integral_indicator_one hmeas_union, ← integral_card_hankelKernel_sub_one (F := F) D n]
  simp_rw [card_hankelKernel_sub_one_eq_sum_indicator (r := r) D n]
  refine integral_mono
    ((integrable_indicator_iff hmeas_union).mpr (integrableOn_const (hs := measure_ne_top μ _)))
    (integrable_finset_sum' S fun Q _ ↦
      (integrable_indicator_iff (measurableSet_coe_le_commonCancelDepth Q n)).mpr
        (integrableOn_const (hs := measure_ne_top μ _))) fun α ↦ ?_
  by_cases hα : α ∈ ⋃ Q ∈ S, E Q
  · rw [Set.indicator_of_mem hα]
    rcases Set.mem_iUnion₂.mp hα with ⟨Q, hQ, hcc⟩
    calc
      ((1 : (Fin r → LaurentSeries.FracIdeal F) → ℝ) α)
        = (E Q).indicator (1 : (Fin r → LaurentSeries.FracIdeal F) → ℝ) α :=
          (Set.indicator_of_mem hcc _).symm
      _ ≤ ∑ P ∈ S, (E P).indicator (1 : (Fin r → LaurentSeries.FracIdeal F) → ℝ) α :=
          Finset.single_le_sum (fun P _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) α) hQ
  · rw [Set.indicator_of_notMem hα]
    exact Finset.sum_nonneg fun P _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) α

private theorem card_monic_nonzeroDegreeLT (D : ℕ) :
    (by classical exact ((nonzeroDegreeLT (F := F) D).filter Polynomial.Monic).card) *
      (Fintype.card F - 1) = Fintype.card F ^ D - 1 := by
  classical
  let S := nonzeroDegreeLT (F := F) D
  let M := S.filter Polynomial.Monic
  let U := (Finset.univ : Finset F).erase 0
  have hbij : (M ×ˢ U).card = S.card := by
    refine Finset.card_bij (fun p _ ↦ p.2 • p.1) ?_ ?_ ?_
    · rintro ⟨Q, c⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hQM, hcU⟩
      have hQ := mem_nonzeroDegreeLT_iff.mp (Finset.mem_filter.mp hQM).1
      exact mem_nonzeroDegreeLT_iff.mpr
        ⟨Submodule.smul_mem _ c hQ.1, smul_ne_zero (Finset.mem_erase.mp hcU).1 hQ.2⟩
    · rintro ⟨Q₁, c₁⟩ hp₁ ⟨Q₂, c₂⟩ hp₂ hsmul
      rcases Finset.mem_product.mp hp₁ with ⟨hQ₁M, hc₁U⟩
      rcases Finset.mem_product.mp hp₂ with ⟨hQ₂M, _⟩
      have hmon₁ : Q₁.Monic := (Finset.mem_filter.mp hQ₁M).2
      have hmon₂ : Q₂.Monic := (Finset.mem_filter.mp hQ₂M).2
      have hc₁0 : c₁ ≠ 0 := (Finset.mem_erase.mp hc₁U).1
      have hlc : c₁ = c₂ := by
        have h := congrArg Polynomial.leadingCoeff hsmul
        simpa [Polynomial.smul_eq_C_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          hmon₁.leadingCoeff, hmon₂.leadingCoeff] using h
      subst hlc
      exact Prod.ext (by simpa [inv_smul_smul₀ hc₁0] using congrArg (c₁⁻¹ • ·) hsmul) rfl
    · intro P hPS
      obtain ⟨hPdeg, hP0⟩ := mem_nonzeroDegreeLT_iff.mp hPS
      have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
      have hQmon : (P.leadingCoeff⁻¹ • P).Monic := monic_inv_leadingCoeff_smul hP0
      have hQM : P.leadingCoeff⁻¹ • P ∈ M := Finset.mem_filter.mpr
        ⟨mem_nonzeroDegreeLT_iff.mpr ⟨Submodule.smul_mem _ _ hPdeg, hQmon.ne_zero⟩, hQmon⟩
      exact ⟨(P.leadingCoeff⁻¹ • P, P.leadingCoeff),
        Finset.mem_product.mpr ⟨hQM, Finset.mem_erase.mpr ⟨hlc, Finset.mem_univ _⟩⟩,
        smul_inv_smul₀ hlc P⟩
  rw [Finset.card_product] at hbij
  have hU : U.card = Fintype.card F - 1 := by
    simp [U, Finset.card_erase_of_mem (Finset.mem_univ (0 : F))]
  rwa [hU, card_nonzeroDegreeLT] at hbij

/-- Projective-line union bound on nonvanishing of the stacked Hankel kernel:
$\mathbb{P}(\mathcal{K}_D^{(r)}(n) \neq 0) \le \frac{q^D - 1}{q - 1} q^{-rn}$. -/
theorem measureReal_hankelKernel_ne_bot_le (D n : ℕ) :
    (Measure.pi fun _ : Fin r ↦ LaurentSeries.haarFracIdeal F).real
      {α : Fin r → LaurentSeries.FracIdeal F |
        hankelKernel (fun i ↦ (α i : LaurentSeries F)) n D ≠ ⊥} ≤
      (((Fintype.card F : ℝ) ^ D - 1) / ((Fintype.card F : ℝ) - 1)) *
        (Fintype.card F : ℝ) ^ (-((r * n : ℕ) : ℤ)) := by
  classical
  set μ := Measure.pi fun _ : Fin r ↦ LaurentSeries.haarFracIdeal F
  let M := (nonzeroDegreeLT (F := F) D).filter Polynomial.Monic
  let E : Polynomial F → Set (Fin r → LaurentSeries.FracIdeal F) := fun Q ↦
    {α : Fin r → LaurentSeries.FracIdeal F |
      ((n : ℕ) : ℕ∞) ≤ commonCancelDepth (fun i ↦ (α i : LaurentSeries F)) Q}
  have hsub :
      {α : Fin r → LaurentSeries.FracIdeal F |
        hankelKernel (fun i ↦ (α i : LaurentSeries F)) n D ≠ ⊥} ⊆ ⋃ Q ∈ M, E Q := by
    intro α hne
    obtain ⟨P, hPmem, hP0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hQmon : (P.leadingCoeff⁻¹ • P).Monic := monic_inv_leadingCoeff_smul hP0
    have hQmem := mem_hankelKernel_iff_degreeLT_and_commonCancelDepth.mp
      (Submodule.smul_mem _ P.leadingCoeff⁻¹ hPmem)
    exact Set.mem_iUnion₂.mpr ⟨P.leadingCoeff⁻¹ • P, Finset.mem_filter.mpr
      ⟨mem_nonzeroDegreeLT_iff.mpr ⟨hQmem.1, hQmon.ne_zero⟩, hQmon⟩, hQmem.2⟩
  have hmeas_le :
      μ {α : Fin r → LaurentSeries.FracIdeal F |
        hankelKernel (fun i ↦ (α i : LaurentSeries F)) n D ≠ ⊥} ≤
        (M.card : ℝ≥0∞) * (((Fintype.card F : ℝ≥0∞) ^ (r * n))⁻¹) := by
    calc
      μ {α : Fin r → LaurentSeries.FracIdeal F |
          hankelKernel (fun i ↦ (α i : LaurentSeries F)) n D ≠ ⊥}
        ≤ μ (⋃ Q ∈ M, E Q) := measure_mono hsub
      _ ≤ ∑ Q ∈ M, μ (E Q) := measure_biUnion_finset_le M E
      _ = ∑ _Q ∈ M, (((Fintype.card F : ℝ≥0∞) ^ (r * n))⁻¹) :=
          Finset.sum_congr rfl fun Q hQ ↦
            fixed_denom_cancellation (mem_nonzeroDegreeLT_iff.mp (Finset.mem_filter.mp hQ).1).2 n
      _ = (M.card : ℝ≥0∞) * (((Fintype.card F : ℝ≥0∞) ^ (r * n))⁻¹) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hfin : (M.card : ℝ≥0∞) * (((Fintype.card F : ℝ≥0∞) ^ (r * n))⁻¹) ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ?_
    rw [ENNReal.inv_ne_top]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  have hreal_le := ENNReal.toReal_mono hfin hmeas_le
  rw [← measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_natCast, ← zpow_natCast, ← zpow_neg] at hreal_le
  have hq_nat : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq_nat
  have hqm1_pos : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by linarith
  have h1le : 1 ≤ Fintype.card F ^ D := Nat.one_le_pow D _ Fintype.card_pos
  have hcard_real :
      (M.card : ℝ) = ((Fintype.card F : ℝ) ^ D - 1) / ((Fintype.card F : ℝ) - 1) := by
    rw [eq_div_iff hqm1_pos.ne']
    have hcast :
        ((M.card * (Fintype.card F - 1) : ℕ) : ℝ) = ((Fintype.card F ^ D - 1 : ℕ) : ℝ) :=
      congrArg Nat.cast (card_monic_nonzeroDegreeLT (F := F) D)
    rwa [Nat.cast_mul, Nat.cast_sub Fintype.card_pos,
      Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_one] at hcast
  rwa [hcard_real] at hreal_le

/-- Strict dimension-slack tail bound $\mathbb{P}(\mathcal{S}_n^{(r)} \ge s) < q^{1-s} / (q - 1)$
for every $s \ge 1$. -/
theorem measureReal_dimSlack_ge_lt (n : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    (Measure.pi fun _ : Fin r ↦ LaurentSeries.haarFracIdeal F).real
      {α : Fin r → LaurentSeries.FracIdeal F |
        s ≤ dimSlack (fun i ↦ (α i : LaurentSeries F)) n} <
      (Fintype.card F : ℝ) ^ (1 - (s : ℤ)) / ((Fintype.card F : ℝ) - 1) := by
  have hq_nat : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq_nat
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := by linarith
  have hqm1_pos : 0 < q - 1 := by linarith
  cases n with
  | zero =>
    have hempty :
        {α : Fin r → LaurentSeries.FracIdeal F |
          s ≤ dimSlack (fun i ↦ (α i : LaurentSeries F)) 0} = ∅ := by
      ext α
      simp only [Set.mem_ofPred, dimSlack_eq, mul_zero, zero_add, minDenomLen_zero,
        Nat.sub_self, Set.mem_empty_iff_false, iff_false]
      omega
    rw [hempty, measureReal_empty]
    exact div_pos (zpow_pos hq_pos _) hqm1_pos
  | succ k =>
    set n := k + 1
    by_cases hsn : s ≤ r * n
    · set m : ℕ := r * n + 1 - s
      have hevent :
          {α : Fin r → LaurentSeries.FracIdeal F |
            s ≤ dimSlack (fun i ↦ (α i : LaurentSeries F)) n} =
            {α : Fin r → LaurentSeries.FracIdeal F |
              hankelKernel (fun i ↦ (α i : LaurentSeries F)) n m ≠ ⊥} := by
        ext α
        simp only [Set.mem_ofPred, ← minDenomLen_le_iff]
        have hsum := minDenomLen_add_dimSlack (fun i ↦ (α i : LaurentSeries F)) n
        omega
      rw [hevent]
      refine lt_of_le_of_lt (measureReal_hankelKernel_ne_bot_le (F := F) (r := r) m n) ?_
      have hzpos : 0 < q ^ (-((r * n : ℕ) : ℤ)) := zpow_pos hq_pos _
      have hlt_num : (q ^ m - 1) / (q - 1) < q ^ m / (q - 1) :=
        div_lt_div_of_pos_right (by linarith) hqm1_pos
      calc
        ((q ^ m - 1) / (q - 1)) * q ^ (-((r * n : ℕ) : ℤ))
          < (q ^ m / (q - 1)) * q ^ (-((r * n : ℕ) : ℤ)) :=
            mul_lt_mul_of_pos_right hlt_num hzpos
        _ = (q ^ (m : ℤ) * q ^ (-((r * n : ℕ) : ℤ))) / (q - 1) := by
            rw [zpow_natCast, div_mul_eq_mul_div]
        _ = q ^ (1 - (s : ℤ)) / (q - 1) := by
            rw [← zpow_add₀ hq_pos.ne']
            congr 2
            omega
    · have hempty :
          {α : Fin r → LaurentSeries.FracIdeal F |
            s ≤ dimSlack (fun i ↦ (α i : LaurentSeries F)) n} = ∅ := by
        ext α
        simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
        have hmin := one_le_minDenomLen (fun i ↦ (α i : LaurentSeries F)) n
        rw [dimSlack_eq]
        omega
      rw [hempty, measureReal_empty]
      exact div_pos (zpow_pos hq_pos _) hqm1_pos

/-- Weak dimension-slack tail bound $\mathbb{P}(\mathcal{S}_n^{(r)} \ge s) \le q^{1-s} / (q - 1)$
for every $s \ge 1$. -/
theorem measureReal_dimSlack_ge_le (n : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    (Measure.pi fun _ : Fin r ↦ LaurentSeries.haarFracIdeal F).real
      {α : Fin r → LaurentSeries.FracIdeal F |
        s ≤ dimSlack (fun i ↦ (α i : LaurentSeries F)) n} ≤
      (Fintype.card F : ℝ) ^ (1 - (s : ℤ)) / ((Fintype.card F : ℝ) - 1) :=
  (measureReal_dimSlack_ge_lt n hs).le

end KernelCountAndSlackTail

section BestDepthSlope

variable {F : Type*} [Field F] [Fintype F] {r : ℕ}

private theorem ae_eventually_bestDepth_lt_ceil (hr : 1 ≤ r) (k : ℕ) :
    ∀ᵐ α ∂(Measure.pi fun _ : Fin r ↦ LaurentSeries.haarFracIdeal F),
      ∀ᶠ D in atTop,
        bestDepth (fun i ↦ (α i : LaurentSeries F)) D <
          ((⌈(1 / (r : ℝ) + 1 / ((k : ℝ) + 1)) * (D : ℝ)⌉₊ : ℕ) : ℕ∞) := by
  set μ := Measure.pi fun _ : Fin r ↦ LaurentSeries.haarFracIdeal F
  have hq_nat : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq_nat
  set q : ℝ := (Fintype.card F : ℝ)
  set ε : ℝ := 1 / ((k : ℝ) + 1)
  let nD : ℕ → ℕ := fun D ↦ ⌈(1 / (r : ℝ) + ε) * (D : ℝ)⌉₊
  let A : ℕ → Set (Fin r → LaurentSeries.FracIdeal F) := fun D ↦
    {α : Fin r → LaurentSeries.FracIdeal F |
      ((nD D : ℕ) : ℕ∞) ≤ bestDepth (fun i ↦ (α i : LaurentSeries F)) D}
  have hq_gt : 1 < q := by linarith
  have hq_pos : 0 < q := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hε_pos : 0 < ε := by positivity
  set ρ : ℝ := q ^ (-(r : ℝ) * ε)
  have hρ_nonneg : 0 ≤ ρ := Real.rpow_nonneg hq_pos.le _
  have hρ_lt_one : ρ < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hq_gt (by nlinarith)
  have hbound : ∀ D : ℕ, μ (A D) ≤ ENNReal.ofReal (ρ ^ D) := by
    intro D
    have hreal : μ.real (A D) ≤ ρ ^ D := by
      cases D with
      | zero =>
        simp [pow_zero, measureReal_le_one]
      | succ m =>
        set D' := m + 1
        have hD1 : 1 ≤ D' := Nat.succ_pos m
        have hmarkov := measureReal_bestDepth_ge_le (F := F) (r := r) hD1 (nD D')
        have hceil : (1 / (r : ℝ) + ε) * (D' : ℝ) ≤ (nD D' : ℝ) := Nat.le_ceil _
        have hmul_r : (1 + (r : ℝ) * ε) * (D' : ℝ) ≤ (r : ℝ) * (nD D' : ℝ) := by
          have h1 : (r : ℝ) * ((1 / (r : ℝ) + ε) * (D' : ℝ)) ≤ (r : ℝ) * (nD D' : ℝ) :=
            mul_le_mul_of_nonneg_left hceil hr_pos.le
          have h2 : (r : ℝ) * ((1 / (r : ℝ) + ε) * (D' : ℝ)) = (1 + (r : ℝ) * ε) * (D' : ℝ) := by
            field_simp [hr_pos.ne']
          rwa [h2] at h1
        have hzpow_le :
            q ^ (-((r * nD D' : ℕ) : ℤ)) ≤ q ^ (-((1 + (r : ℝ) * ε) * (D' : ℝ))) := by
          set z : ℤ := -((r * nD D' : ℕ) : ℤ)
          rw [← Real.rpow_intCast q z]
          refine Real.rpow_le_rpow_of_exponent_le hq_gt.le ?_
          have hz : (z : ℝ) = -((r : ℝ) * (nD D' : ℝ)) := by simp [z]
          linarith
        calc
          μ.real (A D') ≤ (q ^ D' - 1) * q ^ (-((r * nD D' : ℕ) : ℤ)) := hmarkov
          _ ≤ q ^ D' * q ^ (-((1 + (r : ℝ) * ε) * (D' : ℝ))) :=
              mul_le_mul (by linarith) hzpow_le (zpow_nonneg hq_pos.le _)
                (pow_nonneg hq_pos.le _)
          _ = q ^ (D' : ℝ) * q ^ (-((1 + (r : ℝ) * ε) * (D' : ℝ))) := by
              rw [Real.rpow_natCast]
          _ = q ^ ((D' : ℝ) + -((1 + (r : ℝ) * ε) * (D' : ℝ))) := by
              rw [← Real.rpow_add hq_pos]
          _ = q ^ ((-(r : ℝ) * ε) * (D' : ℝ)) := by
              congr 1; ring
          _ = ρ ^ D' := by
              rw [Real.rpow_mul hq_pos.le, Real.rpow_natCast]
    calc
      μ (A D) = ENNReal.ofReal (μ.real (A D)) := (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
      _ ≤ ENNReal.ofReal (ρ ^ D) := ENNReal.ofReal_le_ofReal hreal
  have hsum_ne_top : (∑' D : ℕ, μ (A D)) ≠ ⊤ := by
    have hsum_geom : Summable (fun D : ℕ ↦ ρ ^ D) :=
      summable_geometric_of_lt_one hρ_nonneg hρ_lt_one
    have hle_tsum : (∑' D : ℕ, μ (A D)) ≤ ∑' D : ℕ, ENNReal.ofReal (ρ ^ D) :=
      tsum_le_tsum hbound
    have hgeom_top : (∑' D : ℕ, ENNReal.ofReal (ρ ^ D)) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun D ↦ pow_nonneg hρ_nonneg D) hsum_geom]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hgeom_top hle_tsum
  filter_upwards [ae_eventually_notMem hsum_ne_top] with α hα
  filter_upwards [hα] with D hD
  exact not_le.mp hD

/-- Best-depth asymptotic slope: for $r \ge 1$ and Haar-almost every $\alpha \in \mathfrak{p}^r$,
$M_D^{(r)} / D \to 1 / r$ as $D \to \infty$. -/
theorem ae_tendsto_bestDepth_div (hr : 1 ≤ r) :
    ∀ᵐ α ∂(Measure.pi fun _ : Fin r ↦ LaurentSeries.haarFracIdeal F),
      Tendsto
        (fun D : ℕ ↦ ((bestDepth (fun i ↦ (α i : LaurentSeries F)) D).toNat : ℝ) / (D : ℝ))
        atTop (nhds (1 / (r : ℝ))) := by
  have hae_all :
      ∀ᵐ α ∂(Measure.pi fun _ : Fin r ↦ LaurentSeries.haarFracIdeal F),
        ∀ k : ℕ, ∀ᶠ D in atTop,
          bestDepth (fun i ↦ (α i : LaurentSeries F)) D <
            ((⌈(1 / (r : ℝ) + 1 / ((k : ℝ) + 1)) * (D : ℝ)⌉₊ : ℕ) : ℕ∞) :=
    ae_all_iff.mpr (ae_eventually_bestDepth_lt_ceil hr)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  filter_upwards [hae_all] with α hα
  set α' : Fin r → LaurentSeries F := fun i ↦ (α i : LaurentSeries F)
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hδ)
  set ε : ℝ := 1 / ((k : ℝ) + 1)
  have hε_lt : ε < δ / 2 := hk
  have hε_pos : 0 < ε := by positivity
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hα k)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max (2 / δ) (((1 + (r : ℝ)) / (r : ℝ)) / δ))
  refine ⟨max (max N₀ N₁) 1, fun D hD ↦ ?_⟩
  have hDN₀ : N₀ ≤ D := le_trans (le_trans (le_max_left N₀ N₁) (le_max_left _ 1)) hD
  have hDN₁ : N₁ ≤ D := le_trans (le_trans (le_max_right N₀ N₁) (le_max_left _ 1)) hD
  have hD1 : 1 ≤ D := le_trans (le_max_right _ 1) hD
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hN₁_lt_D : (max (2 / δ) (((1 + (r : ℝ)) / (r : ℝ)) / δ)) < (D : ℝ) :=
    lt_of_lt_of_le hN₁ (by exact_mod_cast hDN₁)
  have hlt_ceil : bestDepth α' D < ((⌈(1 / (r : ℝ) + ε) * (D : ℝ)⌉₊ : ℕ) : ℕ∞) := hN₀ D hDN₀
  have hfin : bestDepth α' D ≠ ⊤ := ne_top_of_lt hlt_ceil
  have htoNat_lt : (bestDepth α' D).toNat < ⌈(1 / (r : ℝ) + ε) * (D : ℝ)⌉₊ := by
    rw [← ENat.natCast_toNat hfin, Nat.cast_lt] at hlt_ceil
    exact hlt_ceil
  have hub_real :
      ((bestDepth α' D).toNat : ℝ) < (1 / (r : ℝ) + ε) * (D : ℝ) + 1 := by
    have hle_ceil : ((bestDepth α' D).toNat : ℝ) ≤ (⌈(1 / (r : ℝ) + ε) * (D : ℝ)⌉₊ : ℝ) := by
      exact_mod_cast htoNat_lt.le
    have hceil_lt :
        (⌈(1 / (r : ℝ) + ε) * (D : ℝ)⌉₊ : ℝ) < (1 / (r : ℝ) + ε) * (D : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  have hub_div : ((bestDepth α' D).toNat : ℝ) / (D : ℝ) < 1 / (r : ℝ) + δ := by
    have hdiv1 :
        ((bestDepth α' D).toNat : ℝ) / (D : ℝ) < (1 / (r : ℝ) + ε) + 1 / (D : ℝ) := by
      rw [div_lt_iff₀ hD_pos]
      have hmul_eq :
          (1 / (r : ℝ) + ε) * (D : ℝ) + 1 = ((1 / (r : ℝ) + ε) + 1 / (D : ℝ)) * (D : ℝ) := by
        field_simp [hD_pos.ne']
      linarith
    have h1D_lt : 1 / (D : ℝ) < δ / 2 := by
      have h2δ : 2 / δ < (D : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN₁_lt_D
      rw [div_lt_iff₀ hD_pos]
      have := (div_lt_iff₀ hδ).mp h2δ
      linarith
    linarith
  have hge_div : (D - 1) / r ≤ (bestDepth α' D).toNat := by
    have hge := bestDepth_ge_div α' hr hD1
    rwa [← ENat.natCast_toNat hfin, Nat.cast_le] at hge
  have hlb_div : 1 / (r : ℝ) - δ < ((bestDepth α' D).toNat : ℝ) / (D : ℝ) := by
    have hmod : (D - 1) % r < r := Nat.mod_lt (D - 1) hr
    have hdiv_mod := Nat.div_add_mod (D - 1) r
    have hnat_lt : D < r * ((D - 1) / r) + r + 1 := by omega
    have hreal_lt : (D : ℝ) < (r : ℝ) * ((bestDepth α' D).toNat : ℝ) + (r : ℝ) + 1 := by
      have h1 : (D : ℝ) < ((r * ((D - 1) / r) + r + 1 : ℕ) : ℝ) := by exact_mod_cast hnat_lt
      push_cast at h1
      have h2 : (((D - 1) / r : ℕ) : ℝ) ≤ ((bestDepth α' D).toNat : ℝ) := by
        exact_mod_cast hge_div
      nlinarith
    have hsub_lt : ((1 + (r : ℝ)) / (r : ℝ)) / (D : ℝ) < δ := by
      have hbound_D : ((1 + (r : ℝ)) / (r : ℝ)) / δ < (D : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) hN₁_lt_D
      rw [div_lt_iff₀ hD_pos]
      have := (div_lt_iff₀ hδ).mp hbound_D
      linarith
    have hstep :
        1 / (r : ℝ) - ((1 + (r : ℝ)) / (r : ℝ)) / (D : ℝ) <
          ((bestDepth α' D).toNat : ℝ) / (D : ℝ) := by
      have hrD_pos : 0 < (r : ℝ) * (D : ℝ) := mul_pos hr_pos hD_pos
      have hlhs :
          1 / (r : ℝ) - ((1 + (r : ℝ)) / (r : ℝ)) / (D : ℝ) =
            ((D : ℝ) - (1 + (r : ℝ))) / ((r : ℝ) * (D : ℝ)) := by
        field_simp [hr_pos.ne', hD_pos.ne']
      have hrhs :
          ((bestDepth α' D).toNat : ℝ) / (D : ℝ) =
            ((r : ℝ) * ((bestDepth α' D).toNat : ℝ)) / ((r : ℝ) * (D : ℝ)) := by
        field_simp [hr_pos.ne', hD_pos.ne']
      rw [hlhs, hrhs]
      exact div_lt_div_of_pos_right (by linarith) hrD_pos
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Almost surely under the product Haar measure ($r \ge 1$), $\mathrm{toNat}(M_D^{(r)}) \to \infty$
as $D \to \infty$. -/
theorem ae_tendsto_toNat_bestDepth_atTop (hr : 1 ≤ r) :
    ∀ᵐ α ∂(Measure.pi fun _ : Fin r ↦ LaurentSeries.haarFracIdeal F),
      Tendsto (fun D : ℕ ↦ (bestDepth (fun i ↦ (α i : LaurentSeries F)) D).toNat)
        atTop atTop := by
  filter_upwards [ae_forall_bestDepth_ne_top hr] with α hfin
  rw [tendsto_atTop]
  intro b
  refine eventually_atTop.mpr ⟨r * b + 1, fun D hD ↦ ?_⟩
  have hD1 : 1 ≤ D := by omega
  have hge := bestDepth_ge_div (fun i ↦ (α i : LaurentSeries F)) hr hD1
  rw [← ENat.natCast_toNat (hfin D), Nat.cast_le] at hge
  have hb : b ≤ (D - 1) / r := by
    rw [Nat.le_div_iff_mul_le hr, mul_comm]
    omega
  exact hb.trans hge

/-- Almost surely under the product Haar measure ($r \ge 1$), the range of the minimal
common-denominator length profile $n \mapsto L_r(n)$ is infinite. -/
theorem ae_infinite_range_minDenomLen (hr : 1 ≤ r) :
    ∀ᵐ α ∂(Measure.pi fun _ : Fin r ↦ LaurentSeries.haarFracIdeal F),
      (Set.range (minDenomLen (fun i ↦ (α i : LaurentSeries F)))).Infinite := by
  classical
  filter_upwards [ae_forall_bestDepth_ne_top hr, ae_tendsto_toNat_bestDepth_atTop hr] with
    α hfin htend
  set α' : Fin r → LaurentSeries F := fun i ↦ (α i : LaurentSeries F)
  rw [Set.infinite_iff_exists_gt]
  intro M
  set D₀ : ℕ := max M 1
  obtain ⟨D₁, hD₁⟩ := eventually_atTop.mp (tendsto_atTop.mp htend ((bestDepth α' D₀).toNat + 1))
  let hex : ∃ D : ℕ, D₀ + 1 ≤ D ∧ (bestDepth α' D₀).toNat < (bestDepth α' D).toNat :=
    ⟨max D₁ (D₀ + 1), le_max_right _ _,
      Nat.lt_of_succ_le (hD₁ (max D₁ (D₀ + 1)) (le_max_left _ _))⟩
  let D := Nat.find hex
  obtain ⟨hD_ge, hD_lt⟩ := Nat.find_spec hex
  have hD2 : 2 ≤ D := by omega
  have hprev_le : (bestDepth α' (D - 1)).toNat ≤ (bestDepth α' D₀).toNat := by
    by_cases heq : D = D₀ + 1
    · rw [heq, Nat.add_sub_cancel]
    · have hmin := Nat.find_min hex (by omega : D - 1 < D)
      have hge' : D₀ + 1 ≤ D - 1 := by omega
      exact not_lt.mp fun hlt ↦ hmin ⟨hge', hlt⟩
  have hstrict : bestDepth α' (D - 1) < bestDepth α' D := by
    rw [← ENat.natCast_toNat (hfin (D - 1)), ← ENat.natCast_toNat (hfin D), Nat.cast_lt]
    exact lt_of_le_of_lt hprev_le hD_lt
  obtain ⟨n, hn⟩ := (exists_minDenomLen_eq_iff_bestDepth_lt α' hD2).mpr hstrict
  exact ⟨D, ⟨n, hn⟩, by omega⟩

end BestDepthSlope

end Papers.arxiv_2608_06299
