module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Schlitt, "Multiplication Tables for
   Integers with Restricted Prime Factors", arXiv:2603.19212v2, https://arxiv.org/abs/2603.19212.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19212.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Probability.Distributions.Multinomial.Sampling

/-!
# Generalized Smirnov Statistics

Formalizes Section 6, Lemma 6.1 of Jeremy Schlitt,
*Multiplication tables for integers with restricted prime factors* (`arXiv:2603.19212v2`).

## Main declarations

- `measurableSet_smirnovRegion`, `smirnovProb_nonneg`, `smirnovProb_le_one`, `smirnovProb_zero`,
  `smirnovProb_eq_factorial_mul_volume`
- `smirnovProb_eq_daniels`, `smirnovProb_one_eq`, `smirnovProb_one_asymp`
- `smirnovProb_two_half_two`, `smirnovProb_counterexample_printed_daniels`
- `exists_smirnovProb_le`

## Source correspondence

`MTP_arxiv_v1.tex` (`arXiv:2603.19212v2`):
- Eq. `\label{def Qk}` & `P[B] = k! Vol(S_k(u, v))`: `smirnovProb_eq_factorial_mul_volume`
- Lemma 6.1(i) (`\label{order stats lem}`, Daniels 1945): `smirnovProb_eq_daniels` (repaired),
  `smirnovProb_one_eq`, `smirnovProb_one_asymp`, `smirnovProb_counterexample_printed_daniels`
- Lemma 6.1(ii) (`\label{order stats lem}`, Ford 2008 / Koukoulopoulos Lemma 3.3.1):
  `exists_smirnovProb_le`

## Formalization Notes

Lemma 6.1(i) in `arXiv:2603.19212v2` prints `(w / v) (1 + 1 / v) ^ (k - 1)` in place of Daniels'
formula `(w / v) (1 + u / v) ^ (k - 1)` for `k - v < u ≤ 1`. They agree at `u = 1` (the only case
used in the paper) and differ at `k = 2, u = 1 / 2, v = 2` (`5 / 16 ≠ 3 / 8`).
-/

@[expose] public section

namespace Papers.arxiv_2603_19212

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

/-! ### Volume–Probability Bridge and Basic Properties -/

private lemma measurableSet_orderedBox {k : ℕ} (a : Fin k → ℝ) (t : ℝ) :
    MeasurableSet {ξ : Fin k → ℝ |
      (∀ i, 0 ≤ ξ i) ∧ (∀ i, ξ i ≤ t) ∧ Monotone ξ ∧ ∀ i, a i ≤ ξ i} := by
  have heq : {ξ : Fin k → ℝ |
      (∀ i, 0 ≤ ξ i) ∧ (∀ i, ξ i ≤ t) ∧ Monotone ξ ∧ ∀ i, a i ≤ ξ i} =
      (⋂ i : Fin k, {ξ : Fin k → ℝ | 0 ≤ ξ i}) ∩ (⋂ i : Fin k, {ξ : Fin k → ℝ | ξ i ≤ t}) ∩
      (⋂ i : Fin k, ⋂ j : Fin k, ⋂ (_ : i ≤ j), {ξ : Fin k → ℝ | ξ i ≤ ξ j}) ∩
      (⋂ i : Fin k, {ξ : Fin k → ℝ | a i ≤ ξ i}) := by
    ext ξ; simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, Monotone]; tauto
  rw [heq]
  exact (((MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i))
    |>.inter (MeasurableSet.iInter fun i ↦
      measurableSet_le (measurable_pi_apply i) measurable_const))
    |>.inter (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦
        measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)))
    |>.inter (MeasurableSet.iInter fun i ↦
      measurableSet_le measurable_const (measurable_pi_apply i))

/-- The constrained simplex `smirnovRegion k u v` is Lebesgue measurable. -/
lemma measurableSet_smirnovRegion (k : ℕ) (u v : ℝ) : MeasurableSet (smirnovRegion k u v) := by
  have h : smirnovRegion k u v = {ξ : Fin k → ℝ |
      (∀ i, 0 ≤ ξ i) ∧ (∀ i, ξ i ≤ 1) ∧ Monotone ξ ∧ ∀ i, ((i.1 + 1 : ℝ) - u) / v ≤ ξ i} := by
    ext ξ; exact mem_smirnovRegion_iff
  rw [h]; exact measurableSet_orderedBox _ 1

/-- `smirnovProb k u v` is nonnegative. -/
lemma smirnovProb_nonneg (k : ℕ) (u v : ℝ) : 0 ≤ smirnovProb k u v := by
  rw [smirnovProb_def]; exact measureReal_nonneg

/-- `smirnovProb k u v` is at most `1`. -/
lemma smirnovProb_le_one (k : ℕ) (u v : ℝ) : smirnovProb k u v ≤ 1 := by
  rw [smirnovProb_def, measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one

/-- For `k = 0`, the barrier event is vacuous and `smirnovProb 0 u v = 1`. -/
lemma smirnovProb_zero (u v : ℝ) : smirnovProb 0 u v = 1 := by
  rw [smirnovProb_def, measureReal_def,
    show {x : Fin 0 → ℝ | ∀ i : Fin 0, ((i.1 + 1 : ℝ) - u) / v ≤ TauCeti.orderStatistic i x} =
      Set.univ from by ext x; simp, measure_univ, ENNReal.toReal_one]

private lemma volume_ker_translate_eq_zero {k : ℕ} (f : (Fin k → ℝ) →ₗ[ℝ] ℝ)
    (v0 : Fin k → ℝ) (hfv : f v0 ≠ 0) (c : ℝ) :
    volume {y : Fin k → ℝ | f y = c} = 0 := by
  have hne : LinearMap.ker f ≠ ⊤ := fun htop ↦
    hfv (LinearMap.mem_ker.mp (htop.symm ▸ Submodule.mem_top : v0 ∈ LinearMap.ker f))
  have hpre : {y : Fin k → ℝ | f y = c} =
      (fun y ↦ y + (-(c / f v0)) • v0) ⁻¹' (LinearMap.ker f : Set (Fin k → ℝ)) := by
    ext y; simp only [mem_ofPred_eq, mem_preimage, SetLike.mem_coe, LinearMap.mem_ker,
      map_add, map_smul, smul_eq_mul, neg_mul, div_mul_cancel₀ _ hfv, add_neg_eq_zero]
  rw [hpre, measure_preimage_add_right]
  exact Measure.addHaar_submodule volume (LinearMap.ker f) hne

/-- The generalized Smirnov probability equals `k! * Vol(S_k(u, v))`. -/
theorem smirnovProb_eq_factorial_mul_volume (k : ℕ) (u v : ℝ) :
    smirnovProb k u v = (k.factorial : ℝ) * (volume (smirnovRegion k u v)).toReal := by
  let E : Set (Fin k → ℝ) := {y | ∀ i : Fin k, ((i.1 + 1 : ℝ) - u) / v ≤ y i}
  let A : Set (Fin k → ℝ) := {y | StrictMono y ∧ ∀ i, y i ∈ Ioo (0 : ℝ) 1}
  have hE : MeasurableSet E := by
    rw [show E = ⋂ i : Fin k, {y : Fin k → ℝ | ((i.1 + 1 : ℝ) - u) / v ≤ y i} from by
      ext y; simp [E]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)
  have hS : Measurable (fun x : Fin k → ℝ ↦ fun i : Fin k ↦ TauCeti.orderStatistic i x) :=
    Measurable.of_eval fun i ↦ TauCeti.measurable_orderStatistic i
  have hsub : E ∩ A ⊆ smirnovRegion k u v := fun y hy ↦ by
    rw [mem_smirnovRegion_iff]
    exact ⟨fun i ↦ (hy.2.2 i).1.le, fun i ↦ (hy.2.2 i).2.le, hy.2.1.monotone, hy.1⟩
  have hdiff_null : volume (smirnovRegion k u v \ (E ∩ A)) = 0 := by
    refine measure_mono_null (t := (⋃ i : Fin k, {y : Fin k → ℝ | y i = 0}) ∪
      (⋃ i : Fin k, {y : Fin k → ℝ | y i = 1}) ∪
      (⋃ i : Fin k, ⋃ j : Fin k, ⋃ (_ : i ≠ j), {y : Fin k → ℝ | y i - y j = 0})) ?_ ?_
    · intro y hy; by_contra hnot
      simp only [mem_union, mem_iUnion, mem_ofPred_eq, sub_eq_zero, not_or, not_exists] at hnot
      rw [mem_sdiff, mem_smirnovRegion_iff] at hy
      exact hy.2 ⟨hy.1.2.2.2, ⟨fun i j hij ↦ lt_of_le_of_ne (hy.1.2.2.1 hij.le)
        (hnot.2 i j hij.ne), fun i ↦ ⟨lt_of_le_of_ne (hy.1.1 i) (Ne.symm (hnot.1.1 i)),
          lt_of_le_of_ne (hy.1.2.1 i) (hnot.1.2 i)⟩⟩⟩
    · refine measure_union_null (measure_union_null
        (measure_iUnion_null fun i ↦
          volume_ker_translate_eq_zero (LinearMap.proj i) (Pi.single i 1) (by simp) 0)
        (measure_iUnion_null fun i ↦
          volume_ker_translate_eq_zero (LinearMap.proj i) (Pi.single i 1) (by simp) 1))
        (measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ measure_iUnion_null fun hij ↦
          let f : (Fin k → ℝ) →ₗ[ℝ] ℝ :=
            { toFun := fun y ↦ y i - y j
              map_add' := fun x y ↦ by dsimp; ring
              map_smul' := fun r x ↦ by dsimp; ring }
          volume_ker_translate_eq_zero f (Pi.single i 1)
            (by
              dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
              rw [Pi.single_eq_same, Pi.single_eq_of_ne hij.symm]
              norm_num) 0)
  have hvol_eq : volume (E ∩ A) = volume (smirnovRegion k u v) :=
    le_antisymm (measure_mono hsub) (by
      have h1 : smirnovRegion k u v ⊆ (E ∩ A) ∪ (smirnovRegion k u v \ (E ∩ A)) := fun y hy ↦
        if h : y ∈ E ∩ A then Or.inl h else Or.inr ⟨hy, h⟩
      calc volume (smirnovRegion k u v)
          ≤ volume (E ∩ A) + volume (smirnovRegion k u v \ (E ∩ A)) :=
            (measure_mono h1).trans (measure_union_le _ _)
        _ = volume (E ∩ A) := by rw [hdiff_null, add_zero])
  rw [smirnovProb_def, measureReal_def]
  change ((Measure.pi fun _ : Fin k ↦ uniformMeasure 0 1)
    ((fun x i ↦ TauCeti.orderStatistic i x) ⁻¹' E)).toReal = _
  rw [← Measure.map_apply hS hE, map_orderStatistics_pi_uniformMeasure,
    withDensity_indicator (TauCeti.measurableSet_strictMono_mem_Ioo k 0 1), withDensity_const,
    _root_.smul_apply, smul_eq_mul, Measure.restrict_apply hE, hvol_eq, ENNReal.toReal_mul,
    ENNReal.toReal_natCast]

/-! ### Daniels' Exact Formula (Lemma 6.1(i)) and Counterexample -/

private def scaledRegion (k : ℕ) (u t : ℝ) : Set (Fin k → ℝ) :=
  {ξ | (∀ i, 0 ≤ ξ i) ∧ (∀ i, ξ i ≤ t) ∧ Monotone ξ ∧ ∀ i : Fin k, (i.1 + 1 : ℝ) - u ≤ ξ i}

private lemma volume_smirnovRegion_eq_inv_pow_mul (k : ℕ) (u : ℝ) {v : ℝ} (hv : 0 < v) :
    volume (smirnovRegion k u v) = ENNReal.ofReal ((v ^ k)⁻¹) * volume (scaledRegion k u v) := by
  have hpre : smirnovRegion k u v = (v • ·) ⁻¹' scaledRegion k u v := by
    ext ξ; simp only [mem_smirnovRegion_iff, mem_preimage, scaledRegion, mem_ofPred_eq,
      Pi.smul_apply, smul_eq_mul]
    exact ⟨fun ⟨h0, h1, hm, hlb⟩ ↦ ⟨fun i ↦ mul_nonneg hv.le (h0 i), fun i ↦ by nlinarith [h1 i],
      fun i j hij ↦ mul_le_mul_of_nonneg_left (hm hij) hv.le,
      fun i ↦ by linarith [(div_le_iff₀ hv).mp (hlb i)]⟩,
      fun ⟨h0, h1, hm, hlb⟩ ↦ ⟨fun i ↦ nonneg_of_mul_nonneg_right (h0 i) hv,
      fun i ↦ by nlinarith [h1 i], fun i j hij ↦ le_of_mul_le_mul_left (hm hij) hv,
      fun i ↦ (div_le_iff₀ hv).mpr (by linarith [hlb i])⟩⟩
  rw [hpre, Measure.addHaar_preimage_smul volume hv.ne', Module.finrank_fin_fun,
    abs_of_pos (inv_pos.mpr (pow_pos hv k))]

private lemma volume_scaledRegion (m : ℕ) {u t : ℝ} (hhi : u ≤ 1) (ht : (m + 1 : ℝ) - u ≤ t) :
    volume (scaledRegion (m + 1) u t) =
      ENNReal.ofReal ((t + u - (m + 1 : ℝ)) * (t + u) ^ m / ((m + 1).factorial : ℝ)) := by
  induction m generalizing t with
  | zero =>
    have hset : scaledRegion 1 u t = Set.univ.pi fun _ : Fin 1 ↦ Icc (1 - u) t := by
      ext ξ; simp only [scaledRegion, mem_ofPred_eq, mem_univ_pi, mem_Icc]
      refine ⟨fun ⟨_, h1, _, hlb⟩ i ↦ ?_, fun h ↦ ⟨fun i ↦ by linarith [(h i).1], fun i ↦ (h i).2,
        fun i j _ ↦ by rw [Subsingleton.elim i j], fun i ↦ ?_⟩⟩
      · obtain rfl := Subsingleton.elim i 0; exact ⟨by simpa using hlb 0, h1 0⟩
      · obtain rfl := Subsingleton.elim i 0; simpa using (h 0).1
    rw [hset, volume_pi_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, Real.volume_Icc,
      Nat.cast_zero, zero_add, pow_zero, mul_one, Nat.factorial_one, Nat.cast_one, div_one]
    congr 1; ring
  | succ m ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) (Fin.last (m + 1))).symm
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) (Fin.last (m + 1))).symm
    have hms : MeasurableSet (scaledRegion (m + 2) u t) := measurableSet_orderedBox _ t
    have he_last : ∀ (s : ℝ) (η : Fin (m + 1) → ℝ), e (s, η) (Fin.last (m + 1)) = s :=
      fun s η ↦ by simp [e]
    have he_cast : ∀ (s : ℝ) (η : Fin (m + 1) → ℝ) (j : Fin (m + 1)),
        e (s, η) (Fin.castSucc j) = η j := fun s η j ↦ by simp [e]
    have hfiber : ∀ s : ℝ, Prod.mk s ⁻¹' (e ⁻¹' scaledRegion (m + 2) u t) =
        if s ∈ Icc (((m + 1 : ℕ) + 1 : ℝ) - u) t then scaledRegion (m + 1) u s else ∅ := by
      intro s; split_ifs with hs
      · ext η; simp only [mem_preimage, scaledRegion, mem_ofPred_eq]
        constructor
        · intro ⟨h0, _, hm, hlb⟩
          exact ⟨fun j ↦ by simpa [he_cast] using h0 (Fin.castSucc j),
            fun j ↦ by simpa [he_cast, he_last] using hm (Fin.le_last (Fin.castSucc j)),
            fun i j hij ↦ by simpa [he_cast] using hm (Fin.castSucc_le_castSucc_iff.mpr hij),
            fun j ↦ by simpa [he_cast] using hlb (Fin.castSucc j)⟩
        · intro ⟨h0, hle_s, hm, hlb⟩
          have hs0 : 0 ≤ s := by have := hs.1; push_cast at this; linarith
          refine ⟨Fin.lastCases (by rw [he_last]; exact hs0) (fun j ↦ by rw [he_cast]; exact h0 j),
            Fin.lastCases (by rw [he_last]; exact hs.2)
              (fun j ↦ by rw [he_cast]; exact (hle_s j).trans hs.2),
            fun a b ↦ ?_,
            Fin.lastCases
              (by
                rw [he_last]; simp only [Fin.val_last]
                have := hs.1; push_cast at this ⊢; linarith)
              (fun j ↦ by rw [he_cast]; simpa using hlb j)⟩
          refine Fin.lastCases (fun hab ↦ ?_) (fun i ↦ Fin.lastCases (fun _ ↦ ?_)
            (fun j hab ↦ ?_) b) a
          · obtain rfl : b = Fin.last (m + 1) := le_antisymm (Fin.le_last b) hab; exact le_rfl
          · rw [he_cast, he_last]; exact hle_s i
          · rw [he_cast, he_cast]; exact hm (Fin.castSucc_le_castSucc_iff.mp hab)
      · ext η; simp only [mem_preimage, scaledRegion, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro ⟨_, h1, _, hlb⟩; apply hs
        have hlo := hlb (Fin.last (m + 1)); have hup := h1 (Fin.last (m + 1))
        rw [he_last] at hlo hup; simp only [Fin.val_last] at hlo
        exact ⟨by push_cast at hlo ⊢; linarith, hup⟩
    let g : ℝ → ℝ := fun s ↦ (s + u - (m + 1 : ℝ)) * (s + u) ^ m / ((m + 1).factorial : ℝ)
    let F : ℝ → ℝ := fun s ↦
      (s + u - ((m + 1 : ℕ) + 1 : ℝ)) * (s + u) ^ (m + 1) / ((m + 2).factorial : ℝ)
    have hvol : volume (scaledRegion (m + 2) u t) =
        ∫⁻ s in Icc (((m + 1 : ℕ) + 1 : ℝ) - u) t, ENNReal.ofReal (g s) := by
      rw [← hmp.measure_preimage_emb e.measurableEmbedding, Measure.volume_eq_prod,
        Measure.prod_apply (e.measurable hms)]
      simp_rw [hfiber]
      have h1 : ∀ s : ℝ, volume (if s ∈ Icc (((m + 1 : ℕ) + 1 : ℝ) - u) t then
          scaledRegion (m + 1) u s else ∅) = (Icc (((m + 1 : ℕ) + 1 : ℝ) - u) t).indicator
            (fun s ↦ volume (scaledRegion (m + 1) u s)) s := fun s ↦ by
        split_ifs with hs
        · exact (indicator_of_mem hs (fun s ↦ volume (scaledRegion (m + 1) u s))).symm
        · rw [measure_empty, indicator_of_notMem hs (fun s ↦ volume (scaledRegion (m + 1) u s))]
      simp_rw [h1]; rw [lintegral_indicator measurableSet_Icc]
      exact setLIntegral_congr_fun measurableSet_Icc fun s hs ↦
        ih (by have := hs.1; push_cast at this; linarith)
    have hg_cont : Continuous g := by fun_prop
    have hg_nonneg : ∀ s ∈ Icc (((m + 1 : ℕ) + 1 : ℝ) - u) t, 0 ≤ g s := fun s hs ↦ by
      have : (m + 1 : ℝ) ≤ s + u := by have := hs.1; push_cast at this; linarith
      exact div_nonneg (mul_nonneg (by linarith) (pow_nonneg (by linarith) m)) (by positivity)
    have hderiv : ∀ s : ℝ, HasDerivAt F (g s) s := fun s ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ x + u - ((m + 1 : ℕ) + 1 : ℝ)) 1 s := by
        simpa using ((hasDerivAt_id s).add_const u).sub_const (((m + 1 : ℕ) + 1 : ℝ))
      have h2 : HasDerivAt (fun x : ℝ ↦ (x + u) ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * (s + u) ^ m) s := by
        simpa [Function.comp_def] using
          (hasDerivAt_pow (m + 1) (s + u)).comp s ((hasDerivAt_id s).add_const u)
      refine ((h1.mul h2).div_const ((m + 2).factorial : ℝ)).congr_deriv ?_
      have hfac : ((m + 2).factorial : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ (m + 1)
      have hm1 : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
      have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      dsimp only [g]; rw [hfac]; push_cast; field_simp [hm1, hm2]; ring
    have hint : ∫ s in (((m + 1 : ℕ) + 1 : ℝ) - u)..t, g s = F t := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
        (hg_cont.intervalIntegrable _ _)]
      have hzero : F (((m + 1 : ℕ) + 1 : ℝ) - u) = 0 := by simp [F]
      rw [hzero, sub_zero]
    rw [hvol, ← ofReal_integral_eq_lintegral_ofReal hg_cont.integrableOn_Icc
      (ae_restrict_of_forall_mem measurableSet_Icc hg_nonneg),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht, hint]

/-- **Lemma 6.1(i)** (Daniels' exact formula, repaired): for `k ≥ 1`, `v > 0`, and `k - v ≤ u ≤ 1`,
`Q_k(u, v) = ((u + v - k) / v) * (1 + u / v) ^ (k - 1)`. -/
theorem smirnovProb_eq_daniels {k : ℕ} (hk : 1 ≤ k) {u v : ℝ}
    (hv : 0 < v) (hlo : (k : ℝ) - v ≤ u) (hhi : u ≤ 1) :
    smirnovProb k u v = ((u + v - (k : ℝ)) / v) * (1 + u / v) ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have ht : (m + 1 : ℝ) - u ≤ v := by push_cast at hlo; linarith
  rw [smirnovProb_eq_factorial_mul_volume, volume_smirnovRegion_eq_inv_pow_mul (m + 1) u hv,
    volume_scaledRegion m hhi ht, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hv.le _)),
    ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (by linarith) (pow_nonneg (by linarith) m))
      (by positivity))]
  have hfac : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
  have h1uv : 1 + u / v = (v + u) / v := by field_simp [hv.ne']
  rw [Nat.add_sub_cancel, h1uv, div_pow, pow_succ]; push_cast; field_simp [hfac, hv.ne']; ring

/-- Specialization of Daniels' formula to `u = 1` (agrees with the printed Lemma 6.1(i)). -/
theorem smirnovProb_one_eq {k : ℕ} (hk : 1 ≤ k) {v : ℝ} (hv : (k : ℝ) ≤ v) :
    smirnovProb k 1 v = ((v - (k : ℝ) + 1) / v) * (1 + 1 / v) ^ (k - 1) := by
  rw [smirnovProb_eq_daniels hk (lt_of_lt_of_le (by exact_mod_cast hk) hv) (by linarith) le_rfl]
  ring

/-- Two-sided asymptotic bound for `Q_k(1, v)` when `1 ≤ k ≤ v`. -/
theorem smirnovProb_one_asymp {k : ℕ} (hk : 1 ≤ k) {v : ℝ} (hv : (k : ℝ) ≤ v) :
    (v - (k : ℝ) + 1) / v ≤ smirnovProb k 1 v ∧
      smirnovProb k 1 v ≤ Real.exp 1 * ((v - (k : ℝ) + 1) / v) := by
  have hvpos : 0 < v := lt_of_lt_of_le (by exact_mod_cast hk) hv
  have hfac : 0 ≤ (v - (k : ℝ) + 1) / v := div_nonneg (by linarith) hvpos.le
  rw [smirnovProb_one_eq hk hv]
  have h1pow : (1 : ℝ) ≤ (1 + 1 / v) ^ (k - 1) :=
    one_le_pow₀ (by linarith [div_pos one_pos hvpos])
  refine ⟨by nlinarith, ?_⟩
  have hpow : (1 + 1 / v) ^ (k - 1) ≤ Real.exp 1 := calc
    (1 + 1 / v) ^ (k - 1) ≤ (Real.exp (1 / v)) ^ (k - 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / v)]) _
    _ = Real.exp (((k - 1 : ℕ) : ℝ) * (1 / v)) := (Real.exp_nat_mul (1 / v) (k - 1)).symm
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by
        rw [mul_one_div, div_le_one hvpos]
        exact le_trans (by exact_mod_cast Nat.sub_le k 1) hv)
  nlinarith

/-- Exact value `Q_2(1 / 2, 2) = 5 / 16`. -/
theorem smirnovProb_two_half_two : smirnovProb 2 (1 / 2) 2 = 5 / 16 := by
  rw [smirnovProb_eq_daniels (by omega) (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-- Erratum #4 counterexample: at `k = 2, u = 1 / 2, v = 2` (satisfying `1 ≤ k`, `0 < v`,
`k - v < u ≤ 1`), `Q_2(1 / 2, 2) = 5 / 16 ≠ 3 / 8 = ((w / v) * (1 + 1 / v) ^ (k - 1))`. -/
theorem smirnovProb_counterexample_printed_daniels :
    smirnovProb 2 (1 / 2) 2 ≠ ((1 / 2 + 2 - 2 : ℝ) / 2) * (1 + 1 / 2) ^ (2 - 1) := by
  rw [smirnovProb_two_half_two]; norm_num

/-! ### Uniform Upper Bound (Lemma 6.1(ii), Ford 2008 / Koukoulopoulos Lemma 3.3.1) -/

private lemma hasSum_poisson_mul_pow (lam z : ℝ) :
    HasSum (fun j : ℕ ↦ Real.exp (-lam) * lam ^ j / (j.factorial : ℝ) * z ^ j)
      (Real.exp ((z - 1) * lam)) := by
  convert (NormedSpace.expSeries_div_hasSum_exp (lam * z)).mul_left (Real.exp (-lam)) using 1
  · ext j; rw [mul_pow]; ring
  · rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]; ring_nf

private lemma hasSum_poisson_step {lam α β c : ℝ} (h : β + lam * (Real.exp α - 1) = c) :
    HasSum (fun j : ℕ ↦ (Real.exp (-lam) * lam ^ j / (j.factorial : ℝ)) *
      Real.exp (α * (j : ℝ) + β - c)) 1 := by
  convert (hasSum_poisson_mul_pow lam (Real.exp α)).mul_left (Real.exp (β - c)) using 1
  · ext j; rw [← Real.exp_nat_mul]
    rw [show Real.exp (β - c) * (Real.exp (-lam) * lam ^ j / (j.factorial : ℝ) *
      Real.exp ((j : ℝ) * α)) = Real.exp (-lam) * lam ^ j / (j.factorial : ℝ) *
      (Real.exp (β - c) * Real.exp ((j : ℝ) * α)) by ring, ← Real.exp_add]
    congr 2; ring
  · rw [← Real.exp_add, show β - c + (Real.exp α - 1) * lam = 0 by linarith, Real.exp_zero]

private lemma poisson_pmf_le_inv_sqrt {μ : ℝ} (hμ : 1 ≤ μ) (r : ℕ) :
    Real.exp (-μ) * μ ^ r / (r.factorial : ℝ) ≤ 1 / Real.sqrt μ := by
  let r0 := ⌊μ⌋₊
  have hr0_ge : 1 ≤ r0 := Nat.le_floor (by norm_num; linarith)
  have hr0_le : (r0 : ℝ) ≤ μ := Nat.floor_le (by linarith)
  have hr0_pos : (0 : ℝ) < (r0 : ℝ) := by exact_mod_cast hr0_ge
  have hmode : μ ^ r / (r.factorial : ℝ) ≤ μ ^ r0 / (r0.factorial : ℝ) := by
    rcases le_total r r0 with hle | hle
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      induction d generalizing r with
      | zero => simp [hd]
      | succ d ih =>
        have hstep : μ ^ r / (r.factorial : ℝ) ≤ μ ^ (r + 1) / ((r + 1).factorial : ℝ) := by
          rw [pow_succ, Nat.factorial_succ, Nat.cast_mul,
            div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 : ((r + 1 : ℕ) : ℝ) ≤ μ :=
            le_trans (by exact_mod_cast (show r + 1 ≤ r0 by omega)) hr0_le
          nlinarith [show 0 ≤ μ ^ r * (r.factorial : ℝ) by positivity]
        exact hstep.trans (ih (r + 1) (by omega) (by omega))
    · refine Nat.le_induction le_rfl (fun n hn ih ↦ le_trans ?_ ih) r hle
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : μ ≤ ((n + 1 : ℕ) : ℝ) := by
        have : (r0 : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hn
        linarith [Nat.lt_floor_add_one μ]
      nlinarith [show 0 ≤ μ ^ n * (n.factorial : ℝ) by positivity]
  have hrat : (μ / (r0 : ℝ)) ^ r0 ≤ Real.exp (μ - (r0 : ℝ)) := calc
    (μ / (r0 : ℝ)) ^ r0 ≤ (Real.exp ((μ - (r0 : ℝ)) / (r0 : ℝ))) ^ r0 :=
      pow_le_pow_left₀ (by positivity) (by
        have : μ / (r0 : ℝ) = (μ - (r0 : ℝ)) / (r0 : ℝ) + 1 := by field_simp [hr0_pos.ne']; ring
        rw [this]; exact Real.add_one_le_exp _) r0
    _ = Real.exp (μ - (r0 : ℝ)) := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hr0_pos.ne']
  have hnum : Real.exp (-μ) * μ ^ r0 ≤ ((r0 : ℝ) / Real.exp 1) ^ r0 := by
    have hmul : Real.exp ((r0 : ℝ) - μ) * (μ / (r0 : ℝ)) ^ r0 ≤ 1 :=
      (mul_le_mul_of_nonneg_left hrat (by positivity)).trans_eq (by rw [← Real.exp_add]; simp)
    have hrew : Real.exp (-μ) * μ ^ r0 =
        (Real.exp ((r0 : ℝ) - μ) * (μ / (r0 : ℝ)) ^ r0) * ((r0 : ℝ) / Real.exp 1) ^ r0 := by
      rw [div_pow, div_pow, ← Real.exp_nat_mul, mul_one]
      have hne1 : ((r0 : ℝ) ^ r0) ≠ 0 := by positivity
      have hne2 : Real.exp (r0 : ℝ) ≠ 0 := by positivity
      field_simp [hne1, hne2]
      rw [show Real.exp (-μ) * Real.exp (r0 : ℝ) = Real.exp ((r0 : ℝ) - μ) by
        rw [← Real.exp_add]; congr 1; ring]
    rw [hrew]; nlinarith [pow_nonneg (div_nonneg hr0_pos.le (Real.exp_pos 1).le) r0]
  have h2pi : μ ≤ 2 * Real.pi * (r0 : ℝ) := by
    have h1 : (1 : ℝ) ≤ (r0 : ℝ) := by exact_mod_cast hr0_ge
    nlinarith [Nat.lt_floor_add_one μ, Real.pi_gt_three]
  calc Real.exp (-μ) * μ ^ r / (r.factorial : ℝ)
      ≤ (Real.exp (-μ) * μ ^ r0) / (r0.factorial : ℝ) := by
        rw [mul_div_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hmode (by positivity)
    _ ≤ ((r0 : ℝ) / Real.exp 1) ^ r0 / (Real.sqrt (2 * Real.pi * r0) *
          ((r0 : ℝ) / Real.exp 1) ^ r0) :=
        div_le_div₀ (by positivity) hnum (by positivity) (Stirling.le_factorial_stirling r0)
    _ = 1 / Real.sqrt (2 * Real.pi * r0) := by
        have : ((r0 : ℝ) / Real.exp 1) ^ r0 ≠ 0 := by positivity
        field_simp [this]
    _ ≤ 1 / Real.sqrt μ :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt h2pi)

private lemma poisson_diag_ge {k : ℕ} (hk : 1 ≤ k) :
    1 / (Real.exp 1 * Real.sqrt (k : ℝ)) ≤
      Real.exp (-(k : ℝ)) * (k : ℝ) ^ k / (k.factorial : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hle := Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  rw [Function.comp_apply, Function.comp_apply, Stirling.stirlingSeq_one,
    Stirling.stirlingSeq] at hle
  have h1 := (div_le_iff₀ (by positivity : 0 < Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) *
    (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1))).mp hle
  rw [Real.sqrt_mul (by norm_num)] at h1
  have h2ne : Real.sqrt 2 ≠ 0 := by positivity
  have hfac : ((m + 1).factorial : ℝ) ≤ Real.exp 1 * Real.sqrt ((m + 1 : ℕ) : ℝ) *
      (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := h1.trans_eq (by field_simp [h2ne])
  rw [show Real.exp (-((m + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) ^ (m + 1) =
    (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) by
    rw [div_pow, ← Real.exp_nat_mul, mul_one, Real.exp_neg, div_eq_inv_mul],
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  linarith

private lemma summable_ite_of_nonneg {f : ℕ → ℝ} (hf0 : ∀ j, 0 ≤ f j) (hfs : Summable f)
    (P : ℕ → Prop) [DecidablePred P] : Summable (fun j ↦ if P j then f j else 0) :=
  hfs.of_nonneg_of_le (fun j ↦ by by_cases h : P j <;> simp [h, hf0 j])
    (fun j ↦ by by_cases h : P j <;> simp [h, hf0 j])

private lemma tsum_ite_add_ite {f : ℕ → ℝ} (hf0 : ∀ j, 0 ≤ f j) (hfs : Summable f)
    (P : ℕ → Prop) [DecidablePred P] :
    (∑' j, if P j then f j else 0) + (∑' j, if ¬ P j then f j else 0) = ∑' j, f j := by
  rw [← (summable_ite_of_nonneg hf0 hfs P).tsum_add
    (summable_ite_of_nonneg hf0 hfs (fun j ↦ ¬ P j))]
  exact tsum_congr fun j ↦ by by_cases h : P j <;> simp [h]

private noncomputable def walkSurvive (p : ℕ → ℝ) (step : ℕ → ℤ) : ℕ → ℤ → ℝ
  | 0, b => if 0 < b then 1 else 0
  | n + 1, b => if 0 < b then ∑' j, p j * walkSurvive p step n (b - step j) else 0

private lemma walkSurvive_bounds {p : ℕ → ℝ} {step : ℕ → ℤ} (hp0 : ∀ j, 0 ≤ p j)
    (hp1 : HasSum p 1) (n : ℕ) (b : ℤ) :
    0 ≤ walkSurvive p step n b ∧ walkSurvive p step n b ≤ 1 := by
  induction n generalizing b with
  | zero => unfold walkSurvive; split_ifs <;> constructor <;> norm_num
  | succ n ih =>
    unfold walkSurvive; split_ifs with hb
    · have hs : Summable (fun j ↦ p j * walkSurvive p step n (b - step j)) :=
        hp1.summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hp0 j) (ih _).1)
          (fun j ↦ mul_le_of_le_one_right (hp0 j) (ih _).2)
      exact ⟨tsum_nonneg fun j ↦ mul_nonneg (hp0 j) (ih _).1,
        (hs.tsum_le_tsum (fun j ↦ mul_le_of_le_one_right (hp0 j) (ih _).2) hp1.summable).trans_eq
          hp1.tsum_eq⟩
    · exact ⟨le_rfl, zero_le_one⟩

private def walkSet (step : ℕ → ℤ) (n : ℕ) (b : ℤ) : Set (Fin n → ℕ) :=
  {y | 0 < b ∧ ∀ r : Fin n,
    (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ r.1), step (y i)) < b}

private lemma pi_poisson_walkSet (lam : ℝ≥0) (step : ℕ → ℤ) (n : ℕ) (b : ℤ) :
    (Measure.pi fun _ : Fin n ↦ poissonMeasure lam) (walkSet step n b) =
      ENNReal.ofReal (walkSurvive (fun j ↦ Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ j /
        (j.factorial : ℝ)) step n b) := by
  let p : ℕ → ℝ := fun j ↦ Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ j / (j.factorial : ℝ)
  have hp0 : ∀ j, 0 ≤ p j := fun j ↦ by positivity
  have hp1 : HasSum p 1 := by simpa [p] using hasSum_poisson_mul_pow (lam : ℝ) 1
  induction n generalizing b with
  | zero =>
    unfold walkSurvive; split_ifs with hb
    · rw [show walkSet step 0 b = Set.univ from by ext y; simp [walkSet, hb], measure_univ,
        ENNReal.ofReal_one]
    · rw [show walkSet step 0 b = ∅ from by ext y; simp [walkSet, hb], measure_empty,
        ENNReal.ofReal_zero]
  | succ n ih =>
    unfold walkSurvive; split_ifs with hb
    · let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℕ) 0).symm
      have hmp : MeasurePreserving e
          ((poissonMeasure lam).prod (Measure.pi fun _ : Fin n ↦ poissonMeasure lam))
          (Measure.pi fun _ : Fin (n + 1) ↦ poissonMeasure lam) :=
        (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ poissonMeasure lam) 0).symm
      have hfib : ∀ j : ℕ, Prod.mk j ⁻¹' (e ⁻¹' walkSet step (n + 1) b) =
          walkSet step n (b - step j) := fun j ↦ by
        ext y; simp only [mem_preimage, walkSet, mem_ofPred_eq, e,
          MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply, Fin.insertNth_zero']
        have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i.1 ≤ 0),
            step (Fin.cons (α := fun _ ↦ ℕ) j y i) = step j := by
          rw [show Finset.univ.filter (fun i : Fin (n + 1) ↦ i.1 ≤ 0) = {0} from by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Nat.le_zero, Fin.ext_iff, Fin.val_zero], Finset.sum_singleton, Fin.cons_zero]
        have hs : ∀ r : Fin n, ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i.1 ≤ r.succ.1),
            step (Fin.cons (α := fun _ ↦ ℕ) j y i) = step j +
              ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ r.1), step (y i) := fun r ↦ by
          rw [Finset.sum_filter, Fin.sum_univ_succ]
          simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte, Fin.cons_zero, Fin.val_succ,
            Nat.add_le_add_iff_right, Fin.cons_succ]
          rw [← Finset.sum_filter]
        refine ⟨fun ⟨_, hall⟩ ↦ ⟨by have := hall 0; rw [Fin.val_zero, h0] at this; omega, fun r ↦ by
          have := hall r.succ; rw [hs r] at this; omega⟩, fun ⟨hb', hall⟩ ↦ ⟨hb, Fin.cases ?_ ?_⟩⟩
        · rw [Fin.val_zero, h0]; omega
        · intro r; rw [hs r]; have := hall r; omega
      have hsum : Summable (fun j ↦ p j * walkSurvive p step n (b - step j)) :=
        hp1.summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hp0 j) (walkSurvive_bounds hp0 hp1 n _).1)
          (fun j ↦ mul_le_of_le_one_right (hp0 j) (walkSurvive_bounds hp0 hp1 n _).2)
      rw [← hmp.measure_preimage_emb e.measurableEmbedding, Measure.prod_apply .of_discrete]
      simp_rw [hfib, ih]
      rw [lintegral_countable']
      simp_rw [poissonMeasure_singleton]
      rw [ENNReal.ofReal_tsum_of_nonneg
        (fun j ↦ mul_nonneg (hp0 j) (walkSurvive_bounds hp0 hp1 n _).1) hsum]
      exact tsum_congr fun j ↦ by
        rw [mul_comm, ← ENNReal.ofReal_mul (hp0 j)]
    · rw [show walkSet step (n + 1) b = ∅ from by ext y; simp [walkSet, hb], measure_empty,
        ENNReal.ofReal_zero]

private lemma walkSurvive_martingale_step {p : ℕ → ℝ} {step : ℕ → ℤ} {θ c K : ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : HasSum p 1) (hθ : 0 ≤ θ) (hc : 0 ≤ c) (hK : 1 ≤ K)
    (hmart : HasSum (fun j ↦ p j * Real.exp (θ * (step j : ℝ) - c)) 1)
    (hovershoot : ∀ a : ℤ, 1 ≤ a →
      ∑' j, (if a ≤ step j then p j * Real.exp (θ * ((step j - a : ℤ) : ℝ)) else 0) ≤
        K * ∑' j, (if a ≤ step j then p j else 0))
    (n : ℕ) (b : ℤ) (hb : 0 < b) :
    1 ≤ K * Real.exp (θ * (b : ℝ)) * (1 - walkSurvive p step n b) +
      Real.exp (θ * (b : ℝ) - c * (n : ℝ)) * walkSurvive p step n b := by
  induction n generalizing b with
  | zero =>
    simp only [walkSurvive, hb, ↓reduceIte, sub_self, mul_zero, zero_add, Nat.cast_zero,
      sub_zero, mul_one]
    exact Real.one_le_exp (mul_nonneg hθ (by exact_mod_cast hb.le))
  | succ n ih =>
    let q : ℕ → ℝ := fun j ↦ p j * Real.exp (θ * (step j : ℝ) - c)
    let f1 : ℕ → ℝ := fun j ↦ p j * (1 - walkSurvive p step n (b - step j))
    let f2 : ℕ → ℝ := fun j ↦ p j * walkSurvive p step n (b - step j)
    have hq0 : ∀ j, 0 ≤ q j := fun j ↦ mul_nonneg (hp0 j) (Real.exp_pos _).le
    have hf1_0 : ∀ j, 0 ≤ f1 j := fun j ↦
      mul_nonneg (hp0 j) (sub_nonneg.mpr (walkSurvive_bounds (step := step) hp0 hp1 n _).2)
    have hf2_0 : ∀ j, 0 ≤ f2 j := fun j ↦
      mul_nonneg (hp0 j) (walkSurvive_bounds (step := step) hp0 hp1 n _).1
    have hf1_s : Summable f1 := hp1.summable.of_nonneg_of_le hf1_0 fun j ↦
      mul_le_of_le_one_right (hp0 j)
        (by linarith [(walkSurvive_bounds (step := step) hp0 hp1 n (b - step j)).1])
    have hf2_s : Summable f2 := hp1.summable.of_nonneg_of_le hf2_0 fun j ↦
      mul_le_of_le_one_right (hp0 j) (walkSurvive_bounds (step := step) hp0 hp1 n _).2
    have hpart1 : (∑' j, if step j < b then q j else 0) ≤
        K * Real.exp (θ * (b : ℝ)) * (∑' j, if step j < b then f1 j else 0) +
        Real.exp (θ * (b : ℝ) - c * ((n + 1 : ℕ) : ℝ)) *
          (∑' j, if step j < b then f2 j else 0) := by
      have hs1 := (summable_ite_of_nonneg hf1_0 hf1_s (fun j ↦ step j < b)).mul_left
        (K * Real.exp (θ * (b : ℝ)))
      have hs2 := (summable_ite_of_nonneg hf2_0 hf2_s (fun j ↦ step j < b)).mul_left
        (Real.exp (θ * (b : ℝ) - c * ((n + 1 : ℕ) : ℝ)))
      rw [← tsum_mul_left, ← tsum_mul_left, ← hs1.tsum_add hs2]
      refine (summable_ite_of_nonneg hq0 hmart.summable _).tsum_le_tsum (fun j ↦ ?_) (hs1.add hs2)
      split_ifs with hj
      · have hmul := mul_le_mul_of_nonneg_left (ih (b - step j) (by omega)) (hq0 j)
        rw [mul_one, mul_add] at hmul
        refine hmul.trans (add_le_add ?_ (le_of_eq ?_))
        · have he : Real.exp (θ * (step j : ℝ) - c) * Real.exp (θ * ((b - step j : ℤ) : ℝ)) ≤
              Real.exp (θ * (b : ℝ)) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by push_cast; linarith)
          calc q j * (K * Real.exp (θ * ((b - step j : ℤ) : ℝ)) *
                (1 - walkSurvive p step n (b - step j)))
              = K * (Real.exp (θ * (step j : ℝ) - c) *
                  Real.exp (θ * ((b - step j : ℤ) : ℝ))) * f1 j := by simp only [q, f1]; ring
            _ ≤ K * Real.exp (θ * (b : ℝ)) * f1 j :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by linarith)) (hf1_0 j)
        · have he : Real.exp (θ * (step j : ℝ) - c) *
              Real.exp (θ * ((b - step j : ℤ) : ℝ) - c * (n : ℝ)) =
              Real.exp (θ * (b : ℝ) - c * ((n + 1 : ℕ) : ℝ)) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
          calc q j * (Real.exp (θ * ((b - step j : ℤ) : ℝ) - c * (n : ℝ)) *
                walkSurvive p step n (b - step j))
              = (Real.exp (θ * (step j : ℝ) - c) *
                  Real.exp (θ * ((b - step j : ℤ) : ℝ) - c * (n : ℝ))) * f2 j := by
                simp only [q, f2]; ring
            _ = _ := by rw [he]
      · simp
    have hpart2 : (∑' j, if ¬ step j < b then q j else 0) ≤
        K * Real.exp (θ * (b : ℝ)) * (∑' j, if ¬ step j < b then f1 j else 0) +
        Real.exp (θ * (b : ℝ) - c * ((n + 1 : ℕ) : ℝ)) *
          (∑' j, if ¬ step j < b then f2 j else 0) := by
      simp_rw [not_lt]
      have hov_s : Summable (fun j ↦ if b ≤ step j then
          p j * Real.exp (θ * ((step j - b : ℤ) : ℝ)) else 0) :=
        (hmart.summable.mul_left (Real.exp (c - θ * (b : ℝ)))).of_nonneg_of_le
          (fun j ↦ by
            split_ifs
            · exact mul_nonneg (hp0 j) (Real.exp_pos _).le
            · exact le_rfl)
          (fun j ↦ by
            split_ifs
            · refine le_of_eq ?_
              rw [show Real.exp (c - θ * (b : ℝ)) * (p j * Real.exp (θ * (step j : ℝ) - c)) =
                p j * (Real.exp (c - θ * (b : ℝ)) * Real.exp (θ * (step j : ℝ) - c)) by ring,
                ← Real.exp_add]; congr 2; push_cast; ring
            · exact mul_nonneg (Real.exp_pos _).le (hq0 j))
      have h1 : (∑' j, if b ≤ step j then q j else 0) ≤ Real.exp (θ * (b : ℝ)) *
          ∑' j, (if b ≤ step j then p j * Real.exp (θ * ((step j - b : ℤ) : ℝ)) else 0) := by
        rw [← tsum_mul_left]
        refine (summable_ite_of_nonneg hq0 hmart.summable _).tsum_le_tsum (fun j ↦ ?_)
          (hov_s.mul_left _)
        split_ifs
        · dsimp only [q]
          rw [show Real.exp (θ * (b : ℝ)) * (p j * Real.exp (θ * ((step j - b : ℤ) : ℝ))) =
            p j * (Real.exp (θ * (b : ℝ)) * Real.exp (θ * ((step j - b : ℤ) : ℝ))) by ring,
            ← Real.exp_add]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by push_cast; linarith)) (hp0 j)
        · simp
      have hzero : ∀ j, b ≤ step j → walkSurvive p step n (b - step j) = 0 := fun j hj ↦ by
        cases n <;> (unfold walkSurvive; split_ifs <;> first | omega | rfl)
      have hf1_eq : (∑' j, if b ≤ step j then p j else 0) =
          ∑' j, if b ≤ step j then f1 j else 0 := tsum_congr fun j ↦ by
        split_ifs with hj
        · simp [f1, hzero j hj]
        · rfl
      have hf2_eq : (∑' j, if b ≤ step j then f2 j else 0) = 0 := by
        convert tsum_zero with j
        split_ifs with hj
        · simp [f2, hzero j hj]
        · rfl
      rw [hf2_eq, mul_zero, add_zero, ← hf1_eq]
      exact (h1.trans (mul_le_mul_of_nonneg_left (hovershoot b (by omega))
        (Real.exp_pos _).le)).trans_eq (by ring)
    have hsf2 : ∑' j, f2 j = walkSurvive p step (n + 1) b := by simp [walkSurvive, hb, f2]
    have hsf1 : ∑' j, f1 j = 1 - walkSurvive p step (n + 1) b := by
      rw [← hsf2, ← hp1.tsum_eq, ← hp1.summable.tsum_sub hf2_s]
      exact tsum_congr fun j ↦ by simp [f1, f2]; ring
    have hadd := add_le_add hpart1 hpart2
    rw [tsum_ite_add_ite hq0 hmart.summable, hmart.tsum_eq] at hadd
    calc (1 : ℝ) ≤ _ := hadd
      _ = K * Real.exp (θ * (b : ℝ)) * ((∑' j, if step j < b then f1 j else 0) +
            (∑' j, if ¬ step j < b then f1 j else 0)) +
          Real.exp (θ * (b : ℝ) - c * ((n + 1 : ℕ) : ℝ)) *
            ((∑' j, if step j < b then f2 j else 0) +
              (∑' j, if ¬ step j < b then f2 j else 0)) := by ring
      _ = _ := by rw [tsum_ite_add_ite hf1_0 hf1_s, tsum_ite_add_ite hf2_0 hf2_s, hsf1, hsf2]

private lemma walkSurvive_le_of_martingale {p : ℕ → ℝ} {step : ℕ → ℤ} {θ K : ℝ} {M : ℕ}
    (hM : 1 ≤ M) (hp0 : ∀ j, 0 ≤ p j) (hp1 : HasSum p 1) (hθ : 0 ≤ θ) (hK : 1 ≤ K)
    (hmart : HasSum (fun j ↦ p j * Real.exp (θ * (step j : ℝ) - (1 : ℝ) / (M : ℝ))) 1)
    (hovershoot : ∀ a : ℤ, 1 ≤ a →
      ∑' j, (if a ≤ step j then p j * Real.exp (θ * ((step j - a : ℤ) : ℝ)) else 0) ≤
        K * ∑' j, (if a ≤ step j then p j else 0))
    {b : ℤ} (hb : 0 < b) :
    walkSurvive p step M b ≤ 2 * (K - 1 + θ * (b : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have h1 := walkSurvive_martingale_step hp0 hp1 hθ (by positivity) hK hmart hovershoot M b hb
  rw [one_div_mul_cancel hMpos.ne'] at h1
  set s := walkSurvive p step M b
  have hs0 : 0 ≤ s := (walkSurvive_bounds (step := step) hp0 hp1 M b).1
  have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(θ * (b : ℝ)))).le
  have he1 : Real.exp (-(θ * (b : ℝ))) * (K * Real.exp (θ * (b : ℝ)) * (1 - s)) = K * (1 - s) := by
    rw [show Real.exp (-(θ * (b : ℝ))) * (K * Real.exp (θ * (b : ℝ)) * (1 - s)) =
      (Real.exp (-(θ * (b : ℝ))) * Real.exp (θ * (b : ℝ))) * (K * (1 - s)) by ring,
      ← Real.exp_add]; simp
  have he2 : Real.exp (-(θ * (b : ℝ))) * (Real.exp (θ * (b : ℝ) - 1) * s) = Real.exp (-1) * s := by
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [mul_one, mul_add, he1, he2] at hmul
  have hm1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  nlinarith [Real.add_one_le_exp (-(θ * (b : ℝ)))]

private lemma poisson_overshoot_le {lam θ : ℝ} (hlam0 : 0 < lam) (hlam2 : lam ≤ 2)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (a : ℤ) (ha : 1 ≤ a) :
    ∑' j : ℕ, (if a ≤ (j : ℤ) - 1 then
        (Real.exp (-lam) * lam ^ j / (j.factorial : ℝ)) *
          Real.exp (θ * ((((j : ℤ) - 1) - a : ℤ) : ℝ)) else 0) ≤
      (1 + 6 * Real.exp 6 * θ) *
        ∑' j : ℕ, (if a ≤ (j : ℤ) - 1 then
          Real.exp (-lam) * lam ^ j / (j.factorial : ℝ) else 0) := by
  let a0 : ℕ := (a + 1).toNat
  have ha0 : (a0 : ℤ) = a + 1 := Int.toNat_of_nonneg (by omega)
  let p : ℕ → ℝ := fun j ↦ Real.exp (-lam) * lam ^ j / (j.factorial : ℝ)
  have hp0 : ∀ j, 0 ≤ p j := fun j ↦ by positivity
  have hp_sum : Summable p := by simpa [p] using (hasSum_poisson_mul_pow lam 1).summable
  have hshift : ∀ {f : ℕ → ℝ}, (∀ j, 0 ≤ f j) → Summable f →
      (∑' j : ℕ, if a0 ≤ j then f j else 0) = ∑' r : ℕ, f (a0 + r) := fun hf0 hfs ↦ by
    rw [← (summable_ite_of_nonneg hf0 hfs (fun j ↦ a0 ≤ j)).sum_add_tsum_nat_add a0,
      Finset.sum_eq_zero (fun j hj ↦ by simp [not_le.mpr (Finset.mem_range.mp hj)]), zero_add]
    exact tsum_congr fun r ↦ by simp [add_comm]
  have hexp_sum : Summable (fun j : ℕ ↦ p j * Real.exp (θ * ((j : ℝ) - (a0 : ℝ)))) := by
    refine ((hasSum_poisson_mul_pow lam (Real.exp θ)).mul_left
      (Real.exp (-(θ * (a0 : ℝ))))).summable.congr fun j ↦ ?_
    simp only [p, ← Real.exp_nat_mul]
    rw [show Real.exp (-(θ * (a0 : ℝ))) * (Real.exp (-lam) * lam ^ j / (j.factorial : ℝ) *
      Real.exp ((j : ℝ) * θ)) = Real.exp (-lam) * lam ^ j / (j.factorial : ℝ) *
      (Real.exp (-(θ * (a0 : ℝ))) * Real.exp ((j : ℝ) * θ)) by ring, ← Real.exp_add]
    congr 2; ring
  have hcond : ∀ j : ℕ, (a ≤ (j : ℤ) - 1) ↔ a0 ≤ j := fun j ↦ by omega
  have hlhs : ∑' j : ℕ, (if a ≤ (j : ℤ) - 1 then
      p j * Real.exp (θ * ((((j : ℤ) - 1) - a : ℤ) : ℝ)) else 0) =
      ∑' r : ℕ, p (a0 + r) * Real.exp (θ * (r : ℝ)) := by
    have hrew : (fun j : ℕ ↦ if a ≤ (j : ℤ) - 1 then
        p j * Real.exp (θ * ((((j : ℤ) - 1) - a : ℤ) : ℝ)) else 0) =
        fun j : ℕ ↦ if a0 ≤ j then p j * Real.exp (θ * ((j : ℝ) - (a0 : ℝ))) else 0 := by
      ext j
      simp only [hcond j]
      split_ifs
      · congr 3; have : (a0 : ℝ) = (a : ℝ) + 1 := by exact_mod_cast ha0
        push_cast; linarith
      · rfl
    rw [hrew, hshift (fun j ↦ mul_nonneg (hp0 j) (Real.exp_pos _).le) hexp_sum]
    exact tsum_congr fun r ↦ by congr 2; push_cast; ring
  have hrhs : ∑' j : ℕ, (if a ≤ (j : ℤ) - 1 then p j else 0) = ∑' r : ℕ, p (a0 + r) := by
    have hrew : (fun j : ℕ ↦ if a ≤ (j : ℤ) - 1 then p j else 0) =
        fun j : ℕ ↦ if a0 ≤ j then p j else 0 := by
      ext j; simp only [hcond j]
    rw [hrew]; exact hshift hp0 hp_sum
  rw [hlhs, hrhs]
  have hsum_p : Summable (fun r : ℕ ↦ p (a0 + r)) := by
    simpa [add_comm] using (summable_nat_add_iff a0).mpr hp_sum
  have hdom : ∀ r : ℕ, p (a0 + r) ≤ p a0 * (lam ^ r / (r.factorial : ℝ)) := fun r ↦ by
    dsimp only [p]; rw [pow_add]
    have hfac : (a0.factorial : ℝ) * (r.factorial : ℝ) ≤ ((a0 + r).factorial : ℝ) := by
      have h1 : a0.factorial * r.factorial ≤ (a0 + r).choose r * a0.factorial * r.factorial :=
        Nat.mul_le_mul_right _
          (Nat.le_mul_of_pos_left _ (Nat.choose_pos (Nat.le_add_left r a0)))
      exact_mod_cast h1.trans_eq (Nat.add_choose_mul_factorial_mul_factorial a0 r)
    rw [show Real.exp (-lam) * lam ^ a0 / (a0.factorial : ℝ) * (lam ^ r / (r.factorial : ℝ)) =
      (Real.exp (-lam) * (lam ^ a0 * lam ^ r)) / ((a0.factorial : ℝ) * (r.factorial : ℝ)) by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
  have hhas : HasSum (fun r : ℕ ↦ p a0 *
      ((lam * Real.exp θ) ^ r / (r.factorial : ℝ) - lam ^ r / (r.factorial : ℝ)))
      (p a0 * (Real.exp (lam * Real.exp θ) - Real.exp lam)) := by
    have h1 := NormedSpace.expSeries_div_hasSum_exp (lam * Real.exp θ)
    have h2 := NormedSpace.expSeries_div_hasSum_exp lam
    rw [← Real.exp_eq_exp_ℝ] at h1 h2; exact (h1.sub h2).mul_left (p a0)
  have hpt : ∀ r : ℕ, p (a0 + r) * (Real.exp (θ * (r : ℝ)) - 1) ≤ p a0 *
      ((lam * Real.exp θ) ^ r / (r.factorial : ℝ) - lam ^ r / (r.factorial : ℝ)) := fun r ↦
    (mul_le_mul_of_nonneg_right (hdom r)
      (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hθ0 (Nat.cast_nonneg r))))).trans_eq
      (by rw [mul_pow, ← Real.exp_nat_mul, mul_comm (r : ℝ) θ]; ring)
  have hsum_diff : Summable (fun r : ℕ ↦ p (a0 + r) * (Real.exp (θ * (r : ℝ)) - 1)) :=
    hhas.summable.of_nonneg_of_le (fun r ↦ mul_nonneg (hp0 _)
      (sub_nonneg.mpr (Real.one_le_exp (by positivity)))) hpt
  have hexp_diff : Real.exp (lam * Real.exp θ) - Real.exp lam ≤ 6 * Real.exp 6 * θ := by
    have hstep1 : ∀ x : ℝ, Real.exp x - 1 ≤ x * Real.exp x := fun x ↦ by
      have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h; linarith
    have he3 : Real.exp θ ≤ 3 :=
      (Real.exp_le_exp.mpr hθ1).trans (by linarith [Real.exp_one_lt_d9])
    have harg : lam * (Real.exp θ - 1) ≤ 6 * θ := by nlinarith [hstep1 θ, Real.one_le_exp hθ0]
    calc Real.exp (lam * Real.exp θ) - Real.exp lam
        = Real.exp lam * (Real.exp (lam * (Real.exp θ - 1)) - 1) := by
          rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp lam * (lam * (Real.exp θ - 1) * Real.exp (lam * (Real.exp θ - 1))) :=
          mul_le_mul_of_nonneg_left (hstep1 _) (Real.exp_pos _).le
      _ = lam * (Real.exp θ - 1) * Real.exp (lam * Real.exp θ) := by
          rw [show Real.exp lam * (lam * (Real.exp θ - 1) * Real.exp (lam * (Real.exp θ - 1))) =
            lam * (Real.exp θ - 1) * (Real.exp lam * Real.exp (lam * (Real.exp θ - 1))) by ring,
            ← Real.exp_add]; congr 2; ring
      _ ≤ (6 * θ) * Real.exp 6 := mul_le_mul harg (Real.exp_le_exp.mpr (by nlinarith))
          (Real.exp_pos _).le (by linarith)
      _ = 6 * Real.exp 6 * θ := by ring
  rw [show ∑' r : ℕ, p (a0 + r) * Real.exp (θ * (r : ℝ)) =
      (∑' r : ℕ, p (a0 + r)) + ∑' r : ℕ, p (a0 + r) * (Real.exp (θ * (r : ℝ)) - 1) from by
    rw [← hsum_p.tsum_add hsum_diff]; exact tsum_congr fun r ↦ by ring]
  have hdiff_le := (hsum_diff.tsum_le_tsum hpt hhas.summable).trans_eq hhas.tsum_eq
  have hpa0_le : p a0 ≤ ∑' r : ℕ, p (a0 + r) := by
    simpa using hsum_p.le_tsum 0 (fun _ _ ↦ hp0 _)
  linarith [mul_le_mul_of_nonneg_left hexp_diff (hp0 a0),
    mul_le_mul_of_nonneg_right hpa0_le (by positivity : 0 ≤ 6 * Real.exp 6 * θ)]

private lemma le_of_quad_le {c2 a c0 θ : ℝ} (hc2 : 0 < c2) (ha : 0 ≤ a) (hc0 : 0 < c0)
    (hq : c2 * θ ^ 2 - a * θ ≤ c0) : θ ≤ a / c2 + Real.sqrt (c0 / c2) := by
  by_contra hgt; push Not at hgt
  set r := Real.sqrt (c0 / c2)
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos hc0 hc2)
  have h1 : r < θ := by linarith [div_nonneg ha hc2.le]
  have h2 : c2 * r < c2 * θ - a := by
    have := mul_lt_mul_of_pos_left hgt hc2
    rw [mul_add, mul_div_cancel₀ _ hc2.ne'] at this
    linarith
  have h3 := mul_lt_mul'' h1 h2 hr.le (mul_pos hc2 hr).le
  have h4 : r * (c2 * r) = c0 := by
    rw [show r * (c2 * r) = c2 * (r * r) by ring, Real.mul_self_sqrt (div_pos hc0 hc2).le,
      mul_div_cancel₀ _ hc2.ne']
  nlinarith

private lemma exp_neg_ge_quad {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    1 - θ + θ ^ 2 / 4 ≤ Real.exp (-θ) := by
  let h : ℝ → ℝ := fun t ↦ Real.exp (-t) - (1 - t + t ^ 2 / 4)
  have hmono : MonotoneOn h (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    have ht' := interior_subset ht
    have hd : HasDerivAt h (-Real.exp (-t) + 1 - t / 2) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      have h2 : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 4) (-1 + t / 2) t := by
        have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 4) (t / 2) t :=
          ((hasDerivAt_pow 2 t).div_const 4).congr_deriv (by ring)
        simpa [Pi.sub_def, Pi.add_def] using
          ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add hp
      exact (h1.sub h2).congr_deriv (by ring)
    rw [hd.deriv]
    have hsum3 : 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
      simpa [Finset.sum_range_succ, Nat.factorial] using Real.sum_le_exp_of_nonneg ht'.1 3
    have hprod : 1 ≤ (1 - t / 2) * Real.exp t := by
      have h1 := mul_le_mul_of_nonneg_left hsum3 (show 0 ≤ 1 - t / 2 by linarith [ht'.2])
      nlinarith [sq_nonneg t, ht'.1, ht'.2, show t ^ 2 ≤ 1 by nlinarith [ht'.1, ht'.2]]
    have : Real.exp (-t) ≤ 1 - t / 2 := by
      rw [Real.exp_neg]; exact (inv_le_iff_one_le_mul₀ (Real.exp_pos t)).mpr (by linarith)
    linarith
  have := hmono ⟨le_rfl, zero_le_one⟩ ⟨hθ0, hθ1⟩ hθ0
  simp only [h, neg_zero, Real.exp_zero] at this; linarith

private lemma walkSurvive_right_bound {lam : ℝ} {M : ℕ} (hM : 5 ≤ M)
    (hlam_lo : 16 / 17 < lam) (hlam_hi : lam < 16 / 15) {b : ℤ} (hb : 0 < b) :
    walkSurvive (fun j ↦ Real.exp (-lam) * lam ^ j / (j.factorial : ℝ))
      (fun j ↦ 1 - (j : ℤ)) M b ≤
      2 * (b : ℝ) * (8 * max (lam - 1) 0 + 3 / Real.sqrt (M : ℝ)) := by
  let ψ : ℝ → ℝ := fun θ ↦ θ + lam * (Real.exp (-θ) - 1)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hψ1 : 1 / (M : ℝ) ≤ ψ 1 := by
    have he : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have hinv : 1 / (M : ℝ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hM)
    dsimp only [ψ]; nlinarith
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hθeq⟩ := intermediate_value_Icc zero_le_one
    (by fun_prop : ContinuousOn ψ _) ⟨by simp [ψ], hψ1⟩
  have hθ_le : θ ≤ 8 * max (lam - 1) 0 + 3 / Real.sqrt (M : ℝ) := by
    have hq : (1 / 8 : ℝ) * θ ^ 2 - max (lam - 1) 0 * θ ≤ 1 / (M : ℝ) := by
      have h1 := exp_neg_ge_quad hθ0 hθ1
      have h2 : (1 - lam) * θ + (lam / 4) * θ ^ 2 ≤ ψ θ := by dsimp only [ψ]; nlinarith
      nlinarith [sq_nonneg θ, le_max_left (lam - 1) (0 : ℝ)]
    have hle := le_of_quad_le (by norm_num : (0 : ℝ) < 1 / 8) (le_max_right _ _) (by positivity) hq
    have hsq : Real.sqrt ((1 / (M : ℝ)) / (1 / 8)) ≤ 3 / Real.sqrt (M : ℝ) := by
      rw [show (1 / (M : ℝ)) / (1 / 8 : ℝ) = 8 / (M : ℝ) by ring, Real.sqrt_div (by norm_num)]
      exact div_le_div_of_nonneg_right
        (by rw [Real.sqrt_le_left (by norm_num)]; norm_num) (by positivity)
    linarith
  let p : ℕ → ℝ := fun j ↦ Real.exp (-lam) * lam ^ j / (j.factorial : ℝ)
  have hp1 : HasSum p 1 := by simpa [p] using hasSum_poisson_mul_pow lam 1
  have hmart : HasSum (fun j : ℕ ↦ p j * Real.exp (θ * ((1 - (j : ℤ) : ℤ) : ℝ) - 1 / (M : ℝ)))
      1 := (hasSum_poisson_step hθeq).congr_fun fun j ↦ by simp only [p]; congr 2; push_cast; ring
  have hov : ∀ a : ℤ, 1 ≤ a →
      ∑' j : ℕ, (if a ≤ 1 - (j : ℤ) then
        p j * Real.exp (θ * (((1 - (j : ℤ)) - a : ℤ) : ℝ)) else 0) ≤
        1 * ∑' j : ℕ, (if a ≤ 1 - (j : ℤ) then p j else 0) := fun a ha ↦ by
    rw [one_mul]
    exact le_of_eq (tsum_congr fun j ↦ by
      split_ifs with hj
      · simp [show (1 - (j : ℤ)) - a = 0 by omega]
      · rfl)
  have hbd := walkSurvive_le_of_martingale (by omega) (fun _ ↦ by positivity) hp1 hθ0 le_rfl
    hmart hov hb
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb.le
  calc walkSurvive p (fun j ↦ 1 - (j : ℤ)) M b ≤ 2 * (b : ℝ) * θ := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hθ_le (by positivity)

private lemma walkSurvive_left_bound {lam : ℝ} {M : ℕ} (hM : 5 ≤ M)
    (hlam_lo : 16 / 17 < lam) (hlam_hi : lam < 16 / 15) {b : ℤ} (hb : 0 < b) :
    walkSurvive (fun j ↦ Real.exp (-lam) * lam ^ j / (j.factorial : ℝ))
      (fun j ↦ (j : ℤ) - 1) M b ≤
      2 * (1 + 6 * Real.exp 6) * (b : ℝ) * (4 * max (1 - lam) 0 + 2 / Real.sqrt (M : ℝ)) := by
  let φ : ℝ → ℝ := fun θ ↦ -θ + lam * (Real.exp θ - 1)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hφ1 : 1 / (M : ℝ) ≤ φ 1 := by
    have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hinv : 1 / (M : ℝ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hM)
    dsimp only [φ]; nlinarith
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hθeq⟩ := intermediate_value_Icc zero_le_one
    (by fun_prop : ContinuousOn φ _) ⟨by simp [φ], hφ1⟩
  have hθ_le : θ ≤ 4 * max (1 - lam) 0 + 2 / Real.sqrt (M : ℝ) := by
    have hq : (1 / 4 : ℝ) * θ ^ 2 - max (1 - lam) 0 * θ ≤ 1 / (M : ℝ) := by
      have h1 : 1 + θ + θ ^ 2 / 2 ≤ Real.exp θ := by
        simpa [Finset.sum_range_succ, Nat.factorial] using Real.sum_le_exp_of_nonneg hθ0 3
      have h2 : (lam - 1) * θ + (lam / 2) * θ ^ 2 ≤ φ θ := by dsimp only [φ]; nlinarith
      nlinarith [sq_nonneg θ, le_max_left (1 - lam) (0 : ℝ)]
    have hle := le_of_quad_le (by norm_num : (0 : ℝ) < 1 / 4) (le_max_right _ _) (by positivity) hq
    have hsq : Real.sqrt ((1 / (M : ℝ)) / (1 / 4)) = 2 / Real.sqrt (M : ℝ) := by
      rw [show (1 / (M : ℝ)) / (1 / 4 : ℝ) = 4 / (M : ℝ) by ring, Real.sqrt_div (by norm_num),
        show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num]
    linarith
  let p : ℕ → ℝ := fun j ↦ Real.exp (-lam) * lam ^ j / (j.factorial : ℝ)
  have hp1 : HasSum p 1 := by simpa [p] using hasSum_poisson_mul_pow lam 1
  have hmart : HasSum (fun j : ℕ ↦ p j * Real.exp (θ * (((j : ℤ) - 1 : ℤ) : ℝ) - 1 / (M : ℝ)))
      1 := (hasSum_poisson_step hθeq).congr_fun fun j ↦ by simp only [p]; congr 2; push_cast; ring
  have hbd := walkSurvive_le_of_martingale (by omega) (fun _ ↦ by positivity) hp1 hθ0
    (by linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (Real.exp_pos 6).le) hθ0])
    hmart (poisson_overshoot_le (by linarith) (by linarith) hθ0 hθ1) hb
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  calc walkSurvive p (fun j ↦ (j : ℤ) - 1) M b ≤ 2 * ((b : ℝ) + 6 * Real.exp 6) * θ := by linarith
    _ ≤ 2 * (1 + 6 * Real.exp 6) * (b : ℝ) * θ := by
        nlinarith [hθ0, show (b : ℝ) + 6 * Real.exp 6 ≤ (1 + 6 * Real.exp 6) * (b : ℝ) by
          nlinarith [Real.exp_pos 6]]
    _ ≤ _ := mul_le_mul_of_nonneg_left hθ_le (by positivity)

/-! ### Poissonization Bridge via `TauCeti` Multinomial–Poisson Coupling -/

private abbrev BinIdx (M : ℕ) : Type := (Fin M ⊕ Fin M) ⊕ Unit

private lemma smirnovProb_le_poisson_prod {k M : ℕ} {u v : ℝ}
    (hk : 1 ≤ k) (hu : 0 < u) (hv : 0 < v)
    (hM : 2 * (M : ℝ) ≤ v) (hmid : 1 ≤ (k : ℝ) * (v - 2 * (M : ℝ)) / v) :
    let lam : ℝ := (k : ℝ) / v
    smirnovProb k u v ≤
      (Real.exp 1 * Real.sqrt (k : ℝ) / Real.sqrt ((k : ℝ) * (v - 2 * (M : ℝ)) / v)) *
        walkSurvive (fun j ↦ Real.exp (-lam) * lam ^ j / (j.factorial : ℝ))
          (fun j ↦ (j : ℤ) - 1) M (⌊u⌋₊ + 1) *
        walkSurvive (fun j ↦ Real.exp (-lam) * lam ^ j / (j.factorial : ℝ))
          (fun j ↦ 1 - (j : ℤ)) M (⌊u + v - (k : ℝ)⌋₊ + 1) := by
  intro lam
  let bL : ℤ := (⌊u⌋₊ : ℤ) + 1; let bR : ℤ := (⌊u + v - (k : ℝ)⌋₊ : ℤ) + 1
  let bin : ℝ → BinIdx M := fun t ↦
    if h1 : 0 ≤ t ∧ t < (M : ℝ) / v then
      Sum.inl (Sum.inl ⟨⌊t * v⌋₊,
        (Nat.floor_lt (mul_nonneg h1.1 hv.le)).mpr ((lt_div_iff₀ hv).mp h1.2)⟩)
    else if h2 : 1 - (M : ℝ) / v < t ∧ t ≤ 1 then
      Sum.inl (Sum.inr ⟨⌊(1 - t) * v⌋₊,
        (Nat.floor_lt (mul_nonneg (by linarith [h2.2]) hv.le)).mpr
          (by have := (lt_div_iff₀ hv).mp (by linarith [h2.1] : 1 - t < (M : ℝ) / v); linarith)⟩)
    else Sum.inr ()
  have hpreL : ∀ i : Fin M, bin ⁻¹' {Sum.inl (Sum.inl i)} =
      Ico ((i.1 : ℝ) / v) (((i.1 + 1 : ℕ) : ℝ) / v) := fun i ↦ by
    ext t; simp only [mem_preimage, mem_singleton_iff, mem_Ico, bin]
    split_ifs with h1 h2
    · simp only [Sum.inl.injEq, Fin.ext_iff, Nat.floor_eq_iff (mul_nonneg h1.1 hv.le),
        div_le_iff₀ hv, lt_div_iff₀ hv]; push_cast; rfl
    · exact iff_of_false (by simp) fun ht ↦ h1 ⟨(div_nonneg (Nat.cast_nonneg _) hv.le).trans ht.1,
        ht.2.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast i.2) hv.le)⟩
    · exact iff_of_false (by simp) fun ht ↦ h1 ⟨(div_nonneg (Nat.cast_nonneg _) hv.le).trans ht.1,
        ht.2.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast i.2) hv.le)⟩
  have hpreR : ∀ i : Fin M, bin ⁻¹' {Sum.inl (Sum.inr i)} =
      Ioc (1 - ((i.1 + 1 : ℕ) : ℝ) / v) (1 - (i.1 : ℝ) / v) := fun i ↦ by
    ext t; simp only [mem_preimage, mem_singleton_iff, mem_Ioc, bin]
    have hdisj : ∀ t, 1 - ((i.1 + 1 : ℕ) : ℝ) / v < t → ¬ t < (M : ℝ) / v := fun t ht ↦ by
      have h1 : ((i.1 + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast i.2
      have h2 : (M : ℝ) / v ≤ 1 - ((i.1 + 1 : ℕ) : ℝ) / v := by
        rw [le_sub_iff_add_le, ← add_div, div_le_one hv]; linarith
      linarith
    split_ifs with h1 h2
    · exact iff_of_false (by simp) fun ht ↦ hdisj t ht.1 h1.2
    · simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff,
        Nat.floor_eq_iff (mul_nonneg (show 0 ≤ 1 - t by linarith [h2.2]) hv.le)]
      have hsub1 : (i.1 : ℝ) ≤ (1 - t) * v ↔ t ≤ 1 - (i.1 : ℝ) / v := by
        rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hv]
      have hsub2 : (1 - t) * v < (i.1 : ℝ) + 1 ↔ 1 - ((i.1 + 1 : ℕ) : ℝ) / v < t := by
        rw [sub_lt_comm, lt_div_iff₀ hv]; push_cast; rfl
      rw [hsub1, hsub2, and_comm]
    · exact iff_of_false (by simp) fun ht ↦ h2 ⟨lt_of_le_of_lt
        (sub_le_sub_left (div_le_div_of_nonneg_right (by exact_mod_cast i.2) hv.le) 1) ht.1,
        ht.2.trans (sub_le_self 1 (div_nonneg (Nat.cast_nonneg _) hv.le))⟩
  have hpreN : bin ⁻¹' {Sum.inr ()} = (Ico 0 ((M : ℝ) / v) ∪ Ioc (1 - (M : ℝ) / v) 1)ᶜ := by
    ext t; simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_union, mem_Ico, mem_Ioc,
      bin]; split_ifs <;> simp_all
  have : MeasurableSingletonClass (BinIdx M) := ⟨fun b ↦ by
    rcases b with (i | i) | ⟨⟩
    · rw [← Set.image_singleton, ← Set.image_singleton]
      exact (measurableSet_singleton i).inl_image.inl_image
    · rw [← Set.image_singleton, ← Set.image_singleton]
      exact (measurableSet_singleton i).inr_image.inl_image
    · rw [← Set.image_singleton]
      exact (measurableSet_singleton ()).inr_image⟩
  have hbin_meas : Measurable bin := measurable_to_countable' fun b ↦ by
    rcases b with (i | i) | ⟨⟩
    · rw [hpreL i]; exact measurableSet_Ico
    · rw [hpreR i]; exact measurableSet_Ioc
    · rw [hpreN]; exact (measurableSet_Ico.union measurableSet_Ioc).compl
  have : IsProbabilityMeasure ((uniformMeasure 0 1).map bin) :=
    (Measure.isProbabilityMeasure_map_iff hbin_meas.aemeasurable).mpr inferInstance
  obtain ⟨w, hw_eq⟩ := ((uniformMeasure 0 1).map bin).exists_categoricalMeasure_eq
  have hvol_sq : ∀ {s : Set ℝ} {a b : ℝ}, Ioo a b ⊆ s → s ⊆ Icc a b →
      volume s = ENNReal.ofReal (b - a) := fun h1 h2 ↦
    le_antisymm ((measure_mono h2).trans_eq Real.volume_Icc)
      (Real.volume_Ioo.symm.trans_le (measure_mono h1))
  let wb : BinIdx M → ℝ := fun b ↦
    match b with | Sum.inr _ => (v - 2 * (M : ℝ)) / v | Sum.inl _ => 1 / v
  have hw_val : ∀ b : BinIdx M, (w.weights b : ℝ) = wb b := fun b ↦ by
    have h1 : ((w.weights b : ℝ≥0) : ENNReal) = volume (bin ⁻¹' {b} ∩ Ioc 0 1) := by
      rw [← categoricalMeasure_singleton w b, hw_eq,
        Measure.map_apply hbin_meas (measurableSet_singleton b), uniformMeasure_apply]
      simp
    have hvol : volume (bin ⁻¹' {b} ∩ Ioc 0 1) = ENNReal.ofReal (wb b) := by
      rcases b with (i | i) | ⟨⟩
      · rw [hpreL i]
        refine (hvol_sq (a := (i.1 : ℝ) / v) (b := ((i.1 + 1 : ℕ) : ℝ) / v) ?_ ?_).trans ?_
        · intro t ht
          have hiM : ((i.1 + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast i.2
          exact ⟨⟨ht.1.le, ht.2⟩, ⟨lt_of_le_of_lt (by positivity) ht.1,
            ht.2.le.trans (by rw [div_le_one hv]; linarith)⟩⟩
        · intro t ht; exact ⟨ht.1.1, ht.1.2.le⟩
        · dsimp only [wb]; congr 1; push_cast; ring
      · rw [hpreR i]
        refine (hvol_sq (a := 1 - ((i.1 + 1 : ℕ) : ℝ) / v) (b := 1 - (i.1 : ℝ) / v) ?_ ?_).trans ?_
        · intro t ht
          have hiM : ((i.1 + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast i.2
          exact ⟨⟨ht.1, ht.2.le⟩, ⟨lt_of_le_of_lt
            (sub_nonneg.mpr (by rw [div_le_one hv]; linarith)) ht.1,
            ht.2.le.trans (sub_le_self 1 (by positivity))⟩⟩
        · intro t ht; exact ⟨ht.1.1.le, ht.1.2⟩
        · dsimp only [wb]; congr 1; push_cast; ring
      · rw [hpreN]
        refine (hvol_sq (a := (M : ℝ) / v) (b := 1 - (M : ℝ) / v) ?_ ?_).trans ?_
        · intro t ht
          exact ⟨by simp [not_lt.mpr ht.1.le, not_lt.mpr ht.2.le],
            ⟨lt_of_le_of_lt (by positivity) ht.1, ht.2.le.trans (sub_le_self 1 (by positivity))⟩⟩
        · intro t ⟨ht1, ht2⟩
          simp only [mem_compl_iff, mem_union, mem_Ico, mem_Ioc, not_or, not_and_or, not_le,
            not_lt] at ht1
          exact ⟨ht1.1.resolve_left (not_lt.mpr ht2.1.le),
            ht1.2.resolve_right (not_lt.mpr ht2.2)⟩
        · dsimp only [wb]; congr 1; field_simp [hv.ne']; ring
    rw [hvol] at h1
    have hnn : 0 ≤ wb b := by cases b <;> exact div_nonneg (by linarith) hv.le
    simpa [ENNReal.toReal_ofReal hnn] using congrArg ENNReal.toReal h1
  let counts : (Fin k → ℝ) → (BinIdx M → ℕ) :=
    fun x b ↦ (Finset.univ.filter fun j : Fin k ↦ bin (x j) = b).card
  have hcounts_meas : Measurable counts :=
    (Measurable.of_discrete (f := fun (y : Fin k → BinIdx M) (b : BinIdx M) ↦
      (Finset.univ.filter fun j : Fin k ↦ y j = b).card)).comp
      (Measurable.of_eval fun j ↦ hbin_meas.comp (measurable_pi_apply j))
  have hlaw : (Measure.pi fun _ : Fin k ↦ uniformMeasure 0 1).map counts =
      multinomialMeasure k w := by
    have hbin_pi : Measurable (fun (x : Fin k → ℝ) (j : Fin k) ↦ bin (x j)) :=
      Measurable.of_eval fun j ↦ hbin_meas.comp (measurable_pi_apply j)
    have hmap : (Measure.pi fun _ : Fin k ↦ uniformMeasure 0 1).map (fun x j ↦ bin (x j)) =
        Measure.pi fun _ : Fin k ↦ categoricalMeasure w := by
      rw [hw_eq, ← Measure.pi_map_pi fun _ ↦ hbin_meas.aemeasurable]
    calc (Measure.pi fun _ : Fin k ↦ uniformMeasure 0 1).map counts
        = ((Measure.pi fun _ : Fin k ↦ uniformMeasure 0 1).map (fun x j ↦ bin (x j))).map
            (fun y b ↦ (Finset.univ.filter fun j : Fin k ↦ y j = b).card) := by
          rw [Measure.map_map .of_discrete hbin_pi]; rfl
      _ = (Measure.pi fun _ : Fin k ↦ categoricalMeasure w).map
            (fun y b ↦ (Finset.univ.filter fun j : Fin k ↦ y j = b).card) := by rw [hmap]
      _ = multinomialMeasure (Fintype.card (Fin k)) w := map_card_filter_pi_categoricalMeasure w
      _ = multinomialMeasure k w := by rw [Fintype.card_fin]
  let A : Set (BinIdx M → ℕ) :=
    {y | (fun i ↦ y (Sum.inl (Sum.inl i))) ∈ walkSet (fun j ↦ (j : ℤ) - 1) M bL ∧
      (fun i ↦ y (Sum.inl (Sum.inr i))) ∈ walkSet (fun j ↦ 1 - (j : ℤ)) M bR}
  let E : Set (Fin k → ℝ) := {x | ∀ i : Fin k, ((i.1 + 1 : ℝ) - u) / v ≤ TauCeti.orderStatistic i x}
  have hinc : E ∩ (Set.univ.pi fun _ : Fin k ↦ Ioc (0 : ℝ) 1) ⊆ counts ⁻¹' A := by
    intro x ⟨hxE, hxI⟩
    have hcard_le : ∀ r : Fin M, (Finset.univ.filter (fun i : Fin M ↦ i.1 ≤ r.1)).card = r.1 + 1 :=
      fun r ↦ by
        rw [show Finset.univ.filter (fun i : Fin M ↦ i.1 ≤ r.1) = Finset.Iic r from by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic,
            Fin.le_def], Fin.card_Iic]
    refine ⟨⟨by omega, fun r ↦ ?_⟩, ⟨by omega, fun r ↦ ?_⟩⟩
    · have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ i.1 ≤ r.1),
          counts x (Sum.inl (Sum.inl i)) =
          (Finset.univ.filter fun j : Fin k ↦ x j < ((r.1 + 1 : ℕ) : ℝ) / v).card := by
        rw [← Finset.card_biUnion (fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun j hj1 hj2 ↦
          hab (by simp only [Finset.mem_filter] at hj1 hj2; exact Sum.inl.inj (Sum.inl.inj
            (hj1.2.symm.trans hj2.2))))]
        congr 1; ext j; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        have hj0 := (hxI j trivial).1
        constructor
        · rintro ⟨i, hir, hi⟩
          have hmem : x j ∈ bin ⁻¹' {Sum.inl (Sum.inl i)} := hi
          rw [hpreL i] at hmem
          exact lt_of_lt_of_le hmem.2
            (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hir) hv.le)
        · intro hlt
          have hltM : x j < (M : ℝ) / v := hlt.trans_le
            (div_le_div_of_nonneg_right (by exact_mod_cast r.2) hv.le)
          let idx : Fin M := ⟨⌊x j * v⌋₊, (Nat.floor_lt (mul_nonneg hj0.le hv.le)).mpr
            ((lt_div_iff₀ hv).mp hltM)⟩
          refine ⟨idx, Nat.le_of_lt_succ ((Nat.floor_lt (mul_nonneg hj0.le hv.le)).mpr
            ((lt_div_iff₀ hv).mp hlt)), ?_⟩
          simp [bin, hj0.le, hltM, idx]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_le]
      dsimp only
      rw [← Nat.cast_sum, hsum]
      set m := (Finset.univ.filter fun j : Fin k ↦ x j < ((r.1 + 1 : ℕ) : ℝ) / v).card
      have hm_le : (m : ℝ) - ((r.1 + 1 : ℕ) : ℝ) ≤ u := by
        by_cases hm0 : m = 0
        · rw [hm0, Nat.cast_zero]; linarith [Nat.cast_nonneg (α := ℝ) (r.1 + 1)]
        · have hmk : m ≤ k := (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
          let j : Fin k := ⟨m - 1, by omega⟩
          have h1 : TauCeti.orderStatistic j x < ((r.1 + 1 : ℕ) : ℝ) / v :=
            (TauCeti.orderStatistic_lt_iff j x _).mpr (by dsimp [j]; omega)
          have h3 := (hxE j).trans_lt h1
          rw [show (j.1 : ℝ) + 1 = (m : ℝ) by simp only [j]; norm_cast; omega] at h3
          linarith [(div_lt_div_iff_of_pos_right hv).mp h3]
      exact_mod_cast (show ((m : ℤ) - ((r.1 + 1 : ℕ) : ℤ) : ℝ) < (bL : ℝ) by
        simp only [bL]; push_cast at hm_le ⊢; linarith [Nat.lt_floor_add_one u])
    · have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ i.1 ≤ r.1),
          counts x (Sum.inl (Sum.inr i)) =
          (Finset.univ.filter fun j : Fin k ↦ 1 - ((r.1 + 1 : ℕ) : ℝ) / v < x j).card := by
        rw [← Finset.card_biUnion (fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun j hj1 hj2 ↦
          hab (by simp only [Finset.mem_filter] at hj1 hj2; exact Sum.inr.inj (Sum.inl.inj
            (hj1.2.symm.trans hj2.2))))]
        congr 1; ext j; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        have hj1 := (hxI j trivial).2
        constructor
        · rintro ⟨i, hir, hi⟩
          have hmem : x j ∈ bin ⁻¹' {Sum.inl (Sum.inr i)} := hi
          rw [hpreR i] at hmem
          exact lt_of_le_of_lt (sub_le_sub_left (div_le_div_of_nonneg_right
            (by exact_mod_cast Nat.succ_le_succ hir) hv.le) 1) hmem.1
        · intro hgt
          have hgtM : 1 - (M : ℝ) / v < x j := lt_of_le_of_lt
            (sub_le_sub_left (div_le_div_of_nonneg_right (by exact_mod_cast r.2) hv.le) 1) hgt
          have hnotL : ¬ x j < (M : ℝ) / v := by
            have : (M : ℝ) / v ≤ 1 - (M : ℝ) / v := by
              rw [le_sub_iff_add_le, ← add_div, div_le_one hv]; linarith
            linarith
          let idx : Fin M := ⟨⌊(1 - x j) * v⌋₊, (Nat.floor_lt (mul_nonneg (by linarith) hv.le)).mpr
            (by have := (lt_div_iff₀ hv).mp (by linarith : 1 - x j < (M : ℝ) / v); linarith)⟩
          refine ⟨idx, Nat.le_of_lt_succ ((Nat.floor_lt (mul_nonneg (by linarith) hv.le)).mpr
            (by
              have := (lt_div_iff₀ hv).mp (by linarith : 1 - x j < ((r.1 + 1 : ℕ) : ℝ) / v)
              linarith)), ?_⟩
          simp [bin, hnotL, hgtM, hj1, idx]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_le]
      dsimp only
      rw [← Nat.cast_sum, hsum]
      set m0 := (Finset.univ.filter fun j : Fin k ↦ x j ≤ 1 - ((r.1 + 1 : ℕ) : ℝ) / v).card
      have hcompl : (Finset.univ.filter fun j : Fin k ↦ 1 - ((r.1 + 1 : ℕ) : ℝ) / v < x j).card =
          k - m0 := by
        have hadd := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin k))) (p := fun j ↦ x j ≤ 1 - ((r.1 + 1 : ℕ) : ℝ) / v)
        simp only [Finset.card_univ, Fintype.card_fin, not_le] at hadd; omega
      rw [hcompl]
      have hm0_le : ((r.1 + 1 : ℕ) : ℝ) - ((k - m0 : ℕ) : ℝ) ≤ u + v - (k : ℝ) := by
        have hmk : m0 ≤ k := (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
        by_cases hm0 : m0 = 0
        · rw [hm0, Nat.sub_zero]; have : ((r.1 + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast r.2
          linarith
        · let j : Fin k := ⟨m0 - 1, by omega⟩
          have h1 : TauCeti.orderStatistic j x ≤ 1 - ((r.1 + 1 : ℕ) : ℝ) / v :=
            (TauCeti.orderStatistic_le_iff j x _).mpr (by dsimp [j]; omega)
          have h3 := (hxE j).trans h1
          rw [show (j.1 : ℝ) + 1 = (m0 : ℝ) by simp only [j]; norm_cast; omega] at h3
          have hmul := (div_le_iff₀ hv).mp h3
          have hmul' : (1 - ((r.1 + 1 : ℕ) : ℝ) / v) * v = v - ((r.1 + 1 : ℕ) : ℝ) := by
            field_simp [hv.ne']
          rw [Nat.cast_sub hmk]; linarith
      exact_mod_cast (show (((r.1 + 1 : ℕ) : ℤ) - ((k - m0 : ℕ) : ℤ) : ℝ) < (bR : ℝ) by
        simp only [bR]; push_cast at hm0_le ⊢; linarith [Nat.lt_floor_add_one (u + v - (k : ℝ))])
  -- Measure bound via `multinomialMeasure` and `restrict_pi_poissonMeasure_mul_weights`
  let rk : ℝ≥0 := (k : ℝ≥0)
  let lamNN : ℝ≥0 := lam.toNNReal
  let μmidNN : ℝ≥0 := ((k : ℝ) * (v - 2 * (M : ℝ)) / v).toNNReal
  have hlamNN : (lamNN : ℝ) = lam := Real.coe_toNNReal lam (by positivity)
  have hμmidNN : (μmidNN : ℝ) = (k : ℝ) * (v - 2 * (M : ℝ)) / v :=
    Real.coe_toNNReal _ (by linarith)
  have hrate : ∀ b : BinIdx M, rk * w.weights b =
      match b with | Sum.inr _ => μmidNN | Sum.inl _ => lamNN := fun b ↦
    NNReal.eq (by
      rw [NNReal.coe_mul, hw_val b]
      cases b
      · dsimp only [wb]; rw [hlamNN]; dsimp only [rk, lam]; rw [NNReal.coe_natCast]; ring
      · dsimp only [wb]; rw [hμmidNN]; dsimp only [rk]; rw [NNReal.coe_natCast]; ring)
  have hprob_le : (Measure.pi fun _ : Fin k ↦ uniformMeasure 0 1) E ≤ multinomialMeasure k w A := by
    let U : Set (Fin k → ℝ) := Set.univ.pi fun _ : Fin k ↦ Ioc (0 : ℝ) 1
    have hU : (Measure.pi fun _ : Fin k ↦ uniformMeasure 0 1) Uᶜ = 0 := by
      rw [prob_compl_eq_zero_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc), Measure.pi_pi]
      exact Finset.prod_eq_one fun _ _ ↦ by rw [uniformMeasure_apply]; simp [Real.volume_Ioc]
    calc (Measure.pi fun _ : Fin k ↦ uniformMeasure 0 1) E
        ≤ (Measure.pi fun _ : Fin k ↦ uniformMeasure 0 1) (E ∩ U ∪ Uᶜ) :=
          measure_mono fun x hx ↦ (Classical.em (x ∈ U)).imp (fun h ↦ ⟨hx, h⟩) id
      _ ≤ (Measure.pi fun _ : Fin k ↦ uniformMeasure 0 1) (E ∩ U) + 0 :=
          (measure_union_le _ _).trans_eq (by rw [hU])
      _ ≤ (Measure.pi fun _ : Fin k ↦ uniformMeasure 0 1) (counts ⁻¹' A) := by
          rw [add_zero]; exact measure_mono hinc
      _ = multinomialMeasure k w A := by rw [← hlaw, Measure.map_apply hcounts_meas .of_discrete]
  have hres := congrArg (fun μ : Measure (BinIdx M → ℕ) ↦ μ A)
    (restrict_pi_poissonMeasure_mul_weights rk w k)
  rw [Measure.restrict_apply .of_discrete, _root_.smul_apply, smul_eq_mul] at hres
  -- Split `BinIdx M → ℕ` into `((Fin M → ℕ) × (Fin M → ℕ)) × ℕ`
  let e : ((Fin M → ℕ) × (Fin M → ℕ)) × ℕ ≃ᵐ (BinIdx M → ℕ) :=
    { toFun := fun ⟨⟨yL, yR⟩, m⟩ ↦ Sum.elim (Sum.elim yL yR) (fun _ ↦ m)
      invFun := fun y ↦
        ((fun i ↦ y (Sum.inl (Sum.inl i)), fun i ↦ y (Sum.inl (Sum.inr i))), y (Sum.inr ()))
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun y ↦ funext fun b ↦ by rcases b with (i | i) | ⟨⟩ <;> rfl
      measurable_toFun := .of_discrete
      measurable_invFun := .of_discrete }
  let μL := Measure.pi fun _ : Fin M ↦ poissonMeasure lamNN
  have hmp : MeasurePreserving e ((μL.prod μL).prod (poissonMeasure μmidNN))
      (Measure.pi fun b : BinIdx M ↦ poissonMeasure (rk * w.weights b)) := by
    refine ⟨e.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
    rw [e.map_apply, show e ⁻¹' Set.univ.pi s =
      ((Set.univ.pi fun i ↦ s (Sum.inl (Sum.inl i))) ×ˢ
        (Set.univ.pi fun i ↦ s (Sum.inl (Sum.inr i)))) ×ˢ s (Sum.inr ()) from by
        ext ⟨⟨yL, yR⟩, m⟩; simp [e, mem_pi, Sum.forall, Unique.forall_iff, PUnit.default_eq_unit],
      Measure.prod_prod, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi,
      Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit),
      PUnit.default_eq_unit]
    simp only [hrate]
  have hprod_bound : (Measure.pi fun b : BinIdx M ↦ poissonMeasure (rk * w.weights b))
      (A ∩ {y | ∑ b, y b = k}) ≤
      ENNReal.ofReal (1 / Real.sqrt (μmidNN : ℝ)) *
        (μL (walkSet (fun j ↦ (j : ℤ) - 1) M bL) * μL (walkSet (fun j ↦ 1 - (j : ℤ)) M bR)) := by
    rw [← hmp.measure_preimage_emb e.measurableEmbedding, Measure.prod_apply .of_discrete]
    have hpt : ∀ z : (Fin M → ℕ) × (Fin M → ℕ),
        poissonMeasure μmidNN (Prod.mk z ⁻¹' (e ⁻¹' (A ∩ {y | ∑ b, y b = k}))) ≤
        (walkSet (fun j ↦ (j : ℤ) - 1) M bL ×ˢ walkSet (fun j ↦ 1 - (j : ℤ)) M bR).indicator
          (fun _ ↦ ENNReal.ofReal (1 / Real.sqrt (μmidNN : ℝ))) z := fun ⟨yL, yR⟩ ↦ by
      by_cases hz : (yL, yR) ∈ walkSet (fun j ↦ (j : ℤ) - 1) M bL ×ˢ
          walkSet (fun j ↦ 1 - (j : ℤ)) M bR
      · rw [indicator_of_mem hz]
        have hsub : Prod.mk (yL, yR) ⁻¹' (e ⁻¹' (A ∩ {y | ∑ b, y b = k})) ⊆
            {k - (∑ i, yL i + ∑ i, yR i)} := fun m hm ↦ by
          have hsum : (∑ i, yL i + ∑ i, yR i) + m = k := by
            simpa [e, Fintype.sum_sum_type, Fintype.sum_unique] using hm.2
          simp only [mem_singleton_iff]; omega
        exact (measure_mono hsub).trans (by
          rw [poissonMeasure_singleton]
          exact ENNReal.ofReal_le_ofReal (poisson_pmf_le_inv_sqrt (hμmidNN.symm ▸ hmid) _))
      · rw [indicator_of_notMem hz, show Prod.mk (yL, yR) ⁻¹' (e ⁻¹' (A ∩ {y | ∑ b, y b = k})) = ∅
          from by
            ext m
            simp only [mem_preimage, mem_inter_iff, mem_empty_iff_false, iff_false]
            exact fun hm ↦ hz ⟨hm.1.1, hm.1.2⟩,
          measure_empty]
    exact (lintegral_mono hpt).trans_eq (by
      rw [lintegral_indicator_const .of_discrete, Measure.prod_prod])
  have hmain_enn : poissonMeasure rk {k} * (Measure.pi fun _ : Fin k ↦ uniformMeasure 0 1) E ≤
      ENNReal.ofReal (1 / Real.sqrt (μmidNN : ℝ)) *
        (ENNReal.ofReal (walkSurvive (fun j ↦ Real.exp (-lam) * lam ^ j / (j.factorial : ℝ))
          (fun j ↦ (j : ℤ) - 1) M bL) *
        ENNReal.ofReal (walkSurvive (fun j ↦ Real.exp (-lam) * lam ^ j / (j.factorial : ℝ))
          (fun j ↦ 1 - (j : ℤ)) M bR)) := by
    calc poissonMeasure rk {k} * (Measure.pi fun _ : Fin k ↦ uniformMeasure 0 1) E
        ≤ poissonMeasure rk {k} * multinomialMeasure k w A := mul_le_mul_right hprob_le _
      _ = _ := hres.symm
      _ ≤ _ := hprod_bound.trans_eq (by dsimp only [μL]; rw [pi_poisson_walkSet, pi_poisson_walkSet,
          hlamNN])
  have hmain_real := ENNReal.toReal_mono (by finiteness) hmain_enn
  have hp1 : HasSum (fun j ↦ Real.exp (-lam) * lam ^ j / (j.factorial : ℝ)) 1 := by
    simpa using hasSum_poisson_mul_pow lam 1
  rw [poissonMeasure_singleton, show (rk : ℝ) = (k : ℝ) from NNReal.coe_natCast k,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (walkSurvive_bounds (fun _ ↦ by positivity) hp1 M bL).1,
    ENNReal.toReal_ofReal (walkSurvive_bounds (fun _ ↦ by positivity) hp1 M bR).1] at hmain_real
  have hsm : ((Measure.pi fun _ : Fin k ↦ uniformMeasure 0 1) E).toReal = smirnovProb k u v := by
    rw [smirnovProb_def, measureReal_def]
  rw [hsm] at hmain_real
  have hmult := (mul_le_mul_of_nonneg_right (poisson_diag_ge hk) (smirnovProb_nonneg k u v)).trans
    hmain_real
  have hdiv := mul_le_mul_of_nonneg_left hmult
    (by positivity : (0 : ℝ) ≤ Real.exp 1 * Real.sqrt (k : ℝ))
  rw [← mul_assoc, mul_one_div_cancel (by positivity : Real.exp 1 * Real.sqrt (k : ℝ) ≠ 0),
    one_mul] at hdiv
  exact hdiv.trans_eq (by rw [hμmidNN]; dsimp only [bL, bR]; ring)

private lemma drift_plus_sqrt_le {x y k v M : ℝ} (hx : 0 < x) (hy : 0 < y) (hk : 0 < k)
    (hv : (15 / 16) * k < v) (hM : 1 / Real.sqrt M ≤ 3 / Real.sqrt k)
    (hxy : Real.sqrt k < x - y) :
    8 * max ((x - y) / v) 0 + 3 / Real.sqrt M ≤ 18 * (x + 1) / k := by
  have hvpos : 0 < v := by linarith
  have hsqk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  have hm : max ((x - y) / v) 0 ≤ (16 / 15 : ℝ) * (x + 1) / k :=
    max_le (by rw [div_le_div_iff₀ hvpos hk]; nlinarith) (by positivity)
  have hinv : 1 / Real.sqrt M ≤ 3 * (x + 1) / k := calc
    1 / Real.sqrt M ≤ 3 / Real.sqrt k := hM
    _ = 3 * Real.sqrt k / k := by
        have := Real.mul_self_sqrt hk.le; field_simp [hsqk_pos.ne']; linarith
    _ ≤ 3 * (x + 1) / k := div_le_div_of_nonneg_right (by linarith) hk.le
  have hnum : 8 * ((16 / 15 : ℝ) * (x + 1) / k) + 3 * (3 * (x + 1) / k) ≤ 18 * (x + 1) / k := by
    rw [show 8 * ((16 / 15 : ℝ) * (x + 1) / k) + 3 * (3 * (x + 1) / k) =
      (8 * (16 / 15 : ℝ) + 9) * (x + 1) / k by ring]
    exact div_le_div_of_nonneg_right (by nlinarith) hk.le
  linarith [show 3 / Real.sqrt M = 3 * (1 / Real.sqrt M) by ring]

/-- **Lemma 6.1(ii)** (Ford 2008, Lemma 11.1 / Koukoulopoulos Lemma 3.3.1): uniformly in `k ≥ 1`,
`u > 0`, `v > 0`, and `w = u + v - k > 0`, `Q_k(u, v) ≪ (u + 1)(w + 1) / k`. -/
theorem exists_smirnovProb_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {k : ℕ}, 1 ≤ k → ∀ {u v : ℝ},
      0 < u → 0 < v → 0 < u + v - (k : ℝ) →
        smirnovProb k u v ≤ C * (u + 1) * (u + v - (k : ℝ) + 1) / (k : ℝ) := by
  let BL : ℝ := 2 * (1 + 6 * Real.exp 6) * 18; let BR : ℝ := 36
  let C : ℝ := Real.exp 1 * Real.sqrt 3 * BL * BR
  have hBL_ge1 : 1 ≤ BL := by dsimp only [BL]; linarith [Real.exp_pos 6]
  have hC_ge16 : 16 ≤ C := by
    have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have h3 : 1 ≤ Real.sqrt 3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have h1 : 1 ≤ Real.exp 1 * Real.sqrt 3 := one_le_mul_of_one_le_of_one_le he h3
    have h2 : 1 ≤ Real.exp 1 * Real.sqrt 3 * BL := one_le_mul_of_one_le_of_one_le h1 hBL_ge1
    dsimp only [C, BR]; linarith
  refine ⟨C, by linarith, fun {k} hk {u v} hu hv hw ↦ ?_⟩
  set w := u + v - (k : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  by_cases htriv : (k : ℝ) / 16 ≤ (u + 1) * (w + 1)
  · calc smirnovProb k u v ≤ 1 := smirnovProb_le_one k u v
      _ ≤ 16 * (u + 1) * (w + 1) / (k : ℝ) := by rw [le_div_iff₀ hk_pos]; linarith
      _ ≤ C * (u + 1) * (w + 1) / (k : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_ge16 (by linarith)) (by linarith)) hk_pos.le
  · push Not at htriv
    have hu_lt : u < (k : ℝ) / 16 := by nlinarith
    have hw_lt : w < (k : ℝ) / 16 := by nlinarith
    have hk17r : (17 : ℝ) ≤ (k : ℝ) := by
      have : (16 : ℝ) < (k : ℝ) := by nlinarith
      exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast this : 16 < k)
    have hv_lo : (15 / 16 : ℝ) * (k : ℝ) < v := by linarith
    have hv_hi : v < (17 / 16 : ℝ) * (k : ℝ) := by linarith
    let M : ℕ := ⌊v / 3⌋₊
    have hM_le : (M : ℝ) ≤ v / 3 := Nat.floor_le (by linarith)
    have hM_gt : v / 3 - 1 < (M : ℝ) := by linarith [Nat.lt_floor_add_one (v / 3)]
    have hM5 : 5 ≤ M := Nat.le_floor (by linarith)
    have hM_ge_k5 : (k : ℝ) / 5 ≤ (M : ℝ) := by linarith
    have hmid_ge : (k : ℝ) / 3 ≤ (k : ℝ) * (v - 2 * (M : ℝ)) / v := calc
      (k : ℝ) / 3 = (k : ℝ) * (v / 3) / v := by field_simp [hv.ne']
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hk_pos.le) hv.le
    let lam_val : ℝ := (k : ℝ) / v
    have hlam_lo : 16 / 17 < lam_val := by
      dsimp only [lam_val]; rw [div_lt_div_iff₀ (by norm_num) hv]; linarith
    have hlam_hi : lam_val < 16 / 15 := by
      dsimp only [lam_val]; rw [div_lt_div_iff₀ hv (by norm_num)]; linarith
    have hpois := smirnovProb_le_poisson_prod hk hu hv (by linarith) (by linarith)
    set sL := walkSurvive (fun j ↦ Real.exp (-lam_val) * lam_val ^ j / (j.factorial : ℝ))
      (fun j ↦ (j : ℤ) - 1) M (⌊u⌋₊ + 1)
    set sR := walkSurvive (fun j ↦ Real.exp (-lam_val) * lam_val ^ j / (j.factorial : ℝ))
      (fun j ↦ 1 - (j : ℤ)) M (⌊w⌋₊ + 1)
    have hp1 : HasSum (fun j ↦ Real.exp (-lam_val) * lam_val ^ j / (j.factorial : ℝ)) 1 := by
      simpa using hasSum_poisson_mul_pow lam_val 1
    have hsL_b := walkSurvive_bounds (step := fun j ↦ (j : ℤ) - 1)
      (fun _ ↦ by positivity) hp1 M (⌊u⌋₊ + 1)
    have hsR_b := walkSurvive_bounds (step := fun j ↦ 1 - (j : ℤ))
      (fun _ ↦ by positivity) hp1 M (⌊w⌋₊ + 1)
    have hsqk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
    have hsqk_sq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
    have hpre : Real.exp 1 * Real.sqrt (k : ℝ) / Real.sqrt ((k : ℝ) * (v - 2 * (M : ℝ)) / v) ≤
        Real.exp 1 * Real.sqrt 3 := by
      have hsq : Real.sqrt (k : ℝ) / Real.sqrt 3 ≤ Real.sqrt ((k : ℝ) * (v - 2 * (M : ℝ)) / v) := by
        rw [← Real.sqrt_div hk_pos.le]; exact Real.sqrt_le_sqrt hmid_ge
      rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hsq)]
      calc Real.exp 1 * Real.sqrt (k : ℝ) =
            Real.exp 1 * Real.sqrt 3 * (Real.sqrt (k : ℝ) / Real.sqrt 3) := by
            field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)
    have hinv_sqrtM : 1 / Real.sqrt (M : ℝ) ≤ 3 / Real.sqrt (k : ℝ) := by
      have h1 : Real.sqrt (k : ℝ) / Real.sqrt 5 ≤ Real.sqrt (M : ℝ) := by
        rw [← Real.sqrt_div hk_pos.le]; exact Real.sqrt_le_sqrt hM_ge_k5
      have hsq5 : Real.sqrt 5 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < M))) hsqk_pos]
      calc 1 * Real.sqrt (k : ℝ) = Real.sqrt 5 * (Real.sqrt (k : ℝ) / Real.sqrt 5) := by
            field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne']
        _ ≤ 3 * Real.sqrt (M : ℝ) := mul_le_mul hsq5 h1 (by positivity) (by norm_num)
    have hlam_sub : lam_val - 1 = (u - w) / v := by
      dsimp only [lam_val]; field_simp [hv.ne']; linarith
    have hsL_raw : sL ≤ 2 * (1 + 6 * Real.exp 6) * (u + 1) *
        (8 * max ((w - u) / v) 0 + 3 / Real.sqrt (M : ℝ)) := by
      have hbL : (((⌊u⌋₊ : ℤ) + 1 : ℤ) : ℝ) ≤ u + 1 := by push_cast; linarith [Nat.floor_le hu.le]
      have h48 : 4 * max (1 - lam_val) 0 + 2 / Real.sqrt (M : ℝ) ≤
          8 * max ((w - u) / v) 0 + 3 / Real.sqrt (M : ℝ) := by
        rw [show 1 - lam_val = (w - u) / v by
          rw [show 1 - lam_val = -(lam_val - 1) by ring, hlam_sub]; ring]
        have h0 : 0 ≤ 1 / Real.sqrt (M : ℝ) := by positivity
        linarith [le_max_right ((w - u) / v) (0 : ℝ),
          show 2 / Real.sqrt (M : ℝ) = 2 * (1 / Real.sqrt (M : ℝ)) by ring,
          show 3 / Real.sqrt (M : ℝ) = 3 * (1 / Real.sqrt (M : ℝ)) by ring]
      exact (walkSurvive_left_bound hM5 hlam_lo hlam_hi (by omega)).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left hbL (by positivity)) h48 (by positivity) (by positivity))
    have hsR_raw : sR ≤ 2 * (w + 1) * (8 * max ((u - w) / v) 0 + 3 / Real.sqrt (M : ℝ)) := by
      have hbR : (((⌊w⌋₊ : ℤ) + 1 : ℤ) : ℝ) ≤ w + 1 := by push_cast; linarith [Nat.floor_le hw.le]
      rw [← hlam_sub]
      exact (walkSurvive_right_bound hM5 hlam_lo hlam_hi (by omega)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbR (by norm_num)) (by positivity))
    have hprod_le : sL * sR ≤ BL * BR * (u + 1) * (w + 1) / (k : ℝ) := by
      by_cases hcase1 : |u - w| ≤ Real.sqrt (k : ℝ)
      · have hbr : ∀ d : ℝ, |d| ≤ Real.sqrt (k : ℝ) →
            8 * max (d / v) 0 + 3 / Real.sqrt (M : ℝ) ≤ 18 / Real.sqrt (k : ℝ) := fun d hd ↦ by
          have hdv : max (d / v) 0 ≤ (16 / 15 : ℝ) / Real.sqrt (k : ℝ) :=
            max_le (by rw [div_le_div_iff₀ hv hsqk_pos]; calc
              d * Real.sqrt (k : ℝ) ≤ |d| * Real.sqrt (k : ℝ) :=
                mul_le_mul_of_nonneg_right (le_abs_self d) hsqk_pos.le
              _ ≤ Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) := mul_le_mul_of_nonneg_right hd hsqk_pos.le
              _ ≤ (16 / 15 : ℝ) * v := by linarith) (by positivity)
          have hsum : 8 * ((16 / 15 : ℝ) / Real.sqrt (k : ℝ)) + 3 * (3 / Real.sqrt (k : ℝ)) ≤
              18 / Real.sqrt (k : ℝ) := by
            rw [show 8 * ((16 / 15 : ℝ) / Real.sqrt (k : ℝ)) + 3 * (3 / Real.sqrt (k : ℝ)) =
              (8 * (16 / 15 : ℝ) + 9) / Real.sqrt (k : ℝ) by ring]
            exact div_le_div_of_nonneg_right (by norm_num) hsqk_pos.le
          linarith [show 3 / Real.sqrt (M : ℝ) = 3 * (1 / Real.sqrt (M : ℝ)) by ring]
        have hL1 : sL ≤ BL * (u + 1) / Real.sqrt (k : ℝ) :=
          (hsL_raw.trans (mul_le_mul_of_nonneg_left (hbr (w - u) (by rwa [abs_sub_comm]))
            (by positivity))).trans_eq (by dsimp only [BL]; ring)
        have hR1 : sR ≤ BR * (w + 1) / Real.sqrt (k : ℝ) :=
          (hsR_raw.trans (mul_le_mul_of_nonneg_left (hbr (u - w) hcase1)
            (by positivity))).trans_eq (by dsimp only [BR]; ring)
        exact (mul_le_mul hL1 hR1 hsR_b.1 (by positivity)).trans_eq
          (by rw [div_mul_div_comm, hsqk_sq]; ring)
      · push Not at hcase1
        rcases le_total w u with hwu | huw
        · have hR2 : sR ≤ BR * (u + 1) * (w + 1) / (k : ℝ) :=
            (hsR_raw.trans (mul_le_mul_of_nonneg_left (drift_plus_sqrt_le hu hw hk_pos hv_lo
              hinv_sqrtM (by rwa [abs_of_nonneg (by linarith)] at hcase1))
              (by positivity))).trans_eq (by dsimp only [BR]; ring)
          calc sL * sR ≤ 1 * sR := mul_le_mul_of_nonneg_right hsL_b.2 hsR_b.1
            _ ≤ BR * (u + 1) * (w + 1) / (k : ℝ) := by linarith
            _ ≤ BL * BR * (u + 1) * (w + 1) / (k : ℝ) := div_le_div_of_nonneg_right (by
                nlinarith [mul_le_mul_of_nonneg_right hBL_ge1
                  (by positivity : 0 ≤ BR * (u + 1) * (w + 1))]) hk_pos.le
        · have hL2 : sL ≤ BL * (u + 1) * (w + 1) / (k : ℝ) :=
            (hsL_raw.trans (mul_le_mul_of_nonneg_left (drift_plus_sqrt_le hw hu hk_pos hv_lo
              hinv_sqrtM (by rw [abs_of_nonpos (by linarith)] at hcase1; linarith))
              (by positivity))).trans_eq (by dsimp only [BL]; ring)
          calc sL * sR ≤ sL * 1 := mul_le_mul_of_nonneg_left hsR_b.2 hsL_b.1
            _ ≤ BL * (u + 1) * (w + 1) / (k : ℝ) := by linarith
            _ ≤ BL * BR * (u + 1) * (w + 1) / (k : ℝ) := div_le_div_of_nonneg_right (by
                have hBR1 : (1 : ℝ) ≤ BR := by dsimp only [BR]; norm_num
                nlinarith [mul_le_mul_of_nonneg_right hBR1
                  (by positivity : 0 ≤ BL * (u + 1) * (w + 1))]) hk_pos.le
    calc smirnovProb k u v
        ≤ (Real.exp 1 * Real.sqrt (k : ℝ) / Real.sqrt ((k : ℝ) * (v - 2 * (M : ℝ)) / v)) *
            (sL * sR) := by linarith [hpois]
      _ ≤ (Real.exp 1 * Real.sqrt 3) * (sL * sR) :=
          mul_le_mul_of_nonneg_right hpre (mul_nonneg hsL_b.1 hsR_b.1)
      _ ≤ (Real.exp 1 * Real.sqrt 3) * (BL * BR * (u + 1) * (w + 1) / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = C * (u + 1) * (w + 1) / (k : ℝ) := by dsimp only [C]; ring

end Papers.arxiv_2603_19212
