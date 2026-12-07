module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhidan Li, Kuan Yang, "Rapid Mixing for
   Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold", arXiv:2610.25391,
   https://arxiv.org/abs/2610.25391v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25391.TreeFisherRao
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Strong Spatial Mixing and Total Influence Decay Definitions and Tree TID

Definitions of strong spatial mixing (`HasStrongSpatialMixing`) and total influence decay
(`HasTotalInfluenceDecay`) for list-coloring Gibbs distributions, sharp Fisher-Rao branch
contraction estimates, and the unpinned tree total influence decay theorem (`unpinned_tree_tid`)
from `[CLMM26, Proposition 8.8]` (`arXiv:2610.25391v2`). All declarations reside in
`namespace Papers.arxiv_2610_25391`.

## Main declarations

* `Papers.arxiv_2610_25391.HasStrongSpatialMixing`,
  `Papers.arxiv_2610_25391.HasTotalInfluenceDecay`.
* `Papers.arxiv_2610_25391.treeRecZ_ge_card_mul_exp`,
  `Papers.arxiv_2610_25391.chiSqNorm_adjoint_branch_sum_le_sharp`,
  `Papers.arxiv_2610_25391.chiSqNorm_sum_treeJacStep_le_sharp`,
  `Papers.arxiv_2610_25391.unpinned_tree_tid`.

## Source correspondence

`section/coupling-independence.tex` and
`appendix/CLMM-clarification.tex` (`arXiv:2610.25391v2`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_25391

open scoped BigOperators
open Finset ProbabilityTheory SimpleGraph

/-! ### Strong Spatial Mixing and Total Influence Decay Definitions -/

section SSMTIDDefs

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- Strong spatial mixing (`SSM`) with exponential decay
rate `rate` and constant `C_SSM > 0`. -/
def HasStrongSpatialMixing (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset (Fin q)) (rate C_SSM : ℝ) : Prop :=
  0 < C_SSM ∧
  ∀ ℓ : ℕ, 2 ≤ ℓ → ∀ (Λ : Finset V) (π : Λ → Fin q), IsFeasiblePinning G L Λ π →
    ∀ v : V, v ∉ Λ → ∀ c : Fin q, IsFeasibleColor G L Λ π v c →
      ∀ σ τ : ↥(sphereFinset G v ℓ \ Λ) → Fin q,
        IsFeasiblePinning G L (Λ ∪ (sphereFinset G v ℓ \ Λ))
          (mergePin Λ (sphereFinset G v ℓ \ Λ) π σ) →
        IsFeasiblePinning G L (Λ ∪ (sphereFinset G v ℓ \ Λ))
          (mergePin Λ (sphereFinset G v ℓ \ Λ) π τ) →
        0 < listColoringMarginal G L (Λ ∪ (sphereFinset G v ℓ \ Λ))
          (mergePin Λ (sphereFinset G v ℓ \ Λ) π σ) v c ∧
        0 < listColoringMarginal G L (Λ ∪ (sphereFinset G v ℓ \ Λ))
          (mergePin Λ (sphereFinset G v ℓ \ Λ) π τ) v c ∧
        |listColoringMarginal G L (Λ ∪ (sphereFinset G v ℓ \ Λ))
            (mergePin Λ (sphereFinset G v ℓ \ Λ) π σ) v c /
          listColoringMarginal G L (Λ ∪ (sphereFinset G v ℓ \ Λ))
            (mergePin Λ (sphereFinset G v ℓ \ Λ) π τ) v c - 1| ≤
          C_SSM * rate ^ ℓ

/-- Total influence decay (`TID`) with exponential decay
rate `rate` and constant `C_TID > 0`. -/
def HasTotalInfluenceDecay (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset (Fin q)) (rate C_TID : ℝ) : Prop :=
  0 < C_TID ∧
  ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ (Λ : Finset V) (π : Λ → Fin q), IsFeasiblePinning G L Λ π →
    ∀ v : V, v ∉ Λ → ∀ a b : Fin q,
      IsFeasibleColor G L Λ π v a → IsFeasibleColor G L Λ π v b →
      ∑ u ∈ sphereFinset G v ℓ \ Λ,
        tvDistVec (listColoringMarginal G L (insert v Λ) (insertPin Λ π v a) u)
          (listColoringMarginal G L (insert v Λ) (insertPin Λ π v b) u) ≤
        C_TID * rate ^ ℓ

end SSMTIDDefs

/-! ### Sharp Analytic Estimates and Jensen Lower Bound for `treeRecZ` -/

section SharpAnalytic

private lemma two_mul_div_le_log_one_add {u : ℝ} (hu : 0 ≤ u) :
    2 * u / (2 + u) ≤ Real.log (1 + u) := by
  let f : ℝ → ℝ := fun x ↦ Real.log (1 + x) - 2 * x / (2 + x)
  have hd : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt f (x ^ 2 / ((1 + x) * (2 + x) ^ 2)) x := fun x hx ↦ by
    have hx0 : 0 ≤ x := hx
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id' x).const_add 1).log (by linarith)
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t / (2 + t)) (4 / (2 + x) ^ 2) x := by
      convert ((hasDerivAt_id' x).const_mul 2).div ((hasDerivAt_id' x).const_add 2)
        (by linarith) using 1; ring
    convert h1.sub h2 using 1; field_simp; ring
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hd x (interior_subset hx)).deriv]; have : 0 ≤ x := interior_subset hx; positivity)
  have h0 := hmono le_rfl hu hu; simp [f] at h0; linarith

private lemma neg_log_one_sub_le_quad {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    -Real.log (1 - x) ≤ x + x ^ 2 / (2 * (1 - x)) := by
  let f : ℝ → ℝ := fun t ↦ t + t ^ 2 / (2 * (1 - t)) + Real.log (1 - t)
  have hd : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt f (t ^ 2 / (2 * (1 - t) ^ 2)) t := fun t ht ↦ by
    have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / (2 * (1 - s)))
        ((2 * t * (2 * (1 - t)) - t ^ 2 * (-2)) / (2 * (1 - t)) ^ 2) t := by
      have hn : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa [pow_one] using (hasDerivAt_id' t).fun_pow 2
      have hd' : HasDerivAt (fun s : ℝ ↦ 2 * (1 - s)) (-2) t := by
        simpa using ((hasDerivAt_id' t).const_sub 1).const_mul 2
      exact hn.div hd' (by positivity)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-1 / (1 - t)) t := by
      simpa using ((hasDerivAt_id' t).const_sub 1).log ht1
    convert ((hasDerivAt_id' t).add h1).add h2 using 1; field_simp; ring
  have hmono : MonotoneOn f (Set.Ico 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hd t (interior_subset ht)).deriv]
        have := (interior_subset ht).2; positivity)
  have h0 := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hx0, hx1⟩ hx0; simp [f] at h0; linarith

/-- Jensen lower bound on `treeRecZ`: if `0 ≤ p w c ≤ 1 / (M + 1)` and `∑ c, p w c ≤ 1` for
all `w ∈ I`, and `L` is nonempty, then
`|L| * exp(-(|I| / |L|) * (1 + 1 / (2 * M))) ≤ treeRecZ L I p`. -/
theorem treeRecZ_ge_card_mul_exp {q : ℕ} (L : Finset (Fin q)) (hL : L.Nonempty)
    {ι : Type*} (I : Finset ι) {p : ι → Fin q → ℝ} {M : ℝ} (hM : 0 < M)
    (hp0 : ∀ w ∈ I, ∀ c, 0 ≤ p w c) (hpM : ∀ w ∈ I, ∀ c, p w c ≤ 1 / (M + 1))
    (hsum : ∀ w ∈ I, ∑ c : Fin q, p w c ≤ 1) :
    (L.card : ℝ) * Real.exp (-((I.card : ℝ) / (L.card : ℝ)) * (1 + 1 / (2 * M))) ≤
      treeRecZ L I p := by
  have hLpos : (0 : ℝ) < L.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hL)
  have h1p : ∀ w ∈ I, ∀ c, 0 < 1 - p w c := fun w hw c ↦ by
    have : 1 / (M + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith [hpM w hw c]
  have hj := convexOn_exp.map_sum_le (t := L) (w := fun _ ↦ (1 : ℝ) / (L.card : ℝ))
    (p := fun c ↦ ∑ w ∈ I, Real.log (1 - p w c)) (fun _ _ ↦ by positivity)
    (by simp [hLpos.ne']) (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  have hlog_sum : -((I.card : ℝ) / (L.card : ℝ)) * (1 + 1 / (2 * M)) ≤
      (1 / (L.card : ℝ)) * ∑ c ∈ L, ∑ w ∈ I, Real.log (1 - p w c) := by
    have h1 : ∑ c ∈ L, ∑ w ∈ I, -Real.log (1 - p w c) ≤ (I.card : ℝ) * (1 + 1 / (2 * M)) := by
      calc ∑ c ∈ L, ∑ w ∈ I, -Real.log (1 - p w c)
          ≤ ∑ c ∈ L, ∑ w ∈ I, p w c * (1 + 1 / (2 * M)) :=
            Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun w hw ↦ by
              have hq := neg_log_one_sub_le_quad (hp0 w hw c) (by linarith [h1p w hw c])
              have hrat : p w c / (1 - p w c) ≤ 1 / M := by
                rw [div_le_div_iff₀ (h1p w hw c) hM]
                have := hpM w hw c; rw [le_div_iff₀ (by linarith)] at this; linarith
              have heq : p w c + (p w c) ^ 2 / (2 * (1 - p w c)) =
                  p w c * (1 + (p w c / (1 - p w c)) / 2) := by
                have := (h1p w hw c).ne'; field_simp
              have hle := mul_le_mul_of_nonneg_left (show 1 + (p w c / (1 - p w c)) / 2 ≤
                1 + 1 / (2 * M) by linarith [show (1 / M) / 2 = 1 / (2 * M) by ring]) (hp0 w hw c)
              linarith
        _ = (∑ w ∈ I, ∑ c ∈ L, p w c) * (1 + 1 / (2 * M)) := by
            rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul]
        _ ≤ (I.card : ℝ) * (1 + 1 / (2 * M)) := mul_le_mul_of_nonneg_right
            ((Finset.sum_le_sum fun w hw ↦ (Finset.sum_le_univ_sum_of_nonneg
              fun c ↦ hp0 w hw c).trans (hsum w hw)).trans_eq (by simp)) (by positivity)
    have hneg : -(∑ c ∈ L, ∑ w ∈ I, Real.log (1 - p w c)) =
        ∑ c ∈ L, ∑ w ∈ I, -Real.log (1 - p w c) := by simp only [Finset.sum_neg_distrib]
    have := mul_le_mul_of_nonneg_left (show -((I.card : ℝ) * (1 + 1 / (2 * M))) ≤
      ∑ c ∈ L, ∑ w ∈ I, Real.log (1 - p w c) by linarith) (show (0 : ℝ) ≤ 1 / L.card by positivity)
    linarith [show (1 / (L.card : ℝ)) * -((I.card : ℝ) * (1 + 1 / (2 * M))) =
      -((I.card : ℝ) / (L.card : ℝ)) * (1 + 1 / (2 * M)) by ring]
  rw [treeRecZ_eq_sum_mem]
  calc (L.card : ℝ) * Real.exp (-((I.card : ℝ) / (L.card : ℝ)) * (1 + 1 / (2 * M)))
      ≤ (L.card : ℝ) * Real.exp ((1 / (L.card : ℝ)) * ∑ c ∈ L, ∑ w ∈ I, Real.log (1 - p w c)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlog_sum) hLpos.le
    _ ≤ (L.card : ℝ) * ((1 / (L.card : ℝ)) * ∑ c ∈ L, Real.exp (∑ w ∈ I, Real.log (1 - p w c))) :=
        mul_le_mul_of_nonneg_left hj hLpos.le
    _ = ∑ c ∈ L, ∏ w ∈ I, (1 - p w c) := by
        rw [← mul_assoc, mul_one_div_cancel hLpos.ne', one_mul]
        exact Finset.sum_congr rfl fun c _ ↦ by
          rw [Real.exp_sum]; exact Finset.prod_congr rfl fun w hw ↦ Real.exp_log (h1p w hw c)

private lemma sharp_branch_contraction_le {η M x : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1)
    (hM : 7 / η ≤ M) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / (1 + η)) :
    (1 + 1 / M) * (1 + 1 / (2 * M)) * x * Real.exp (x * (1 + 1 / (2 * M)) - 1) ≤
      Real.exp (-η / 2) := by
  rcases eq_or_lt_of_le hx0 with rfl | _
  · simp only [mul_zero, zero_mul]; exact (Real.exp_pos _).le
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hM
  have h1M : 1 / M ≤ η / 7 := by
    rw [div_le_div_iff₀ hMpos (by norm_num)]; rw [div_le_iff₀ hη₀] at hM; linarith
  have hmon : x * Real.exp (x * (1 + 1 / (2 * M)) - 1) ≤
      (1 / (1 + η)) * Real.exp ((1 / (1 + η)) * (1 + 1 / (2 * M)) - 1) := by
    have hpos : (0 : ℝ) < 1 + 1 / (2 * M) := by positivity
    exact mul_le_mul hx1 (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (by positivity)
  have hlog : Real.log ((1 + 1 / M) * (1 + 1 / (2 * M)) * (1 / (1 + η))) +
      ((1 / (1 + η)) * (1 + 1 / (2 * M)) - 1) ≤ -η / 2 := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_div one_ne_zero (by linarith),
      Real.log_one, zero_sub]
    have hl1 : Real.log (1 + 1 / M) ≤ 1 / M := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / M by positivity)]
    have hl2 : Real.log (1 + 1 / (2 * M)) ≤ 1 / (2 * M) := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (2 * M) by positivity)]
    have hl3 : η / (1 + η) ≤ Real.log (1 + η) := by
      have h := Real.log_le_sub_one_of_pos (show 0 < (1 + η)⁻¹ by positivity)
      rw [Real.log_inv] at h
      linarith [show 1 - (1 + η)⁻¹ = η / (1 + η) by field_simp; ring]
    have h2u : η ≤ 2 * (η / (1 + η)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by linarith)]; nlinarith
    have hlast : 1 / (1 + η) * (1 / (2 * M)) ≤ 1 / (2 * M) :=
      mul_le_of_le_one_left (by positivity) (by rw [div_le_one (by linarith)]; linarith)
    linarith [show 1 / (1 + η) * (1 + 1 / (2 * M)) - 1 =
      -(η / (1 + η)) + 1 / (1 + η) * (1 / (2 * M)) by field_simp; ring,
      show 1 / (2 * M) = (1 / M) / 2 by ring]
  calc _ = (1 + 1 / M) * (1 + 1 / (2 * M)) * (x * Real.exp (x * (1 + 1 / (2 * M)) - 1)) := by ring
    _ ≤ (1 + 1 / M) * (1 + 1 / (2 * M)) *
        ((1 / (1 + η)) * Real.exp ((1 / (1 + η)) * (1 + 1 / (2 * M)) - 1)) :=
        mul_le_mul_of_nonneg_left hmon (by positivity)
    _ = Real.exp (Real.log ((1 + 1 / M) * (1 + 1 / (2 * M)) * (1 / (1 + η))) +
        ((1 / (1 + η)) * (1 + 1 / (2 * M)) - 1)) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]; ring
    _ ≤ Real.exp (-η / 2) := Real.exp_le_exp.mpr hlog

private lemma root_ssm_exp_bound {η M t : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1)
    (hM : 7 / η ≤ M) (ht1 : t ≤ 1 / (1 + η)) :
    (2 * t - 1) - (2 * t - 1) ^ 2 + η / 2 +
      ((3 / 2 + t) / M - 1 / (η * (M + 1))) ≤ Real.log 2 := by
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hM7 : 7 < M := lt_of_lt_of_le (by rw [lt_div_iff₀ hη₀]; linarith) hM
  have h1M : 1 / M ≤ η / 7 := by
    rw [div_le_div_iff₀ hMpos (by norm_num)]; rw [div_le_iff₀ hη₀] at hM; linarith
  have hgain : 7 / (8 * η * M) ≤ 1 / (η * (M + 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h1 : (3 / 2 + t) / M - 7 / (8 * η * M) ≤ max 0 ((3 / 2 + t) * (η / 7) - 1 / 8) := by
    rw [show (3 / 2 + t) / M - 7 / (8 * η * M) =
      ((3 / 2 + t) - 7 / (8 * η)) * (1 / M) by field_simp]
    by_cases hn : (3 / 2 + t) - 7 / (8 * η) ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg hn (by positivity)).trans (le_max_left _ _)
    · push Not at hn; have := mul_le_mul_of_nonneg_left h1M hn.le
      have : ((3 / 2 + t) - 7 / (8 * η)) * (η / 7) = (3 / 2 + t) * (η / 7) - 1 / 8 := by
        field_simp
      exact le_trans (by linarith) (le_max_right _ _)
  set u : ℝ := 2 * t - 1
  have hu_le : u ≤ (1 - η) / (1 + η) := by
    have : 2 * t ≤ 2 / (1 + η) := by
      rw [← mul_one_div]; exact mul_le_mul_of_nonneg_left ht1 (by norm_num)
    linarith [show 2 / (1 + η) - 1 = (1 - η) / (1 + η) by field_simp; ring]
  have h2 : u - u ^ 2 + η / 2 + max 0 ((3 / 2 + t) * (η / 7) - 1 / 8) ≤ 116 / 168 := by
    by_cases hh : η ≤ 1 / 2
    · have : u - u ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
      have : t ≤ 1 := ht1.trans (by rw [div_le_one (by linarith)]; linarith)
      have : max 0 ((3 / 2 + t) * (η / 7) - 1 / 8) ≤ 3 / 56 := max_le (by norm_num) (by nlinarith)
      linarith
    · push Not at hh
      have : u ≤ 1 / 3 :=
        hu_le.trans (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
      have : (η - 1 / 2) * (η - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have : (1 - η) / (1 + η) + η / 2 ≤ 116 / 168 := by
        rw [div_add' _ _ _ (by linarith), div_le_iff₀ (by linarith)]; nlinarith
      have : (1 - η) / (1 + η) + (17 / 21 * η - 1 / 8) ≤ 116 / 168 := by
        rw [div_add' _ _ _ (by linarith), div_le_iff₀ (by linarith)]; nlinarith
      rw [add_max, add_zero]; exact max_le (by nlinarith [sq_nonneg u]) (by nlinarith [sq_nonneg u])
  linarith [Real.log_two_gt_d9]

/-- Root-level exponential constant estimate for `HasStrongSpatialMixing` on trees. -/
theorem root_ssm_constant_le {η M Δ t : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1)
    (hM : 7 / η ≤ M) (hΔM : M = η * Δ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / (1 + η)) :
    2 * Real.sqrt 2 * Real.sqrt ((1 + 1 / M) * (1 + 1 / (2 * M))) *
        Real.sqrt (t * (1 - t)) * Real.exp (t * (1 + 1 / (2 * M)) - 1 / 2) *
        (Real.exp (-1 / η) / (1 - 1 / (M + 1)) ^ Δ) ≤ 2 * Real.exp (-η / 4) := by
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hM
  have h1m : 0 < 1 - 1 / (M + 1) := by
    linarith [show 1 / (M + 1) < 1 by rw [div_lt_one (by linarith)]; linarith]
  rcases eq_or_lt_of_le ht0 with rfl | _
  · simp only [zero_mul, Real.sqrt_zero, mul_zero]; positivity
  have h1t : 0 < 1 - t := by
    linarith [show 1 / (1 + η) < 1 by rw [div_lt_one (by linarith)]; linarith]
  have hpow_ge : Real.exp (-1 / η + 1 / (2 * η * (M + 1))) ≤ (1 - 1 / (M + 1)) ^ Δ := by
    rw [Real.rpow_def_of_pos h1m]; refine Real.exp_le_exp.mpr ?_
    have hq := neg_log_one_sub_le_quad (show 0 ≤ 1 / (M + 1) by positivity) (by linarith)
    have h1m' : 1 - 1 / (M + 1) = M / (M + 1) := by field_simp; ring
    have hsimp : 1 / (M + 1) + (1 / (M + 1)) ^ 2 / (2 * (1 - 1 / (M + 1))) =
        1 / M - 1 / (2 * M * (M + 1)) := by rw [h1m']; field_simp; ring
    have hΔpos : 0 < Δ := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left (show -(1 / M - 1 / (2 * M * (M + 1))) ≤
      Real.log (1 - 1 / (M + 1)) by linarith) hΔpos.le
    have h1 : Δ * (1 / M - 1 / (2 * M * (M + 1))) = 1 / η - 1 / (2 * η * (M + 1)) := by
      rw [show Δ = M / η by rw [hΔM]; field_simp]; field_simp
    rw [mul_comm (Real.log _)] at *; linarith [show -1 / η = -(1 / η) by ring]
  have hratio : Real.exp (-1 / η) / (1 - 1 / (M + 1)) ^ Δ ≤ Real.exp (-1 / (2 * η * (M + 1))) :=
    (div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hpow_ge).trans_eq
      (by rw [← Real.exp_sub]; congr 1; ring)
  set A := Real.sqrt 2 * Real.sqrt ((1 + 1 / M) * (1 + 1 / (2 * M))) *
      Real.sqrt (t * (1 - t)) * Real.exp (t * (1 + 1 / (2 * M)) - 1 / 2) *
      Real.exp (-1 / (2 * η * (M + 1)))
  have hA_sq : A ^ 2 = (1 + 1 / M) * (1 + 1 / (2 * M)) * (2 * t * (1 - t)) *
      Real.exp (2 * t - 1 + t / M - 1 / (η * (M + 1))) := by
    dsimp only [A]; rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_assoc (_ * _ * _), ← Real.exp_add,
      show (2 : ℕ) * (t * (1 + 1 / (2 * M)) - 1 / 2) + (2 : ℕ) * (-1 / (2 * η * (M + 1))) =
        2 * t - 1 + t / M - 1 / (η * (M + 1)) by push_cast; field_simp; ring]; ring
  have hA_sq_le : A ^ 2 ≤ (Real.exp (-η / 4)) ^ 2 := by
    rw [hA_sq, ← Real.exp_nat_mul]
    have h1M_e : (1 + 1 / M) * (1 + 1 / (2 * M)) ≤ Real.exp (3 / (2 * M)) := by
      calc (1 + 1 / M) * (1 + 1 / (2 * M))
          ≤ Real.exp (1 / M) * Real.exp (1 / (2 * M)) :=
            mul_le_mul (by linarith [Real.add_one_le_exp (1 / M)])
              (by linarith [Real.add_one_le_exp (1 / (2 * M))]) (by positivity) (Real.exp_pos _).le
        _ = Real.exp (3 / (2 * M)) := by rw [← Real.exp_add]; congr 1; ring
    have h2t_e : 2 * t * (1 - t) ≤ (1 / 2) * Real.exp (-(2 * t - 1) ^ 2) := by
      linarith [Real.add_one_le_exp (-(2 * t - 1) ^ 2),
        show 2 * t * (1 - t) = (1 - (2 * t - 1) ^ 2) / 2 by ring]
    rw [show Real.exp ((2 : ℕ) * (-η / 4)) = (1 / 2) * Real.exp (Real.log 2 - η / 2) by
      rw [Real.exp_sub, Real.exp_log (by norm_num),
        show ((2 : ℕ) : ℝ) * (-η / 4) = -(η / 2) by push_cast; ring, Real.exp_neg]; ring]
    calc _ ≤ Real.exp (3 / (2 * M)) * ((1 / 2) * Real.exp (-(2 * t - 1) ^ 2)) *
          Real.exp (2 * t - 1 + t / M - 1 / (η * (M + 1))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1M_e h2t_e (by positivity)
            (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = (1 / 2) * Real.exp ((2 * t - 1) - (2 * t - 1) ^ 2 +
            ((3 / 2 + t) / M - 1 / (η * (M + 1)))) := by
          rw [show Real.exp (3 / (2 * M)) * (1 / 2 * Real.exp (-(2 * t - 1) ^ 2)) *
              Real.exp (2 * t - 1 + t / M - 1 / (η * (M + 1))) =
              1 / 2 * (Real.exp (3 / (2 * M)) * Real.exp (-(2 * t - 1) ^ 2) *
                Real.exp (2 * t - 1 + t / M - 1 / (η * (M + 1)))) by ring,
            ← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ ≤ (1 / 2) * Real.exp (Real.log 2 - η / 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (by linarith only [root_ssm_exp_bound hη₀ hη₁ hM ht1])) (by norm_num)
  have hA_le : A ≤ Real.exp (-η / 4) := by
    have : 0 ≤ A := by dsimp only [A]; positivity
    nlinarith [Real.exp_pos (-η / 4)]
  have h1 := mul_le_mul_of_nonneg_left hratio
    (show 0 ≤ 2 * Real.sqrt 2 * Real.sqrt ((1 + 1 / M) * (1 + 1 / (2 * M))) *
      Real.sqrt (t * (1 - t)) * Real.exp (t * (1 + 1 / (2 * M)) - 1 / 2) by positivity)
  linarith [show 2 * Real.sqrt 2 * Real.sqrt ((1 + 1 / M) * (1 + 1 / (2 * M))) *
    Real.sqrt (t * (1 - t)) * Real.exp (t * (1 + 1 / (2 * M)) - 1 / 2) *
    Real.exp (-1 / (2 * η * (M + 1))) = 2 * A by dsimp only [A]; ring]

end SharpAnalytic

/-! ### Sharp Fisher-Rao Branch Contraction and Unpinned Tree TID -/

section SharpContractionAndTID

private lemma sum_p_div_one_sub_sq_mul_prod_le {ι : Type*} (I : Finset ι) {p : ι → ℝ} {M : ℝ}
    (hM : 0 < M) (hp0 : ∀ w ∈ I, 0 ≤ p w) (hpM : ∀ w ∈ I, p w ≤ 1 / (M + 1)) :
    (∑ w ∈ I, p w / (1 - p w) ^ 2) * (∏ w ∈ I, (1 - p w)) ≤
      (1 + 1 / M) * (1 + 1 / (2 * M)) / Real.exp 1 := by
  let u : ι → ℝ := fun w ↦ p w / (1 - p w)
  have h1p : ∀ w ∈ I, 0 < 1 - p w := fun w hw ↦ by
    linarith [hpM w hw, show 1 / (M + 1) < 1 by rw [div_lt_one (by linarith)]; linarith]
  have hu0 : ∀ w ∈ I, 0 ≤ u w := fun w hw ↦ div_nonneg (hp0 w hw) (h1p w hw).le
  have huM : ∀ w ∈ I, u w ≤ 1 / M := fun w hw ↦ by
    rw [div_le_div_iff₀ (h1p w hw) hM]
    have := hpM w hw; rw [le_div_iff₀ (by linarith)] at this; linarith
  have hsum_le : ∑ w ∈ I, p w / (1 - p w) ^ 2 ≤ (1 + 1 / M) * ∑ w ∈ I, u w := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun w hw ↦ ?_
    have := (h1p w hw).ne'
    rw [show p w / (1 - p w) ^ 2 = (1 + u w) * u w by dsimp only [u]; field_simp; ring]
    exact mul_le_mul_of_nonneg_right (by linarith [huM w hw]) (hu0 w hw)
  set α : ℝ := 2 * M / (2 * M + 1)
  have hprod_le : ∏ w ∈ I, (1 - p w) ≤ Real.exp (-α * ∑ w ∈ I, u w) := by
    rw [show ∏ w ∈ I, (1 - p w) = Real.exp (-∑ w ∈ I, Real.log (1 + u w)) by
      rw [← Finset.sum_neg_distrib, Real.exp_sum]; refine Finset.prod_congr rfl fun w hw ↦ ?_
      have := (h1p w hw).ne'
      rw [show 1 + u w = (1 - p w)⁻¹ by dsimp only [u]; field_simp; ring,
        Real.log_inv, neg_neg, Real.exp_log (h1p w hw)]]
    refine Real.exp_le_exp.mpr ?_
    have hlb : α * ∑ w ∈ I, u w ≤ ∑ w ∈ I, Real.log (1 + u w) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun w hw ↦ ?_
      have h3 : α ≤ 2 / (2 + u w) := by
        dsimp only [α]; rw [div_le_div_iff₀ (by linarith) (by linarith [hu0 w hw])]
        have := huM w hw; rw [le_div_iff₀ hM] at this; linarith
      have h4 : α * u w ≤ 2 * u w / (2 + u w) :=
        (mul_le_mul_of_nonneg_right h3 (hu0 w hw)).trans_eq (div_mul_eq_mul_div _ _ _)
      exact h4.trans (two_mul_div_le_log_one_add (hu0 w hw))
    linarith
  set U := ∑ w ∈ I, u w
  have hxe : α * U * Real.exp (-(α * U)) ≤ 1 / Real.exp 1 :=
    (mul_le_mul_of_nonneg_right
      (show α * U ≤ Real.exp (α * U - 1) by linarith [Real.add_one_le_exp (α * U - 1)])
      (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add, show α * U - 1 + -(α * U) = -1 by ring, Real.exp_neg, one_div])
  have hUe : U * Real.exp (-α * U) ≤ (1 + 1 / (2 * M)) / Real.exp 1 := by
    have : 0 < α := by positivity
    rw [show U * Real.exp (-α * U) = (1 / α) * (α * U * Real.exp (-(α * U))) by
      rw [show -α * U = -(α * U) by ring]; field_simp,
      show 1 / α = 1 + 1 / (2 * M) by dsimp only [α]; field_simp]
    exact (mul_le_mul_of_nonneg_left hxe (by positivity)).trans_eq (by ring)
  have hU0 : 0 ≤ (1 + 1 / M) * U :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun w hw ↦ hu0 w hw)
  exact (mul_le_mul hsum_le hprod_le (Finset.prod_nonneg fun w hw ↦ (h1p w hw).le) hU0).trans
    ((by ring : _ = (1 + 1 / M) * (U * Real.exp (-α * U))).trans_le
      ((mul_le_mul_of_nonneg_left hUe (by positivity)).trans_eq (by ring)))

/-- Membership characterization for `sphereFinset G v ℓ`. -/
theorem mem_sphereFinset_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {v : V} {ℓ : ℕ} {u : V} : u ∈ sphereFinset G v ℓ ↔ G.edist v u = (ℓ : ℕ∞) := by
  change u ∈ (Finset.univ.filter _) ↔ _; simp

/-- Definitional ratio formula for `unpinnedMarginal G L v c`. -/
theorem unpinnedMarginal_eq_div {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ} (L : V → Finset (Fin q))
    (v : V) (c : Fin q) : unpinnedMarginal G L v c =
      (((properListColorings G L).filter fun f ↦ f v = c).card : ℝ) /
        ((properListColorings G L).card : ℝ) := rfl

/-- Definitional ratio formula for `listColoringMarginal G L Λ π v c`. -/
theorem listColoringMarginal_eq_div {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ} (L : V → Finset (Fin q))
    (Λ : Finset V) (π : Λ → Fin q) (v : V) (c : Fin q) :
    listColoringMarginal G L Λ π v c =
      (((pinExtensions G L Λ π).filter fun f ↦ f v = c).card : ℝ) /
        ((pinExtensions G L Λ π).card : ℝ) := rfl

/-- Filter characterization of `pinExtensions G L Λ π`. -/
theorem pinExtensions_eq_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ} (L : V → Finset (Fin q))
    (Λ : Finset V) (π : Λ → Fin q) :
    pinExtensions G L Λ π =
      (properListColorings G L).filter fun f ↦ ∀ x : Λ, f x.1 = π x := rfl

/-- Sharpened adjoint branch contraction in `chiSqNorm`. -/
theorem chiSqNorm_adjoint_branch_sum_le_sharp {q : ℕ} (L : Finset (Fin q)) {ι : Type*}
    (I : Finset ι) {p : ι → Fin q → ℝ} {M : ℝ} (hM : 0 < M)
    (hp0 : ∀ y ∈ I, ∀ c, 0 ≤ p y c) (hpM : ∀ y ∈ I, ∀ c, p y c ≤ 1 / (M + 1))
    (hZ : 0 < treeRecZ L I p) {ψ : Fin q → ℝ} (hsupp : ∀ c, treeRecStep L I p c = 0 → ψ c = 0) :
    ∑ w ∈ I, chiSqNorm (p w) (fun c ↦ p w c * ψ c / (1 - p w c)) ≤
      ((1 + 1 / M) * (1 + 1 / (2 * M)) / (Real.exp 1 * treeRecZ L I p)) *
        chiSqNorm (treeRecStep L I p) ψ := by
  have h1p : ∀ y ∈ I, ∀ c, 0 < 1 - p y c := fun y hy c ↦ by
    linarith [hpM y hy c, show 1 / (M + 1) < 1 by rw [div_lt_one (by linarith)]; linarith]
  simp only [chiSqNorm_def]; rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun c _ ↦ ?_).trans_eq (by rw [← Finset.mul_sum])
  have hsum_w : (∑ w ∈ I, if p w c = 0 then (0 : ℝ) else (p w c * ψ c / (1 - p w c)) ^ 2 / p w c) =
      (∑ w ∈ I, p w c / (1 - p w c) ^ 2) * (ψ c) ^ 2 := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun w hw ↦ ?_
    by_cases hwc : p w c = 0 <;> [simp [hwc];
      (have := (h1p w hw c).ne'; simp only [hwc, ↓reduceIte]; field_simp)]
  rw [hsum_w]
  by_cases hprc : treeRecStep L I p c = 0
  · simp [hprc, hsupp c hprc]
  · simp only [hprc, ↓reduceIte]
    have hcL : c ∈ L := by by_contra h; simp [treeRecStep_def, treeRecWeight_def, h] at hprc
    have hpr_eq : treeRecStep L I p c = (∏ w ∈ I, (1 - p w c)) / treeRecZ L I p := by
      simp [treeRecStep_def, treeRecWeight_def, hcL]
    have hpr_pos : 0 < treeRecStep L I p c :=
      hpr_eq ▸ div_pos (Finset.prod_pos fun w hw ↦ h1p w hw c) hZ
    have hfac : (∑ w ∈ I, p w c / (1 - p w c) ^ 2) * treeRecStep L I p c ≤
        (1 + 1 / M) * (1 + 1 / (2 * M)) / (Real.exp 1 * treeRecZ L I p) := by
      rw [hpr_eq, ← mul_div_assoc, ← div_div]
      exact div_le_div_of_nonneg_right
        (sum_p_div_one_sub_sq_mul_prod_le I hM (fun w hw ↦ hp0 w hw c) (fun w hw ↦ hpM w hw c))
        hZ.le
    exact (by field_simp : _ = ((∑ w ∈ I, p w c / (1 - p w c) ^ 2) * treeRecStep L I p c) *
      ((ψ c) ^ 2 / treeRecStep L I p c)).trans_le
      (mul_le_mul_of_nonneg_right hfac (div_nonneg (sq_nonneg _) hpr_pos.le))

/-- Multi-child primal `chiSqNorm` contraction for a sum of `treeJacStep` actions across `w ∈ I`. -/
theorem chiSqNorm_sum_treeJacStep_le_sharp {q : ℕ} (L : Finset (Fin q)) {ι : Type*}
    (I : Finset ι) {p : ι → Fin q → ℝ} {M : ℝ} (hM : 0 < M)
    (hp0 : ∀ y ∈ I, ∀ c, 0 ≤ p y c) (hpM : ∀ y ∈ I, ∀ c, p y c ≤ 1 / (M + 1))
    (hZ : 0 < treeRecZ L I p) {φ : ι → Fin q → ℝ} (hsupp : ∀ w ∈ I, ∀ c, p w c = 0 → φ w c = 0) :
    chiSqNorm (treeRecStep L I p)
        (fun a ↦ ∑ w ∈ I, treeJacStep (treeRecStep L I p) (p w) (φ w) a) ≤
      ((1 + 1 / M) * (1 + 1 / (2 * M)) / (Real.exp 1 * treeRecZ L I p)) *
        ∑ w ∈ I, chiSqNorm (p w) (φ w) := by
  let pr := treeRecStep L I p
  have h1p : ∀ y ∈ I, ∀ c, 0 < 1 - p y c := fun y hy c ↦ by
    linarith [hpM y hy c, show 1 / (M + 1) < 1 by rw [div_lt_one (by linarith)]; linarith]
  have hpr0 : ∀ a, 0 ≤ pr a := fun a ↦
    div_nonneg (treeRecWeight_nonneg L I (fun y hy c ↦ by linarith [h1p y hy c]) a) hZ.le
  have hpr_sum : ∑ a : Fin q, pr a = 1 := by
    simp only [pr, treeRecStep_def, ← Finset.sum_div, ← treeRecZ_def]; exact div_self hZ.ne'
  let v : Fin q → ℝ := fun a ↦ ∑ w ∈ I, φ w a / (1 - p w a)
  set S : ℝ := ∑ b : Fin q, pr b * v b
  have hterm_eq : ∀ a : Fin q,
      (if pr a = 0 then (0 : ℝ) else (∑ w ∈ I, treeJacStep pr (p w) (φ w) a) ^ 2 / pr a) =
        pr a * (S - v a) ^ 2 := fun a ↦ by
    have hj : ∑ w ∈ I, treeJacStep pr (p w) (φ w) a = pr a * (S - v a) := by
      simp_rw [treeJacStep_eq_sub, ← Finset.mul_sum, Finset.sum_sub_distrib]
      congr 2; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ ↦ by simp_rw [v, Finset.mul_sum, mul_div_assoc]
    rw [hj]; by_cases ha : pr a = 0 <;> [simp [ha]; (simp only [ha, ↓reduceIte]; field_simp)]
  have hcs_a : ∀ a : Fin q, pr a * (v a) ^ 2 ≤
      ((1 + 1 / M) * (1 + 1 / (2 * M)) / (Real.exp 1 * treeRecZ L I p)) *
        ∑ w ∈ I, if p w a = 0 then (0 : ℝ) else (φ w a) ^ 2 / p w a := fun a ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq I
      (fun w ↦ if p w a = 0 then (0 : ℝ) else Real.sqrt (p w a) / (1 - p w a))
      (fun w ↦ if p w a = 0 then (0 : ℝ) else φ w a / Real.sqrt (p w a))
    have hlhs : ∑ w ∈ I, (if p w a = 0 then (0 : ℝ) else Real.sqrt (p w a) / (1 - p w a)) *
        (if p w a = 0 then 0 else φ w a / Real.sqrt (p w a)) = v a :=
      Finset.sum_congr rfl fun w hw ↦ by
        by_cases hwa : p w a = 0
        · simp [hwa, hsupp w hw a hwa]
        · have := (Real.sqrt_pos.mpr (lt_of_le_of_ne (hp0 w hw a) (Ne.symm hwa))).ne'
          simp only [hwa, ↓reduceIte]; field_simp
    have hr1 : ∑ w ∈ I, (if p w a = 0 then (0 : ℝ) else Real.sqrt (p w a) / (1 - p w a)) ^ 2 =
        ∑ w ∈ I, p w a / (1 - p w a) ^ 2 := Finset.sum_congr rfl fun w hw ↦ by
      by_cases h : p w a = 0 <;> [simp [h]; simp [h, div_pow, Real.sq_sqrt (hp0 w hw a)]]
    have hr2 : ∑ w ∈ I, (if p w a = 0 then (0 : ℝ) else φ w a / Real.sqrt (p w a)) ^ 2 =
        ∑ w ∈ I, if p w a = 0 then (0 : ℝ) else (φ w a) ^ 2 / p w a :=
      Finset.sum_congr rfl fun w hw ↦ by
        by_cases h : p w a = 0 <;> [simp [h]; simp [h, div_pow, Real.sq_sqrt (hp0 w hw a)]]
    rw [hlhs, hr1, hr2] at hcs
    have hnn : 0 ≤ ∑ w ∈ I, if p w a = 0 then (0 : ℝ) else (φ w a) ^ 2 / p w a :=
      Finset.sum_nonneg fun w hw ↦ by
        split_ifs <;> [exact le_rfl; exact div_nonneg (sq_nonneg _) (hp0 w hw a)]
    by_cases haL : a ∈ L
    · have hpr_eq : pr a = (∏ w ∈ I, (1 - p w a)) / treeRecZ L I p := by
        simp [pr, treeRecStep_def, treeRecWeight_def, haL]
      have hfac : pr a * (∑ w ∈ I, p w a / (1 - p w a) ^ 2) ≤
          (1 + 1 / M) * (1 + 1 / (2 * M)) / (Real.exp 1 * treeRecZ L I p) := by
        rw [hpr_eq, mul_comm, ← mul_div_assoc, ← div_div]
        exact div_le_div_of_nonneg_right
          (sum_p_div_one_sub_sq_mul_prod_le I hM (fun w hw ↦ hp0 w hw a) (fun w hw ↦ hpM w hw a))
          hZ.le
      exact (mul_le_mul_of_nonneg_left hcs (hpr0 a)).trans
        ((by ring : _ = (pr a * ∑ w ∈ I, p w a / (1 - p w a) ^ 2) * _).trans_le
          (mul_le_mul_of_nonneg_right hfac hnn))
    · have hpr0' : pr a = 0 := by simp [pr, treeRecStep_def, treeRecWeight_def, haL]
      rw [hpr0', zero_mul]; exact mul_nonneg (by positivity) hnn
  have hvar : ∑ a : Fin q, pr a * (S - v a) ^ 2 = (∑ a : Fin q, pr a * (v a) ^ 2) - S ^ 2 := by
    simp_rw [show ∀ a, pr a * (S - v a) ^ 2 =
      pr a * (v a) ^ 2 - 2 * S * (pr a * v a) + S ^ 2 * pr a from fun _ ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hpr_sum, mul_one]; ring
  calc chiSqNorm pr (fun a ↦ ∑ w ∈ I, treeJacStep pr (p w) (φ w) a)
      = (∑ a : Fin q, pr a * (v a) ^ 2) - S ^ 2 := by
        rw [chiSqNorm_def]; exact (Finset.sum_congr rfl fun a _ ↦ hterm_eq a).trans hvar
    _ ≤ ∑ a : Fin q, pr a * (v a) ^ 2 := by linarith [sq_nonneg S]
    _ ≤ _ := by
        refine (Finset.sum_le_sum fun a _ ↦ hcs_a a).trans_eq ?_
        simp_rw [chiSqNorm_def, ← Finset.mul_sum]
        rw [Finset.sum_comm]

/-- Exponential contraction factor `exp(-η / 2)` for the multi-child tree step. -/
theorem treeRec_contraction_factor_le_exp {q : ℕ} (L : Finset (Fin q)) {ι : Type*}
    (I : Finset ι) {p : ι → Fin q → ℝ} {η M Δ : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1)
    (hM : 7 / η ≤ M) (hΔM : M = η * Δ) (hIΔ : (I.card : ℝ) ≤ Δ)
    (hIL : (I.card : ℝ) + M ≤ (L.card : ℝ))
    (hp0 : ∀ w ∈ I, ∀ c, 0 ≤ p w c) (hpM : ∀ w ∈ I, ∀ c, p w c ≤ 1 / (M + 1))
    (hsum : ∀ w ∈ I, ∑ c : Fin q, p w c ≤ 1) :
    (I.card : ℝ) * ((1 + 1 / M) * (1 + 1 / (2 * M)) / (Real.exp 1 * treeRecZ L I p)) ≤
      Real.exp (-η / 2) := by
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hLpos : (0 : ℝ) < L.card := by linarith [Nat.cast_nonneg (α := ℝ) I.card]
  set x : ℝ := (I.card : ℝ) / (L.card : ℝ)
  have hx1 : x ≤ 1 / (1 + η) := by
    rw [div_le_div_iff₀ hLpos (by linarith)]
    linarith [show (I.card : ℝ) * η ≤ M by nlinarith]
  have hZ := treeRecZ_ge_card_mul_exp L (Finset.card_pos.mp (by exact_mod_cast hLpos)) I hMpos
    hp0 hpM hsum
  have hdiv : (I.card : ℝ) / (Real.exp 1 * treeRecZ L I p) ≤
      x * Real.exp (x * (1 + 1 / (2 * M)) - 1) :=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left hZ (Real.exp_pos _).le)).trans_eq (by
        rw [Real.exp_sub, show -((I.card : ℝ) / (L.card : ℝ)) * (1 + 1 / (2 * M)) =
          -(x * (1 + 1 / (2 * M))) by dsimp only [x]; ring, Real.exp_neg]
        dsimp only [x]; field_simp)
  exact ((by ring : _ = (1 + 1 / M) * (1 + 1 / (2 * M)) *
    ((I.card : ℝ) / (Real.exp 1 * treeRecZ L I p))).trans_le
    ((mul_le_mul_of_nonneg_left hdiv (by positivity)).trans_eq (by ring))).trans
    (sharp_branch_contraction_le hη₀ hη₁ hM (by positivity) hx1)

private lemma sum_sphereFinset_succ {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (r : V) (n : ℕ) (g : V → ℝ)
    [∀ w : V, DecidablePred (· ∈ subtreeVerts T r w)] :
    ∑ u ∈ sphereFinset T r (n + 1), g u =
      ∑ w ∈ (T.neighborFinset r).attach,
        ∑ u ∈ sphereFinset (T.induce (subtreeVerts T r w.1))
          ⟨w.1, mem_subtreeVerts_self hT r w.1⟩ n, g u.1 := by
  classical
  let emb : ∀ w : {x // x ∈ T.neighborFinset r},
      subtreeVerts T r w.1 ↪ V := fun _ ↦ ⟨Subtype.val, Subtype.coe_injective⟩
  have hpart : sphereFinset T r (n + 1) =
      (T.neighborFinset r).attach.biUnion fun w ↦
        (sphereFinset (T.induce (subtreeVerts T r w.1))
          ⟨w.1, mem_subtreeVerts_self hT r w.1⟩ n).map (emb w) := by
    ext u; simp only [mem_sphereFinset_iff, Finset.mem_biUnion, Finset.mem_attach, true_and,
      Finset.mem_map, Subtype.exists, emb, Function.Embedding.coeFn_mk]
    refine ⟨fun hed ↦ ?_, fun ⟨w, hw, _, huw, hed, h⟩ ↦ ?_⟩
    · have hur : u ≠ r := fun h ↦ by
        subst h; rw [SimpleGraph.edist_self] at hed
        exact Nat.succ_ne_zero n (Nat.cast_injective (R := ℕ∞) (by simpa using hed.symm))
      obtain ⟨w, ⟨hw, huw⟩, _⟩ := exists_unique_branch_of_ne hT hur
      refine ⟨w, hw, u, huw, ?_, rfl⟩
      have h1 := subtreeVerts_branch_edist hT ((T.mem_neighborFinset r w).mp hw) huw
      have hTw := subtreeVerts_isTree (T := T) (r := r) (x := w) hT
      rw [hed, edist_eq_length_of_isPath hTw (treePath_isPath hTw _ _), length_treePath] at h1
      rw [edist_eq_length_of_isPath hTw (treePath_isPath hTw _ _), length_treePath]
      have h1' : n + 1 = 1 + (T.induce (subtreeVerts T r w)).dist
          ⟨w, mem_subtreeVerts_self hT r w⟩ ⟨u, huw⟩ := by
        exact_mod_cast h1
      exact congr_arg ((↑) : ℕ → ℕ∞) (by omega)
    · subst h; rw [subtreeVerts_branch_edist hT ((T.mem_neighborFinset r w).mp hw) huw, hed]
      exact congr_arg ((↑) : ℕ → ℕ∞) (Nat.add_comm 1 n)
  rw [hpart, Finset.sum_biUnion fun w₁ _ w₂ _ hne ↦ Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ by
    simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk] at hu₁ hu₂
    rcases hu₁ with ⟨⟨v₁, h1⟩, _, rfl⟩; rcases hu₂ with ⟨⟨_, h2⟩, _, heq⟩; dsimp only at heq
    subst heq; exact subtreeVerts_branch_disjoint hT ((T.mem_neighborFinset r w₁.1).mp w₁.2)
      ((T.mem_neighborFinset r w₂.1).mp w₂.2) (fun h ↦ hne (Subtype.ext h)) h1 h2]
  exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_map _ _ _

private lemma chiSqNorm_center_le {q : ℕ} {p φ : Fin q → ℝ}
    (hsum : ∑ c : Fin q, p c = 1) (hsupp : ∀ c, p c = 0 → φ c = 0) :
    chiSqNorm p (fun c ↦ φ c - p c * ∑ d : Fin q, φ d) ≤ chiSqNorm p φ := by
  set m := ∑ d : Fin q, φ d
  have hterm : ∀ c : Fin q, (if p c = 0 then (0 : ℝ) else (φ c - p c * m) ^ 2 / p c) =
      (if p c = 0 then 0 else (φ c) ^ 2 / p c) - 2 * m * φ c + m ^ 2 * p c := fun c ↦ by
    by_cases hc : p c = 0
    · simp [hc, hsupp c hc]
    · simp only [hc, ↓reduceIte]; field_simp; ring
  have hexp : chiSqNorm p (fun c ↦ φ c - p c * m) = chiSqNorm p φ - m ^ 2 := by
    simp only [chiSqNorm_def]; rw [Finset.sum_congr rfl fun c _ ↦ hterm c, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum, mul_one]; dsimp [m]; ring
  linarith [sq_nonneg m]

/-- Structural, distance, degree, and list-slack properties transferred to a child subtree
branch `T.induce (subtreeVerts T r w)`. -/
theorem subtree_branch_props {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {q Δ M : ℕ}
    {r w : V} (hadj : T.Adj r w) (hΔ : ∀ x : V, T.degree x ≤ Δ)
    {L : V → Finset (Fin q)} (hL : ∀ x : V, x ≠ r → T.degree x + M ≤ (L x).card)
    [DecidablePred (· ∈ subtreeVerts T r w)] :
    (T.induce (subtreeVerts T r w)).IsTree ∧
      (∀ x : subtreeVerts T r w, T.dist r x.1 = 1 +
        (T.induce (subtreeVerts T r w)).dist ⟨w, mem_subtreeVerts_self hT r w⟩ x) ∧
      (∀ x : subtreeVerts T r w, (T.induce (subtreeVerts T r w)).degree x ≤ Δ) ∧
      (T.induce (subtreeVerts T r w)).degree ⟨w, mem_subtreeVerts_self hT r w⟩ + (M + 1) ≤
        (L w).card ∧
      (∀ x : subtreeVerts T r w, x ≠ ⟨w, mem_subtreeVerts_self hT r w⟩ →
        (T.induce (subtreeVerts T r w)).degree x + M ≤ (L x.1).card) := by
  classical
  have hTw := subtreeVerts_isTree (T := T) (r := r) (x := w) hT
  have hdeg_w := subtreeVerts_branch_degree hT hadj
  refine ⟨hTw, fun x ↦ ?_, fun ⟨x, hx⟩ ↦ ?_, by have := hL w hadj.ne'; omega, fun x hx ↦ ?_⟩
  · have h1 := subtreeVerts_branch_edist hT hadj x.2
    rw [edist_eq_length_of_isPath hT (treePath_isPath hT r x.1), length_treePath,
      edist_eq_length_of_isPath hTw (treePath_isPath hTw _ x), length_treePath] at h1
    exact_mod_cast h1
  · by_cases hxw : x = w
    · rw [show (⟨x, hx⟩ : subtreeVerts T r w) = ⟨w, mem_subtreeVerts_self hT r w⟩ from
        Subtype.ext hxw]; have := hΔ w; omega
    · rw [subtreeVerts_branch_degree_ne hT hadj hx hxw]; exact hΔ x
  · rw [subtreeVerts_branch_degree_ne hT hadj x.2 (fun h ↦ hx (Subtype.ext h))]
    exact hL x.1 (fun h ↦ not_mem_subtreeVerts_root_of_ne hadj.ne' (h ▸ x.2))

private lemma sum_sphere_sum_abs_cov_le {q Δ M : ℕ} {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1)
    (hΔ_lb : (7 : ℝ) / η ^ 2 ≤ (Δ : ℝ)) (hM : η * (Δ : ℝ) ≤ (M : ℝ)) :
    ∀ (ℓ : ℕ) {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj],
      T.IsTree → ∀ (L : V → Finset (Fin q)),
      (∀ x : V, T.degree x ≤ Δ) → (∀ x : V, T.degree x + M ≤ (L x).card) →
      ∀ (r : V) (ψ : Fin q → ℝ), ∑ a : Fin q, ψ a = 0 →
      (∀ a : Fin q, unpinnedMarginal T L r a = 0 → ψ a = 0) →
      ∑ u ∈ sphereFinset T r ℓ, ∑ c : Fin q,
        |∑ a : Fin q, (if unpinnedMarginal T L r a = 0 then (0 : ℝ) else
            ψ a / unpinnedMarginal T L r a) * treeCovVec T L r u c a| ≤
        (Real.exp (-η / 4)) ^ ℓ * Real.sqrt (chiSqNorm (unpinnedMarginal T L r) ψ)
  | 0, V, _, _, T, _, hT, L, _, hL, r, ψ, hψ_sum, hψ_supp => by
    classical
    have hM1 : 1 ≤ M := by
      have h1 : (7 : ℝ) / η ≤ η * (Δ : ℝ) := by
        rw [div_le_iff₀ hη₀]; rw [div_le_iff₀ (sq_pos_of_pos hη₀)] at hΔ_lb; nlinarith
      have : (7 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by rw [lt_div_iff₀ hη₀]; linarith) (h1.trans hM)
      exact_mod_cast (by linarith : (1 : ℝ) ≤ (M : ℝ))
    have hNe := card_properListColorings_nonempty_of_degree_lt T L fun x ↦ by have := hL x; omega
    have hs0 : sphereFinset T r 0 = {r} := by
      ext u; simp only [mem_sphereFinset_iff, Finset.mem_singleton,
        edist_eq_length_of_isPath hT (treePath_isPath hT r u), length_treePath]
      exact ⟨fun h ↦ (hT.connected.dist_eq_zero_iff.mp (Nat.cast_injective (R := ℕ∞) h)).symm,
        fun h ↦ by subst h; simp⟩
    rw [hs0, Finset.sum_singleton, pow_zero, one_mul]
    have heq : ∀ c : Fin q, (∑ a : Fin q, (if unpinnedMarginal T L r a = 0 then (0 : ℝ) else
        ψ a / unpinnedMarginal T L r a) * treeCovVec T L r r c a) = ψ c := fun c ↦ by
      have ht : ∀ a : Fin q, (if unpinnedMarginal T L r a = 0 then (0 : ℝ) else
          ψ a / unpinnedMarginal T L r a) * treeCovVec T L r r c a =
          (if a = c then ψ a else 0) - ψ a * unpinnedMarginal T L r c := fun a ↦ by
        rw [treeCovVec_def, unpinnedJointMarginal_self]
        by_cases ha : unpinnedMarginal T L r a = 0
        · simp [ha, hψ_supp a ha]
        · simp only [ha, ↓reduceIte]; split_ifs <;> [field_simp; (field_simp; ring)]
      rw [Finset.sum_congr rfl fun a _ ↦ ht a, Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp [← Finset.sum_mul, hψ_sum]
    simp_rw [heq]; exact sum_abs_le_sqrt_chiSqNorm (unpinnedMarginal_nonneg T L r)
      (sum_unpinnedMarginal_eq_one hNe r).le hψ_supp
  | n + 1, V, _, _, T, _, hT, L, hΔ, hL, r, ψ, hψ_sum, hψ_supp => by
    classical
    set M0 : ℝ := η * (Δ : ℝ)
    have hM0_ge : 7 / η ≤ M0 := by
      dsimp only [M0]; rw [div_le_iff₀ hη₀]
      rw [div_le_iff₀ (sq_pos_of_pos hη₀)] at hΔ_lb; nlinarith
    have hM0_pos : 0 < M0 := lt_of_lt_of_le (by positivity) hM0_ge
    have hM1 : 1 ≤ M := by
      have : (7 : ℝ) < M := lt_of_lt_of_le (by rw [lt_div_iff₀ hη₀]; linarith) (hM0_ge.trans hM)
      exact_mod_cast (by linarith : (1 : ℝ) ≤ (M : ℝ))
    have hNe := card_properListColorings_nonempty_of_degree_lt T L fun x ↦ by have := hL x; omega
    let pChild : V → Fin q → ℝ := fun y a ↦
      unpinnedMarginal (T.induce (subtreeVerts T r y)) (fun x ↦ L x.1)
        ⟨y, mem_subtreeVerts_self hT r y⟩ a
    have hrec_eq : unpinnedMarginal T L r = treeRecStep (L r) (T.neighborFinset r) pChild :=
      funext fun a ↦ tree_marginal_recursion hT L hNe r a
    have hpChild_le : ∀ w ∈ T.neighborFinset r, ∀ a, pChild w a ≤ 1 / (M0 + 1) := fun w hw a ↦
      (tree_nonroot_marginal_le hT L r hM1 (fun x _ ↦ hL x) hw a).trans
        (one_div_le_one_div_of_le (by linarith) (by linarith))
    have hbranch : ∀ w : {x // x ∈ T.neighborFinset r},
        ∑ u ∈ sphereFinset (T.induce (subtreeVerts T r w.1))
          ⟨w.1, mem_subtreeVerts_self hT r w.1⟩ n, ∑ c : Fin q,
          |∑ a : Fin q, (if unpinnedMarginal T L r a = 0 then (0 : ℝ) else
              ψ a / unpinnedMarginal T L r a) * treeCovVec T L r u.1 c a| ≤
        (Real.exp (-η / 4)) ^ n *
          Real.sqrt (chiSqNorm (pChild w.1) (fun b ↦ pChild w.1 b * ψ b / (1 - pChild w.1 b))) := by
      intro w
      let Tw := T.induce (subtreeVerts T r w.1)
      let Lw : subtreeVerts T r w.1 → Finset (Fin q) := fun x ↦ L x.1
      let w₀ : subtreeVerts T r w.1 := ⟨w.1, mem_subtreeVerts_self hT r w.1⟩
      obtain ⟨hTw, _, hΔw, hLw0, hLw'⟩ :=
        subtree_branch_props hT ((T.mem_neighborFinset r w.1).mp w.2) hΔ (fun x _ ↦ hL x)
      have hTw_ne := properListColorings_induce_nonempty hNe (subtreeVerts T r w.1)
      have hLw : ∀ x : subtreeVerts T r w.1, Tw.degree x + M ≤ (Lw x).card := fun x ↦ by
        by_cases h : x = w₀ <;> [ (subst h; dsimp only [Tw, Lw, w₀] at *; omega); exact hLw' x h ]
      let ψraw : Fin q → ℝ := fun b ↦ pChild w.1 b * ψ b / (1 - pChild w.1 b)
      let ψw : Fin q → ℝ := fun b ↦ ψraw b - pChild w.1 b * ∑ d : Fin q, ψraw d
      have hsum_w : ∑ b : Fin q, pChild w.1 b = 1 := sum_unpinnedMarginal_eq_one hTw_ne w₀
      have hψw_sum : ∑ b : Fin q, ψw b = 0 := by
        simp only [ψw, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_w, one_mul, sub_self]
      have hψw_supp : ∀ b : Fin q, unpinnedMarginal Tw Lw w₀ b = 0 → ψw b = 0 := fun b hb ↦ by
        have hb' : pChild w.1 b = 0 := hb; simp [ψw, ψraw, hb']
      have hstep_eq : ∀ (u : subtreeVerts T r w.1) (c : Fin q),
          |∑ a : Fin q, (if unpinnedMarginal T L r a = 0 then (0 : ℝ) else
              ψ a / unpinnedMarginal T L r a) * treeCovVec T L r u.1 c a| =
          |∑ b : Fin q, (if unpinnedMarginal Tw Lw w₀ b = 0 then (0 : ℝ) else
              ψw b / unpinnedMarginal Tw Lw w₀ b) * treeCovVec Tw Lw w₀ u c b| := fun u c ↦ by
        let φ := treeCovVec Tw Lw w₀ u c
        have hlhs : (∑ a : Fin q, (if unpinnedMarginal T L r a = 0 then (0 : ℝ) else
            ψ a / unpinnedMarginal T L r a) * treeCovVec T L r u.1 c a) =
            -(∑ b : Fin q, ψ b * φ b / (1 - pChild w.1 b)) := by
          have h1 : ∀ a : Fin q, (if unpinnedMarginal T L r a = 0 then (0 : ℝ) else
              ψ a / unpinnedMarginal T L r a) * treeCovVec T L r u.1 c a =
              ψ a * (∑ b : Fin q, unpinnedMarginal T L r b * φ b / (1 - pChild w.1 b)) -
                ψ a * φ a / (1 - pChild w.1 a) := fun a ↦ by
            rw [treeCovVec_root_subtree_eq_treeJacStep hT L hNe r w.2 u.2 c, treeJacStep_eq_sub]
            by_cases ha : unpinnedMarginal T L r a = 0
            · simp [ha, hψ_supp a ha]
            · simp only [ha, ↓reduceIte, φ, pChild, Tw, Lw, w₀]; field_simp
          rw [Finset.sum_congr rfl fun a _ ↦ h1 a, Finset.sum_sub_distrib, ← Finset.sum_mul,
            hψ_sum, zero_mul, zero_sub]
        have hrhs : (∑ b : Fin q, (if unpinnedMarginal Tw Lw w₀ b = 0 then (0 : ℝ) else
            ψw b / unpinnedMarginal Tw Lw w₀ b) * φ b) =
            ∑ b : Fin q, ψ b * φ b / (1 - pChild w.1 b) := by
          have h2 : ∀ b : Fin q, (if unpinnedMarginal Tw Lw w₀ b = 0 then (0 : ℝ) else
              ψw b / unpinnedMarginal Tw Lw w₀ b) * φ b =
              ψ b * φ b / (1 - pChild w.1 b) - (∑ d : Fin q, ψraw d) * φ b := fun b ↦ by
            by_cases hb : unpinnedMarginal Tw Lw w₀ b = 0
            · simp [hb, show φ b = 0 from treeCovVec_eq_zero_of_marginal_eq_zero Tw Lw w₀ u c hb]
            · have hb' : pChild w.1 b ≠ 0 := hb
              simp only [hb, ↓reduceIte, ψw, ψraw]; change (_ / pChild w.1 b) * φ b = _; field_simp
          rw [Finset.sum_congr rfl fun b _ ↦ h2 b, Finset.sum_sub_distrib, ← Finset.mul_sum,
            sum_treeCovVec_eq_zero hTw_ne w₀ u c, mul_zero, sub_zero]
        rw [hlhs, hrhs, abs_neg]
      simp_rw [hstep_eq]
      exact (sum_sphere_sum_abs_cov_le hη₀ hη₁ hΔ_lb hM n hTw Lw hΔw hLw w₀ ψw hψw_sum
        hψw_supp).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (chiSqNorm_center_le
          (sum_unpinnedMarginal_eq_one hTw_ne w₀)
          fun b hb ↦ by have hb' : pChild w.1 b = 0 := hb; simp [ψraw, hb'])) (by positivity))
    rw [sum_sphereFinset_succ hT r n]
    have hsum_le : (∑ w ∈ (T.neighborFinset r).attach,
        Real.sqrt (chiSqNorm (pChild w.1) (fun b ↦ pChild w.1 b * ψ b / (1 - pChild w.1 b)))) ≤
        Real.exp (-η / 4) * Real.sqrt (chiSqNorm (unpinnedMarginal T L r) ψ) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (T.neighborFinset r) (fun _ ↦ (1 : ℝ))
        (fun w ↦ Real.sqrt (chiSqNorm (pChild w) (fun b ↦ pChild w b * ψ b / (1 - pChild w b))))
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      rw [Finset.sum_congr rfl fun w _ ↦
        Real.sq_sqrt (chiSqNorm_nonneg (unpinnedMarginal_nonneg _ _ _) _)] at hcs
      have hadj_bd := chiSqNorm_adjoint_branch_sum_le_sharp (L r) (T.neighborFinset r) hM0_pos
        (fun _ _ ↦ unpinnedMarginal_nonneg _ _ _) hpChild_le (treeRecZ_pos_of_nonempty hT hNe r)
        (hrec_eq ▸ hψ_supp)
      have hfac := treeRec_contraction_factor_le_exp (L r) (T.neighborFinset r) hη₀ hη₁ hM0_ge rfl
        (by exact_mod_cast hΔ r)
        (by have := hL r; rw [SimpleGraph.degree] at this
            linarith [show ((T.neighborFinset r).card : ℝ) + M ≤ (L r).card by exact_mod_cast this])
        (fun _ _ ↦ unpinnedMarginal_nonneg _ _ _) hpChild_le
        (fun w _ ↦ (sum_unpinnedMarginal_eq_one (properListColorings_induce_nonempty hNe _) _).le)
      have hsq_le : (∑ w ∈ T.neighborFinset r,
          Real.sqrt (chiSqNorm (pChild w) (fun b ↦ pChild w b * ψ b / (1 - pChild w b)))) ^ 2 ≤
          Real.exp (-η / 2) * chiSqNorm (unpinnedMarginal T L r) ψ :=
        (hcs.trans (mul_le_mul_of_nonneg_left (hrec_eq ▸ hadj_bd) (Nat.cast_nonneg _))).trans
          ((by ring : _ = ((T.neighborFinset r).card : ℝ) *
            ((1 + 1 / M0) * (1 + 1 / (2 * M0)) /
              (Real.exp 1 * treeRecZ (L r) (T.neighborFinset r) pChild)) *
            chiSqNorm (unpinnedMarginal T L r) ψ).trans_le
            (mul_le_mul_of_nonneg_right hfac (chiSqNorm_nonneg (unpinnedMarginal_nonneg _ _ _) _)))
      have hsqrt := Real.sqrt_le_sqrt hsq_le
      rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _),
        Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_half,
        show -η / 2 / 2 = -η / 4 by ring] at hsqrt
      rwa [Finset.sum_attach (T.neighborFinset r)
        (fun w ↦ Real.sqrt (chiSqNorm (pChild w) (fun b ↦ pChild w b * ψ b / (1 - pChild w b))))]
    exact ((Finset.sum_le_sum fun w _ ↦ hbranch w).trans_eq (Finset.mul_sum _ _ _).symm).trans
      ((mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by rw [pow_succ]; ring))

/-- Total influence decay on an unpinned tree list-coloring instance (`prop:SSM-TID-on-tree`,
TID part). -/
theorem unpinned_tree_tid {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {q Δ : ℕ} {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η < 1) (hΔ_lb : (7 : ℝ) / η ^ 2 ≤ (Δ : ℝ))
    (hq : (q : ℝ) = (1 + η) * (Δ : ℝ))
    (L : V → Finset (Fin q)) (hΔ : ∀ x : V, T.degree x ≤ Δ)
    (hL : ∀ x : V, T.degree x + (q - Δ) ≤ (L x).card)
    (r : V) {a b : Fin q} (ha : a ∈ L r) (hb : b ∈ L r) (ℓ : ℕ) :
    ∑ u ∈ sphereFinset T r ℓ,
      tvDistVec (listColoringMarginal T L {r} (fun _ ↦ a) u)
        (listColoringMarginal T L {r} (fun _ ↦ b) u) ≤
      clmmC_TID q Δ η * (Real.exp (-η / 4)) ^ ℓ := by
  have hΔ_pos : (0 : ℝ) < Δ := lt_of_lt_of_le (by positivity) hΔ_lb
  have hq_ge_Δ : Δ ≤ q := by exact_mod_cast (by nlinarith : (Δ : ℝ) ≤ (q : ℝ))
  have hM_eq : ((q - Δ : ℕ) : ℝ) = η * (Δ : ℝ) := by rw [Nat.cast_sub hq_ge_Δ]; linarith
  have hM1 : 1 ≤ q - Δ := by
    have : (7 : ℝ) < ((q - Δ : ℕ) : ℝ) := by
      rw [hM_eq]; rw [div_le_iff₀ (sq_pos_of_pos hη₀)] at hΔ_lb; nlinarith [sq_nonneg η]
    exact_mod_cast (by linarith : (1 : ℝ) ≤ ((q - Δ : ℕ) : ℝ))
  have hq_pos : (0 : ℝ) < q := by nlinarith
  have hpa_pos : 0 < unpinnedMarginal T L r a :=
    lt_of_lt_of_le (by positivity) (tree_root_marginal_ge_exp_div_q hT hM1 hΔ L hL r ha)
  have hpb_pos : 0 < unpinnedMarginal T L r b :=
    lt_of_lt_of_le (by positivity) (tree_root_marginal_ge_exp_div_q hT hM1 hΔ L hL r hb)
  let ψ : Fin q → ℝ := fun x ↦ (if x = a then 1 else 0) - (if x = b then 1 else 0)
  have hψ_sum : ∑ x : Fin q, ψ x = 0 := by simp [ψ, Finset.sum_sub_distrib]
  have hψ_supp : ∀ x : Fin q, unpinnedMarginal T L r x = 0 → ψ x = 0 := fun x hx ↦ by
    simp [ψ, show x ≠ a from fun h ↦ hpa_pos.ne' (h ▸ hx),
      show x ≠ b from fun h ↦ hpb_pos.ne' (h ▸ hx)]
  have hdiff_eq : ∀ u c, listColoringMarginal T L {r} (fun _ ↦ a) u c -
      listColoringMarginal T L {r} (fun _ ↦ b) u c =
      ∑ x : Fin q, (if unpinnedMarginal T L r x = 0 then (0 : ℝ) else
        ψ x / unpinnedMarginal T L r x) * treeCovVec T L r u c x := fun u c ↦ by
    have ht : ∀ x : Fin q, (if unpinnedMarginal T L r x = 0 then (0 : ℝ) else
        ψ x / unpinnedMarginal T L r x) * treeCovVec T L r u c x =
        (if x = a then treeCovVec T L r u c a / unpinnedMarginal T L r a else 0) -
        (if x = b then treeCovVec T L r u c b / unpinnedMarginal T L r b else 0) := fun x ↦ by
      by_cases hxa : x = a <;> by_cases hxb : x = b <;>
        [ (subst hxa; simp [ψ, hxb]); (subst hxa; simp [ψ, hxb, hpa_pos.ne']; ring);
          (subst hxb; simp [ψ, hxa, hpb_pos.ne']; ring); simp [ψ, hxa, hxb] ]
    rw [Finset.sum_congr rfl fun x _ ↦ ht x, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, treeCovVec_def,
      unpinnedJointMarginal_eq_mul_listColoringMarginal]
    have := hpa_pos.ne'; have := hpb_pos.ne'; field_simp; ring
  have hchi_le : chiSqNorm (unpinnedMarginal T L r) ψ ≤ 2 * (q : ℝ) * Real.exp (1 / η) := by
    have hinv : ∀ x ∈ L r, 1 / unpinnedMarginal T L r x ≤ (q : ℝ) * Real.exp (1 / η) :=
      fun x hx ↦ by
        have hg := tree_root_marginal_ge_exp_div_q hT hM1 hΔ L hL r hx
        rw [hM_eq, show -(Δ : ℝ) / (η * (Δ : ℝ)) = -(1 / η) by field_simp] at hg
        exact (one_div_le_one_div_of_le (by positivity) hg).trans_eq
          (by rw [one_div_div, div_eq_mul_inv, ← Real.exp_neg, neg_neg])
    by_cases hab : a = b
    · subst hab; simp only [ψ, sub_self, chiSqNorm_def, zero_pow two_ne_zero, zero_div, ite_self,
        Finset.sum_const_zero]; positivity
    · have hsum_chi : chiSqNorm (unpinnedMarginal T L r) ψ =
          1 / unpinnedMarginal T L r a + 1 / unpinnedMarginal T L r b := by
        rw [chiSqNorm_def]
        have ht : ∀ x : Fin q, (if unpinnedMarginal T L r x = 0 then (0 : ℝ) else
            (ψ x) ^ 2 / unpinnedMarginal T L r x) =
            (if x = a then 1 / unpinnedMarginal T L r a else 0) +
            (if x = b then 1 / unpinnedMarginal T L r b else 0) := fun x ↦ by
          by_cases hxa : x = a
          · subst hxa; simp [ψ, hab, hpa_pos.ne']
          · by_cases hxb : x = b <;> [ (subst hxb; simp [ψ, hxa, hpb_pos.ne']); simp [ψ, hxa, hxb] ]
        rw [Finset.sum_congr rfl fun x _ ↦ ht x, Finset.sum_add_distrib,
          Finset.sum_ite_eq', Finset.sum_ite_eq']; simp
      linarith [hinv a ha, hinv b hb]
  have hconst_le : (1 / 2 : ℝ) * Real.sqrt (2 * (q : ℝ) * Real.exp (1 / η)) ≤ clmmC_TID q Δ η := by
    change _ ≤ (q : ℝ) ^ 3 / ((η * (Δ : ℝ)) ^ ((3 : ℝ) / 2) * ((q : ℝ) - 1)) * Real.exp (3 / η)
    have hq_gt1 : (1 : ℝ) < (q : ℝ) := by
      nlinarith [show (7 : ℝ) < Δ from lt_of_lt_of_le
        (by rw [lt_div_iff₀ (sq_pos_of_pos hη₀)]; nlinarith) hΔ_lb]
    have hq_sqrt : Real.sqrt (q : ℝ) ≤
        (q : ℝ) ^ 3 / ((η * (Δ : ℝ)) ^ ((3 : ℝ) / 2) * ((q : ℝ) - 1)) := by
      rw [le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (by linarith))]
      have h1 : Real.sqrt (q : ℝ) * (q : ℝ) ^ ((3 : ℝ) / 2) = (q : ℝ) ^ 2 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hq_pos,
          show (1 : ℝ) / 2 + 3 / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul (Real.rpow_le_rpow (by positivity)
        (by nlinarith : η * (Δ : ℝ) ≤ (q : ℝ)) (by norm_num))
        (sub_le_self (q : ℝ) zero_le_one) (by linarith : (0 : ℝ) ≤ (q : ℝ) - 1)
        (by positivity)) (Real.sqrt_nonneg _)).trans_eq (by rw [← mul_assoc, h1]; ring)
    have hsqrt_le : (1 / 2 : ℝ) * Real.sqrt (2 * (q : ℝ) * Real.exp (1 / η)) ≤
        Real.sqrt (q : ℝ) * Real.exp (1 / (2 * η)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), ← Real.exp_half,
        show 1 / η / 2 = 1 / (2 * η) by ring]
      have h2 : (1 / 2 : ℝ) * Real.sqrt 2 ≤ 1 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
      exact (by ring : _ = ((1 / 2 : ℝ) * Real.sqrt 2) * _).trans_le
        ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (one_mul _))
    exact hsqrt_le.trans (mul_le_mul hq_sqrt (Real.exp_le_exp.mpr
      (by rw [div_le_div_iff₀ (by positivity) hη₀]; linarith)) (Real.exp_pos _).le (by positivity))
  have hmain := sum_sphere_sum_abs_cov_le hη₀ hη₁ hΔ_lb hM_eq.ge ℓ hT L hΔ hL r ψ hψ_sum hψ_supp
  simp_rw [tvDistVec_apply, hdiff_eq]; rw [← Finset.mul_sum]
  exact ((mul_le_mul_of_nonneg_left (hmain.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt hchi_le) (by positivity))) (by norm_num)).trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right hconst_le (by positivity))

end SharpContractionAndTID

end Papers.arxiv_2610_25391
