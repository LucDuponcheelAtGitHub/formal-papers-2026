module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahryar Zehtabi, Dong-Jun Han, Seyyedali
   Hosseinalipour, Christopher Brinton, "Sporadic Gradient Tracking over Directed Graphs: A
   Theoretical Perspective on Decentralized Federated Learning", arXiv:2602.00791 (v1),
   https://arxiv.org/abs/2602.00791. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00791.ProcessProps

import Mathlib.Probability.Independence.Integration

/-!
# Sporadic Mixing Expectation and Second-Moment Identities for `Spod-GT`

Exact `ℋ_k`-conditional factorization, pairwise link covariance, and second-moment variance
identities for the sporadic row-stochastic matrix `Â^(k)` and column-stochastic matrix `B̂^(k)`
in `arXiv:2602.00791v1`.

## Main declarations

* `vHat_indepFun_of_meas`, `integral_vHat_mul_of_meas`, `integral_vHat_sub_mul_vHat_sub`:
  independence of `v̂^(k)` from `ℋ_k` and Bernoulli edge-link covariances (`Assumption 4.4`).
* `integral_sporadicColEntry_mul`, `integral_sporadicCol_mul_norm_sq`:
  exact second-moment identity for `B̂^(k) Y` separating expected contraction from link variances.
* `integral_sporadicRow_sub_expected_norm_sq`, `integral_sporadicRow_mul_norm_sq`:
  exact variance decomposition for `(Â^(k) - Â) X` and `Â^(k) X - x̄_{φ̂}`.

## Source correspondence

Supports `appendix.tex` (`Lemmas B.2(iii), B.4, B.5(i)-(ii)`).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2602_00791

noncomputable section

section SporadicMixIdentities

variable {m n : ℕ} {P : DecentralizedLoss m n} {M : MixingGraph m}
  {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} (S : SpodGTProcess P M μ)

lemma vHat_indepFun_of_meas {β : Type*} [MeasurableSpace β] (k : ℕ) {h : Ω → β}
    (hh : Measurable[S.ℋ k] h) :
    (fun ω ↦ S.vHat k ω) ⟂ᵢ[μ] h := by
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_right (S.vHat_indep_ℋ k) hh.comap_le

lemma integral_vHat_mul_of_meas {k : ℕ} {f : (Fin m → Fin m → ℝ) → ℝ} (hf : Measurable f)
    {h : Ω → ℝ} (hh : StronglyMeasurable[S.ℋ k] h) :
    ∫ ω, f (S.vHat k ω) * h ω ∂μ = (∫ ω, f (S.vHat k ω) ∂μ) * ∫ ω, h ω ∂μ := by
  have _ := S.prob
  have hv_m : Measurable (fun ω ↦ S.vHat k ω) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      (vHat_stronglyMeasurable S k i j).measurable
  have hind : (fun ω ↦ f (S.vHat k ω)) ⟂ᵢ[μ] h :=
    (vHat_indepFun_of_meas S k hh.measurable).comp hf measurable_id
  exact hind.integral_fun_mul_eq_mul_integral (hf.comp hv_m).aestronglyMeasurable
    (hh.mono (S.ℋ_le k)).aestronglyMeasurable

lemma integral_vHat_sub_mul_vHat_sub (k : ℕ) (e₁ e₂ : Fin m × Fin m) :
    ∫ ω, (S.vHat k ω e₁.1 e₁.2 - S.pHat e₁.1 e₁.2) *
        (S.vHat k ω e₂.1 e₂.2 - S.pHat e₂.1 e₂.2) ∂μ =
      if e₁ = e₂ then S.pHat e₁.1 e₁.2 * (1 - S.pHat e₁.1 e₁.2) else 0 := by
  have _ := S.prob
  have hint : ∀ e : Fin m × Fin m, Integrable (fun ω ↦ S.vHat k ω e.1 e.2) μ := fun e ↦
    Integrable.of_mem_Icc 0 1 (vHat_stronglyMeasurable S k e.1 e.2).aemeasurable
      (Eventually.of_forall fun ω ↦ process_vHat_bdd S)
  by_cases h : e₁ = e₂
  · subst h
    simp only [ite_true]
    have hexp : ∀ ω, (S.vHat k ω e₁.1 e₁.2 - S.pHat e₁.1 e₁.2) *
        (S.vHat k ω e₁.1 e₁.2 - S.pHat e₁.1 e₁.2) =
        (1 - 2 * S.pHat e₁.1 e₁.2) * S.vHat k ω e₁.1 e₁.2 + S.pHat e₁.1 e₁.2 ^ 2 := fun ω ↦ by
      have hsq : S.vHat k ω e₁.1 e₁.2 * S.vHat k ω e₁.1 e₁.2 = S.vHat k ω e₁.1 e₁.2 := by
        rw [← sq, vHat_sq_eq]
      calc (S.vHat k ω e₁.1 e₁.2 - S.pHat e₁.1 e₁.2) * (S.vHat k ω e₁.1 e₁.2 - S.pHat e₁.1 e₁.2)
          = S.vHat k ω e₁.1 e₁.2 * S.vHat k ω e₁.1 e₁.2 -
              2 * S.pHat e₁.1 e₁.2 * S.vHat k ω e₁.1 e₁.2 + S.pHat e₁.1 e₁.2 ^ 2 := by ring
        _ = (1 - 2 * S.pHat e₁.1 e₁.2) * S.vHat k ω e₁.1 e₁.2 +
              S.pHat e₁.1 e₁.2 ^ 2 := by rw [hsq]; ring
    simp_rw [hexp]
    rw [integral_add ((hint e₁).const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul, S.vHat_mean]
    ring
  · simp only [h, ite_false]
    have hind : (fun ω ↦ S.vHat k ω e₁.1 e₁.2 - S.pHat e₁.1 e₁.2) ⟂ᵢ[μ]
        (fun ω ↦ S.vHat k ω e₂.1 e₂.2 - S.pHat e₂.1 e₂.2) :=
      ((S.vHat_iIndepFun k).indepFun h).comp
        (measurable_id.sub measurable_const) (measurable_id.sub measurable_const)
    have hm₁ : AEStronglyMeasurable (fun ω ↦ S.vHat k ω e₁.1 e₁.2 - S.pHat e₁.1 e₁.2) μ :=
      ((vHat_stronglyMeasurable S k e₁.1 e₁.2).sub stronglyMeasurable_const).aestronglyMeasurable
    have hm₂ : AEStronglyMeasurable (fun ω ↦ S.vHat k ω e₂.1 e₂.2 - S.pHat e₂.1 e₂.2) μ :=
      ((vHat_stronglyMeasurable S k e₂.1 e₂.2).sub stronglyMeasurable_const).aestronglyMeasurable
    rw [hind.integral_fun_mul_eq_mul_integral hm₁ hm₂,
      integral_sub (hint e₁) (integrable_const _), integral_const, probReal_univ, one_smul,
      S.vHat_mean, sub_self, zero_mul]

private lemma sporadicRowEntry_sub (k : ℕ) (ω : Ω) (i j : Fin m) :
    sporadicRowMatrix M (S.vHat k ω) i j - expectedRowMatrix M S.pHat i j =
      if i = j then
        -∑ l ∈ Finset.univ.filter (· ≠ i), M.A i l * (S.vHat k ω i l - S.pHat i l)
      else M.A i j * (S.vHat k ω i j - S.pHat i j) := by
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, sporadicRowMatrix_apply_self, expectedRowMatrix_apply_self, mul_sub,
      Finset.sum_sub_distrib]
    ring
  · simp only [hij, ite_false, sporadicRowMatrix_apply_ne M _ hij,
      expectedRowMatrix_apply_ne M _ hij]
    ring

private lemma sporadicColEntry_sub (k : ℕ) (ω : Ω) (i j : Fin m) :
    sporadicColMatrix M (S.vHat k ω) i j - expectedColMatrix M S.pHat i j =
      if i = j then
        -∑ l ∈ Finset.univ.filter (· ≠ i), M.B l i * (S.vHat k ω l i - S.pHat l i)
      else M.B i j * (S.vHat k ω i j - S.pHat i j) := by
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, sporadicColMatrix_apply_self, expectedColMatrix_apply_self, mul_sub,
      Finset.sum_sub_distrib]
    ring
  · simp only [hij, ite_false, sporadicColMatrix_apply_ne M _ hij,
      expectedColMatrix_apply_ne M _ hij]
    ring

private lemma vHat_sub_abs_le_one (k : ℕ) (ω : Ω) (i j : Fin m) :
    |S.vHat k ω i j - S.pHat i j| ≤ 1 :=
  abs_le.mpr ⟨by linarith [(process_vHat_bdd S (k := k) (ω := ω) (i := i) (j := j)).1,
    S.pHat_le_one i j],
    by linarith [(process_vHat_bdd S (k := k) (ω := ω) (i := i) (j := j)).2, S.pHat_pos i j]⟩

private lemma expectedColMatrix_abs_le_one (i j : Fin m) :
    |expectedColMatrix M S.pHat i j| ≤ 1 := by
  have hsto := expectedColMatrix_mem_colStochastic M (fun a b ↦ (S.pHat_pos a b).le) S.pHat_le_one
  exact abs_le.mpr ⟨by linarith [Matrix.nonneg_of_mem_colStochastic hsto (i := i) (j := j)],
    Matrix.le_one_of_mem_colStochastic hsto⟩

private lemma expectedRowMatrix_abs_le_one (i j : Fin m) :
    |expectedRowMatrix M S.pHat i j| ≤ 1 := by
  have hsto := expectedRowMatrix_mem_rowStochastic M (fun a b ↦ (S.pHat_pos a b).le) S.pHat_le_one
  exact abs_le.mpr ⟨by linarith [Matrix.nonneg_of_mem_rowStochastic hsto (i := i) (j := j)],
    Matrix.le_one_of_mem_rowStochastic hsto⟩

lemma integral_sporadicColEntry_mul (k : ℕ) (i j₁ j₂ : Fin m) :
    ∫ ω, sporadicColMatrix M (S.vHat k ω) i j₁ * sporadicColMatrix M (S.vHat k ω) i j₂ ∂μ =
      expectedColMatrix M S.pHat i j₁ * expectedColMatrix M S.pHat i j₂ +
        if j₁ = j₂ then
          if i = j₁ then ∑ l ∈ Finset.univ.filter (· ≠ j₁),
            M.B l j₁ ^ 2 * S.pHat l j₁ * (1 - S.pHat l j₁)
          else M.B i j₁ ^ 2 * S.pHat i j₁ * (1 - S.pHat i j₁)
        else 0 := by
  have _ := S.prob
  have hint_sub : ∀ j, Integrable (fun ω ↦ sporadicColMatrix M (S.vHat k ω) i j -
      expectedColMatrix M S.pHat i j) μ := fun j ↦
    ((Integrable.of_mem_Icc (-1) 1 (sporadicColMatrix_stronglyMeasurable S k i j).aemeasurable
      (Eventually.of_forall fun ω ↦ abs_le.mp (sporadicColMatrix_abs_le_one S k ω i j))).sub
      (integrable_const _))
  have hint_prod : ∀ e₁ e₂ : Fin m × Fin m, Integrable (fun ω ↦
      (S.vHat k ω e₁.1 e₁.2 - S.pHat e₁.1 e₁.2) *
        (S.vHat k ω e₂.1 e₂.2 - S.pHat e₂.1 e₂.2)) μ := fun e₁ e₂ ↦
    Integrable.of_mem_Icc (-1) 1
      (((vHat_stronglyMeasurable S k e₁.1 e₁.2).sub stronglyMeasurable_const).mul
        ((vHat_stronglyMeasurable S k e₂.1 e₂.2).sub stronglyMeasurable_const)).aemeasurable
      (Eventually.of_forall fun ω ↦ abs_le.mp <| calc
        |(S.vHat k ω e₁.1 e₁.2 - S.pHat e₁.1 e₁.2) *
            (S.vHat k ω e₂.1 e₂.2 - S.pHat e₂.1 e₂.2)|
            = |S.vHat k ω e₁.1 e₁.2 - S.pHat e₁.1 e₁.2| *
              |S.vHat k ω e₂.1 e₂.2 - S.pHat e₂.1 e₂.2| := abs_mul _ _
        _ ≤ 1 * 1 := mul_le_mul (vHat_sub_abs_le_one S k ω e₁.1 e₁.2)
            (vHat_sub_abs_le_one S k ω e₂.1 e₂.2) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1)
  have hint_vHat : ∀ a b, Integrable (fun ω ↦ S.vHat k ω a b - S.pHat a b) μ := fun a b ↦
    (Integrable.of_mem_Icc 0 1 (vHat_stronglyMeasurable S k a b).aemeasurable
      (Eventually.of_forall fun ω ↦ process_vHat_bdd S)).sub (integrable_const _)
  have hmean0 : ∀ j, ∫ ω, sporadicColMatrix M (S.vHat k ω) i j -
      expectedColMatrix M S.pHat i j ∂μ = 0 := fun j ↦ by
    simp_rw [sporadicColEntry_sub]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, integral_neg, neg_eq_zero]
      rw [integral_finsetSum _ fun l _ ↦ (hint_vHat l i).const_mul _]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [integral_const_mul, integral_sub (Integrable.of_mem_Icc 0 1
        (vHat_stronglyMeasurable S k l i).aemeasurable
        (Eventually.of_forall fun ω ↦ process_vHat_bdd S)) (integrable_const _),
        integral_const, probReal_univ, one_smul, S.vHat_mean, sub_self, mul_zero]
    · simp only [hij, ↓reduceIte, integral_const_mul]
      rw [integral_sub (Integrable.of_mem_Icc 0 1
        (vHat_stronglyMeasurable S k i j).aemeasurable
        (Eventually.of_forall fun ω ↦ process_vHat_bdd S)) (integrable_const _),
        integral_const, probReal_univ, one_smul, S.vHat_mean, sub_self, mul_zero]
  have hsplit : ∀ ω, sporadicColMatrix M (S.vHat k ω) i j₁ * sporadicColMatrix M (S.vHat k ω) i j₂ =
      expectedColMatrix M S.pHat i j₁ * expectedColMatrix M S.pHat i j₂ +
        expectedColMatrix M S.pHat i j₁ *
          (sporadicColMatrix M (S.vHat k ω) i j₂ - expectedColMatrix M S.pHat i j₂) +
        expectedColMatrix M S.pHat i j₂ *
          (sporadicColMatrix M (S.vHat k ω) i j₁ - expectedColMatrix M S.pHat i j₁) +
        (sporadicColMatrix M (S.vHat k ω) i j₁ - expectedColMatrix M S.pHat i j₁) *
          (sporadicColMatrix M (S.vHat k ω) i j₂ - expectedColMatrix M S.pHat i j₂) :=
    fun ω ↦ by ring
  have hint_prod_col : Integrable (fun ω ↦
      (sporadicColMatrix M (S.vHat k ω) i j₁ - expectedColMatrix M S.pHat i j₁) *
        (sporadicColMatrix M (S.vHat k ω) i j₂ - expectedColMatrix M S.pHat i j₂)) μ :=
    Integrable.of_mem_Icc (-4) 4
      (((sporadicColMatrix_stronglyMeasurable S k i j₁).sub stronglyMeasurable_const).mul
        ((sporadicColMatrix_stronglyMeasurable S k i j₂).sub stronglyMeasurable_const)).aemeasurable
      (Eventually.of_forall fun ω ↦ by
        have h1 : |sporadicColMatrix M (S.vHat k ω) i j₁ - expectedColMatrix M S.pHat i j₁| ≤
            2 := (abs_sub _ _).trans (by
          linarith [sporadicColMatrix_abs_le_one S k ω i j₁, expectedColMatrix_abs_le_one S i j₁])
        have h2 : |sporadicColMatrix M (S.vHat k ω) i j₂ - expectedColMatrix M S.pHat i j₂| ≤
            2 := (abs_sub _ _).trans (by
          linarith [sporadicColMatrix_abs_le_one S k ω i j₂, expectedColMatrix_abs_le_one S i j₂])
        exact abs_le.mp (calc |(_ - _) * (_ - _)| = |_ - _| * |_ - _| := abs_mul _ _
          _ ≤ 2 * 2 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_two
          _ = 4 := by norm_num))
  have h12 : Integrable (fun ω ↦
      expectedColMatrix M S.pHat i j₁ * expectedColMatrix M S.pHat i j₂ +
        expectedColMatrix M S.pHat i j₁ *
          (sporadicColMatrix M (S.vHat k ω) i j₂ - expectedColMatrix M S.pHat i j₂)) μ :=
    (integrable_const _).add ((hint_sub j₂).const_mul _)
  have h123 : Integrable (fun ω ↦
      expectedColMatrix M S.pHat i j₁ * expectedColMatrix M S.pHat i j₂ +
        expectedColMatrix M S.pHat i j₁ *
          (sporadicColMatrix M (S.vHat k ω) i j₂ - expectedColMatrix M S.pHat i j₂) +
        expectedColMatrix M S.pHat i j₂ *
          (sporadicColMatrix M (S.vHat k ω) i j₁ - expectedColMatrix M S.pHat i j₁)) μ :=
    h12.add ((hint_sub j₁).const_mul _)
  simp_rw [hsplit]
  rw [integral_add h123 hint_prod_col, integral_add h12 ((hint_sub j₁).const_mul _),
    integral_add (integrable_const _) ((hint_sub j₂).const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    hmean0 j₁, hmean0 j₂, mul_zero, mul_zero, add_zero, add_zero]
  congr 1
  have hint_B : ∀ a b c d : Fin m, Integrable (fun ω ↦
      M.B a b * (S.vHat k ω a b - S.pHat a b) *
        (M.B c d * (S.vHat k ω c d - S.pHat c d))) μ := fun a b c d ↦ by
    have hrew : (fun ω ↦ M.B a b * (S.vHat k ω a b - S.pHat a b) *
        (M.B c d * (S.vHat k ω c d - S.pHat c d))) =
        (fun ω ↦ (M.B a b * M.B c d) *
          ((S.vHat k ω a b - S.pHat a b) * (S.vHat k ω c d - S.pHat c d))) := by
      ext ω; ring
    rw [hrew]
    exact (hint_prod (a, b) (c, d)).const_mul _
  have hdiff_cov : ∀ a b c d : Fin m,
      ∫ ω, M.B a b * (S.vHat k ω a b - S.pHat a b) *
        (M.B c d * (S.vHat k ω c d - S.pHat c d)) ∂μ =
        if (a, b) = (c, d) then M.B a b ^ 2 * S.pHat a b * (1 - S.pHat a b) else 0 := by
    intro a b c d
    have hmul : ∀ ω, M.B a b * (S.vHat k ω a b - S.pHat a b) *
        (M.B c d * (S.vHat k ω c d - S.pHat c d)) =
        (M.B a b * M.B c d) *
          ((S.vHat k ω a b - S.pHat a b) * (S.vHat k ω c d - S.pHat c d)) := fun ω ↦ by ring
    simp_rw [hmul, integral_const_mul, integral_vHat_sub_mul_vHat_sub S k (a, b) (c, d)]
    split_ifs with h
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      subst h1 h2; ring
    · rw [mul_zero]
  by_cases hj : j₁ = j₂
  · subst hj
    simp only [ite_true]
    by_cases hij : i = j₁
    · subst hij
      have hrew : ∀ ω, (sporadicColMatrix M (S.vHat k ω) i i - expectedColMatrix M S.pHat i i) *
          (sporadicColMatrix M (S.vHat k ω) i i - expectedColMatrix M S.pHat i i) =
          ∑ l ∈ Finset.univ.filter (· ≠ i), ∑ r ∈ Finset.univ.filter (· ≠ i),
            M.B l i * (S.vHat k ω l i - S.pHat l i) *
              (M.B r i * (S.vHat k ω r i - S.pHat r i)) := fun ω ↦ by
        simp only [sporadicColEntry_sub, ↓reduceIte, neg_mul_neg, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
      simp_rw [hrew]
      rw [integral_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun r _ ↦ hint_B l i r i]
      simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [integral_finsetSum _ fun r _ ↦ hint_B l i r i]
      simp_rw [hdiff_cov, Prod.mk.injEq, and_true]
      have hiff : ∀ r : Fin m, (if l = r then M.B l i ^ 2 * S.pHat l i * (1 - S.pHat l i) else 0) =
          if r = l then M.B l i ^ 2 * S.pHat l i * (1 - S.pHat l i) else 0 := fun r ↦ by
        simp only [eq_comm]
      rw [Finset.sum_congr rfl fun r _ ↦ hiff r, Finset.sum_ite_eq' _ l]
      simp only [hl, ↓reduceIte]
    · have hrew : ∀ ω, (sporadicColMatrix M (S.vHat k ω) i j₁ - expectedColMatrix M S.pHat i j₁) *
          (sporadicColMatrix M (S.vHat k ω) i j₁ - expectedColMatrix M S.pHat i j₁) =
          M.B i j₁ * (S.vHat k ω i j₁ - S.pHat i j₁) *
            (M.B i j₁ * (S.vHat k ω i j₁ - S.pHat i j₁)) := fun ω ↦ by
        simp only [sporadicColEntry_sub, hij, ite_false]
      simp_rw [hrew, hdiff_cov]
      simp [hij]
  · simp only [hj, ite_false]
    by_cases h1 : i = j₁
    · subst h1
      have h2 : i ≠ j₂ := hj
      have hrew : ∀ ω, (sporadicColMatrix M (S.vHat k ω) i i - expectedColMatrix M S.pHat i i) *
          (sporadicColMatrix M (S.vHat k ω) i j₂ - expectedColMatrix M S.pHat i j₂) =
          -∑ l ∈ Finset.univ.filter (· ≠ i),
            M.B l i * (S.vHat k ω l i - S.pHat l i) *
              (M.B i j₂ * (S.vHat k ω i j₂ - S.pHat i j₂)) := fun ω ↦ by
        simp only [sporadicColEntry_sub, ↓reduceIte, h2, neg_mul, Finset.sum_mul]
      simp_rw [hrew, integral_neg, neg_eq_zero]
      rw [integral_finsetSum _ fun l _ ↦ hint_B l i i j₂]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [hdiff_cov]
      simp [hj]
    · by_cases h2 : i = j₂
      · subst h2
        have hrew : ∀ ω, (sporadicColMatrix M (S.vHat k ω) i j₁ - expectedColMatrix M S.pHat i j₁) *
            (sporadicColMatrix M (S.vHat k ω) i i - expectedColMatrix M S.pHat i i) =
            -∑ l ∈ Finset.univ.filter (· ≠ i),
              M.B i j₁ * (S.vHat k ω i j₁ - S.pHat i j₁) *
                (M.B l i * (S.vHat k ω l i - S.pHat l i)) := fun ω ↦ by
          simp only [sporadicColEntry_sub, h1, ↓reduceIte, mul_neg, Finset.mul_sum]
        simp_rw [hrew, integral_neg, neg_eq_zero]
        rw [integral_finsetSum _ fun l _ ↦ hint_B i j₁ l i]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        rw [hdiff_cov]
        simp [hj]
      · have hrew : ∀ ω, (sporadicColMatrix M (S.vHat k ω) i j₁ - expectedColMatrix M S.pHat i j₁) *
            (sporadicColMatrix M (S.vHat k ω) i j₂ - expectedColMatrix M S.pHat i j₂) =
            M.B i j₁ * (S.vHat k ω i j₁ - S.pHat i j₁) *
              (M.B i j₂ * (S.vHat k ω i j₂ - S.pHat i j₂)) := fun ω ↦ by
          simp only [sporadicColEntry_sub, h1, h2, ite_false]
        simp_rw [hrew, hdiff_cov]
        simp [hj]

lemma integral_sporadicCol_mul_norm_sq (k : ℕ) (i : Fin m)
    {y : Ω → Fin m → EuclideanSpace ℝ (Fin n)}
    (hy_mem : ∀ j, MemLp (fun ω ↦ y ω j) 2 μ)
    (hy_meas : ∀ j, StronglyMeasurable[S.ℋ k] (fun ω ↦ y ω j)) :
    ∫ ω, ‖∑ j, sporadicColMatrix M (S.vHat k ω) i j • y ω j‖ ^ 2 ∂μ =
      ∫ ω, ‖∑ j, expectedColMatrix M S.pHat i j • y ω j‖ ^ 2 ∂μ +
        (∑ l ∈ Finset.univ.filter (· ≠ i),
          M.B l i ^ 2 * S.pHat l i * (1 - S.pHat l i)) * ∫ ω, ‖y ω i‖ ^ 2 ∂μ +
        ∑ j ∈ Finset.univ.filter (· ≠ i),
          M.B i j ^ 2 * S.pHat i j * (1 - S.pHat i j) * ∫ ω, ‖y ω j‖ ^ 2 ∂μ := by
  have _ := S.prob
  have hinner_int : ∀ j₁ j₂, Integrable (fun ω ↦ ⟪y ω j₁, y ω j₂⟫) μ := fun j₁ j₂ ↦
    memLp_integrable_inner (hy_mem j₁) (hy_mem j₂)
  have hterm_int : ∀ j₁ j₂, Integrable (fun ω ↦
      (sporadicColMatrix M (S.vHat k ω) i j₁ * sporadicColMatrix M (S.vHat k ω) i j₂) *
        ⟪y ω j₁, y ω j₂⟫) μ := fun j₁ j₂ ↦
    ((hinner_int j₁ j₂).bdd_mul
      ((sporadicColMatrix_stronglyMeasurable S k i j₁).mul
        (sporadicColMatrix_stronglyMeasurable S k i j₂)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        have h1 := sporadicColMatrix_abs_le_one S k ω i j₁
        have h2 := sporadicColMatrix_abs_le_one S k ω i j₂
        simpa only [Real.norm_eq_abs, abs_mul] using
          mul_le_mul h1 h2 (abs_nonneg _) zero_le_one))
  have hexp_lhs : ∀ ω, ‖∑ j, sporadicColMatrix M (S.vHat k ω) i j • y ω j‖ ^ 2 =
      ∑ j₁, ∑ j₂,
        (sporadicColMatrix M (S.vHat k ω) i j₁ * sporadicColMatrix M (S.vHat k ω) i j₂) *
          ⟪y ω j₁, y ω j₂⟫ := fun ω ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  have hexp_rhs : ∀ ω, ‖∑ j, expectedColMatrix M S.pHat i j • y ω j‖ ^ 2 =
      ∑ j₁, ∑ j₂,
        (expectedColMatrix M S.pHat i j₁ * expectedColMatrix M S.pHat i j₂) *
          ⟪y ω j₁, y ω j₂⟫ := fun ω ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  simp_rw [hexp_lhs]
  rw [integral_finsetSum _ fun j₁ _ ↦ integrable_finsetSum _ fun j₂ _ ↦ hterm_int j₁ j₂]
  have hsum_split : ∑ j₁, ∫ ω, ∑ j₂,
      (sporadicColMatrix M (S.vHat k ω) i j₁ * sporadicColMatrix M (S.vHat k ω) i j₂) *
        ⟪y ω j₁, y ω j₂⟫ ∂μ =
      (∫ ω, ∑ j₁, ∑ j₂,
        (expectedColMatrix M S.pHat i j₁ * expectedColMatrix M S.pHat i j₂) *
          ⟪y ω j₁, y ω j₂⟫ ∂μ) +
        (∑ j₁, (if i = j₁ then ∑ l ∈ Finset.univ.filter (· ≠ j₁),
            M.B l j₁ ^ 2 * S.pHat l j₁ * (1 - S.pHat l j₁)
          else M.B i j₁ ^ 2 * S.pHat i j₁ * (1 - S.pHat i j₁)) *
            ∫ ω, ‖y ω j₁‖ ^ 2 ∂μ) := by
    have hdet : ∫ ω, ∑ j₁, ∑ j₂,
        (expectedColMatrix M S.pHat i j₁ * expectedColMatrix M S.pHat i j₂) *
          ⟪y ω j₁, y ω j₂⟫ ∂μ =
        ∑ j₁, ∑ j₂, (expectedColMatrix M S.pHat i j₁ * expectedColMatrix M S.pHat i j₂) *
          ∫ ω, ⟪y ω j₁, y ω j₂⟫ ∂μ := by
      rw [integral_finsetSum _ fun j₁ _ ↦ integrable_finsetSum _ fun j₂ _ ↦
        (hinner_int j₁ j₂).const_mul _]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [integral_finsetSum _ fun j₂ _ ↦ (hinner_int j₁ j₂).const_mul _]
      exact Finset.sum_congr rfl fun j₂ _ ↦ integral_const_mul _ _
    rw [hdet]
    have hdiag_sum : ∑ j₁, (if i = j₁ then ∑ l ∈ Finset.univ.filter (· ≠ j₁),
          M.B l j₁ ^ 2 * S.pHat l j₁ * (1 - S.pHat l j₁)
        else M.B i j₁ ^ 2 * S.pHat i j₁ * (1 - S.pHat i j₁)) * ∫ ω, ‖y ω j₁‖ ^ 2 ∂μ =
        ∑ j₁, ∑ j₂, (if j₁ = j₂ then
          (if i = j₁ then ∑ l ∈ Finset.univ.filter (· ≠ j₁),
            M.B l j₁ ^ 2 * S.pHat l j₁ * (1 - S.pHat l j₁)
          else M.B i j₁ ^ 2 * S.pHat i j₁ * (1 - S.pHat i j₁)) else 0) *
            ∫ ω, ⟪y ω j₁, y ω j₂⟫ ∂μ := by
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      have hite : ∀ j₂ : Fin m, (if j₁ = j₂ then
          (if i = j₁ then ∑ l ∈ Finset.univ.filter (· ≠ j₁),
            M.B l j₁ ^ 2 * S.pHat l j₁ * (1 - S.pHat l j₁)
          else M.B i j₁ ^ 2 * S.pHat i j₁ * (1 - S.pHat i j₁)) else 0) *
            ∫ ω, ⟪y ω j₁, y ω j₂⟫ ∂μ =
          if j₂ = j₁ then (if i = j₁ then ∑ l ∈ Finset.univ.filter (· ≠ j₁),
            M.B l j₁ ^ 2 * S.pHat l j₁ * (1 - S.pHat l j₁)
          else M.B i j₁ ^ 2 * S.pHat i j₁ * (1 - S.pHat i j₁)) * ∫ ω, ‖y ω j₁‖ ^ 2 ∂μ
          else 0 := fun j₂ ↦ by
        by_cases hj : j₂ = j₁
        · subst hj; simp
        · simp [hj, Ne.symm hj]
      simp only [hite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hdiag_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [integral_finsetSum _ fun j₂ _ ↦ hterm_int j₁ j₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    have hf_meas : Measurable fun w : Fin m → Fin m → ℝ ↦
        sporadicColMatrix M w i j₁ * sporadicColMatrix M w i j₂ := by
      have hm1 : Measurable fun w : Fin m → Fin m → ℝ ↦ sporadicColMatrix M w i j₁ := by
        by_cases h1 : i = j₁
        · subst h1; simp_rw [sporadicColMatrix_apply_self]
          exact measurable_const.sub (Finset.measurable_sum _ fun l _ ↦
            measurable_const.mul ((measurable_pi_apply i).comp
              (measurable_pi_apply l : Measurable fun w : Fin m → Fin m → ℝ ↦ w l)))
        · simp_rw [sporadicColMatrix_apply_ne M _ h1]
          exact measurable_const.mul ((measurable_pi_apply j₁).comp
            (measurable_pi_apply i : Measurable fun w : Fin m → Fin m → ℝ ↦ w i))
      have hm2 : Measurable fun w : Fin m → Fin m → ℝ ↦ sporadicColMatrix M w i j₂ := by
        by_cases h2 : i = j₂
        · subst h2; simp_rw [sporadicColMatrix_apply_self]
          exact measurable_const.sub (Finset.measurable_sum _ fun l _ ↦
            measurable_const.mul ((measurable_pi_apply i).comp
              (measurable_pi_apply l : Measurable fun w : Fin m → Fin m → ℝ ↦ w l)))
        · simp_rw [sporadicColMatrix_apply_ne M _ h2]
          exact measurable_const.mul ((measurable_pi_apply j₂).comp
            (measurable_pi_apply i : Measurable fun w : Fin m → Fin m → ℝ ↦ w i))
      exact hm1.mul hm2
    have hinner_meas : StronglyMeasurable[S.ℋ k] fun ω ↦ ⟪y ω j₁, y ω j₂⟫ :=
      (hy_meas j₁).inner (hy_meas j₂)
    rw [integral_vHat_mul_of_meas S hf_meas hinner_meas, integral_sporadicColEntry_mul, add_mul]
  rw [hsum_split]
  simp_rw [← hexp_rhs]
  rw [← Finset.add_sum_erase Finset.univ (fun j₁ ↦ (if i = j₁ then
      ∑ l ∈ Finset.univ.filter (· ≠ j₁), M.B l j₁ ^ 2 * S.pHat l j₁ * (1 - S.pHat l j₁)
    else M.B i j₁ ^ 2 * S.pHat i j₁ * (1 - S.pHat i j₁)) * ∫ ω, ‖y ω j₁‖ ^ 2 ∂μ)
    (Finset.mem_univ i)]
  have herase : Finset.univ.erase i = Finset.univ.filter (· ≠ i) := by
    ext j; simp [Finset.mem_erase, Finset.mem_filter]
  simp only [ite_true, herase, add_assoc]
  congr 2
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [(Finset.mem_filter.mp hj).2.symm, ite_false]

lemma integral_sporadicRow_sub_expected_norm_sq (k : ℕ)
    {z : Ω → Fin m → EuclideanSpace ℝ (Fin n)}
    (hz_mem : ∀ j, MemLp (fun ω ↦ z ω j) 2 μ)
    (hz_meas : ∀ j, StronglyMeasurable[S.ℋ k] (fun ω ↦ z ω j)) :
    ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦
        ∑ j, (sporadicRowMatrix M (S.vHat k ω) i j - expectedRowMatrix M S.pHat i j) • z ω j)
        ∂μ =
      ∑ i, phiHat S i * ∑ j ∈ Finset.univ.filter (· ≠ i),
        M.A i j ^ 2 * S.pHat i j * (1 - S.pHat i j) * ∫ ω, ‖z ω j - z ω i‖ ^ 2 ∂μ := by
  have _ := S.prob
  have hrew : ∀ ω i,
      ∑ j, (sporadicRowMatrix M (S.vHat k ω) i j - expectedRowMatrix M S.pHat i j) • z ω j =
        ∑ j ∈ Finset.univ.filter (· ≠ i),
          (M.A i j * (S.vHat k ω i j - S.pHat i j)) • (z ω j - z ω i) := fun ω i ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have herase : Finset.univ.erase i = Finset.univ.filter (· ≠ i) := by
      ext j; simp [Finset.mem_erase, Finset.mem_filter]
    rw [herase, sporadicRowEntry_sub]
    simp only [ite_true, neg_smul, Finset.sum_smul, smul_sub, Finset.sum_sub_distrib]
    have hoff : ∀ j ∈ Finset.univ.filter (· ≠ i),
        (sporadicRowMatrix M (S.vHat k ω) i j - expectedRowMatrix M S.pHat i j) • z ω j =
          (M.A i j * (S.vHat k ω i j - S.pHat i j)) • z ω j := fun j hj ↦ by
      rw [sporadicRowEntry_sub]
      simp only [(Finset.mem_filter.mp hj).2.symm, ite_false]
    rw [Finset.sum_congr rfl hoff]
    abel
  have hterm_mem : ∀ i j, MemLp (fun ω ↦ (M.A i j * (S.vHat k ω i j - S.pHat i j)) •
      (z ω j - z ω i)) 2 μ := fun i j ↦ memLp_smul_of_bound (abs_nonneg (M.A i j))
    (((vHat_stronglyMeasurable S k i j).sub stronglyMeasurable_const).const_mul
      (M.A i j)).aestronglyMeasurable
    (fun ω ↦ by
      calc |M.A i j * (S.vHat k ω i j - S.pHat i j)|
            = |M.A i j| * |S.vHat k ω i j - S.pHat i j| := abs_mul _ _
        _ ≤ |M.A i j| * 1 :=
            mul_le_mul_of_nonneg_left (vHat_sub_abs_le_one S k ω i j) (abs_nonneg _)
        _ = |M.A i j| := mul_one _)
    ((hz_mem j).sub (hz_mem i))
  have hi_mem : ∀ i, MemLp (fun ω ↦ ∑ j ∈ Finset.univ.filter (· ≠ i),
      (M.A i j * (S.vHat k ω i j - S.pHat i j)) • (z ω j - z ω i)) 2 μ := fun i ↦
    memLp_finsetSum _ fun j _ ↦ hterm_mem i j
  simp_rw [weightedRowNormSq_def, hrew]
  rw [integral_finsetSum _ fun i _ ↦ ((hi_mem i).integrable_norm_pow two_ne_zero).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul]
  congr 1
  have hexp : ∀ ω, ‖∑ j ∈ Finset.univ.filter (· ≠ i),
        (M.A i j * (S.vHat k ω i j - S.pHat i j)) • (z ω j - z ω i)‖ ^ 2 =
      ∑ j₁ ∈ Finset.univ.filter (· ≠ i), ∑ j₂ ∈ Finset.univ.filter (· ≠ i),
        ((M.A i j₁ * M.A i j₂) *
          ((S.vHat k ω i j₁ - S.pHat i j₁) * (S.vHat k ω i j₂ - S.pHat i j₂))) *
          ⟪z ω j₁ - z ω i, z ω j₂ - z ω i⟫ := fun ω ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  have hint_prod : ∀ j₁ j₂, Integrable (fun ω ↦
      ((M.A i j₁ * M.A i j₂) *
        ((S.vHat k ω i j₁ - S.pHat i j₁) * (S.vHat k ω i j₂ - S.pHat i j₂))) *
        ⟪z ω j₁ - z ω i, z ω j₂ - z ω i⟫) μ := fun j₁ j₂ ↦
    (memLp_integrable_inner ((hz_mem j₁).sub (hz_mem i)) ((hz_mem j₂).sub (hz_mem i))).bdd_mul
      (((((vHat_stronglyMeasurable S k i j₁).sub stronglyMeasurable_const).mul
        ((vHat_stronglyMeasurable S k i j₂).sub stronglyMeasurable_const)).const_mul
          (M.A i j₁ * M.A i j₂)).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul (_ - _)]
        calc |M.A i j₁ * M.A i j₂| * (|S.vHat k ω i j₁ - S.pHat i j₁| *
              |S.vHat k ω i j₂ - S.pHat i j₂|) ≤ |M.A i j₁ * M.A i j₂| * (1 * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (vHat_sub_abs_le_one S k ω i j₁)
                (vHat_sub_abs_le_one S k ω i j₂) (abs_nonneg _) zero_le_one) (abs_nonneg _)
          _ = |M.A i j₁ * M.A i j₂| := by ring)
  simp_rw [hexp]
  rw [integral_finsetSum _ fun j₁ _ ↦ integrable_finsetSum _ fun j₂ _ ↦ hint_prod j₁ j₂]
  refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
  rw [integral_finsetSum _ fun j₂ _ ↦ hint_prod j₁ j₂]
  have hsingle : ∀ j₂ ∈ Finset.univ.filter (· ≠ i), ∫ ω,
      ((M.A i j₁ * M.A i j₂) *
        ((S.vHat k ω i j₁ - S.pHat i j₁) * (S.vHat k ω i j₂ - S.pHat i j₂))) *
        ⟪z ω j₁ - z ω i, z ω j₂ - z ω i⟫ ∂μ =
      if j₂ = j₁ then
        M.A i j₁ ^ 2 * S.pHat i j₁ * (1 - S.pHat i j₁) * ∫ ω, ‖z ω j₁ - z ω i‖ ^ 2 ∂μ
      else 0 := fun j₂ _ ↦ by
    have hf_m : Measurable fun w : Fin m → Fin m → ℝ ↦
        (M.A i j₁ * M.A i j₂) * ((w i j₁ - S.pHat i j₁) * (w i j₂ - S.pHat i j₂)) :=
      measurable_const.mul
        ((((measurable_pi_apply j₁).comp
            (measurable_pi_apply i : Measurable fun w : Fin m → Fin m → ℝ ↦ w i)).sub
              measurable_const).mul
          (((measurable_pi_apply j₂).comp
            (measurable_pi_apply i : Measurable fun w : Fin m → Fin m → ℝ ↦ w i)).sub
              measurable_const))
    have hh_m : StronglyMeasurable[S.ℋ k] fun ω ↦ ⟪z ω j₁ - z ω i, z ω j₂ - z ω i⟫ :=
      ((hz_meas j₁).sub (hz_meas i)).inner ((hz_meas j₂).sub (hz_meas i))
    rw [integral_vHat_mul_of_meas S hf_m hh_m, integral_const_mul,
      integral_vHat_sub_mul_vHat_sub S k (i, j₁) (i, j₂)]
    by_cases h12 : j₂ = j₁
    · subst h12
      simp only [ite_true, real_inner_self_eq_norm_sq]
      ring
    · simp only [h12, ite_false, show ¬ (i, j₁) = (i, j₂) by simp [Ne.symm h12], mul_zero,
        zero_mul]
  rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq']
  simp only [hj₁, ↓reduceIte]

lemma integral_sporadicRow_mul_norm_sq (k : ℕ)
    {x : Ω → Fin m → EuclideanSpace ℝ (Fin n)}
    (hx_mem : ∀ j, MemLp (fun ω ↦ x ω j) 2 μ)
    (hx_meas : ∀ j, StronglyMeasurable[S.ℋ k] (fun ω ↦ x ω j)) :
    ∫ ω, weightedRowNormSq (phiHat S)
        (fun i ↦ (∑ j, sporadicRowMatrix M (S.vHat k ω) i j • x ω j) -
          weightedAvg (phiHat S) (x ω)) ∂μ =
      ∫ ω, weightedRowNormSq (phiHat S)
          (fun i ↦ (∑ j, expectedRowMatrix M S.pHat i j • x ω j) -
            weightedAvg (phiHat S) (x ω)) ∂μ +
        ∫ ω, weightedRowNormSq (phiHat S)
          (fun i ↦ ∑ j, (sporadicRowMatrix M (S.vHat k ω) i j -
            expectedRowMatrix M S.pHat i j) • x ω j) ∂μ := by
  have _ := S.prob
  have hxbar_mem : MemLp (fun ω ↦ weightedAvg (phiHat S) (x ω)) 2 μ := by
    simp_rw [weightedAvg_def]
    exact memLp_finsetSum Finset.univ fun j _ ↦ (hx_mem j).const_smul (phiHat S j)
  have hxbar_meas : StronglyMeasurable[S.ℋ k] fun ω ↦ weightedAvg (phiHat S) (x ω) := by
    simp_rw [weightedAvg_def]
    exact Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ (hx_meas j).const_smul (phiHat S j)
  have hexp_mem : ∀ i, MemLp (fun ω ↦ (∑ j, expectedRowMatrix M S.pHat i j • x ω j) -
      weightedAvg (phiHat S) (x ω)) 2 μ := fun i ↦
    (memLp_finsetSum Finset.univ fun j _ ↦
      (hx_mem j).const_smul (expectedRowMatrix M S.pHat i j)).sub hxbar_mem
  have hdiff_mem : ∀ i, MemLp (fun ω ↦ ∑ j, (sporadicRowMatrix M (S.vHat k ω) i j -
      expectedRowMatrix M S.pHat i j) • x ω j) 2 μ := fun i ↦
    memLp_finsetSum Finset.univ fun j _ ↦ memLp_smul_of_bound zero_le_two
      ((sporadicRowMatrix_stronglyMeasurable S k i j).sub
        stronglyMeasurable_const).aestronglyMeasurable
      (fun ω ↦ (abs_sub _ _).trans (by
        linarith [sporadicRowMatrix_abs_le_one S k ω i j, expectedRowMatrix_abs_le_one S i j]))
      (hx_mem j)
  have hsplit : ∀ ω i, (∑ j, sporadicRowMatrix M (S.vHat k ω) i j • x ω j) -
        weightedAvg (phiHat S) (x ω) =
      ((∑ j, expectedRowMatrix M S.pHat i j • x ω j) - weightedAvg (phiHat S) (x ω)) +
        ∑ j, (sporadicRowMatrix M (S.vHat k ω) i j -
          expectedRowMatrix M S.pHat i j) • x ω j := fun ω i ↦ by
    simp_rw [sub_smul, Finset.sum_sub_distrib]; abel
  have hsq : ∀ ω, weightedRowNormSq (phiHat S)
        (fun i ↦ (∑ j, sporadicRowMatrix M (S.vHat k ω) i j • x ω j) -
          weightedAvg (phiHat S) (x ω)) =
      weightedRowNormSq (phiHat S)
          (fun i ↦ (∑ j, expectedRowMatrix M S.pHat i j • x ω j) -
            weightedAvg (phiHat S) (x ω)) +
        weightedRowNormSq (phiHat S)
          (fun i ↦ ∑ j, (sporadicRowMatrix M (S.vHat k ω) i j -
            expectedRowMatrix M S.pHat i j) • x ω j) +
        2 * ∑ i, phiHat S i * ∑ j,
          (sporadicRowMatrix M (S.vHat k ω) i j - expectedRowMatrix M S.pHat i j) *
            ⟪x ω j, (∑ l, expectedRowMatrix M S.pHat i l • x ω l) -
              weightedAvg (phiHat S) (x ω)⟫ := fun ω ↦ by
    simp_rw [weightedRowNormSq_def, hsplit]
    have hpt : ∀ i, phiHat S i * ‖((∑ j, expectedRowMatrix M S.pHat i j • x ω j) -
          weightedAvg (phiHat S) (x ω)) + ∑ j, (sporadicRowMatrix M (S.vHat k ω) i j -
            expectedRowMatrix M S.pHat i j) • x ω j‖ ^ 2 =
        phiHat S i * ‖(∑ j, expectedRowMatrix M S.pHat i j • x ω j) -
          weightedAvg (phiHat S) (x ω)‖ ^ 2 +
          phiHat S i * ‖∑ j, (sporadicRowMatrix M (S.vHat k ω) i j -
            expectedRowMatrix M S.pHat i j) • x ω j‖ ^ 2 +
          2 * (phiHat S i * ∑ j,
            (sporadicRowMatrix M (S.vHat k ω) i j - expectedRowMatrix M S.pHat i j) *
              ⟪x ω j, (∑ l, expectedRowMatrix M S.pHat i l • x ω l) -
                weightedAvg (phiHat S) (x ω)⟫) := fun i ↦ by
      rw [norm_add_sq_real, real_inner_comm, sum_inner]
      simp_rw [real_inner_smul_left]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hint_exp : Integrable (fun ω ↦ weightedRowNormSq (phiHat S)
      (fun i ↦ (∑ j, expectedRowMatrix M S.pHat i j • x ω j) -
        weightedAvg (phiHat S) (x ω))) μ :=
    integrable_finsetSum _ fun i _ ↦
      ((hexp_mem i).integrable_norm_pow two_ne_zero).const_mul _
  have hint_diff : Integrable (fun ω ↦ weightedRowNormSq (phiHat S)
      (fun i ↦ ∑ j, (sporadicRowMatrix M (S.vHat k ω) i j -
        expectedRowMatrix M S.pHat i j) • x ω j)) μ :=
    integrable_finsetSum _ fun i _ ↦
      ((hdiff_mem i).integrable_norm_pow two_ne_zero).const_mul _
  have hcross_term_int : ∀ i j, Integrable (fun ω ↦
      (sporadicRowMatrix M (S.vHat k ω) i j - expectedRowMatrix M S.pHat i j) *
        ⟪x ω j, (∑ l, expectedRowMatrix M S.pHat i l • x ω l) -
          weightedAvg (phiHat S) (x ω)⟫) μ := fun i j ↦
    (memLp_integrable_inner (hx_mem j) (hexp_mem i)).bdd_mul
      ((sporadicRowMatrix_stronglyMeasurable S k i j).sub
        stronglyMeasurable_const).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ show ‖sporadicRowMatrix M (S.vHat k ω) i j -
          expectedRowMatrix M S.pHat i j‖ ≤ 2 from
        (abs_sub _ _).trans (by
          linarith [sporadicRowMatrix_abs_le_one S k ω i j, expectedRowMatrix_abs_le_one S i j]))
  have hint_cross : Integrable (fun ω ↦ 2 * ∑ i, phiHat S i * ∑ j,
      (sporadicRowMatrix M (S.vHat k ω) i j - expectedRowMatrix M S.pHat i j) *
        ⟪x ω j, (∑ l, expectedRowMatrix M S.pHat i l • x ω l) -
          weightedAvg (phiHat S) (x ω)⟫) μ :=
    (integrable_finsetSum _ fun i _ ↦
      (integrable_finsetSum _ fun j _ ↦ hcross_term_int i j).const_mul _).const_mul _
  have hexp_meas : ∀ i, StronglyMeasurable[S.ℋ k] (fun ω ↦
      (∑ l, expectedRowMatrix M S.pHat i l • x ω l) - weightedAvg (phiHat S) (x ω)) := fun i ↦
    (Finset.stronglyMeasurable_fun_sum Finset.univ fun l _ ↦
      (hx_meas l).const_smul (expectedRowMatrix M S.pHat i l)).sub hxbar_meas
  have hcross_zero : ∫ ω, 2 * ∑ i, phiHat S i * ∑ j,
      (sporadicRowMatrix M (S.vHat k ω) i j - expectedRowMatrix M S.pHat i j) *
        ⟪x ω j, (∑ l, expectedRowMatrix M S.pHat i l • x ω l) -
          weightedAvg (phiHat S) (x ω)⟫ ∂μ = 0 := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
      (integrable_finsetSum _ fun j _ ↦ hcross_term_int i j).const_mul _]
    refine mul_eq_zero_of_right 2 (Finset.sum_eq_zero fun i _ ↦ ?_)
    rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hcross_term_int i j]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦ ?_)
    have hf_m : Measurable fun w : Fin m → Fin m → ℝ ↦
        sporadicRowMatrix M w i j - expectedRowMatrix M S.pHat i j := by
      refine Measurable.sub ?_ measurable_const
      by_cases hij : i = j
      · subst hij; simp_rw [sporadicRowMatrix_apply_self]
        exact measurable_const.sub (Finset.measurable_sum _ fun l _ ↦
          measurable_const.mul ((measurable_pi_apply l).comp
            (measurable_pi_apply i : Measurable fun w : Fin m → Fin m → ℝ ↦ w i)))
      · simp_rw [sporadicRowMatrix_apply_ne M _ hij]
        exact measurable_const.mul ((measurable_pi_apply j).comp
          (measurable_pi_apply i : Measurable fun w : Fin m → Fin m → ℝ ↦ w i))
    have hh_m : StronglyMeasurable[S.ℋ k] fun ω ↦
        ⟪x ω j, (∑ l, expectedRowMatrix M S.pHat i l • x ω l) -
          weightedAvg (phiHat S) (x ω)⟫ :=
      (hx_meas j).inner (hexp_meas i)
    rw [integral_vHat_mul_of_meas S hf_m hh_m]
    refine mul_eq_zero_of_left ?_ _
    simp_rw [sporadicRowEntry_sub]
    have hint_vHat_sub : ∀ l, Integrable (fun ω ↦ S.vHat k ω i l - S.pHat i l) μ := fun l ↦
      (Integrable.of_mem_Icc 0 1 (vHat_stronglyMeasurable S k i l).aemeasurable
        (Eventually.of_forall fun ω ↦ process_vHat_bdd S)).sub (integrable_const _)
    have hint_Al : ∀ l, Integrable (fun ω ↦ M.A i l * (S.vHat k ω i l - S.pHat i l)) μ :=
      fun l ↦ (hint_vHat_sub l).const_mul _
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, integral_neg, neg_eq_zero]
      rw [integral_finsetSum _ fun l _ ↦ hint_Al l]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [integral_const_mul, integral_sub (Integrable.of_mem_Icc 0 1
        (vHat_stronglyMeasurable S k i l).aemeasurable
        (Eventually.of_forall fun ω ↦ process_vHat_bdd S)) (integrable_const _),
        integral_const, probReal_univ, one_smul, S.vHat_mean, sub_self, mul_zero]
    · simp only [hij, ↓reduceIte, integral_const_mul]
      rw [integral_sub (Integrable.of_mem_Icc 0 1
        (vHat_stronglyMeasurable S k i j).aemeasurable
        (Eventually.of_forall fun ω ↦ process_vHat_bdd S)) (integrable_const _),
        integral_const, probReal_univ, one_smul, S.vHat_mean, sub_self, mul_zero]
  have hint_exp_diff : Integrable (fun ω ↦
      weightedRowNormSq (phiHat S)
          (fun i ↦ (∑ j, expectedRowMatrix M S.pHat i j • x ω j) -
            weightedAvg (phiHat S) (x ω)) +
        weightedRowNormSq (phiHat S)
          (fun i ↦ ∑ j, (sporadicRowMatrix M (S.vHat k ω) i j -
            expectedRowMatrix M S.pHat i j) • x ω j)) μ :=
    hint_exp.add hint_diff
  simp_rw [hsq]
  rw [integral_add hint_exp_diff hint_cross, integral_add hint_exp hint_diff,
    hcross_zero, add_zero]

end SporadicMixIdentities

end

end Papers.arxiv_2602_00791
