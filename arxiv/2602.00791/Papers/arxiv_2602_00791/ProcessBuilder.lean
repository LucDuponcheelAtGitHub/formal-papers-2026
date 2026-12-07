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
public import Papers.arxiv_2602_00791.ProductSpace

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation

/-!
# Canonical Product-Space Realization of `SpodGTProcess`

Explicit stochastic mini-batch gradient and recursive iterate builder `mkInfinitePiSpodGTProcess` on
`prodMeasure` for `arXiv:2602.00791v1`.

## Main declarations

* `gradNoiseScale`, `gOfX`, `buildXY`, `mkInfinitePiSpodGTProcess`: canonical realization of
  `SpodGTProcess` for arbitrary `(p, pHat, B, D, σ₀, σ₁, η, x₀)` and `(noiseAmp, u)`.
* `mkInfinitePiSpodGTProcess_p`, `mkInfinitePiSpodGTProcess_pHat`,
  `mkInfinitePiSpodGTProcess_v_ae_one`, `mkInfinitePiSpodGTProcess_vHat_ae_one`,
  `mkInfinitePiSpodGTProcess_g_eq`: parameter and coordinate projection helpers.

## Source correspondence

Supports non-vacuity instantiation of `Assumptions 4.1–4.5`, `Proposition 4.9`, `Theorem 4.10`,
and `Corollary 4.11`, as well as concrete `SpodGTProcess` counterexamples
(`README.md#formalization-notes`).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2602_00791

noncomputable section

section InfinitePiProcessBuilder

/-- Deterministic variance scaling factor for synthetic stochastic gradients. -/
@[expose]
def gradNoiseScale {m n : ℕ} (P : DecentralizedLoss m n) (D B : Fin m → ℕ)
    (σ₀ σ₁ noiseAmp : Fin m → ℝ) (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  noiseAmp i * Real.sqrt (((1 - (B i : ℝ) / D i) / B i) *
    (σ₀ i ^ 2 + σ₁ i ^ 2 * ‖globalGrad P x‖ ^ 2))

lemma gradNoiseScale_def {m n : ℕ} (P : DecentralizedLoss m n) (D B : Fin m → ℕ)
    (σ₀ σ₁ noiseAmp : Fin m → ℝ) (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    gradNoiseScale P D B σ₀ σ₁ noiseAmp i x =
      noiseAmp i * Real.sqrt (((1 - (B i : ℝ) / D i) / B i) *
        (σ₀ i ^ 2 + σ₁ i ^ 2 * ‖globalGrad P x‖ ^ 2)) := rfl

/-- Synthetic stochastic mini-batch gradient at `(k, ω, i, x)`. -/
@[expose]
def gOfX {m n : ℕ} (P : DecentralizedLoss m n) (D B : Fin m → ℕ)
    (σ₀ σ₁ noiseAmp : Fin m → ℝ) (u : EuclideanSpace ℝ (Fin n))
    (k : ℕ) (ω : ProdOmega m) (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  P.gradF i x + (radFun k ω i * gradNoiseScale P D B σ₀ σ₁ noiseAmp i x) • u

/-- Mutually recursive `(X^(k), Y^(k))` state pair on `ProdOmega m`. -/
@[expose]
def buildXY {m n : ℕ} (P : DecentralizedLoss m n) (M : MixingGraph m)
    (D B : Fin m → ℕ) (σ₀ σ₁ noiseAmp : Fin m → ℝ) (u : EuclideanSpace ℝ (Fin n))
    (η : ℕ → Fin m → ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin n)) :
    ℕ → ProdOmega m →
      (Fin m → EuclideanSpace ℝ (Fin n)) × (Fin m → EuclideanSpace ℝ (Fin n))
  | 0, ω =>
    (x₀, fun i ↦ vFun 0 ω i • gOfX P D B σ₀ σ₁ noiseAmp u 0 ω i (x₀ i))
  | k + 1, ω =>
    let prev := buildXY P M D B σ₀ σ₁ noiseAmp u η x₀ k ω
    let xNext : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦
      (∑ j, sporadicRowMatrix M (vHatFun k ω) i j • prev.1 j) -
        η k i • ∑ j, sporadicColMatrix M (vHatFun k ω) i j • prev.2 j
    let yNext : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦
      (∑ j, sporadicColMatrix M (vHatFun k ω) i j • prev.2 j) +
        vFun (k + 1) ω i • gOfX P D B σ₀ σ₁ noiseAmp u (k + 1) ω i (xNext i) -
        vFun k ω i • gOfX P D B σ₀ σ₁ noiseAmp u k ω i (prev.1 i)
    (xNext, yNext)

lemma gradNoiseScale_continuous {m n : ℕ} (P : DecentralizedLoss m n) (D B : Fin m → ℕ)
    (σ₀ σ₁ noiseAmp : Fin m → ℝ) (i : Fin m) :
    Continuous (gradNoiseScale P D B σ₀ σ₁ noiseAmp i) := by
  have hgrad : Continuous (globalGrad P) := (global_smooth P).continuous_grad
  unfold gradNoiseScale
  fun_prop

lemma buildXY_meas_and_bound {m n : ℕ} (P : DecentralizedLoss m n) (M : MixingGraph m)
    (D B : Fin m → ℕ) (σ₀ σ₁ noiseAmp : Fin m → ℝ) (u : EuclideanSpace ℝ (Fin n))
    (η : ℕ → Fin m → ℝ) (x₀ : Fin m → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (∀ i, StronglyMeasurable[filtG m k] (fun ω ↦ (buildXY P M D B σ₀ σ₁ noiseAmp u η x₀ k ω).1 i)) ∧
      (∀ i, StronglyMeasurable[filtH m k] (fun ω ↦
        gOfX P D B σ₀ σ₁ noiseAmp u k ω i ((buildXY P M D B σ₀ σ₁ noiseAmp u η x₀ k ω).1 i))) ∧
      (∀ i, StronglyMeasurable[filtH m k] (fun ω ↦
        (buildXY P M D B σ₀ σ₁ noiseAmp u η x₀ k ω).2 i)) ∧
      ∃ C : ℝ, ∀ ω i,
        ‖(buildXY P M D B σ₀ σ₁ noiseAmp u η x₀ k ω).1 i‖ ≤ C ∧
          ‖(buildXY P M D B σ₀ σ₁ noiseAmp u η x₀ k ω).2 i‖ ≤ C ∧
          ‖gOfX P D B σ₀ σ₁ noiseAmp u k ω i
            ((buildXY P M D B σ₀ σ₁ noiseAmp u η x₀ k ω).1 i)‖ ≤ C := by
  have _ : NeZero m := ⟨by have hm := M.hm; omega⟩
  have hg_sm : ∀ (t : ℕ) (i : Fin m) {z : ProdOmega m → EuclideanSpace ℝ (Fin n)},
      StronglyMeasurable[filtG m t] z →
      StronglyMeasurable[filtH m t] (fun ω ↦ gOfX P D B σ₀ σ₁ noiseAmp u t ω i (z ω)) := by
    intro t i z hz
    have hzH : StronglyMeasurable[filtH m t] z :=
      hz.mono ((filtG_le_filtGV m t).trans (filtGV_le_filtH m t))
    have h1 := (P.smooth i).continuous_grad.comp_stronglyMeasurable hzH
    have hu : StronglyMeasurable[filtH m t] (fun _ : ProdOmega m ↦ u) := stronglyMeasurable_const
    have h2 := ((radFun_stronglyMeasurable_filtH t i).mul
      ((gradNoiseScale_continuous P D B σ₀ σ₁ noiseAmp i).comp_stronglyMeasurable hzH)).smul hu
    exact h1.add h2
  have hg_bdd : ∀ (t : ℕ) (i : Fin m) {z : ProdOmega m → EuclideanSpace ℝ (Fin n)} {R : ℝ},
      (∀ ω, ‖z ω‖ ≤ R) → ∃ C : ℝ, ∀ ω, ‖gOfX P D B σ₀ σ₁ noiseAmp u t ω i (z ω)‖ ≤ C := by
    intro t i z R hR
    let a : ℝ := (1 - (B i : ℝ) / D i) / B i
    have hg_nn : 0 ≤ globalLip P := (global_smooth P).nonneg
    have hg0 : 0 ≤ ‖globalGrad P 0‖ + globalLip P * |R| :=
      add_nonneg (norm_nonneg _) (mul_nonneg hg_nn (abs_nonneg _))
    let M0 := ‖P.gradF i 0‖ + P.L i * |R| + |noiseAmp i| *
      Real.sqrt (|a| * (σ₀ i ^ 2 + σ₁ i ^ 2 * (‖globalGrad P 0‖ + globalLip P * |R|) ^ 2)) * ‖u‖
    refine ⟨M0, fun ω ↦ ?_⟩
    have hgf : ‖P.gradF i (z ω)‖ ≤ ‖P.gradF i 0‖ + P.L i * |R| := by
      have hl := (P.smooth i).lipschitz (z ω) 0
      rw [sub_zero] at hl
      calc ‖P.gradF i (z ω)‖ = ‖(P.gradF i (z ω) - P.gradF i 0) + P.gradF i 0‖ := by
            congr 1; abel
        _ ≤ ‖P.gradF i (z ω) - P.gradF i 0‖ + ‖P.gradF i 0‖ := norm_add_le _ _
        _ ≤ P.L i * ‖z ω‖ + ‖P.gradF i 0‖ := add_le_add hl le_rfl
        _ = ‖P.gradF i 0‖ + P.L i * ‖z ω‖ := add_comm _ _
        _ ≤ ‖P.gradF i 0‖ + P.L i * |R| := by
            gcongr
            · exact (P.L_pos i).le
            · exact (hR ω).trans (le_abs_self R)
    have hGG : ‖globalGrad P (z ω)‖ ≤ ‖globalGrad P 0‖ + globalLip P * |R| := by
      have hl := (global_smooth P).lipschitz (z ω) 0
      rw [sub_zero] at hl
      calc ‖globalGrad P (z ω)‖ = ‖(globalGrad P (z ω) - globalGrad P 0) + globalGrad P 0‖ := by
            congr 1; abel
        _ ≤ ‖globalGrad P (z ω) - globalGrad P 0‖ + ‖globalGrad P 0‖ := norm_add_le _ _
        _ ≤ globalLip P * ‖z ω‖ + ‖globalGrad P 0‖ := add_le_add hl le_rfl
        _ = ‖globalGrad P 0‖ + globalLip P * ‖z ω‖ := add_comm _ _
        _ ≤ ‖globalGrad P 0‖ + globalLip P * |R| := by
            gcongr; exact (hR ω).trans (le_abs_self R)
    have hns : |gradNoiseScale P D B σ₀ σ₁ noiseAmp i (z ω)| ≤ |noiseAmp i| *
        Real.sqrt (|a| * (σ₀ i ^ 2 + σ₁ i ^ 2 * (‖globalGrad P 0‖ + globalLip P * |R|) ^ 2)) := by
      rw [gradNoiseScale, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (abs_nonneg _)
      calc a * (σ₀ i ^ 2 + σ₁ i ^ 2 * ‖globalGrad P (z ω)‖ ^ 2)
          ≤ |a| * (σ₀ i ^ 2 + σ₁ i ^ 2 * ‖globalGrad P (z ω)‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (le_abs_self a) (by positivity)
        _ ≤ |a| * (σ₀ i ^ 2 + σ₁ i ^ 2 * (‖globalGrad P 0‖ + globalLip P * |R|) ^ 2) := by
            gcongr
    have hsm : ‖(radFun t ω i * gradNoiseScale P D B σ₀ σ₁ noiseAmp i (z ω)) • u‖ ≤
        |noiseAmp i| *
          Real.sqrt (|a| * (σ₀ i ^ 2 + σ₁ i ^ 2 * (‖globalGrad P 0‖ + globalLip P * |R|) ^ 2)) *
            ‖u‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, radFun_abs, one_mul]
      exact mul_le_mul_of_nonneg_right hns (norm_nonneg _)
    exact (norm_add_le _ _).trans (add_le_add hgf hsm)
  induction k with
  | zero =>
    have hXm : ∀ i, StronglyMeasurable[filtG m 0]
        (fun ω ↦ (buildXY P M D B σ₀ σ₁ noiseAmp u η x₀ 0 ω).1 i) := fun _ ↦
      stronglyMeasurable_const
    have hGm : ∀ i, StronglyMeasurable[filtH m 0] (fun ω ↦
        gOfX P D B σ₀ σ₁ noiseAmp u 0 ω i
          ((buildXY P M D B σ₀ σ₁ noiseAmp u η x₀ 0 ω).1 i)) := fun i ↦
      hg_sm 0 i (hXm i)
    have hYm : ∀ i, StronglyMeasurable[filtH m 0]
        (fun ω ↦ (buildXY P M D B σ₀ σ₁ noiseAmp u η x₀ 0 ω).2 i) := fun i ↦
      ((vFun_stronglyMeasurable_filtGV 0 i).mono (filtGV_le_filtH m 0)).smul (hGm i)
    have hfin : ∀ i : Fin m, ∃ C : ℝ, ∀ ω,
        ‖gOfX P D B σ₀ σ₁ noiseAmp u 0 ω i (x₀ i)‖ ≤ C := fun i ↦
      hg_bdd 0 i (fun _ ↦ le_refl ‖x₀ i‖)
    choose Ci hCi using hfin
    let C := max (Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ fun i ↦ ‖x₀ i‖)
      (Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ fun i ↦ |Ci i|)
    have hX0_le : ∀ i, ‖x₀ i‖ ≤ C := fun i ↦
      (Finset.le_sup' (f := fun j ↦ ‖x₀ j‖) (Finset.mem_univ i)).trans (le_max_left _ _)
    have hCi_le : ∀ i ω, ‖gOfX P D B σ₀ σ₁ noiseAmp u 0 ω i (x₀ i)‖ ≤ C := fun i ω ↦
      (hCi i ω).trans ((le_abs_self _).trans
        ((Finset.le_sup' (f := fun j ↦ |Ci j|) (Finset.mem_univ i)).trans (le_max_right _ _)))
    refine ⟨hXm, hGm, hYm, C, fun ω i ↦ ⟨hX0_le i, ?_, hCi_le i ω⟩⟩
    change ‖vFun 0 ω i • gOfX P D B σ₀ σ₁ noiseAmp u 0 ω i (x₀ i)‖ ≤ C
    rw [norm_smul, Real.norm_of_nonneg (vFun_bdd 0 ω i).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (vFun_bdd 0 ω i).2).trans (hCi_le i ω)
  | succ k ih =>
    rcases ih with ⟨hXm, hGm, hYm, C₀, hC₀⟩
    have hvHat_sm : ∀ i j, StronglyMeasurable[filtG m (k + 1)]
        (fun ω ↦ vHatFun k ω i j) := vHatFun_stronglyMeasurable_filtG_succ k
    have hsRow_sm : ∀ i j, StronglyMeasurable[filtG m (k + 1)]
        (fun ω ↦ sporadicRowMatrix M (vHatFun k ω) i j) := fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp_rw [sporadicRowMatrix_apply_self]
        exact stronglyMeasurable_const.sub (Finset.stronglyMeasurable_fun_sum _ fun l _ ↦
          (hvHat_sm i l).const_mul _)
      · simp_rw [sporadicRowMatrix_apply_ne M _ hij]; exact (hvHat_sm i j).const_mul _
    have hsCol_sm : ∀ i j, StronglyMeasurable[filtG m (k + 1)]
        (fun ω ↦ sporadicColMatrix M (vHatFun k ω) i j) := fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp_rw [sporadicColMatrix_apply_self]
        exact stronglyMeasurable_const.sub (Finset.stronglyMeasurable_fun_sum _ fun l _ ↦
          (hvHat_sm l i).const_mul _)
      · simp_rw [sporadicColMatrix_apply_ne M _ hij]; exact (hvHat_sm i j).const_mul _
    have hX_succ : ∀ i, StronglyMeasurable[filtG m (k + 1)]
        (fun ω ↦ (buildXY P M D B σ₀ σ₁ noiseAmp u η x₀ (k + 1) ω).1 i) := fun i ↦ by
      have hX_prev : ∀ j, StronglyMeasurable[filtG m (k + 1)]
          (fun ω ↦ (buildXY P M D B σ₀ σ₁ noiseAmp u η x₀ k ω).1 j) := fun j ↦
        (hXm j).mono ((filtG_le_filtGV m k).trans ((filtGV_le_filtH m k).trans
          (filtH_le_filtG_succ m k)))
      have hY_prev : ∀ j, StronglyMeasurable[filtG m (k + 1)]
          (fun ω ↦ (buildXY P M D B σ₀ σ₁ noiseAmp u η x₀ k ω).2 j) := fun j ↦
        (hYm j).mono (filtH_le_filtG_succ m k)
      exact (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ (hsRow_sm i j).smul (hX_prev j)).sub
        ((Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
          (hsCol_sm i j).smul (hY_prev j)).const_smul (η k i))
    have hG_succ : ∀ i, StronglyMeasurable[filtH m (k + 1)] (fun ω ↦
        gOfX P D B σ₀ σ₁ noiseAmp u (k + 1) ω i
          ((buildXY P M D B σ₀ σ₁ noiseAmp u η x₀ (k + 1) ω).1 i)) := fun i ↦
      hg_sm (k + 1) i (hX_succ i)
    have hY_succ : ∀ i, StronglyMeasurable[filtH m (k + 1)]
        (fun ω ↦ (buildXY P M D B σ₀ σ₁ noiseAmp u η x₀ (k + 1) ω).2 i) := fun i ↦ by
      have hColH : ∀ j, StronglyMeasurable[filtH m (k + 1)]
          (fun ω ↦ sporadicColMatrix M (vHatFun k ω) i j) := fun j ↦
        (hsCol_sm i j).mono ((filtG_le_filtGV m (k + 1)).trans (filtGV_le_filtH m (k + 1)))
      have hYprevH : ∀ j, StronglyMeasurable[filtH m (k + 1)]
          (fun ω ↦ (buildXY P M D B σ₀ σ₁ noiseAmp u η x₀ k ω).2 j) := fun j ↦
        (hYm j).mono ((filtH_le_filtG_succ m k).trans
          ((filtG_le_filtGV m (k + 1)).trans (filtGV_le_filtH m (k + 1))))
      have hv_succ := (vFun_stronglyMeasurable_filtGV (k + 1) i).mono (filtGV_le_filtH m (k + 1))
      have hv_prev := (vFun_stronglyMeasurable_filtGV k i).mono
        ((filtGV_le_filtH m k).trans ((filtH_le_filtG_succ m k).trans
          ((filtG_le_filtGV m (k + 1)).trans (filtGV_le_filtH m (k + 1)))))
      have hg_prev := (hGm i).mono ((filtH_le_filtG_succ m k).trans
        ((filtG_le_filtGV m (k + 1)).trans (filtGV_le_filtH m (k + 1))))
      exact ((Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
        (hColH j).smul (hYprevH j)).add (hv_succ.smul (hG_succ i))).sub (hv_prev.smul hg_prev)
    have hrow_abs : ∀ ω i j, |sporadicRowMatrix M (vHatFun k ω) i j| ≤ 1 := fun ω i j ↦ by
      have hsto := sporadicRowMatrix_mem_rowStochastic M
        (fun a b ↦ (vHatFun_bdd k ω a b).1) (fun a b ↦ (vHatFun_bdd k ω a b).2)
      exact abs_le.mpr ⟨by linarith [Matrix.nonneg_of_mem_rowStochastic hsto (i := i) (j := j)],
        Matrix.le_one_of_mem_rowStochastic hsto⟩
    have hcol_abs : ∀ ω i j, |sporadicColMatrix M (vHatFun k ω) i j| ≤ 1 := fun ω i j ↦ by
      have hsto := sporadicColMatrix_mem_colStochastic M
        (fun a b ↦ (vHatFun_bdd k ω a b).1) (fun a b ↦ (vHatFun_bdd k ω a b).2)
      exact abs_le.mpr ⟨by linarith [Matrix.nonneg_of_mem_colStochastic hsto (i := i) (j := j)],
        Matrix.le_one_of_mem_colStochastic hsto⟩
    have hX_bdd : ∀ ω i, ‖(buildXY P M D B σ₀ σ₁ noiseAmp u η x₀ (k + 1) ω).1 i‖ ≤
        (m : ℝ) * |C₀| + |η k i| * ((m : ℝ) * |C₀|) := fun ω i ↦ by
      have ha1 : ‖∑ j, sporadicRowMatrix M (vHatFun k ω) i j •
          (buildXY P M D B σ₀ σ₁ noiseAmp u η x₀ k ω).1 j‖ ≤ (m : ℝ) * |C₀| := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ j : Fin m, ‖sporadicRowMatrix M (vHatFun k ω) i j •
              (buildXY P M D B σ₀ σ₁ noiseAmp u η x₀ k ω).1 j‖
            ≤ ∑ _ : Fin m, |C₀| := Finset.sum_le_sum fun j _ ↦ by
                rw [norm_smul, Real.norm_eq_abs]
                exact (mul_le_mul (hrow_abs ω i j) ((hC₀ ω j).1.trans (le_abs_self _))
                  (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
          _ = (m : ℝ) * |C₀| := by simp
      have ha2 : ‖η k i • ∑ j, sporadicColMatrix M (vHatFun k ω) i j •
          (buildXY P M D B σ₀ σ₁ noiseAmp u η x₀ k ω).2 j‖ ≤ |η k i| * ((m : ℝ) * |C₀|) := by
        rw [norm_smul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (abs_nonneg _)
        calc ∑ j : Fin m, ‖sporadicColMatrix M (vHatFun k ω) i j •
              (buildXY P M D B σ₀ σ₁ noiseAmp u η x₀ k ω).2 j‖
            ≤ ∑ _ : Fin m, |C₀| := Finset.sum_le_sum fun j _ ↦ by
                rw [norm_smul, Real.norm_eq_abs]
                exact (mul_le_mul (hcol_abs ω i j) ((hC₀ ω j).2.1.trans (le_abs_self _))
                  (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
          _ = (m : ℝ) * |C₀| := by simp
      exact (norm_sub_le _ _).trans (add_le_add ha1 ha2)
    have hG_fin : ∀ i : Fin m, ∃ C : ℝ, ∀ ω,
        ‖gOfX P D B σ₀ σ₁ noiseAmp u (k + 1) ω i
          ((buildXY P M D B σ₀ σ₁ noiseAmp u η x₀ (k + 1) ω).1 i)‖ ≤ C := fun i ↦ by
      refine hg_bdd (k + 1) i (R := (m : ℝ) * |C₀| +
          (Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ fun j ↦ |η k j|) * ((m : ℝ) * |C₀|))
        fun ω ↦ (hX_bdd ω i).trans ?_
      gcongr
      exact Finset.le_sup' (f := fun j ↦ |η k j|) (Finset.mem_univ i)
    choose Cg hCg using hG_fin
    let CX := (m : ℝ) * |C₀| +
      (Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ fun j ↦ |η k j|) * ((m : ℝ) * |C₀|)
    let CG := Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ fun j ↦ |Cg j|
    let CY := (m : ℝ) * |C₀| + CG + |C₀|
    refine ⟨hX_succ, hG_succ, hY_succ, max CX (max CG CY), fun ω i ↦ ?_⟩
    have hxi : ‖(buildXY P M D B σ₀ σ₁ noiseAmp u η x₀ (k + 1) ω).1 i‖ ≤ CX := by
      refine (hX_bdd ω i).trans ?_
      dsimp [CX]
      gcongr
      exact Finset.le_sup' (f := fun j ↦ |η k j|) (Finset.mem_univ i)
    have hgi : ‖gOfX P D B σ₀ σ₁ noiseAmp u (k + 1) ω i
        ((buildXY P M D B σ₀ σ₁ noiseAmp u η x₀ (k + 1) ω).1 i)‖ ≤ CG :=
      (hCg i ω).trans ((le_abs_self _).trans
        (Finset.le_sup' (f := fun j ↦ |Cg j|) (Finset.mem_univ i)))
    have hyi : ‖(buildXY P M D B σ₀ σ₁ noiseAmp u η x₀ (k + 1) ω).2 i‖ ≤ CY := by
      have ha1 : ‖∑ j, sporadicColMatrix M (vHatFun k ω) i j •
          (buildXY P M D B σ₀ σ₁ noiseAmp u η x₀ k ω).2 j‖ ≤ (m : ℝ) * |C₀| := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ j : Fin m, ‖sporadicColMatrix M (vHatFun k ω) i j •
              (buildXY P M D B σ₀ σ₁ noiseAmp u η x₀ k ω).2 j‖
            ≤ ∑ _ : Fin m, |C₀| := Finset.sum_le_sum fun j _ ↦ by
                rw [norm_smul, Real.norm_eq_abs]
                exact (mul_le_mul (hcol_abs ω i j) ((hC₀ ω j).2.1.trans (le_abs_self _))
                  (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
          _ = (m : ℝ) * |C₀| := by simp
      have ha2 : ‖vFun (k + 1) ω i • gOfX P D B σ₀ σ₁ noiseAmp u (k + 1) ω i
          ((buildXY P M D B σ₀ σ₁ noiseAmp u η x₀ (k + 1) ω).1 i)‖ ≤ CG := by
        rw [norm_smul, Real.norm_of_nonneg (vFun_bdd (k + 1) ω i).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (vFun_bdd (k + 1) ω i).2).trans hgi
      have ha3 : ‖vFun k ω i • gOfX P D B σ₀ σ₁ noiseAmp u k ω i
          ((buildXY P M D B σ₀ σ₁ noiseAmp u η x₀ k ω).1 i)‖ ≤ |C₀| := by
        rw [norm_smul, Real.norm_of_nonneg (vFun_bdd k ω i).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (vFun_bdd k ω i).2).trans
          ((hC₀ ω i).2.2.trans (le_abs_self _))
      exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ha1 ha2)) ha3)
    exact ⟨hxi.trans (le_max_left _ _), hyi.trans ((le_max_right _ _).trans (le_max_right _ _)),
      hgi.trans ((le_max_left _ _).trans (le_max_right _ _))⟩

/-- Canonical `Measure.infinitePi` realization of `SpodGTProcess`. -/
@[expose]
def mkInfinitePiSpodGTProcess {m n : ℕ} (P : DecentralizedLoss m n) (M : MixingGraph m)
    (D B : Fin m → ℕ) (hD : ∀ i, 1 ≤ D i) (hB : ∀ i, 1 ≤ B i) (hBD : ∀ i, B i ≤ D i)
    (σ₀ σ₁ : Fin m → ℝ) (hσ₀ : ∀ i, 0 < σ₀ i) (hσ₁ : ∀ i, 0 < σ₁ i)
    (p : Fin m → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1)
    (pHat : Fin m → Fin m → ℝ) (hpHat0 : ∀ i j, 0 < pHat i j) (hpHat1 : ∀ i j, pHat i j ≤ 1)
    (η : ℕ → Fin m → ℝ) (hη : ∀ k i, 0 ≤ η k i) (x₀ : Fin m → EuclideanSpace ℝ (Fin n))
    (noiseAmp : Fin m → ℝ) (u : EuclideanSpace ℝ (Fin n))
    (hnoise : ∀ i, noiseAmp i ^ 2 * ‖u‖ ^ 2 ≤ 1) :
    SpodGTProcess P M (prodMeasure p hp0 hp1 pHat hpHat0 hpHat1) where
  prob := prodMeasure_isProbabilityMeasure p hp0 hp1 pHat hpHat0 hpHat1
  D := D
  B := B
  D_pos := hD
  B_pos := hB
  B_le_D := hBD
  σ₀ := σ₀
  σ₁ := σ₁
  σ₀_pos := hσ₀
  σ₁_pos := hσ₁
  p := p
  p_pos := hp0
  p_le_one := hp1
  pHat := pHat
  pHat_pos := hpHat0
  pHat_le_one := hpHat1
  η := η
  η_nonneg := hη
  x₀ := x₀
  X k ω i := (buildXY P M D B σ₀ σ₁ noiseAmp u η x₀ k ω).1 i
  g k ω i := gOfX P D B σ₀ σ₁ noiseAmp u k ω i
    ((buildXY P M D B σ₀ σ₁ noiseAmp u η x₀ k ω).1 i)
  Y k ω i := (buildXY P M D B σ₀ σ₁ noiseAmp u η x₀ k ω).2 i
  v := vFun
  vHat := vHatFun
  𝒢 := filtG m
  𝒢V := filtGV m
  ℋ := filtH m
  𝒢_le_𝒢V := filtG_le_filtGV m
  𝒢V_le_ℋ := filtGV_le_filtH m
  ℋ_le_𝒢_succ := filtH_le_filtG_succ m
  ℋ_le := filtH_le m
  X_zero _ _ := rfl
  Y_zero _ _ := rfl
  X_meas k i := (buildXY_meas_and_bound P M D B σ₀ σ₁ noiseAmp u η x₀ k).1 i
  v_meas := vFun_stronglyMeasurable_filtGV
  g_meas k i := (buildXY_meas_and_bound P M D B σ₀ σ₁ noiseAmp u η x₀ k).2.1 i
  Y_meas k i := (buildXY_meas_and_bound P M D B σ₀ σ₁ noiseAmp u η x₀ k).2.2.1 i
  vHat_meas := vHatFun_stronglyMeasurable_filtG_succ
  g_memLp k i := by
    have _ := prodMeasure_isProbabilityMeasure p hp0 hp1 pHat hpHat0 hpHat1
    rcases buildXY_meas_and_bound P M D B σ₀ σ₁ noiseAmp u η x₀ k with ⟨_, hGm, _, C, hC⟩
    exact MemLp.of_bound ((hGm i).mono (filtH_le m k)).aestronglyMeasurable C
      (Eventually.of_forall fun ω ↦ (hC ω i).2.2)
  X_step _ _ _ := rfl
  Y_step _ _ _ := rfl
  v_zero_or_one := vFun_zero_or_one
  v_indep_𝒢 := vFun_indep_filtG p hp0 hp1 pHat hpHat0 hpHat1
  v_mean := integral_vFun p hp0 hp1 pHat hpHat0 hpHat1
  vHat_zero_or_one := vHatFun_zero_or_one
  vHat_indep_ℋ := vHatFun_indep_filtH p hp0 hp1 pHat hpHat0 hpHat1
  vHat_iIndepFun := vHatFun_iIndepFun p hp0 hp1 pHat hpHat0 hpHat1
  vHat_mean := integral_vHatFun p hp0 hp1 pHat hpHat0 hpHat1
  g_unbiased k i := by
    let μ := prodMeasure p hp0 hp1 pHat hpHat0 hpHat1
    have _ := prodMeasure_isProbabilityMeasure p hp0 hp1 pHat hpHat0 hpHat1
    rcases buildXY_meas_and_bound P M D B σ₀ σ₁ noiseAmp u η x₀ k with ⟨hXm, hGm, _, C, hC⟩
    let x := fun ω : ProdOmega m ↦ (buildXY P M D B σ₀ σ₁ noiseAmp u η x₀ k ω).1 i
    have hxG : StronglyMeasurable[filtG m k] x := hXm i
    have hxGV : StronglyMeasurable[filtGV m k] x := hxG.mono (filtG_le_filtGV m k)
    have hgf_sm : StronglyMeasurable[filtGV m k] (fun ω ↦ P.gradF i (x ω)) :=
      (P.smooth i).continuous_grad.comp_stronglyMeasurable hxGV
    have hns_sm : StronglyMeasurable[filtGV m k]
        (fun ω ↦ gradNoiseScale P D B σ₀ σ₁ noiseAmp i (x ω)) :=
      (gradNoiseScale_continuous P D B σ₀ σ₁ noiseAmp i).comp_stronglyMeasurable hxGV
    have hgf_mem : Integrable (fun ω ↦ P.gradF i (x ω)) μ := by
      have hlip : ∀ ω, ‖P.gradF i (x ω)‖ ≤ ‖P.gradF i 0‖ + P.L i * C := fun ω ↦ by
        have hl := (P.smooth i).lipschitz (x ω) 0
        rw [sub_zero] at hl
        calc ‖P.gradF i (x ω)‖ = ‖(P.gradF i (x ω) - P.gradF i 0) + P.gradF i 0‖ := by
              congr 1; abel
          _ ≤ ‖P.gradF i (x ω) - P.gradF i 0‖ + ‖P.gradF i 0‖ := norm_add_le _ _
          _ ≤ P.L i * ‖x ω‖ + ‖P.gradF i 0‖ := add_le_add hl le_rfl
          _ ≤ ‖P.gradF i 0‖ + P.L i * C := by
              linarith [mul_le_mul_of_nonneg_left (hC ω i).1 (P.L_pos i).le]
      exact (integrable_const (‖P.gradF i 0‖ + P.L i * C)).mono'
        (hgf_sm.mono (filtGV_le m k)).aestronglyMeasurable (Eventually.of_forall hlip)
    have hm_rad : Measurable (fun ω : ProdOmega m ↦ radFun k ω i) := by
      have hfun : (fun ω : ProdOmega m ↦ radFun k ω i) =
          (fun b : Bool ↦ if b then (1 : ℝ) else -1) ∘ fun ω ↦ ω (k, 1, i, i) := rfl
      rw [hfun]
      exact Measurable.of_discrete.comp (measurable_pi_apply (k, 1, i, i))
    have hrad_sm : StronglyMeasurable[MeasurableSpace.comap (fun ω : ProdOmega m ↦ radFun k ω i)
        inferInstance] (fun ω ↦ radFun k ω i • u) :=
      (continuous_id.smul continuous_const).comp_stronglyMeasurable
        (Measurable.of_comap_le le_rfl).stronglyMeasurable
    have hrad_int : Integrable (fun ω ↦ radFun k ω i • u) μ := by
      refine (integrable_const ‖u‖).mono' ?_ (Eventually.of_forall fun ω ↦ ?_)
      · exact (hm_rad.stronglyMeasurable.smul
          (stronglyMeasurable_const : StronglyMeasurable fun _ : ProdOmega m ↦ u)
          ).aestronglyMeasurable
      · rw [norm_smul, Real.norm_eq_abs, radFun_abs, one_mul]
    have hprod_int : Integrable
        (fun ω ↦ gradNoiseScale P D B σ₀ σ₁ noiseAmp i (x ω) • (radFun k ω i • u)) μ := by
      have hg_int : Integrable (fun ω ↦ gOfX P D B σ₀ σ₁ noiseAmp u k ω i (x ω)) μ :=
        (MemLp.of_bound ((hGm i).mono (filtH_le m k)).aestronglyMeasurable C
          (Eventually.of_forall fun ω ↦ (hC ω i).2.2) : MemLp _ 2 μ).integrable one_le_two
      have heq : (fun ω ↦ gradNoiseScale P D B σ₀ σ₁ noiseAmp i (x ω) • (radFun k ω i • u)) =
          fun ω ↦ gOfX P D B σ₀ σ₁ noiseAmp u k ω i (x ω) - P.gradF i (x ω) := by
        ext ω; simp [gOfX, mul_smul, smul_comm (radFun k ω i)]
      rw [heq]; exact hg_int.sub hgf_mem
    have hadd : μ[fun ω ↦ gOfX P D B σ₀ σ₁ noiseAmp u k ω i (x ω) | filtGV m k] =ᵐ[μ]
        μ[fun ω ↦ P.gradF i (x ω) | filtGV m k] +
          μ[fun ω ↦ gradNoiseScale P D B σ₀ σ₁ noiseAmp i (x ω) • (radFun k ω i • u) |
            filtGV m k] := by
      have heq : (fun ω ↦ gOfX P D B σ₀ σ₁ noiseAmp u k ω i (x ω)) =
          (fun ω ↦ P.gradF i (x ω)) +
            fun ω ↦ gradNoiseScale P D B σ₀ σ₁ noiseAmp i (x ω) • (radFun k ω i • u) := by
        ext ω; simp [gOfX, mul_smul, smul_comm (radFun k ω i)]
      rw [heq]; exact condExp_add hgf_mem hprod_int (filtGV m k)
    have h1 := condExp_of_stronglyMeasurable (filtGV_le m k) hgf_sm hgf_mem
    have hpull := condExp_smul_of_aestronglyMeasurable_left hns_sm.aestronglyMeasurable
      hprod_int hrad_int
    have hind : μ[fun ω ↦ radFun k ω i • u | filtGV m k] =ᵐ[μ]
        fun _ ↦ ∫ ω, radFun k ω i • u ∂μ :=
      condExp_indep_eq hm_rad.comap_le (filtGV_le m k) hrad_sm
        (radFun_indep_filtGV p hp0 hp1 pHat hpHat0 hpHat1 k i)
    have hzero : ∫ ω, radFun k ω i • u ∂μ = 0 := by
      rw [integral_smul_const, integral_radFun p hp0 hp1 pHat hpHat0 hpHat1 k i, zero_smul]
    filter_upwards [hadd, hpull, hind] with ω ha hp hi
    rw [ha, Pi.add_apply, h1]
    change P.gradF i (x ω) + μ[(fun ω ↦ gradNoiseScale P D B σ₀ σ₁ noiseAmp i (x ω)) •
        (fun ω ↦ radFun k ω i • u) | filtGV m k] ω = P.gradF i (x ω)
    rw [hp]
    change P.gradF i (x ω) + gradNoiseScale P D B σ₀ σ₁ noiseAmp i (x ω) •
      μ[fun ω ↦ radFun k ω i • u | filtGV m k] ω = P.gradF i (x ω)
    rw [hi, hzero, smul_zero, add_zero]
  g_var_le k i := by
    let μ := prodMeasure p hp0 hp1 pHat hpHat0 hpHat1
    have _ := prodMeasure_isProbabilityMeasure p hp0 hp1 pHat hpHat0 hpHat1
    rcases buildXY_meas_and_bound P M D B σ₀ σ₁ noiseAmp u η x₀ k with ⟨hXm, hGm, _, C, hC⟩
    let x := fun ω : ProdOmega m ↦ (buildXY P M D B σ₀ σ₁ noiseAmp u η x₀ k ω).1 i
    have hxGV : StronglyMeasurable[filtGV m k] x := (hXm i).mono (filtG_le_filtGV m k)
    have hcoeff_nn : 0 ≤ (1 - (B i : ℝ) / D i) / B i :=
      div_nonneg (sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr (hD i))).mpr
        (Nat.cast_le.mpr (hBD i)))) (Nat.cast_nonneg _)
    have heq : ∀ ω, ‖gOfX P D B σ₀ σ₁ noiseAmp u k ω i (x ω) - P.gradF i (x ω)‖ ^ 2 =
        (noiseAmp i ^ 2 * ‖u‖ ^ 2) * (((1 - (B i : ℝ) / D i) / B i) *
          (σ₀ i ^ 2 + σ₁ i ^ 2 * ‖globalGrad P (x ω)‖ ^ 2)) := fun ω ↦ by
      rw [gOfX, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow,
        radFun_sq, one_mul, gradNoiseScale, mul_pow, Real.sq_sqrt (mul_nonneg hcoeff_nn
          (by positivity))]
      ring
    have hsm : StronglyMeasurable[filtGV m k]
        (fun ω ↦ ‖gOfX P D B σ₀ σ₁ noiseAmp u k ω i (x ω) - P.gradF i (x ω)‖ ^ 2) := by
      simp_rw [heq]
      exact ((((global_smooth P).continuous_grad.comp_stronglyMeasurable hxGV).norm.pow 2).const_mul
        _ |>.const_add _ |>.const_mul _ |>.const_mul _)
    have hint : Integrable
        (fun ω ↦ ‖gOfX P D B σ₀ σ₁ noiseAmp u k ω i (x ω) - P.gradF i (x ω)‖ ^ 2) μ := by
      have hg_mem : MemLp (fun ω ↦ gOfX P D B σ₀ σ₁ noiseAmp u k ω i (x ω)) 2 μ :=
        MemLp.of_bound ((hGm i).mono (filtH_le m k)).aestronglyMeasurable C
          (Eventually.of_forall fun ω ↦ (hC ω i).2.2)
      have hgf_mem : MemLp (fun ω ↦ P.gradF i (x ω)) 2 μ := by
        have hx_mem : MemLp x 2 μ := MemLp.of_bound
          ((hXm i).mono (filtG_le m k)).aestronglyMeasurable C
          (Eventually.of_forall fun ω ↦ (hC ω i).1)
        exact gradF_comp_memLp i hx_mem
      exact (hg_mem.sub hgf_mem).integrable_norm_pow two_ne_zero
    have hce := condExp_of_stronglyMeasurable (filtGV_le m k) hsm hint
    refine Eventually.of_forall fun ω ↦ ?_
    change μ[fun ω ↦ ‖gOfX P D B σ₀ σ₁ noiseAmp u k ω i (x ω) - P.gradF i (x ω)‖ ^ 2 |
      filtGV m k] ω ≤
      ((1 - (B i : ℝ) / D i) / B i) * (σ₀ i ^ 2 + σ₁ i ^ 2 * ‖globalGrad P (x ω)‖ ^ 2)
    rw [hce]
    dsimp only
    rw [heq ω]
    exact mul_le_of_le_one_left (mul_nonneg hcoeff_nn (by positivity)) (hnoise i)

lemma mkInfinitePiSpodGTProcess_p {m n : ℕ} (P : DecentralizedLoss m n) (M : MixingGraph m)
    (D B : Fin m → ℕ) (hD : ∀ i, 1 ≤ D i) (hB : ∀ i, 1 ≤ B i) (hBD : ∀ i, B i ≤ D i)
    (σ₀ σ₁ : Fin m → ℝ) (hσ₀ : ∀ i, 0 < σ₀ i) (hσ₁ : ∀ i, 0 < σ₁ i)
    (p : Fin m → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1)
    (pHat : Fin m → Fin m → ℝ) (hpHat0 : ∀ i j, 0 < pHat i j) (hpHat1 : ∀ i j, pHat i j ≤ 1)
    (η : ℕ → Fin m → ℝ) (hη : ∀ k i, 0 ≤ η k i) (x₀ : Fin m → EuclideanSpace ℝ (Fin n))
    (noiseAmp : Fin m → ℝ) (u : EuclideanSpace ℝ (Fin n))
    (hnoise : ∀ i, noiseAmp i ^ 2 * ‖u‖ ^ 2 ≤ 1) :
    (mkInfinitePiSpodGTProcess P M D B hD hB hBD σ₀ σ₁ hσ₀ hσ₁ p hp0 hp1 pHat hpHat0 hpHat1
      η hη x₀ noiseAmp u hnoise).p = p := rfl

lemma mkInfinitePiSpodGTProcess_pHat {m n : ℕ} (P : DecentralizedLoss m n) (M : MixingGraph m)
    (D B : Fin m → ℕ) (hD : ∀ i, 1 ≤ D i) (hB : ∀ i, 1 ≤ B i) (hBD : ∀ i, B i ≤ D i)
    (σ₀ σ₁ : Fin m → ℝ) (hσ₀ : ∀ i, 0 < σ₀ i) (hσ₁ : ∀ i, 0 < σ₁ i)
    (p : Fin m → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1)
    (pHat : Fin m → Fin m → ℝ) (hpHat0 : ∀ i j, 0 < pHat i j) (hpHat1 : ∀ i j, pHat i j ≤ 1)
    (η : ℕ → Fin m → ℝ) (hη : ∀ k i, 0 ≤ η k i) (x₀ : Fin m → EuclideanSpace ℝ (Fin n))
    (noiseAmp : Fin m → ℝ) (u : EuclideanSpace ℝ (Fin n))
    (hnoise : ∀ i, noiseAmp i ^ 2 * ‖u‖ ^ 2 ≤ 1) :
    (mkInfinitePiSpodGTProcess P M D B hD hB hBD σ₀ σ₁ hσ₀ hσ₁ p hp0 hp1 pHat hpHat0 hpHat1
      η hη x₀ noiseAmp u hnoise).pHat = pHat := rfl

lemma mkInfinitePiSpodGTProcess_v_ae_one {m n : ℕ} (P : DecentralizedLoss m n) (M : MixingGraph m)
    (D B : Fin m → ℕ) (hD : ∀ i, 1 ≤ D i) (hB : ∀ i, 1 ≤ B i) (hBD : ∀ i, B i ≤ D i)
    (σ₀ σ₁ : Fin m → ℝ) (hσ₀ : ∀ i, 0 < σ₀ i) (hσ₁ : ∀ i, 0 < σ₁ i)
    (p : Fin m → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1)
    (pHat : Fin m → Fin m → ℝ) (hpHat0 : ∀ i j, 0 < pHat i j) (hpHat1 : ∀ i j, pHat i j ≤ 1)
    (η : ℕ → Fin m → ℝ) (hη : ∀ k i, 0 ≤ η k i) (x₀ : Fin m → EuclideanSpace ℝ (Fin n))
    (noiseAmp : Fin m → ℝ) (u : EuclideanSpace ℝ (Fin n))
    (hnoise : ∀ i, noiseAmp i ^ 2 * ‖u‖ ^ 2 ≤ 1) (k : ℕ) {i : Fin m} (hp : p i = 1) :
    ∀ᵐ ω ∂(prodMeasure p hp0 hp1 pHat hpHat0 hpHat1),
      (mkInfinitePiSpodGTProcess P M D B hD hB hBD σ₀ σ₁ hσ₀ hσ₁ p hp0 hp1 pHat hpHat0 hpHat1
        η hη x₀ noiseAmp u hnoise).v k ω i = 1 := by
  rw [show (mkInfinitePiSpodGTProcess P M D B hD hB hBD σ₀ σ₁ hσ₀ hσ₁ p hp0 hp1 pHat hpHat0 hpHat1
    η hη x₀ noiseAmp u hnoise).v = vFun from rfl]
  exact vFun_ae_one p hp0 hp1 pHat hpHat0 hpHat1 k hp

lemma mkInfinitePiSpodGTProcess_vHat_ae_one {m n : ℕ} (P : DecentralizedLoss m n)
    (M : MixingGraph m) (D B : Fin m → ℕ) (hD : ∀ i, 1 ≤ D i) (hB : ∀ i, 1 ≤ B i)
    (hBD : ∀ i, B i ≤ D i) (σ₀ σ₁ : Fin m → ℝ) (hσ₀ : ∀ i, 0 < σ₀ i) (hσ₁ : ∀ i, 0 < σ₁ i)
    (p : Fin m → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1)
    (pHat : Fin m → Fin m → ℝ) (hpHat0 : ∀ i j, 0 < pHat i j) (hpHat1 : ∀ i j, pHat i j ≤ 1)
    (η : ℕ → Fin m → ℝ) (hη : ∀ k i, 0 ≤ η k i) (x₀ : Fin m → EuclideanSpace ℝ (Fin n))
    (noiseAmp : Fin m → ℝ) (u : EuclideanSpace ℝ (Fin n))
    (hnoise : ∀ i, noiseAmp i ^ 2 * ‖u‖ ^ 2 ≤ 1) (k : ℕ) {i j : Fin m} (hp : pHat i j = 1) :
    ∀ᵐ ω ∂(prodMeasure p hp0 hp1 pHat hpHat0 hpHat1),
      (mkInfinitePiSpodGTProcess P M D B hD hB hBD σ₀ σ₁ hσ₀ hσ₁ p hp0 hp1 pHat hpHat0 hpHat1
        η hη x₀ noiseAmp u hnoise).vHat k ω i j = 1 := by
  rw [show (mkInfinitePiSpodGTProcess P M D B hD hB hBD σ₀ σ₁ hσ₀ hσ₁ p hp0 hp1 pHat hpHat0 hpHat1
    η hη x₀ noiseAmp u hnoise).vHat = vHatFun from rfl]
  exact vHatFun_ae_one p hp0 hp1 pHat hpHat0 hpHat1 k hp

lemma mkInfinitePiSpodGTProcess_g_eq {m n : ℕ} (P : DecentralizedLoss m n) (M : MixingGraph m)
    (D B : Fin m → ℕ) (hD : ∀ i, 1 ≤ D i) (hB : ∀ i, 1 ≤ B i) (hBD : ∀ i, B i ≤ D i)
    (σ₀ σ₁ : Fin m → ℝ) (hσ₀ : ∀ i, 0 < σ₀ i) (hσ₁ : ∀ i, 0 < σ₁ i)
    (p : Fin m → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1)
    (pHat : Fin m → Fin m → ℝ) (hpHat0 : ∀ i j, 0 < pHat i j) (hpHat1 : ∀ i j, pHat i j ≤ 1)
    (η : ℕ → Fin m → ℝ) (hη : ∀ k i, 0 ≤ η k i) (x₀ : Fin m → EuclideanSpace ℝ (Fin n))
    (noiseAmp : Fin m → ℝ) (u : EuclideanSpace ℝ (Fin n))
    (hnoise : ∀ i, noiseAmp i ^ 2 * ‖u‖ ^ 2 ≤ 1) (k : ℕ) (ω : ProdOmega m) (i : Fin m) :
    let S := mkInfinitePiSpodGTProcess P M D B hD hB hBD σ₀ σ₁ hσ₀ hσ₁ p hp0 hp1
      pHat hpHat0 hpHat1 η hη x₀ noiseAmp u hnoise
    S.g k ω i = P.gradF i (S.X k ω i) +
      (radFun k ω i * gradNoiseScale P D B σ₀ σ₁ noiseAmp i (S.X k ω i)) • u := rfl

end InfinitePiProcessBuilder

end

end Papers.arxiv_2602_00791
