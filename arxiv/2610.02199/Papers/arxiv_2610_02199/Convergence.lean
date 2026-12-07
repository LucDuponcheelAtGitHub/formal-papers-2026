module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jichao Jiang, Cristian McGee, El Houcine
   Bergou, HanQin Cai, Aritra Dutta, "TACO: Ternary Absolute-max Column-wise One-sparse
   Optimizer for LLM Fine-Tuning", arXiv:2610.02199 (v2), https://arxiv.org/abs/2610.02199.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02199.Selector
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Asymptotics.TVS
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonconvex Convergence of Vanilla TACO

This module formalizes smoothness in the TACO geometry (`TACO:L-smooth_assumption`), the descent
inequality (`eq:desecent`), and nonconvex stationarity convergence (`thm:taco-convergence`) of
`arXiv:2610.02199v2` for the history-free vanilla TACO iteration
`W_{t+1} = W_t - η_t (m/n) S(∇F(W_t))`.

## Main declarations

* `matGrad`: Frobenius gradient `∇F(W)` defined entrywise by
  `(∇F(W))_{ij} = (D_W F)(E_{ij})`, with duality identity `frobInner_matGrad` and
  characterization `matGrad_eq_of_hasFDerivAt`.
* `descent_inequality`: `F(W + D) ≤ F(W) + ⟨∇F(W), D⟩_F + (L/2) ‖D‖_{(1,n→1,m)}^2`.
* `vanillaTacoIteratesWith`, `vanillaTacoIterates`: history-free TACO trajectory.
* `taco_convergence_general`, `vanillaTaco_convergence_general`:
  `min_{0 ≤ t < T} ‖∇F(W_t)‖_{(1,n→1,m)^*} ≤ (Δ_F + (L/2)∑ η_t^2) / ∑ η_t`.
* `taco_convergence_const`, `vanillaTaco_convergence_const`: constant step size
  `η = √(2 Δ_F / (L T))` bound `min_{0 ≤ t < T} ‖∇F(W_t)‖_{(1,n→1,m)^*} ≤ √(2 L Δ_F / T)`,
  including the boundary cases `L = 0` and `Δ_F = 0`.
* `IsTacoEpsStationary`, `taco_convergence_eps_stationary`: `ε`-stationarity predicate
  `‖∇F(W)‖_{(1,n→1,m)^*} ≤ ε` and `O(ε^{-2})` iteration complexity bound.

## Source correspondence

* `taco.tex` lines 337–366.
* `Appendix.tex` lines 31–70.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2610_02199

section MatrixGradient

/-- Frobenius gradient `∇F(W)` of `F : Matrix m n ℝ → ℝ`, defined entrywise via the Fréchet
derivative along the standard matrix basis vectors `Matrix.single i j 1`. -/
noncomputable def matGrad {m n : Type*} (F : Matrix m n ℝ → ℝ) (W : Matrix m n ℝ) :
    Matrix m n ℝ := by
  classical
  exact fun i j ↦ fderiv ℝ F W (Matrix.single i j 1)

/-- Definitional entry formula for `matGrad`. -/
theorem matGrad_def {m n : Type*} [DecidableEq m] [DecidableEq n]
    (F : Matrix m n ℝ → ℝ) (W : Matrix m n ℝ) (i : m) (j : n) :
    matGrad F W i j = fderiv ℝ F W (Matrix.single i j 1) := by
  classical
  dsimp [matGrad]
  congr! 2

private lemma matrix_eq_sum_single {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (D : Matrix m n ℝ) :
    D = ∑ i : m, ∑ j : n, D i j • Matrix.single i j 1 := by
  ext r c
  rw [Matrix.sum_apply]
  trans ∑ i : m, (∑ j : n, D i j • Matrix.single i j (1 : ℝ)) r c
  · symm
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    have hj : ∀ i : m,
        (∑ j : n, D i j * if i = r ∧ j = c then (1 : ℝ) else 0) =
          if i = r then D i c else 0 := by
      intro i
      by_cases hi : i = r
      · subst hi
        simp [Finset.sum_ite_eq']
      · simp [hi]
    simp_rw [hj]
    simp [Finset.sum_ite_eq']
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.sum_apply]

/-- Fundamental Frobenius pairing identity `⟨∇F(W), D⟩_F = (D_W F)(D)`. -/
theorem frobInner_matGrad {m n : Type*} [Fintype m] [Fintype n]
    (F : Matrix m n ℝ → ℝ) (W D : Matrix m n ℝ) :
    frobInner (matGrad F W) D = fderiv ℝ F W D := by
  classical
  calc
    frobInner (matGrad F W) D
        = ∑ i : m, ∑ j : n, D i j * fderiv ℝ F W (Matrix.single i j 1) := by
            rw [frobInner_eq_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [matGrad_def, mul_comm]
    _ = ∑ i : m, ∑ j : n, fderiv ℝ F W (D i j • Matrix.single i j 1) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, smul_eq_mul]
    _ = fderiv ℝ F W (∑ i : m, ∑ j : n, D i j • Matrix.single i j 1) := by
          simp only [map_sum]
    _ = fderiv ℝ F W D := by rw [← matrix_eq_sum_single D]

/-- Characterization of `matGrad` via `HasFDerivAt` and `frobInner`: if `F` has Fréchet
derivative `D ↦ ⟨G, D⟩_F` at `W`, then `matGrad F W = G`. -/
theorem matGrad_eq_of_hasFDerivAt {m n : Type*} [Fintype m] [Fintype n]
    {F : Matrix m n ℝ → ℝ} {f' : (Matrix m n ℝ) →L[ℝ] ℝ} {G W : Matrix m n ℝ}
    (hf : HasFDerivAt F f' W) (hf' : ∀ D : Matrix m n ℝ, f' D = frobInner G D) :
    matGrad F W = G := by
  classical
  ext i j
  rw [matGrad_def, hf.fderiv, hf', frobInner_eq_sum]
  have hsingle : (∑ r : m, ∑ c : n, G r c * Matrix.single i j (1 : ℝ) r c) = G i j := by
    have hinner : ∀ r : m,
        (∑ c : n, G r c * Matrix.single i j (1 : ℝ) r c) = if i = r then G i j else 0 := by
      intro r
      by_cases hr : i = r
      · subst hr
        simp [Matrix.single_apply]
      · simp [hr]
    simp_rw [hinner]
    simp [Finset.sum_ite_eq]
  exact hsingle

end MatrixGradient

section DescentAndConvergence

private lemma lipschitz_nonneg_of_smooth {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n] {F : Matrix m n ℝ → ℝ} {L : ℝ}
    (hsmooth : ∀ W₁ W₂ : Matrix m n ℝ,
      tacoDualNorm (matGrad F W₁ - matGrad F W₂) ≤ L * tacoNorm (W₁ - W₂)) :
    0 ≤ L := by
  let E : Matrix m n ℝ := fun _ _ ↦ 1
  have hE0 : E ≠ 0 := by
    intro h
    have := congrFun (congrFun h (Classical.arbitrary m)) (Classical.arbitrary n)
    simp [E] at this
  have hpos : 0 < tacoNorm E :=
    lt_of_le_of_ne (tacoNorm_nonneg E) (Ne.symm (mt (tacoNorm_eq_zero_iff E).mp hE0))
  have h := hsmooth E 0
  rw [sub_zero] at h
  have hnn : 0 ≤ L * tacoNorm E := (tacoDualNorm_nonneg _).trans h
  exact nonneg_of_mul_nonneg_left hnn hpos

private lemma hasDerivAt_comp_add_smul {m n : Type*}
    {F : Matrix m n ℝ → ℝ} {f' : (Matrix m n ℝ) →L[ℝ] ℝ} {W D : Matrix m n ℝ} {t : ℝ}
    (hF : HasFDerivAt F f' (W + t • D)) :
    HasDerivAt (fun s : ℝ ↦ F (W + s • D)) (f' D) t := by
  open scoped Topology in
  rw [hasDerivAt_iff_hasFDerivAt]
  refine HasFDerivAtFilter.of_isLittleOTVS ?_
  let φ : ℝ → Matrix m n ℝ := fun s ↦ W + s • D
  have hcont : Filter.Tendsto (Prod.map φ φ) (𝓝 t ×ˢ pure t)
      (𝓝 (W + t • D) ×ˢ pure (W + t • D)) := by
    refine Filter.Tendsto.prodMap ?_ (Filter.tendsto_pure_pure φ t)
    exact (continuous_const.add (continuous_id.smul continuous_const)).tendsto t
  have h1 := (HasFDerivAtFilter.isLittleOTVS hF).comp_tendsto hcont
  let L : ℝ →L[ℝ] Matrix m n ℝ := ContinuousLinearMap.toSpanSingleton ℝ D
  have h2 : ((fun p : Matrix m n ℝ × Matrix m n ℝ ↦ p.1 - p.2) ∘ Prod.map φ φ) =O[ℝ;
      𝓝 t ×ˢ pure t] (fun p ↦ p.1 - p.2) :=
    (L.isBigOTVS_fun_comp).congr_left fun p ↦ by
      dsimp [φ, L]
      rw [sub_smul]; abel
  have h12 := h1.trans_isBigOTVS h2
  refine h12.congr (fun p ↦ ?_) (fun _ ↦ rfl)
  dsimp [φ, L]
  have hsub : (W + p.1 • D) - (W + p.2 • D) = (p.1 - p.2) • D := by rw [sub_smul]; abel
  rw [hsub, f'.map_smul, smul_eq_mul]

/-- Smoothness descent inequality: if `F` is differentiable and `∇F` is `L`-Lipschitz in the
`(tacoNorm, tacoDualNorm)` geometry, then for all `W, D`,
`F(W + D) ≤ F(W) + ⟨∇F(W), D⟩_F + (L / 2) * ‖D‖_{(1,n→1,m)}^2`. -/
theorem descent_inequality {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n] {F : Matrix m n ℝ → ℝ} {L : ℝ}
    (hdiff : Differentiable ℝ F)
    (hsmooth : ∀ W₁ W₂ : Matrix m n ℝ,
      tacoDualNorm (matGrad F W₁ - matGrad F W₂) ≤ L * tacoNorm (W₁ - W₂))
    (W D : Matrix m n ℝ) :
    F (W + D) ≤ F W + frobInner (matGrad F W) D + (L / 2) * tacoNorm D ^ 2 := by
  have hL : 0 ≤ L := lipschitz_nonneg_of_smooth hsmooth
  let h : ℝ → ℝ := fun t ↦ F (W + t • D)
  let h' : ℝ → ℝ := fun t ↦ frobInner (matGrad F (W + t • D)) D
  have hderiv : ∀ t : ℝ, HasDerivAt h (h' t) t := by
    intro t
    have hcomp := hasDerivAt_comp_add_smul ((hdiff (W + t • D)).hasFDerivAt)
    exact hcomp.congr_deriv (frobInner_matGrad F (W + t • D) D).symm
  have hcont : Continuous h' := by
    let c : ℝ := L * tacoNorm D ^ 2
    let C : NNReal := ⟨c, mul_nonneg hL (sq_nonneg _)⟩
    have hC : (C : ℝ) = c := rfl
    have hlip : LipschitzWith C h' := by
      refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
      rw [Real.dist_eq]
      calc
        |h' t₁ - h' t₂|
            = |frobInner (matGrad F (W + t₁ • D) - matGrad F (W + t₂ • D)) D| := by
                dsimp [h']; rw [← frobInner_sub_left]
        _ ≤ tacoDualNorm (matGrad F (W + t₁ • D) - matGrad F (W + t₂ • D)) * tacoNorm D :=
                abs_frobInner_le_tacoDualNorm_mul_tacoNorm _ _
        _ ≤ (L * tacoNorm ((W + t₁ • D) - (W + t₂ • D))) * tacoNorm D :=
                mul_le_mul_of_nonneg_right (hsmooth _ _) (tacoNorm_nonneg D)
        _ = (L * tacoNorm ((t₁ - t₂) • D)) * tacoNorm D := by
                have hdiff_mat : (W + t₁ • D) - (W + t₂ • D) = (t₁ - t₂) • D := by
                  rw [sub_smul]; abel
                rw [hdiff_mat]
        _ = (C : ℝ) * dist t₁ t₂ := by
                rw [tacoNorm_smul, Real.dist_eq, hC]
                dsimp [c]
                ring
    exact hlip.continuous
  have hint : IntervalIntegrable h' MeasureTheory.volume 0 1 := hcont.intervalIntegrable 0 1
  have hftc : ∫ t in (0 : ℝ)..1, h' t = h 1 - h 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t) hint
  have hh1 : h 1 = F (W + D) := by simp [h]
  have hh0 : h 0 = F W := by simp [h]
  let g : ℝ → ℝ := fun t ↦ frobInner (matGrad F W) D + (L * tacoNorm D ^ 2) * t
  have hg_mono : ∀ t ∈ Set.uIcc (0 : ℝ) 1, h' t ≤ g t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have ht0 : 0 ≤ t := ht.1
    have hsub : h' t - h' 0 ≤ (L * tacoNorm D ^ 2) * t := by
      calc
        h' t - h' 0
            = frobInner (matGrad F (W + t • D) - matGrad F W) D := by
                dsimp [h']; simp [frobInner_sub_left]
        _ ≤ |frobInner (matGrad F (W + t • D) - matGrad F W) D| := le_abs_self _
        _ ≤ tacoDualNorm (matGrad F (W + t • D) - matGrad F W) * tacoNorm D :=
                abs_frobInner_le_tacoDualNorm_mul_tacoNorm _ _
        _ ≤ (L * tacoNorm ((W + t • D) - W)) * tacoNorm D :=
                mul_le_mul_of_nonneg_right (hsmooth _ _) (tacoNorm_nonneg D)
        _ = (L * tacoNorm (t • D)) * tacoNorm D := by rw [add_sub_cancel_left]
        _ = (L * tacoNorm D ^ 2) * t := by rw [tacoNorm_smul, abs_of_nonneg ht0]; ring
    have hh'0 : h' 0 = frobInner (matGrad F W) D := by simp [h']
    dsimp [g]; linarith
  have hint_g : IntervalIntegrable g MeasureTheory.volume 0 1 :=
    (Continuous.add continuous_const (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hmono := intervalIntegral.integral_mono_on zero_le_one hint hint_g (fun t ht ↦ by
    refine hg_mono t ?_
    rwa [Set.uIcc_of_le zero_le_one])
  have hint_g_val : ∫ t in (0 : ℝ)..1, g t =
      frobInner (matGrad F W) D + (L / 2) * tacoNorm D ^ 2 := by
    let G : ℝ → ℝ := fun t ↦ frobInner (matGrad F W) D * t + (L * tacoNorm D ^ 2) * (t ^ 2 / 2)
    have hGderiv : ∀ t : ℝ, HasDerivAt G (g t) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ ↦ frobInner (matGrad F W) D * s)
          (frobInner (matGrad F W) D) t := by
        simpa using (hasDerivAt_id t).const_mul (frobInner (matGrad F W) D)
      have h2 : HasDerivAt (fun s : ℝ ↦ (L * tacoNorm D ^ 2) * (s ^ 2 / 2))
          ((L * tacoNorm D ^ 2) * t) t := by
        have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
          simpa using (hasDerivAt_pow 2 t).div_const (2 : ℝ)
        exact hsq.const_mul (L * tacoNorm D ^ 2)
      exact h1.add h2
    have hftcG := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hGderiv t) hint_g
    rw [hftcG]
    dsimp [G]
    ring
  linarith [hftc, hh1, hh0, hmono, hint_g_val]

/-- History-free vanilla TACO iteration `W_{t+1} = W_t - η_t (m/n) S(∇F(W_t))` parameterized
by a deterministic column argmax tie-breaking rule `pick`. -/
noncomputable def vanillaTacoIteratesWith {m n : Type*} [Fintype m] [Fintype n]
    (pick : (m → ℝ) → m) (F : Matrix m n ℝ → ℝ) (η : ℕ → ℝ) (W₀ : Matrix m n ℝ) :
    ℕ → Matrix m n ℝ
  | 0 => W₀
  | t + 1 =>
    let Wt := vanillaTacoIteratesWith pick F η W₀ t
    Wt - η t • tacoDirectionWith pick (matGrad F Wt)

/-- Canonical history-free vanilla TACO iteration under minimal-row-index tie-breaking. -/
noncomputable def vanillaTacoIterates {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] [LinearOrder m] (F : Matrix m n ℝ → ℝ) (η : ℕ → ℝ) (W₀ : Matrix m n ℝ) :
    ℕ → Matrix m n ℝ :=
  vanillaTacoIteratesWith rowIndexPick F η W₀

@[simp]
theorem vanillaTacoIteratesWith_zero {m n : Type*} [Fintype m] [Fintype n]
    (pick : (m → ℝ) → m) (F : Matrix m n ℝ → ℝ) (η : ℕ → ℝ) (W₀ : Matrix m n ℝ) :
    vanillaTacoIteratesWith pick F η W₀ 0 = W₀ :=
  rfl

@[simp]
theorem vanillaTacoIteratesWith_succ {m n : Type*} [Fintype m] [Fintype n]
    (pick : (m → ℝ) → m) (F : Matrix m n ℝ → ℝ) (η : ℕ → ℝ) (W₀ : Matrix m n ℝ) (t : ℕ) :
    vanillaTacoIteratesWith pick F η W₀ (t + 1) =
      vanillaTacoIteratesWith pick F η W₀ t -
        η t • tacoDirectionWith pick (matGrad F (vanillaTacoIteratesWith pick F η W₀ t)) :=
  rfl

theorem vanillaTacoIterates_def {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] [LinearOrder m] (F : Matrix m n ℝ → ℝ) (η : ℕ → ℝ) (W₀ : Matrix m n ℝ) :
    vanillaTacoIterates F η W₀ = vanillaTacoIteratesWith rowIndexPick F η W₀ :=
  rfl

/-- Objective gap `Δ_F := F(W₀) - inf_W F(W)`. -/
noncomputable def objGap {m n : Type*} (F : Matrix m n ℝ → ℝ) (W₀ : Matrix m n ℝ) : ℝ :=
  F W₀ - sInf (Set.range F)

theorem objGap_def {m n : Type*} (F : Matrix m n ℝ → ℝ) (W₀ : Matrix m n ℝ) :
    objGap F W₀ = F W₀ - sInf (Set.range F) :=
  rfl

/-- `objGap F W₀` is nonnegative whenever `F` is bounded below. -/
theorem objGap_nonneg {m n : Type*} {F : Matrix m n ℝ → ℝ}
    (hbdd : BddBelow (Set.range F)) (W₀ : Matrix m n ℝ) :
    0 ≤ objGap F W₀ := by
  have hle : sInf (Set.range F) ≤ F W₀ := csInf_le hbdd ⟨W₀, rfl⟩
  dsimp [objGap]; linarith

/-- Nonconvex stationarity bound for history-free TACO with arbitrary positive step sizes:
for any valid column argmax rule `pick`, `η_t > 0`, and horizon `0 < T`,
`min_{0 ≤ t < T} ‖∇F(W_t)‖_{(1,n→1,m)^*} ≤ (Δ_F + (L / 2) ∑_{t < T} η_t^2) / ∑_{t < T} η_t`. -/
theorem taco_convergence_general {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n] {pick : (m → ℝ) → m} (hpick : IsArgmaxAbs pick)
    {F : Matrix m n ℝ → ℝ} {L : ℝ}
    (hdiff : Differentiable ℝ F)
    (hbdd : BddBelow (Set.range F))
    (hsmooth : ∀ W₁ W₂ : Matrix m n ℝ,
      tacoDualNorm (matGrad F W₁ - matGrad F W₂) ≤ L * tacoNorm (W₁ - W₂))
    (W₀ : Matrix m n ℝ) {T : ℕ} (hT : 0 < T) (η : ℕ → ℝ) (hη : ∀ t < T, 0 < η t) :
    let W := vanillaTacoIteratesWith pick F η W₀
    Finset.inf' (Finset.range T) (Finset.nonempty_range_iff.mpr hT.ne')
        (fun t ↦ tacoDualNorm (matGrad F (W t))) ≤
      (objGap F W₀ + (L / 2) * ∑ t ∈ Finset.range T, η t ^ 2) / ∑ t ∈ Finset.range T, η t := by
  intro W
  have hL : 0 ≤ L := lipschitz_nonneg_of_smooth hsmooth
  have hstep : ∀ t < T,
      F (W (t + 1)) - F (W t) ≤
        -(η t * tacoDualNorm (matGrad F (W t))) + (L / 2) * η t ^ 2 := by
    intro t ht
    let D := tacoDirectionWith pick (matGrad F (W t))
    have hdesc := descent_inequality hdiff hsmooth (W t) (-(η t • D))
    have hW1 : W (t + 1) = W t + (-(η t • D)) := by
      dsimp only [W, D]
      rw [vanillaTacoIteratesWith_succ, sub_eq_add_neg]
    have hinner : frobInner (matGrad F (W t)) (-(η t • D)) =
        -(η t * tacoDualNorm (matGrad F (W t))) := by
      rw [frobInner_neg_right, frobInner_smul_right, frobInner_tacoDirectionWith hpick]
    have hnorm : tacoNorm (-(η t • D)) ^ 2 ≤ η t ^ 2 := by
      rw [← neg_one_smul ℝ (η t • D), tacoNorm_smul, abs_neg, abs_one, one_mul,
        tacoNorm_smul, abs_of_pos (hη t ht), mul_pow]
      have hD1 : tacoNorm D ^ 2 ≤ 1 := by
        have hD := tacoNorm_tacoDirectionWith_le pick (matGrad F (W t))
        nlinarith [tacoNorm_nonneg D]
      simpa using mul_le_mul_of_nonneg_left hD1 (sq_nonneg (η t))
    have hl2 : (L / 2) * tacoNorm (-(η t • D)) ^ 2 ≤ (L / 2) * η t ^ 2 :=
      mul_le_mul_of_nonneg_left hnorm (by linarith)
    rw [← hW1] at hdesc
    linarith [hdesc, hinner, hl2]
  have htele : F (W T) - F (W 0) ≤
      -(∑ t ∈ Finset.range T, η t * tacoDualNorm (matGrad F (W t))) +
        (L / 2) * ∑ t ∈ Finset.range T, η t ^ 2 := by
    calc
      F (W T) - F (W 0)
          = ∑ t ∈ Finset.range T, (F (W (t + 1)) - F (W t)) :=
              (Finset.sum_range_sub (fun t ↦ F (W t)) T).symm
      _ ≤ ∑ t ∈ Finset.range T,
            (-(η t * tacoDualNorm (matGrad F (W t))) + (L / 2) * η t ^ 2) :=
            Finset.sum_le_sum fun t ht ↦ hstep t (Finset.mem_range.mp ht)
      _ = -(∑ t ∈ Finset.range T, η t * tacoDualNorm (matGrad F (W t))) +
            (L / 2) * ∑ t ∈ Finset.range T, η t ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  have hWT_bdd : sInf (Set.range F) ≤ F (W T) := csInf_le hbdd ⟨W T, rfl⟩
  have hW0 : W 0 = W₀ := rfl
  have hsum_pos : 0 < ∑ t ∈ Finset.range T, η t :=
    Finset.sum_pos (fun t ht ↦ hη t (Finset.mem_range.mp ht))
      (Finset.nonempty_range_iff.mpr hT.ne')
  let mgrad := Finset.inf' (Finset.range T) (Finset.nonempty_range_iff.mpr hT.ne')
    (fun t ↦ tacoDualNorm (matGrad F (W t)))
  have hmin_le : mgrad * ∑ t ∈ Finset.range T, η t ≤
      ∑ t ∈ Finset.range T, η t * tacoDualNorm (matGrad F (W t)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Finset.inf'_le (fun s ↦ tacoDualNorm (matGrad F (W s))) ht)
      (hη t (Finset.mem_range.mp ht)).le
  rw [le_div_iff₀ hsum_pos]
  dsimp only [objGap, mgrad] at hmin_le ⊢
  rw [hW0] at htele
  linarith [htele, hWT_bdd, hmin_le]

private lemma matGrad_zero_of_lipschitz_zero {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n] {F : Matrix m n ℝ → ℝ}
    (hdiff : Differentiable ℝ F)
    (hbdd : BddBelow (Set.range F))
    (hsmooth : ∀ W₁ W₂ : Matrix m n ℝ,
      tacoDualNorm (matGrad F W₁ - matGrad F W₂) ≤ 0 * tacoNorm (W₁ - W₂))
    (W₀ : Matrix m n ℝ) :
    matGrad F W₀ = 0 := by
  have hconst : ∀ W : Matrix m n ℝ, matGrad F W = matGrad F W₀ := by
    intro W
    have h0 := hsmooth W W₀
    rw [zero_mul] at h0
    have hnorm0 : tacoDualNorm (matGrad F W - matGrad F W₀) = 0 :=
      le_antisymm h0 (tacoDualNorm_nonneg _)
    exact sub_eq_zero.mp ((tacoDualNorm_eq_zero_iff _).mp hnorm0)
  by_contra hne
  let G := matGrad F W₀
  have hG_pos : 0 < frobInner G G := by
    rw [frobInner_eq_sum]
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hne
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hp
    change G p j ≠ 0 at hj
    exact Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _)
      ⟨p, Finset.mem_univ p, Finset.sum_pos' (fun k _ ↦ mul_self_nonneg _)
        ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩⟩
  let t : ℝ := (F W₀ - sInf (Set.range F) + 1) / frobInner G G
  have h1 := descent_inequality hdiff hsmooth W₀ (t • (-G))
  have h2 := descent_inequality hdiff hsmooth (W₀ + t • (-G)) (-(t • (-G)))
  rw [add_neg_cancel_right] at h2
  have hgrad_at : matGrad F (W₀ + t • (-G)) = G := hconst _
  rw [hgrad_at] at h2
  have hin1 : frobInner G (t • (-G)) = -(t * frobInner G G) := by
    rw [frobInner_smul_right, frobInner_neg_right]; ring
  have hin2 : frobInner G (-(t • (-G))) = t * frobInner G G := by
    rw [frobInner_neg_right, frobInner_smul_right, frobInner_neg_right]; ring
  have hval : F (W₀ + t • (-G)) = F W₀ - t * frobInner G G := by
    linarith [h1, h2, hin1, hin2]
  have ht_eq : t * frobInner G G = F W₀ - sInf (Set.range F) + 1 :=
    div_mul_cancel₀ _ hG_pos.ne'
  have hlt : F (W₀ + t • (-G)) < sInf (Set.range F) := by linarith [hval, ht_eq]
  exact absurd (csInf_le hbdd ⟨W₀ + t • (-G), rfl⟩) (not_le_of_gt hlt)

private lemma matGrad_zero_of_objGap_zero {m n : Type*}
    {F : Matrix m n ℝ → ℝ}
    (hdiff : Differentiable ℝ F)
    (hbdd : BddBelow (Set.range F)) {W₀ : Matrix m n ℝ} (hgap : objGap F W₀ = 0) :
    matGrad F W₀ = 0 := by
  classical
  ext i j
  let D : Matrix m n ℝ := Matrix.single i j 1
  have hderiv : HasDerivAt (fun s : ℝ ↦ F (W₀ + s • D)) (fderiv ℝ F W₀ D) 0 := by
    have hF : HasFDerivAt F (fderiv ℝ F (W₀ + (0 : ℝ) • D)) (W₀ + (0 : ℝ) • D) := by
      rw [zero_smul, add_zero]
      exact (hdiff W₀).hasFDerivAt
    simpa only [zero_smul, add_zero] using hasDerivAt_comp_add_smul hF
  have hmin : IsLocalMin (fun s : ℝ ↦ F (W₀ + s • D)) 0 := by
    refine Filter.Eventually.of_forall fun s ↦ ?_
    have hle : sInf (Set.range F) ≤ F (W₀ + s • D) := csInf_le hbdd ⟨W₀ + s • D, rfl⟩
    dsimp [objGap] at hgap
    simp only [zero_smul, add_zero]
    linarith
  have h0 : fderiv ℝ F W₀ D = 0 := hmin.hasDerivAt_eq_zero hderiv
  rw [matGrad_def, Matrix.zero_apply]
  convert h0

/-- Constant-stepsize nonconvex stationarity bound for history-free TACO:
with step size `η = √(2 Δ_F / (L T))`,
`min_{0 ≤ t < T} ‖∇F(W_t)‖_{(1,n→1,m)^*} ≤ √(2 L Δ_F / T)` for all `0 < T`,
including the boundary cases `L = 0` and `Δ_F = 0`. -/
theorem taco_convergence_const {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n] {pick : (m → ℝ) → m} (hpick : IsArgmaxAbs pick)
    {F : Matrix m n ℝ → ℝ} {L : ℝ}
    (hdiff : Differentiable ℝ F)
    (hbdd : BddBelow (Set.range F))
    (hsmooth : ∀ W₁ W₂ : Matrix m n ℝ,
      tacoDualNorm (matGrad F W₁ - matGrad F W₂) ≤ L * tacoNorm (W₁ - W₂))
    (W₀ : Matrix m n ℝ) {T : ℕ} (hT : 0 < T) :
    let η : ℝ := √(2 * objGap F W₀ / (L * T))
    let W := vanillaTacoIteratesWith pick F (fun _ ↦ η) W₀
    Finset.inf' (Finset.range T) (Finset.nonempty_range_iff.mpr hT.ne')
        (fun t ↦ tacoDualNorm (matGrad F (W t))) ≤
      √(2 * L * objGap F W₀ / T) := by
  intro η W
  have hL : 0 ≤ L := lipschitz_nonneg_of_smooth hsmooth
  have hgap : 0 ≤ objGap F W₀ := objGap_nonneg hbdd W₀
  rcases hL.eq_or_lt with rfl | hL_pos
  · have hG0 : matGrad F (W 0) = 0 :=
      matGrad_zero_of_lipschitz_zero hdiff hbdd hsmooth W₀
    have h0mem : (0 : ℕ) ∈ Finset.range T := Finset.mem_range.mpr hT
    have hle := Finset.inf'_le (fun t ↦ tacoDualNorm (matGrad F (W t))) h0mem
    rw [hG0, tacoDualNorm_zero] at hle
    rw [mul_zero, zero_mul, zero_div, Real.sqrt_zero]
    exact hle
  rcases hgap.eq_or_lt with hgap0 | hgap_pos
  · have hG0 : matGrad F (W 0) = 0 :=
      matGrad_zero_of_objGap_zero hdiff hbdd hgap0.symm
    have h0mem : (0 : ℕ) ∈ Finset.range T := Finset.mem_range.mpr hT
    have hle := Finset.inf'_le (fun t ↦ tacoDualNorm (matGrad F (W t))) h0mem
    rw [hG0, tacoDualNorm_zero] at hle
    rw [← hgap0, mul_zero, zero_div, Real.sqrt_zero]
    exact hle
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hη_pos : 0 < η := by
    dsimp [η]
    exact Real.sqrt_pos.mpr (div_pos (by linarith) (mul_pos hL_pos hT_pos))
  have hgen := taco_convergence_general hpick hdiff hbdd hsmooth W₀ hT (fun _ ↦ η)
    (fun _ _ ↦ hη_pos)
  have hsum1 : ∑ _ ∈ Finset.range T, η = (T : ℝ) * η := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum2 : ∑ _ ∈ Finset.range T, η ^ 2 = (T : ℝ) * η ^ 2 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hη_sq : η ^ 2 = 2 * objGap F W₀ / (L * T) :=
    Real.sq_sqrt (div_nonneg (by linarith) (mul_pos hL_pos hT_pos).le)
  have hrhs : (objGap F W₀ + (L / 2) * ∑ _ ∈ Finset.range T, η ^ 2) /
      ∑ _ ∈ Finset.range T, η = √(2 * L * objGap F W₀ / T) := by
    rw [hsum1, hsum2, hη_sq]
    have hLT_ne : L * (T : ℝ) ≠ 0 := (mul_pos hL_pos hT_pos).ne'
    have hnum : objGap F W₀ + (L / 2) * ((T : ℝ) * (2 * objGap F W₀ / (L * T))) =
        2 * objGap F W₀ := by
      field_simp [hLT_ne]
      ring
    rw [hnum]
    have heq_sq : (2 * objGap F W₀ / ((T : ℝ) * η)) ^ 2 = 2 * L * objGap F W₀ / T := by
      rw [div_pow, mul_pow (T : ℝ) η, hη_sq]
      field_simp [hL_pos.ne', hT_pos.ne']
    have hlhs_nonneg : 0 ≤ 2 * objGap F W₀ / ((T : ℝ) * η) :=
      div_nonneg (by linarith) (mul_pos hT_pos hη_pos).le
    rw [← Real.sqrt_sq hlhs_nonneg, heq_sq]
  exact hgen.trans_eq hrhs

/-- Canonical row-index specialization of `taco_convergence_general` on `vanillaTacoIterates`. -/
theorem vanillaTaco_convergence_general {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n] [LinearOrder m]
    {F : Matrix m n ℝ → ℝ} {L : ℝ}
    (hdiff : Differentiable ℝ F)
    (hbdd : BddBelow (Set.range F))
    (hsmooth : ∀ W₁ W₂ : Matrix m n ℝ,
      tacoDualNorm (matGrad F W₁ - matGrad F W₂) ≤ L * tacoNorm (W₁ - W₂))
    (W₀ : Matrix m n ℝ) {T : ℕ} (hT : 0 < T) (η : ℕ → ℝ) (hη : ∀ t < T, 0 < η t) :
    let W := vanillaTacoIterates F η W₀
    Finset.inf' (Finset.range T) (Finset.nonempty_range_iff.mpr hT.ne')
        (fun t ↦ tacoDualNorm (matGrad F (W t))) ≤
      (objGap F W₀ + (L / 2) * ∑ t ∈ Finset.range T, η t ^ 2) / ∑ t ∈ Finset.range T, η t :=
  taco_convergence_general isArgmaxAbs_rowIndexPick hdiff hbdd hsmooth W₀ hT η hη

/-- Canonical row-index specialization of `taco_convergence_const` on `vanillaTacoIterates`. -/
theorem vanillaTaco_convergence_const {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n] [LinearOrder m]
    {F : Matrix m n ℝ → ℝ} {L : ℝ}
    (hdiff : Differentiable ℝ F)
    (hbdd : BddBelow (Set.range F))
    (hsmooth : ∀ W₁ W₂ : Matrix m n ℝ,
      tacoDualNorm (matGrad F W₁ - matGrad F W₂) ≤ L * tacoNorm (W₁ - W₂))
    (W₀ : Matrix m n ℝ) {T : ℕ} (hT : 0 < T) :
    let η : ℝ := √(2 * objGap F W₀ / (L * T))
    let W := vanillaTacoIterates F (fun _ ↦ η) W₀
    Finset.inf' (Finset.range T) (Finset.nonempty_range_iff.mpr hT.ne')
        (fun t ↦ tacoDualNorm (matGrad F (W t))) ≤
      √(2 * L * objGap F W₀ / T) :=
  taco_convergence_const isArgmaxAbs_rowIndexPick hdiff hbdd hsmooth W₀ hT

/-- Predicate stating that `W` is an `ε`-stationary point of `F` in the TACO dual geometry:
`‖∇F(W)‖_{(1,n→1,m)^*} ≤ ε`. -/
def IsTacoEpsStationary {m n : Type*} [Fintype m] [Fintype n]
    (F : Matrix m n ℝ → ℝ) (ε : ℝ) (W : Matrix m n ℝ) : Prop :=
  tacoDualNorm (matGrad F W) ≤ ε

@[simp, grind =]
theorem isTacoEpsStationary_iff {m n : Type*} [Fintype m] [Fintype n]
    (F : Matrix m n ℝ → ℝ) (ε : ℝ) (W : Matrix m n ℝ) :
    IsTacoEpsStationary F ε W ↔ tacoDualNorm (matGrad F W) ≤ ε :=
  Iff.rfl

/-- Iteration complexity corollary: for any `ε > 0` and horizon `0 < T` satisfying
`2 * L * Δ_F / ε^2 ≤ T`, constant-stepsize vanilla TACO reaches an `ε`-stationary iterate `W_t`
within `t < T` steps. -/
theorem taco_convergence_eps_stationary {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n] {pick : (m → ℝ) → m} (hpick : IsArgmaxAbs pick)
    {F : Matrix m n ℝ → ℝ} {L ε : ℝ} (hε : 0 < ε)
    (hdiff : Differentiable ℝ F)
    (hbdd : BddBelow (Set.range F))
    (hsmooth : ∀ W₁ W₂ : Matrix m n ℝ,
      tacoDualNorm (matGrad F W₁ - matGrad F W₂) ≤ L * tacoNorm (W₁ - W₂))
    (W₀ : Matrix m n ℝ) {T : ℕ} (hT : 0 < T)
    (hhor : 2 * L * objGap F W₀ / ε ^ 2 ≤ T) :
    let η : ℝ := √(2 * objGap F W₀ / (L * T))
    let W := vanillaTacoIteratesWith pick F (fun _ ↦ η) W₀
    ∃ t < T, IsTacoEpsStationary F ε (W t) := by
  intro η W
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hconst := taco_convergence_const hpick hdiff hbdd hsmooth W₀ hT
  obtain ⟨t, ht_mem, ht_min⟩ := Finset.exists_mem_eq_inf'
    (Finset.nonempty_range_iff.mpr hT.ne') (fun s ↦ tacoDualNorm (matGrad F (W s)))
  refine ⟨t, Finset.mem_range.mp ht_mem, ?_⟩
  rw [isTacoEpsStationary_iff, ← ht_min]
  have hsq : 2 * L * objGap F W₀ / T ≤ ε ^ 2 := by
    rw [div_le_iff₀ hT_pos]
    have hmul := (div_le_iff₀ (sq_pos_of_pos hε)).mp hhor
    linarith
  exact hconst.trans ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hε.le))

/-- Canonical row-index specialization of `taco_convergence_eps_stationary` on
`vanillaTacoIterates`. -/
theorem vanillaTaco_convergence_eps_stationary {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n] [LinearOrder m]
    {F : Matrix m n ℝ → ℝ} {L ε : ℝ} (hε : 0 < ε)
    (hdiff : Differentiable ℝ F)
    (hbdd : BddBelow (Set.range F))
    (hsmooth : ∀ W₁ W₂ : Matrix m n ℝ,
      tacoDualNorm (matGrad F W₁ - matGrad F W₂) ≤ L * tacoNorm (W₁ - W₂))
    (W₀ : Matrix m n ℝ) {T : ℕ} (hT : 0 < T)
    (hhor : 2 * L * objGap F W₀ / ε ^ 2 ≤ T) :
    let η : ℝ := √(2 * objGap F W₀ / (L * T))
    let W := vanillaTacoIterates F (fun _ ↦ η) W₀
    ∃ t < T, IsTacoEpsStationary F ε (W t) :=
  taco_convergence_eps_stationary isArgmaxAbs_rowIndexPick hε hdiff hbdd hsmooth W₀ hT hhor

end DescentAndConvergence

end Papers.arxiv_2610_02199
