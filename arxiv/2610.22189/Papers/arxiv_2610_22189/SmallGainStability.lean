module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Romano, Ole Morten Aamo, "The role of
   distributed friction dynamics on heave-induced motion of offshore drilling systems:
   modelling, analysis, and simulations", arXiv:2610.22189 (v3),
   https://arxiv.org/abs/2610.22189. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_22189.SmallGainTrajectory

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Small-Gain Box Invariance, Uniform ISS, Sharp Matrix ISS, and Constant-Area Bridge

This module formalizes the trajectory-level small-gain bootstrap and box invariance, uniform
boundedness and ISS estimates, the sharp matrix exponential ISS estimate for `0 < R.ε`, and the
constant-area bridge from `arXiv:2610.22189v3` under standard
Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_22189

open Set Real Matrix MeasureTheory
open scoped ENNReal

/-! ### 4b. Bootstrap, box invariance, uniform ISS, sharp matrix ISS, and constant-area bridge -/

private theorem repairedK_and_thetaMatrix_nonneg {n₁ n₂ : ℕ} (R : KelvinVoigtRheology n₁ n₂)
    {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 < lam i)
    {μ₂ : ℝ → ℝ} (hμ₂_cont : ContinuousOn μ₂ (Icc 0 1))
    {ψ φ : Fin 4 → Fin 4 → ℝ} {φf : Fin 4 → ℝ} {η : Fin 4 → Fin 3 → ℝ}
    (hψ_nn : ∀ i j, 0 ≤ ψ i j) (hφ_nn : ∀ i j, 0 ≤ φ i j) (hφf_nn : ∀ i, 0 ≤ φf i)
    (hη : IsEtaPartition η) :
    (∀ i j, 0 < η i j) ∧ (∀ i j, 0 ≤ repairedK lam i j) ∧
      (∀ i j, 0 ≤ thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂) i j) := by
  have hη_pos : ∀ i j, 0 < η i j := (isEtaPartition_iff.mp hη).1
  have hK_nn : ∀ i j, 0 ≤ repairedK lam i j := fun i j ↦ by
    fin_cases j <;> simp [sqrt_nonneg, inv_nonneg.mpr (hlam i).le]
  exact ⟨hη_pos, hK_nn, thetaMatrix_nonneg hK_nn hψ_nn hφ_nn hφf_nn
    (fun i j ↦ (hη_pos i j).le) (R.constCf2_pos hμ₂_cont).le⟩

private theorem smallGain_matrices_nonneg {n₁ n₂ : ℕ} (R : KelvinVoigtRheology n₁ n₂)
    {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 < lam i)
    {μ₂ : ℝ → ℝ} (hμ₂_cont : ContinuousOn μ₂ (Icc 0 1))
    {ψ0 φ0 φf : Fin 4 → ℝ} {ψ φ : Fin 4 → Fin 4 → ℝ} {η : Fin 4 → Fin 3 → ℝ}
    (hψ0_nn : ∀ i, 0 ≤ ψ0 i) (hψ_nn : ∀ i j, 0 ≤ ψ i j)
    (hφ0_nn : ∀ i, 0 ≤ φ0 i) (hφ_nn : ∀ i j, 0 ≤ φ i j) (hφf_nn : ∀ i, 0 ≤ φf i)
    (hη : IsEtaPartition η) :
    (∀ i j, 0 < η i j) ∧ (∀ i j, 0 ≤ repairedK lam i j) ∧
      (∀ i j, 0 ≤ thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂) i j) ∧
      (∀ j c, 0 ≤ bGainMatrix (repairedK lam) ψ0 φ0 φf η j c) := by
  obtain ⟨hη_pos, hK_nn, hΘ_nn⟩ :=
    repairedK_and_thetaMatrix_nonneg R hlam hμ₂_cont hψ_nn hφ_nn hφf_nn hη
  exact ⟨hη_pos, hK_nn, hΘ_nn, fun j c ↦ by
    fin_cases c <;> simp only [bGainMatrix_apply]
    · exact mul_nonneg (mul_nonneg (hη_pos j 2).le (hK_nn j 2)) (hφf_nn j)
    · exact mul_nonneg (mul_nonneg (hη_pos j 1).le (hK_nn j 2)) (hφ0_nn j)
    · exact mul_nonneg (mul_nonneg (hη_pos j 0).le (hK_nn j 1)) (hψ0_nn j)⟩

private lemma sol_friction_l1_bound {n₁ n₂ nU : ℕ} (R : KelvinVoigtRheology n₁ n₂)
    {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 < lam i)
    {μ₁ μ₂ : ℝ → ℝ} (hμ₁_cont : ContinuousOn μ₁ (Icc 0 1))
    (hμ₂_cont : ContinuousOn μ₂ (Icc 0 1))
    (hμ₁_nonneg : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ μ₁ z)
    (hgrowth : ∀ val, ∀ z ∈ Icc (0 : ℝ) 1, R.μ val z ≤ μ₁ z + μ₂ z * regAbs R.ε val)
    {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
    {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
    {U : ℝ → Fin nU → ℝ} {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ} {w₀ : ℝ → Fin 8 → ℝ}
    {X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ} {w : ℝ → ℝ → Fin 8 → ℝ} {T t z : ℝ} (hT : 0 ≤ T)
    (hX₀_cont : ∀ k, ContinuousOn (fun ζ ↦ X₀ ζ k) (Icc 0 1))
    (hsol : IsGeneralisedSolutionOn lam (frbdRiemannSource R) Gsrc H U X₀ w₀ X w T)
    (ht : t ∈ Icc (0 : ℝ) T) (hz : z ∈ Icc (0 : ℝ) 1) :
    (∑ k : FrBDIdx n₁ n₂, |X z t k|) ≤ R.constCX1 μ₁ μ₂ X₀ + R.constCX2 μ₂ *
      sSup ((fun p : ℝ × ℝ ↦ |(w p.1 p.2 3 + w p.1 p.2 7) / 2|) ''
        (Icc (0 : ℝ) 1 ×ˢ Icc 0 t)) := by
  have hX0_eq : ∀ ζ ∈ Icc (0 : ℝ) 1, X ζ 0 = X₀ ζ := fun ζ hζ ↦ (hsol.init_eq hlam hT hζ).1
  have hCX1_eq : R.constCX1 μ₁ μ₂ (fun ζ ↦ X ζ 0) = R.constCX1 μ₁ μ₂ X₀ :=
    congrArg (sSup (R.stateNormFactor '' Icc 0 1) * ·)
      (congrArg sSup (Set.image_congr fun ζ hζ ↦ by dsimp only; rw [hX0_eq ζ hζ]))
  have hX0_cont' : ∀ k, ContinuousOn (fun ζ ↦ X ζ 0 k) (Icc 0 1) := fun k ↦
    (hX₀_cont k).congr fun ζ hζ ↦ congr_fun (hX0_eq ζ hζ) k
  have hv_cont : ContinuousOn (Function.uncurry fun ζ s ↦ (w ζ s 3 + w ζ s 7) / 2)
      (Icc 0 1 ×ˢ Icc 0 T) := ((hsol.cont_w 3).add (hsol.cont_w 7)).div_const 2
  obtain ⟨_, _, hX_l1⟩ := R.lemma_friction_stability hμ₁_cont hμ₂_cont hμ₁_nonneg hgrowth
    hX0_cont' hv_cont (R.isFrBDODESolution_of_isGeneralisedSolutionOn hsol) ht
  simpa only [hCX1_eq] using hX_l1 z hz

private lemma input_bounds_nonneg {n₁ n₂ nU : ℕ}
    {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
    {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
    {U : ℝ → Fin nU → ℝ} {t : ℝ}
    (hG0_cont : ContinuousOn (fun z ↦ Gsrc 0 0 z) (Icc 0 1))
    (hH0_bdd : BddAbove ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Ici (0 : ℝ)))
    (ht0 : 0 ≤ t) :
    0 ≤ riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) ∧
      BddAbove ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Icc (0 : ℝ) t) ∧
      0 ≤ sSup ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Icc (0 : ℝ) t) := by
  have hG0_nn : 0 ≤ riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) :=
    (norm_nonneg _).trans (norm_toLp_le_riemannFullL2Norm hG0_cont ⟨le_rfl, zero_le_one⟩)
  obtain ⟨MH, hMH⟩ := hH0_bdd
  have hH_sub_bdd : BddAbove ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Icc (0 : ℝ) t) :=
    ⟨MH, fun _ ⟨s, hs, hse⟩ ↦ hse ▸ hMH ⟨s, hs.1, rfl⟩⟩
  exact ⟨hG0_nn, hH_sub_bdd, (norm_nonneg _).trans (le_csSup hH_sub_bdd ⟨0, ⟨le_rfl, ht0⟩, rfl⟩)⟩

private lemma bw_causalInputVec_le {n₁ n₂ nU : ℕ} (R : KelvinVoigtRheology n₁ n₂)
    {lam ψ0 φ0 φf : Fin 4 → ℝ} {η : Fin 4 → Fin 3 → ℝ}
    {μ₁ μ₂ : ℝ → ℝ} {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
    {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
    {U : ℝ → Fin nU → ℝ} {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ} {s t : ℝ} (j : Fin 4)
    (hBw_nn : ∀ r c, 0 ≤ bGainMatrix (repairedK lam) ψ0 φ0 φf η r c)
    (hCf1_nn : 0 ≤ R.constCf1 μ₁ μ₂ X₀)
    (hG0_nn : 0 ≤ riemannFullL2Norm (fun z ↦ Gsrc 0 0 z))
    (hH_sub_bdd : BddAbove ((fun u ↦ ‖WithLp.toLp 2 (H 0 0 (U u))‖) '' Icc (0 : ℝ) t))
    (hHt_nn : 0 ≤ sSup ((fun u ↦ ‖WithLp.toLp 2 (H 0 0 (U u))‖) '' Icc (0 : ℝ) t))
    (hs : s ∈ Icc (0 : ℝ) t) :
    (bGainMatrix (repairedK lam) ψ0 φ0 φf η *ᵥ causalInputVec R μ₁ μ₂ Gsrc H U X₀ s) j ≤
      (∑ c : Fin 3, bGainMatrix (repairedK lam) ψ0 φ0 φf η j c) *
        (R.constCf1 μ₁ μ₂ X₀ + riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) +
          sSup ((fun u ↦ ‖WithLp.toLp 2 (H 0 0 (U u))‖) '' Icc (0 : ℝ) t)) := by
  rw [mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left ?_ (hBw_nn j c)
  fin_cases c
  · simp; linarith
  · simp; linarith
  · simp only [Fin.reduceFinMk, causalInputVec_two]
    have hle_s : sSup ((fun u ↦ ‖WithLp.toLp 2 (H 0 0 (U u))‖) '' Icc (0 : ℝ) s) ≤
        sSup ((fun u ↦ ‖WithLp.toLp 2 (H 0 0 (U u))‖) '' Icc (0 : ℝ) t) :=
      csSup_le_csSup hH_sub_bdd ⟨_, ⟨0, ⟨le_rfl, hs.1⟩, rfl⟩⟩
        (image_mono (Icc_subset_Icc_right hs.2))
    linarith

private lemma jointStateL1Norm_le_of_w_bound {n₁ n₂ nU : ℕ} (R : KelvinVoigtRheology n₁ n₂)
    {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 < lam i)
    {μ₁ μ₂ : ℝ → ℝ} (hμ₁_cont : ContinuousOn μ₁ (Icc 0 1))
    (hμ₂_cont : ContinuousOn μ₂ (Icc 0 1))
    (hμ₁_nonneg : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ μ₁ z)
    (hgrowth : ∀ val, ∀ z ∈ Icc (0 : ℝ) 1, R.μ val z ≤ μ₁ z + μ₂ z * regAbs R.ε val)
    {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
    {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
    {U : ℝ → Fin nU → ℝ} {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ} {w₀ : ℝ → Fin 8 → ℝ}
    {X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ} {w : ℝ → ℝ → Fin 8 → ℝ} {T t : ℝ} (hT : 0 ≤ T)
    (hX₀_cont : ∀ k, ContinuousOn (fun ζ ↦ X₀ ζ k) (Icc 0 1))
    (hsol : IsGeneralisedSolutionOn lam (frbdRiemannSource R) Gsrc H U X₀ w₀ X w T)
    (ht : t ∈ Icc (0 : ℝ) T)
    (hslice : ∀ s ∈ Icc (0 : ℝ) t, ContinuousOn (fun z ↦ w z s) (Icc 0 1))
    {M3 Mw : ℝ}
    (hSub3 : ∀ s ∈ Icc (0 : ℝ) t, riemannSubsysNorm (fun z ↦ w z s) 3 ≤ M3)
    (hL2_wt : riemannFullL2Norm (fun z ↦ w z t) ≤ Mw) :
    jointStateL1Norm (fun z ↦ X z t) (fun z ↦ w z t) ≤
      R.constCX1 μ₁ μ₂ X₀ + R.constCX2 μ₂ * riemannVelCoeff * M3 + 2 * √2 * Mw := by
  have h0_Icc : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hCX2_nn := (R.consts_nonneg hμ₁_cont hμ₂_cont hX₀_cont).2.2.2.2.2
  have hCv_nn : 0 ≤ riemannVelCoeff := div_nonneg zero_le_one (sqrt_nonneg 2)
  have hvSup_le : sSup ((fun p : ℝ × ℝ ↦ |(w p.1 p.2 3 + w p.1 p.2 7) / 2|) ''
      (Icc 0 1 ×ˢ Icc 0 t)) ≤ riemannVelCoeff * M3 :=
    csSup_le ⟨_, ⟨(0, 0), ⟨h0_Icc, ⟨le_rfl, ht.1⟩⟩, rfl⟩⟩ fun _ ⟨p, hp, hpe⟩ ↦ hpe ▸
      (abs_vel_le_riemannVelCoeff_mul_pair (w p.1 p.2)).trans (mul_le_mul_of_nonneg_left
        ((norm_riemannPair_le_riemannSubsysNorm (hslice p.2 hp.2) 3 hp.1).trans
          (hSub3 p.2 hp.2)) hCv_nn)
  have hwt_cont := hslice t ⟨ht.1, le_rfl⟩
  rw [jointStateL1Norm_def]
  refine csSup_le ⟨_, ⟨0, h0_Icc, rfl⟩⟩ fun _ ⟨z, hz, hze⟩ ↦ hze ▸ ?_
  have hXz : (∑ k : FrBDIdx n₁ n₂, |X z t k|) ≤
      R.constCX1 μ₁ μ₂ X₀ + R.constCX2 μ₂ * riemannVelCoeff * M3 := by
    have hX := sol_friction_l1_bound R hlam hμ₁_cont hμ₂_cont hμ₁_nonneg hgrowth hT hX₀_cont hsol
      ht hz
    nlinarith [mul_le_mul_of_nonneg_left hvSup_le hCX2_nn]
  have hwz : (∑ m : Fin 8, |w z t m|) ≤ 2 * √2 * Mw := by
    have hl1 : (∑ m : Fin 8, |w z t m|) ≤ riemannFullL1Norm (fun ζ ↦ w ζ t) := by
      rw [riemannFullL1Norm_def]
      exact le_csSup (isCompact_Icc.image_of_continuousOn (continuousOn_finsetSum _ fun m _ ↦
        (continuousOn_pi.mp hwt_cont m).abs)).bddAbove ⟨z, hz, rfl⟩
    exact hl1.trans ((riemannNorms_equiv hwt_cont).2.2.2.trans
      (mul_le_mul_of_nonneg_left hL2_wt (by positivity)))
  exact add_le_add hXz hwz

/-- **Trajectory-level small-gain bootstrap and box invariance**: for **every** `R.ε ≥ 0`, along
any generalised solution on `[0, tMax)`
(`0 < tMax`) satisfying the strict small-gain margin condition, the
PDE trajectory stays strictly inside `riemannStrictBox wBar ⊆ riemannBox wBar`, obeys the causal
resolvent estimate, and satisfies a uniform `T`-independent `C^0([0, 1]; ℓ^1)` state bound. -/
theorem thm_smallGain_bootstrap_and_box_invariance {n₁ n₂ nU : ℕ}
    (R : KelvinVoigtRheology n₁ n₂) {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 < lam i)
    {μ₁ μ₂ : ℝ → ℝ} (hμ₁_cont : ContinuousOn μ₁ (Icc 0 1))
    (hμ₂_cont : ContinuousOn μ₂ (Icc 0 1))
    (hμ₁_nonneg : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ μ₁ z)
    (hgrowth : ∀ val, ∀ z ∈ Icc (0 : ℝ) 1, R.μ val z ≤ μ₁ z + μ₂ z * regAbs R.ε val)
    {wBar ψ0 φ0 φf : Fin 4 → ℝ} {ψ φ : Fin 4 → Fin 4 → ℝ} {η : Fin 4 → Fin 3 → ℝ}
    {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
    {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
    {U : ℝ → Fin nU → ℝ} {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ} {w₀ : ℝ → Fin 8 → ℝ}
    {X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ} {w : ℝ → ℝ → Fin 8 → ℝ} {tMax : ℝ≥0∞}
    (hψ0_nn : ∀ i, 0 ≤ ψ0 i) (hψ_nn : ∀ i j, 0 ≤ ψ i j)
    (hφ0_nn : ∀ i, 0 ≤ φ0 i) (hφ_nn : ∀ i j, 0 ≤ φ i j) (hφf_nn : ∀ i, 0 ≤ φf i)
    (hη : IsEtaPartition η)
    (hρ : spectralRadius ℂ
      ((thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂)).map Complex.ofRealHom) < 1)
    (hG_symm : ∀ Xv wv, ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
      wPos (Gsrc Xv wv z) i = wNeg (Gsrc Xv wv z) i)
    (hG0_cont : ContinuousOn (fun z ↦ Gsrc 0 0 z) (Icc 0 1))
    (hG_bound : ∀ (Xp : ℝ → FrBDIdx n₁ n₂ → ℝ) (wp : ℝ → Fin 8 → ℝ),
      (∀ k, ContinuousOn (fun z ↦ Xp z k) (Icc 0 1)) →
      wp ∈ riemannBox wBar → ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
        ‖riemannPair (Gsrc (Xp z) (wp z) z) i‖ ≤
          φ0 i * riemannFullL2Norm (fun ζ ↦ Gsrc 0 0 ζ) +
          (∑ j : Fin 4, φ i j * riemannSubsysNorm wp j) +
          φf i * sSup ((fun ζ ↦ |Xp ζ (.inl ())|) '' Icc (0 : ℝ) 1))
    (hH0_bdd : BddAbove ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Ici (0 : ℝ)))
    (hH_bound : ∀ (wp : ℝ → Fin 8 → ℝ) (u : Fin nU → ℝ),
      wp ∈ riemannBox wBar → ∀ i : Fin 4,
        ‖riemannPair (H (wPos (wp 1)) (wNeg (wp 0)) u) i‖ ≤
          ψ0 i * ‖WithLp.toLp 2 (H 0 0 u)‖ + ∑ j : Fin 4, ψ i j * riemannSubsysNorm wp j)
    (hX₀_cont : ∀ k, ContinuousOn (fun z ↦ X₀ z k) (Icc 0 1))
    (hw₀_cont : ContinuousOn w₀ (Icc 0 1))
    (hmargin : ∀ i : Fin 4,
      (aDecayMatrix (fun j ↦ repairedK lam j 0) lam 0 *ᵥ initSubsysNormVec w₀ +
        bGainMatrix (repairedK lam) ψ0 φ0 φf η *ᵥ
          globalInputVec R μ₁ μ₂ Gsrc H U X₀) i <
      ((1 - thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂)) *ᵥ wBar) i)
    (_htMax : 0 < tMax)
    (hsol_before : IsGeneralisedSolutionBefore lam (frbdRiemannSource R) Gsrc H U X₀ w₀ X w tMax) :
    ∃ ν : Fin 4 → ℝ, (∀ i, 0 < ν i) ∧
      ∀ T : ℝ, 0 ≤ T → ENNReal.ofReal T < tMax → ∀ t ∈ Icc (0 : ℝ) T,
        (fun z ↦ w z t) ∈ riemannStrictBox wBar ∧
        (fun z ↦ w z t) ∈ riemannBox wBar ∧
        (∀ i : Fin 4, riemannSubsysNorm (fun z ↦ w z t) i ≤ wBar i - ν i) ∧
        (∀ i : Fin 4,
          riemannSubsysNorm (fun z ↦ w z t) i ≤
            (((1 - thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂))⁻¹) *ᵥ
              (aDecayMatrix (fun j ↦ repairedK lam j 0) lam 0 *ᵥ initSubsysNormVec w₀ +
                bGainMatrix (repairedK lam) ψ0 φ0 φf η *ᵥ
                  causalInputVec R μ₁ μ₂ Gsrc H U X₀ t)) i) ∧
        jointStateL1Norm (fun z ↦ X z t) (fun z ↦ w z t) ≤
          R.constCX1 μ₁ μ₂ X₀ + R.constCX2 μ₂ * riemannVelCoeff * wBar 3 +
            2 * √2 * ∑ i : Fin 4, wBar i := by
  obtain ⟨hη_pos, hK_nn, hΘ_nn⟩ :=
    repairedK_and_thetaMatrix_nonneg R hlam hμ₂_cont hψ_nn hφ_nn hφf_nn hη
  set K := repairedK lam
  set Θ := thetaMatrix K ψ φ φf η (R.constCf2 μ₂)
  set Bw := bGainMatrix K ψ0 φ0 φf η
  obtain ⟨_, _, ϱ₀, hϱ₀, ε₁, ⟨hε₁_pos, _⟩, ν, hν_pos, hpert⟩ :=
    exists_strict_margin_perturbation hΘ_nn hρ hmargin
  obtain ⟨hUnit0, hRes0_nn, hν_le⟩ := hpert 0 ⟨le_rfl, hϱ₀.le⟩ 0 ⟨le_rfl, hε₁_pos.le⟩
  simp only [add_zero, one_smul] at hUnit0 hRes0_nn hν_le
  obtain ⟨_, _, _, hdiag0⟩ :=
    (exists_neumann_resolvent_of_spectralRadius_lt_one hΘ_nn hρ).choose_spec.2.1 0
      ⟨le_rfl, (exists_neumann_resolvent_of_spectralRadius_lt_one hΘ_nn hρ).choose_spec.1.le⟩
  simp only [add_zero, one_smul] at hdiag0
  refine ⟨ν, hν_pos, fun T hT hT_lt ↦ ?_⟩
  have hsol := hsol_before T hT hT_lt
  have h0_Icc : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hX0_eq : ∀ z ∈ Icc (0 : ℝ) 1, X z 0 = X₀ z := fun z hz ↦ (hsol.init_eq hlam hT hz).1
  have hw0_eq : ∀ z ∈ Icc (0 : ℝ) 1, w z 0 = w₀ z := fun z hz ↦ (hsol.init_eq hlam hT hz).2
  have hCf1_eq : R.constCf1 μ₁ μ₂ (fun ζ ↦ X ζ 0) = R.constCf1 μ₁ μ₂ X₀ :=
    congrArg sSup (Set.image_congr fun z hz ↦ by dsimp only; rw [hX0_eq z hz])
  have hCX1_eq : R.constCX1 μ₁ μ₂ (fun ζ ↦ X ζ 0) = R.constCX1 μ₁ μ₂ X₀ :=
    congrArg (sSup (R.stateNormFactor '' Icc 0 1) * ·)
      (congrArg sSup (Set.image_congr fun z hz ↦ by dsimp only; rw [hX0_eq z hz]))
  have hX0_cont' : ∀ k, ContinuousOn (fun z ↦ X z 0 k) (Icc 0 1) := fun k ↦
    (hX₀_cont k).congr fun z hz ↦ congr_fun (hX0_eq z hz) k
  have hv_cont : ContinuousOn (Function.uncurry fun z s ↦ (w z s 3 + w z s 7) / 2)
      (Icc 0 1 ×ˢ Icc 0 T) := ((hsol.cont_w 3).add (hsol.cont_w 7)).div_const 2
  have hode := R.isFrBDODESolution_of_isGeneralisedSolutionOn hsol
  have hslice_w : ∀ s ∈ Icc (0 : ℝ) T, ContinuousOn (fun z ↦ w z s) (Icc 0 1) := fun s hs ↦
    continuousOn_pi.mpr fun m ↦ (hsol.cont_w m).comp (continuousOn_id.prodMk continuousOn_const)
      fun z hz ↦ ⟨hz, hs⟩
  have hcausal_step : ∀ {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) T),
      (∀ s ∈ Icc (0 : ℝ) τ, (fun z ↦ w z s) ∈ riemannBox wBar) →
      ∀ i : Fin 4,
        riemannSubsysNorm (fun z ↦ w z τ) i ≤
          ((1 - Θ)⁻¹ *ᵥ (aDecayMatrix (fun j ↦ K j 0) lam 0 *ᵥ initSubsysNormVec w₀ +
            Bw *ᵥ causalInputVec R μ₁ μ₂ Gsrc H U X₀ τ)) i := by
    intro τ hτ hbox_τ i
    have hres := smallGain_resolvent_bound_on_box R hlam hμ₁_cont hμ₂_cont hψ0_nn hψ_nn hφ0_nn
      hφ_nn hφf_nn hη hG_symm hG0_cont hG_bound hH0_bdd hH_bound hX₀_cont hw₀_cont hsol hτ hbox_τ
      le_rfl le_rfl le_rfl le_rfl (by norm_num : (1 + (0 : ℝ)) * (1 + 0) = 1 + 0)
      (fun j ↦ by simp) (by simpa [Θ] using hUnit0) (by simpa [Θ] using hRes0_nn)
      (fun z hz s hs ↦ by
        obtain ⟨_, hf, _⟩ := R.lemma_friction_stability hμ₁_cont hμ₂_cont hμ₁_nonneg hgrowth
          hX0_cont' hv_cont hode ⟨hs.1, hs.2.trans hτ.2⟩
        have hW3_bdd : BddAbove ((fun u ↦
            Real.exp (0 * u) * riemannSubsysNorm (fun ζ ↦ w ζ u) 3) '' Icc 0 τ) :=
          ⟨max (wBar 3) 0, fun _ ⟨u, hu, hue⟩ ↦ hue ▸ by
            simpa using ((mem_riemannBox_iff.mp (hbox_τ u hu)).2 3).trans (le_max_left _ _)⟩
        have hvSup : sSup ((fun p : ℝ × ℝ ↦ |(w p.1 p.2 3 + w p.1 p.2 7) / 2|) ''
            (Icc 0 1 ×ˢ Icc 0 s)) ≤ riemannVelCoeff *
              sSup ((fun u ↦ Real.exp (0 * u) * riemannSubsysNorm (fun ζ ↦ w ζ u) 3) '' Icc 0 τ) :=
          csSup_le ⟨_, ⟨(0, 0), ⟨h0_Icc, ⟨le_rfl, hs.1⟩⟩, rfl⟩⟩ fun _ ⟨p, hp, hpe⟩ ↦ hpe ▸ by
            have huτ : p.2 ∈ Icc (0 : ℝ) τ := ⟨hp.2.1, hp.2.2.trans hs.2⟩
            exact (abs_vel_le_riemannVelCoeff_mul_pair (w p.1 p.2)).trans
              (mul_le_mul_of_nonneg_left
                ((norm_riemannPair_le_riemannSubsysNorm (hslice_w p.2 ⟨huτ.1, huτ.2.trans hτ.2⟩)
                  3 hp.1).trans (by simpa using le_csSup hW3_bdd ⟨p.2, huτ, rfl⟩))
                (div_nonneg zero_le_one (sqrt_nonneg 2)))
        simpa [hCf1_eq, mul_assoc] using (hf z hz).trans
          (add_le_add_right (mul_le_mul_of_nonneg_left hvSup (R.constCf2_pos hμ₂_cont).le) _)) i
    simpa [K, Θ, Bw] using hres
  have hcausal_to_ν : ∀ {τ : ℝ} (hτ0 : 0 ≤ τ) (i : Fin 4),
      ((1 - Θ)⁻¹ *ᵥ (aDecayMatrix (fun j ↦ K j 0) lam 0 *ᵥ initSubsysNormVec w₀ +
        Bw *ᵥ causalInputVec R μ₁ μ₂ Gsrc H U X₀ τ)) i ≤ wBar i - ν i := by
    intro τ hτ0 i
    refine (?_ : _ ≤ ((1 - Θ)⁻¹ *ᵥ (aDecayMatrix (fun j ↦ K j 0) lam 0 *ᵥ initSubsysNormVec w₀ +
      Bw *ᵥ globalInputVec R μ₁ μ₂ Gsrc H U X₀)) i).trans (hν_le i)
    rw [mulVec, mulVec, dotProduct, dotProduct]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hRes0_nn i j)
    rw [Pi.add_apply, Pi.add_apply]
    refine add_le_add_right ?_ _
    rw [mulVec, mulVec, dotProduct, dotProduct]
    refine Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left ?_ (by
      fin_cases c <;> simp only [Bw, bGainMatrix_apply]
      · exact mul_nonneg (mul_nonneg (hη_pos j 2).le (hK_nn j 2)) (hφf_nn j)
      · exact mul_nonneg (mul_nonneg (hη_pos j 1).le (hK_nn j 2)) (hφ0_nn j)
      · exact mul_nonneg (mul_nonneg (hη_pos j 0).le (hK_nn j 1)) (hψ0_nn j))
    fin_cases c
    · simp
    · simp
    · simp only [Fin.reduceFinMk, causalInputVec_two, globalInputVec_two]
      exact csSup_le_csSup hH0_bdd ⟨_, ⟨0, ⟨le_rfl, hτ0⟩, rfl⟩⟩ (image_mono fun _ hs ↦ hs.1)
  have hW0_lt : ∀ i : Fin 4, riemannSubsysNorm (fun z ↦ w z 0) i ≤ wBar i - ν i := by
    intro i
    have heq_i : riemannSubsysNorm (fun z ↦ w z 0) i = initSubsysNormVec w₀ i := by
      rw [riemannSubsysNorm_def, initSubsysNormVec_apply, riemannSubsysNorm_def]
      exact congrArg sSup (Set.image_congr fun z hz ↦ by rw [hw0_eq z hz])
    rw [heq_i]
    refine (?_ : initSubsysNormVec w₀ i ≤
      ((1 - Θ)⁻¹ *ᵥ (aDecayMatrix (fun j ↦ K j 0) lam 0 *ᵥ initSubsysNormVec w₀ +
        Bw *ᵥ globalInputVec R μ₁ μ₂ Gsrc H U X₀)) i).trans (hν_le i)
    have hBw_g_nn : ∀ j : Fin 4, 0 ≤ (Bw *ᵥ globalInputVec R μ₁ μ₂ Gsrc H U X₀) j := fun j ↦ by
      rw [mulVec, dotProduct, Fin.sum_univ_three]
      simp only [Bw, bGainMatrix_apply, globalInputVec_zero, globalInputVec_one,
        globalInputVec_two]
      exact add_nonneg (add_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (hη_pos j 2).le (hK_nn j 2)) (hφf_nn j))
          (R.consts_nonneg hμ₁_cont hμ₂_cont hX₀_cont).2.2.1)
        (mul_nonneg (mul_nonneg (mul_nonneg (hη_pos j 1).le (hK_nn j 2)) (hφ0_nn j))
          ((norm_nonneg _).trans (norm_toLp_le_riemannFullL2Norm hG0_cont h0_Icc))))
        (mul_nonneg (mul_nonneg (mul_nonneg (hη_pos j 0).le (hK_nn j 1)) (hψ0_nn j))
          ((norm_nonneg _).trans (le_csSup hH0_bdd ⟨0, le_rfl, rfl⟩)))
    have hvec_nn : ∀ j : Fin 4, 0 ≤
        (aDecayMatrix (fun l ↦ K l 0) lam 0 *ᵥ initSubsysNormVec w₀ +
          Bw *ᵥ globalInputVec R μ₁ μ₂ Gsrc H U X₀) j := fun j ↦
      add_nonneg (by simp [K, mul_nonneg (sqrt_nonneg 2) (riemannSubsysNorm_nonneg w₀ j)])
        (hBw_g_nn j)
    have hge_self : initSubsysNormVec w₀ i ≤
        ((1 - Θ)⁻¹) i i * (aDecayMatrix (fun l ↦ K l 0) lam 0 *ᵥ initSubsysNormVec w₀ +
          Bw *ᵥ globalInputVec R μ₁ μ₂ Gsrc H U X₀) i := by
      have h12 : (1 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
      have hW0_nn : 0 ≤ initSubsysNormVec w₀ i := by
        rw [initSubsysNormVec_apply]; exact riemannSubsysNorm_nonneg w₀ i
      have hA_ge : initSubsysNormVec w₀ i ≤
          (aDecayMatrix (fun l ↦ K l 0) lam 0 *ᵥ initSubsysNormVec w₀) i := by
        simp only [aDecayMatrix_mulVec_apply, zero_div, Real.exp_zero, mul_one, K, repairedK_zero]
        calc
          initSubsysNormVec w₀ i = 1 * initSubsysNormVec w₀ i := (one_mul _).symm
          _ ≤ √2 * initSubsysNormVec w₀ i := mul_le_mul_of_nonneg_right h12 hW0_nn
      have hsum_ge : initSubsysNormVec w₀ i ≤
          (aDecayMatrix (fun l ↦ K l 0) lam 0 *ᵥ initSubsysNormVec w₀ +
            Bw *ᵥ globalInputVec R μ₁ μ₂ Gsrc H U X₀) i := by
        have hBi := hBw_g_nn i
        change initSubsysNormVec w₀ i ≤
          (aDecayMatrix (fun l ↦ K l 0) lam 0 *ᵥ initSubsysNormVec w₀) i +
            (Bw *ᵥ globalInputVec R μ₁ μ₂ Gsrc H U X₀) i
        linarith
      calc
        initSubsysNormVec w₀ i = 1 * initSubsysNormVec w₀ i := (one_mul _).symm
        _ ≤ ((1 - Θ)⁻¹) i i * initSubsysNormVec w₀ i :=
          mul_le_mul_of_nonneg_right (hdiag0 i) hW0_nn
        _ ≤ ((1 - Θ)⁻¹) i i *
            (aDecayMatrix (fun l ↦ K l 0) lam 0 *ᵥ initSubsysNormVec w₀ +
              Bw *ᵥ globalInputVec R μ₁ μ₂ Gsrc H U X₀) i :=
          mul_le_mul_of_nonneg_left hsum_ge (zero_le_one.trans (hdiag0 i))
    rw [mulVec, dotProduct]
    exact hge_self.trans (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hRes0_nn i j) (hvec_nn j))
      (Finset.mem_univ i))
  have hW_cont : ∀ i : Fin 4,
      ContinuousOn (fun t ↦ riemannSubsysNorm (fun z ↦ w z t) i) (Icc 0 T) :=
    continuousOn_riemannSubsysNorm hsol.cont_w
  have hall_strict : ∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin 4,
      riemannSubsysNorm (fun z ↦ w z t) i < wBar i := by
    by_contra hex; push Not at hex
    rcases hex with ⟨t_bad, ht_bad, i_bad, hbad⟩
    set E : Set ℝ := {t ∈ Icc (0 : ℝ) T | ∃ i : Fin 4, wBar i ≤ riemannSubsysNorm (fun z ↦ w z t) i}
    have hE_eq : E = ⋃ i : Fin 4,
        {t ∈ Icc (0 : ℝ) T | wBar i ≤ riemannSubsysNorm (fun z ↦ w z t) i} := by
      ext s; simp [E]
    have hE_closed : IsClosed E := hE_eq ▸ isClosed_iUnion_of_finite fun i ↦
      (hW_cont i).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hE_bdd : BddBelow E := ⟨0, fun _ hs ↦ hs.1.1⟩
    set t₁ := sInf E
    have ht₁_mem : t₁ ∈ E := hE_closed.csInf_mem ⟨t_bad, ht_bad, i_bad, hbad⟩ hE_bdd
    rcases ht₁_mem with ⟨ht₁_Icc, i₀, hi₀⟩
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_Icc.1 fun h0_eq ↦ by
      rw [← h0_eq] at hi₀; linarith [hW0_lt i₀, hν_pos i₀]
    have hle_t₁ : ∀ j : Fin 4, riemannSubsysNorm (fun z ↦ w z t₁) j ≤ wBar j := fun j ↦ by
      by_contra hgt; push Not at hgt
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp
        (hW_cont j t₁ ht₁_Icc) (riemannSubsysNorm (fun z ↦ w z t₁) j - wBar j) (sub_pos.mpr hgt)
      set s := max 0 (t₁ - δ / 2)
      have hs_lt : s < t₁ := max_lt ht₁_pos (by linarith)
      have hs_Icc : s ∈ Icc (0 : ℝ) T := ⟨le_max_left _ _, hs_lt.le.trans ht₁_Icc.2⟩
      have hdist : dist s t₁ < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hs_lt)]
        linarith [le_max_right (0 : ℝ) (t₁ - δ / 2)]
      have hclose := (abs_lt.mp (Real.dist_eq _ _ ▸ hball hs_Icc hdist)).1
      exact not_le_of_gt hs_lt (csInf_le hE_bdd ⟨hs_Icc, j, by linarith⟩)
    have hbox_t₁ : ∀ s ∈ Icc (0 : ℝ) t₁, (fun z ↦ w z s) ∈ riemannBox wBar := fun s hs ↦ by
      rw [mem_riemannBox_iff]
      refine ⟨hslice_w s ⟨hs.1, hs.2.trans ht₁_Icc.2⟩, fun j ↦ ?_⟩
      rcases eq_or_lt_of_le hs.2 with rfl | hslt
      · exact hle_t₁ j
      · by_contra hgt; push Not at hgt
        exact not_le_of_gt hslt (csInf_le hE_bdd ⟨⟨hs.1, hslt.le.trans ht₁_Icc.2⟩, j, hgt.le⟩)
    have hcontr := (hcausal_step ht₁_Icc hbox_t₁ i₀).trans (hcausal_to_ν ht₁_Icc.1 i₀)
    linarith [hν_pos i₀]
  have hbox_T : ∀ s ∈ Icc (0 : ℝ) T, (fun z ↦ w z s) ∈ riemannBox wBar := fun s hs ↦
    mem_riemannBox_iff.mpr ⟨hslice_w s hs, fun i ↦ (hall_strict s hs i).le⟩
  intro t ht
  have hcausal_t : ∀ i : Fin 4,
      riemannSubsysNorm (fun z ↦ w z t) i ≤
        ((1 - Θ)⁻¹ *ᵥ (aDecayMatrix (fun j ↦ K j 0) lam 0 *ᵥ initSubsysNormVec w₀ +
          Bw *ᵥ causalInputVec R μ₁ μ₂ Gsrc H U X₀ t)) i :=
    hcausal_step ht fun s hs ↦ hbox_T s ⟨hs.1, hs.2.trans ht.2⟩
  have hν_t : ∀ i : Fin 4, riemannSubsysNorm (fun z ↦ w z t) i ≤ wBar i - ν i := fun i ↦
    (hcausal_t i).trans (hcausal_to_ν ht.1 i)
  refine ⟨mem_riemannStrictBox_iff.mpr ⟨hslice_w t ht, fun i ↦ by linarith [hν_t i, hν_pos i]⟩,
    hbox_T t ht, hν_t, hcausal_t, ?_⟩
  obtain ⟨_, _, hX_l1⟩ := R.lemma_friction_stability hμ₁_cont hμ₂_cont hμ₁_nonneg hgrowth
    hX0_cont' hv_cont hode ht
  have hvSup_wBar : sSup ((fun p : ℝ × ℝ ↦ |(w p.1 p.2 3 + w p.1 p.2 7) / 2|) ''
      (Icc 0 1 ×ˢ Icc 0 t)) ≤ riemannVelCoeff * wBar 3 :=
    csSup_le ⟨_, ⟨(0, 0), ⟨h0_Icc, ⟨le_rfl, ht.1⟩⟩, rfl⟩⟩ fun _ ⟨p, hp, hpe⟩ ↦ hpe ▸
      (abs_vel_le_riemannVelCoeff_mul_pair (w p.1 p.2)).trans (mul_le_mul_of_nonneg_left
        ((norm_riemannPair_le_riemannSubsysNorm (hslice_w p.2 ⟨hp.2.1, hp.2.2.trans ht.2⟩) 3
          hp.1).trans ((mem_riemannBox_iff.mp (hbox_T p.2 ⟨hp.2.1, hp.2.2.trans ht.2⟩)).2 3))
        (div_nonneg zero_le_one (sqrt_nonneg 2)))
  have hCX2_nn := (R.consts_nonneg hμ₁_cont hμ₂_cont hX₀_cont).2.2.2.2.2
  rw [jointStateL1Norm_def]
  refine csSup_le ⟨_, ⟨0, h0_Icc, rfl⟩⟩ fun _ ⟨z, hz, hze⟩ ↦ hze ▸ ?_
  have hX_z : (∑ k : FrBDIdx n₁ n₂, |X z t k|) ≤
      R.constCX1 μ₁ μ₂ X₀ + R.constCX2 μ₂ * riemannVelCoeff * wBar 3 := by
    rw [← hCX1_eq]
    exact (hX_l1 z hz).trans (add_le_add le_rfl
      ((mul_le_mul_of_nonneg_left hvSup_wBar hCX2_nn).trans_eq (mul_assoc _ _ _).symm))
  have hw_z : (∑ m : Fin 8, |w z t m|) ≤ 2 * √2 * ∑ i : Fin 4, wBar i := by
    have hequiv := riemannNorms_equiv (hslice_w t ht)
    have hl1 : (∑ m : Fin 8, |w z t m|) ≤ riemannFullL1Norm (fun ζ ↦ w ζ t) := by
      rw [riemannFullL1Norm_def]
      exact le_csSup (isCompact_Icc.image_of_continuousOn (continuousOn_finsetSum _ fun m _ ↦
        (continuousOn_pi.mp (hslice_w t ht) m).abs)).bddAbove ⟨z, hz, rfl⟩
    exact hl1.trans (hequiv.2.2.2.trans (mul_le_mul_of_nonneg_left (hequiv.2.1.trans
      (Finset.sum_le_sum fun i _ ↦ (mem_riemannBox_iff.mp (hbox_T t ht)).2 i)) (by positivity)))
  exact add_le_add hX_z hw_z

/-- **Uniform global boundedness and ISS estimates**: for **every** `R.ε ≥ 0`, there
exist uniform constants `Θ_X, Θ_w, γ, δ > 0` (independent of `Gsrc, H, U, X₀, w₀, X, w, tMax`)
establishing both the PDE exponential/input bound and the full coupled `(X, w)` state bound. -/
theorem thm_smallGain_uniform_iss {n₁ n₂ nU : ℕ}
    (R : KelvinVoigtRheology n₁ n₂) {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 < lam i)
    {μ₁ μ₂ : ℝ → ℝ} (hμ₁_cont : ContinuousOn μ₁ (Icc 0 1))
    (hμ₂_cont : ContinuousOn μ₂ (Icc 0 1))
    (hμ₁_nonneg : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ μ₁ z)
    (hgrowth : ∀ val, ∀ z ∈ Icc (0 : ℝ) 1, R.μ val z ≤ μ₁ z + μ₂ z * regAbs R.ε val)
    {wBar ψ0 φ0 φf : Fin 4 → ℝ} {ψ φ : Fin 4 → Fin 4 → ℝ} {η : Fin 4 → Fin 3 → ℝ}
    (hψ0_nn : ∀ i, 0 ≤ ψ0 i) (hψ_nn : ∀ i j, 0 ≤ ψ i j)
    (hφ0_nn : ∀ i, 0 ≤ φ0 i) (hφ_nn : ∀ i j, 0 ≤ φ i j) (hφf_nn : ∀ i, 0 ≤ φf i)
    (hη : IsEtaPartition η)
    (hρ : spectralRadius ℂ
      ((thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂)).map Complex.ofRealHom) < 1) :
    ∃ Θ_X > 0, ∃ Θ_w > 0, ∃ γ > 0, ∃ δ > 0,
      ∀ {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
        {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
        {U : ℝ → Fin nU → ℝ} {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ} {w₀ : ℝ → Fin 8 → ℝ}
        {X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ} {w : ℝ → ℝ → Fin 8 → ℝ} {tMax : ℝ≥0∞},
        (∀ Xv wv, ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
          wPos (Gsrc Xv wv z) i = wNeg (Gsrc Xv wv z) i) →
        ContinuousOn (fun z ↦ Gsrc 0 0 z) (Icc 0 1) →
        (∀ (Xp : ℝ → FrBDIdx n₁ n₂ → ℝ) (wp : ℝ → Fin 8 → ℝ),
          (∀ k, ContinuousOn (fun z ↦ Xp z k) (Icc 0 1)) →
          wp ∈ riemannBox wBar → ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
            ‖riemannPair (Gsrc (Xp z) (wp z) z) i‖ ≤
              φ0 i * riemannFullL2Norm (fun ζ ↦ Gsrc 0 0 ζ) +
              (∑ j : Fin 4, φ i j * riemannSubsysNorm wp j) +
              φf i * sSup ((fun ζ ↦ |Xp ζ (.inl ())|) '' Icc (0 : ℝ) 1)) →
        BddAbove ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Ici (0 : ℝ)) →
        (∀ (wp : ℝ → Fin 8 → ℝ) (u : Fin nU → ℝ),
          wp ∈ riemannBox wBar → ∀ i : Fin 4,
            ‖riemannPair (H (wPos (wp 1)) (wNeg (wp 0)) u) i‖ ≤
              ψ0 i * ‖WithLp.toLp 2 (H 0 0 u)‖ + ∑ j : Fin 4, ψ i j * riemannSubsysNorm wp j) →
        (∀ k, ContinuousOn (fun z ↦ X₀ z k) (Icc 0 1)) →
        ContinuousOn w₀ (Icc 0 1) →
        (∀ i : Fin 4,
          (aDecayMatrix (fun j ↦ repairedK lam j 0) lam 0 *ᵥ initSubsysNormVec w₀ +
            bGainMatrix (repairedK lam) ψ0 φ0 φf η *ᵥ
              globalInputVec R μ₁ μ₂ Gsrc H U X₀) i <
          ((1 - thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂)) *ᵥ wBar) i) →
        0 < tMax →
        IsGeneralisedSolutionBefore lam (frbdRiemannSource R) Gsrc H U X₀ w₀ X w tMax →
        ∀ T : ℝ, 0 ≤ T → ENNReal.ofReal T < tMax → ∀ t ∈ Icc (0 : ℝ) T,
          riemannFullL2Norm (fun z ↦ w z t) ≤
            Θ_w * riemannFullL2Norm w₀ * Real.exp (-δ * t) +
              γ * (R.constCf1 μ₁ μ₂ X₀ + riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) +
                sSup ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Icc (0 : ℝ) t)) ∧
          jointStateL1Norm (fun z ↦ X z t) (fun z ↦ w z t) ≤
            Θ_X * riemannFullL2Norm w₀ +
              γ * (R.constCX1 μ₁ μ₂ X₀ + R.constCf1 μ₁ μ₂ X₀ +
                riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) +
                sSup ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Icc (0 : ℝ) t)) := by
  obtain ⟨hη_pos, hK_nn, hΘ_nn, hBw_nn⟩ :=
    smallGain_matrices_nonneg R hlam hμ₂_cont hψ0_nn hψ_nn hφ0_nn hφ_nn hφf_nn hη
  let K := repairedK lam; let Θ := thetaMatrix K ψ φ φf η (R.constCf2 μ₂)
  let Bw := bGainMatrix K ψ0 φ0 φf η
  obtain ⟨_, hRes0⟩ :=
    (exists_neumann_resolvent_of_spectralRadius_lt_one hΘ_nn hρ).choose_spec.2.1 0
      ⟨le_rfl, (exists_neumann_resolvent_of_spectralRadius_lt_one hΘ_nn hρ).choose_spec.1.le⟩
  have hRes_nn : ∀ i j, 0 ≤ ((1 - Θ)⁻¹) i j := by simpa using hRes0.2.1
  set cCf1 := 2 * R.k₀ 0 / R.qfRate 0 * R.μMin
  have hcCf1_pos : 0 < cCf1 := by
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have := R.hk₀_pos 0 h0; have := R.qfRate_pos h0; have := R.hμMin_pos
    dsimp [cCf1]; positivity
  set Ci : Fin 4 → ℝ := fun i ↦
    ∑ j : Fin 4, ((1 - Θ)⁻¹) i j * (√2 * (max (wBar j) 0 / cCf1) + ∑ c : Fin 3, Bw j c)
  have hCi_nn : ∀ i, 0 ≤ Ci i := fun i ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hRes_nn i j) (add_nonneg (by positivity) (Finset.sum_nonneg fun c _ ↦ hBw_nn j c))
  have hCX2_nn := (R.consts_nonneg hμ₁_cont hμ₂_cont (X₀ := fun _ _ ↦ 0)
    fun _ ↦ continuousOn_const).2.2.2.2.2
  have hCv_nn : 0 ≤ riemannVelCoeff := div_nonneg zero_le_one (sqrt_nonneg 2)
  set γ := 1 + R.constCX2 μ₂ * riemannVelCoeff * Ci 3 + 2 * √2 * ∑ i : Fin 4, Ci i
  have hγ_pos : 0 < γ := by
    have : 0 ≤ R.constCX2 μ₂ * riemannVelCoeff * Ci 3 + 2 * √2 * ∑ i : Fin 4, Ci i :=
      add_nonneg (mul_nonneg (mul_nonneg hCX2_nn hCv_nn) (hCi_nn 3))
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hCi_nn i))
    dsimp [γ]; linarith
  refine ⟨1, one_pos, 1, one_pos, γ, hγ_pos, 1, one_pos, ?_⟩
  intro Gsrc H U X₀ w₀ X w tMax hG_symm hG0_cont hG_bound hH0_bdd hH_bound hX₀_cont hw₀_cont
    hmargin htMax hsol_before T hT hT_lt t ht
  obtain ⟨ν, _, hboot⟩ := thm_smallGain_bootstrap_and_box_invariance R hlam hμ₁_cont hμ₂_cont
    hμ₁_nonneg hgrowth hψ0_nn hψ_nn hφ0_nn hφ_nn hφf_nn hη hρ hG_symm hG0_cont hG_bound hH0_bdd
    hH_bound hX₀_cont hw₀_cont hmargin htMax hsol_before
  have hsol := hsol_before T hT hT_lt
  have h0_Icc : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hCf1_ge := (R.constCf1_pos_universal hμ₁_cont hμ₂_cont hgrowth hX₀_cont).2
  set Sin := R.constCf1 μ₁ μ₂ X₀ + riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) +
    sSup ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Icc (0 : ℝ) t)
  obtain ⟨hG0_nn, hH_sub_bdd, hHt_nn⟩ := input_bounds_nonneg hG0_cont hH0_bdd ht.1
  have hSin_nn : 0 ≤ Sin := by dsimp [Sin]; linarith [hcCf1_pos, hCf1_ge]
  have hW0_le_wBar : ∀ j : Fin 4, initSubsysNormVec w₀ j ≤ max (wBar j) 0 := fun j ↦ by
    have hw0_eq : ∀ z ∈ Icc (0 : ℝ) 1, w z 0 = w₀ z := fun z hz ↦ (hsol.init_eq hlam hT hz).2
    have heq_j : riemannSubsysNorm (fun z ↦ w z 0) j = initSubsysNormVec w₀ j := by
      rw [riemannSubsysNorm_def, initSubsysNormVec_apply, riemannSubsysNorm_def]
      exact congrArg sSup (Set.image_congr fun z hz ↦ by rw [hw0_eq z hz])
    exact (heq_j ▸ (mem_riemannBox_iff.mp (hboot T hT hT_lt 0 ⟨le_rfl, hT⟩).2.1).2 j).trans
      (le_max_left _ _)
  have hWi_le : ∀ s ∈ Icc (0 : ℝ) t, ∀ i : Fin 4,
      riemannSubsysNorm (fun z ↦ w z s) i ≤ Ci i * Sin := by
    intro s hs i
    have hcausal_s := (hboot T hT hT_lt s ⟨hs.1, hs.2.trans ht.2⟩).2.2.2.1 i
    refine hcausal_s.trans ?_
    dsimp [Ci]
    rw [mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hRes_nn i j)
    rw [Pi.add_apply, add_mul, aDecayMatrix_mulVec_apply, zero_div, Real.exp_zero, mul_one]
    have h1 : K j 0 * initSubsysNormVec w₀ j ≤ √2 * (max (wBar j) 0 / cCf1) * Sin := by
      have hcf_le : cCf1 ≤ Sin := by dsimp [Sin]; linarith
      have hwj : initSubsysNormVec w₀ j ≤ max (wBar j) 0 / cCf1 * Sin := by
        have := mul_le_mul_of_nonneg_left hcf_le (div_nonneg (le_max_right (wBar j) 0) hcCf1_pos.le)
        rw [div_mul_cancel₀ _ hcCf1_pos.ne'] at this
        exact (hW0_le_wBar j).trans this
      simpa [K, mul_assoc] using mul_le_mul_of_nonneg_left hwj (sqrt_nonneg 2)
    have h2 : (Bw *ᵥ causalInputVec R μ₁ μ₂ Gsrc H U X₀ s) j ≤ (∑ c : Fin 3, Bw j c) * Sin :=
      bw_causalInputVec_le R j hBw_nn (hcCf1_pos.le.trans hCf1_ge) hG0_nn hH_sub_bdd hHt_nn hs
    exact add_le_add h1 h2
  have hwt_cont := (mem_riemannBox_iff.mp (hboot T hT hT_lt t ht).2.1).1
  have hL2_wt : riemannFullL2Norm (fun z ↦ w z t) ≤ (∑ i : Fin 4, Ci i) * Sin := by
    rw [Finset.sum_mul]
    exact (riemannNorms_equiv hwt_cont).2.1.trans (Finset.sum_le_sum fun i _ ↦
      hWi_le t ⟨ht.1, le_rfl⟩ i)
  have hw0_nn : 0 ≤ riemannFullL2Norm w₀ :=
    (norm_nonneg _).trans (norm_toLp_le_riemannFullL2Norm hw₀_cont h0_Icc)
  constructor
  · have hγ_ge : ∑ i : Fin 4, Ci i ≤ γ := by
      have h12 : (1 : ℝ) ≤ 2 * √2 := by
        have : (1 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num); linarith
      dsimp [γ]
      nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hCi_nn i,
        mul_nonneg (mul_nonneg hCX2_nn hCv_nn) (hCi_nn 3)]
    have hmul := mul_le_mul_of_nonneg_right hγ_ge hSin_nn
    have hexp_nn : 0 ≤ 1 * riemannFullL2Norm w₀ * Real.exp (-1 * t) := by positivity
    linarith
  · have hCX1_nn := (R.consts_nonneg hμ₁_cont hμ₂_cont hX₀_cont).2.2.2.2.1
    have hjoint := jointStateL1Norm_le_of_w_bound R hlam hμ₁_cont hμ₂_cont hμ₁_nonneg hgrowth hT
      hX₀_cont hsol ht (fun s hs ↦ (mem_riemannBox_iff.mp
        (hboot T hT hT_lt s ⟨hs.1, hs.2.trans ht.2⟩).2.1).1)
      (fun s hs ↦ hWi_le s hs 3) hL2_wt
    have hγ_ge1 : 1 ≤ γ := by
      dsimp [γ]
      linarith [mul_nonneg (mul_nonneg hCX2_nn hCv_nn) (hCi_nn 3),
        mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * √2)
          (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hCi_nn i)]
    have hRHS : R.constCX1 μ₁ μ₂ X₀ + R.constCX2 μ₂ * riemannVelCoeff * (Ci 3 * Sin) +
          2 * √2 * ((∑ i : Fin 4, Ci i) * Sin) ≤
        γ * (R.constCX1 μ₁ μ₂ X₀ + Sin) := by
      dsimp [γ]; nlinarith
    dsimp [Sin] at hRHS
    have : (0 : ℝ) ≤ 1 * riemannFullL2Norm w₀ := mul_nonneg zero_le_one hw0_nn
    linarith [hjoint, hRHS]

/-- **Uniform sharp matrix exponential ISS estimate for `0 < R.ε`**: when `0 < R.ε`, there exist
`ε₀ > 0`, `ε ∈ (0, ε₀)`, `ϱ > 0`, and `δ > 0` (completely independent of `wBar, Gsrc, H, U, X₀, w₀,
X, w, tMax`) such that the exact componentwise Neumann-resolvent exponential ISS inequality holds on
`[0, tMax)`. -/
private theorem thm_smallGain_sharp_matrix_iss_of_eps_pos_core {n₁ n₂ nU : ℕ}
    (R : KelvinVoigtRheology n₁ n₂) (hε_pos : 0 < R.ε)
    {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 < lam i)
    {μ₁ μ₂ : ℝ → ℝ} (hμ₁_cont : ContinuousOn μ₁ (Icc 0 1))
    (hμ₂_cont : ContinuousOn μ₂ (Icc 0 1))
    (hμ₁_nonneg : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ μ₁ z)
    (hgrowth : ∀ val, ∀ z ∈ Icc (0 : ℝ) 1, R.μ val z ≤ μ₁ z + μ₂ z * regAbs R.ε val)
    {ψ0 φ0 φf : Fin 4 → ℝ} {ψ φ : Fin 4 → Fin 4 → ℝ} {η : Fin 4 → Fin 3 → ℝ}
    (hψ0_nn : ∀ i, 0 ≤ ψ0 i) (hψ_nn : ∀ i j, 0 ≤ ψ i j)
    (hφ0_nn : ∀ i, 0 ≤ φ0 i) (hφ_nn : ∀ i j, 0 ≤ φ i j) (hφf_nn : ∀ i, 0 ≤ φf i)
    (hη : IsEtaPartition η)
    (hρ : spectralRadius ℂ
      ((thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂)).map Complex.ofRealHom) < 1) :
    ∃ ε₀ > 0, ∃ ε ∈ Ioo (0 : ℝ) ε₀, ∃ ϱ > 0, ∃ δ > 0,
      (∀ i j, 0 ≤ ((1 - (1 + ε) •
        thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂))⁻¹) i j) ∧
      ∀ {wBar : Fin 4 → ℝ}
        {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
        {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
        {U : ℝ → Fin nU → ℝ} {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ} {w₀ : ℝ → Fin 8 → ℝ}
        {X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ} {w : ℝ → ℝ → Fin 8 → ℝ} {tMax : ℝ≥0∞},
        (∀ Xv wv, ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
          wPos (Gsrc Xv wv z) i = wNeg (Gsrc Xv wv z) i) →
        ContinuousOn (fun z ↦ Gsrc 0 0 z) (Icc 0 1) →
        (∀ (Xp : ℝ → FrBDIdx n₁ n₂ → ℝ) (wp : ℝ → Fin 8 → ℝ),
          (∀ k, ContinuousOn (fun z ↦ Xp z k) (Icc 0 1)) →
          wp ∈ riemannBox wBar → ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
            ‖riemannPair (Gsrc (Xp z) (wp z) z) i‖ ≤
              φ0 i * riemannFullL2Norm (fun ζ ↦ Gsrc 0 0 ζ) +
              (∑ j : Fin 4, φ i j * riemannSubsysNorm wp j) +
              φf i * sSup ((fun ζ ↦ |Xp ζ (.inl ())|) '' Icc (0 : ℝ) 1)) →
        BddAbove ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Ici (0 : ℝ)) →
        (∀ (wp : ℝ → Fin 8 → ℝ) (u : Fin nU → ℝ),
          wp ∈ riemannBox wBar → ∀ i : Fin 4,
            ‖riemannPair (H (wPos (wp 1)) (wNeg (wp 0)) u) i‖ ≤
              ψ0 i * ‖WithLp.toLp 2 (H 0 0 u)‖ + ∑ j : Fin 4, ψ i j * riemannSubsysNorm wp j) →
        (∀ k, ContinuousOn (fun z ↦ X₀ z k) (Icc 0 1)) →
        ContinuousOn w₀ (Icc 0 1) →
        (∀ i : Fin 4,
          (aDecayMatrix (fun j ↦ repairedK lam j 0) lam 0 *ᵥ initSubsysNormVec w₀ +
            bGainMatrix (repairedK lam) ψ0 φ0 φf η *ᵥ
              globalInputVec R μ₁ μ₂ Gsrc H U X₀) i <
          ((1 - thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂)) *ᵥ wBar) i) →
        0 < tMax →
        IsGeneralisedSolutionBefore lam (frbdRiemannSource R) Gsrc H U X₀ w₀ X w tMax →
        ∀ T : ℝ, 0 ≤ T → ENNReal.ofReal T < tMax → ∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin 4,
          riemannSubsysNorm (fun z ↦ w z t) i ≤
            (((1 - (1 + ε) • thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂))⁻¹) *ᵥ
              (Real.exp (-δ * t) •
                  (aDecayMatrix (fun j ↦ repairedK lam j 0) lam ϱ *ᵥ initSubsysNormVec w₀) +
                (1 + ε) • (bGainMatrix (repairedK lam) ψ0 φ0 φf η *ᵥ
                  causalInputVec R μ₁ μ₂ Gsrc H U X₀ t))) i := by
  set K := repairedK lam
  set Θ := thetaMatrix K ψ φ φf η (R.constCf2 μ₂)
  obtain ⟨_, _, hΘ_nn⟩ :
      (∀ i j, 0 < η i j) ∧ (∀ i j, 0 ≤ K i j) ∧ (∀ i j, 0 ≤ Θ i j) :=
    repairedK_and_thetaMatrix_nonneg R hlam hμ₂_cont hψ_nn hφ_nn hφf_nn hη
  obtain ⟨ε₀, hε₀, hRes, _⟩ := exists_neumann_resolvent_of_spectralRadius_lt_one hΘ_nn hρ
  set ε := ε₀ / 2
  have hε_gt : 0 < ε := half_pos hε₀
  have hε_lt : ε < ε₀ := half_lt_self hε₀
  obtain ⟨hUnit_ε, _, hRes_nn, _⟩ := hRes ε ⟨hε_gt.le, hε_lt.le⟩
  set εSub := Real.sqrt (1 + ε) - 1
  have hεSub_pos : 0 < εSub := sub_pos.mpr (Real.lt_sqrt_of_sq_lt (by linarith))
  have hprod_ε : (1 + εSub) * (1 + εSub) = 1 + ε := by
    dsimp [εSub]; ring_nf; rw [Real.sq_sqrt (by linarith)]
  obtain ⟨κf, hκf_pos, hsharp⟩ := R.lemma_friction_sharp_fading_memory_of_eps_pos_global
    hε_pos hεSub_pos hμ₁_cont hμ₂_cont hμ₁_nonneg hgrowth
  set δChar := Finset.univ.inf' Finset.univ_nonempty fun i : Fin 4 ↦ lam i * Real.log (1 + εSub)
  have hδChar_pos : 0 < δChar := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
    mul_pos (hlam i) (Real.log_pos (by linarith))
  set δ := min (1 : ℝ) (min κf δChar)
  have hδ_pos : 0 < δ := lt_min one_pos (lt_min hκf_pos hδChar_pos)
  refine ⟨ε₀, hε₀, ε, ⟨hε_gt, hε_lt⟩, 1, one_pos, δ, hδ_pos, hRes_nn, ?_⟩
  intro wBar Gsrc H U X₀ w₀ X w tMax hG_symm hG0_cont hG_bound hH0_bdd hH_bound hX₀_cont hw₀_cont
    hmargin htMax hsol_before T hT hT_lt t ht i
  obtain ⟨_, _, hboot⟩ := thm_smallGain_bootstrap_and_box_invariance R hlam hμ₁_cont hμ₂_cont
    hμ₁_nonneg hgrowth hψ0_nn hψ_nn hφ0_nn hφ_nn hφf_nn hη hρ hG_symm hG0_cont hG_bound hH0_bdd
    hH_bound hX₀_cont hw₀_cont hmargin htMax hsol_before
  have hsol := hsol_before T hT hT_lt
  have hbox_T : ∀ s ∈ Icc (0 : ℝ) T, (fun z ↦ w z s) ∈ riemannBox wBar := fun s hs ↦
    (hboot T hT hT_lt s hs).2.1
  have hX0_eq : ∀ z ∈ Icc (0 : ℝ) 1, X z 0 = X₀ z := fun z hz ↦ (hsol.init_eq hlam hT hz).1
  have hCf1_eq : R.constCf1 μ₁ μ₂ (fun ζ ↦ X ζ 0) = R.constCf1 μ₁ μ₂ X₀ :=
    congrArg sSup (Set.image_congr fun z hz ↦ by dsimp only; rw [hX0_eq z hz])
  have hX0_cont' : ∀ k, ContinuousOn (fun z ↦ X z 0 k) (Icc 0 1) := fun k ↦
    (hX₀_cont k).congr fun z hz ↦ congr_fun (hX0_eq z hz) k
  have hexp_c : ∀ j : Fin 4, Real.exp (δ / lam j) ≤ 1 + εSub := fun j ↦ by
    have hd : δ ≤ lam j * Real.log (1 + εSub) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j)))
    exact (Real.exp_le_exp.mpr ((div_le_iff₀ (hlam j)).mpr (by linarith))).trans_eq
      (Real.exp_log (by linarith))
  exact smallGain_resolvent_bound_on_box R hlam hμ₁_cont hμ₂_cont hψ0_nn hψ_nn hφ0_nn hφ_nn
    hφf_nn hη hG_symm hG0_cont hG_bound hH0_bdd hH_bound hX₀_cont hw₀_cont hsol ht
    (fun s hs ↦ hbox_T s ⟨hs.1, hs.2.trans ht.2⟩) hδ_pos.le (min_le_left _ _) hεSub_pos.le
    hεSub_pos.le hprod_ε hexp_c hUnit_ε hRes_nn
    (fun z hz s hs ↦ by
      have hsol_s := hsol.mono (hs.2.trans ht.2)
      have hv_cont_s : ContinuousOn (Function.uncurry fun ζ u ↦ (w ζ u 3 + w ζ u 7) / 2)
          (Icc 0 1 ×ˢ Icc 0 s) := ((hsol_s.cont_w 3).add (hsol_s.cont_w 7)).div_const 2
      have hfs := hsharp ⟨hδ_pos, (min_le_right _ _).trans (min_le_left _ _)⟩ hX0_cont' hv_cont_s
        (R.isFrBDODESolution_of_isGeneralisedSolutionOn hsol_s) z hz s ⟨hs.1, le_rfl⟩
      have hW3_bdd :
          BddAbove ((fun u ↦ Real.exp (δ * u) * riemannSubsysNorm (fun ζ ↦ w ζ u) 3) '' Icc 0 t) :=
        ⟨Real.exp (δ * t) * max (wBar 3) 0, fun _ ⟨u, hu, hue⟩ ↦ hue ▸ mul_le_mul
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 hδ_pos.le))
          (((mem_riemannBox_iff.mp (hbox_T u ⟨hu.1, hu.2.trans ht.2⟩)).2 3).trans
            (le_max_left _ _))
          (riemannSubsysNorm_nonneg _ _) (Real.exp_nonneg _)⟩
      have hv_exp_sup : sSup ((fun p : ℝ × ℝ ↦
            Real.exp (δ * p.2) * |(w p.1 p.2 3 + w p.1 p.2 7) / 2|) ''
            (Icc (0 : ℝ) 1 ×ˢ Icc 0 s)) ≤
          riemannVelCoeff * sSup ((fun u ↦
            Real.exp (δ * u) * riemannSubsysNorm (fun ζ ↦ w ζ u) 3) '' Icc 0 t) :=
        csSup_le ⟨_, ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, hs.1⟩⟩, rfl⟩⟩
          fun _ ⟨p, hp, hpe⟩ ↦ hpe ▸ by
            have hut : p.2 ∈ Icc (0 : ℝ) t := ⟨hp.2.1, hp.2.2.trans hs.2⟩
            have huT : p.2 ∈ Icc (0 : ℝ) T := ⟨hut.1, hut.2.trans ht.2⟩
            have h1 := mul_le_mul_of_nonneg_left (abs_vel_le_riemannVelCoeff_mul_pair (w p.1 p.2))
              (Real.exp_nonneg (δ * p.2))
            have h2 : Real.exp (δ * p.2) * (riemannVelCoeff * ‖riemannPair (w p.1 p.2) 3‖) =
                riemannVelCoeff * (Real.exp (δ * p.2) * ‖riemannPair (w p.1 p.2) 3‖) := by ring
            have h3 := mul_le_mul_of_nonneg_left
              (norm_riemannPair_le_riemannSubsysNorm
                (mem_riemannBox_iff.mp (hbox_T p.2 huT)).1 3 hp.1)
              (Real.exp_nonneg (δ * p.2))
            have h4 := h3.trans (le_csSup hW3_bdd ⟨p.2, hut, rfl⟩)
            have hCv_nn : 0 ≤ riemannVelCoeff := div_nonneg zero_le_one (sqrt_nonneg 2)
            have h5 := mul_le_mul_of_nonneg_left h4 hCv_nn
            exact h1.trans (h2.trans_le h5)
      have hexp_st : Real.exp (δ * s) ≤ Real.exp (δ * t) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hδ_pos.le)
      have hCf1_nn := (R.consts_nonneg hμ₁_cont hμ₂_cont hX₀_cont).2.2.1
      have hCf2_nn := (R.constCf2_pos hμ₂_cont).le
      rw [hCf1_eq] at hfs
      exact hfs.trans (add_le_add
        (mul_le_mul_of_nonneg_left hexp_st (by positivity))
        ((mul_le_mul_of_nonneg_left hv_exp_sup (by positivity)).trans_eq (by ring)))) i

/-- **Uniform sharp matrix exponential ISS estimate for `0 < R.ε`**: when `0 < R.ε`, there exist
`ε₀ > 0`, `ε ∈ (0, ε₀)`, `ϱ > 0`, and `δ > 0` (completely independent of `wBar, Gsrc, H, U, X₀, w₀,
X, w, tMax`) such that the exact componentwise Neumann-resolvent exponential ISS inequality holds on
`[0, tMax)`. -/
theorem thm_smallGain_sharp_matrix_iss_of_eps_pos_uniform {n₁ n₂ nU : ℕ}
    (R : KelvinVoigtRheology n₁ n₂) (hε_pos : 0 < R.ε)
    {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 < lam i)
    {μ₁ μ₂ : ℝ → ℝ} (hμ₁_cont : ContinuousOn μ₁ (Icc 0 1))
    (hμ₂_cont : ContinuousOn μ₂ (Icc 0 1))
    (hμ₁_nonneg : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ μ₁ z)
    (hgrowth : ∀ val, ∀ z ∈ Icc (0 : ℝ) 1, R.μ val z ≤ μ₁ z + μ₂ z * regAbs R.ε val)
    {ψ0 φ0 φf : Fin 4 → ℝ} {ψ φ : Fin 4 → Fin 4 → ℝ} {η : Fin 4 → Fin 3 → ℝ}
    (hψ0_nn : ∀ i, 0 ≤ ψ0 i) (hψ_nn : ∀ i j, 0 ≤ ψ i j)
    (hφ0_nn : ∀ i, 0 ≤ φ0 i) (hφ_nn : ∀ i j, 0 ≤ φ i j) (hφf_nn : ∀ i, 0 ≤ φf i)
    (hη : IsEtaPartition η)
    (hρ : spectralRadius ℂ
      ((thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂)).map Complex.ofRealHom) < 1) :
    ∃ ε₀ > 0, ∃ ε ∈ Ioo (0 : ℝ) ε₀, ∃ ϱ > 0, ∃ δ > 0,
      ∀ {wBar : Fin 4 → ℝ}
        {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
        {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
        {U : ℝ → Fin nU → ℝ} {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ} {w₀ : ℝ → Fin 8 → ℝ}
        {X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ} {w : ℝ → ℝ → Fin 8 → ℝ} {tMax : ℝ≥0∞},
        (∀ Xv wv, ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
          wPos (Gsrc Xv wv z) i = wNeg (Gsrc Xv wv z) i) →
        ContinuousOn (fun z ↦ Gsrc 0 0 z) (Icc 0 1) →
        (∀ (Xp : ℝ → FrBDIdx n₁ n₂ → ℝ) (wp : ℝ → Fin 8 → ℝ),
          (∀ k, ContinuousOn (fun z ↦ Xp z k) (Icc 0 1)) →
          wp ∈ riemannBox wBar → ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
            ‖riemannPair (Gsrc (Xp z) (wp z) z) i‖ ≤
              φ0 i * riemannFullL2Norm (fun ζ ↦ Gsrc 0 0 ζ) +
              (∑ j : Fin 4, φ i j * riemannSubsysNorm wp j) +
              φf i * sSup ((fun ζ ↦ |Xp ζ (.inl ())|) '' Icc (0 : ℝ) 1)) →
        BddAbove ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Ici (0 : ℝ)) →
        (∀ (wp : ℝ → Fin 8 → ℝ) (u : Fin nU → ℝ),
          wp ∈ riemannBox wBar → ∀ i : Fin 4,
            ‖riemannPair (H (wPos (wp 1)) (wNeg (wp 0)) u) i‖ ≤
              ψ0 i * ‖WithLp.toLp 2 (H 0 0 u)‖ + ∑ j : Fin 4, ψ i j * riemannSubsysNorm wp j) →
        (∀ k, ContinuousOn (fun z ↦ X₀ z k) (Icc 0 1)) →
        ContinuousOn w₀ (Icc 0 1) →
        (∀ i : Fin 4,
          (aDecayMatrix (fun j ↦ repairedK lam j 0) lam 0 *ᵥ initSubsysNormVec w₀ +
            bGainMatrix (repairedK lam) ψ0 φ0 φf η *ᵥ
              globalInputVec R μ₁ μ₂ Gsrc H U X₀) i <
          ((1 - thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂)) *ᵥ wBar) i) →
        0 < tMax →
        IsGeneralisedSolutionBefore lam (frbdRiemannSource R) Gsrc H U X₀ w₀ X w tMax →
        ∀ T : ℝ, 0 ≤ T → ENNReal.ofReal T < tMax → ∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin 4,
          riemannSubsysNorm (fun z ↦ w z t) i ≤
            (((1 - (1 + ε) • thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂))⁻¹) *ᵥ
              (Real.exp (-δ * t) •
                  (aDecayMatrix (fun j ↦ repairedK lam j 0) lam ϱ *ᵥ initSubsysNormVec w₀) +
                (1 + ε) • (bGainMatrix (repairedK lam) ψ0 φ0 φf η *ᵥ
                  causalInputVec R μ₁ μ₂ Gsrc H U X₀ t))) i := by
  obtain ⟨ε₀, hε₀, ε, hε, ϱ, hϱ, δ, hδ, _, hunif⟩ :=
    thm_smallGain_sharp_matrix_iss_of_eps_pos_core R hε_pos hlam hμ₁_cont hμ₂_cont hμ₁_nonneg
      hgrowth hψ0_nn hψ_nn hφ0_nn hφ_nn hφf_nn hη hρ
  exact ⟨ε₀, hε₀, ε, hε, ϱ, hϱ, δ, hδ, hunif⟩

/-- **Sharp matrix exponential ISS estimate for `0 < R.ε`**: when
`0 < R.ε`, there exist `ε₀ > 0`, `ε ∈ (0, ε₀)`, `ϱ > 0`, and `δ > 0` (independent of `tMax`) such
that the exact componentwise Neumann-resolvent exponential ISS inequality holds on `[0, tMax)`. -/
theorem thm_smallGain_sharp_matrix_iss_of_eps_pos {n₁ n₂ nU : ℕ}
    (R : KelvinVoigtRheology n₁ n₂) (hε_pos : 0 < R.ε)
    {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 < lam i)
    {μ₁ μ₂ : ℝ → ℝ} (hμ₁_cont : ContinuousOn μ₁ (Icc 0 1))
    (hμ₂_cont : ContinuousOn μ₂ (Icc 0 1))
    (hμ₁_nonneg : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ μ₁ z)
    (hgrowth : ∀ val, ∀ z ∈ Icc (0 : ℝ) 1, R.μ val z ≤ μ₁ z + μ₂ z * regAbs R.ε val)
    {wBar ψ0 φ0 φf : Fin 4 → ℝ} {ψ φ : Fin 4 → Fin 4 → ℝ} {η : Fin 4 → Fin 3 → ℝ}
    {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
    {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
    {U : ℝ → Fin nU → ℝ} {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ} {w₀ : ℝ → Fin 8 → ℝ}
    {X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ} {w : ℝ → ℝ → Fin 8 → ℝ} {tMax : ℝ≥0∞}
    (hψ0_nn : ∀ i, 0 ≤ ψ0 i) (hψ_nn : ∀ i j, 0 ≤ ψ i j)
    (hφ0_nn : ∀ i, 0 ≤ φ0 i) (hφ_nn : ∀ i j, 0 ≤ φ i j) (hφf_nn : ∀ i, 0 ≤ φf i)
    (hη : IsEtaPartition η)
    (hρ : spectralRadius ℂ
      ((thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂)).map Complex.ofRealHom) < 1)
    (hG_symm : ∀ Xv wv, ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
      wPos (Gsrc Xv wv z) i = wNeg (Gsrc Xv wv z) i)
    (hG0_cont : ContinuousOn (fun z ↦ Gsrc 0 0 z) (Icc 0 1))
    (hG_bound : ∀ (Xp : ℝ → FrBDIdx n₁ n₂ → ℝ) (wp : ℝ → Fin 8 → ℝ),
      (∀ k, ContinuousOn (fun z ↦ Xp z k) (Icc 0 1)) →
      wp ∈ riemannBox wBar → ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
        ‖riemannPair (Gsrc (Xp z) (wp z) z) i‖ ≤
          φ0 i * riemannFullL2Norm (fun ζ ↦ Gsrc 0 0 ζ) +
          (∑ j : Fin 4, φ i j * riemannSubsysNorm wp j) +
          φf i * sSup ((fun ζ ↦ |Xp ζ (.inl ())|) '' Icc (0 : ℝ) 1))
    (hH0_bdd : BddAbove ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Ici (0 : ℝ)))
    (hH_bound : ∀ (wp : ℝ → Fin 8 → ℝ) (u : Fin nU → ℝ),
      wp ∈ riemannBox wBar → ∀ i : Fin 4,
        ‖riemannPair (H (wPos (wp 1)) (wNeg (wp 0)) u) i‖ ≤
          ψ0 i * ‖WithLp.toLp 2 (H 0 0 u)‖ + ∑ j : Fin 4, ψ i j * riemannSubsysNorm wp j)
    (hX₀_cont : ∀ k, ContinuousOn (fun z ↦ X₀ z k) (Icc 0 1))
    (hw₀_cont : ContinuousOn w₀ (Icc 0 1))
    (hmargin : ∀ i : Fin 4,
      (aDecayMatrix (fun j ↦ repairedK lam j 0) lam 0 *ᵥ initSubsysNormVec w₀ +
        bGainMatrix (repairedK lam) ψ0 φ0 φf η *ᵥ
          globalInputVec R μ₁ μ₂ Gsrc H U X₀) i <
      ((1 - thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂)) *ᵥ wBar) i)
    (htMax : 0 < tMax)
    (hsol_before : IsGeneralisedSolutionBefore lam (frbdRiemannSource R) Gsrc H U X₀ w₀ X w tMax) :
    ∃ ε₀ > 0, ∃ ε ∈ Ioo (0 : ℝ) ε₀, ∃ ϱ > 0, ∃ δ > 0,
      ∀ T : ℝ, 0 ≤ T → ENNReal.ofReal T < tMax → ∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin 4,
        riemannSubsysNorm (fun z ↦ w z t) i ≤
          (((1 - (1 + ε) • thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂))⁻¹) *ᵥ
            (Real.exp (-δ * t) •
                (aDecayMatrix (fun j ↦ repairedK lam j 0) lam ϱ *ᵥ initSubsysNormVec w₀) +
              (1 + ε) • (bGainMatrix (repairedK lam) ψ0 φ0 φf η *ᵥ
                causalInputVec R μ₁ μ₂ Gsrc H U X₀ t))) i := by
  obtain ⟨ε₀, hε₀, ε, hε, ϱ, hϱ, δ, hδ, hunif⟩ :=
    thm_smallGain_sharp_matrix_iss_of_eps_pos_uniform R hε_pos hlam hμ₁_cont hμ₂_cont hμ₁_nonneg
      hgrowth hψ0_nn hψ_nn hφ0_nn hφ_nn hφf_nn hη hρ
  exact ⟨ε₀, hε₀, ε, hε, ϱ, hϱ, δ, hδ,
    hunif hG_symm hG0_cont hG_bound hH0_bdd hH_bound hX₀_cont hw₀_cont hmargin htMax hsol_before⟩

/-- **Box-independent global ISS estimate for `0 < R.ε`**: when `0 < R.ε`, there exist uniform
constants `Θ_X, Θ_w, γ, δ > 0` (independent of `wBar, Gsrc, H, U, X₀, w₀, X, w, tMax`) establishing
both Eqs. (57a) and (57b). -/
theorem thm_smallGain_uniform_iss_of_eps_pos {n₁ n₂ nU : ℕ}
    (R : KelvinVoigtRheology n₁ n₂) (hε_pos : 0 < R.ε)
    {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 < lam i)
    {μ₁ μ₂ : ℝ → ℝ} (hμ₁_cont : ContinuousOn μ₁ (Icc 0 1))
    (hμ₂_cont : ContinuousOn μ₂ (Icc 0 1))
    (hμ₁_nonneg : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ μ₁ z)
    (hgrowth : ∀ val, ∀ z ∈ Icc (0 : ℝ) 1, R.μ val z ≤ μ₁ z + μ₂ z * regAbs R.ε val)
    {ψ0 φ0 φf : Fin 4 → ℝ} {ψ φ : Fin 4 → Fin 4 → ℝ} {η : Fin 4 → Fin 3 → ℝ}
    (hψ0_nn : ∀ i, 0 ≤ ψ0 i) (hψ_nn : ∀ i j, 0 ≤ ψ i j)
    (hφ0_nn : ∀ i, 0 ≤ φ0 i) (hφ_nn : ∀ i j, 0 ≤ φ i j) (hφf_nn : ∀ i, 0 ≤ φf i)
    (hη : IsEtaPartition η)
    (hρ : spectralRadius ℂ
      ((thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂)).map Complex.ofRealHom) < 1) :
    ∃ Θ_X > 0, ∃ Θ_w > 0, ∃ γ > 0, ∃ δ > 0,
      ∀ {wBar : Fin 4 → ℝ}
        {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
        {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
        {U : ℝ → Fin nU → ℝ} {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ} {w₀ : ℝ → Fin 8 → ℝ}
        {X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ} {w : ℝ → ℝ → Fin 8 → ℝ} {tMax : ℝ≥0∞},
        (∀ Xv wv, ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
          wPos (Gsrc Xv wv z) i = wNeg (Gsrc Xv wv z) i) →
        ContinuousOn (fun z ↦ Gsrc 0 0 z) (Icc 0 1) →
        (∀ (Xp : ℝ → FrBDIdx n₁ n₂ → ℝ) (wp : ℝ → Fin 8 → ℝ),
          (∀ k, ContinuousOn (fun z ↦ Xp z k) (Icc 0 1)) →
          wp ∈ riemannBox wBar → ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
            ‖riemannPair (Gsrc (Xp z) (wp z) z) i‖ ≤
              φ0 i * riemannFullL2Norm (fun ζ ↦ Gsrc 0 0 ζ) +
              (∑ j : Fin 4, φ i j * riemannSubsysNorm wp j) +
              φf i * sSup ((fun ζ ↦ |Xp ζ (.inl ())|) '' Icc (0 : ℝ) 1)) →
        BddAbove ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Ici (0 : ℝ)) →
        (∀ (wp : ℝ → Fin 8 → ℝ) (u : Fin nU → ℝ),
          wp ∈ riemannBox wBar → ∀ i : Fin 4,
            ‖riemannPair (H (wPos (wp 1)) (wNeg (wp 0)) u) i‖ ≤
              ψ0 i * ‖WithLp.toLp 2 (H 0 0 u)‖ + ∑ j : Fin 4, ψ i j * riemannSubsysNorm wp j) →
        (∀ k, ContinuousOn (fun z ↦ X₀ z k) (Icc 0 1)) →
        ContinuousOn w₀ (Icc 0 1) →
        (∀ i : Fin 4,
          (aDecayMatrix (fun j ↦ repairedK lam j 0) lam 0 *ᵥ initSubsysNormVec w₀ +
            bGainMatrix (repairedK lam) ψ0 φ0 φf η *ᵥ
              globalInputVec R μ₁ μ₂ Gsrc H U X₀) i <
          ((1 - thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂)) *ᵥ wBar) i) →
        0 < tMax →
        IsGeneralisedSolutionBefore lam (frbdRiemannSource R) Gsrc H U X₀ w₀ X w tMax →
        ∀ T : ℝ, 0 ≤ T → ENNReal.ofReal T < tMax → ∀ t ∈ Icc (0 : ℝ) T,
          riemannFullL2Norm (fun z ↦ w z t) ≤
            Θ_w * riemannFullL2Norm w₀ * Real.exp (-δ * t) +
              γ * (R.constCf1 μ₁ μ₂ X₀ + riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) +
                sSup ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Icc (0 : ℝ) t)) ∧
          jointStateL1Norm (fun z ↦ X z t) (fun z ↦ w z t) ≤
            Θ_X * riemannFullL2Norm w₀ +
              γ * (R.constCX1 μ₁ μ₂ X₀ + R.constCf1 μ₁ μ₂ X₀ +
                riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) +
                sSup ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Icc (0 : ℝ) t)) := by
  obtain ⟨hη_pos, hK_nn, hΘ_nn, hBw_nn⟩ :=
    smallGain_matrices_nonneg R hlam hμ₂_cont hψ0_nn hψ_nn hφ0_nn hφ_nn hφf_nn hη
  let K := repairedK lam; let Θ := thetaMatrix K ψ φ φf η (R.constCf2 μ₂)
  let Bw := bGainMatrix K ψ0 φ0 φf η
  obtain ⟨ε₀, hε₀, ε, hε_Ioo, ϱ, hϱ, δ, hδ_pos, hRes_nn, hsharp_unif⟩ :=
    thm_smallGain_sharp_matrix_iss_of_eps_pos_core R hε_pos hlam hμ₁_cont hμ₂_cont hμ₁_nonneg
      hgrowth hψ0_nn hψ_nn hφ0_nn hφ_nn hφf_nn hη hρ
  set cInit : Fin 4 → ℝ := fun i ↦
    ∑ j : Fin 4, ((1 - (1 + ε) • Θ)⁻¹) i j * (√2 * Real.exp (ϱ / lam j))
  set cIn : Fin 4 → ℝ := fun i ↦
    (1 + ε) * ∑ j : Fin 4, ((1 - (1 + ε) • Θ)⁻¹) i j * ∑ c : Fin 3, Bw j c
  have hcInit_nn : ∀ i, 0 ≤ cInit i := fun i ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hRes_nn i j) (by positivity)
  have hcIn_nn : ∀ i, 0 ≤ cIn i := fun i ↦ mul_nonneg (by linarith [hε_Ioo.1]) <|
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hRes_nn i j)
      (Finset.sum_nonneg fun c _ ↦ hBw_nn j c)
  set Θ_w : ℝ := 1 + ∑ i : Fin 4, cInit i
  set γ_w : ℝ := ∑ i : Fin 4, cIn i
  have hΘw_pos : 0 < Θ_w := by
    have : 0 ≤ ∑ i : Fin 4, cInit i := Finset.sum_nonneg fun i _ ↦ hcInit_nn i
    dsimp [Θ_w]; linarith
  have hγw_nn : 0 ≤ γ_w := Finset.sum_nonneg fun i _ ↦ hcIn_nn i
  have hCX2_nn := (R.consts_nonneg hμ₁_cont hμ₂_cont (X₀ := fun _ _ ↦ 0)
    fun _ ↦ continuousOn_const).2.2.2.2.2
  have hCv_nn : 0 ≤ riemannVelCoeff := div_nonneg zero_le_one (sqrt_nonneg 2)
  set Θ_X : ℝ := 1 + R.constCX2 μ₂ * riemannVelCoeff * cInit 3 + 2 * √2 * Θ_w
  set γ : ℝ := 1 + γ_w + R.constCX2 μ₂ * riemannVelCoeff * cIn 3 + 2 * √2 * γ_w
  have hΘX_pos : 0 < Θ_X := by
    have : 0 ≤ R.constCX2 μ₂ * riemannVelCoeff * cInit 3 + 2 * √2 * Θ_w :=
      add_nonneg (mul_nonneg (mul_nonneg hCX2_nn hCv_nn) (hcInit_nn 3)) (by positivity)
    dsimp [Θ_X]; linarith
  have hγ_pos : 0 < γ := by
    have : 0 ≤ γ_w + R.constCX2 μ₂ * riemannVelCoeff * cIn 3 + 2 * √2 * γ_w :=
      add_nonneg (add_nonneg hγw_nn (mul_nonneg (mul_nonneg hCX2_nn hCv_nn) (hcIn_nn 3)))
        (by positivity)
    dsimp [γ]; linarith
  refine ⟨Θ_X, hΘX_pos, Θ_w, hΘw_pos, γ, hγ_pos, δ, hδ_pos, ?_⟩
  intro wBar Gsrc H U X₀ w₀ X w tMax hG_symm hG0_cont hG_bound hH0_bdd hH_bound hX₀_cont hw₀_cont
    hmargin htMax hsol_before T hT hT_lt t ht
  obtain ⟨_, _, hboot⟩ := thm_smallGain_bootstrap_and_box_invariance R hlam hμ₁_cont hμ₂_cont
    hμ₁_nonneg hgrowth hψ0_nn hψ_nn hφ0_nn hφ_nn hφf_nn hη hρ hG_symm hG0_cont hG_bound hH0_bdd
    hH_bound hX₀_cont hw₀_cont hmargin htMax hsol_before
  have hsol := hsol_before T hT hT_lt
  have h0_Icc : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hCf1_nn := (R.consts_nonneg hμ₁_cont hμ₂_cont hX₀_cont).2.2.1
  obtain ⟨hG0_nn, hH_sub_bdd, hHt_nn⟩ := input_bounds_nonneg hG0_cont hH0_bdd ht.1
  set Sin := R.constCf1 μ₁ μ₂ X₀ + riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) +
    sSup ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Icc (0 : ℝ) t)
  have hSin_nn : 0 ≤ Sin := add_nonneg (add_nonneg hCf1_nn hG0_nn) hHt_nn
  have hw0_equiv := riemannNorms_equiv hw₀_cont
  have hw0_nn : 0 ≤ riemannFullL2Norm w₀ :=
    (norm_nonneg _).trans (norm_toLp_le_riemannFullL2Norm hw₀_cont h0_Icc)
  have hSub_le : ∀ s ∈ Icc (0 : ℝ) t, ∀ i : Fin 4,
      riemannSubsysNorm (fun z ↦ w z s) i ≤
        cInit i * riemannFullL2Norm w₀ * Real.exp (-δ * s) + cIn i * Sin := by
    intro s hs i
    have hmat := hsharp_unif hG_symm hG0_cont hG_bound hH0_bdd hH_bound hX₀_cont hw₀_cont hmargin
      htMax hsol_before T hT hT_lt s ⟨hs.1, hs.2.trans ht.2⟩ i
    refine hmat.trans ?_
    rw [mulVec, dotProduct]
    have hsplit : ∀ j : Fin 4,
        ((1 - (1 + ε) • Θ)⁻¹) i j *
          (Real.exp (-δ * s) • (aDecayMatrix (fun l ↦ K l 0) lam ϱ *ᵥ initSubsysNormVec w₀) +
            (1 + ε) • (Bw *ᵥ causalInputVec R μ₁ μ₂ Gsrc H U X₀ s)) j ≤
        ((1 - (1 + ε) • Θ)⁻¹) i j * (√2 * Real.exp (ϱ / lam j)) * riemannFullL2Norm w₀ *
          Real.exp (-δ * s) +
        (1 + ε) * (((1 - (1 + ε) • Θ)⁻¹) i j * ∑ c : Fin 3, Bw j c) * Sin := by
      intro j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, aDecayMatrix_mulVec_apply, K,
        repairedK_zero, initSubsysNormVec_apply]
      have hW0_j := hw0_equiv.1 j
      have hA_le : Real.exp (-δ * s) * (√2 * Real.exp (ϱ / lam j) * riemannSubsysNorm w₀ j) ≤
          √2 * Real.exp (ϱ / lam j) * riemannFullL2Norm w₀ * Real.exp (-δ * s) := by
        have := mul_le_mul_of_nonneg_left hW0_j (by positivity : 0 ≤ √2 * Real.exp (ϱ / lam j))
        nlinarith [Real.exp_nonneg (-δ * s)]
      have hB_le : (Bw *ᵥ causalInputVec R μ₁ μ₂ Gsrc H U X₀ s) j ≤
          (∑ c : Fin 3, Bw j c) * Sin :=
        bw_causalInputVec_le R j hBw_nn hCf1_nn hG0_nn hH_sub_bdd hHt_nn hs
      have hcomb := mul_le_mul_of_nonneg_left
        (add_le_add hA_le (mul_le_mul_of_nonneg_left hB_le (add_nonneg zero_le_one hε_Ioo.1.le)))
        (hRes_nn i j)
      exact hcomb.trans_eq (by ring)
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hsplit j
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
      ← Finset.mul_sum] at hsum
    exact hsum
  have hwt_cont := (mem_riemannBox_iff.mp (hboot T hT hT_lt t ht).2.1).1
  have hL2_wt : riemannFullL2Norm (fun z ↦ w z t) ≤
      Θ_w * riemannFullL2Norm w₀ * Real.exp (-δ * t) + γ_w * Sin := by
    have hsum_w := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      hSub_le t ⟨ht.1, le_rfl⟩ i
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul] at hsum_w
    have hbase := (riemannNorms_equiv hwt_cont).2.1.trans hsum_w
    have hΘ_le : (∑ i : Fin 4, cInit i) ≤ Θ_w := by dsimp [Θ_w]; linarith
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hΘ_le hw0_nn) (Real.exp_nonneg (-δ * t))
    linarith
  have hγw_le : γ_w ≤ γ := by
    have : 0 ≤ R.constCX2 μ₂ * riemannVelCoeff * cIn 3 + 2 * √2 * γ_w :=
      add_nonneg (mul_nonneg (mul_nonneg hCX2_nn hCv_nn) (hcIn_nn 3)) (by positivity)
    dsimp [γ]; linarith
  constructor
  · exact hL2_wt.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hγw_le hSin_nn))
  · have hSub3 : ∀ s ∈ Icc (0 : ℝ) t, riemannSubsysNorm (fun z ↦ w z s) 3 ≤
        cInit 3 * riemannFullL2Norm w₀ + cIn 3 * Sin := fun s hs ↦ by
      have hwp := hSub_le s hs 3
      have hexp_le : Real.exp (-δ * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
      nlinarith [mul_nonneg (hcInit_nn 3) hw0_nn]
    have hL2_wt_noexp : riemannFullL2Norm (fun z ↦ w z t) ≤
        Θ_w * riemannFullL2Norm w₀ + γ_w * Sin := by
      have hexp_le : Real.exp (-δ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
      nlinarith [mul_nonneg hΘw_pos.le hw0_nn]
    have hCX1_nn := (R.consts_nonneg hμ₁_cont hμ₂_cont hX₀_cont).2.2.2.2.1
    have hjoint := jointStateL1Norm_le_of_w_bound R hlam hμ₁_cont hμ₂_cont hμ₁_nonneg hgrowth hT
      hX₀_cont hsol ht (fun s hs ↦ (mem_riemannBox_iff.mp
        (hboot T hT hT_lt s ⟨hs.1, hs.2.trans ht.2⟩).2.1).1)
      hSub3 hL2_wt_noexp
    have hγ_ge1 : 1 ≤ γ := by
      have : 0 ≤ γ_w + R.constCX2 μ₂ * riemannVelCoeff * cIn 3 + 2 * √2 * γ_w :=
        add_nonneg (add_nonneg hγw_nn (mul_nonneg (mul_nonneg hCX2_nn hCv_nn) (hcIn_nn 3)))
          (by positivity)
      dsimp [γ]; linarith
    have hγ_ge_c : R.constCX2 μ₂ * riemannVelCoeff * cIn 3 + 2 * √2 * γ_w ≤ γ := by
      have : 0 ≤ 1 + γ_w := by linarith
      dsimp [γ]; linarith
    have hRHS : R.constCX1 μ₁ μ₂ X₀ +
          R.constCX2 μ₂ * riemannVelCoeff * (cInit 3 * riemannFullL2Norm w₀ + cIn 3 * Sin) +
          2 * √2 * (Θ_w * riemannFullL2Norm w₀ + γ_w * Sin) ≤
        Θ_X * riemannFullL2Norm w₀ + γ * (R.constCX1 μ₁ μ₂ X₀ + Sin) := by
      have h1 : R.constCX2 μ₂ * riemannVelCoeff * cInit 3 + 2 * √2 * Θ_w ≤ Θ_X := by
        dsimp [Θ_X]; linarith
      nlinarith [mul_le_mul_of_nonneg_right h1 hw0_nn, mul_le_mul_of_nonneg_right hγ_ge1 hCX1_nn,
        mul_le_mul_of_nonneg_right hγ_ge_c hSin_nn]
    exact hjoint.trans (hRHS.trans_eq (by dsimp [Sin]; ring))

/-- **Box-independent global boundedness estimate for all `R.ε ≥ 0`**: without requiring
`0 < R.ε`, there exist uniform constants `Θ_X, Θ_w, γ > 0` (independent of `wBar, Gsrc, H, U,
X₀, w₀, X, w, tMax`) bounding both `‖w(·, t)‖` and `‖(X(·, t), w(·, t))‖` (Eq. (57b))
linearly in `‖w₀‖` and the exogenous inputs. -/
theorem thm_smallGain_uniform_boundedness {n₁ n₂ nU : ℕ}
    (R : KelvinVoigtRheology n₁ n₂) {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 < lam i)
    {μ₁ μ₂ : ℝ → ℝ} (hμ₁_cont : ContinuousOn μ₁ (Icc 0 1))
    (hμ₂_cont : ContinuousOn μ₂ (Icc 0 1))
    (hμ₁_nonneg : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ μ₁ z)
    (hgrowth : ∀ val, ∀ z ∈ Icc (0 : ℝ) 1, R.μ val z ≤ μ₁ z + μ₂ z * regAbs R.ε val)
    {ψ0 φ0 φf : Fin 4 → ℝ} {ψ φ : Fin 4 → Fin 4 → ℝ} {η : Fin 4 → Fin 3 → ℝ}
    (hψ0_nn : ∀ i, 0 ≤ ψ0 i) (hψ_nn : ∀ i j, 0 ≤ ψ i j)
    (hφ0_nn : ∀ i, 0 ≤ φ0 i) (hφ_nn : ∀ i j, 0 ≤ φ i j) (hφf_nn : ∀ i, 0 ≤ φf i)
    (hη : IsEtaPartition η)
    (hρ : spectralRadius ℂ
      ((thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂)).map Complex.ofRealHom) < 1) :
    ∃ Θ_X > 0, ∃ Θ_w > 0, ∃ γ > 0,
      ∀ {wBar : Fin 4 → ℝ}
        {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
        {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
        {U : ℝ → Fin nU → ℝ} {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ} {w₀ : ℝ → Fin 8 → ℝ}
        {X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ} {w : ℝ → ℝ → Fin 8 → ℝ} {tMax : ℝ≥0∞},
        (∀ Xv wv, ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
          wPos (Gsrc Xv wv z) i = wNeg (Gsrc Xv wv z) i) →
        ContinuousOn (fun z ↦ Gsrc 0 0 z) (Icc 0 1) →
        (∀ (Xp : ℝ → FrBDIdx n₁ n₂ → ℝ) (wp : ℝ → Fin 8 → ℝ),
          (∀ k, ContinuousOn (fun z ↦ Xp z k) (Icc 0 1)) →
          wp ∈ riemannBox wBar → ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
            ‖riemannPair (Gsrc (Xp z) (wp z) z) i‖ ≤
              φ0 i * riemannFullL2Norm (fun ζ ↦ Gsrc 0 0 ζ) +
              (∑ j : Fin 4, φ i j * riemannSubsysNorm wp j) +
              φf i * sSup ((fun ζ ↦ |Xp ζ (.inl ())|) '' Icc (0 : ℝ) 1)) →
        BddAbove ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Ici (0 : ℝ)) →
        (∀ (wp : ℝ → Fin 8 → ℝ) (u : Fin nU → ℝ),
          wp ∈ riemannBox wBar → ∀ i : Fin 4,
            ‖riemannPair (H (wPos (wp 1)) (wNeg (wp 0)) u) i‖ ≤
              ψ0 i * ‖WithLp.toLp 2 (H 0 0 u)‖ + ∑ j : Fin 4, ψ i j * riemannSubsysNorm wp j) →
        (∀ k, ContinuousOn (fun z ↦ X₀ z k) (Icc 0 1)) →
        ContinuousOn w₀ (Icc 0 1) →
        (∀ i : Fin 4,
          (aDecayMatrix (fun j ↦ repairedK lam j 0) lam 0 *ᵥ initSubsysNormVec w₀ +
            bGainMatrix (repairedK lam) ψ0 φ0 φf η *ᵥ
              globalInputVec R μ₁ μ₂ Gsrc H U X₀) i <
          ((1 - thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂)) *ᵥ wBar) i) →
        0 < tMax →
        IsGeneralisedSolutionBefore lam (frbdRiemannSource R) Gsrc H U X₀ w₀ X w tMax →
        ∀ T : ℝ, 0 ≤ T → ENNReal.ofReal T < tMax → ∀ t ∈ Icc (0 : ℝ) T,
          riemannFullL2Norm (fun z ↦ w z t) ≤
            Θ_w * riemannFullL2Norm w₀ +
              γ * (R.constCf1 μ₁ μ₂ X₀ + riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) +
                sSup ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Icc (0 : ℝ) t)) ∧
          jointStateL1Norm (fun z ↦ X z t) (fun z ↦ w z t) ≤
            Θ_X * riemannFullL2Norm w₀ +
              γ * (R.constCX1 μ₁ μ₂ X₀ + R.constCf1 μ₁ μ₂ X₀ +
                riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) +
                sSup ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Icc (0 : ℝ) t)) := by
  obtain ⟨hη_pos, hK_nn, hΘ_nn, hBw_nn⟩ :=
    smallGain_matrices_nonneg R hlam hμ₂_cont hψ0_nn hψ_nn hφ0_nn hφ_nn hφf_nn hη
  let K := repairedK lam; let Θ := thetaMatrix K ψ φ φf η (R.constCf2 μ₂)
  let Bw := bGainMatrix K ψ0 φ0 φf η
  obtain ⟨ε₀, hε₀, hRes_all, _⟩ := exists_neumann_resolvent_of_spectralRadius_lt_one hΘ_nn hρ
  obtain ⟨_, _, hRes_nn, _⟩ := hRes_all 0 ⟨le_rfl, hε₀.le⟩
  simp only [add_zero, one_smul] at hRes_nn
  set cInit : Fin 4 → ℝ := fun i ↦ ∑ j : Fin 4, ((1 - Θ)⁻¹) i j * √2
  set cIn : Fin 4 → ℝ := fun i ↦ ∑ j : Fin 4, ((1 - Θ)⁻¹) i j * ∑ c : Fin 3, Bw j c
  have hcInit_nn : ∀ i, 0 ≤ cInit i := fun i ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hRes_nn i j) (sqrt_nonneg 2)
  have hcIn_nn : ∀ i, 0 ≤ cIn i := fun i ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hRes_nn i j)
      (Finset.sum_nonneg fun c _ ↦ hBw_nn j c)
  set Θ_w : ℝ := 1 + ∑ i : Fin 4, cInit i
  set γ_w : ℝ := ∑ i : Fin 4, cIn i
  have hΘw_pos : 0 < Θ_w := by
    have : 0 ≤ ∑ i : Fin 4, cInit i := Finset.sum_nonneg fun i _ ↦ hcInit_nn i
    dsimp [Θ_w]; linarith
  have hγw_nn : 0 ≤ γ_w := Finset.sum_nonneg fun i _ ↦ hcIn_nn i
  have hCX2_nn := (R.consts_nonneg hμ₁_cont hμ₂_cont (X₀ := fun _ _ ↦ 0)
    fun _ ↦ continuousOn_const).2.2.2.2.2
  have hCv_nn : 0 ≤ riemannVelCoeff := div_nonneg zero_le_one (sqrt_nonneg 2)
  set Θ_X : ℝ := 1 + R.constCX2 μ₂ * riemannVelCoeff * cInit 3 + 2 * √2 * Θ_w
  set γ : ℝ := 1 + γ_w + R.constCX2 μ₂ * riemannVelCoeff * cIn 3 + 2 * √2 * γ_w
  have hΘX_pos : 0 < Θ_X := by
    have : 0 ≤ R.constCX2 μ₂ * riemannVelCoeff * cInit 3 + 2 * √2 * Θ_w :=
      add_nonneg (mul_nonneg (mul_nonneg hCX2_nn hCv_nn) (hcInit_nn 3)) (by positivity)
    dsimp [Θ_X]; linarith
  have hγ_pos : 0 < γ := by
    have : 0 ≤ γ_w + R.constCX2 μ₂ * riemannVelCoeff * cIn 3 + 2 * √2 * γ_w :=
      add_nonneg (add_nonneg hγw_nn (mul_nonneg (mul_nonneg hCX2_nn hCv_nn) (hcIn_nn 3)))
        (by positivity)
    dsimp [γ]; linarith
  refine ⟨Θ_X, hΘX_pos, Θ_w, hΘw_pos, γ, hγ_pos, ?_⟩
  intro wBar Gsrc H U X₀ w₀ X w tMax hG_symm hG0_cont hG_bound hH0_bdd hH_bound hX₀_cont hw₀_cont
    hmargin htMax hsol_before T hT hT_lt t ht
  obtain ⟨_, _, hboot⟩ := thm_smallGain_bootstrap_and_box_invariance R hlam hμ₁_cont hμ₂_cont
    hμ₁_nonneg hgrowth hψ0_nn hψ_nn hφ0_nn hφ_nn hφf_nn hη hρ hG_symm hG0_cont hG_bound hH0_bdd
    hH_bound hX₀_cont hw₀_cont hmargin htMax hsol_before
  have hsol := hsol_before T hT hT_lt
  have h0_Icc : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hCf1_nn := (R.consts_nonneg hμ₁_cont hμ₂_cont hX₀_cont).2.2.1
  obtain ⟨hG0_nn, hH_sub_bdd, hHt_nn⟩ := input_bounds_nonneg hG0_cont hH0_bdd ht.1
  set Sin := R.constCf1 μ₁ μ₂ X₀ + riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) +
    sSup ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Icc (0 : ℝ) t)
  have hSin_nn : 0 ≤ Sin := add_nonneg (add_nonneg hCf1_nn hG0_nn) hHt_nn
  have hw0_equiv := riemannNorms_equiv hw₀_cont
  have hw0_nn : 0 ≤ riemannFullL2Norm w₀ :=
    (norm_nonneg _).trans (norm_toLp_le_riemannFullL2Norm hw₀_cont h0_Icc)
  have hSub_le : ∀ s ∈ Icc (0 : ℝ) t, ∀ i : Fin 4,
      riemannSubsysNorm (fun z ↦ w z s) i ≤ cInit i * riemannFullL2Norm w₀ + cIn i * Sin := by
    intro s hs i
    have hcausal := (hboot T hT hT_lt s ⟨hs.1, hs.2.trans ht.2⟩).2.2.2.1 i
    refine hcausal.trans ?_
    rw [mulVec, dotProduct]
    have hsplit : ∀ j : Fin 4,
        ((1 - Θ)⁻¹) i j *
          (aDecayMatrix (fun l ↦ K l 0) lam 0 *ᵥ initSubsysNormVec w₀ +
            Bw *ᵥ causalInputVec R μ₁ μ₂ Gsrc H U X₀ s) j ≤
        ((1 - Θ)⁻¹) i j * √2 * riemannFullL2Norm w₀ +
          ((1 - Θ)⁻¹) i j * (∑ c : Fin 3, Bw j c) * Sin := by
      intro j
      simp only [Pi.add_apply, aDecayMatrix_mulVec_apply, zero_div, Real.exp_zero, mul_one,
        K, repairedK_zero, initSubsysNormVec_apply]
      have hA_le : √2 * riemannSubsysNorm w₀ j ≤ √2 * riemannFullL2Norm w₀ :=
        mul_le_mul_of_nonneg_left (hw0_equiv.1 j) (sqrt_nonneg 2)
      have hB_le : (Bw *ᵥ causalInputVec R μ₁ μ₂ Gsrc H U X₀ s) j ≤
          (∑ c : Fin 3, Bw j c) * Sin :=
        bw_causalInputVec_le R j hBw_nn hCf1_nn hG0_nn hH_sub_bdd hHt_nn hs
      exact (mul_le_mul_of_nonneg_left (add_le_add hA_le hB_le) (hRes_nn i j)).trans_eq
        (by ring)
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hsplit j
    rw [Finset.sum_add_distrib] at hsum
    rw [← Finset.sum_mul (s := Finset.univ) (f := fun j ↦ ((1 - Θ)⁻¹) i j * √2)
      (a := riemannFullL2Norm w₀)] at hsum
    rw [← Finset.sum_mul (s := Finset.univ)
      (f := fun j ↦ ((1 - Θ)⁻¹) i j * ∑ c : Fin 3, Bw j c) (a := Sin)] at hsum
    exact hsum
  have hwt_cont := (mem_riemannBox_iff.mp (hboot T hT hT_lt t ht).2.1).1
  have hL2_wt : riemannFullL2Norm (fun z ↦ w z t) ≤
      Θ_w * riemannFullL2Norm w₀ + γ_w * Sin := by
    have hsum_w := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      hSub_le t ⟨ht.1, le_rfl⟩ i
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hsum_w
    have hbase := (riemannNorms_equiv hwt_cont).2.1.trans hsum_w
    have hΘ_le : (∑ i : Fin 4, cInit i) ≤ Θ_w := by dsimp [Θ_w]; linarith
    linarith [mul_le_mul_of_nonneg_right hΘ_le hw0_nn]
  have hγw_le : γ_w ≤ γ := by
    have : 0 ≤ R.constCX2 μ₂ * riemannVelCoeff * cIn 3 + 2 * √2 * γ_w :=
      add_nonneg (mul_nonneg (mul_nonneg hCX2_nn hCv_nn) (hcIn_nn 3)) (by positivity)
    dsimp [γ]; linarith
  constructor
  · exact hL2_wt.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hγw_le hSin_nn))
  · have hCX1_nn := (R.consts_nonneg hμ₁_cont hμ₂_cont hX₀_cont).2.2.2.2.1
    have hjoint := jointStateL1Norm_le_of_w_bound R hlam hμ₁_cont hμ₂_cont hμ₁_nonneg hgrowth hT
      hX₀_cont hsol ht (fun s hs ↦ (mem_riemannBox_iff.mp
        (hboot T hT hT_lt s ⟨hs.1, hs.2.trans ht.2⟩).2.1).1)
      (fun s hs ↦ hSub_le s hs 3) hL2_wt
    have hγ_ge1 : 1 ≤ γ := by
      have : 0 ≤ γ_w + R.constCX2 μ₂ * riemannVelCoeff * cIn 3 + 2 * √2 * γ_w :=
        add_nonneg (add_nonneg hγw_nn (mul_nonneg (mul_nonneg hCX2_nn hCv_nn) (hcIn_nn 3)))
          (by positivity)
      dsimp [γ]; linarith
    have hγ_ge_c : R.constCX2 μ₂ * riemannVelCoeff * cIn 3 + 2 * √2 * γ_w ≤ γ := by
      have : 0 ≤ 1 + γ_w := by linarith
      dsimp [γ]; linarith
    have hRHS : R.constCX1 μ₁ μ₂ X₀ +
          R.constCX2 μ₂ * riemannVelCoeff * (cInit 3 * riemannFullL2Norm w₀ + cIn 3 * Sin) +
          2 * √2 * (Θ_w * riemannFullL2Norm w₀ + γ_w * Sin) ≤
        Θ_X * riemannFullL2Norm w₀ + γ * (R.constCX1 μ₁ μ₂ X₀ + Sin) := by
      have h1 : R.constCX2 μ₂ * riemannVelCoeff * cInit 3 + 2 * √2 * Θ_w ≤ Θ_X := by
        dsimp [Θ_X]; linarith
      nlinarith [mul_le_mul_of_nonneg_right h1 hw0_nn, mul_le_mul_of_nonneg_right hγ_ge1 hCX1_nn,
        mul_le_mul_of_nonneg_right hγ_ge_c hSin_nn]
    exact hjoint.trans (hRHS.trans_eq (by dsimp [Sin]; ring))

/-- Bridge to spatially constant hydraulic cross-sectional areas (`derivWithin = 0` on `[0, 1]`):
`G.pdeRiemannSource` has symmetric outgoing/ingoing pairs coinciding with `G.pdeBaseSource`, and
`repairedK G.waveSpeed` relates to `G.paperK` by `√2, √2, 1`. -/
theorem WellboreGeometry.const_areas_smallGain_bridge {n₁ n₂ : ℕ} (G : WellboreGeometry)
    (Dp Da Db : ℝ → ℝ → ℝ)
    (hAp : ∀ z ∈ Icc (0 : ℝ) 1, derivWithin G.Ap (Icc 0 1) z = 0)
    (hAa : ∀ z ∈ Icc (0 : ℝ) 1, derivWithin G.Aa (Icc 0 1) z = 0)
    (hAb : ∀ z ∈ Icc (0 : ℝ) 1, derivWithin G.Ab (Icc 0 1) z = 0) :
    (∀ (Xv : FrBDIdx n₁ n₂ → ℝ) (wv : Fin 8 → ℝ) (z : ℝ) (i : Fin 4),
      wPos (G.pdeRiemannSource Dp Da Db Xv wv z) i =
        wNeg (G.pdeRiemannSource Dp Da Db Xv wv z) i) ∧
    (∀ (Xv : FrBDIdx n₁ n₂ → ℝ) (wv : Fin 8 → ℝ), ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
      riemannPair (G.pdeRiemannSource Dp Da Db Xv wv z) i =
        G.pdeBaseSource Dp Da Db Xv wv z i) ∧
    (∀ i : Fin 4,
      repairedK G.waveSpeed i 0 = √2 * G.paperK i 0 ∧
      repairedK G.waveSpeed i 1 = √2 * G.paperK i 1 ∧
      repairedK G.waveSpeed i 2 = G.paperK i 2) := by
  have const_of_dw {f : ℝ → ℝ} (hc1 : ContDiffOn ℝ 1 f (Icc 0 1))
      (hd : ∀ z ∈ Icc (0 : ℝ) 1, derivWithin f (Icc 0 1) z = 0) :
      ∀ z ∈ Icc (0 : ℝ) 1, f z = f 0 := by
    have hdf : ∀ z ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f 0 (Icc 0 1) z := fun z hz ↦ by
      have hd1 := (hc1.differentiableOn one_ne_zero z hz).hasDerivWithinAt
      rwa [hd z hz] at hd1
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hc1.continuousOn
      (fun z hz ↦ (hdf z (interior_subset hz)).mono interior_subset) fun _ _ ↦ le_rfl
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) hc1.continuousOn
      (fun z hz ↦ (hdf z (interior_subset hz)).mono interior_subset) fun _ _ ↦ le_rfl
    exact fun z hz ↦ le_antisymm (hanti ⟨le_rfl, zero_le_one⟩ hz hz.1)
      (hmono ⟨le_rfl, zero_le_one⟩ hz hz.1)
  refine ⟨fun Xv wv z i ↦ by fin_cases i <;> rfl,
    fun Xv wv z hz i ↦ G.pdeRiemannSource_eq_pdeBaseSource_of_const_areas Dp Da Db hAp hAa hAb
      Xv wv hz i, fun i ↦ ?_⟩
  obtain ⟨hk0, hk1, hk2⟩ := G.paperK_of_const_areas (const_of_dw G.hAp_c1 hAp)
    (const_of_dw G.hAa_c1 hAa) (const_of_dw G.hAb_c1 hAb) i
  simp [hk0, hk1, hk2]

end Papers.arxiv_2610_22189
