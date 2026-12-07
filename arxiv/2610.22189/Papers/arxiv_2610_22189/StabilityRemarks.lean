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

public import Papers.arxiv_2610_22189.Stability

import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Physical Stability Remarks, Geometric Design, and Non-Vacuity Witness

This module formalizes the remaining Section 3.2.2 physical remarks and supplies a joint
non-vacuity witness for `thm_global_stability_and_iss` (`arXiv:2610.22189v3`) under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2610_22189.remark_friction_stability_margin`: repaired friction stability margin
  criterion (Eq. (58), `manuscript.tex:782–788`) for constant-inclination pipes.
* `Papers.arxiv_2610_22189.counterexample_paper_friction_margin_eq34`: genuine physical
  counterexample refuting the literal Eq. (58) friction margin (`manuscript.tex:785`), exposing
  both the uncancelled `1 / √2` factor and the omitted `K_{43} = λ_4⁻¹ = L_s` factor.
* `Papers.arxiv_2610_22189.remark_geometric_design_const_areas`: constant-area geometric design
  summary (`manuscript.tex:790–792`).
* `Papers.arxiv_2610_22189.stability_nonvacuous_physical_witness`: concrete physical instantiation
  on `table1KelvinVoigtRheology` (`ε = 10⁻⁶ > 0`) and vertical `table1WellboreGeometry`.

## Source correspondence

* `manuscript.tex` (`arXiv:2610.22189v3`), Section 3.2.2
  (lines 782–792).

## Formalization Notes

See `Papers/arxiv_2610_22189/README.md` (`## Formalization Notes`) for full details:
* Eq. (58) (line 785) omits `K_{43} = λ_4⁻¹` and `|ρ_s - ρ|`, retains an uncancelled `1 / √2`
  factor, and writes `‖Θ_0(η)‖` without specifying the induced `ℓ^∞` row-sum / spectral radius.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_22189

open Set Real Matrix MeasureTheory

/-! ### 1. Friction stability margin criterion (repaired Eq. (58)) -/

/-- **Friction stability margin criterion** (`manuscript.tex:782–788`, repaired Eq. (58)):
for constant pipe inclination (`θ_p'(z) = 0`), a frictionless bound on `G.pdeRiemannSource` with
`φf = 0` upgrades to the full source with
`φf = ![0, 0, 0, √2 * |(ρ_s - ρ) g / ρ_s| * sup_{[0,1]} |sin θ_p|]`, and an induced `ℓ^∞` row-sum
margin `M₀ < 1` together with the repaired Eq. (58) friction margin guarantees
`spectralRadius ℂ (Θ.map Complex.ofRealHom) < 1` and `Θ.IsSchurStable`. -/
theorem remark_friction_stability_margin {n₁ n₂ : ℕ} (G : WellboreGeometry)
    (R : KelvinVoigtRheology n₁ n₂) (Dp Da Db : ℝ → ℝ → ℝ)
    (hθp_flat : ∀ z ∈ Icc (0 : ℝ) 1, HasDerivWithinAt G.θp 0 (Icc 0 1) z)
    {μ₂ : ℝ → ℝ} (hμ₂_cont : ContinuousOn μ₂ (Icc 0 1))
    {wBar φ0 : Fin 4 → ℝ} {ψ φ : Fin 4 → Fin 4 → ℝ} {η : Fin 4 → Fin 3 → ℝ}
    (hψ_nn : ∀ i j, 0 ≤ ψ i j) (hφ_nn : ∀ i j, 0 ≤ φ i j) (hη : IsEtaPartition η)
    (hG0_bound : ∀ (Xp : ℝ → FrBDIdx n₁ n₂ → ℝ) (wp : ℝ → Fin 8 → ℝ),
      (∀ k, ContinuousOn (fun z ↦ Xp z k) (Icc 0 1)) →
      wp ∈ riemannBox wBar → ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
        ‖riemannPair (G.pdeRiemannSource Dp Da Db (0 : FrBDIdx n₁ n₂ → ℝ) (wp z) z) i‖ ≤
          φ0 i * riemannFullL2Norm
              (fun ζ ↦ G.pdeRiemannSource Dp Da Db (0 : FrBDIdx n₁ n₂ → ℝ) 0 ζ) +
            ∑ j : Fin 4, φ i j * riemannSubsysNorm wp j) :
    let φf : Fin 4 → ℝ := ![0, 0, 0, √2 * |(G.ρs - G.ρ) * G.grav / G.ρs| *
      sSup ((fun ζ ↦ |Real.sin (G.θp ζ)|) '' Icc 0 1)]
    let Θ₀ := thetaMatrix (repairedK G.waveSpeed) ψ φ 0 η (R.constCf2 μ₂)
    let Θ := thetaMatrix (repairedK G.waveSpeed) ψ φ φf η (R.constCf2 μ₂)
    (∀ i, 0 ≤ φf i) ∧
    (∀ (Xp : ℝ → FrBDIdx n₁ n₂ → ℝ) (wp : ℝ → Fin 8 → ℝ),
      (∀ k, ContinuousOn (fun z ↦ Xp z k) (Icc 0 1)) →
      wp ∈ riemannBox wBar → ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
        ‖riemannPair (G.pdeRiemannSource Dp Da Db (Xp z) (wp z) z) i‖ ≤
          φ0 i * riemannFullL2Norm
              (fun ζ ↦ G.pdeRiemannSource Dp Da Db (0 : FrBDIdx n₁ n₂ → ℝ) 0 ζ) +
            (∑ j : Fin 4, φ i j * riemannSubsysNorm wp j) +
            φf i * sSup ((fun ζ ↦ |Xp ζ (.inl ())|) '' Icc (0 : ℝ) 1)) ∧
    (∀ i : Fin 4, ∑ j : Fin 4, Θ i j = (∑ j : Fin 4, Θ₀ i j) +
      if i = 3 then R.constCf2 μ₂ * η 3 2 * (G.waveSpeed 3)⁻¹ *
        |(G.ρs - G.ρ) * G.grav / G.ρs| * sSup ((fun ζ ↦ |Real.sin (G.θp ζ)|) '' Icc 0 1)
      else 0) ∧
    (∀ {M₀ : ℝ}, (∀ i : Fin 4, ∑ j : Fin 4, Θ₀ i j ≤ M₀) →
      R.constCf2 μ₂ * η 3 2 * (G.waveSpeed 3)⁻¹ *
        |(G.ρs - G.ρ) * G.grav / G.ρs| * sSup ((fun ζ ↦ |Real.sin (G.θp ζ)|) '' Icc 0 1) <
          1 - M₀ →
      (∀ i : Fin 4, ∑ j : Fin 4, Θ i j < 1) ∧
        spectralRadius ℂ (Θ.map Complex.ofRealHom) < 1 ∧ Θ.IsSchurStable) := by
  intro φf Θ₀ Θ
  have hsin_cont : ContinuousOn (fun ζ ↦ |Real.sin (G.θp ζ)|) (Icc 0 1) :=
    (Real.continuous_sin.comp_continuousOn G.hθp_cont).abs
  have hsin_bdd : BddAbove ((fun ζ ↦ |Real.sin (G.θp ζ)|) '' Icc 0 1) :=
    (isCompact_Icc.image_of_continuousOn hsin_cont).bddAbove
  have hsin_nn : 0 ≤ sSup ((fun ζ ↦ |Real.sin (G.θp ζ)|) '' Icc 0 1) :=
    (abs_nonneg _).trans (le_csSup hsin_bdd ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  have hφf_nn : ∀ i, 0 ≤ φf i := fun i ↦ by
    fin_cases i
    · simp [φf]
    · simp [φf]
    · simp [φf]
    · dsimp [φf]; positivity
  have hrow_eq : ∀ i : Fin 4, ∑ j : Fin 4, Θ i j = (∑ j : Fin 4, Θ₀ i j) +
      if i = 3 then R.constCf2 μ₂ * η 3 2 * (G.waveSpeed 3)⁻¹ *
        |(G.ρs - G.ρ) * G.grav / G.ρs| * sSup ((fun ζ ↦ |Real.sin (G.θp ζ)|) '' Icc 0 1)
      else 0 := by
    intro i
    by_cases hi : i = 3
    · subst hi
      rw [Fin.sum_univ_four, Fin.sum_univ_four]
      have hφf3 : φf 3 = √2 * |(G.ρs - G.ρ) * G.grav / G.ρs| *
          sSup ((fun ζ ↦ |Real.sin (G.θp ζ)|) '' Icc 0 1) := rfl
      have hrv : riemannVelCoeff = 1 / √2 := rfl
      simp only [Fin.isValue, ↓reduceIte, Θ, Θ₀, thetaMatrix_apply, Pi.zero_apply, mul_zero,
        zero_mul, add_zero, Fin.reduceEq, hφf3, repairedK_two, hrv]
      have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      have hterm : η 3 2 * (G.waveSpeed 3)⁻¹ *
          (√2 * |(G.ρs - G.ρ) * G.grav / G.ρs| *
            sSup ((fun ζ ↦ |Real.sin (G.θp ζ)|) '' Icc 0 1)) *
          R.constCf2 μ₂ * (1 / √2) =
          R.constCf2 μ₂ * η 3 2 * (G.waveSpeed 3)⁻¹ *
            |(G.ρs - G.ρ) * G.grav / G.ρs| *
            sSup ((fun ζ ↦ |Real.sin (G.θp ζ)|) '' Icc 0 1) := by
        field_simp [hs2]
      linarith
    · have hφf_i : φf i = 0 := by
        fin_cases i <;> [rfl; rfl; rfl; exact absurd rfl hi]
      simp only [hi, ↓reduceIte, add_zero]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp [Θ, Θ₀, thetaMatrix_apply, hφf_i]
  refine ⟨hφf_nn, ?_, hrow_eq, ?_⟩
  · intro Xp wp hXp hwp z hz i
    by_cases hi : i = 3
    · subst hi
      set diff3 : ℝ :=
        ((G.ρs - G.ρ) * G.grav / G.ρs) * Real.sin (G.θp z) * Xp z (.inl ())
      have hcoord3 : G.pdeRiemannSource Dp Da Db (Xp z) (wp z) z 3 -
          G.pdeRiemannSource Dp Da Db (0 : FrBDIdx n₁ n₂ → ℝ) (wp z) z 3 = diff3 := by
        set u := G.LMatrix z *ᵥ wp z
        have hp3 : ∀ (Xv : FrBDIdx n₁ n₂ → ℝ),
            G.pdeRiemannSource Dp Da Db Xv (wp z) z 3 =
            u 6 / (G.ρs * G.As z * G.Ls) * derivWithin G.As (Icc 0 1) z +
              ((G.ρs - G.ρ) * G.grav * G.As z * Real.sin (G.θp z) +
                G.effectiveTension u z / G.Ls * derivWithin G.θp (Icc 0 1) z) *
                Xv (.inl ()) / (G.ρs * G.As z) +
              G.grav * Real.cos (G.θp z) +
              1 / (G.ρs * G.As z * G.Ls) *
                (u 2 * derivWithin G.Ai (Icc 0 1) z - u 0 * derivWithin G.Ap (Icc 0 1) z) +
              (G.Ap z * Dp (G.relVelPipe (u 1) (u 7) z) z +
                  G.Aa z * G.annulusInnerDrag Da (G.relVelAnnulus (u 3) (u 7) z) z) /
                (G.As z * G.ρs) :=
          fun _ ↦ rfl
        rw [hp3 (Xp z), hp3 0, (hθp_flat z hz).derivWithin (uniqueDiffOn_Icc zero_lt_one z hz)]
        simp only [Pi.zero_apply, mul_zero, zero_div, add_zero]
        have hAs_ne : G.As z ≠ 0 := (G.hAs_pos hz).ne'
        have hρs_ne : G.ρs ≠ 0 := G.hρs.ne'
        dsimp [diff3]; field_simp [hAs_ne, hρs_ne]; ring
      have hpair_norm :
          ‖riemannPair (G.pdeRiemannSource Dp Da Db (Xp z) (wp z) z) 3 -
            riemannPair (G.pdeRiemannSource Dp Da Db (0 : FrBDIdx n₁ n₂ → ℝ) (wp z) z) 3‖ =
            √2 * |diff3| := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by positivity : 0 ≤ √2 * |diff3|)]
        congr 1
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, mul_pow,
          Real.sq_sqrt zero_le_two, sq_abs]
        simp only [PiLp.sub_apply, riemannPair_zero, riemannPair_one, Real.norm_eq_abs, sq_abs]
        have hp_eq : wPos (G.pdeRiemannSource Dp Da Db (Xp z) (wp z) z) 3 -
            wPos (G.pdeRiemannSource Dp Da Db (0 : FrBDIdx n₁ n₂ → ℝ) (wp z) z) 3 = diff3 :=
          hcoord3
        have hn_eq : wNeg (G.pdeRiemannSource Dp Da Db (Xp z) (wp z) z) 3 -
            wNeg (G.pdeRiemannSource Dp Da Db (0 : FrBDIdx n₁ n₂ → ℝ) (wp z) z) 3 = diff3 :=
          hcoord3
        rw [hp_eq, hn_eq]; ring
      have hXp_bdd : BddAbove ((fun ζ ↦ |Xp ζ (.inl ())|) '' Icc (0 : ℝ) 1) :=
        (isCompact_Icc.image_of_continuousOn (hXp (.inl ())).abs).bddAbove
      have hsin_le : |Real.sin (G.θp z)| ≤ sSup ((fun ζ ↦ |Real.sin (G.θp ζ)|) '' Icc 0 1) :=
        le_csSup hsin_bdd ⟨z, hz, rfl⟩
      have hXp_le : |Xp z (.inl ())| ≤ sSup ((fun ζ ↦ |Xp ζ (.inl ())|) '' Icc 0 1) :=
        le_csSup hXp_bdd ⟨z, hz, rfl⟩
      have hdiff_le : √2 * |diff3| ≤
          φf 3 * sSup ((fun ζ ↦ |Xp ζ (.inl ())|) '' Icc 0 1) := by
        have hdiff_abs : √2 * |diff3| =
            (√2 * |(G.ρs - G.ρ) * G.grav / G.ρs| * |Real.sin (G.θp z)|) * |Xp z (.inl ())| := by
          dsimp [diff3]; rw [abs_mul, abs_mul]; ring
        have hfac : √2 * |(G.ρs - G.ρ) * G.grav / G.ρs| * |Real.sin (G.θp z)| ≤ φf 3 := by
          change _ ≤ √2 * |(G.ρs - G.ρ) * G.grav / G.ρs| *
            sSup ((fun ζ ↦ |Real.sin (G.θp ζ)|) '' Icc 0 1)
          exact mul_le_mul_of_nonneg_left hsin_le (by positivity)
        rw [hdiff_abs]
        exact mul_le_mul hfac hXp_le (abs_nonneg _) (hφf_nn 3)
      have htri : ‖riemannPair (G.pdeRiemannSource Dp Da Db (Xp z) (wp z) z) 3‖ ≤
          ‖riemannPair (G.pdeRiemannSource Dp Da Db (0 : FrBDIdx n₁ n₂ → ℝ) (wp z) z) 3‖ +
          ‖riemannPair (G.pdeRiemannSource Dp Da Db (Xp z) (wp z) z) 3 -
            riemannPair (G.pdeRiemannSource Dp Da Db (0 : FrBDIdx n₁ n₂ → ℝ) (wp z) z) 3‖ := by
        calc
          ‖riemannPair (G.pdeRiemannSource Dp Da Db (Xp z) (wp z) z) 3‖
              = ‖riemannPair (G.pdeRiemannSource Dp Da Db (0 : FrBDIdx n₁ n₂ → ℝ) (wp z) z) 3 +
                  (riemannPair (G.pdeRiemannSource Dp Da Db (Xp z) (wp z) z) 3 -
                    riemannPair (G.pdeRiemannSource Dp Da Db (0 : FrBDIdx n₁ n₂ → ℝ)
                      (wp z) z) 3)‖ := by simp
          _ ≤ _ := norm_add_le _ _
      exact htri.trans (add_le_add (hG0_bound Xp wp hXp hwp z hz 3) (hpair_norm ▸ hdiff_le))
    · have hpi : riemannPair (G.pdeRiemannSource Dp Da Db (Xp z) (wp z) z) i =
          riemannPair (G.pdeRiemannSource Dp Da Db (0 : FrBDIdx n₁ n₂ → ℝ) (wp z) z) i := by
        have hp0 : ∀ (Xv : FrBDIdx n₁ n₂ → ℝ),
            wPos (G.pdeRiemannSource Dp Da Db Xv (wp z) z) 0 =
              G.sourcePipe Dp (G.LMatrix z *ᵥ wp z) z +
                (wp z 0 - wp z 4) / (2 * G.Ap z * G.Ls) * Real.sqrt (G.β / G.ρ) *
                  derivWithin G.Ap (Icc 0 1) z := fun _ ↦ rfl
        have hn0 : ∀ (Xv : FrBDIdx n₁ n₂ → ℝ),
            wNeg (G.pdeRiemannSource Dp Da Db Xv (wp z) z) 0 =
              G.sourcePipe Dp (G.LMatrix z *ᵥ wp z) z +
                (wp z 0 - wp z 4) / (2 * G.Ap z * G.Ls) * Real.sqrt (G.β / G.ρ) *
                  derivWithin G.Ap (Icc 0 1) z := fun _ ↦ rfl
        have hp1 : ∀ (Xv : FrBDIdx n₁ n₂ → ℝ),
            wPos (G.pdeRiemannSource Dp Da Db Xv (wp z) z) 1 =
              G.sourceAnnulus Da (G.LMatrix z *ᵥ wp z) z +
                (wp z 1 - wp z 5) / (2 * G.Aa z * G.Ls) * Real.sqrt (G.β / G.ρ) *
                  derivWithin G.Aa (Icc 0 1) z := fun _ ↦ rfl
        have hn1 : ∀ (Xv : FrBDIdx n₁ n₂ → ℝ),
            wNeg (G.pdeRiemannSource Dp Da Db Xv (wp z) z) 1 =
              G.sourceAnnulus Da (G.LMatrix z *ᵥ wp z) z +
                (wp z 1 - wp z 5) / (2 * G.Aa z * G.Ls) * Real.sqrt (G.β / G.ρ) *
                  derivWithin G.Aa (Icc 0 1) z := fun _ ↦ rfl
        have hp2 : ∀ (Xv : FrBDIdx n₁ n₂ → ℝ),
            wPos (G.pdeRiemannSource Dp Da Db Xv (wp z) z) 2 =
              G.sourceBottom Db (G.LMatrix z *ᵥ wp z) z +
                (wp z 2 - wp z 6) / (2 * G.Ab z * G.Lb) * Real.sqrt (G.β / G.ρ) *
                  derivWithin G.Ab (Icc 0 1) z := fun _ ↦ rfl
        have hn2 : ∀ (Xv : FrBDIdx n₁ n₂ → ℝ),
            wNeg (G.pdeRiemannSource Dp Da Db Xv (wp z) z) 2 =
              G.sourceBottom Db (G.LMatrix z *ᵥ wp z) z +
                (wp z 2 - wp z 6) / (2 * G.Ab z * G.Lb) * Real.sqrt (G.β / G.ρ) *
                  derivWithin G.Ab (Icc 0 1) z := fun _ ↦ rfl
        ext r
        fin_cases i
        · fin_cases r
          · exact (hp0 (Xp z)).trans (hp0 0).symm
          · exact (hn0 (Xp z)).trans (hn0 0).symm
        · fin_cases r
          · exact (hp1 (Xp z)).trans (hp1 0).symm
          · exact (hn1 (Xp z)).trans (hn1 0).symm
        · fin_cases r
          · exact (hp2 (Xp z)).trans (hp2 0).symm
          · exact (hn2 (Xp z)).trans (hn2 0).symm
        · exact absurd rfl hi
      have hφf_i : φf i = 0 := by
        fin_cases i <;> [rfl; rfl; rfl; exact absurd rfl hi]
      rw [hpi, hφf_i, zero_mul, add_zero]
      exact hG0_bound Xp wp hXp hwp z hz i
  · intro M₀ hM₀ hfric
    have hrow : ∀ i : Fin 4, ∑ j : Fin 4, Θ i j < 1 := fun i ↦ by
      rw [hrow_eq i]
      by_cases hi : i = 3
      · subst hi; simp only [↓reduceIte]; linarith [hM₀ 3]
      · simp only [hi, ↓reduceIte, add_zero]
        have hpos_f : 0 ≤ R.constCf2 μ₂ * η 3 2 * (G.waveSpeed 3)⁻¹ *
            |(G.ρs - G.ρ) * G.grav / G.ρs| *
            sSup ((fun ζ ↦ |Real.sin (G.θp ζ)|) '' Icc 0 1) := by
          have := (isEtaPartition_iff.mp hη).1 3 2
          have := (R.constCf2_pos hμ₂_cont).le
          have := (G.waveSpeed_pos 3).le
          have hsin_nn : 0 ≤ sSup ((fun ζ ↦ |Real.sin (G.θp ζ)|) '' Icc 0 1) :=
            (abs_nonneg _).trans (le_csSup hsin_bdd ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
          positivity
        linarith [hM₀ i]
    have hK_nn : ∀ i j, 0 ≤ repairedK G.waveSpeed i j := fun i j ↦ by
      fin_cases j <;> simp [sqrt_nonneg, inv_nonneg.mpr (G.waveSpeed_pos i).le]
    have hΘ_nn : ∀ i j, 0 ≤ Θ i j :=
      thetaMatrix_nonneg hK_nn hψ_nn hφ_nn hφf_nn (fun i j ↦ ((isEtaPartition_iff.mp hη).1 i j).le)
        (R.constCf2_pos hμ₂_cont).le
    obtain ⟨hSchur, hρ_lt⟩ := isSchurStable_of_nonneg_rowSum_lt_one hΘ_nn hrow
    exact ⟨hrow, hρ_lt, hSchur⟩

/-- Constant-area horizontal wellbore family (`θ_p = θ_b = π / 2`, `g = 1`, `ρ = 4 < 5 = ρ_s`,
`E = 5`, `λ_4 = 1 / L_s`) used to refute the literal Eq. (58) friction margin. -/
@[expose]
def horizontalConstGeometry (Ls : ℝ) (hLs : 0 < Ls) : WellboreGeometry where
  Ls := Ls; Lb := 1; β := 1; ρ := 4; E := 5; ρs := 5; grav := 1
  dp := fun _ ↦ 1; dai := fun _ ↦ 2; dao := fun _ ↦ 3; db := fun _ ↦ 3
  Aa := fun _ ↦ 5 * Real.pi / 4; Ab := fun _ ↦ 9 * Real.pi / 4
  θp := fun _ ↦ Real.pi / 2; θb := fun _ ↦ Real.pi / 2
  hLs := hLs; hLb := by norm_num
  hβ := by norm_num
  hρ := by norm_num
  hE := by norm_num
  hρs := by norm_num
  hdp_pos := fun _ _ ↦ by norm_num
  hdai_gt_dp := fun _ _ ↦ by norm_num
  hdao_gt_dai := fun _ _ ↦ by norm_num
  hdb_pos := fun _ _ ↦ by norm_num
  hAa_pos := fun _ _ ↦ by positivity
  hAb_pos := fun _ _ ↦ by positivity
  hdp_c1 := by exact contDiffOn_const
  hdai_c1 := by exact contDiffOn_const
  hdao_c1 := by exact contDiffOn_const
  hdb_c1 := by exact contDiffOn_const
  hAa_c1 := by exact contDiffOn_const
  hAb_c1 := by exact contDiffOn_const
  hθp_cont := continuousOn_const; hθb_cont := continuousOn_const

/-- Single-branch Generalized Kelvin-Voigt rheology (`n₁ = 1, n₂ = 0`, `k̄_0 = 1`, `τ_{1,1} = 1`,
`c̄_{1,1} = 2`, `ε = 1 > 0`, `μ(v, z) = 1 + |v|_1`) with spectral dissipation rate `q_f ≡ 1` and
friction gain constant `C_{f2} = 2` for `μ₂ ≡ 1`. -/
@[expose]
def unitFrictionRheology : KelvinVoigtRheology 1 0 where
  k₀ := fun _ ↦ 1; τ₁ := fun _ _ ↦ 1; c₁ := fun _ _ ↦ 2
  τ₂ := fun j ↦ Fin.elim0 j; c₂ := fun j ↦ Fin.elim0 j; ε := 1; μMin := 1
  μ := fun v _ ↦ 1 + regAbs 1 v
  hk₀_cont := continuousOn_const; hτ₁_cont := fun _ ↦ continuousOn_const
  hc₁_cont := fun _ ↦ continuousOn_const
  hτ₂_cont := fun j ↦ Fin.elim0 j; hc₂_cont := fun j ↦ Fin.elim0 j
  hk₀_pos := fun _ _ ↦ zero_lt_one; hτ₁_pos := fun _ _ _ ↦ zero_lt_one
  hc₁_pos := fun _ _ _ ↦ zero_lt_two
  hτ₂_pos := fun j ↦ Fin.elim0 j; hc₂_pos := fun j ↦ Fin.elim0 j
  hε_nonneg := zero_le_one; hμMin_pos := zero_lt_one
  hμ_cont := (continuous_const.add
    ((contDiff_one_regAbs zero_lt_one).continuous.comp continuous_fst)).continuousOn
  hμ_ge := fun v _ _ ↦ by linarith [regAbs_nonneg 1 v]

/-- On `[0, 1]`, the spectral dissipation rate of `unitFrictionRheology` is identically `1`. -/
theorem unitFrictionRheology_qfRate {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    unitFrictionRheology.qfRate z = 1 := by
  let R := unitFrictionRheology
  have hQ_quad : ∀ y : FrBDIdx 1 0 → ℝ, dotProduct y (R.QMatrix z *ᵥ y) =
      (3 / 2 : ℝ) * y (.inl ()) ^ 2 - 2 * √(1 / 2) * y (.inl ()) * y (.inr (.inl 0)) +
        y (.inr (.inl 0)) ^ 2 := fun y ↦ by
    rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type,
      Fin.sum_univ_one, Fin.sum_univ_zero, add_zero]
    have h0 : (R.QMatrix z *ᵥ y) (.inl ()) =
        (3 / 2 : ℝ) * y (.inl ()) + (-√(1 / 2)) * y (.inr (.inl 0)) := by
      rw [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type,
        Fin.sum_univ_one, Fin.sum_univ_zero, add_zero]
      have h00 : R.QMatrix z (.inl ()) (.inl ()) = 3 / 2 := by
        rw [KelvinVoigtRheology.QMatrix_def]; simp [R, unitFrictionRheology]; norm_num
      have h01 : R.QMatrix z (.inl ()) (.inr (.inl 0)) = -√(1 / 2) := by
        rw [KelvinVoigtRheology.QMatrix_def]; simp [R, unitFrictionRheology]
      rw [h00, h01]
    have h1 : (R.QMatrix z *ᵥ y) (.inr (.inl 0)) =
        (-√(1 / 2)) * y (.inl ()) + 1 * y (.inr (.inl 0)) := by
      rw [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type,
        Fin.sum_univ_one, Fin.sum_univ_zero, add_zero]
      have h10 : R.QMatrix z (.inr (.inl 0)) (.inl ()) = -√(1 / 2) := by
        rw [KelvinVoigtRheology.QMatrix_def]; simp [R, unitFrictionRheology]
      have h11 : R.QMatrix z (.inr (.inl 0)) (.inr (.inl 0)) = 1 := by
        rw [KelvinVoigtRheology.QMatrix_def]; simp [R, unitFrictionRheology]
      rw [h10, h11]
    rw [h0, h1]; ring
  have hle : R.qfRate z ≤ 1 := by
    let X : FrBDIdx 1 0 → ℝ := fun
      | .inl () => 1 | .inr (.inl _) => 1 | .inr (.inr j) => Fin.elim0 j
    have hray := R.qfRate_mul_lyapunovV_le X hz
    have hV : R.lyapunovV X z = 3 / 2 := by
      rw [KelvinVoigtRheology.lyapunovV_def]; simp [R, unitFrictionRheology, X]; norm_num
    have hy0 : R.normedStateY X z (.inl ()) = 1 := by
      simp [KelvinVoigtRheology.normedStateY_def, R, unitFrictionRheology, X]
    have hy1 : R.normedStateY X z (.inr (.inl 0)) = √2 := by
      simp [KelvinVoigtRheology.normedStateY_def, R, unitFrictionRheology, X]
    have hq : dotProduct (R.normedStateY X z) (R.QMatrix z *ᵥ R.normedStateY X z) = 3 / 2 := by
      rw [hQ_quad, hy0, hy1]
      have hp : √(1 / 2 : ℝ) * √2 = 1 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
      have hs : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      nlinarith
    rw [hV, hq] at hray; linarith
  have hge : 1 ≤ R.qfRate z := by
    have hmin_ge : (1 / 2 : ℝ) ≤ R.minEigenvalueQ z :=
      (Finset.le_inf'_iff Finset.univ_nonempty (f := (R.isHermitian_QMatrix z).eigenvalues)
        (a := (1 / 2 : ℝ))).mpr fun k _ ↦ by
        set hQ := R.isHermitian_QMatrix z; set v := hQ.eigenvectorBasis k
        set y : FrBDIdx 1 0 → ℝ := v.ofLp
        have hy_norm : dotProduct y y = 1 := by
          have hv1 : ‖v‖ = 1 := hQ.eigenvectorBasis.orthonormal.1 k
          have hsq : ‖v‖ ^ 2 = dotProduct y y := by
            rw [EuclideanSpace.norm_sq_eq, dotProduct]
            exact Finset.sum_congr rfl fun i _ ↦ by simp [y, sq]
          rw [← hsq, hv1, one_pow]
        have heig : hQ.eigenvalues k = dotProduct y (R.QMatrix z *ᵥ y) := by
          rw [hQ.mulVec_eigenvectorBasis k, dotProduct_smul, smul_eq_mul, hy_norm, mul_one]
        have hy_sum : dotProduct y y = y (.inl ()) ^ 2 + y (.inr (.inl 0)) ^ 2 := by
          rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type,
            Fin.sum_univ_one, Fin.sum_univ_zero, add_zero]; ring
        have hdiff : dotProduct y (R.QMatrix z *ᵥ y) - (1 / 2 : ℝ) * dotProduct y y =
            (y (.inl ()) - √(1 / 2) * y (.inr (.inl 0))) ^ 2 := by
          rw [hQ_quad, hy_sum]
          have hs : √(1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
          nlinarith [show (y (.inl ()) - √(1 / 2) * y (.inr (.inl 0))) ^ 2 =
            y (.inl ()) ^ 2 - 2 * √(1 / 2) * y (.inl ()) * y (.inr (.inl 0)) +
              √(1 / 2) ^ 2 * y (.inr (.inl 0)) ^ 2 by ring]
        have hnn : 0 ≤ dotProduct y (R.QMatrix z *ᵥ y) - (1 / 2 : ℝ) * dotProduct y y :=
          hdiff ▸ sq_nonneg _
        rw [hy_norm, mul_one] at hnn; linarith
    rw [KelvinVoigtRheology.qfRate_def]; linarith
  exact le_antisymm hle hge

/-- For `μ₂ ≡ 1`, the Lemma 3.1 friction gain constant of `unitFrictionRheology` is `2`. -/
theorem unitFrictionRheology_constCf2 : unitFrictionRheology.constCf2 (fun _ ↦ 1) = 2 := by
  let R := unitFrictionRheology
  have himg : ((fun z ↦ 2 * R.k₀ z / R.qfRate z * max ((fun _ ↦ (1 : ℝ)) z) 1) ''
      Icc (0 : ℝ) 1) = {2} := by
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩
      have hk : R.k₀ z = 1 := rfl
      have hqf : R.qfRate z = 1 := unitFrictionRheology_qfRate hz
      dsimp only
      rw [hk, hqf]; norm_num
    · rintro rfl
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      have hk : R.k₀ 0 = 1 := rfl
      have hqf : R.qfRate 0 = 1 := unitFrictionRheology_qfRate ⟨le_rfl, zero_le_one⟩
      dsimp only
      rw [hk, hqf]; norm_num
  rw [KelvinVoigtRheology.constCf2_def]
  change sSup ((fun z ↦ 2 * R.k₀ z / R.qfRate z * max ((fun _ ↦ (1 : ℝ)) z) 1) ''
    Icc (0 : ℝ) 1) = 2
  rw [himg, csSup_singleton]

/-- **Counterexample to the literal Eq. (58) friction margin (`manuscript.tex:785`)**:
for every drillstring length `L_s ≥ 1`, on the constant-area horizontal wellbore
`G := horizontalConstGeometry Ls` (`g = 1 > 0`, `ρ = 4 < 5 = ρ_s`, `θ_p ≡ π / 2`) and
viscoelastic rheology `R := unitFrictionRheology` (`ε = 1 > 0`, `μ(v, z) = 1 + |v|_1`,
`q_f ≡ 1`, `C_{f2} = 2`) with `η_{i,j} = 3` and zero viscous drag (`D_p = D_a = D_b = 0`), the
frictionless matrix vanishes (`Θ₀ = 0`), `φf` is the exact tight pointwise source gain, `G.paperK`
and `repairedK` yield the same matrix `Θpaper = Θ`, and the literal Eq. (58) inequality holds
strictly (`6 / (5 √2) < 1`), yet `Θ 3 3 = (6 / 5) L_s`,
`ENNReal.ofReal (6 / 5) ≤ spectralRadius ℂ (Θ.map Complex.ofRealHom)`,
`1 < spectralRadius ℂ (Θ.map Complex.ofRealHom)`, and `¬ Θ.IsSchurStable`. This refutes both
the uncancelled `1 / √2` factor (already at `L_s = 1`) and the omitted `K_{43} = λ_4⁻¹ = L_s`
factor. -/
theorem counterexample_paper_friction_margin_eq34 {Ls : ℝ} (hLs : 1 ≤ Ls) :
    let G := horizontalConstGeometry Ls (by linarith)
    let R := unitFrictionRheology
    let μ₂ : ℝ → ℝ := fun _ ↦ 1
    let η : Fin 4 → Fin 3 → ℝ := fun _ ↦ ![3, 3, 3]
    let φf : Fin 4 → ℝ := ![0, 0, 0,
      √2 * |(G.ρs - G.ρ) * G.grav / G.ρs| *
        sSup ((fun ζ ↦ |Real.sin (G.θp ζ)|) '' Icc 0 1)]
    let Θ₀ := thetaMatrix (repairedK G.waveSpeed) 0 0 0 η (R.constCf2 μ₂)
    let Θ := thetaMatrix (repairedK G.waveSpeed) 0 0 φf η (R.constCf2 μ₂)
    let Θpaper := thetaMatrix G.paperK 0 0 φf η (R.constCf2 μ₂)
    0 < R.ε ∧ 0 < G.grav ∧ G.ρ < G.ρs ∧
    (∀ v, ∀ z ∈ Icc (0 : ℝ) 1, R.μ v z ≤ 1 + μ₂ z * regAbs R.ε v) ∧
    IsEtaPartition η ∧
    (∀ z ∈ Icc (0 : ℝ) 1, HasDerivWithinAt G.θp 0 (Icc 0 1) z) ∧
    (∀ (X : FrBDIdx 1 0 → ℝ) (w : Fin 8 → ℝ), ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
      ‖riemannPair (G.pdeRiemannSource 0 0 0 X w z) i‖ = φf i * |X (.inl ())|) ∧
    Θ₀ = 0 ∧
    Θpaper = Θ ∧
    R.constCf2 μ₂ * η 3 2 / (√2 * G.ρs) * (G.ρs - G.ρ) * G.grav *
      sSup ((fun ζ ↦ |Real.sin (G.θp ζ)|) '' Icc 0 1) < 1 - 0 ∧
    Θ 3 3 = 6 / 5 * Ls ∧
    ENNReal.ofReal (6 / 5) ≤ spectralRadius ℂ (Θ.map Complex.ofRealHom) ∧
    1 < spectralRadius ℂ (Θ.map Complex.ofRealHom) ∧
    ¬ Θ.IsSchurStable := by
  intro G R μ₂ η φf Θ₀ Θ Θpaper
  have hη : IsEtaPartition η := isEtaPartition_iff.mpr ⟨fun _ j ↦ by
    fin_cases j <;> norm_num [η], fun _ ↦ by rw [Fin.sum_univ_three]; norm_num [η]⟩
  have hsin_sup : sSup ((fun ζ ↦ |Real.sin (G.θp ζ)|) '' Icc 0 1) = 1 := by
    have himg : ((fun ζ ↦ |Real.sin (G.θp ζ)|) '' Icc (0 : ℝ) 1) = {1} := by
      ext y; constructor
      · rintro ⟨ζ, _, rfl⟩; change |Real.sin (Real.pi / 2)| = 1; simp [Real.sin_pi_div_two]
      · rintro rfl; exact ⟨0, ⟨le_rfl, zero_le_one⟩, by
          change |Real.sin (Real.pi / 2)| = 1; simp [Real.sin_pi_div_two]⟩
    rw [himg, csSup_singleton]
  have hφf3 : φf 3 = √2 / 5 := by
    change √2 * |((5 : ℝ) - 4) * 1 / 5| *
      sSup ((fun ζ ↦ |Real.sin (G.θp ζ)|) '' Icc 0 1) = √2 / 5
    rw [hsin_sup]; norm_num; ring
  have hd_c : ∀ {f : ℝ → ℝ} (c : ℝ), (∀ ζ, f ζ = c) →
      ∀ z : ℝ, derivWithin f (Icc (0 : ℝ) 1) z = 0 := fun {f} c hf z ↦ by
    rw [show f = fun _ ↦ c from funext hf]; exact congr_fun (derivWithin_const (Icc 0 1) c) z
  have hθp_flat : ∀ z ∈ Icc (0 : ℝ) 1, HasDerivWithinAt G.θp 0 (Icc 0 1) z :=
    fun z _ ↦ hasDerivWithinAt_const z (Icc (0 : ℝ) 1) (Real.pi / 2)
  have hθp_deriv : ∀ z ∈ Icc (0 : ℝ) 1, derivWithin G.θp (Icc 0 1) z = 0 :=
    fun z hz ↦ (hθp_flat z hz).derivWithin (uniqueDiffOn_Icc zero_lt_one z hz)
  have hAp_f : ∀ z, derivWithin G.Ap (Icc 0 1) z = 0 := hd_c (Real.pi / 4 * 1 ^ 2) fun _ ↦ rfl
  have hAi_f : ∀ z, derivWithin G.Ai (Icc 0 1) z = 0 := hd_c (Real.pi / 4 * 2 ^ 2) fun _ ↦ rfl
  have hAs_f : ∀ z, derivWithin G.As (Icc 0 1) z = 0 :=
    hd_c (Real.pi / 4 * 2 ^ 2 - Real.pi / 4 * 1 ^ 2) fun _ ↦ rfl
  have hAa_f : ∀ z, derivWithin G.Aa (Icc 0 1) z = 0 := hd_c (5 * Real.pi / 4) fun _ ↦ rfl
  have hAb_f : ∀ z, derivWithin G.Ab (Icc 0 1) z = 0 := hd_c (9 * Real.pi / 4) fun _ ↦ rfl
  have hsrc_exact : ∀ (X : FrBDIdx 1 0 → ℝ) (w : Fin 8 → ℝ),
      ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
        ‖riemannPair (G.pdeRiemannSource 0 0 0 X w z) i‖ = φf i * |X (.inl ())| := by
    intro X w z hz i
    have hcp : Real.cos (G.θp z) = 0 := by change Real.cos (Real.pi / 2) = 0; exact cos_pi_div_two
    have hcb : Real.cos (G.θb z) = 0 := by change Real.cos (Real.pi / 2) = 0; exact cos_pi_div_two
    have hsp : Real.sin (G.θp z) = 1 := by change Real.sin (Real.pi / 2) = 1; exact sin_pi_div_two
    have hDi : ∀ v, G.annulusInnerDrag 0 v z = 0 := fun v ↦ by
      change G.dai z / (G.dao z + G.dai z) * 0 = 0; ring
    have hDo : ∀ v, G.annulusOuterDrag 0 v z = 0 := fun v ↦ by
      change G.dao z / (G.dao z + G.dai z) * 0 = 0; ring
    have h0_eq : ‖riemannPair (G.pdeRiemannSource 0 0 0 X w z) 0‖ = φf 0 * |X (.inl ())| := by
      have hp : riemannPair (G.pdeRiemannSource 0 0 0 X w z) 0 = 0 := by
        ext r; fin_cases r <;>
          (change (G.Ap z * G.grav * Real.cos (G.θp z) - G.Ap z / G.ρ * 0) +
            (w 0 - w 4) / (2 * G.Ap z * G.Ls) * √(G.β / G.ρ) * derivWithin G.Ap (Icc 0 1) z = 0;
           simp [hcp, hAp_f])
      rw [hp, norm_zero]; simp [φf]
    have h1_eq : ‖riemannPair (G.pdeRiemannSource 0 0 0 X w z) 1‖ = φf 1 * |X (.inl ())| := by
      have hp : riemannPair (G.pdeRiemannSource 0 0 0 X w z) 1 = 0 := by
        ext r; fin_cases r <;>
          (change (G.Aa z * G.grav * Real.cos (G.θp z) -
              G.Aa z / G.ρ * (G.annulusInnerDrag 0 _ z + G.annulusOuterDrag 0 _ z)) +
            (w 1 - w 5) / (2 * G.Aa z * G.Ls) * √(G.β / G.ρ) * derivWithin G.Aa (Icc 0 1) z = 0;
           simp [hcp, hDi, hDo, hAa_f])
      rw [hp, norm_zero]; simp [φf]
    have h2_eq : ‖riemannPair (G.pdeRiemannSource 0 0 0 X w z) 2‖ = φf 2 * |X (.inl ())| := by
      have hp : riemannPair (G.pdeRiemannSource 0 0 0 X w z) 2 = 0 := by
        ext r; fin_cases r <;>
          (change (G.Ab z * G.grav * Real.cos (G.θb z) - G.Ab z / G.ρ * 0) +
            (w 2 - w 6) / (2 * G.Ab z * G.Lb) * √(G.β / G.ρ) * derivWithin G.Ab (Icc 0 1) z = 0;
           simp [hcb, hAb_f])
      rw [hp, norm_zero]; simp [φf]
    have h3_eq : ‖riemannPair (G.pdeRiemannSource 0 0 0 X w z) 3‖ = φf 3 * |X (.inl ())| := by
      have h3 : wPos (G.pdeRiemannSource 0 0 0 X w z) 3 = (1 / 5 : ℝ) * X (.inl ()) := by
        set u := G.LMatrix z *ᵥ w
        change u 6 / (G.ρs * G.As z * G.Ls) * derivWithin G.As (Icc 0 1) z +
          ((G.ρs - G.ρ) * G.grav * G.As z * Real.sin (G.θp z) +
            G.effectiveTension u z / G.Ls * derivWithin G.θp (Icc 0 1) z) *
            X (.inl ()) / (G.ρs * G.As z) + G.grav * Real.cos (G.θp z) +
          1 / (G.ρs * G.As z * G.Ls) *
            (u 2 * derivWithin G.Ai (Icc 0 1) z - u 0 * derivWithin G.Ap (Icc 0 1) z) +
          (G.Ap z * 0 + G.Aa z * G.annulusInnerDrag 0 (G.relVelAnnulus (u 3) (u 7) z) z) /
            (G.As z * G.ρs) = (1 / 5 : ℝ) * X (.inl ())
        rw [hAs_f, hθp_deriv z hz, hsp, hcp, hAi_f, hAp_f, hDi]
        have hAs_ne : G.As z ≠ 0 := (G.hAs_pos hz).ne'
        have hρ : G.ρ = 4 := rfl; have hρs : G.ρs = 5 := rfl; have hg : G.grav = 1 := rfl
        simp only [hρ, hρs, hg, mul_zero, add_zero, zero_add, sub_zero, zero_div, mul_one]
        field_simp [hAs_ne]; ring
      have h7 : wNeg (G.pdeRiemannSource 0 0 0 X w z) 3 = (1 / 5 : ℝ) * X (.inl ()) := h3
      rw [← Real.sqrt_sq (norm_nonneg _), norm_riemannPair_sq, h3, h7, hφf3]
      have hsq : ((1 / 5 : ℝ) * X (.inl ())) ^ 2 + ((1 / 5 : ℝ) * X (.inl ())) ^ 2 =
          (√2 / 5 * |X (.inl ())|) ^ 2 := by
        have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
        have hab : |X (.inl ())| ^ 2 = X (.inl ()) ^ 2 := sq_abs _
        calc ((1 / 5 : ℝ) * X (.inl ())) ^ 2 + ((1 / 5 : ℝ) * X (.inl ())) ^ 2
            = (2 / 25 : ℝ) * X (.inl ()) ^ 2 := by ring
          _ = (√2 ^ 2 / 25) * |X (.inl ())| ^ 2 := by rw [hs2, hab]
          _ = (√2 / 5 * |X (.inl ())|) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq (by positivity)]
    fin_cases i
    · exact h0_eq
    · exact h1_eq
    · exact h2_eq
    · exact h3_eq
  have hΘ₀ : Θ₀ = 0 := by ext i j; simp [Θ₀, thetaMatrix_apply]
  have hΘpaper : Θpaper = Θ := by
    have hK2 : ∀ i : Fin 4, G.paperK i 2 = (G.waveSpeed i)⁻¹ := fun i ↦
      (G.paperK_of_const_areas (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) i).2.2
    ext i j; simp [Θpaper, Θ, thetaMatrix_apply, hK2, repairedK_two]
  have hCf2 : R.constCf2 μ₂ = 2 := unitFrictionRheology_constCf2
  have hlam3_inv : (G.waveSpeed 3)⁻¹ = Ls := by
    have hw3 : G.waveSpeed 3 = 1 / Ls := by change √((5 : ℝ) / 5) / Ls = 1 / Ls; norm_num
    rw [hw3, one_div, inv_inv]
  have hlit_eq34 : R.constCf2 μ₂ * η 3 2 / (√2 * G.ρs) * (G.ρs - G.ρ) * G.grav *
      sSup ((fun ζ ↦ |Real.sin (G.θp ζ)|) '' Icc 0 1) < 1 - 0 := by
    rw [hCf2, hsin_sup]
    have hη32 : η 3 2 = 3 := rfl
    have hρ : G.ρ = 4 := rfl; have hρs : G.ρs = 5 := rfl; have hg : G.grav = 1 := rfl
    rw [hη32, hρ, hρs, hg, sub_zero]
    have hs2 : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
    have h6_lt : (6 : ℝ) < 5 * √2 := by
      have hsq : (6 : ℝ) ^ 2 < (5 * √2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
      nlinarith [sq_nonneg (6 - 5 * √2)]
    rw [show (2 : ℝ) * 3 / (√2 * 5) * (5 - 4) * 1 * 1 = 6 / (5 * √2) by ring,
      div_lt_one (by positivity)]
    exact h6_lt
  have hΘ33 : Θ 3 3 = 6 / 5 * Ls := by
    have hη32 : η 3 2 = 3 := rfl; have hrv : riemannVelCoeff = 1 / √2 := rfl
    have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    simp only [Θ, thetaMatrix_apply, Pi.zero_apply, mul_zero, add_zero, zero_add,
      ↓reduceIte, hη32, repairedK_two, hlam3_inv, hφf3, hCf2, hrv]
    field_simp [hs2]; ring
  have hρ_ge_Ls : ENNReal.ofReal (6 / 5 * Ls) ≤ spectralRadius ℂ (Θ.map Complex.ofRealHom) := by
    let e : Fin 4 → ℝ := Pi.single 3 1
    have he_ne : e ≠ 0 := fun h ↦
      one_ne_zero ((Pi.single_eq_same (M := fun _ : Fin 4 ↦ ℝ) 3 1).symm.trans (congr_fun h 3))
    have hφf_lt3 : ∀ i : Fin 4, i ≠ 3 → φf i = 0 := fun i hi ↦ by
      fin_cases i <;> [rfl; rfl; rfl; exact absurd rfl hi]
    have hΘ_col3_zero : ∀ i : Fin 4, i ≠ 3 → Θ i 3 = 0 := fun i hi ↦ by
      dsimp only [Θ]
      rw [thetaMatrix_apply, hφf_lt3 i hi]
      simp only [Pi.zero_apply]
      split_ifs <;> ring
    have hEig : Θ *ᵥ e = (6 / 5 * Ls) • e := by
      ext i
      rw [show Θ *ᵥ e = Θ.col 3 from Matrix.mulVec_single_one Θ 3, Matrix.col_apply,
        Pi.smul_apply, smul_eq_mul]
      dsimp only [e]
      by_cases hi : i = 3
      · subst hi
        rw [hΘ33, Pi.single_eq_same, mul_one]
      · rw [hΘ_col3_zero i hi, Pi.single_eq_of_ne hi, mul_zero]
    exact le_spectralRadius_of_real_eigenvector (by linarith) he_ne hEig
  have hρ_ge : ENNReal.ofReal (6 / 5) ≤ spectralRadius ℂ (Θ.map Complex.ofRealHom) :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans hρ_ge_Ls
  have hρ_gt_one : 1 < spectralRadius ℂ (Θ.map Complex.ofRealHom) :=
    (ENNReal.one_lt_ofReal (r := 6 / 5)).mpr (by norm_num) |>.trans_le hρ_ge
  have hnot_schur : ¬ Θ.IsSchurStable := by
    rw [Matrix.isSchurStable_iff_spectralRadius_lt_one]
    exact not_lt_of_ge hρ_gt_one.le
  have hRε : R.ε = 1 := rfl
  have hRμ : ∀ v z, R.μ v z = 1 + regAbs 1 v := fun _ _ ↦ rfl
  exact ⟨by rw [hRε]; exact zero_lt_one, zero_lt_one, by change (4 : ℝ) < 5; norm_num,
    fun v _ _ ↦ by rw [hRε, hRμ]; linarith,
    hη, hθp_flat, hsrc_exact, hΘ₀, hΘpaper, hlit_eq34, hΘ33, hρ_ge, hρ_gt_one, hnot_schur⟩

/-! ### 2. Constant-area geometric design summary (`manuscript.tex:790–792`) -/

/-- **Geometric design summary** (`manuscript.tex:790–792`): every area-transition gain
profile satisfies `1 ≤ areaGainProfile a`,
and when `A_p, A_a, A_b` are spatially constant on `[0, 1]`, `G.paperK` attains its minimal unit
bounds `(1, 1, λ_i⁻¹)`, `G.pdeRiemannSource` reduces pair-wise to `G.pdeBaseSource`, and
`repairedK` relates to `G.paperK` by `(√2, √2, 1)`. -/
theorem remark_geometric_design_const_areas {n₁ n₂ : ℕ} (G : WellboreGeometry)
    (Dp Da Db : ℝ → ℝ → ℝ)
    (hAp : ∀ z ∈ Icc (0 : ℝ) 1, derivWithin G.Ap (Icc 0 1) z = 0)
    (hAa : ∀ z ∈ Icc (0 : ℝ) 1, derivWithin G.Aa (Icc 0 1) z = 0)
    (hAb : ∀ z ∈ Icc (0 : ℝ) 1, derivWithin G.Ab (Icc 0 1) z = 0) :
    (∀ a : ℝ, 1 ≤ areaGainProfile a) ∧
    (∀ i : Fin 4,
      G.paperK i 0 = 1 ∧ G.paperK i 1 = 1 ∧ G.paperK i 2 = (G.waveSpeed i)⁻¹) ∧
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
  obtain ⟨hsym, hpair, hk⟩ := G.const_areas_smallGain_bridge Dp Da Db hAp hAa hAb
  refine ⟨one_le_areaGainProfile, fun i ↦ ?_, hsym, hpair, hk⟩
  obtain ⟨hk0, hk1, hk2⟩ := hk i
  have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  refine ⟨?_, ?_, ?_⟩
  · have := hk0.symm; rw [repairedK_zero] at this
    exact (mul_left_cancel₀ hs2 (by linarith : √2 * G.paperK i 0 = √2 * 1))
  · have := hk1.symm; rw [repairedK_one] at this
    exact (mul_left_cancel₀ hs2 (by linarith : √2 * G.paperK i 1 = √2 * 1))
  · exact hk2.symm.trans (repairedK_two G.waveSpeed i)

/-! ### 3. Physical non-vacuity witness (`table1KelvinVoigtRheology`, `0 < R.ε`) -/

/-- Joint non-vacuity witness for `thm_global_stability_and_iss`: using the Table 1 distributed
Kelvin-Voigt rheology `R := table1KelvinVoigtRheology` (`ε = 10⁻⁶ > 0`, spatially varying tanh
friction law `μ(z) ∈ [0.40, 0.74]`), vertical Table 1 geometry `G` (`θ_p = 0`, `θ_b = π / 2`,
`g = 9.81`), zero viscous drag, absorbing homogeneous boundary conditions, and nonzero initial
state `(X₀, w₀)`, all hypotheses of `thm_global_stability_and_iss` hold jointly, yielding a global
generalised solution satisfying strict box invariance and both uniform ISS estimates (Eqs.
(57a)–(57b)). -/
theorem stability_nonvacuous_physical_witness :
    let R : KelvinVoigtRheology 1 1 := table1KelvinVoigtRheology
    let G : WellboreGeometry :=
      { table1WellboreGeometry with
        θp := fun _ ↦ 0
        hθp_cont := continuousOn_const }
    let Gsrc := G.pdeRiemannSource
      (WellboreGeometry.laminarViscousDrag G.Ap G.dHydP 0)
      (WellboreGeometry.laminarViscousDrag G.Aa G.dHydA 0)
      (WellboreGeometry.laminarViscousDrag G.Ab G.dHydB 0)
    let H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 3 → ℝ) → (Fin 8 → ℝ) := fun _ _ _ ↦ 0
    let U : ℝ → Fin 3 → ℝ := fun _ _ ↦ 0
    let X₀ : ℝ → FrBDIdx 1 1 → ℝ := fun _ k ↦ match k with | .inl () => 1 | _ => 0
    let w₀ : ℝ → Fin 8 → ℝ := fun z m ↦ if m.1 < 4 then z else 1 - z
    0 < R.ε ∧ X₀ 0 (.inl ()) ≠ 0 ∧ w₀ (1 / 2) 0 ≠ 0 ∧ Gsrc 0 0 0 0 ≠ 0 ∧
      ∃ (wBar : Fin 4 → ℝ) (X : ℝ → ℝ → FrBDIdx 1 1 → ℝ) (w : ℝ → ℝ → Fin 8 → ℝ),
        (∀ i, 0 < wBar i) ∧
        IsGlobalGeneralisedSolution G.waveSpeed (frbdRiemannSource R) Gsrc H U X₀ w₀ X w ∧
        (∀ t ≥ 0,
          (fun z ↦ w z t) ∈ riemannStrictBox wBar ∧ (fun z ↦ w z t) ∈ riemannBox wBar) ∧
        (∃ Θ_X > 0, ∃ Θ_w > 0, ∃ γ > 0, ∃ δ > 0, ∀ t ≥ 0,
          riemannFullL2Norm (fun z ↦ w z t) ≤
            Θ_w * riemannFullL2Norm w₀ * Real.exp (-δ * t) +
              γ * (R.constCf1 (fun _ ↦ 74 / 100) (fun _ ↦ 0) X₀ +
                riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) +
                sSup ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Icc (0 : ℝ) t)) ∧
          jointStateL1Norm (fun z ↦ X z t) (fun z ↦ w z t) ≤
            Θ_X * riemannFullL2Norm w₀ +
              γ * (R.constCX1 (fun _ ↦ 74 / 100) (fun _ ↦ 0) X₀ +
                R.constCf1 (fun _ ↦ 74 / 100) (fun _ ↦ 0) X₀ +
                riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) +
                sSup ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Icc (0 : ℝ) t))) := by
  intro R G Gsrc H U X₀ w₀
  have hε_pos : 0 < R.ε := by
    change (0 : ℝ) < 1e-6
    norm_num
  have hX0_ne : X₀ 0 (.inl ()) ≠ 0 := one_ne_zero
  have hw0_ne : w₀ (1 / 2) 0 ≠ 0 := by norm_num [w₀]
  have hG0_ne : Gsrc 0 0 0 0 ≠ 0 := by
    change G.Ap 0 * G.grav * Real.cos 0 -
      G.Ap 0 / G.ρ * (G.Ap 0 * 0 * ((G.LMatrix 0 *ᵥ 0) 1 / G.Ap 0 - (G.LMatrix 0 *ᵥ 0) 7) /
        G.dp 0 ^ 2) +
      ((0 : Fin 8 → ℝ) 0 - (0 : Fin 8 → ℝ) 4) / (2 * G.Ap 0 * G.Ls) * Real.sqrt (G.β / G.ρ) *
        derivWithin G.Ap (Icc 0 1) 0 ≠ 0
    simp only [Pi.zero_apply, Real.cos_zero, mul_one, mul_zero, zero_mul, zero_div, sub_zero,
      add_zero]
    have hAp0 : 0 < G.Ap 0 := G.hAp_pos ⟨le_rfl, zero_le_one⟩
    have hg0 : 0 < G.grav := by
      change (0 : ℝ) < 981 / 100
      norm_num
    exact (mul_pos hAp0 hg0).ne'
  have hθp_flat : ∀ z ∈ Icc (0 : ℝ) 1, HasDerivWithinAt G.θp 0 (Icc 0 1) z := fun z _ ↦
    hasDerivWithinAt_const z (Icc (0 : ℝ) 1) (0 : ℝ)
  have hθp_deriv : ∀ z ∈ Icc (0 : ℝ) 1, derivWithin G.θp (Icc 0 1) z = 0 := fun z hz ↦
    (hθp_flat z hz).derivWithin (uniqueDiffOn_Icc zero_lt_one z hz)
  obtain ⟨hG_cont, ⟨L_G, hLG_nn, hGL⟩, _⟩ :=
    G.pdeRiemannSource_linearGrowth_of_straight_laminar 1 1 0 0 0 hθp_flat
  have hG_lip : ∀ M ≥ 0, ∃ L ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, ∀ X₁ w₁ X₂ w₂,
      l1NormState X₁ w₁ ≤ M → l1NormState X₂ w₂ ≤ M →
        l1NormW (Gsrc X₁ w₁ z - Gsrc X₂ w₂ z) ≤ L * l1NormState (X₁ - X₂) (w₁ - w₂) :=
    fun _ _ ↦ ⟨L_G, hLG_nn, fun z hz X₁ w₁ X₂ w₂ _ _ ↦ hGL z hz X₁ w₁ X₂ w₂⟩
  have hG_eq0 : ∀ Xv wv, ∀ z ∈ Icc (0 : ℝ) 1, Gsrc Xv wv z = Gsrc 0 0 z := by
    intro Xv wv z hz
    have hd_const : ∀ {f : ℝ → ℝ} (c : ℝ), (∀ ζ, f ζ = c) →
        derivWithin f (Icc (0 : ℝ) 1) z = 0 := fun {f} c hf ↦ by
      have : f = fun _ ↦ c := funext hf
      rw [this]; exact congr_fun (derivWithin_const (Icc (0 : ℝ) 1) c) z
    have hdAp : derivWithin G.Ap (Icc 0 1) z = 0 :=
      hd_const (Real.pi / 4 * (110 / 1000 : ℝ) ^ 2) fun _ ↦ rfl
    have hdAi : derivWithin G.Ai (Icc 0 1) z = 0 :=
      hd_const (Real.pi / 4 * (128 / 1000 : ℝ) ^ 2) fun _ ↦ rfl
    have hdAs : derivWithin G.As (Icc 0 1) z = 0 :=
      hd_const (Real.pi / 4 * (128 / 1000 : ℝ) ^ 2 -
        Real.pi / 4 * (110 / 1000 : ℝ) ^ 2) fun _ ↦ rfl
    have hdAa : derivWithin G.Aa (Icc 0 1) z = 0 :=
      hd_const (Real.pi / 4 * ((216 / 1000 : ℝ) ^ 2 - (128 / 1000 : ℝ) ^ 2)) fun _ ↦ rfl
    have hdAb : derivWithin G.Ab (Icc 0 1) z = 0 :=
      hd_const (Real.pi / 4 * (216 / 1000 : ℝ) ^ 2) fun _ ↦ rfl
    have hdl : ∀ Ak dHyd, WellboreGeometry.laminarViscousDrag Ak dHyd 0 = 0 := fun Ak dHyd ↦ by
      ext v ζ; change Ak ζ * 0 * v / dHyd ζ ^ 2 = 0; ring
    have hDp_eq : ∀ v, WellboreGeometry.laminarViscousDrag G.Ap G.dHydP 0 v z = 0 :=
      fun v ↦ by rw [hdl]; rfl
    have hDa_in : ∀ v, G.annulusInnerDrag
        (WellboreGeometry.laminarViscousDrag G.Aa G.dHydA 0) v z = 0 :=
      fun v ↦ by rw [hdl]; change G.dai z / (G.dao z + G.dai z) * 0 = 0; ring
    have hDa_out : ∀ v, G.annulusOuterDrag
        (WellboreGeometry.laminarViscousDrag G.Aa G.dHydA 0) v z = 0 :=
      fun v ↦ by rw [hdl]; change G.dao z / (G.dao z + G.dai z) * 0 = 0; ring
    have hDb_eq : ∀ v, WellboreGeometry.laminarViscousDrag G.Ab G.dHydB 0 v z = 0 :=
      fun v ↦ by rw [hdl]; rfl
    have hfn : ∀ u, G.normalContactLoad u z = 0 := fun u ↦ by
      change (G.ρs - G.ρ) * G.grav * G.As z * Real.sin (G.θp z) +
        G.effectiveTension u z / G.Ls * derivWithin G.θp (Icc 0 1) z = 0
      have hθz : G.θp z = 0 := rfl
      simp only [hθz, Real.sin_zero, mul_zero, hθp_deriv z hz, add_zero]
    have hfs : ∀ (X1 : FrBDIdx 1 1 → ℝ) (u : Fin 8 → ℝ), G.contactFrictionForce X1 u z = 0 :=
      fun X1 u ↦ by
        change G.normalContactLoad u z * X1 (.inl ()) = 0
        rw [hfn u, zero_mul]
    have h0 : Gsrc Xv wv z 0 = Gsrc 0 0 z 0 := by
      have hp : ∀ (X1 : FrBDIdx 1 1 → ℝ) (w1 : Fin 8 → ℝ),
          let u := G.LMatrix z *ᵥ w1
          Gsrc X1 w1 z 0 =
            (G.Ap z * G.grav * Real.cos (G.θp z) - G.Ap z / G.ρ *
              WellboreGeometry.laminarViscousDrag G.Ap G.dHydP 0
                (G.relVelPipe (u 1) (u 7) z) z) +
              (w1 0 - w1 4) / (2 * G.Ap z * G.Ls) * Real.sqrt (G.β / G.ρ) *
                derivWithin G.Ap (Icc 0 1) z :=
        fun _ _ ↦ rfl
      rw [hp Xv wv, hp 0 0]
      simp only [hDp_eq, mul_zero, sub_zero, hdAp, add_zero]
    have h1 : Gsrc Xv wv z 1 = Gsrc 0 0 z 1 := by
      have ha : ∀ (X1 : FrBDIdx 1 1 → ℝ) (w1 : Fin 8 → ℝ),
          let u := G.LMatrix z *ᵥ w1
          Gsrc X1 w1 z 1 =
            (G.Aa z * G.grav * Real.cos (G.θp z) - G.Aa z / G.ρ *
              (G.annulusInnerDrag (WellboreGeometry.laminarViscousDrag G.Aa G.dHydA 0)
                (G.relVelAnnulus (u 3) (u 7) z) z +
              G.annulusOuterDrag (WellboreGeometry.laminarViscousDrag G.Aa G.dHydA 0)
                (G.relVelAnnulus (u 3) (u 7) z) z)) +
              (w1 1 - w1 5) / (2 * G.Aa z * G.Ls) * Real.sqrt (G.β / G.ρ) *
                derivWithin G.Aa (Icc 0 1) z :=
        fun _ _ ↦ rfl
      rw [ha Xv wv, ha 0 0]
      simp only [hDa_in, hDa_out, add_zero, mul_zero, sub_zero, hdAa]
    have h2 : Gsrc Xv wv z 2 = Gsrc 0 0 z 2 := by
      have hb : ∀ (X1 : FrBDIdx 1 1 → ℝ) (w1 : Fin 8 → ℝ),
          let u := G.LMatrix z *ᵥ w1
          Gsrc X1 w1 z 2 =
            (G.Ab z * G.grav * Real.cos (G.θb z) - G.Ab z / G.ρ *
              WellboreGeometry.laminarViscousDrag G.Ab G.dHydB 0
                (G.relVelBottom (u 5) z) z) +
              (w1 2 - w1 6) / (2 * G.Ab z * G.Lb) * Real.sqrt (G.β / G.ρ) *
                derivWithin G.Ab (Icc 0 1) z :=
        fun _ _ ↦ rfl
      rw [hb Xv wv, hb 0 0]
      simp only [hDb_eq, mul_zero, sub_zero, hdAb, add_zero]
    have h3 : Gsrc Xv wv z 3 = Gsrc 0 0 z 3 := by
      have hs : ∀ (X1 : FrBDIdx 1 1 → ℝ) (w1 : Fin 8 → ℝ),
          let u := G.LMatrix z *ᵥ w1
          Gsrc X1 w1 z 3 =
            u 6 / (G.ρs * G.As z * G.Ls) * derivWithin G.As (Icc 0 1) z +
              G.contactFrictionForce X1 u z / (G.ρs * G.As z) + G.grav * Real.cos (G.θp z) +
              1 / (G.ρs * G.As z * G.Ls) *
                (u 2 * derivWithin G.Ai (Icc 0 1) z - u 0 * derivWithin G.Ap (Icc 0 1) z) +
              (G.Ap z * WellboreGeometry.laminarViscousDrag G.Ap G.dHydP 0
                  (G.relVelPipe (u 1) (u 7) z) z +
                G.Aa z * G.annulusInnerDrag (WellboreGeometry.laminarViscousDrag G.Aa G.dHydA 0)
                  (G.relVelAnnulus (u 3) (u 7) z) z) / (G.As z * G.ρs) :=
        fun _ _ ↦ rfl
      rw [hs Xv wv, hs 0 0]
      simp only [hdAs, hdAi, hdAp, hfs, hDp_eq, hDa_in, mul_zero, zero_div, sub_zero,
        add_zero, zero_add]
    ext m; fin_cases m
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hG_symm : ∀ Xv wv, ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
      wPos (Gsrc Xv wv z) i = wNeg (Gsrc Xv wv z) i := fun _ _ _ _ i ↦ by
    fin_cases i <;> rfl
  let μ₁ : ℝ → ℝ := fun _ ↦ 74 / 100
  let μ₂ : ℝ → ℝ := fun _ ↦ 0
  have hμ₁_cont : ContinuousOn μ₁ (Icc 0 1) := continuousOn_const
  have hμ₂_cont : ContinuousOn μ₂ (Icc 0 1) := continuousOn_const
  have hμ₁_nn : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ μ₁ z := fun _ _ ↦ by norm_num
  have hgrowth : ∀ val, ∀ z ∈ Icc (0 : ℝ) 1, R.μ val z ≤ μ₁ z + μ₂ z * regAbs R.ε val :=
    fun val z _ ↦ by
      have hm : R.μ val z ≤ 74 / 100 := (spatialFrictionCoeff_mem_Icc (by norm_num) z).2
      simpa [μ₁, μ₂] using hm
  have hμ_lip : ∀ M ≥ 0, ∃ L_μ ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, ∀ v₁ v₂,
      |v₁| ≤ M → |v₂| ≤ M → |R.μ v₁ z - R.μ v₂ z| ≤ L_μ * |v₁ - v₂| :=
    fun _ _ ↦ ⟨0, le_rfl, fun z _ v₁ v₂ _ _ ↦ by
      have heq : R.μ v₁ z = R.μ v₂ z := rfl
      simp [heq]⟩
  let ψ0 : Fin 4 → ℝ := 0
  let ψ : Fin 4 → Fin 4 → ℝ := 0
  let φ0 : Fin 4 → ℝ := fun _ ↦ 1
  let φ : Fin 4 → Fin 4 → ℝ := 0
  let φf : Fin 4 → ℝ := 0
  let η : Fin 4 → Fin 3 → ℝ := fun _ _ ↦ 3
  have hη : IsEtaPartition η :=
    isEtaPartition_iff.mpr
      ⟨fun _ _ ↦ by norm_num, fun _ ↦ by simp [η]⟩
  have hΘ0 : thetaMatrix (repairedK G.waveSpeed) ψ φ φf η (R.constCf2 μ₂) = 0 := by
    ext i j; simp [thetaMatrix_apply, ψ, φ, φf]
  have hρ : spectralRadius ℂ
      ((thetaMatrix (repairedK G.waveSpeed) ψ φ φf η (R.constCf2 μ₂)).map
        Complex.ofRealHom) < 1 := by
    rw [hΘ0, spectralRadius_eq_zero_of_isNilpotent
      (IsNilpotent.zero : IsNilpotent (0 : Matrix (Fin 4) (Fin 4) ℝ))]
    exact zero_lt_one
  have hG0_cont : ContinuousOn (fun z ↦ Gsrc 0 0 z) (Icc 0 1) :=
    ContinuousOn.comp
      (g := fun q : (FrBDIdx 1 1 → ℝ) × (Fin 8 → ℝ) × ℝ ↦ Gsrc q.1 q.2.1 q.2.2)
      (f := fun z : ℝ ↦ ((0 : FrBDIdx 1 1 → ℝ), (0 : Fin 8 → ℝ), z))
      hG_cont
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
      fun _ hz ↦ ⟨trivial, trivial, hz⟩
  have hG_global : ∀ (Xp : ℝ → FrBDIdx 1 1 → ℝ) (wp : ℝ → Fin 8 → ℝ),
      (∀ k, ContinuousOn (fun z ↦ Xp z k) (Icc 0 1)) →
      ContinuousOn wp (Icc 0 1) → ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
        ‖riemannPair (Gsrc (Xp z) (wp z) z) i‖ ≤
          φ0 i * riemannFullL2Norm (fun ζ ↦ Gsrc 0 0 ζ) +
          (∑ j : Fin 4, φ i j * riemannSubsysNorm wp j) +
          φf i * sSup ((fun ζ ↦ |Xp ζ (.inl ())|) '' Icc (0 : ℝ) 1) := by
    intro Xp wp _ _ z hz i
    rw [hG_eq0 (Xp z) (wp z) z hz]
    simp only [φ0, φ, φf, Pi.zero_apply, one_mul, zero_mul, Finset.sum_const_zero, add_zero]
    exact (norm_riemannPair_le_norm_toLp (Gsrc 0 0 z) i).trans
      (norm_toLp_le_riemannFullL2Norm hG0_cont hz)
  have hX₀_cont : ContinuousOn X₀ (Icc 0 1) := continuousOn_const
  have hw₀_cont : ContinuousOn w₀ (Icc 0 1) := continuousOn_pi.mpr fun m ↦ by
    by_cases hm : m.1 < 4
    · simp only [w₀, hm, ↓reduceIte]; exact continuousOn_id
    · simp only [w₀, hm, ↓reduceIte]; exact continuousOn_const.sub continuousOn_id
  have hcompat : ZerothOrderCompatible H w₀ (U 0) := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · change (if (i.1 : ℕ) < 4 then (0 : ℝ) else 1 - 0) = 0
      simp [i.isLt]
    · have hi : ¬(i.1 + 4 < 4) := by omega
      change (if i.1 + 4 < 4 then (1 : ℝ) else 1 - 1) = 0
      simp [hi]
  have hH_global : ∀ (wp : ℝ → Fin 8 → ℝ) (u : Fin 3 → ℝ),
      ContinuousOn wp (Icc 0 1) → ∀ i : Fin 4,
        ‖riemannPair (H (wPos (wp 1)) (wNeg (wp 0)) u) i‖ ≤
          ψ0 i * ‖WithLp.toLp 2 (H 0 0 u)‖ + ∑ j : Fin 4, ψ i j * riemannSubsysNorm wp j := by
    intro wp u _ i
    have hz : riemannPair (H (wPos (wp 1)) (wNeg (wp 0)) u) i = 0 := by
      ext r; fin_cases r <;> rfl
    rw [hz, norm_zero]
    exact add_nonneg (mul_nonneg le_rfl (norm_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg le_rfl (riemannSubsysNorm_nonneg wp _))
  obtain ⟨Θ_X, hΘX, Θ_w, hΘw, γ, hγ, δ, hδ, hglob⟩ :=
    global_iss_of_unrestricted_smallGain (H := H) R hε_pos G.waveSpeed_pos hμ₁_cont hμ₂_cont hμ₁_nn
      hgrowth hμ_lip (fun _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (fun _ ↦ zero_le_one)
      (fun _ _ ↦ le_rfl) (fun _ ↦ le_rfl) hη hρ hG_cont hG_lip hG_symm hG_global
      continuous_const
      ⟨0, le_rfl, fun _ _ _ _ _ ↦ by dsimp only [H]; simp [l1NormW_eq_sum]⟩ hH_global
  obtain ⟨wBar, X, w, hwBar_pos, hsol, hbox, hiss⟩ :=
    hglob continuousOn_const ⟨0, fun _ ⟨_, _, he⟩ ↦ he ▸ by simp [H]⟩
      hX₀_cont hw₀_cont hcompat
  exact ⟨hε_pos, hX0_ne, hw0_ne, hG0_ne, wBar, X, w, hwBar_pos, hsol,
    fun t ht ↦ ⟨hbox t ht, riemannStrictBox_subset_riemannBox wBar (hbox t ht)⟩,
    Θ_X, hΘX, Θ_w, hΘw, γ, hγ, δ, hδ, fun t ht ↦ hiss t ht⟩

end Papers.arxiv_2610_22189
