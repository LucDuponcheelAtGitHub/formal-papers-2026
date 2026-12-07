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

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact

/-!
# Exponentially Flared-Pipe Variable-Area Counterexample

Self-contained genuine-carrier counterexample to the variable-area gain constants `K_{ij}` in
Assumption 3.1 and
Theorem 3.3 of `arXiv:2610.22189v3` under standard Lean axioms.

The flared geometry `StabilityCounterexamples.flaredPipeGeometry` varies `d_p(z) = exp(8 z)`
(`A_p(z) = (π / 4) exp(16 z)`) while keeping the structural steel area `A_s(z) = π / 4`, the
annulus flow area `A_a(z) = π / 4`, and the bottom-hole area `A_b(z) = 9 π / 4` spatially constant.
Consequently `G.pdeBaseSource 0 0 0` vanishes on subsystems `0, 1, 2` and couples subsystem `3`
strictly forward from subsystems `0, 1`, making the small-gain matrix `Θ` strictly nilpotent
(`Θ ^ 2 = 0`, `spectralRadius ℂ (Θ.map Complex.ofRealHom) = 0`, `Θ.IsSchurStable`), so **all**
hypotheses of Assumption 3.1 and the full 4-component initial-condition margin Eq. (54) hold
strictly for `wBar = ![200, 1, 1, Θ 3 0 * 200 + Θ 3 1 + 1]`,
yet along the unique global generalised solution the smooth compatible packet `taperedInitW0`
amplifies past `(1 / 2) exp 7 > 500 > 200 = wBar 0` at `(z⋆, t⋆) = (7 / 8, 3 / 4)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_22189

open Set Real Matrix MeasureTheory Filter

/-! ### 1. Local API bridges and exponentially flared constant-`A_s`/`A_a`/`A_b` geometry -/

private lemma wPos_apply (w : Fin 8 → ℝ) (i : Fin 4) : wPos w i = w ⟨i.1, by omega⟩ := rfl
private lemma wNeg_apply (w : Fin 8 → ℝ) (i : Fin 4) : wNeg w i = w ⟨i.1 + 4, by omega⟩ := rfl
private lemma hitPos_eq (lam : Fin 4 → ℝ) (i : Fin 4) (z t : ℝ) :
    hitPos lam i z t = t - z / lam i := rfl
private lemma hitNeg_eq (lam : Fin 4 → ℝ) (i : Fin 4) (z t : ℝ) :
    hitNeg lam i z t = t - (1 - z) / lam i := rfl
private lemma charPos_eq (lam : Fin 4 → ℝ) (i : Fin 4) (z t s : ℝ) :
    charPos lam i z t s = z - lam i * (t - s) := rfl
private lemma charNeg_eq (lam : Fin 4 → ℝ) (i : Fin 4) (z t s : ℝ) :
    charNeg lam i z t s = z + lam i * (t - s) := rfl
private lemma linearBoundaryMap_eq (Hmat : Matrix (Fin 8) (Fin 8) ℝ)
    (Bmat : Matrix (Fin 8) (Fin 3) ℝ) (a b : Fin 4 → ℝ) (u : Fin 3 → ℝ) :
    linearBoundaryMap Hmat Bmat a b u = Hmat *ᵥ packBoundaryVec a b + Bmat *ᵥ u := rfl

private lemma table1_mu_lip :
    ∀ M ≥ 0, ∃ L_μ ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, ∀ v₁ v₂, |v₁| ≤ M → |v₂| ≤ M →
      |table1KelvinVoigtRheology.μ v₁ z - table1KelvinVoigtRheology.μ v₂ z| ≤ L_μ * |v₁ - v₂| :=
  fun _ _ ↦ ⟨0, le_rfl, fun z _ v₁ v₂ _ _ ↦ by
    have heq : table1KelvinVoigtRheology.μ v₁ z = table1KelvinVoigtRheology.μ v₂ z := rfl
    simp [heq]⟩

private lemma derivWithin_const_apply (c z : ℝ) :
    derivWithin (fun _ : ℝ ↦ c) (Icc (0 : ℝ) 1) z = 0 :=
  congr_fun (derivWithin_const (Icc (0 : ℝ) 1) c) z

private lemma laminarViscousDrag_zero (Ak dHyd : ℝ → ℝ) :
    WellboreGeometry.laminarViscousDrag Ak dHyd 0 = 0 := by
  ext vRel z; change Ak z * 0 * vRel / dHyd z ^ 2 = 0; ring

private lemma linearBoundaryMap_zero_zero :
    linearBoundaryMap (0 : Matrix (Fin 8) (Fin 8) ℝ) (0 : Matrix (Fin 8) (Fin 3) ℝ) = 0 := by
  ext a b u m; simp [linearBoundaryMap_eq]

private lemma cont_riemannPair_norm {w : ℝ → Fin 8 → ℝ} (hw : ContinuousOn w (Icc 0 1))
    (i : Fin 4) : ContinuousOn (fun z ↦ ‖riemannPair (w z) i‖) (Icc 0 1) := by
  have hp : ContinuousOn (fun z ↦ wPos (w z) i) (Icc 0 1) :=
    ((continuous_apply (⟨i.1, by omega⟩ : Fin 8)).comp_continuousOn hw).congr fun _ _ ↦ rfl
  have hn : ContinuousOn (fun z ↦ wNeg (w z) i) (Icc 0 1) :=
    ((continuous_apply (⟨i.1 + 4, by omega⟩ : Fin 8)).comp_continuousOn hw).congr fun _ _ ↦ rfl
  refine (((hp.pow 2).add (hn.pow 2)).sqrt).congr fun z _ ↦ ?_
  rw [← Real.sqrt_sq (norm_nonneg (riemannPair (w z) i)), norm_riemannPair_sq]; rfl

private lemma csSup_image_Icc_eq {f : ℝ → ℝ} {M z₀ : ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hz₀ : z₀ ∈ Icc (0 : ℝ) 1) (hval : f z₀ = M) (hle : ∀ z ∈ Icc (0 : ℝ) 1, f z ≤ M) :
    sSup (f '' Icc (0 : ℝ) 1) = M := by
  refine le_antisymm (csSup_le ((nonempty_Icc.mpr zero_le_one).image f) ?_)
    (le_csSup (isCompact_Icc.image_of_continuousOn hf).bddAbove ⟨z₀, hz₀, hval⟩)
  rintro _ ⟨z, hz, rfl⟩; exact hle z hz

private lemma le_csSup_image_Icc {f : ℝ → ℝ} {z₀ : ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hz₀ : z₀ ∈ Icc (0 : ℝ) 1) : f z₀ ≤ sSup (f '' Icc (0 : ℝ) 1) :=
  le_csSup (isCompact_Icc.image_of_continuousOn hf).bddAbove (mem_image_of_mem f hz₀)

private lemma global_sol_zero_drag (G : WellboreGeometry)
    (hθp : ∀ z ∈ Icc (0 : ℝ) 1, HasDerivWithinAt G.θp 0 (Icc 0 1) z)
    {w₀ : ℝ → Fin 8 → ℝ} (hw₀_cont : ContinuousOn w₀ (Icc 0 1))
    (hcompat : ZerothOrderCompatible
      (0 : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 3 → ℝ) → (Fin 8 → ℝ)) w₀ 0) :
    ∃ (X : ℝ → ℝ → FrBDIdx 1 1 → ℝ) (w : ℝ → ℝ → Fin 8 → ℝ),
      IsGlobalGeneralisedSolution G.waveSpeed (frbdRiemannSource table1KelvinVoigtRheology)
        (G.pdeRiemannSource 0 0 0)
        (0 : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 3 → ℝ) → (Fin 8 → ℝ)) 0 0 w₀ X w ∧
      (∀ T ≥ 0, ∀ X' w',
        IsGeneralisedSolutionOn G.waveSpeed (frbdRiemannSource table1KelvinVoigtRheology)
          (G.pdeRiemannSource 0 0 0)
          (0 : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 3 → ℝ) → (Fin 8 → ℝ)) 0 0 w₀ X' w' T →
        ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, X' z t = X z t ∧ w' z t = w z t) := by
  let X₀ : ℝ → FrBDIdx 1 1 → ℝ := 0
  have hgwp := G.global_wellPosedness_of_straight_laminar table1KelvinVoigtRheology 0 0 0
    0 0 hθp table1_mu_lip (U := (0 : ℝ → Fin 3 → ℝ)) continuousOn_const
    ⟨0, le_rfl, fun _ _ _ ↦ by simp⟩ (X₀ := X₀) continuousOn_const hw₀_cont
    (by simpa only [linearBoundaryMap_zero_zero, Pi.zero_apply] using hcompat)
  simpa only [laminarViscousDrag_zero, linearBoundaryMap_zero_zero, X₀] using hgwp

namespace StabilityCounterexamples

/-- Exponentially flared zero-gravity wellbore geometry with `d_p(z) = exp(8 z)`,
`d_{a,i}(z) = √(exp(16 z) + 1)`, `d_{a,o}(z) = √(exp(16 z) + 2)`, `d_b = 3`,
`A_p(z) = (π/4) exp(16 z)`, constant steel/annulus/bottom-hole areas `A_s = A_a = π/4`,
`A_b = 9 π / 4`, and unit wave speeds. -/
@[expose]
def flaredPipeGeometry : WellboreGeometry where
  Ls := 1; Lb := 1; β := 1; ρ := 1; E := 1; ρs := 1; grav := 0
  dp := fun z ↦ Real.exp (8 * z)
  dai := fun z ↦ Real.sqrt (Real.exp (16 * z) + 1)
  dao := fun z ↦ Real.sqrt (Real.exp (16 * z) + 2)
  db := fun _ ↦ 3
  Aa := fun _ ↦ Real.pi / 4
  Ab := fun _ ↦ 9 * Real.pi / 4
  θp := fun _ ↦ 0; θb := fun _ ↦ 0
  hLs := by norm_num
  hLb := by norm_num
  hβ := by norm_num
  hρ := by norm_num
  hE := by norm_num
  hρs := by norm_num
  hdp_pos := fun z _ ↦ Real.exp_pos (8 * z)
  hdai_gt_dp := fun z _ ↦ Real.lt_sqrt_of_sq_lt <| by
    rw [sq, ← Real.exp_add, show 8 * z + 8 * z = 16 * z by ring]; linarith
  hdao_gt_dai := fun z _ ↦ Real.sqrt_lt_sqrt (by positivity) (by linarith)
  hdb_pos := fun _ _ ↦ by norm_num
  hAa_pos := fun _ _ ↦ by positivity [Real.pi_pos]
  hAb_pos := fun _ _ ↦ by positivity [Real.pi_pos]
  hdp_c1 := by exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn
  hdai_c1 := by
    exact ContDiffOn.sqrt
      ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).add contDiff_const).contDiffOn
      fun z _ ↦ (add_pos (Real.exp_pos _) zero_lt_one).ne'
  hdao_c1 := by
    exact ContDiffOn.sqrt
      ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).add contDiff_const).contDiffOn
      fun z _ ↦ (add_pos (Real.exp_pos _) zero_lt_two).ne'
  hdb_c1 := by exact contDiffOn_const
  hAa_c1 := by exact contDiffOn_const
  hAb_c1 := by exact contDiffOn_const
  hθp_cont := continuousOn_const; hθb_cont := continuousOn_const

/-- All four characteristic wave speeds of `flaredPipeGeometry` equal `1`. -/
@[simp]
theorem flaredPipeGeometry_waveSpeed (i : Fin 4) :
    flaredPipeGeometry.waveSpeed i = 1 := by
  fin_cases i <;> change Real.sqrt (1 / 1) / 1 = 1 <;> simp

/-- Inner pipe flow area of `flaredPipeGeometry` equals `(π / 4) exp(16 z)`. -/
@[simp]
theorem flaredPipeGeometry_Ap (z : ℝ) :
    flaredPipeGeometry.Ap z = (Real.pi / 4) * Real.exp (16 * z) := by
  change (Real.pi / 4) * Real.exp (8 * z) ^ 2 = (Real.pi / 4) * Real.exp (16 * z)
  rw [sq, ← Real.exp_add]; ring_nf

/-- Outer drillstring area of `flaredPipeGeometry` equals `(π / 4) (exp(16 z) + 1)`. -/
@[simp]
theorem flaredPipeGeometry_Ai (z : ℝ) :
    flaredPipeGeometry.Ai z = (Real.pi / 4) * (Real.exp (16 * z) + 1) := by
  change (Real.pi / 4) * Real.sqrt (Real.exp (16 * z) + 1) ^ 2 =
    (Real.pi / 4) * (Real.exp (16 * z) + 1)
  rw [Real.sq_sqrt (by positivity)]

/-- Drillstring steel cross-sectional area of `flaredPipeGeometry` is constant `π / 4`. -/
@[simp]
theorem flaredPipeGeometry_As (z : ℝ) :
    flaredPipeGeometry.As z = Real.pi / 4 := by
  change flaredPipeGeometry.Ai z - flaredPipeGeometry.Ap z = Real.pi / 4
  rw [flaredPipeGeometry_Ai, flaredPipeGeometry_Ap]; ring

/-- Annulus flow area of `flaredPipeGeometry` is constant `π / 4`. -/
@[simp]
theorem flaredPipeGeometry_Aa (z : ℝ) :
    flaredPipeGeometry.Aa z = Real.pi / 4 := rfl

/-- Bottom-hole flow area of `flaredPipeGeometry` is constant `9 π / 4`. -/
@[simp]
theorem flaredPipeGeometry_Ab (z : ℝ) :
    flaredPipeGeometry.Ab z = 9 * Real.pi / 4 := rfl

/-- Smooth `C^1` cutoff supported on `[0, 1/4]` with `chi014 (1 / 8) = 1`. -/
@[expose]
def chi014 (z : ℝ) : ℝ :=
  if z ∈ Icc (0 : ℝ) (1 / 4) then Real.sin (4 * Real.pi * z) ^ 2 else 0

/-- Carrier frequency `N = 4 π (1 + 4 · 10^8)` satisfying `sin(N / 8) = 1`. -/
@[expose]
def taperedFreqN : ℝ := 4 * Real.pi * (1 + 4 * (10 ^ 8 : ℝ))

/-- Smooth high-frequency initial wave packet supported on `[0, 1/4]` in subsystem `0`. -/
@[expose]
def taperedInitW0 (z : ℝ) : Fin 8 → ℝ :=
  ![Real.exp (8 * z) * chi014 z * Real.sin (taperedFreqN * z), 0, 0, 0, 0, 0, 0, 0]

end StabilityCounterexamples

/-! ### 2. Derivatives, `paperK`, exact base source bounds, and oscillatory estimates -/

private lemma flaredPipeGeometry_derivWithin_Ap {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    derivWithin StabilityCounterexamples.flaredPipeGeometry.Ap (Icc 0 1) z =
      4 * Real.pi * Real.exp (16 * z) := by
  have hfn : StabilityCounterexamples.flaredPipeGeometry.Ap =
      fun ζ ↦ (Real.pi / 4) * Real.exp (16 * ζ) :=
    funext StabilityCounterexamples.flaredPipeGeometry_Ap
  have hd : HasDerivAt (fun ζ ↦ (Real.pi / 4) * Real.exp (16 * ζ))
      ((Real.pi / 4) * (Real.exp (16 * z) * (16 * 1))) z :=
    (((hasDerivAt_id z).const_mul 16).exp).const_mul (Real.pi / 4)
  rw [hfn, hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one z hz)]; ring

private lemma flaredPipeGeometry_derivWithin_Ai {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    derivWithin StabilityCounterexamples.flaredPipeGeometry.Ai (Icc 0 1) z =
      4 * Real.pi * Real.exp (16 * z) := by
  have hfn : StabilityCounterexamples.flaredPipeGeometry.Ai =
      fun ζ ↦ (Real.pi / 4) * (Real.exp (16 * ζ) + 1) :=
    funext StabilityCounterexamples.flaredPipeGeometry_Ai
  have hd : HasDerivAt (fun ζ ↦ (Real.pi / 4) * (Real.exp (16 * ζ) + 1))
      ((Real.pi / 4) * (Real.exp (16 * z) * (16 * 1))) z :=
    ((((hasDerivAt_id z).const_mul 16).exp).add_const 1).const_mul (Real.pi / 4)
  rw [hfn, hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one z hz)]; ring

private lemma flaredPipeGeometry_derivWithin_As (z : ℝ) :
    derivWithin StabilityCounterexamples.flaredPipeGeometry.As (Icc 0 1) z = 0 := by
  have hfn : StabilityCounterexamples.flaredPipeGeometry.As = fun _ ↦ Real.pi / 4 :=
    funext StabilityCounterexamples.flaredPipeGeometry_As
  rw [hfn]; exact derivWithin_const_apply (Real.pi / 4) z

private lemma flaredPipeGeometry_pdeRiemannSource_04 {n₁ n₂ : ℕ}
    (X : FrBDIdx n₁ n₂ → ℝ) (w : Fin 8 → ℝ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    StabilityCounterexamples.flaredPipeGeometry.pdeRiemannSource 0 0 0 X w z 0 =
      8 * (w 0 - w 4) ∧
    StabilityCounterexamples.flaredPipeGeometry.pdeRiemannSource 0 0 0 X w z 4 =
      8 * (w 0 - w 4) := by
  let G := StabilityCounterexamples.flaredPipeGeometry
  have hdAp : derivWithin G.Ap (Icc 0 1) z = 16 * G.Ap z := by
    rw [flaredPipeGeometry_derivWithin_Ap hz, StabilityCounterexamples.flaredPipeGeometry_Ap]; ring
  have hAp_ne : G.Ap z ≠ 0 := (G.hAp_pos hz).ne'
  have hcalc : G.Ap z * 0 * Real.cos 0 - G.Ap z / 1 * 0 +
      (w 0 - w 4) / (2 * G.Ap z * 1) * Real.sqrt (1 / 1) * derivWithin G.Ap (Icc 0 1) z =
        8 * (w 0 - w 4) := by
    rw [hdAp, show Real.sqrt (1 / 1 : ℝ) = 1 by simp]; field_simp [hAp_ne]; ring
  exact ⟨hcalc, hcalc⟩

private lemma flaredPipeGeometry_pdeBaseSource_zero_of_lt {n₁ n₂ : ℕ}
    (X : FrBDIdx n₁ n₂ → ℝ) (w : Fin 8 → ℝ) (z : ℝ) {i : Fin 4} (hi : i ≠ 3) :
    StabilityCounterexamples.flaredPipeGeometry.pdeBaseSource 0 0 0 X w z i = 0 := by
  let G := StabilityCounterexamples.flaredPipeGeometry
  have hgrav : G.grav = 0 := rfl
  fin_cases i
  · ext r; fin_cases r <;>
      simp [G, WellboreGeometry.pdeBaseSource_def, WellboreGeometry.sourcePipe_def, hgrav]
  · ext r; fin_cases r <;>
      simp [G, WellboreGeometry.pdeBaseSource_def, WellboreGeometry.sourceAnnulus_def,
        WellboreGeometry.annulusInnerDrag_def, WellboreGeometry.annulusOuterDrag_def, hgrav]
  · ext r; fin_cases r <;>
      simp [G, WellboreGeometry.pdeBaseSource_def, WellboreGeometry.sourceBottom_def, hgrav]
  · exact absurd rfl hi

private lemma flaredPipeGeometry_sourceString_eq {n₁ n₂ : ℕ}
    (X : FrBDIdx n₁ n₂ → ℝ) (w : Fin 8 → ℝ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    StabilityCounterexamples.flaredPipeGeometry.sourceString 0 0 X
        (StabilityCounterexamples.flaredPipeGeometry.LMatrix z *ᵥ w) z =
      (32 / Real.pi) * (Real.exp (16 * z) * (w 1 - w 5) - (w 0 - w 4)) := by
  let G := StabilityCounterexamples.flaredPipeGeometry
  have hL := G.LMatrix_mulVec_apply z w
  have hZf : G.Zf = 1 := by change Real.sqrt (1 * 1) = 1; simp
  have hdθp : derivWithin G.θp (Icc 0 1) z = 0 := derivWithin_const_apply 0 z
  have hdAs : derivWithin G.As (Icc 0 1) z = 0 := flaredPipeGeometry_derivWithin_As z
  have hdAp : derivWithin G.Ap (Icc 0 1) z = 4 * Real.pi * Real.exp (16 * z) :=
    flaredPipeGeometry_derivWithin_Ap hz
  have hdAi : derivWithin G.Ai (Icc 0 1) z = 4 * Real.pi * Real.exp (16 * z) :=
    flaredPipeGeometry_derivWithin_Ai hz
  have hFric : G.contactFrictionForce X (G.LMatrix z *ᵥ w) z = 0 := by
    have hgrav : G.grav = 0 := rfl
    simp [WellboreGeometry.contactFrictionForce_def, WellboreGeometry.normalContactLoad_def,
      hdθp, hgrav]
  have hdrag : G.annulusInnerDrag 0 (G.relVelAnnulus ((G.LMatrix z *ᵥ w) 3)
      ((G.LMatrix z *ᵥ w) 7) z) z = 0 := by
    simp [WellboreGeometry.annulusInnerDrag_def]
  rw [WellboreGeometry.sourceString_def, hdAs, hFric, hdAi, hdAp, hdrag, hL.1, hL.2.2.1, hZf,
    StabilityCounterexamples.flaredPipeGeometry_Ap, StabilityCounterexamples.flaredPipeGeometry_Aa,
    StabilityCounterexamples.flaredPipeGeometry_As]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hexp : Real.exp (16 * z) ≠ 0 := (Real.exp_pos _).ne'
  have hρs : G.ρs = 1 := rfl
  have hLs : G.Ls = 1 := rfl
  have hgrav : G.grav = 0 := rfl
  have hDp0 : ∀ a b, (0 : ℝ → ℝ → ℝ) a b = 0 := fun _ _ ↦ rfl
  rw [hρs, hLs, hgrav, hDp0]
  field_simp [hpi, hexp]
  ring

private lemma abs_sub_le_sqrt_two_mul_norm_riemannPair (w : Fin 8 → ℝ) (j : Fin 4) :
    |wPos w j - wNeg w j| ≤ Real.sqrt 2 * ‖riemannPair w j‖ := by
  have hnn : 0 ≤ Real.sqrt 2 * ‖riemannPair w j‖ := by positivity
  rw [← sq_le_sq₀ (abs_nonneg _) hnn, sq_abs, mul_pow, Real.sq_sqrt zero_le_two,
    norm_riemannPair_sq]
  nlinarith [sq_nonneg (wPos w j + wNeg w j)]

private lemma norm_pdeBaseSource_three_le {n₁ n₂ : ℕ}
    (X : FrBDIdx n₁ n₂ → ℝ) (w : Fin 8 → ℝ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    ‖StabilityCounterexamples.flaredPipeGeometry.pdeBaseSource 0 0 0 X w z 3‖ ≤
      (64 / Real.pi) * ‖riemannPair w 0‖ + (64 * Real.exp 16 / Real.pi) * ‖riemannPair w 1‖ := by
  let G := StabilityCounterexamples.flaredPipeGeometry
  set fk : ℝ := G.sourceString 0 0 X (G.LMatrix z *ᵥ w) z
  have hnorm_eq : ‖G.pdeBaseSource 0 0 0 X w z 3‖ = Real.sqrt 2 * |fk| := by
    rw [WellboreGeometry.pdeBaseSource_def]
    dsimp only [fk]
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    have h0 : ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![fk, fk] : Fin 2 → ℝ) 0 = fk := rfl
    have h1 : ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![fk, fk] : Fin 2 → ℝ) 1 = fk := rfl
    rw [h0, h1, ← two_mul, Real.sqrt_mul zero_le_two, Real.sqrt_sq_eq_abs]
  have hfk_eq : fk = (32 / Real.pi) * (Real.exp (16 * z) * (w 1 - w 5) - (w 0 - w 4)) :=
    flaredPipeGeometry_sourceString_eq X w hz
  have h0 : |w 0 - w 4| ≤ Real.sqrt 2 * ‖riemannPair w 0‖ :=
    abs_sub_le_sqrt_two_mul_norm_riemannPair w 0
  have h1 : |w 1 - w 5| ≤ Real.sqrt 2 * ‖riemannPair w 1‖ :=
    abs_sub_le_sqrt_two_mul_norm_riemannPair w 1
  have hexp_le : Real.exp (16 * z) ≤ Real.exp 16 := Real.exp_le_exp.mpr (by linarith [hz.2])
  have hfk_le : |fk| ≤ (32 / Real.pi) *
      (Real.exp 16 * (Real.sqrt 2 * ‖riemannPair w 1‖) + Real.sqrt 2 * ‖riemannPair w 0‖) := by
    rw [hfk_eq, abs_mul, abs_of_pos (by positivity [Real.pi_pos])]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity [Real.pi_pos])
    calc |Real.exp (16 * z) * (w 1 - w 5) - (w 0 - w 4)|
        ≤ |Real.exp (16 * z) * (w 1 - w 5)| + |w 0 - w 4| := abs_sub _ _
      _ = Real.exp (16 * z) * |w 1 - w 5| + |w 0 - w 4| := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ Real.exp 16 * (Real.sqrt 2 * ‖riemannPair w 1‖) + Real.sqrt 2 * ‖riemannPair w 0‖ :=
          add_le_add (mul_le_mul hexp_le h1 (abs_nonneg _) (Real.exp_pos 16).le) h0
  rw [hnorm_eq]
  have hmul := mul_le_mul_of_nonneg_left hfk_le (Real.sqrt_nonneg 2)
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  calc Real.sqrt 2 * |fk|
      ≤ Real.sqrt 2 * ((32 / Real.pi) *
          (Real.exp 16 * (Real.sqrt 2 * ‖riemannPair w 1‖) + Real.sqrt 2 * ‖riemannPair w 0‖)) :=
        hmul
    _ = (32 / Real.pi) * (Real.sqrt 2 * Real.sqrt 2) * ‖riemannPair w 0‖ +
        (32 * Real.exp 16 / Real.pi) * (Real.sqrt 2 * Real.sqrt 2) * ‖riemannPair w 1‖ := by ring
    _ = (64 / Real.pi) * ‖riemannPair w 0‖ +
        (64 * Real.exp 16 / Real.pi) * ‖riemannPair w 1‖ := by rw [hsq2]; ring

private lemma flaredPipeGeometry_paperK_vals :
    let G := StabilityCounterexamples.flaredPipeGeometry
    G.paperK 0 0 = Real.sqrt (1 + 8 ^ 2) + |8| ∧
    G.paperK 1 0 = 1 ∧
    G.paperK 2 0 = 1 ∧
    G.paperK 3 0 = 1 ∧
    G.paperK 3 2 = 1 := by
  intro G
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1}
  let K11 : ℝ := Real.sqrt (1 + 8 ^ 2) + |8|
  have h10_mem : ((1 : ℝ), (0 : ℝ)) ∈ S := ⟨le_rfl, zero_le_one, le_rfl⟩
  have h00_mem : ((0 : ℝ), (0 : ℝ)) ∈ S := ⟨le_rfl, le_rfl, zero_le_one⟩
  have hα0 : ∀ z z', G.alphaHyd 0 z z' = 8 * (z - z') := fun z z' ↦ by
    rw [WellboreGeometry.alphaHyd_def]; dsimp only
    rw [StabilityCounterexamples.flaredPipeGeometry_Ap,
      StabilityCounterexamples.flaredPipeGeometry_Ap,
      mul_div_mul_left _ _ (by positivity [Real.pi_pos]), ← Real.exp_sub, Real.log_exp]; ring
  have hK00 : G.paperK 0 0 = K11 := by
    rw [WellboreGeometry.paperK_def]
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_lt_three, ↓reduceDIte]
    have hle : ∀ y ∈ (fun p : ℝ × ℝ ↦ areaGainProfile (G.alphaHyd 0 p.1 p.2)) '' S, y ≤ K11 := by
      rintro _ ⟨⟨z, z'⟩, ⟨hz', hzz', hz1⟩, rfl⟩
      dsimp only
      rw [areaGainProfile_def, hα0]
      have hsq : (8 * (z - z')) ^ 2 ≤ (8 : ℝ) ^ 2 := sq_le_sq' (by linarith) (by linarith)
      have hrt : Real.sqrt (1 + (8 * (z - z')) ^ 2) ≤ Real.sqrt (1 + 8 ^ 2) :=
        Real.sqrt_le_sqrt (by linarith)
      rw [abs_of_nonneg (by linarith)]; dsimp [K11]
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
    have hval : areaGainProfile (G.alphaHyd 0 1 0) = K11 := by
      rw [areaGainProfile_def, hα0]; norm_num [K11]
    exact le_antisymm (csSup_le ⟨_, ⟨(1, 0), h10_mem, rfl⟩⟩ hle)
      (hval ▸ le_csSup ⟨K11, hle⟩ ⟨(1, 0), h10_mem, rfl⟩)
  have hK10 : G.paperK 1 0 = 1 := by
    rw [WellboreGeometry.paperK_def]
    simp only [Fin.val_one, Nat.one_lt_ofNat, ↓reduceDIte]
    have hconst : ∀ p : ℝ × ℝ, areaGainProfile (G.alphaHyd 1 p.1 p.2) = 1 := fun p ↦ by
      rw [WellboreGeometry.alphaHyd_def]; dsimp only
      rw [StabilityCounterexamples.flaredPipeGeometry_Aa,
        StabilityCounterexamples.flaredPipeGeometry_Aa,
        div_self (by positivity [Real.pi_pos] : Real.pi / 4 ≠ 0), Real.log_one, mul_zero,
        areaGainProfile_zero]
    have hle : ∀ y ∈ (fun p : ℝ × ℝ ↦ areaGainProfile (G.alphaHyd 1 p.1 p.2)) '' S, y ≤ 1 := by
      rintro _ ⟨p, _, rfl⟩; exact (hconst p).le
    have h00_val : (fun p : ℝ × ℝ ↦ areaGainProfile (G.alphaHyd 1 p.1 p.2)) (0, 0) = 1 :=
      hconst (0, 0)
    exact le_antisymm (csSup_le ⟨_, ⟨(0, 0), h00_mem, rfl⟩⟩ hle)
      (le_csSup ⟨1, hle⟩ ⟨(0, 0), h00_mem, h00_val⟩)
  have hK20 : G.paperK 2 0 = 1 := by
    rw [WellboreGeometry.paperK_def]
    simp only [Fin.val_two, Nat.reduceLT, ↓reduceDIte]
    have hconst : ∀ p : ℝ × ℝ, areaGainProfile (G.alphaHyd 2 p.1 p.2) = 1 := fun p ↦ by
      rw [WellboreGeometry.alphaHyd_def]; dsimp only
      rw [StabilityCounterexamples.flaredPipeGeometry_Ab,
        StabilityCounterexamples.flaredPipeGeometry_Ab,
        div_self (by positivity [Real.pi_pos] : 9 * Real.pi / 4 ≠ 0), Real.log_one, mul_zero,
        areaGainProfile_zero]
    have hle : ∀ y ∈ (fun p : ℝ × ℝ ↦ areaGainProfile (G.alphaHyd 2 p.1 p.2)) '' S, y ≤ 1 := by
      rintro _ ⟨p, _, rfl⟩; exact (hconst p).le
    have h00_val : (fun p : ℝ × ℝ ↦ areaGainProfile (G.alphaHyd 2 p.1 p.2)) (0, 0) = 1 :=
      hconst (0, 0)
    exact le_antisymm (csSup_le ⟨_, ⟨(0, 0), h00_mem, rfl⟩⟩ hle)
      (le_csSup ⟨1, hle⟩ ⟨(0, 0), h00_mem, h00_val⟩)
  have hK30 : G.paperK 3 0 = 1 := by
    rw [WellboreGeometry.paperK_def]; simp
  have hK32 : G.paperK 3 2 = 1 := by
    rw [WellboreGeometry.paperK_def]; simp [G]
  exact ⟨hK00, hK10, hK20, hK30, hK32⟩

private def chi014Deriv (z : ℝ) : ℝ :=
  if z ∈ Icc (0 : ℝ) (1 / 4) then
    8 * Real.pi * Real.sin (4 * Real.pi * z) * Real.cos (4 * Real.pi * z)
  else 0

private lemma chi014_mem_Icc (z : ℝ) : StabilityCounterexamples.chi014 z ∈ Icc (0 : ℝ) 1 := by
  simp only [StabilityCounterexamples.chi014]; split_ifs
  · exact ⟨sq_nonneg _, Real.sin_sq_le_one _⟩
  · exact ⟨le_rfl, zero_le_one⟩

private lemma hasDerivAt_chi014 (z : ℝ) :
    HasDerivAt StabilityCounterexamples.chi014 (chi014Deriv z) z := by
  let g : ℝ → ℝ := fun ζ ↦ Real.sin (4 * Real.pi * ζ) ^ 2
  let g' : ℝ → ℝ := fun ζ ↦ 8 * Real.pi * Real.sin (4 * Real.pi * ζ) * Real.cos (4 * Real.pi * ζ)
  have hg : ∀ ζ, HasDerivAt g (g' ζ) ζ := fun ζ ↦
    (((Real.hasDerivAt_sin (4 * Real.pi * ζ)).comp ζ
      ((hasDerivAt_id ζ).const_mul (4 * Real.pi))).pow 2).congr_deriv (by dsimp [g']; ring)
  have hsqz : ∀ {ζ₀}, StabilityCounterexamples.chi014 ζ₀ = 0 → g ζ₀ = 0 → g' ζ₀ = 0 →
      HasDerivAt StabilityCounterexamples.chi014 0 ζ₀ := fun hc₀ hg₀ hg'₀ ↦ by
    rw [hasDerivAt_iff_tendsto]
    refine squeeze_zero (fun _ ↦ by positivity) (fun x ↦ ?_)
      (hasDerivAt_iff_tendsto.mp ((hg _).congr_deriv hg'₀))
    simp only [hc₀, hg₀, sub_zero, mul_zero, smul_eq_mul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (abs_nonneg _))
    dsimp only [StabilityCounterexamples.chi014, g]; split_ifs
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _
  by_cases hz0 : z < 0
  · rw [show chi014Deriv z = 0 from ite_eq_right fun h ↦ by linarith [h.1]]
    exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hz0) fun ζ hζ ↦
        ite_eq_right fun h ↦ by linarith [mem_Iio.mp hζ, h.1])
  · push Not at hz0; rcases eq_or_lt_of_le hz0 with rfl | hz0_pos
    · rw [show chi014Deriv 0 = 0 by dsimp [chi014Deriv]; split_ifs <;> simp]
      exact hsqz (by dsimp [StabilityCounterexamples.chi014]; split_ifs <;> simp)
        (by dsimp [g]; simp) (by dsimp [g']; simp)
    · by_cases hz1 : z < 1 / 4
      · rw [show chi014Deriv z = g' z from ite_eq_left ⟨hz0_pos.le, hz1.le⟩]
        exact (hg z).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Icc_mem_nhds hz0_pos hz1) fun ζ hζ ↦ ite_eq_left hζ)
      · push Not at hz1; rcases eq_or_lt_of_le hz1 with rfl | hz1_gt
        · have hs1 : Real.sin (4 * Real.pi * (1 / 4 : ℝ)) = 0 := by
            rw [show 4 * Real.pi * (1 / 4 : ℝ) = Real.pi by ring, Real.sin_pi]
          rw [show chi014Deriv (1 / 4) = 0 by
            dsimp [chi014Deriv]; rw [ite_eq_left ⟨by norm_num, by norm_num⟩, hs1]; ring]
          exact hsqz
            (by dsimp [StabilityCounterexamples.chi014]
                rw [ite_eq_left ⟨by norm_num, by norm_num⟩, hs1]; norm_num)
            (by dsimp [g]; rw [hs1]; norm_num)
            (by dsimp [g']; rw [hs1]; ring)
        · rw [show chi014Deriv z = 0 from ite_eq_right fun h ↦ by linarith [h.2]]
          exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq
            (Filter.eventually_of_mem (Ioi_mem_nhds hz1_gt) fun ζ hζ ↦
              ite_eq_right fun h ↦ by linarith [mem_Ioi.mp hζ, h.2])

private lemma continuous_chi014 : Continuous StabilityCounterexamples.chi014 :=
  continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_chi014 z).continuousAt

private lemma continuous_chi014Deriv : Continuous chi014Deriv := by
  have heq : chi014Deriv = fun z ↦
      4 * Real.pi * Real.sin (8 * Real.pi * min (max z 0) (1 / 4)) := by
    ext z; simp only [chi014Deriv, mem_Icc]
    by_cases h1 : z < 0
    · rw [ite_eq_right (fun h ↦ by linarith [h.1]), max_eq_right h1.le, min_eq_left (by norm_num),
        mul_zero, Real.sin_zero, mul_zero]
    · push Not at h1; by_cases h2 : z ≤ 1 / 4
      · rw [ite_eq_left ⟨h1, h2⟩, max_eq_left h1, min_eq_left h2,
          show 8 * Real.pi * z = 2 * (4 * Real.pi * z) by ring, Real.sin_two_mul]; ring
      · push Not at h2
        rw [ite_eq_right (fun h ↦ by linarith [h.2]), max_eq_left h1, min_eq_right h2.le,
          show 8 * Real.pi * (1 / 4 : ℝ) = 2 * Real.pi by ring, Real.sin_two_pi, mul_zero]
  rw [heq]
  exact continuous_const.mul (Real.continuous_sin.comp
    (continuous_const.mul ((continuous_id.max continuous_const).min continuous_const)))

private lemma abs_chi014Deriv_le (z : ℝ) : |chi014Deriv z| ≤ 8 * Real.pi := by
  simp only [chi014Deriv]; split_ifs
  · rw [abs_mul, abs_mul, abs_of_pos (by positivity [Real.pi_pos]), mul_assoc]
    have hm : |Real.sin (4 * Real.pi * z)| * |Real.cos (4 * Real.pi * z)| ≤ 1 :=
      (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans
        (Real.abs_cos_le_one _)
    exact mul_le_of_le_one_right (by positivity [Real.pi_pos]) hm
  · rw [abs_zero]; positivity [Real.pi_pos]

private lemma const_coeff_integrating_factor {s₀ t a c : ℝ} (hst : s₀ ≤ t)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc s₀ t)) (hg : ContinuousOn g (Icc s₀ t))
    (heq : ∀ τ ∈ Icc s₀ t, f τ = c + ∫ s in s₀..τ, (a * f s + g s)) :
    Real.exp (-a * t) * f t - Real.exp (-a * s₀) * c =
      ∫ s in s₀..t, Real.exp (-a * s) * g s := by
  let cl : ℝ → ℝ := fun r ↦ min (max r s₀) t
  have hcl_c : Continuous cl := (continuous_id.max continuous_const).min continuous_const
  have hcl_mem : ∀ r, cl r ∈ Icc s₀ t := fun r ↦
    ⟨le_min (le_max_right r s₀) hst, min_le_right _ t⟩
  have hcl_eq : ∀ r ∈ Icc s₀ t, cl r = r := fun r hr ↦ by
    simp [cl, max_eq_left hr.1, min_eq_left hr.2]
  let f₁ : ℝ → ℝ := fun r ↦ f (cl r)
  let g₁ : ℝ → ℝ := fun r ↦ g (cl r)
  have hf₁ : Continuous f₁ := hf.comp_continuous hcl_c hcl_mem
  have hg₁ : Continuous g₁ := hg.comp_continuous hcl_c hcl_mem
  let F : ℝ → ℝ := fun τ ↦ c + ∫ s in s₀..τ, (a * f₁ s + g₁ s)
  have hF_eq : ∀ τ ∈ Icc s₀ t, F τ = f τ := fun τ hτ ↦ by
    rw [heq τ hτ]; refine congrArg (c + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
    rw [uIcc_of_le hτ.1] at hs; simp [f₁, g₁, hcl_eq s ⟨hs.1, hs.2.trans hτ.2⟩]
  have hd : ∀ s ∈ Icc s₀ t,
      HasDerivAt (fun τ ↦ Real.exp (-a * τ) * F τ) (Real.exp (-a * s) * g₁ s) s := fun s hs ↦ by
    have hE := ((hasDerivAt_id s).const_mul (-a)).exp
    have hFi := (((hf₁.const_mul a).add hg₁).integral_hasStrictDerivAt s₀ s).hasDerivAt.const_add c
    refine (hE.mul hFi).congr_deriv ?_
    change Real.exp (-a * s) * (-a * 1) * F s +
      Real.exp (-a * s) * (a * f₁ s + g₁ s) = Real.exp (-a * s) * g₁ s
    have hFs : F s = f₁ s := by rw [hF_eq s hs]; simp [f₁, hcl_eq s hs]
    rw [hFs]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hd s (by rwa [uIcc_of_le hst] at hs))
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hg₁).intervalIntegrable
      s₀ t)
  rw [hF_eq t ⟨hst, le_rfl⟩, show F s₀ = c by simp [F]] at hftc; rw [← hftc]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hst] at hs; simp [g₁, hcl_eq s hs]

private lemma oscillatory_source_integral_bound {N z t s₁ : ℝ} (hN : 0 < N)
    (hs₁ : 0 ≤ s₁) (hst : s₁ ≤ t) (ht1 : t ≤ 1) :
    |∫ s in s₁..t, StabilityCounterexamples.chi014 (z + t - 2 * s) *
        Real.sin (N * (z + t - 2 * s))| ≤ (1 + 8 * Real.pi) / N := by
  let Φ : ℝ → ℝ := fun s ↦
    1 / (2 * N) * StabilityCounterexamples.chi014 (z + t - 2 * s) * Real.cos (N * (z + t - 2 * s))
  let rem : ℝ → ℝ := fun s ↦
    1 / N * chi014Deriv (z + t - 2 * s) * Real.cos (N * (z + t - 2 * s))
  let osc : ℝ → ℝ := fun s ↦
    StabilityCounterexamples.chi014 (z + t - 2 * s) * Real.sin (N * (z + t - 2 * s))
  have hlin : ∀ s, HasDerivAt (fun τ ↦ z + t - 2 * τ) (-2) s := fun s ↦
    ((hasDerivAt_const s (z + t)).sub ((hasDerivAt_id s).const_mul 2)).congr_deriv (by ring)
  have hdΦ : ∀ s, HasDerivAt Φ (osc s - rem s) s := fun s ↦ by
    have hc := (hasDerivAt_chi014 (z + t - 2 * s)).comp s (hlin s)
    have hcos := (Real.hasDerivAt_cos (N * (z + t - 2 * s))).comp s ((hlin s).const_mul N)
    exact ((hc.const_mul (1 / (2 * N))).mul hcos).congr_deriv
      (by dsimp [osc, rem]; field_simp [hN.ne']; ring)
  have hosc_c : Continuous osc :=
    (continuous_chi014.comp (continuous_const.sub (continuous_const.mul continuous_id))).mul
      (Real.continuous_sin.comp (continuous_const.mul
        (continuous_const.sub (continuous_const.mul continuous_id))))
  have hrem_c : Continuous rem :=
    (continuous_const.mul (continuous_chi014Deriv.comp
      (continuous_const.sub (continuous_const.mul continuous_id)))).mul
      (Real.continuous_cos.comp (continuous_const.mul
        (continuous_const.sub (continuous_const.mul continuous_id))))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hdΦ s)
    ((hosc_c.sub hrem_c).intervalIntegrable s₁ t)
  rw [intervalIntegral.integral_sub (hosc_c.intervalIntegrable s₁ t)
    (hrem_c.intervalIntegrable s₁ t)] at hftc
  have heq : ∫ s in s₁..t, osc s = Φ t - Φ s₁ + ∫ s in s₁..t, rem s := by linarith
  have hΦ_bd : ∀ s, |Φ s| ≤ 1 / (2 * N) := fun s ↦ by
    have hpos : 0 < 1 / (2 * N) := div_pos one_pos (mul_pos (by norm_num) hN)
    dsimp [Φ]
    rw [abs_mul, abs_mul, abs_of_pos hpos, abs_of_nonneg (chi014_mem_Icc _).1, mul_assoc]
    have hprod : StabilityCounterexamples.chi014 (z + t - 2 * s) *
        |Real.cos (N * (z + t - 2 * s))| ≤ 1 := by
      nlinarith [(chi014_mem_Icc (z + t - 2 * s)).2, Real.abs_cos_le_one (N * (z + t - 2 * s)),
        abs_nonneg (Real.cos (N * (z + t - 2 * s)))]
    exact (mul_le_mul_of_nonneg_left hprod hpos.le).trans_eq (mul_one _)
  have hrem_bd : |∫ s in s₁..t, rem s| ≤ 8 * Real.pi / N := by
    have hinv : 0 < 1 / N := div_pos one_pos hN
    have hpt : ∀ s ∈ Ioc s₁ t, ‖rem s‖ ≤ 8 * Real.pi / N := fun s _ ↦ by
      rw [Real.norm_eq_abs]; dsimp [rem]
      rw [abs_mul, abs_mul, abs_of_pos hinv, mul_assoc]
      have hp : |chi014Deriv (z + t - 2 * s)| * |Real.cos (N * (z + t - 2 * s))| ≤
          8 * Real.pi := by
        nlinarith [abs_chi014Deriv_le (z + t - 2 * s), Real.abs_cos_le_one (N * (z + t - 2 * s)),
          abs_nonneg (chi014Deriv (z + t - 2 * s)),
          abs_nonneg (Real.cos (N * (z + t - 2 * s))), Real.pi_pos]
      exact (mul_le_mul_of_nonneg_left hp hinv.le).trans_eq (by ring)
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := s₁) (b := t)
      (by rwa [uIoc_of_le hst])
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] at hint
    exact hint.trans (mul_le_of_le_one_right (div_pos (mul_pos (by norm_num) Real.pi_pos) hN).le
      (by linarith))
  rw [heq]
  have ht1 := abs_add_le (Φ t - Φ s₁) (∫ s in s₁..t, rem s)
  have ht2 := abs_sub (Φ t) (Φ s₁)
  have hsum : 1 / (2 * N) + 1 / (2 * N) + 8 * Real.pi / N = (1 + 8 * Real.pi) / N := by
    field_simp [hN.ne']; ring
  linarith [hΦ_bd t, hΦ_bd s₁]

private lemma tapered_eps_exp_bound :
    2 * (8 * (1 + 8 * Real.pi) / StabilityCounterexamples.taperedFreqN) *
      Real.exp (16 * (3 / 4 : ℝ)) ≤ 1 / 2 := by
  set N := StabilityCounterexamples.taperedFreqN
  have hN_pos : 0 < N := by
    dsimp [N, StabilityCounterexamples.taperedFreqN]; positivity [Real.pi_pos]
  have hexp12 : Real.exp (16 * (3 / 4 : ℝ)) < (3 : ℝ) ^ 12 := by
    rw [show (16 : ℝ) * (3 / 4 : ℝ) = (12 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le (by norm_num)
  have h1 : 1 + 8 * Real.pi < 33 := by linarith [Real.pi_lt_four]
  have h2 := mul_lt_mul'' h1 hexp12 (by positivity [Real.pi_pos]) (Real.exp_pos _).le
  have hnum : 16 * (1 + 8 * Real.pi) * Real.exp (16 * (3 / 4 : ℝ)) < 4 * 10 ^ 8 := by
    linarith [show (16 : ℝ) * (33 * (3 : ℝ) ^ 12) < 4 * 10 ^ 8 by norm_num]
  have hN_gt : 8 * 10 ^ 8 < N := by
    dsimp [N, StabilityCounterexamples.taperedFreqN]
    nlinarith [Real.pi_gt_three]
  rw [show 2 * (8 * (1 + 8 * Real.pi) / N) * Real.exp (16 * (3 / 4 : ℝ)) =
    (16 * (1 + 8 * Real.pi) * Real.exp (16 * (3 / 4 : ℝ))) / N by ring, div_le_iff₀ hN_pos]
  linarith

private lemma flaredPipeGeometry_packet_amplification :
    let G := StabilityCounterexamples.flaredPipeGeometry
    let R := table1KelvinVoigtRheology
    let w₀ := StabilityCounterexamples.taperedInitW0
    ∃ (X : ℝ → ℝ → FrBDIdx 1 1 → ℝ) (w : ℝ → ℝ → Fin 8 → ℝ),
      IsGlobalGeneralisedSolution G.waveSpeed (frbdRiemannSource R) (G.pdeRiemannSource 0 0 0)
        (0 : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 3 → ℝ) → (Fin 8 → ℝ)) 0 0 w₀ X w ∧
      (∀ T ≥ 0, ∀ X' w',
        IsGeneralisedSolutionOn G.waveSpeed (frbdRiemannSource R) (G.pdeRiemannSource 0 0 0)
          (0 : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 3 → ℝ) → (Fin 8 → ℝ)) 0 0 w₀ X' w' T →
        ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, X' z t = X z t ∧ w' z t = w z t) ∧
      (1 / 2 : ℝ) * Real.exp 7 ≤ w (7 / 8) (3 / 4) 0 ∧
      500 < w (7 / 8) (3 / 4) 0 ∧
      (200 : ℝ) < riemannSubsysNorm (fun z ↦ w z (3 / 4)) 0 := by
  intro G R w₀
  let N := StabilityCounterexamples.taperedFreqN
  have hN_pos : 0 < N := by
    dsimp [N, StabilityCounterexamples.taperedFreqN]; positivity [Real.pi_pos]
  have hw₀_cont : Continuous w₀ := by
    refine continuous_pi fun m ↦ ?_
    fin_cases m <;> dsimp [w₀, StabilityCounterexamples.taperedInitW0]
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        continuous_chi014).mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    all_goals exact continuous_const
  have hw₀_0 : w₀ 0 = 0 := by
    ext m; fin_cases m <;> simp [w₀, StabilityCounterexamples.taperedInitW0,
      StabilityCounterexamples.chi014]
  have hw₀_1 : w₀ 1 = 0 := by
    have hc1 : StabilityCounterexamples.chi014 1 = 0 := by
      dsimp [StabilityCounterexamples.chi014]; rw [ite_eq_right (by norm_num)]
    ext m; fin_cases m
    · simp [w₀, StabilityCounterexamples.taperedInitW0, hc1]
    all_goals rfl
  have hcompat :
      ZerothOrderCompatible (0 : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 3 → ℝ) → (Fin 8 → ℝ)) w₀ 0 := by
    rw [zerothOrderCompatible_iff_packBoundaryVec, hw₀_0, hw₀_1]; simp
  obtain ⟨X, w, hglob, huniq⟩ := global_sol_zero_drag G
    (fun z _ ↦ hasDerivWithinAt_const z (Icc (0 : ℝ) 1) 0) hw₀_cont.continuousOn hcompat
  let T : ℝ := 3 / 4
  have hsol := hglob T (by norm_num) ENNReal.coe_lt_top
  let ψ₀ : ℝ → ℝ := fun ζ ↦ StabilityCounterexamples.chi014 ζ * Real.sin (N * ζ)
  let ψp : ℝ → ℝ → ℝ := fun z t ↦ Real.exp (-8 * z) * w z t 0
  let ψm : ℝ → ℝ → ℝ := fun z t ↦ Real.exp (-8 * z) * w z t 4
  let ep : ℝ → ℝ → ℝ := fun z t ↦ ψp z t - ψ₀ (z - t)
  let em : ℝ → ℝ → ℝ := fun z t ↦ ψm z t
  have hψp_eq : ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T,
      ψp z t = ψ₀ (z - t) - 8 * ∫ s in max 0 (t - z)..t, ψm (z - t + s) s := by
    intro z hz t ht
    let s₀ := max 0 (t - z)
    have hs₀_t : s₀ ≤ t := max_le ht.1 (by linarith [hz.1])
    let ζ : ℝ → ℝ := fun τ ↦ z - t + τ
    let c₀ : ℝ := if t - z ≤ 0 then w₀ (z - t) 0 else 0
    have hζ_mem : ∀ τ ∈ Icc s₀ t, ζ τ ∈ Icc (0 : ℝ) 1 ∧ τ ∈ Icc (0 : ℝ) T := fun τ hτ ↦
      ⟨⟨by dsimp [ζ]; linarith [(le_max_right 0 (t - z)).trans hτ.1],
        by dsimp [ζ]; linarith [hz.2, hτ.2]⟩,
       ⟨(le_max_left 0 (t - z)).trans hτ.1, hτ.2.trans ht.2⟩⟩
    have hf_c : ContinuousOn (fun τ ↦ w (ζ τ) τ 0) (Icc s₀ t) :=
      (hsol.cont_w 0).comp ((continuous_const.add continuous_id).prodMk continuous_id).continuousOn
        fun τ hτ ↦ ⟨(hζ_mem τ hτ).1, (hζ_mem τ hτ).2⟩
    have hg_c : ContinuousOn (fun τ ↦ -8 * w (ζ τ) τ 4) (Icc s₀ t) :=
      continuousOn_const.mul ((hsol.cont_w 4).comp
        ((continuous_const.add continuous_id).prodMk continuous_id).continuousOn
        fun τ hτ ↦ ⟨(hζ_mem τ hτ).1, (hζ_mem τ hτ).2⟩)
    have hode : ∀ τ ∈ Icc s₀ t,
        w (ζ τ) τ 0 = c₀ + ∫ s in s₀..τ, (8 * w (ζ s) s 0 + (-8 * w (ζ s) s 4)) := by
      intro τ hτ
      have hp := hsol.pde_pos_eq (ζ τ) (hζ_mem τ hτ).1 τ (hζ_mem τ hτ).2 0
      have hhp : hitPos G.waveSpeed 0 (ζ τ) τ = t - z := by
        simp [hitPos_eq, G, StabilityCounterexamples.flaredPipeGeometry_waveSpeed, ζ]
      have hcp : ∀ s, charPos G.waveSpeed 0 (ζ τ) τ s = ζ s := fun s ↦ by
        simp [charPos_eq, G, StabilityCounterexamples.flaredPipeGeometry_waveSpeed, ζ]; ring
      simp only [hhp, hcp, wPos_apply, Pi.zero_apply] at hp
      change w (ζ τ) τ 0 =
        if t - z ≤ 0 then w₀ (ζ 0) 0 + ∫ s in 0..τ,
          G.pdeRiemannSource 0 0 0 (X (ζ s) s) (w (ζ s) s) (ζ s) 0
        else 0 + ∫ s in t - z..τ,
          G.pdeRiemannSource 0 0 0 (X (ζ s) s) (w (ζ s) s) (ζ s) 0 at hp
      rw [hp]
      by_cases htz : t - z ≤ 0
      · have hs₀_0 : s₀ = 0 := max_eq_left htz
        simp only [htz, ↓reduceIte, c₀, hs₀_0]
        rw [show ζ 0 = z - t by dsimp [ζ]; ring]
        refine congrArg (w₀ (z - t) 0 + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
        rw [uIcc_of_le ((le_max_left 0 (t - z)).trans hτ.1)] at hs
        rw [(flaredPipeGeometry_pdeRiemannSource_04 _ _
          (hζ_mem s ⟨by rw [hs₀_0]; exact hs.1, hs.2.trans hτ.2⟩).1).1]; ring
      · have hs₀_eq : s₀ = t - z := max_eq_right (le_of_not_ge htz)
        simp only [htz, ↓reduceIte, c₀, hs₀_eq, zero_add]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le (by rw [← hs₀_eq]; exact hτ.1)] at hs
        rw [(flaredPipeGeometry_pdeRiemannSource_04 _ _
          (hζ_mem s ⟨by rw [hs₀_eq]; exact hs.1, hs.2.trans hτ.2⟩).1).1]; ring
    have hmul := congrArg (Real.exp (-8 * (z - t)) * ·)
      (const_coeff_integrating_factor hs₀_t hf_c hg_c hode)
    have hexp_t : Real.exp (-8 * (z - t)) * (Real.exp (-8 * t) * w (ζ t) t 0) = ψp z t := by
      dsimp [ψp, ζ]; rw [← mul_assoc, ← Real.exp_add,
        show -8 * (z - t) + -8 * t = -8 * z by ring, show z - t + t = z by ring]
    have hexp_0 : Real.exp (-8 * (z - t)) * (Real.exp (-8 * s₀) * c₀) = ψ₀ (z - t) := by
      by_cases htz : t - z ≤ 0
      · simp only [c₀, htz, ↓reduceIte, max_eq_left htz, mul_zero, Real.exp_zero, one_mul,
          w₀, StabilityCounterexamples.taperedInitW0, Matrix.cons_val_zero, ψ₀, s₀]
        rw [← mul_assoc, ← mul_assoc, ← Real.exp_add,
          show -8 * (z - t) + 8 * (z - t) = 0 by ring, Real.exp_zero, one_mul]
      · have hz_neg : ¬(z - t ∈ Icc (0 : ℝ) (1 / 4)) := fun h ↦ htz (by linarith [h.1])
        dsimp [c₀, ψ₀, StabilityCounterexamples.chi014]
        rw [ite_eq_right htz, ite_eq_right hz_neg]; ring
    rw [mul_sub, hexp_t, hexp_0, ← intervalIntegral.integral_const_mul] at hmul
    have hint_eq : (∫ s in s₀..t,
        Real.exp (-8 * (z - t)) * (Real.exp (-8 * s) * (-8 * w (ζ s) s 4))) =
        -8 * ∫ s in s₀..t, ψm (z - t + s) s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp [ψm, ζ]
      rw [← mul_assoc, ← Real.exp_add, show -8 * (z - t) + -8 * s = -8 * (z - t + s) by ring]; ring
    linarith [hmul, hint_eq]
  have hψm_eq : ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T,
      ψm z t = 8 * ∫ s in max 0 (t - (1 - z))..t, ψp (z + t - s) s := by
    intro z hz t ht
    let s₁ := max 0 (t - (1 - z))
    have hs₁_t : s₁ ≤ t := max_le ht.1 (by linarith [hz.2])
    let ξ : ℝ → ℝ := fun τ ↦ z + t - τ
    have hξ_mem : ∀ τ ∈ Icc s₁ t, ξ τ ∈ Icc (0 : ℝ) 1 ∧ τ ∈ Icc (0 : ℝ) T := fun τ hτ ↦
      ⟨⟨by dsimp [ξ]; linarith [hz.1, hτ.2],
        by dsimp [ξ]; linarith [(le_max_right 0 (t - (1 - z))).trans hτ.1]⟩,
       ⟨(le_max_left 0 (t - (1 - z))).trans hτ.1, hτ.2.trans ht.2⟩⟩
    have hf_c : ContinuousOn (fun τ ↦ w (ξ τ) τ 4) (Icc s₁ t) :=
      (hsol.cont_w 4).comp ((continuous_const.sub continuous_id).prodMk continuous_id).continuousOn
        fun τ hτ ↦ ⟨(hξ_mem τ hτ).1, (hξ_mem τ hτ).2⟩
    have hg_c : ContinuousOn (fun τ ↦ 8 * w (ξ τ) τ 0) (Icc s₁ t) :=
      continuousOn_const.mul ((hsol.cont_w 0).comp
        ((continuous_const.sub continuous_id).prodMk continuous_id).continuousOn
        fun τ hτ ↦ ⟨(hξ_mem τ hτ).1, (hξ_mem τ hτ).2⟩)
    have hode : ∀ τ ∈ Icc s₁ t,
        w (ξ τ) τ 4 = 0 + ∫ s in s₁..τ, ((-8) * w (ξ s) s 4 + 8 * w (ξ s) s 0) := by
      intro τ hτ
      have hn := hsol.pde_neg_eq (ξ τ) (hξ_mem τ hτ).1 τ (hξ_mem τ hτ).2 0
      have hhn : hitNeg G.waveSpeed 0 (ξ τ) τ = t - (1 - z) := by
        simp [hitNeg_eq, G, StabilityCounterexamples.flaredPipeGeometry_waveSpeed, ξ]; ring
      have hcn : ∀ s, charNeg G.waveSpeed 0 (ξ τ) τ s = ξ s := fun s ↦ by
        simp [charNeg_eq, G, StabilityCounterexamples.flaredPipeGeometry_waveSpeed, ξ]
      simp only [hhn, hcn, wNeg_apply, Pi.zero_apply] at hn
      change w (ξ τ) τ 4 =
        if t - (1 - z) ≤ 0 then w₀ (ξ 0) 4 + ∫ s in 0..τ,
          G.pdeRiemannSource 0 0 0 (X (ξ s) s) (w (ξ s) s) (ξ s) 4
        else 0 + ∫ s in t - (1 - z)..τ,
          G.pdeRiemannSource 0 0 0 (X (ξ s) s) (w (ξ s) s) (ξ s) 4 at hn
      rw [hn]
      have hw04 : w₀ (ξ 0) 4 = 0 := rfl
      by_cases htz : t - (1 - z) ≤ 0
      · have hs₁_0 : s₁ = 0 := max_eq_left htz
        simp only [htz, ↓reduceIte, hw04, hs₁_0]
        refine congrArg (0 + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
        rw [uIcc_of_le ((le_max_left 0 _).trans hτ.1)] at hs
        rw [(flaredPipeGeometry_pdeRiemannSource_04 _ _
          (hξ_mem s ⟨by rw [hs₁_0]; exact hs.1, hs.2.trans hτ.2⟩).1).2]; ring
      · have hs₁_eq : s₁ = t - (1 - z) := max_eq_right (le_of_not_ge htz)
        simp only [htz, ↓reduceIte, hs₁_eq]
        refine congrArg (0 + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
        rw [uIcc_of_le (by rw [← hs₁_eq]; exact hτ.1)] at hs
        rw [(flaredPipeGeometry_pdeRiemannSource_04 _ _
          (hξ_mem s ⟨by rw [hs₁_eq]; exact hs.1, hs.2.trans hτ.2⟩).1).2]; ring
    have hif := const_coeff_integrating_factor hs₁_t hf_c hg_c hode
    simp only [mul_zero, sub_zero] at hif
    have hmul := congrArg (Real.exp (-8 * (z + t)) * ·) hif
    have hexp_t : Real.exp (-8 * (z + t)) * (Real.exp (-(-8) * t) * w (ξ t) t 4) = ψm z t := by
      dsimp [ψm, ξ]; rw [← mul_assoc, ← Real.exp_add,
        show -8 * (z + t) + -(-8) * t = -8 * z by ring, show z + t - t = z by ring]
    rw [hexp_t, ← intervalIntegral.integral_const_mul] at hmul
    rw [hmul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp [ψp, ξ]
    rw [← mul_assoc, ← Real.exp_add, show -8 * (z + t) + - -8 * s = -8 * (z + t - s) by ring]; ring
  let εN : ℝ := 8 * (1 + 8 * Real.pi) / N
  have hεN_nn : 0 ≤ εN := by dsimp [εN]; positivity [Real.pi_pos]
  let Rect : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T
  let weight : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-16 * p.2) * max |ep p.1 p.2| |em p.1 p.2|
  have hep_c : ContinuousOn (fun p : ℝ × ℝ ↦ ep p.1 p.2) Rect :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn.mul
      (hsol.cont_w 0)).sub
      (((continuous_chi014.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).comp
        (continuous_fst.sub continuous_snd)).continuousOn)
  have hem_c : ContinuousOn (fun p : ℝ × ℝ ↦ em p.1 p.2) Rect :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn.mul
      (hsol.cont_w 4)
  have hweight_c : ContinuousOn weight Rect :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn.mul
      (hep_c.abs.sup hem_c.abs)
  have hRect_c : IsCompact Rect := isCompact_Icc.prod isCompact_Icc
  obtain ⟨⟨zStar, tStar⟩, ⟨hzStar, htStar⟩, hmax⟩ :=
    hRect_c.exists_isMaxOn ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, by norm_num⟩⟩ hweight_c
  dsimp only at hzStar htStar
  let M := weight (zStar, tStar)
  have hM_nn : 0 ≤ M :=
    mul_nonneg (Real.exp_pos _).le (le_max_of_le_left (abs_nonneg _))
  have hpt_bd : ∀ z ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) T,
      |ep z s| ≤ M * Real.exp (16 * s) ∧ |em z s| ≤ M * Real.exp (16 * s) := fun z hz s hs ↦ by
    have hm := mul_le_mul_of_nonneg_right (hmax (show (z, s) ∈ Rect from ⟨hz, hs⟩))
      (Real.exp_pos (16 * s)).le
    have hsimp : weight (z, s) * Real.exp (16 * s) = max |ep z s| |em z s| := by
      dsimp [weight]; rw [mul_comm _ (max _ _), mul_assoc, ← Real.exp_add,
        show -16 * s + 16 * s = 0 by ring, Real.exp_zero, mul_one]
    rw [hsimp] at hm; exact ⟨(le_max_left _ _).trans hm, (le_max_right _ _).trans hm⟩
  have hint_exp : ∀ s₀, 0 ≤ s₀ → s₀ ≤ tStar →
      8 * ∫ s in s₀..tStar, M * Real.exp (16 * s) ≤ (M / 2) * Real.exp (16 * tStar) := by
    intro s₀ _ _
    have hd : ∀ s : ℝ, HasDerivAt (fun τ ↦ (M / 16) * Real.exp (16 * τ))
        (M * Real.exp (16 * s)) s := fun s ↦
      ((((hasDerivAt_id s).const_mul 16).exp).const_mul (M / 16)).congr_deriv
        (by dsimp only [id]; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable s₀ tStar)
    rw [hftc]; linarith [show 0 ≤ (M / 16) * Real.exp (16 * s₀) by positivity]
  have hep_star : |ep zStar tStar| ≤ (M / 2) * Real.exp (16 * tStar) := by
    have heq : ep zStar tStar = -8 * ∫ s in max 0 (tStar - zStar)..tStar,
        em (zStar - tStar + s) s := by
      dsimp [ep, em]; linarith [hψp_eq zStar hzStar tStar htStar]
    let s₀ := max 0 (tStar - zStar)
    have hs₀_nn : 0 ≤ s₀ := le_max_left 0 _
    have hs₀_t : s₀ ≤ tStar := max_le htStar.1 (by linarith [hzStar.1])
    rw [heq, abs_mul, abs_of_neg (by norm_num : (-8 : ℝ) < 0), neg_neg]
    have hcont1 : ContinuousOn (fun s ↦ |em (zStar - tStar + s) s|) (Icc s₀ tStar) :=
      hem_c.abs.comp ((continuous_const.add continuous_id).prodMk continuous_id).continuousOn
        fun s hs ↦ by
          change zStar - tStar + s ∈ Icc (0 : ℝ) 1 ∧ s ∈ Icc (0 : ℝ) T
          exact ⟨⟨by linarith [(le_max_right 0 (tStar - zStar)).trans hs.1],
            by linarith [hzStar.2, hs.2]⟩, ⟨hs₀_nn.trans hs.1, hs.2.trans htStar.2⟩⟩
    have hcont2 : Continuous (fun s ↦ M * Real.exp (16 * s)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have h2 := intervalIntegral.integral_mono_on (μ := volume) hs₀_t
      (hcont1.intervalIntegrable_of_Icc hs₀_t) (hcont2.intervalIntegrable s₀ tStar)
      fun s hs ↦ (hpt_bd (zStar - tStar + s)
        ⟨by linarith [(le_max_right 0 (tStar - zStar)).trans hs.1],
          by linarith [hzStar.2, hs.2]⟩
        s ⟨hs₀_nn.trans hs.1, hs.2.trans htStar.2⟩).2
    exact (mul_le_mul_of_nonneg_left
      ((intervalIntegral.abs_integral_le_integral_abs hs₀_t).trans h2) (by norm_num)).trans
      (hint_exp s₀ hs₀_nn hs₀_t)
  have hem_star : |em zStar tStar| ≤ εN + (M / 2) * Real.exp (16 * tStar) := by
    let s₁ := max 0 (tStar - (1 - zStar))
    have hs₁_nn : 0 ≤ s₁ := le_max_left 0 _
    have hs₁_t : s₁ ≤ tStar := max_le htStar.1 (by linarith [hzStar.2])
    have h1_c : Continuous (fun s ↦ ψ₀ (zStar + tStar - 2 * s)) :=
      (continuous_chi014.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).comp
        (continuous_const.sub (continuous_const.mul continuous_id))
    have h2_c : ContinuousOn (fun s ↦ ep (zStar + tStar - s) s) (Icc s₁ tStar) :=
      hep_c.comp ((continuous_const.sub continuous_id).prodMk continuous_id).continuousOn
        fun s hs ↦ by
          change zStar + tStar - s ∈ Icc (0 : ℝ) 1 ∧ s ∈ Icc (0 : ℝ) T
          exact ⟨⟨by linarith [hzStar.1, hs.2],
            by linarith [(le_max_right 0 (tStar - (1 - zStar))).trans hs.1]⟩,
            ⟨hs₁_nn.trans hs.1, hs.2.trans htStar.2⟩⟩
    have hsplit : em zStar tStar =
        8 * (∫ s in s₁..tStar, ψ₀ (zStar + tStar - 2 * s)) +
        8 * (∫ s in s₁..tStar, ep (zStar + tStar - s) s) := by
      dsimp [em]; rw [hψm_eq zStar hzStar tStar htStar, ← mul_add,
        ← intervalIntegral.integral_add (h1_c.intervalIntegrable s₁ tStar)
          (h2_c.intervalIntegrable_of_Icc hs₁_t)]
      congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp [ep]; rw [show (zStar + tStar - s) - s = zStar + tStar - 2 * s by ring]; ring
    have hosc := oscillatory_source_integral_bound (z := zStar) hN_pos hs₁_nn hs₁_t
      (htStar.2.trans (by norm_num))
    have hI1 : |8 * ∫ s in s₁..tStar, ψ₀ (zStar + tStar - 2 * s)| ≤ εN := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      exact (mul_le_mul_of_nonneg_left hosc (by norm_num)).trans_eq (by dsimp [εN]; ring)
    have hcont2 : Continuous (fun s ↦ M * Real.exp (16 * s)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hI2 : |8 * ∫ s in s₁..tStar, ep (zStar + tStar - s) s| ≤
        (M / 2) * Real.exp (16 * tStar) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      have hm := intervalIntegral.integral_mono_on (μ := volume) hs₁_t
        (h2_c.abs.intervalIntegrable_of_Icc hs₁_t) (hcont2.intervalIntegrable s₁ tStar)
        fun s hs ↦ (hpt_bd (zStar + tStar - s)
          ⟨by linarith [hzStar.1, hs.2],
            by linarith [(le_max_right 0 (tStar - (1 - zStar))).trans hs.1]⟩
          s ⟨hs₁_nn.trans hs.1, hs.2.trans htStar.2⟩).1
      exact (mul_le_mul_of_nonneg_left
        ((intervalIntegral.abs_integral_le_integral_abs hs₁_t).trans hm) (by norm_num)).trans
        (hint_exp s₁ hs₁_nn hs₁_t)
    rw [hsplit]; exact (abs_add_le _ _).trans (add_le_add hI1 hI2)
  have hM_le : M ≤ 2 * εN := by
    have hm := mul_le_mul_of_nonneg_left
      (max_le (hep_star.trans (by linarith)) hem_star) (Real.exp_pos (-16 * tStar)).le
    have h1 : Real.exp (-16 * tStar) * (εN + (M / 2) * Real.exp (16 * tStar)) =
        Real.exp (-16 * tStar) * εN + M / 2 := by
      rw [mul_add, ← mul_assoc, mul_comm (Real.exp (-16 * tStar)) (M / 2), mul_assoc,
        ← Real.exp_add, show -16 * tStar + 16 * tStar = 0 by ring, Real.exp_zero, mul_one]
    have h2 : Real.exp (-16 * tStar) * εN ≤ εN :=
      mul_le_of_le_one_left hεN_nn (Real.exp_le_one_iff.mpr (by linarith [htStar.1]))
    change M ≤ _ at hm; linarith
  have hep_target : |ep (7 / 8) (3 / 4)| ≤ 1 / 2 := by
    have hbd := (hpt_bd (7 / 8) ⟨by norm_num, by norm_num⟩ (3 / 4) ⟨by norm_num, le_rfl⟩).1
    exact hbd.trans ((mul_le_mul_of_nonneg_right hM_le (Real.exp_pos _).le).trans
      tapered_eps_exp_bound)
  have hψ0_target : ψ₀ (7 / 8 - 3 / 4) = 1 := by
    rw [show (7 / 8 - 3 / 4 : ℝ) = 1 / 8 by ring]; dsimp [ψ₀]
    have hc : StabilityCounterexamples.chi014 (1 / 8) = 1 := by
      dsimp [StabilityCounterexamples.chi014]
      rw [ite_eq_left ⟨by norm_num, by norm_num⟩,
        show 4 * Real.pi * (1 / 8 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, one_pow]
    have hs : Real.sin (N * (1 / 8)) = 1 := by
      dsimp [N, StabilityCounterexamples.taperedFreqN]
      rw [show 4 * Real.pi * (1 + 4 * (10 ^ 8 : ℝ)) * (1 / 8 : ℝ) =
        Real.pi / 2 + ((10 ^ 8 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    rw [hc, hs, one_mul]
  have hψp_ge : 1 / 2 ≤ ψp (7 / 8) (3 / 4) := by
    have hlow := neg_abs_le (ep (7 / 8) (3 / 4))
    have hep' := hep_target
    dsimp only [ep] at hlow hep'
    linarith [hep', hψ0_target]
  have hw_ge : (1 / 2 : ℝ) * Real.exp 7 ≤ w (7 / 8) (3 / 4) 0 := by
    have hm := mul_le_mul_of_nonneg_left hψp_ge (Real.exp_pos 7).le
    have hsimp : Real.exp 7 * ψp (7 / 8) (3 / 4) = w (7 / 8) (3 / 4) 0 := by
      dsimp [ψp]; rw [← mul_assoc, ← Real.exp_add,
        show (7 : ℝ) + -8 * (7 / 8 : ℝ) = 0 by ring, Real.exp_zero, one_mul]
    linarith
  have hw_gt500 : 500 < w (7 / 8) (3 / 4) 0 := by
    have h7 : (1000 : ℝ) < Real.exp 7 := by
      have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have hpow : (2.7182818283 : ℝ) ^ 7 < Real.exp 7 := by
        rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) * (1 : ℝ) by ring_nf, Real.exp_nat_mul]
        exact pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
      linarith [show (1000 : ℝ) < (2.7182818283 : ℝ) ^ 7 by norm_num]
    linarith
  have hexit : (200 : ℝ) < riemannSubsysNorm (fun z ↦ w z (3 / 4)) 0 := by
    rw [riemannSubsysNorm_def]
    have hcw : ContinuousOn (fun z ↦ w z (3 / 4)) (Icc 0 1) :=
      continuousOn_pi.mpr fun m ↦ (hsol.cont_w m).comp
        (continuous_id.prodMk continuous_const).continuousOn
        fun z hz ↦ ⟨hz, by norm_num, le_rfl⟩
    have hle := le_csSup_image_Icc (cont_riemannPair_norm hcw 0)
      (z₀ := 7 / 8) ⟨by norm_num, by norm_num⟩
    have hpi : ‖riemannPair (w (7 / 8) (3 / 4)) 0 0‖ ≤ ‖riemannPair (w (7 / 8) (3 / 4)) 0‖ :=
      PiLp.norm_apply_le (riemannPair (w (7 / 8) (3 / 4)) 0) 0
    have habs : |w (7 / 8) (3 / 4) 0| ≤ ‖riemannPair (w (7 / 8) (3 / 4)) 0‖ := hpi
    have h0_le : w (7 / 8) (3 / 4) 0 ≤ ‖riemannPair (w (7 / 8) (3 / 4)) 0‖ :=
      (le_abs_self _).trans habs
    linarith
  exact ⟨X, w, hglob, huniq, hw_ge, hw_gt500, hexit⟩

/-! ### 3. Main flared-pipe counterexample with full Assumption 3.1 and Eq. (54) -/

/-- Variable hydraulic pipe area counterexample on genuine physical carriers: for `G =
flaredPipeGeometry`
(`d_p(z) = exp(8 z)`, constant `A_s = A_a = π / 4` and `A_b = 9 π / 4`, giving
`G.paperK 0 0 = √65 + 8 < 17` and `G.paperK 1 0 = G.paperK 2 0 = G.paperK 3 0 = G.paperK 3 2 = 1`),
`R = table1KelvinVoigtRheology`, `H = 0`, `U = 0`, `X₀ = 0`, `η_i = [3, 3, 3]^T`, and the exact
base-source bound `φ` (`φ 3 0 = 64 / π`, `φ 3 1 = 64 exp 16 / π`, `0` elsewhere), the small-gain
matrix `Θ` satisfies `Θ ^ 2 = 0`, `spectralRadius ℂ (Θ.map Complex.ofRealHom) = 0`,
`Θ.IsSchurStable`, and `(1 - Θ) * (1 + Θ) = 1` (full Assumption 3.1). For
`wBar = ![200, 1, 1, Θ 3 0 * 200 + Θ 3 1 + 1]` and the smooth compatible packet
`w₀ = taperedInitW0`, all four components of Eq. (54) (`A(0) W₀ < (1 - Θ) w̄` and
`(1 + Θ) A(0) W₀ < w̄`) as well as `√2 K_{11} ‖w_{1,0}‖ < w̄_0` hold strictly, yet along
the unique global generalised solution `(X, w)` at `(z⋆, t⋆) = (7/8, 3/4)` we have
`w (7/8) (3/4) 0 ≥ (1/2) exp 7 > 500 > 200 = wBar 0`, exiting `\overline{\mathcal{B}}_w`. -/
theorem counterexample_tapered_pipe_amplification :
    let G := StabilityCounterexamples.flaredPipeGeometry
    let R := table1KelvinVoigtRheology
    let w₀ := StabilityCounterexamples.taperedInitW0
    let K11 : ℝ := Real.sqrt (1 + 8 ^ 2) + |8|
    let η : Fin 4 → Fin 3 → ℝ := fun _ ↦ ![3, 3, 3]
    let φ : Fin 4 → Fin 4 → ℝ := fun i j ↦
      if i = 3 ∧ j = 0 then 64 / Real.pi
      else if i = 3 ∧ j = 1 then 64 * Real.exp 16 / Real.pi
      else 0
    let Θ := thetaMatrix G.paperK 0 φ 0 η (R.constCf2 (fun _ ↦ 0))
    let wBar : Fin 4 → ℝ := ![200, 1, 1, Θ 3 0 * 200 + Θ 3 1 + 1]
    (∀ z z', 0 ≤ z' → z' ≤ z → z ≤ 1 →
      (1 / 2 : ℝ) * Real.log (G.Ap z / G.Ap z') = 8 * (z - z') ∧
      Real.sqrt (1 + ((1 / 2 : ℝ) * Real.log (G.Ap z / G.Ap z')) ^ 2) +
        |(1 / 2 : ℝ) * Real.log (G.Ap z / G.Ap z')| ≤ K11) ∧
    G.paperK 0 0 = K11 ∧
    G.paperK 1 0 = 1 ∧
    G.paperK 2 0 = 1 ∧
    G.paperK 3 0 = 1 ∧
    G.paperK 3 2 = 1 ∧
    K11 < 17 ∧
    IsEtaPartition η ∧
    (∀ i j, 0 ≤ φ i j) ∧
    (∀ (X : FrBDIdx 1 1 → ℝ) (w : Fin 8 → ℝ), ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
      ‖G.pdeBaseSource 0 0 0 X w z i‖ ≤ ∑ j : Fin 4, φ i j * ‖riemannPair w j‖) ∧
    Θ ^ 2 = 0 ∧
    spectralRadius ℂ (Θ.map Complex.ofRealHom) = 0 ∧
    Θ.IsSchurStable ∧
    (1 - Θ) * (1 + Θ) = 1 ∧
    (∀ i : Fin 4, 0 < wBar i) ∧
    wBar 0 = 200 ∧
    Continuous w₀ ∧
    ZerothOrderCompatible (0 : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 3 → ℝ) → (Fin 8 → ℝ)) w₀ 0 ∧
    (∀ i : Fin 4, i ≠ 0 → riemannSubsysNorm w₀ i = 0) ∧
    riemannSubsysNorm w₀ 0 < 8 ∧
    (∀ i : Fin 4,
      (aDecayMatrix (fun j ↦ G.paperK j 0) G.waveSpeed 0 *ᵥ initSubsysNormVec w₀) i <
        ((1 - Θ) *ᵥ wBar) i) ∧
    (∀ i : Fin 4,
      ((1 + Θ) *ᵥ
        (aDecayMatrix (fun j ↦ G.paperK j 0) G.waveSpeed 0 *ᵥ initSubsysNormVec w₀)) i <
          wBar i) ∧
    Real.sqrt 2 * K11 * riemannSubsysNorm w₀ 0 < wBar 0 ∧
    (∃ (X : ℝ → ℝ → FrBDIdx 1 1 → ℝ) (w : ℝ → ℝ → Fin 8 → ℝ),
      IsGlobalGeneralisedSolution G.waveSpeed (frbdRiemannSource R) (G.pdeRiemannSource 0 0 0)
        (0 : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 3 → ℝ) → (Fin 8 → ℝ)) 0 0 w₀ X w ∧
      (∀ T ≥ 0, ∀ X' w',
        IsGeneralisedSolutionOn G.waveSpeed (frbdRiemannSource R) (G.pdeRiemannSource 0 0 0)
          (0 : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 3 → ℝ) → (Fin 8 → ℝ)) 0 0 w₀ X' w' T →
        ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, X' z t = X z t ∧ w' z t = w z t) ∧
      (1 / 2 : ℝ) * Real.exp 7 ≤ w (7 / 8) (3 / 4) 0 ∧
      500 < w (7 / 8) (3 / 4) 0 ∧
      wBar 0 < riemannSubsysNorm (fun z ↦ w z (3 / 4)) 0) := by
  intro G R w₀ K11 η φ Θ wBar
  let N := StabilityCounterexamples.taperedFreqN
  have hN_pos : 0 < N := by
    dsimp [N, StabilityCounterexamples.taperedFreqN]; positivity [Real.pi_pos]
  have halpha : ∀ z z', 0 ≤ z' → z' ≤ z → z ≤ 1 →
      (1 / 2 : ℝ) * Real.log (G.Ap z / G.Ap z') = 8 * (z - z') ∧
      Real.sqrt (1 + ((1 / 2 : ℝ) * Real.log (G.Ap z / G.Ap z')) ^ 2) +
        |(1 / 2 : ℝ) * Real.log (G.Ap z / G.Ap z')| ≤ K11 := by
    intro z z' hz' hzz' hz1
    have hlog : (1 / 2 : ℝ) * Real.log (G.Ap z / G.Ap z') = 8 * (z - z') := by
      rw [StabilityCounterexamples.flaredPipeGeometry_Ap,
        StabilityCounterexamples.flaredPipeGeometry_Ap,
        mul_div_mul_left _ _ (by positivity [Real.pi_pos]), ← Real.exp_sub, Real.log_exp]; ring
    refine ⟨hlog, ?_⟩; rw [hlog]
    have hsq : (8 * (z - z')) ^ 2 ≤ (8 : ℝ) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hrt : Real.sqrt (1 + (8 * (z - z')) ^ 2) ≤ Real.sqrt (1 + 8 ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    rw [abs_of_nonneg (by linarith)]; dsimp [K11]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  obtain ⟨hK00, hK10, hK20, hK30, hK32⟩ := flaredPipeGeometry_paperK_vals
  have hK11_lt : K11 < 17 := by
    dsimp [K11]; rw [abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    have hrt : Real.sqrt (1 + 8 ^ 2) < 9 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hη : IsEtaPartition η := by
    rw [isEtaPartition_iff]
    refine ⟨fun _ j ↦ ?_, fun _ ↦ ?_⟩
    · fin_cases j <;> simp [η]
    · rw [Fin.sum_univ_three]; simp [η]; norm_num
  have hφ_nn : ∀ i j, 0 ≤ φ i j := fun i j ↦ by
    dsimp [φ]; split_ifs <;> positivity [Real.pi_pos]
  have hbase_bd : ∀ (X : FrBDIdx 1 1 → ℝ) (w : Fin 8 → ℝ), ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
      ‖G.pdeBaseSource 0 0 0 X w z i‖ ≤ ∑ j : Fin 4, φ i j * ‖riemannPair w j‖ := by
    intro X w z hz i
    by_cases hi : i = 3
    · subst hi
      rw [Fin.sum_univ_four]
      have hsum : φ 3 0 * ‖riemannPair w 0‖ + φ 3 1 * ‖riemannPair w 1‖ +
          φ 3 2 * ‖riemannPair w 2‖ + φ 3 3 * ‖riemannPair w 3‖ =
          (64 / Real.pi) * ‖riemannPair w 0‖ +
            (64 * Real.exp 16 / Real.pi) * ‖riemannPair w 1‖ := by
        simp [φ]
      rw [hsum]
      exact norm_pdeBaseSource_three_le X w hz
    · rw [flaredPipeGeometry_pdeBaseSource_zero_of_lt X w z hi, norm_zero]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hφ_nn i j) (norm_nonneg _)
  have hΘ_entry : ∀ i j : Fin 4, Θ i j =
      if i = 3 ∧ j = 0 then 192 / Real.pi
      else if i = 3 ∧ j = 1 then 192 * Real.exp 16 / Real.pi
      else 0 := fun i j ↦ by
    rw [show Θ i j = thetaMatrix G.paperK 0 φ 0 η (R.constCf2 (fun _ ↦ 0)) i j from rfl,
      thetaMatrix_apply]
    have h32 : G.paperK 3 2 = 1 := hK32
    fin_cases i <;> fin_cases j <;>
      dsimp only [η, φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val, Matrix.zero_apply]
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp [h32]; ring
    · simp [h32]; ring
    · simp
    · simp
  have hΘ_sq : Θ ^ 2 = 0 := by
    ext i j
    rw [sq, Matrix.mul_apply, Fin.sum_univ_four, Matrix.zero_apply]
    simp only [hΘ_entry]
    fin_cases i <;> fin_cases j <;> norm_num
  have hperron : spectralRadius ℂ (Θ.map Complex.ofRealHom) = 0 :=
    spectralRadius_eq_zero_of_isNilpotent ⟨2, hΘ_sq⟩
  have hschur : Θ.IsSchurStable :=
    IsNilpotent.isSchurStable ⟨2, hΘ_sq⟩
  have hneumann : (1 - Θ) * (1 + Θ) = 1 := by
    ext i j
    have hmul : ((1 - Θ) * (1 + Θ)) i j =
        (1 : Matrix (Fin 4) (Fin 4) ℝ) i j + Θ i j - Θ i j - (Θ ^ 2) i j := by
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, sq,
        Fin.sum_univ_four]
      fin_cases i <;> fin_cases j <;> simp <;> ring
    rw [hmul, hΘ_sq, Matrix.zero_apply]; ring
  have hwBar_pos : ∀ i : Fin 4, 0 < wBar i := fun i ↦ by
    fin_cases i
    · dsimp [wBar]; norm_num
    · dsimp [wBar]; norm_num
    · dsimp [wBar]; norm_num
    · dsimp [wBar]; simp only [hΘ_entry]; positivity [Real.pi_pos]
  have hwBar0 : wBar 0 = 200 := rfl
  have hw₀_cont : Continuous w₀ := by
    refine continuous_pi fun m ↦ ?_
    fin_cases m <;> dsimp [w₀, StabilityCounterexamples.taperedInitW0]
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        continuous_chi014).mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    all_goals exact continuous_const
  have hw₀_0 : w₀ 0 = 0 := by
    ext m; fin_cases m <;> simp [w₀, StabilityCounterexamples.taperedInitW0,
      StabilityCounterexamples.chi014]
  have hw₀_1 : w₀ 1 = 0 := by
    have hc1 : StabilityCounterexamples.chi014 1 = 0 := by
      dsimp [StabilityCounterexamples.chi014]; rw [ite_eq_right (by norm_num)]
    ext m; fin_cases m
    · simp [w₀, StabilityCounterexamples.taperedInitW0, hc1]
    all_goals rfl
  have hcompat :
      ZerothOrderCompatible (0 : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 3 → ℝ) → (Fin 8 → ℝ)) w₀ 0 := by
    rw [zerothOrderCompatible_iff_packBoundaryVec, hw₀_0, hw₀_1]; simp
  have hnorm_other : ∀ i : Fin 4, i ≠ 0 → riemannSubsysNorm w₀ i = 0 := fun i hi ↦ by
    rw [riemannSubsysNorm_def]
    exact csSup_image_Icc_eq (cont_riemannPair_norm hw₀_cont.continuousOn i) ⟨le_rfl, zero_le_one⟩
      (by have hp0 : riemannPair (w₀ 0) i = 0 := by rw [hw₀_0]; ext r; fin_cases r <;> rfl
          simp [hp0])
      fun z _ ↦ by
        have hpz : riemannPair (w₀ z) i = 0 := by
          ext r; fin_cases i <;> fin_cases r <;> first | contradiction | rfl
        simp [hpz]
  have hexp2_lt : Real.exp 2 < 74 / 10 := by
    have he1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
    rw [show Real.exp 2 = Real.exp 1 ^ 2 by rw [sq, ← Real.exp_add]; norm_num]
    nlinarith [Real.exp_pos 1]
  have hnorm0_le_exp2 : riemannSubsysNorm w₀ 0 ≤ Real.exp 2 := by
    rw [riemannSubsysNorm_def]
    refine csSup_le ((nonempty_Icc.mpr zero_le_one).image _) ?_
    rintro _ ⟨z, _, rfl⟩
    dsimp only
    rw [← Real.sqrt_sq (norm_nonneg _), norm_riemannPair_sq, wPos_apply, wNeg_apply]
    change Real.sqrt (w₀ z 0 ^ 2 + w₀ z 4 ^ 2) ≤ Real.exp 2
    have h0 : w₀ z 0 =
        Real.exp (8 * z) * StabilityCounterexamples.chi014 z * Real.sin (N * z) := rfl
    have h4 : w₀ z 4 = 0 := rfl
    rw [h0, h4, show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq_eq_abs]
    by_cases hz : z ∈ Icc (0 : ℝ) (1 / 4)
    · rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (chi014_mem_Icc z).1]
      have hexp : Real.exp (8 * z) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith [hz.2])
      have hp : StabilityCounterexamples.chi014 z * |Real.sin (N * z)| ≤ 1 := by
        nlinarith [(chi014_mem_Icc z).2, Real.abs_sin_le_one (N * z), abs_nonneg (Real.sin (N * z))]
      calc Real.exp (8 * z) * StabilityCounterexamples.chi014 z * |Real.sin (N * z)|
          = Real.exp (8 * z) * (StabilityCounterexamples.chi014 z * |Real.sin (N * z)|) := by ring
        _ ≤ Real.exp 2 * 1 :=
            mul_le_mul hexp hp (mul_nonneg (chi014_mem_Icc z).1 (abs_nonneg _))
              (Real.exp_pos 2).le
        _ = Real.exp 2 := mul_one _
    · rw [show StabilityCounterexamples.chi014 z = 0 from ite_eq_right hz]
      simp [(Real.exp_pos 2).le]
  have hnorm0_lt8 : riemannSubsysNorm w₀ 0 < 8 :=
    lt_of_le_of_lt hnorm0_le_exp2 (by linarith)
  have hnn_sup : 0 ≤ riemannSubsysNorm w₀ 0 := riemannSubsysNorm_nonneg w₀ 0
  have hK11_nn : 0 ≤ K11 := by dsimp [K11]; positivity
  have hmargin_sqrt2 : Real.sqrt 2 * K11 * riemannSubsysNorm w₀ 0 < wBar 0 := by
    have hs2 : Real.sqrt 2 < 3 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hw_lt : riemannSubsysNorm w₀ 0 < 74 / 10 := lt_of_le_of_lt hnorm0_le_exp2 hexp2_lt
    have h1 : Real.sqrt 2 * K11 < (3 / 2 : ℝ) * 17 :=
      mul_lt_mul'' hs2 hK11_lt (Real.sqrt_nonneg 2) hK11_nn
    have h2 : Real.sqrt 2 * K11 * riemannSubsysNorm w₀ 0 < (3 / 2 : ℝ) * 17 * (74 / 10) :=
      mul_lt_mul'' h1 hw_lt (mul_nonneg (Real.sqrt_nonneg 2) hK11_nn) hnn_sup
    rw [hwBar0]; linarith
  have hK11_norm0_lt : K11 * riemannSubsysNorm w₀ 0 < 200 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    nlinarith [mul_nonneg hK11_nn hnn_sup, hwBar0]
  have hA0_vec : ∀ i : Fin 4,
      (aDecayMatrix (fun j ↦ G.paperK j 0) G.waveSpeed 0 *ᵥ initSubsysNormVec w₀) i =
        if i = 0 then K11 * riemannSubsysNorm w₀ 0 else 0 := fun i ↦ by
    rw [aDecayMatrix_mulVec_apply, initSubsysNormVec_apply, zero_div, Real.exp_zero, mul_one]
    fin_cases i
    · simp only [Fin.zero_eta, ↓reduceIte]; rw [hK00]
    · simp [hnorm_other 1 (by decide)]
    · simp [hnorm_other 2 (by decide)]
    · simp [hnorm_other 3 (by decide)]
  have hmargin_eq30 : ∀ i : Fin 4,
      (aDecayMatrix (fun j ↦ G.paperK j 0) G.waveSpeed 0 *ᵥ initSubsysNormVec w₀) i <
        ((1 - Θ) *ᵥ wBar) i := by
    intro i
    rw [hA0_vec i, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four]
    fin_cases i
    · have ht00 : Θ 0 0 = 0 := by simp [hΘ_entry]
      have ht01 : Θ 0 1 = 0 := by simp [hΘ_entry]
      have ht02 : Θ 0 2 = 0 := by simp [hΘ_entry]
      have ht03 : Θ 0 3 = 0 := by simp [hΘ_entry]
      have hw0 : wBar 0 = 200 := rfl
      simp only [Fin.zero_eta, ↓reduceIte]
      rw [hw0, ht00, ht01, ht02, ht03]
      linarith
    · simp [wBar, hΘ_entry]
    · simp [wBar, hΘ_entry]
    · simp [wBar, hΘ_entry]
  have hmargin_neumann : ∀ i : Fin 4,
      ((1 + Θ) *ᵥ
        (aDecayMatrix (fun j ↦ G.paperK j 0) G.waveSpeed 0 *ᵥ initSubsysNormVec w₀)) i <
          wBar i := by
    intro i
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
    have hv0 := hA0_vec 0; have hv1 := hA0_vec 1; have hv2 := hA0_vec 2; have hv3 := hA0_vec 3
    rw [hA0_vec i, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv0, hv1, hv2, hv3]
    fin_cases i
    · have ht00 : Θ 0 0 = 0 := by simp [hΘ_entry]
      have ht01 : Θ 0 1 = 0 := by simp [hΘ_entry]
      have ht02 : Θ 0 2 = 0 := by simp [hΘ_entry]
      have ht03 : Θ 0 3 = 0 := by simp [hΘ_entry]
      have hw0 : wBar 0 = 200 := rfl
      simp only [Fin.zero_eta, ↓reduceIte]
      rw [hw0, ht00, ht01, ht02, ht03]
      linarith
    · simp [wBar, hΘ_entry]
    · simp [wBar, hΘ_entry]
    · have ht30 : Θ 3 0 = 192 / Real.pi := by simp [hΘ_entry]
      have ht31 : Θ 3 1 = 192 * Real.exp 16 / Real.pi := by simp [hΘ_entry]
      have hw3 : wBar 3 = Θ 3 0 * 200 + Θ 3 1 + 1 := rfl
      simp only [Fin.reduceFinMk, ↓reduceIte, Fin.isValue, Fin.reduceEq, mul_zero, add_zero,
        zero_add]
      rw [hw3, ht30, ht31]
      have h1 : 192 / Real.pi * (K11 * riemannSubsysNorm w₀ 0) < 192 / Real.pi * 200 :=
        mul_lt_mul_of_pos_left hK11_norm0_lt (by positivity [Real.pi_pos])
      have h2 : 0 < 192 * Real.exp 16 / Real.pi := by positivity [Real.pi_pos]
      linarith
  obtain ⟨X, w, hglob, huniq, hw_ge, hw_gt500, hexit⟩ :=
    flaredPipeGeometry_packet_amplification
  exact ⟨halpha, hK00, hK10, hK20, hK30, hK32, hK11_lt, hη, hφ_nn, hbase_bd, hΘ_sq, hperron,
    hschur, hneumann, hwBar_pos, hwBar0, hw₀_cont, hcompat, hnorm_other, hnorm0_lt8,
    hmargin_eq30, hmargin_neumann, hmargin_sqrt2, X, w, hglob, huniq, hw_ge, hw_gt500, hexit⟩

end Papers.arxiv_2610_22189
