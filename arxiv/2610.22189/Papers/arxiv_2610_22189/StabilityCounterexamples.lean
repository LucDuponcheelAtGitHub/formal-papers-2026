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

public import Papers.arxiv_2610_22189.BoundaryAndEquilibria
public import Papers.arxiv_2610_22189.FrictionDissipation
public import Papers.arxiv_2610_22189.LaminarGrowth

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Genuine-Carrier Counterexamples for the Unrepaired Small-Gain Stability Claims

Self-contained counterexamples on genuine physical carriers (`WellboreGeometry`,
`KelvinVoigtRheology`, `linearBoundaryMap`, `IsGlobalGeneralisedSolution`) documenting three
statement discrepancies in the small-gain stability section and its appendix proof of
`arXiv:2610.22189v3`
under standard Lean axioms (the flared-pipe variable-area counterexample lives in
`TaperedPipeCounterexample.lean`):

1. `counterexample_initial_wave_collision_l2`: counter-propagating initial waves in
   `C^0([0, 1]; ℓ^2(ℝ^2))` collide at `(z⋆, t⋆) = (1/2, 1/4)` with norm amplification `√2`,
   refuting the flipped-pair norm identity and
   exiting `\overline{\mathcal{B}}_w` despite satisfying .
2. `counterexample_boundary_wave_collision_l2`: disjoint boundary pulses on `[1/8, 3/8]` and
   `[5/8, 7/8]` satisfy `‖H(0, 0, U(t))‖_{ℓ^2(ℝ^8)} ≤ 1` for all `t ≥ 0` yet superpose along
   distinct hitting times `τ_4^+ = 1/4` and `τ_4^- = 3/4` at `(z⋆, t⋆) = (3/4, 1)` with norm `√2`.
3. `counterexample_signed_eta_instability`: signed weights `η_4 = [-1, 2/3, 2]^T` with
   `∑_j η_{4j}⁻¹ = 1` in  cancel an expanding reflection `ψ_{44} = 2` into
   `Θ = 0` while the unique global generalised solution diverges as `w(1/2, k)_4^+ = 2^k ε_0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_22189

open Set Real Matrix MeasureTheory Filter

/-! ### 1. Shared geometries, local API bridges, and smooth compactly supported bumps -/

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
private lemma packBoundaryVec_eq (a b : Fin 4 → ℝ) (m : Fin 8) :
    packBoundaryVec a b m = if h : m.1 < 4 then a ⟨m.1, h⟩ else b ⟨m.1 - 4, by omega⟩ := rfl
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
    (Hmat : Matrix (Fin 8) (Fin 8) ℝ) (Bmat : Matrix (Fin 8) (Fin 3) ℝ)
    (hθp : ∀ z ∈ Icc (0 : ℝ) 1, HasDerivWithinAt G.θp 0 (Icc 0 1) z)
    {U : ℝ → Fin 3 → ℝ} (hU_cont : ContinuousOn U (Ici 0))
    (hU_bd : ∃ MU ≥ 0, ∀ t ≥ 0, ∀ j : Fin 3, |U t j| ≤ MU)
    {w₀ : ℝ → Fin 8 → ℝ} (hw₀_cont : ContinuousOn w₀ (Icc 0 1))
    (hcompat : ZerothOrderCompatible (linearBoundaryMap Hmat Bmat) w₀ (U 0)) :
    ∃ (X : ℝ → ℝ → FrBDIdx 1 1 → ℝ) (w : ℝ → ℝ → Fin 8 → ℝ),
      IsGlobalGeneralisedSolution G.waveSpeed (frbdRiemannSource table1KelvinVoigtRheology)
        (G.pdeRiemannSource 0 0 0) (linearBoundaryMap Hmat Bmat) U 0 w₀ X w ∧
      (∀ T ≥ 0, ∀ X' w',
        IsGeneralisedSolutionOn G.waveSpeed (frbdRiemannSource table1KelvinVoigtRheology)
          (G.pdeRiemannSource 0 0 0) (linearBoundaryMap Hmat Bmat) U 0 w₀ X' w' T →
        ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, X' z t = X z t ∧ w' z t = w z t) := by
  let X₀ : ℝ → FrBDIdx 1 1 → ℝ := 0
  have hgwp := G.global_wellPosedness_of_straight_laminar table1KelvinVoigtRheology 0 0 0
    Hmat Bmat hθp table1_mu_lip hU_cont hU_bd (X₀ := X₀) continuousOn_const hw₀_cont hcompat
  simpa only [laminarViscousDrag_zero, X₀] using hgwp

namespace StabilityCounterexamples

/-- Constant-area, zero-gravity, unit-speed wellbore geometry (`L_s = L_b = β = ρ = E = ρ_s = 1`,
`g = 0`, `d_p = 1`, `d_{a,i} = 2`, `d_{a,o} = 3`, `d_b = 3`, `θ_p = θ_b = 0`). -/
@[expose] def constZeroGravGeometry : WellboreGeometry where
  Ls := 1; Lb := 1; β := 1; ρ := 1; E := 1; ρs := 1; grav := 0
  dp := fun _ ↦ 1; dai := fun _ ↦ 2; dao := fun _ ↦ 3; db := fun _ ↦ 3
  Aa := fun _ ↦ 5 * Real.pi / 4; Ab := fun _ ↦ 9 * Real.pi / 4
  θp := fun _ ↦ 0; θb := fun _ ↦ 0
  hLs := by norm_num
  hLb := by norm_num
  hβ := by norm_num
  hρ := by norm_num
  hE := by norm_num
  hρs := by norm_num
  hdp_pos := fun _ _ ↦ by norm_num
  hdai_gt_dp := fun _ _ ↦ by norm_num
  hdao_gt_dai := fun _ _ ↦ by norm_num
  hdb_pos := fun _ _ ↦ by norm_num
  hAa_pos := fun _ _ ↦ by positivity [Real.pi_pos]
  hAb_pos := fun _ _ ↦ by positivity [Real.pi_pos]
  hdp_c1 := by exact contDiffOn_const
  hdai_c1 := by exact contDiffOn_const
  hdao_c1 := by exact contDiffOn_const
  hdb_c1 := by exact contDiffOn_const
  hAa_c1 := by exact contDiffOn_const
  hAb_c1 := by exact contDiffOn_const
  hθp_cont := continuousOn_const; hθb_cont := continuousOn_const

/-- All four characteristic wave speeds of `constZeroGravGeometry` equal `1`. -/
@[simp]
theorem constZeroGravGeometry_waveSpeed (i : Fin 4) :
    constZeroGravGeometry.waveSpeed i = 1 := by
  fin_cases i <;> change Real.sqrt (1 / 1) / 1 = 1 <;> simp

/-- With zero viscous drag (`D_p = D_a = D_b = 0`), the PDE source of `constZeroGravGeometry`
vanishes identically for all states and spatial coordinates. -/
@[simp]
theorem constZeroGravGeometry_pdeRiemannSource_zero {n₁ n₂ : ℕ}
    (X : FrBDIdx n₁ n₂ → ℝ) (w : Fin 8 → ℝ) (z : ℝ) :
    constZeroGravGeometry.pdeRiemannSource 0 0 0 X w z = 0 := by
  have hdAp : derivWithin constZeroGravGeometry.Ap (Icc 0 1) z = 0 :=
    derivWithin_const_apply ((Real.pi / 4) * (1 : ℝ) ^ 2) z
  have hdAi : derivWithin constZeroGravGeometry.Ai (Icc 0 1) z = 0 :=
    derivWithin_const_apply ((Real.pi / 4) * (2 : ℝ) ^ 2) z
  have hdAs : derivWithin constZeroGravGeometry.As (Icc 0 1) z = 0 :=
    derivWithin_const_apply ((Real.pi / 4) * (2 : ℝ) ^ 2 - (Real.pi / 4) * (1 : ℝ) ^ 2) z
  have hdAa : derivWithin constZeroGravGeometry.Aa (Icc 0 1) z = 0 :=
    derivWithin_const_apply _ z
  have hdAb : derivWithin constZeroGravGeometry.Ab (Icc 0 1) z = 0 :=
    derivWithin_const_apply _ z
  have hdθp : derivWithin constZeroGravGeometry.θp (Icc 0 1) z = 0 :=
    derivWithin_const_apply _ z
  have h0 : constZeroGravGeometry.pdeRiemannSource 0 0 0 X w z 0 = 0 := by
    change constZeroGravGeometry.Ap z * 0 * _ - constZeroGravGeometry.Ap z / 1 * 0 +
      _ * derivWithin constZeroGravGeometry.Ap (Icc 0 1) z = 0
    rw [hdAp]; ring
  have h1 : constZeroGravGeometry.pdeRiemannSource 0 0 0 X w z 1 = 0 := by
    change constZeroGravGeometry.Aa z * 0 * _ - constZeroGravGeometry.Aa z / 1 * (_ * 0 + _ * 0) +
      _ * derivWithin constZeroGravGeometry.Aa (Icc 0 1) z = 0
    rw [hdAa]; ring
  have h2 : constZeroGravGeometry.pdeRiemannSource 0 0 0 X w z 2 = 0 := by
    change constZeroGravGeometry.Ab z * 0 * _ - constZeroGravGeometry.Ab z / 1 * 0 +
      _ * derivWithin constZeroGravGeometry.Ab (Icc 0 1) z = 0
    rw [hdAb]; ring
  have h3 : constZeroGravGeometry.pdeRiemannSource 0 0 0 X w z 3 = 0 := by
    change _ * derivWithin constZeroGravGeometry.As (Icc 0 1) z +
      ((_ * 0 * _ * _ + _ * derivWithin constZeroGravGeometry.θp (Icc 0 1) z) * _) / _ +
      0 * _ + _ * (_ * derivWithin constZeroGravGeometry.Ai (Icc 0 1) z -
        _ * derivWithin constZeroGravGeometry.Ap (Icc 0 1) z) +
      (_ * 0 + _ * (_ * 0)) / _ = 0
    rw [hdAs, hdθp, hdAi, hdAp]; ring
  ext m; fin_cases m
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Nonnegative `C^1` bump supported on `[1/8, 3/8]`, peaking with value `1` at `z = 1/4`. -/
@[expose] def bump14 (z : ℝ) : ℝ :=
  if z ∈ Icc (1 / 8 : ℝ) (3 / 8) then Real.sin (4 * Real.pi * (z - 1 / 8)) ^ 2 else 0

private theorem bump14_eq_clamp :
    bump14 = fun z ↦ Real.sin (4 * Real.pi * (min (max z (1 / 8)) (3 / 8) - 1 / 8)) ^ 2 := by
  ext z; simp only [bump14, mem_Icc]
  by_cases h1 : z < 1 / 8
  · rw [ite_eq_right (fun h ↦ by linarith [h.1]), max_eq_right h1.le, min_eq_left (by norm_num),
      sub_self, mul_zero, Real.sin_zero, sq]; ring
  · push Not at h1
    by_cases h2 : z ≤ 3 / 8
    · rw [ite_eq_left ⟨h1, h2⟩, max_eq_left h1, min_eq_left h2]
    · push Not at h2
      rw [ite_eq_right (fun h ↦ by linarith [h.2]), max_eq_left h1, min_eq_right h2.le,
        show 4 * Real.pi * (3 / 8 - 1 / 8 : ℝ) = Real.pi by ring, Real.sin_pi, sq]; ring

/-- Continuity of `bump14` on `ℝ`. -/
theorem continuous_bump14 : Continuous bump14 := by
  rw [bump14_eq_clamp]
  exact ((Real.continuous_sin.comp (continuous_const.mul
    (((continuous_id.max continuous_const).min continuous_const).sub continuous_const))).pow 2)

/-- `bump14 z` takes values in `[0, 1]` for all `z : ℝ`. -/
theorem bump14_mem_Icc (z : ℝ) : bump14 z ∈ Icc (0 : ℝ) 1 := by
  simp only [bump14]; split_ifs
  · exact ⟨sq_nonneg _, Real.sin_sq_le_one _⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Peak value `bump14 (1 / 4) = 1`. -/
theorem bump14_quarter : bump14 (1 / 4) = 1 := by
  simp only [bump14, mem_Icc]
  rw [ite_eq_left ⟨by norm_num, by norm_num⟩,
    show 4 * Real.pi * (1 / 4 - 1 / 8 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, one_pow]

/-- `bump14 z = 0` for `z ≤ 1 / 8`. -/
theorem bump14_of_le {z : ℝ} (hz : z ≤ 1 / 8) : bump14 z = 0 := by
  rw [bump14_eq_clamp]; dsimp only
  rw [max_eq_right hz, min_eq_left (by norm_num), sub_self, mul_zero,
    Real.sin_zero, sq]; ring

/-- `bump14 z = 0` for `3 / 8 ≤ z`. -/
theorem bump14_of_ge {z : ℝ} (hz : 3 / 8 ≤ z) : bump14 z = 0 := by
  rw [bump14_eq_clamp]; dsimp only
  rw [max_eq_left (by linarith), min_eq_right hz,
    show 4 * Real.pi * (3 / 8 - 1 / 8 : ℝ) = Real.pi by ring, Real.sin_pi, sq]; ring

/-- Initial Riemann state for the counter-propagating wave collision counterexample. -/
def collisionInitW0 (z : ℝ) : Fin 8 → ℝ := ![0, 0, 0, bump14 z, 0, 0, 0, bump14 (1 - z)]

/-- Boundary input matrix injecting `U_0` into `w_4^+(0)` and `U_1` into `w_4^-(1)`. -/
def boundaryCollisionBmat : Matrix (Fin 8) (Fin 3) ℝ :=
  Matrix.of fun r c ↦ if r = 3 ∧ c = 0 then 1 else if r = 7 ∧ c = 1 then 1 else 0

/-- Boundary map `H(a, b, U) = [0, 0, 0, U_0, 0, 0, 0, U_1]^T`. -/
def boundaryCollisionH : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 3 → ℝ) → (Fin 8 → ℝ) :=
  linearBoundaryMap 0 boundaryCollisionBmat

/-- Disjoint boundary pulses in `U_0` on `[1/8, 3/8]` and `U_1` on `[5/8, 7/8]`. -/
def boundaryCollisionU (t : ℝ) : Fin 3 → ℝ := ![bump14 t, bump14 (1 - t), 0]

/-- Positive Young-inequality weights `η_4 = [11/10, 22, 22]^T` satisfying `∑_j η_{4j}⁻¹ = 1`. -/
def boundaryCollisionEta4 : Fin 3 → ℝ := ![11 / 10, 22, 22]

/-- Signed weights `η_4 = [-1, 2/3, 2]^T` satisfying `∑_j η_{4j}⁻¹ = 1`. -/
def signedEta4 : Fin 3 → ℝ := ![-1, 2 / 3, 2]

/-- Expanding boundary reflection matrix with `(3, 3)` entry equal to `2`. -/
def expandingBdryHmat : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun r c ↦ if r = 3 ∧ c = 3 then 2 else 0

/-- Expanding linear boundary map `H(a, b, U) = [0, 0, 0, 2 a_3, 0, 0, 0, 0]^T`. -/
def expandingBdryH : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 3 → ℝ) → (Fin 8 → ℝ) :=
  linearBoundaryMap expandingBdryHmat 0

/-- Smooth compatible initial wave `w_0(z)_4^+ = ε_0 sin^2(π z)` vanishing at `z = 0, 1`. -/
def signedEtaInitW0 (ε₀ z : ℝ) : Fin 8 → ℝ :=
  ![0, 0, 0, ε₀ * Real.sin (Real.pi * z) ^ 2, 0, 0, 0, 0]

end StabilityCounterexamples

/-! ### 2. Counter-propagating initial-wave collision in `C^0([0, 1]; ℓ^2(ℝ^2))` -/

private lemma bump14_disjoint_sq_le_one (z : ℝ) :
    StabilityCounterexamples.bump14 z ^ 2 +
      StabilityCounterexamples.bump14 (1 - z) ^ 2 ≤ 1 := by
  by_cases hz : z ≤ 1 / 2
  · rw [StabilityCounterexamples.bump14_of_ge (by linarith : (3 / 8 : ℝ) ≤ 1 - z)]
    have hb := StabilityCounterexamples.bump14_mem_Icc z; nlinarith [hb.1, hb.2]
  · rw [StabilityCounterexamples.bump14_of_ge (by linarith : (3 / 8 : ℝ) ≤ z)]
    have hb := StabilityCounterexamples.bump14_mem_Icc (1 - z); nlinarith [hb.1, hb.2]

/-- Counter-propagating initial-wave collision on genuine physical carriers: for `G =
constZeroGravGeometry`, `R = table1KelvinVoigtRheology`,
`H = 0`, `U = 0`, `X₀ = 0`, and smooth compatible initial data `w₀ = collisionInitW0`, the initial
`C^0([0, 1]; ℓ^2(ℝ^2))` norm of subsystem `3` equals `1 < 6/5 = wBar 3` (while the flipped pair
`(w_4^+(z), w_4^-(1 - z))` has `C^0(ℓ^2)` norm `√2 ≠ 1`), yet along the unique global generalised
solution `(X, w)` the two waves collide at `(z⋆, t⋆) = (1/2, 1/4)` with
`‖riemannPair (w (1/2) (1/4)) 3‖ = √2 > 6/5 = wBar 3`. -/
theorem counterexample_initial_wave_collision_l2 :
    let G := StabilityCounterexamples.constZeroGravGeometry
    let R := table1KelvinVoigtRheology
    let w₀ := StabilityCounterexamples.collisionInitW0
    let wBar : Fin 4 → ℝ := ![1, 1, 1, 6 / 5]
    Continuous w₀ ∧
    ZerothOrderCompatible (0 : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 3 → ℝ) → (Fin 8 → ℝ)) w₀ 0 ∧
    (∀ i : Fin 4, i ≠ 3 → sSup ((fun z ↦ ‖riemannPair (w₀ z) i‖) '' Icc (0 : ℝ) 1) = 0) ∧
    sSup ((fun z ↦ ‖riemannPair (w₀ z) 3‖) '' Icc (0 : ℝ) 1) = 1 ∧
    1 * sSup ((fun z ↦ ‖riemannPair (w₀ z) 3‖) '' Icc (0 : ℝ) 1) < wBar 3 ∧
    sSup ((fun z ↦ Real.sqrt (wPos (w₀ z) 3 ^ 2 + wNeg (w₀ (1 - z)) 3 ^ 2)) '' Icc (0 : ℝ) 1) =
      Real.sqrt 2 ∧
    (∃ (X : ℝ → ℝ → FrBDIdx 1 1 → ℝ) (w : ℝ → ℝ → Fin 8 → ℝ),
      IsGlobalGeneralisedSolution G.waveSpeed (frbdRiemannSource R) (G.pdeRiemannSource 0 0 0)
        (0 : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 3 → ℝ) → (Fin 8 → ℝ)) 0 0 w₀ X w ∧
      (∀ T ≥ 0, ∀ X' w',
        IsGeneralisedSolutionOn G.waveSpeed (frbdRiemannSource R) (G.pdeRiemannSource 0 0 0)
          (0 : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 3 → ℝ) → (Fin 8 → ℝ)) 0 0 w₀ X' w' T →
        ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, X' z t = X z t ∧ w' z t = w z t) ∧
      (∀ z ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
        w z t 3 = (if t ≤ z then StabilityCounterexamples.bump14 (z - t) else 0) ∧
        w z t 7 = (if t ≤ 1 - z then StabilityCounterexamples.bump14 (1 - (z + t)) else 0)) ∧
      w (1 / 2) (1 / 4) 3 = 1 ∧
      w (1 / 2) (1 / 4) 7 = 1 ∧
      ‖riemannPair (w (1 / 2) (1 / 4)) 3‖ = Real.sqrt 2 ∧
      wBar 3 < sSup ((fun z ↦ ‖riemannPair (w z (1 / 4)) 3‖) '' Icc (0 : ℝ) 1)) := by
  intro G R w₀ wBar
  have hw₀_cont : Continuous w₀ := by
    refine continuous_pi fun m ↦ ?_
    fin_cases m <;> simp only [w₀, StabilityCounterexamples.collisionInitW0]
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact StabilityCounterexamples.continuous_bump14
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact StabilityCounterexamples.continuous_bump14.comp (continuous_const.sub continuous_id)
  have hw₀_0 : w₀ 0 = 0 := by
    ext m; fin_cases m <;> simp [w₀, StabilityCounterexamples.collisionInitW0,
      StabilityCounterexamples.bump14_of_le (by norm_num : (0 : ℝ) ≤ 1 / 8),
      StabilityCounterexamples.bump14_of_ge (by norm_num : (3 / 8 : ℝ) ≤ 1)]
  have hw₀_1 : w₀ 1 = 0 := by
    ext m; fin_cases m <;> simp [w₀, StabilityCounterexamples.collisionInitW0,
      StabilityCounterexamples.bump14_of_ge (by norm_num : (3 / 8 : ℝ) ≤ 1),
      StabilityCounterexamples.bump14_of_le (by norm_num : (0 : ℝ) ≤ 1 / 8)]
  have hcompat :
      ZerothOrderCompatible (0 : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 3 → ℝ) → (Fin 8 → ℝ)) w₀ 0 := by
    rw [zerothOrderCompatible_iff_packBoundaryVec, hw₀_0, hw₀_1]; simp
  have hnorm_other : ∀ i : Fin 4, i ≠ 3 →
      sSup ((fun z ↦ ‖riemannPair (w₀ z) i‖) '' Icc (0 : ℝ) 1) = 0 := fun i hi ↦
    csSup_image_Icc_eq (cont_riemannPair_norm hw₀_cont.continuousOn i) ⟨le_rfl, zero_le_one⟩
      (by have hp0 : riemannPair (w₀ 0) i = 0 := by rw [hw₀_0]; ext r; fin_cases r <;> rfl
          simp [hp0])
      fun z _ ↦ by
        have hpz : riemannPair (w₀ z) i = 0 := by
          ext r; fin_cases i <;> fin_cases r <;> first | contradiction | rfl
        simp [hpz]
  have hnorm3_pt : ∀ z, ‖riemannPair (w₀ z) 3‖ ≤ 1 := fun z ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_riemannPair_sq]
    simpa [wPos_apply, wNeg_apply, w₀, StabilityCounterexamples.collisionInitW0] using
      bump14_disjoint_sq_le_one z
  have hnorm3_q : ‖riemannPair (w₀ (1 / 4)) 3‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_riemannPair_sq, wPos_apply, wNeg_apply]
    change Real.sqrt (StabilityCounterexamples.bump14 (1 / 4) ^ 2 +
      StabilityCounterexamples.bump14 (1 - 1 / 4) ^ 2) = 1
    rw [StabilityCounterexamples.bump14_quarter,
      StabilityCounterexamples.bump14_of_ge (by norm_num : (3 / 8 : ℝ) ≤ 1 - 1 / 4)]
    norm_num
  have hnorm3 : sSup ((fun z ↦ ‖riemannPair (w₀ z) 3‖) '' Icc (0 : ℝ) 1) = 1 :=
    csSup_image_Icc_eq (cont_riemannPair_norm hw₀_cont.continuousOn 3)
      ⟨by norm_num, by norm_num⟩ hnorm3_q fun z _ ↦ hnorm3_pt z
  have hmargin : 1 * sSup ((fun z ↦ ‖riemannPair (w₀ z) 3‖) '' Icc (0 : ℝ) 1) < wBar 3 := by
    rw [hnorm3]; dsimp [wBar]; norm_num
  have hxi :
      sSup ((fun z ↦ Real.sqrt (wPos (w₀ z) 3 ^ 2 + wNeg (w₀ (1 - z)) 3 ^ 2)) '' Icc (0 : ℝ) 1) =
        Real.sqrt 2 := by
    have hc : ContinuousOn (fun z ↦ Real.sqrt (wPos (w₀ z) 3 ^ 2 + wNeg (w₀ (1 - z)) 3 ^ 2))
        (Icc 0 1) :=
      (((((continuous_apply 3).comp hw₀_cont).pow 2).add
        (((continuous_apply 7).comp (hw₀_cont.comp (continuous_const.sub continuous_id))).pow
          2)).sqrt).continuousOn
    refine csSup_image_Icc_eq hc ⟨by norm_num, by norm_num⟩ (z₀ := 1 / 4) ?_ fun z _ ↦ ?_
    · change Real.sqrt (StabilityCounterexamples.bump14 (1 / 4) ^ 2 +
        StabilityCounterexamples.bump14 (1 - (1 - 1 / 4)) ^ 2) = Real.sqrt 2
      rw [show (1 : ℝ) - (1 - 1 / 4) = 1 / 4 by ring,
        StabilityCounterexamples.bump14_quarter]
      norm_num
    · refine Real.sqrt_le_sqrt ?_
      have b1 := StabilityCounterexamples.bump14_mem_Icc z
      have b2 := StabilityCounterexamples.bump14_mem_Icc (1 - (1 - z))
      change StabilityCounterexamples.bump14 z ^ 2 +
        StabilityCounterexamples.bump14 (1 - (1 - z)) ^ 2 ≤ 2
      nlinarith [b1.1, b1.2, b2.1, b2.2]
  have hgwp := global_sol_zero_drag G 0 0 (fun z _ ↦ hasDerivWithinAt_const z (Icc (0 : ℝ) 1) 0)
    (U := (0 : ℝ → Fin 3 → ℝ)) continuousOn_const ⟨0, le_rfl, fun _ _ _ ↦ by simp⟩
    hw₀_cont.continuousOn (by simpa only [linearBoundaryMap_zero_zero, Pi.zero_apply] using hcompat)
  simp only [linearBoundaryMap_zero_zero] at hgwp
  obtain ⟨X, w, hglob, huniq⟩ := hgwp
  have htrans : ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      w z t 3 = (if t ≤ z then StabilityCounterexamples.bump14 (z - t) else 0) ∧
      w z t 7 = (if t ≤ 1 - z then StabilityCounterexamples.bump14 (1 - (z + t)) else 0) := by
    intro z hz t ht
    have hsol := hglob (max t 1) (le_trans zero_le_one (le_max_right t 1)) ENNReal.coe_lt_top
    have htIcc : t ∈ Icc (0 : ℝ) (max t 1) := ⟨ht, le_max_left t 1⟩
    have hp := hsol.pde_pos_eq z hz t htIcc 3
    have hn := hsol.pde_neg_eq z hz t htIcc 3
    have hhp : hitPos G.waveSpeed 3 z t = t - z := by
      simp [hitPos_eq, G, StabilityCounterexamples.constZeroGravGeometry_waveSpeed]
    have hhn : hitNeg G.waveSpeed 3 z t = t - (1 - z) := by
      simp [hitNeg_eq, G, StabilityCounterexamples.constZeroGravGeometry_waveSpeed]
    have hcp : charPos G.waveSpeed 3 z t 0 = z - t := by
      simp [charPos_eq, G, StabilityCounterexamples.constZeroGravGeometry_waveSpeed]
    have hcn : charNeg G.waveSpeed 3 z t 0 = z + t := by
      simp [charNeg_eq, G, StabilityCounterexamples.constZeroGravGeometry_waveSpeed]
    simp only [G, StabilityCounterexamples.constZeroGravGeometry_pdeRiemannSource_zero,
      hhp, hhn, hcp, hcn, wPos_apply, wNeg_apply, Pi.zero_apply, intervalIntegral.integral_zero,
      add_zero] at hp hn
    change w z t 3 = if t - z ≤ 0 then w₀ (z - t) 3 else 0 at hp
    change w z t 7 = if t - (1 - z) ≤ 0 then w₀ (z + t) 7 else 0 at hn
    refine ⟨?_, ?_⟩
    · rw [hp]; by_cases htz : t ≤ z
      · rw [ite_eq_left (sub_nonpos.mpr htz), ite_eq_left htz]; rfl
      · rw [ite_eq_right (by linarith), ite_eq_right htz]
    · rw [hn]; by_cases htz : t ≤ 1 - z
      · rw [ite_eq_left (sub_nonpos.mpr htz), ite_eq_left htz]; rfl
      · rw [ite_eq_right (by linarith), ite_eq_right htz]
  have hw3_val : w (1 / 2) (1 / 4) 3 = 1 := by
    rw [(htrans (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 4) (by norm_num)).1,
      ite_eq_left (by norm_num), show (1 / 2 - 1 / 4 : ℝ) = 1 / 4 by ring,
      StabilityCounterexamples.bump14_quarter]
  have hw7_val : w (1 / 2) (1 / 4) 7 = 1 := by
    rw [(htrans (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 4) (by norm_num)).2,
      ite_eq_left (by norm_num), show (1 - (1 / 2 + 1 / 4) : ℝ) = 1 / 4 by ring,
      StabilityCounterexamples.bump14_quarter]
  have hcol_norm : ‖riemannPair (w (1 / 2) (1 / 4)) 3‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_riemannPair_sq, wPos_apply, wNeg_apply]
    change Real.sqrt (w (1 / 2) (1 / 4) 3 ^ 2 + w (1 / 2) (1 / 4) 7 ^ 2) = Real.sqrt 2
    rw [hw3_val, hw7_val]; norm_num
  have hexit : wBar 3 < sSup ((fun z ↦ ‖riemannPair (w z (1 / 4)) 3‖) '' Icc (0 : ℝ) 1) := by
    have hsol := hglob 1 zero_le_one ENNReal.coe_lt_top
    have hcw : ContinuousOn (fun z ↦ w z (1 / 4)) (Icc 0 1) :=
      continuousOn_pi.mpr fun m ↦ (hsol.cont_w m).comp
        (continuous_id.prodMk continuous_const).continuousOn
        fun z hz ↦ ⟨hz, by norm_num, by norm_num⟩
    have hle := le_csSup_image_Icc (cont_riemannPair_norm hcw 3)
      (z₀ := 1 / 2) ⟨by norm_num, by norm_num⟩
    have hgt : wBar 3 < Real.sqrt 2 := by
      dsimp [wBar]; rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6 / 5)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith [hcol_norm]
  exact ⟨hw₀_cont, hcompat, hnorm_other, hnorm3, hmargin, hxi,
    X, w, hglob, huniq, htrans, hw3_val, hw7_val, hcol_norm, hexit⟩

/-! ### 3. Boundary hitting-time wave collision in `C^0([0, 1]; ℓ^2(ℝ^2))` -/

/-- Boundary hitting-time wave collision on genuine physical carriers: for `G =
constZeroGravGeometry`, `R = table1KelvinVoigtRheology`,
`X₀ = 0`, `w₀ = 0`, `H = boundaryCollisionH`, and disjoint boundary input pulses
`U = boundaryCollisionU`, `‖H(0, 0, U(t))‖_{ℓ^2(ℝ^8)} ≤ 1` holds for all `t ≥ 0` (so with
`η_4 = [11/10, 22, 22]^T`, `η_{41} K_{42} = 11/10 < 6/5 = wBar 3`), yet at `(z⋆, t⋆) = (3/4, 1)`
the distinct hitting times `τ_4^+ = 1/4` and `τ_4^- = 3/4` superpose both boundary peaks to
produce `‖riemannPair (w (3/4) 1) 3‖ = √2 > 6/5 = wBar 3`. -/
theorem counterexample_boundary_wave_collision_l2 :
    let G := StabilityCounterexamples.constZeroGravGeometry
    let R := table1KelvinVoigtRheology
    let H := StabilityCounterexamples.boundaryCollisionH
    let U := StabilityCounterexamples.boundaryCollisionU
    let η4 := StabilityCounterexamples.boundaryCollisionEta4
    let wBar : Fin 4 → ℝ := ![1, 1, 1, 6 / 5]
    (∀ a b u, H a b u = ![0, 0, 0, u 0, 0, 0, 0, u 1]) ∧
    Continuous U ∧
    ZerothOrderCompatible H 0 (U 0) ∧
    (∀ j : Fin 3, 0 < η4 j) ∧
    (∑ j : Fin 3, (η4 j)⁻¹) = 1 ∧
    (∀ t ≥ 0, ‖WithLp.toLp 2 (H 0 0 (U t))‖ ≤ 1) ∧
    η4 0 * 1 * 1 < wBar 3 ∧
    (∃ (X : ℝ → ℝ → FrBDIdx 1 1 → ℝ) (w : ℝ → ℝ → Fin 8 → ℝ),
      IsGlobalGeneralisedSolution G.waveSpeed (frbdRiemannSource R) (G.pdeRiemannSource 0 0 0)
        H U 0 0 X w ∧
      (∀ T ≥ 0, ∀ X' w',
        IsGeneralisedSolutionOn G.waveSpeed (frbdRiemannSource R) (G.pdeRiemannSource 0 0 0)
          H U 0 0 X' w' T →
        ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, X' z t = X z t ∧ w' z t = w z t) ∧
      hitPos G.waveSpeed 3 (3 / 4) 1 = 1 / 4 ∧
      hitNeg G.waveSpeed 3 (3 / 4) 1 = 3 / 4 ∧
      w (3 / 4) 1 3 = 1 ∧
      w (3 / 4) 1 7 = 1 ∧
      ‖riemannPair (w (3 / 4) 1) 3‖ = Real.sqrt 2 ∧
      wBar 3 < sSup ((fun z ↦ ‖riemannPair (w z 1) 3‖) '' Icc (0 : ℝ) 1)) := by
  intro G R H U η4 wBar
  have hH_eq : ∀ a b u, H a b u = ![0, 0, 0, u 0, 0, 0, 0, u 1] := fun a b u ↦ by
    ext m; fin_cases m <;> simp [H, StabilityCounterexamples.boundaryCollisionH,
      linearBoundaryMap_eq, StabilityCounterexamples.boundaryCollisionBmat, mulVec, dotProduct]
  have hU_cont : Continuous U := by
    refine continuous_pi fun j ↦ ?_
    fin_cases j <;> dsimp [U, StabilityCounterexamples.boundaryCollisionU]
    · exact StabilityCounterexamples.continuous_bump14
    · exact StabilityCounterexamples.continuous_bump14.comp (continuous_const.sub continuous_id)
    · exact continuous_const
  have hU0 : U 0 = 0 := by
    ext j; fin_cases j <;> simp [U, StabilityCounterexamples.boundaryCollisionU,
      StabilityCounterexamples.bump14_of_le (by norm_num : (0 : ℝ) ≤ 1 / 8),
      StabilityCounterexamples.bump14_of_ge (by norm_num : (3 / 8 : ℝ) ≤ 1)]
  have hcompat : ZerothOrderCompatible H 0 (U 0) := by
    rw [zerothOrderCompatible_iff_packBoundaryVec, hU0, hH_eq]
    ext m; fin_cases m <;> simp [packBoundaryVec_eq, wPos_apply, wNeg_apply]
  have hη_pos : ∀ j : Fin 3, 0 < η4 j := fun j ↦ by
    fin_cases j <;> simp [η4, StabilityCounterexamples.boundaryCollisionEta4]
  have hη_sum : (∑ j : Fin 3, (η4 j)⁻¹) = 1 := by
    rw [Fin.sum_univ_three]; simp [η4, StabilityCounterexamples.boundaryCollisionEta4]; norm_num
  have hH_norm : ∀ t ≥ 0, ‖WithLp.toLp 2 (H 0 0 (U t))‖ ≤ 1 := fun t _ ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_eight, hH_eq]
    simpa [Real.norm_eq_abs, sq_abs, U, StabilityCounterexamples.boundaryCollisionU] using
      bump14_disjoint_sq_le_one t
  have hη_margin : η4 0 * 1 * 1 < wBar 3 := by
    simp [η4, StabilityCounterexamples.boundaryCollisionEta4, wBar]; norm_num
  have hU_bd : ∃ MU ≥ 0, ∀ t ≥ 0, ∀ j : Fin 3, |U t j| ≤ MU :=
    ⟨1, zero_le_one, fun t _ j ↦ by
      fin_cases j <;> dsimp [U, StabilityCounterexamples.boundaryCollisionU]
      · rw [abs_of_nonneg (StabilityCounterexamples.bump14_mem_Icc t).1]
        exact (StabilityCounterexamples.bump14_mem_Icc t).2
      · rw [abs_of_nonneg (StabilityCounterexamples.bump14_mem_Icc (1 - t)).1]
        exact (StabilityCounterexamples.bump14_mem_Icc (1 - t)).2
      · norm_num⟩
  obtain ⟨X, w, hglob, huniq⟩ := global_sol_zero_drag G 0
    StabilityCounterexamples.boundaryCollisionBmat
    (fun z _ ↦ hasDerivWithinAt_const z (Icc (0 : ℝ) 1) 0)
    hU_cont.continuousOn hU_bd (w₀ := 0) continuousOn_const hcompat
  have hhp : hitPos G.waveSpeed 3 (3 / 4) 1 = 1 / 4 := by
    simp [hitPos_eq, G, StabilityCounterexamples.constZeroGravGeometry_waveSpeed]; norm_num
  have hhn : hitNeg G.waveSpeed 3 (3 / 4) 1 = 3 / 4 := by
    simp [hitNeg_eq, G, StabilityCounterexamples.constZeroGravGeometry_waveSpeed]
  have hsol := hglob 1 zero_le_one ENNReal.coe_lt_top
  have hw3_val : w (3 / 4) 1 3 = 1 := by
    have hp := hsol.pde_pos_eq (3 / 4) ⟨by norm_num, by norm_num⟩ 1 ⟨zero_le_one, le_rfl⟩ 3
    simp only [G, StabilityCounterexamples.constZeroGravGeometry_pdeRiemannSource_zero,
      hhp, show ¬((1 / 4 : ℝ) ≤ 0) by norm_num, ↓reduceIte, wPos_apply, Pi.zero_apply,
      intervalIntegral.integral_zero, add_zero] at hp
    change w (3 / 4) 1 3 = (H _ _ (U (1 / 4))) 3 at hp
    rw [hp, hH_eq]
    change StabilityCounterexamples.bump14 (1 / 4) = 1
    exact StabilityCounterexamples.bump14_quarter
  have hw7_val : w (3 / 4) 1 7 = 1 := by
    have hn := hsol.pde_neg_eq (3 / 4) ⟨by norm_num, by norm_num⟩ 1 ⟨zero_le_one, le_rfl⟩ 3
    simp only [G, StabilityCounterexamples.constZeroGravGeometry_pdeRiemannSource_zero,
      hhn, show ¬((3 / 4 : ℝ) ≤ 0) by norm_num, ↓reduceIte, wNeg_apply, Pi.zero_apply,
      intervalIntegral.integral_zero, add_zero] at hn
    change w (3 / 4) 1 7 = (H _ _ (U (3 / 4))) 7 at hn
    rw [hn, hH_eq]
    change StabilityCounterexamples.bump14 (1 - 3 / 4) = 1
    rw [show (1 - 3 / 4 : ℝ) = 1 / 4 by ring, StabilityCounterexamples.bump14_quarter]
  have hcol_norm : ‖riemannPair (w (3 / 4) 1) 3‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_riemannPair_sq, wPos_apply, wNeg_apply]
    change Real.sqrt (w (3 / 4) 1 3 ^ 2 + w (3 / 4) 1 7 ^ 2) = Real.sqrt 2
    rw [hw3_val, hw7_val]; norm_num
  have hexit : wBar 3 < sSup ((fun z ↦ ‖riemannPair (w z 1) 3‖) '' Icc (0 : ℝ) 1) := by
    have hcw : ContinuousOn (fun z ↦ w z 1) (Icc 0 1) :=
      continuousOn_pi.mpr fun m ↦ (hsol.cont_w m).comp
        (continuous_id.prodMk continuous_const).continuousOn
        fun z hz ↦ ⟨hz, zero_le_one, le_rfl⟩
    have hle := le_csSup_image_Icc (cont_riemannPair_norm hcw 3)
      (z₀ := 3 / 4) ⟨by norm_num, by norm_num⟩
    have hgt : wBar 3 < Real.sqrt 2 := by
      dsimp [wBar]; rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6 / 5)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith [hcol_norm]
  exact ⟨hH_eq, hU_cont, hcompat, hη_pos, hη_sum, hH_norm, hη_margin,
    X, w, hglob, huniq, hhp, hhn, hw3_val, hw7_val, hcol_norm, hexit⟩

/-! ### 4. Instability under signed Young weights `η ∈ ℝ^{12}` with `∑_j η_{ij}⁻¹ = 1` -/

/-- Instability under signed weights `η_4 = [-1, 2/3, 2]^T` satisfying `∑_j η_{4j}⁻¹ = 1`: on
`constZeroGravGeometry` with expanding linear
boundary reflection `H(a, b, U) = [0, 0, 0, 2 a_3, 0, 0, 0, 0]^T` (`ψ_{44} = 2`) and valid source
bound `φ_{44} = 3` on `G.pdeRiemannSource 0 0 0 = 0`, the small-gain entry
`θ_{44} = η_{41} K_{42} ψ_{44} + η_{42} K_{43} φ_{44} = (-1)(2) + (2/3)(3) = 0` yields `Θ = 0`
(spectral radius `0 < 1`), yet for every initial amplitude `ε₀ > 0` the unique global generalised
solution satisfies `w(1/2, k)_4^+ = 2^k ε₀ → +∞` as `k → ∞`. -/
theorem counterexample_signed_eta_instability {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    let G := StabilityCounterexamples.constZeroGravGeometry
    let R := table1KelvinVoigtRheology
    let H := StabilityCounterexamples.expandingBdryH
    let w₀ := StabilityCounterexamples.signedEtaInitW0 ε₀
    let η4 := StabilityCounterexamples.signedEta4
    let φ44 : ℝ := 3
    (∑ j : Fin 3, (η4 j)⁻¹) = 1 ∧
    0 < φ44 ∧
    η4 0 * 1 * 2 + η4 1 * 1 * φ44 = 0 ∧
    (∀ a b u, H a b u = ![0, 0, 0, 2 * a 3, 0, 0, 0, 0]) ∧
    Continuous w₀ ∧
    ZerothOrderCompatible H w₀ 0 ∧
    sSup ((fun z ↦ ‖riemannPair (w₀ z) 3‖) '' Icc (0 : ℝ) 1) = ε₀ ∧
    (∃ (X : ℝ → ℝ → FrBDIdx 1 1 → ℝ) (w : ℝ → ℝ → Fin 8 → ℝ),
      IsGlobalGeneralisedSolution G.waveSpeed (frbdRiemannSource R) (G.pdeRiemannSource 0 0 0)
        H 0 0 w₀ X w ∧
      (∀ T ≥ 0, ∀ X' w',
        IsGeneralisedSolutionOn G.waveSpeed (frbdRiemannSource R) (G.pdeRiemannSource 0 0 0)
          H 0 0 w₀ X' w' T →
        ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, X' z t = X z t ∧ w' z t = w z t) ∧
      (∀ k : ℕ, w (1 / 2) k 3 = 2 ^ k * ε₀) ∧
      Tendsto (fun k : ℕ ↦ w (1 / 2) k 3) atTop atTop ∧
      Tendsto (fun k : ℕ ↦ sSup ((fun z ↦ ‖riemannPair (w z k) 3‖) '' Icc (0 : ℝ) 1))
        atTop atTop) := by
  intro G R H w₀ η4 φ44
  have hη_sum : (∑ j : Fin 3, (η4 j)⁻¹) = 1 := by
    rw [Fin.sum_univ_three]; simp [η4, StabilityCounterexamples.signedEta4]; norm_num
  have hθ44 : η4 0 * 1 * 2 + η4 1 * 1 * φ44 = 0 := by
    simp [η4, StabilityCounterexamples.signedEta4, φ44]
  have hH_eq : ∀ a b u, H a b u = ![0, 0, 0, 2 * a 3, 0, 0, 0, 0] := fun a b u ↦ by
    ext m; fin_cases m <;> simp [H, StabilityCounterexamples.expandingBdryH,
      linearBoundaryMap_eq, StabilityCounterexamples.expandingBdryHmat, packBoundaryVec_eq,
      mulVec, dotProduct, Fin.sum_univ_eight]
  have hw₀_cont : Continuous w₀ := by
    refine continuous_pi fun m ↦ ?_
    fin_cases m <;> dsimp [w₀, StabilityCounterexamples.signedEtaInitW0]
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const.mul
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2)
    all_goals exact continuous_const
  have hw₀_0 : w₀ 0 = 0 := by
    ext m; fin_cases m <;> simp [w₀, StabilityCounterexamples.signedEtaInitW0]
  have hw₀_1 : w₀ 1 = 0 := by
    ext m; fin_cases m <;> simp [w₀, StabilityCounterexamples.signedEtaInitW0]
  have hcompat : ZerothOrderCompatible H w₀ 0 := by
    rw [zerothOrderCompatible_iff_packBoundaryVec, hw₀_0, hw₀_1, hH_eq]
    ext m; fin_cases m <;> simp [packBoundaryVec_eq, wPos_apply, wNeg_apply]
  have hw₀_norm : sSup ((fun z ↦ ‖riemannPair (w₀ z) 3‖) '' Icc (0 : ℝ) 1) = ε₀ := by
    refine csSup_image_Icc_eq (cont_riemannPair_norm hw₀_cont.continuousOn 3)
      ⟨by norm_num, by norm_num⟩ (z₀ := 1 / 2) ?_ fun z _ ↦ ?_
    · rw [← Real.sqrt_sq (norm_nonneg _), norm_riemannPair_sq, wPos_apply, wNeg_apply]
      change Real.sqrt (w₀ (1 / 2) 3 ^ 2 + w₀ (1 / 2) 7 ^ 2) = ε₀
      have h1 : w₀ (1 / 2) 3 = ε₀ := by
        change ε₀ * Real.sin (Real.pi * (1 / 2)) ^ 2 = ε₀
        rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]; ring
      have h2 : w₀ (1 / 2) 7 = 0 := rfl
      rw [h1, h2, show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq hε₀.le]
    · rw [← Real.sqrt_sq (norm_nonneg _), norm_riemannPair_sq, wPos_apply, wNeg_apply]
      change Real.sqrt (w₀ z 3 ^ 2 + w₀ z 7 ^ 2) ≤ ε₀
      have h1 : w₀ z 3 = ε₀ * Real.sin (Real.pi * z) ^ 2 := rfl
      have h2 : w₀ z 7 = 0 := rfl
      have hle : ε₀ * Real.sin (Real.pi * z) ^ 2 ≤ ε₀ :=
        mul_le_of_le_one_right hε₀.le (Real.sin_sq_le_one _)
      have hnn : 0 ≤ ε₀ * Real.sin (Real.pi * z) ^ 2 := mul_nonneg hε₀.le (sq_nonneg _)
      rw [h1, h2, show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq hnn]; exact hle
  obtain ⟨X, w, hglob, huniq⟩ := global_sol_zero_drag G
    StabilityCounterexamples.expandingBdryHmat 0
    (fun z _ ↦ hasDerivWithinAt_const z (Icc (0 : ℝ) 1) 0)
    continuousOn_const ⟨0, le_rfl, fun _ _ _ ↦ by simp⟩ hw₀_cont.continuousOn hcompat
  have hbdry1 : ∀ k : ℕ, w 1 ((k : ℝ) + 1 / 2) 3 = 2 ^ k * ε₀ := by
    intro k; induction k with
    | zero =>
      have hsol := hglob 1 zero_le_one ENNReal.coe_lt_top
      have hp := hsol.pde_pos_eq 1 ⟨zero_le_one, le_rfl⟩ (1 / 2) ⟨by norm_num, by norm_num⟩ 3
      have hhp : hitPos G.waveSpeed 3 1 (1 / 2) = -1 / 2 := by
        simp [hitPos_eq, G, StabilityCounterexamples.constZeroGravGeometry_waveSpeed]; norm_num
      have hcp : charPos G.waveSpeed 3 1 (1 / 2) 0 = 1 / 2 := by
        simp [charPos_eq, G, StabilityCounterexamples.constZeroGravGeometry_waveSpeed]; norm_num
      simp only [Nat.cast_zero, zero_add, pow_zero, one_mul]
      simp only [G, StabilityCounterexamples.constZeroGravGeometry_pdeRiemannSource_zero,
        hhp, show (-1 / 2 : ℝ) ≤ 0 by norm_num, ↓reduceIte, hcp, wPos_apply, Pi.zero_apply,
        intervalIntegral.integral_zero, add_zero] at hp
      change w 1 (1 / 2) 3 = ε₀ * Real.sin (Real.pi * (1 / 2)) ^ 2 at hp
      rw [hp, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]; ring
    | succ m ih =>
      have hT : (0 : ℝ) ≤ (m : ℝ) + 2 := by positivity
      have hsol := hglob ((m : ℝ) + 2) hT ENNReal.coe_lt_top
      have ht : ((m + 1 : ℕ) : ℝ) + 1 / 2 ∈ Icc (0 : ℝ) ((m : ℝ) + 2) := by
        push_cast; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) m]
      have hp := hsol.pde_pos_eq 1 ⟨zero_le_one, le_rfl⟩ (((m + 1 : ℕ) : ℝ) + 1 / 2) ht 3
      have hhp : hitPos G.waveSpeed 3 1 (((m + 1 : ℕ) : ℝ) + 1 / 2) = (m : ℝ) + 1 / 2 := by
        simp [hitPos_eq, G, StabilityCounterexamples.constZeroGravGeometry_waveSpeed]
        ring
      have hpos : ¬((m : ℝ) + 1 / 2 ≤ 0) := by linarith [Nat.cast_nonneg (α := ℝ) m]
      simp only [G, StabilityCounterexamples.constZeroGravGeometry_pdeRiemannSource_zero,
        hhp, hpos, ↓reduceIte, wPos_apply, Pi.zero_apply, intervalIntegral.integral_zero,
        add_zero] at hp
      change w 1 (((m + 1 : ℕ) : ℝ) + 1 / 2) 3 = (H (wPos (w 1 ((m : ℝ) + 1 / 2))) _ _) 3 at hp
      rw [hp, hH_eq]; simp only [Matrix.cons_val, wPos_apply]
      change 2 * w 1 ((m : ℝ) + 1 / 2) 3 = 2 ^ (m + 1) * ε₀
      rw [ih, pow_succ']; ring
  have hmid : ∀ k : ℕ, w (1 / 2) k 3 = 2 ^ k * ε₀ := fun k ↦ by
    cases k with
    | zero =>
      have hsol := hglob 1 zero_le_one ENNReal.coe_lt_top
      have hinit := hsol.init_eq G.waveSpeed_pos zero_le_one
        (z := 1 / 2) ⟨by norm_num, by norm_num⟩
      simp only [Nat.cast_zero, pow_zero, one_mul]; rw [congr_fun hinit.2 3]
      change ε₀ * Real.sin (Real.pi * (1 / 2)) ^ 2 = ε₀
      rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]; ring
    | succ m =>
      have hT : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hsol := hglob ((m + 1 : ℕ) : ℝ) hT ENNReal.coe_lt_top
      have hp := hsol.pde_pos_eq (1 / 2) ⟨by norm_num, by norm_num⟩ ((m + 1 : ℕ) : ℝ)
        ⟨hT, le_rfl⟩ 3
      have hhp : hitPos G.waveSpeed 3 (1 / 2) ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 / 2 := by
        simp [hitPos_eq, G, StabilityCounterexamples.constZeroGravGeometry_waveSpeed]
        ring
      have hpos : ¬((m : ℝ) + 1 / 2 ≤ 0) := by linarith [Nat.cast_nonneg (α := ℝ) m]
      simp only [G, StabilityCounterexamples.constZeroGravGeometry_pdeRiemannSource_zero,
        hhp, hpos, ↓reduceIte, wPos_apply, Pi.zero_apply, intervalIntegral.integral_zero,
        add_zero] at hp
      change w (1 / 2) ((m + 1 : ℕ) : ℝ) 3 = (H (wPos (w 1 ((m : ℝ) + 1 / 2))) _ _) 3 at hp
      rw [hp, hH_eq]; simp only [Matrix.cons_val, wPos_apply]
      change 2 * w 1 ((m : ℝ) + 1 / 2) 3 = 2 ^ (m + 1) * ε₀
      rw [hbdry1 m, pow_succ']; ring
  have htend_pt : Tendsto (fun k : ℕ ↦ w (1 / 2) k 3) atTop atTop := by
    simp only [hmid]; exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hε₀
  have htend_sup :
      Tendsto (fun k : ℕ ↦ sSup ((fun z ↦ ‖riemannPair (w z k) 3‖) '' Icc (0 : ℝ) 1))
        atTop atTop := by
    refine tendsto_atTop_mono (fun k ↦ ?_) htend_pt
    have hT : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    have hsol := hglob ((k : ℝ) + 1) hT ENNReal.coe_lt_top
    have hcw : ContinuousOn (fun z ↦ w z k) (Icc 0 1) :=
      continuousOn_pi.mpr fun m ↦ (hsol.cont_w m).comp
        (continuous_id.prodMk continuous_const).continuousOn
        fun z hz ↦ ⟨hz, Nat.cast_nonneg k, by linarith⟩
    have hle := le_csSup_image_Icc (cont_riemannPair_norm hcw 3)
      (z₀ := 1 / 2) ⟨by norm_num, by norm_num⟩
    have hsq : wPos (w (1 / 2) k) 3 ^ 2 ≤ ‖riemannPair (w (1 / 2) k) 3‖ ^ 2 := by
      rw [norm_riemannPair_sq]; linarith [sq_nonneg (wNeg (w (1 / 2) k) 3)]
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _), wPos_apply] at h1
    exact ((le_abs_self _).trans h1).trans hle
  exact ⟨hη_sum, by norm_num, hθ44, hH_eq, hw₀_cont, hcompat, hw₀_norm,
    X, w, hglob, huniq, hmid, htend_pt, htend_sup⟩

end Papers.arxiv_2610_22189
