module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine El Gantouh, Jun Zheng, Guchuan Zhu,
   Dingshi Li, "A Spectral-based ISS small-gain theorem for boundary control systems with
   infinite couplings", arXiv:2604.11031v1, https://arxiv.org/abs/2604.11031. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11031.KineticNetworkScalarInput

/-!
# Kinetic Transport Networks: Literal Scalar `V`-Input Corollary 5.1 & Worked Examples

This module establishes the literal velocity-space disturbance input
(`U = VelocitySpace vmin vmax`, `u(t) := u(t, ·) ∈ V`, `K = networkScalarInputK vmin vmax M
hrow`) versions of repaired Corollary 5.1 and worked Examples 5.1 & 5.2 in
Section 5 of `arXiv:2604.11031v1` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Repaired Corollary 5.1 for literal `V`-inputs**:
   - `networkScalar_iss_estimate_of_hasGrowthBound`: unconditional explicit ISS gain estimate
     with gain `rowSumL1Norm M * (max vmax 1 / (1 - C)) * checkCp N a 1 p` (matching the exact
     operator norm `‖networkScalarInputK vmin vmax M hrow‖ ≤ rowSumL1Norm M` rather than the
     refuted `(5.19)` bound `‖K‖ ≤ colNormSup M`).
   - `networkScalar_iss_of_mass_conservation`: bundled Corollary 5.1 across all `p ∈ [1, ∞]`
     and $L^\infty$ specialization.
2. **Literal `V`-input worked Examples 5.1 & 5.2**:
   - `example51_scalar_isExpLpISS`: Dirac delay small-gain ISS on `u ∈ L^p(ℝ₊; V)`.
   - `example52_scalar_isExpLpISS`: exponential delay small-gain ISS on `u ∈ L^p(ℝ₊; V)`.
   - `example52_scalar_iss_estimate`: explicit exponential decay and $L^p$/$L^\infty$ ISS bounds on
     `networkScalarMildState` and `networkScalarEdgeSolution`.

## Main declarations

* `Papers.arxiv_2604_11031.networkScalar_iss_estimate_of_hasGrowthBound`
* `Papers.arxiv_2604_11031.networkScalar_iss_of_mass_conservation`
* `Papers.arxiv_2604_11031.example51_scalar_isExpLpISS`
* `Papers.arxiv_2604_11031.example52_scalar_isExpLpISS`
* `Papers.arxiv_2604_11031.example52_scalar_iss_estimate`

## Source correspondence

* `Yassine_ISS.tex`, Section 5 (Corollary 5.1, lines
  1124–1202, Examples 5.1 & 5.2).

## Formalization notes

* On `U = V`, `(5.19)` claims `‖K‖ ≤ ‖M‖`, which fails for row-heavy matrices (`colNormSup M <
  rowSumL1Norm M = ‖K‖` in `exists_networkScalarInputK_norm_gt_colNormSup`), and `(5.17)` relies on
  Appendix Lemma A.1's unachievable `c`. `networkScalar_iss_of_mass_conservation` states the exact
  repaired gain `rowSumL1Norm M * (max vmax 1 / (1 - C))` derived unconditionally from the
  large-`λ` Dirichlet resolvent decay.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology ContinuousLinearMap TauCeti.Semigroups
open scoped ENNReal NNReal Papers.arxiv_2604_11031

namespace Papers.arxiv_2604_11031

/-! ### 1. Repaired Corollary 5.1 for Literal `V`-Valued Inputs -/

section ScalarCorollary52

/-- **Explicit unconditional ISS estimate for fixed growth bound `HasGrowthBound (-a) N`** and
literal `VelocitySpace`-valued inputs `u : Lp (VelocitySpace vmin vmax) p posRayMeasure`:
under mass conservation, `HasRowSumL1Bound M`, and
`C := max ((vmax / vmin) * varSup η r) (exp(lSup l * γbar / vmin) * colNormSup M) < 1`,
`‖z(t)‖ ≤ ‖ζ(t)‖ ≤ N e^{-at}(‖f₀‖ + ‖φ₀‖) + (rowSumL1Norm M * (max vmax 1 / (1 - C))) *`
`checkCp N a 1 p * ‖u‖`. -/
theorem networkScalar_iss_estimate_of_hasGrowthBound {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    (hrow : HasRowSumL1Bound M)
    {γ₁ γ₂ : ℝ} (hq_bounds : ∀ j : J, ∀ᵐ p ∂(edgeMeasure (l j) vmin vmax),
      γ₁ ≤ q j p ∧ q j p ≤ γ₂)
    (hmass : ∀ j : J, ∀ᵐ v' ∂(velocityMeasure vmin vmax),
      (∫ v, β j (v, v') ∂(velocityMeasure vmin vmax)) = 1)
    (hC_lt : max ((vmax / vmin) * varSup η r)
      (Real.exp (lSup l * max |γ₁| |γ₂| / vmin) * colNormSup M) < 1)
    {N a : ℝ} (ha : 0 < a)
    (hb : (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
      hvar_bdd hM hM_pos).HasGrowthBound (-a) N)
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f₀ : EdgeSpace J l vmin vmax) (φ₀ : HistorySpace J r vmin vmax)
    (u : Lp (VelocitySpace vmin vmax) p posRayMeasure) {t : ℝ} (ht : 0 ≤ t) :
    let C := max ((vmax / vmin) * varSup η r)
      (Real.exp (lSup l * max |γ₁| |γ₂| / vmin) * colNormSup M)
    ‖networkScalarEdgeSolution hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
        hvar_bdd hM hM_pos hrow p f₀ φ₀ (lp_memLpLoc u) t‖ ≤
      ‖networkScalarMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
        hvar_bdd hM hM_pos hrow p f₀ φ₀ (lp_memLpLoc u) t‖ ∧
      ‖networkScalarMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
          hvar_bdd hM hM_pos hrow p f₀ φ₀ (lp_memLpLoc u) t‖ ≤
        N * Real.exp (-a * t) * (‖f₀‖ + ‖φ₀‖) +
          (rowSumL1Norm M * (max vmax 1 / (1 - C))) * checkCp N a 1 p * ‖u‖ := by
  have h := network_mildSolution_iss_estimate_of_hasGrowthBound hvmin hv hl hl_inf hl_bdd hr hr_bdd
    hcoeff hβ_bdd hη hη_pos hvar_bdd hM hM_pos hq_bounds hmass hC_lt ha hb
    (networkScalarInputK vmin vmax M hrow) p f₀ φ₀ u ht
  refine ⟨norm_networkScalarEdgeSolution_le hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη
      hη_pos hvar_bdd hM hM_pos hrow p f₀ φ₀ (lp_memLpLoc u) t, ?_⟩
  rw [networkScalarMildState_def]
  refine h.2.trans ?_
  have hC_pos : 0 < 1 - max ((vmax / vmin) * varSup η r)
      (Real.exp (lSup l * max |γ₁| |γ₂| / vmin) * colNormSup M) := sub_pos.mpr hC_lt
  have hK_le := norm_networkScalarInputK_le vmin vmax M hrow
  have hcp_nn : 0 ≤ checkCp N a 1 p :=
    (checkCp_pos (lt_of_lt_of_le zero_lt_one hb.one_le) ha zero_lt_one).le
  gcongr

/-- **Repaired Corollary 5.1 for literal `V`-valued inputs**: under mass
conservation, `HasRowSumL1Bound M`, and `C < 1`, we have:
1. `‖P D_0‖ ≤ C < 1`,
2. `gelfandRadius Λ < 1`,
3. `IsExpLpISS` on `u ∈ L^p(ℝ₊; V)` for every `p ∈ [1, ∞]`, and
4. unconditional exponential decay and explicit $L^p$/$L^\infty$ ISS gain estimates using
   `rowSumL1Norm M` (`‖networkScalarInputK‖ ≤ rowSumL1Norm M`). -/
theorem networkScalar_iss_of_mass_conservation {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η) (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    (hrow : HasRowSumL1Bound M)
    {γ₁ γ₂ : ℝ} (hq_bounds : ∀ j : J, ∀ᵐ p ∂(edgeMeasure (l j) vmin vmax),
      γ₁ ≤ q j p ∧ q j p ≤ γ₂)
    (hmass : ∀ j : J, ∀ᵐ v' ∂(velocityMeasure vmin vmax),
      (∫ v, β j (v, v') ∂(velocityMeasure vmin vmax)) = 1)
    (hC_lt : max ((vmax / vmin) * varSup η r)
      (Real.exp (lSup l * max |γ₁| |γ₂| / vmin) * colNormSup M) < 1) :
    let C := max ((vmax / vmin) * varSup η r)
      (Real.exp (lSup l * max |γ₁| |γ₂| / vmin) * colNormSup M)
    let T := networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
      hvar_bdd hM hM_pos
    let B := networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
      hvar_bdd hM hM_pos
    let K := networkScalarInputK vmin vmax M hrow
    ‖boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM 0‖ ≤ C ∧
    gelfandRadius
      (transmissionOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM) < 1 ∧
    (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], IsExpLpISS T B K p) ∧
    ∃ N a : ℝ, 0 < N ∧ 0 < a ∧ T.HasGrowthBound (-a) N ∧
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (f₀ : EdgeSpace J l vmin vmax)
          (φ₀ : HistorySpace J r vmin vmax) (u : Lp (VelocitySpace vmin vmax) p posRayMeasure)
          {t : ℝ}, 0 ≤ t →
        ‖networkScalarEdgeSolution hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
            hvar_bdd hM hM_pos hrow p f₀ φ₀ (lp_memLpLoc u) t‖ ≤
          ‖networkScalarMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
            hvar_bdd hM hM_pos hrow p f₀ φ₀ (lp_memLpLoc u) t‖ ∧
        ‖networkScalarMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
            hvar_bdd hM hM_pos hrow p f₀ φ₀ (lp_memLpLoc u) t‖ ≤
          N * Real.exp (-a * t) * (‖f₀‖ + ‖φ₀‖) +
            (rowSumL1Norm M * (max vmax 1 / (1 - C))) * checkCp N a 1 p * ‖u‖) ∧
      (∀ (f₀ : EdgeSpace J l vmin vmax) (φ₀ : HistorySpace J r vmin vmax)
          (u : Lp (VelocitySpace vmin vmax) ⊤ posRayMeasure) {t : ℝ}, 0 ≤ t →
        ‖networkScalarEdgeSolution hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
            hvar_bdd hM hM_pos hrow ⊤ f₀ φ₀ (lp_memLpLoc u) t‖ ≤
          N * Real.exp (-a * t) * (‖f₀‖ + ‖φ₀‖) +
            (N * rowSumL1Norm M * max vmax 1 / (a * (1 - C))) * ‖u‖) := by
  intro C T B K
  have hPD0_le : ‖boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd
      hM 0‖ ≤ C :=
    norm_boundaryFeedbackCLM_zero_le_of_mass_conservation hvmin hv hl hl_bdd hr hr_bdd hcoeff
      hβ_bdd hη hvar_bdd hM hq_bounds hmass
  have hr_PD0 : gelfandRadius (boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη
      hvar_bdd hM 0) < 1 := (gelfandRadius_le_norm _).trans_lt (hPD0_le.trans_lt hC_lt)
  have hr_lam : gelfandRadius (transmissionOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη
      hvar_bdd hM) < 1 :=
    (gelfandRadius_boundaryFeedbackCLM_zero_lt_one_iff hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd
      hη hvar_bdd hM).mp hr_PD0
  have hiss_all : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], IsExpLpISS T B K p := fun p _ ↦
    (networkScalar_isExpLpISS_iff hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
      hvar_bdd hM hM_pos hrow p).mpr hr_lam
  have hω : T.growthBound < 0 :=
    (networkCoupledSemigroup_growthBound_lt_zero_iff_transmissionOp hvmin hv hl hl_inf hl_bdd hr
      hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd hM hM_pos).mpr hr_lam
  have hstab := T.isUniformlyExponentiallyStable_iff_growthBound_lt_zero.mpr hω
  obtain ⟨a, ha, N, hb⟩ := T.isUniformlyExponentiallyStable_iff.mp hstab
  refine ⟨hPD0_le, hr_lam, hiss_all, N, a, lt_of_lt_of_le zero_lt_one hb.one_le, ha, hb, ?_, ?_⟩
  · intro p _ f₀ φ₀ u t ht
    exact networkScalar_iss_estimate_of_hasGrowthBound hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff
      hβ_bdd hη hη_pos hvar_bdd hM hM_pos hrow hq_bounds hmass hC_lt ha hb p f₀ φ₀ u ht
  · intro f₀ φ₀ u t ht
    obtain ⟨h1, h2⟩ := networkScalar_iss_estimate_of_hasGrowthBound hvmin hv hl hl_inf hl_bdd hr
      hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd hM hM_pos hrow hq_bounds hmass hC_lt ha hb ⊤ f₀ φ₀ u
      ht
    refine h1.trans (h2.trans_eq ?_)
    rw [checkCp_top, mul_one]
    have ha_ne : a ≠ 0 := ha.ne'
    have hden_ne : (1 - C) ≠ 0 := (sub_pos.mpr hC_lt).ne'
    dsimp only [C] at hden_ne ⊢
    field_simp [ha_ne, hden_ne]

end ScalarCorollary52

/-! ### 2. Literal `V`-Input Examples 5.1 & 5.2 -/

section ScalarExamples

/-- **Example 5.1 exponential $L^p$-ISS sufficiency for literal `V`-valued inputs**
(`u ∈ L^p(ℝ₊; VelocitySpace vmin vmax)`). -/
theorem example51_scalar_isExpLpISS {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    (hrow : HasRowSumL1Bound M)
    {γ₁ γ₂ : ℝ} (hq_bounds : ∀ j : J, ∀ᵐ p ∂(edgeMeasure (l j) vmin vmax),
      γ₁ ≤ q j p ∧ q j p ≤ γ₂)
    (hsmall : betaSup vmin vmax β * vmax * Real.log (vmax / vmin) *
      Real.exp (lSup l * max |γ₁| |γ₂| / vmin) * colNormSup M < 1) :
    let hη := delayMeasureAssumptions_diracDelayEta vmin vmax r
    let hη_pos := isPositiveStieltjesFamily_diracDelayEta vmin vmax r
    let hvar := (varSup_diracDelayEta_le_one vmin vmax r).1
    gelfandRadius (transmissionOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar hM) < 1 ∧
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)],
        IsExpLpISS
          (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
            hvar hM hM_pos)
          (networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
            hvar hM hM_pos)
          (networkScalarInputK vmin vmax M hrow) p := by
  intro hη hη_pos hvar
  have hr_lt :
      gelfandRadius (transmissionOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar hM) < 1 :=
    (gelfandRadius_le_norm _).trans_lt
      ((norm_transmissionOp_diracDelayEta_le hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hM
        hq_bounds).trans_lt hsmall)
  exact ⟨hr_lt, fun p _ ↦
    (networkScalar_isExpLpISS_iff hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar
      hM hM_pos hrow p).mpr hr_lt⟩

/-- **Example 5.2 exponential $L^p$-ISS sufficiency for literal `V`-valued inputs**
(`u ∈ L^p(ℝ₊; VelocitySpace vmin vmax)`). -/
theorem example52_scalar_isExpLpISS {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {ϑ : J → ℝ} (hϑ : ∀ j : J, 0 < ϑ j)
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    (hrow : HasRowSumL1Bound M)
    {γ₁ γ₂ : ℝ} (hq_bounds : ∀ j : J, ∀ᵐ p ∂(edgeMeasure (l j) vmin vmax),
      γ₁ ≤ q j p ∧ q j p ≤ γ₂)
    (hmass : ∀ j : J, ∀ᵐ v' ∂(velocityMeasure vmin vmax),
      (∫ v, β j (v, v') ∂(velocityMeasure vmin vmax)) = 1)
    (hsmall : rSup r * (vmax / vmin) *
      Real.exp (lSup l * max |γ₁| |γ₂| / vmin) * colNormSup M < 1) :
    let hη := delayMeasureAssumptions_expDelayEta vmin vmax r (fun k ↦ (hϑ k).ne')
    let hη_pos := isPositiveStieltjesFamily_expDelayEta vmin vmax r (fun k ↦ (hϑ k).ne')
    let hvar := (varSup_expDelayEta_le_rSup vmin vmax (fun k ↦ (hr k).le) hr_bdd hϑ).1
    gelfandRadius (transmissionOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar hM) < 1 ∧
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)],
        IsExpLpISS
          (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
            hvar hM hM_pos)
          (networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
            hvar hM hM_pos)
          (networkScalarInputK vmin vmax M hrow) p := by
  intro hη hη_pos hvar
  have hr_lt :
      gelfandRadius (transmissionOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar hM) < 1 :=
    (gelfandRadius_le_norm _).trans_lt
      ((norm_transmissionOp_expDelayEta_le_of_mass_conservation hvmin hv hl hl_bdd hr hr_bdd
        hcoeff hβ_bdd hϑ hM hq_bounds hmass).trans_lt hsmall)
  exact ⟨hr_lt, fun p _ ↦
    (networkScalar_isExpLpISS_iff hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar
      hM hM_pos hrow p).mpr hr_lt⟩

/-- **Example 5.2 explicit ISS gain estimate for literal `V`-valued inputs**: when
`colNormSup M < exp (-lSup l * γbar / vmin)` and `rSup r < vmin / vmax`, under `HasRowSumL1Bound M`
repaired Corollary 5.1 yields explicit exponential decay and $L^p$/$L^\infty$ ISS estimates on
`networkScalarMildState` and `networkScalarEdgeSolution` with gain constant `rowSumL1Norm M`. -/
theorem example52_scalar_iss_estimate {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {ϑ : J → ℝ} (hϑ : ∀ j : J, 0 < ϑ j)
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    (hrow : HasRowSumL1Bound M)
    {γ₁ γ₂ : ℝ} (hq_bounds : ∀ j : J, ∀ᵐ p ∂(edgeMeasure (l j) vmin vmax),
      γ₁ ≤ q j p ∧ q j p ≤ γ₂)
    (hmass : ∀ j : J, ∀ᵐ v' ∂(velocityMeasure vmin vmax),
      (∫ v, β j (v, v') ∂(velocityMeasure vmin vmax)) = 1)
    (hM_lt : colNormSup M < Real.exp (-(lSup l * max |γ₁| |γ₂| / vmin)))
    (hr_lt : rSup r < vmin / vmax) :
    let hη := delayMeasureAssumptions_expDelayEta vmin vmax r (fun k ↦ (hϑ k).ne')
    let hη_pos := isPositiveStieltjesFamily_expDelayEta vmin vmax r (fun k ↦ (hϑ k).ne')
    let hvar := (varSup_expDelayEta_le_rSup vmin vmax (fun k ↦ (hr k).le) hr_bdd hϑ).1
    let C := max ((vmax / vmin) * varSup (expDelayEta vmin vmax ϑ) r)
      (Real.exp (lSup l * max |γ₁| |γ₂| / vmin) * colNormSup M)
    C < 1 ∧
      ∃ N a : ℝ, 0 < N ∧ 0 < a ∧
        (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (f₀ : EdgeSpace J l vmin vmax)
            (φ₀ : HistorySpace J r vmin vmax) (u : Lp (VelocitySpace vmin vmax) p posRayMeasure)
            {t : ℝ}, 0 ≤ t →
          ‖networkScalarMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar
              hM hM_pos hrow p f₀ φ₀ (lp_memLpLoc u) t‖ ≤
            N * Real.exp (-a * t) * (‖f₀‖ + ‖φ₀‖) +
              (rowSumL1Norm M * (max vmax 1 / (1 - C))) * checkCp N a 1 p * ‖u‖) ∧
        (∀ (f₀ : EdgeSpace J l vmin vmax) (φ₀ : HistorySpace J r vmin vmax)
            (u : Lp (VelocitySpace vmin vmax) ⊤ posRayMeasure) {t : ℝ}, 0 ≤ t →
          ‖networkScalarEdgeSolution hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
              hvar hM hM_pos hrow ⊤ f₀ φ₀ (lp_memLpLoc u) t‖ ≤
            N * Real.exp (-a * t) * (‖f₀‖ + ‖φ₀‖) +
              (N * rowSumL1Norm M * max vmax 1 / (a * (1 - C))) * ‖u‖) := by
  intro hη hη_pos hvar C
  have hvmax_pos : 0 < vmax := hvmin.trans_le hv
  have h1 : (vmax / vmin) * varSup (expDelayEta vmin vmax ϑ) r < 1 := by
    have hvar_le := (varSup_expDelayEta_le_rSup vmin vmax (fun k ↦ (hr k).le) hr_bdd hϑ).2
    calc (vmax / vmin) * varSup (expDelayEta vmin vmax ϑ) r
        ≤ (vmax / vmin) * rSup r := mul_le_mul_of_nonneg_left hvar_le (by positivity)
      _ < (vmax / vmin) * (vmin / vmax) := mul_lt_mul_of_pos_left hr_lt (by positivity)
      _ = 1 := by field_simp [hvmin.ne', hvmax_pos.ne']
  have h2 : Real.exp (lSup l * max |γ₁| |γ₂| / vmin) * colNormSup M < 1 := by
    calc Real.exp (lSup l * max |γ₁| |γ₂| / vmin) * colNormSup M
        < Real.exp (lSup l * max |γ₁| |γ₂| / vmin) *
            Real.exp (-(lSup l * max |γ₁| |γ₂| / vmin)) :=
          mul_lt_mul_of_pos_left hM_lt (Real.exp_pos _)
      _ = Real.exp (lSup l * max |γ₁| |γ₂| / vmin + -(lSup l * max |γ₁| |γ₂| / vmin)) :=
          (Real.exp_add _ _).symm
      _ = 1 := by simp
  have hC_lt : C < 1 := max_lt h1 h2
  obtain ⟨_, _, _, N, a, hN, ha, _, hLp, hLinf⟩ :=
    networkScalar_iss_of_mass_conservation hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη
      hη_pos hvar hM hM_pos hrow hq_bounds hmass hC_lt
  exact ⟨hC_lt, N, a, hN, ha, fun p _ f₀ φ₀ u t ht ↦ (hLp p f₀ φ₀ u ht).2, hLinf⟩

end ScalarExamples

end Papers.arxiv_2604_11031

end
