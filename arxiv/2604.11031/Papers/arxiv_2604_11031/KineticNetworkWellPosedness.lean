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


public import Papers.arxiv_2604_11031.KineticNetworkCoupled
public import Papers.arxiv_2604_11031.MainWellPosednessISS

import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Kinetic Transport Networks: Mild Solutions, Well-Posedness, and Theorem 5.1

This module formalizes mild solutions, well-posedness, and Theorem 5.1 (eq. `(5.12)`)
for infinite kinetic transport networks with distributed delays under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Mild state and edge-density trajectories (eqs. `(5.7)`, `(5.13)`)**:
   `networkMildState`, `networkEdgeSolution`, continuity on `[0, ∞)` across all `p ∈ [1, ∞]`,
   uniqueness, uniform-in-`p` finite-horizon bounds, and `network_wellPosedness`.
2. **Theorem 5.1 (eq. `(5.12)`)**:
   `network_isExpLpISS_iff` and `network_isExpISS_iff`, proving `IsExpLpISS ↔ r(Λ) < 1` for
   every `p ∈ [1, ∞]`.

## Main declarations

* `Papers.arxiv_2604_11031.networkMildState`,
  `Papers.arxiv_2604_11031.networkEdgeSolution`
* `Papers.arxiv_2604_11031.network_wellPosedness`
* `Papers.arxiv_2604_11031.network_isExpLpISS_iff`,
  `Papers.arxiv_2604_11031.network_isExpISS_iff`

## Source correspondence

* `Yassine_ISS.tex`, Section 5 (lines 999–1120, Theorem 5.1, eqs. `(5.7)`–`(5.14)`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology ContinuousLinearMap TauCeti.Semigroups
open scoped ENNReal NNReal Papers.arxiv_2604_11031

namespace Papers.arxiv_2604_11031

/-! ### 1. Private Helpers -/

private lemma lpNormOn_one_le_mul_lpNormOn_net {U : Type*} [NormedAddCommGroup U]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {τ : ℝ} (hτ : 0 ≤ τ) {u : ℝ → U} (hu : MemLpLoc p u) :
    lpNormOn 1 τ u ≤ max 1 τ * lpNormOn p τ u := by
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · rw [lpNormOn_of_nonpos 1 le_rfl, lpNormOn_of_nonpos p le_rfl, mul_zero]
  have hu_p : MemLp u p (intervalMeasure τ) := hu.memLp_intervalMeasure τ
  have hexp_nn : 0 ≤ 1 - 1 / p.toReal := by
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · simp
    · have hp1 : 1 ≤ p.toReal := by
        simpa using ENNReal.toReal_mono hp_top (Fact.out : (1 : ℝ≥0∞) ≤ p)
      linarith [div_le_one_of_le₀ hp1 (zero_le_one.trans hp1)]
  have hexp_le_one : 1 - 1 / p.toReal ≤ 1 := by
    have : 0 ≤ 1 / p.toReal := div_nonneg zero_le_one ENNReal.toReal_nonneg
    linarith
  have hcmp := MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (Fact.out : (1 : ℝ≥0∞) ≤ p) hu_p.aestronglyMeasurable
  rw [ENNReal.toReal_one, div_one, intervalMeasure_univ] at hcmp
  have hfin : eLpNorm u p (intervalMeasure τ) * ENNReal.ofReal τ ^ (1 - 1 / p.toReal) ≠ ⊤ :=
    ENNReal.mul_ne_top hu_p.eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hexp_nn ENNReal.ofReal_ne_top)
  have hrpow_le : τ ^ (1 - 1 / p.toReal) ≤ max 1 τ := by
    rcases le_or_gt τ 1 with hτ1 | hτ1
    · exact (Real.rpow_le_one hτ_pos.le hτ1 hexp_nn).trans (le_max_left 1 τ)
    · calc τ ^ (1 - 1 / p.toReal)
          ≤ τ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hτ1.le hexp_le_one
        _ = τ := Real.rpow_one τ
        _ ≤ max 1 τ := le_max_right 1 τ
  calc lpNormOn 1 τ u
      ≤ (eLpNorm u p (intervalMeasure τ) * ENNReal.ofReal τ ^ (1 - 1 / p.toReal)).toReal :=
        ENNReal.toReal_mono hfin hcmp
    _ = lpNormOn p τ u * τ ^ (1 - 1 / p.toReal) := by
        rw [ENNReal.toReal_mul, ← lpNormOn_def, ← ENNReal.toReal_rpow,
          ENNReal.toReal_ofReal hτ_pos.le]
    _ ≤ lpNormOn p τ u * max 1 τ :=
        mul_le_mul_of_nonneg_left hrpow_le (lpNormOn_nonneg p τ u)
    _ = max 1 τ * lpNormOn p τ u := mul_comm _ _

/-! ### 2. Mild State & Edge Trajectories and Network Well-Posedness (eq. `(5.13)`) -/

section WellPosedness

/-- Mild augmented state trajectory $\zeta(t) = (z(t), \check{z}^t) \in X$ of the kinetic
transport network system `(5.7)` for initial data $(f_0, \varphi_0) \in X$ and
locally $L^p$ junction control $u \in L^p_{\mathrm{loc}}(\mathbb{R}_+; \bm{\ell}(V))$. -/
@[expose] def networkMildState {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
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
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f₀ : EdgeSpace J l vmin vmax) (φ₀ : HistorySpace J r vmin vmax)
    {u : ℝ → JunctionSpace J vmin vmax} (hu : MemLpLoc p u) (t : ℝ) :
    NetworkStateSpace J l r vmin vmax :=
  mildSolution
    (isLpAdmissible_networkBoundaryControlB_comp hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff
      hβ_bdd hη hη_pos hvar_bdd hM hM_pos p)
    (WithLp.toLp 1 (f₀, φ₀)) hu t

theorem networkMildState_def {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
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
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f₀ : EdgeSpace J l vmin vmax) (φ₀ : HistorySpace J r vmin vmax)
    {u : ℝ → JunctionSpace J vmin vmax} (hu : MemLpLoc p u) (t : ℝ) :
    networkMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd hM
        hM_pos p f₀ φ₀ hu t =
      mildSolution
        (isLpAdmissible_networkBoundaryControlB_comp hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff
          hβ_bdd hη hη_pos hvar_bdd hM hM_pos p)
        (WithLp.toLp 1 (f₀, φ₀)) hu t := rfl

/-- First component `z(t) = [ζ(t)]₁ ∈ X^{\mathsf{e}}` (eq. `(5.13)`). -/
@[expose] def networkEdgeSolution {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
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
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f₀ : EdgeSpace J l vmin vmax) (φ₀ : HistorySpace J r vmin vmax)
    {u : ℝ → JunctionSpace J vmin vmax} (hu : MemLpLoc p u) (t : ℝ) :
    EdgeSpace J l vmin vmax :=
  (networkMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd hM
    hM_pos p f₀ φ₀ hu t).fst

theorem networkEdgeSolution_def {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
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
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f₀ : EdgeSpace J l vmin vmax) (φ₀ : HistorySpace J r vmin vmax)
    {u : ℝ → JunctionSpace J vmin vmax} (hu : MemLpLoc p u) (t : ℝ) :
    networkEdgeSolution hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd
        hM hM_pos p f₀ φ₀ hu t =
      (networkMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd hM
        hM_pos p f₀ φ₀ hu t).fst := rfl

@[simp]
theorem networkMildState_zero {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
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
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f₀ : EdgeSpace J l vmin vmax) (φ₀ : HistorySpace J r vmin vmax)
    {u : ℝ → JunctionSpace J vmin vmax} (hu : MemLpLoc p u) :
    networkMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd hM
        hM_pos p f₀ φ₀ hu 0 =
      WithLp.toLp 1 (f₀, φ₀) :=
  mildSolution_zero
    (isLpAdmissible_networkBoundaryControlB_comp hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff
      hβ_bdd hη hη_pos hvar_bdd hM hM_pos p)
    (WithLp.toLp 1 (f₀, φ₀)) hu

@[simp]
theorem networkEdgeSolution_zero {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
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
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f₀ : EdgeSpace J l vmin vmax) (φ₀ : HistorySpace J r vmin vmax)
    {u : ℝ → JunctionSpace J vmin vmax} (hu : MemLpLoc p u) :
    networkEdgeSolution hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd hM
        hM_pos p f₀ φ₀ hu 0 = f₀ := by
  rw [networkEdgeSolution_def, networkMildState_zero (hcoeff := hcoeff)]; rfl

theorem norm_networkEdgeSolution_le {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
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
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f₀ : EdgeSpace J l vmin vmax) (φ₀ : HistorySpace J r vmin vmax)
    {u : ℝ → JunctionSpace J vmin vmax} (hu : MemLpLoc p u) (t : ℝ) :
    ‖networkEdgeSolution hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd hM
        hM_pos p f₀ φ₀ hu t‖ ≤
      ‖networkMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd hM
        hM_pos p f₀ φ₀ hu t‖ := by
  rw [networkEdgeSolution_def, WithLp.prod_norm_eq_of_L1]
  linarith [norm_nonneg (networkMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη
    hη_pos hvar_bdd hM hM_pos p f₀ φ₀ hu t).snd]

@[simp]
theorem embed_networkMildState {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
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
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f₀ : EdgeSpace J l vmin vmax) (φ₀ : HistorySpace J r vmin vmax)
    {u : ℝ → JunctionSpace J vmin vmax} (hu : MemLpLoc p u) (t : ℝ) :
    ExtrapolationSpace.embed
        (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
          hvar_bdd hM hM_pos)
        (networkMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd
          hM hM_pos p f₀ φ₀ hu t) =
      mildTrajectoryExtrapolated
        (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
          hvar_bdd hM hM_pos)
        (networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
          hvar_bdd hM hM_pos)
        (networkInputK vmin vmax M hM) (WithLp.toLp 1 (f₀, φ₀)) u t :=
  embed_mildSolution
    (isLpAdmissible_networkBoundaryControlB_comp hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff
      hβ_bdd hη hη_pos hvar_bdd hM hM_pos p)
    (WithLp.toLp 1 (f₀, φ₀)) hu t

/-- Continuity of `networkMildState` on `[0, ∞)` across the full range `1 ≤ p ≤ ∞`. -/
theorem continuousOn_networkMildState {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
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
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f₀ : EdgeSpace J l vmin vmax) (φ₀ : HistorySpace J r vmin vmax)
    {u : ℝ → JunctionSpace J vmin vmax} (hu : MemLpLoc p u) :
    ContinuousOn
      (networkMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd hM
        hM_pos p f₀ φ₀ hu)
      (Set.Ici 0) := by
  let T := networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
    hvar_bdd hM hM_pos
  rcases eq_or_lt_of_le (Fact.out : (1 : ℝ≥0∞) ≤ p) with rfl | hp1
  · exact (isLpAdmissible_networkBoundaryControlB_comp hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff
      hβ_bdd hη hη_pos hvar_bdd hM hM_pos 1).continuousOn_mildSolution ENNReal.one_ne_top _ hu
  · have hzc := isZeroClassLpAdmissible_networkBoundaryControlB_comp hvmin hv hl hl_inf hl_bdd hr
      hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd hM hM_pos hp1
    have heq : networkMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
          hvar_bdd hM hM_pos p f₀ φ₀ hu =
        mildSolution hzc.isLpAdmissible (WithLp.toLp 1 (f₀, φ₀)) hu := by
      ext t
      apply ExtrapolationSpace.embed_injective T
      exact (embed_networkMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
        hvar_bdd hM hM_pos p f₀ φ₀ hu t).trans
        (embed_mildSolution hzc.isLpAdmissible _ hu t).symm
    rw [heq]
    exact hzc.continuousOn_mildSolution _ hu

/-- Continuity of `networkEdgeSolution` on `[0, ∞)` across the full range `1 ≤ p ≤ ∞`. -/
theorem continuousOn_networkEdgeSolution {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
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
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f₀ : EdgeSpace J l vmin vmax) (φ₀ : HistorySpace J r vmin vmax)
    {u : ℝ → JunctionSpace J vmin vmax} (hu : MemLpLoc p u) :
    ContinuousOn
      (networkEdgeSolution hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd
        hM hM_pos p f₀ φ₀ hu)
      (Set.Ici 0) :=
  Continuous.comp_continuousOn (WithLp.continuous_fst 1 _ _)
    (continuousOn_networkMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
      hvar_bdd hM hM_pos p f₀ φ₀ hu)

/-- Uniqueness of mild solutions to eq. `(5.7)` on `[0, ∞)`. -/
theorem eqOn_networkMildState {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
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
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f₀ : EdgeSpace J l vmin vmax) (φ₀ : HistorySpace J r vmin vmax)
    {u : ℝ → JunctionSpace J vmin vmax} (hu : MemLpLoc p u)
    {w : ℝ → NetworkStateSpace J l r vmin vmax}
    (hw : ∀ t : ℝ, 0 ≤ t →
      ExtrapolationSpace.embed
          (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
            hvar_bdd hM hM_pos) (w t) =
        mildTrajectoryExtrapolated
          (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
            hvar_bdd hM hM_pos)
          (networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
            hvar_bdd hM hM_pos)
          (networkInputK vmin vmax M hM) (WithLp.toLp 1 (f₀, φ₀)) u t) :
    Set.EqOn w
      (networkMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd hM
        hM_pos p f₀ φ₀ hu)
      (Set.Ici 0) := fun t ht ↦
  ExtrapolationSpace.embed_injective
    (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd
      hM hM_pos)
    ((hw t ht).trans (embed_networkMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη
      hη_pos hvar_bdd hM hM_pos p f₀ φ₀ hu t).symm)

/-- Uniform-in-`p` finite-horizon norm estimate on `networkMildState`. -/
theorem norm_networkMildState_le_uniform {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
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
    {τ : ℝ} (hτ : 0 ≤ τ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f₀ : EdgeSpace J l vmin vmax) (φ₀ : HistorySpace J r vmin vmax)
    {u : ℝ → JunctionSpace J vmin vmax} (hu : MemLpLoc p u) :
    let T := networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
      hvar_bdd hM hM_pos
    let hadm₁ := isLpAdmissible_networkBoundaryControlB_comp hvmin hv hl hl_inf hl_bdd hr hr_bdd
      hcoeff hβ_bdd hη hη_pos hvar_bdd hM hM_pos 1
    ‖networkMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd hM
        hM_pos p f₀ φ₀ hu τ‖ ≤
      (max ‖T.realOperator τ‖ (admissibilityConst hadm₁ τ * max 1 τ) + 1) *
        (‖f₀‖ + ‖φ₀‖ + lpNormOn p τ u) := by
  let T := networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
    hvar_bdd hM hM_pos
  let hadm₁ := isLpAdmissible_networkBoundaryControlB_comp hvmin hv hl hl_inf hl_bdd hr hr_bdd
    hcoeff hβ_bdd hη hη_pos hvar_bdd hM hM_pos 1
  have hu₁ : MemLpLoc 1 u := fun t ht ↦ (hu t ht).mono_exponent Fact.out
  let z₀ : NetworkStateSpace J l r vmin vmax := WithLp.toLp 1 (f₀, φ₀)
  have hsol_eq : networkMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
        hvar_bdd hM hM_pos p f₀ φ₀ hu τ = mildSolution hadm₁ z₀ hu₁ τ :=
    ExtrapolationSpace.embed_injective T
      ((embed_networkMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
        hvar_bdd hM hM_pos p f₀ φ₀ hu τ).trans (embed_mildSolution hadm₁ z₀ hu₁ τ).symm)
  let C : ℝ := max ‖T.realOperator τ‖ (admissibilityConst hadm₁ τ * max 1 τ) + 1
  have hT_le : ‖T.realOperator τ‖ ≤ C := by
    dsimp [C]; linarith [le_max_left ‖T.realOperator τ‖ (admissibilityConst hadm₁ τ * max 1 τ)]
  have hc₁_le : admissibilityConst hadm₁ τ * max 1 τ ≤ C := by
    dsimp [C]; linarith [le_max_right ‖T.realOperator τ‖ (admissibilityConst hadm₁ τ * max 1 τ)]
  have hnorm_in : ‖liftedInputMap hadm₁ τ hu₁‖ ≤ C * lpNormOn p τ u := by
    calc ‖liftedInputMap hadm₁ τ hu₁‖
        ≤ admissibilityConst hadm₁ τ * lpNormOn 1 τ u := norm_liftedInputMap_le hadm₁ τ hu₁
      _ ≤ admissibilityConst hadm₁ τ * (max 1 τ * lpNormOn p τ u) :=
          mul_le_mul_of_nonneg_left (lpNormOn_one_le_mul_lpNormOn_net hτ hu)
            (admissibilityConst_nonneg hadm₁ τ)
      _ = (admissibilityConst hadm₁ τ * max 1 τ) * lpNormOn p τ u := by ring
      _ ≤ C * lpNormOn p τ u :=
          mul_le_mul_of_nonneg_right hc₁_le (lpNormOn_nonneg p τ u)
  have hz₀_norm : ‖z₀‖ = ‖f₀‖ + ‖φ₀‖ := by
    dsimp [z₀]; rw [WithLp.prod_norm_eq_of_L1, WithLp.toLp_fst, WithLp.toLp_snd]
  rw [hsol_eq, mildSolution_def]
  calc ‖T.realOperator τ z₀ + liftedInputMap hadm₁ τ hu₁‖
      ≤ ‖T.realOperator τ z₀‖ + ‖liftedInputMap hadm₁ τ hu₁‖ := norm_add_le _ _
    _ ≤ ‖T.realOperator τ‖ * ‖z₀‖ + C * lpNormOn p τ u :=
        add_le_add ((T.realOperator τ).le_opNorm z₀) hnorm_in
    _ ≤ C * ‖z₀‖ + C * lpNormOn p τ u :=
        add_le_add_left (mul_le_mul_of_nonneg_right hT_le (norm_nonneg z₀)) _
    _ = C * (‖f₀‖ + ‖φ₀‖ + lpNormOn p τ u) := by rw [hz₀_norm]; ring

/-- Bundled well-posedness for the kinetic transport network system `(5.7)` across
the full exponent range `p ∈ [1, ∞]`. -/
theorem network_wellPosedness {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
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
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    let T := networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
      hvar_bdd hM hM_pos
    let B := networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
      hvar_bdd hM hM_pos
    let K := networkInputK vmin vmax M hM
    (∀ (f₀ : EdgeSpace J l vmin vmax) (φ₀ : HistorySpace J r vmin vmax)
        {u : ℝ → JunctionSpace J vmin vmax}, MemLpLoc p u →
      ∃ ζ : ℝ → NetworkStateSpace J l r vmin vmax,
        ContinuousOn ζ (Set.Ici 0) ∧
        ζ 0 = WithLp.toLp 1 (f₀, φ₀) ∧
        (∀ t : ℝ, 0 ≤ t →
          ExtrapolationSpace.embed T (ζ t) =
            mildTrajectoryExtrapolated T B K (WithLp.toLp 1 (f₀, φ₀)) u t) ∧
        (∀ w : ℝ → NetworkStateSpace J l r vmin vmax,
          (∀ t : ℝ, 0 ≤ t →
            ExtrapolationSpace.embed T (w t) =
              mildTrajectoryExtrapolated T B K (WithLp.toLp 1 (f₀, φ₀)) u t) →
          Set.EqOn w ζ (Set.Ici 0))) ∧
    (∀ τ : ℝ, 0 ≤ τ → ∃ C : ℝ, 0 < C ∧
      ∀ (f₀ : EdgeSpace J l vmin vmax) (φ₀ : HistorySpace J r vmin vmax)
        {u : ℝ → JunctionSpace J vmin vmax}, MemLpLoc p u →
        ∀ w : ℝ → NetworkStateSpace J l r vmin vmax,
          (∀ t : ℝ, 0 ≤ t →
            ExtrapolationSpace.embed T (w t) =
              mildTrajectoryExtrapolated T B K (WithLp.toLp 1 (f₀, φ₀)) u t) →
          ‖w τ‖ ≤ C * (‖f₀‖ + ‖φ₀‖ + lpNormOn p τ u)) := by
  refine ⟨fun f₀ φ₀ u hu ↦ ⟨networkMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη
      hη_pos hvar_bdd hM hM_pos p f₀ φ₀ hu,
    continuousOn_networkMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
      hvar_bdd hM hM_pos p f₀ φ₀ hu,
    networkMildState_zero hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd
      hM hM_pos p f₀ φ₀ hu,
    fun t _ ↦ embed_networkMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
      hvar_bdd hM hM_pos p f₀ φ₀ hu t,
    fun w hw ↦ eqOn_networkMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
      hvar_bdd hM hM_pos p f₀ φ₀ hu hw⟩, ?_⟩
  intro τ hτ
  let T := networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
    hvar_bdd hM hM_pos
  let hadm₁ := isLpAdmissible_networkBoundaryControlB_comp hvmin hv hl hl_inf hl_bdd hr hr_bdd
    hcoeff hβ_bdd hη hη_pos hvar_bdd hM hM_pos 1
  let C : ℝ := max ‖T.realOperator τ‖ (admissibilityConst hadm₁ τ * max 1 τ) + 1
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ max ‖T.realOperator τ‖ (admissibilityConst hadm₁ τ * max 1 τ) :=
      le_max_of_le_left (norm_nonneg _)
    dsimp [C]; linarith
  refine ⟨C, hC_pos, fun f₀ φ₀ u hu w hw ↦ ?_⟩
  rw [eqOn_networkMildState hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd
    hM hM_pos p f₀ φ₀ hu hw hτ]
  exact norm_networkMildState_le_uniform hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη
    hη_pos hvar_bdd hM hM_pos hτ p f₀ φ₀ hu

end WellPosedness

/-! ### 3. Theorem 5.1 (eq. `(5.12)`) -/

section Theorem51

/-- **Theorem 5.1 (eq. `(5.12)`)**: Under standing assumptions on the
infinite kinetic transport network (`0 < lInf l`, `lSup l < ∞`, `rSup r < ∞`, `betaSup < ∞`,
`varSup < ∞`, `0 ≤ M`, `IsPositiveStieltjesFamily η r`), for every `p ∈ [1, ∞]`, the coupled
network system is exponentially $L^p$-ISS if and only if $r(\Lambda) < 1$. -/
theorem network_isExpLpISS_iff {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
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
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsExpLpISS
        (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
          hvar_bdd hM hM_pos)
        (networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
          hvar_bdd hM hM_pos)
        (networkInputK vmin vmax M hM) p ↔
      gelfandRadius
        (transmissionOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM) < 1 :=
  (isExpLpISS_iff_of_lpAdmissible_one _ _ _
    (isLpAdmissible_one_networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd
      hη hη_pos hvar_bdd hM hM_pos) p).trans
    (networkCoupledSemigroup_growthBound_lt_zero_iff_transmissionOp hvmin hv hl hl_inf hl_bdd hr
      hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd hM hM_pos)

/-- $p = \infty$ specialization of Theorem 5.1: exponential ISS holds iff
$r(\Lambda) < 1$. -/
theorem network_isExpISS_iff {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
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
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j) :
    IsExpISS
        (networkCoupledSemigroup hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
          hvar_bdd hM hM_pos)
        (networkBoundaryControlB hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos
          hvar_bdd hM hM_pos)
        (networkInputK vmin vmax M hM) ↔
      gelfandRadius
        (transmissionOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM) < 1 :=
  network_isExpLpISS_iff hvmin hv hl hl_inf hl_bdd hr hr_bdd hcoeff hβ_bdd hη hη_pos hvar_bdd hM
    hM_pos ⊤

end Theorem51


end Papers.arxiv_2604_11031

end
