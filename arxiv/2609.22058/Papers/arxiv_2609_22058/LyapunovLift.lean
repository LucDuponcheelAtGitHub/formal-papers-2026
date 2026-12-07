module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Korda, "Lyapunov stability of
   polynomial vector fields is undecidable", arXiv:2609.22058 (v2),
   https://arxiv.org/abs/2609.22058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.EMetricSpace.Lipschitz

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Lyapunov Stability, Homogeneous Scaling, Polar Decomposition, and Projective Lift

Formalization of Sections 1 and 2 of Milan Korda, *"Lyapunov stability of polynomial vector
fields is undecidable"* (`arXiv:2609.22058v2`), under standard Lean axioms.

## Main declarations

* **Lyapunov stability equivalence**: `isLyapunovStable_zero_iff_global`.
* **Homogeneous vector fields and scaling lemma**: `IsHomogeneousField`,
  `scale_homogeneous_local`, `scale_homogeneous_global`,
  `isLyapunovStable_zero_iff_uniform_linear_bound`,
  `isLyapunovStable_zero_iff_uniform_linear_bound_global`.
* **Accumulated output**: `accumulatedOutput`, `accumulatedOutput_lt_top_iff`,
  `accumulatedOutput_eq_sSup_maximal`.
* **Polar decomposition**: `radialRate`, `tangentialField`,
  `norm_eq_one_of_isLocalForwardODESol_tangentialField`,
  `existsUnique_globalForwardODESol_tangentialField`, `polarMaxGain`,
  `polar_decomposition_of_trajectory`, `trajectory_of_polar_lift`,
  `isLyapunovStable_zero_iff_polarMaxGain_lt_top`.
* **Projective lift**: `homogMvPoly`, `liftPoly`, `polyEval`, `polyField`, `liftField`,
  `centralProj`, `upperLift`, `polarMaxGain_liftField_eq_accumulatedOutput`,
  `isLyapunovStable_liftField_iff`.

## Source correspondence

- `arnold_arxiv_v2.tex` (`arXiv:2609.22058v2`):
  - `\label{def:stab}`: `isLyapunovStable_zero_iff_global`.
  - `\label{lem:scaling}`: `IsHomogeneousField`, `isLyapunovStable_zero_iff_uniform_linear_bound`,
    `isLyapunovStable_zero_iff_uniform_linear_bound_global`.
  - `\label{def:B}`, `\eqref{eq:B}`: `accumulatedOutput`, `accumulatedOutput_lt_top_iff`,
    `accumulatedOutput_eq_sSup_maximal`.
  - `\eqref{eq:polar}`, `\eqref{eq:radius}`, `\label{lem:polar}`: `radialRate`,
    `tangentialField`, `polarMaxGain`, `polar_decomposition_of_trajectory`,
    `trajectory_of_polar_lift`, `isLyapunovStable_zero_iff_polarMaxGain_lt_top`.
  - `\eqref{eq:F}`, `\eqref{eq:Fsphere}`, `\eqref{eq:chart}`, `\label{prop:lift}`:
    `homogMvPoly`, `liftPoly`, `polyEval`, `polyField`, `liftField`,
    `isLyapunovStable_liftField_iff`.

-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2609_22058

/-! ### 1. Global Characterization of Lyapunov Stability -/

section GlobalStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a proper real Banach space, a locally Lipschitz vector field `F` with `F 0 = 0` is
Lyapunov stable at the origin if and only if for every `ε > 0` there exists `η > 0` such that
every trajectory starting inside `ball 0 η` extends globally to `[0, ∞)` with norm strictly below
`ε` for all `t ≥ 0`. -/
theorem isLyapunovStable_zero_iff_global [ProperSpace E] {F : E → E}
    (hF_lip : LocallyLipschitz F) (hF0 : F 0 = 0) :
    ODE.IsLyapunovStable F 0 ↔
      ∀ ε > 0, ∃ η > 0, ∀ x₀ : E, ‖x₀‖ < η →
        ∃ x : ℝ → E, ODE.IsGlobalForwardODESol F univ x₀ x ∧ ∀ t ≥ 0, ‖x t‖ < ε := by
  constructor
  · intro hstab ε hε; obtain ⟨δ, hδ, hδ_stab⟩ := hstab.2 ε hε; refine ⟨δ, hδ, fun x₀ hx₀ ↦ ?_⟩
    have htrap : ∀ T ≥ 0, ∀ y : ℝ → E, ODE.IsLocalForwardODESol F univ x₀ T y →
        ∀ t ∈ Icc 0 T, y t ∈ closedBall (0 : E) ε := fun T hT y hy t ht ↦ by
      rw [mem_closedBall_zero_iff]
      have hsub : ‖y t‖ < ε := by
        simpa only [sub_zero] using hδ_stab T hT y (by simpa [hy.apply_zero] using hy)
          (by simpa [hy.apply_zero] using hx₀) t ht
      exact hsub.le
    obtain ⟨x, hx, _⟩ := ODE.exists_globalForwardODESol_of_compact_trap isOpen_univ
      hF_lip.locallyLipschitzOn (isCompact_closedBall 0 ε) (subset_univ _)
      (htrap 0 le_rfl (fun _ ↦ x₀) (ODE.IsLocalForwardODESol.of_zero rfl (mem_univ x₀))
        0 ⟨le_rfl, le_rfl⟩) htrap
    refine ⟨x, hx, fun t ht ↦ ?_⟩
    simpa only [sub_zero] using hδ_stab t ht x (by simpa [hx.apply_zero] using hx.restrict_Icc ht)
      (by simpa [hx.apply_zero] using hx₀) t ⟨ht, le_rfl⟩
  · intro hglob; refine ⟨hF0, fun ε hε ↦ ?_⟩; obtain ⟨η, hη, hx_ex⟩ := hglob ε hε
    refine ⟨η, hη, fun T _ x hx hx0 t ht ↦ ?_⟩; rw [sub_zero] at hx0 ⊢
    obtain ⟨y, hy, hy_lt⟩ := hx_ex (x 0) hx0
    rw [ODE.eqOn_Icc_of_locallyLipschitzOn hF_lip.locallyLipschitzOn hx (hy.restrict_Icc hx.nonneg)
      ht]
    exact hy_lt t ht.1

end GlobalStability

/-! ### 2. Homogeneous Vector Fields and Scaling Lemma -/

section HomogeneousScaling

/-- A vector field `F : E → E` is **homogeneous of degree `D`** if `F (lam • Y) = lam ^ D • F Y`
for every scalar `lam : ℝ` and vector `Y : E`. -/
def IsHomogeneousField {E : Type*} [SMul ℝ E] (D : ℕ) (F : E → E) : Prop :=
  ∀ (lam : ℝ) (Y : E), F (lam • Y) = lam ^ D • F Y

/-- Definitional unfolding of `IsHomogeneousField`. -/
theorem isHomogeneousField_def {E : Type*} [SMul ℝ E] (D : ℕ) (F : E → E) :
    IsHomogeneousField D F = (∀ (lam : ℝ) (Y : E), F (lam • Y) = lam ^ D • F Y) := rfl

/-- Equational characterization of `IsHomogeneousField`. -/
@[grind =]
theorem isHomogeneousField_iff {E : Type*} [SMul ℝ E] {D : ℕ} {F : E → E} :
    IsHomogeneousField D F ↔ ∀ (lam : ℝ) (Y : E), F (lam • Y) = lam ^ D • F Y := Iff.rfl

/-- A homogeneous vector field of positive degree `1 ≤ D` vanishes at the origin. -/
theorem IsHomogeneousField.apply_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D : ℕ} {F : E → E} (hF : IsHomogeneousField D F) (hD : 1 ≤ D) : F 0 = 0 := by
  simpa [zero_pow (by omega : D ≠ 0)] using hF 0 0

/-- A homogeneous vector field of odd degree is an odd function: `F (-Y) = -F Y`. -/
theorem IsHomogeneousField.neg_apply_of_odd {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D : ℕ} {F : E → E} (hF : IsHomogeneousField D F) (hD : Odd D) (Y : E) :
    F (-Y) = -F Y := by
  simpa [hD.neg_one_pow] using hF (-1) Y

/-- Scaling symmetry for local forward solutions of homogeneous ODEs of degree `D ≥ 1`. -/
theorem scale_homogeneous_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℕ} {F : E → E} (hF : IsHomogeneousField D F) (hD : 1 ≤ D) {lam : ℝ} (hlam : 0 < lam)
    {y₀ : E} {T : ℝ} {Y : ℝ → E} (hY : ODE.IsLocalForwardODESol F univ y₀ T Y) :
    ODE.IsLocalForwardODESol F univ (lam • y₀) (T / lam ^ (D - 1))
      (fun t ↦ lam • Y (lam ^ (D - 1) * t)) := by
  set μ : ℝ := lam ^ (D - 1); have hμ : 0 < μ := pow_pos hlam (D - 1)
  have hmaps : MapsTo (fun t : ℝ ↦ μ * t) (Icc 0 (T / μ)) (Icc 0 T) := fun t ht ↦
    ⟨mul_nonneg hμ.le ht.1,
      (mul_le_mul_of_nonneg_left ht.2 hμ.le).trans_eq (mul_div_cancel₀ T hμ.ne')⟩
  refine ⟨div_nonneg hY.nonneg hμ.le, by simp [hY.apply_zero], fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
  have hcomp : HasDerivWithinAt (fun u ↦ Y (μ * u)) (μ • F (Y (μ * t))) (Icc 0 (T / μ)) t := by
    simpa only [Function.comp_def] using (hY.hasDerivWithinAt (hmaps ht)).scomp t
      ((((hasDerivAt_id' t).const_mul μ).congr_deriv (by simp)).hasDerivWithinAt) hmaps
  refine (hcomp.const_smul lam).congr_deriv ?_
  rw [hF lam (Y (μ * t)), smul_smul, show lam * μ = lam ^ D by
    dsimp [μ]; rw [← pow_succ', Nat.sub_add_cancel hD]]

/-- Scaling symmetry for global forward solutions of homogeneous ODEs of degree `D ≥ 1`. -/
theorem scale_homogeneous_global {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {D : ℕ} {F : E → E} (hF : IsHomogeneousField D F) (hD : 1 ≤ D)
    {lam : ℝ} (hlam : 0 < lam) {y₀ : E} {Y : ℝ → E}
    (hY : ODE.IsGlobalForwardODESol F univ y₀ Y) :
    ODE.IsGlobalForwardODESol F univ (lam • y₀) (fun t ↦ lam • Y (lam ^ (D - 1) * t)) := by
  set μ : ℝ := lam ^ (D - 1); have hμ : 0 < μ := pow_pos hlam (D - 1)
  have hmaps : MapsTo (fun t : ℝ ↦ μ * t) (Ici 0) (Ici 0) := fun t ht ↦ mul_nonneg hμ.le ht
  refine ⟨by simp [hY.apply_zero], fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
  have hcomp : HasDerivWithinAt (fun u ↦ Y (μ * u)) (μ • F (Y (μ * t))) (Ici 0) t := by
    simpa only [Function.comp_def] using (hY.hasDerivWithinAt (hmaps ht)).scomp t
      ((((hasDerivAt_id' t).const_mul μ).congr_deriv (by simp)).hasDerivWithinAt) hmaps
  refine (hcomp.const_smul lam).congr_deriv ?_
  rw [hF lam (Y (μ * t)), smul_smul, show lam * μ = lam ^ D by
    dsimp [μ]; rw [← pow_succ', Nat.sub_add_cancel hD]]

private lemma eq_zero_of_isLocalForwardODESol_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → E} (hF_lip : LocallyLipschitz F) (hF0 : F 0 = 0)
    {T : ℝ} {Y : ℝ → E} (hY : ODE.IsLocalForwardODESol F univ 0 T Y) :
    EqOn Y (fun _ ↦ (0 : E)) (Icc 0 T) :=
  ODE.eqOn_Icc_of_locallyLipschitzOn hF_lip.locallyLipschitzOn hY
    ⟨hY.nonneg, rfl, fun _ _ ↦ mem_univ _, fun _ _ ↦ by
      rw [hF0]; exact (hasDerivAt_const _ (0 : E)).hasDerivWithinAt⟩

/-- **Homogeneous scaling lemma (local forward form)**: a locally Lipschitz homogeneous vector
field `F` of degree `D ≥ 1` is Lyapunov stable at the origin if and only if there is a uniform
linear growth constant `C ≥ 0` bounding every local forward trajectory by `‖Y t‖ ≤ C * ‖y₀‖`. -/
theorem isLyapunovStable_zero_iff_uniform_linear_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {D : ℕ} {F : E → E}
    (hF_lip : LocallyLipschitz F) (hF : IsHomogeneousField D F) (hD : 1 ≤ D) :
    ODE.IsLyapunovStable F 0 ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (y₀ : E) (T : ℝ) (Y : ℝ → E),
        ODE.IsLocalForwardODESol F univ y₀ T Y → ∀ t ∈ Icc 0 T, ‖Y t‖ ≤ C * ‖y₀‖ := by
  have hF0 : F 0 = 0 := hF.apply_zero hD
  constructor
  · intro hstab
    obtain ⟨η, hη, hη_stab⟩ := hstab.2 1 zero_lt_one
    refine ⟨2 / η, div_nonneg zero_le_two hη.le, fun y₀ T Y hY t ht ↦ ?_⟩
    by_cases hy₀ : y₀ = 0
    · subst hy₀; simp [eq_zero_of_isLocalForwardODESol_zero hF_lip hF0 hY ht]
    · have hyn : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀
      set lam : ℝ := η / (2 * ‖y₀‖)
      have hlam : 0 < lam := div_pos hη (by positivity)
      set μ : ℝ := lam ^ (D - 1)
      have hμ : 0 < μ := pow_pos hlam (D - 1)
      have hYlam := scale_homogeneous_local hF hD hlam hY
      have hinit : ‖(fun s ↦ lam • Y (μ * s)) 0 - 0‖ < η := by
        dsimp only
        rw [sub_zero, mul_zero, hY.apply_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
        dsimp [lam]; rw [show η / (2 * ‖y₀‖) * ‖y₀‖ = η / 2 by field_simp [hyn.ne']]
        exact half_lt_self hη
      have hbound := hη_stab (T / μ) hYlam.nonneg (fun s ↦ lam • Y (μ * s))
        (by simpa [hY.apply_zero] using hYlam) hinit (t / μ)
        ⟨div_nonneg ht.1 hμ.le, div_le_div_of_nonneg_right ht.2 hμ.le⟩
      rw [sub_zero, mul_div_cancel₀ t hμ.ne', norm_smul, Real.norm_eq_abs,
        abs_of_pos hlam] at hbound
      have hmul : ‖Y t‖ < 1 / lam := (lt_div_iff₀' hlam).mpr hbound
      exact (hmul.trans_eq (by dsimp [lam]; field_simp [hη.ne', hyn.ne'])).le
  · rintro ⟨C, hC, hbound⟩
    refine ⟨hF0, fun ε hε ↦ ⟨ε / (C + 1), div_pos hε (by positivity), fun T _ x hx hx0 t ht ↦ ?_⟩⟩
    rw [sub_zero] at hx0 ⊢
    have h1 : C * ‖x 0‖ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hx0.le hC
    have h2 : C * (ε / (C + 1)) < (C + 1) * (ε / (C + 1)) := by
      nlinarith [div_pos hε (by positivity : 0 < C + 1)]
    have hC_lt : C * ‖x 0‖ < ε := (h1.trans_lt h2).trans_eq (mul_div_cancel₀ _ (by positivity))
    exact (hbound (x 0) T x hx t ht).trans_lt hC_lt

/-- **Homogeneous scaling lemma (global form)**: on a proper real Banach space, a locally
Lipschitz homogeneous vector field `F` of degree `D ≥ 1` is Lyapunov stable at the origin if and
only if there is `C ≥ 0` such that every initial state `y₀` admits a global forward solution with
`‖Y t‖ ≤ C * ‖y₀‖` for all `t ≥ 0`. -/
theorem isLyapunovStable_zero_iff_uniform_linear_bound_global {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {D : ℕ} {F : E → E}
    (hF_lip : LocallyLipschitz F) (hF : IsHomogeneousField D F) (hD : 1 ≤ D) :
    ODE.IsLyapunovStable F 0 ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ y₀ : E, ∃ Y : ℝ → E,
        ODE.IsGlobalForwardODESol F univ y₀ Y ∧ ∀ t ≥ 0, ‖Y t‖ ≤ C * ‖y₀‖ := by
  rw [isLyapunovStable_zero_iff_uniform_linear_bound hF_lip hF hD]
  refine ⟨fun ⟨C, hC, hbound⟩ ↦ ⟨C, hC, fun y₀ ↦ ?_⟩,
    fun ⟨C, hC, hglob⟩ ↦ ⟨C, hC, fun y₀ T Y hY t ht ↦ ?_⟩⟩
  · obtain ⟨Y, hY, _⟩ := ODE.exists_globalForwardODESol_of_compact_trap isOpen_univ
      hF_lip.locallyLipschitzOn (isCompact_closedBall 0 (C * ‖y₀‖)) (subset_univ _)
      (mem_closedBall_zero_iff.mpr (hbound y₀ 0 (fun _ ↦ y₀)
        (ODE.IsLocalForwardODESol.of_zero rfl (mem_univ y₀)) 0 ⟨le_rfl, le_rfl⟩))
      fun T _ y hy t ht ↦ mem_closedBall_zero_iff.mpr (hbound y₀ T y hy t ht)
    exact ⟨Y, hY, fun t ht ↦ hbound y₀ t Y (hY.restrict_Icc ht) t ⟨ht, le_rfl⟩⟩
  · obtain ⟨Z, hZ, hZ_bound⟩ := hglob y₀
    rw [ODE.eqOn_Icc_of_locallyLipschitzOn hF_lip.locallyLipschitzOn hY
      (hZ.restrict_Icc hY.nonneg) ht]
    exact hZ_bound t ht.1

end HomogeneousScaling

/-! ### 3. Accumulated Output `B(P, b)` -/

section AccumulatedOutput

/-- The **accumulated output** `B(P, b) ∈ [0, ∞]` of a vector field `P` with scalar output `b`
on `ℝ^d`, defined as the supremum of `∫ s in 0..T, b (x s)` over all initial states `x₀` and
finite local forward solution segments `x` of `x' = P(x)` on `[0, T]`. -/
noncomputable def accumulatedOutput {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  sSup { r : ℝ≥0∞ |
    ∃ (x₀ : EuclideanSpace ℝ (Fin d)) (T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin d)),
      ODE.IsLocalForwardODESol P univ x₀ T x ∧
      ENNReal.ofReal (∫ s in (0 : ℝ)..T, b (x s)) = r }

/-- Defining equality for `accumulatedOutput`. -/
theorem accumulatedOutput_def {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → ℝ) :
    accumulatedOutput P b =
      sSup { r : ℝ≥0∞ |
        ∃ (x₀ : EuclideanSpace ℝ (Fin d)) (T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin d)),
          ODE.IsLocalForwardODESol P univ x₀ T x ∧
          ENNReal.ofReal (∫ s in (0 : ℝ)..T, b (x s)) = r } := rfl

/-- Finiteness of `accumulatedOutput P b` is equivalent to a uniform upper bound over all initial
states and finite local forward solution segments. -/
theorem accumulatedOutput_lt_top_iff {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → ℝ) :
    accumulatedOutput P b < ⊤ ↔
      ∃ M : ℝ, 0 ≤ M ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (T : ℝ)
        (x : ℝ → EuclideanSpace ℝ (Fin d)),
        ODE.IsLocalForwardODESol P univ x₀ T x → ∫ s in (0 : ℝ)..T, b (x s) ≤ M := by
  constructor
  · intro hlt
    refine ⟨(accumulatedOutput P b).toReal, ENNReal.toReal_nonneg, fun x₀ T x hx ↦ ?_⟩
    by_cases hI : ∫ s in (0 : ℝ)..T, b (x s) ≤ 0
    · exact hI.trans ENNReal.toReal_nonneg
    · have hmem : ENNReal.ofReal (∫ s in (0 : ℝ)..T, b (x s)) ≤ accumulatedOutput P b :=
        le_sSup ⟨x₀, T, x, hx, rfl⟩
      rw [← ENNReal.ofReal_toReal hlt.ne] at hmem
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hmem
  · rintro ⟨M, _, hM⟩
    refine (sSup_le ?_).trans_lt (ENNReal.ofReal_lt_top (r := M))
    rintro r ⟨x₀, T, x, hx, rfl⟩
    exact ENNReal.ofReal_le_ofReal (hM x₀ T x hx)

/-- Unconstrained-sign form of `accumulatedOutput_lt_top_iff` (`0 ≤ M` follows from `T = 0`). -/
theorem accumulatedOutput_lt_top_iff' {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → ℝ) :
    accumulatedOutput P b < ⊤ ↔
      ∃ M : ℝ, ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (T : ℝ)
        (x : ℝ → EuclideanSpace ℝ (Fin d)),
        ODE.IsLocalForwardODESol P univ x₀ T x → ∫ s in (0 : ℝ)..T, b (x s) ≤ M := by
  rw [accumulatedOutput_lt_top_iff]
  refine ⟨fun ⟨M, _, hM⟩ ↦ ⟨M, hM⟩, fun ⟨M, hM⟩ ↦ ⟨M, ?_, hM⟩⟩
  simpa using hM 0 0 (fun _ ↦ 0) (ODE.IsLocalForwardODESol.of_zero rfl (mem_univ 0))

/-- For locally Lipschitz `P`, `accumulatedOutput P b` agrees with the supremum over any family
of maximal forward solutions `x_max x₀` defined on `ODE.forwardExistenceSet P univ x₀`. -/
theorem accumulatedOutput_eq_sSup_maximal {d : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hP : LocallyLipschitz P)
    (b : EuclideanSpace ℝ (Fin d) → ℝ)
    (xMax : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (hxMax : ∀ x₀ T, T ∈ ODE.forwardExistenceSet P univ x₀ →
      ODE.IsLocalForwardODESol P univ x₀ T (xMax x₀)) :
    accumulatedOutput P b =
      sSup { r : ℝ≥0∞ |
        ∃ (x₀ : EuclideanSpace ℝ (Fin d)) (T : ℝ),
          T ∈ ODE.forwardExistenceSet P univ x₀ ∧
          ENNReal.ofReal (∫ s in (0 : ℝ)..T, b (xMax x₀ s)) = r } := by
  apply le_antisymm
  · refine sSup_le ?_; rintro r ⟨x₀, T, x, hx, rfl⟩
    have hmem : T ∈ ODE.forwardExistenceSet P univ x₀ := ⟨x, hx⟩
    have heq := ODE.eqOn_Icc_of_locallyLipschitzOn hP.locallyLipschitzOn hx (hxMax x₀ T hmem)
    rw [intervalIntegral.integral_congr (g := fun s ↦ b (xMax x₀ s)) fun s hs ↦ by
      rw [uIcc_of_le hx.nonneg] at hs; rw [heq hs]]
    exact le_sSup ⟨x₀, T, hmem, rfl⟩
  · refine sSup_le ?_; rintro r ⟨x₀, T, hT, rfl⟩
    exact le_sSup ⟨x₀, T, xMax x₀, hxMax x₀ T hT, rfl⟩

end AccumulatedOutput

/-! ### 4. Time Reparametrization Helper and Polar Decomposition -/

section PolarDecomposition

/-- Time-reparametrization order-isomorphism associated with `t ↦ ∫ u in 0..t, g u` on `[0, T]`
for a positive continuous weight `g` on `[0, T]`. -/
private lemma exists_timeReparam_Icc {g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hg_cont : ContinuousOn g (Icc 0 T)) (hg_pos : ∀ t ∈ Icc 0 T, 0 < g t) :
    ∃ e : ℝ ≃o ℝ, e 0 = 0 ∧ 0 ≤ e T ∧ Continuous e ∧ Continuous e.symm ∧
      (∀ t ∈ Icc 0 T, e t = ∫ u in (0 : ℝ)..t, g u) ∧ MapsTo e (Icc 0 T) (Icc 0 (e T)) ∧
      MapsTo e.symm (Icc 0 (e T)) (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt e (g t) (Icc 0 T) t) ∧
      (∀ s ∈ Icc 0 (e T), HasDerivWithinAt e.symm (g (e.symm s))⁻¹ (Icc 0 (e T)) s) ∧
      (∀ t ∈ Icc 0 T, ∀ f : ℝ → ℝ,
        ∫ u in (0 : ℝ)..t, f (e u) * g u = ∫ v in (0 : ℝ)..(e t), f v) := by
  let gExt : ℝ → ℝ := fun u ↦ g (projIcc 0 T hT u)
  have hgExt_cont : Continuous gExt := continuousOn_univ.mp (hg_cont.comp
    (continuous_subtype_val.comp continuous_projIcc).continuousOn fun u _ ↦ (projIcc 0 T hT u).2)
  obtain ⟨m, hm_mem, hm_min⟩ := (isCompact_Icc.image_of_continuousOn hg_cont).exists_isMinOn
    ⟨g 0, ⟨0, ⟨le_rfl, hT⟩, rfl⟩⟩ continuousOn_id
  obtain ⟨tm, htm, rfl⟩ := hm_mem
  set c : ℝ := g tm; have hc : 0 < c := hg_pos tm htm
  have hgExt_ge : ∀ u : ℝ, c ≤ gExt u := fun u ↦ hm_min ⟨_, (projIcc 0 T hT u).2, rfl⟩
  let G : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, gExt u
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (gExt t) t := fun t ↦
    integral_hasDerivAt_right (hgExt_cont.intervalIntegrable 0 t)
      (hgExt_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hgExt_cont.continuousAt
  have hG_mono : StrictMono G := strictMono_of_deriv_pos fun t ↦ by
    rw [(hG_deriv t).deriv]; exact hc.trans_le (hgExt_ge t)
  have hG_nonneg : ∀ t ≥ 0, c * t ≤ G t := fun t ht ↦ by
    have hle := intervalIntegral.integral_mono_on ht (intervalIntegrable_const (μ := volume))
      (hgExt_cont.intervalIntegrable 0 t) fun u _ ↦ hgExt_ge u
    simpa [G, mul_comm] using hle
  have hG_nonpos : ∀ t ≤ 0, G t ≤ c * t := fun t ht ↦ by
    have hle := intervalIntegral.integral_mono_on ht (intervalIntegrable_const (μ := volume))
      (hgExt_cont.intervalIntegrable t 0) fun u _ ↦ hgExt_ge u
    rw [intervalIntegral.integral_const, smul_eq_mul, zero_sub] at hle
    rw [show G t = -∫ u in t..(0 : ℝ), gExt u from intervalIntegral.integral_symm t 0]; linarith
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun t ↦ (hG_deriv t).continuousAt
  have hG_surj : Surjective G := hG_cont.surjective
    (tendsto_atTop_mono' atTop (eventually_ge_atTop (0 : ℝ) |>.mono hG_nonneg)
      (tendsto_const_nhds.pos_mul_atTop hc tendsto_id))
    (tendsto_atBot_mono' atBot (eventually_le_atBot (0 : ℝ) |>.mono hG_nonpos)
      (tendsto_const_nhds.pos_mul_atBot hc tendsto_id))
  let e : ℝ ≃o ℝ := hG_mono.orderIsoOfSurjective G hG_surj
  have he0 : e 0 = 0 := by simp [e, G]
  have he_deriv : ∀ u : ℝ, HasDerivAt e (gExt u) u := fun u ↦ by
    simpa [show (e : ℝ → ℝ) = G from rfl] using hG_deriv u
  have he_cont : Continuous e := continuous_iff_continuousAt.mpr fun t ↦ (he_deriv t).continuousAt
  have he_symm_deriv : ∀ u : ℝ, HasDerivAt e.symm (gExt (e.symm u))⁻¹ u := fun u ↦
    (hG_deriv (e.symm u)).of_local_left_inverse e.symm.continuous.continuousAt
      (hc.trans_le (hgExt_ge (e.symm u))).ne' (Eventually.of_forall fun y ↦ e.apply_symm_apply y)
  have hmaps_symm : MapsTo e.symm (Icc 0 (e T)) (Icc 0 T) := fun s hs ↦
    ⟨by rw [← e.symm_apply_apply 0, he0]; exact e.symm.monotone hs.1,
     by rw [← e.symm_apply_apply T]; exact e.symm.monotone hs.2⟩
  refine ⟨e, he0, by rw [← he0]; exact e.monotone hT, he_cont, e.symm.continuous,
    fun t ht ↦ intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_le ht.1] at hu; simp [projIcc_of_mem hT ⟨hu.1, hu.2.trans ht.2⟩],
    fun t ht ↦ ⟨by rw [← he0]; exact e.monotone ht.1, e.monotone ht.2⟩, hmaps_symm,
    fun t ht ↦ by simpa [gExt, projIcc_of_mem hT ht] using (he_deriv t).hasDerivWithinAt,
    fun s hs ↦ by
      simpa [gExt, projIcc_of_mem hT (hmaps_symm hs)] using (he_symm_deriv s).hasDerivWithinAt,
    fun t ht f ↦ ?_⟩
  have hc1 : ∫ u in (0 : ℝ)..t, f (e u) * g u = ∫ u in (0 : ℝ)..t, (f ∘ e) u * gExt u :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_le ht.1] at hu; simp [gExt, projIcc_of_mem hT ⟨hu.1, hu.2.trans ht.2⟩]
  rw [hc1, intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg he_cont.continuousOn
    (fun u _ ↦ he_deriv u) (fun u _ ↦ (hc.trans_le (hgExt_ge u)).le), he0]

/-- The **radial rate** `λ_F(ω) = ⟪F ω, ω⟫` of a vector field `F` on a real inner product
space. -/
def radialRate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → E) (ω : E) : ℝ := ⟪F ω, ω⟫

/-- Defining equality for `radialRate`. -/
theorem radialRate_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → E) (ω : E) : radialRate F ω = ⟪F ω, ω⟫ := rfl

/-- Evaluation of `radialRate`. -/
@[simp, grind =] theorem radialRate_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (F : E → E) (ω : E) : radialRate F ω = ⟪F ω, ω⟫ := rfl

/-- For an odd-degree homogeneous field `F`, `radialRate F` is even: `λ_F(-ω) = λ_F(ω)`. -/
theorem radialRate_neg_of_odd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : ℕ} {F : E → E} (hF : IsHomogeneousField D F) (hD : Odd D) (ω : E) :
    radialRate F (-ω) = radialRate F ω := by simp [radialRate_apply, hF.neg_apply_of_odd hD ω]

/-- The **tangential field** `F^⊤(ω) = F(ω) - λ_F(ω) • ω` on a real inner product space. -/
def tangentialField {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → E) (ω : E) : E := F ω - radialRate F ω • ω

/-- Defining equality for `tangentialField`. -/
theorem tangentialField_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → E) (ω : E) : tangentialField F ω = F ω - radialRate F ω • ω := rfl

/-- Evaluation of `tangentialField`. -/
@[simp, grind =] theorem tangentialField_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (F : E → E) (ω : E) :
    tangentialField F ω = F ω - radialRate F ω • ω := rfl

/-- Inner product of `tangentialField F ω` with `ω` vanishes on the unit sphere. -/
theorem inner_tangentialField_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → E) (ω : E) :
    ⟪tangentialField F ω, ω⟫ = radialRate F ω * (1 - ‖ω‖ ^ 2) := by
  rw [tangentialField_apply, inner_sub_left, inner_smul_left, conj_trivial,
    real_inner_self_eq_norm_sq, radialRate_apply]; ring

/-- For an odd-degree homogeneous field `F`, `tangentialField F` is odd. -/
theorem tangentialField_neg_of_odd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : ℕ} {F : E → E} (hF : IsHomogeneousField D F) (hD : Odd D) (ω : E) :
    tangentialField F (-ω) = -tangentialField F ω := by
  simp only [tangentialField_apply, hF.neg_apply_of_odd hD ω, radialRate_neg_of_odd hF hD ω,
    smul_neg]; abel

/-- If `F` is locally Lipschitz on a real inner product space, so is `tangentialField F`. -/
theorem locallyLipschitz_tangentialField {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F : E → E} (hF_lip : LocallyLipschitz F) :
    LocallyLipschitz (tangentialField F) := by
  intro z
  obtain ⟨K, U, hU, hK⟩ := hF_lip z
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp hU
  have hK_ball : LipschitzOnWith K F (ball z r) := hK.mono hr_sub
  set B : ℝ := ‖z‖ + r; set M : ℝ := ‖F z‖ + (K : ℝ) * r
  have hB : 0 ≤ B := add_nonneg (norm_nonneg z) hr.le
  have hM : 0 ≤ M := add_nonneg (norm_nonneg (F z)) (mul_nonneg K.coe_nonneg hr.le)
  set L_rad : ℝ := (K : ℝ) * B + M
  have hL_rad : 0 ≤ L_rad := add_nonneg (mul_nonneg K.coe_nonneg hB) hM
  set L : ℝ≥0 := ⟨(K : ℝ) + L_rad * B + M * B, by positivity⟩
  refine ⟨L, ball z r, ball_mem_nhds z hr, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hF_bd : ∀ u ∈ ball z r, ‖F u‖ ≤ M := fun u hu ↦ by
    have hd : ‖F u - F z‖ ≤ (K : ℝ) * ‖u - z‖ := by
      simpa only [dist_eq_norm] using hK_ball.dist_le_mul u hu z (mem_ball_self hr)
    have huz : ‖u - z‖ ≤ r := (mem_ball_iff_norm.mp hu).le
    calc ‖F u‖ ≤ ‖F u - F z‖ + ‖F z‖ := norm_le_norm_sub_add _ _
      _ ≤ (K : ℝ) * ‖u - z‖ + ‖F z‖ := by linarith
      _ ≤ M := by dsimp [M]; nlinarith [K.coe_nonneg]
  have hu_bd : ∀ u ∈ ball z r, ‖u‖ ≤ B := fun u hu ↦
    (norm_le_norm_sub_add u z).trans (by linarith [(mem_ball_iff_norm.mp hu).le])
  have hFxy : ‖F x - F y‖ ≤ (K : ℝ) * ‖x - y‖ := by
    simpa only [dist_eq_norm] using hK_ball.dist_le_mul x hx y hy
  have hrad_diff : |radialRate F x - radialRate F y| ≤ L_rad * ‖x - y‖ := by
    rw [show radialRate F x - radialRate F y = ⟪F x - F y, x⟫ + ⟪F y, x - y⟫ by
      simp only [radialRate_apply, inner_sub_left, inner_sub_right]; ring]
    calc |⟪F x - F y, x⟫ + ⟪F y, x - y⟫|
      _ ≤ ‖F x - F y‖ * ‖x‖ + ‖F y‖ * ‖x - y‖ := (abs_add_le _ _).trans
          (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))
      _ ≤ ((K : ℝ) * ‖x - y‖) * B + M * ‖x - y‖ := by have := hu_bd x hx; have := hF_bd y hy; gcongr
      _ = L_rad * ‖x - y‖ := by dsimp [L_rad]; ring
  have hsmul_diff : ‖radialRate F x • x - radialRate F y • y‖ ≤
      (L_rad * B + M * B) * ‖x - y‖ := by
    have hry : |radialRate F y| ≤ M * B :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul (hF_bd y hy) (hu_bd y hy) (norm_nonneg _) hM)
    rw [show radialRate F x • x - radialRate F y • y =
        (radialRate F x - radialRate F y) • x + radialRate F y • (x - y) by
      rw [sub_smul, smul_sub]; abel]
    calc ‖(radialRate F x - radialRate F y) • x + radialRate F y • (x - y)‖
      _ ≤ |radialRate F x - radialRate F y| * ‖x‖ + |radialRate F y| * ‖x - y‖ := by
          simpa [norm_smul, Real.norm_eq_abs] using norm_add_le
            ((radialRate F x - radialRate F y) • x) (radialRate F y • (x - y))
      _ ≤ (L_rad * ‖x - y‖) * B + (M * B) * ‖x - y‖ := by have := hu_bd x hx; gcongr
      _ = (L_rad * B + M * B) * ‖x - y‖ := by ring
  rw [dist_eq_norm, dist_eq_norm, show tangentialField F x - tangentialField F y =
    (F x - F y) - (radialRate F x • x - radialRate F y • y) by simp [tangentialField_apply]; abel]
  calc ‖(F x - F y) - (radialRate F x • x - radialRate F y • y)‖
    _ ≤ ‖F x - F y‖ + ‖radialRate F x • x - radialRate F y • y‖ := norm_sub_le _ _
    _ ≤ (K : ℝ) * ‖x - y‖ + (L_rad * B + M * B) * ‖x - y‖ := add_le_add hFxy hsmul_diff
    _ = (L : ℝ) * ‖x - y‖ := by change _ = ((K : ℝ) + L_rad * B + M * B) * ‖x - y‖; ring

/-- Any local forward solution of `tangentialField F` starting on the unit sphere remains on the
unit sphere throughout its domain. -/
theorem norm_eq_one_of_isLocalForwardODESol_tangentialField {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F : E → E} (hF_cont : Continuous F) {ω₀ : E} (hω₀ : ‖ω₀‖ = 1)
    {S : ℝ} {Φ : ℝ → E} (hΦ : ODE.IsLocalForwardODESol (tangentialField F) univ ω₀ S Φ) :
    ∀ s ∈ Icc 0 S, ‖Φ s‖ = 1 := by
  let W : ℝ → ℝ := fun s ↦ (‖Φ s‖ ^ 2 - 1) ^ 2
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun s ↦ 4 * |radialRate F (Φ s)|)
    (continuousOn_const.mul ((hF_cont.comp_continuousOn hΦ.continuousOn).inner hΦ.continuousOn).abs)
  have hWd : ∀ s ∈ Ico 0 S, HasDerivWithinAt W (-4 * radialRate F (Φ s) * W s) (Ici s) s :=
    fun s hs ↦ by
      have hnsq : HasDerivWithinAt (fun u ↦ ‖Φ u‖ ^ 2)
          (2 * ⟪Φ s, tangentialField F (Φ s)⟫) (Ici s) s := by
        simpa only [real_inner_self_eq_norm_sq, real_inner_comm (tangentialField F (Φ s)) (Φ s),
          two_mul] using HasDerivWithinAt.inner ℝ (hΦ.hasDerivWithinAt_Ici hs)
            (hΦ.hasDerivWithinAt_Ici hs)
      refine ((hnsq.sub_const 1).pow 2).congr_deriv ?_
      rw [real_inner_comm, inner_tangentialField_self]; dsimp [W]; ring
  intro s hs
  have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := W)
    (V' := fun u ↦ -4 * radialRate F (Φ u) * W u) (lam := -M)
    ((((hΦ.continuousOn.norm).pow 2).sub continuousOn_const).pow 2) hWd
    (fun u hu ↦ by
      have hWnn : 0 ≤ W u := sq_nonneg _
      have hMb : 4 * |radialRate F (Φ u)| ≤ M := by
        have := hM u (Ico_subset_Icc_self hu)
        rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this
      nlinarith [neg_abs_le (radialRate F (Φ u))]) hs
  have hW0 : W 0 = 0 := by simp [W, hΦ.apply_zero, hω₀]
  have hW_eq : W s = 0 := le_antisymm (by simpa [hW0] using hgron) (sq_nonneg _)
  have hsq : ‖Φ s‖ ^ 2 = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hW_eq)
  nlinarith [norm_nonneg (Φ s)]

/-- On a proper real inner product space, every point `ω₀` on the unit sphere admits a unique
global forward solution of `tangentialField F` for locally Lipschitz `F`, and this solution stays
on the unit sphere for all `s ≥ 0`. -/
theorem existsUnique_globalForwardODESol_tangentialField {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] {F : E → E} (hF_lip : LocallyLipschitz F)
    {ω₀ : E} (hω₀ : ‖ω₀‖ = 1) :
    ∃ Φ : ℝ → E, ODE.IsGlobalForwardODESol (tangentialField F) univ ω₀ Φ ∧
      (∀ s ≥ 0, ‖Φ s‖ = 1) ∧
      ∀ Ψ : ℝ → E, ODE.IsGlobalForwardODESol (tangentialField F) univ ω₀ Ψ → EqOn Ψ Φ (Ici 0) := by
  have htrap : ∀ S ≥ 0, ∀ Φ : ℝ → E, ODE.IsLocalForwardODESol (tangentialField F) univ ω₀ S Φ →
      ∀ s ∈ Icc 0 S, Φ s ∈ sphere (0 : E) 1 := fun S _ Φ hΦ s hs ↦ by
    rw [mem_sphere_zero_iff_norm]
    exact norm_eq_one_of_isLocalForwardODESol_tangentialField hF_lip.continuous hω₀ hΦ s hs
  obtain ⟨Φ, hΦ, hΦ_sph, huniq⟩ := ODE.existsUnique_globalForwardODESol_of_compact_trap
    isOpen_univ (locallyLipschitz_tangentialField hF_lip).locallyLipschitzOn
    (isCompact_sphere (0 : E) 1) (subset_univ _) (mem_sphere_zero_iff_norm.mpr hω₀) htrap
  exact ⟨Φ, hΦ, fun s hs ↦ mem_sphere_zero_iff_norm.mp (hΦ_sph s hs), huniq⟩

/-- The **polar maximal radial gain** `M_F ∈ [0, ∞]` of `F` over unit-sphere trajectories of
`tangentialField F`. -/
noncomputable def polarMaxGain {N : ℕ}
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) : ℝ≥0∞ :=
  sSup { r : ℝ≥0∞ |
    ∃ (ω₀ : EuclideanSpace ℝ (Fin N)), ‖ω₀‖ = 1 ∧
      ∃ (s : ℝ) (Φ : ℝ → EuclideanSpace ℝ (Fin N)),
        ODE.IsLocalForwardODESol (tangentialField F) univ ω₀ s Φ ∧
        ENNReal.ofReal (∫ s' in (0 : ℝ)..s, radialRate F (Φ s')) = r }

/-- Defining equality for `polarMaxGain`. -/
theorem polarMaxGain_def {N : ℕ} (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :
    polarMaxGain F =
      sSup { r : ℝ≥0∞ |
        ∃ (ω₀ : EuclideanSpace ℝ (Fin N)), ‖ω₀‖ = 1 ∧
          ∃ (s : ℝ) (Φ : ℝ → EuclideanSpace ℝ (Fin N)),
            ODE.IsLocalForwardODESol (tangentialField F) univ ω₀ s Φ ∧
            ENNReal.ofReal (∫ s' in (0 : ℝ)..s, radialRate F (Φ s')) = r } := rfl

/-- Finiteness of `polarMaxGain F` is equivalent to a uniform upper bound on
`∫ s' in 0..s, radialRate F (Φ s')` over all unit-sphere segments of `tangentialField F`. -/
theorem polarMaxGain_lt_top_iff {N : ℕ}
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :
    polarMaxGain F < ⊤ ↔
      ∃ M : ℝ, 0 ≤ M ∧ ∀ (ω₀ : EuclideanSpace ℝ (Fin N)), ‖ω₀‖ = 1 →
        ∀ (s : ℝ) (Φ : ℝ → EuclideanSpace ℝ (Fin N)),
          ODE.IsLocalForwardODESol (tangentialField F) univ ω₀ s Φ →
          ∫ s' in (0 : ℝ)..s, radialRate F (Φ s') ≤ M := by
  constructor
  · intro hlt
    refine ⟨(polarMaxGain F).toReal, ENNReal.toReal_nonneg, fun ω₀ hω₀ s Φ hΦ ↦ ?_⟩
    by_cases hI : ∫ s' in (0 : ℝ)..s, radialRate F (Φ s') ≤ 0
    · exact hI.trans ENNReal.toReal_nonneg
    · have hmem : ENNReal.ofReal (∫ s' in (0 : ℝ)..s, radialRate F (Φ s')) ≤ polarMaxGain F :=
        le_sSup ⟨ω₀, hω₀, s, Φ, hΦ, rfl⟩
      rw [← ENNReal.ofReal_toReal hlt.ne] at hmem
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hmem
  · rintro ⟨M, _, hM⟩
    refine (sSup_le ?_).trans_lt (ENNReal.ofReal_lt_top (r := M))
    rintro r ⟨ω₀, hω₀, s, Φ, hΦ, rfl⟩
    exact ENNReal.ofReal_le_ofReal (hM ω₀ hω₀ s Φ hΦ)

/-- For locally Lipschitz `F`, `polarMaxGain F` equals the supremum over global unit-sphere
trajectories of `tangentialField F` on `[0, ∞)`. -/
theorem polarMaxGain_eq_sSup_global {N : ℕ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (hF_lip : LocallyLipschitz F) :
    polarMaxGain F =
      sSup { r : ℝ≥0∞ |
        ∃ (ω₀ : EuclideanSpace ℝ (Fin N)), ‖ω₀‖ = 1 ∧
          ∃ (s : ℝ) (Φ : ℝ → EuclideanSpace ℝ (Fin N)),
            0 ≤ s ∧ ODE.IsGlobalForwardODESol (tangentialField F) univ ω₀ Φ ∧
            ENNReal.ofReal (∫ s' in (0 : ℝ)..s, radialRate F (Φ s')) = r } := by
  have htang_lip := locallyLipschitz_tangentialField hF_lip
  apply le_antisymm
  · refine sSup_le ?_; rintro r ⟨ω₀, hω₀, s, Φ_loc, hΦ_loc, rfl⟩
    obtain ⟨Φ, hΦ, _, _⟩ := existsUnique_globalForwardODESol_tangentialField hF_lip hω₀
    have heq := ODE.eqOn_Icc_of_locallyLipschitzOn htang_lip.locallyLipschitzOn hΦ_loc
      (hΦ.restrict_Icc hΦ_loc.nonneg)
    rw [intervalIntegral.integral_congr (g := fun u ↦ radialRate F (Φ u)) fun u hu ↦ by
      rw [uIcc_of_le hΦ_loc.nonneg] at hu; rw [heq hu]]
    exact le_sSup ⟨ω₀, hω₀, s, Φ, hΦ_loc.nonneg, hΦ, rfl⟩
  · refine sSup_le ?_; rintro r ⟨ω₀, hω₀, s, Φ, hs, hΦ, rfl⟩
    exact le_sSup ⟨ω₀, hω₀, s, Φ, hΦ.restrict_Icc hs, rfl⟩

/-- **Polar decomposition of a nonzero trajectory**:
for a locally Lipschitz homogeneous vector field `F` of degree `D ≥ 1`, any local forward
solution `Y` starting at `y₀ ≠ 0` stays nonzero on `[0, T]` and admits a time-reparametrized
unit-sphere trajectory `Φ` of `tangentialField F` on `[0, s T]` such that
`s t = ∫ u in 0..t, ‖Y u‖ ^ (D - 1)`, `Φ (s t) = ‖Y t‖⁻¹ • Y t`, and
`‖Y t‖ = ‖y₀‖ * Real.exp (∫ u in 0..s t, radialRate F (Φ u))` for all `t ∈ [0, T]`. -/
theorem polar_decomposition_of_trajectory {N : ℕ} {D : ℕ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hF_lip : LocallyLipschitz F) (hF : IsHomogeneousField D F) (hD : 1 ≤ D)
    {y₀ : EuclideanSpace ℝ (Fin N)} (hy₀ : y₀ ≠ 0) {T : ℝ}
    {Y : ℝ → EuclideanSpace ℝ (Fin N)} (hY : ODE.IsLocalForwardODESol F univ y₀ T Y) :
    (∀ t ∈ Icc 0 T, Y t ≠ 0) ∧
    ∃ (Φ : ℝ → EuclideanSpace ℝ (Fin N)),
      ODE.IsLocalForwardODESol (tangentialField F) univ (‖y₀‖⁻¹ • y₀)
        (∫ u in (0 : ℝ)..T, ‖Y u‖ ^ (D - 1)) Φ ∧
      (∀ t ∈ Icc 0 T, Φ (∫ u in (0 : ℝ)..t, ‖Y u‖ ^ (D - 1)) = ‖Y t‖⁻¹ • Y t) ∧
      ∀ t ∈ Icc 0 T,
        ‖Y t‖ = ‖y₀‖ * Real.exp (∫ u in (0 : ℝ)..(∫ v in (0 : ℝ)..t, ‖Y v‖ ^ (D - 1)),
          radialRate F (Φ u)) := by
  have hF0 : F 0 = 0 := hF.apply_zero hD
  have hY_ne : ∀ t ∈ Icc 0 T, Y t ≠ 0 := fun t ht hYt0 ↦ by
    have hmaps : MapsTo (fun u : ℝ ↦ t - u) (Icc 0 t) (Icc 0 T) := fun u hu ↦
      ⟨by linarith [hu.2], by linarith [hu.1, ht.2]⟩
    have hZ : ODE.IsLocalForwardODESol (-F) univ 0 t (fun u ↦ Y (t - u)) :=
      ⟨ht.1, by simp [hYt0], fun _ _ ↦ mem_univ _, fun u hu ↦ by
        simpa only [Function.comp_def, neg_one_smul, Pi.neg_apply] using
          (hY.hasDerivWithinAt (hmaps hu)).scomp u
            ((hasDerivAt_id' u).const_sub t).hasDerivWithinAt hmaps⟩
    have hzero : ODE.IsLocalForwardODESol (-F) univ 0 t
        (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin N))) :=
      ⟨ht.1, rfl, fun _ _ ↦ mem_univ _, fun _ _ ↦ by
        simp only [Pi.neg_apply, hF0, neg_zero]
        exact (hasDerivAt_const _ (0 : EuclideanSpace ℝ (Fin N))).hasDerivWithinAt⟩
    have hneg_lip : LocallyLipschitz (-F) := fun z ↦ by
      obtain ⟨K, U, hU, hK⟩ := hF_lip z
      exact ⟨K, U, hU, fun x hx y hy ↦ by simpa only [Pi.neg_apply, edist_neg_neg] using hK hx hy⟩
    exact hy₀ (hY.apply_zero.symm.trans (by simpa using
      (ODE.eqOn_Icc_of_locallyLipschitzOn hneg_lip.locallyLipschitzOn hZ hzero) ⟨ht.1, le_rfl⟩))
  let r : ℝ → ℝ := fun t ↦ ‖Y t‖; let ω : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ (r t)⁻¹ • Y t
  have hr_pos : ∀ t ∈ Icc 0 T, 0 < r t := fun t ht ↦ norm_pos_iff.mpr (hY_ne t ht)
  have hYt_eq : ∀ t ∈ Icc 0 T, Y t = r t • ω t := fun t ht ↦ by
    dsimp [ω, r]; rw [smul_smul, mul_inv_cancel₀ (hr_pos t ht).ne', one_smul]
  have hr_deriv : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt r (r t ^ D * radialRate F (ω t)) (Icc 0 T) t := fun t ht ↦ by
    refine ((TauCeti.hasFDerivAt_norm_of_ne (hY_ne t ht)).comp_hasDerivWithinAt t
      (hY.hasDerivWithinAt ht)).congr_deriv ?_
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    have hFY : F (Y t) = r t ^ D • F (ω t) := by nth_rw 1 [hYt_eq t ht]; exact hF (r t) (ω t)
    have hnorm_rw : ‖Y t‖ = r t := rfl
    rw [hnorm_rw, hFY, hYt_eq t ht, inner_smul_left, inner_smul_right, conj_trivial,
      show ⟪ω t, F (ω t)⟫ = ⟪F (ω t), ω t⟫ from real_inner_comm _ _, radialRate_apply]
    field_simp [(hr_pos t ht).ne']
  have hω_deriv : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt ω (r t ^ (D - 1) • tangentialField F (ω t)) (Icc 0 T) t := fun t ht ↦ by
    have hinv : HasDerivWithinAt (fun u ↦ (r u)⁻¹)
        (-(r t ^ D * radialRate F (ω t)) / r t ^ 2) (Icc 0 T) t :=
      (hr_deriv t ht).inv (hr_pos t ht).ne'
    refine (hinv.smul (hY.hasDerivWithinAt ht)).congr_deriv ?_
    have hFY : F (Y t) = r t ^ D • F (ω t) := by nth_rw 1 [hYt_eq t ht]; exact hF (r t) (ω t)
    rw [hFY, tangentialField_apply, smul_sub]
    have hrne : r t ≠ 0 := (hr_pos t ht).ne'
    have hpow : r t ^ D = r t * r t ^ (D - 1) := by rw [← pow_succ', Nat.sub_add_cancel hD]
    rw [show (r t)⁻¹ • (r t ^ D • F (ω t)) = r t ^ (D - 1) • F (ω t) by
      rw [smul_smul, hpow]; congr 1; field_simp [hrne]]
    rw [show (-(r t ^ D * radialRate F (ω t)) / r t ^ 2) • Y t =
        -(r t ^ (D - 1) * radialRate F (ω t)) • ω t by
      rw [hYt_eq t ht, smul_smul, hpow]; congr 1; field_simp [hrne]]
    rw [show r t ^ (D - 1) • (radialRate F (ω t) • ω t) =
      (r t ^ (D - 1) * radialRate F (ω t)) • ω t by rw [smul_smul], neg_smul, add_comm]; abel
  obtain ⟨e, he0, hS_nn, he_cont, _, he_Icc, _, hmaps_symm, _, he_symm_deriv, hcov⟩ :=
    exists_timeReparam_Icc (g := fun t ↦ ‖Y t‖ ^ (D - 1)) hY.nonneg
      (hY.continuousOn.norm.pow (D - 1)) fun t ht ↦ pow_pos (hr_pos t ht) (D - 1)
  set S : ℝ := e T
  have hS_eq : S = ∫ u in (0 : ℝ)..T, ‖Y u‖ ^ (D - 1) := he_Icc T ⟨hY.nonneg, le_rfl⟩
  let Φ : ℝ → EuclideanSpace ℝ (Fin N) := fun s ↦ ω (e.symm s)
  have hΦ_sol : ODE.IsLocalForwardODESol (tangentialField F) univ (‖y₀‖⁻¹ • y₀) S Φ := by
    refine ⟨hS_nn, ?_, fun _ _ ↦ mem_univ _, fun s hs ↦ ?_⟩
    · have hsym0 : e.symm 0 = 0 := by nth_rw 1 [← he0]; exact e.symm_apply_apply 0
      simp [Φ, hsym0, ω, r, hY.apply_zero]
    · have hts : e.symm s ∈ Icc 0 T := hmaps_symm hs
      refine ((hω_deriv (e.symm s) hts).scomp s (he_symm_deriv s hs) hmaps_symm).congr_deriv ?_
      rw [smul_smul, inv_mul_cancel₀ (pow_pos (hr_pos (e.symm s) hts) _).ne', one_smul]
  refine ⟨hY_ne, Φ, by simpa only [← hS_eq] using hΦ_sol,
    fun t ht ↦ by rw [← he_Icc t ht]; simp [Φ, ω, r], fun t ht ↦ ?_⟩
  let L : ℝ → ℝ := fun u ↦ Real.log (r u)
  have hL_deriv : ∀ u ∈ Ioo 0 T,
      HasDerivAt L (radialRate F (Φ (e u)) * r u ^ (D - 1)) u := fun u hu ↦ by
    have hu_Icc := Ioo_subset_Icc_self hu; have hru : r u ≠ 0 := (hr_pos u hu_Icc).ne'
    refine (((hr_deriv u hu_Icc).hasDerivAt (Icc_mem_nhds hu.1 hu.2)).log hru).congr_deriv ?_
    have hpow : r u ^ D = r u * r u ^ (D - 1) := by rw [← pow_succ', Nat.sub_add_cancel hD]
    simp only [Φ, e.symm_apply_apply]; rw [hpow]; field_simp [hru]
  have hL_diff : ∫ u in (0 : ℝ)..t, radialRate F (Φ (e u)) * r u ^ (D - 1) = L t - L 0 := by
    have hΦe : ContinuousOn (fun u ↦ Φ (e u)) (Icc 0 t) :=
      hΦ_sol.continuousOn.comp he_cont.continuousOn fun u hu ↦
        ⟨by rw [← he0]; exact e.monotone hu.1, e.monotone (hu.2.trans ht.2)⟩
    have hint_cont : ContinuousOn (fun u ↦ radialRate F (Φ (e u)) * r u ^ (D - 1)) (Icc 0 t) :=
      ((hF_lip.continuous.comp_continuousOn hΦe).inner hΦe).mul
        ((hY.continuousOn.norm.mono (Icc_subset_Icc_right ht.2)).pow (D - 1))
    exact intervalIntegral.integral_eq_sub_of_hasDeriv_right
      ((Real.continuousOn_log.comp hY.continuousOn.norm fun u hu ↦ (hr_pos u hu).ne').mono
        (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2))
      (fun u hu ↦ by
        rw [min_eq_left ht.1, max_eq_right ht.1] at hu
        exact (hL_deriv u ⟨hu.1, hu.2.trans_le ht.2⟩).hasDerivWithinAt)
      (hint_cont.intervalIntegrable_of_Icc ht.1)
  have hexp : Real.exp (L t - L 0) = r t / r 0 := by
    rw [Real.exp_sub, Real.exp_log (hr_pos t ht), Real.exp_log (hr_pos 0 ⟨le_rfl, hY.nonneg⟩)]
  rw [← he_Icc t ht, ← hcov t ht (fun v ↦ radialRate F (Φ v)), hL_diff, hexp]
  rw [show r 0 = ‖y₀‖ by simp [r, hY.apply_zero], mul_div_cancel₀ _ (norm_pos_iff.mpr hy₀).ne']

/-- **Converse polar lift**: any local forward solution `Φ` of `tangentialField F` starting at a
unit vector `ω₀` (`‖ω₀‖ = 1`) on `[0, S]` lifts to a local forward solution `Y` of `F` on some
`[0, T]` (`T ≥ 0`) starting at `ω₀` with final norm
`‖Y T‖ = Real.exp (∫ s in 0..S, radialRate F (Φ s))`. -/
theorem trajectory_of_polar_lift {N : ℕ} {D : ℕ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hF_cont : Continuous F) (hF : IsHomogeneousField D F) (hD : 1 ≤ D)
    {ω₀ : EuclideanSpace ℝ (Fin N)} (hω₀ : ‖ω₀‖ = 1) {S : ℝ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hΦ : ODE.IsLocalForwardODESol (tangentialField F) univ ω₀ S Φ) :
    ∃ (T : ℝ) (Y : ℝ → EuclideanSpace ℝ (Fin N)),
      ODE.IsLocalForwardODESol F univ ω₀ T Y ∧
      ‖Y T‖ = Real.exp (∫ s in (0 : ℝ)..S, radialRate F (Φ s)) := by
  have hΦ_norm := norm_eq_one_of_isLocalForwardODESol_tangentialField hF_cont hω₀ hΦ
  let ΦExt : ℝ → EuclideanSpace ℝ (Fin N) := fun u ↦ Φ (projIcc 0 S hΦ.nonneg u)
  have hΦExt_cont : Continuous ΦExt := continuousOn_univ.mp (hΦ.continuousOn.comp
    (continuous_subtype_val.comp continuous_projIcc).continuousOn
    fun u _ ↦ (projIcc 0 S hΦ.nonneg u).2)
  let L : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, radialRate F (ΦExt u)
  have hL_deriv : ∀ s : ℝ, HasDerivAt L (radialRate F (ΦExt s)) s := fun s ↦
    integral_hasDerivAt_right (((hF_cont.comp hΦExt_cont).inner hΦExt_cont).intervalIntegrable 0 s)
      (((hF_cont.comp hΦExt_cont).inner hΦExt_cont).stronglyMeasurableAtFilter volume (𝓝 s))
      ((hF_cont.comp hΦExt_cont).inner hΦExt_cont).continuousAt
  let r : ℝ → ℝ := fun s ↦ Real.exp (L s)
  have hr_pos : ∀ s : ℝ, 0 < r s := fun s ↦ Real.exp_pos (L s)
  have hr_cont : Continuous r :=
    Real.continuous_exp.comp (continuous_iff_continuousAt.mpr fun s ↦ (hL_deriv s).continuousAt)
  obtain ⟨e, he0, hT_nn, _, _, _, _, hmaps_symm, _, he_symm_deriv, _⟩ :=
    exists_timeReparam_Icc (g := fun s ↦ (r s ^ (D - 1))⁻¹) hΦ.nonneg
      ((hr_cont.continuousOn.pow (D - 1)).inv₀ fun s _ ↦ (pow_pos (hr_pos s) (D - 1)).ne')
      fun s _ ↦ inv_pos.mpr (pow_pos (hr_pos s) (D - 1))
  set T : ℝ := e S; let Y : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ r (e.symm t) • Φ (e.symm t)
  refine ⟨T, Y, ⟨hT_nn, ?_, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩, ?_⟩
  · have hsym0 : e.symm 0 = 0 := by nth_rw 1 [← he0]; exact e.symm_apply_apply 0
    simp [Y, hsym0, r, show L 0 = 0 by simp [L], hΦ.apply_zero]
  · have hst : e.symm t ∈ Icc 0 S := hmaps_symm ht
    have hs_inv : HasDerivWithinAt e.symm (r (e.symm t) ^ (D - 1)) (Icc 0 T) t := by
      simpa only [inv_inv] using he_symm_deriv t ht
    have hr_s : HasDerivWithinAt r (r (e.symm t) * radialRate F (Φ (e.symm t)))
        (Icc 0 S) (e.symm t) := by
      simpa [ΦExt, projIcc_of_mem hΦ.nonneg hst, mul_comm] using
        (hL_deriv (e.symm t)).exp.hasDerivWithinAt (s := Icc 0 S)
    have hr_comp : HasDerivWithinAt (fun u ↦ r (e.symm u))
        (r (e.symm t) ^ (D - 1) * (r (e.symm t) * radialRate F (Φ (e.symm t)))) (Icc 0 T) t := by
      simpa only [Function.comp_def, smul_eq_mul] using hr_s.scomp t hs_inv hmaps_symm
    have hΦ_comp : HasDerivWithinAt (fun u ↦ Φ (e.symm u))
        (r (e.symm t) ^ (D - 1) • tangentialField F (Φ (e.symm t))) (Icc 0 T) t := by
      simpa only [Function.comp_def] using (hΦ.hasDerivWithinAt hst).scomp t hs_inv hmaps_symm
    refine (hr_comp.smul hΦ_comp).congr_deriv ?_
    have hpow : r (e.symm t) ^ D = r (e.symm t) ^ (D - 1) * r (e.symm t) := by
      rw [← pow_succ, Nat.sub_add_cancel hD]
    dsimp only [Y]; rw [hF (r (e.symm t)) (Φ (e.symm t)), tangentialField_apply]
    simp only [smul_sub, smul_smul, hpow, mul_comm, mul_left_comm, mul_assoc]; abel
  · have hLS : L S = ∫ u in (0 : ℝ)..S, radialRate F (Φ u) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [uIcc_of_le hΦ.nonneg] at hu; simp [ΦExt, projIcc_of_mem hΦ.nonneg hu]
    have hsymT : e.symm T = S := e.symm_apply_apply S
    rw [show Y T = r S • Φ S by simp [Y, hsymT], norm_smul, Real.norm_eq_abs,
      hΦ_norm S ⟨hΦ.nonneg, le_rfl⟩, mul_one, abs_of_pos (hr_pos S)]; simp only [r, hLS]

/-- **Polar characterization of homogeneous Lyapunov stability**: a locally Lipschitz homogeneous
vector field `F` of degree `D ≥ 1` on `ℝ^N` is Lyapunov stable at the origin if and only if
`polarMaxGain F < ⊤`. -/
theorem isLyapunovStable_zero_iff_polarMaxGain_lt_top {N : ℕ} {D : ℕ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hF_lip : LocallyLipschitz F) (hF : IsHomogeneousField D F) (hD : 1 ≤ D) :
    ODE.IsLyapunovStable F 0 ↔ polarMaxGain F < ⊤ := by
  rw [isLyapunovStable_zero_iff_uniform_linear_bound hF_lip hF hD, polarMaxGain_lt_top_iff]
  constructor
  · rintro ⟨C, _, hbound⟩
    refine ⟨Real.log (max C 1), Real.log_nonneg (le_max_right C 1), fun ω₀ hω₀ S Φ hΦ ↦ ?_⟩
    obtain ⟨T, Y, hY, hYT⟩ := trajectory_of_polar_lift hF_lip.continuous hF hD hω₀ hΦ
    have hle : ‖Y T‖ ≤ C * ‖ω₀‖ := hbound ω₀ T Y hY T ⟨hY.nonneg, le_rfl⟩
    rw [hω₀, mul_one, hYT] at hle
    exact (Real.log_le_log (Real.exp_pos _) (hle.trans (le_max_left C 1))).trans_eq'
      (Real.log_exp _)
  · rintro ⟨M, _, hgain⟩
    refine ⟨Real.exp M, (Real.exp_pos M).le, fun y₀ T Y hY t ht ↦ ?_⟩
    by_cases hy₀ : y₀ = 0
    · subst hy₀; simp [eq_zero_of_isLocalForwardODESol_zero hF_lip (hF.apply_zero hD) hY ht]
    · obtain ⟨_, Φ, hΦ, _, hnorm⟩ := polar_decomposition_of_trajectory hF_lip hF hD hy₀ hY
      set s : ℝ := ∫ v in (0 : ℝ)..t, ‖Y v‖ ^ (D - 1)
      have hs_nn : 0 ≤ s :=
        intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ pow_nonneg (norm_nonneg _) _
      have hi1 : IntervalIntegrable (fun v ↦ ‖Y v‖ ^ (D - 1)) volume 0 t :=
        ((hY.continuousOn.norm.mono (Icc_subset_Icc_right ht.2)).pow (D - 1)
          ).intervalIntegrable_of_Icc ht.1
      have hi2 : IntervalIntegrable (fun v ↦ ‖Y v‖ ^ (D - 1)) volume t T :=
        ((hY.continuousOn.norm.mono (Icc_subset_Icc_left ht.1)).pow (D - 1)
          ).intervalIntegrable_of_Icc ht.2
      have hs_le : s ≤ ∫ v in (0 : ℝ)..T, ‖Y v‖ ^ (D - 1) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
        exact le_add_of_nonneg_right
          (intervalIntegral.integral_nonneg ht.2 fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
      have hω₀_norm : ‖‖y₀‖⁻¹ • y₀‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hy₀)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy₀)]
      have hint_le := hgain (‖y₀‖⁻¹ • y₀) hω₀_norm s Φ (hΦ.restrict_Icc hs_nn hs_le)
      rw [hnorm t ht, mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hint_le) (norm_nonneg y₀)

end PolarDecomposition

/-! ### 5. Polynomial Homogenization, Projective Lift, and Chart Correspondence -/

section ProjectiveLift

/-- Homogenization `H_k(p)` of a multivariate polynomial `p` in `d` variables to `d + 1`
variables of degree `k`, multiplying each monomial `m` by `X_{d}^{k - deg(m)}`. -/
noncomputable def homogMvPoly {d : ℕ} {R : Type*} [CommSemiring R]
    (k : ℕ) (p : MvPolynomial (Fin d) R) : MvPolynomial (Fin (d + 1)) R :=
  ∑ m ∈ p.support, MvPolynomial.C (p.coeff m) *
    (∏ i : Fin d, MvPolynomial.X i.castSucc ^ m i) * MvPolynomial.X (Fin.last d) ^ (k - m.degree)

/-- Defining equality for `homogMvPoly`. -/
theorem homogMvPoly_def {d : ℕ} {R : Type*} [CommSemiring R]
    (k : ℕ) (p : MvPolynomial (Fin d) R) :
    homogMvPoly k p = ∑ m ∈ p.support, MvPolynomial.C (p.coeff m) *
      (∏ i : Fin d, MvPolynomial.X i.castSucc ^ m i) *
      MvPolynomial.X (Fin.last d) ^ (k - m.degree) := rfl

/-- If `p.totalDegree ≤ k`, then `homogMvPoly k p` is homogeneous of degree `k`. -/
theorem isHomogeneous_homogMvPoly {d : ℕ} {R : Type*} [CommSemiring R]
    {k : ℕ} {p : MvPolynomial (Fin d) R} (hdeg : p.totalDegree ≤ k) :
    (homogMvPoly k p).IsHomogeneous k := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
  have hm_deg : m.degree ≤ k :=
    (by rw [Finsupp.degree_apply]; exact (MvPolynomial.le_totalDegree hm).trans hdeg)
  have hprod : (∏ i : Fin d, MvPolynomial.X (R := R) i.castSucc ^ m i).IsHomogeneous
      (∑ i : Fin d, m i) :=
    MvPolynomial.IsHomogeneous.prod Finset.univ _ _ fun i _ ↦
      MvPolynomial.isHomogeneous_X_pow (R := R) i.castSucc (m i)
  have hmul := (hprod.C_mul (p.coeff m)).mul
    (MvPolynomial.isHomogeneous_X_pow (R := R) (Fin.last d) (k - m.degree))
  rwa [← Finsupp.degree_eq_sum m, Nat.add_sub_cancel' hm_deg] at hmul

/-- Evaluation identity for `homogMvPoly k p` when the homogenizing variable is nonzero. -/
theorem aeval_homogMvPoly_of_ne_zero {d : ℕ} {R S : Type*} [CommSemiring R] [Field S] [Algebra R S]
    {k : ℕ} {p : MvPolynomial (Fin d) R} (hdeg : p.totalDegree ≤ k)
    {x : Fin (d + 1) → S} (hx : x (Fin.last d) ≠ 0) :
    MvPolynomial.aeval x (homogMvPoly k p) =
      x (Fin.last d) ^ k *
        MvPolynomial.aeval (fun i : Fin d ↦ x i.castSucc / x (Fin.last d)) p := by
  nth_rw 2 [p.as_sum]; simp only [homogMvPoly, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_deg : m.degree ≤ k :=
    (by rw [Finsupp.degree_apply]; exact (MvPolynomial.le_totalDegree hm).trans hdeg)
  simp only [map_mul, map_prod, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    MvPolynomial.aeval_monomial]
  rw [Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
    ← Finsupp.degree_eq_sum m]
  rw [show x (Fin.last d) ^ k = x (Fin.last d) ^ m.degree * x (Fin.last d) ^ (k - m.degree) by
    rw [← pow_add, Nat.add_sub_cancel' hm_deg]]
  field_simp [pow_ne_zero m.degree hx]

/-- If `p.totalDegree < k`, then `homogMvPoly k p` vanishes when `x (Fin.last d) = 0`. -/
theorem aeval_homogMvPoly_of_last_eq_zero {d : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] {k : ℕ} {p : MvPolynomial (Fin d) R} (hdeg : p.totalDegree < k)
    {x : Fin (d + 1) → S} (hx : x (Fin.last d) = 0) :
    MvPolynomial.aeval x (homogMvPoly k p) = 0 := by
  simp only [homogMvPoly, map_sum]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hm_deg : m.degree < k :=
    (by rw [Finsupp.degree_apply]; exact (MvPolynomial.le_totalDegree hm).trans_lt hdeg)
  simp [hx, zero_pow (Nat.sub_ne_zero_of_lt hm_deg)]

private lemma isHomogeneous_aeval_smul {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] {n : ℕ} {p : MvPolynomial σ R} (hp : p.IsHomogeneous n)
    (c : S) (v : σ → S) :
    MvPolynomial.aeval (fun i ↦ c * v i) p = c ^ n * MvPolynomial.aeval v p := by
  induction hp using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ ih1 ih2 => simp only [map_add, ih1, ih2]; ring
  | monomial m r hm =>
    simp only [MvPolynomial.aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
    rw [show ∑ i ∈ m.support, m i = n by simpa [Finsupp.weight_apply, Finsupp.sum] using hm]; ring

/-- The polynomial projective lift `F_ℓ(P, b)` in `ℚ[y₁, ..., y_d, z]` of degree `ℓ + 2`. -/
noncomputable def liftPoly {d : ℕ} (ℓ : ℕ) (P : Fin d → MvPolynomial (Fin d) ℚ)
    (b : MvPolynomial (Fin d) ℚ) (i : Fin (d + 1)) : MvPolynomial (Fin (d + 1)) ℚ :=
  (∑ j : Fin (d + 1), MvPolynomial.X j ^ 2) * (Fin.lastCases 0 (fun j ↦ homogMvPoly ℓ (P j)) i) -
    (∑ j : Fin d, MvPolynomial.X j.castSucc * homogMvPoly ℓ (P j)) * MvPolynomial.X i +
    (∑ j : Fin (d + 1), MvPolynomial.X j ^ 2) * homogMvPoly (ℓ - 1) b * MvPolynomial.X i

/-- Defining equality for `liftPoly`. -/
theorem liftPoly_def {d : ℕ} (ℓ : ℕ) (P : Fin d → MvPolynomial (Fin d) ℚ)
    (b : MvPolynomial (Fin d) ℚ) (i : Fin (d + 1)) :
    liftPoly ℓ P b i = (∑ j : Fin (d + 1), MvPolynomial.X j ^ 2) *
        (Fin.lastCases 0 (fun j ↦ homogMvPoly ℓ (P j)) i) -
      (∑ j : Fin d, MvPolynomial.X j.castSucc * homogMvPoly ℓ (P j)) * MvPolynomial.X i +
      (∑ j : Fin (d + 1), MvPolynomial.X j ^ 2) * homogMvPoly (ℓ - 1) b * MvPolynomial.X i := rfl

/-- When `1 ≤ ℓ`, `(P j).totalDegree ≤ ℓ`, and `b.totalDegree ≤ ℓ - 1`, every component
`liftPoly ℓ P b i` is homogeneous of degree `ℓ + 2`. -/
theorem isHomogeneous_liftPoly {d : ℕ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {P : Fin d → MvPolynomial (Fin d) ℚ} {b : MvPolynomial (Fin d) ℚ}
    (hP : ∀ j, (P j).totalDegree ≤ ℓ) (hb : b.totalDegree ≤ ℓ - 1) (i : Fin (d + 1)) :
    (liftPoly ℓ P b i).IsHomogeneous (ℓ + 2) := by
  have hnsq : (∑ j : Fin (d + 1), MvPolynomial.X (R := ℚ) j ^ 2).IsHomogeneous 2 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ MvPolynomial.isHomogeneous_X_pow (R := ℚ) j 2
  have hAi : MvPolynomial.IsHomogeneous
      (Fin.lastCases (0 : MvPolynomial (Fin (d + 1)) ℚ) (fun j ↦ homogMvPoly ℓ (P j)) i) ℓ := by
    induction i using Fin.lastCases with
    | last => simpa using MvPolynomial.isHomogeneous_zero (Fin (d + 1)) ℚ ℓ
    | cast j => simpa using isHomogeneous_homogMvPoly (hP j)
  have hdot : (∑ j : Fin d, MvPolynomial.X (R := ℚ) j.castSucc *
      homogMvPoly ℓ (P j)).IsHomogeneous (1 + ℓ) :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦
      (MvPolynomial.isHomogeneous_X (R := ℚ) j.castSucc).mul (isHomogeneous_homogMvPoly (hP j))
  have ht1 := hnsq.mul hAi; rw [add_comm 2 ℓ] at ht1
  have ht2 := hdot.mul (MvPolynomial.isHomogeneous_X (R := ℚ) i)
  rw [show 1 + ℓ + 1 = ℓ + 2 by omega] at ht2
  have ht3 := (hnsq.mul (isHomogeneous_homogMvPoly hb)).mul
    (MvPolynomial.isHomogeneous_X (R := ℚ) i)
  rw [show 2 + (ℓ - 1) + 1 = ℓ + 2 by omega] at ht3
  exact (ht1.sub ht2).add ht3

/-- Real-valued polynomial function on `ℝ^d` induced by `b ∈ ℚ[x]`. -/
noncomputable def polyEval {d : ℕ} (b : MvPolynomial (Fin d) ℚ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := MvPolynomial.aeval (WithLp.ofLp x) b
lemma polyEval_def {d : ℕ} (b : MvPolynomial (Fin d) ℚ) (x : EuclideanSpace ℝ (Fin d)) :
    polyEval b x = MvPolynomial.aeval (WithLp.ofLp x) b := rfl
/-- Polynomial vector field on `ℝ^d` induced by `P ∈ ℚ[x]^d`. -/
noncomputable def polyField {d : ℕ} (P : Fin d → MvPolynomial (Fin d) ℚ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ MvPolynomial.aeval (WithLp.ofLp x) (P i)
lemma polyField_def {d : ℕ} (P : Fin d → MvPolynomial (Fin d) ℚ)
    (x : EuclideanSpace ℝ (Fin d)) :
    polyField P x = WithLp.toLp 2 fun i ↦ MvPolynomial.aeval (WithLp.ofLp x) (P i) := rfl
/-- Auxiliary homogenized drift field `A(Y) = (H_ℓ(P_1)(Y), ..., H_ℓ(P_d)(Y), 0)` in `ℝ^{d+1}`. -/
noncomputable def liftAField {d : ℕ} (ℓ : ℕ) (P : Fin d → MvPolynomial (Fin d) ℚ)
    (Y : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.lastCases 0 fun j ↦ MvPolynomial.aeval (WithLp.ofLp Y) (homogMvPoly ℓ (P j)))
lemma liftAField_def {d : ℕ} (ℓ : ℕ) (P : Fin d → MvPolynomial (Fin d) ℚ)
    (Y : EuclideanSpace ℝ (Fin (d + 1))) : liftAField ℓ P Y =
      WithLp.toLp 2 (Fin.lastCases 0 fun j ↦
        MvPolynomial.aeval (WithLp.ofLp Y) (homogMvPoly ℓ (P j))) := rfl
/-- Auxiliary homogenized output scalar `β(Y) = H_{ℓ - 1}(b)(Y)` on `ℝ^{d+1}`. -/
noncomputable def liftBetaField {d : ℕ} (ℓ : ℕ) (b : MvPolynomial (Fin d) ℚ)
    (Y : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  MvPolynomial.aeval (WithLp.ofLp Y) (homogMvPoly (ℓ - 1) b)
lemma liftBetaField_def {d : ℕ} (ℓ : ℕ) (b : MvPolynomial (Fin d) ℚ)
    (Y : EuclideanSpace ℝ (Fin (d + 1))) : liftBetaField ℓ b Y =
      MvPolynomial.aeval (WithLp.ofLp Y) (homogMvPoly (ℓ - 1) b) := rfl
/-- The polynomial vector field `F : ℝ^{d+1} → ℝ^{d+1}` induced by `liftPoly ℓ P b`. -/
noncomputable def liftField {d : ℕ} (ℓ : ℕ) (P : Fin d → MvPolynomial (Fin d) ℚ)
    (b : MvPolynomial (Fin d) ℚ) (Y : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 fun i ↦ MvPolynomial.aeval (WithLp.ofLp Y) (liftPoly ℓ P b i)
lemma liftField_def {d : ℕ} (ℓ : ℕ) (P : Fin d → MvPolynomial (Fin d) ℚ)
    (b : MvPolynomial (Fin d) ℚ) (Y : EuclideanSpace ℝ (Fin (d + 1))) :
    liftField ℓ P b Y =
      WithLp.toLp 2 fun i ↦ MvPolynomial.aeval (WithLp.ofLp Y) (liftPoly ℓ P b i) := rfl

private lemma contDiff_aeval_euclidean {n : ℕ} (p : MvPolynomial (Fin n) ℚ) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.aeval (WithLp.ofLp x) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.aeval_C] using contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    have hi : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i).contDiff
    simpa only [map_mul, MvPolynomial.aeval_X] using hp.mul hi

/-- `polyEval b` is `C^∞` on `ℝ^d`. -/
theorem contDiff_polyEval {d : ℕ} (b : MvPolynomial (Fin d) ℚ) : ContDiff ℝ ⊤ (polyEval b) :=
  contDiff_aeval_euclidean b
/-- `polyEval b` is continuous on `ℝ^d`. -/
theorem continuous_polyEval {d : ℕ} (b : MvPolynomial (Fin d) ℚ) : Continuous (polyEval b) :=
  (contDiff_polyEval b).continuous
/-- `polyField P` is `C^∞` on `ℝ^d`. -/
theorem contDiff_polyField {d : ℕ} (P : Fin d → MvPolynomial (Fin d) ℚ) :
    ContDiff ℝ ⊤ (polyField P) := (contDiff_piLp 2).mpr fun i ↦ contDiff_aeval_euclidean (P i)
/-- `polyField P` is locally Lipschitz on `ℝ^d`. -/
theorem locallyLipschitz_polyField {d : ℕ} (P : Fin d → MvPolynomial (Fin d) ℚ) :
    LocallyLipschitz (polyField P) := ((contDiff_polyField P).of_le le_top).locallyLipschitz
/-- `liftField ℓ P b` is `C^∞` on `ℝ^{d+1}`. -/
theorem contDiff_liftField {d : ℕ} (ℓ : ℕ) (P : Fin d → MvPolynomial (Fin d) ℚ)
    (b : MvPolynomial (Fin d) ℚ) : ContDiff ℝ ⊤ (liftField ℓ P b) :=
  (contDiff_piLp 2).mpr fun i ↦ contDiff_aeval_euclidean (liftPoly ℓ P b i)
/-- `liftField ℓ P b` is locally Lipschitz on `ℝ^{d+1}`. -/
theorem locallyLipschitz_liftField {d : ℕ} (ℓ : ℕ) (P : Fin d → MvPolynomial (Fin d) ℚ)
    (b : MvPolynomial (Fin d) ℚ) : LocallyLipschitz (liftField ℓ P b) :=
  ((contDiff_liftField ℓ P b).of_le le_top).locallyLipschitz
/-- `liftField ℓ P b` is homogeneous of degree `ℓ + 2` when `1 ≤ ℓ`, `deg P ≤ ℓ`, and
`deg b ≤ ℓ - 1`. -/
theorem isHomogeneousField_liftField {d : ℕ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {P : Fin d → MvPolynomial (Fin d) ℚ} {b : MvPolynomial (Fin d) ℚ}
    (hP : ∀ j, (P j).totalDegree ≤ ℓ) (hb : b.totalDegree ≤ ℓ - 1) :
    IsHomogeneousField (ℓ + 2) (liftField ℓ P b) := fun lam Y ↦ by
  ext i; exact isHomogeneous_aeval_smul (isHomogeneous_liftPoly hℓ hP hb i) lam (WithLp.ofLp Y)

/-- Geometric decomposition of `liftField ℓ P b`:
`F(Y) = ‖Y‖^2 A(Y) - ⟪Y, A(Y)⟫ Y + ‖Y‖^2 β(Y) Y`. -/
theorem liftField_eq {d : ℕ} (ℓ : ℕ) (P : Fin d → MvPolynomial (Fin d) ℚ)
    (b : MvPolynomial (Fin d) ℚ) (Y : EuclideanSpace ℝ (Fin (d + 1))) :
    liftField ℓ P b Y = ‖Y‖ ^ 2 • liftAField ℓ P Y - ⟪Y, liftAField ℓ P Y⟫ • Y +
      (‖Y‖ ^ 2 * liftBetaField ℓ b Y) • Y := by
  have hnorm : MvPolynomial.aeval (WithLp.ofLp Y)
      (∑ j : Fin (d + 1), MvPolynomial.X (R := ℚ) j ^ 2) = ‖Y‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  have hdot : MvPolynomial.aeval (WithLp.ofLp Y)
      (∑ j : Fin d, MvPolynomial.X (R := ℚ) j.castSucc * homogMvPoly ℓ (P j)) =
      ⟪Y, liftAField ℓ P Y⟫ := by
    rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
    simp only [liftAField, WithLp.ofLp_toLp, Fin.lastCases_castSucc, Fin.lastCases_last,
      RCLike.inner_apply, conj_trivial, zero_mul, add_zero, map_sum, map_mul, MvPolynomial.aeval_X]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
    simp only [liftField, liftPoly, liftAField, liftBetaField, map_add, map_sub, map_mul,
      MvPolynomial.aeval_X, hnorm, hdot, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, WithLp.ofLp_toLp, Fin.lastCases_last, Fin.lastCases_castSucc, map_zero]

/-- On the unit sphere `‖ω‖ = 1`, `radialRate (liftField ℓ P b) ω = liftBetaField ℓ b ω`. -/
theorem radialRate_liftField_of_norm_eq_one {d : ℕ} (ℓ : ℕ)
    (P : Fin d → MvPolynomial (Fin d) ℚ) (b : MvPolynomial (Fin d) ℚ)
    {ω : EuclideanSpace ℝ (Fin (d + 1))} (hω : ‖ω‖ = 1) :
    radialRate (liftField ℓ P b) ω = liftBetaField ℓ b ω := by
  rw [radialRate_apply, liftField_eq, inner_add_left, inner_sub_left, inner_smul_left,
    inner_smul_left, inner_smul_left, conj_trivial, conj_trivial, conj_trivial,
    real_inner_self_eq_norm_sq, hω, real_inner_comm (liftAField ℓ P ω) ω]; ring

/-- On the unit sphere `‖ω‖ = 1`, `tangentialField (liftField ℓ P b) ω` equals
`liftAField ℓ P ω - ⟪ω, liftAField ℓ P ω⟫ • ω`. -/
theorem tangentialField_liftField_of_norm_eq_one {d : ℕ} (ℓ : ℕ)
    (P : Fin d → MvPolynomial (Fin d) ℚ) (b : MvPolynomial (Fin d) ℚ)
    {ω : EuclideanSpace ℝ (Fin (d + 1))} (hω : ‖ω‖ = 1) :
    tangentialField (liftField ℓ P b) ω = liftAField ℓ P ω - ⟪ω, liftAField ℓ P ω⟫ • ω := by
  rw [tangentialField_apply, liftField_eq, radialRate_liftField_of_norm_eq_one ℓ P b hω, hω]
  simp only [one_pow, one_smul, one_mul]; abel

/-- On the equator `ω (Fin.last d) = 0`, `radialRate (liftField ℓ P b) ω = 0` when
`b.totalDegree < ℓ - 1`. -/
theorem radialRate_liftField_of_last_eq_zero {d : ℕ} {ℓ : ℕ}
    {P : Fin d → MvPolynomial (Fin d) ℚ} {b : MvPolynomial (Fin d) ℚ}
    (hb : b.totalDegree < ℓ - 1) {ω : EuclideanSpace ℝ (Fin (d + 1))}
    (hω : ‖ω‖ = 1) (hlast : ω (Fin.last d) = 0) :
    radialRate (liftField ℓ P b) ω = 0 := by
  rw [radialRate_liftField_of_norm_eq_one ℓ P b hω]
  exact aeval_homogMvPoly_of_last_eq_zero hb hlast

/-- Central projection `(y, z) ↦ y / z` from `ℝ^{d+1}` (off `z = 0`) to `ℝ^d`. -/
noncomputable def centralProj {d : ℕ} (ω : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ ω i.castSucc / ω (Fin.last d)
lemma centralProj_def {d : ℕ} (ω : EuclideanSpace ℝ (Fin (d + 1))) :
    centralProj ω = WithLp.toLp 2 fun i : Fin d ↦ ω i.castSucc / ω (Fin.last d) := rfl
/-- Auxiliary vector `(v, c) ∈ ℝ^{d+1}` appending scalar `c` in the last coordinate. -/
def lastConstVec {d : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) : Fin (d + 1) → ℝ :=
  Fin.lastCases c (WithLp.ofLp v)
lemma lastConstVec_def {d : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    lastConstVec c v = Fin.lastCases c (WithLp.ofLp v) := rfl
/-- Inverse stereographic-style lift `x ↦ (x, 1) / √(1 + ‖x‖^2)` into the upper unit
hemisphere. -/
noncomputable def upperLift {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • WithLp.toLp 2 (lastConstVec 1 x)
lemma upperLift_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    upperLift x = (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • WithLp.toLp 2 (lastConstVec 1 x) := rfl

/-- `upperLift x` has unit norm for every `x : ℝ^d`. -/
theorem norm_upperLift {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ‖upperLift x‖ = 1 := by
  have hpos : 0 < Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq : ‖WithLp.toLp 2 (lastConstVec 1 x)‖ ^ 2 = 1 + ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, lastConstVec, Fin.sum_univ_castSucc,
      Fin.lastCases_castSucc, Fin.lastCases_last, Real.norm_eq_abs, sq_abs]; ring
  rw [upperLift, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
    ← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (lastConstVec 1 x))), hsq, inv_mul_cancel₀ hpos.ne']

/-- The last coordinate of `upperLift x` equals `(Real.sqrt (1 + ‖x‖ ^ 2))⁻¹`. -/
theorem upperLift_last_eq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    upperLift x (Fin.last d) = (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ := by simp [upperLift, lastConstVec]

/-- The last coordinate of `upperLift x` is strictly positive. -/
theorem upperLift_last_pos {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    0 < upperLift x (Fin.last d) := by
  rw [upperLift_last_eq]; exact inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))

/-- `centralProj` is a left inverse to `upperLift`. -/
theorem centralProj_upperLift {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    centralProj (upperLift x) = x := by
  have hne : Real.sqrt (1 + ‖x‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  ext i; simp [centralProj, upperLift, lastConstVec]; field_simp [hne]

/-- `upperLift` is a left inverse to `centralProj` on the open upper unit hemisphere. -/
theorem upperLift_centralProj {d : ℕ} {ω : EuclideanSpace ℝ (Fin (d + 1))}
    (hω : ‖ω‖ = 1) (hz : 0 < ω (Fin.last d)) : upperLift (centralProj ω) = ω := by
  have h1 : 1 + ‖centralProj ω‖ ^ 2 = (ω (Fin.last d) ^ 2)⁻¹ := by
    have hsq : ‖ω‖ ^ 2 = (∑ i : Fin d, ‖ω i.castSucc‖ ^ 2) + ‖ω (Fin.last d)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    rw [hω, one_pow] at hsq
    simp only [EuclideanSpace.norm_sq_eq, centralProj, Real.norm_eq_abs, sq_abs, div_pow,
      ← Finset.sum_div] at hsq ⊢
    field_simp [hz.ne']; linarith
  have hsqrt' : (Real.sqrt (1 + ‖centralProj ω‖ ^ 2))⁻¹ = ω (Fin.last d) := by
    rw [h1, Real.sqrt_inv, Real.sqrt_sq hz.le, inv_inv]
  ext i
  rw [upperLift]; simp only [lastConstVec, PiLp.smul_apply, smul_eq_mul, hsqrt']
  induction i using Fin.lastCases with
  | last => simp
  | cast j => simpa [centralProj] using mul_div_cancel₀ (ω j.castSucc) hz.ne'

private lemma liftAField_of_last_ne_zero {d : ℕ} {ℓ : ℕ}
    {P : Fin d → MvPolynomial (Fin d) ℚ} (hP : ∀ j, (P j).totalDegree ≤ ℓ)
    {ω : EuclideanSpace ℝ (Fin (d + 1))} (hz : ω (Fin.last d) ≠ 0) :
    liftAField ℓ P ω =
      ω (Fin.last d) ^ ℓ • WithLp.toLp 2 (lastConstVec 0 (polyField P (centralProj ω))) := by
  ext i
  induction i using Fin.lastCases with
  | last => simp [liftAField, lastConstVec]
  | cast j =>
    simpa [liftAField, lastConstVec, polyField, centralProj] using
      aeval_homogMvPoly_of_ne_zero (hP j) hz

private lemma liftBetaField_of_last_ne_zero {d : ℕ} {ℓ : ℕ}
    {b : MvPolynomial (Fin d) ℚ} (hb : b.totalDegree ≤ ℓ - 1)
    {ω : EuclideanSpace ℝ (Fin (d + 1))} (hz : ω (Fin.last d) ≠ 0) :
    liftBetaField ℓ b ω = ω (Fin.last d) ^ (ℓ - 1) * polyEval b (centralProj ω) := by
  simpa [liftBetaField, polyEval, centralProj] using aeval_homogMvPoly_of_ne_zero hb hz

private lemma last_eq_mul_exp_of_tangentialField {d : ℕ} (ℓ : ℕ)
    (P : Fin d → MvPolynomial (Fin d) ℚ) (b : MvPolynomial (Fin d) ℚ)
    {ω₀ : EuclideanSpace ℝ (Fin (d + 1))} (hω₀ : ‖ω₀‖ = 1) {S : ℝ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin (d + 1))}
    (hΦ : ODE.IsLocalForwardODESol (tangentialField (liftField ℓ P b)) univ ω₀ S Φ) :
    ∃ ψ : ℝ → ℝ, (∀ s ∈ Icc 0 S, 0 < ψ s) ∧
      ∀ s ∈ Icc 0 S, Φ s (Fin.last d) = ω₀ (Fin.last d) * ψ s := by
  have hΦ_norm := norm_eq_one_of_isLocalForwardODESol_tangentialField
    (contDiff_liftField ℓ P b).continuous hω₀ hΦ
  let c : ℝ → ℝ := fun s ↦ ⟪Φ s, liftAField ℓ P (Φ s)⟫
  have hc_cont : ContinuousOn c (Icc 0 S) := by
    have hA_diff : ContDiff ℝ ⊤ (liftAField ℓ P) :=
      (contDiff_piLp (𝕜 := ℝ) 2).mpr fun i ↦ by
        induction i using Fin.lastCases with
        | last => simpa [liftAField] using contDiff_const (𝕜 := ℝ) (c := (0 : ℝ))
        | cast j => simpa [liftAField] using contDiff_aeval_euclidean (homogMvPoly ℓ (P j))
    exact hΦ.continuousOn.inner (hA_diff.continuous.comp_continuousOn hΦ.continuousOn)
  let cExt : ℝ → ℝ := fun u ↦ c (projIcc 0 S hΦ.nonneg u)
  have hcExt_cont : Continuous cExt := continuousOn_univ.mp (hc_cont.comp
    (continuous_subtype_val.comp continuous_projIcc).continuousOn
    fun u _ ↦ (projIcc 0 S hΦ.nonneg u).2)
  let I : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, cExt u
  have hI_deriv : ∀ s : ℝ, HasDerivAt I (cExt s) s := fun s ↦
    integral_hasDerivAt_right (hcExt_cont.intervalIntegrable 0 s)
      (hcExt_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hcExt_cont.continuousAt
  let z : ℝ → ℝ := fun s ↦ Φ s (Fin.last d)
  have hz_deriv : ∀ s ∈ Icc 0 S, HasDerivWithinAt z (-c s * z s) (Icc 0 S) s := fun s hs ↦ by
    refine ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (Φ s) (Fin.last d)).comp_hasDerivWithinAt s
      (hΦ.hasDerivWithinAt hs)).congr_deriv ?_
    rw [PiLp.proj_apply, tangentialField_liftField_of_norm_eq_one ℓ P b (hΦ_norm s hs)]
    simp [liftAField, c, z]
  let g : ℝ → ℝ := fun s ↦ Real.exp (I s) * z s
  have hg_deriv : ∀ s ∈ Icc 0 S, HasDerivWithinAt g 0 (Icc 0 S) s := fun s hs ↦ by
    have hE : HasDerivWithinAt (fun u ↦ Real.exp (I u)) (Real.exp (I s) * c s) (Icc 0 S) s := by
      simpa [cExt, projIcc_of_mem hΦ.nonneg hs] using (hI_deriv s).exp.hasDerivWithinAt
    refine (hE.mul (hz_deriv s hs)).congr_deriv ?_; ring
  refine ⟨fun s ↦ Real.exp (-I s), fun s _ ↦ Real.exp_pos _, fun s hs ↦ ?_⟩
  have hgs : g s = g 0 := by
    simpa [norm_le_zero_iff, sub_eq_zero] using
      (convex_Icc 0 S).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hg_deriv
        (fun _ _ ↦ by simp) ⟨le_rfl, hΦ.nonneg⟩ hs
  rw [show g 0 = ω₀ (Fin.last d) by simp [g, I, z, hΦ.apply_zero]] at hgs
  dsimp only; rw [← hgs]; dsimp [g, z]
  rw [Real.exp_neg, mul_comm (Real.exp (I s)), mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne',
    mul_one]

/-- **Chart correspondence (sphere → `ℝ^d`)**: any trajectory `Φ` of
`tangentialField (liftField ℓ P b)` in the open upper unit hemisphere reparametrizes to a local
forward solution `x` of `polyField P` with matching accumulated output. -/
theorem trajectory_of_upperHemisphere_tangentialField {d : ℕ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {P : Fin d → MvPolynomial (Fin d) ℚ} {b : MvPolynomial (Fin d) ℚ}
    (hP : ∀ j, (P j).totalDegree ≤ ℓ) (hb : b.totalDegree ≤ ℓ - 1)
    {ω₀ : EuclideanSpace ℝ (Fin (d + 1))} (hω₀ : ‖ω₀‖ = 1) (hω₀_pos : 0 < ω₀ (Fin.last d))
    {S : ℝ} {Φ : ℝ → EuclideanSpace ℝ (Fin (d + 1))}
    (hΦ : ODE.IsLocalForwardODESol (tangentialField (liftField ℓ P b)) univ ω₀ S Φ) :
    ∃ (T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin d)),
      ODE.IsLocalForwardODESol (polyField P) univ (centralProj ω₀) T x ∧
      ∫ s in (0 : ℝ)..S, radialRate (liftField ℓ P b) (Φ s) =
        ∫ t in (0 : ℝ)..T, polyEval b (x t) := by
  have hΦ_norm := norm_eq_one_of_isLocalForwardODESol_tangentialField
    (contDiff_liftField ℓ P b).continuous hω₀ hΦ
  obtain ⟨ψ, hψ_pos, hlast_eq⟩ := last_eq_mul_exp_of_tangentialField ℓ P b hω₀ hΦ
  have hlast_pos : ∀ s ∈ Icc 0 S, 0 < Φ s (Fin.last d) := fun s hs ↦ by
    rw [hlast_eq s hs]; exact mul_pos hω₀_pos (hψ_pos s hs)
  have hz_cont : ContinuousOn (fun s ↦ Φ s (Fin.last d)) (Icc 0 S) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)).continuous.comp_continuousOn
      hΦ.continuousOn
  obtain ⟨e, he0, hT_nn, _, _, _, _, hmaps_symm, _, he_symm_deriv, hcov⟩ :=
    exists_timeReparam_Icc (g := fun s ↦ (Φ s (Fin.last d)) ^ (ℓ - 1)) hΦ.nonneg
      (hz_cont.pow (ℓ - 1)) fun s hs ↦ pow_pos (hlast_pos s hs) (ℓ - 1)
  set T : ℝ := e S; let x : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ centralProj (Φ (e.symm t))
  have hcoord : ∀ s ∈ Icc 0 S, HasDerivWithinAt (fun u ↦ centralProj (Φ u))
      (Φ s (Fin.last d) ^ (ℓ - 1) • polyField P (centralProj (Φ s))) (Icc 0 S) s := fun s hs ↦ by
    have hpi : HasDerivWithinAt (fun u (i : Fin d) ↦ Φ u i.castSucc / Φ u (Fin.last d))
        (fun i ↦ Φ s (Fin.last d) ^ (ℓ - 1) * polyField P (centralProj (Φ s)) i)
        (Icc 0 S) s := by
      rw [hasDerivWithinAt_pi]; intro i
      have hys := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (Φ s) i.castSucc).comp_hasDerivWithinAt s
        (hΦ.hasDerivWithinAt hs)
      have hzs := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (Φ s) (Fin.last d)).comp_hasDerivWithinAt s
        (hΦ.hasDerivWithinAt hs)
      refine (hys.div hzs (hlast_pos s hs).ne').congr_deriv ?_
      have htang := tangentialField_liftField_of_norm_eq_one ℓ P b (hΦ_norm s hs)
      have hA := liftAField_of_last_ne_zero hP (hlast_pos s hs).ne'
      simp only [PiLp.proj_apply, Function.comp_apply, htang, PiLp.sub_apply, hA, PiLp.smul_apply,
        smul_eq_mul, lastConstVec, Fin.lastCases_castSucc, Fin.lastCases_last, mul_zero, zero_sub]
      rw [show Φ s (Fin.last d) ^ ℓ = Φ s (Fin.last d) * Φ s (Fin.last d) ^ (ℓ - 1) by
        rw [← pow_succ', Nat.sub_add_cancel hℓ]]
      field_simp [(hlast_pos s hs).ne']; ring
    exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivWithinAt s hpi
  refine ⟨T, x, ⟨hT_nn, ?_, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩, ?_⟩
  · have hsym0 : e.symm 0 = 0 := by nth_rw 1 [← he0]; exact e.symm_apply_apply 0
    simp [x, hsym0, hΦ.apply_zero]
  · have hst : e.symm t ∈ Icc 0 S := hmaps_symm ht
    refine ((hcoord (e.symm t) hst).scomp t (he_symm_deriv t ht) hmaps_symm).congr_deriv ?_
    rw [smul_smul, inv_mul_cancel₀ (pow_pos (hlast_pos (e.symm t) hst) _).ne', one_smul]
  · have h_eq : ∫ s in (0 : ℝ)..S, radialRate (liftField ℓ P b) (Φ s) =
        ∫ s in (0 : ℝ)..S, polyEval b (x (e s)) * Φ s (Fin.last d) ^ (ℓ - 1) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hΦ.nonneg] at hs
        rw [radialRate_liftField_of_norm_eq_one ℓ P b (hΦ_norm s hs),
          liftBetaField_of_last_ne_zero hb (hlast_pos s hs).ne']
        simp [x, e.symm_apply_apply s, mul_comm]
    rw [h_eq, hcov S ⟨hΦ.nonneg, le_rfl⟩ (fun v ↦ polyEval b (x v))]

/-- **Chart correspondence (`ℝ^d` → sphere)**: any local forward solution `x`
of `polyField P` lifts via `upperLift` and time reparametrization to a local forward solution `Φ`
of `tangentialField (liftField ℓ P b)` in the open upper unit hemisphere with matching radial-rate
integral. -/
theorem upperHemisphere_tangentialField_of_trajectory {d : ℕ} {ℓ : ℕ} (hℓ_odd : Odd ℓ)
    {P : Fin d → MvPolynomial (Fin d) ℚ} {b : MvPolynomial (Fin d) ℚ}
    (hP : ∀ j, (P j).totalDegree ≤ ℓ) (hb : b.totalDegree ≤ ℓ - 1)
    {x₀ : EuclideanSpace ℝ (Fin d)} {T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : ODE.IsLocalForwardODESol (polyField P) univ x₀ T x) :
    ∃ (S : ℝ) (Φ : ℝ → EuclideanSpace ℝ (Fin (d + 1))),
      ODE.IsLocalForwardODESol (tangentialField (liftField ℓ P b)) univ (upperLift x₀) S Φ ∧
      ∫ t in (0 : ℝ)..T, polyEval b (x t) =
        ∫ s in (0 : ℝ)..S, radialRate (liftField ℓ P b) (Φ s) := by
  have hℓ : 1 ≤ ℓ := Nat.succ_le_of_lt hℓ_odd.pos
  have heven : 2 * ((ℓ - 1) / 2) = ℓ - 1 := by obtain ⟨k, rfl⟩ := hℓ_odd; omega
  let w : ℝ → ℝ := fun t ↦ 1 + ‖x t‖ ^ 2
  have hw_pos : ∀ t : ℝ, 0 < w t := fun t ↦ by dsimp [w]; positivity
  obtain ⟨e, he0, hS_nn, _, _, _, _, hmaps_symm, _, he_symm_deriv, hcov⟩ :=
    exists_timeReparam_Icc (g := fun t ↦ w t ^ ((ℓ - 1) / 2)) hx.nonneg
      ((continuousOn_const.add (hx.continuousOn.norm.pow 2)).pow _) fun t _ ↦ pow_pos (hw_pos t) _
  set S : ℝ := e T; let Φ : ℝ → EuclideanSpace ℝ (Fin (d + 1)) := fun s ↦ upperLift (x (e.symm s))
  have hlhs_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun u ↦ upperLift (x u))
      (w t ^ ((ℓ - 1) / 2) • tangentialField (liftField ℓ P b) (upperLift (x t))) (Icc 0 T) t := by
    intro t ht; let η : ℝ → ℝ := fun u ↦ Real.sqrt (w u)
    have hnsq : HasDerivWithinAt (fun u ↦ ‖x u‖ ^ 2) (2 * ⟪x t, polyField P (x t)⟫)
        (Icc 0 T) t := by
      simpa only [real_inner_self_eq_norm_sq, real_inner_comm (polyField P (x t)) (x t),
        two_mul] using HasDerivWithinAt.inner ℝ (hx.hasDerivWithinAt ht) (hx.hasDerivWithinAt ht)
    have hη_deriv : HasDerivWithinAt η (⟪x t, polyField P (x t)⟫ / η t) (Icc 0 T) t := by
      refine ((hnsq.const_add 1).sqrt (hw_pos t).ne').congr_deriv ?_; dsimp [η]; ring
    have hη_inv : HasDerivWithinAt (fun u ↦ (η u)⁻¹)
        (-(⟪x t, polyField P (x t)⟫) / η t ^ 3) (Icc 0 T) t := by
      refine (hη_deriv.inv (Real.sqrt_pos.mpr (hw_pos t)).ne').congr_deriv ?_
      field_simp [(Real.sqrt_pos.mpr (hw_pos t)).ne']
    let v : ℝ → EuclideanSpace ℝ (Fin (d + 1)) := fun u ↦ WithLp.toLp 2 (lastConstVec 1 (x u))
    have hv_deriv : HasDerivWithinAt v
        (WithLp.toLp 2 (lastConstVec 0 (polyField P (x t)))) (Icc 0 T) t := by
      have hpi : HasDerivWithinAt (fun u ↦ lastConstVec 1 (x u))
          (lastConstVec 0 (polyField P (x t))) (Icc 0 T) t := by
        rw [hasDerivWithinAt_pi]; intro i
        induction i using Fin.lastCases with
        | last => simpa [lastConstVec] using (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt
        | cast j =>
          simpa [lastConstVec, Function.comp_def] using
            (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (x t) j).comp_hasDerivWithinAt t
              (hx.hasDerivWithinAt ht)
      exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivWithinAt t hpi
    refine ((hη_inv.smul hv_deriv).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) rfl).congr_deriv ?_
    have hpow_half : η t ^ (ℓ - 1) = w t ^ ((ℓ - 1) / 2) := by
      nth_rw 1 [← heven]; rw [pow_mul, Real.sq_sqrt (hw_pos t).le]
    have hdot : ⟪upperLift (x t), WithLp.toLp 2 (lastConstVec 0 (polyField P (x t)))⟫ =
        (η t)⁻¹ * ⟪x t, polyField P (x t)⟫ := by
      rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc, Finset.mul_sum,
        show ⟪upperLift (x t) (Fin.last d),
          (WithLp.toLp 2 (lastConstVec 0 (polyField P (x t)))) (Fin.last d)⟫ = 0 by
          simp [lastConstVec], add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [upperLift, lastConstVec, η, PiLp.smul_apply, smul_eq_mul, Fin.lastCases_castSucc,
        RCLike.inner_apply, conj_trivial]; ring
    rw [tangentialField_liftField_of_norm_eq_one ℓ P b (norm_upperLift (x t)),
      liftAField_of_last_ne_zero hP (upperLift_last_pos (x t)).ne',
      centralProj_upperLift, upperLift_last_eq, inner_smul_right, hdot]
    have hη_def : Real.sqrt (1 + ‖x t‖ ^ 2) = η t := rfl
    dsimp only [upperLift, v]
    simp only [hη_def, ← hpow_half, smul_sub, smul_smul]
    have hηne : η t ≠ 0 := (Real.sqrt_pos.mpr (hw_pos t)).ne'
    have h1 : η t ^ (ℓ - 1) * (η t)⁻¹ ^ ℓ = (η t)⁻¹ := by
      rw [show (η t)⁻¹ ^ ℓ = (η t)⁻¹ ^ (ℓ - 1) * (η t)⁻¹ by rw [← pow_succ, Nat.sub_add_cancel hℓ],
        ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hηne, one_pow, one_mul]
    have h2 : η t ^ (ℓ - 1) * ((η t)⁻¹ ^ ℓ * ((η t)⁻¹ * ⟪x t, polyField P (x t)⟫) * (η t)⁻¹) =
        ⟪x t, polyField P (x t)⟫ / η t ^ 3 := by
      rw [show η t ^ (ℓ - 1) * ((η t)⁻¹ ^ ℓ * ((η t)⁻¹ * ⟪x t, polyField P (x t)⟫) * (η t)⁻¹) =
        (η t ^ (ℓ - 1) * (η t)⁻¹ ^ ℓ) * (η t)⁻¹ * ⟪x t, polyField P (x t)⟫ * (η t)⁻¹ by ring, h1]
      field_simp [hηne]
    rw [h1, h2, neg_div, neg_smul, ← sub_eq_add_neg]
  refine ⟨S, Φ, ⟨hS_nn, ?_, fun _ _ ↦ mem_univ _, fun s hs ↦ ?_⟩, ?_⟩
  · have hsym0 : e.symm 0 = 0 := by nth_rw 1 [← he0]; exact e.symm_apply_apply 0
    simp [Φ, hsym0, hx.apply_zero]
  · have hts : e.symm s ∈ Icc 0 T := hmaps_symm hs
    refine ((hlhs_deriv (e.symm s) hts).scomp s (he_symm_deriv s hs) hmaps_symm).congr_deriv ?_
    rw [smul_smul, inv_mul_cancel₀ (pow_pos (hw_pos _) _).ne', one_smul]
  · have h_eq : ∫ t in (0 : ℝ)..T, polyEval b (x t) =
        ∫ t in (0 : ℝ)..T, radialRate (liftField ℓ P b) (Φ (e t)) * w t ^ ((ℓ - 1) / 2) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hx.nonneg] at ht
        rw [show Φ (e t) = upperLift (x t) by simp [Φ, e.symm_apply_apply t],
          radialRate_liftField_of_norm_eq_one ℓ P b (norm_upperLift (x t)),
          liftBetaField_of_last_ne_zero hb (upperLift_last_pos (x t)).ne',
          centralProj_upperLift, upperLift_last_eq]
        have hpow_half : Real.sqrt (w t) ^ (ℓ - 1) = w t ^ ((ℓ - 1) / 2) := by
          nth_rw 1 [← heven]; rw [pow_mul, Real.sq_sqrt (hw_pos t).le]
        rw [inv_pow, hpow_half]; field_simp [(pow_pos (hw_pos t) _).ne']
    rw [h_eq, hcov T ⟨hx.nonneg, le_rfl⟩ (fun s ↦ radialRate (liftField ℓ P b) (Φ s))]

/-- Exact equality `polarMaxGain (liftField ℓ P b) = accumulatedOutput (polyField P) (polyEval b)`
under the odd-degree margin hypotheses of the projective lift. -/
theorem polarMaxGain_liftField_eq_accumulatedOutput {d : ℕ} {ℓ : ℕ} (hℓ_odd : Odd ℓ)
    {P : Fin d → MvPolynomial (Fin d) ℚ} {b : MvPolynomial (Fin d) ℚ}
    (hP : ∀ j, (P j).totalDegree < ℓ) (hb : b.totalDegree < ℓ - 1) :
    polarMaxGain (liftField ℓ P b) = accumulatedOutput (polyField P) (polyEval b) := by
  have hℓ : 1 ≤ ℓ := Nat.succ_le_of_lt hℓ_odd.pos
  have hP_le : ∀ j, (P j).totalDegree ≤ ℓ := fun j ↦ (hP j).le
  apply le_antisymm
  · refine sSup_le ?_; rintro r ⟨ω₀, hω₀, S, Φ, hΦ, rfl⟩
    have hΦ_norm := norm_eq_one_of_isLocalForwardODESol_tangentialField
      (contDiff_liftField ℓ P b).continuous hω₀ hΦ
    rcases lt_trichotomy (ω₀ (Fin.last d)) 0 with hz_neg | hz_zero | hz_pos
    · have hF := isHomogeneousField_liftField hℓ hP_le hb.le
      have hD_odd : Odd (ℓ + 2) := by obtain ⟨k, rfl⟩ := hℓ_odd; exact ⟨k + 1, by ring⟩
      have hneg_sol : ODE.IsLocalForwardODESol (tangentialField (liftField ℓ P b)) univ (-ω₀) S
          (-Φ) := ⟨hΦ.nonneg, by simp [hΦ.apply_zero], fun _ _ ↦ mem_univ _, fun s hs ↦ by
            have hder := (hΦ.hasDerivWithinAt hs).neg
            rwa [← tangentialField_neg_of_odd hF hD_odd (Φ s)] at hder⟩
      obtain ⟨T, x, hx, hint⟩ := trajectory_of_upperHemisphere_tangentialField hℓ hP_le hb.le
        (by simp [hω₀]) (by simp [hz_neg]) hneg_sol
      have hint_sym : ∫ s in (0 : ℝ)..S, radialRate (liftField ℓ P b) (Φ s) =
          ∫ s in (0 : ℝ)..S, radialRate (liftField ℓ P b) ((-Φ) s) :=
        intervalIntegral.integral_congr fun s _ ↦ (radialRate_neg_of_odd hF hD_odd (Φ s)).symm
      rw [hint_sym, hint]; exact le_sSup ⟨centralProj (-ω₀), T, x, hx, rfl⟩
    · obtain ⟨ψ, _, hlast_eq⟩ := last_eq_mul_exp_of_tangentialField ℓ P b hω₀ hΦ
      have hint0 : ∫ s in (0 : ℝ)..S, radialRate (liftField ℓ P b) (Φ s) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
          rw [uIcc_of_le hΦ.nonneg] at hs
          exact radialRate_liftField_of_last_eq_zero hb (hΦ_norm s hs)
            (by rw [hlast_eq s hs, hz_zero, zero_mul]), intervalIntegral.integral_zero]
      rw [hint0, ENNReal.ofReal_zero]; exact bot_le
    · obtain ⟨T, x, hx, hint⟩ := trajectory_of_upperHemisphere_tangentialField hℓ hP_le hb.le
        hω₀ hz_pos hΦ
      rw [hint]; exact le_sSup ⟨centralProj ω₀, T, x, hx, rfl⟩
  · refine sSup_le ?_; rintro r ⟨x₀, T, x, hx, rfl⟩
    obtain ⟨S, Φ, hΦ, hint⟩ := upperHemisphere_tangentialField_of_trajectory hℓ_odd hP_le hb.le hx
    rw [hint]; exact le_sSup ⟨upperLift x₀, norm_upperLift x₀, S, Φ, hΦ, rfl⟩

/-- **Projective lift equivalence**: for rational polynomials `P` and `b` and an odd degree `ℓ`
with `(P j).totalDegree < ℓ` and `b.totalDegree < ℓ - 1`, the lifted polynomial vector field
`liftField ℓ P b` on `ℝ^{d+1}` is Lyapunov stable at the origin if and only if
`accumulatedOutput (polyField P) (polyEval b) < ⊤`. -/
theorem isLyapunovStable_liftField_iff {d : ℕ} {ℓ : ℕ} (hℓ_odd : Odd ℓ)
    {P : Fin d → MvPolynomial (Fin d) ℚ} {b : MvPolynomial (Fin d) ℚ}
    (hP : ∀ j, (P j).totalDegree < ℓ) (hb : b.totalDegree < ℓ - 1) :
    ODE.IsLyapunovStable (liftField ℓ P b) 0 ↔
      accumulatedOutput (polyField P) (polyEval b) < ⊤ := by
  rw [isLyapunovStable_zero_iff_polarMaxGain_lt_top (locallyLipschitz_liftField ℓ P b)
    (isHomogeneousField_liftField (Nat.succ_le_of_lt hℓ_odd.pos) (fun j ↦ (hP j).le) hb.le)
    (by omega), polarMaxGain_liftField_eq_accumulatedOutput hℓ_odd hP hb]

end ProjectiveLift

/-! ### 6. Concrete 2D Polynomial Lift Sanity-Check Witnesses -/

section Witnesses

private lemma totalDegree_neg_le {σ R : Type*} [CommRing R] (p : MvPolynomial σ R) :
    (-p).totalDegree ≤ p.totalDegree := by
  rw [← neg_one_smul R p]; exact MvPolynomial.totalDegree_smul_le (-1 : R) p

/-- Nontrivial 2D polynomial homogeneity witness for `liftPoly` and `liftField` at `ℓ = 3`. -/
theorem sampleLiftPoly_witness :
    let P : Fin 2 → MvPolynomial (Fin 2) ℚ :=
      ![MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1, MvPolynomial.X 0 * MvPolynomial.X 1]
    let b : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
    (∀ i : Fin 3, (liftPoly 3 P b i).IsHomogeneous 5) ∧
      IsHomogeneousField 5 (liftField 3 P b) := by
  intro P b
  have hP : ∀ j : Fin 2, (P j).totalDegree ≤ 3 := fun j ↦ by
    fin_cases j
    · dsimp [P]; rw [sub_eq_add_neg]
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp)
        ((totalDegree_neg_le _).trans (by simp)))
    · dsimp [P]; exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  exact ⟨fun i ↦ isHomogeneous_liftPoly (by omega) hP (by simp [b]) i,
    isHomogeneousField_liftField (by omega) hP (by simp [b])⟩

/-- Stable 2D polynomial lift witness (`P = -x`, `b = -1`, `ℓ = 3`). -/
theorem sampleStableLift_witness : ODE.IsLyapunovStable
    (liftField 3 ![-MvPolynomial.X 0, -MvPolynomial.X 1] (MvPolynomial.C (-1))) 0 := by
  let P : Fin 2 → MvPolynomial (Fin 2) ℚ := ![-MvPolynomial.X 0, -MvPolynomial.X 1]
  have hP : ∀ j : Fin 2, (P j).totalDegree < 3 := fun j ↦ by
    fin_cases j <;> dsimp [P] <;> exact (totalDegree_neg_le _).trans_lt (by simp)
  rw [show ![-MvPolynomial.X 0, -MvPolynomial.X 1] = P from rfl,
    isLyapunovStable_liftField_iff (by decide : Odd 3) hP
      ((MvPolynomial.totalDegree_C (-1 : ℚ)).trans_lt (by norm_num)),
    accumulatedOutput_lt_top_iff]
  refine ⟨0, le_rfl, fun x₀ T x hx ↦ ?_⟩
  have hev : ∀ s : ℝ, polyEval (MvPolynomial.C (-1 : ℚ)) (x s) = -1 := fun _ ↦ by simp [polyEval]
  simp only [hev, intervalIntegral.integral_const, smul_eq_mul, sub_zero]; nlinarith [hx.nonneg]

/-- Unstable 2D polynomial lift witness (`P = (x₀, -x₁)`, `b = 1`, `ℓ = 3`). -/
theorem sampleUnstableLift_witness : ¬ ODE.IsLyapunovStable
    (liftField 3 ![MvPolynomial.X 0, -MvPolynomial.X 1] (MvPolynomial.C 1)) 0 := by
  let P : Fin 2 → MvPolynomial (Fin 2) ℚ := ![MvPolynomial.X 0, -MvPolynomial.X 1]
  have hP : ∀ j : Fin 2, (P j).totalDegree < 3 := fun j ↦ by
    fin_cases j <;> dsimp [P] <;> [simp; exact (totalDegree_neg_le _).trans_lt (by simp)]
  rw [show ![MvPolynomial.X 0, -MvPolynomial.X 1] = P from rfl,
    isLyapunovStable_liftField_iff (by decide : Odd 3) hP
      ((MvPolynomial.totalDegree_C (1 : ℚ)).trans_lt (by norm_num)),
    accumulatedOutput_lt_top_iff]
  rintro ⟨M, _, hbound⟩
  have hP0 : polyField P 0 = 0 := by ext j; fin_cases j <;> simp [polyField, P]
  have hint := hbound 0 (M + 1) (fun _ ↦ 0) ⟨by linarith, rfl, fun _ _ ↦ mem_univ _, fun _ _ ↦ by
    rw [hP0]; exact (hasDerivAt_const _ (0 : EuclideanSpace ℝ (Fin 2))).hasDerivWithinAt⟩
  have hev : (fun _ : ℝ ↦ polyEval (MvPolynomial.C (1 : ℚ)) (0 : EuclideanSpace ℝ (Fin 2))) =
      fun _ ↦ 1 := by ext; simp [polyEval]
  simp only [hev, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hint; linarith

end Witnesses

end Papers.arxiv_2609_22058
