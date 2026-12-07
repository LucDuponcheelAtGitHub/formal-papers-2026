module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhibo Cheng, Yuchao He, Sunan Wang, Yonghui Xia, "Finite inverse nodal problems for singular
weighted Sturm--Liouville equations: variational selection and spectral matching",
arXiv:2609.16481 (v2), https://arxiv.org/abs/2609.16481. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_16481.NodalCalculus

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Higher (`C²`) Regularity of Radial Nodal Maps in the Hilbert Regime (`arXiv:2609.16481`)

Continuous `L^∞` embeddings into `L^p_w(0, R)`, global `C²` regularity of interior nodal maps
`q ↦ T_{j,m}(q)` on `L²_w(0, R)` when `n ∈ {2, 3}`, and `C²` regularity on an `L^∞`
neighborhood of constant potentials under standard Lean axioms,
from Zhibo Cheng, Yuchao He, Sunan Wang, and Yonghui Xia, *Finite inverse nodal problems for
singular weighted Sturm--Liouville equations: variational selection and spectral matching*
(`arXiv:2609.16481v2`, Section 6).

## Main declarations

- **Embeddings and exponent casts**: `linftyToRadialLp`, `volumeLinftyToRadialLinfty`,
  `volumeLinftyToRadialLp`, `conjExponent_two_eq`, `conjTwoToTwo`, `radialH10ToL4`, `lp4MulToL2`.
- **`C¹` regularity of cutoffs, nodal masses, and nodal derivative**: `cutLeft`,
  `cutLeft_contDiff`, `nodalLeftMass_contDiff`, `nodalRightMass_contDiff`,
  `contDiffAt_one_radialEigDerivRep_nodal`.
- **Main `C²` theorems**: `contDiffAt_two_nodalRadius_L2`,
  `contDiff_two_nodalRadius_L2`, `contDiffAt_two_nodalRadius_two_L2`, `prop_C2_sufficient`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16481

open Filter MeasureTheory Metric Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace NNReal Topology

local instance instFactOneLeFourNodalC2 : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

local instance instFactOneLeFourNNRealNodalC2 : Fact (1 ≤ ((4 : ℝ≥0) : ℝ≥0∞)) :=
  ⟨by norm_num⟩

local instance instFactOneLeConjTwoNodalC2 : Fact (1 ≤ ENNReal.conjExponent (2 : ℝ≥0∞)) :=
  ⟨ENNReal.HolderConjugate.one_le _ 2⟩

/-! ### 1. `L^∞` Embeddings, Conjugate Cast at `p = 2`, and `H¹ → L⁴_w × L⁴_w → L²_w` -/

private lemma ae_volume_Ioo_iff_ae_radialMeasure (n : ℕ) (R : ℝ) {P : ℝ → Prop} :
    (∀ᵐ r ∂(volume.restrict (Ioo 0 R)), P r) ↔ ∀ᵐ r ∂(radialMeasure n R), P r := by
  rw [ae_restrict_iff' measurableSet_Ioo, ae_radialMeasure_iff]

private lemma volume_Ioo_ac_radialMeasure (n : ℕ) (R : ℝ) :
    (volume.restrict (Ioo 0 R)).AbsolutelyContinuous (radialMeasure n R) :=
  Measure.ae_le_iff_absolutelyContinuous.mp fun _ hP ↦
    (ae_volume_Ioo_iff_ae_radialMeasure n R).mpr hP

private lemma radialMeasure_ac_volume_Ioo (n : ℕ) (R : ℝ) :
    (radialMeasure n R).AbsolutelyContinuous (volume.restrict (Ioo 0 R)) := by
  rw [radialMeasure_def, radialMeasureOn_def]; exact withDensity_absolutelyContinuous _ _

private def lpToLpCLM {μ ν : Measure ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (g : Lp ℝ p μ → ℝ → ℝ) (hmem : ∀ f, MemLp (g f) q ν)
    (hadd : ∀ f₁ f₂, g (f₁ + f₂) =ᵐ[ν] g f₁ + g f₂)
    (hsmul : ∀ (c : ℝ) (f : Lp ℝ p μ), g (c • f) =ᵐ[ν] c • g f)
    (C : ℝ) (hnorm : ∀ f, ‖(hmem f).toLp (g f)‖ ≤ C * ‖f‖) : Lp ℝ p μ →L[ℝ] Lp ℝ q ν :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (hmem f).toLp (g f)
      map_add' := fun f₁ f₂ ↦ by rw [← MemLp.toLp_add]; exact MemLp.toLp_congr _ _ (hadd f₁ f₂)
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; exact MemLp.toLp_congr _ _ (hsmul c f) }
    C hnorm

private lemma lpToLpCLM_apply {μ ν : Measure ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (g : Lp ℝ p μ → ℝ → ℝ) (hmem : ∀ f, MemLp (g f) q ν)
    (hadd : ∀ f₁ f₂, g (f₁ + f₂) =ᵐ[ν] g f₁ + g f₂)
    (hsmul : ∀ (c : ℝ) (f : Lp ℝ p μ), g (c • f) =ᵐ[ν] c • g f)
    (C : ℝ) (hnorm : ∀ f, ‖(hmem f).toLp (g f)‖ ≤ C * ‖f‖) (f : Lp ℝ p μ) :
    lpToLpCLM g hmem hadd hsmul C hnorm f = (hmem f).toLp (g f) := by
  simp only [lpToLpCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]

/-- Continuous embedding `L^∞_w(0, R) →L[ℝ] L^p_w(0, R)` (`1 ≤ p`) on `(radialMeasure n R)`. -/
def linftyToRadialLp (n : ℕ) (R : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ ∞ (radialMeasure n R) →L[ℝ] Lp ℝ p (radialMeasure n R) :=
  lpToLpCLM (fun f ↦ (f : ℝ → ℝ)) (fun f ↦ (Lp.memLp f).mono_exponent (le_top : p ≤ ∞))
    Lp.coeFn_add Lp.coeFn_smul (↑(measureUnivNNReal (radialMeasure n R)) ^ p.toReal⁻¹) fun f ↦
      Lp.norm_le_of_ae_bound (norm_nonneg f) <| (((Lp.memLp f).mono_exponent
        (le_top : p ≤ ∞)).coeFn_toLp.and (Lp.ae_norm_le_norm_top f)).mono fun _ ⟨h1, h2⟩ ↦
          h1 ▸ h2

/-- Definitional formula for `linftyToRadialLp`. -/
theorem linftyToRadialLp_def (n : ℕ) (R : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℝ ∞ (radialMeasure n R)) :
    linftyToRadialLp n R p f = ((Lp.memLp f).mono_exponent (le_top : p ≤ ∞)).toLp (f : ℝ → ℝ) :=
  by rw [linftyToRadialLp, lpToLpCLM_apply]

/-- Almost-everywhere evaluation of `linftyToRadialLp`. -/
theorem linftyToRadialLp_ae (n : ℕ) (R : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℝ ∞ (radialMeasure n R)) :
    (linftyToRadialLp n R p f : ℝ → ℝ) =ᵐ[radialMeasure n R] f := by
  rw [linftyToRadialLp_def]; exact MemLp.coeFn_toLp _

/-- `linftyToRadialLp` maps constant functions to constant functions. -/
@[simp]
theorem linftyToRadialLp_const (n : ℕ) (R : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : ℝ) :
    linftyToRadialLp n R p (Lp.const ∞ (radialMeasure n R) c) =
      Lp.const p (radialMeasure n R) c := Lp.ext <| by
  filter_upwards [linftyToRadialLp_ae n R p (Lp.const ∞ (radialMeasure n R) c),
    Lp.coeFn_const ∞ (radialMeasure n R) c, Lp.coeFn_const p (radialMeasure n R) c]
    with r h1 h2 h3; rw [h1, h2, h3]

/-- `MemLp ∞ (radialMeasure n R)` for any `f : Lp ℝ ∞ (volume.restrict (Ioo 0 R))`. -/
theorem memLp_radial_top_of_volume {n : ℕ} {R : ℝ}
    (f : Lp ℝ ∞ (volume.restrict (Ioo 0 R))) : MemLp (f : ℝ → ℝ) ∞ (radialMeasure n R) :=
  memLp_top_of_bound ((Lp.aestronglyMeasurable f).mono_ac (radialMeasure_ac_volume_Ioo n R))
    ‖f‖ ((ae_volume_Ioo_iff_ae_radialMeasure n R).mp (Lp.ae_norm_le_norm_top f))

private lemma memLp_volume_top_of_radial {n : ℕ} {R : ℝ}
    (g : Lp ℝ ∞ (radialMeasure n R)) : MemLp (g : ℝ → ℝ) ∞ (volume.restrict (Ioo 0 R)) :=
  memLp_top_of_bound ((Lp.aestronglyMeasurable g).mono_ac (volume_Ioo_ac_radialMeasure n R))
    ‖g‖ ((ae_volume_Ioo_iff_ae_radialMeasure n R).mpr (Lp.ae_norm_le_norm_top g))

/-- Linear isometry equivalence `L^∞(0, R) ≃ₗᵢ[ℝ] L^∞_w(0, R)`. -/
def volumeLinftyToRadialLinfty (n : ℕ) (R : ℝ) :
    Lp ℝ ∞ (volume.restrict (Ioo 0 R)) ≃ₗᵢ[ℝ] Lp ℝ ∞ (radialMeasure n R) where
  toFun f := (memLp_radial_top_of_volume f).toLp (f : ℝ → ℝ)
  invFun g := (memLp_volume_top_of_radial g).toLp (g : ℝ → ℝ)
  map_add' f₁ f₂ := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ ((radialMeasure_ac_volume_Ioo n R).ae_le (Lp.coeFn_add f₁ f₂))
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ ((radialMeasure_ac_volume_Ioo n R).ae_le (Lp.coeFn_smul c f))
  left_inv f := Lp.ext <| (memLp_volume_top_of_radial _).coeFn_toLp.trans
    ((volume_Ioo_ac_radialMeasure n R).ae_le (memLp_radial_top_of_volume f).coeFn_toLp)
  right_inv g := Lp.ext <| (memLp_radial_top_of_volume _).coeFn_toLp.trans
    ((radialMeasure_ac_volume_Ioo n R).ae_le (memLp_volume_top_of_radial g).coeFn_toLp)
  norm_map' f := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    let g : Lp ℝ ∞ (radialMeasure n R) := (memLp_radial_top_of_volume f).toLp (f : ℝ → ℝ)
    refine le_antisymm (Lp.norm_top_le_of_ae_bound (norm_nonneg f) ?_)
      (Lp.norm_top_le_of_ae_bound (norm_nonneg g) ?_)
    · filter_upwards [(memLp_radial_top_of_volume f).coeFn_toLp,
        (radialMeasure_ac_volume_Ioo n R).ae_le (Lp.ae_norm_le_norm_top f)] with _ h1 h2
      exact h1 ▸ h2
    · filter_upwards [(volume_Ioo_ac_radialMeasure n R).ae_le
          (memLp_radial_top_of_volume f).coeFn_toLp,
        (volume_Ioo_ac_radialMeasure n R).ae_le (Lp.ae_norm_le_norm_top g)] with _ h1 h2
      exact h1.symm ▸ h2

/-- Definitional formula for `volumeLinftyToRadialLinfty`. -/
theorem volumeLinftyToRadialLinfty_def (n : ℕ) (R : ℝ)
    (f : Lp ℝ ∞ (volume.restrict (Ioo 0 R))) :
    volumeLinftyToRadialLinfty n R f = (memLp_radial_top_of_volume f).toLp (f : ℝ → ℝ) := by
  simp only [volumeLinftyToRadialLinfty, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk]

/-- Almost-everywhere evaluation of `volumeLinftyToRadialLinfty`. -/
theorem volumeLinftyToRadialLinfty_ae (n : ℕ) (R : ℝ)
    (f : Lp ℝ ∞ (volume.restrict (Ioo 0 R))) :
    (volumeLinftyToRadialLinfty n R f : ℝ → ℝ) =ᵐ[radialMeasure n R] f :=
  (memLp_radial_top_of_volume f).coeFn_toLp

/-- Continuous embedding `L^∞(0, R) →L[ℝ] L^p_w(0, R)` (`1 ≤ p`). -/
def volumeLinftyToRadialLp (n : ℕ) (R : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ ∞ (volume.restrict (Ioo 0 R)) →L[ℝ] Lp ℝ p (radialMeasure n R) :=
  (linftyToRadialLp n R p).comp
    (volumeLinftyToRadialLinfty n R).toLinearIsometry.toContinuousLinearMap

/-- Definitional formula for `volumeLinftyToRadialLp`. -/
theorem volumeLinftyToRadialLp_def (n : ℕ) (R : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℝ ∞ (volume.restrict (Ioo 0 R))) :
    volumeLinftyToRadialLp n R p f = linftyToRadialLp n R p (volumeLinftyToRadialLinfty n R f) :=
  by simp only [volumeLinftyToRadialLp, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]

/-- Almost-everywhere evaluation of `volumeLinftyToRadialLp`. -/
theorem volumeLinftyToRadialLp_ae (n : ℕ) (R : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℝ ∞ (volume.restrict (Ioo 0 R))) :
    (volumeLinftyToRadialLp n R p f : ℝ → ℝ) =ᵐ[radialMeasure n R] f :=
  (linftyToRadialLp_ae n R p _).trans (volumeLinftyToRadialLinfty_ae n R f)

/-- `volumeLinftyToRadialLp` maps constant functions to constant functions. -/
@[simp]
theorem volumeLinftyToRadialLp_const (n : ℕ) (R : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : ℝ) :
    volumeLinftyToRadialLp n R p (Lp.const ∞ (volume.restrict (Ioo 0 R)) c) =
      Lp.const p (radialMeasure n R) c := Lp.ext <| by
  filter_upwards [volumeLinftyToRadialLp_ae n R p (Lp.const ∞ (volume.restrict (Ioo 0 R)) c),
    (ae_volume_Ioo_iff_ae_radialMeasure n R).mp (Lp.coeFn_const ∞ _ c),
    Lp.coeFn_const p (radialMeasure n R) c] with r h1 h2 h3; rw [h1, h2, h3]

/-- Conjugate exponent of `2` is `2`. -/
theorem conjExponent_two_eq : ENNReal.conjExponent (2 : ℝ≥0∞) = 2 :=
  ENNReal.HolderConjugate.unique (2 : ℝ≥0∞) (ENNReal.conjExponent 2) 2

/-- Membership in `L²_w(0, R)` for elements of `L^{(2†)}_w(0, R)`. -/
theorem memLp_two_of_conjTwo {n : ℕ} {R : ℝ}
    (f : Lp ℝ (ENNReal.conjExponent 2) (radialMeasure n R)) :
    MemLp (f : ℝ → ℝ) 2 (radialMeasure n R) := by
  let g : ℝ → ℝ := f
  have h : eLpNorm g (ENNReal.conjExponent 2) (radialMeasure n R) < ∞ :=
    (Lp.memLp f).eLpNorm_lt_top
  change eLpNorm g 2 (radialMeasure n R) < ∞; rwa [← conjExponent_two_eq]

/-- Canonical continuous linear map `L^{(2†)}_w(0, R) →L[ℝ] L²_w(0, R)` avoiding dependent casts
along `ENNReal.conjExponent 2 = 2`. -/
def conjTwoToTwo (n : ℕ) (R : ℝ) :
    Lp ℝ (ENNReal.conjExponent 2) (radialMeasure n R) →L[ℝ] Lp ℝ 2 (radialMeasure n R) :=
  lpToLpCLM (fun f ↦ (f : ℝ → ℝ)) memLp_two_of_conjTwo Lp.coeFn_add Lp.coeFn_smul 1 fun f ↦ by
    rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (memLp_two_of_conjTwo f).coeFn_toLp]
    exact (congrArg (fun p ↦ (eLpNorm (f : ℝ → ℝ) p (radialMeasure n R)).toReal)
      conjExponent_two_eq).symm.le

/-- Definitional formula for `conjTwoToTwo`. -/
theorem conjTwoToTwo_def (n : ℕ) (R : ℝ)
    (f : Lp ℝ (ENNReal.conjExponent 2) (radialMeasure n R)) :
    conjTwoToTwo n R f = (memLp_two_of_conjTwo f).toLp (f : ℝ → ℝ) := by
  rw [conjTwoToTwo, lpToLpCLM_apply]

/-- Almost-everywhere evaluation of `conjTwoToTwo`. -/
theorem conjTwoToTwo_ae (n : ℕ) (R : ℝ)
    (f : Lp ℝ (ENNReal.conjExponent 2) (radialMeasure n R)) :
    (conjTwoToTwo n R f : ℝ → ℝ) =ᵐ[radialMeasure n R] f :=
  (memLp_two_of_conjTwo f).coeFn_toLp

private lemma toDual_conjTwoToTwo_nodalGradLp {n : ℕ} {R : ℝ} (hn : 2 ≤ n) (hR : 0 < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (q : Lp ℝ 2 (radialMeasure n R)) (m : ℕ)
    (j : Fin (m - 1)) :
    InnerProductSpace.toDual ℝ (Lp ℝ 2 (radialMeasure n R))
        (conjTwoToTwo n R (nodalGradLp hn hR ENNReal.ofNat_ne_top hpn q m j)) =
      nodalRadiusDerivL hn hR ENNReal.ofNat_ne_top hpn q m j := by
  ext h; rw [InnerProductSpace.toDual_apply_apply, L2.inner_def, nodalRadiusDerivL_apply]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [conjTwoToTwo_ae n R (nodalGradLp hn hR ENNReal.ofNat_ne_top hpn q m j)]
    with r hr; simp only [RCLike.inner_apply, conj_trivial, hr, mul_comm]

/-- Subcriticality `1/2 - 1/4 < 1/n` whenever `n ≥ 2` and `n / 2 < 2` (`n ∈ {2, 3}`). -/
theorem subcritical_four_of_div_two_lt {n : ℕ} (hn : 2 ≤ n)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) :
    (2 : ℝ)⁻¹ - ((4 : ℝ≥0) : ℝ)⁻¹ < (n : ℝ)⁻¹ := by
  have hlt : (n : ℝ) < 4 := by rw [ENNReal.toReal_ofNat] at hpn; linarith
  have hinv := inv_strictAnti₀ (by exact_mod_cast (by omega : 0 < n)) hlt; norm_num; linarith

/-- Continuous radial Sobolev embedding `H¹_{w,R}(0, R) →L[ℝ] L⁴_w(0, R)` for `n ∈ {2, 3}`. -/
def radialH10ToL4 {n : ℕ} {R : ℝ} (hn : 2 ≤ n) (hR : 0 < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) :
    RadialH10 n R →L[ℝ] Lp ℝ 4 (radialMeasure n R) :=
  radialSobolevEmbed n R (by omega) hR 4 (by norm_num) (subcritical_four_of_div_two_lt hn hpn)

/-- Definitional formula for `radialH10ToL4`. -/
theorem radialH10ToL4_def {n : ℕ} {R : ℝ} (hn : 2 ≤ n) (hR : 0 < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) :
    radialH10ToL4 hn hR hpn =
      radialSobolevEmbed n R (by omega) hR 4 (by norm_num)
        (subcritical_four_of_div_two_lt hn hpn) := by rw [radialH10ToL4]

/-- `radialH10ToL4` agrees `radialMeasure n R`-a.e. with `radialValL`. -/
theorem radialH10ToL4_ae {n : ℕ} {R : ℝ} (hn : 2 ≤ n) (hR : 0 < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (u : RadialH10 n R) :
    (radialH10ToL4 hn hR hpn u : ℝ → ℝ) =ᵐ[radialMeasure n R] radialValL n R (by omega) u :=
  radialSobolevEmbed_ae 4 u

private lemma holderTriple_four_four_two : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := ⟨by
  rw [show (4 : ℝ≥0∞) = 2 * 2 from by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← two_mul,
    ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩

private lemma memLp_mul_lp {μ : Measure ℝ} {p q : ℝ≥0∞} (r : ℝ≥0∞) [ENNReal.HolderTriple p q r]
    (f : Lp ℝ p μ) (g : Lp ℝ q μ) : MemLp (fun x ↦ f x * g x) r μ :=
  (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin r (Lp.memLp f) (Lp.memLp g)

private def lpMulL (μ : Measure ℝ) (p q r : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    [ENNReal.HolderTriple p q r] : Lp ℝ p μ →L[ℝ] Lp ℝ q μ →L[ℝ] Lp ℝ r μ :=
  let B : Lp ℝ p μ →ₗ[ℝ] Lp ℝ q μ →ₗ[ℝ] Lp ℝ r μ :=
    { toFun := fun f ↦
        { toFun := fun g ↦ (memLp_mul_lp r f g).toLp (fun x ↦ f x * g x)
          map_add' := fun g₁ g₂ ↦ by
            rw [← MemLp.toLp_add]
            exact MemLp.toLp_congr _ _ <| (Lp.coeFn_add g₁ g₂).mono fun x hx ↦ by
              simp only [Pi.add_apply, hx, mul_add]
          map_smul' := fun c g ↦ by
            rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
            exact MemLp.toLp_congr _ _ <| (Lp.coeFn_smul c g).mono fun x hx ↦ by
              simp only [Pi.smul_apply, smul_eq_mul, hx]; ring }
      map_add' := fun f₁ f₂ ↦ LinearMap.ext fun g ↦ by
        simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ <| (Lp.coeFn_add f₁ f₂).mono fun x hx ↦ by
          simp only [Pi.add_apply, hx, add_mul]
      map_smul' := fun c f ↦ LinearMap.ext fun g ↦ by
        simp only [RingHom.id_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk]
        rw [← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ <| (Lp.coeFn_smul c f).mono fun x hx ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, hx]; ring }
  LinearMap.mkContinuous₂ B 1 fun f g ↦ by
    rw [one_mul]
    have h1 := MeasureTheory.eLpNorm_le_eNorm_mul_eLpNorm_mul_eLpNorm
      (ContinuousLinearMap.mul ℝ ℝ) (p := p) (q := q) (r := r)
      (Lp.aestronglyMeasurable f) (Lp.aestronglyMeasurable g)
    have hne : ‖(memLp_mul_lp r f g).toLp (fun x ↦ f x * g x)‖ₑ ≤ ‖f‖ₑ * ‖g‖ₑ := by
      rw [Lp.eNorm_def, eLpNorm_congr_ae (memLp_mul_lp r f g).coeFn_toLp,
        Lp.eNorm_def, Lp.eNorm_def]
      exact (h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by simp : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ ≤ 1) zero_le) zero_le)).trans_eq
        (by rw [one_mul])
    change ‖(memLp_mul_lp r f g).toLp (fun x ↦ f x * g x)‖ ≤ ‖f‖ * ‖g‖
    rwa [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at hne

private lemma norm_lpMulL_le {μ : Measure ℝ} {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [Fact (1 ≤ r)] [ENNReal.HolderTriple p q r] (f : Lp ℝ p μ) (g : Lp ℝ q μ) :
    ‖lpMulL μ p q r f g‖ ≤ ‖f‖ * ‖g‖ := by
  have h2 : ‖lpMulL μ p q r‖ ≤ 1 := by
    rw [lpMulL]; exact LinearMap.mkContinuous₂_norm_le _ zero_le_one _
  exact ((lpMulL μ p q r).le_opNorm₂ f g).trans <| (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) (norm_nonneg _)).trans_eq (by rw [one_mul])

/-- Pointwise product of two `L⁴` functions belongs to `L²`. -/
theorem memLp_mul_L4_to_L2 {μ : Measure ℝ} (f g : Lp ℝ 4 μ) :
    MemLp (fun r ↦ f r * g r) 2 μ :=
  let _ := holderTriple_four_four_two; memLp_mul_lp 2 f g

/-- Continuous bilinear product `L⁴_w × L⁴_w → L²_w`. -/
def lp4MulToL2 (μ : Measure ℝ) : Lp ℝ 4 μ →L[ℝ] Lp ℝ 4 μ →L[ℝ] Lp ℝ 2 μ :=
  let _ := holderTriple_four_four_two; lpMulL μ 4 4 2

/-- Definitional formula for `lp4MulToL2`. -/
theorem lp4MulToL2_def {μ : Measure ℝ} (f g : Lp ℝ 4 μ) :
    lp4MulToL2 μ f g = (memLp_mul_L4_to_L2 f g).toLp (fun r ↦ f r * g r) := by
  rw [lp4MulToL2, lpMulL]
  simp only [LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk]

/-- Almost-everywhere evaluation of `lp4MulToL2`. -/
theorem lp4MulToL2_ae {μ : Measure ℝ} (f g : Lp ℝ 4 μ) :
    (lp4MulToL2 μ f g : ℝ → ℝ) =ᵐ[μ] fun r ↦ f r * g r :=
  (memLp_mul_L4_to_L2 f g).coeFn_toLp

private lemma lp4MulToL2_comm {μ : Measure ℝ} (f g : Lp ℝ 4 μ) :
    lp4MulToL2 μ f g = lp4MulToL2 μ g f := Lp.ext <| by
  filter_upwards [lp4MulToL2_ae f g, lp4MulToL2_ae g f] with r h1 h2; rw [h1, h2, mul_comm]

private def eigSqLp2 {n : ℕ} {R : ℝ} (hn : 2 ≤ n) (hR : 0 < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (m : ℕ) :
    Lp ℝ 2 (radialMeasure n R) → Lp ℝ 2 (radialMeasure n R) := fun q ↦
  let u := radialH10ToL4 hn hR hpn (radialEigFun hn hR ENNReal.ofNat_ne_top hpn q m)
  lp4MulToL2 (radialMeasure n R) u u

private lemma eigSqLp2_ae {n : ℕ} {R : ℝ} (hn : 2 ≤ n) (hR : 0 < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (m : ℕ) (q : Lp ℝ 2 (radialMeasure n R)) :
    (eigSqLp2 hn hR hpn m q : ℝ → ℝ) =ᵐ[radialMeasure n R]
      fun r ↦ radialRep n R (by omega)
        (radialEigFun hn hR ENNReal.ofNat_ne_top hpn q m) r ^ 2 := by
  let E := radialEigFun hn hR ENNReal.ofNat_ne_top hpn q m
  filter_upwards [lp4MulToL2_ae (radialH10ToL4 hn hR hpn E) (radialH10ToL4 hn hR hpn E),
    radialH10ToL4_ae hn hR hpn E, radialRep_ae_eq_radialValL (hn := by omega) E]
    with r h1 h2 h3; dsimp only [eigSqLp2]; rw [h1, h2, ← h3, sq]

private lemma contDiff_eigSqLp2 {n : ℕ} {R : ℝ} (hn : 2 ≤ n) (hR : 0 < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (m : ℕ) :
    ContDiff ℝ ⊤ (eigSqLp2 hn hR hpn m) :=
  (lp4MulToL2 (radialMeasure n R)).isBoundedBilinearMap.contDiff.comp <|
    let hg := (radialH10ToL4 hn hR hpn).contDiff.comp
      (contDiff_radialEigFun hn hR ENNReal.ofNat_ne_top hpn m)
    hg.prodMk hg

private def eigSqLp2Deriv {n : ℕ} {R : ℝ} (hn : 2 ≤ n) (hR : 0 < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (m : ℕ) (q : Lp ℝ 2 (radialMeasure n R)) :
    Lp ℝ 2 (radialMeasure n R) →L[ℝ] Lp ℝ 2 (radialMeasure n R) :=
  (2 : ℝ) • ((lp4MulToL2 (radialMeasure n R)
    (radialH10ToL4 hn hR hpn (radialEigFun hn hR ENNReal.ofNat_ne_top hpn q m))).comp
    ((radialH10ToL4 hn hR hpn).comp
      (fderiv ℝ (fun q' ↦ radialEigFun hn hR ENNReal.ofNat_ne_top hpn q' m) q)))

private lemma hasFDerivAt_eigSqLp2 {n : ℕ} {R : ℝ} (hn : 2 ≤ n) (hR : 0 < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (m : ℕ) (q : Lp ℝ 2 (radialMeasure n R)) :
    HasFDerivAt (eigSqLp2 hn hR hpn m) (eigSqLp2Deriv hn hR hpn m q) q := by
  let g := fun q' ↦ radialH10ToL4 hn hR hpn (radialEigFun hn hR ENNReal.ofNat_ne_top hpn q' m)
  let g' := (radialH10ToL4 hn hR hpn).comp
    (fderiv ℝ (fun q' ↦ radialEigFun hn hR ENNReal.ofNat_ne_top hpn q' m) q)
  have hg : HasFDerivAt g g' q := (radialH10ToL4 hn hR hpn).hasFDerivAt.comp q
    ((contDiffAt_radialEigFun hn hR ENNReal.ofNat_ne_top hpn q m).differentiableAt
      (by simp)).hasFDerivAt
  refine ((lp4MulToL2 (radialMeasure n R)).hasFDerivAt_of_bilinear hg hg).congr_fderiv
    (ContinuousLinearMap.ext fun h ↦ ?_)
  simp only [add_apply, ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply, eigSqLp2Deriv, two_smul]
  rw [lp4MulToL2_comm (g' h) (g q)]; rfl

private lemma continuous_eigSqLp2Deriv {n : ℕ} {R : ℝ} (hn : 2 ≤ n) (hR : 0 < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (m : ℕ) :
    Continuous (eigSqLp2Deriv hn hR hpn m) := by
  rw [show eigSqLp2Deriv hn hR hpn m = fderiv ℝ (eigSqLp2 hn hR hpn m) from
    funext fun q ↦ (hasFDerivAt_eigSqLp2 hn hR hpn m q).fderiv.symm]
  exact (contDiff_eigSqLp2 hn hR hpn m).continuous_fderiv (by simp)

private lemma eigSqLp2Deriv_ae {n : ℕ} {R : ℝ} (hn : 2 ≤ n) (hR : 0 < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (m : ℕ) (q h : Lp ℝ 2 (radialMeasure n R)) :
    (eigSqLp2Deriv hn hR hpn m q h : ℝ → ℝ) =ᵐ[radialMeasure n R]
      fun r ↦ 2 * radialRep n R (by omega) (radialEigFun hn hR ENNReal.ofNat_ne_top hpn q m) r *
        radialRep n R (by omega)
          (fderiv ℝ (fun q' ↦ radialEigFun hn hR ENNReal.ofNat_ne_top hpn q' m) q h) r := by
  let E := radialEigFun hn hR ENNReal.ofNat_ne_top hpn q m
  let z := fderiv ℝ (fun q' ↦ radialEigFun hn hR ENNReal.ofNat_ne_top hpn q' m) q h
  let u := radialH10ToL4 hn hR hpn E; let v := radialH10ToL4 hn hR hpn z
  filter_upwards [Lp.coeFn_smul (2 : ℝ) ((lp4MulToL2 (radialMeasure n R) u) v),
    lp4MulToL2_ae u v, radialH10ToL4_ae hn hR hpn E, radialH10ToL4_ae hn hR hpn z,
    radialRep_ae_eq_radialValL (hn := by omega) E,
    radialRep_ae_eq_radialValL (hn := by omega) z] with r h1 h2 h3 h4 h5 h6
  dsimp only [eigSqLp2Deriv]
  rw [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    h1, Pi.smul_apply, smul_eq_mul, h2, h3, h4, ← h5, ← h6, mul_assoc]

/-! ### 2. `C¹` Regularity of Indicator Cutoffs and Nodal Masses -/

private lemma memLp_indicator_Ioo {μ : Measure ℝ} (a b : ℝ) (f : Lp ℝ 2 μ) :
    MemLp ((Ioo a b).indicator (f : ℝ → ℝ)) 2 μ :=
  (Lp.memLp f).indicator measurableSet_Ioo.nullMeasurableSet

private def cutIooL (μ : Measure ℝ) (a b : ℝ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  lpToLpCLM (fun f ↦ (Ioo a b).indicator (f : ℝ → ℝ)) (memLp_indicator_Ioo a b)
    (fun f g ↦ (Lp.coeFn_add f g).mono fun r hr ↦ by
      by_cases hm : r ∈ Ioo a b
      · simp only [indicator_of_mem hm, Pi.add_apply, hr]
      · simp only [indicator_of_notMem hm, Pi.add_apply, add_zero])
    (fun c f ↦ (Lp.coeFn_smul c f).mono fun r hr ↦ by
      by_cases hm : r ∈ Ioo a b
      · simp only [indicator_of_mem hm, Pi.smul_apply, smul_eq_mul, hr]
      · simp only [indicator_of_notMem hm, Pi.smul_apply, smul_eq_mul, mul_zero])
    1 fun f ↦ by
      rw [one_mul]; refine Lp.norm_le_norm_of_ae_le ?_
      exact (memLp_indicator_Ioo a b f).coeFn_toLp.mono fun r hr ↦ by
        rw [hr]; by_cases hm : r ∈ Ioo a b <;> simp [hm]

private lemma cutIooL_ae {μ : Measure ℝ} (a b : ℝ) (f : Lp ℝ 2 μ) :
    (cutIooL μ a b f : ℝ → ℝ) =ᵐ[μ] (Ioo a b).indicator (f : ℝ → ℝ) :=
  (memLp_indicator_Ioo a b f).coeFn_toLp

private lemma norm_cutIooL_le_one {μ : Measure ℝ} (a b : ℝ) : ‖cutIooL μ a b‖ ≤ 1 := by
  dsimp only [cutIooL, lpToLpCLM]; exact LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma inner_cutIooL_symm {μ : Measure ℝ} (a b : ℝ) (f g : Lp ℝ 2 μ) :
    ⟪cutIooL μ a b f, g⟫_ℝ = ⟪f, cutIooL μ a b g⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]; refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [cutIooL_ae a b f, cutIooL_ae a b g] with r hf hg
  simp only [RCLike.inner_apply, conj_trivial, hf, hg]; by_cases h : r ∈ Ioo a b <;> simp [h]

private lemma ae_ne_radial (n : ℕ) (R x : ℝ) : ∀ᵐ r ∂(radialMeasure n R), r ≠ x := by
  rw [ae_iff, show {r | ¬r ≠ x} = {x} by ext; simp, radialMeasure_def, radialMeasureOn_def,
    withDensity_apply _ (measurableSet_singleton x)]
  refine setLIntegral_measure_zero {x} _ ?_
  rw [Measure.restrict_apply (measurableSet_singleton x)]
  exact measure_mono_null inter_subset_left (measure_singleton x)

private lemma radialMeasure_Ioo_le {n : ℕ} {R s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ R) : radialMeasure n R (Ioo s t) ≤ ENNReal.ofReal (R ^ (n - 1) * (t - s)) := by
  have hR : 0 ≤ R := hs.trans (hst.trans ht)
  rw [← lintegral_indicator_one measurableSet_Ioo, lintegral_radialMeasure,
    ENNReal.ofReal_mul (pow_nonneg hR _), ← Real.volume_Ioo, ← setLIntegral_const,
    ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_mono fun τ ↦ ?_
  by_cases hτ : τ ∈ Ioo s t
  · have hτ0 := Ioo_subset_Ioo hs ht hτ
    simp only [hτ, indicator_of_mem, hτ0, Pi.one_apply, mul_one]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hτ0.1.le hτ0.2.le _)
  · simp [hτ]

private lemma norm_cutIooL_sub_le_of_ae_bound {n : ℕ} {R a b r₁ r₂ C : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ R) (hr₁ : r₁ ∈ Icc a b) (hr₂ : r₂ ∈ Icc a b) (hC : 0 ≤ C)
    (f : Lp ℝ 2 (radialMeasure n R))
    (hbd : ∀ᵐ r ∂(radialMeasure n R), r ∈ Ioo (min r₁ r₂) (max r₁ r₂) → |f r| ≤ C) :
    ‖cutIooL (radialMeasure n R) 0 r₁ f - cutIooL (radialMeasure n R) 0 r₂ f‖ ≤
      C * Real.sqrt (R ^ (n - 1) * |r₁ - r₂|) := by
  wlog h12 : r₁ ≤ r₂ generalizing r₁ r₂
  · rw [norm_sub_rev, abs_sub_comm]
    exact this hr₂ hr₁ (by simpa only [min_comm, max_comm] using hbd) (le_of_not_ge h12)
  rw [min_eq_left h12, max_eq_right h12] at hbd
  have hR : 0 ≤ R := ha.trans (hr₁.1.trans (hr₁.2.trans hb))
  have hdiff_ae : (fun r ↦ ‖(cutIooL (radialMeasure n R) 0 r₁ f -
      cutIooL (radialMeasure n R) 0 r₂ f : Lp ℝ 2 (radialMeasure n R)) r‖ ^ 2) =ᵐ[
      radialMeasure n R] (Ioo r₁ r₂).indicator (fun r ↦ f r ^ 2) := by
    filter_upwards [Lp.coeFn_sub (cutIooL (radialMeasure n R) 0 r₁ f)
        (cutIooL (radialMeasure n R) 0 r₂ f), cutIooL_ae 0 r₁ f, cutIooL_ae 0 r₂ f,
      ae_radialMeasure_iff.mpr (ae_of_all _ fun _ hr ↦ hr), ae_ne_radial n R r₁]
      with r hsub h1 h2 hrI hne₁
    rw [Real.norm_eq_abs, sq_abs, hsub, Pi.sub_apply, h1, h2]
    by_cases hlt1 : r < r₁
    · simp [hrI.1, hlt1, hlt1.trans_le h12, hlt1.not_gt]
    · have hgt1 : r₁ < r := lt_of_le_of_ne (not_lt.mp hlt1) hne₁.symm
      by_cases hlt2 : r < r₂ <;> simp [hrI.1, hlt1, hlt2, hgt1]
  have hle_ae : (Ioo r₁ r₂).indicator (fun r ↦ f r ^ 2) ≤ᵐ[radialMeasure n R]
      (Ioo r₁ r₂).indicator (fun _ : ℝ ↦ C ^ 2) := hbd.mono fun r hr ↦ by
    by_cases hm : r ∈ Ioo r₁ r₂
    · simp only [indicator_of_mem hm]; exact (sq_abs (f r)).symm.trans_le
        (pow_le_pow_left₀ (abs_nonneg _) (hr hm) 2)
    · simp [hm]
  have hmeas : (radialMeasure n R).real (Ioo r₁ r₂) ≤ R ^ (n - 1) * |r₁ - r₂| := by
    rw [Measure.real_def, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12)]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (pow_nonneg hR _) (sub_nonneg.mpr h12))
      (radialMeasure_Ioo_le (ha.trans hr₁.1) h12 (hr₂.2.trans hb))
  have hint_sq : ‖cutIooL (radialMeasure n R) 0 r₁ f -
      cutIooL (radialMeasure n R) 0 r₂ f‖ ^ 2 ≤ C ^ 2 * (R ^ (n - 1) * |r₁ - r₂|) := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, MeasureTheory.integral_congr_ae hdiff_ae,
      mul_comm (C ^ 2)]
    refine ((MeasureTheory.integral_mono_ae
      ((Lp.memLp f).integrable_sq.indicator measurableSet_Ioo)
      ((integrable_const _).indicator measurableSet_Ioo) hle_ae).trans_eq ?_).trans
      (mul_le_mul_of_nonneg_right hmeas (sq_nonneg C))
    rw [integral_indicator_const _ measurableSet_Ioo, smul_eq_mul]
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact (Real.sqrt_le_sqrt hint_sq).trans_eq
    (by rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC])

private lemma continuous_cutIooL_apply {n : ℕ} {R : ℝ} (f : Lp ℝ 2 (radialMeasure n R)) :
    Continuous (fun r : ℝ ↦ cutIooL (radialMeasure n R) 0 r f) := by
  rw [continuous_iff_seqContinuous]; intro r r₀ hr
  let F : ℕ → ℝ → ℝ := fun k s ↦
    ((Ioo 0 (r k)).indicator (f : ℝ → ℝ) s - (Ioo 0 r₀).indicator (f : ℝ → ℝ) s) ^ 2
  have hnorm_eq : ∀ k, ‖cutIooL (radialMeasure n R) 0 (r k) f -
      cutIooL (radialMeasure n R) 0 r₀ f‖ ^ 2 = ∫ s, F k s ∂(radialMeasure n R) := fun k ↦ by
    rw [← Lp.integral_norm_sq_eq_norm_sq]; refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (cutIooL _ 0 (r k) f) (cutIooL _ 0 r₀ f),
      cutIooL_ae 0 (r k) f, cutIooL_ae 0 r₀ f] with s hsub h1 h2
    rw [Real.norm_eq_abs, sq_abs, hsub, Pi.sub_apply, h1, h2]
  have htend_sq : Tendsto (fun k ↦ ‖cutIooL (radialMeasure n R) 0 (r k) f -
      cutIooL (radialMeasure n R) 0 r₀ f‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [hnorm_eq]; rw [← MeasureTheory.integral_zero ℝ ℝ (μ := radialMeasure n R)]
    refine tendsto_integral_of_dominated_convergence (fun s ↦ f s ^ 2)
      (fun _ ↦ (((Lp.aestronglyMeasurable f).indicator measurableSet_Ioo).sub
        ((Lp.aestronglyMeasurable f).indicator measurableSet_Ioo)).pow 2)
      (Lp.memLp f).integrable_sq (fun k ↦ ae_of_all _ fun s ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      by_cases h1 : s ∈ Ioo 0 (r k) <;> by_cases h2 : s ∈ Ioo 0 r₀ <;> simp [F, h1, h2, sq_nonneg]
    · filter_upwards [ae_ne_radial n R r₀] with s hs
      refine tendsto_const_nhds.congr' ?_
      rcases lt_or_gt_of_ne hs with hlt | hgt
      · filter_upwards [hr (Ioi_mem_nhds hlt)] with k (hk : s < r k)
        by_cases hs0 : 0 < s <;> simp [F, hs0, hlt, hk]
      · filter_upwards [hr (Iio_mem_nhds hgt)] with k hk
        simp [F, not_lt.mpr hk.le, not_lt.mpr hgt.le]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp htend_sq)

private lemma isLittleO_of_le_sqrt_abs {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {T : E → ℝ} {R : E → F} {q : E} {C : ℝ}
    (hT_cont : ContinuousAt T q) (hT_der : HasFDerivAt T (fderiv ℝ T q) q)
    (hbd : ∀ᶠ q' in 𝓝 q, ‖R q'‖ ≤ C * Real.sqrt |T q' - T q| * |T q' - T q|) :
    R =o[𝓝 q] fun q' ↦ q' - q := by
  have hc : Continuous fun x : ℝ ↦ Real.sqrt |x - T q| := by fun_prop
  have h1 : (fun q' ↦ Real.sqrt |T q' - T q|) =o[𝓝 q] fun _ ↦ (1 : ℝ) := by
    rw [Asymptotics.isLittleO_one_iff]
    simpa [Function.comp_def] using (hc.continuousAt (x := T q)).tendsto.comp hT_cont
  have h2 : (fun q' ↦ |T q' - T q|) =O[𝓝 q] fun q' ↦ ‖q' - q‖ := by
    simpa [Real.norm_eq_abs] using hT_der.isBigO_sub.norm_left
  refine (Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩).trans_isLittleO
    (by simpa using (h1.mul_isBigO h2).norm_right)
  filter_upwards [hbd] with q' hq'
  simpa [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc] using hq'

private lemma norm_radialDerivL_le_const {n : ℕ} {R : ℝ} (hn : 1 ≤ n) (u : RadialH10 n R) :
    ‖radialDerivL n R hn u‖ ≤ (Real.sqrt (sphereArea n))⁻¹ * ‖u‖ := by
  have hspos := sphereArea_pos hn
  have h1 : (Real.sqrt (sphereArea n) * ‖radialDerivL n R hn u‖) ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hspos.le, norm_sq_radialH10_eq_1d hn u]
    nlinarith [sq_nonneg ‖radialValL n R hn u‖]
  simpa [← le_div_iff₀' (Real.sqrt_pos.mpr hspos), div_eq_inv_mul] using
    le_of_sq_le_sq h1 (norm_nonneg _)

/-- Left-cut square `1_{(0, T_{j,m}(q))} · E_m(·; q)² ∈ L²_w(0, R)` for `n ∈ {2, 3}`. -/
def cutLeft {n : ℕ} {R : ℝ} (hn : 2 ≤ n) (hR : 0 < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (m : ℕ) (j : Fin (m - 1)) :
    Lp ℝ 2 (radialMeasure n R) → Lp ℝ 2 (radialMeasure n R) := fun q ↦
  cutIooL (radialMeasure n R) 0 (nodalRadius hn hR ENNReal.ofNat_ne_top hpn q m j)
    (eigSqLp2 hn hR hpn m q)

/-- Membership in `L²_w(0, R)` for the left-cut eigenfunction square. -/
theorem memLp_cutLeft {n : ℕ} {R : ℝ} (hn : 2 ≤ n) (hR : 0 < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (m : ℕ) (j : Fin (m - 1))
    (q : Lp ℝ 2 (radialMeasure n R)) :
    MemLp ((Ioo 0 (nodalRadius hn hR ENNReal.ofNat_ne_top hpn q m j)).indicator
        (fun r ↦ radialRep n R (by omega)
          (radialEigFun hn hR ENNReal.ofNat_ne_top hpn q m) r ^ 2))
      2 (radialMeasure n R) :=
  ((Lp.memLp (eigSqLp2 hn hR hpn m q)).ae_eq (eigSqLp2_ae hn hR hpn m q)).indicator
    measurableSet_Ioo.nullMeasurableSet

/-- Almost-everywhere evaluation of `cutLeft`. -/
theorem cutLeft_ae {n : ℕ} {R : ℝ} (hn : 2 ≤ n) (hR : 0 < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (m : ℕ) (j : Fin (m - 1))
    (q : Lp ℝ 2 (radialMeasure n R)) :
    (cutLeft hn hR hpn m j q : ℝ → ℝ) =ᵐ[radialMeasure n R]
      (Ioo 0 (nodalRadius hn hR ENNReal.ofNat_ne_top hpn q m j)).indicator
        (fun r ↦ radialRep n R (by omega)
          (radialEigFun hn hR ENNReal.ofNat_ne_top hpn q m) r ^ 2) := by
  rw [cutLeft]
  filter_upwards [cutIooL_ae 0 (nodalRadius hn hR ENNReal.ofNat_ne_top hpn q m j)
    (eigSqLp2 hn hR hpn m q), eigSqLp2_ae hn hR hpn m q] with r h1 h2
  rw [h1]; by_cases hmem : r ∈ Ioo 0 (nodalRadius hn hR ENNReal.ofNat_ne_top hpn q m j)
  · simp only [indicator_of_mem hmem, h2]
  · simp only [indicator_of_notMem hmem]

/-- Definitional formula for `cutLeft`. -/
theorem cutLeft_def {n : ℕ} {R : ℝ} (hn : 2 ≤ n) (hR : 0 < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (m : ℕ) (j : Fin (m - 1))
    (q : Lp ℝ 2 (radialMeasure n R)) :
    cutLeft hn hR hpn m j q = (memLp_cutLeft hn hR hpn m j q).toLp _ :=
  Lp.ext ((cutLeft_ae hn hR hpn m j q).trans (memLp_cutLeft hn hR hpn m j q).coeFn_toLp.symm)

private def cutLeftDeriv {n : ℕ} {R : ℝ} (hn : 2 ≤ n) (hR : 0 < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (m : ℕ) (j : Fin (m - 1))
    (q : Lp ℝ 2 (radialMeasure n R)) :
    Lp ℝ 2 (radialMeasure n R) →L[ℝ] Lp ℝ 2 (radialMeasure n R) :=
  (cutIooL (radialMeasure n R) 0 (nodalRadius hn hR ENNReal.ofNat_ne_top hpn q m j)).comp
    (eigSqLp2Deriv hn hR hpn m q)

private lemma hasFDerivAt_cutLeft {n : ℕ} {R : ℝ} (hn : 2 ≤ n) (hR : 0 < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (m : ℕ) (j : Fin (m - 1))
    (q : Lp ℝ 2 (radialMeasure n R)) :
    HasFDerivAt (cutLeft hn hR hpn m j) (cutLeftDeriv hn hR hpn m j q) q := by
  let T := fun q' ↦ nodalRadius hn hR ENNReal.ofNat_ne_top hpn q' m j
  let E := fun q' ↦ radialEigFun hn hR ENNReal.ofNat_ne_top hpn q' m
  let S := eigSqLp2 hn hR hpn m; let DS := eigSqLp2Deriv hn hR hpn m q
  have hT_cont := continuous_nodalRadius hn hR ENNReal.ofNat_ne_top hpn m j
  have hT_der : HasFDerivAt T (fderiv ℝ T q) q :=
    ((contDiffAt_nodalRadius hn hR _ hpn m q j).differentiableAt one_ne_zero).hasFDerivAt
  have hT₀ := nodalRadius_mem_Ioo hn hR ENNReal.ofNat_ne_top hpn q m j
  let a : ℝ := T q / 2
  have ha : 0 < a := half_pos hT₀.1; have har₀ : a < T q := half_lt_self hT₀.1
  have hU_mem : (T ⁻¹' Ioo a R) ∩ {q' | ‖E q'‖ ≤ ‖E q‖ + 1} ∈ 𝓝 q := inter_mem
    ((isOpen_Ioo.preimage hT_cont).mem_nhds ⟨har₀, hT₀.2⟩)
    ((continuous_radialEigFun hn hR _ hpn m).continuousAt.norm.eventually
      (Iic_mem_nhds (lt_add_one _)))
  let C₁ : ℝ := Real.sqrt (a ^ (n - 1))⁻¹ * (Real.sqrt (sphereArea n))⁻¹ * (‖E q‖ + 1)
  let C₂ : ℝ := C₁ ^ 2 * Real.sqrt (R ^ (n - 1))
  have hRem1 : (fun q' ↦ cutIooL (radialMeasure n R) 0 (T q) (S q' - S q - DS (q' - q)))
      =o[𝓝 q] fun q' ↦ q' - q :=
    ((cutIooL (radialMeasure n R) 0 (T q)).isBigO_comp _ _).trans_isLittleO
      (hasFDerivAt_iff_isLittleO.mp (hasFDerivAt_eigSqLp2 hn hR hpn m q))
  have hRem2_bd : ∀ᶠ q' in 𝓝 q, ‖(cutIooL (radialMeasure n R) 0 (T q') -
      cutIooL (radialMeasure n R) 0 (T q)) (S q')‖ ≤
        C₂ * Real.sqrt |T q' - T q| * |T q' - T q| := by
    filter_upwards [hU_mem] with q' hq'
    have hTq_Icc : T q ∈ Icc a R := ⟨har₀.le, hT₀.2.le⟩
    have hTq'_Icc : T q' ∈ Icc a R := Ioo_subset_Icc_self (hq'.1 : T q' ∈ Ioo a R)
    have hE_bd := (norm_radialDerivL_le_const (by omega) (E q')).trans
      (mul_le_mul_of_nonneg_left hq'.2 (inv_nonneg.mpr (Real.sqrt_nonneg _)))
    have hbd_sq : ∀ᵐ r ∂(radialMeasure n R), r ∈ Ioo (min (T q') (T q)) (max (T q') (T q)) →
        |(S q' : ℝ → ℝ) r| ≤ C₁ ^ 2 * |T q' - T q| := by
      filter_upwards [eigSqLp2_ae hn hR hpn m q'] with r hr hmem
      have hsub := abs_radialRep_sub_le (hn := by omega) ha (Icc_subset_Icc
        (le_min hTq'_Icc.1 hTq_Icc.1) (max_le hTq'_Icc.2 hTq_Icc.2)
        (Ioo_subset_Icc_self hmem)) hTq'_Icc (E q')
      have hzero : radialRep n R (by omega) (E q') (T q') = 0 :=
        (radialRep_radialEigFun_eq_zero_iff hn hR _ hpn q' (by have := j.isLt; omega)
          (nodalRadius_mem_Ioo hn hR _ hpn q' m j)).mpr ⟨j, rfl⟩
      have hr_diff : |r - T q'| ≤ |T q' - T q| := by
        rw [abs_sub_comm (T q') (T q), ← max_sub_min_eq_abs (T q') (T q), abs_le]
        exact ⟨by linarith [hmem.1, le_max_left (T q') (T q)],
          by linarith [hmem.2, min_le_left (T q') (T q)]⟩
      have htr : Real.sqrt (|r - T q'| * (a ^ (n - 1))⁻¹) ≤
          Real.sqrt (a ^ (n - 1))⁻¹ * Real.sqrt |T q' - T q| := by
        rw [← Real.sqrt_mul (inv_nonneg.mpr (pow_nonneg ha.le _)), mul_comm (a ^ (n - 1))⁻¹]
        exact Real.sqrt_le_sqrt
          (mul_le_mul_of_nonneg_right hr_diff (inv_nonneg.mpr (pow_nonneg ha.le _)))
      rw [hzero, sub_zero] at hsub
      have hrep_le : |radialRep n R (by omega) (E q') r| ≤ C₁ * Real.sqrt |T q' - T q| :=
        hsub.trans ((mul_le_mul htr hE_bd (norm_nonneg _)
          (by positivity)).trans_eq (by dsimp only [C₁]; ring))
      rw [hr, abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) hrep_le 2).trans_eq
        (by rw [mul_pow, Real.sq_sqrt (abs_nonneg _)])
    exact ((norm_cutIooL_sub_le_of_ae_bound ha.le le_rfl hTq'_Icc hTq_Icc
      (mul_nonneg (sq_nonneg C₁) (abs_nonneg _)) (S q') hbd_sq).trans_eq
      (by rw [Real.sqrt_mul (pow_nonneg hR.le _)]; dsimp only [C₂]; ring))
  rw [hasFDerivAt_iff_isLittleO]
  refine (hRem1.add (isLittleO_of_le_sqrt_abs hT_cont.continuousAt hT_der hRem2_bd)).congr'
    (Eventually.of_forall fun q' ↦ ?_) EventuallyEq.rfl
  simp only [cutLeft, cutLeftDeriv, ContinuousLinearMap.comp_apply, map_sub, sub_apply, S, DS, T]
  abel

private lemma continuous_cutLeftDeriv {n : ℕ} {R : ℝ} (hn : 2 ≤ n) (hR : 0 < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (m : ℕ) (j : Fin (m - 1)) :
    Continuous (cutLeftDeriv hn hR hpn m j) := by
  rw [continuous_iff_continuousAt]; intro q₀
  let T := fun q' ↦ nodalRadius hn hR ENNReal.ofNat_ne_top hpn q' m j
  let E := fun q' ↦ radialEigFun hn hR ENNReal.ofNat_ne_top hpn q' m
  let DS := eigSqLp2Deriv hn hR hpn m
  have hT_cont := continuous_nodalRadius hn hR ENNReal.ofNat_ne_top hpn m j
  have hT₀ := nodalRadius_mem_Ioo hn hR ENNReal.ofNat_ne_top hpn q₀ m j
  let a : ℝ := T q₀ / 2
  have ha : 0 < a := half_pos hT₀.1; have har₀ : a < T q₀ := half_lt_self hT₀.1
  let C_op : ℝ := 2 * (radialTraceConst n a R * ‖radialDerivL n R (by omega) (E q₀)‖) *
    (radialTraceConst n a R * (Real.sqrt (sphereArea n))⁻¹ * ‖fderiv ℝ E q₀‖)
  have hC_op : 0 ≤ C_op := by have := radialTraceConst_nonneg n a R; positivity
  have hterm1 : Tendsto (fun q ↦ ‖(cutIooL (radialMeasure n R) 0 (T q) -
      cutIooL (radialMeasure n R) 0 (T q₀)).comp (DS q₀)‖) (𝓝 q₀) (𝓝 0) := by
    have hc : Continuous fun q ↦ C_op * Real.sqrt (R ^ (n - 1) * |T q - T q₀|) := by fun_prop
    have ht0 : Tendsto (fun q ↦ C_op * Real.sqrt (R ^ (n - 1) * |T q - T q₀|)) (𝓝 q₀) (𝓝 0) :=
      by simpa using (hc.continuousAt (x := q₀)).tendsto
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht0
    filter_upwards [(isOpen_Ioo.preimage hT_cont).mem_nhds ⟨har₀, hT₀.2⟩] with q hq
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC_op (Real.sqrt_nonneg _))
      fun h ↦ ?_
    have hbd_ae : ∀ᵐ r ∂(radialMeasure n R), r ∈ Ioo (min (T q) (T q₀)) (max (T q) (T q₀)) →
        |(DS q₀ h : ℝ → ℝ) r| ≤ C_op * ‖h‖ := by
      filter_upwards [eigSqLp2Deriv_ae hn hR hpn m q₀ h] with r hr hr_lo
      have hrI := Ioo_subset_Ioo (le_min hq.1.le har₀.le) (max_le hq.2.le hT₀.2.le) hr_lo
      have htr : radialTraceConst n r R ≤ radialTraceConst n a R := by
        rw [radialTraceConst_def, radialTraceConst_def]
        exact Real.sqrt_le_sqrt (mul_le_mul (by linarith [hrI.1])
          (inv_anti₀ (pow_pos ha _) (pow_le_pow_left₀ ha.le hrI.1.le _))
          (inv_nonneg.mpr (pow_nonneg (ha.trans hrI.1).le _))
          (sub_nonneg.mpr (har₀.le.trans hT₀.2.le)))
      have h1 := (abs_radialRep_le (hn := by omega)
        (Ioo_subset_Ioc_self ⟨ha.trans hrI.1, hrI.2⟩) (E q₀)).trans
        (mul_le_mul_of_nonneg_right htr (norm_nonneg _))
      have h2 := (abs_radialRep_le (hn := by omega)
        (Ioo_subset_Ioc_self ⟨ha.trans hrI.1, hrI.2⟩) (fderiv ℝ E q₀ h)).trans
        (mul_le_mul htr ((norm_radialDerivL_le_const (by omega) _).trans
          (mul_le_mul_of_nonneg_left ((fderiv ℝ E q₀).le_opNorm h)
            (inv_nonneg.mpr (Real.sqrt_nonneg _)))) (norm_nonneg _)
          (radialTraceConst_nonneg n a R))
      rw [hr, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left h1 zero_le_two) h2 (abs_nonneg _)
        ?_).trans_eq (by dsimp only [C_op]; ring)
      have := radialTraceConst_nonneg n a R; positivity
    exact (norm_cutIooL_sub_le_of_ae_bound ha.le le_rfl (Ioo_subset_Icc_self hq)
      ⟨har₀.le, hT₀.2.le⟩ (mul_nonneg hC_op (norm_nonneg h)) (DS q₀ h) hbd_ae).trans_eq
      (by ring)
  have htDS : Tendsto (fun q ↦ ‖DS q - DS q₀‖) (𝓝 q₀) (𝓝 0) := by
    simpa using tendsto_iff_norm_sub_tendsto_zero.mp
      ((continuous_eigSqLp2Deriv hn hR hpn m).continuousAt (x := q₀))
  have hterm2 : Tendsto (fun q ↦ ‖(cutIooL (radialMeasure n R) 0 (T q)).comp (DS q - DS q₀)‖)
      (𝓝 q₀) (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun q ↦ ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_cutIooL_le_one _ _) (norm_nonneg _))).trans_eq
      (one_mul _)) htDS
  have hsum : Tendsto (fun q ↦ ‖(cutIooL (radialMeasure n R) 0 (T q) -
      cutIooL (radialMeasure n R) 0 (T q₀)).comp (DS q₀)‖ +
      ‖(cutIooL (radialMeasure n R) 0 (T q)).comp (DS q - DS q₀)‖) (𝓝 q₀) (𝓝 0) := by
    simpa using hterm1.add hterm2
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) hsum
  rw [show cutLeftDeriv hn hR hpn m j q - cutLeftDeriv hn hR hpn m j q₀ =
      (cutIooL (radialMeasure n R) 0 (T q) - cutIooL (radialMeasure n R) 0 (T q₀)).comp (DS q₀) +
        (cutIooL (radialMeasure n R) 0 (T q)).comp (DS q - DS q₀) by
    ext h; simp [cutLeftDeriv, T, DS]]
  exact norm_add_le _ _

/-- Global `C¹` regularity (`ContDiff ℝ 1`) of the left nodal cutoff map `cutLeft`. -/
theorem cutLeft_contDiff {n : ℕ} {R : ℝ} (hn : 2 ≤ n) (hR : 0 < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (m : ℕ) (j : Fin (m - 1)) :
    ContDiff ℝ 1 (cutLeft hn hR hpn m j) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_one_iff.mpr ⟨cutLeftDeriv hn hR hpn m j,
    Set.univ, univ_mem, (continuous_cutLeftDeriv hn hR hpn m j).continuousOn,
    fun q _ ↦ hasFDerivAt_cutLeft hn hR hpn m j q⟩

private def cutRight {n : ℕ} {R : ℝ} (hn : 2 ≤ n) (hR : 0 < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (m : ℕ) (j : Fin (m - 1)) :
    Lp ℝ 2 (radialMeasure n R) → Lp ℝ 2 (radialMeasure n R) := fun q ↦
  eigSqLp2 hn hR hpn m q - cutLeft hn hR hpn m j q

private lemma cutRight_contDiff {n : ℕ} {R : ℝ} (hn : 2 ≤ n) (hR : 0 < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (m : ℕ) (j : Fin (m - 1)) :
    ContDiff ℝ 1 (cutRight hn hR hpn m j) :=
  ((contDiff_eigSqLp2 hn hR hpn m).of_le le_top).sub (cutLeft_contDiff hn hR hpn m j)

private lemma cutRight_ae {n : ℕ} {R : ℝ} (hn : 2 ≤ n) (hR : 0 < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (m : ℕ) (j : Fin (m - 1))
    (q : Lp ℝ 2 (radialMeasure n R)) :
    (cutRight hn hR hpn m j q : ℝ → ℝ) =ᵐ[radialMeasure n R]
      (Ioo (nodalRadius hn hR ENNReal.ofNat_ne_top hpn q m j) R).indicator
        (fun r ↦ radialRep n R (by omega)
          (radialEigFun hn hR ENNReal.ofNat_ne_top hpn q m) r ^ 2) := by
  filter_upwards [Lp.coeFn_sub (eigSqLp2 hn hR hpn m q) (cutLeft hn hR hpn m j q),
    eigSqLp2_ae hn hR hpn m q, cutLeft_ae hn hR hpn m j q,
    ae_radialMeasure_iff.mpr (ae_of_all _ fun r hr ↦ hr),
    ae_ne_radial n R (nodalRadius hn hR ENNReal.ofNat_ne_top hpn q m j)]
    with r hsub h1 h2 hrI hrne
  rw [cutRight, hsub, Pi.sub_apply, h1, h2]
  rcases lt_or_gt_of_ne hrne with hlt | hgt
  · rw [indicator_of_mem (mem_Ioo.mpr ⟨hrI.1, hlt⟩),
      indicator_of_notMem (fun h ↦ hlt.not_ge (mem_Ioo.mp h).1.le), sub_self]
  · rw [indicator_of_notMem (fun h ↦ hgt.not_ge (mem_Ioo.mp h).2.le),
      indicator_of_mem (mem_Ioo.mpr ⟨hgt, hrI.2⟩), sub_zero]

/-- Global `C¹` regularity (`ContDiff ℝ 1`) of `q ↦ nodalLeftMass ... q m j` on `L²_w(0, R)`. -/
theorem nodalLeftMass_contDiff {n : ℕ} {R : ℝ} (hn : 2 ≤ n) (hR : 0 < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (m : ℕ) (j : Fin (m - 1)) :
    ContDiff ℝ 1 (fun q : Lp ℝ 2 (radialMeasure n R) ↦
      nodalLeftMass hn hR ENNReal.ofNat_ne_top hpn q m j) := by
  have heq : (fun q ↦ nodalLeftMass hn hR ENNReal.ofNat_ne_top hpn q m j) =
      fun q ↦ ⟪Lp.const 2 (radialMeasure n R) (1 : ℝ), cutLeft hn hR hpn m j q⟫_ℝ := by
    ext q
    rw [nodalLeftMass_def, L2.inner_def, ← MeasureTheory.integral_indicator measurableSet_Ioo]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 (radialMeasure n R) (1 : ℝ),
      cutLeft_ae hn hR hpn m j q] with r hc hcut
    rw [hc, Function.const_apply, RCLike.inner_apply, conj_trivial, mul_one, hcut]
  rw [heq]; exact contDiff_const.inner ℝ (cutLeft_contDiff hn hR hpn m j)

/-- Global `C¹` regularity (`ContDiff ℝ 1`) of `q ↦ nodalRightMass ... q m j` on `L²_w(0, R)`. -/
theorem nodalRightMass_contDiff {n : ℕ} {R : ℝ} (hn : 2 ≤ n) (hR : 0 < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (m : ℕ) (j : Fin (m - 1)) :
    ContDiff ℝ 1 (fun q : Lp ℝ 2 (radialMeasure n R) ↦
      nodalRightMass hn hR ENNReal.ofNat_ne_top hpn q m j) := by
  rw [show (fun q ↦ nodalRightMass hn hR ENNReal.ofNat_ne_top hpn q m j) =
      fun q ↦ 1 - nodalLeftMass hn hR ENNReal.ofNat_ne_top hpn q m j from funext fun q ↦ by
    linarith [nodalLeftMass_add_nodalRightMass hn hR ENNReal.ofNat_ne_top hpn q m j]]
  exact contDiff_const.sub (nodalLeftMass_contDiff hn hR hpn m j)

/-! ### 3. `C¹` Regularity of the Nodal Slope `E_m'(T_{j,m}(q); q)` -/

private def lp2MulToL1 (μ : Measure ℝ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ →L[ℝ] Lp ℝ 1 μ := lpMulL μ 2 2 1

private lemma lp2MulToL1_ae {μ : Measure ℝ} (f g : Lp ℝ 2 μ) :
    (lp2MulToL1 μ f g : ℝ → ℝ) =ᵐ[μ] fun r ↦ f r * g r := (memLp_mul_lp 1 f g).coeFn_toLp

private lemma volume_Ioo_sub_ac_radialMeasure {n : ℕ} {R a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ R) :
    (volume.restrict (Ioo a b)).AbsolutelyContinuous (radialMeasure n R) :=
  Measure.ae_le_iff_absolutelyContinuous.mp fun _ hs ↦ (ae_restrict_iff' measurableSet_Ioo).mpr <|
    (ae_radialMeasure_iff.mp hs).mono fun _ hr hab ↦ hr (Ioo_subset_Ioo ha hb hab)

private lemma integrableOn_radialWeight_Ioo {n : ℕ} {R a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ R)
    {g : ℝ → ℝ} (hg : Integrable g (radialMeasure n R)) :
    IntegrableOn (fun τ ↦ radialWeight n τ * g τ) (Ioo a b) volume :=
  IntegrableOn.mono_set (by simpa [radialWeight_def, smul_eq_mul] using
    (integrable_radialMeasureOn_iff (n := n) (a := 0) (b := R) le_rfl).mp hg)
    (Ioo_subset_Ioo ha hb)

private lemma memLp_weighted_Ioo_L1 {n : ℕ} {R a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ R)
    (f : Lp ℝ 1 (radialMeasure n R)) :
    MemLp (fun r ↦ radialWeight n r * f r) 1 (volume.restrict (Ioo a b)) :=
  memLp_one_iff_integrable.mpr
    (integrableOn_radialWeight_Ioo ha hb ((Lp.memLp f).integrable le_rfl))

private def radialWeightToIooL1 (n : ℕ) (R a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ R) :
    Lp ℝ 1 (radialMeasure n R) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo a b)) :=
  lpToLpCLM (fun f r ↦ radialWeight n r * f r) (memLp_weighted_Ioo_L1 ha hb)
    (fun f g ↦ by
      filter_upwards [(volume_Ioo_sub_ac_radialMeasure ha hb).ae_le (Lp.coeFn_add f g)]
        with _ hr; simp only [Pi.add_apply, hr, mul_add])
    (fun c f ↦ by
      filter_upwards [(volume_Ioo_sub_ac_radialMeasure ha hb).ae_le (Lp.coeFn_smul c f)]
        with _ hr; simp only [Pi.smul_apply, smul_eq_mul, hr]; ring)
    1 fun f ↦ by
      rw [one_mul, L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
      have hcongr : ∫ r in Ioo a b,
          ‖((memLp_weighted_Ioo_L1 ha hb f).toLp (fun r ↦ radialWeight n r * f r) : ℝ → ℝ) r‖ =
          ∫ r in Ioo a b, r ^ (n - 1) * ‖f r‖ := setIntegral_congr_ae measurableSet_Ioo <| by
        filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
            (memLp_weighted_Ioo_L1 ha hb f).coeFn_toLp] with r hr hrI
        rw [hr hrI, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (radialWeight_nonneg (ha.trans hrI.1.le)), radialWeight_def,
          Real.norm_eq_abs]
      have hint : IntegrableOn (fun r ↦ r ^ (n - 1) * ‖f r‖) (Ioo 0 R) := by
        simpa [smul_eq_mul] using (integrable_radialMeasureOn_iff (n := n) (a := 0) (b := R)
          le_rfl).mp ((Lp.memLp f).integrable le_rfl).norm
      have hnn : 0 ≤ᵐ[volume.restrict (Ioo 0 R)] fun r ↦ r ^ (n - 1) * ‖f r‖ :=
        (ae_restrict_mem measurableSet_Ioo).mono fun _ hr ↦ mul_nonneg (pow_nonneg hr.1.le _)
          (norm_nonneg _)
      refine hcongr.trans_le ((setIntegral_mono_set hint hnn
        (Eventually.of_forall (Ioo_subset_Ioo ha hb))).trans_eq ?_)
      rw [integral_radialMeasure]; simp_rw [smul_eq_mul]

private lemma radialWeightToIooL1_ae {n : ℕ} {R a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ R)
    (f : Lp ℝ 1 (radialMeasure n R)) :
    (radialWeightToIooL1 n R a b ha hb f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun r ↦ radialWeight n r * f r := (memLp_weighted_Ioo_L1 ha hb f).coeFn_toLp

private lemma norm_radialWeightToIooL1_le {n : ℕ} {R a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ R)
    (f : Lp ℝ 1 (radialMeasure n R)) : ‖radialWeightToIooL1 n R a b ha hb f‖ ≤ ‖f‖ :=
  ((radialWeightToIooL1 n R a b ha hb).le_opNorm f).trans <| mul_le_of_le_one_left (norm_nonneg _)
    (by
      dsimp only [radialWeightToIooL1, lpToLpCLM]
      exact LinearMap.mkContinuous_norm_le _ zero_le_one _)

private lemma ae_Ioo_of_ae_restrict {a b s t : ℝ} (hab : a ≤ b) (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) {f g : ℝ → ℝ} (hfg : f =ᵐ[volume.restrict (Ioo a b)] g) :
    ∀ᵐ τ ∂volume, τ ∈ uIoc s t → f τ = g τ := by
  have hsub : uIcc s t ⊆ Icc a b :=
    (uIcc_subset_uIcc (uIcc_of_le hab ▸ hs) (uIcc_of_le hab ▸ ht)).trans (uIcc_of_le hab).subset
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hfg,
    ae_iff.mpr (by simp : volume {τ : ℝ | ¬τ ≠ a} = 0),
    ae_iff.mpr (by simp : volume {τ : ℝ | ¬τ ≠ b} = 0)] with τ hτ hτa hτb hmem
  have hτ_Icc := (uIoc_subset_uIcc.trans hsub) hmem
  exact hτ ⟨lt_of_le_of_ne hτ_Icc.1 hτa.symm, lt_of_le_of_ne hτ_Icc.2 hτb⟩

private lemma intervalIntegrable_of_lp1_Ioo {a b : ℝ} (hab : a ≤ b)
    (h : Lp ℝ 1 (volume.restrict (Ioo a b))) : IntervalIntegrable (h : ℝ → ℝ) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr ((Lp.memLp h).integrable le_rfl)

private lemma continuousOn_primitive_symm_of_int {a b r₀ : ℝ} (hab : a ≤ b)
    (hr₀ : r₀ ∈ Icc a b) {g : ℝ → ℝ} (hg : IntervalIntegrable g volume a b) :
    ContinuousOn (fun s ↦ ∫ τ in s..r₀, g τ) (Icc a b) := by
  rw [show (fun s ↦ ∫ τ in s..r₀, g τ) = fun s ↦ -(∫ τ in r₀..s, g τ) from
    funext fun s ↦ intervalIntegral.integral_symm r₀ s]
  exact ContinuousOn.neg (uIcc_of_le hab ▸ intervalIntegral.continuousOn_primitive_interval' hg
    (uIcc_of_le hab ▸ hr₀))

private lemma abs_intervalIntegral_le_Ioo {s t : ℝ} {g : ℝ → ℝ} :
    |∫ τ in s..t, g τ| ≤ ∫ τ in Ioo (min s t) (max s t), |g τ| := by
  rcases le_or_gt s t with h | h
  · rw [min_eq_left h, max_eq_right h, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le h]; exact intervalIntegral.abs_integral_le_integral_abs h
  · rw [min_eq_right h.le, max_eq_left h.le, intervalIntegral.integral_symm t s, abs_neg,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h.le]
    exact intervalIntegral.abs_integral_le_integral_abs h.le

private lemma abs_intervalIntegral_le_lp1_norm {a b s r₀ : ℝ} (hs : s ∈ Icc a b)
    (hr₀ : r₀ ∈ Icc a b) (h : Lp ℝ 1 (volume.restrict (Ioo a b))) :
    |∫ τ in s..r₀, (h : ℝ → ℝ) τ| ≤ ‖h‖ :=
  abs_intervalIntegral_le_Ioo.trans <| (setIntegral_mono_set
    ((Lp.memLp h).integrable le_rfl).abs (ae_of_all _ fun _ ↦ abs_nonneg _)
    (Eventually.of_forall (Ioo_subset_Ioo (le_min hs.1 hr₀.1) (max_le hs.2 hr₀.2)))).trans_eq
    (by rw [L1.norm_eq_integral_norm]; simp_rw [Real.norm_eq_abs])

private def iteratedIntL1 (a b r₀ : ℝ) (hab : a ≤ b) (hr₀ : r₀ ∈ Icc a b) :
    Lp ℝ 1 (volume.restrict (Ioo a b)) →L[ℝ] ℝ :=
  let L : Lp ℝ 1 (volume.restrict (Ioo a b)) →ₗ[ℝ] ℝ :=
    { toFun := fun h ↦ ∫ s in a..b, ∫ τ in s..r₀, (h : ℝ → ℝ) τ
      map_add' := fun h₁ h₂ ↦ by
        have heq : ∀ s ∈ uIcc a b, ∫ τ in s..r₀, ((h₁ + h₂ : Lp ℝ 1 _) : ℝ → ℝ) τ =
            (∫ τ in s..r₀, (h₁ : ℝ → ℝ) τ) + ∫ τ in s..r₀, (h₂ : ℝ → ℝ) τ := fun s hs ↦ by
          have hs' : s ∈ Icc a b := uIcc_of_le hab ▸ hs
          have hsub' := uIcc_subset_uIcc (uIcc_of_le hab ▸ hs') (uIcc_of_le hab ▸ hr₀)
          rw [intervalIntegral.integral_congr_ae
            (ae_Ioo_of_ae_restrict hab hs' hr₀ (Lp.coeFn_add h₁ h₂))]
          exact intervalIntegral.integral_add ((intervalIntegrable_of_lp1_Ioo hab h₁).mono_set
            hsub') ((intervalIntegrable_of_lp1_Ioo hab h₂).mono_set hsub')
        rw [intervalIntegral.integral_congr heq]
        exact intervalIntegral.integral_add ((continuousOn_primitive_symm_of_int hab hr₀
          (intervalIntegrable_of_lp1_Ioo hab h₁)).intervalIntegrable_of_Icc hab)
          ((continuousOn_primitive_symm_of_int hab hr₀
            (intervalIntegrable_of_lp1_Ioo hab h₂)).intervalIntegrable_of_Icc hab)
      map_smul' := fun c h ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [intervalIntegral.integral_congr_ae
          (ae_Ioo_of_ae_restrict hab (uIcc_of_le hab ▸ hs) hr₀ (Lp.coeFn_smul c h))]
        simp only [Pi.smul_apply, smul_eq_mul]; exact intervalIntegral.integral_const_mul c _ }
  LinearMap.mkContinuous L (b - a) fun h ↦ by
    have hF : IntervalIntegrable (fun s ↦ ∫ τ in s..r₀, (h : ℝ → ℝ) τ) volume a b :=
      (continuousOn_primitive_symm_of_int hab hr₀
        (intervalIntegrable_of_lp1_Ioo hab h)).intervalIntegrable_of_Icc hab
    rw [Real.norm_eq_abs]; dsimp only [L]
    exact (intervalIntegral.abs_integral_le_integral_abs hab).trans <|
      ((intervalIntegral.integral_mono_on hab hF.abs intervalIntegrable_const fun s hs ↦
        abs_intervalIntegral_le_lp1_norm hs hr₀ h).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul]))

private lemma norm_iteratedIntL1_le {a b r₀ : ℝ} (hab : a ≤ b) (hr₀ : r₀ ∈ Icc a b)
    (h : Lp ℝ 1 (volume.restrict (Ioo a b))) :
    |∫ s in a..b, ∫ τ in s..r₀, (h : ℝ → ℝ) τ| ≤ (b - a) * ‖h‖ :=
  ((iteratedIntL1 a b r₀ hab hr₀).le_opNorm h).trans
    (mul_le_mul_of_nonneg_right (by rw [iteratedIntL1]; exact
      LinearMap.mkContinuous_norm_le _ (sub_nonneg.mpr hab) _) (norm_nonneg _))

private lemma indicatorConstLp_L2_inner {n : ℕ} {R a b : ℝ} (f : Lp ℝ 2 (radialMeasure n R)) :
    ⟪indicatorConstLp 2 measurableSet_Ioo (measure_ne_top (radialMeasure n R) (Ioo a b)) (1 : ℝ),
        f⟫_ℝ = ∫ s in Ioo a b, f s ∂(radialMeasure n R) := by
  rw [L2.inner_def, ← MeasureTheory.integral_indicator measurableSet_Ioo]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [indicatorConstLp_coeFn (μ := radialMeasure n R) (p := 2)
      (hs := measurableSet_Ioo) (hμs := measure_ne_top _ _) (c := (1 : ℝ))] with s hs
  rw [hs, RCLike.inner_apply, conj_trivial]; by_cases h : s ∈ Ioo a b <;> simp [h]

private lemma setIntegral_radialMeasure_Ioo_eq {n : ℕ} {R a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ R)
    (g : ℝ → ℝ) :
    ∫ s in Ioo a b, g s ∂(radialMeasure n R) = ∫ s in Ioo a b, radialWeight n s * g s := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ioo, integral_radialMeasure]
  refine (setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_).trans
    (by rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr (Ioo_subset_Ioo ha hb)])
  by_cases hs : s ∈ Ioo a b <;> simp [hs, radialWeight_def, smul_eq_mul]

private lemma integral_cutDiff_inner {n : ℕ} {R r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ Ioo 0 R) (hr₂ : r₂ ∈ Ioo 0 R) (f₁ f₂ : Lp ℝ 2 (radialMeasure n R)) :
    ⟪(cutIooL (radialMeasure n R) 0 r₂ - cutIooL (radialMeasure n R) 0 r₁) f₁, f₂⟫_ℝ =
      ∫ τ in r₁..r₂, radialWeight n τ * (f₁ τ * f₂ τ) := by
  wlog h12 : r₁ ≤ r₂ generalizing r₁ r₂
  · rw [intervalIntegral.integral_symm r₂ r₁, ← this hr₂ hr₁ (le_of_not_ge h12),
      ← inner_neg_left, ← neg_apply, neg_sub]
  rw [intervalIntegral.integral_of_le h12, integral_Ioc_eq_integral_Ioo,
    ← setIntegral_radialMeasure_Ioo_eq hr₁.1.le hr₂.2.le, L2.inner_def,
    ← MeasureTheory.integral_indicator measurableSet_Ioo]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (cutIooL (radialMeasure n R) 0 r₂ f₁)
      (cutIooL (radialMeasure n R) 0 r₁ f₁), cutIooL_ae 0 r₂ f₁, cutIooL_ae 0 r₁ f₁,
    ae_radialMeasure_iff.mpr (ae_of_all _ fun _ hr ↦ hr), ae_ne_radial n R r₁]
    with τ hsub h2 h1 hrI hne1
  rw [RCLike.inner_apply, conj_trivial, mul_comm, sub_apply, hsub, Pi.sub_apply, h2, h1]
  by_cases hlt1 : τ < r₁
  · simp [hrI.1, hlt1, hlt1.trans_le h12, hlt1.not_gt]
  · have hgt1 : r₁ < τ := lt_of_le_of_ne (not_lt.mp hlt1) hne1.symm
    by_cases hlt2 : τ < r₂ <;> simp [hrI.1, hlt1, hlt2, hgt1]

private lemma continuous_cutDiff_comp {n : ℕ} {R : ℝ} {T : Lp ℝ 2 (radialMeasure n R) → ℝ}
    {T₀ : ℝ} (hT : Continuous T) {G : Lp ℝ 2 (radialMeasure n R) → Lp ℝ 2 (radialMeasure n R)}
    (hG : Continuous G) : Continuous fun q ↦
      (cutIooL (radialMeasure n R) 0 (T q) - cutIooL (radialMeasure n R) 0 T₀) (G q) := by
  rw [continuous_iff_continuousAt]; intro q₁
  simp only [sub_apply]
  refine ContinuousAt.sub ?_
    ((cutIooL (radialMeasure n R) 0 T₀).continuous.continuousAt.comp (hG.continuousAt (x := q₁)))
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have ht1 : Tendsto (fun q ↦ ‖cutIooL (radialMeasure n R) 0 (T q) (G q - G q₁)‖) (𝓝 q₁) (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun q ↦ ((cutIooL _ 0 (T q)).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_cutIooL_le_one _ _)))
      (by simpa using tendsto_iff_norm_sub_tendsto_zero.mp (hG.continuousAt (x := q₁)))
  have ht2 := tendsto_iff_norm_sub_tendsto_zero.mp
    (((continuous_cutIooL_apply (G q₁)).comp hT).continuousAt (x := q₁))
  have hsum : Tendsto (fun q ↦ ‖cutIooL (radialMeasure n R) 0 (T q) (G q - G q₁)‖ +
      ‖cutIooL (radialMeasure n R) 0 (T q) (G q₁) -
        cutIooL (radialMeasure n R) 0 (T q₁) (G q₁)‖) (𝓝 q₁) (𝓝 0) := by
    simpa using ht1.add ht2
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) hsum
  have heq : cutIooL (radialMeasure n R) 0 (T q) (G q) -
      cutIooL (radialMeasure n R) 0 (T q₁) (G q₁) =
      cutIooL (radialMeasure n R) 0 (T q) (G q - G q₁) +
        (cutIooL (radialMeasure n R) 0 (T q) (G q₁) -
          cutIooL (radialMeasure n R) 0 (T q₁) (G q₁)) := by rw [map_sub]; abel
  rw [heq]; exact norm_add_le _ _

private lemma setIntegral_Ioo_abs_le_sqrt_mul_norm {n : ℕ} {R t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht₁R : t₁ ≤ R) (ht₂R : t₂ ≤ R)
    (f : Lp ℝ 2 (radialMeasure n R)) :
    ∫ τ in Ioo (min t₁ t₂) (max t₁ t₂), |f τ| ∂(radialMeasure n R) ≤
      Real.sqrt (R ^ (n - 1) * |t₂ - t₁|) * ‖f‖ := by
  let lo := min t₁ t₂; let hi := max t₁ t₂
  let chi := indicatorConstLp 2 measurableSet_Ioo
    (measure_ne_top (radialMeasure n R) (Ioo lo hi)) (1 : ℝ)
  have hmeas_r : (radialMeasure n R).real (Ioo lo hi) ≤ R ^ (n - 1) * |t₂ - t₁| := by
    rw [← max_sub_min_eq_abs t₁ t₂, Measure.real_def]
    exact ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (pow_nonneg (ht₁.trans ht₁R) _) (sub_nonneg.mpr min_le_max))
      (radialMeasure_Ioo_le (le_min ht₁ ht₂) min_le_max (max_le ht₁R ht₂R))
  have hchi_norm : ‖chi‖ ≤ Real.sqrt (R ^ (n - 1) * |t₂ - t₁|) := by
    have h1 := MeasureTheory.norm_indicatorConstLp_le (μ := radialMeasure n R) (s := Ioo lo hi)
      (p := 2) (hs := measurableSet_Ioo) (hμs := measure_ne_top _ _) (c := (1 : ℝ))
    rw [Real.norm_of_nonneg zero_le_one, one_mul, ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow] at h1
    exact h1.trans (Real.sqrt_le_sqrt hmeas_r)
  have heq_in : ∫ τ in Ioo lo hi, |f τ| ∂(radialMeasure n R) =
      ⟪chi, (Lp.memLp f).norm.toLp (fun τ ↦ ‖f τ‖)⟫_ℝ := by
    rw [indicatorConstLp_L2_inner]; refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(Lp.memLp f).norm.coeFn_toLp] with τ hτ _; rw [hτ, Real.norm_eq_abs]
  rw [heq_in, show ‖f‖ = ‖(Lp.memLp f).norm.toLp (fun τ ↦ ‖f τ‖)‖ from by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable _), ← Lp.norm_def]]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hchi_norm (norm_nonneg _))

private lemma abs_intervalIntegral_weighted_mul_le {n : ℕ} {R t₁ t₂ C_E : ℝ}
    (ht₁ : t₁ ∈ Ioo 0 R) (ht₂ : t₂ ∈ Ioo 0 R) (hCE : 0 ≤ C_E)
    (F₁ F₂ : Lp ℝ 2 (radialMeasure n R))
    (hF₂ : ∀ᵐ τ ∂(volume.restrict (Ioo (min t₁ t₂) (max t₁ t₂))), |F₂ τ| ≤ C_E) :
    |∫ τ in t₁..t₂, radialWeight n τ * (F₁ τ * F₂ τ)| ≤
      C_E * Real.sqrt (R ^ (n - 1) * |t₂ - t₁|) * ‖F₁‖ := by
  have hlo0 : 0 ≤ min t₁ t₂ := le_min ht₁.1.le ht₂.1.le
  have hhiR : max t₁ t₂ ≤ R := max_le ht₁.2.le ht₂.2.le
  have hint_rad := integrableOn_radialWeight_Ioo hlo0 hhiR
    ((Lp.memLp F₁).integrable_mul (Lp.memLp F₂))
  have hint_abs :=
    integrableOn_radialWeight_Ioo hlo0 hhiR ((Lp.memLp F₁).integrable one_le_two).abs
  have hmono : ∫ τ in Ioo (min t₁ t₂) (max t₁ t₂), |radialWeight n τ * (F₁ τ * F₂ τ)| ≤
      C_E * ∫ τ in Ioo (min t₁ t₂) (max t₁ t₂), |F₁ τ| ∂(radialMeasure n R) := by
    rw [setIntegral_radialMeasure_Ioo_eq hlo0 hhiR (fun τ ↦ |F₁ τ|),
      ← MeasureTheory.integral_const_mul]
    refine setIntegral_mono_ae_restrict hint_rad.abs (hint_abs.const_mul C_E) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hF₂] with τ hτ h2
    have hw := radialWeight_nonneg (n := n) (hlo0.trans hτ.1.le)
    rw [abs_mul, abs_mul, abs_of_nonneg hw]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)) hw).trans_eq
      (by ring)
  exact abs_intervalIntegral_le_Ioo.trans <| hmono.trans <| (mul_le_mul_of_nonneg_left
    (setIntegral_Ioo_abs_le_sqrt_mul_norm ht₁.1.le ht₂.1.le ht₁.2.le ht₂.2.le F₁) hCE).trans_eq
    (by ring)

private lemma abs_radialRep_eig_sub_node_le {n : ℕ} {R a b M_deriv : ℝ}
    (hn : 2 ≤ n) (hR : 0 < R) (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal)
    (ha : 0 < a) (hb : b < R) (hM : 0 ≤ M_deriv) (q : Lp ℝ 2 (radialMeasure n R)) (m : ℕ)
    (j : Fin (m - 1)) (hTq_ab : nodalRadius hn hR ENNReal.ofNat_ne_top hpn q m j ∈ Ioo a b)
    (hbd : ∀ r ∈ Icc a b, |radialEigDerivRep n R (by omega)
      (radialEigFun hn hR ENNReal.ofNat_ne_top hpn q m) r| ≤ M_deriv)
    {t₁ t₂ τ : ℝ} (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b)
    (hτ : τ ∈ Icc (min t₁ t₂) (max t₁ t₂))
    (hq_in : nodalRadius hn hR ENNReal.ofNat_ne_top hpn q m j ∈ ({t₁, t₂} : Set ℝ)) :
    |radialRep n R (by omega) (radialEigFun hn hR ENNReal.ofNat_ne_top hpn q m) τ| ≤
      M_deriv * |t₂ - t₁| := by
  let Tq := nodalRadius hn hR ENNReal.ofNat_ne_top hpn q m j
  let Eq := radialEigFun hn hR ENNReal.ofNat_ne_top hpn q m
  have hab : a ≤ b := (ht₁.1.trans ht₁.2).le
  have hτ_Icc := Icc_subset_Icc (le_min ht₁.1.le ht₂.1.le) (max_le ht₁.2.le ht₂.2.le) hτ
  have hsol := (isWeakRadialEigenSol_def hn hR ENNReal.ofNat_ne_top hpn q _ Eq).mp
    (isWeakRadialEigenSol_radialEigFun hn hR ENNReal.ofNat_ne_top hpn q m)
  have hzero : radialRep n R (by omega) Eq Tq = 0 :=
    (radialRep_radialEigFun_eq_zero_iff hn hR ENNReal.ofNat_ne_top hpn q
      (by have := j.isLt; omega) (nodalRadius_mem_Ioo hn hR _ hpn q m j)).mpr ⟨j, rfl⟩
  have hftc : ∫ s in τ..Tq, radialEigDerivRep n R (by omega) Eq s =
      radialRep n R (by omega) Eq Tq - radialRep n R (by omega) Eq τ := by
    simp_rw [radialEigDerivRep_apply]
    rcases le_or_gt τ Tq with hτt | htτ
    · exact hsol.integral_derivRep_eq_radialRep_sub (integrable_zero _ _ _)
        (ha.trans_le hτ_Icc.1) hτt (hTq_ab.2.le.trans hb.le)
    · rw [intervalIntegral.integral_symm, hsol.integral_derivRep_eq_radialRep_sub
        (integrable_zero _ _ _) (ha.trans_le hTq_ab.1.le) htτ.le (hτ_Icc.2.trans hb.le), neg_sub]
  have hbd_seg : ∀ s ∈ uIoc τ Tq, ‖radialEigDerivRep n R (by omega) Eq s‖ ≤ M_deriv := fun s hs ↦
    hbd s ((uIcc_subset_uIcc (uIcc_of_le hab ▸ hτ_Icc)
      (uIcc_of_le hab ▸ Ioo_subset_Icc_self hTq_ab)).trans (uIcc_of_le hab).subset
      (uIoc_subset_uIcc hs))
  have hTq_range : Tq ∈ Icc (min t₁ t₂) (max t₁ t₂) := by
    rcases hq_in with rfl | rfl <;> [exact ⟨min_le_left _ _, le_max_left _ _⟩;
      exact ⟨min_le_right _ _, le_max_right _ _⟩]
  have hτt_diff : |Tq - τ| ≤ |t₂ - t₁| := by
    rw [← max_sub_min_eq_abs t₁ t₂, abs_le]
    exact ⟨by linarith [hTq_range.1, hτ.2], by linarith [hTq_range.2, hτ.1]⟩
  rw [show |radialRep n R (by omega) Eq τ| = ‖∫ s in τ..Tq, radialEigDerivRep n R (by omega) Eq s‖
    by rw [hftc, hzero, zero_sub, Real.norm_eq_abs, abs_neg]]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hbd_seg).trans
    (mul_le_mul_of_nonneg_left hτt_diff hM)

private lemma radialWeight_contDiff (n : ℕ) : ContDiff ℝ 1 (radialWeight n) := by
  rw [show radialWeight n = fun r ↦ r ^ (n - 1) from funext (radialWeight_def n)]
  exact (contDiff_id.pow (n - 1)).of_le le_top

/-- `C¹` regularity (`ContDiffAt ℝ 1`) of `q ↦ E_m'(T_{j,m}(q); q)` on `L²_w(0, R)` (`n ∈ {2,3}`).
-/
theorem contDiffAt_one_radialEigDerivRep_nodal {n : ℕ} {R : ℝ} (hn : 2 ≤ n) (hR : 0 < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (m : ℕ) (j : Fin (m - 1))
    (q₀ : Lp ℝ 2 (radialMeasure n R)) :
    ContDiffAt ℝ 1 (fun q : Lp ℝ 2 (radialMeasure n R) ↦
      radialEigDerivRep n R (by omega) (radialEigFun hn hR ENNReal.ofNat_ne_top hpn q m)
        (nodalRadius hn hR ENNReal.ofNat_ne_top hpn q m j)) q₀ := by
  let T := fun q : Lp ℝ 2 (radialMeasure n R) ↦ nodalRadius hn hR ENNReal.ofNat_ne_top hpn q m j
  let E := fun q : Lp ℝ 2 (radialMeasure n R) ↦ radialEigFun hn hR ENNReal.ofNat_ne_top hpn q m
  let lam := fun q : Lp ℝ 2 (radialMeasure n R) ↦ radialEigval hn hR ENNReal.ofNat_ne_top hpn q m
  let T₀ : ℝ := T q₀
  have hT₀ := nodalRadius_mem_Ioo hn hR ENNReal.ofNat_ne_top hpn q₀ m j
  let a : ℝ := T₀ / 2; let b : ℝ := (T₀ + R) / 2
  have ha : 0 < a := half_pos hT₀.1; have haT₀ : a < T₀ := half_lt_self hT₀.1
  have hT₀b : T₀ < b := by dsimp only [b]; linarith [hT₀.2]
  have hb : b < R := by dsimp only [b]; linarith [hT₀.2]
  have hab : a ≤ b := (haT₀.trans hT₀b).le; have hba_pos : 0 < b - a := by linarith
  have hT₀_Icc : T₀ ∈ Icc a b := ⟨haT₀.le, hT₀b.le⟩
  have hT_cont := continuous_nodalRadius hn hR ENNReal.ofNat_ne_top hpn m j
  let U₂ : Set (Lp ℝ 2 (radialMeasure n R)) := (T ⁻¹' Ioo a b) ∩
    ({q | ‖q‖ < ‖q₀‖ + 1} ∩ ({q | |lam q| < |lam q₀| + 1} ∩ {q | ‖E q‖ < ‖E q₀‖ + 1}))
  have hU₂_open : IsOpen U₂ := (isOpen_Ioo.preimage hT_cont).inter
    ((isOpen_lt continuous_norm continuous_const).inter
      ((isOpen_lt (continuous_abs.comp (continuous_radialEigval hn hR _ hpn m))
        continuous_const).inter
        (isOpen_lt (continuous_radialEigFun hn hR _ hpn m).norm continuous_const)))
  have hU₂_mem : U₂ ∈ 𝓝 q₀ := hU₂_open.mem_nhds (by
    simp only [U₂, mem_inter_iff, mem_preimage, mem_ofPred_eq]
    exact ⟨⟨haT₀, hT₀b⟩, lt_add_one _, lt_add_one _, lt_add_one _⟩)
  let chi_ab : Lp ℝ 2 (radialMeasure n R) :=
    indicatorConstLp 2 measurableSet_Ioo (measure_ne_top (radialMeasure n R) (Ioo a b)) (1 : ℝ)
  let c1 : Lp ℝ 2 (radialMeasure n R) := Lp.const 2 (radialMeasure n R) (1 : ℝ)
  let Ψ₁ := fun q ↦ ⟪chi_ab, radialDerivL n R (by omega) (E q)⟫_ℝ
  have hΨ₁_cd : ContDiff ℝ ⊤ Ψ₁ := contDiff_const.inner ℝ
    ((radialDerivL n R (by omega)).contDiff.comp (contDiff_radialEigFun hn hR _ hpn m))
  let F₁ : Lp ℝ 2 (radialMeasure n R) → Lp ℝ 2 (radialMeasure n R) := fun q ↦ q - lam q • c1
  let F₂ := fun q ↦ radialValL n R (by omega) (E q)
  have hF₁_cd : ContDiff ℝ ⊤ F₁ :=
    contDiff_id.sub ((contDiff_radialEigval hn hR ENNReal.ofNat_ne_top hpn m).smul contDiff_const)
  have hF₂_cd : ContDiff ℝ ⊤ F₂ :=
    (radialValL n R (by omega)).contDiff.comp (contDiff_radialEigFun hn hR _ hpn m)
  let prodIoo := fun q ↦
    radialWeightToIooL1 n R a b ha.le hb.le (lp2MulToL1 (radialMeasure n R) (F₁ q) (F₂ q))
  let Ψ₀ := fun q ↦ iteratedIntL1 a b T₀ hab hT₀_Icc (prodIoo q)
  have hΨ₀_cd : ContDiff ℝ ⊤ Ψ₀ := (iteratedIntL1 a b T₀ hab hT₀_Icc).contDiff.comp
    ((radialWeightToIooL1 n R a b ha.le hb.le).contDiff.comp
      ((lp2MulToL1 (radialMeasure n R)).isBoundedBilinearMap.contDiff.comp
        (hF₁_cd.prodMk hF₂_cd)))
  let g : Lp ℝ 2 (radialMeasure n R) → ℝ → ℝ := fun q τ ↦
    radialWeight n τ * ((q τ - lam q) * radialRep n R (by omega) (E q) τ)
  have hF₁_ae : ∀ q, (F₁ q : ℝ → ℝ) =ᵐ[radialMeasure n R] fun τ ↦ q τ - lam q := fun q ↦ by
    filter_upwards [Lp.coeFn_sub q (lam q • c1), Lp.coeFn_smul (lam q) c1,
      Lp.coeFn_const 2 (radialMeasure n R) (1 : ℝ)] with τ h1 h2 h3
    simp only [F₁, c1, h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3,
      Function.const_apply, mul_one]
  have hprodIoo_ae : ∀ q, (prodIoo q : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] g q := fun q ↦ by
    have hac := volume_Ioo_sub_ac_radialMeasure (n := n) ha.le hb.le
    filter_upwards [radialWeightToIooL1_ae ha.le hb.le (lp2MulToL1 _ (F₁ q) (F₂ q)),
      hac.ae_le (lp2MulToL1_ae (F₁ q) (F₂ q)), hac.ae_le (hF₁_ae q),
      hac.ae_le (radialRep_ae_eq_radialValL (hn := by omega) (E q))] with τ h1 h2 h3 h4
    dsimp only [prodIoo, F₂, g]; rw [h1, h2, h3, ← h4]
  have hsol : ∀ q, IsWeakRadialInhomSol hn hR ENNReal.ofNat_ne_top hpn q 0 (lam q) (E q) :=
    fun q ↦ (isWeakRadialEigenSol_def hn hR ENNReal.ofNat_ne_top hpn q (lam q) (E q)).mp
      (isWeakRadialEigenSol_radialEigFun hn hR ENNReal.ofNat_ne_top hpn q m)
  have hg_int : ∀ q, IntervalIntegrable (g q) volume a b := fun q ↦
    (intervalIntegrable_of_lp1_Ioo hab (prodIoo q)).congr_ae <| by
      rw [uIoc_of_le hab]; exact (ae_restrict_iff' measurableSet_Ioc).mpr
        ((ae_Ioo_of_ae_restrict hab ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ (hprodIoo_ae q)).mono
          fun τ hτ hmem ↦ hτ (uIoc_of_le hab ▸ hmem))
  have hΨ₁_eq : ∀ q, Ψ₁ q =
      ∫ s in a..b, radialWeight n s * radialEigDerivRep n R (by omega) (E q) s := fun q ↦ by
    dsimp only [Ψ₁]; rw [indicatorConstLp_L2_inner, MeasureTheory.setIntegral_congr_ae
      measurableSet_Ioo (((hsol q).derivRep_ae_eq_radialDerivL (integrable_zero _ _ _)).symm.mono
        fun s hs _ ↦ by simpa only [← radialEigDerivRep_apply] using hs),
      setIntegral_radialMeasure_Ioo_eq ha.le hb.le, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hab]
  have hΨ₀_eq : ∀ q, Ψ₀ q = ∫ s in a..b, ∫ τ in s..T₀, g q τ := fun q ↦
    intervalIntegral.integral_congr fun s hs ↦ intervalIntegral.integral_congr_ae
      (ae_Ioo_of_ae_restrict hab (uIcc_of_le hab ▸ hs) hT₀_Icc (hprodIoo_ae q))
  let Φ : Lp ℝ 2 (radialMeasure n R) → ℝ := fun q ↦
    ⟪(cutIooL (radialMeasure n R) 0 (T q) - cutIooL (radialMeasure n R) 0 T₀) (F₁ q), F₂ q⟫_ℝ
  have hΦ_eq : ∀ q ∈ U₂, Φ q = ∫ τ in T₀..(T q), g q τ := fun q hq ↦ by
    dsimp only [Φ]
    rw [integral_cutDiff_inner hT₀ (nodalRadius_mem_Ioo hn hR _ hpn q m j) (F₁ q) (F₂ q)]
    refine intervalIntegral.integral_congr_ae (ae_Ioo_of_ae_restrict hab hT₀_Icc
      (Ioo_subset_Icc_self (hq.1 : T q ∈ Ioo a b)) ?_)
    have hac := volume_Ioo_sub_ac_radialMeasure (n := n) ha.le hb.le
    filter_upwards [hac.ae_le (hF₁_ae q),
      hac.ae_le (radialRep_ae_eq_radialValL (hn := by omega) (E q))] with τ h1 h2
    dsimp only [F₂, g]; rw [h1, ← h2]
  have hrel : ∀ q ∈ U₂, ∀ r ∈ Icc a b, (b - a) * radialWeight n r *
      radialEigDerivRep n R (by omega) (E q) r = Ψ₁ q + ∫ s in a..b, ∫ τ in s..r, g q τ := by
    intro q _ r hr
    have hw_eq : ∀ s ∈ Icc a b, radialWeight n r * radialEigDerivRep n R (by omega) (E q) r =
        radialWeight n s * radialEigDerivRep n R (by omega) (E q) s + ∫ τ in s..r, g q τ :=
      fun s hs ↦ by
        have hsub := (hsol q).weighted_derivRep_sub_eq_integral (integrable_zero _ _ _)
          ⟨ha.trans_le hs.1, hs.2.trans hb.le⟩ ⟨ha.trans_le hr.1, hr.2.trans hb.le⟩
        simp only [Pi.zero_apply, sub_zero, radialEigDerivRep_apply] at hsub ⊢; linarith [hsub]
    have hcont_left : ContinuousOn
        (fun s ↦ radialWeight n s * radialEigDerivRep n R (by omega) (E q) s) (Icc a b) :=
      (radialWeight_contDiff n).continuous.continuousOn.mul
        ((isWeakRadialEigenSol_radialEigFun hn hR ENNReal.ofNat_ne_top hpn q
          m).continuousOn_derivRep.mono fun s (hs : s ∈ Icc a b) ↦
            ⟨ha.trans_le hs.1, hs.2.trans hb.le⟩)
    rw [show (b - a) * radialWeight n r * radialEigDerivRep n R (by omega) (E q) r =
        ∫ _ in a..b, radialWeight n r * radialEigDerivRep n R (by omega) (E q) r by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring,
      intervalIntegral.integral_congr fun s hs ↦ hw_eq s (uIcc_of_le hab ▸ hs),
      intervalIntegral.integral_add (hcont_left.intervalIntegrable_of_Icc hab)
        ((continuousOn_primitive_symm_of_int hab hr (hg_int q)).intervalIntegrable_of_Icc hab),
      hΨ₁_eq q]
  have hrel_nodal : ∀ q ∈ U₂, (b - a) * radialWeight n (T q) *
      radialEigDerivRep n R (by omega) (E q) (T q) = Ψ₁ q + Ψ₀ q + (b - a) * Φ q := fun q hq ↦ by
    have hsplit_in : ∀ s ∈ uIcc a b, ∫ τ in s..(T q), g q τ =
        (∫ τ in s..T₀, g q τ) + ∫ τ in T₀..(T q), g q τ := fun s hs ↦
      (intervalIntegral.integral_add_adjacent_intervals
        ((hg_int q).mono_set (uIcc_subset_uIcc (uIcc_of_le hab ▸ hs) (uIcc_of_le hab ▸ hT₀_Icc)))
        ((hg_int q).mono_set (uIcc_subset_uIcc (uIcc_of_le hab ▸ hT₀_Icc)
          (uIcc_of_le hab ▸ Ioo_subset_Icc_self (hq.1 : T q ∈ Ioo a b))))).symm
    rw [hrel q hq (T q) (Ioo_subset_Icc_self (hq.1 : T q ∈ Ioo a b)),
      intervalIntegral.integral_congr hsplit_in, intervalIntegral.integral_add
        ((continuousOn_primitive_symm_of_int hab hT₀_Icc
          (hg_int q)).intervalIntegrable_of_Icc hab)
        intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, ← hΨ₀_eq q,
      ← hΦ_eq q hq]; ring
  let M_F1 : ℝ := (‖q₀‖ + 1) + (|lam q₀| + 1) * ‖c1‖
  have hF1_bd_all : ∀ q ∈ U₂, ‖F₁ q‖ ≤ M_F1 := fun q hq ↦
    (norm_sub_le q (lam q • c1)).trans <| by
      rw [norm_smul, Real.norm_eq_abs]; dsimp only [M_F1]; gcongr; exacts [hq.2.1.le, hq.2.2.1.le]
  have hwa_pos : 0 < (b - a) * radialWeight n a := mul_pos hba_pos (radialWeight_pos ha)
  let M_deriv : ℝ := ((b - a) * radialWeight n a)⁻¹ *
    (‖chi_ab‖ * ((Real.sqrt (sphereArea n))⁻¹ * (‖E q₀‖ + 1)) + (b - a) * M_F1)
  have hM_deriv_nn : 0 ≤ M_deriv := by positivity
  have hderiv_bd : ∀ q ∈ U₂, ∀ r ∈ Icc a b,
      |radialEigDerivRep n R (by omega) (E q) r| ≤ M_deriv := fun q hq r hr ↦ by
    have hΨ₁_bd : |Ψ₁ q| ≤ ‖chi_ab‖ * ((Real.sqrt (sphereArea n))⁻¹ * (‖E q₀‖ + 1)) :=
      (abs_real_inner_le_norm _ _).trans <| mul_le_mul_of_nonneg_left
        ((norm_radialDerivL_le_const (by omega) (E q)).trans
          (mul_le_mul_of_nonneg_left hq.2.2.2.le (inv_nonneg.mpr (Real.sqrt_nonneg _))))
        (norm_nonneg _)
    have hprod_bd : ‖prodIoo q‖ ≤ M_F1 :=
      (norm_radialWeightToIooL1_le ha.le hb.le _).trans <| (norm_lpMulL_le (F₁ q) (F₂ q)).trans <|
        by dsimp only [F₂]; rw [norm_radialValL_radialEigFun, mul_one]; exact hF1_bd_all q hq
    have hint_bd : |∫ s in a..b, ∫ τ in s..r, g q τ| ≤ (b - a) * M_F1 := by
      rw [show ∫ s in a..b, ∫ τ in s..r, g q τ =
          ∫ s in a..b, ∫ τ in s..r, (prodIoo q : ℝ → ℝ) τ from intervalIntegral.integral_congr
        fun s hs ↦ (intervalIntegral.integral_congr_ae
          (ae_Ioo_of_ae_restrict hab (uIcc_of_le hab ▸ hs) hr (hprodIoo_ae q))).symm]
      exact (norm_iteratedIntL1_le hab hr (prodIoo q)).trans
        (mul_le_mul_of_nonneg_left hprod_bd hba_pos.le)
    rw [le_inv_mul_iff₀ hwa_pos]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ha.le hr.1 _) hba_pos.le) (abs_nonneg _)).trans ?_
    rw [← radialWeight_def, ← abs_of_nonneg (mul_nonneg hba_pos.le
      (radialWeight_nonneg (ha.le.trans hr.1))), ← abs_mul, hrel q hq r hr]
    exact (abs_add_le _ _).trans (add_le_add hΨ₁_bd hint_bd)
  let L_diff := fun q ↦ cutIooL (radialMeasure n R) 0 (T q) - cutIooL (radialMeasure n R) 0 T₀
  let DΦ : Lp ℝ 2 (radialMeasure n R) → Lp ℝ 2 (radialMeasure n R) →L[ℝ] ℝ := fun q ↦
    (InnerProductSpace.toDual ℝ (Lp ℝ 2 (radialMeasure n R)) (L_diff q (F₂ q))).comp
      (fderiv ℝ F₁ q) +
    (InnerProductSpace.toDual ℝ (Lp ℝ 2 (radialMeasure n R)) (L_diff q (F₁ q))).comp
      (fderiv ℝ F₂ q)
  have hDΦ_cont : Continuous DΦ :=
    (((InnerProductSpace.toDual ℝ _).continuous.comp
      (continuous_cutDiff_comp hT_cont hF₂_cd.continuous)).clm_comp
      (hF₁_cd.continuous_fderiv (by simp))).add
      (((InnerProductSpace.toDual ℝ _).continuous.comp
        (continuous_cutDiff_comp hT_cont hF₁_cd.continuous)).clm_comp
        (hF₂_cd.continuous_fderiv (by simp)))
  have hΦ_der : ∀ q ∈ U₂, HasFDerivAt Φ (DΦ q) q := fun q hq ↦ by
    let Φ_fix : Lp ℝ 2 (radialMeasure n R) → ℝ := fun q' ↦ ⟪L_diff q (F₁ q'), F₂ q'⟫_ℝ
    have hFix_der : HasFDerivAt Φ_fix (DΦ q) q := by
      refine (((L_diff q).hasFDerivAt.comp q
        ((hF₁_cd.differentiable (by simp) q).hasFDerivAt)).inner ℝ
        (hF₂_cd.differentiable (by simp) q).hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun h ↦ ?_)
      simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
        ContinuousLinearMap.prod_apply]
      have hL_symm : ∀ u v, ⟪L_diff q u, v⟫_ℝ = ⟪L_diff q v, u⟫_ℝ := fun u v ↦ by
        simp only [L_diff, sub_apply, inner_sub_left]
        rw [inner_cutIooL_symm, inner_cutIooL_symm, real_inner_comm u, real_inner_comm u]
      change ⟪L_diff q (F₁ q), fderiv ℝ F₂ q h⟫_ℝ + ⟪L_diff q (fderiv ℝ F₁ q h), F₂ q⟫_ℝ =
        ⟪L_diff q (F₂ q), fderiv ℝ F₁ q h⟫_ℝ + ⟪L_diff q (F₁ q), fderiv ℝ F₂ q h⟫_ℝ
      rw [hL_symm (fderiv ℝ F₁ q h) (F₂ q), add_comm]
    have hT_der : HasFDerivAt T (fderiv ℝ T q) q :=
      ((contDiffAt_nodalRadius hn hR ENNReal.ofNat_ne_top hpn m q j).differentiableAt
        one_ne_zero).hasFDerivAt
    let C_rem : ℝ := M_deriv * Real.sqrt (R ^ (n - 1)) * M_F1
    have hRem_bd : ∀ᶠ q' in 𝓝 q,
        ‖Φ q' - Φ_fix q'‖ ≤ C_rem * Real.sqrt |T q' - T q| * |T q' - T q| := by
      filter_upwards [hU₂_open.mem_nhds hq] with q' hq'
      have hTq := nodalRadius_mem_Ioo hn hR ENNReal.ofNat_ne_top hpn q m j
      have hTq' := nodalRadius_mem_Ioo hn hR ENNReal.ofNat_ne_top hpn q' m j
      rw [show Φ q' - Φ_fix q' =
          ⟪(cutIooL (radialMeasure n R) 0 (T q') - cutIooL (radialMeasure n R) 0 (T q)) (F₁ q'),
            F₂ q'⟫_ℝ by dsimp only [Φ, Φ_fix, L_diff]; rw [← inner_sub_left]; congr 1; simp,
        integral_cutDiff_inner hTq hTq' (F₁ q') (F₂ q'), Real.norm_eq_abs]
      have hF₂_ae : ∀ᵐ τ ∂(volume.restrict (Ioo (min (T q) (T q')) (max (T q) (T q')))),
          |F₂ q' τ| ≤ M_deriv * |T q' - T q| := by
        have h2 := (ae_volume_Ioo_iff_ae_radialMeasure n R).mpr
          (radialRep_ae_eq_radialValL (hn := by omega) (E q'))
        filter_upwards [ae_restrict_mem measurableSet_Ioo,
          ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioo).mp h2)] with τ hτ h2'
        dsimp only [F₂]
        rw [← h2' (Ioo_subset_Ioo (ha.le.trans (le_min hq.1.1.le hq'.1.1.le))
          ((max_le hq.1.2.le hq'.1.2.le).trans hb.le) hτ)]
        exact abs_radialRep_eig_sub_node_le hn hR hpn ha hb hM_deriv_nn q' m j hq'.1
          (hderiv_bd q' hq') hq.1 hq'.1 (Ioo_subset_Icc_self hτ) (Set.mem_insert_of_mem _ rfl)
      exact ((abs_intervalIntegral_weighted_mul_le hTq hTq'
        (mul_nonneg hM_deriv_nn (abs_nonneg _)) (F₁ q') (F₂ q') hF₂_ae).trans
        (mul_le_mul_of_nonneg_left (hF1_bd_all q' hq') (by positivity))).trans_eq
        (by rw [Real.sqrt_mul (pow_nonneg hR.le _)]; dsimp only [C_rem]; ring)
    have hRem_o := isLittleO_of_le_sqrt_abs hT_cont.continuousAt hT_der hRem_bd
    rw [hasFDerivAt_iff_isLittleO]
    exact (hRem_o.add (hasFDerivAt_iff_isLittleO.mp hFix_der)).congr'
      (Eventually.of_forall fun q' ↦ by change _ = Φ q' - Φ_fix q - _; ring) EventuallyEq.rfl
  have hΦ_cd : ContDiffAt ℝ 1 Φ q₀ :=
    contDiffAt_one_iff.mpr ⟨DΦ, U₂, hU₂_mem, hDΦ_cont.continuousOn, hΦ_der⟩
  refine (((contDiffAt_const (c := b - a).mul ((radialWeight_contDiff n).contDiffAt.comp q₀
    (contDiffAt_nodalRadius hn hR _ hpn m q₀ j))).inv
    (mul_pos hba_pos (radialWeight_pos hT₀.1)).ne').mul
    (((hΨ₁_cd.contDiffAt.of_le le_top).add (hΨ₀_cd.contDiffAt.of_le le_top)).add
      (contDiffAt_const (c := b - a).mul hΦ_cd))).congr_of_eventuallyEq ?_
  filter_upwards [hU₂_mem] with q hq
  rw [← hrel_nodal q hq, ← mul_assoc]; dsimp only [Pi.inv_apply, Function.comp_apply]
  rw [inv_mul_cancel₀ (mul_pos hba_pos (radialWeight_pos (ha.trans hq.1.1))).ne', one_mul]

/-! ### 4. Main `C²` Regularity Theorems -/

private lemma conjTwo_nodalGradLp_eq {n : ℕ} {R : ℝ} (hn : 2 ≤ n) (hR : 0 < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (m : ℕ) (j : Fin (m - 1))
    (q : Lp ℝ 2 (radialMeasure n R)) :
    conjTwoToTwo n R (nodalGradLp hn hR ENNReal.ofNat_ne_top hpn q m j) =
      (radialWeight n (nodalRadius hn hR ENNReal.ofNat_ne_top hpn q m j) *
          radialEigDerivRep n R (by omega) (radialEigFun hn hR ENNReal.ofNat_ne_top hpn q m)
            (nodalRadius hn hR ENNReal.ofNat_ne_top hpn q m j) ^ 2)⁻¹ •
        (nodalRightMass hn hR ENNReal.ofNat_ne_top hpn q m j • cutLeft hn hR hpn m j q -
          nodalLeftMass hn hR ENNReal.ofNat_ne_top hpn q m j • cutRight hn hR hpn m j q) := by
  let T_j := nodalRadius hn hR ENNReal.ofNat_ne_top hpn q m j
  let E := radialEigFun hn hR ENNReal.ofNat_ne_top hpn q m
  let A := nodalLeftMass hn hR ENNReal.ofNat_ne_top hpn q m j
  let B := nodalRightMass hn hR ENNReal.ofNat_ne_top hpn q m j
  let cL := cutLeft hn hR hpn m j q; let cR := cutRight hn hR hpn m j q
  let denom := radialWeight n T_j * radialEigDerivRep n R (by omega) E T_j ^ 2
  refine Lp.ext ?_
  filter_upwards [conjTwoToTwo_ae n R (nodalGradLp hn hR ENNReal.ofNat_ne_top hpn q m j),
    nodalGradLp_ae hn hR ENNReal.ofNat_ne_top hpn q m j, Lp.coeFn_smul denom⁻¹ (B • cL - A • cR),
    Lp.coeFn_sub (B • cL) (A • cR), Lp.coeFn_smul B cL, Lp.coeFn_smul A cR,
    cutLeft_ae hn hR hpn m j q, cutRight_ae hn hR hpn m j q,
    ae_radialMeasure_iff.mpr (ae_of_all _ fun r hr ↦ hr), ae_ne_radial n R T_j]
    with r hc hg hsm hsub hsL hsR hL hR' hrI hrne
  rw [hc, hg, hsm, Pi.smul_apply, hsub, Pi.sub_apply, hsL, hsR, Pi.smul_apply, Pi.smul_apply,
    hL, hR', smul_eq_mul, smul_eq_mul, smul_eq_mul]
  rcases lt_or_gt_of_ne hrne with hlt | hgt
  · rw [nodalKernel_eq_left hn hR ENNReal.ofNat_ne_top hpn q m j hlt,
      indicator_of_mem (mem_Ioo.mpr ⟨hrI.1, hlt⟩),
      indicator_of_notMem (fun h ↦ hlt.not_ge (mem_Ioo.mp h).1.le)]
    change (B / denom) * radialRep n R (by omega) E r ^ 2 = _; ring
  · rw [nodalKernel_eq_right hn hR ENNReal.ofNat_ne_top hpn q m j hgt.le,
      indicator_of_notMem (fun h ↦ hgt.not_ge (mem_Ioo.mp h).2.le),
      indicator_of_mem (mem_Ioo.mpr ⟨hgt, hrI.2⟩)]
    change -(A / denom) * radialRep n R (by omega) E r ^ 2 = _; ring

/-- Local `C²` regularity (`ContDiffAt ℝ 2`) of every interior nodal radius
`q ↦ nodalRadius ... q m j` on `L²_w(0, R)` for `n ∈ {2, 3}` (`2 ≤ n`, `n / 2 < 2`). -/
theorem contDiffAt_two_nodalRadius_L2 {n : ℕ} {R : ℝ} (hn : 2 ≤ n) (hR : 0 < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (m : ℕ) (j : Fin (m - 1))
    (q₀ : Lp ℝ 2 (radialMeasure n R)) :
    ContDiffAt ℝ 2 (fun q : Lp ℝ 2 (radialMeasure n R) ↦
      nodalRadius hn hR ENNReal.ofNat_ne_top hpn q m j) q₀ := by
  rw [show (2 : WithTop ℕ∞) = (↑(1 : ℕ) + 1 : WithTop ℕ∞) by norm_num,
    contDiffAt_succ_iff_hasFDerivAt]
  let f' : Lp ℝ 2 (radialMeasure n R) → Lp ℝ 2 (radialMeasure n R) →L[ℝ] ℝ := fun q ↦
    InnerProductSpace.toDual ℝ (Lp ℝ 2 (radialMeasure n R))
      (conjTwoToTwo n R (nodalGradLp hn hR ENNReal.ofNat_ne_top hpn q m j))
  refine ⟨f', ⟨Set.univ, univ_mem, fun q _ ↦ ?_⟩,
    (InnerProductSpace.toDual ℝ _).contDiff.contDiffAt.comp q₀ ?_⟩
  · have hf := hasFDerivAt_nodalRadius hn hR ENNReal.ofNat_ne_top hpn q m j
    rwa [← toDual_conjTwoToTwo_nodalGradLp hn hR hpn q m j] at hf
  · simp_rw [conjTwo_nodalGradLp_eq hn hR hpn m j]
    have hT₀ := nodalRadius_mem_Ioo hn hR ENNReal.ofNat_ne_top hpn q₀ m j
    have hd₀ := radialEigDerivRep_ne_zero_of_eq_zero
      (isWeakRadialEigenSol_radialEigFun hn hR ENNReal.ofNat_ne_top hpn q₀ m)
      (radialEigFun_ne_zero hn hR ENNReal.ofNat_ne_top hpn q₀ m) (Ioo_subset_Ioc_self hT₀)
      ((radialRep_radialEigFun_eq_zero_iff hn hR _ hpn q₀ (by have := j.isLt; omega) hT₀).mpr
        ⟨j, rfl⟩)
    exact ((((radialWeight_contDiff n).contDiffAt.comp q₀
      (contDiffAt_nodalRadius hn hR ENNReal.ofNat_ne_top hpn m q₀ j)).mul
      ((contDiffAt_one_radialEigDerivRep_nodal hn hR hpn m j q₀).pow 2)).inv
      (mul_pos (radialWeight_pos hT₀.1) (sq_pos_of_ne_zero hd₀)).ne').smul
      (((nodalRightMass_contDiff hn hR hpn m j).contDiffAt.smul
        (cutLeft_contDiff hn hR hpn m j).contDiffAt).sub
        ((nodalLeftMass_contDiff hn hR hpn m j).contDiffAt.smul
          (cutRight_contDiff hn hR hpn m j).contDiffAt))

/-- Global `C²` regularity (`ContDiff ℝ 2`) of every interior nodal radius
`q ↦ nodalRadius ... q m j` on `L²_w(0, R)` for `n ∈ {2, 3}` (`2 ≤ n`, `n / 2 < 2`). -/
theorem contDiff_two_nodalRadius_L2 {n : ℕ} {R : ℝ} (hn : 2 ≤ n) (hR : 0 < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (m : ℕ) (j : Fin (m - 1)) :
    ContDiff ℝ 2 (fun q : Lp ℝ 2 (radialMeasure n R) ↦
      nodalRadius hn hR ENNReal.ofNat_ne_top hpn q m j) :=
  contDiff_iff_contDiffAt.mpr fun q₀ ↦ contDiffAt_two_nodalRadius_L2 hn hR hpn m j q₀

/-- Local `C²` regularity (`ContDiffAt ℝ 2`) of the second-eigenfunction nodal map
`q ↦ T_{1,2}(q)` on `L²_w(0, R)` for `n ∈ {2, 3}`. -/
theorem contDiffAt_two_nodalRadius_two_L2 {n : ℕ} {R : ℝ} (hn : 2 ≤ n) (hR : 0 < R)
    (hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal) (q₀ : Lp ℝ 2 (radialMeasure n R)) :
    ContDiffAt ℝ 2 (fun q : Lp ℝ 2 (radialMeasure n R) ↦
      nodalRadius hn hR ENNReal.ofNat_ne_top hpn q 2 ⟨0, by norm_num⟩) q₀ :=
  contDiffAt_two_nodalRadius_L2 hn hR hpn 2 ⟨0, by norm_num⟩ q₀

/-- **Sufficient `C²` regularity in the Hilbert regime**:
for `n = 2` or `n = 3` and `p = 2`, the nodal map `F(q) = T_{1,2}(q)` is `C²` (`ContDiffAt ℝ 2`
at the constant potential `c` and `ContDiffOn ℝ 2` on an open neighborhood of `c`) both on
`X = L^∞(0, R)` (`Lp ℝ ∞ (volume.restrict (Ioo 0 R))`) and on `L^∞_w(0, R)`
(`Lp ℝ ∞ (radialMeasure n R)`). -/
theorem prop_C2_sufficient {n : ℕ} {R : ℝ} (hn : n = 2 ∨ n = 3) (hR : 0 < R) (c : ℝ) :
    let hn2 : 2 ≤ n := by rcases hn with rfl | rfl <;> omega
    let hpn : (n : ℝ) / 2 < (2 : ℝ≥0∞).toReal := by rcases hn with rfl | rfl <;> norm_num
    (ContDiffAt ℝ 2 (fun q : Lp ℝ ∞ (volume.restrict (Ioo 0 R)) ↦
      nodalRadius hn2 hR ENNReal.ofNat_ne_top hpn
        (volumeLinftyToRadialLp n R 2 q) 2 ⟨0, by norm_num⟩)
      (Lp.const ∞ (volume.restrict (Ioo 0 R)) c) ∧
    ∃ U : Set (Lp ℝ ∞ (volume.restrict (Ioo 0 R))),
      IsOpen U ∧ Lp.const ∞ (volume.restrict (Ioo 0 R)) c ∈ U ∧
        ContDiffOn ℝ 2 (fun q : Lp ℝ ∞ (volume.restrict (Ioo 0 R)) ↦
          nodalRadius hn2 hR ENNReal.ofNat_ne_top hpn
            (volumeLinftyToRadialLp n R 2 q) 2 ⟨0, by norm_num⟩) U) ∧
    (ContDiffAt ℝ 2 (fun q : Lp ℝ ∞ (radialMeasure n R) ↦
      nodalRadius hn2 hR ENNReal.ofNat_ne_top hpn
        (linftyToRadialLp n R 2 q) 2 ⟨0, by norm_num⟩)
      (Lp.const ∞ (radialMeasure n R) c) ∧
    ∃ V : Set (Lp ℝ ∞ (radialMeasure n R)),
      IsOpen V ∧ Lp.const ∞ (radialMeasure n R) c ∈ V ∧
        ContDiffOn ℝ 2 (fun q : Lp ℝ ∞ (radialMeasure n R) ↦
          nodalRadius hn2 hR ENNReal.ofNat_ne_top hpn
            (linftyToRadialLp n R 2 q) 2 ⟨0, by norm_num⟩) V) := by
  intro hn2 hpn
  have hL2 := contDiff_two_nodalRadius_L2 hn2 hR hpn 2 ⟨0, by norm_num⟩
  have hvol := hL2.comp ((volumeLinftyToRadialLp n R 2).contDiff.of_le le_top)
  have hrad := hL2.comp ((linftyToRadialLp n R 2).contDiff.of_le le_top)
  exact ⟨⟨hvol.contDiffAt, Set.univ, isOpen_univ, mem_univ _, hvol.contDiffOn⟩,
    ⟨hrad.contDiffAt, Set.univ, isOpen_univ, mem_univ _, hrad.contDiffOn⟩⟩

end Papers.arxiv_2609_16481

end
