module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank K. Shukla, Gobinda Rakshit, Akshay
   S. Rane, "Projection-based approximations for eigenvalue problems of Fredholm integral
   operators with Green's kernels", arXiv:2602.16191, https://arxiv.org/abs/2602.16191. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.RieszProjection.Decomposition
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Normed.Module.Complexification

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Topology
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.IteratedDeriv.Within

/-!
# Green's Kernels, Fredholm Integral Operators, and Spectral Regularity Bootstrap

Formalizes the analytic setup for Fredholm integral operators with Green's kernels on `[0, 1]`
and the smoothness bootstrap on Riesz spectral subspaces:

* Canonical spaces `unitIcc`, `unitMeasure`, `UnitLInf`, `UnitL2`, embeddings
  `unitContToLInf`, `unitLInfToL2`, and `unitContToL2`.
* Triangular domains `omegaLower`, `omegaUpper`, piecewise kernel `greensPiecewiseKernel`, and
  `IsGreensKernel r κ₁ κ₂`.
* Within-domain partial derivatives `partialDerivWithin2D` and uniform derivative bound
  `greensKernelConst`.
* Compact Fredholm operators `fredholmContOp`, `fredholmLInfToCont`, `fredholmLInfOp`,
  `fredholmL2ToCont`, and `fredholmL2Op` (`isCompactOperator_fredholmL2Op`).
* Moving-boundary Leibniz differentiation and derivative bounds
  (`contDiffOn_fredholmContOp_of_contDiffOn`, `abs_iteratedDerivWithin_fredholmContOp_le`).
* Riesz-subspace regularity bootstrap (`exists_contDiffOn_of_mem_range_rieszProjection`).
-/

public section

open Set MeasureTheory Filter Topology
open scoped ContDiff BoundedContinuousFunction Interval ENNReal

namespace Papers.arxiv_2602_16191

/-! ### Section 1: Function spaces on `[0, 1]` and isometric embedding `C([0, 1]) →L[ℝ] L∞` -/

/-- The closed unit interval `[0, 1]`. -/
@[nolint defsWithUnderscore] abbrev unitIcc : Set ℝ := Set.Icc (0 : ℝ) 1

theorem unitIcc_def : unitIcc = Set.Icc (0 : ℝ) 1 := rfl
theorem mem_unitIcc {t : ℝ} : t ∈ unitIcc ↔ 0 ≤ t ∧ t ≤ 1 := Iff.rfl
theorem isCompact_unitIcc : IsCompact unitIcc := isCompact_Icc
theorem isClosed_unitIcc : IsClosed unitIcc := isClosed_Icc
theorem convex_unitIcc : Convex ℝ unitIcc := convex_Icc 0 1
theorem uniqueDiffOn_unitIcc : UniqueDiffOn ℝ unitIcc := uniqueDiffOn_Icc zero_lt_one

@[expose] instance : CompactSpace unitIcc := isCompact_iff_compactSpace.mp isCompact_unitIcc
@[expose] instance : Nonempty unitIcc := ⟨⟨0, by simp⟩⟩

/-- Lebesgue measure restricted to `[0, 1]`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def unitMeasure : Measure ℝ := volume.restrict unitIcc

theorem unitMeasure_def : unitMeasure = volume.restrict unitIcc := rfl

@[simp] theorem unitMeasure_univ : unitMeasure univ = 1 := by
  rw [unitMeasure_def, Measure.restrict_apply MeasurableSet.univ, univ_inter, unitIcc_def,
    Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

@[expose] instance : IsFiniteMeasure unitMeasure :=
  ⟨by rw [unitMeasure_univ]; exact ENNReal.one_lt_top⟩

/-- The real Banach space `L∞([0, 1])`. -/
@[nolint defsWithUnderscore] abbrev UnitLInf : Type := Lp ℝ ⊤ unitMeasure

private theorem ae_abs_le_norm_unitMeasure (u : UnitLInf) :
    ∀ᵐ t ∂unitMeasure, |u t| ≤ ‖u‖ := by
  have hfin : eLpNormEssSup u unitMeasure ≠ ⊤ := by
    have hlt := Lp.eLpNorm_lt_top u
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable u)] at hlt; exact hlt.ne
  filter_upwards [ae_le_eLpNormEssSup (f := u) (μ := unitMeasure)] with t ht
  rw [Real.eNorm_eq_ofReal_abs] at ht
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable u)]
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
    (ht.trans (ENNReal.ofReal_toReal hfin).ge)

private theorem continuous_unitProj (f : C(unitIcc, ℝ)) :
    Continuous (fun t : ℝ ↦ f (Set.projIcc 0 1 zero_le_one t)) :=
  f.continuous.comp continuous_projIcc

private theorem memLp_unitProj (f : C(unitIcc, ℝ)) :
    MemLp (fun t : ℝ ↦ f (Set.projIcc 0 1 zero_le_one t)) ⊤ unitMeasure :=
  memLp_top_of_bound (continuous_unitProj f).aestronglyMeasurable ‖f‖
    (ae_of_all _ fun _ ↦ ContinuousMap.norm_coe_le_norm f _)

private theorem norm_unitProj_toLp (f : C(unitIcc, ℝ)) :
    ‖(memLp_unitProj f).toLp (fun t ↦ f (Set.projIcc 0 1 zero_le_one t))‖ = ‖f‖ := by
  let g : ℝ → ℝ := fun t ↦ f (Set.projIcc 0 1 zero_le_one t)
  refine le_antisymm ?_ ?_
  · rw [Lp.norm_toLp g (memLp_unitProj f),
      eLpNorm_exponent_top (continuous_unitProj f).aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound
      (ae_of_all _ fun _ ↦ ContinuousMap.norm_coe_le_norm f _))).trans_eq
      (ENNReal.toReal_ofReal (norm_nonneg f))
  · refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x ↦
      le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.mp f.continuous x ε hε
    let a : ℝ := max 0 (x.1 - δ / 2); let b : ℝ := min 1 (x.1 + δ / 2)
    have hab : a < b := max_lt (lt_min zero_lt_one (by linarith [x.2.1, x.2.2]))
      (lt_min (by linarith [x.2.1, x.2.2]) (by linarith [x.2.1, x.2.2]))
    have hsub : Ioo a b ⊆ unitIcc := fun t ht ↦
      ⟨(le_max_left 0 _).trans ht.1.le, ht.2.le.trans (min_le_left 1 _)⟩
    have hpos : unitMeasure (Ioo a b) ≠ 0 := by
      rw [unitMeasure_def, Measure.restrict_apply measurableSet_Ioo,
        inter_eq_self_of_subset_left hsub, Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
    have hae : ∀ᵐ t ∂unitMeasure, |g t| ≤ ‖(memLp_unitProj f).toLp g‖ := by
      filter_upwards [ae_abs_le_norm_unitMeasure ((memLp_unitProj f).toLp g),
        (memLp_unitProj f).coeFn_toLp] with t ht hgt
      rw [hgt] at ht; exact ht
    obtain ⟨t, ht_ab, ht_bd⟩ : ∃ t ∈ Ioo a b, |g t| ≤ ‖(memLp_unitProj f).toLp g‖ := by
      by_contra hno; push Not at hno
      exact hpos <| le_antisymm
        ((ae_iff.mp hae) ▸ measure_mono fun t ht ↦ not_le.mpr (hno t ht)) bot_le
    have ht_dist : dist (⟨t, hsub ht_ab⟩ : unitIcc) x < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      exact ⟨by linarith [(le_max_right 0 _).trans_lt ht_ab.1],
        by linarith [ht_ab.2.trans_le (min_le_right 1 _)]⟩
    have hlt : |f ⟨t, hsub ht_ab⟩ - f x| < ε := Real.dist_eq _ _ ▸ hcont ⟨t, hsub ht_ab⟩ ht_dist
    have hgt : g t = f ⟨t, hsub ht_ab⟩ := by
      simp [g, Set.projIcc_of_mem zero_le_one (hsub ht_ab)]
    rw [hgt] at ht_bd; rw [Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (f x) (f ⟨t, hsub ht_ab⟩),
      abs_sub_comm (f x) (f ⟨t, hsub ht_ab⟩)]

/-- Isometric embedding `C([0, 1], ℝ) →L[ℝ] L∞([0, 1])`. -/
@[nolint defsWithUnderscore]
noncomputable def unitContToLInf : C(unitIcc, ℝ) →L[ℝ] UnitLInf :=
  LinearIsometry.toContinuousLinearMap
    { toFun := fun f ↦ (memLp_unitProj f).toLp (fun t ↦ f (Set.projIcc 0 1 zero_le_one t))
      map_add' := fun f g ↦ by
        ext1; refine (memLp_unitProj (f + g)).coeFn_toLp.trans ?_
        filter_upwards [(memLp_unitProj f).coeFn_toLp, (memLp_unitProj g).coeFn_toLp,
          Lp.coeFn_add ((memLp_unitProj f).toLp _) ((memLp_unitProj g).toLp _)] with t hf hg ha
        rw [ha, Pi.add_apply, hf, hg]; rfl
      map_smul' := fun c f ↦ by
        ext1; refine (memLp_unitProj (c • f)).coeFn_toLp.trans ?_
        filter_upwards [(memLp_unitProj f).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_unitProj f).toLp _)] with t hf hs
        simp only [RingHom.id_apply] at hs ⊢; rw [hs, Pi.smul_apply, hf]; rfl
      norm_map' := norm_unitProj_toLp }

/-- `unitContToLInf` is an isometry: `‖unitContToLInf f‖ = ‖f‖`. -/
@[simp] theorem norm_unitContToLInf (f : C(unitIcc, ℝ)) : ‖unitContToLInf f‖ = ‖f‖ :=
  norm_unitProj_toLp f

/-- Almost-everywhere pointwise representation of `unitContToLInf f`. -/
theorem unitContToLInf_ae_eq (f : C(unitIcc, ℝ)) :
    unitContToLInf f =ᵐ[unitMeasure] fun t ↦ f (Set.projIcc 0 1 zero_le_one t) :=
  (memLp_unitProj f).coeFn_toLp

/-- The real Hilbert/Banach space `L²([0, 1])` (`SKS-GR-ASR_v3.tex`, lines 120, 271). -/
@[nolint defsWithUnderscore] abbrev UnitL2 : Type := Lp ℝ 2 unitMeasure

private theorem memLp_two_of_memLp_top {f : ℝ → ℝ} (hf : MemLp f ⊤ unitMeasure) :
    MemLp f 2 unitMeasure :=
  hf.mono_exponent le_top

private theorem norm_toLp_two_le_of_memLp_top {f : ℝ → ℝ} (hf : MemLp f ⊤ unitMeasure) :
    ‖(memLp_two_of_memLp_top hf).toLp f‖ ≤ ‖hf.toLp f‖ := by
  rw [Lp.norm_toLp f (memLp_two_of_memLp_top hf), Lp.norm_toLp f hf]
  have hle : eLpNorm f 2 unitMeasure ≤ eLpNorm f ⊤ unitMeasure := by
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := unitMeasure) (f := f)
      (p := 2) (q := ⊤) le_top hf.aestronglyMeasurable
    simpa [unitMeasure_univ] using h1
  exact ENNReal.toReal_mono hf.eLpNorm_lt_top.ne hle

/-- Continuous inclusion `L∞([0, 1]) →L[ℝ] L²([0, 1])`. -/
@[nolint defsWithUnderscore]
noncomputable def unitLInfToL2 : UnitLInf →L[ℝ] UnitL2 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_two_of_memLp_top (Lp.memLp u)).toLp u
      map_add' := fun u v ↦ by
        ext1
        refine (memLp_two_of_memLp_top (Lp.memLp (u + v))).coeFn_toLp.trans ?_
        filter_upwards [Lp.coeFn_add u v,
          (memLp_two_of_memLp_top (Lp.memLp u)).coeFn_toLp,
          (memLp_two_of_memLp_top (Lp.memLp v)).coeFn_toLp,
          Lp.coeFn_add ((memLp_two_of_memLp_top (Lp.memLp u)).toLp u)
            ((memLp_two_of_memLp_top (Lp.memLp v)).toLp v)] with t huv hu hv hsum
        rw [hsum, Pi.add_apply, hu, hv, huv, Pi.add_apply]
      map_smul' := fun c u ↦ by
        ext1
        refine (memLp_two_of_memLp_top (Lp.memLp (c • u))).coeFn_toLp.trans ?_
        filter_upwards [Lp.coeFn_smul c u,
          (memLp_two_of_memLp_top (Lp.memLp u)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_two_of_memLp_top (Lp.memLp u)).toLp u)] with t hcu hu hsm
        simp only [RingHom.id_apply] at hsm ⊢
        rw [hsm, Pi.smul_apply, hu, hcu, Pi.smul_apply] }
    1 fun u ↦ by
      rw [one_mul]
      change ‖(memLp_two_of_memLp_top (Lp.memLp u)).toLp u‖ ≤ ‖u‖
      rw [Lp.norm_toLp _ (memLp_two_of_memLp_top (Lp.memLp u)), Lp.norm_def]
      have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := unitMeasure) (f := (u : ℝ → ℝ))
        (p := 2) (q := ⊤) le_top (Lp.aestronglyMeasurable u)
      rw [unitMeasure_univ] at hle
      simp only [ENNReal.toReal_ofNat, ENNReal.toReal_top, div_zero, sub_zero, ENNReal.one_rpow,
        mul_one] at hle
      exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top u).ne hle

theorem norm_unitLInfToL2_le (u : UnitLInf) : ‖unitLInfToL2 u‖ ≤ ‖u‖ := by
  have h : ‖unitLInfToL2‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  exact (ContinuousLinearMap.le_opNorm _ u).trans (mul_le_of_le_one_left (norm_nonneg u) h)

theorem unitLInfToL2_ae_eq (u : UnitLInf) :
    (unitLInfToL2 u : ℝ → ℝ) =ᵐ[unitMeasure] (u : ℝ → ℝ) :=
  (memLp_two_of_memLp_top (Lp.memLp u)).coeFn_toLp

/-- Continuous embedding `C([0, 1], ℝ) →L[ℝ] L²([0, 1])`. -/
@[nolint defsWithUnderscore]
noncomputable def unitContToL2 : C(unitIcc, ℝ) →L[ℝ] UnitL2 :=
  unitLInfToL2.comp unitContToLInf

theorem norm_unitContToL2_le (f : C(unitIcc, ℝ)) : ‖unitContToL2 f‖ ≤ ‖f‖ :=
  (norm_unitLInfToL2_le (unitContToLInf f)).trans_eq (norm_unitContToLInf f)

theorem unitContToL2_ae_eq (f : C(unitIcc, ℝ)) :
    (unitContToL2 f : ℝ → ℝ) =ᵐ[unitMeasure] fun t ↦ f (Set.projIcc 0 1 zero_le_one t) :=
  (unitLInfToL2_ae_eq (unitContToLInf f)).trans (unitContToLInf_ae_eq f)

theorem unitLInfToL2_unitContToLInf (f : C(unitIcc, ℝ)) :
    unitLInfToL2 (unitContToLInf f) = unitContToL2 f := by
  rw [unitContToL2, ContinuousLinearMap.comp_apply]

/-! ### Section 2: Triangular domains, piecewise Green's kernels, and regularity class -/

/-- The unit square `[0, 1] × [0, 1]`. -/
@[expose, nolint defsWithUnderscore] def omegaSquare : Set (ℝ × ℝ) := unitIcc ×ˢ unitIcc

/-- Lower triangle `Ω₁ = {(s, t) ∈ [0, 1]² : 0 ≤ t ≤ s ≤ 1}`. -/
@[expose, nolint defsWithUnderscore]
def omegaLower : Set (ℝ × ℝ) := { p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1 }

/-- Upper triangle `Ω₂ = {(s, t) ∈ [0, 1]² : 0 ≤ s ≤ t ≤ 1}`. -/
@[expose, nolint defsWithUnderscore]
def omegaUpper : Set (ℝ × ℝ) := { p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1 }

theorem omegaLower_subset_omegaSquare : omegaLower ⊆ omegaSquare := fun _ hp ↦
  ⟨⟨hp.1.trans hp.2.1, hp.2.2⟩, ⟨hp.1, hp.2.1.trans hp.2.2⟩⟩

theorem omegaUpper_subset_omegaSquare : omegaUpper ⊆ omegaSquare := fun _ hp ↦
  ⟨⟨hp.1, hp.2.1.trans hp.2.2⟩, ⟨hp.1.trans hp.2.1, hp.2.2⟩⟩

theorem isClosed_omegaLower : IsClosed omegaLower :=
  (isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le continuous_snd continuous_fst).inter
      (isClosed_le continuous_fst continuous_const))

theorem isClosed_omegaUpper : IsClosed omegaUpper :=
  (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_fst continuous_snd).inter
      (isClosed_le continuous_snd continuous_const))

theorem isCompact_omegaLower : IsCompact omegaLower :=
  (isCompact_unitIcc.prod isCompact_unitIcc).of_isClosed_subset isClosed_omegaLower
    omegaLower_subset_omegaSquare

theorem isCompact_omegaUpper : IsCompact omegaUpper :=
  (isCompact_unitIcc.prod isCompact_unitIcc).of_isClosed_subset isClosed_omegaUpper
    omegaUpper_subset_omegaSquare

theorem convex_omegaLower : Convex ℝ omegaLower := fun _ hx _ hy _ _ _ _ _ ↦ by
  simp only [omegaLower, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2.1, hy.2.1], by nlinarith [hx.2.2, hy.2.2]⟩

theorem convex_omegaUpper : Convex ℝ omegaUpper := fun _ hx _ hy _ _ _ _ _ ↦ by
  simp only [omegaUpper, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2.1, hy.2.1], by nlinarith [hx.2.2, hy.2.2]⟩

private theorem interior_omegaLower_nonempty : (interior omegaLower).Nonempty :=
  ⟨((2 : ℝ) / 3, (1 : ℝ) / 3), mem_interior.mpr ⟨Ioo (1 / 2) (3 / 4) ×ˢ Ioo (1 / 4) (1 / 2),
    fun _ hp ↦ ⟨by linarith [hp.2.1], by linarith [hp.1.1, hp.2.2], by linarith [hp.1.2]⟩,
    isOpen_Ioo.prod isOpen_Ioo, ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩⟩

private theorem interior_omegaUpper_nonempty : (interior omegaUpper).Nonempty :=
  ⟨((1 : ℝ) / 3, (2 : ℝ) / 3), mem_interior.mpr ⟨Ioo (1 / 4) (1 / 2) ×ˢ Ioo (1 / 2) (3 / 4),
    fun _ hp ↦ ⟨by linarith [hp.1.1], by linarith [hp.1.2, hp.2.1], by linarith [hp.2.2]⟩,
    isOpen_Ioo.prod isOpen_Ioo, ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩⟩

theorem uniqueDiffOn_omegaLower : UniqueDiffOn ℝ omegaLower :=
  uniqueDiffOn_convex convex_omegaLower interior_omegaLower_nonempty

theorem uniqueDiffOn_omegaUpper : UniqueDiffOn ℝ omegaUpper :=
  uniqueDiffOn_convex convex_omegaUpper interior_omegaUpper_nonempty

/-- Helper theorem `omegaLower_subset_closure_interior` shared across paper modules. -/
theorem omegaLower_subset_closure_interior :
    omegaLower ⊆ closure (interior omegaLower) := by
  rw [convex_omegaLower.closure_interior_eq_closure_of_nonempty_interior
    interior_omegaLower_nonempty, isClosed_omegaLower.closure_eq]

/-- Helper theorem `omegaUpper_subset_closure_interior` shared across paper modules. -/
theorem omegaUpper_subset_closure_interior :
    omegaUpper ⊆ closure (interior omegaUpper) := by
  rw [convex_omegaUpper.closure_interior_eq_closure_of_nonempty_interior
    interior_omegaUpper_nonempty, isClosed_omegaUpper.closure_eq]

/-- Piecewise Green's kernel defined by `κ₁` on `t ≤ s` and `κ₂` on `s < t`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def greensPiecewiseKernel (κ₁ κ₂ : ℝ × ℝ → ℝ) (s t : ℝ) : ℝ :=
  if t ≤ s then κ₁ (s, t) else κ₂ (s, t)

theorem greensPiecewiseKernel_def (κ₁ κ₂ : ℝ × ℝ → ℝ) (s t : ℝ) :
    greensPiecewiseKernel κ₁ κ₂ s t = if t ≤ s then κ₁ (s, t) else κ₂ (s, t) := rfl

theorem greensPiecewiseKernel_of_le (κ₁ κ₂ : ℝ × ℝ → ℝ) {s t : ℝ} (h : t ≤ s) :
    greensPiecewiseKernel κ₁ κ₂ s t = κ₁ (s, t) := by simp [greensPiecewiseKernel, h]

theorem greensPiecewiseKernel_of_gt (κ₁ κ₂ : ℝ × ℝ → ℝ) {s t : ℝ} (h : s < t) :
    greensPiecewiseKernel κ₁ κ₂ s t = κ₂ (s, t) := by simp [greensPiecewiseKernel, not_le.mpr h]

@[simp] theorem greensPiecewiseKernel_diag (κ₁ κ₂ : ℝ × ℝ → ℝ) (s : ℝ) :
    greensPiecewiseKernel κ₁ κ₂ s s = κ₁ (s, s) := by simp [greensPiecewiseKernel]

/-- Joint continuity of `greensPiecewiseKernel κ₁ κ₂` on `[0, 1] × [0, 1]`. -/
theorem continuousOn_greensPiecewiseKernel {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (h₁ : ContinuousOn κ₁ omegaLower) (h₂ : ContinuousOn κ₂ omegaUpper)
    (hdiag : ∀ s ∈ unitIcc, κ₁ (s, s) = κ₂ (s, s)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ greensPiecewiseKernel κ₁ κ₂ p.1 p.2) omegaSquare := by
  have hunion : omegaSquare = omegaLower ∪ omegaUpper := by
    ext ⟨s, t⟩
    exact ⟨fun ⟨hs, ht⟩ ↦ (le_total t s).imp (fun h ↦ ⟨ht.1, h, hs.2⟩) (fun h ↦ ⟨hs.1, h, ht.2⟩),
      fun h ↦ h.elim (fun hp ↦ omegaLower_subset_omegaSquare hp)
        (fun hp ↦ omegaUpper_subset_omegaSquare hp)⟩
  rw [hunion]
  refine ContinuousOn.union_of_isClosed (h₁.congr fun p hp ↦ greensPiecewiseKernel_of_le _ _ hp.2.1)
    (h₂.congr fun p hp ↦ ?_) isClosed_omegaLower isClosed_omegaUpper
  rcases eq_or_lt_of_le hp.2.1 with hst | hst
  · rw [show p = (p.1, p.1) from Prod.ext rfl hst.symm, greensPiecewiseKernel_diag,
      hdiag p.1 ⟨hp.1, hst.le.trans hp.2.2⟩]
  · exact greensPiecewiseKernel_of_gt κ₁ κ₂ hst

/-- A pair `(κ₁, κ₂)` is a `C^{2r+2}` Green's kernel if `κ₁ ∈ C^{2r+2}(Ω₁)`,
`κ₂ ∈ C^{2r+2}(Ω₂)`, and `κ₁(s, s) = κ₂(s, s)` for all `s ∈ [0, 1]`. -/
@[expose, nolint defsWithUnderscore] def IsGreensKernel (r : ℕ) (κ₁ κ₂ : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ (2 * r + 2) κ₁ omegaLower ∧
    ContDiffOn ℝ (2 * r + 2) κ₂ omegaUpper ∧
    ∀ s ∈ unitIcc, κ₁ (s, s) = κ₂ (s, s)

theorem isGreensKernel_def (r : ℕ) (κ₁ κ₂ : ℝ × ℝ → ℝ) :
    IsGreensKernel r κ₁ κ₂ ↔ ContDiffOn ℝ (2 * r + 2) κ₁ omegaLower ∧
      ContDiffOn ℝ (2 * r + 2) κ₂ omegaUpper ∧ ∀ s ∈ unitIcc, κ₁ (s, s) = κ₂ (s, s) := Iff.rfl

theorem isGreensKernel_iff (r : ℕ) (κ₁ κ₂ : ℝ × ℝ → ℝ) :
    IsGreensKernel r κ₁ κ₂ ↔ ContDiffOn ℝ (2 * r + 2) κ₁ omegaLower ∧
      ContDiffOn ℝ (2 * r + 2) κ₂ omegaUpper ∧ ∀ s ∈ unitIcc, κ₁ (s, s) = κ₂ (s, s) := Iff.rfl

theorem IsGreensKernel.mono_r {r r' : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) (hr : r' ≤ r) : IsGreensKernel r' κ₁ κ₂ :=
  have hle : ((2 * r' + 2 : ℕ) : ℕ∞ω) ≤ (2 * r + 2 : ℕ) := by
    exact_mod_cast (by omega : 2 * r' + 2 ≤ 2 * r + 2)
  ⟨hκ.1.of_le hle, hκ.2.1.of_le hle, hκ.2.2⟩

/-! ### Section 3: Within-domain partial derivatives, symmetry, and uniform bounds -/

private theorem iteratedFDerivWithin_perm_zero {S : Set (ℝ × ℝ)} (hs : UniqueDiffOn ℝ S)
    {n : ℕ} {f : ℝ × ℝ → ℝ}
    (ih : ∀ {p : ℝ × ℝ}, p ∈ S → ∀ (τ : Equiv.Perm (Fin n)) (m : Fin n → ℝ × ℝ),
      iteratedFDerivWithin ℝ n f S p (m ∘ τ) = iteratedFDerivWithin ℝ n f S p m)
    {p : ℝ × ℝ} (hp : p ∈ S) (τ : Equiv.Perm (Fin (n + 1))) (hτ0 : τ 0 = 0)
    (m : Fin (n + 1) → ℝ × ℝ) :
    iteratedFDerivWithin ℝ (n + 1) f S p (m ∘ τ) = iteratedFDerivWithin ℝ (n + 1) f S p m := by
  have hτ_succ : ∀ k : Fin n, τ k.succ ≠ 0 := fun k hk ↦
    Fin.succ_ne_zero k (τ.injective (hk.trans hτ0.symm))
  let τ' : Equiv.Perm (Fin n) :=
    { toFun := fun k ↦ (τ k.succ).pred (hτ_succ k)
      invFun := fun k ↦ (τ.symm k.succ).pred fun hk ↦
        Fin.succ_ne_zero k (by simpa [hτ0] using congrArg τ hk)
      left_inv := fun k ↦ by simp [Fin.succ_pred]
      right_inv := fun k ↦ by simp [Fin.succ_pred] }
  let Iτ := ContinuousMultilinearMap.domDomCongrₗᵢ ℝ (ℝ × ℝ) ℝ τ'
  have hL_eq : ∀ y ∈ S, (Iτ ∘ iteratedFDerivWithin ℝ n f S) y = iteratedFDerivWithin ℝ n f S y :=
    fun y hy ↦ ContinuousMultilinearMap.ext fun v ↦ by
      change (iteratedFDerivWithin ℝ n f S y) (v ∘ τ') = (iteratedFDerivWithin ℝ n f S y) v
      exact ih hy τ' v
  have hL_fderiv : Iτ (fderivWithin ℝ (iteratedFDerivWithin ℝ n f S) S p (m 0)) =
      fderivWithin ℝ (iteratedFDerivWithin ℝ n f S) S p (m 0) := by
    have hfderiv := (LinearIsometryEquiv.comp_fderivWithin Iτ (hs p hp)).symm.trans
      (fderivWithin_congr hL_eq (hL_eq p hp))
    exact congrArg (fun T ↦ T (m 0)) hfderiv
  have h0 : (m ∘ τ) 0 = m 0 := by simp [hτ0]
  have htail : Fin.tail (m ∘ τ) = Fin.tail m ∘ τ' :=
    funext fun k ↦ by simp [Fin.tail, τ', Fin.succ_pred]
  rw [iteratedFDerivWithin_succ_apply_left, iteratedFDerivWithin_succ_apply_left, h0, htail]
  exact congrArg (fun g ↦ g (Fin.tail m)) hL_fderiv

private theorem iteratedFDerivWithin_swap01 {S : Set (ℝ × ℝ)} (hs : UniqueDiffOn ℝ S)
    (hclosed : S ⊆ closure (interior S)) {n : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (n + 2) f S) {p : ℝ × ℝ} (hp : p ∈ S)
    (m : Fin (n + 2) → ℝ × ℝ) :
    iteratedFDerivWithin ℝ (n + 2) f S p (m ∘ Equiv.swap 0 1) =
      iteratedFDerivWithin ℝ (n + 2) f S p m := by
  let g := iteratedFDerivWithin ℝ n f S
  have hcd2 : ContDiffWithinAt ℝ (2 : ℕ∞ω) g S p :=
    (hf p hp).iteratedFDerivWithin_right hs (by exact_mod_cast (by omega : 2 + n ≤ n + 2)) hp
  have hsymm : IsSymmSndFDerivWithinAt ℝ g S p :=
    hcd2.isSymmSndFDerivWithinAt minSmoothness_of_isRCLikeNormedField.le hs (hclosed hp) hp
  have hsucc : ∀ v w (u : Fin n → ℝ × ℝ),
      iteratedFDerivWithin ℝ (n + 2) f S p (Fin.cons v (Fin.cons w u)) =
        fderivWithin ℝ (fderivWithin ℝ g S) S p v w u := fun v w u ↦ by
    rw [iteratedFDerivWithin_succ_apply_left, iteratedFDerivWithin_succ_eq_comp_left]
    change fderivWithin ℝ
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ ℝ × ℝ) ℝ).symm ∘
          fderivWithin ℝ g S) S p v (Fin.cons w u) = _
    rw [LinearIsometryEquiv.comp_fderivWithin _ (hs p hp)]
    simp [g]
  have hm : m = Fin.cons (m 0) (Fin.cons (m 1) (Fin.tail (Fin.tail m))) :=
    funext (Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j))
  have hm' : m ∘ Equiv.swap 0 1 = Fin.cons (m 1) (Fin.cons (m 0) (Fin.tail (Fin.tail m))) :=
    funext (Fin.cases (by simp) (Fin.cases (by simp) fun k ↦ by
      have hne0 : (k.succ.succ : Fin (n + 2)) ≠ 0 := Fin.succ_ne_zero _
      have hne1 : (k.succ.succ : Fin (n + 2)) ≠ 1 := by
        intro h; have hv := congrArg Fin.val h; simp at hv
      simp [Equiv.swap_apply_of_ne_of_ne hne0 hne1, Fin.tail]))
  rw [hm', hm, hsucc, hsucc]
  exact congrArg (fun h ↦ h (Fin.tail (Fin.tail m))) (hsymm (m 1) (m 0))

private theorem iteratedFDerivWithin_perm {S : Set (ℝ × ℝ)} (hs : UniqueDiffOn ℝ S)
    (hclosed : S ⊆ closure (interior S)) :
    ∀ (n : ℕ) {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ n f S →
      ∀ {p : ℝ × ℝ}, p ∈ S → ∀ (σ : Equiv.Perm (Fin n)) (m : Fin n → ℝ × ℝ),
        iteratedFDerivWithin ℝ n f S p (m ∘ σ) = iteratedFDerivWithin ℝ n f S p m
  | 0, _, _, _, _, σ, m => by rw [show m ∘ σ = m from funext fun i ↦ Fin.elim0 i]
  | n + 1, f, hf, p, hp, σ, m => by
    have ih : ∀ {p : ℝ × ℝ}, p ∈ S → ∀ (τ : Equiv.Perm (Fin n)) (u : Fin n → ℝ × ℝ),
        iteratedFDerivWithin ℝ n f S p (u ∘ τ) = iteratedFDerivWithin ℝ n f S p u :=
      fun hp' τ u ↦ iteratedFDerivWithin_perm hs hclosed n
        (hf.of_le (by exact_mod_cast Nat.le_succ n)) hp' τ u
    induction σ using Equiv.Perm.swap_induction_on generalizing m with
    | one => rfl
    | swap_mul σ i j hij hσ =>
      change iteratedFDerivWithin ℝ (n + 1) f S p ((m ∘ Equiv.swap i j) ∘ σ) = _
      rw [hσ (m ∘ Equiv.swap i j)]
      rcases n with _ | k
      · exact absurd (Fin.ext (by omega)) hij
      · have hzero : ∀ (τ : Equiv.Perm (Fin (k + 2))), τ 0 = 0 → ∀ u,
            iteratedFDerivWithin ℝ (k + 2) f S p (u ∘ τ) =
              iteratedFDerivWithin ℝ (k + 2) f S p u :=
          fun τ hτ u ↦ iteratedFDerivWithin_perm_zero hs ih hp τ hτ u
        have hswap0 : ∀ x : Fin (k + 2), x ≠ 0 → ∀ u,
            iteratedFDerivWithin ℝ (k + 2) f S p (u ∘ Equiv.swap 0 x) =
              iteratedFDerivWithin ℝ (k + 2) f S p u := fun x hx0 u ↦ by
          rcases eq_or_ne x 1 with rfl | hx1
          · exact iteratedFDerivWithin_swap01 hs hclosed hf hp u
          · let π : Equiv.Perm (Fin (k + 2)) := Equiv.swap 1 x
            have hπ0 : π 0 = 0 := Equiv.swap_apply_of_ne_of_ne Fin.zero_ne_one hx0.symm
            have hdecomp : Equiv.swap 0 x = π * Equiv.swap 0 1 * π := by
              ext a; simp only [Equiv.Perm.coe_mul, Function.comp_apply, π]
              by_cases ha0 : a = 0 <;> by_cases ha1 : a = 1 <;> by_cases hax : a = x <;>
                simp [Equiv.swap_apply_of_ne_of_ne, ha0, ha1, hax, hx0, hx0.symm, hx1, hx1.symm,
                  Ne.symm Fin.zero_ne_one]
            rw [hdecomp]
            change iteratedFDerivWithin ℝ (k + 2) f S p (((u ∘ π) ∘ Equiv.swap 0 1) ∘ π) = _
            rw [hzero π hπ0, iteratedFDerivWithin_swap01 hs hclosed hf hp, hzero π hπ0]
        rcases eq_or_ne i 0 with rfl | hi0
        · exact hswap0 j hij.symm m
        · rcases eq_or_ne j 0 with rfl | hj0
          · rw [Equiv.swap_comm]; exact hswap0 i hij m
          · exact hzero (Equiv.swap i j) (Equiv.swap_apply_of_ne_of_ne hi0.symm hj0.symm) m

/-- Mixed `(j, k)`-th partial derivative of `f : ℝ × ℝ → ℝ` within `S`:
`j` derivatives in the first coordinate `(1, 0)` followed by `k` derivatives in `(0, 1)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def partialDerivWithin2D (j k : ℕ) (f : ℝ × ℝ → ℝ)
    (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) : ℝ :=
  iteratedFDerivWithin ℝ (j + k) f S p
    (Fin.append (fun _ : Fin j ↦ ((1 : ℝ), (0 : ℝ))) (fun _ : Fin k ↦ ((0 : ℝ), (1 : ℝ))))

/-- Unfolding lemma for `partialDerivWithin2D`. -/
theorem partialDerivWithin2D_def (j k : ℕ) (f : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    partialDerivWithin2D j k f S p =
      iteratedFDerivWithin ℝ (j + k) f S p
        (Fin.append (fun _ : Fin j ↦ ((1 : ℝ), (0 : ℝ)))
          (fun _ : Fin k ↦ ((0 : ℝ), (1 : ℝ)))) := rfl

/-- Helper theorem `partialDerivWithin2D_continuousOn` shared across paper modules. -/
theorem partialDerivWithin2D_continuousOn {n j k : ℕ} {f : ℝ × ℝ → ℝ}
    {S : Set (ℝ × ℝ)} (hs : UniqueDiffOn ℝ S) (hf : ContDiffOn ℝ n f S) (hjk : j + k ≤ n) :
    ContinuousOn (partialDerivWithin2D j k f S) S :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (j + k) ↦ ℝ × ℝ) ℝ _).continuous.comp_continuousOn
    (hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hjk) hs)

/-- Zeroth-order `partialDerivWithin2D 0 0 f S p` equals `f p`. -/
theorem partialDerivWithin2D_zero_zero (f : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    partialDerivWithin2D 0 0 f S p = f p := by
  simp [partialDerivWithin2D_def, iteratedFDerivWithin_zero_apply]

/-- First-order second-coordinate `partialDerivWithin2D 0 1 f S p` in terms of `fderivWithin`. -/
theorem partialDerivWithin2D_zero_one {f : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hs : UniqueDiffOn ℝ S) {p : ℝ × ℝ} (hp : p ∈ S) :
    partialDerivWithin2D 0 1 f S p = fderivWithin ℝ f S p (0, 1) := by
  change iteratedFDerivWithin ℝ 1 f S p
    (Fin.append (fun _ : Fin 0 ↦ ((1 : ℝ), (0 : ℝ)))
      (fun _ : Fin 1 ↦ ((0 : ℝ), (1 : ℝ)))) = _
  rw [iteratedFDerivWithin_one_apply (hs p hp)]
  rfl

private theorem iteratedFDerivWithin_cast_eq {a b : ℕ} (h : a = b) (f : ℝ × ℝ → ℝ)
    (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) (m : Fin b → ℝ × ℝ) :
    iteratedFDerivWithin ℝ a f S p (m ∘ Fin.cast h) = iteratedFDerivWithin ℝ b f S p m := by
  subst h; rfl

private theorem append_const_apply (a b : ℕ) (x y : ℝ × ℝ) (i : Fin (a + b)) :
    Fin.append (fun _ : Fin a ↦ x) (fun _ : Fin b ↦ y) i = if i.1 < a then x else y := by
  refine Fin.addCases (fun l ↦ by simp [l.isLt]) (fun r ↦ ?_) i
  simp only [Fin.append_right, Fin.val_natAdd]; split_ifs <;> [omega; rfl]

private theorem hasFDerivWithinAt_partialDerivWithin2D {n j k : ℕ} {f : ℝ × ℝ → ℝ}
    {S : Set (ℝ × ℝ)} (hs : UniqueDiffOn ℝ S) (hclosed : S ⊆ closure (interior S))
    (hf : ContDiffOn ℝ n f S) (hjk : j + k + 1 ≤ n) {p : ℝ × ℝ} (hp : p ∈ S) :
    HasFDerivWithinAt (partialDerivWithin2D j k f S)
      ((partialDerivWithin2D (j + 1) k f S p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (partialDerivWithin2D j (k + 1) f S p) • ContinuousLinearMap.snd ℝ ℝ ℝ) S p := by
  let v : Fin (j + k) → ℝ × ℝ :=
    Fin.append (fun _ : Fin j ↦ ((1 : ℝ), (0 : ℝ))) (fun _ : Fin k ↦ ((0 : ℝ), (1 : ℝ)))
  have hdiff : DifferentiableWithinAt ℝ (iteratedFDerivWithin ℝ (j + k) f S) S p :=
    hf.differentiableOn_iteratedFDerivWithin (by exact_mod_cast hjk) hs p hp
  let eval := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (j + k) ↦ ℝ × ℝ) ℝ v
  have hfderiv : HasFDerivWithinAt (partialDerivWithin2D j k f S)
      (eval.comp (fderivWithin ℝ (iteratedFDerivWithin ℝ (j + k) f S) S p)) S p :=
    eval.hasFDerivAt.comp_hasFDerivWithinAt p hdiff.hasFDerivWithinAt
  have h10 : eval (fderivWithin ℝ (iteratedFDerivWithin ℝ (j + k) f S) S p (1, 0)) =
      partialDerivWithin2D (j + 1) k f S p := by
    have hcons := iteratedFDerivWithin_succ_apply_left (𝕜 := ℝ) (f := f) (s := S) (x := p)
      (n := j + k) (Fin.cons ((1 : ℝ), (0 : ℝ)) v)
    simp only [Fin.cons_zero, Fin.tail_cons] at hcons
    change fderivWithin ℝ (iteratedFDerivWithin ℝ (j + k) f S) S p (1, 0) v = _
    rw [← hcons, partialDerivWithin2D, ← iteratedFDerivWithin_cast_eq (Nat.succ_add j k) f S p]
    congr 1; funext i
    simp only [Function.comp_apply, append_const_apply]
    by_cases hi0 : i.1 = 0
    · have hcast : Fin.cast (Nat.succ_add j k) i = 0 := Fin.ext hi0
      rw [hcast, Fin.cons_zero]; simp [hi0]
    · let l : Fin (j + k) := ⟨i.1 - 1, by omega⟩
      have hcast : Fin.cast (Nat.succ_add j k) i = l.succ := Fin.ext (by dsimp [l]; omega)
      rw [hcast, Fin.cons_succ]
      simp only [v, append_const_apply, l]
      split_ifs <;> [rfl; omega; omega; rfl]
  have h01 : eval (fderivWithin ℝ (iteratedFDerivWithin ℝ (j + k) f S) S p (0, 1)) =
      partialDerivWithin2D j (k + 1) f S p := by
    have hcons := iteratedFDerivWithin_succ_apply_left (𝕜 := ℝ) (f := f) (s := S) (x := p)
      (n := j + k) (Fin.cons ((0 : ℝ), (1 : ℝ)) v)
    simp only [Fin.cons_zero, Fin.tail_cons] at hcons
    change fderivWithin ℝ (iteratedFDerivWithin ℝ (j + k) f S) S p (0, 1) v = _
    rw [← hcons]
    let idx : Fin (j + k + 1) := ⟨j, by omega⟩
    have hperm : Fin.cons ((0 : ℝ), (1 : ℝ)) v =
        (Fin.append (fun _ : Fin j ↦ ((1 : ℝ), (0 : ℝ)))
          (fun _ : Fin (k + 1) ↦ ((0 : ℝ), (1 : ℝ)))) ∘ Equiv.swap 0 idx := by
      funext i; refine Fin.cases (by simp [idx, append_const_apply]) (fun l ↦ ?_) i
      simp only [Function.comp_apply, Fin.cons_succ, v]
      by_cases hl : l.1 + 1 = j
      · have hidx : l.succ = idx := Fin.ext hl
        rw [hidx, Equiv.swap_apply_right]
        simp [append_const_apply, show 0 < j by omega, show l.1 < j by omega]
      · have hne0 : l.succ ≠ 0 := Fin.succ_ne_zero l
        have hnei : l.succ ≠ idx := fun h ↦ hl (congrArg Fin.val h)
        rw [Equiv.swap_apply_of_ne_of_ne hne0 hnei]
        simp only [append_const_apply, Fin.val_succ]
        split_ifs <;> [rfl; omega; omega; rfl]
    rw [hperm]
    exact iteratedFDerivWithin_perm hs hclosed (j + k + 1) (hf.of_le (by exact_mod_cast hjk)) hp
      (Equiv.swap 0 idx) _
  suffices heq : eval.comp (fderivWithin ℝ (iteratedFDerivWithin ℝ (j + k) f S) S p) =
      (partialDerivWithin2D (j + 1) k f S p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (partialDerivWithin2D j (k + 1) f S p) • ContinuousLinearMap.snd ℝ ℝ ℝ by rwa [← heq]
  refine ContinuousLinearMap.ext fun u ↦ ?_
  have hu : u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) := Prod.ext (by simp) (by simp)
  calc eval.comp (fderivWithin ℝ (iteratedFDerivWithin ℝ (j + k) f S) S p) u
      = eval (fderivWithin ℝ (iteratedFDerivWithin ℝ (j + k) f S) S p
          (u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)))) := by rw [← hu]; rfl
    _ = partialDerivWithin2D (j + 1) k f S p * u.1 +
          partialDerivWithin2D j (k + 1) f S p * u.2 := by
        rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, h10, h01,
          smul_eq_mul, smul_eq_mul]; ring
    _ = _ := by simp [smul_eq_mul]

private theorem hasDerivAt_partialDerivWithin2D_fst {n j k : ℕ} {f : ℝ × ℝ → ℝ}
    {S : Set (ℝ × ℝ)} (hs : UniqueDiffOn ℝ S) (hclosed : S ⊆ closure (interior S))
    (hf : ContDiffOn ℝ n f S) (hjk : j + k + 1 ≤ n) {a b t u : ℝ} (hu : u ∈ Ioo a b)
    (hmem : ∀ s ∈ Ioo a b, (s, t) ∈ S) :
    HasDerivAt (fun s ↦ partialDerivWithin2D j k f S (s, t))
      (partialDerivWithin2D (j + 1) k f S (u, t)) u := by
  have hcurve : HasFDerivAt (fun s : ℝ ↦ (s, t))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) u :=
    (hasFDerivAt_id u).prodMk (hasFDerivAt_const t u)
  have hfd := ((hasFDerivWithinAt_partialDerivWithin2D hs hclosed hf hjk
    (hmem u hu)).comp u hcurve.hasFDerivWithinAt hmem).hasFDerivAt (isOpen_Ioo.mem_nhds hu)
  simpa [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    smul_eq_mul] using hfd.hasDerivAt

/-- Helper theorem `hasDerivAt_partialDerivWithin2D_lower` shared across paper modules. -/
theorem hasDerivAt_partialDerivWithin2D_lower {r j k : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) (hjk : j + k + 1 ≤ 2 * r + 2)
    {t : ℝ} (ht : 0 ≤ t) {u : ℝ} (hu : u ∈ Ioo t 1) :
    HasDerivAt (fun s ↦ partialDerivWithin2D j k κ₁ omegaLower (s, t))
      (partialDerivWithin2D (j + 1) k κ₁ omegaLower (u, t)) u :=
  hasDerivAt_partialDerivWithin2D_fst uniqueDiffOn_omegaLower omegaLower_subset_closure_interior
    hκ.1 (by exact_mod_cast hjk) hu fun _ hs ↦ ⟨ht, hs.1.le, hs.2.le⟩

/-- Helper theorem `hasDerivAt_partialDerivWithin2D_upper` shared across paper modules. -/
theorem hasDerivAt_partialDerivWithin2D_upper {r j k : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) (hjk : j + k + 1 ≤ 2 * r + 2)
    {t : ℝ} (ht : t ≤ 1) {u : ℝ} (hu : u ∈ Ioo 0 t) :
    HasDerivAt (fun s ↦ partialDerivWithin2D j k κ₂ omegaUpper (s, t))
      (partialDerivWithin2D (j + 1) k κ₂ omegaUpper (u, t)) u :=
  hasDerivAt_partialDerivWithin2D_fst uniqueDiffOn_omegaUpper omegaUpper_subset_closure_interior
    hκ.2.1 (by exact_mod_cast hjk) hu fun _ hs ↦ ⟨hs.1.le, hs.2.le, ht⟩

private theorem hasDerivWithinAt_diag_partialDerivWithin2D {n j k : ℕ} {f : ℝ × ℝ → ℝ}
    {S : Set (ℝ × ℝ)} (hs : UniqueDiffOn ℝ S) (hclosed : S ⊆ closure (interior S))
    (hdiag : ∀ s ∈ unitIcc, (s, s) ∈ S) (hf : ContDiffOn ℝ n f S) (hjk : j + k + 1 ≤ n)
    {s : ℝ} (hs_mem : s ∈ unitIcc) :
    HasDerivWithinAt (fun u ↦ partialDerivWithin2D j k f S (u, u))
      (partialDerivWithin2D (j + 1) k f S (s, s) + partialDerivWithin2D j (k + 1) f S (s, s))
      unitIcc s := by
  have hfd := hasFDerivWithinAt_partialDerivWithin2D hs hclosed hf hjk (hdiag s hs_mem)
  have hg : HasDerivWithinAt (fun u : ℝ ↦ (u, u)) ((1 : ℝ), (1 : ℝ)) unitIcc s :=
    HasDerivAt.hasDerivWithinAt ((hasDerivAt_id s).prodMk (hasDerivAt_id s))
  simpa [Function.comp_def] using hfd.comp_hasDerivWithinAt (f := fun u : ℝ ↦ (u, u)) s hg hdiag

/-- Uniform upper bound on all partial derivatives of `κ₁` on `Ω₁` and `κ₂` on `Ω₂` up to
total order `2 * r + 2`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def greensKernelConst (r : ℕ) (κ₁ κ₂ : ℝ × ℝ → ℝ) : ℝ :=
  max 0 (((Finset.range (2 * r + 3) ×ˢ Finset.range (2 * r + 3)).filter
      (fun jk ↦ jk.1 + jk.2 ≤ 2 * r + 2)).sup'
    ⟨(0, 0), by simp⟩ fun jk ↦
      max (sSup ((fun p ↦ |partialDerivWithin2D jk.1 jk.2 κ₁ omegaLower p|) '' omegaLower))
        (sSup ((fun p ↦ |partialDerivWithin2D jk.1 jk.2 κ₂ omegaUpper p|) '' omegaUpper)))

theorem greensKernelConst_nonneg (r : ℕ) (κ₁ κ₂ : ℝ × ℝ → ℝ) :
    0 ≤ greensKernelConst r κ₁ κ₂ :=
  le_max_left 0 _

theorem abs_partialDerivWithin2D_le_greensKernelConst {r j k : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) (hjk : j + k ≤ 2 * r + 2) :
    (∀ p ∈ omegaLower,
        |partialDerivWithin2D j k κ₁ omegaLower p| ≤ greensKernelConst r κ₁ κ₂) ∧
      (∀ p ∈ omegaUpper,
        |partialDerivWithin2D j k κ₂ omegaUpper p| ≤ greensKernelConst r κ₁ κ₂) := by
  have h1 := (isCompact_omegaLower.image_of_continuousOn
    ((partialDerivWithin2D_continuousOn uniqueDiffOn_omegaLower hκ.1
      (by exact_mod_cast hjk)).abs)).bddAbove
  have h2 := (isCompact_omegaUpper.image_of_continuousOn
    ((partialDerivWithin2D_continuousOn uniqueDiffOn_omegaUpper hκ.2.1
      (by exact_mod_cast hjk)).abs)).bddAbove
  have hmem : (j, k) ∈ (Finset.range (2 * r + 3) ×ˢ Finset.range (2 * r + 3)).filter
      (fun jk ↦ jk.1 + jk.2 ≤ 2 * r + 2) := by
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  let F : ℕ × ℕ → ℝ := fun jk ↦
    max (sSup ((fun p ↦ |partialDerivWithin2D jk.1 jk.2 κ₁ omegaLower p|) '' omegaLower))
      (sSup ((fun p ↦ |partialDerivWithin2D jk.1 jk.2 κ₂ omegaUpper p|) '' omegaUpper))
  exact ⟨fun p hp ↦ (le_csSup h1 ⟨p, hp, rfl⟩).trans
      ((le_max_left _ _).trans ((Finset.le_sup' F hmem).trans (le_max_right 0 _))),
    fun p hp ↦ (le_csSup h2 ⟨p, hp, rfl⟩).trans
      ((le_max_right _ _).trans ((Finset.le_sup' F hmem).trans (le_max_right 0 _)))⟩

/-- Helper theorem `contDiffOn_unitIcc_succ` shared across paper modules. -/
theorem contDiffOn_unitIcc_succ {n : ℕ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f unitIcc) (hg : ContDiffOn ℝ n g unitIcc)
    (hd : ∀ x ∈ Ioo 0 1, HasDerivAt f (g x) x) :
    ContDiffOn ℝ (n + 1 : ℕ) f unitIcc := by
  refine TauCeti.contDiffOn_Icc_of_continuous_jet
    (J := fun m ↦ if m = 0 then f else iteratedDerivWithin (m - 1) g unitIcc)
    (fun _ _ ↦ rfl) (fun m hm ↦ ?_) (fun m hm x hx ↦ ?_)
  · rcases m with _ | m
    · exact hf
    · exact hg.continuousOn_iteratedDerivWithin (by exact_mod_cast (by omega : m ≤ n))
        uniqueDiffOn_unitIcc
  · rcases m with _ | m
    · exact hd x hx
    · exact hg.hasDerivAt_iteratedDerivWithin (by exact_mod_cast (by omega : m < n))
        (Icc_mem_nhds hx.1 hx.2)

/-- Helper theorem `contDiffOn_and_bound_diag_partialDeriv` shared across paper modules. -/
theorem contDiffOn_and_bound_diag_partialDeriv {n : ℕ} {f : ℝ × ℝ → ℝ}
    {S : Set (ℝ × ℝ)} (hs : UniqueDiffOn ℝ S) (hclosed : S ⊆ closure (interior S))
    (hdiag : ∀ s ∈ unitIcc, (s, s) ∈ S) (hf : ContDiffOn ℝ n f S) {C : ℝ}
    (hC : ∀ j k, j + k ≤ n → ∀ p ∈ S, |partialDerivWithin2D j k f S p| ≤ C) :
    ∀ (q j k : ℕ), j + k + q ≤ n →
      ContDiffOn ℝ q (fun s ↦ partialDerivWithin2D j k f S (s, s)) unitIcc ∧
        ∀ s ∈ unitIcc, |iteratedDerivWithin q (fun u ↦ partialDerivWithin2D j k f S (u, u))
          unitIcc s| ≤ 2 ^ q * C := by
  intro q
  induction q with
  | zero =>
    intro j k hjk
    exact ⟨contDiffOn_zero.mpr ((partialDerivWithin2D_continuousOn hs hf
      (by exact_mod_cast hjk)).comp (continuous_id.prodMk continuous_id).continuousOn hdiag),
      fun s hs_mem ↦ by
        simpa [iteratedDerivWithin_zero] using hC j k hjk (s, s) (hdiag s hs_mem)⟩
  | succ q ih =>
    intro j k hjk
    obtain ⟨hc1, hb1⟩ := ih (j + 1) k (by omega)
    obtain ⟨hc2, hb2⟩ := ih j (k + 1) (by omega)
    let g := fun s ↦ partialDerivWithin2D j k f S (s, s)
    let g' := fun s ↦
      partialDerivWithin2D (j + 1) k f S (s, s) + partialDerivWithin2D j (k + 1) f S (s, s)
    have hdiff : ∀ s ∈ unitIcc, HasDerivWithinAt g (g' s) unitIcc s := fun s hs_mem ↦
      hasDerivWithinAt_diag_partialDerivWithin2D hs hclosed hdiag hf (by omega) hs_mem
    have hc_g : ContinuousOn g unitIcc :=
      (partialDerivWithin2D_continuousOn hs hf (by exact_mod_cast (by omega : j + k ≤ n))).comp
        (continuous_id.prodMk continuous_id).continuousOn hdiag
    refine ⟨contDiffOn_unitIcc_succ hc_g (hc1.add hc2)
        (fun x hx ↦ (hdiff x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)),
      fun s hs_mem ↦ ?_⟩
    have hstep : iteratedDerivWithin (q + 1) g unitIcc s = iteratedDerivWithin q g' unitIcc s := by
      rw [iteratedDerivWithin_succ']
      exact iteratedDerivWithin_congr
        (fun u hu ↦ (hdiff u hu).derivWithin (uniqueDiffOn_unitIcc u hu)) hs_mem
    have hadd : iteratedDerivWithin q g' unitIcc s =
        iteratedDerivWithin q (fun u ↦ partialDerivWithin2D (j + 1) k f S (u, u)) unitIcc s +
          iteratedDerivWithin q (fun u ↦ partialDerivWithin2D j (k + 1) f S (u, u)) unitIcc s :=
      iteratedDerivWithin_add hs_mem uniqueDiffOn_unitIcc (hc1 s hs_mem) (hc2 s hs_mem)
    rw [hstep, hadd, pow_succ]
    exact (abs_add_le _ _).trans (by linarith [hb1 s hs_mem, hb2 s hs_mem])

/-! ### Section 4: Fredholm integral operators and compactness -/

private theorem ae_uIoc_of_unitMeasure {P : ℝ → Prop} (h : ∀ᵐ t ∂unitMeasure, P t) :
    ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 → P t := by
  simpa only [uIoc_of_le zero_le_one] using
    (ae_restrict_iff' measurableSet_Ioc).mp
      (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) h)

private theorem ae_abs_le_norm (u : UnitLInf) :
    ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), |u t| ≤ ‖u‖ :=
  ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) (ae_abs_le_norm_unitMeasure u)

private theorem intervalIntegrable_unitLInf (u : UnitLInf) : IntervalIntegrable u volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn,
    ← inter_eq_left.mpr Ioc_subset_Icc_self, ← Measure.restrict_restrict measurableSet_Ioc]
  exact ((Lp.memLp u).integrable (le_top : (1 : ℝ≥0∞) ≤ ⊤)).integrableOn

private theorem abs_integral_continuousOn_mul_unitLInf {g : ℝ → ℝ}
    (hg : ContinuousOn g unitIcc) {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ t ∈ unitIcc, |g t| ≤ C)
    (u : UnitLInf) : |∫ t in (0 : ℝ)..1, g t * u t| ≤ C * ‖u‖ := by
  have hi : IntervalIntegrable (fun t ↦ g t * u t) volume 0 1 :=
    (intervalIntegrable_unitLInf u).continuousOn_mul (by simpa [uIcc_of_le zero_le_one] using hg)
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine (integral_mono_ae hi.abs.1 (integrable_const (C * ‖u‖)) ?_).trans (by simp)
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_abs_le_norm u] with t ht htu
  rw [abs_mul]; exact mul_le_mul (hbd t (Ioc_subset_Icc_self ht)) htu (abs_nonneg _) hC

/-- Joint continuity of `greensPiecewiseKernel` on `[0, 1] × [0, 1]` under `IsGreensKernel`. -/
theorem continuousOn_greensPiecewiseKernel_of_isGreensKernel {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) :
    ContinuousOn (fun p : ℝ × ℝ ↦ greensPiecewiseKernel κ₁ κ₂ p.1 p.2) omegaSquare :=
  continuousOn_greensPiecewiseKernel hκ.1.continuousOn hκ.2.1.continuousOn hκ.2.2

private theorem intervalIntegrable_greensKernel_mul_unitLInf {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) {s : ℝ} (hs : s ∈ unitIcc) (u : UnitLInf) :
    IntervalIntegrable (fun t ↦ greensPiecewiseKernel κ₁ κ₂ s t * u t) volume 0 1 :=
  (intervalIntegrable_unitLInf u).continuousOn_mul <| by
    rw [uIcc_of_le zero_le_one]
    exact (continuousOn_greensPiecewiseKernel_of_isGreensKernel hκ).comp
      (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨hs, ht⟩

private theorem abs_greensKernel_le {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreensKernel r κ₁ κ₂)
    {s t : ℝ} (hs : s ∈ unitIcc) (ht : t ∈ unitIcc) :
    |greensPiecewiseKernel κ₁ κ₂ s t| ≤ greensKernelConst r κ₁ κ₂ := by
  have hbd := abs_partialDerivWithin2D_le_greensKernelConst hκ (j := 0) (k := 0) (by omega)
  rcases le_total t s with hts | hst
  · rw [greensPiecewiseKernel_of_le κ₁ κ₂ hts]
    simpa [partialDerivWithin2D] using hbd.1 (s, t) ⟨ht.1, hts, hs.2⟩
  · rcases eq_or_lt_of_le hst with heq | hlt
    · rw [← heq, greensPiecewiseKernel_diag]
      simpa [partialDerivWithin2D] using hbd.1 (s, s) ⟨hs.1, le_rfl, hs.2⟩
    · rw [greensPiecewiseKernel_of_gt κ₁ κ₂ hlt]
      simpa [partialDerivWithin2D] using hbd.2 (s, t) ⟨hs.1, hst, ht.2⟩

private theorem abs_integral_kernel_sub_le {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) (u : UnitLInf) {s s₀ : unitIcc} {η : ℝ} (hη : 0 ≤ η)
    (huc : ∀ t ∈ unitIcc,
      |greensPiecewiseKernel κ₁ κ₂ s.1 t - greensPiecewiseKernel κ₁ κ₂ s₀.1 t| ≤ η) :
    |(∫ t in (0 : ℝ)..1, greensPiecewiseKernel κ₁ κ₂ s.1 t * u t) -
        (∫ t in (0 : ℝ)..1, greensPiecewiseKernel κ₁ κ₂ s₀.1 t * u t)| ≤ η * ‖u‖ := by
  rw [← intervalIntegral.integral_sub (intervalIntegrable_greensKernel_mul_unitLInf hκ s.2 u)
    (intervalIntegrable_greensKernel_mul_unitLInf hκ s₀.2 u),
    intervalIntegral.integral_congr (fun t _ ↦ (sub_mul _ _ _).symm)]
  have hK := continuousOn_greensPiecewiseKernel_of_isGreensKernel hκ
  exact abs_integral_continuousOn_mul_unitLInf
    ((hK.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨s.2, ht⟩).sub
      (hK.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨s₀.2, ht⟩))
    hη huc u

private theorem continuous_fredholm_integral {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) (u : UnitLInf) :
    Continuous fun s : unitIcc ↦ ∫ t in (0 : ℝ)..1, greensPiecewiseKernel κ₁ κ₂ s.1 t * u t := by
  rw [Metric.continuous_iff]; intro s₀ ε hε
  let η : ℝ := ε / (‖u‖ + 1)
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_unitIcc.prod isCompact_unitIcc).uniformContinuousOn_of_continuous
      (continuousOn_greensPiecewiseKernel_of_isGreensKernel hκ)) η (div_pos hε (by positivity))
  refine ⟨δ, hδ, fun s hs ↦ ?_⟩
  rw [Real.dist_eq]
  have hbd : ∀ t ∈ unitIcc,
      |greensPiecewiseKernel κ₁ κ₂ s.1 t - greensPiecewiseKernel κ₁ κ₂ s₀.1 t| ≤ η := fun t ht ↦
    (Real.dist_eq _ _ ▸ hδ_uc (s.1, t) ⟨s.2, ht⟩ (s₀.1, t) ⟨s₀.2, ht⟩
      (by rw [Prod.dist_eq, dist_self]; exact max_lt (by simpa [Subtype.dist_eq] using hs) hδ)).le
  refine (abs_integral_kernel_sub_le hκ u (div_pos hε (by positivity)).le hbd).trans_lt ?_
  rw [show η * ‖u‖ = ε * ‖u‖ / (‖u‖ + 1) from by ring, div_lt_iff₀ (by positivity)]
  nlinarith [norm_nonneg u]

/-- Fredholm integral operator `K : L∞([0, 1]) →L[ℝ] C([0, 1], ℝ)`. -/
@[nolint defsWithUnderscore]
noncomputable def fredholmLInfToCont {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) : UnitLInf →L[ℝ] C(unitIcc, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun s ↦ ∫ t in (0 : ℝ)..1, greensPiecewiseKernel κ₁ κ₂ s.1 t * u t,
        continuous_fredholm_integral hκ u⟩
      map_add' := fun u v ↦ by
        ext s; simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
        rw [← intervalIntegral.integral_add (intervalIntegrable_greensKernel_mul_unitLInf hκ s.2 u)
          (intervalIntegrable_greensKernel_mul_unitLInf hκ s.2 v)]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [ae_uIoc_of_unitMeasure (Lp.coeFn_add u v)] with t ht htu
        rw [ht htu, Pi.add_apply, mul_add]
      map_smul' := fun c u ↦ by
        ext s
        simp only [ContinuousMap.coe_mk, RingHom.id_apply, ContinuousMap.smul_apply, smul_eq_mul]
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [ae_uIoc_of_unitMeasure (Lp.coeFn_smul c u)] with t ht htu
        rw [ht htu, Pi.smul_apply, smul_eq_mul]; ring }
    (greensKernelConst r κ₁ κ₂) fun u ↦ by
      rw [ContinuousMap.norm_le _ (mul_nonneg (greensKernelConst_nonneg r κ₁ κ₂) (norm_nonneg u))]
      intro s
      have hc : ContinuousOn (fun t ↦ greensPiecewiseKernel κ₁ κ₂ s.1 t) unitIcc :=
        (continuousOn_greensPiecewiseKernel_of_isGreensKernel hκ).comp
          (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨s.2, ht⟩
      exact abs_integral_continuousOn_mul_unitLInf hc (greensKernelConst_nonneg r κ₁ κ₂)
        (fun t ht ↦ abs_greensKernel_le hκ s.2 ht) u

theorem fredholmLInfToCont_apply {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) (u : UnitLInf) (s : unitIcc) :
    fredholmLInfToCont hκ u s =
      ∫ t in (0 : ℝ)..1, greensPiecewiseKernel κ₁ κ₂ s.1 t * u t := by
  simp [fredholmLInfToCont]

/-- Compactness of `fredholmLInfToCont hκ : UnitLInf →L[ℝ] C([0, 1], ℝ)` via Arzelà–Ascoli. -/
theorem isCompactOperator_fredholmLInfToCont {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) : IsCompactOperator (fredholmLInfToCont hκ) := by
  let T := fredholmLInfToCont hκ
  change IsCompactOperator (T : UnitLInf →ₗ[ℝ] C(unitIcc, ℝ))
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall
    (T : UnitLInf →ₗ[ℝ] C(unitIcc, ℝ)) zero_lt_one]
  let e : C(unitIcc, ℝ) ≃ₜ (unitIcc →ᵇ ℝ) :=
    (ContinuousMap.linearIsometryBoundedOfCompact unitIcc ℝ ℝ).toHomeomorph
  rw [← e.isCompact_image, e.image_closure]
  let M : ℝ := greensKernelConst r κ₁ κ₂
  refine BoundedContinuousFunction.arzela_ascoli (Icc (-M) M) isCompact_Icc _ ?_ ?_
  · rintro _ s ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have hu_norm : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hT_le : ‖T‖ ≤ M := LinearMap.mkContinuous_norm_le _ (greensKernelConst_nonneg r κ₁ κ₂) _
    have hnorm : ‖T u‖ ≤ M := (T.le_opNorm u).trans <|
      (mul_le_mul hT_le hu_norm (norm_nonneg u) (greensKernelConst_nonneg r κ₁ κ₂)).trans_eq
        (mul_one M)
    exact abs_le.mp ((ContinuousMap.norm_coe_le_norm (T u) s).trans hnorm)
  · intro s₀; rw [Metric.equicontinuousAt_iff]; intro ε hε
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_unitIcc.prod isCompact_unitIcc).uniformContinuousOn_of_continuous
        (continuousOn_greensPiecewiseKernel_of_isGreensKernel hκ)) (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun s hs ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩⟩ ↦ ?_⟩
    have hu_norm : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hbd : ∀ t ∈ unitIcc,
        |greensPiecewiseKernel κ₁ κ₂ s.1 t - greensPiecewiseKernel κ₁ κ₂ s₀.1 t| ≤ ε / 2 :=
      fun t ht ↦ (Real.dist_eq _ _ ▸ hδ_uc (s.1, t) ⟨s.2, ht⟩ (s₀.1, t) ⟨s₀.2, ht⟩
        (by rw [Prod.dist_eq, dist_self]; exact max_lt (by simpa [Subtype.dist_eq] using hs) hδ)).le
    have hdist : dist (e (T u) s₀) (e (T u) s) = |T u s - T u s₀| := by
      rw [dist_comm]; simp [e, Real.dist_eq]
    change dist (e (T u) s₀) (e (T u) s) < ε
    rw [hdist, fredholmLInfToCont_apply, fredholmLInfToCont_apply]
    exact (abs_integral_kernel_sub_le hκ u (half_pos hε).le hbd).trans_lt
      ((mul_le_mul_of_nonneg_left hu_norm (half_pos hε).le).trans_lt (by linarith))

/-- Fredholm integral operator `K : C([0, 1], ℝ) →L[ℝ] C([0, 1], ℝ)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fredholmContOp {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) : C(unitIcc, ℝ) →L[ℝ] C(unitIcc, ℝ) :=
  (fredholmLInfToCont hκ).comp unitContToLInf

theorem fredholmLInfToCont_unitContToLInf {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) (x : C(unitIcc, ℝ)) :
    fredholmLInfToCont hκ (unitContToLInf x) = fredholmContOp hκ x := rfl

theorem fredholmContOp_apply {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) (x : C(unitIcc, ℝ)) (s : unitIcc) :
    fredholmContOp hκ x s =
      ∫ t in (0 : ℝ)..1,
        greensPiecewiseKernel κ₁ κ₂ s.1 t * x (Set.projIcc 0 1 zero_le_one t) := by
  change fredholmLInfToCont hκ (unitContToLInf x) s = _
  rw [fredholmLInfToCont_apply]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_uIoc_of_unitMeasure (unitContToLInf_ae_eq x)] with t ht htu
  rw [ht htu]

/-- Fredholm integral operator `K : L∞([0, 1]) →L[ℝ] L∞([0, 1])`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fredholmLInfOp {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) : UnitLInf →L[ℝ] UnitLInf :=
  unitContToLInf.comp (fredholmLInfToCont hκ)

theorem isCompactOperator_fredholmLInfOp {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) : IsCompactOperator (fredholmLInfOp hκ) :=
  (isCompactOperator_fredholmLInfToCont hκ).clm_comp unitContToLInf

theorem fredholmLInfOp_unitContToLInf {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) (x : C(unitIcc, ℝ)) :
    fredholmLInfOp hκ (unitContToLInf x) = unitContToLInf (fredholmContOp hκ x) := rfl

theorem fredholmLInfOp_apply {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) (u : UnitLInf) :
    fredholmLInfOp hκ u = unitContToLInf (fredholmLInfToCont hκ u) := rfl

private theorem memLp_one_of_unitL2 (u : UnitL2) : MemLp (u : ℝ → ℝ) 1 unitMeasure :=
  (Lp.memLp u).mono_exponent (by norm_num)

private theorem intervalIntegrable_unitL2 (u : UnitL2) : IntervalIntegrable u volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn,
    ← inter_eq_left.mpr Ioc_subset_Icc_self, ← Measure.restrict_restrict measurableSet_Ioc]
  exact (memLp_one_iff_integrable.mp (memLp_one_of_unitL2 u)).integrableOn

private theorem integral_abs_unitL2_le (u : UnitL2) :
    (∫ t in (0 : ℝ)..1, |u t|) ≤ ‖u‖ := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  change (∫ t, |u t| ∂unitMeasure) ≤ ‖u‖
  have hint : Integrable (u : ℝ → ℝ) unitMeasure :=
    memLp_one_iff_integrable.mp (memLp_one_of_unitL2 u)
  have hle : eLpNorm (u : ℝ → ℝ) 1 unitMeasure ≤ eLpNorm (u : ℝ → ℝ) 2 unitMeasure := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := unitMeasure) (f := (u : ℝ → ℝ))
      (p := 1) (q := 2) (by norm_num) (Lp.aestronglyMeasurable u)
    rw [unitMeasure_univ] at h
    simpa using h
  have h1 : ENNReal.ofReal (∫ t, |u t| ∂unitMeasure) = eLpNorm (u : ℝ → ℝ) 1 unitMeasure := by
    rw [eLpNorm_one_eq_lintegral_eNorm, ← ofReal_integral_norm_eq_lintegral_eNorm hint]
    · simp [Real.norm_eq_abs]
    · exact Lp.aestronglyMeasurable u
  have h2 : eLpNorm (u : ℝ → ℝ) 2 unitMeasure = ENNReal.ofReal ‖u‖ := by
    rw [Lp.norm_def]
    exact (ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top u).ne).symm
  rw [← h1, h2] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg u)).mp hle

private theorem abs_integral_continuousOn_mul_unitL2 {g : ℝ → ℝ}
    (hg : ContinuousOn g unitIcc) {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ t ∈ unitIcc, |g t| ≤ C)
    (u : UnitL2) : |∫ t in (0 : ℝ)..1, g t * u t| ≤ C * ‖u‖ := by
  have hi : IntervalIntegrable (fun t ↦ g t * u t) volume 0 1 :=
    (intervalIntegrable_unitL2 u).continuousOn_mul (by simpa [uIcc_of_le zero_le_one] using hg)
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  have habs_int : IntervalIntegrable (fun t ↦ |u t|) volume 0 1 :=
    (intervalIntegrable_unitL2 u).abs
  have hle : (∫ t in (0 : ℝ)..1, |g t * u t|) ≤ ∫ t in (0 : ℝ)..1, C * |u t| := by
    refine intervalIntegral.integral_mono_on zero_le_one hi.abs (habs_int.const_mul C) fun t ht ↦ ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hbd t ht) (abs_nonneg _)
  refine hle.trans ?_
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_abs_unitL2_le u) hC

private theorem intervalIntegrable_greensKernel_mul_unitL2 {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) {s : ℝ} (hs : s ∈ unitIcc) (u : UnitL2) :
    IntervalIntegrable (fun t ↦ greensPiecewiseKernel κ₁ κ₂ s t * u t) volume 0 1 :=
  (intervalIntegrable_unitL2 u).continuousOn_mul <| by
    rw [uIcc_of_le zero_le_one]
    exact (continuousOn_greensPiecewiseKernel_of_isGreensKernel hκ).comp
      (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨hs, ht⟩

private theorem abs_integral_kernel_sub_unitL2_le {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) (u : UnitL2) {s s₀ : unitIcc} {η : ℝ} (hη : 0 ≤ η)
    (huc : ∀ t ∈ unitIcc,
      |greensPiecewiseKernel κ₁ κ₂ s.1 t - greensPiecewiseKernel κ₁ κ₂ s₀.1 t| ≤ η) :
    |(∫ t in (0 : ℝ)..1, greensPiecewiseKernel κ₁ κ₂ s.1 t * u t) -
        (∫ t in (0 : ℝ)..1, greensPiecewiseKernel κ₁ κ₂ s₀.1 t * u t)| ≤ η * ‖u‖ := by
  rw [← intervalIntegral.integral_sub (intervalIntegrable_greensKernel_mul_unitL2 hκ s.2 u)
    (intervalIntegrable_greensKernel_mul_unitL2 hκ s₀.2 u),
    intervalIntegral.integral_congr (fun t _ ↦ (sub_mul _ _ _).symm)]
  have hK := continuousOn_greensPiecewiseKernel_of_isGreensKernel hκ
  exact abs_integral_continuousOn_mul_unitL2
    ((hK.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨s.2, ht⟩).sub
      (hK.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨s₀.2, ht⟩))
    hη huc u

private theorem continuous_fredholm_integral_unitL2 {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) (u : UnitL2) :
    Continuous fun s : unitIcc ↦ ∫ t in (0 : ℝ)..1, greensPiecewiseKernel κ₁ κ₂ s.1 t * u t := by
  rw [Metric.continuous_iff]; intro s₀ ε hε
  let η : ℝ := ε / (‖u‖ + 1)
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_unitIcc.prod isCompact_unitIcc).uniformContinuousOn_of_continuous
      (continuousOn_greensPiecewiseKernel_of_isGreensKernel hκ)) η (div_pos hε (by positivity))
  refine ⟨δ, hδ, fun s hs ↦ ?_⟩
  rw [Real.dist_eq]
  have hbd : ∀ t ∈ unitIcc,
      |greensPiecewiseKernel κ₁ κ₂ s.1 t - greensPiecewiseKernel κ₁ κ₂ s₀.1 t| ≤ η := fun t ht ↦
    (Real.dist_eq _ _ ▸ hδ_uc (s.1, t) ⟨s.2, ht⟩ (s₀.1, t) ⟨s₀.2, ht⟩
      (by rw [Prod.dist_eq, dist_self]; exact max_lt (by simpa [Subtype.dist_eq] using hs) hδ)).le
  refine (abs_integral_kernel_sub_unitL2_le hκ u (div_pos hε (by positivity)).le hbd).trans_lt ?_
  rw [show η * ‖u‖ = ε * ‖u‖ / (‖u‖ + 1) from by ring, div_lt_iff₀ (by positivity)]
  nlinarith [norm_nonneg u]

/-- Fredholm integral operator `K : L²([0, 1]) →L[ℝ] C([0, 1], ℝ)` (`SKS-GR-ASR_v3.tex`,
lines 120, 140). -/
@[nolint defsWithUnderscore]
noncomputable def fredholmL2ToCont {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) : UnitL2 →L[ℝ] C(unitIcc, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun s ↦ ∫ t in (0 : ℝ)..1, greensPiecewiseKernel κ₁ κ₂ s.1 t * u t,
        continuous_fredholm_integral_unitL2 hκ u⟩
      map_add' := fun u v ↦ by
        ext s; simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
        rw [← intervalIntegral.integral_add (intervalIntegrable_greensKernel_mul_unitL2 hκ s.2 u)
          (intervalIntegrable_greensKernel_mul_unitL2 hκ s.2 v)]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [ae_uIoc_of_unitMeasure (Lp.coeFn_add u v)] with t ht htu
        rw [ht htu, Pi.add_apply, mul_add]
      map_smul' := fun c u ↦ by
        ext s
        simp only [ContinuousMap.coe_mk, RingHom.id_apply, ContinuousMap.smul_apply, smul_eq_mul]
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [ae_uIoc_of_unitMeasure (Lp.coeFn_smul c u)] with t ht htu
        rw [ht htu, Pi.smul_apply, smul_eq_mul]; ring }
    (greensKernelConst r κ₁ κ₂) fun u ↦ by
      rw [ContinuousMap.norm_le _ (mul_nonneg (greensKernelConst_nonneg r κ₁ κ₂) (norm_nonneg u))]
      intro s
      have hc : ContinuousOn (fun t ↦ greensPiecewiseKernel κ₁ κ₂ s.1 t) unitIcc :=
        (continuousOn_greensPiecewiseKernel_of_isGreensKernel hκ).comp
          (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨s.2, ht⟩
      exact abs_integral_continuousOn_mul_unitL2 hc (greensKernelConst_nonneg r κ₁ κ₂)
        (fun t ht ↦ abs_greensKernel_le hκ s.2 ht) u

theorem fredholmL2ToCont_apply {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) (u : UnitL2) (s : unitIcc) :
    fredholmL2ToCont hκ u s =
      ∫ t in (0 : ℝ)..1, greensPiecewiseKernel κ₁ κ₂ s.1 t * u t := by
  simp [fredholmL2ToCont]

theorem fredholmL2ToCont_unitLInfToL2 {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) (u : UnitLInf) :
    fredholmL2ToCont hκ (unitLInfToL2 u) = fredholmLInfToCont hκ u := by
  ext s
  rw [fredholmL2ToCont_apply, fredholmLInfToCont_apply]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_uIoc_of_unitMeasure (unitLInfToL2_ae_eq u)] with t ht htu
  rw [ht htu]

/-- Compactness of `fredholmL2ToCont hκ : UnitL2 →L[ℝ] C([0, 1], ℝ)` via Arzelà–Ascoli. -/
theorem isCompactOperator_fredholmL2ToCont {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) : IsCompactOperator (fredholmL2ToCont hκ) := by
  let T := fredholmL2ToCont hκ
  change IsCompactOperator (T : UnitL2 →ₗ[ℝ] C(unitIcc, ℝ))
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall
    (T : UnitL2 →ₗ[ℝ] C(unitIcc, ℝ)) zero_lt_one]
  let e : C(unitIcc, ℝ) ≃ₜ (unitIcc →ᵇ ℝ) :=
    (ContinuousMap.linearIsometryBoundedOfCompact unitIcc ℝ ℝ).toHomeomorph
  rw [← e.isCompact_image, e.image_closure]
  let M : ℝ := greensKernelConst r κ₁ κ₂
  refine BoundedContinuousFunction.arzela_ascoli (Icc (-M) M) isCompact_Icc _ ?_ ?_
  · rintro _ s ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have hu_norm : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hT_le : ‖T‖ ≤ M := LinearMap.mkContinuous_norm_le _ (greensKernelConst_nonneg r κ₁ κ₂) _
    have hnorm : ‖T u‖ ≤ M := (T.le_opNorm u).trans <|
      (mul_le_mul hT_le hu_norm (norm_nonneg u) (greensKernelConst_nonneg r κ₁ κ₂)).trans_eq
        (mul_one M)
    exact abs_le.mp ((ContinuousMap.norm_coe_le_norm (T u) s).trans hnorm)
  · intro s₀; rw [Metric.equicontinuousAt_iff]; intro ε hε
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_unitIcc.prod isCompact_unitIcc).uniformContinuousOn_of_continuous
        (continuousOn_greensPiecewiseKernel_of_isGreensKernel hκ)) (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun s hs ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩⟩ ↦ ?_⟩
    have hu_norm : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hbd : ∀ t ∈ unitIcc,
        |greensPiecewiseKernel κ₁ κ₂ s.1 t - greensPiecewiseKernel κ₁ κ₂ s₀.1 t| ≤ ε / 2 :=
      fun t ht ↦ (Real.dist_eq _ _ ▸ hδ_uc (s.1, t) ⟨s.2, ht⟩ (s₀.1, t) ⟨s₀.2, ht⟩
        (by rw [Prod.dist_eq, dist_self]; exact max_lt (by simpa [Subtype.dist_eq] using hs) hδ)).le
    have hdist : dist (e (T u) s₀) (e (T u) s) = |T u s - T u s₀| := by
      rw [dist_comm]; simp [e, Real.dist_eq]
    change dist (e (T u) s₀) (e (T u) s) < ε
    rw [hdist, fredholmL2ToCont_apply, fredholmL2ToCont_apply]
    exact (abs_integral_kernel_sub_unitL2_le hκ u (half_pos hε).le hbd).trans_lt
      ((mul_le_mul_of_nonneg_left hu_norm (half_pos hε).le).trans_lt (by linarith))

/-- Fredholm integral operator `K : L²([0, 1]) →L[ℝ] L²([0, 1])` (`SKS-GR-ASR_v3.tex`,
lines 120, 140). -/
@[expose, nolint defsWithUnderscore]
noncomputable def fredholmL2Op {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) : UnitL2 →L[ℝ] UnitL2 :=
  unitContToL2.comp (fredholmL2ToCont hκ)

theorem isCompactOperator_fredholmL2Op {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) : IsCompactOperator (fredholmL2Op hκ) :=
  (isCompactOperator_fredholmL2ToCont hκ).clm_comp unitContToL2

theorem fredholmL2Op_apply {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) (u : UnitL2) :
    fredholmL2Op hκ u = unitContToL2 (fredholmL2ToCont hκ u) := rfl

theorem fredholmL2Op_unitLInfToL2 {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) (u : UnitLInf) :
    fredholmL2Op hκ (unitLInfToL2 u) = unitLInfToL2 (fredholmLInfOp hκ u) := by
  rw [fredholmL2Op_apply, fredholmL2ToCont_unitLInfToL2, fredholmLInfOp_apply,
    unitLInfToL2_unitContToLInf]

end Papers.arxiv_2602_16191
