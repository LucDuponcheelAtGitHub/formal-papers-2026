module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhibo Cheng, Yuchao He, Sunan Wang, Yonghui Xia, "Finite inverse nodal problems for singular
weighted Sturm--Liouville equations: variational selection and spectral matching",
arXiv:2609.16481 (v2), https://arxiv.org/abs/2609.16481. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.Sturm
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Papers.arxiv_2609_16481.RadialH10Deriv
public import Papers.arxiv_2609_16481.RadialSobolev
public import Papers.arxiv_2609_16481.RadialSpaces
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.Topology.Algebra.Module.WeakSpace

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# 1D Radial ODE Regularity, Cutoff Wronskian Identity, and Simplicity (`arXiv:2609.16481`)

Interior and right-endpoint 1D Sturm--Liouville regularity on $(0, R]$, local $C^1([a, R])$
convergence of radial eigenfunctions, the singular-origin-free radial cutoff Wronskian identity,
Carathéodory Cauchy uniqueness, simplicity of radial eigenvalues, and simplicity of interior and
boundary zeros under standard Lean axioms, from Zhibo Cheng, Yuchao He, Sunan Wang, and
Yonghui Xia, *Finite inverse nodal problems for singular weighted Sturm--Liouville equations:
variational selection and spectral matching* (`arXiv:2609.16481v2`).

## Main declarations

- **Weak radial equations**: `IsWeakRadialInhomSol`, `IsWeakRadialEigenSol`,
  `integrable_radialMeasure_of_lp`, `integrable_mul_radialValL_of_lp`.
- **1D ODE regularity on `(0, R]`**: `IsWeakRadialInhomSol.hasWeakLineDerivOn_Ioo`,
  `radialInhomDerivRep`, `radialEigDerivRep`, `IsWeakRadialInhomSol.continuousOn_derivRep`,
  `IsWeakRadialInhomSol.hasDerivAt_radialRep`, `IsWeakRadialInhomSol.contDiffOn_radialRep`,
  `IsWeakRadialInhomSol.absolutelyContinuousOnInterval_weighted_derivRep`,
  `IsWeakRadialEigenSol.isSturmLiouvilleSolOn_of_continuousOn`.
- **Local `C¹([a, R])` convergence**: `tendstoUniformlyOn_radialEigDerivRep`,
  `tendstoUniformlyOn_radialEigDerivRep_of_weakSpace`,
  `tendstoUniformlyOn_radialEigDerivRep_of_tendsto`.
- **Cutoff Wronskian & simplicity**: `radial_wronskian_identity`, `radial_wronskian_identity_lp`,
  `radial_wronskian_sub_eq_integral`, `radial_wronskian_eigen_eq_zero`,
  `eq_zero_of_radialRep_eq_zero_and_deriv_eq_zero`, `radialEigDerivRep_ne_zero_of_eq_zero`,
  `radialEigDerivRep_R_ne_zero`, `radial_eigenvalue_simple`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16481

open Bornology Filter MeasureTheory Metric Set TopologicalSpace intervalIntegral
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### 1. Weak Radial Inhomogeneous and Eigenvalue Equations -/

/-- Weak radial inhomogeneous Sturm--Liouville solution `u ∈ H¹_{w,R}(0, R)` of
`-(w u')' + w q u = λ w u + w f` on `(0, R)`. -/
def IsWeakRadialInhomSol {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R))
    (f : ℝ → ℝ) (lam : ℝ) (u : RadialH10 n R) : Prop :=
  ∀ v : RadialH10 n R, radialForm hn hR hp hpn q u v =
    lam * ⟪radialValL n R (by omega) u, radialValL n R (by omega) v⟫_ℝ +
      ∫ r, f r * radialValL n R (by omega) v r ∂(radialMeasure n R)

/-- Definitional formula for `IsWeakRadialInhomSol`. -/
theorem isWeakRadialInhomSol_def {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R))
    (f : ℝ → ℝ) (lam : ℝ) (u : RadialH10 n R) :
    IsWeakRadialInhomSol hn hR hp hpn q f lam u =
      (∀ v : RadialH10 n R, radialForm hn hR hp hpn q u v =
        lam * ⟪radialValL n R (by omega) u, radialValL n R (by omega) v⟫_ℝ +
          ∫ r, f r * radialValL n R (by omega) v r ∂(radialMeasure n R)) := by
  rw [IsWeakRadialInhomSol]

@[simp, grind =]
theorem isWeakRadialInhomSol_iff {n : ℕ} {R : ℝ} {p : ℝ≥0∞} {hn : 2 ≤ n} {hR : 0 < R}
    {hp : p ≠ ∞} {hpn : (n : ℝ) / 2 < p.toReal} {q : Lp ℝ p (radialMeasure n R)}
    {f : ℝ → ℝ} {lam : ℝ} {u : RadialH10 n R} :
    IsWeakRadialInhomSol hn hR hp hpn q f lam u ↔
      ∀ v : RadialH10 n R, radialForm hn hR hp hpn q u v =
        lam * ⟪radialValL n R (by omega) u, radialValL n R (by omega) v⟫_ℝ +
          ∫ r, f r * radialValL n R (by omega) v r ∂(radialMeasure n R) := Iff.rfl

/-- Weak radial Sturm--Liouville eigenfunction `u ∈ H¹_{w,R}(0, R)` for `(q, lam)`. -/
def IsWeakRadialEigenSol {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R))
    (lam : ℝ) (u : RadialH10 n R) : Prop :=
  IsWeakRadialInhomSol hn hR hp hpn q 0 lam u

/-- Definitional formula for `IsWeakRadialEigenSol`. -/
theorem isWeakRadialEigenSol_def {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R))
    (lam : ℝ) (u : RadialH10 n R) :
    IsWeakRadialEigenSol hn hR hp hpn q lam u = IsWeakRadialInhomSol hn hR hp hpn q 0 lam u := by
  rw [IsWeakRadialEigenSol]

@[simp, grind =]
theorem isWeakRadialEigenSol_iff {n : ℕ} {R : ℝ} {p : ℝ≥0∞} {hn : 2 ≤ n} {hR : 0 < R}
    {hp : p ≠ ∞} {hpn : (n : ℝ) / 2 < p.toReal} {q : Lp ℝ p (radialMeasure n R)}
    {lam : ℝ} {u : RadialH10 n R} :
    IsWeakRadialEigenSol hn hR hp hpn q lam u ↔
      ∀ v : RadialH10 n R, radialForm hn hR hp hpn q u v =
        lam * ⟪radialValL n R (by omega) u, radialValL n R (by omega) v⟫_ℝ := by
  simp [isWeakRadialEigenSol_def]

private lemma one_lt_toReal_p {n : ℕ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hpn : (n : ℝ) / 2 < p.toReal) :
    1 < p.toReal := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- Every `g ∈ Lᵖ_w(0, R)` (`p > n / 2`, `n ≥ 2`) is integrable against `radialMeasure n R`. -/
theorem integrable_radialMeasure_of_lp {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (g : Lp ℝ p (radialMeasure n R)) :
    Integrable g (radialMeasure n R) :=
  (Lp.memLp g).integrable (fact_one_le_of_nat_div_two_lt hn hp hpn).out

/-- For `g ∈ Lᵖ_w(0, R)` (`p > n / 2`, `n ≥ 2`) and `v ∈ RadialH10 n R`, `g * radialValL v` is
integrable against `radialMeasure n R`. -/
theorem integrable_mul_radialValL_of_lp {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (g : Lp ℝ p (radialMeasure n R))
    (v : RadialH10 n R) :
    Integrable (fun r ↦ g r * radialValL n R (by omega) v r) (radialMeasure n R) := by
  have _ := fact_one_le_of_nat_div_two_lt hn hp hpn
  have hp1 : 1 < p := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).mp
    (by simpa using one_lt_toReal_p hn hpn)
  have hctop := ((ENNReal.HolderConjugate.lt_top_iff_one_lt (ENNReal.conjExponent p) p).mpr hp1).ne
  have hle : ENNReal.conjExponent p ≤ (twoMulConjExp p : ℝ≥0∞) := by
    rw [twoMulConjExp_def, ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.coe_toNNReal hctop]
    exact le_mul_of_one_le_left' one_le_two
  exact memLp_one_iff_integrable.mp ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 (Lp.memLp g)
    ((radialValL_memLp_two_mul_conj hn hR hp hpn v).mono_exponent hle))

private lemma integrableOn_inhomRHS {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R))
    {f : ℝ → ℝ} (hf : Integrable f (radialMeasure n R)) (lam : ℝ) (u : RadialH10 n R) :
    IntegrableOn (fun r ↦ radialWeight n r *
      ((q r - lam) * radialRep n R (by omega) u r - f r)) (Ioo 0 R) volume := by
  have hn1 : 1 ≤ n := by omega
  have hqu : Integrable (fun r ↦ q r * radialRep n R hn1 u r) (radialMeasure n R) :=
    (integrable_mul_radialValL_of_lp hn hR hp hpn q u).congr
      ((radialRep_ae_eq_radialValL u).symm.mono fun r hr ↦ by dsimp only; rw [hr])
  have hlu : Integrable (fun r ↦ lam * radialRep n R hn1 u r) (radialMeasure n R) :=
    (((Lp.memLp (radialValL n R hn1 u)).integrable one_le_two).const_mul lam).congr
      ((radialRep_ae_eq_radialValL u).symm.mono fun r hr ↦ by dsimp only; rw [hr])
  have htot : Integrable (fun r ↦ (q r - lam) * radialRep n R hn1 u r - f r)
      (radialMeasure n R) := ((hqu.sub hlu).sub hf).congr
    (ae_of_all _ fun r ↦ by dsimp only [Pi.sub_apply]; ring)
  simpa [radialMeasure_def, radialWeight_def, smul_eq_mul] using
    (integrable_radialMeasureOn_iff (n := n) (a := 0) (b := R) le_rfl).mp htot

/-- Canonical continuous representative on `(0, R]` of `radialDerivL n R hn u`, defined as the
classical derivative within `Ioc 0 R` of `radialRep n R hn u`. -/
def radialInhomDerivRep (n : ℕ) (R : ℝ) (hn : 1 ≤ n) (u : RadialH10 n R) (r : ℝ) : ℝ :=
  derivWithin (radialRep n R hn u) (Ioc 0 R) r

/-- Definitional formula for `radialInhomDerivRep`. -/
theorem radialInhomDerivRep_def (n : ℕ) (R : ℝ) (hn : 1 ≤ n) (u : RadialH10 n R) (r : ℝ) :
    radialInhomDerivRep n R hn u r = derivWithin (radialRep n R hn u) (Ioc 0 R) r := by
  rw [radialInhomDerivRep]

/-- Canonical continuous derivative representative on `(0, R]` for radial eigenfunctions. -/
def radialEigDerivRep (n : ℕ) (R : ℝ) (hn : 1 ≤ n) (u : RadialH10 n R) (r : ℝ) : ℝ :=
  radialInhomDerivRep n R hn u r

/-- Definitional formula for `radialEigDerivRep`. -/
theorem radialEigDerivRep_def (n : ℕ) (R : ℝ) (hn : 1 ≤ n) (u : RadialH10 n R) (r : ℝ) :
    radialEigDerivRep n R hn u r = radialInhomDerivRep n R hn u r := by rw [radialEigDerivRep]

@[simp, grind =]
theorem radialEigDerivRep_apply (n : ℕ) (R : ℝ) (hn : 1 ≤ n) (u : RadialH10 n R) (r : ℝ) :
    radialEigDerivRep n R hn u r = radialInhomDerivRep n R hn u r :=
  radialEigDerivRep_def n R hn u r

private lemma hasDerivWithinAt_radialRep_Ioc_of_continuousOn_ae_eq {n : ℕ} {R : ℝ} {hn : 1 ≤ n}
    {u : RadialH10 n R} {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Ioc 0 R))
    (hg_ae : g =ᵐ[radialMeasure n R] radialDerivL n R hn u) {r : ℝ} (hr : r ∈ Ioc 0 R) :
    HasDerivWithinAt (radialRep n R hn u) (g r) (Ioc 0 R) r := by
  have ha : 0 < r / 2 := half_pos hr.1
  have hlt : r / 2 < r := half_lt_self hr.1
  have hcont := hg_cont.mono
    (show Icc (r / 2) R ⊆ Ioc 0 R from fun _ hs ↦ ⟨ha.trans_le hs.1, hs.2⟩)
  have hint_eq : ∀ {t}, r / 2 ≤ t → t ≤ R →
      ∫ s in (r / 2)..t, g s = radialRep n R hn u t - radialRep n R hn u (r / 2) := by
    intro t ht₁ ht₂
    rw [← integral_radialDerivL_eq_radialRep_sub (hn := hn) ha ht₁ ht₂ u]
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ s : ℝ ∂volume, s ≠ t := by rw [ae_iff]; simp [measure_singleton t]
    filter_upwards [ae_radialMeasure_iff.mp hg_ae, hne] with s hs hst hmem
    rw [uIoc_of_le ht₁] at hmem
    exact hs ⟨ha.trans hmem.1, (lt_of_le_of_ne hmem.2 hst).trans_le ht₂⟩
  have hprim : HasDerivWithinAt
      (fun t ↦ radialRep n R hn u (r / 2) + ∫ s in (r / 2)..t, g s) (g r) (Icc (r / 2) R) r := by
    let _ : Fact (r ∈ Icc (r / 2) R) := ⟨⟨hlt.le, hr.2⟩⟩
    have hd := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc (r / 2) R)
      ((hcont.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hlt.le)
      (hcont.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Icc r)
      (hcont r ⟨hlt.le, hr.2⟩)
    simpa using hd.const_add (radialRep n R hn u (r / 2))
  have hnhds : Icc (r / 2) R ∈ 𝓝[Ioc 0 R] r := mem_nhdsWithin.mpr
    ⟨Ioi (r / 2), isOpen_Ioi, hlt, fun _ hs ↦ ⟨hs.1.le, hs.2.2⟩⟩
  refine (hprim.mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq
    (Filter.Eventually.mono hnhds fun t ht ↦ ?_) ?_
  · dsimp only; rw [hint_eq ht.1 ht.2, add_sub_cancel]
  · rw [hint_eq hlt.le hr.2, add_sub_cancel]

/-- Uniqueness characterization of `radialInhomDerivRep` on `(0, R]`. -/
theorem radialInhomDerivRep_eq_of_continuousOn_ae_eq {n : ℕ} {R : ℝ} {hn : 1 ≤ n}
    {u : RadialH10 n R} {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Ioc 0 R))
    (hg_ae : g =ᵐ[radialMeasure n R] radialDerivL n R hn u) {r : ℝ} (hr : r ∈ Ioc 0 R) :
    radialInhomDerivRep n R hn u r = g r := by
  rw [radialInhomDerivRep_def]
  exact (hasDerivWithinAt_radialRep_Ioc_of_continuousOn_ae_eq hg_cont hg_ae hr).derivWithin
    (uniqueDiffOn_Ioc 0 R r hr)

private lemma continuousOn_radialWeight (n : ℕ) (s : Set ℝ) : ContinuousOn (radialWeight n) s :=
  show ContinuousOn (fun r : ℝ ↦ r ^ (n - 1)) s by fun_prop

/-! ### 2. 1D Weak and Classical ODE Regularity on `(0, R]` -/

section Regularity

variable {n : ℕ} {R : ℝ} {p : ℝ≥0∞} {hn : 2 ≤ n} {hR : 0 < R}
  {hp : p ≠ ∞} {hpn : (n : ℝ) / 2 < p.toReal} {q : Lp ℝ p (radialMeasure n R)}

/-- Congruence of `IsWeakRadialInhomSol` under a.e. equality of the source `f`. -/
theorem IsWeakRadialInhomSol.congr_ae {f₁ f₂ : ℝ → ℝ} {lam : ℝ} {u : RadialH10 n R}
    (hu : IsWeakRadialInhomSol hn hR hp hpn q f₁ lam u) (hf : f₁ =ᵐ[radialMeasure n R] f₂) :
    IsWeakRadialInhomSol hn hR hp hpn q f₂ lam u := fun v ↦ by
  rw [hu v]
  exact congrArg (lam * _ + ·) (MeasureTheory.integral_congr_ae
    (hf.mono fun r hr ↦ by dsimp only; rw [hr]))

/-- Scalar multiplication of a weak radial eigenfunction. -/
theorem IsWeakRadialEigenSol.smul {lam : ℝ} {u : RadialH10 n R}
    (hu : IsWeakRadialEigenSol hn hR hp hpn q lam u) (c : ℝ) :
    IsWeakRadialEigenSol hn hR hp hpn q lam (c • u) := by
  rw [isWeakRadialEigenSol_iff] at hu ⊢
  intro v; simp only [map_smul, smul_apply, smul_eq_mul, real_inner_smul_left, hu v]; ring

/-- Difference of two weak radial eigenfunctions for the same `(q, lam)`. -/
theorem IsWeakRadialEigenSol.sub {lam : ℝ} {u₁ u₂ : RadialH10 n R}
    (hu₁ : IsWeakRadialEigenSol hn hR hp hpn q lam u₁)
    (hu₂ : IsWeakRadialEigenSol hn hR hp hpn q lam u₂) :
    IsWeakRadialEigenSol hn hR hp hpn q lam (u₁ - u₂) := by
  rw [isWeakRadialEigenSol_iff] at hu₁ hu₂ ⊢
  intro v; simp only [map_sub, sub_apply, inner_sub_left, hu₁ v, hu₂ v]; ring

/-- Global 1D weak derivative equation on `(0, R)`: `(w u')' = w ((q - λ) u - f)`. -/
theorem IsWeakRadialInhomSol.hasWeakLineDerivOn_Ioo_zero_R {f : ℝ → ℝ} {lam : ℝ}
    {u : RadialH10 n R} (hu : IsWeakRadialInhomSol hn hR hp hpn q f lam u)
    (hf : Integrable f (radialMeasure n R)) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 R, isOpen_Ioo⟩
      (fun r ↦ radialWeight n r * radialDerivL n R (by omega) u r)
      (fun r ↦ radialWeight n r * ((q r - lam) * radialRep n R (by omega) u r - f r)) 1 := by
  have hn1 : 1 ≤ n := by omega
  have hw_int : IntegrableOn (fun r ↦ radialWeight n r * radialDerivL n R hn1 u r)
      (Ioo 0 R) volume := by
    simpa [radialMeasure_def, radialWeight_def, smul_eq_mul] using
      (integrable_radialMeasureOn_iff (n := n) (a := 0) (b := R) le_rfl).mp
        ((Lp.memLp (radialDerivL n R hn1 u)).integrable one_le_two)
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance, hw_int.locallyIntegrableOn,
    (integrableOn_inhomRHS hn hR hp hpn q hf lam u).locallyIntegrableOn, fun φ ↦ ?_⟩
  have hv_val := radialValL_radialTestFunc_ae (n := n) (R := R) hn1 φ
  have hv_der := radialDerivL_radialTestFunc_ae (n := n) (R := R) hn1 φ
  set v : RadialH10 n R := radialTestFunc n R hn1 φ
  have hu_rep := radialRep_ae_eq_radialValL (hn := hn1) u
  have hline : ∀ r, lineDeriv ℝ (φ : ℝ → ℝ) r 1 = deriv (φ : ℝ → ℝ) r := fun r ↦ by
    rw [(φ.contDiff.differentiable (by simp) r).lineDeriv_eq_fderiv,
      (φ.contDiff.differentiable (by simp) r).hasDerivAt.hasFDerivAt.fderiv]; simp
  have hLHS : ∫ r, lineDeriv ℝ (φ : ℝ → ℝ) r 1 • (radialWeight n r * radialDerivL n R hn1 u r) =
      radialDirichletForm n R u v := by
    rw [radialDirichletForm_eq_integral_radialDerivL hn1,
      MeasureTheory.integral_congr_ae (hv_der.mono fun r hr ↦
        congrArg (radialDerivL n R hn1 u r * ·) hr),
      integral_radialMeasure, ← MeasureTheory.integral_indicator measurableSet_Ioo]
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun r ↦ ?_)
    by_cases hr : r ∈ Ioo 0 R
    · simp only [indicator_of_mem hr, smul_eq_mul, radialWeight_def, hline r]; ring
    · have hφ'0 : deriv (φ : ℝ → ℝ) r = 0 :=
        Function.notMem_support.mp fun h ↦ hr (φ.tsupport_subset (support_deriv_subset h))
      simp [indicator_of_notMem hr, hline r, hφ'0]
  obtain ⟨Cφ, hCφ⟩ := φ.continuous.norm.bddAbove_range_of_hasCompactSupport φ.hasCompactSupport.norm
  have hφ_bd : ∀ r, ‖(φ : ℝ → ℝ) r‖ ≤ max Cφ 0 := fun r ↦ (hCφ ⟨r, rfl⟩).trans (le_max_left _ _)
  have hqu : Integrable (fun r ↦ q r * radialRep n R hn1 u r) (radialMeasure n R) :=
    (integrable_mul_radialValL_of_lp hn hR hp hpn q u).congr
      (hu_rep.symm.mono fun r hr ↦ by dsimp only; rw [hr])
  have hlu : Integrable (fun r ↦ lam * radialRep n R hn1 u r) (radialMeasure n R) :=
    (((Lp.memLp (radialValL n R hn1 u)).integrable one_le_two).const_mul lam).congr
      (hu_rep.symm.mono fun r hr ↦ by dsimp only; rw [hr])
  have hq_int : Integrable (fun r ↦ q r * (radialRep n R hn1 u r * φ r)) (radialMeasure n R) :=
    (hqu.bdd_mul φ.continuous.aestronglyMeasurable (ae_of_all _ hφ_bd)).congr
      (ae_of_all _ fun r ↦ by dsimp only; ring)
  have hl_int : Integrable (fun r ↦ lam * (radialRep n R hn1 u r * φ r)) (radialMeasure n R) :=
    (hlu.bdd_mul φ.continuous.aestronglyMeasurable (ae_of_all _ hφ_bd)).congr
      (ae_of_all _ fun r ↦ by dsimp only; ring)
  have hf_int : Integrable (fun r ↦ f r * φ r) (radialMeasure n R) :=
    (hf.bdd_mul φ.continuous.aestronglyMeasurable (ae_of_all _ hφ_bd)).congr
      (ae_of_all _ fun r ↦ by dsimp only; ring)
  have hpot : ∫ r, q r * (radialValL n R hn1 u r * radialValL n R hn1 v r) ∂(radialMeasure n R) =
      ∫ r, q r * (radialRep n R hn1 u r * φ r) ∂(radialMeasure n R) :=
    MeasureTheory.integral_congr_ae
      (hu_rep.symm.mp (hv_val.mono fun r h1 h2 ↦ by dsimp only; rw [h1, h2]))
  have hmass : lam * ⟪radialValL n R hn1 u, radialValL n R hn1 v⟫_ℝ =
      ∫ r, lam * (radialRep n R hn1 u r * φ r) ∂(radialMeasure n R) := by
    rw [L2.inner_def, ← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_congr_ae (hu_rep.symm.mp (hv_val.mono fun r h1 h2 ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, h1, h2]; ring))
  have hsrc : ∫ r, f r * radialValL n R hn1 v r ∂(radialMeasure n R) =
      ∫ r, f r * φ r ∂(radialMeasure n R) :=
    MeasureTheory.integral_congr_ae (hv_val.mono fun r hr ↦ by dsimp only; rw [hr])
  have heq := hu v
  rw [radialForm_apply, hpot, hmass, hsrc] at heq
  have hdir : radialDirichletForm n R u v =
      -(∫ r, (q r * (radialRep n R hn1 u r * φ r) -
        lam * (radialRep n R hn1 u r * φ r) - f r * φ r) ∂(radialMeasure n R)) := by
    have hql_int : Integrable (fun r ↦ q r * (radialRep n R hn1 u r * φ r) -
        lam * (radialRep n R hn1 u r * φ r)) (radialMeasure n R) := hq_int.sub hl_int
    have hsub : ∫ r, (q r * (radialRep n R hn1 u r * φ r) -
        lam * (radialRep n R hn1 u r * φ r) - f r * φ r) ∂(radialMeasure n R) =
        (∫ r, q r * (radialRep n R hn1 u r * φ r) ∂(radialMeasure n R) -
          ∫ r, lam * (radialRep n R hn1 u r * φ r) ∂(radialMeasure n R)) -
          ∫ r, f r * φ r ∂(radialMeasure n R) := by
      rw [← MeasureTheory.integral_sub hq_int hl_int, ← MeasureTheory.integral_sub hql_int hf_int]
    linarith
  rw [hLHS, hdir, neg_inj, integral_radialMeasure,
    ← MeasureTheory.integral_indicator measurableSet_Ioo]
  refine (MeasureTheory.integral_congr_ae (ae_of_all _ fun r ↦ ?_)).symm
  by_cases hr : r ∈ Ioo 0 R
  · simp only [indicator_of_mem hr, smul_eq_mul, radialWeight_def]; ring
  · have hφ0 : (φ : ℝ → ℝ) r = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hr (φ.tsupport_subset h)
    simp [indicator_of_notMem hr, hφ0]

/-- Interior 1D weak derivative equation on `(a, b) ⊆ (0, R)`. -/
theorem IsWeakRadialInhomSol.hasWeakLineDerivOn_Ioo {f : ℝ → ℝ} {lam : ℝ} {u : RadialH10 n R}
    (hu : IsWeakRadialInhomSol hn hR hp hpn q f lam u) (hf : Integrable f (radialMeasure n R))
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ R) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun r ↦ radialWeight n r * radialDerivL n R (by omega) u r)
      (fun r ↦ radialWeight n r * ((q r - lam) * radialRep n R (by omega) u r - f r)) 1 :=
  (hu.hasWeakLineDerivOn_Ioo_zero_R hf).mono (Ioo_subset_Ioo ha hb)

/-- Interior 1D weak derivative equation for radial eigenfunctions on `(a, b) ⊆ (0, R)`. -/
theorem IsWeakRadialEigenSol.hasWeakLineDerivOn_Ioo {lam : ℝ} {u : RadialH10 n R}
    (hu : IsWeakRadialEigenSol hn hR hp hpn q lam u) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ R) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun r ↦ radialWeight n r * radialDerivL n R (by omega) u r)
      (fun r ↦ radialWeight n r * ((q r - lam) * radialRep n R (by omega) u r)) 1 := by
  simpa only [Pi.zero_apply, sub_zero] using
    (IsWeakRadialInhomSol.hasWeakLineDerivOn_Ioo hu (integrable_zero _ _ _) ha hb)

private lemma exists_weighted_cont_of_inhom {f : ℝ → ℝ} {lam : ℝ} {u : RadialH10 n R}
    (hu : IsWeakRadialInhomSol hn hR hp hpn q f lam u) (hf : Integrable f (radialMeasure n R)) :
    ∃ W : ℝ → ℝ, ContinuousOn W (Icc 0 R) ∧
      (fun r ↦ radialWeight n r * radialDerivL n R (by omega) u r) =ᵐ[
        volume.restrict (Ioo 0 R)] W ∧
      ∀ r ∈ Ioc 0 R, radialInhomDerivRep n R (by omega) u r = W r / radialWeight n r ∧
        radialWeight n r * radialInhomDerivRep n R (by omega) u r = W r := by
  obtain ⟨W, hW_cont, hW_ae⟩ := (hu.hasWeakLineDerivOn_Ioo_zero_R hf).exists_continuousOn_ae_eq
    (integrableOn_inhomRHS hn hR hp hpn q hf lam u)
  have hg_cont : ContinuousOn (fun r ↦ W r / radialWeight n r) (Ioc 0 R) :=
    (hW_cont.mono Ioc_subset_Icc_self).div (continuousOn_radialWeight n _)
      fun _ hr ↦ (radialWeight_pos hr.1).ne'
  have hg_ae : (fun r ↦ W r / radialWeight n r) =ᵐ[radialMeasure n R]
      radialDerivL n R (by omega) u := by
    rw [Filter.EventuallyEq, ae_radialMeasure_iff]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hW_ae] with r hr hrI
    rw [← hr hrI, mul_div_cancel_left₀ _ (radialWeight_pos hrI.1).ne']
  refine ⟨W, hW_cont, hW_ae, fun r hr ↦ ?_⟩
  have heq := radialInhomDerivRep_eq_of_continuousOn_ae_eq hg_cont hg_ae hr
  exact ⟨heq, by rw [heq, mul_div_cancel₀ _ (radialWeight_pos hr.1).ne']⟩

/-- Continuity of `radialInhomDerivRep u` on `(0, R]` for any weak inhomogeneous solution. -/
theorem IsWeakRadialInhomSol.continuousOn_derivRep {f : ℝ → ℝ} {lam : ℝ} {u : RadialH10 n R}
    (hu : IsWeakRadialInhomSol hn hR hp hpn q f lam u) (hf : Integrable f (radialMeasure n R)) :
    ContinuousOn (radialInhomDerivRep n R (by omega) u) (Ioc 0 R) := by
  obtain ⟨W, hW_cont, _, hW_eq⟩ := exists_weighted_cont_of_inhom hu hf
  exact ((hW_cont.mono Ioc_subset_Icc_self).div (continuousOn_radialWeight n _)
    fun _ hr ↦ (radialWeight_pos hr.1).ne').congr fun r hr ↦ (hW_eq r hr).1

/-- `radialInhomDerivRep u` agrees `radialMeasure n R`-a.e. with `radialDerivL u`. -/
theorem IsWeakRadialInhomSol.derivRep_ae_eq_radialDerivL {f : ℝ → ℝ} {lam : ℝ}
    {u : RadialH10 n R} (hu : IsWeakRadialInhomSol hn hR hp hpn q f lam u)
    (hf : Integrable f (radialMeasure n R)) :
    radialInhomDerivRep n R (by omega) u =ᵐ[radialMeasure n R] radialDerivL n R (by omega) u := by
  obtain ⟨W, _, hW_ae, hW_eq⟩ := exists_weighted_cont_of_inhom hu hf
  rw [Filter.EventuallyEq, ae_radialMeasure_iff]
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hW_ae] with r hr hrI
  rw [(hW_eq r ⟨hrI.1, hrI.2.le⟩).1, ← hr hrI, mul_div_cancel_left₀ _ (radialWeight_pos hrI.1).ne']

/-- Fundamental theorem of calculus on `[a, b] ⊆ (0, R]` for `radialInhomDerivRep`. -/
theorem IsWeakRadialInhomSol.integral_derivRep_eq_radialRep_sub {a b : ℝ} {f : ℝ → ℝ}
    {lam : ℝ} {u : RadialH10 n R} (hu : IsWeakRadialInhomSol hn hR hp hpn q f lam u)
    (hf : Integrable f (radialMeasure n R)) (ha : 0 < a) (hab : a ≤ b) (hbR : b ≤ R) :
    ∫ s in a..b, radialInhomDerivRep n R (by omega) u s =
      radialRep n R (by omega) u b - radialRep n R (by omega) u a := by
  rw [← integral_radialDerivL_eq_radialRep_sub (hn := by omega) ha hab hbR u]
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ b := by rw [ae_iff]; simp [measure_singleton b]
  filter_upwards [ae_radialMeasure_iff.mp (hu.derivRep_ae_eq_radialDerivL hf), hne]
    with s hs hsb hmem
  rw [uIoc_of_le hab] at hmem
  exact hs ⟨ha.trans hmem.1, (lt_of_le_of_ne hmem.2 hsb).trans_le hbR⟩

/-- Classical derivative within `Ioc 0 R` of `radialRep u` is `radialInhomDerivRep u`. -/
theorem IsWeakRadialInhomSol.hasDerivWithinAt_radialRep_Ioc {f : ℝ → ℝ} {lam : ℝ}
    {u : RadialH10 n R} (hu : IsWeakRadialInhomSol hn hR hp hpn q f lam u)
    (hf : Integrable f (radialMeasure n R)) {r : ℝ} (hr : r ∈ Ioc 0 R) :
    HasDerivWithinAt (radialRep n R (by omega) u)
      (radialInhomDerivRep n R (by omega) u r) (Ioc 0 R) r :=
  hasDerivWithinAt_radialRep_Ioc_of_continuousOn_ae_eq (hu.continuousOn_derivRep hf)
    (hu.derivRep_ae_eq_radialDerivL hf) hr

/-- Classical interior derivative `HasDerivAt` of `radialRep u` at every `r ∈ Ioo 0 R`. -/
theorem IsWeakRadialInhomSol.hasDerivAt_radialRep {f : ℝ → ℝ} {lam : ℝ} {u : RadialH10 n R}
    (hu : IsWeakRadialInhomSol hn hR hp hpn q f lam u) (hf : Integrable f (radialMeasure n R))
    {r : ℝ} (hr : r ∈ Ioo 0 R) :
    HasDerivAt (radialRep n R (by omega) u) (radialInhomDerivRep n R (by omega) u r) r :=
  (hu.hasDerivWithinAt_radialRep_Ioc hf ⟨hr.1, hr.2.le⟩).hasDerivAt
    (mem_of_superset (Ioo_mem_nhds hr.1 hr.2) Ioo_subset_Ioc_self)

/-- `radialRep u` is `C¹` on `(0, R)` (`ContDiffOn ℝ 1`) for any weak inhomogeneous solution. -/
theorem IsWeakRadialInhomSol.contDiffOn_radialRep {f : ℝ → ℝ} {lam : ℝ} {u : RadialH10 n R}
    (hu : IsWeakRadialInhomSol hn hR hp hpn q f lam u) (hf : Integrable f (radialMeasure n R)) :
    ContDiffOn ℝ 1 (radialRep n R (by omega) u) (Ioo 0 R) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioo 0 R)]
  refine ⟨fun r hr ↦ (hu.hasDerivAt_radialRep hf hr).differentiableAt.differentiableWithinAt, ?_⟩
  exact ((hu.continuousOn_derivRep hf).mono Ioo_subset_Ioc_self).congr fun r hr ↦
    (hu.hasDerivAt_radialRep hf hr).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioo 0 R r hr)

/-- Exact integrated quasi-derivative equation on `(0, R]` for `s, t ∈ Ioc 0 R`. -/
theorem IsWeakRadialInhomSol.weighted_derivRep_sub_eq_integral {s t : ℝ} {f : ℝ → ℝ} {lam : ℝ}
    {u : RadialH10 n R} (hu : IsWeakRadialInhomSol hn hR hp hpn q f lam u)
    (hf : Integrable f (radialMeasure n R)) (hs : s ∈ Ioc 0 R) (ht : t ∈ Ioc 0 R) :
    radialWeight n t * radialInhomDerivRep n R (by omega) u t -
      radialWeight n s * radialInhomDerivRep n R (by omega) u s =
      ∫ τ in s..t, radialWeight n τ * ((q τ - lam) * radialRep n R (by omega) u τ - f τ) := by
  obtain ⟨W, hW_cont, hW_ae, hW_eq⟩ := exists_weighted_cont_of_inhom hu hf
  rw [(hW_eq t ht).2, (hW_eq s hs).2]
  exact ((hu.hasWeakLineDerivOn_Ioo_zero_R hf).integral_eq_sub
    (integrableOn_inhomRHS hn hR hp hpn q hf lam u) hW_cont hW_ae
    (Ioc_subset_Icc_self hs) (Ioc_subset_Icc_self ht)).symm

/-- Absolute continuity of `r ↦ w(r) u'(r)` on every compact `[a, b] ⊆ (0, R]`. -/
theorem IsWeakRadialInhomSol.absolutelyContinuousOnInterval_weighted_derivRep {a b : ℝ}
    {f : ℝ → ℝ} {lam : ℝ} {u : RadialH10 n R}
    (hu : IsWeakRadialInhomSol hn hR hp hpn q f lam u) (hf : Integrable f (radialMeasure n R))
    (ha : 0 < a) (hab : a ≤ b) (hbR : b ≤ R) :
    AbsolutelyContinuousOnInterval
      (fun r ↦ radialWeight n r * radialInhomDerivRep n R (by omega) u r) a b := by
  obtain ⟨W, hW_cont, hW_ae, hW_eq⟩ := exists_weighted_cont_of_inhom hu hf
  have hac : AbsolutelyContinuousOnInterval W a b :=
    ((hu.hasWeakLineDerivOn_Ioo_zero_R hf).absolutelyContinuousOnInterval
      (integrableOn_inhomRHS hn hR hp hpn q hf lam u) hW_cont hW_ae hR.le).mono
      (by rw [uIcc_of_le hab, uIcc_of_le hR.le]; exact Icc_subset_Icc ha.le hbR)
  exact hac.congr fun r hr ↦ by
    rw [uIcc_of_le hab] at hr; exact ((hW_eq r ⟨ha.trans_le hr.1, hr.2.trans hbR⟩).2).symm

/-- Almost-everywhere classical derivative of `r ↦ w(r) u'(r)` on `(0, R)`. -/
theorem IsWeakRadialInhomSol.ae_hasDerivAt_weighted_derivRep {f : ℝ → ℝ} {lam : ℝ}
    {u : RadialH10 n R} (hu : IsWeakRadialInhomSol hn hR hp hpn q f lam u)
    (hf : Integrable f (radialMeasure n R)) :
    ∀ᵐ r, r ∈ Ioo 0 R →
      HasDerivAt (fun s ↦ radialWeight n s * radialInhomDerivRep n R (by omega) u s)
        (radialWeight n r * ((q r - lam) * radialRep n R (by omega) u r - f r)) r := by
  obtain ⟨W, hW_cont, hW_ae, hW_eq⟩ := exists_weighted_cont_of_inhom hu hf
  have hae := (hu.hasWeakLineDerivOn_Ioo_zero_R hf).ae_hasDerivAt
    (hW_cont.mono Ioo_subset_Icc_self) hW_ae hR.le
  filter_upwards [hae] with r hr hrI
  refine (hr (uIoc_of_le hR.le ▸ ⟨hrI.1, hrI.2.le⟩)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hrI.1 hrI.2] with s hs; exact (hW_eq s ⟨hs.1, hs.2.le⟩).2

/-- Specialization of `continuousOn_derivRep` to radial eigenfunctions. -/
theorem IsWeakRadialEigenSol.continuousOn_derivRep {lam : ℝ} {u : RadialH10 n R}
    (hu : IsWeakRadialEigenSol hn hR hp hpn q lam u) :
    ContinuousOn (radialEigDerivRep n R (by omega) u) (Ioc 0 R) :=
  IsWeakRadialInhomSol.continuousOn_derivRep hu (integrable_zero _ _ _)

/-- Specialization of `hasDerivAt_radialRep` to radial eigenfunctions. -/
theorem IsWeakRadialEigenSol.hasDerivAt_radialRep {lam : ℝ} {u : RadialH10 n R}
    (hu : IsWeakRadialEigenSol hn hR hp hpn q lam u) {r : ℝ} (hr : r ∈ Ioo 0 R) :
    HasDerivAt (radialRep n R (by omega) u) (radialEigDerivRep n R (by omega) u r) r :=
  IsWeakRadialInhomSol.hasDerivAt_radialRep hu (integrable_zero _ _ _) hr

/-- Specialization of `absolutelyContinuousOnInterval_weighted_derivRep` to eigenfunctions. -/
theorem IsWeakRadialEigenSol.absolutelyContinuousOnInterval_weighted_derivRep {a b : ℝ} {lam : ℝ}
    {u : RadialH10 n R} (hu : IsWeakRadialEigenSol hn hR hp hpn q lam u)
    (ha : 0 < a) (hab : a ≤ b) (hbR : b ≤ R) :
    AbsolutelyContinuousOnInterval
      (fun r ↦ radialWeight n r * radialEigDerivRep n R (by omega) u r) a b :=
  IsWeakRadialInhomSol.absolutelyContinuousOnInterval_weighted_derivRep hu
    (integrable_zero _ _ _) ha hab hbR

/-- Whenever `q` agrees a.e. on `(a, b) ⊆ (0, R)` with a continuous profile `Q` on `[a, b]`,
`(radialRep u, w * radialEigDerivRep u)` satisfies `ODE.IsSturmLiouvilleSolOn` on `Icc a b`. -/
theorem IsWeakRadialEigenSol.isSturmLiouvilleSolOn_of_continuousOn {a b : ℝ} {Q : ℝ → ℝ}
    {lam : ℝ} {u : RadialH10 n R} (hu : IsWeakRadialEigenSol hn hR hp hpn q lam u)
    (ha : 0 < a) (hab : a ≤ b) (hbR : b ≤ R) (hQ : ContinuousOn Q (Icc a b))
    (hqQ : ∀ᵐ r ∂volume.restrict (Ioo a b), q r = Q r) :
    ODE.IsSturmLiouvilleSolOn (radialWeight n) (fun r ↦ radialWeight n r * (lam - Q r))
      (radialRep n R (by omega) u)
      (fun r ↦ radialWeight n r * radialEigDerivRep n R (by omega) u r) (Icc a b) := by
  have hn1 : 1 ≤ n := by omega
  have hsubIoc : Icc a b ⊆ Ioc 0 R := fun _ hs ↦ ⟨ha.trans_le hs.1, hs.2.trans hbR⟩
  rw [ODE.isSturmLiouvilleSolOn_iff]
  intro t ht
  have hwpos : 0 < radialWeight n t := radialWeight_pos (hsubIoc ht).1
  have hleft : HasDerivWithinAt (radialRep n R hn1 u)
      ((radialWeight n t * radialEigDerivRep n R hn1 u t) / radialWeight n t) (Icc a b) t := by
    rw [mul_div_cancel_left₀ _ hwpos.ne']
    exact (IsWeakRadialInhomSol.hasDerivWithinAt_radialRep_Ioc hu
      (integrable_zero _ _ _) (hsubIoc ht)).mono hsubIoc
  refine ⟨hwpos, hleft, ?_⟩
  let G : ℝ → ℝ := fun s ↦ radialWeight n s * ((Q s - lam) * radialRep n R hn1 u s)
  have hG_cont : ContinuousOn G (Icc a b) := (continuousOn_radialWeight n _).mul
    ((hQ.sub continuousOn_const).mul ((continuousOn_radialRep u).mono hsubIoc))
  have hprim : HasDerivWithinAt
      (fun r ↦ radialWeight n a * radialEigDerivRep n R hn1 u a + ∫ s in a..r, G s)
      (G t) (Icc a b) t := by
    let _ : Fact (t ∈ Icc a b) := ⟨ht⟩
    simpa using (intervalIntegral.integral_hasDerivWithinAt_right (s := Icc a b)
      ((hG_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      (hG_cont.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Icc t)
      (hG_cont t ht)).const_add (radialWeight n a * radialEigDerivRep n R hn1 u a)
  have heq : EqOn (fun r ↦ radialWeight n r * radialEigDerivRep n R hn1 u r)
      (fun r ↦ radialWeight n a * radialEigDerivRep n R hn1 u a + ∫ s in a..r, G s)
      (Icc a b) := fun r hr ↦ by
    have hsub := IsWeakRadialInhomSol.weighted_derivRep_sub_eq_integral hu
      (integrable_zero _ _ _) ⟨ha, hab.trans hbR⟩ (hsubIoc hr)
    have hint : (∫ s in a..r, radialWeight n s *
        ((q s - lam) * radialRep n R hn1 u s - (0 : ℝ → ℝ) s)) = ∫ s in a..r, G s := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ s : ℝ ∂volume, s ≠ r := by rw [ae_iff]; simp [measure_singleton r]
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hqQ, hne] with s hs hsr hmem
      rw [uIoc_of_le hr.1] at hmem
      simp [G, hs ⟨hmem.1, (lt_of_le_of_ne hmem.2 hsr).trans_le hr.2⟩]
    simp only [radialEigDerivRep_apply]; linarith
  exact (hprim.congr heq (heq ht)).congr_deriv (by dsimp only [G]; ring)

end Regularity

/-! ### 3. Local `C¹([a, R])` Convergence (`tendstoUniformlyOn_radialEigDerivRep`) -/

private lemma setIntegral_weighted_abs_lp_le {n : ℕ} {R s t : ℝ} {p : ℝ≥0∞}
    (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (q : Lp ℝ p (radialMeasure n R)) (hs0 : 0 ≤ s) (hst : s ≤ t) (htR : t ≤ R) :
    ∫ τ in Ioo s t, radialWeight n τ * |q τ| ≤
      ‖q‖ * (R ^ (n - 1) * (t - s)) ^ (1 - 1 / p.toReal) := by
  have _ := fact_one_le_of_nat_div_two_lt hn hp hpn
  have hp1 : 1 < p := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).mp
    (by simpa using one_lt_toReal_p hn hpn)
  let ind : ℝ → ℝ := (Ioo s t).indicator fun _ ↦ (1 : ℝ)
  have hind_sm : AEStronglyMeasurable ind (radialMeasure n R) :=
    (measurable_const.indicator measurableSet_Ioo).aestronglyMeasurable
  have h1 := MeasureTheory.eLpNorm_le_eNorm_mul_eLpNorm_mul_eLpNorm (ContinuousLinearMap.mul ℝ ℝ)
    (p := p) (q := ENNReal.conjExponent p) (r := 1) (Lp.aestronglyMeasurable q).norm hind_sm
  have hind_le := MeasureTheory.eLpNorm_indicator_const_le (μ := radialMeasure n R) (s := Ioo s t)
    (ENNReal.conjExponent p) measurableSet_Ioo.nullMeasurableSet (c := (1 : ℝ))
  have hmeas_le : radialMeasure n R (Ioo s t) ≤ ENNReal.ofReal (R ^ (n - 1) * (t - s)) := by
    rw [← lintegral_indicator_one measurableSet_Ioo, lintegral_radialMeasure,
      ENNReal.ofReal_mul (pow_nonneg hR.le _), ← Real.volume_Ioo, ← setLIntegral_const,
      ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_mono fun τ ↦ ?_
    by_cases hτ : τ ∈ Ioo s t
    · have hτ0 : τ ∈ Ioo 0 R := Ioo_subset_Ioo hs0 htR hτ
      simp only [indicator_of_mem hτ0, indicator_of_mem hτ, Pi.one_apply, mul_one]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hs0.trans hτ.1.le) (hτ.2.le.trans htR) _)
    · by_cases hτ0 : τ ∈ Ioo 0 R <;> simp [hτ, hτ0]
  have hctop := ((ENNReal.HolderConjugate.lt_top_iff_one_lt (ENNReal.conjExponent p) p).mpr hp1).ne
  have hexp : 1 / (ENNReal.conjExponent p).toReal = 1 - 1 / p.toReal := by
    have hc := ENNReal.HolderConjugate.toReal_of_ne_top hp hctop
    linarith [hc.inv_add_inv_eq_one, one_div p.toReal, one_div (ENNReal.conjExponent p).toReal]
  have hq_norm : eLpNorm (fun τ ↦ ‖(q : ℝ → ℝ) τ‖) p (radialMeasure n R) = ‖q‖ₑ :=
    (eLpNorm_norm (q : ℝ → ℝ) (Lp.aestronglyMeasurable q)).trans (Lp.eNorm_def q).symm
  have henn : eLpNorm (fun τ ↦ ‖(q : ℝ → ℝ) τ‖ * ind τ) 1 (radialMeasure n R) ≤
      ‖q‖ₑ * ENNReal.ofReal ((R ^ (n - 1) * (t - s)) ^ (1 - 1 / p.toReal)) := by
    have hmul1 : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ ≤ 1 := by simp
    have hrpow : radialMeasure n R (Ioo s t) ^ (1 / (ENNReal.conjExponent p).toReal) ≤
        ENNReal.ofReal ((R ^ (n - 1) * (t - s)) ^ (1 - 1 / p.toReal)) := by
      rw [hexp, ← ENNReal.ofReal_rpow_of_nonneg
        (mul_nonneg (pow_nonneg hR.le _) (sub_nonneg.mpr hst)) (by rw [← hexp]; positivity)]
      exact ENNReal.rpow_le_rpow hmeas_le (by rw [← hexp]; positivity)
    calc eLpNorm (fun τ ↦ ‖(q : ℝ → ℝ) τ‖ * ind τ) 1 (radialMeasure n R)
        ≤ 1 * ‖q‖ₑ * (1 * radialMeasure n R (Ioo s t) ^ (1 / (ENNReal.conjExponent p).toReal)) := by
          refine h1.trans ?_; rw [hq_norm]
          have h2 : eLpNorm ind (ENNReal.conjExponent p) (radialMeasure n R) ≤
              1 * radialMeasure n R (Ioo s t) ^ (1 / (ENNReal.conjExponent p).toReal) :=
            hind_le.trans (by simp)
          gcongr
      _ ≤ ‖q‖ₑ * ENNReal.ofReal ((R ^ (n - 1) * (t - s)) ^ (1 - 1 / p.toReal)) := by
          simp only [one_mul]; gcongr
  have hint_eq : ∫ τ in Ioo s t, radialWeight n τ * |q τ| =
      (eLpNorm (fun τ ↦ ‖(q : ℝ → ℝ) τ‖ * ind τ) 1 (radialMeasure n R)).toReal := by
    have hsm : AEStronglyMeasurable (fun τ ↦ ‖(q : ℝ → ℝ) τ‖ * ind τ) (radialMeasure n R) :=
      (Lp.aestronglyMeasurable q).norm.mul hind_sm
    rw [eLpNorm_one_eq_lintegral_eNorm hsm, ← integral_norm_eq_lintegral_eNorm hsm,
      integral_radialMeasure]
    calc ∫ τ in Ioo s t, radialWeight n τ * |q τ|
        = ∫ τ in Ioo 0 R, (Ioo s t).indicator (fun τ ↦ τ ^ (n - 1) * |q τ|) τ := by
            rw [setIntegral_indicator measurableSet_Ioo,
              inter_eq_right.mpr (Ioo_subset_Ioo hs0 htR)]; rfl
      _ = ∫ τ in Ioo 0 R, τ ^ (n - 1) • ‖‖(q : ℝ → ℝ) τ‖ * ind τ‖ :=
            setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ by
              by_cases hτ : τ ∈ Ioo s t <;> simp [ind, hτ, Real.norm_eq_abs, smul_eq_mul]
  rw [hint_eq]
  simpa [ENNReal.toReal_mul, toReal_eNorm, ENNReal.toReal_ofReal (Real.rpow_nonneg
    (mul_nonneg (pow_nonneg hR.le _) (sub_nonneg.mpr hst)) _)] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top ENNReal.ofReal_ne_top) henn

private lemma tendstoUniformlyOn_deriv_of_equicontinuous {a b : ℝ} (hab : a < b)
    {f df : ℕ → ℝ → ℝ} {f₀ df₀ : ℝ → ℝ}
    (hf : ∀ k r, r ∈ Icc a b → HasDerivWithinAt (f k) (df k r) (Icc a b) r)
    (hf₀ : ∀ r ∈ Icc a b, HasDerivWithinAt f₀ (df₀ r) (Icc a b) r)
    (hdf₀_cont : ContinuousOn df₀ (Icc a b))
    (hf_unif : TendstoUniformlyOn f f₀ atTop (Icc a b))
    (hequi : ∀ ε > 0, ∃ δ > 0, ∀ k r s, r ∈ Icc a b → s ∈ Icc a b → |r - s| ≤ δ →
      |df k r - df k s| < ε) :
    TendstoUniformlyOn df df₀ atTop (Icc a b) := by
  classical
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁, heq₁⟩ := hequi (ε / 3) (by linarith)
  obtain ⟨δ₂, hδ₂, heq₂⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hdf₀_cont) (ε / 3) (by linarith)
  let δ : ℝ := min (min δ₁ (δ₂ / 2)) ((b - a) / 2)
  have hδ : 0 < δ := lt_min (lt_min hδ₁ (half_pos hδ₂)) (by linarith)
  have hδ1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ < δ₂ := (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₂))
  have hδba : δ ≤ (b - a) / 2 := min_le_right _ _
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hf_unif) (δ * ε / 6) (by positivity)]
    with k hk r hr
  let s : ℝ := if r ≤ (a + b) / 2 then r + δ else r - δ
  have hs_mem : s ∈ Icc a b ∧ (r < s ∧ s - r = δ ∨ s < r ∧ r - s = δ) := by
    dsimp only [s]; split_ifs
    · exact ⟨⟨by linarith [hr.1], by linarith⟩, Or.inl ⟨by linarith, by ring⟩⟩
    · exact ⟨⟨by linarith, by linarith [hr.2]⟩, Or.inr ⟨by linarith, by ring⟩⟩
  have hmvt : ∀ (g dg : ℝ → ℝ), (∀ t ∈ Icc a b, HasDerivWithinAt g (dg t) (Icc a b) t) →
      ∃ ξ ∈ Icc a b, |r - ξ| ≤ δ ∧ dg ξ = (g s - g r) / (s - r) := fun g dg hg ↦ by
    rcases hs_mem.2 with ⟨hrs, _⟩ | ⟨hsr, _⟩
    · have hsub : Icc r s ⊆ Icc a b := Icc_subset_Icc hr.1 hs_mem.1.2
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g dg hrs
        (fun t ht ↦ (hg t (hsub ht)).continuousWithinAt.mono hsub)
        (fun t ht ↦ ((hg t (hsub (Ioo_subset_Icc_self ht))).mono hsub).hasDerivAt
          (Icc_mem_nhds ht.1 ht.2))
      exact ⟨ξ, hsub (Ioo_subset_Icc_self hξ),
        by rw [abs_sub_comm, abs_of_nonneg (by linarith [hξ.1])]; linarith [hξ.2], hslope⟩
    · have hsub : Icc s r ⊆ Icc a b := Icc_subset_Icc hs_mem.1.1 hr.2
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g dg hsr
        (fun t ht ↦ (hg t (hsub ht)).continuousWithinAt.mono hsub)
        (fun t ht ↦ ((hg t (hsub (Ioo_subset_Icc_self ht))).mono hsub).hasDerivAt
          (Icc_mem_nhds ht.1 ht.2))
      refine ⟨ξ, hsub (Ioo_subset_Icc_self hξ),
        by rw [abs_of_nonneg (by linarith [hξ.2])]; linarith [hξ.1], ?_⟩
      rw [hslope, ← neg_sub r s, ← neg_sub (g r) (g s), neg_div_neg_eq]
  obtain ⟨ξk, hξk_mem, hξk_dist, hξk_eq⟩ := hmvt (f k) (df k) (hf k)
  obtain ⟨ξ₀, hξ₀_mem, hξ₀_dist, hξ₀_eq⟩ := hmvt f₀ df₀ hf₀
  have habs_sr : |s - r| = δ := by
    rcases hs_mem.2 with ⟨_, h⟩ | ⟨_, h⟩
    · rw [h, abs_of_pos hδ]
    · rw [abs_sub_comm, h, abs_of_pos hδ]
  have h1 : |df k r - df k ξk| < ε / 3 := heq₁ k r ξk hr hξk_mem (hξk_dist.trans hδ1)
  have h3 : |df₀ ξ₀ - df₀ r| < ε / 3 := by
    simpa [Real.dist_eq, abs_sub_comm] using
      heq₂ r hr ξ₀ hξ₀_mem (by simpa [Real.dist_eq] using hξ₀_dist.trans_lt hδ2)
  have h2 : |df k ξk - df₀ ξ₀| < ε / 3 := by
    have hfr := hk r hr; have hfs := hk s hs_mem.1
    rw [Real.dist_eq] at hfr hfs
    rw [hξk_eq, hξ₀_eq, ← sub_div, abs_div, habs_sr, div_lt_iff₀ hδ]
    have htri : |(f k s - f k r) - (f₀ s - f₀ r)| ≤ |f₀ r - f k r| + |f₀ s - f k s| := by
      rw [show (f k s - f k r) - (f₀ s - f₀ r) = (f₀ r - f k r) - (f₀ s - f k s) by ring]
      exact abs_sub _ _
    linarith
  rw [Real.dist_eq, abs_sub_comm]
  have hsum : |df k r - df₀ r| ≤ |df k r - df k ξk| + |df k ξk - df₀ ξ₀| + |df₀ ξ₀ - df₀ r| := by
    rw [show df k r - df₀ r = (df k r - df k ξk) + (df k ξk - df₀ ξ₀) + (df₀ ξ₀ - df₀ r) by ring]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

/-- **Local `C¹([a, R])` convergence of radial eigenfunctions**: for `0 < a < R`, if `‖q_k‖ ≤ M`,
`lam_k → lam₀`, and `radialRep (u_k) → radialRep u₀` uniformly on `[a, R]`, then
`radialEigDerivRep (u_k) → radialEigDerivRep u₀` uniformly on `[a, R]`. -/
theorem tendstoUniformlyOn_radialEigDerivRep {n : ℕ} {R a M : ℝ} {p : ℝ≥0∞}
    (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (ha : 0 < a) (haR : a < R) {q : ℕ → Lp ℝ p (radialMeasure n R)}
    {q₀ : Lp ℝ p (radialMeasure n R)} {lam : ℕ → ℝ} {lam₀ : ℝ}
    {u : ℕ → RadialH10 n R} {u₀ : RadialH10 n R}
    (hq_bd : ∀ k, ‖q k‖ ≤ M) (hlam : Tendsto lam atTop (𝓝 lam₀))
    (hu_eig : ∀ k, IsWeakRadialEigenSol hn hR hp hpn (q k) (lam k) (u k))
    (hu₀_eig : IsWeakRadialEigenSol hn hR hp hpn q₀ lam₀ u₀)
    (hu_unif : TendstoUniformlyOn (fun k r ↦ radialRep n R (by omega) (u k) r)
      (radialRep n R (by omega) u₀) atTop (Icc a R)) :
    TendstoUniformlyOn (fun k r ↦ radialEigDerivRep n R (by omega) (u k) r)
      (radialEigDerivRep n R (by omega) u₀) atTop (Icc a R) := by
  have _ := fact_one_le_of_nat_div_two_lt hn hp hpn
  have hn1 : 1 ≤ n := by omega
  have hsubIoc : Icc a R ⊆ Ioc 0 R := fun _ hr ↦ ⟨ha.trans_le hr.1, hr.2⟩
  have hM0 : 0 ≤ M := (norm_nonneg (q 0)).trans (hq_bd 0)
  obtain ⟨L, hL⟩ := (Metric.isBounded_range_of_tendsto _ hlam).exists_norm_le
  have hlam_bd : ∀ k, |lam k| ≤ max L 0 := fun k ↦
    (show |lam k| ≤ L by simpa [Real.norm_eq_abs] using hL _ ⟨k, rfl⟩).trans (le_max_left _ _)
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_radialRep (hn := hn1) u₀).mono hsubIoc)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hu_unif) 1 one_pos)
  have hfin : ∀ k, ∃ Bk, ∀ r ∈ Icc a R, |radialRep n R hn1 (u k) r| ≤ Bk := fun k ↦
    let ⟨Bk, hBk⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((continuousOn_radialRep (hn := hn1) (u k)).mono hsubIoc)
    ⟨Bk, fun r hr ↦ by simpa [Real.norm_eq_abs] using hBk r hr⟩
  choose Bfin hBfin using hfin
  let Bsum : ℝ := max B₀ 0 + 1 + ∑ j ∈ Finset.range N₀, max (Bfin j) 0
  have hBsum_pos : 0 < Bsum := add_pos_of_pos_of_nonneg
    (add_pos_of_nonneg_of_pos (le_max_right _ _) zero_lt_one)
    (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
  have hu_bd : ∀ k, ∀ r ∈ Icc a R, |radialRep n R hn1 (u k) r| ≤ Bsum := fun k r hr ↦ by
    by_cases hk : N₀ ≤ k
    · have h1 := hN₀ k hk r hr; rw [Real.dist_eq, abs_sub_comm] at h1
      have h0 : |radialRep n R hn1 u₀ r| ≤ max B₀ 0 :=
        (show |radialRep n R hn1 u₀ r| ≤ B₀ by
          simpa [Real.norm_eq_abs] using hB₀ r hr).trans (le_max_left _ _)
      have hsn : 0 ≤ ∑ j ∈ Finset.range N₀, max (Bfin j) 0 :=
        Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
      dsimp only [Bsum]
      linarith [abs_sub_abs_le_abs_sub (radialRep n R hn1 (u k) r) (radialRep n R hn1 u₀ r)]
    · have hle : max (Bfin k) 0 ≤ ∑ j ∈ Finset.range N₀, max (Bfin j) 0 :=
        Finset.single_le_sum (fun _ _ ↦ le_max_right _ _) (Finset.mem_range.mpr (not_le.mp hk))
      dsimp only [Bsum]; linarith [hBfin k r hr, le_max_left (Bfin k) 0, le_max_right B₀ 0]
  let α : ℝ := 1 - 1 / p.toReal
  have hα : 0 < α := by
    have hp1 := one_lt_toReal_p hn hpn
    dsimp only [α]; linarith [(div_lt_one (by linarith : 0 < p.toReal)).mpr hp1]
  have hw_diff : ∀ k, ∀ r s, r ∈ Icc a R → s ∈ Icc a R →
      |radialWeight n r * radialEigDerivRep n R hn1 (u k) r -
        radialWeight n s * radialEigDerivRep n R hn1 (u k) s| ≤
        Bsum * (M * (R ^ (n - 1) * |r - s|) ^ α + R ^ (n - 1) * max L 0 * |r - s|) := by
    intro k r s hr hs
    wlog hsr : s ≤ r generalizing r s
    · rw [abs_sub_comm, abs_sub_comm r s]; exact this s r hs hr (le_of_not_ge hsr)
    rw [abs_of_nonneg (sub_nonneg.mpr hsr), radialEigDerivRep_apply, radialEigDerivRep_apply,
      IsWeakRadialInhomSol.weighted_derivRep_sub_eq_integral (hu_eig k) (integrable_zero _ _ _)
        (hsubIoc hs) (hsubIoc hr), intervalIntegral.integral_of_le hsr,
      integral_Ioc_eq_integral_Ioo]
    have hF_int : IntegrableOn (fun τ ↦ radialWeight n τ *
        ((q k τ - lam k) * radialRep n R hn1 (u k) τ - (0 : ℝ → ℝ) τ)) (Ioo s r) :=
      (integrableOn_inhomRHS hn hR hp hpn (q k) (integrable_zero _ _ _) (lam k) (u k)).mono_set
        (Ioo_subset_Ioo (ha.le.trans hs.1) hr.2)
    have hq_int : IntegrableOn (fun τ ↦ radialWeight n τ * |q k τ|) (Ioo s r) :=
      ((integrable_radialMeasureOn_iff (n := n) (a := 0) (b := R) le_rfl).mp
        (integrable_radialMeasure_of_lp hn hp hpn (q k)).abs).mono_set
        (Ioo_subset_Ioo (ha.le.trans hs.1) hr.2)
    have hc_int : IntegrableOn (fun _ : ℝ ↦ R ^ (n - 1) * max L 0) (Ioo s r) :=
      integrableOn_const measure_Ioo_lt_top.ne
    refine abs_integral_le_integral_abs.trans ((integral_mono_ae hF_int.abs
      ((hq_int.add hc_int).const_mul Bsum) ?_).trans ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      have hτI : τ ∈ Icc a R := ⟨hs.1.trans hτ.1.le, hτ.2.le.trans hr.2⟩
      have hw_nn : 0 ≤ radialWeight n τ := radialWeight_nonneg (ha.le.trans hτI.1)
      have hw_le : radialWeight n τ ≤ R ^ (n - 1) := pow_le_pow_left₀ (ha.le.trans hτI.1) hτI.2 _
      simp only [Pi.zero_apply, sub_zero, abs_mul, abs_of_nonneg hw_nn]
      calc radialWeight n τ * (|q k τ - lam k| * |radialRep n R hn1 (u k) τ|)
          ≤ radialWeight n τ * ((|q k τ| + max L 0) * Bsum) :=
            mul_le_mul_of_nonneg_left (mul_le_mul
              ((abs_sub _ _).trans (add_le_add le_rfl (hlam_bd k))) (hu_bd k τ hτI)
              (abs_nonneg _) (add_nonneg (abs_nonneg _) (le_max_right _ _))) hw_nn
        _ ≤ Bsum * (radialWeight n τ * |q k τ| + R ^ (n - 1) * max L 0) := by
            nlinarith [mul_le_mul_of_nonneg_right hw_le (le_max_right L 0)]
    · rw [MeasureTheory.integral_const_mul]
      dsimp only [Pi.add_apply]
      rw [MeasureTheory.integral_add hq_int hc_int,
        setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hsr, mul_comm (r - s)]
      gcongr
      exact (setIntegral_weighted_abs_lp_le hn hR hp hpn (q k) (ha.le.trans hs.1) hsr hr.2).trans
        (mul_le_mul_of_nonneg_right (hq_bd k)
          (Real.rpow_nonneg (mul_nonneg (pow_nonneg hR.le _) (sub_nonneg.mpr hsr)) _))
  have hw_bd : ∀ k, ∀ r ∈ Icc a R,
      |radialWeight n r * radialEigDerivRep n R hn1 (u k) r| ≤
        R ^ (n - 1) * (2 * Bsum / (R - a)) +
          Bsum * (M * (R ^ (n - 1) * (R - a)) ^ α + R ^ (n - 1) * max L 0 * (R - a)) := by
    intro k r hr
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (radialRep n R hn1 (u k))
      (radialEigDerivRep n R hn1 (u k)) haR
      ((continuousOn_radialRep (hn := hn1) (u k)).mono hsubIoc)
      (fun t ht ↦ (hu_eig k).hasDerivAt_radialRep ⟨ha.trans ht.1, ht.2⟩)
    have hξI : ξ ∈ Icc a R := Ioo_subset_Icc_self hξ
    have hdξ : |radialEigDerivRep n R hn1 (u k) ξ| ≤ 2 * Bsum / (R - a) := by
      rw [hslope, abs_div, abs_of_pos (sub_pos.mpr haR)]
      exact div_le_div_of_nonneg_right
        ((abs_sub _ _).trans (by linarith [hu_bd k R ⟨haR.le, le_rfl⟩, hu_bd k a ⟨le_rfl, haR.le⟩]))
        (sub_pos.mpr haR).le
    have hwξ : |radialWeight n ξ * radialEigDerivRep n R hn1 (u k) ξ| ≤
        R ^ (n - 1) * (2 * Bsum / (R - a)) := by
      rw [abs_mul, abs_of_nonneg (radialWeight_nonneg (ha.le.trans hξI.1))]
      exact mul_le_mul (pow_le_pow_left₀ (ha.le.trans hξI.1) hξI.2 _) hdξ (abs_nonneg _)
        (pow_nonneg hR.le _)
    have hrξ : |r - ξ| ≤ R - a := abs_sub_le_iff.mpr ⟨by linarith [hr.2, hξI.1],
      by linarith [hr.1, hξI.2]⟩
    have hmono : Bsum * (M * (R ^ (n - 1) * |r - ξ|) ^ α + R ^ (n - 1) * max L 0 * |r - ξ|) ≤
        Bsum * (M * (R ^ (n - 1) * (R - a)) ^ α + R ^ (n - 1) * max L 0 * (R - a)) := by gcongr
    linarith [hw_diff k r ξ hr hξI,
      abs_sub_abs_le_abs_sub (radialWeight n r * radialEigDerivRep n R hn1 (u k) r)
        (radialWeight n ξ * radialEigDerivRep n R hn1 (u k) ξ)]
  refine tendstoUniformlyOn_deriv_of_equicontinuous haR
    (fun k r hr ↦ (IsWeakRadialInhomSol.hasDerivWithinAt_radialRep_Ioc (hu_eig k)
      (integrable_zero _ _ _) (hsubIoc hr)).mono hsubIoc)
    (fun r hr ↦ (IsWeakRadialInhomSol.hasDerivWithinAt_radialRep_Ioc hu₀_eig
      (integrable_zero _ _ _) (hsubIoc hr)).mono hsubIoc)
    (hu₀_eig.continuousOn_derivRep.mono hsubIoc) hu_unif ?_
  intro ε hε
  let Wmax : ℝ := R ^ (n - 1) * (2 * Bsum / (R - a)) +
    Bsum * (M * (R ^ (n - 1) * (R - a)) ^ α + R ^ (n - 1) * max L 0 * (R - a)) + 1
  have hWmax : 0 < Wmax := by have : 0 < R - a := sub_pos.mpr haR; dsimp [Wmax]; positivity
  obtain ⟨δw, hδw, hucw⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous ((continuousOn_radialWeight n _).inv₀
      fun _ hr ↦ (radialWeight_pos (ha.trans_le hr.1)).ne'))
    (ε / (2 * Wmax)) (div_pos hε (by positivity))
  let Φ : ℝ → ℝ := fun d ↦
    (a ^ (n - 1))⁻¹ * (Bsum * (M * (R ^ (n - 1) * |d|) ^ α + R ^ (n - 1) * max L 0 * |d|))
  have hΦ_cont : Continuous Φ :=
    continuous_const.mul (continuous_const.mul ((continuous_const.mul
      ((continuous_const.mul continuous_abs).rpow_const fun _ ↦ Or.inr hα.le)).add (by fun_prop)))
  obtain ⟨δΦ, hδΦ, hltΦ⟩ := Metric.continuousAt_iff.mp hΦ_cont.continuousAt (ε / 2) (half_pos hε)
  refine ⟨min (δw / 2) (δΦ / 2), lt_min (half_pos hδw) (half_pos hδΦ), fun k r s hr hs hrs ↦ ?_⟩
  have hrs_w : dist r s < δw :=
    (show dist r s ≤ δw / 2 by simpa [Real.dist_eq] using hrs.trans (min_le_left _ _)).trans_lt
      (half_lt_self hδw)
  have hrs_Φ : dist |r - s| 0 < δΦ := by
    simpa [Real.dist_eq] using hrs.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδΦ))
  let Wr := radialWeight n r * radialEigDerivRep n R hn1 (u k) r
  let Ws := radialWeight n s * radialEigDerivRep n R hn1 (u k) s
  rw [show radialEigDerivRep n R hn1 (u k) r = (radialWeight n r)⁻¹ * Wr from
      (inv_mul_cancel_left₀ (radialWeight_pos (ha.trans_le hr.1)).ne' _).symm,
    show radialEigDerivRep n R hn1 (u k) s = (radialWeight n s)⁻¹ * Ws from
      (inv_mul_cancel_left₀ (radialWeight_pos (ha.trans_le hs.1)).ne' _).symm]
  have hpart1 : |((radialWeight n r)⁻¹ - (radialWeight n s)⁻¹) * Wr| < ε / 2 := by
    rw [abs_mul]
    have h1 : |(radialWeight n r)⁻¹ - (radialWeight n s)⁻¹| < ε / (2 * Wmax) := by
      simpa [Real.dist_eq, abs_sub_comm] using hucw r hr s hs hrs_w
    calc |(radialWeight n r)⁻¹ - (radialWeight n s)⁻¹| * |Wr|
        < (ε / (2 * Wmax)) * Wmax := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h1
          ((hw_bd k r hr).trans (by dsimp [Wmax]; linarith)) (abs_nonneg _) hWmax
      _ = ε / 2 := by field_simp [hWmax.ne']
  have hpart2 : |(radialWeight n s)⁻¹ * (Wr - Ws)| < ε / 2 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr (radialWeight_pos (ha.trans_le hs.1)))]
    have hΦ_lt : Φ |r - s| < ε / 2 := by
      have h := hltΦ hrs_Φ
      rw [show Φ 0 = 0 by simp [Φ, Real.zero_rpow hα.ne'], Real.dist_eq, sub_zero,
        abs_of_nonneg (by dsimp [Φ]; positivity)] at h
      exact h
    dsimp only [Φ] at hΦ_lt; rw [abs_abs] at hΦ_lt
    exact (mul_le_mul (inv_anti₀ (pow_pos ha _) (pow_le_pow_left₀ ha.le hs.1 _))
      (hw_diff k r s hr hs) (abs_nonneg _) (inv_nonneg.mpr (pow_nonneg ha.le _))).trans_lt hΦ_lt
  have hsplit : |(radialWeight n r)⁻¹ * Wr - (radialWeight n s)⁻¹ * Ws| ≤
      |((radialWeight n r)⁻¹ - (radialWeight n s)⁻¹) * Wr| +
        |(radialWeight n s)⁻¹ * (Wr - Ws)| := by
    rw [show (radialWeight n r)⁻¹ * Wr - (radialWeight n s)⁻¹ * Ws =
      ((radialWeight n r)⁻¹ - (radialWeight n s)⁻¹) * Wr +
        (radialWeight n s)⁻¹ * (Wr - Ws) by ring]
    exact abs_add_le _ _
  linarith

/-- Weak convergence in `RadialH10 n R` of radial eigenfunctions with `‖q_k‖ ≤ M` and
`lam_k → lam₀` implies uniform convergence of `radialEigDerivRep` on `[a, R]` for all `0 < a`. -/
theorem tendstoUniformlyOn_radialEigDerivRep_of_weakSpace {n : ℕ} {R a M : ℝ} {p : ℝ≥0∞}
    (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (ha : 0 < a)
    {q : ℕ → Lp ℝ p (radialMeasure n R)} {q₀ : Lp ℝ p (radialMeasure n R)}
    {lam : ℕ → ℝ} {lam₀ : ℝ} {u : ℕ → RadialH10 n R} {u₀ : RadialH10 n R}
    (hq_bd : ∀ k, ‖q k‖ ≤ M) (hlam : Tendsto lam atTop (𝓝 lam₀))
    (hu_eig : ∀ k, IsWeakRadialEigenSol hn hR hp hpn (q k) (lam k) (u k))
    (hu₀_eig : IsWeakRadialEigenSol hn hR hp hpn q₀ lam₀ u₀)
    (hwk : Tendsto (fun k ↦ toWeakSpace ℝ (RadialH10 n R) (u k)) atTop
      (𝓝 (toWeakSpace ℝ (RadialH10 n R) u₀))) :
    TendstoUniformlyOn (fun k r ↦ radialEigDerivRep n R (by omega) (u k) r)
      (radialEigDerivRep n R (by omega) u₀) atTop (Icc a R) := by
  let a' : ℝ := min (a / 2) (R / 2)
  have ha'_pos : 0 < a' := lt_min (half_pos ha) (half_pos hR)
  have ha'_lt : a' < R := (min_le_right _ _).trans_lt (half_lt_self hR)
  exact (tendstoUniformlyOn_radialEigDerivRep hn hR hp hpn ha'_pos ha'_lt hq_bd hlam hu_eig
    hu₀_eig (tendstoUniformlyOn_radialRep_of_tendsto_weakSpace ha'_pos hwk)).mono
    (Icc_subset_Icc_left ((min_le_left _ _).trans (half_le_self ha.le)))

/-- Strong convergence in `RadialH10 n R` of radial eigenfunctions with `‖q_k‖ ≤ M` and
`lam_k → lam₀` implies uniform convergence of `radialEigDerivRep` on `[a, R]` for all `0 < a`. -/
theorem tendstoUniformlyOn_radialEigDerivRep_of_tendsto {n : ℕ} {R a M : ℝ} {p : ℝ≥0∞}
    (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (ha : 0 < a)
    {q : ℕ → Lp ℝ p (radialMeasure n R)} {q₀ : Lp ℝ p (radialMeasure n R)}
    {lam : ℕ → ℝ} {lam₀ : ℝ} {u : ℕ → RadialH10 n R} {u₀ : RadialH10 n R}
    (hq_bd : ∀ k, ‖q k‖ ≤ M) (hlam : Tendsto lam atTop (𝓝 lam₀))
    (hu_eig : ∀ k, IsWeakRadialEigenSol hn hR hp hpn (q k) (lam k) (u k))
    (hu₀_eig : IsWeakRadialEigenSol hn hR hp hpn q₀ lam₀ u₀) (hu : Tendsto u atTop (𝓝 u₀)) :
    TendstoUniformlyOn (fun k r ↦ radialEigDerivRep n R (by omega) (u k) r)
      (radialEigDerivRep n R (by omega) u₀) atTop (Icc a R) :=
  tendstoUniformlyOn_radialEigDerivRep_of_weakSpace hn hR hp hpn ha hq_bd hlam hu_eig hu₀_eig
    (((toWeakSpaceCLM ℝ (RadialH10 n R)).continuous.tendsto u₀).comp hu)

/-! ### 4. Radial Cutoff Wronskian Identity on `(0, r₀]` -/

section WronskianAndSimplicity

variable {n : ℕ} {R : ℝ} {p : ℝ≥0∞} {hn : 2 ≤ n} {hR : 0 < R}
  {hp : p ≠ ∞} {hpn : (n : ℝ) / 2 < p.toReal} {q : Lp ℝ p (radialMeasure n R)}

/-- **Radial Cutoff Wronskian Identity**: for any two weak inhomogeneous radial solutions
`(u₁, f₁)` and `(u₂, f₂)` at `(q, lam)` and any `r₀ ∈ (0, R]`,
`w(r₀) (u₁(r₀) u₂'(r₀) - u₁'(r₀) u₂(r₀)) = ∫_{0}^{r₀} (f₁(r) u₂(r) - f₂(r) u₁(r)) w(r) dr`. -/
theorem radial_wronskian_identity {r₀ : ℝ} {f₁ f₂ : ℝ → ℝ} {lam : ℝ} {u₁ u₂ : RadialH10 n R}
    (hu₁ : IsWeakRadialInhomSol hn hR hp hpn q f₁ lam u₁)
    (hu₂ : IsWeakRadialInhomSol hn hR hp hpn q f₂ lam u₂)
    (hf₁ : Integrable f₁ (radialMeasure n R)) (hf₂ : Integrable f₂ (radialMeasure n R))
    (hf₁u₂ : Integrable (fun r ↦ f₁ r * radialValL n R (by omega) u₂ r) (radialMeasure n R))
    (hf₂u₁ : Integrable (fun r ↦ f₂ r * radialValL n R (by omega) u₁ r) (radialMeasure n R))
    (hr₀ : r₀ ∈ Ioc 0 R) :
    radialWeight n r₀ *
        (radialRep n R (by omega) u₁ r₀ * radialInhomDerivRep n R (by omega) u₂ r₀ -
          radialInhomDerivRep n R (by omega) u₁ r₀ * radialRep n R (by omega) u₂ r₀) =
      ∫ r in Ioo 0 r₀,
        (f₁ r * radialRep n R (by omega) u₂ r - f₂ r * radialRep n R (by omega) u₁ r) *
          radialWeight n r := by
  have hn1 : 1 ≤ n := by omega
  let a : ℝ := r₀ / 3
  let b : ℝ := 2 * r₀ / 3
  have ha : 0 < a := by dsimp [a]; linarith [hr₀.1]
  have hab : a < b := by dsimp [a, b]; linarith [hr₀.1]
  have hbr₀ : b < r₀ := by dsimp [b]; linarith [hr₀.1]
  obtain ⟨ρ, hρ_cd, hρ_le, hρ_ge, hρ_mem⟩ := exists_smoothCutoff hab
  let η : ℝ → ℝ := fun r ↦ 1 - ρ r
  have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η := contDiff_const.sub hρ_cd
  have hη_le : ∀ r ≤ a, η r = 1 := fun r hr ↦ by dsimp [η]; rw [hρ_le r hr, sub_zero]
  have hη_ge : ∀ r ≥ b, η r = 0 := fun r hr ↦ by dsimp [η]; rw [hρ_ge r hr, sub_self]
  have hconst : ∀ r ∈ Metric.ball (0 : ℝ) a, η r = η 0 := fun r hr ↦ by
    have hra : r ≤ a := (abs_lt.mp (by simpa [Metric.mem_ball, dist_zero_right] using hr)).2.le
    rw [hη_le r hra, hη_le 0 ha.le]
  have hv₁_val := radialValL_radialCutoffMulL_ae hn1 η hη_cd ha hconst u₂
  have hv₂_val := radialValL_radialCutoffMulL_ae hn1 η hη_cd ha hconst u₁
  have hv₁_der := radialDerivL_radialCutoffMulL_ae hn1 η hη_cd ha hconst u₂
  have hv₂_der := radialDerivL_radialCutoffMulL_ae hn1 η hη_cd ha hconst u₁
  set v₁ : RadialH10 n R := radialCutoffMulL n R η hη_cd ha hconst u₂
  set v₂ : RadialH10 n R := radialCutoffMulL n R η hη_cd ha hconst u₁
  have hu₁_rep := radialRep_ae_eq_radialValL (hn := hn1) u₁
  have hu₂_rep := radialRep_ae_eq_radialValL (hn := hn1) u₂
  have hu₁_der := hu₁.derivRep_ae_eq_radialDerivL hf₁
  have hu₂_der := hu₂.derivRep_ae_eq_radialDerivL hf₂
  let U₁ := radialRep n R hn1 u₁; let U₂ := radialRep n R hn1 u₂
  let D₁ := radialInhomDerivRep n R hn1 u₁; let D₂ := radialInhomDerivRep n R hn1 u₂
  let W : ℝ → ℝ := fun r ↦ radialWeight n r * (U₁ r * D₂ r - D₁ r * U₂ r)
  let S : ℝ → ℝ := fun r ↦ (f₁ r * U₂ r - f₂ r * U₁ r) * radialWeight n r
  have hpot_eq : ∫ r, q r * (radialValL n R hn1 u₁ r * radialValL n R hn1 v₁ r)
      ∂(radialMeasure n R) =
      ∫ r, q r * (radialValL n R hn1 u₂ r * radialValL n R hn1 v₂ r) ∂(radialMeasure n R) :=
    MeasureTheory.integral_congr_ae
      (hv₁_val.mp (hv₂_val.mono fun r h2 h1 ↦ by dsimp only; rw [h1, h2]; ring))
  have hmass_eq : ⟪radialValL n R hn1 u₁, radialValL n R hn1 v₁⟫_ℝ =
      ⟪radialValL n R hn1 u₂, radialValL n R hn1 v₂⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def]
    exact MeasureTheory.integral_congr_ae (hv₁_val.mp (hv₂_val.mono fun r h2 h1 ↦ by
      dsimp only; rw [RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial, h1, h2]
      ring))
  have hη_bd : ∀ r, ‖η r‖ ≤ 1 := fun r ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [η]; linarith [(hρ_mem r).2])]
    dsimp [η]; linarith [(hρ_mem r).1]
  have hf₁v₁_int : Integrable (fun r ↦ f₁ r * radialValL n R hn1 v₁ r) (radialMeasure n R) :=
    (hf₁u₂.bdd_mul hη_cd.continuous.aestronglyMeasurable (ae_of_all _ hη_bd)).congr
      (hv₁_val.symm.mono fun r hr ↦ by dsimp only; rw [← hr]; ac_rfl)
  have hf₂v₂_int : Integrable (fun r ↦ f₂ r * radialValL n R hn1 v₂ r) (radialMeasure n R) :=
    (hf₂u₁.bdd_mul hη_cd.continuous.aestronglyMeasurable (ae_of_all _ hη_bd)).congr
      (hv₂_val.symm.mono fun r hr ↦ by dsimp only; rw [← hr]; ac_rfl)
  have hS_int : IntegrableOn S (Ioo 0 R) volume := by
    have hdiff_int : Integrable (fun r ↦ f₁ r * U₂ r - f₂ r * U₁ r) (radialMeasure n R) :=
      (hf₁u₂.congr (hu₂_rep.symm.mono fun r hr ↦ by dsimp only [U₂]; rw [hr])).sub
        (hf₂u₁.congr (hu₁_rep.symm.mono fun r hr ↦ by dsimp only [U₁]; rw [hr]))
    exact ((integrable_radialMeasureOn_iff (n := n) (a := 0) (b := R) le_rfl).mp
      hdiff_int).congr_fun (fun r _ ↦ by simp [S, radialWeight_def, smul_eq_mul, mul_comm])
      measurableSet_Ioo
  have hηS_int : IntegrableOn (fun r ↦ η r * S r) (Ioo 0 R) volume :=
    hS_int.bdd_mul hη_cd.continuous.aestronglyMeasurable.restrict (ae_of_all _ hη_bd)
  have hweak_diff : radialDirichletForm n R u₁ v₁ - radialDirichletForm n R u₂ v₂ =
      ∫ r, f₁ r * radialValL n R hn1 v₁ r ∂(radialMeasure n R) -
        ∫ r, f₂ r * radialValL n R hn1 v₂ r ∂(radialMeasure n R) := by
    have e1 := hu₁ v₁; have e2 := hu₂ v₂; rw [radialForm_apply] at e1 e2
    linarith [hpot_eq, congrArg (lam * ·) hmass_eq]
  have hne_pts : ∀ᵐ r : ℝ ∂volume, r ≠ a ∧ r ≠ r₀ :=
    (by rw [ae_iff]; simp [measure_singleton a] : ∀ᵐ r : ℝ ∂volume, r ≠ a).and
      (by rw [ae_iff]; simp [measure_singleton r₀] : ∀ᵐ r : ℝ ∂volume, r ≠ r₀)
  have hLHS : radialDirichletForm n R u₁ v₁ - radialDirichletForm n R u₂ v₂ =
      -(∫ r in a..r₀, deriv η r * W r) := by
    have hd_int₁ : Integrable (fun r ↦ radialDerivL n R hn1 u₁ r * radialDerivL n R hn1 v₁ r)
        (radialMeasure n R) := MemLp.integrable_mul (Lp.memLp _) (Lp.memLp _)
    have hd_int₂ : Integrable (fun r ↦ radialDerivL n R hn1 u₂ r * radialDerivL n R hn1 v₂ r)
        (radialMeasure n R) := MemLp.integrable_mul (Lp.memLp _) (Lp.memLp _)
    rw [radialDirichletForm_eq_integral_radialDerivL hn1,
      radialDirichletForm_eq_integral_radialDerivL hn1,
      ← MeasureTheory.integral_sub hd_int₁ hd_int₂]
    have hae_dir : (fun r ↦ radialDerivL n R hn1 u₁ r * radialDerivL n R hn1 v₁ r -
        radialDerivL n R hn1 u₂ r * radialDerivL n R hn1 v₂ r) =ᵐ[radialMeasure n R]
        fun r ↦ -(deriv η r * (U₁ r * D₂ r - D₁ r * U₂ r)) := by
      filter_upwards [hv₁_der, hv₂_der, hu₁_rep, hu₂_rep, hu₁_der, hu₂_der]
        with r hd1 hd2 hr1 hr2 hdu1 hdu2
      dsimp only [U₁, U₂, D₁, D₂]; rw [hd1, hd2, ← hr1, ← hr2, ← hdu1, ← hdu2]; ring
    rw [MeasureTheory.integral_congr_ae hae_dir, MeasureTheory.integral_neg, neg_inj,
      integral_radialMeasure]
    have hae_ind : ∀ᵐ r ∂volume.restrict (Ioo 0 R),
        r ^ (n - 1) • (deriv η r * (U₁ r * D₂ r - D₁ r * U₂ r)) =
          (Ioo a r₀).indicator (fun s ↦ deriv η s * W s) r := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hne_pts] with r ⟨hra, _⟩ _
      by_cases hr : r ∈ Ioo a r₀
      · simp only [indicator_of_mem hr, smul_eq_mul, W, radialWeight_def]; ring
      · rw [indicator_of_notMem hr]
        have hd0 : deriv η r = 0 := by
          rcases lt_or_gt_of_ne hra with hlt | hgt
          · exact ((hasDerivAt_const r (1 : ℝ)).congr_of_eventuallyEq
              (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ hη_le s hs.le)).deriv
          · have hrb : b < r := hbr₀.trans_le (not_lt.mp fun hlt ↦ hr ⟨hgt, hlt⟩)
            exact ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
              (Filter.eventually_of_mem (Ioi_mem_nhds hrb) fun s hs ↦ hη_ge s hs.le)).deriv
        simp [hd0]
    rw [MeasureTheory.integral_congr_ae hae_ind, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr (Ioo_subset_Ioo ha.le hr₀.2), ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (hab.trans hbr₀).le]
  have hRHS : ∫ r, f₁ r * radialValL n R hn1 v₁ r ∂(radialMeasure n R) -
      ∫ r, f₂ r * radialValL n R hn1 v₂ r ∂(radialMeasure n R) =
      (∫ r in Ioo 0 a, S r) + ∫ r in a..r₀, η r * S r := by
    rw [← MeasureTheory.integral_sub hf₁v₁_int hf₂v₂_int]
    have hae_src : (fun r ↦ f₁ r * radialValL n R hn1 v₁ r -
        f₂ r * radialValL n R hn1 v₂ r) =ᵐ[radialMeasure n R]
        fun r ↦ η r * (f₁ r * U₂ r - f₂ r * U₁ r) := by
      filter_upwards [hv₁_val, hv₂_val, hu₁_rep, hu₂_rep] with r hv1 hv2 hr1 hr2
      dsimp only [U₁, U₂]; rw [hv1, hv2, ← hr1, ← hr2]; ring
    rw [MeasureTheory.integral_congr_ae hae_src, integral_radialMeasure]
    have hsupp_r₀ : ∫ r in Ioo 0 R, r ^ (n - 1) • (η r * (f₁ r * U₂ r - f₂ r * U₁ r)) =
        ∫ r in Ioo 0 r₀, η r * S r := by
      have hcongr : ∀ r ∈ Ioo 0 R, r ^ (n - 1) • (η r * (f₁ r * U₂ r - f₂ r * U₁ r)) =
          (Ioo 0 r₀).indicator (fun s ↦ η s * S s) r := fun r hr0R ↦ by
        by_cases hlt : r < r₀
        · have hmem : r ∈ Ioo 0 r₀ := ⟨hr0R.1, hlt⟩
          simp only [indicator_of_mem hmem, smul_eq_mul, S, radialWeight_def]; ring
        · have hnmem : r ∉ Ioo 0 r₀ := fun h ↦ hlt h.2
          rw [indicator_of_notMem hnmem, hη_ge r (hbr₀.le.trans (not_lt.mp hlt))]
          simp
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr (Ioo_subset_Ioo_right hr₀.2)]
    rw [hsupp_r₀, ← Ioo_union_Ico_eq_Ioo ha (hab.trans hbr₀).le,
      setIntegral_union (disjoint_left.mpr fun _ (h1 : _ ∈ Ioo 0 a) (h2 : _ ∈ Ico a r₀) ↦
        h1.2.not_ge h2.1) measurableSet_Ico
        (hηS_int.mono_set (Ioo_subset_Ioo_right ((hab.trans hbr₀).le.trans hr₀.2)))
        (hηS_int.mono_set (show Ico a r₀ ⊆ Ioo 0 R from
          fun _ hx ↦ ⟨ha.trans_le hx.1, hx.2.trans_le hr₀.2⟩)),
      setIntegral_congr_fun measurableSet_Ioo (fun r hr ↦ by rw [hη_le r hr.2.le, one_mul]),
      integral_Ico_eq_integral_Ioo, intervalIntegral.integral_of_le (hab.trans hbr₀).le,
      integral_Ioc_eq_integral_Ioo]
  have har₀ : a ≤ r₀ := (hab.trans hbr₀).le
  have hW_ac : AbsolutelyContinuousOnInterval W a r₀ := by
    have hW_eq : W = fun r ↦ U₁ r * (radialWeight n r * D₂ r) -
        (radialWeight n r * D₁ r) * U₂ r := by ext r; dsimp only [W]; ring
    rw [hW_eq]
    exact ((absolutelyContinuousOnInterval_radialRep (hn := hn1) ha har₀ hr₀.2 u₁).mul
      (hu₂.absolutelyContinuousOnInterval_weighted_derivRep hf₂ ha har₀ hr₀.2)).sub
      ((hu₁.absolutelyContinuousOnInterval_weighted_derivRep hf₁ ha har₀ hr₀.2).mul
        (absolutelyContinuousOnInterval_radialRep (hn := hn1) ha har₀ hr₀.2 u₂))
  have hW_ae_deriv : ∀ᵐ r, r ∈ uIcc a r₀ → HasDerivAt W (S r) r := by
    have hW_eq : W = fun r ↦ U₁ r * (radialWeight n r * D₂ r) -
        (radialWeight n r * D₁ r) * U₂ r := by ext r; dsimp only [W]; ring
    filter_upwards [hu₁.ae_hasDerivAt_weighted_derivRep hf₁,
      hu₂.ae_hasDerivAt_weighted_derivRep hf₂, hne_pts] with r hdW₁ hdW₂ ⟨_, hrr₀⟩ hrI
    rw [uIcc_of_le har₀] at hrI
    have hr0R : r ∈ Ioo 0 R := ⟨ha.trans_le hrI.1, (lt_of_le_of_ne hrI.2 hrr₀).trans_le hr₀.2⟩
    rw [hW_eq]
    exact (((hu₁.hasDerivAt_radialRep hf₁ hr0R).mul (hdW₂ hr0R)).sub
      ((hdW₁ hr0R).mul (hu₂.hasDerivAt_radialRep hf₂ hr0R))).congr_deriv
      (by dsimp only [U₁, U₂, D₁, D₂, S]; ring)
  have hW_sub : W r₀ - W a = ∫ r in Ioo a r₀, S r := by
    have hcongr : ∫ r in a..r₀, deriv W r = ∫ r in a..r₀, S r :=
      intervalIntegral.integral_congr_ae (hW_ae_deriv.mono fun _ hr hrI ↦
        (hr (uIoc_subset_uIcc hrI)).deriv)
    rw [← hW_ac.integral_deriv_eq_sub, hcongr, intervalIntegral.integral_of_le har₀,
      integral_Ioc_eq_integral_Ioo]
  have hP_ac : AbsolutelyContinuousOnInterval (fun r ↦ η r * W r) a r₀ :=
    (((hη_cd.of_le (by exact_mod_cast le_top)).contDiffOn).absolutelyContinuousOnInterval).mul hW_ac
  have hIBP : ∫ r in a..r₀, (deriv η r * W r + η r * S r) = -W a := by
    have hcongr : ∫ r in a..r₀, deriv (fun s ↦ η s * W s) r =
        ∫ r in a..r₀, (deriv η r * W r + η r * S r) :=
      intervalIntegral.integral_congr_ae (hW_ae_deriv.mono fun r hr hrI ↦
        (((hη_cd.differentiable (by simp) r).hasDerivAt.mul (hr (uIoc_subset_uIcc hrI))).deriv))
    rw [← hcongr, hP_ac.integral_deriv_eq_sub, hη_ge r₀ hbr₀.le, hη_le a le_rfl]; ring
  have hηW_int : IntervalIntegrable (fun r ↦ deriv η r * W r) volume a r₀ :=
    (((hη_cd.continuous_deriv (by simp)).continuousOn).mul
      (hW_ac.continuousOn.mono (by rw [uIcc_of_le har₀]))).intervalIntegrable_of_Icc har₀
  have hηS_ii : IntervalIntegrable (fun r ↦ η r * S r) volume a r₀ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le har₀).mpr
      (hηS_int.mono_set (Ioo_subset_Ioo ha.le hr₀.2))
  rw [intervalIntegral.integral_add hηW_int hηS_ii] at hIBP
  have hWa : W a = ∫ r in Ioo 0 a, S r := by linarith [hweak_diff, hLHS, hRHS, hIBP]
  have hunion : ∫ r in Ioo 0 r₀, S r = (∫ r in Ioo 0 a, S r) + ∫ r in Ioo a r₀, S r := by
    rw [← Ioo_union_Ico_eq_Ioo ha har₀,
      setIntegral_union (disjoint_left.mpr fun _ (h1 : _ ∈ Ioo 0 a) (h2 : _ ∈ Ico a r₀) ↦
        h1.2.not_ge h2.1) measurableSet_Ico
        (hS_int.mono_set (Ioo_subset_Ioo_right (har₀.trans hr₀.2)))
        (hS_int.mono_set (show Ico a r₀ ⊆ Ioo 0 R from
          fun _ hx ↦ ⟨ha.trans_le hx.1, hx.2.trans_le hr₀.2⟩)),
      integral_Ico_eq_integral_Ioo]
  change W r₀ = ∫ r in Ioo 0 r₀, S r
  linarith [hW_sub, hWa, hunion]

/-- Specialization of `radial_wronskian_identity` to `Lᵖ_w(0, R)` source terms `f₁, f₂`. -/
theorem radial_wronskian_identity_lp {r₀ : ℝ} {f₁ f₂ : Lp ℝ p (radialMeasure n R)} {lam : ℝ}
    {u₁ u₂ : RadialH10 n R} (hu₁ : IsWeakRadialInhomSol hn hR hp hpn q f₁ lam u₁)
    (hu₂ : IsWeakRadialInhomSol hn hR hp hpn q f₂ lam u₂) (hr₀ : r₀ ∈ Ioc 0 R) :
    radialWeight n r₀ *
        (radialRep n R (by omega) u₁ r₀ * radialInhomDerivRep n R (by omega) u₂ r₀ -
          radialInhomDerivRep n R (by omega) u₁ r₀ * radialRep n R (by omega) u₂ r₀) =
      ∫ r in Ioo 0 r₀,
        (f₁ r * radialRep n R (by omega) u₂ r - f₂ r * radialRep n R (by omega) u₁ r) *
          radialWeight n r :=
  radial_wronskian_identity hu₁ hu₂ (integrable_radialMeasure_of_lp hn hp hpn f₁)
    (integrable_radialMeasure_of_lp hn hp hpn f₂)
    (integrable_mul_radialValL_of_lp hn hR hp hpn f₁ u₂)
    (integrable_mul_radialValL_of_lp hn hR hp hpn f₂ u₁) hr₀

/-- Subinterval Wronskian difference identity on `[r₁, r₂] ⊆ (0, R]`. -/
theorem radial_wronskian_sub_eq_integral {r₁ r₂ : ℝ} {f₁ f₂ : ℝ → ℝ} {lam : ℝ}
    {u₁ u₂ : RadialH10 n R} (hu₁ : IsWeakRadialInhomSol hn hR hp hpn q f₁ lam u₁)
    (hu₂ : IsWeakRadialInhomSol hn hR hp hpn q f₂ lam u₂)
    (hf₁ : Integrable f₁ (radialMeasure n R)) (hf₂ : Integrable f₂ (radialMeasure n R))
    (hf₁u₂ : Integrable (fun r ↦ f₁ r * radialValL n R (by omega) u₂ r) (radialMeasure n R))
    (hf₂u₁ : Integrable (fun r ↦ f₂ r * radialValL n R (by omega) u₁ r) (radialMeasure n R))
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ ≤ R) :
    radialWeight n r₂ *
        (radialRep n R (by omega) u₁ r₂ * radialInhomDerivRep n R (by omega) u₂ r₂ -
          radialInhomDerivRep n R (by omega) u₁ r₂ * radialRep n R (by omega) u₂ r₂) -
      radialWeight n r₁ *
        (radialRep n R (by omega) u₁ r₁ * radialInhomDerivRep n R (by omega) u₂ r₁ -
          radialInhomDerivRep n R (by omega) u₁ r₁ * radialRep n R (by omega) u₂ r₁) =
      ∫ r in Ioo r₁ r₂,
        (f₁ r * radialRep n R (by omega) u₂ r - f₂ r * radialRep n R (by omega) u₁ r) *
          radialWeight n r := by
  let S : ℝ → ℝ := fun r ↦
    (f₁ r * radialRep n R (by omega) u₂ r - f₂ r * radialRep n R (by omega) u₁ r) *
      radialWeight n r
  have hS_int : IntegrableOn S (Ioo 0 R) volume := by
    have hdiff_int : Integrable (fun r ↦ f₁ r * radialRep n R (by omega) u₂ r -
        f₂ r * radialRep n R (by omega) u₁ r) (radialMeasure n R) :=
      (hf₁u₂.congr ((radialRep_ae_eq_radialValL u₂).symm.mono
        fun r hr ↦ by dsimp only; rw [hr])).sub
        (hf₂u₁.congr ((radialRep_ae_eq_radialValL u₁).symm.mono
          fun r hr ↦ by dsimp only; rw [hr]))
    exact ((integrable_radialMeasureOn_iff (n := n) (a := 0) (b := R) le_rfl).mp
      hdiff_int).congr_fun (fun r _ ↦ by simp [S, radialWeight_def, smul_eq_mul, mul_comm])
      measurableSet_Ioo
  rw [radial_wronskian_identity hu₁ hu₂ hf₁ hf₂ hf₁u₂ hf₂u₁ ⟨hr₁.trans_le hr₁₂, hr₂⟩,
    radial_wronskian_identity hu₁ hu₂ hf₁ hf₂ hf₁u₂ hf₂u₁ ⟨hr₁, hr₁₂.trans hr₂⟩]
  change (∫ r in Ioo 0 r₂, S r) - ∫ r in Ioo 0 r₁, S r = ∫ r in Ioo r₁ r₂, S r
  rw [← Ioo_union_Ico_eq_Ioo hr₁ hr₁₂,
    setIntegral_union (disjoint_left.mpr fun _ (h1 : _ ∈ Ioo 0 r₁) (h2 : _ ∈ Ico r₁ r₂) ↦
      h1.2.not_ge h2.1) measurableSet_Ico
      (hS_int.mono_set (Ioo_subset_Ioo_right (hr₁₂.trans hr₂)))
      (hS_int.mono_set (show Ico r₁ r₂ ⊆ Ioo 0 R from
        fun _ hx ↦ ⟨hr₁.trans_le hx.1, hx.2.trans_le hr₂⟩)),
    integral_Ico_eq_integral_Ioo, add_sub_cancel_left]

/-- Homogeneous Wronskian vanishing: for any two eigenfunctions `u₁, u₂` at `(q, lam)`,
`w(r₀) (u₁(r₀) u₂'(r₀) - u₁'(r₀) u₂(r₀)) = 0` for every `r₀ ∈ (0, R]`. -/
theorem radial_wronskian_eigen_eq_zero {r₀ : ℝ} {lam : ℝ} {u₁ u₂ : RadialH10 n R}
    (hu₁ : IsWeakRadialEigenSol hn hR hp hpn q lam u₁)
    (hu₂ : IsWeakRadialEigenSol hn hR hp hpn q lam u₂) (hr₀ : r₀ ∈ Ioc 0 R) :
    radialWeight n r₀ *
      (radialRep n R (by omega) u₁ r₀ * radialEigDerivRep n R (by omega) u₂ r₀ -
        radialEigDerivRep n R (by omega) u₁ r₀ * radialRep n R (by omega) u₂ r₀) = 0 := by
  have hz : ∀ v : RadialH10 n R,
      Integrable (fun r ↦ (0 : ℝ → ℝ) r * radialValL n R (by omega) v r) (radialMeasure n R) :=
    fun _ ↦ by simp only [Pi.zero_apply, zero_mul]; exact integrable_zero ℝ ℝ (radialMeasure n R)
  simpa using radial_wronskian_identity hu₁ hu₂ (integrable_zero ℝ ℝ _) (integrable_zero ℝ ℝ _)
    (hz u₂) (hz u₁) hr₀

/-! ### 5. Cauchy Uniqueness, Eigenvalue Simplicity, and Simple Zeros -/

/-- **Carathéodory Cauchy uniqueness for weak radial eigenfunctions**: if `u` solves the weak
eigenvalue equation for `q ∈ Lᵖ_w(0, R)` and both `radialRep u r₀ = 0` and
`radialEigDerivRep u r₀ = 0` at some `r₀ ∈ (0, R]`, then `u = 0`. -/
theorem eq_zero_of_radialRep_eq_zero_and_deriv_eq_zero {r₀ : ℝ} {lam : ℝ} {u : RadialH10 n R}
    (hu : IsWeakRadialEigenSol hn hR hp hpn q lam u) (hr₀ : r₀ ∈ Ioc 0 R)
    (hu₀ : radialRep n R (by omega) u r₀ = 0)
    (hdu₀ : radialEigDerivRep n R (by omega) u r₀ = 0) : u = 0 := by
  have hn1 : 1 ≤ n := by omega
  suffices hrep0 : ∀ r₁ ∈ Ioo 0 R, radialRep n R hn1 u r₁ = 0 by
    apply radialValL_injective hn1
    rw [map_zero]; apply Lp.ext
    refine (radialRep_ae_eq_radialValL u).symm.trans ?_
    rw [Filter.EventuallyEq, ae_radialMeasure_iff]
    filter_upwards [ae_radialMeasure_iff.mp (Lp.coeFn_zero ℝ 2 (radialMeasure n R))] with r hr0 hrI
    rw [hrep0 r hrI, hr0 hrI]; rfl
  intro r₁ hr₁
  let a : ℝ := min r₁ r₀
  have ha : 0 < a := lt_min hr₁.1 hr₀.1
  have hsubIoc : Icc a R ⊆ Ioc 0 R := fun _ ht ↦ ⟨ha.trans_le ht.1, ht.2⟩
  let U := radialRep n R hn1 u
  let D := radialInhomDerivRep n R hn1 u
  let W := fun t ↦ radialWeight n t * D t
  let y : ℝ → ℝ := fun t ↦ |U t| + |W t|
  let k₁ : ℝ → ℝ := fun s ↦ (radialWeight n s)⁻¹
  let k₂ : ℝ → ℝ := fun s ↦ radialWeight n s * |q s - lam|
  let k : ℝ → ℝ := fun s ↦ k₁ s + k₂ s
  have hy_cont : ContinuousOn y (Icc a R) :=
    ((continuousOn_radialRep u).mono hsubIoc).abs.add
      ((continuousOn_radialWeight n _).mul
        ((IsWeakRadialInhomSol.continuousOn_derivRep hu (integrable_zero _ _ _)).mono hsubIoc)).abs
  have hk₁_int : IntegrableOn k₁ (Icc a R) volume :=
    ((continuousOn_radialWeight n _).inv₀
      fun _ hs ↦ (radialWeight_pos (n := n) (hsubIoc hs).1).ne').integrableOn_Icc
  have hk₂_int : IntegrableOn k₂ (Icc a R) volume := by
    rw [integrableOn_Icc_iff_integrableOn_Ioo]
    have hql : Integrable (fun s ↦ ‖q s - lam‖) (radialMeasure n R) :=
      ((integrable_radialMeasure_of_lp hn hp hpn q).sub (integrable_const lam)).norm
    exact (((integrable_radialMeasureOn_iff (n := n) (a := 0) (b := R) le_rfl).mp hql).congr_fun
      (fun s _ ↦ by simp [k₂, radialWeight_def, smul_eq_mul, Real.norm_eq_abs])
      measurableSet_Ioo).mono_set (Ioo_subset_Ioo ha.le le_rfl)
  obtain ⟨Cy, hCy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont
  have hmul_int : ∀ {g : ℝ → ℝ}, IntegrableOn g (Icc a R) →
      IntegrableOn (fun s ↦ g s * y s) (Icc a R) :=
    fun hg ↦ (hg.norm.mul_const (max Cy 0)).mono'
      (hg.aestronglyMeasurable.mul (hy_cont.aestronglyMeasurable measurableSet_Icc))
      (Filter.Eventually.mono (ae_restrict_mem measurableSet_Icc) fun s hs ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((hCy s hs).trans (le_max_left _ _)) (norm_nonneg _))
  have hk₁y := hmul_int hk₁_int; have hk₂y := hmul_int hk₂_int
  have hpt₁ : ∀ s ∈ Icc a R, ‖D s‖ ≤ k₁ s * y s := fun s hs ↦ by
    have hwpos := radialWeight_pos (n := n) (hsubIoc hs).1
    rw [Real.norm_eq_abs, show D s = (radialWeight n s)⁻¹ * W s from
      (inv_mul_cancel_left₀ hwpos.ne' _).symm, abs_mul, abs_of_pos (inv_pos.mpr hwpos)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) (inv_pos.mpr hwpos).le
  have hpt₂ : ∀ s ∈ Icc a R,
      ‖radialWeight n s * ((q s - lam) * U s - (0 : ℝ → ℝ) s)‖ ≤ k₂ s * y s := fun s hs ↦ by
    have hwpos := radialWeight_pos (n := n) (hsubIoc hs).1
    simp only [Real.norm_eq_abs, Pi.zero_apply, sub_zero, abs_mul, abs_of_pos hwpos, k₂, y]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _))
      (mul_nonneg hwpos.le (abs_nonneg _))
  have heqU : ∀ t ∈ Icc a R, U t = ∫ s in r₀..t, D s := fun t ht ↦ by
    by_cases htr : r₀ ≤ t
    · linarith [IsWeakRadialInhomSol.integral_derivRep_eq_radialRep_sub hu
        (integrable_zero _ _ _) hr₀.1 htr ht.2, hu₀]
    · rw [intervalIntegral.integral_symm]
      linarith [IsWeakRadialInhomSol.integral_derivRep_eq_radialRep_sub hu
        (integrable_zero _ _ _) (hsubIoc ht).1 (not_le.mp htr).le hr₀.2, hu₀]
  have heqW : ∀ t ∈ Icc a R, W t = ∫ s in r₀..t,
      radialWeight n s * ((q s - lam) * U s - (0 : ℝ → ℝ) s) := fun t ht ↦ by
    have hdu₀' : D r₀ = 0 := by rwa [radialEigDerivRep_apply] at hdu₀
    linarith [IsWeakRadialInhomSol.weighted_derivRep_sub_eq_integral hu (integrable_zero _ _ _)
      hr₀ (hsubIoc ht), show radialWeight n r₀ * D r₀ = 0 by rw [hdu₀', mul_zero]]
  have hstep : ∀ {c d : ℝ}, a ≤ c → c ≤ d → d ≤ R →
      ‖∫ s in c..d, D s‖ + ‖∫ s in c..d, radialWeight n s * ((q s - lam) * U s - (0 : ℝ → ℝ) s)‖ ≤
        ∫ s in c..d, k s * y s := by
    intro c d hac hcd hdR
    have hi₁ : IntervalIntegrable (fun s ↦ k₁ s * y s) volume c d :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr
        (hk₁y.mono_set (Icc_subset_Icc hac hdR))
    have hi₂ : IntervalIntegrable (fun s ↦ k₂ s * y s) volume c d :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr
        (hk₂y.mono_set (Icc_subset_Icc hac hdR))
    have hb₁ := intervalIntegral.norm_integral_le_of_norm_le hcd
      (Filter.Eventually.of_forall fun s hs ↦ hpt₁ s ⟨hac.trans hs.1.le, hs.2.trans hdR⟩) hi₁
    have hb₂ := intervalIntegral.norm_integral_le_of_norm_le hcd
      (Filter.Eventually.of_forall fun s hs ↦ hpt₂ s ⟨hac.trans hs.1.le, hs.2.trans hdR⟩) hi₂
    calc ‖∫ s in c..d, D s‖ +
          ‖∫ s in c..d, radialWeight n s * ((q s - lam) * U s - (0 : ℝ → ℝ) s)‖
        ≤ (∫ s in c..d, k₁ s * y s) + ∫ s in c..d, k₂ s * y s := add_le_add hb₁ hb₂
      _ = ∫ s in c..d, k s * y s := by
          rw [← intervalIntegral.integral_add hi₁ hi₂]
          exact intervalIntegral.integral_congr fun s _ ↦ by dsimp only [k]; ring
  have hk_nn : ∀ s ∈ Icc a R, 0 ≤ k s := fun s hs ↦
    add_nonneg (inv_nonneg.mpr (radialWeight_pos (n := n) (hsubIoc hs).1).le)
      (mul_nonneg (radialWeight_pos (n := n) (hsubIoc hs).1).le (abs_nonneg _))
  rcases le_total r₀ r₁ with hr₀₁ | hr₁₀
  · have hsub : Icc r₀ R ⊆ Icc a R := Icc_subset_Icc_left (min_le_right r₁ r₀)
    have h0 := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 (C := 0) (hy_cont.mono hsub)
      ((hk₁_int.add hk₂_int).mono_set hsub)
      (Filter.Eventually.mono (ae_restrict_mem measurableSet_Icc) fun s hs ↦ hk_nn s (hsub hs))
      (fun t ht ↦ by
        rw [zero_add]; dsimp only [y]; rw [heqU t (hsub ht), heqW t (hsub ht)]
        simpa [Real.norm_eq_abs] using hstep (min_le_right _ _) ht.1 ht.2)
      r₁ ⟨hr₀₁, hr₁.2.le⟩
    exact abs_nonpos_iff.mp (by dsimp [y, U] at h0; linarith [abs_nonneg (W r₁)])
  · have hsub : Icc a r₀ ⊆ Icc a R := Icc_subset_Icc_right hr₀.2
    have h0 := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right (C := 0) (hy_cont.mono hsub)
      ((hk₁_int.add hk₂_int).mono_set hsub)
      (Filter.Eventually.mono (ae_restrict_mem measurableSet_Icc) fun s hs ↦ hk_nn s (hsub hs))
      (fun t ht ↦ by
        rw [zero_add]; dsimp only [y]
        rw [heqU t (hsub ht), heqW t (hsub ht), intervalIntegral.integral_symm t r₀,
          intervalIntegral.integral_symm t r₀, abs_neg, abs_neg]
        simpa [Real.norm_eq_abs] using hstep ht.1 ht.2 hr₀.2)
      r₁ ⟨min_le_left _ _, hr₁₀⟩
    exact abs_nonpos_iff.mp (by dsimp [y, U] at h0; linarith [abs_nonneg (W r₁)])

/-- **Simplicity of zeros of radial eigenfunctions**: if `u ≠ 0` is a weak radial eigenfunction
and `r₀ ∈ (0, R]` satisfies `radialRep u r₀ = 0`, then `radialEigDerivRep u r₀ ≠ 0`. -/
theorem radialEigDerivRep_ne_zero_of_eq_zero {r₀ : ℝ} {lam : ℝ} {u : RadialH10 n R}
    (hu : IsWeakRadialEigenSol hn hR hp hpn q lam u) (hu_ne : u ≠ 0)
    (hr₀ : r₀ ∈ Ioc 0 R) (hu₀ : radialRep n R (by omega) u r₀ = 0) :
    radialEigDerivRep n R (by omega) u r₀ ≠ 0 :=
  fun hdu₀ ↦ hu_ne (eq_zero_of_radialRep_eq_zero_and_deriv_eq_zero hu hr₀ hu₀ hdu₀)

/-- Nonvanishing boundary derivative at `R`: for every nonzero radial eigenfunction `u`,
`radialEigDerivRep u R ≠ 0`. -/
theorem radialEigDerivRep_R_ne_zero {lam : ℝ} {u : RadialH10 n R}
    (hu : IsWeakRadialEigenSol hn hR hp hpn q lam u) (hu_ne : u ≠ 0) :
    radialEigDerivRep n R (by omega) u R ≠ 0 :=
  radialEigDerivRep_ne_zero_of_eq_zero hu hu_ne ⟨hR, le_rfl⟩ (radialRep_R u)

private lemma radialInhomDerivRep_smul_of_eigen {lam : ℝ} {u : RadialH10 n R}
    (hu : IsWeakRadialEigenSol hn hR hp hpn q lam u) (c : ℝ) {r : ℝ} (hr : r ∈ Ioc 0 R) :
    radialEigDerivRep n R (by omega) (c • u) r = c * radialEigDerivRep n R (by omega) u r := by
  refine radialInhomDerivRep_eq_of_continuousOn_ae_eq
    (g := fun s ↦ c * radialEigDerivRep n R (by omega) u s)
    (continuousOn_const.mul hu.continuousOn_derivRep) ?_ hr
  rw [map_smul]
  filter_upwards [IsWeakRadialInhomSol.derivRep_ae_eq_radialDerivL hu (integrable_zero _ _ _),
    Lp.coeFn_smul c (radialDerivL n R (by omega) u)] with s hs1 hs2
  simp only [hs2, Pi.smul_apply, smul_eq_mul, hs1, radialEigDerivRep_apply]

private lemma radialInhomDerivRep_sub_of_eigen {lam : ℝ} {u₁ u₂ : RadialH10 n R}
    (hu₁ : IsWeakRadialEigenSol hn hR hp hpn q lam u₁)
    (hu₂ : IsWeakRadialEigenSol hn hR hp hpn q lam u₂) {r : ℝ} (hr : r ∈ Ioc 0 R) :
    radialEigDerivRep n R (by omega) (u₁ - u₂) r =
      radialEigDerivRep n R (by omega) u₁ r - radialEigDerivRep n R (by omega) u₂ r := by
  refine radialInhomDerivRep_eq_of_continuousOn_ae_eq
    (g := fun s ↦ radialEigDerivRep n R (by omega) u₁ s - radialEigDerivRep n R (by omega) u₂ s)
    (hu₁.continuousOn_derivRep.sub hu₂.continuousOn_derivRep) ?_ hr
  rw [map_sub]
  filter_upwards [IsWeakRadialInhomSol.derivRep_ae_eq_radialDerivL hu₁ (integrable_zero _ _ _),
    IsWeakRadialInhomSol.derivRep_ae_eq_radialDerivL hu₂ (integrable_zero _ _ _),
    Lp.coeFn_sub (radialDerivL n R (by omega) u₁) (radialDerivL n R (by omega) u₂)]
    with s hs1 hs2 hs3
  simp only [hs3, Pi.sub_apply, hs1, hs2, radialEigDerivRep_apply]

/-- **Simplicity of radial eigenvalues**: if `u₁ ≠ 0` and `u₂` are both weak radial
eigenfunctions for `(q, lam)`, then `∃ c : ℝ, u₂ = c • u₁`. -/
theorem radial_eigenvalue_simple {lam : ℝ} {u₁ u₂ : RadialH10 n R}
    (hu₁ : IsWeakRadialEigenSol hn hR hp hpn q lam u₁) (hu₁_ne : u₁ ≠ 0)
    (hu₂ : IsWeakRadialEigenSol hn hR hp hpn q lam u₂) :
    ∃ c : ℝ, u₂ = c • u₁ := by
  have hd₁ : radialEigDerivRep n R (by omega) u₁ R ≠ 0 := radialEigDerivRep_R_ne_zero hu₁ hu₁_ne
  let c : ℝ := radialEigDerivRep n R (by omega) u₂ R / radialEigDerivRep n R (by omega) u₁ R
  refine ⟨c, sub_eq_zero.mp ?_⟩
  refine eq_zero_of_radialRep_eq_zero_and_deriv_eq_zero (hu₂.sub (hu₁.smul c)) ⟨hR, le_rfl⟩ ?_ ?_
  · rw [radialRep_sub, radialRep_smul, radialRep_R, radialRep_R]; ring
  · rw [radialInhomDerivRep_sub_of_eigen hu₂ (hu₁.smul c) ⟨hR, le_rfl⟩,
      radialInhomDerivRep_smul_of_eigen hu₁ c ⟨hR, le_rfl⟩, div_mul_cancel₀ _ hd₁, sub_self]

end WronskianAndSimplicity

end Papers.arxiv_2609_16481

end
