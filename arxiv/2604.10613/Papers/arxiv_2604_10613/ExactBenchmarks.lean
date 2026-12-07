module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arushi Arushi, Naresh Kumar, "A High-Order
   Conformal FEM for Multidimensional Nonlinear Collisional Breakage Equations: Analysis and
   Computation", arXiv:2604.10613v1, https://arxiv.org/abs/2604.10613. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2604_10613.Benchmarks

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Analytical Case 2 Dirac Benchmark and Multidimensional Manufactured Profiles

Formalizes the remaining analytical and manufactured exact profiles from Section 5.2 of
`arXiv:2604.10613v1`:
- **Section 5.2.1, Test Case 2**: the exact measure-plus-density solution
  $u(x, t) = \mathbf{1}_{(0, 1)}(x) e^{-t x} [2t + t^2(1 - x)] + \delta(x - 1) e^{-t}$ for
  $\Gamma(x, y) = x y$ and $\beta(x, y; z) = 2 / y$, verifying exact initial Dirac distribution
  $\delta(x - 1)$ at $t = 0$, exact total number $\mathcal{M}_0(t) = 1 + t$ and total
  hypervolume $\mathcal{M}_1(t) = 1$ (both by smooth density plus atom and directly under the
  combined measure), and the exact collisional-breakage PDE identity on $(0, 1)$ and at the
  atom $x = 1$;
- **Sections 5.2.2–5.2.3, Test Cases 3 & 4**: the $d$-dimensional product exponential profiles
  $u(\mathbf{x}, t) = (1 + t)^{2d} \exp\bigl(-(1 + t)\sum_{i=1}^d x_i\bigr)$, verifying exact
  moments $\mathcal{M}_0(t) = (1 + t)^d$ and $\mathcal{M}_{1,\dots,1}(t) = 1$, exact loss and
  shatter-gain evaluations, exact manufactured PDE identity with source
  `manufacturedProductSource d t x`, vanishing of the source in $d = 1$ (recovering Test Case 1),
  and explicit $d = 2, 3$ formulas.

## Main declarations
- Section 5.2.1 Case 2: `diracCase2Density`, `diracCase2AtomMass`, `diracCase2Point`,
  `diracCase2Measure`, `diracCase2Density_zero`, `diracCase2Measure_zero`,
  `totalNumber_diracCase2Density`, `totalNumber_diracCase2_add_atom`,
  `totalHypervol_diracCase2Density`, `totalHypervol_diracCase2_add_atom`,
  `setIntegral_diracCase2Measure_one`, `setIntegral_diracCase2Measure_hypervol`,
  `diracCase2Loss`, `diracCase2Gain`, `hasDerivAt_diracCase2Density`,
  `hasDerivAt_diracCase2AtomMass`.
- Sections 5.2.2–5.2.3 Cases 3 & 4: `manufacturedProductProfile`, `manufacturedProductSource`,
  `totalNumber_manufacturedProductProfile`, `totalHypervol_manufacturedProductProfile`,
  `contLoss_manufacturedProductProfile`, `contGain_manufacturedProductProfile`,
  `hasDerivAt_manufacturedProductProfile_pde`, `manufacturedProductSource_one`,
  `manufacturedProductProfile_two`, `manufacturedProductProfile_three`.

## Source correspondence
- `arXiv:2604.10613v1` (`NCFE.tex`):
  - Section 5.2.1, Test Case 2 (lines 2246–2260): exact Dirac-initial analytical solution.
  - Section 5.2.2, Test Case 3 (line 2325) and Section 5.2.3, Test Case 4 (line 2384), together
    with Section 6 (line 2473): 2D and 3D manufactured exact solutions.

## Formalization Notes
- `NCFE.tex` line 2257 writes $u(x, y, t) = e^{-tx}[2t + t^2(1-x)] + \delta(x-1) e^{-t}$ omitting
  the indicator $\mathbf{1}_{(0, 1)}(x)$ (fragments of monodisperse size-$1$ particles cannot
  exceed size $1$); `diracCase2Density` restores $\mathbf{1}_{(0, 1)}(x)$.
- `NCFE.tex` lines 2325 and 2384 write $u(\mathbf{x}, 0)$ instead of $u(\mathbf{x}, t)$ for the
  2D/3D manufactured profiles (`manufacturedProductProfile`) with nonzero manufactured source
  `manufacturedProductSource`; see Section 6 (line 2473) and `README.md#formalization-notes` §8.
-/

public section

namespace Papers.arxiv_2604_10613

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

private def euc1EquivB : Euc[1] ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma euc1EquivB_apply (x : Euc[1]) : euc1EquivB x = x 0 := rfl

private lemma measurePreserving_euc1EquivB : MeasurePreserving euc1EquivB volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ)

private lemma preimage_posOrthant1B : euc1EquivB ⁻¹' Ioi (0 : ℝ) = posOrthant 1 := by
  ext x; simp [euc1EquivB_apply, Fin.forall_fin_one]

private lemma preimage_upperRay1B (x : Euc[1]) : euc1EquivB ⁻¹' Ici (x 0) = upperRay x := by
  ext y; simp [euc1EquivB_apply, Fin.forall_fin_one]

private lemma setIntegral_posOrthant1B (g : ℝ → ℝ) :
    (∫ x in posOrthant 1, g (x 0)) = ∫ r in Ioi (0 : ℝ), g r := by
  rw [← preimage_posOrthant1B]
  exact measurePreserving_euc1EquivB.setIntegral_preimage_emb
    euc1EquivB.measurableEmbedding g (Ioi 0)

private lemma setIntegral_upperRay1B (x : Euc[1]) (g : ℝ → ℝ) :
    (∫ y in upperRay x, g (y 0)) = ∫ r in Ioi (x 0), g r := by
  rw [← preimage_upperRay1B x]
  exact (measurePreserving_euc1EquivB.setIntegral_preimage_emb
    euc1EquivB.measurableEmbedding g (Ici (x 0))).trans integral_Ici_eq_integral_Ioi

private lemma integrableOn_posOrthant1B {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi (0 : ℝ))) :
    IntegrableOn (fun x : Euc[1] ↦ g (x 0)) (posOrthant 1) := by
  rw [← preimage_posOrthant1B]
  exact (measurePreserving_euc1EquivB.integrableOn_comp_preimage
    euc1EquivB.measurableEmbedding).mpr hg

private lemma integrableOn_upperRay1B (x : Euc[1]) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi (x 0))) :
    IntegrableOn (fun y : Euc[1] ↦ g (y 0)) (upperRay x) := by
  rw [← preimage_upperRay1B x]
  have hIci : IntegrableOn g (Ici (x 0)) := hg.congr_set_ae MeasureTheory.Ioi_ae_eq_Ici.symm
  exact (measurePreserving_euc1EquivB.integrableOn_comp_preimage
    euc1EquivB.measurableEmbedding).mpr hIci

private lemma indicator_Ioi_eq_Ioc_of_zero_ge_one {a : ℝ} {g : ℝ → ℝ}
    (hOut : ∀ r, 1 ≤ r → g r = 0) :
    (Ioi a).indicator g = (Ioc a 1).indicator g := by
  ext r
  by_cases hra : a < r
  · by_cases hr1 : r ≤ 1
    · have h1 : r ∈ Ioi a := hra
      have h2 : r ∈ Ioc a 1 := ⟨hra, hr1⟩
      rw [indicator_of_mem h1, indicator_of_mem h2]
    · have h1 : r ∈ Ioi a := hra
      have h2 : r ∉ Ioc a 1 := fun h ↦ hr1 h.2
      rw [indicator_of_mem h1, indicator_of_notMem h2, hOut r (le_of_not_ge hr1)]
  · have h1 : r ∉ Ioi a := hra
    have h2 : r ∉ Ioc a 1 := fun h ↦ hra h.1
    rw [indicator_of_notMem h1, indicator_of_notMem h2]

private lemma setIntegral_Ioi_eq_interval_one {a : ℝ} (ha : a ≤ 1) {g : ℝ → ℝ}
    (hOut : ∀ r, 1 ≤ r → g r = 0) :
    (∫ r in Ioi a, g r) = ∫ r in a..1, g r := by
  rw [← integral_indicator measurableSet_Ioi, indicator_Ioi_eq_Ioc_of_zero_ge_one hOut,
    integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le ha]

/-! ### 1. Section 5.2.1, Test Case 2: Exact Dirac-Initial Solution -/

section DiracCase2

/-- Smooth interior number-density part $\mathbf{1}_{(0, 1)}(x) e^{-t x} [2t + t^2(1 - x)]$ of
the exact Section 5.2.1 Test Case 2 solution. -/
def diracCase2Density (t : ℝ) (x : Euc[1]) : ℝ :=
  if 0 < x 0 ∧ x 0 < 1 then Real.exp (-t * x 0) * (2 * t + t ^ 2 * (1 - x 0)) else 0

theorem diracCase2Density_def (t : ℝ) :
    diracCase2Density t = fun x : Euc[1] ↦
      if 0 < x 0 ∧ x 0 < 1 then Real.exp (-t * x 0) * (2 * t + t ^ 2 * (1 - x 0)) else 0 := by
  rfl

@[simp, grind =] theorem diracCase2Density_apply (t : ℝ) (x : Euc[1]) :
    diracCase2Density t x =
      if 0 < x 0 ∧ x 0 < 1 then Real.exp (-t * x 0) * (2 * t + t ^ 2 * (1 - x 0)) else 0 := by
  rfl

/-- Dirac atom weight $e^{-t}$ at $x = 1$ in the exact Section 5.2.1 Test Case 2 solution. -/
def diracCase2AtomMass (t : ℝ) : ℝ := Real.exp (-t)

theorem diracCase2AtomMass_def : diracCase2AtomMass = fun t : ℝ ↦ Real.exp (-t) := by rfl
@[simp, grind =] theorem diracCase2AtomMass_apply (t : ℝ) :
    diracCase2AtomMass t = Real.exp (-t) := by rfl

/-- Unit particle-size point $1 \in \mathbb{R}_+^1$ carrying the Dirac atom $\delta(x - 1)$. -/
def diracCase2Point : Euc[1] := WithLp.toLp 2 (fun _ ↦ 1)

theorem diracCase2Point_def : diracCase2Point = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := by rfl

theorem diracCase2Point_mem_posOrthant : diracCase2Point ∈ posOrthant 1 := by
  rw [mem_posOrthant_iff, diracCase2Point_def]; intro i; simp

@[simp] theorem diracCase2Point_zero : diracCase2Point 0 = 1 := by
  rw [diracCase2Point_def]

/-- Combined measure-valued particle distribution
$\mu_t = u_{\mathrm{smooth}}(\cdot, t)\, dx + e^{-t} \delta_1$ on $\mathbb{R}^1$ for Test Case 2.
-/
def diracCase2Measure (t : ℝ) : Measure Euc[1] :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (diracCase2Density t x)) +
    ENNReal.ofReal (diracCase2AtomMass t) • Measure.dirac diracCase2Point

theorem diracCase2Density_zero (x : Euc[1]) : diracCase2Density 0 x = 0 := by
  simp [diracCase2Density_apply]

theorem diracCase2Density_nonneg {t : ℝ} (ht : 0 ≤ t) (x : Euc[1]) :
    0 ≤ diracCase2Density t x := by
  rw [diracCase2Density_apply]; split_ifs with hx
  · exact mul_nonneg (Real.exp_pos _).le
      (add_nonneg (by positivity) (mul_nonneg (sq_nonneg t) (by linarith [hx.2])))
  · exact le_rfl

theorem diracCase2Measure_zero :
    diracCase2Measure 0 = Measure.dirac diracCase2Point := by
  simp [diracCase2Measure, diracCase2AtomMass_apply]

private lemma integrableOn_ite_lt_one_Ioi (a : ℝ) {g' : ℝ → ℝ} (hg' : Continuous g') :
    IntegrableOn (fun r ↦ if r < 1 then g' r else 0) (Ioi a) := by
  have hIoc : IntegrableOn (fun r ↦ if r < 1 then g' r else 0) (Ioc a 1) := by
    rw [IntegrableOn, ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
    refine ((hg'.integrableOn_Ioc).mono_set Ioo_subset_Ioc_self).congr_fun
      (fun r hr ↦ by simp [hr.2]) measurableSet_Ioo
  rw [← integrable_indicator_iff measurableSet_Ioi,
    indicator_Ioi_eq_Ioc_of_zero_ge_one (fun r hr ↦ by rw [ite_eq_right_iff]; intro h; linarith),
    integrable_indicator_iff measurableSet_Ioc]
  exact hIoc

private lemma integrableOn_diracCase2Density_posOrthant (t : ℝ) :
    IntegrableOn (diracCase2Density t) (posOrthant 1) := by
  let g : ℝ → ℝ := fun r ↦
    if r < 1 then Real.exp (-t * r) * (2 * t + t ^ 2 * (1 - r)) else 0
  have hEq : EqOn (fun x ↦ g (x 0)) (diracCase2Density t) (posOrthant 1) := by
    intro x hx
    have hx0 : 0 < x 0 := mem_posOrthant_iff.mp hx 0
    dsimp only [g]
    by_cases hx1 : x 0 < 1 <;> simp [diracCase2Density_apply, hx0, hx1]
  have hIntIoi : IntegrableOn g (Ioi (0 : ℝ)) :=
    integrableOn_ite_lt_one_Ioi 0
      (by fun_prop : Continuous fun r ↦ Real.exp (-t * r) * (2 * t + t ^ 2 * (1 - r)))
  exact (integrableOn_posOrthant1B hIntIoi).congr_fun hEq (measurableSet_posOrthant 1)

private lemma setIntegral_diracCase2Density_upperRay_split (t : ℝ) {a : ℝ} (ha : a ≤ 1) :
    (∫ r in Ioi a, if r < 1 then Real.exp (-t * r) * (2 * t + t ^ 2 * (1 - r)) else 0) =
      Real.exp (-t * a) * (1 + t * (1 - a)) - Real.exp (-t) := by
  let F : ℝ → ℝ := fun r ↦ ((-1 : ℝ) * Real.exp (-t * r)) * (1 + t * (1 - r))
  have hDer : ∀ r : ℝ, HasDerivAt F (Real.exp (-t * r) * (2 * t + t ^ 2 * (1 - r))) r := by
    intro r
    have hExp : HasDerivAt (fun s : ℝ ↦ (-1 : ℝ) * Real.exp (-t * s))
        (t * Real.exp (-t * r)) r :=
      ((((hasDerivAt_id r).const_mul (-t)).exp).const_mul (-1 : ℝ)).congr_deriv (by simp; ring)
    have hLin : HasDerivAt (fun s : ℝ ↦ 1 + t * (1 - s)) (-t) r :=
      ((((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).const_mul t).const_add 1).congr_deriv
        (by ring)
    exact (hExp.mul hLin).congr_deriv (by ring)
  rw [setIntegral_Ioi_eq_interval_one ha (fun r hr ↦ by rw [ite_eq_right_iff]; intro h; linarith)]
  have hCongr : intervalIntegral
      (fun r ↦ if r < 1 then Real.exp (-t * r) * (2 * t + t ^ 2 * (1 - r)) else 0) a 1 volume =
      intervalIntegral (fun r ↦ Real.exp (-t * r) * (2 * t + t ^ 2 * (1 - r))) a 1 volume := by
    rw [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le ha,
      ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    rw [ite_eq_left_iff]; intro h; exact absurd hr.2 h
  rw [hCongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hDer r)
    (Continuous.intervalIntegrable (by fun_prop) a 1)]
  dsimp only [F]
  simp only [sub_self, mul_zero, add_zero, mul_one, neg_one_mul]
  ring_nf

/-- Exact smooth total particle number $\mathcal{M}_0(u_{\mathrm{smooth}}(t)) = 1 + t - e^{-t}$
for Section 5.2.1 Test Case 2. -/
theorem totalNumber_diracCase2Density (t : ℝ) :
    totalNumber (diracCase2Density t) = 1 + t - Real.exp (-t) := by
  rw [totalNumber_apply]
  let g : ℝ → ℝ := fun r ↦
    if r < 1 then Real.exp (-t * r) * (2 * t + t ^ 2 * (1 - r)) else 0
  have hEq : EqOn (diracCase2Density t) (fun x : Euc[1] ↦ g (x 0)) (posOrthant 1) := by
    intro x hx
    have hx0 : 0 < x 0 := mem_posOrthant_iff.mp hx 0
    dsimp only [g]
    by_cases hx1 : x 0 < 1 <;> simp [diracCase2Density_apply, hx0, hx1]
  rw [setIntegral_congr_fun (measurableSet_posOrthant 1) hEq, setIntegral_posOrthant1B g]
  dsimp only [g]
  rw [setIntegral_diracCase2Density_upperRay_split t zero_le_one]
  simp only [mul_zero, Real.exp_zero, one_mul, sub_zero]
  ring

/-- Exact total particle number $\mathcal{M}_0(u_{\mathrm{smooth}}(t)) + e^{-t} = 1 + t$ for
Section 5.2.1 Test Case 2. -/
theorem totalNumber_diracCase2_add_atom (t : ℝ) :
    totalNumber (diracCase2Density t) + diracCase2AtomMass t = 1 + t := by
  rw [totalNumber_diracCase2Density, diracCase2AtomMass_apply]; ring

/-- Exact smooth total hypervolume $\mathcal{M}_1(u_{\mathrm{smooth}}(t)) = 1 - e^{-t}$ for
Section 5.2.1 Test Case 2. -/
theorem totalHypervol_diracCase2Density (t : ℝ) :
    totalHypervol (diracCase2Density t) = 1 - Real.exp (-t) := by
  rw [totalHypervol_apply]
  let G : ℝ → ℝ := fun r ↦ ((-1 : ℝ) * Real.exp (-t * r)) * (1 + t * r * (1 - r))
  have hDer : ∀ r : ℝ, HasDerivAt G (r * Real.exp (-t * r) * (2 * t + t ^ 2 * (1 - r))) r := by
    intro r
    have hExp : HasDerivAt (fun s : ℝ ↦ (-1 : ℝ) * Real.exp (-t * s))
        (t * Real.exp (-t * r)) r :=
      ((((hasDerivAt_id r).const_mul (-t)).exp).const_mul (-1 : ℝ)).congr_deriv (by simp; ring)
    have hPoly : HasDerivAt (fun s : ℝ ↦ 1 + t * s * (1 - s)) (t * (1 - 2 * r)) r := by
      have hProd := ((hasDerivAt_id r).const_mul t).mul ((hasDerivAt_const r (1 : ℝ)).sub
        (hasDerivAt_id r))
      exact (hProd.const_add 1).congr_deriv (by simp; ring)
    exact (hExp.mul hPoly).congr_deriv (by ring)
  let g : ℝ → ℝ := fun r ↦
    if r < 1 then r * Real.exp (-t * r) * (2 * t + t ^ 2 * (1 - r)) else 0
  have hEq : EqOn (fun x : Euc[1] ↦ hypervolWeight x * diracCase2Density t x)
      (fun x : Euc[1] ↦ g (x 0)) (posOrthant 1) := by
    intro x hx
    have hx0 : 0 < x 0 := mem_posOrthant_iff.mp hx 0
    dsimp only [g]
    rw [hypervolWeight_apply, Fin.prod_univ_one]
    by_cases hx1 : x 0 < 1
    · simp only [diracCase2Density_apply, hx0, hx1, and_self, ↓reduceIte]; ring
    · simp only [diracCase2Density_apply, hx1, and_false, ↓reduceIte, mul_zero]
  rw [setIntegral_congr_fun (measurableSet_posOrthant 1) hEq, setIntegral_posOrthant1B g]
  dsimp only [g]
  rw [setIntegral_Ioi_eq_interval_one zero_le_one (fun r hr ↦ by
      rw [ite_eq_right_iff]; intro h; linarith)]
  have hCongr : intervalIntegral
      (fun r ↦ if r < 1 then r * Real.exp (-t * r) * (2 * t + t ^ 2 * (1 - r)) else 0) 0 1 volume =
      intervalIntegral (fun r ↦ r * Real.exp (-t * r) * (2 * t + t ^ 2 * (1 - r))) 0 1 volume := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    rw [ite_eq_left_iff]; intro h; exact absurd hr.2 h
  rw [hCongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hDer r)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  dsimp only [G]
  simp only [mul_one, mul_zero, sub_self, zero_mul, add_zero, Real.exp_zero]
  ring

/-- Exact total hypervolume $\mathcal{M}_1(u_{\mathrm{smooth}}(t)) + e^{-t} = 1$ for
Section 5.2.1 Test Case 2. -/
theorem totalHypervol_diracCase2_add_atom (t : ℝ) :
    totalHypervol (diracCase2Density t) + hypervolWeight diracCase2Point * diracCase2AtomMass t =
      1 := by
  rw [totalHypervol_diracCase2Density, hypervolWeight_apply, Fin.prod_univ_one,
    diracCase2Point_zero, one_mul, diracCase2AtomMass_apply]
  ring

private lemma measurable_diracCase2Density (t : ℝ) : Measurable (diracCase2Density t) := by
  have hEq : diracCase2Density t =
      {x : Euc[1] | 0 < x 0 ∧ x 0 < 1}.indicator
        fun x ↦ Real.exp (-t * x 0) * (2 * t + t ^ 2 * (1 - x 0)) := by
    ext x; rw [diracCase2Density_apply]
    by_cases hx : 0 < x 0 ∧ x 0 < 1
    · have hmem : x ∈ {y : Euc[1] | 0 < y 0 ∧ y 0 < 1} := hx
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h), indicator_of_mem hmem]
    · have hmem : x ∉ {y : Euc[1] | 0 < y 0 ∧ y 0 < 1} := hx
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx), indicator_of_notMem hmem]
  rw [hEq]
  have hSet : MeasurableSet {x : Euc[1] | 0 < x 0 ∧ x 0 < 1} :=
    (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous |>.inter
      (isOpen_lt (EuclideanSpace.proj 0).continuous continuous_const)).measurableSet
  exact Continuous.measurable (by fun_prop) |>.indicator hSet

private lemma setIntegral_diracCase2Measure {t : ℝ} (ht : 0 ≤ t)
    {s : Set Euc[1]} (hs : MeasurableSet s) (_hsSub : s ⊆ posOrthant 1)
    (hPt : diracCase2Point ∈ s)
    {g : Euc[1] → ℝ} (hg : IntegrableOn (fun x ↦ diracCase2Density t x * g x) s) :
    (∫ x in s, g x ∂diracCase2Measure t) =
      (∫ x in s, diracCase2Density t x * g x) + diracCase2AtomMass t * g diracCase2Point := by
  classical
  let ρ : Euc[1] → ℝ := diracCase2Density t
  have hWDMeas : Measurable fun x ↦ ENNReal.ofReal (ρ x) :=
    ENNReal.measurable_ofReal.comp (measurable_diracCase2Density t)
  have hWDInt : Integrable g ((volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)).restrict s) := by
    change IntegrableOn g s (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x))
    rw [← integrable_indicator_iff hs,
      MeasureTheory.integrable_withDensity_iff hWDMeas
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hFunEq : (fun x : Euc[1] ↦ s.indicator g x * (ENNReal.ofReal (ρ x)).toReal) =
        s.indicator (fun x ↦ diracCase2Density t x * g x) := by
      ext x
      by_cases hx : x ∈ s
      · have hnn : 0 ≤ ρ x := diracCase2Density_nonneg ht x
        rw [indicator_of_mem hx, indicator_of_mem hx, ENNReal.toReal_ofReal hnn]
        dsimp only [ρ]; rw [mul_comm]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
    rw [hFunEq, integrable_indicator_iff hs]
    exact hg
  have hDirInt : Integrable g
      (ENNReal.ofReal (diracCase2AtomMass t) • (Measure.dirac diracCase2Point).restrict s) :=
    ((MeasureTheory.integrable_dirac (a := diracCase2Point) (f := g)
      eNorm_lt_top).mono_measure Measure.restrict_le_self).smul_measure ENNReal.ofReal_ne_top
  have hMeasEq : diracCase2Measure t =
      volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) +
        ENNReal.ofReal (diracCase2AtomMass t) • Measure.dirac diracCase2Point := by
    simp only [diracCase2Measure, ρ]
  rw [hMeasEq, Measure.restrict_add, Measure.restrict_smul]
  change (∫ x, g x ∂((volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)).restrict s +
      ENNReal.ofReal (diracCase2AtomMass t) • (Measure.dirac diracCase2Point).restrict s)) = _
  rw [integral_add_measure hWDInt hDirInt, integral_smul_measure,
    MeasureTheory.setIntegral_dirac g diracCase2Point s,
    ENNReal.toReal_ofReal (by rw [diracCase2AtomMass_apply]; exact (Real.exp_pos _).le),
    ite_eq_left_iff.mpr fun h ↦ absurd hPt h]
  have hWDVal : (∫ x in s, g x ∂volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) =
      ∫ x in s, diracCase2Density t x * g x := by
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hWDMeas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) g hs]
    refine MeasureTheory.setIntegral_congr_fun hs fun x _ ↦ ?_
    have hnn : 0 ≤ diracCase2Density t x := diracCase2Density_nonneg ht x
    dsimp only [ρ]
    simp only [smul_eq_mul, ENNReal.toReal_ofReal hnn]
  rw [hWDVal]
  ring

/-- Combined zeroth moment $\int_{\mathbb{R}_+^1} 1\, d\mu_t = 1 + t$ under `diracCase2Measure`. -/
theorem setIntegral_diracCase2Measure_one {t : ℝ} (ht : 0 ≤ t) :
    (∫ _x in posOrthant 1, (1 : ℝ) ∂diracCase2Measure t) = 1 + t := by
  have hInt : IntegrableOn (fun x : Euc[1] ↦ diracCase2Density t x * 1) (posOrthant 1) := by
    simpa only [mul_one] using integrableOn_diracCase2Density_posOrthant t
  rw [setIntegral_diracCase2Measure ht (measurableSet_posOrthant 1) Subset.rfl
    diracCase2Point_mem_posOrthant hInt, mul_one]
  simpa only [mul_one, ← totalNumber_apply] using totalNumber_diracCase2_add_atom t

/-- Combined hypervolume moment $\int_{\mathbb{R}_+^1} x\, d\mu_t = 1$ under `diracCase2Measure`. -/
theorem setIntegral_diracCase2Measure_hypervol {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in posOrthant 1, hypervolWeight x ∂diracCase2Measure t) = 1 := by
  let g : ℝ → ℝ := fun r ↦
    if r < 1 then r * Real.exp (-t * r) * (2 * t + t ^ 2 * (1 - r)) else 0
  have hEq : EqOn (fun x : Euc[1] ↦ g (x 0))
      (fun x : Euc[1] ↦ diracCase2Density t x * hypervolWeight x) (posOrthant 1) := by
    intro x hx
    have hx0 : 0 < x 0 := mem_posOrthant_iff.mp hx 0
    dsimp only [g]
    rw [hypervolWeight_apply, Fin.prod_univ_one]
    by_cases hx1 : x 0 < 1
    · simp only [diracCase2Density_apply, hx0, hx1, and_self, ↓reduceIte]; ring
    · simp only [diracCase2Density_apply, hx1, and_false, ↓reduceIte, zero_mul]
  have hIntIoi : IntegrableOn g (Ioi (0 : ℝ)) :=
    integrableOn_ite_lt_one_Ioi 0
      (by fun_prop : Continuous fun r ↦ r * Real.exp (-t * r) * (2 * t + t ^ 2 * (1 - r)))
  have hInt := (integrableOn_posOrthant1B hIntIoi).congr_fun hEq (measurableSet_posOrthant 1)
  rw [setIntegral_diracCase2Measure ht (measurableSet_posOrthant 1) Subset.rfl
    diracCase2Point_mem_posOrthant hInt]
  have hSwap : (∫ x in posOrthant 1, diracCase2Density t x * hypervolWeight x) =
      totalHypervol (diracCase2Density t) := by
    rw [totalHypervol_apply]
    exact MeasureTheory.setIntegral_congr_fun (measurableSet_posOrthant 1) fun x _ ↦ mul_comm _ _
  rw [hSwap, mul_comm (diracCase2AtomMass t), totalHypervol_diracCase2_add_atom t]

/-- Measure-valued collisional loss density at $(t, x)$ against `diracCase2Measure t`. -/
def diracCase2Loss (t : ℝ) (x : Euc[1]) : ℝ :=
  ∫ y in posOrthant 1, productCollision1D x y * diracCase2Density t x ∂diracCase2Measure t

/-- Measure-valued breakage gain density at $(t, x)$ against `diracCase2Measure t`. -/
def diracCase2Gain (t : ℝ) (x : Euc[1]) : ℝ :=
  ∫ z in posOrthant 1,
    ∫ y in upperRay x, binaryBreakage1D x y z * productCollision1D y z ∂diracCase2Measure t
      ∂diracCase2Measure t

theorem diracCase2Loss_eq {t : ℝ} (ht : 0 ≤ t) (x : Euc[1]) :
    diracCase2Loss t x = x 0 * diracCase2Density t x := by
  have hCongr : ∀ y : Euc[1],
      productCollision1D x y * diracCase2Density t x =
        (x 0 * diracCase2Density t x) * hypervolWeight y := fun y ↦ by
    rw [productCollision1D_apply, hypervolWeight_apply, Fin.prod_univ_one]; ring
  rw [diracCase2Loss]
  simp_rw [hCongr, integral_const_mul, setIntegral_diracCase2Measure_hypervol ht, mul_one]

theorem diracCase2Gain_eq {t : ℝ} (ht : 0 ≤ t) {x : Euc[1]} (hx0 : 0 < x 0) (hx1 : x 0 < 1) :
    diracCase2Gain t x = 2 * Real.exp (-t * x 0) * (1 + t * (1 - x 0)) := by
  have hxPos : x ∈ posOrthant 1 := by
    rw [mem_posOrthant_iff]; intro i; rw [Subsingleton.elim i 0]; exact hx0
  have hRaySub : upperRay x ⊆ posOrthant 1 := fun y hy ↦ mem_posOrthant_iff.mpr fun i ↦
    (mem_posOrthant_iff.mp hxPos i).trans_le (mem_upperRay_iff.mp hy i)
  have hPtRay : diracCase2Point ∈ upperRay x := by
    rw [mem_upperRay_iff]; intro i; rw [Subsingleton.elim i 0, diracCase2Point_zero]; exact hx1.le
  have hMassRay : (∫ y in upperRay x, (1 : ℝ) ∂diracCase2Measure t) =
      Real.exp (-t * x 0) * (1 + t * (1 - x 0)) := by
    let g : ℝ → ℝ := fun r ↦
      if r < 1 then Real.exp (-t * r) * (2 * t + t ^ 2 * (1 - r)) else 0
    have hEq : EqOn (fun y : Euc[1] ↦ g (y 0))
        (fun y : Euc[1] ↦ diracCase2Density t y * 1) (upperRay x) := by
      intro y hy
      have hy0 : 0 < y 0 := hx0.trans_le (mem_upperRay_iff.mp hy 0)
      dsimp only [g]
      by_cases hy1 : y 0 < 1 <;> simp [diracCase2Density_apply, hy0, hy1]
    have hIntIoi : IntegrableOn g (Ioi (x 0)) :=
      integrableOn_ite_lt_one_Ioi (x 0)
        (by fun_prop : Continuous fun r ↦ Real.exp (-t * r) * (2 * t + t ^ 2 * (1 - r)))
    have hInt := (integrableOn_upperRay1B x hIntIoi).congr_fun hEq (measurableSet_upperRay x)
    rw [setIntegral_diracCase2Measure ht (measurableSet_upperRay x) hRaySub hPtRay hInt, mul_one,
      setIntegral_congr_fun (measurableSet_upperRay x) hEq.symm,
      setIntegral_upperRay1B x g]
    dsimp only [g]
    rw [setIntegral_diracCase2Density_upperRay_split t hx1.le, diracCase2AtomMass_apply]
    ring
  have hInner : ∀ z : Euc[1],
      (∫ y in upperRay x, binaryBreakage1D x y z * productCollision1D y z ∂diracCase2Measure t) =
        2 * Real.exp (-t * x 0) * (1 + t * (1 - x 0)) * hypervolWeight z := fun z ↦ by
    have hCongr : EqOn (fun y : Euc[1] ↦ binaryBreakage1D x y z * productCollision1D y z)
        (fun _ ↦ 2 * z 0) (upperRay x) := by
      intro y hy
      dsimp only
      have hyx : x 0 ≤ y 0 := mem_upperRay_iff.mp hy 0
      have hy0 : 0 < y 0 := hx0.trans_le hyx
      simp only [binaryBreakage1D_apply, hx0, hyx, and_self, ↓reduceIte, productCollision1D_apply]
      field_simp [hy0.ne']
    rw [setIntegral_congr_fun (measurableSet_upperRay x) hCongr]
    have hConst : (fun _ : Euc[1] ↦ 2 * z 0) = fun y ↦ (2 * z 0) * (1 : ℝ) := by
      ext y; ring
    rw [hConst, integral_const_mul, hMassRay, hypervolWeight_apply, Fin.prod_univ_one]
    ring
  rw [diracCase2Gain]
  simp_rw [hInner, integral_const_mul, setIntegral_diracCase2Measure_hypervol ht, mul_one]

/-- Exact continuous PDE satisfaction $\partial_t u_{\mathrm{smooth}}(x, t) =
\mathcal{B}(x, t) - \mathcal{A}(x, t)$ on $(0, 1)$ for `diracCase2Density` and
`diracCase2Measure`. -/
theorem hasDerivAt_diracCase2Density {t : ℝ} (ht : 0 ≤ t) {x : Euc[1]}
    (hx0 : 0 < x 0) (hx1 : x 0 < 1) :
    HasDerivAt (fun s ↦ diracCase2Density s x) (diracCase2Gain t x - diracCase2Loss t x) t := by
  have hFn : (fun s : ℝ ↦ diracCase2Density s x) =
      fun s ↦ Real.exp (-s * x 0) * (2 * s + s ^ 2 * (1 - x 0)) := by
    ext s; simp only [diracCase2Density_apply, hx0, hx1, and_self, ↓reduceIte]
  rw [hFn, diracCase2Gain_eq ht hx0 hx1, diracCase2Loss_eq ht x]
  simp only [diracCase2Density_apply, hx0, hx1, and_self, ↓reduceIte]
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s * x 0)) (-x 0 * Real.exp (-t * x 0)) t :=
    ((((hasDerivAt_id t).neg.mul_const (x 0)).exp).congr_deriv (by simp; ring))
  have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s + s ^ 2 * (1 - x 0)) (2 + 2 * t * (1 - x 0)) t :=
    (((hasDerivAt_id t).const_mul 2).add
      (((hasDerivAt_pow 2 t)).mul_const (1 - x 0))).congr_deriv (by simp)
  exact (h1.mul h2).congr_deriv (by ring)

/-- Exact Dirac atom weight decay ODE $\frac{d}{dt} e^{-t} = -e^{-t} \int_{\mathbb{R}_+^1}
\Gamma(1, z)\, d\mu_t(z)$ for Section 5.2.1 Test Case 2. -/
theorem hasDerivAt_diracCase2AtomMass {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt diracCase2AtomMass
      (-diracCase2AtomMass t *
        ∫ z in posOrthant 1, productCollision1D diracCase2Point z ∂diracCase2Measure t) t := by
  have hInt : (∫ z in posOrthant 1, productCollision1D diracCase2Point z ∂diracCase2Measure t) =
      1 := by
    have hEq : (fun z : Euc[1] ↦ productCollision1D diracCase2Point z) = hypervolWeight := by
      ext z; rw [productCollision1D_apply, diracCase2Point_zero, one_mul,
        hypervolWeight_apply, Fin.prod_univ_one]
    rw [hEq, setIntegral_diracCase2Measure_hypervol ht]
  rw [hInt, mul_one, diracCase2AtomMass_def]
  exact ((hasDerivAt_neg t).exp).congr_deriv (by simp)

end DiracCase2

/-! ### 2. Sections 5.2.2–5.2.3, Test Cases 3 & 4: Multidimensional Manufactured Profiles -/

section ManufacturedProfiles

/-- Multidimensional product exponential profile
$u(\mathbf{x}, t) = (1 + t)^{2d} \exp\bigl(-(1 + t)\sum_{i=1}^d x_i\bigr)$ (Test Cases 3–4,
recovering Kostoglou–Karabelas in $d = 1$). -/
def manufacturedProductProfile (d : ℕ) (t : ℝ) (x : Euc[d]) : ℝ :=
  (1 + t) ^ (2 * d) * Real.exp (-(1 + t) * ∑ i : Fin d, x i)

theorem manufacturedProductProfile_def (d : ℕ) (t : ℝ) :
    manufacturedProductProfile d t = fun x : Euc[d] ↦
      (1 + t) ^ (2 * d) * Real.exp (-(1 + t) * ∑ i : Fin d, x i) := by rfl

@[simp, grind =] theorem manufacturedProductProfile_apply (d : ℕ) (t : ℝ) (x : Euc[d]) :
    manufacturedProductProfile d t x =
      (1 + t) ^ (2 * d) * Real.exp (-(1 + t) * ∑ i : Fin d, x i) := by rfl

/-- Manufactured forcing source $f(\mathbf{x}, t) = \partial_t u - (\mathcal{B}_{\mathrm{cont}}
- \mathcal{A}_{\mathrm{cont}})$ for `manufacturedProductProfile d t x` under `shatterBreakageKernel`
and `productCollisionKernel` (vanishing identically in $d = 1$). -/
def manufacturedProductSource (d : ℕ) (t : ℝ) (x : Euc[d]) : ℝ :=
  ((2 * (d : ℝ) / (1 + t) - ∑ i : Fin d, x i) + hypervolWeight x - (2 / (1 + t)) ^ d) *
    manufacturedProductProfile d t x

theorem manufacturedProductSource_def (d : ℕ) (t : ℝ) :
    manufacturedProductSource d t = fun x : Euc[d] ↦
      ((2 * (d : ℝ) / (1 + t) - ∑ i : Fin d, x i) + hypervolWeight x - (2 / (1 + t)) ^ d) *
        manufacturedProductProfile d t x := by rfl

@[simp, grind =] theorem manufacturedProductSource_apply (d : ℕ) (t : ℝ) (x : Euc[d]) :
    manufacturedProductSource d t x =
      ((2 * (d : ℝ) / (1 + t) - ∑ i : Fin d, x i) + hypervolWeight x - (2 / (1 + t)) ^ d) *
        manufacturedProductProfile d t x := by rfl

/-- In dimension $d = 1$, the manufactured forcing vanishes identically, recovering the exact
unforced Kostoglou–Karabelas solution. -/
theorem manufacturedProductSource_one (t : ℝ) (x : Euc[1]) :
    manufacturedProductSource 1 t x = 0 := by
  rw [manufacturedProductSource_apply, hypervolWeight_apply, Fin.prod_univ_one, Fin.sum_univ_one]
  norm_num

/-- Explicit 2D manufactured profile $(1 + t)^4 \exp(-(1 + t)(x_0 + x_1))$ (Section 5.2.2,
Test Case 3). -/
theorem manufacturedProductProfile_two (t : ℝ) (x : Euc[2]) :
    manufacturedProductProfile 2 t x =
      (1 + t) ^ 4 * Real.exp (-(1 + t) * (x 0 + x 1)) := by
  rw [manufacturedProductProfile_apply, Fin.sum_univ_two]

/-- Explicit 3D manufactured profile $(1 + t)^6 \exp(-(1 + t)(x_0 + x_1 + x_2))$ (Section 5.2.3,
Test Case 4). -/
theorem manufacturedProductProfile_three (t : ℝ) (x : Euc[3]) :
    manufacturedProductProfile 3 t x =
      (1 + t) ^ 6 * Real.exp (-(1 + t) * (x 0 + x 1 + x 2)) := by
  rw [manufacturedProductProfile_apply, Fin.sum_univ_three]

private lemma volume_restrict_univ_piE {d : ℕ} (s : Fin d → Set ℝ) :
    (volume : Measure (Fin d → ℝ)).restrict (Set.pi univ s) =
      Measure.pi fun i ↦ volume.restrict (s i) := by
  symm; refine Measure.pi_eq fun t ht ↦ ?_
  rw [Measure.restrict_apply (MeasurableSet.univ_pi ht), ← Set.pi_inter_distrib,
    volume_pi, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ (Measure.restrict_apply (ht i)).symm

private lemma preimage_posOrthantE {d : ℕ} :
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' (Set.pi univ fun _ ↦ Ioi (0 : ℝ)) =
      posOrthant d := by
  ext x; simp

private lemma preimage_upperRayE {d : ℕ} (x : Euc[d]) :
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' (Set.pi univ fun i ↦ Ici (x i)) =
      upperRay x := by
  ext y; simp [Pi.le_def]

private lemma integral_exp_neg_mul_IoiE {a : ℝ} (ha : 0 < a) (c : ℝ) :
    (∫ r in Ioi c, Real.exp (-a * r)) = Real.exp (-a * c) / a := by
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr ha) c]
  have hne : a ≠ 0 := ha.ne'
  field_simp [hne]

private lemma integral_mul_exp_neg_mul_Ioi_zeroE {a : ℝ} (ha : 0 < a) :
    (∫ r in Ioi (0 : ℝ), r * Real.exp (-a * r)) = 1 / a ^ 2 := by
  let F : ℝ → ℝ := fun r ↦ -((a * r + 1) / a ^ 2) * Real.exp (-a * r)
  have hDer : ∀ r : ℝ, HasDerivAt F (r * Real.exp (-a * r)) r := fun r ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -((a * s + 1) / a ^ 2)) (-a / a ^ 2) r :=
      ((((hasDerivAt_id r).const_mul a).add_const 1).div_const (a ^ 2)).neg.congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-a * s)) (-a * Real.exp (-a * r)) r :=
      (((hasDerivAt_id r).const_mul (-a)).exp).congr_deriv (by simp; ring)
    refine (h1.mul h2).congr_deriv ?_; field_simp [ha.ne']; ring
  have hTendsto : Tendsto F atTop (𝓝 0) := by
    have hScale : Tendsto (fun r : ℝ ↦ a * r) atTop atTop := tendsto_id.const_mul_atTop ha
    have hT1 : Tendsto (fun r : ℝ ↦ (a * r) * Real.exp (-(a * r))) atTop (𝓝 0) :=
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hScale).congr fun r ↦ by simp
    have hT2 : Tendsto (fun r : ℝ ↦ Real.exp (-(a * r))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hScale
    have h0 := (hT1.add hT2).const_mul (-(1 / a ^ 2))
    simp only [add_zero, mul_zero] at h0
    refine h0.congr fun r ↦ ?_; dsimp only [F]; ring_nf
  have hInt : IntegrableOn (fun r : ℝ ↦ r * Real.exp (-a * r)) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun r _ ↦ hDer r)
      (fun r hr ↦ mul_nonneg hr.le (Real.exp_pos _).le) hTendsto
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ ↦ hDer r) hInt hTendsto]
  simp [F]

/-- Exact total particle number $\mathcal{M}_0(t) = (1 + t)^d$ for
`manufacturedProductProfile d t`. -/
theorem totalNumber_manufacturedProductProfile {d : ℕ} {t : ℝ} (ht : -1 < t) :
    totalNumber (manufacturedProductProfile d t) = (1 + t) ^ d := by
  have ha : 0 < 1 + t := by linarith
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have he : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hFn : (fun x : Euc[d] ↦ manufacturedProductProfile d t x) =
      fun x ↦ (1 + t) ^ (2 * d) * ∏ i : Fin d, Real.exp (-(1 + t) * e x i) := by
    ext x
    rw [manufacturedProductProfile_apply, Finset.mul_sum, Real.exp_sum]
    rfl
  rw [totalNumber_apply, hFn, integral_const_mul, ← preimage_posOrthantE,
    he.setIntegral_preimage_emb e.measurableEmbedding
      (fun w : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-(1 + t) * w i)) _,
    volume_restrict_univ_piE,
    MeasureTheory.integral_fintype_prod_eq_prod
      (fun (_ : Fin d) (r : ℝ) ↦ Real.exp (-(1 + t) * r))]
  have hEach : (∫ r in Ioi (0 : ℝ), Real.exp (-(1 + t) * r)) = (1 + t)⁻¹ := by
    rw [integral_exp_neg_mul_IoiE ha 0, mul_zero, Real.exp_zero, one_div]
  rw [Finset.prod_congr rfl (fun _ _ ↦ hEach), Finset.prod_const, Finset.card_fin, inv_pow,
    show 2 * d = d + d by ring, pow_add]
  field_simp [ha.ne']

/-- Exact total hypervolume $\mathcal{M}_{1,\dots,1}(t) = 1$ for `manufacturedProductProfile d t`.
-/
theorem totalHypervol_manufacturedProductProfile {d : ℕ} {t : ℝ} (ht : -1 < t) :
    totalHypervol (manufacturedProductProfile d t) = 1 := by
  have ha : 0 < 1 + t := by linarith
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have he : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hFn : (fun x : Euc[d] ↦ hypervolWeight x * manufacturedProductProfile d t x) =
      fun x ↦ (1 + t) ^ (2 * d) *
        ∏ i : Fin d, (e x i * Real.exp (-(1 + t) * e x i)) := by
    ext x
    rw [hypervolWeight_apply, manufacturedProductProfile_apply, Finset.mul_sum, Real.exp_sum,
      mul_left_comm, ← Finset.prod_mul_distrib]
    rfl
  rw [totalHypervol_apply, hFn, integral_const_mul, ← preimage_posOrthantE,
    he.setIntegral_preimage_emb e.measurableEmbedding
      (fun w : Fin d → ℝ ↦ ∏ i : Fin d, (w i * Real.exp (-(1 + t) * w i))) _,
    volume_restrict_univ_piE,
    MeasureTheory.integral_fintype_prod_eq_prod
      (fun (_ : Fin d) (r : ℝ) ↦ r * Real.exp (-(1 + t) * r))]
  have hEach : (∫ r in Ioi (0 : ℝ), r * Real.exp (-(1 + t) * r)) = ((1 + t) ^ 2)⁻¹ := by
    rw [integral_mul_exp_neg_mul_Ioi_zeroE ha, one_div]
  rw [Finset.prod_congr rfl (fun _ _ ↦ hEach), Finset.prod_const, Finset.card_fin, inv_pow,
    ← pow_mul]
  exact mul_inv_cancel₀ (pow_ne_zero (2 * d) ha.ne')

/-- Exact continuous collisional loss $\mathcal{A}_{\mathrm{cont}}(u)(x) =
(\prod_i x_i)\, u(x, t)$ for `manufacturedProductProfile`. -/
theorem contLoss_manufacturedProductProfile {d : ℕ} {t : ℝ} (ht : -1 < t) (x : Euc[d]) :
    contLoss productCollisionKernel (manufacturedProductProfile d t) x =
      hypervolWeight x * manufacturedProductProfile d t x := by
  rw [contLoss_apply]
  have hCongr : ∀ y : Euc[d],
      productCollisionKernel x y * manufacturedProductProfile d t x *
          manufacturedProductProfile d t y =
        (hypervolWeight x * manufacturedProductProfile d t x) *
          (hypervolWeight y * manufacturedProductProfile d t y) := fun y ↦ by
    rw [productCollisionKernel_apply]; ring
  simp_rw [hCongr, integral_const_mul, ← totalHypervol_apply,
    totalHypervol_manufacturedProductProfile ht, mul_one]

/-- Exact continuous shatter breakage gain $\mathcal{B}_{\mathrm{cont}}(u)(x) =
\bigl(\frac{2}{1 + t}\bigr)^d u(x, t)$ on $\mathbb{R}_+^d$ for `manufacturedProductProfile`. -/
theorem contGain_manufacturedProductProfile {d : ℕ} {t : ℝ} (ht : -1 < t) {x : Euc[d]}
    (hx : x ∈ posOrthant d) :
    contGain shatterBreakageKernel productCollisionKernel (manufacturedProductProfile d t) x =
      (2 / (1 + t)) ^ d * manufacturedProductProfile d t x := by
  have ha : 0 < 1 + t := by linarith
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have he : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hRay : (∫ y in upperRay x, manufacturedProductProfile d t y) =
      (1 + t) ^ d * Real.exp (-(1 + t) * ∑ i : Fin d, x i) := by
    have hFn : (fun y : Euc[d] ↦ manufacturedProductProfile d t y) =
        fun y ↦ (1 + t) ^ (2 * d) * ∏ i : Fin d, Real.exp (-(1 + t) * e y i) := by
      ext y; rw [manufacturedProductProfile_apply, Finset.mul_sum, Real.exp_sum]; rfl
    rw [hFn, integral_const_mul, ← preimage_upperRayE x,
      he.setIntegral_preimage_emb e.measurableEmbedding
        (fun w : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-(1 + t) * w i)) _,
      volume_restrict_univ_piE,
      MeasureTheory.integral_fintype_prod_eq_prod
        (fun (_ : Fin d) (r : ℝ) ↦ Real.exp (-(1 + t) * r))]
    have hEach : ∀ i : Fin d,
        (∫ r in Ici (x i), Real.exp (-(1 + t) * r)) = Real.exp (-(1 + t) * x i) / (1 + t) :=
      fun i ↦ by rw [integral_Ici_eq_integral_Ioi, integral_exp_neg_mul_IoiE ha (x i)]
    simp_rw [hEach]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin, ← Real.exp_sum,
      ← Finset.mul_sum, show 2 * d = d + d by ring, pow_add]
    field_simp [ha.ne']
  rw [contGain_apply]
  have hOuter : ∀ z ∈ posOrthant d,
      (∫ y in upperRay x,
        shatterBreakageKernel x y z * productCollisionKernel y z *
          manufacturedProductProfile d t y * manufacturedProductProfile d t z) =
      ((2 / (1 + t)) ^ d * manufacturedProductProfile d t x) *
        (hypervolWeight z * manufacturedProductProfile d t z) := fun z _ ↦ by
    have hInner : EqOn
        (fun y : Euc[d] ↦ shatterBreakageKernel x y z * productCollisionKernel y z *
          manufacturedProductProfile d t y * manufacturedProductProfile d t z)
        (fun y : Euc[d] ↦
          ((2 : ℝ) ^ d * hypervolWeight z * manufacturedProductProfile d t z) *
            manufacturedProductProfile d t y)
        (upperRay x) := by
      intro y hy
      dsimp only
      have hBox : x ∈ lowerBox y := (mem_posOrthant_and_mem_upperRay_iff.mp ⟨hx, hy⟩).2
      have hyPos : 0 < hypervolWeight y := by
        rw [hypervolWeight_apply]
        exact Finset.prod_pos fun i _ ↦
          (mem_posOrthant_iff.mp hx i).trans_le (mem_upperRay_iff.mp hy i)
      rw [shatterBreakageKernel_apply, productCollisionKernel_apply]
      split_ifs
      field_simp [hyPos.ne']
    rw [setIntegral_congr_fun (measurableSet_upperRay x) hInner, integral_const_mul, hRay,
      manufacturedProductProfile_apply d t x, div_pow, show 2 * d = d + d by ring, pow_add]
    field_simp [ha.ne']
  rw [setIntegral_congr_fun (measurableSet_posOrthant d) hOuter, integral_const_mul,
    ← totalHypervol_apply, totalHypervol_manufacturedProductProfile ht, mul_one]

/-- Exact manufactured PDE identity $\partial_t u(\mathbf{x}, t) =
\mathcal{B}_{\mathrm{cont}}(u)(\mathbf{x}) - \mathcal{A}_{\mathrm{cont}}(u)(\mathbf{x}) +
f(\mathbf{x}, t)$ for `manufacturedProductProfile d t x` on $(-1, \infty) \times \mathbb{R}_+^d$.
-/
theorem hasDerivAt_manufacturedProductProfile_pde {d : ℕ} {t : ℝ} (ht : -1 < t) {x : Euc[d]}
    (hx : x ∈ posOrthant d) :
    HasDerivAt (fun s ↦ manufacturedProductProfile d s x)
      (contGain shatterBreakageKernel productCollisionKernel (manufacturedProductProfile d t) x -
        contLoss productCollisionKernel (manufacturedProductProfile d t) x +
        manufacturedProductSource d t x) t := by
  have ha : (1 + t : ℝ) ≠ 0 := by linarith
  let S : ℝ := ∑ i : Fin d, x i
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ (2 * d))
      (((2 * d : ℕ) : ℝ) * (1 + t) ^ (2 * d - 1)) t :=
    ((hasDerivAt_id t).const_add 1).pow (2 * d) |>.congr_deriv (by simp)
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(1 + s) * S))
      (-S * Real.exp (-(1 + t) * S)) t :=
    ((((hasDerivAt_id t).const_add 1).neg.mul_const S).exp).congr_deriv (by simp; ring)
  have hProd := h1.mul h2
  have hPow : ((2 * d : ℕ) : ℝ) * (1 + t) ^ (2 * d - 1) =
      (2 * (d : ℝ) / (1 + t)) * (1 + t) ^ (2 * d) := by
    rcases d with _ | d'
    · simp
    · rw [show 2 * (d' + 1) - 1 = 2 * d' + 1 by omega,
        show 2 * (d' + 1) = (2 * d' + 1) + 1 by omega, pow_succ]
      push_cast
      field_simp [ha]
      ring
  rw [contGain_manufacturedProductProfile ht hx, contLoss_manufacturedProductProfile ht x,
    manufacturedProductSource_apply]
  refine hProd.congr_deriv ?_
  dsimp only [S]
  rw [manufacturedProductProfile_apply, hPow]
  ring

end ManufacturedProfiles

end

end Papers.arxiv_2604_10613
