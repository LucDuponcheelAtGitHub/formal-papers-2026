
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Su, Yang Xu, Guangyue Han, "A
   Hardy-Space Proof of the Filter-Only Gaussian Feedback-Capacity Formula", arXiv:2609.15977,
   https://arxiv.org/abs/2609.15977. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.Beurling
public import PaperLib.Analysis.Complex.HardySpace.ModelSpace
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.JensenFormula

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Complex.RadialUniqueness

/-!
# Section 1: The Variational Feedback-Capacity Problem and Hardy-Space Preliminaries

This module formalizes Section 1.1 (*The Variational Problem*) and the foundational Hardy-space
and Jensen-formula preliminaries of Section 1.2 (*Hardy-Space Preliminaries*) of Jun Su, Yang Xu,
and Guangyue Han, *"A Hardy-Space Proof of the Filter-Only Gaussian Feedback-Capacity Formula"*
(`arXiv:2609.15977v2`).

## Main definitions and results

- `Papers.«arxiv-2609.15977».μT`: normalized Haar probability measure on the unit circle
  $\mathbb{T} = \mathtt{UnitAddCircle}$.
- `Papers.«arxiv-2609.15977».IsNoiseSDF`: stationary Gaussian noise spectral density function
  $S_Z \in L^1(\mathbb{T})$ satisfying $S_Z \ge 0$ a.e. and $S_Z(-t) = S_Z(t)$ a.e.
- `Papers.«arxiv-2609.15977».SatisfiesPaleyWiener`: the Paley–Wiener (Szegő) logarithmic
  integrability condition (Eq. (2)), $S_Z \in L^1(\mathbb{T})$, $S_Z > 0$ a.e., and
  $\log S_Z \in L^1(\mathbb{T})$.
- `Papers.«arxiv-2609.15977».HasPositiveEssInf`: the uniform essential lower bound condition
  (Eq. (3)), $\exists \delta > 0,\ S_Z \ge \delta$ a.e. on $\mathbb{T}$.
- `Papers.«arxiv-2609.15977».satisfiesPaleyWiener_of_hasPositiveEssInf`: condition
  Eq. (3) implies Eq. (2) for integrable $S_Z$.
- `Papers.«arxiv-2609.15977».unitRootNoiseSDF`,
  `Papers.«arxiv-2609.15977».isNoiseSDF_unitRootNoiseSDF`,
  `Papers.«arxiv-2609.15977».satisfiesPaleyWiener_unitRootNoiseSDF`,
  `Papers.«arxiv-2609.15977».not_hasPositiveEssInf_unitRootNoiseSDF`: the counterexample
  $S_Z(e^{i\theta}) = |1 - e^{i\theta}|^2$ (Section 1.1) showing that
  Eq. (2) is strictly weaker than Eq. (3).
- `Papers.«arxiv-2609.15977».HasRealTaylorCoeffs`,
  `Papers.«arxiv-2609.15977».hasRealTaylorCoeffs_iff_diskFunction_conj`: Hardy functions
  $f \in \mathcal{H}^2$ with real Taylor coefficients and their characterization via conjugation
  symmetry $f(\bar{z}) = \overline{f(z)}$ on $\mathbb{D}$.
- `Papers.«arxiv-2609.15977».IsRealStrictlyCausal`,
  `Papers.«arxiv-2609.15977».IsRealStrictlyCausalFilter`,
  `Papers.«arxiv-2609.15977».realPolyToHardy`: real strictly causal filters
  $B \in z\mathcal{H}^2$ (Eq. (4)) and real strictly causal polynomials
  $p \in \mathbb{R}[z]$ with $p(0) = 0$.
- `Papers.«arxiv-2609.15977».IsAdmissiblePair`, `Papers.«arxiv-2609.15977».inputSDF`,
  `Papers.«arxiv-2609.15977».outputSDF`, `Papers.«arxiv-2609.15977».powerFunctional`,
  `Papers.«arxiv-2609.15977».rateFunctional`, `Papers.«arxiv-2609.15977».filterOnlyPower`,
  `Papers.«arxiv-2609.15977».filterOnlyRate`: admissible pairs $(S_V, B)$, input/output SDFs
  (Eq. (5)), and power and rate functionals (Eqs. (6)–(7)).
- `Papers.«arxiv-2609.15977».feedbackCapacity` ($C_{\mathrm{FB}}(P)$, Eq. (8)),
  `Papers.«arxiv-2609.15977».filterOnlyCapacity` ($C_0(P)$, Eq. (9)),
  `Papers.«arxiv-2609.15977».polyFilterOnlyCapacity` ($C_{0,\mathrm{poly}}(P)$), and the chain of
  inequalities $C_{0,\mathrm{poly}}(P) \le C_0(P) \le C_{\mathrm{FB}}(P)$ (Eq. (10)).
- `Papers.«arxiv-2609.15977».jensen_formula_unitDisk`,
  `Papers.«arxiv-2609.15977».jensen_term_eq_zero_of_mem_sphere`,
  `Papers.«arxiv-2609.15977».jensen_lower_bound_unitDisk`: Theorem 1.1 (Jensen's formula on the
  closed unit disk, Eq. (15), boundary zero contribution, and lower bound).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology Polynomial
open scoped ENNReal InnerProductSpace NNReal ComplexConjugate

namespace Papers.arxiv_2609_15977

/-! ### Unit circle measure and basic circle helpers -/

/-- The normalized Haar probability measure on the unit circle
$\mathbb{T} = \mathtt{UnitAddCircle}$, corresponding to $\frac{d\theta}{2\pi}$ on $[-\pi, \pi]$. -/
abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

/-- Explicit unfolding of `μT`. -/
theorem μT_def : μT = AddCircle.haarAddCircle (T := 1) := (rfl)

/-- The boundary $L^2(\mathbb{T})$ space with respect to normalized Haar measure `μT`. -/
abbrev L2T : Type := Lp ℂ 2 μT

/-- Explicit unfolding of `L2T`. -/
theorem L2T_def : L2T = Lp ℂ 2 μT := (rfl)

private lemma volume_eq_μT : (volume : Measure UnitAddCircle) = μT := by
  simp [μT, AddCircle.volume_eq_smul_haarAddCircle]

private lemma continuous_toCircle_coe :
    Continuous (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ)) :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle

private lemma integrable_of_continuous {E : Type*} [NormedAddCommGroup E]
    {f : UnitAddCircle → E} (hf : Continuous f) : Integrable f μT :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integrable_comp_toCircle_of_circleIntegrable
    (f : ℂ → ℝ) (hci : CircleIntegrable f (0 : ℂ) 1)
    (hmeas : Measurable (fun t : UnitAddCircle ↦ f (AddCircle.toCircle t : ℂ))) :
    Integrable (fun t : UnitAddCircle ↦ f (AddCircle.toCircle t : ℂ)) μT := by
  rw [← volume_eq_μT, ← (AddCircle.measurePreserving_mk 1 0).map_eq]
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ f (circleMap 0 1 (2 * Real.pi * x))) volume 0 1 := by
    simpa [div_self Real.two_pi_pos.ne'] using hci.comp_mul_left (c := 2 * Real.pi)
  refine (integrable_map_measure hmeas.aestronglyMeasurable
    AddCircle.measurable_mk'.aemeasurable).mpr ?_
  simpa only [IntegrableOn, Function.comp_def, zero_add,
    show ∀ x : ℝ, (AddCircle.toCircle (x : UnitAddCircle) : ℂ) =
      circleMap 0 1 (2 * Real.pi * x) from fun x ↦ by
        simp [circleMap, AddCircle.toCircle_apply_mk, Circle.coe_exp]] using
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint1

private lemma ae_coeFn_finset_sum {ι : Type*} (s : Finset ι) (f : ι → L2T) :
    ((∑ i ∈ s, f i : L2T) : UnitAddCircle → ℂ) =ᵐ[μT]
      fun t ↦ ∑ i ∈ s, ((f i : L2T) t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℂ 2 μT] with t ht
    rw [ht, Pi.zero_apply, Finset.sum_empty]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with t hadd hsum
    rw [hadd, Pi.add_apply, hsum, Finset.sum_insert ha]

/-! ### Section 1.1: Noise Spectral Density, Paley–Wiener Condition, and Essential Infimum -/

/-- A function $S_Z : \mathbb{T} \to \mathbb{R}$ is a *noise spectral density function* (noise SDF)
if $S_Z \in L^1(\mathbb{T})$, $S_Z \ge 0$ a.e., and $S_Z(-t) = S_Z(t)$ a.e. (Section 1.1). -/
def IsNoiseSDF (S_Z : UnitAddCircle → ℝ) : Prop :=
  Integrable S_Z μT ∧ (∀ᵐ t ∂μT, 0 ≤ S_Z t) ∧ (∀ᵐ t ∂μT, S_Z (-t) = S_Z t)

/-- Explicit propositional formula for `IsNoiseSDF`. -/
theorem isNoiseSDF_def (S_Z : UnitAddCircle → ℝ) :
    IsNoiseSDF S_Z =
      (Integrable S_Z μT ∧ (∀ᵐ t ∂μT, 0 ≤ S_Z t) ∧ (∀ᵐ t ∂μT, S_Z (-t) = S_Z t)) := (rfl)

/-- Definitional characterization of `IsNoiseSDF`. -/
@[simp, grind =]
theorem isNoiseSDF_iff {S_Z : UnitAddCircle → ℝ} :
    IsNoiseSDF S_Z ↔
      Integrable S_Z μT ∧ (∀ᵐ t ∂μT, 0 ≤ S_Z t) ∧ (∀ᵐ t ∂μT, S_Z (-t) = S_Z t) := Iff.rfl

/-- The identically zero function is a valid nonnegative even SDF (used as $S_V \equiv 0$ in the
filter-only regime). -/
theorem isNoiseSDF_zero : IsNoiseSDF (0 : UnitAddCircle → ℝ) :=
  ⟨integrable_zero _ _ _, Eventually.of_forall fun _ ↦ le_rfl, Eventually.of_forall fun _ ↦ rfl⟩

/-- The *Paley–Wiener (Szegő) condition* (Eq. (2)): $S_Z \in L^1(\mathbb{T})$,
$S_Z > 0$ almost everywhere on $\mathbb{T}$, and $\log S_Z \in L^1(\mathbb{T})$. -/
def SatisfiesPaleyWiener (S_Z : UnitAddCircle → ℝ) : Prop :=
  Integrable S_Z μT ∧ (∀ᵐ t ∂μT, 0 < S_Z t) ∧ Integrable (fun t ↦ Real.log (S_Z t)) μT

/-- Explicit propositional formula for `SatisfiesPaleyWiener`. -/
theorem satisfiesPaleyWiener_def (S_Z : UnitAddCircle → ℝ) :
    SatisfiesPaleyWiener S_Z =
      (Integrable S_Z μT ∧ (∀ᵐ t ∂μT, 0 < S_Z t) ∧
        Integrable (fun t ↦ Real.log (S_Z t)) μT) := (rfl)

/-- Definitional characterization of `SatisfiesPaleyWiener`. -/
@[simp, grind =]
theorem satisfiesPaleyWiener_iff {S_Z : UnitAddCircle → ℝ} :
    SatisfiesPaleyWiener S_Z ↔
      Integrable S_Z μT ∧ (∀ᵐ t ∂μT, 0 < S_Z t) ∧
        Integrable (fun t ↦ Real.log (S_Z t)) μT := Iff.rfl

/-- The *positive essential infimum condition* (Eq. (3)): there exists $\delta > 0$
such that $S_Z(t) \ge \delta$ for almost every $t \in \mathbb{T}$. -/
def HasPositiveEssInf (S_Z : UnitAddCircle → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᵐ t ∂μT, δ ≤ S_Z t

/-- Explicit propositional formula for `HasPositiveEssInf`. -/
theorem hasPositiveEssInf_def (S_Z : UnitAddCircle → ℝ) :
    HasPositiveEssInf S_Z = (∃ δ : ℝ, 0 < δ ∧ ∀ᵐ t ∂μT, δ ≤ S_Z t) := (rfl)

/-- Definitional characterization of `HasPositiveEssInf`. -/
@[simp, grind =]
theorem hasPositiveEssInf_iff {S_Z : UnitAddCircle → ℝ} :
    HasPositiveEssInf S_Z ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ᵐ t ∂μT, δ ≤ S_Z t := Iff.rfl

private lemma abs_log_le_abs_log_add_self {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) :
    |Real.log x| ≤ |Real.log δ| + x := by
  have hx_pos : 0 < x := hδ.trans_le hx
  rcases le_total x 1 with hx1 | hx1
  · have hlog_le : Real.log x ≤ 0 := Real.log_nonpos hx_pos.le hx1
    have hlog_ge : Real.log δ ≤ Real.log x := Real.log_le_log hδ hx
    rw [abs_of_nonpos hlog_le, abs_of_nonpos (hlog_ge.trans hlog_le)]
    linarith
  · have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
    rw [abs_of_nonneg hlog_nn]
    have hlt : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx_pos).trans (by linarith)
    linarith [abs_nonneg (Real.log δ)]

/-- **Implication from Eq. (3) to Eq. (2)** (Section 1.1):
every integrable SDF $S_Z \in L^1(\mathbb{T})$ with a positive essential lower bound satisfies the
Paley–Wiener condition. -/
theorem satisfiesPaleyWiener_of_hasPositiveEssInf {S_Z : UnitAddCircle → ℝ}
    (hInt : Integrable S_Z μT) (hEss : HasPositiveEssInf S_Z) :
    SatisfiesPaleyWiener S_Z := by
  rcases hEss with ⟨δ, hδ_pos, hδ_le⟩
  refine ⟨hInt, hδ_le.mono fun t ht ↦ hδ_pos.trans_le ht, ?_⟩
  have hBound : Integrable (fun t : UnitAddCircle ↦ |Real.log δ| + S_Z t) μT :=
    (integrable_const |Real.log δ|).add hInt
  refine hBound.mono' (Real.measurable_log.comp_aemeasurable hInt.aemeasurable).aestronglyMeasurable
    (hδ_le.mono fun t ht ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_log_le_abs_log_add_self hδ_pos ht

/-- The boundary-zero noise spectral density function $S_Z(e^{i\theta}) = |1 - e^{i\theta}|^2$
from Section 1.1 (line 105). -/
def unitRootNoiseSDF (t : UnitAddCircle) : ℝ :=
  ‖(1 : ℂ) - (AddCircle.toCircle t : ℂ)‖ ^ 2

/-- Explicit formula for `unitRootNoiseSDF`. -/
theorem unitRootNoiseSDF_def (t : UnitAddCircle) :
    unitRootNoiseSDF t = ‖(1 : ℂ) - (AddCircle.toCircle t : ℂ)‖ ^ 2 := (rfl)

private lemma continuous_unitRootNoiseSDF : Continuous unitRootNoiseSDF :=
  ((continuous_const.sub continuous_toCircle_coe).norm).pow 2

/-- The function $S_Z(e^{i\theta}) = |1 - e^{i\theta}|^2$ is a valid noise SDF: it is integrable,
nonnegative, and even on $\mathbb{T}$. -/
theorem isNoiseSDF_unitRootNoiseSDF : IsNoiseSDF unitRootNoiseSDF := by
  refine ⟨integrable_of_continuous continuous_unitRootNoiseSDF,
    Eventually.of_forall fun _ ↦ sq_nonneg _, Eventually.of_forall fun t ↦ ?_⟩
  simp only [unitRootNoiseSDF, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj,
    ← Complex.norm_conj ((1 : ℂ) - starRingEnd ℂ (AddCircle.toCircle t : ℂ)),
    map_sub, map_one, RingHomCompTriple.comp_apply, RingHom.id_apply]

/-- The function $S_Z(e^{i\theta}) = |1 - e^{i\theta}|^2$ satisfies the Paley–Wiener condition
(Eq. (2), Section 1.1). -/
theorem satisfiesPaleyWiener_unitRootNoiseSDF : SatisfiesPaleyWiener unitRootNoiseSDF := by
  refine ⟨isNoiseSDF_unitRootNoiseSDF.1, ?_, ?_⟩
  · have h0 : μT ({0} : Set UnitAddCircle) = 0 := by
      rw [← volume_eq_μT, ← Metric.closedBall_zero, AddCircle.volume_closedBall]
      simp
    filter_upwards [compl_mem_ae_iff.mpr h0] with t ht
    rw [unitRootNoiseSDF]
    refine sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun hEq ↦ ht ?_))
    have h1 : AddCircle.toCircle t = AddCircle.toCircle (0 : UnitAddCircle) := by
      rw [AddCircle.toCircle_zero]
      exact Subtype.ext hEq.symm
    exact AddCircle.injective_toCircle one_ne_zero h1
  · have hci : CircleIntegrable (fun z : ℂ ↦ Real.log ‖z - 1‖) (0 : ℂ) 1 :=
      MeromorphicOn.circleIntegrable_log_norm (f := fun z : ℂ ↦ z - 1) (by fun_prop)
    have hmeas : Measurable (fun t : UnitAddCircle ↦ Real.log ‖(AddCircle.toCircle t : ℂ) - 1‖) :=
      Real.measurable_log.comp (continuous_toCircle_coe.sub continuous_const).norm.measurable
    have hint :
        Integrable (fun t : UnitAddCircle ↦ Real.log ‖(AddCircle.toCircle t : ℂ) - 1‖) μT :=
      integrable_comp_toCircle_of_circleIntegrable (fun z : ℂ ↦ Real.log ‖z - 1‖) hci hmeas
    have hEq : (fun t : UnitAddCircle ↦ Real.log (unitRootNoiseSDF t)) =
        fun t ↦ (2 : ℝ) * Real.log ‖(AddCircle.toCircle t : ℂ) - 1‖ := by
      funext t
      rw [unitRootNoiseSDF, norm_sub_rev, Real.log_pow, Nat.cast_ofNat]
    rw [hEq]
    exact hint.const_mul 2

/-- The function $S_Z(e^{i\theta}) = |1 - e^{i\theta}|^2$ fails the positive essential infimum
condition (Eq. (3)) because it vanishes at $e^{i\theta} = 1$
(Section 1.1). -/
theorem not_hasPositiveEssInf_unitRootNoiseSDF : ¬ HasPositiveEssInf unitRootNoiseSDF := by
  rintro ⟨δ, hδ_pos, hδ_le⟩
  have h0 : unitRootNoiseSDF 0 = 0 := by simp [unitRootNoiseSDF]
  let U : Set UnitAddCircle := {t : UnitAddCircle | unitRootNoiseSDF t < δ}
  have hU_open : IsOpen U := isOpen_lt continuous_unitRootNoiseSDF continuous_const
  have hU_nonempty : U.Nonempty := ⟨0, by simp [U, h0, hδ_pos]⟩
  have hU_pos : μT U ≠ 0 := hU_open.measure_ne_zero μT hU_nonempty
  have hU_zero : μT U = 0 :=
    measure_mono_null (fun t (ht : unitRootNoiseSDF t < δ) ↦ not_le.mpr ht) (ae_iff.mp hδ_le)
  exact hU_pos hU_zero

/-! ### Section 1.1 & 1.2: Real Taylor Coefficients and Real Strictly Causal Filters -/

/-- A Hardy function $f \in \mathcal{H}^2$ has *real Taylor coefficients* if all of its nonnegative
Fourier/Taylor coefficients $\widehat{f}(n) = \langle e_n, f \rangle_{\mathcal{H}^2}$ have zero
imaginary part (Section 1.2, line 152). -/
def HasRealTaylorCoeffs (f : TauCeti.HardySpace) : Prop :=
  ∀ n : ℕ, (TauCeti.hardyBasis.repr f n).im = 0

/-- Explicit propositional formula for `HasRealTaylorCoeffs`. -/
theorem hasRealTaylorCoeffs_def (f : TauCeti.HardySpace) :
    HasRealTaylorCoeffs f = (∀ n : ℕ, (TauCeti.hardyBasis.repr f n).im = 0) := (rfl)

/-- Definitional characterization of `HasRealTaylorCoeffs`. -/
@[simp, grind =]
theorem hasRealTaylorCoeffs_iff {f : TauCeti.HardySpace} :
    HasRealTaylorCoeffs f ↔ ∀ n : ℕ, (TauCeti.hardyBasis.repr f n).im = 0 := Iff.rfl

/-- Equivalently, $f \in \mathcal{H}^2$ has real Taylor coefficients iff every nonnegative Fourier
coefficient is equal to its complex conjugate. -/
theorem hasRealTaylorCoeffs_iff_conj_fourierCoeff (f : TauCeti.HardySpace) :
    HasRealTaylorCoeffs f ↔
      ∀ n : ℕ, starRingEnd ℂ (fourierCoeff (f : L2T) (n : ℤ)) =
        fourierCoeff (f : L2T) (n : ℤ) := by
  simp_rw [HasRealTaylorCoeffs, TauCeti.hardyBasis_repr, Complex.conj_eq_iff_im]

/-- The zero Hardy function has real Taylor coefficients. -/
theorem hasRealTaylorCoeffs_zero : HasRealTaylorCoeffs (0 : TauCeti.HardySpace) := fun _ ↦ by
  simp

/-- Each standard Hardy basis element $e_n(z) = z^n$ has real Taylor coefficients. -/
theorem hasRealTaylorCoeffs_hardyBasis (m : ℕ) :
    HasRealTaylorCoeffs (TauCeti.hardyBasis m) := fun n ↦ by
  rw [HilbertBasis.repr_self, lp.single_apply]
  by_cases h : n = m <;> simp [h]

/-- Functions with real Taylor coefficients are closed under addition. -/
theorem HasRealTaylorCoeffs.add {f g : TauCeti.HardySpace}
    (hf : HasRealTaylorCoeffs f) (hg : HasRealTaylorCoeffs g) :
    HasRealTaylorCoeffs (f + g) := fun n ↦ by
  simp [hf n, hg n]

/-- Functions with real Taylor coefficients are closed under negation. -/
theorem HasRealTaylorCoeffs.neg {f : TauCeti.HardySpace}
    (hf : HasRealTaylorCoeffs f) : HasRealTaylorCoeffs (-f) := fun n ↦ by
  simp [hf n]

/-- Functions with real Taylor coefficients are closed under subtraction. -/
theorem HasRealTaylorCoeffs.sub {f g : TauCeti.HardySpace}
    (hf : HasRealTaylorCoeffs f) (hg : HasRealTaylorCoeffs g) :
    HasRealTaylorCoeffs (f - g) := fun n ↦ by
  simp [hf n, hg n]

/-- Functions with real Taylor coefficients are closed under real scalar multiplication. -/
theorem HasRealTaylorCoeffs.real_smul {f : TauCeti.HardySpace}
    (hf : HasRealTaylorCoeffs f) (c : ℝ) :
    HasRealTaylorCoeffs ((c : ℂ) • f) := fun n ↦ by
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, hf n, mul_zero, zero_mul, add_zero]

private lemma hardyBasis_repr_hardyShift_zero (f : TauCeti.HardySpace) :
    TauCeti.hardyBasis.repr (TauCeti.hardyShift f) 0 = 0 := by
  rw [HilbertBasis.repr_apply_apply, ← ContinuousLinearMap.adjoint_inner_left,
    ← TauCeti.hardyBackwardShift_def, TauCeti.hardyBackwardShift_hardyBasis_zero,
    inner_zero_left]

private lemma hardyBasis_repr_hardyShift_succ (f : TauCeti.HardySpace) (k : ℕ) :
    TauCeti.hardyBasis.repr (TauCeti.hardyShift f) (k + 1) =
      TauCeti.hardyBasis.repr f k := by
  rw [HilbertBasis.repr_apply_apply, ← ContinuousLinearMap.adjoint_inner_left,
    ← TauCeti.hardyBackwardShift_def, TauCeti.hardyBackwardShift_hardyBasis_succ,
    ← HilbertBasis.repr_apply_apply]

/-- Forward shift $S f(z) = z f(z)$ preserves real Taylor coefficients. -/
theorem HasRealTaylorCoeffs.hardyShift {f : TauCeti.HardySpace}
    (hf : HasRealTaylorCoeffs f) :
    HasRealTaylorCoeffs (TauCeti.hardyShift f) := fun n ↦ by
  cases n with
  | zero =>
    rw [hardyBasis_repr_hardyShift_zero, Complex.zero_im]
  | succ k =>
    rw [hardyBasis_repr_hardyShift_succ]
    exact hf k

/-- Backward shift $S^* f(z) = (f(z) - f(0))/z$ preserves real Taylor coefficients. -/
theorem HasRealTaylorCoeffs.hardyBackwardShift {f : TauCeti.HardySpace}
    (hf : HasRealTaylorCoeffs f) :
    HasRealTaylorCoeffs (TauCeti.hardyBackwardShift f) := fun n ↦ by
  rw [TauCeti.hardyBasis_repr_hardyBackwardShift]
  exact hf (n + 1)

/-- If $f \in \mathcal{H}^2$ has real Taylor coefficients, then $f(0) \in \mathbb{R}$. -/
theorem HasRealTaylorCoeffs.im_diskFunction_zero {f : TauCeti.HardySpace}
    (hf : HasRealTaylorCoeffs f) : (f.diskFunction 0).im = 0 := by
  rw [TauCeti.HardySpace.diskFunction_apply_zero, ← Nat.cast_zero, ← TauCeti.hardyBasis_repr]
  exact hf 0

/-- **Conjugation symmetry characterization of real Taylor coefficients** (Section 1.2, line 152):
$f \in \mathcal{H}^2$ has real Taylor coefficients if and only if
$f(\bar{z}) = \overline{f(z)}$ for every $z \in \mathbb{D}$. -/
theorem hasRealTaylorCoeffs_iff_diskFunction_conj (f : TauCeti.HardySpace) :
    HasRealTaylorCoeffs f ↔
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        f.diskFunction (starRingEnd ℂ z) = starRingEnd ℂ (f.diskFunction z) := by
  rw [hasRealTaylorCoeffs_iff_conj_fourierCoeff]
  constructor
  · intro hf z hz
    have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hzc' : ‖starRingEnd ℂ z‖ < 1 := by simpa using hz'
    have hsum1 := f.hasSum_diskFunction hzc'
    have hsum2 := Complex.conjCLE.toContinuousLinearMap.hasSum (f.hasSum_diskFunction hz')
    refine hsum1.unique (hsum2.congr_fun fun n ↦ ?_)
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul, map_pow, hf n]
  · intro hsym
    have hmem : Memℓp (fun n : ℕ ↦ starRingEnd ℂ (TauCeti.hardyBasis.repr f n)) 2 := by
      rw [← memℓp_norm_iff]
      simpa only [Complex.norm_conj, memℓp_norm_iff] using lp.memℓp (TauCeti.hardyBasis.repr f)
    let c : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun n ↦ starRingEnd ℂ (TauCeti.hardyBasis.repr f n), hmem⟩
    let g : TauCeti.HardySpace := TauCeti.hardyBasis.repr.symm c
    have hg_repr (n : ℕ) :
        fourierCoeff (g : L2T) (n : ℤ) = starRingEnd ℂ (fourierCoeff (f : L2T) (n : ℤ)) := by
      rw [← TauCeti.hardyBasis_repr, ← TauCeti.hardyBasis_repr]
      change TauCeti.hardyBasis.repr (TauCeti.hardyBasis.repr.symm c) n = c n
      rw [LinearIsometryEquiv.apply_symm_apply]
    have hfg : Set.EqOn (g + (-1 : ℂ) • f).diskFunction 0 (Metric.ball 0 1) := fun z hz ↦ by
      have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have hzc : starRingEnd ℂ z ∈ Metric.ball (0 : ℂ) 1 := by
        simpa [mem_ball_zero_iff] using hz'
      have hzc' : ‖starRingEnd ℂ z‖ < 1 := mem_ball_zero_iff.mp hzc
      have hsum_g := g.hasSum_diskFunction hz'
      have hsum_f := Complex.conjCLE.toContinuousLinearMap.hasSum (f.hasSum_diskFunction hzc')
      have heq_z : g.diskFunction z = starRingEnd ℂ (f.diskFunction (starRingEnd ℂ z)) :=
        hsum_g.unique (hsum_f.congr_fun fun n ↦ by
          simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul, map_pow,
            RingHomCompTriple.comp_apply, RingHom.id_apply, hg_repr n])
      rw [TauCeti.HardySpace.diskFunction_add _ _ hz', TauCeti.HardySpace.diskFunction_smul,
        heq_z, hsym z hz, RingHomCompTriple.comp_apply, RingHom.id_apply, Pi.zero_apply]
      ring
    have hgf0 : g + (-1 : ℂ) • f = 0 :=
      (TauCeti.HardySpace.eqOn_diskFunction_zero_iff _).mp hfg
    have hgf : g = f := by
      rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at hgf0
      exact hgf0
    intro n
    rw [← hg_repr n, hgf]

/-- A Hardy function $B \in \mathcal{H}^2$ is *real strictly causal* if $B(0) = 0$ (equivalently
$B \in z\mathcal{H}^2$) and $B$ has real Taylor coefficients (Section 1.1, Eq. (4)). -/
def IsRealStrictlyCausal (B : TauCeti.HardySpace) : Prop :=
  B.diskFunction 0 = 0 ∧ HasRealTaylorCoeffs B

/-- Explicit propositional formula for `IsRealStrictlyCausal`. -/
theorem isRealStrictlyCausal_def (B : TauCeti.HardySpace) :
    IsRealStrictlyCausal B = (B.diskFunction 0 = 0 ∧ HasRealTaylorCoeffs B) := (rfl)

/-- Definitional characterization of `IsRealStrictlyCausal`. -/
@[simp, grind =]
theorem isRealStrictlyCausal_iff {B : TauCeti.HardySpace} :
    IsRealStrictlyCausal B ↔ B.diskFunction 0 = 0 ∧ HasRealTaylorCoeffs B := Iff.rfl

/-- The zero filter $B \equiv 0$ is real strictly causal. -/
theorem isRealStrictlyCausal_zero : IsRealStrictlyCausal (0 : TauCeti.HardySpace) :=
  ⟨TauCeti.HardySpace.diskFunction_zero 0, hasRealTaylorCoeffs_zero⟩

/-- A Hardy function $B \in \mathcal{H}^2$ satisfies $B(0) = 0$ if and only if
$B = S K$ ($B(z) = z K(z)$) for $K = S^* B \in \mathcal{H}^2$. -/
theorem diskFunction_zero_eq_zero_iff_eq_hardyShift_hardyBackwardShift (B : TauCeti.HardySpace) :
    B.diskFunction 0 = 0 ↔ B = TauCeti.hardyShift (TauCeti.hardyBackwardShift B) := by
  constructor
  · intro h0
    have hEq :
        Set.EqOn (B + (-1 : ℂ) • TauCeti.hardyShift (TauCeti.hardyBackwardShift B)).diskFunction
          0 (Metric.ball 0 1) := fun z hz ↦ by
      have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      rw [TauCeti.HardySpace.diskFunction_add _ _ hz', TauCeti.HardySpace.diskFunction_smul,
        TauCeti.diskFunction_hardyShift _ hz', TauCeti.diskFunction_hardyBackwardShift B hz',
        h0, sub_zero, Pi.zero_apply]
      ring
    have hsub := (TauCeti.HardySpace.eqOn_diskFunction_zero_iff _).mp hEq
    rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at hsub
    exact hsub
  · intro hB
    rw [hB, TauCeti.diskFunction_hardyShift _ (by simp), zero_mul]

/-- A Hardy function $B \in \mathcal{H}^2$ is a *real strictly causal filter* for a noise SDF
$S_Z$ (Eq. (4)) if $B$ is real strictly causal and has finite weighted noise power
$\int_{\mathbb{T}} |B(e^{i\theta})|^2 S_Z(e^{i\theta}) \frac{d\theta}{2\pi} < \infty$. -/
def IsRealStrictlyCausalFilter (S_Z : UnitAddCircle → ℝ) (B : TauCeti.HardySpace) : Prop :=
  IsRealStrictlyCausal B ∧
    Integrable (fun t : UnitAddCircle ↦ ‖((B : L2T) t)‖ ^ 2 * S_Z t) μT

/-- Explicit propositional formula for `IsRealStrictlyCausalFilter`. -/
theorem isRealStrictlyCausalFilter_def (S_Z : UnitAddCircle → ℝ) (B : TauCeti.HardySpace) :
    IsRealStrictlyCausalFilter S_Z B =
      (IsRealStrictlyCausal B ∧
        Integrable (fun t : UnitAddCircle ↦ ‖((B : L2T) t)‖ ^ 2 * S_Z t) μT) := (rfl)

/-- Definitional characterization of `IsRealStrictlyCausalFilter`. -/
@[simp, grind =]
theorem isRealStrictlyCausalFilter_iff {S_Z : UnitAddCircle → ℝ} {B : TauCeti.HardySpace} :
    IsRealStrictlyCausalFilter S_Z B ↔
      IsRealStrictlyCausal B ∧
        Integrable (fun t : UnitAddCircle ↦ ‖((B : L2T) t)‖ ^ 2 * S_Z t) μT := Iff.rfl

/-- The zero filter $B \equiv 0$ is a valid real strictly causal filter for any $S_Z$. -/
theorem isRealStrictlyCausalFilter_zero (S_Z : UnitAddCircle → ℝ) :
    IsRealStrictlyCausalFilter S_Z 0 := by
  refine ⟨isRealStrictlyCausal_zero, ?_⟩
  have hae : (fun t : UnitAddCircle ↦ ‖(((0 : TauCeti.HardySpace) : L2T) t)‖ ^ 2 * S_Z t) =ᵐ[μT]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [Lp.coeFn_zero ℂ 2 μT] with t ht
    change ‖((0 : L2T) t)‖ ^ 2 * S_Z t = 0
    rw [ht, Pi.zero_apply, norm_zero, sq, zero_mul, zero_mul]
  exact (integrable_zero _ _ μT).congr hae.symm

/-! ### Real Polynomial Filters in $\mathcal{H}^2$ -/

/-- Embedding of a real polynomial $p \in \mathbb{R}[z]$ into the boundary Hardy space
$\mathcal{H}^2$ (`TauCeti.HardySpace`) via the Fourier/monomial basis $e_n(z) = z^n$. -/
def realPolyToHardy (p : ℝ[X]) : TauCeti.HardySpace :=
  ∑ n ∈ Finset.range (p.natDegree + 1), (p.coeff n : ℂ) • TauCeti.hardyBasis n

/-- Explicit formula for `realPolyToHardy`. -/
theorem realPolyToHardy_def (p : ℝ[X]) :
    realPolyToHardy p =
      ∑ n ∈ Finset.range (p.natDegree + 1), (p.coeff n : ℂ) • TauCeti.hardyBasis n := (rfl)

/-- The $n$-th Taylor/Fourier coefficient of `realPolyToHardy p` is `(p.coeff n : ℂ)`. -/
@[simp]
theorem hardyBasis_repr_realPolyToHardy (p : ℝ[X]) (n : ℕ) :
    TauCeti.hardyBasis.repr (realPolyToHardy p) n = (p.coeff n : ℂ) := by
  rw [realPolyToHardy, map_sum]
  simp only [map_smul, HilbertBasis.repr_self, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul,
    Pi.smul_apply, lp.single_apply, smul_eq_mul]
  by_cases hn : n ∈ Finset.range (p.natDegree + 1)
  · rw [Finset.sum_eq_single n (fun m _ hmn ↦ by simp [Ne.symm hmn]) (fun h ↦ (h hn).elim)]
    simp
  · rw [Finset.sum_eq_zero fun m hm ↦ by
      have hne : n ≠ m := fun h ↦ hn (h ▸ hm)
      simp [hne]]
    have hgt : p.natDegree < n := by
      rw [Finset.mem_range, not_lt] at hn; omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

/-- Every real polynomial embedded into $\mathcal{H}^2$ has real Taylor coefficients. -/
theorem hasRealTaylorCoeffs_realPolyToHardy (p : ℝ[X]) :
    HasRealTaylorCoeffs (realPolyToHardy p) := fun n ↦ by
  simp

/-- The disk function of `realPolyToHardy p` at any $z \in \mathbb{C}$ agrees with the complex
polynomial evaluation `Polynomial.aeval z p`. -/
@[simp]
theorem diskFunction_realPolyToHardy (p : ℝ[X]) (z : ℂ) :
    (realPolyToHardy p).diskFunction z = Polynomial.aeval z p := by
  rw [TauCeti.HardySpace.diskFunction_def]
  simp_rw [← TauCeti.hardyBasis_repr, hardyBasis_repr_realPolyToHardy]
  rw [tsum_eq_sum (s := Finset.range (p.natDegree + 1)) fun n hn ↦ by
    rw [Finset.mem_range, not_lt] at hn
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Complex.ofReal_zero, zero_mul]]
  rw [Polynomial.aeval_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Algebra.smul_def, Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one, mul_comm]

/-- Almost everywhere on $\mathbb{T}$, the boundary value of `realPolyToHardy p` is
`Polynomial.aeval (AddCircle.toCircle t : ℂ) p`. -/
theorem ae_coe_realPolyToHardy (p : ℝ[X]) :
    ∀ᵐ t : UnitAddCircle ∂μT,
      ((realPolyToHardy p : L2T) t) = Polynomial.aeval (AddCircle.toCircle t : ℂ) p := by
  have hsum : ((realPolyToHardy p : L2T) : UnitAddCircle → ℂ) =ᵐ[μT]
      fun t ↦ ∑ n ∈ Finset.range (p.natDegree + 1),
        (p.coeff n : ℂ) * ((AddCircle.toCircle t : ℂ) ^ n) := by
    rw [realPolyToHardy, Submodule.coe_sum]
    have hterm : ∀ n ∈ Finset.range (p.natDegree + 1),
        ((((p.coeff n : ℂ) • TauCeti.hardyBasis n : TauCeti.HardySpace) : L2T) :
          UnitAddCircle → ℂ) =ᵐ[μT]
          fun t ↦ (p.coeff n : ℂ) * ((AddCircle.toCircle t : ℂ) ^ n) := fun n _ ↦ by
      rw [Submodule.coe_smul_of_tower, TauCeti.coe_hardyBasis, coe_fourierBasis]
      filter_upwards [Lp.coeFn_smul (p.coeff n : ℂ) (fourierLp (T := 1) 2 (n : ℤ)),
        coeFn_fourierLp (T := 1) 2 (n : ℤ)] with t hsmul hf
      rw [hsmul, Pi.smul_apply, hf, smul_eq_mul, fourier_apply, AddCircle.toCircle_zsmul,
        zpow_natCast, Circle.coe_pow]
    filter_upwards [ae_coeFn_finset_sum (Finset.range (p.natDegree + 1))
        (fun n ↦ (((p.coeff n : ℂ) • TauCeti.hardyBasis n : TauCeti.HardySpace) : L2T)),
      (eventually_all_finset (Finset.range (p.natDegree + 1))).mpr hterm] with t hsum_t hterm_t
    rw [hsum_t]
    exact Finset.sum_congr rfl fun n hn ↦ hterm_t n hn
  filter_upwards [hsum] with t ht
  rw [ht, Polynomial.aeval_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Algebra.smul_def, Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one, mul_comm]

/-- For every real polynomial $p \in \mathbb{R}[z]$ with $p(0) = 0$ and every integrable noise SDF
$S_Z \in L^1(\mathbb{T})$, `realPolyToHardy p` is a real strictly causal filter. -/
theorem isRealStrictlyCausalFilter_realPolyToHardy {S_Z : UnitAddCircle → ℝ}
    (hInt : Integrable S_Z μT) {p : ℝ[X]} (hp0 : p.eval 0 = 0) :
    IsRealStrictlyCausalFilter S_Z (realPolyToHardy p) := by
  refine ⟨⟨?_, hasRealTaylorCoeffs_realPolyToHardy p⟩, ?_⟩
  · rw [diskFunction_realPolyToHardy, Polynomial.aeval_def, Polynomial.eval₂_at_zero,
      Polynomial.coeff_zero_eq_eval_zero, hp0, map_zero]
  · have hcont : Continuous (fun t : UnitAddCircle ↦
        ‖Polynomial.aeval (AddCircle.toCircle t : ℂ) p‖ ^ 2) := by
      have hpoly : Continuous (fun z : ℂ ↦ (Polynomial.aeval z p : ℂ)) := by
        simpa using (p.map (algebraMap ℝ ℂ)).continuous
      exact ((hpoly.comp continuous_toCircle_coe).norm).pow 2
    have hint_cont : Integrable (fun t : UnitAddCircle ↦
        ‖Polynomial.aeval (AddCircle.toCircle t : ℂ) p‖ ^ 2 * S_Z t) μT := by
      obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
      exact (hInt.norm.const_mul M).mono'
        (hcont.aestronglyMeasurable.mul hInt.aestronglyMeasurable)
        (Eventually.of_forall fun t ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hM t (mem_univ t)) (norm_nonneg _))
    refine hint_cont.congr ?_
    filter_upwards [ae_coe_realPolyToHardy p] with t ht
    rw [ht]

/-! ### Section 1.1: Admissible Pairs, Input/Output SDFs, Power, Rate, and Capacities -/

/-- A pair $(S_V, B)$ is *admissible* for the noise SDF $S_Z$ (Section 1.1, lines 107–115) if
$S_V \in L^1(\mathbb{T})$ is a nonnegative even SDF and $B \in z\mathcal{H}^2$ is a real strictly
causal filter with $\int_{\mathbb{T}} |B|^2 S_Z \, d\mu < \infty$. -/
def IsAdmissiblePair (S_Z S_V : UnitAddCircle → ℝ) (B : TauCeti.HardySpace) : Prop :=
  IsNoiseSDF S_V ∧ IsRealStrictlyCausalFilter S_Z B

/-- Explicit propositional formula for `IsAdmissiblePair`. -/
theorem isAdmissiblePair_def (S_Z S_V : UnitAddCircle → ℝ) (B : TauCeti.HardySpace) :
    IsAdmissiblePair S_Z S_V B = (IsNoiseSDF S_V ∧ IsRealStrictlyCausalFilter S_Z B) := (rfl)

/-- Definitional characterization of `IsAdmissiblePair`. -/
@[simp, grind =]
theorem isAdmissiblePair_iff {S_Z S_V : UnitAddCircle → ℝ} {B : TauCeti.HardySpace} :
    IsAdmissiblePair S_Z S_V B ↔ IsNoiseSDF S_V ∧ IsRealStrictlyCausalFilter S_Z B := Iff.rfl

/-- Every real strictly causal filter $B$ gives an admissible filter-only pair $(0, B)$. -/
theorem isAdmissiblePair_zero_left {S_Z : UnitAddCircle → ℝ} {B : TauCeti.HardySpace}
    (hB : IsRealStrictlyCausalFilter S_Z B) : IsAdmissiblePair S_Z 0 B :=
  ⟨isNoiseSDF_zero, hB⟩

/-- The *input spectral density function* (Eq. (5)):
$S_X(e^{i\theta}) = S_V(e^{i\theta}) + |B(e^{i\theta})|^2 S_Z(e^{i\theta})$. -/
def inputSDF (S_Z S_V : UnitAddCircle → ℝ) (B : TauCeti.HardySpace) (t : UnitAddCircle) : ℝ :=
  S_V t + ‖((B : L2T) t)‖ ^ 2 * S_Z t

/-- Explicit formula for `inputSDF`. -/
theorem inputSDF_def (S_Z S_V : UnitAddCircle → ℝ) (B : TauCeti.HardySpace)
    (t : UnitAddCircle) :
    inputSDF S_Z S_V B t = S_V t + ‖((B : L2T) t)‖ ^ 2 * S_Z t := (rfl)

/-- The *output spectral density function* (Eq. (5)):
$S_Y(e^{i\theta}) = S_V(e^{i\theta}) + |1 + B(e^{i\theta})|^2 S_Z(e^{i\theta})$. -/
def outputSDF (S_Z S_V : UnitAddCircle → ℝ) (B : TauCeti.HardySpace) (t : UnitAddCircle) : ℝ :=
  S_V t + ‖(1 : ℂ) + ((B : L2T) t)‖ ^ 2 * S_Z t

/-- Explicit formula for `outputSDF`. -/
theorem outputSDF_def (S_Z S_V : UnitAddCircle → ℝ) (B : TauCeti.HardySpace)
    (t : UnitAddCircle) :
    outputSDF S_Z S_V B t = S_V t + ‖(1 : ℂ) + ((B : L2T) t)‖ ^ 2 * S_Z t := (rfl)

/-- The *average transmit power functional* (Eq. (6)):
$\mathcal{P}(S_V, B) = \int_{-\pi}^\pi (S_V(e^{i\theta}) + |B(e^{i\theta})|^2 S_Z(e^{i\theta}))
\frac{d\theta}{2\pi}$. -/
def powerFunctional (S_Z S_V : UnitAddCircle → ℝ) (B : TauCeti.HardySpace) : ℝ :=
  ∫ t : UnitAddCircle, inputSDF S_Z S_V B t ∂μT

/-- Explicit formula for `powerFunctional`. -/
theorem powerFunctional_def (S_Z S_V : UnitAddCircle → ℝ) (B : TauCeti.HardySpace) :
    powerFunctional S_Z S_V B = ∫ t : UnitAddCircle, inputSDF S_Z S_V B t ∂μT := (rfl)

/-- The *achievable rate functional* (Eq. (7)):
$\mathcal{R}(S_V, B) = \frac{1}{2} \int_{-\pi}^\pi \log \frac{S_Y(e^{i\theta})}{S_Z(e^{i\theta})}
\frac{d\theta}{2\pi}$. -/
def rateFunctional (S_Z S_V : UnitAddCircle → ℝ) (B : TauCeti.HardySpace) : ℝ :=
  (1 / 2 : ℝ) * ∫ t : UnitAddCircle, Real.log (outputSDF S_Z S_V B t / S_Z t) ∂μT

/-- Explicit formula for `rateFunctional`. -/
theorem rateFunctional_def (S_Z S_V : UnitAddCircle → ℝ) (B : TauCeti.HardySpace) :
    rateFunctional S_Z S_V B =
      (1 / 2 : ℝ) * ∫ t : UnitAddCircle, Real.log (outputSDF S_Z S_V B t / S_Z t) ∂μT := (rfl)

/-- The *filter-only power functional* $\mathcal{P}(0, B) = \int_{\mathbb{T}} |B|^2 S_Z \, d\mu$
appearing in Eq. (9). -/
def filterOnlyPower (S_Z : UnitAddCircle → ℝ) (B : TauCeti.HardySpace) : ℝ :=
  ∫ t : UnitAddCircle, ‖((B : L2T) t)‖ ^ 2 * S_Z t ∂μT

/-- Explicit formula for `filterOnlyPower`. -/
theorem filterOnlyPower_def (S_Z : UnitAddCircle → ℝ) (B : TauCeti.HardySpace) :
    filterOnlyPower S_Z B = ∫ t : UnitAddCircle, ‖((B : L2T) t)‖ ^ 2 * S_Z t ∂μT := (rfl)

/-- The *filter-only rate functional* $\int_{\mathbb{T}} \log |1 + B| \, d\mu$ appearing in
Eq. (9). -/
def filterOnlyRate (B : TauCeti.HardySpace) : ℝ :=
  ∫ t : UnitAddCircle, Real.log ‖(1 : ℂ) + ((B : L2T) t)‖ ∂μT

/-- Explicit formula for `filterOnlyRate`. -/
theorem filterOnlyRate_def (B : TauCeti.HardySpace) :
    filterOnlyRate B = ∫ t : UnitAddCircle, Real.log ‖(1 : ℂ) + ((B : L2T) t)‖ ∂μT := (rfl)

/-- Setting $S_V \equiv 0$ in `powerFunctional` yields `filterOnlyPower`. -/
@[simp]
theorem powerFunctional_zero_left (S_Z : UnitAddCircle → ℝ) (B : TauCeti.HardySpace) :
    powerFunctional S_Z 0 B = filterOnlyPower S_Z B := by
  simp [powerFunctional, filterOnlyPower, inputSDF]

/-- Setting $S_V \equiv 0$ in `rateFunctional` when $S_Z > 0$ a.e. yields `filterOnlyRate`
(Section 1.1, lines 123–134). -/
theorem rateFunctional_zero_left {S_Z : UnitAddCircle → ℝ}
    (hpos : ∀ᵐ t ∂μT, 0 < S_Z t) (B : TauCeti.HardySpace) :
    rateFunctional S_Z 0 B = filterOnlyRate B := by
  rw [rateFunctional, filterOnlyRate, ← integral_const_mul]
  refine integral_congr_ae (hpos.mono fun t ht ↦ ?_)
  dsimp only [outputSDF, Pi.zero_apply]
  rw [zero_add, mul_div_cancel_right₀ _ ht.ne', Real.log_pow, Nat.cast_ofNat]
  ring

/-- For any admissible pair $(S_V, B)$ and noise SDF $S_Z \ge 0$ a.e., the power functional
$\mathcal{P}(S_V, B)$ is nonnegative. -/
theorem powerFunctional_nonneg {S_Z S_V : UnitAddCircle → ℝ} {B : TauCeti.HardySpace}
    (hSZ : ∀ᵐ t ∂μT, 0 ≤ S_Z t) (hSV : ∀ᵐ t ∂μT, 0 ≤ S_V t) :
    0 ≤ powerFunctional S_Z S_V B := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [hSZ, hSV] with t htZ htV
  dsimp only [inputSDF]
  positivity

/-- For any noise SDF $S_Z \ge 0$ a.e., the filter-only power $\mathcal{P}(0, B)$ is nonnegative. -/
theorem filterOnlyPower_nonneg {S_Z : UnitAddCircle → ℝ} (hSZ : ∀ᵐ t ∂μT, 0 ≤ S_Z t)
    (B : TauCeti.HardySpace) : 0 ≤ filterOnlyPower S_Z B := by
  rw [← powerFunctional_zero_left]
  exact powerFunctional_nonneg hSZ (Eventually.of_forall fun _ ↦ le_rfl)

/-- At $B = 0$, the filter-only power is $0$. -/
@[simp]
theorem filterOnlyPower_zero (S_Z : UnitAddCircle → ℝ) : filterOnlyPower S_Z 0 = 0 := by
  rw [filterOnlyPower]
  have hae : (fun t : UnitAddCircle ↦ ‖(((0 : TauCeti.HardySpace) : L2T) t)‖ ^ 2 * S_Z t) =ᵐ[μT]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [Lp.coeFn_zero ℂ 2 μT] with t ht
    change ‖((0 : L2T) t)‖ ^ 2 * S_Z t = 0
    rw [ht, Pi.zero_apply, norm_zero, sq, zero_mul, zero_mul]
  rw [integral_congr_ae hae, integral_zero]

/-- At $B = 0$, the filter-only rate is $0$. -/
@[simp]
theorem filterOnlyRate_zero : filterOnlyRate 0 = 0 := by
  rw [filterOnlyRate]
  have hae : (fun t : UnitAddCircle ↦ Real.log ‖(1 : ℂ) + (((0 : TauCeti.HardySpace) : L2T) t)‖)
      =ᵐ[μT] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Lp.coeFn_zero ℂ 2 μT] with t ht
    change Real.log ‖(1 : ℂ) + ((0 : L2T) t)‖ = 0
    rw [ht, Pi.zero_apply, add_zero, norm_one, Real.log_one]
  rw [integral_congr_ae hae, integral_zero]

/-- The set of achievable rates $\mathcal{R}(S_V, B)$ over all admissible pairs $(S_V, B)$
satisfying the power constraint $\mathcal{P}(S_V, B) \le P$. -/
def achievableFeedbackRates (S_Z : UnitAddCircle → ℝ) (P : ℝ) : Set ℝ :=
  {R : ℝ | ∃ (S_V : UnitAddCircle → ℝ) (B : TauCeti.HardySpace),
    IsAdmissiblePair S_Z S_V B ∧ powerFunctional S_Z S_V B ≤ P ∧ R = rateFunctional S_Z S_V B}

/-- Explicit set-builder formula for `achievableFeedbackRates`. -/
theorem achievableFeedbackRates_def (S_Z : UnitAddCircle → ℝ) (P : ℝ) :
    achievableFeedbackRates S_Z P =
      {R : ℝ | ∃ (S_V : UnitAddCircle → ℝ) (B : TauCeti.HardySpace),
        IsAdmissiblePair S_Z S_V B ∧ powerFunctional S_Z S_V B ≤ P ∧
          R = rateFunctional S_Z S_V B} := (rfl)

/-- The set of achievable filter-only rates
$\mathcal{R}(0, B) = \int_{\mathbb{T}} \log |1 + B| d\mu$ over all real strictly causal filters
$B \in z\mathcal{H}^2$ with $\mathcal{P}(0, B) \le P$. -/
def achievableFilterOnlyRates (S_Z : UnitAddCircle → ℝ) (P : ℝ) : Set ℝ :=
  {R : ℝ | ∃ B : TauCeti.HardySpace,
    IsRealStrictlyCausalFilter S_Z B ∧ filterOnlyPower S_Z B ≤ P ∧ R = filterOnlyRate B}

/-- Explicit set-builder formula for `achievableFilterOnlyRates`. -/
theorem achievableFilterOnlyRates_def (S_Z : UnitAddCircle → ℝ) (P : ℝ) :
    achievableFilterOnlyRates S_Z P =
      {R : ℝ | ∃ B : TauCeti.HardySpace,
        IsRealStrictlyCausalFilter S_Z B ∧ filterOnlyPower S_Z B ≤ P ∧
          R = filterOnlyRate B} := (rfl)

/-- The set of achievable polynomial filter-only rates over all real strictly causal polynomials
$p \in \mathbb{R}[z]$ ($p(0) = 0$) with $\mathcal{P}(0, p) \le P$. -/
def achievablePolyFilterOnlyRates (S_Z : UnitAddCircle → ℝ) (P : ℝ) : Set ℝ :=
  {R : ℝ | ∃ p : ℝ[X],
    p.eval 0 = 0 ∧ filterOnlyPower S_Z (realPolyToHardy p) ≤ P ∧
      R = filterOnlyRate (realPolyToHardy p)}

/-- Explicit set-builder formula for `achievablePolyFilterOnlyRates`. -/
theorem achievablePolyFilterOnlyRates_def (S_Z : UnitAddCircle → ℝ) (P : ℝ) :
    achievablePolyFilterOnlyRates S_Z P =
      {R : ℝ | ∃ p : ℝ[X],
        p.eval 0 = 0 ∧ filterOnlyPower S_Z (realPolyToHardy p) ≤ P ∧
          R = filterOnlyRate (realPolyToHardy p)} := (rfl)

/-- **Kim's Stationary Variational Feedback Capacity** $C_{\mathrm{FB}}(P)$ (Eq. (8)):
$$C_{\mathrm{FB}}(P) = \sup_{(S_V, B)\text{ admissible},\ \mathcal{P}(S_V, B) \le P}
\mathcal{R}(S_V, B).$$ -/
def feedbackCapacity (S_Z : UnitAddCircle → ℝ) (P : ℝ) : ℝ :=
  sSup (achievableFeedbackRates S_Z P)

/-- Explicit formula for `feedbackCapacity`. -/
theorem feedbackCapacity_def (S_Z : UnitAddCircle → ℝ) (P : ℝ) :
    feedbackCapacity S_Z P = sSup (achievableFeedbackRates S_Z P) := (rfl)

/-- **Filter-Only Gaussian Feedback Capacity Supremum** $C_0(P)$ (Eq. (9)):
$$C_0(P) = \sup_{B\text{ real strictly causal},\ \int_{\mathbb{T}} |B|^2 S_Z d\mu \le P}
\int_{\mathbb{T}} \log |1 + B(e^{i\theta})| \frac{d\theta}{2\pi}.$$ -/
def filterOnlyCapacity (S_Z : UnitAddCircle → ℝ) (P : ℝ) : ℝ :=
  sSup (achievableFilterOnlyRates S_Z P)

/-- Explicit formula for `filterOnlyCapacity`. -/
theorem filterOnlyCapacity_def (S_Z : UnitAddCircle → ℝ) (P : ℝ) :
    filterOnlyCapacity S_Z P = sSup (achievableFilterOnlyRates S_Z P) := (rfl)

/-- **Polynomial Filter-Only Capacity Supremum** $C_{0,\mathrm{poly}}(P)$ (Theorem 2.1):
supremum of $\int_{\mathbb{T}} \log |1 + p(e^{i\theta})| \frac{d\theta}{2\pi}$ over all real
strictly causal polynomials $p \in \mathbb{R}[z]$ ($p(0) = 0$) satisfying
$\int_{\mathbb{T}} |p|^2 S_Z \, d\mu \le P$. -/
def polyFilterOnlyCapacity (S_Z : UnitAddCircle → ℝ) (P : ℝ) : ℝ :=
  sSup (achievablePolyFilterOnlyRates S_Z P)

/-- Explicit formula for `polyFilterOnlyCapacity`. -/
theorem polyFilterOnlyCapacity_def (S_Z : UnitAddCircle → ℝ) (P : ℝ) :
    polyFilterOnlyCapacity S_Z P = sSup (achievablePolyFilterOnlyRates S_Z P) := (rfl)

/-- For $P \ge 0$, the rate $0$ is achievable by the zero polynomial $p = 0$. -/
theorem zero_mem_achievablePolyFilterOnlyRates (S_Z : UnitAddCircle → ℝ) {P : ℝ} (hP : 0 ≤ P) :
    (0 : ℝ) ∈ achievablePolyFilterOnlyRates S_Z P := by
  refine ⟨0, Polynomial.eval_zero, ?_, ?_⟩
  · have h0 : realPolyToHardy 0 = 0 := by simp [realPolyToHardy]
    rw [h0, filterOnlyPower_zero]; exact hP
  · have h0 : realPolyToHardy 0 = 0 := by simp [realPolyToHardy]
    rw [h0, filterOnlyRate_zero]

/-- Every achievable polynomial filter-only rate is an achievable filter-only rate when
$S_Z \in L^1(\mathbb{T})$. -/
theorem achievablePolyFilterOnlyRates_subset_achievableFilterOnlyRates
    {S_Z : UnitAddCircle → ℝ} (hInt : Integrable S_Z μT) (P : ℝ) :
    achievablePolyFilterOnlyRates S_Z P ⊆ achievableFilterOnlyRates S_Z P := by
  rintro R ⟨p, hp0, hpow, rfl⟩
  exact ⟨realPolyToHardy p, isRealStrictlyCausalFilter_realPolyToHardy hInt hp0, hpow, rfl⟩

/-- Every achievable filter-only rate is an achievable feedback rate (by taking $S_V \equiv 0$)
when $S_Z > 0$ a.e. on $\mathbb{T}$ (Section 1.1, Eq. (10)). -/
theorem achievableFilterOnlyRates_subset_achievableFeedbackRates
    {S_Z : UnitAddCircle → ℝ} (hpos : ∀ᵐ t ∂μT, 0 < S_Z t) (P : ℝ) :
    achievableFilterOnlyRates S_Z P ⊆ achievableFeedbackRates S_Z P := by
  rintro R ⟨B, hB, hpow, rfl⟩
  refine ⟨0, B, isAdmissiblePair_zero_left hB, ?_, (rateFunctional_zero_left hpos B).symm⟩
  rwa [powerFunctional_zero_left]

/-- For $P \ge 0$, if `achievableFilterOnlyRates S_Z P` is bounded above and
$S_Z \in L^1(\mathbb{T})$, then $C_{0,\mathrm{poly}}(P) \le C_0(P)$. -/
theorem polyFilterOnlyCapacity_le_filterOnlyCapacity
    {S_Z : UnitAddCircle → ℝ} (hInt : Integrable S_Z μT) {P : ℝ} (hP : 0 ≤ P)
    (hBdd : BddAbove (achievableFilterOnlyRates S_Z P)) :
    polyFilterOnlyCapacity S_Z P ≤ filterOnlyCapacity S_Z P :=
  csSup_le_csSup hBdd ⟨0, zero_mem_achievablePolyFilterOnlyRates S_Z hP⟩
    (achievablePolyFilterOnlyRates_subset_achievableFilterOnlyRates hInt P)

/-- **Elementary Capacity Inequality (Eq. (10))**: for $P \ge 0$ and $S_Z > 0$ a.e., if
`achievableFeedbackRates S_Z P` is bounded above, then $C_0(P) \le C_{\mathrm{FB}}(P)$. -/
theorem filterOnlyCapacity_le_feedbackCapacity
    {S_Z : UnitAddCircle → ℝ} (hpos : ∀ᵐ t ∂μT, 0 < S_Z t) {P : ℝ} (hP : 0 ≤ P)
    (hBdd : BddAbove (achievableFeedbackRates S_Z P)) :
    filterOnlyCapacity S_Z P ≤ feedbackCapacity S_Z P :=
  csSup_le_csSup hBdd ⟨0, 0, isRealStrictlyCausalFilter_zero S_Z, by
    rw [filterOnlyPower_zero]; exact hP, filterOnlyRate_zero.symm⟩
    (achievableFilterOnlyRates_subset_achievableFeedbackRates hpos P)

/-! ### Section 1.2: Theorem 1.1 (Jensen's Formula on the Closed Unit Disk) -/

/-- **Theorem 1.1 (Jensen's Formula on the Unit Disk, Eq. (15))**:
Let $g : \mathbb{C} \to \mathbb{C}$ be analytic on a neighborhood of the closed unit disk
$\overline{\mathbb{D}}$ with $g(0) \ne 0$. Then
$$\log |g(0)| = \sum_{u \in \overline{\mathbb{D}}} m_g(u) \log |u| +
\int_{\mathbb{T}} \log |g(e^{i\theta})| \, d\mu(e^{i\theta}),$$
where $m_g = \mathtt{MeromorphicOn.divisor}\ g\ (\overline{\mathbb{D}})$ agrees with the zero
multiplicity $\mathtt{analyticOrderNatAt}\ g\ u$ on $\overline{\mathbb{D}}$ and any zeros of $g$
on the boundary circle $\mathbb{T}$ satisfy $\log |u| = \log 1 = 0$ (contributing zero to the
sum). -/
theorem jensen_formula_unitDisk {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall (0 : ℂ) 1)) (hg0 : g 0 ≠ 0) :
    Real.log ‖g 0‖ =
      (∑ᶠ u : ℂ,
          (MeromorphicOn.divisor g (Metric.closedBall (0 : ℂ) 1) u : ℝ) * Real.log ‖u‖) +
        ∫ t : UnitAddCircle, Real.log ‖g (AddCircle.toCircle t : ℂ)‖ ∂μT := by
  have hInt : (∫ t : UnitAddCircle, Real.log ‖g (AddCircle.toCircle t : ℂ)‖ ∂μT) =
      Real.circleAverage (fun z ↦ Real.log ‖g z‖) (0 : ℂ) 1 := by
    have h := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
      (fun z : ℂ ↦ Real.log ‖g z‖) 0 1
    simpa only [Complex.ofReal_one, one_mul, add_zero] using h
  have hg' : AnalyticOnNhd ℂ g (Metric.closedBall (0 : ℂ) |(1 : ℝ)|) := by
    simpa only [abs_one] using hg
  have hJensen := hg'.circleAverage_log_norm hg0
  rw [abs_one] at hJensen
  rw [hInt, hJensen]
  have hsum : (∑ᶠ u : ℂ, (MeromorphicOn.divisor g (Metric.closedBall (0 : ℂ) 1) u : ℝ) *
        Real.log (1 * ‖(0 : ℂ) - u‖⁻¹)) =
      -(∑ᶠ u : ℂ,
        (MeromorphicOn.divisor g (Metric.closedBall (0 : ℂ) 1) u : ℝ) * Real.log ‖u‖) := by
    rw [← finsum_neg_distrib]
    refine finsum_congr fun u ↦ ?_
    rw [one_mul, zero_sub, norm_neg, Real.log_inv]
    ring
  rw [hsum]; ring

/-- Any boundary point $u \in \partial\mathbb{D}$ ($|u| = 1$) contributes zero to the Jensen
divisor sum in Theorem 1.1 (Eq. (15)). -/
theorem jensen_term_eq_zero_of_mem_sphere (g : ℂ → ℂ) {u : ℂ}
    (hu : u ∈ Metric.sphere (0 : ℂ) 1) :
    (MeromorphicOn.divisor g (Metric.closedBall (0 : ℂ) 1) u : ℝ) * Real.log ‖u‖ = 0 := by
  rw [mem_sphere_zero_iff_norm.mp hu, Real.log_one, mul_zero]

/-- **Jensen's Lower Bound on the Unit Disk**: if $g$ is analytic on a neighborhood of
$\overline{\mathbb{D}}$ with $g(0) \ne 0$, then for any finite set $S \subset \mathbb{D}$,
$$\int_{\mathbb{T}} \log |g(e^{i\theta})| \, d\mu(e^{i\theta}) \ge
\log |g(0)| + \sum_{u \in S} (\mathtt{analyticOrderNatAt}\ g\ u) \log \frac{1}{|u|}.$$ -/
theorem jensen_lower_bound_unitDisk {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall (0 : ℂ) 1)) (hg0 : g 0 ≠ 0)
    (S : Finset ℂ) (hS : ∀ u ∈ S, u ∈ Metric.ball (0 : ℂ) 1) :
    Real.log ‖g 0‖ + ∑ u ∈ S, (analyticOrderNatAt g u : ℝ) * Real.log (1 / ‖u‖) ≤
      ∫ t : UnitAddCircle, Real.log ‖g (AddCircle.toCircle t : ℂ)‖ ∂μT := by
  classical
  have hj := jensen_formula_unitDisk hg hg0
  let F : ℂ → ℝ := fun u ↦
    (MeromorphicOn.divisor g (Metric.closedBall (0 : ℂ) 1) u : ℝ) * Real.log (1 / ‖u‖)
  have hF_fin : F.support.Finite :=
    ((MeromorphicOn.divisor g (Metric.closedBall (0 : ℂ) 1)).finiteSupport
      (isCompact_closedBall 0 1)).subset fun u hu ↦ by
      simp only [F, Function.mem_support, ne_eq] at hu ⊢
      exact fun h0 ↦ hu (by rw [h0, Int.cast_zero, zero_mul])
  have hsum_neg : (∑ᶠ u : ℂ,
      (MeromorphicOn.divisor g (Metric.closedBall (0 : ℂ) 1) u : ℝ) * Real.log ‖u‖) =
      -∑ᶠ u : ℂ, F u := by
    rw [← finsum_neg_distrib]
    refine finsum_congr fun u ↦ ?_
    dsimp only [F]
    rw [one_div, Real.log_inv]; ring
  have hS_eq : ∑ u ∈ S, (analyticOrderNatAt g u : ℝ) * Real.log (1 / ‖u‖) =
      ∑ᶠ u : ℂ, (if u ∈ S then F u else 0) := by
    rw [finsum_eq_sum_of_support_subset _ (s := S) fun u hu ↦ by
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hu
      exact hu.1]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [ite_eq_left_iff.mpr fun h ↦ (h hu).elim]
    dsimp only [F]
    have hu_cb : u ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall (hS u hu)
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hg hu_cb]
    have hord : ((((analyticOrderAt g u).map (Nat.cast : ℕ → ℤ)).untop₀ : ℤ) : ℝ) =
        analyticOrderNatAt g u := by
      unfold analyticOrderNatAt
      induction analyticOrderAt g u using ENat.recTopCoe <;> simp
    rw [hord]
  have hle : (∑ᶠ u : ℂ, if u ∈ S then F u else 0) ≤ ∑ᶠ u : ℂ, F u := by
    refine finsum_le_finsum (S.finite_toSet.subset fun u hu ↦ by
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hu
      exact hu.1) hF_fin fun u ↦ ?_
    split_ifs with huS
    · exact le_rfl
    · dsimp only [F]
      by_cases hu_cb : u ∈ Metric.closedBall (0 : ℂ) 1
      · refine mul_nonneg (mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hg u) ?_
        rcases eq_or_ne u 0 with rfl | hu0
        · simp
        · refine Real.log_nonneg ?_
          rw [one_le_div (norm_pos_iff.mpr hu0)]
          exact mem_closedBall_zero_iff.mp hu_cb
      · simp [hu_cb]
  linarith

end Papers.arxiv_2609_15977

end
