module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Z. Ali, Yu. L. Sachkov, "The Lorentzian
   Problem on the Group $SU(2)$", arXiv:2607.11592, https://arxiv.org/abs/2607.11592. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Papers.arxiv_2607_11592.Controllability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Lorentzian Problem on $SU(2)$: Controllability, Periodic Curves, and No Longest Curve

Complete controllability of the left-invariant Lorentzian control system on $\mathrm{SU}(2)$
(`TauCeti.SU2`), existence of periodic future-timelike trajectories through every state, and the
absence of globally optimal (longest) Lorentzian curves between any pair of states:
1. Future-causal and future-timelike left-invariant control sets `su2CausalControlSet` and
   `su2TimelikeControlSet`, full Lie-algebra generation (`lieSpan_su2TimelikeControlSet_eq_top`,
   `lieSpan_su2CausalControlSet_eq_top`), and complete controllability
   (`completelyControllable_su2Timelike`, `completelyControllable_su2Causal`).
2. Explicit $4\pi$-periodic future-timelike coset trajectory `periodicTimelikeCurve` and
   **Proposition 1** (`exists_periodic_timelike_trajectory`).
3. Globally $C^1$ smoothed multi-step trajectory synthesis on $\mathrm{SU}(2)$, unboundedness of
   Lorentzian arc lengths (`exists_smoothControlledCurveOn_length_gt`,
   `exists_controlledCurveOn_length_gt`, `exists_lipFutureCausalCurveOn_length_gt`), and
   **Corollary 1** (`no_longest_smooth_controlled_curve`, `no_longest_controlled_curve`,
   `no_longest_lipFutureCausal_curve`).

## Main declarations

* `Papers.«arxiv-2607.11592».su2CausalControlSet`,
  `Papers.«arxiv-2607.11592».su2TimelikeControlSet`,
  `Papers.«arxiv-2607.11592».completelyControllable_su2Timelike`,
  `Papers.«arxiv-2607.11592».completelyControllable_su2Causal`
* `Papers.«arxiv-2607.11592».periodicTimelikeCurve`,
  `Papers.«arxiv-2607.11592».exists_periodic_timelike_trajectory`
* `Papers.«arxiv-2607.11592».no_longest_smooth_controlled_curve`,
  `Papers.«arxiv-2607.11592».no_longest_controlled_curve`,
  `Papers.«arxiv-2607.11592».no_longest_lipFutureCausal_curve`

## Source correspondence

* `main.tex` (`arXiv:2607.11592v1`):
  - Section 2 (`main.tex:133–139`): `su2CausalControlSet`, `su2TimelikeControlSet`,
    `lieSpan_su2TimelikeControlSet_eq_top`, `lieSpan_su2CausalControlSet_eq_top`,
    `completelyControllable_su2Timelike`, `completelyControllable_su2Causal`.
  - Section 3, Proposition 1 (`main.tex:143–196`):
    `periodicTimelikeCurve`, `coe_periodicTimelikeCurve`, `periodic_periodicTimelikeCurve`,
    `isFutureTimelikeCurve_periodicTimelikeCurve`,
    `isSmoothControlledCurveOn_periodicTimelikeCurve`, `su2LorentzianLength_periodicTimelikeCurve`,
    `exists_periodic_timelike_trajectory`.
  - Section 3, Corollary 1 (`main.tex:198–210`): `exists_smoothControlledCurveOn_pos_length`,
    `exists_smoothControlledCurveOn_length_gt`, `exists_controlledCurveOn_length_gt`,
    `exists_lipFutureCausalCurveOn_length_gt`, `no_longest_smooth_controlled_curve`,
    `no_longest_controlled_curve`, `no_longest_lipFutureCausal_curve`.

## Formalization notes

Note that in the proof of Corollary 1 (`main.tex:203, 207`), the prose writes $2\pi$ for the
period of $\gamma_0(t) = q_0 \exp(t X_1)$ where $X_1$ corresponds to $-\frac{i}{2}\sigma_1$ (whose
minimal period on $\mathrm{SU}(2)$ is $4\pi$, while its projection to $\mathrm{SO}(3)$ has period
$2\pi$); in both conventions the loop length is strictly positive, so $l(\omega_k) \to +\infty$ and
Corollary 1 holds verbatim.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Manifold Matrix NNReal

noncomputable section

namespace Papers.arxiv_2607_11592

open TauCeti TauCeti.Lie TauCeti.Manifold
open scoped Papers.arxiv_2607_11592

/-! ### 1. Complete Controllability of Lorentzian `SU(2)` -/

/-- Set of left-invariant derivations on `SU2` driven by admissible future-causal control vectors
$u_1 \ge \sqrt{u_2^2 + u_3^2}$. -/
def su2CausalControlSet : Set (LeftInvariantDerivation 𝓘(ℝ, Fin 3 → ℝ) SU2) :=
  {X | ∃ u : Fin 3 → ℝ, IsAdmissibleControlVec u ∧ X = pauliDeriv u}

/-- Definitional unfolding of `su2CausalControlSet`. -/
theorem su2CausalControlSet_def :
    su2CausalControlSet = {X | ∃ u : Fin 3 → ℝ, IsAdmissibleControlVec u ∧ X = pauliDeriv u} := by
  rw [su2CausalControlSet]

/-- Membership characterization for `su2CausalControlSet`. -/
@[simp] theorem mem_su2CausalControlSet_iff {X : LeftInvariantDerivation 𝓘(ℝ, Fin 3 → ℝ) SU2} :
    X ∈ su2CausalControlSet ↔ ∃ u : Fin 3 → ℝ, IsAdmissibleControlVec u ∧ X = pauliDeriv u := by
  rw [su2CausalControlSet]; rfl

/-- Set of left-invariant derivations on `SU2` driven by strictly future-timelike control vectors
$u_1 > 0 \land u_2^2 + u_3^2 < u_1^2$. -/
def su2TimelikeControlSet : Set (LeftInvariantDerivation 𝓘(ℝ, Fin 3 → ℝ) SU2) :=
  {X | ∃ u : Fin 3 → ℝ, 0 < u 0 ∧ u 1 ^ 2 + u 2 ^ 2 < u 0 ^ 2 ∧ X = pauliDeriv u}

/-- Definitional unfolding of `su2TimelikeControlSet`. -/
theorem su2TimelikeControlSet_def :
    su2TimelikeControlSet =
      {X | ∃ u : Fin 3 → ℝ, 0 < u 0 ∧ u 1 ^ 2 + u 2 ^ 2 < u 0 ^ 2 ∧ X = pauliDeriv u} := by
  rw [su2TimelikeControlSet]

/-- Membership characterization for `su2TimelikeControlSet`. -/
@[simp] theorem mem_su2TimelikeControlSet_iff {X : LeftInvariantDerivation 𝓘(ℝ, Fin 3 → ℝ) SU2} :
    X ∈ su2TimelikeControlSet ↔
      ∃ u : Fin 3 → ℝ, 0 < u 0 ∧ u 1 ^ 2 + u 2 ^ 2 < u 0 ^ 2 ∧ X = pauliDeriv u := by
  rw [su2TimelikeControlSet]; rfl

/-- Every strictly future-timelike control derivation belongs to `su2CausalControlSet`. -/
theorem su2TimelikeControlSet_subset_su2CausalControlSet :
    su2TimelikeControlSet ⊆ su2CausalControlSet := by
  intro X hX
  obtain ⟨u, hu0, husq, rfl⟩ := mem_su2TimelikeControlSet_iff.mp hX
  exact mem_su2CausalControlSet_iff.mpr
    ⟨u, (isAdmissibleControlVec_iff_nonneg_and_sq u).mpr ⟨hu0.le, husq.le⟩, rfl⟩

/-- Explicit Lie bracket of two null admissible Pauli derivations generating $X_3$. -/
theorem lie_pauliDeriv_lightlike :
    ⁅pauliDeriv ![1, 1, 0], pauliDeriv ![1, -1, 0]⁆ = (-2 : ℝ) • pauliDeriv ![0, 0, 1] := by
  rw [pauliDeriv_lie, ← pauliDeriv.map_smul]; congr 1; ext i
  fin_cases i <;> simp [cross_apply]; norm_num

/-- The Lie subalgebra generated by `su2TimelikeControlSet` is the full Lie algebra of `SU2`. -/
theorem lieSpan_su2TimelikeControlSet_eq_top :
    LieSubalgebra.lieSpan ℝ (LeftInvariantDerivation 𝓘(ℝ, Fin 3 → ℝ) SU2)
      su2TimelikeControlSet = ⊤ := by
  let L := LieSubalgebra.lieSpan ℝ (LeftInvariantDerivation 𝓘(ℝ, Fin 3 → ℝ) SU2)
    su2TimelikeControlSet
  have h0 : pauliDeriv ![1, 0, 0] ∈ L := LieSubalgebra.subset_lieSpan
    (mem_su2TimelikeControlSet_iff.mpr ⟨![1, 0, 0], by norm_num, by norm_num, rfl⟩)
  have h1 : pauliDeriv ![2, 1, 0] ∈ L := LieSubalgebra.subset_lieSpan
    (mem_su2TimelikeControlSet_iff.mpr ⟨![2, 1, 0], by norm_num, by norm_num, rfl⟩)
  have h2 : pauliDeriv ![2, 0, 1] ∈ L := LieSubalgebra.subset_lieSpan
    (mem_su2TimelikeControlSet_iff.mpr ⟨![2, 0, 1], by norm_num, by norm_num, rfl⟩)
  rw [eq_top_iff]; intro X _; set x : Fin 3 → ℝ := pauliDeriv.symm X
  have hx : x = (x 0 - 2 * x 1 - 2 * x 2) • (![1, 0, 0] : Fin 3 → ℝ) +
      x 1 • (![2, 1, 0] : Fin 3 → ℝ) + x 2 • (![2, 0, 1] : Fin 3 → ℝ) := by
    ext i; fin_cases i <;> simp; ring
  have hX : X = (x 0 - 2 * x 1 - 2 * x 2) • pauliDeriv ![1, 0, 0] +
      x 1 • pauliDeriv ![2, 1, 0] + x 2 • pauliDeriv ![2, 0, 1] := by
    calc X = pauliDeriv x := (pauliDeriv.apply_symm_apply X).symm
      _ = _ := by conv_lhs => rw [hx]; rw [map_add, map_add, map_smul, map_smul, map_smul]
  rw [hX]; exact L.add_mem (L.add_mem (L.smul_mem _ h0) (L.smul_mem _ h1)) (L.smul_mem _ h2)

/-- The Lie subalgebra generated by `su2CausalControlSet` is the full Lie algebra of `SU2`. -/
theorem lieSpan_su2CausalControlSet_eq_top :
    LieSubalgebra.lieSpan ℝ (LeftInvariantDerivation 𝓘(ℝ, Fin 3 → ℝ) SU2)
      su2CausalControlSet = ⊤ :=
  eq_top_iff.mpr (lieSpan_su2TimelikeControlSet_eq_top ▸
    LieSubalgebra.lieSpan_mono su2TimelikeControlSet_subset_su2CausalControlSet)

/-- **Complete controllability of strictly timelike controls on `SU(2)`**: every state `q₁ : SU2`
is reachable from every initial state `q₀ : SU2` along `su2TimelikeControlSet`. -/
theorem completelyControllable_su2Timelike :
    IsCompletelyControllable 𝓘(ℝ, Fin 3 → ℝ) su2TimelikeControlSet := by
  let _ : CompactSpace SU2 := compactSpace_su2
  have h := completeControllability_iff_lieSpan_eq_top (I := 𝓘(ℝ, Fin 3 → ℝ)) (G := SU2)
    su2TimelikeControlSet
  dsimp only at h
  exact h.mpr lieSpan_su2TimelikeControlSet_eq_top

/-- **Complete controllability of causal controls on `SU(2)`**: every state `q₁ : SU2` is reachable
from every initial state `q₀ : SU2` along `su2CausalControlSet`. -/
theorem completelyControllable_su2Causal :
    IsCompletelyControllable 𝓘(ℝ, Fin 3 → ℝ) su2CausalControlSet := by
  let _ : CompactSpace SU2 := compactSpace_su2
  have h := completeControllability_iff_lieSpan_eq_top (I := 𝓘(ℝ, Fin 3 → ℝ)) (G := SU2)
    su2CausalControlSet
  dsimp only at h
  exact h.mpr lieSpan_su2CausalControlSet_eq_top

/-! ### 2. Proposition 1: Periodic Future-Timelike Trajectories on `SU(2)` -/

private lemma pauliFrameDeriv_zero_eq : pauliFrameDeriv 0 = pauliDeriv ![1, 0, 0] := by
  set x : Fin 3 → ℝ := pauliDeriv.symm (pauliFrameDeriv 0)
  have hx_eq : pauliFrameDeriv 0 = pauliDeriv x := (pauliDeriv.apply_symm_apply _).symm
  have hmd := ((contMDiff_mul_lieExp_pauli 1 x).mdifferentiable (by simp)).mdifferentiableAt
    (x := 0)
  have hent := (curveVelocity_eq_pauliVectorField_iff_hasDerivAt_entries hmd).mp
    (curveVelocity_mul_lieExp_pauli 1 x 0)
  have hcoe (s : ℝ) :
      (((1 : SU2) * lieExp (s • pauliDeriv x) : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.of ![![(Real.cos (s / 2) : ℂ), -Complex.I * Real.sin (s / 2)],
          ![-Complex.I * Real.sin (s / 2), (Real.cos (s / 2) : ℂ)]] := by
    rw [one_mul, ← hx_eq, coe_lieExp_smul_pauliFrameDeriv_zero]
  have hd00 : HasDerivAt (fun s : ℝ ↦
      (((1 : SU2) * lieExp (s • pauliDeriv x) : SU2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0) 0 0 := by
    have hfun : (fun s : ℝ ↦ (((1 : SU2) * lieExp (s • pauliDeriv x) : SU2) :
        Matrix (Fin 2) (Fin 2) ℂ) 0 0) = fun s ↦ (Real.cos (s / 2) : ℂ) := by
      funext s; rw [hcoe s]; rfl
    rw [hfun]
    refine (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
      ((Real.hasDerivAt_cos ((0 : ℝ) / 2)).comp 0 ((hasDerivAt_id 0).div_const 2))).congr_deriv ?_
    simp
  have hd01 : HasDerivAt (fun s : ℝ ↦
      (((1 : SU2) * lieExp (s • pauliDeriv x) : SU2) : Matrix (Fin 2) (Fin 2) ℂ) 0 1)
      (-Complex.I / 2) 0 := by
    have hfun : (fun s : ℝ ↦ (((1 : SU2) * lieExp (s • pauliDeriv x) : SU2) :
        Matrix (Fin 2) (Fin 2) ℂ) 0 1) = fun s ↦ -Complex.I * (Real.sin (s / 2) : ℂ) := by
      funext s; rw [hcoe s]; rfl
    rw [hfun]
    refine ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
      ((Real.hasDerivAt_sin ((0 : ℝ) / 2)).comp 0
        ((hasDerivAt_id 0).div_const 2))).const_mul (-Complex.I)).congr_deriv ?_
    simp; ring
  have hu00 := (hent 0 0).unique hd00
  have hu01 := (hent 0 1).unique hd01
  simp only [zero_smul, lieExp_zero, mul_one, OneMemClass.coe_one, Matrix.one_mul,
    Matrix.smul_apply, pauli_apply, smul_eq_mul] at hu00 hu01
  have hx2 : x 2 = 0 := by
    have h := congrArg Complex.im hu00
    simp [Complex.mul_im, Complex.div_ofNat] at h; linarith
  have hx0 : x 0 = 1 := by
    have h := congrArg Complex.im hu01
    simp [Complex.mul_im, Complex.div_ofNat] at h; linarith
  have hx1 : x 1 = 0 := by
    have h := congrArg Complex.re hu01
    simp [Complex.mul_re, Complex.div_ofNat] at h; linarith
  rw [hx_eq]; congr 1; ext i; fin_cases i <;> simp [hx0, hx1, hx2]

/-- Explicit periodic future-timelike trajectory $t \mapsto q_0 \exp(t X_1)$ through `q₀ : SU2`. -/
def periodicTimelikeCurve (q₀ : SU2) (t : ℝ) : SU2 :=
  q₀ * lieExp (t • pauliDeriv ![1, 0, 0])

/-- Definitional unfolding of `periodicTimelikeCurve`. -/
theorem periodicTimelikeCurve_def (q₀ : SU2) (t : ℝ) :
    periodicTimelikeCurve q₀ t = q₀ * lieExp (t • pauliDeriv ![1, 0, 0]) := by
  rw [periodicTimelikeCurve]

/-- Initial condition `periodicTimelikeCurve q₀ 0 = q₀`. -/
@[simp] theorem periodicTimelikeCurve_zero (q₀ : SU2) :
    periodicTimelikeCurve q₀ 0 = q₀ := by simp [periodicTimelikeCurve]

/-- Explicit $2 \times 2$ complex matrix formula for `periodicTimelikeCurve q₀ t`. -/
theorem coe_periodicTimelikeCurve (q₀ : SU2) (t : ℝ) :
    ((periodicTimelikeCurve q₀ t : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      q₀.1 * Matrix.of ![![(Real.cos (t / 2) : ℂ), -Complex.I * Real.sin (t / 2)],
        ![-Complex.I * Real.sin (t / 2), (Real.cos (t / 2) : ℂ)]] := by
  change q₀.1 * ((lieExp (t • pauliDeriv ![1, 0, 0]) : SU2) : Matrix (Fin 2) (Fin 2) ℂ) = _
  rw [← pauliFrameDeriv_zero_eq, coe_lieExp_smul_pauliFrameDeriv_zero]

/-- Smoothness (`C^∞`) of `periodicTimelikeCurve q₀`. -/
theorem contMDiff_periodicTimelikeCurve (q₀ : SU2) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞ (periodicTimelikeCurve q₀) :=
  contMDiff_mul_lieExp_pauli q₀ ![1, 0, 0]

/-- Velocity of `periodicTimelikeCurve q₀` equals `pauliVectorField ![1, 0, 0]` at every `t`. -/
theorem curveVelocity_periodicTimelikeCurve (q₀ : SU2) (t : ℝ) :
    curveVelocity 𝓘(ℝ, Fin 3 → ℝ) (periodicTimelikeCurve q₀) t =
      pauliVectorField ![1, 0, 0] (periodicTimelikeCurve q₀ t) :=
  curveVelocity_mul_lieExp_pauli q₀ ![1, 0, 0] t

/-- `periodicTimelikeCurve q₀` is $4\pi$-periodic on `SU2`. -/
theorem periodic_periodicTimelikeCurve (q₀ : SU2) :
    Function.Periodic (periodicTimelikeCurve q₀) (4 * Real.pi) := by
  intro t; apply Subtype.ext
  rw [coe_periodicTimelikeCurve, coe_periodicTimelikeCurve,
    show (t + 4 * Real.pi) / 2 = t / 2 + 2 * Real.pi by ring,
    Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- At $t = 4\pi$, `periodicTimelikeCurve q₀` returns to `q₀`. -/
@[simp] theorem periodicTimelikeCurve_four_pi (q₀ : SU2) :
    periodicTimelikeCurve q₀ (4 * Real.pi) = q₀ := by
  simpa using periodic_periodicTimelikeCurve q₀ 0

/-- At $t = 4\pi$, $\exp(4\pi X_1) = 1$ in `SU2`. -/
theorem lieExp_four_pi_pauliDeriv_e0 :
    lieExp ((4 * Real.pi) • pauliDeriv ![1, 0, 0]) = (1 : SU2) := by
  simpa [periodicTimelikeCurve] using periodicTimelikeCurve_four_pi 1

/-- `periodicTimelikeCurve q₀` is a globally smooth future-timelike curve on `SU2`. -/
theorem isFutureTimelikeCurve_periodicTimelikeCurve (q₀ : SU2) :
    IsFutureTimelikeCurve su2TimeOrientation (periodicTimelikeCurve q₀) := by
  rw [isFutureTimelikeCurve_iff]
  refine ⟨contMDiff_periodicTimelikeCurve q₀, fun t ↦ ?_⟩
  rw [curveVelocity_periodicTimelikeCurve, isFutureTimelikeVector_pauliVectorField_iff]
  norm_num

/-- `periodicTimelikeCurve q₀` on $[0, 4\pi]$ is a smooth controlled trajectory under constant
control `u ≡ ![1, 0, 0]`. -/
theorem isSmoothControlledCurveOn_periodicTimelikeCurve (q₀ : SU2) :
    IsSmoothControlledCurveOn (periodicTimelikeCurve q₀) (fun _ ↦ ![1, 0, 0]) 0 (4 * Real.pi) := by
  rw [isSmoothControlledCurveOn_def]
  have hpos : (0 : ℝ) < 4 * Real.pi := by positivity
  refine ⟨hpos.le, ((contMDiff_periodicTimelikeCurve q₀).of_le (by simp)).contMDiffOn,
    fun t ht ↦ ⟨?_, ?_⟩⟩
  · have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) (periodicTimelikeCurve q₀) t :=
      ((contMDiff_periodicTimelikeCurve q₀).mdifferentiable (by simp)).mdifferentiableAt
    rw [curveVelocityWithin_subset (subset_univ _) (uniqueDiffOn_Icc hpos t ht)
      hmd.mdifferentiableWithinAt, curveVelocityWithin_univ]
    exact curveVelocity_periodicTimelikeCurve q₀ t
  · rw [isAdmissibleControlVec_iff_nonneg_and_sq]; norm_num

/-- One full period $[0, 4\pi]$ of `periodicTimelikeCurve q₀` has Lorentzian arc length $4\pi$. -/
theorem su2LorentzianLength_periodicTimelikeCurve (q₀ : SU2) :
    su2LorentzianLength (periodicTimelikeCurve q₀) 0 (4 * Real.pi) = 4 * Real.pi := by
  have heq : periodicTimelikeCurve q₀ = fun t ↦ q₀ * lieExp (t • pauliDeriv ![1, 0, 0]) := rfl
  rw [heq, su2LorentzianLength_exp_pauliDeriv]; simp

/-- For every `q₀ : SU2`, there exists a globally smooth periodic future-timelike trajectory
passing through `q₀` with positive period and positive Lorentzian arc length. -/
theorem exists_periodic_timelike_trajectory (q₀ : SU2) :
    ∃ (γ : ℝ → SU2) (T : ℝ),
      0 < T ∧ γ 0 = q₀ ∧ Function.Periodic γ T ∧
        IsFutureTimelikeCurve su2TimeOrientation γ ∧ 0 < su2LorentzianLength γ 0 T :=
  ⟨periodicTimelikeCurve q₀, 4 * Real.pi, by positivity, periodicTimelikeCurve_zero q₀,
    periodic_periodicTimelikeCurve q₀, isFutureTimelikeCurve_periodicTimelikeCurve q₀,
    by rw [su2LorentzianLength_periodicTimelikeCurve]; positivity⟩

/-! ### 3. Globally $C^1$ Multi-Step Trajectory Synthesis -/

private def clampedStep (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if s ≤ 1 then (1 - Real.cos (Real.pi * s)) / 2 else 1

private def clampedStepDeriv (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if s ≤ 1 then (Real.pi / 2) * Real.sin (Real.pi * s) else 0

private lemma clampedStep_of_nonpos {s : ℝ} (hs : s ≤ 0) : clampedStep s = 0 := by
  simp [clampedStep, hs]

private lemma clampedStep_of_one_le {s : ℝ} (hs : 1 ≤ s) : clampedStep s = 1 := by
  rcases eq_or_lt_of_le hs with rfl | hlt
  · have hnot : ¬ (1 : ℝ) ≤ 0 := by norm_num
    simp [clampedStep, hnot, Real.cos_pi]
  · have hnot0 : ¬ s ≤ 0 := by linarith
    have hnot1 : ¬ s ≤ 1 := not_le.mpr hlt
    simp [clampedStep, hnot0, hnot1]

private lemma clampedStepDeriv_of_nonpos {s : ℝ} (hs : s ≤ 0) : clampedStepDeriv s = 0 := by
  simp [clampedStepDeriv, hs]

private lemma clampedStepDeriv_of_one_le {s : ℝ} (hs : 1 ≤ s) : clampedStepDeriv s = 0 := by
  rcases eq_or_lt_of_le hs with rfl | hlt
  · simp [clampedStepDeriv, Real.sin_pi]
  · have hnot0 : ¬ s ≤ 0 := by linarith
    have hnot1 : ¬ s ≤ 1 := not_le.mpr hlt
    simp [clampedStepDeriv, hnot0, hnot1]

private lemma clampedStepDeriv_nonneg (s : ℝ) : 0 ≤ clampedStepDeriv s := by
  unfold clampedStepDeriv
  split_ifs with h0 h1
  · exact le_rfl
  · have hs0 : 0 < s := not_le.mp h0
    have hsin : 0 ≤ Real.sin (Real.pi * s) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
    positivity
  · exact le_rfl

private lemma clampedStepDeriv_pos_of_mem_Ioo {s : ℝ} (hs : s ∈ Ioo 0 1) :
    0 < clampedStepDeriv s := by
  have hnot0 : ¬ s ≤ 0 := not_le.mpr hs.1
  have hle1 : s ≤ 1 := hs.2.le
  simp only [clampedStepDeriv, hnot0, ↓reduceIte, hle1]
  have hsin : 0 < Real.sin (Real.pi * s) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs.1) (by nlinarith [Real.pi_pos, hs.2])
  positivity

private lemma hasDerivAt_clampedStep (s : ℝ) :
    HasDerivAt clampedStep (clampedStepDeriv s) s := by
  let g : ℝ → ℝ := fun r ↦ (1 - Real.cos (Real.pi * r)) / 2
  have hg (r : ℝ) : HasDerivAt g ((Real.pi / 2) * Real.sin (Real.pi * r)) r := by
    have hmul : HasDerivAt (fun x : ℝ ↦ Real.pi * x) Real.pi r := by
      simpa using (hasDerivAt_id r).const_mul Real.pi
    refine (((hasDerivAt_const r (1 : ℝ)).sub
      ((Real.hasDerivAt_cos (Real.pi * r)).comp r hmul)).div_const 2).congr_deriv ?_
    ring
  have hg_eq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : clampedStep r = g r := by
    rcases eq_or_lt_of_le hr0 with rfl | hpos
    · simp [clampedStep, g]
    · simp [clampedStep, not_le.mpr hpos, hr1, g]
  rcases lt_trichotomy s 0 with hs0 | rfl | hs_pos
  · rw [clampedStepDeriv_of_nonpos hs0.le]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hs0) fun r hr ↦ clampedStep_of_nonpos hr.le)
  · rw [clampedStepDeriv_of_nonpos le_rfl]
    have hL : HasDerivWithinAt clampedStep 0 (Iic 0) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
        (fun r hr ↦ clampedStep_of_nonpos hr) (clampedStep_of_nonpos le_rfl)
    have hR0 : HasDerivWithinAt g 0 (Ici 0) 0 := by
      simpa [Real.sin_zero] using (hg 0).hasDerivWithinAt
    have hR : HasDerivWithinAt clampedStep 0 (Ici 0) 0 :=
      hR0.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Icc_mem_nhdsGE zero_lt_one) fun r hr ↦ hg_eq hr.1 hr.2)
        (hg_eq le_rfl zero_le_one)
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    exact hL.union hR
  · rcases lt_trichotomy s 1 with hs1 | rfl | hs_gt1
    · have hmem : Ioo 0 1 ∈ 𝓝 s := Ioo_mem_nhds hs_pos hs1
      have hd : clampedStepDeriv s = (Real.pi / 2) * Real.sin (Real.pi * s) := by
        simp [clampedStepDeriv, not_le.mpr hs_pos, hs1.le]
      rw [hd]
      exact (hg s).congr_of_eventuallyEq
        (Filter.eventually_of_mem hmem fun r hr ↦ hg_eq hr.1.le hr.2.le)
    · rw [clampedStepDeriv_of_one_le le_rfl]
      have hL0 : HasDerivWithinAt g 0 (Iic 1) 1 := by
        simpa [Real.sin_pi] using (hg 1).hasDerivWithinAt
      have hL : HasDerivWithinAt clampedStep 0 (Iic 1) 1 :=
        hL0.congr_of_eventuallyEq
          (Filter.eventually_of_mem (Icc_mem_nhdsLE zero_lt_one) fun r hr ↦ hg_eq hr.1 hr.2)
          (hg_eq zero_le_one le_rfl)
      have hR : HasDerivWithinAt clampedStep 0 (Ici 1) 1 :=
        (hasDerivAt_const (1 : ℝ) (1 : ℝ)).hasDerivWithinAt.congr
          (fun r hr ↦ clampedStep_of_one_le hr) (clampedStep_of_one_le le_rfl)
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (1 : ℝ))]
      exact hL.union hR
    · rw [clampedStepDeriv_of_one_le hs_gt1.le]
      exact (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hs_gt1) fun r hr ↦ clampedStep_of_one_le hr.le)

private lemma continuous_clampedStepDeriv : Continuous clampedStepDeriv := by
  have hmid : Continuous fun s : ℝ ↦
      if s ≤ 1 then (Real.pi / 2) * Real.sin (Real.pi * s) else 0 :=
    Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const fun s hs ↦ by
      subst hs; simp [Real.sin_pi]
  exact Continuous.if_le continuous_const hmid continuous_id continuous_const fun s hs ↦ by
    subst hs; simp

private lemma contDiff_clampedStep : ContDiff ℝ 1 clampedStep := by
  have hder : deriv clampedStep = clampedStepDeriv :=
    funext fun s ↦ (hasDerivAt_clampedStep s).deriv
  exact contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hasDerivAt_clampedStep s).differentiableAt,
    hder.symm ▸ continuous_clampedStepDeriv⟩

private lemma integral_clampedStepDeriv : ∫ s in (0 : ℝ)..1, clampedStepDeriv s = 1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_clampedStep s)
    (continuous_clampedStepDeriv.intervalIntegrable 0 1),
    clampedStep_of_one_le le_rfl, clampedStep_of_nonpos le_rfl, sub_zero]

private def stepFactor (τ : ℝ) (v : Fin 3 → ℝ) (s : ℝ) : SU2 :=
  lieExp ((τ * clampedStep s) • pauliDeriv v)

private lemma contMDiff_stepFactor (τ : ℝ) (v : Fin 3 → ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) 1 (stepFactor τ v) := by
  have hexp : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) 1 (fun t : ℝ ↦ lieExp (t • pauliDeriv v)) :=
    ((contMDiff_mul_lieExp_pauli 1 v).of_le (by simp)).congr fun t ↦ by simp
  have hscal : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun s : ℝ ↦ τ * clampedStep s) :=
    (contDiff_const.mul contDiff_clampedStep).contMDiff
  exact hexp.comp hscal

private lemma curveVelocity_mul_stepFactor (q₀ : SU2) (τ : ℝ) (v : Fin 3 → ℝ) (s : ℝ) :
    curveVelocity 𝓘(ℝ, Fin 3 → ℝ) (fun r ↦ q₀ * stepFactor τ v r) s =
      pauliVectorField ((τ * clampedStepDeriv s) • v) (q₀ * stepFactor τ v s) := by
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) (fun r ↦ q₀ * stepFactor τ v r) s :=
    (((contMDiff_const (c := q₀)).mul (contMDiff_stepFactor τ v)).mdifferentiable
      one_ne_zero).mdifferentiableAt
  rw [curveVelocity_eq_pauliVectorField_iff_hasDerivAt_entries hmd]
  intro i j
  let F : ℝ → ℂ := fun t ↦ ((q₀ * lieExp (t • pauliDeriv v) : SU2) : Matrix (Fin 2) (Fin 2) ℂ) i j
  have hmd0 := ((contMDiff_mul_lieExp_pauli q₀ v).mdifferentiable (by simp)).mdifferentiableAt
    (x := τ * clampedStep s)
  have h1 : HasDerivAt F
      ((((q₀ * lieExp ((τ * clampedStep s) • pauliDeriv v) : SU2) : Matrix (Fin 2) (Fin 2) ℂ) *
        ((-Complex.I / 2) • pauli v)) i j) (τ * clampedStep s) :=
    (curveVelocity_eq_pauliVectorField_iff_hasDerivAt_entries hmd0).mp
      (curveVelocity_mul_lieExp_pauli q₀ v (τ * clampedStep s)) i j
  have h2 : HasDerivAt (fun r : ℝ ↦ τ * clampedStep r) (τ * clampedStepDeriv s) s := by
    simpa using (hasDerivAt_clampedStep s).const_mul τ
  refine (h1.scomp s h2).congr_deriv ?_
  change (τ * clampedStepDeriv s) •
      ((((q₀ * stepFactor τ v s : SU2) : Matrix (Fin 2) (Fin 2) ℂ) *
        ((-Complex.I / 2) • pauli v)) i j) =
    ((((q₀ * stepFactor τ v s : SU2) : Matrix (Fin 2) (Fin 2) ℂ) *
      ((-Complex.I / 2) • pauli ((τ * clampedStepDeriv s) • v))) i j)
  rw [pauli.map_smul, smul_comm (-Complex.I / 2), Matrix.mul_smul]; simp [Complex.real_smul]

private def smoothStepsCurve (q₀ : SU2) : List (ℝ≥0 × (Fin 3 → ℝ)) → ℝ → SU2
  | [] => fun _ ↦ q₀
  | (τ, v) :: rest => fun s ↦
      smoothStepsCurve (q₀ * stepFactor (τ : ℝ) v s) rest (s - 1)

private def smoothStepsControl : List (ℝ≥0 × (Fin 3 → ℝ)) → ℝ → Fin 3 → ℝ
  | [] => fun _ ↦ 0
  | (τ, v) :: rest => fun s ↦
      if s ≤ 1 then ((τ : ℝ) * clampedStepDeriv s) • v else smoothStepsControl rest (s - 1)

private lemma smoothStepsCurve_mul_left (g q₀ : SU2) (steps : List (ℝ≥0 × (Fin 3 → ℝ))) (s : ℝ) :
    smoothStepsCurve (g * q₀) steps s = g * smoothStepsCurve q₀ steps s := by
  induction steps generalizing q₀ s with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨τ, v⟩; dsimp only [smoothStepsCurve]; rw [mul_assoc, ih]

private lemma smoothStepsCurve_of_nonpos (q₀ : SU2) (steps : List (ℝ≥0 × (Fin 3 → ℝ)))
    {s : ℝ} (hs : s ≤ 0) : smoothStepsCurve q₀ steps s = q₀ := by
  induction steps generalizing q₀ s with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨τ, v⟩; dsimp only [smoothStepsCurve]
    rw [ih _ (by linarith), stepFactor, clampedStep_of_nonpos hs, mul_zero, zero_smul,
      lieExp_zero, mul_one]

private lemma smoothStepsCurve_end (q₀ : SU2) (steps : List (ℝ≥0 × (Fin 3 → ℝ))) :
    smoothStepsCurve q₀ steps (steps.length : ℝ) =
      q₀ * (steps.map fun p ↦ lieExp ((p.1 : ℝ) • pauliDeriv p.2)).prod := by
  induction steps generalizing q₀ with
  | nil => simp [smoothStepsCurve]
  | cons p rest ih =>
    rcases p with ⟨τ, v⟩
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, smoothStepsCurve,
      add_sub_cancel_right, List.map_cons, List.prod_cons]
    rw [ih, stepFactor, clampedStep_of_one_le (by linarith : (1 : ℝ) ≤ (rest.length : ℝ) + 1),
      mul_one, mul_assoc]

private lemma smoothStepsControl_of_nonpos (steps : List (ℝ≥0 × (Fin 3 → ℝ)))
    {s : ℝ} (hs : s ≤ 0) : smoothStepsControl steps s = 0 := by
  cases steps with
  | nil => rfl
  | cons p rest =>
    rcases p with ⟨τ, v⟩
    simp [smoothStepsControl, hs.trans zero_le_one, clampedStepDeriv_of_nonpos hs]

private lemma continuous_smoothStepsControl (steps : List (ℝ≥0 × (Fin 3 → ℝ))) :
    Continuous (smoothStepsControl steps) := by
  induction steps with
  | nil => exact continuous_const
  | cons p rest ih =>
    rcases p with ⟨τ, v⟩
    have hL : Continuous fun s : ℝ ↦ ((τ : ℝ) * clampedStepDeriv s) • v :=
      (continuous_const.mul continuous_clampedStepDeriv).smul continuous_const
    have hR : Continuous fun s : ℝ ↦ smoothStepsControl rest (s - 1) :=
      ih.comp (continuous_id.sub continuous_const)
    exact Continuous.if_le hL hR continuous_id continuous_const fun s hs ↦ by
      subst hs
      simp [clampedStepDeriv_of_one_le le_rfl, smoothStepsControl_of_nonpos rest le_rfl]

private lemma contMDiff_smoothStepsCurve (q₀ : SU2) (steps : List (ℝ≥0 × (Fin 3 → ℝ))) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) 1 (smoothStepsCurve q₀ steps) := by
  induction steps generalizing q₀ with
  | nil => exact contMDiff_const
  | cons p rest ih =>
    rcases p with ⟨τ, v⟩
    have heq : smoothStepsCurve q₀ ((τ, v) :: rest) =
        fun s ↦ (q₀ * stepFactor (τ : ℝ) v s) * smoothStepsCurve 1 rest (s - 1) := by
      funext s; dsimp only [smoothStepsCurve]; rw [← smoothStepsCurve_mul_left, mul_one]
    rw [heq]
    exact (contMDiff_const.mul (contMDiff_stepFactor (τ : ℝ) v)).mul
      ((ih 1).comp (contMDiff_id.sub contMDiff_const))

private lemma curveVelocity_eq_of_eventuallyEq {γ δ : ℝ → SU2} {u : Fin 3 → ℝ} {s : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) γ s)
    (hδ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) δ s)
    (hev : γ =ᶠ[𝓝 s] δ)
    (hvel : curveVelocity 𝓘(ℝ, Fin 3 → ℝ) δ s = pauliVectorField u (δ s)) :
    curveVelocity 𝓘(ℝ, Fin 3 → ℝ) γ s = pauliVectorField u (γ s) := by
  rw [curveVelocity_eq_pauliVectorField_iff_hasDerivAt_entries hγ]
  intro i j
  have hd := (curveVelocity_eq_pauliVectorField_iff_hasDerivAt_entries hδ).mp hvel i j
  exact (hd.congr_of_eventuallyEq (hev.mono fun r hr ↦ by rw [hr])).congr_deriv
    (by rw [hev.eq_of_nhds])

private lemma curveVelocity_smoothStepsCurve (q₀ : SU2) (steps : List (ℝ≥0 × (Fin 3 → ℝ)))
    (s : ℝ) :
    curveVelocity 𝓘(ℝ, Fin 3 → ℝ) (smoothStepsCurve q₀ steps) s =
      pauliVectorField (smoothStepsControl steps s) (smoothStepsCurve q₀ steps s) := by
  induction steps generalizing q₀ s with
  | nil => simp [smoothStepsCurve, smoothStepsControl]
  | cons p rest ih =>
    rcases p with ⟨τ, v⟩
    let γ := smoothStepsCurve q₀ ((τ, v) :: rest)
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) γ s :=
      ((contMDiff_smoothStepsCurve q₀ ((τ, v) :: rest)).mdifferentiable
        one_ne_zero).mdifferentiableAt
    have hγ_le1 {r : ℝ} (hr : r ≤ 1) : γ r = q₀ * stepFactor (τ : ℝ) v r := by
      dsimp only [γ, smoothStepsCurve]; exact smoothStepsCurve_of_nonpos _ rest (by linarith)
    rcases lt_trichotomy s 1 with hs1 | rfl | hs_gt1
    · have hev : γ =ᶠ[𝓝 s] fun r ↦ q₀ * stepFactor (τ : ℝ) v r :=
        Filter.eventually_of_mem (Iio_mem_nhds hs1) fun r hr ↦ hγ_le1 hr.le
      have hmd1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ)
          (fun r ↦ q₀ * stepFactor (τ : ℝ) v r) s :=
        (((contMDiff_const (c := q₀)).mul (contMDiff_stepFactor (τ : ℝ) v)).mdifferentiable
          one_ne_zero).mdifferentiableAt
      have hv := curveVelocity_eq_of_eventuallyEq hmd hmd1 hev
        (curveVelocity_mul_stepFactor q₀ (τ : ℝ) v s)
      simpa [γ, smoothStepsControl, hs1.le] using hv
    · have hctrl1 : smoothStepsControl ((τ, v) :: rest) 1 = 0 := by
        simp [smoothStepsControl, clampedStepDeriv_of_one_le le_rfl]
      change curveVelocity 𝓘(ℝ, Fin 3 → ℝ) γ 1 =
        pauliVectorField (smoothStepsControl ((τ, v) :: rest) 1) (γ 1)
      rw [hctrl1, curveVelocity_eq_pauliVectorField_iff_hasDerivAt_entries hmd]
      intro i j
      have hz : (((γ 1).1 * ((-Complex.I / 2) • pauli 0)) i j) = 0 := by
        rw [map_zero, smul_zero, Matrix.mul_zero]; rfl
      rw [hz]
      have hf_diff : DifferentiableAt ℝ (fun r ↦ (γ r).1 i j) 1 :=
        (((contMDiff_su2_entry i j).mdifferentiable (by simp)).mdifferentiableAt.comp 1
          hmd).differentiableAt
      have hf1 : HasDerivAt (fun r ↦ ((q₀ * stepFactor (τ : ℝ) v r : SU2) :
          Matrix (Fin 2) (Fin 2) ℂ) i j) 0 1 := by
        have hv1 := (curveVelocity_eq_pauliVectorField_iff_hasDerivAt_entries
          ((((contMDiff_const (c := q₀)).mul (contMDiff_stepFactor (τ : ℝ) v)).mdifferentiable
            one_ne_zero).mdifferentiableAt (x := 1))).mp
          (curveVelocity_mul_stepFactor q₀ (τ : ℝ) v 1) i j
        refine hv1.congr_deriv ?_
        rw [clampedStepDeriv_of_one_le le_rfl, mul_zero, zero_smul, map_zero, smul_zero,
          Matrix.mul_zero]; rfl
      have hw1 : HasDerivWithinAt (fun r ↦ (γ r).1 i j) 0 (Iic 1) 1 :=
        hf1.hasDerivWithinAt.congr (fun r hr ↦ by rw [hγ_le1 hr]) (by rw [hγ_le1 le_rfl])
      have huniq : deriv (fun r ↦ (γ r).1 i j) 1 = 0 := by
        have hud := uniqueDiffOn_Iic (1 : ℝ) 1 le_rfl
        rw [← (hf_diff.hasDerivAt.hasDerivWithinAt (s := Iic 1)).derivWithin hud,
          hw1.derivWithin hud]
      exact huniq ▸ hf_diff.hasDerivAt
    · let q₁ : SU2 := q₀ * lieExp ((τ : ℝ) • pauliDeriv v)
      have hγ_ge1 {r : ℝ} (hr : 1 ≤ r) : γ r = smoothStepsCurve q₁ rest (r - 1) := by
        dsimp only [γ, smoothStepsCurve, q₁, stepFactor]; rw [clampedStep_of_one_le hr, mul_one]
      have hev : γ =ᶠ[𝓝 s] fun r ↦ smoothStepsCurve q₁ rest (r - 1) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hs_gt1) fun r hr ↦ hγ_ge1 hr.le
      have hmd_rest : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ)
          (smoothStepsCurve q₁ rest) (s - 1) :=
        ((contMDiff_smoothStepsCurve q₁ rest).mdifferentiable one_ne_zero).mdifferentiableAt
      have hmd_shift : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ)
          (fun r ↦ smoothStepsCurve q₁ rest (r - 1)) s :=
        hmd_rest.comp s (((contDiff_id.sub contDiff_const).contMDiff.mdifferentiable
          one_ne_zero).mdifferentiableAt)
      have hvel_shift : curveVelocity 𝓘(ℝ, Fin 3 → ℝ)
          (fun r ↦ smoothStepsCurve q₁ rest (r - 1)) s =
          pauliVectorField (smoothStepsControl rest (s - 1))
            (smoothStepsCurve q₁ rest (s - 1)) := by
        rw [curveVelocity_eq_pauliVectorField_iff_hasDerivAt_entries hmd_shift]
        intro i j
        let G : ℝ → ℂ := fun t ↦ (smoothStepsCurve q₁ rest t).1 i j
        have hent : HasDerivAt G
            (((smoothStepsCurve q₁ rest (s - 1)).1 *
              ((-Complex.I / 2) • pauli (smoothStepsControl rest (s - 1)))) i j) (s - 1) :=
          (curveVelocity_eq_pauliVectorField_iff_hasDerivAt_entries hmd_rest).mp
            (ih q₁ (s - 1)) i j
        have hsub : HasDerivAt (fun r : ℝ ↦ r - 1) 1 s := (hasDerivAt_id' s).sub_const 1
        exact (hent.scomp s hsub).congr_deriv (one_smul ℝ _)
      have hv := curveVelocity_eq_of_eventuallyEq hmd hmd_shift hev hvel_shift
      simpa [γ, smoothStepsControl, not_le.mpr hs_gt1] using hv

private lemma isAdmissibleControlVec_smoothStepsControl {steps : List (ℝ≥0 × (Fin 3 → ℝ))}
    (hadm : ∀ p ∈ steps, IsAdmissibleControlVec p.2) (s : ℝ) :
    IsAdmissibleControlVec (smoothStepsControl steps s) := by
  induction steps generalizing s with
  | nil => rw [smoothStepsControl, isAdmissibleControlVec_iff_nonneg_and_sq]; norm_num
  | cons p rest ih =>
    rcases p with ⟨τ, v⟩
    simp only [smoothStepsControl]
    split_ifs with hs1
    · obtain ⟨hv0, hvsq⟩ := (isAdmissibleControlVec_iff_nonneg_and_sq v).mp
        (hadm (τ, v) List.mem_cons_self)
      have hc : 0 ≤ (τ : ℝ) * clampedStepDeriv s := mul_nonneg τ.2 (clampedStepDeriv_nonneg s)
      rw [isAdmissibleControlVec_iff_nonneg_and_sq]
      refine ⟨by simpa using mul_nonneg hc hv0, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul]
      nlinarith [sq_nonneg ((τ : ℝ) * clampedStepDeriv s)]
    · exact ih (fun q hq ↦ hadm q (List.mem_cons_of_mem _ hq)) (s - 1)

private lemma isSmoothControlledCurveOn_smoothStepsCurve (q₀ : SU2)
    {steps : List (ℝ≥0 × (Fin 3 → ℝ))} (hne : steps ≠ [])
    (hadm : ∀ p ∈ steps, IsAdmissibleControlVec p.2) :
    IsSmoothControlledCurveOn (smoothStepsCurve q₀ steps) (smoothStepsControl steps)
      0 (steps.length : ℝ) := by
  have hpos : (0 : ℝ) < (steps.length : ℝ) := Nat.cast_pos.mpr (List.length_pos_iff.mpr hne)
  rw [isSmoothControlledCurveOn_def]
  refine ⟨hpos.le, (contMDiff_smoothStepsCurve q₀ steps).contMDiffOn, fun t ht ↦ ⟨?_,
    isAdmissibleControlVec_smoothStepsControl hadm t⟩⟩
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) (smoothStepsCurve q₀ steps) t :=
    ((contMDiff_smoothStepsCurve q₀ steps).mdifferentiable one_ne_zero).mdifferentiableAt
  rw [curveVelocityWithin_subset (subset_univ _) (uniqueDiffOn_Icc hpos t ht)
    hmd.mdifferentiableWithinAt, curveVelocityWithin_univ]
  exact curveVelocity_smoothStepsCurve q₀ steps t

private def stepLength (p : ℝ≥0 × (Fin 3 → ℝ)) : ℝ :=
  (p.1 : ℝ) * √(p.2 0 ^ 2 - p.2 1 ^ 2 - p.2 2 ^ 2)

private def totalStepLength (steps : List (ℝ≥0 × (Fin 3 → ℝ))) : ℝ :=
  (steps.map stepLength).sum

private lemma totalStepLength_nonneg (steps : List (ℝ≥0 × (Fin 3 → ℝ))) :
    0 ≤ totalStepLength steps := by
  induction steps with
  | nil => simp [totalStepLength]
  | cons p rest ih =>
    simp only [totalStepLength, List.map_cons, List.sum_cons] at ih ⊢
    exact add_nonneg (mul_nonneg p.1.2 (Real.sqrt_nonneg _)) ih

private lemma controlLorentzianLength_smoothStepsControl (steps : List (ℝ≥0 × (Fin 3 → ℝ))) :
    controlLorentzianLength (smoothStepsControl steps) 0 (steps.length : ℝ) =
      totalStepLength steps := by
  let speed : List (ℝ≥0 × (Fin 3 → ℝ)) → ℝ → ℝ := fun l s ↦
    √((smoothStepsControl l s 0) ^ 2 - (smoothStepsControl l s 1) ^ 2 -
      (smoothStepsControl l s 2) ^ 2)
  have hcont (l : List (ℝ≥0 × (Fin 3 → ℝ))) : Continuous (speed l) := by
    have hc := continuous_smoothStepsControl l
    have hc0 : Continuous fun s ↦ smoothStepsControl l s 0 := (continuous_apply 0).comp hc
    have hc1 : Continuous fun s ↦ smoothStepsControl l s 1 := (continuous_apply 1).comp hc
    have hc2 : Continuous fun s ↦ smoothStepsControl l s 2 := (continuous_apply 2).comp hc
    dsimp only [speed]; fun_prop
  rw [controlLorentzianLength_def]
  change ∫ t in (0 : ℝ)..(steps.length : ℝ), speed steps t = totalStepLength steps
  induction steps with
  | nil => simp [totalStepLength]
  | cons p rest ih =>
    rcases p with ⟨τ, v⟩
    have hlen : (((τ, v) :: rest).length : ℝ) = (rest.length : ℝ) + 1 := by simp
    rw [hlen, ← intervalIntegral.integral_add_adjacent_intervals
      ((hcont ((τ, v) :: rest)).intervalIntegrable 0 1)
      ((hcont ((τ, v) :: rest)).intervalIntegrable 1 ((rest.length : ℝ) + 1))]
    have hI1 : ∫ t in (0 : ℝ)..1, speed ((τ, v) :: rest) t = stepLength (τ, v) := by
      have hcongr : EqOn (speed ((τ, v) :: rest))
          (fun t ↦ (τ : ℝ) * √(v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2) * clampedStepDeriv t)
          (Set.uIcc 0 1) := by
        intro t ht
        rw [Set.uIcc_of_le zero_le_one] at ht
        have hc : 0 ≤ (τ : ℝ) * clampedStepDeriv t := mul_nonneg τ.2 (clampedStepDeriv_nonneg t)
        dsimp only [speed, smoothStepsControl]
        simp only [ht.2, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
        rw [show ((τ : ℝ) * clampedStepDeriv t * v 0) ^ 2 -
              ((τ : ℝ) * clampedStepDeriv t * v 1) ^ 2 -
              ((τ : ℝ) * clampedStepDeriv t * v 2) ^ 2 =
            ((τ : ℝ) * clampedStepDeriv t) ^ 2 * (v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]; ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
        integral_clampedStepDeriv, mul_one]; rfl
    have hI2 : ∫ t in (1 : ℝ)..((rest.length : ℝ) + 1), speed ((τ, v) :: rest) t =
        totalStepLength rest := by
      have hae : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.uIoc 1 ((rest.length : ℝ) + 1))),
          speed ((τ, v) :: rest) t = speed rest (t - 1) := by
        have hle : (1 : ℝ) ≤ (rest.length : ℝ) + 1 := by
          linarith [Nat.cast_nonneg (α := ℝ) rest.length]
        rw [Set.uIoc_of_le hle]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        dsimp only [speed, smoothStepsControl]
        simp only [not_le.mpr ht.1, ↓reduceIte]
      rw [intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hae),
        intervalIntegral.integral_comp_sub_right (speed rest) 1, sub_self,
        add_sub_cancel_right, ih]
    simp only [totalStepLength, List.map_cons, List.sum_cons, hI1, hI2]

private lemma smoothStepsControl_ne_zero_of_not_nat {steps : List (ℝ≥0 × (Fin 3 → ℝ))}
    (hnz : ∀ p ∈ steps, (p.1 : ℝ) ≠ 0 ∧ p.2 ≠ 0) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) (steps.length : ℝ)) (hnat : ∀ m : ℕ, s ≠ (m : ℝ)) :
    smoothStepsControl steps s ≠ 0 := by
  induction steps generalizing s with
  | nil => simp at hs
  | cons p rest ih =>
    rcases p with ⟨τ, v⟩
    obtain ⟨hτ0, hv0⟩ := hnz (τ, v) List.mem_cons_self
    have hs_ne1 : s ≠ 1 := by simpa using hnat 1
    rcases lt_trichotomy s 1 with hs1 | rfl | hs_gt1
    · simp only [smoothStepsControl, hs1.le, ↓reduceIte]
      have hτ_pos : 0 < (τ : ℝ) := lt_of_le_of_ne τ.2 hτ0.symm
      have hpos : 0 < (τ : ℝ) * clampedStepDeriv s :=
        mul_pos hτ_pos (clampedStepDeriv_pos_of_mem_Ioo ⟨hs.1, hs1⟩)
      exact smul_ne_zero hpos.ne' hv0
    · exact (hs_ne1 rfl).elim
    · simp only [smoothStepsControl, not_le.mpr hs_gt1, ↓reduceIte]
      have hs' : s - 1 ∈ Ioo (0 : ℝ) (rest.length : ℝ) := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hs
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      refine ih (fun q hq ↦ hnz q (List.mem_cons_of_mem _ hq)) hs' fun m hm ↦ ?_
      apply hnat (m + 1)
      push_cast; linarith

private lemma isLipFutureCausalCurveOn_smoothStepsCurve (q₀ : SU2)
    {steps : List (ℝ≥0 × (Fin 3 → ℝ))} (hne : steps ≠ [])
    (hadm : ∀ p ∈ steps, IsAdmissibleControlVec p.2)
    (hnz : ∀ p ∈ steps, (p.1 : ℝ) ≠ 0 ∧ p.2 ≠ 0) :
    IsLipFutureCausalCurveOn su2TimeOrientation (smoothStepsCurve q₀ steps)
      0 (steps.length : ℝ) := by
  set N : ℕ := steps.length
  have hpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (List.length_pos_iff.mpr hne)
  have hsc := isSmoothControlledCurveOn_smoothStepsCurve q₀ hne hadm
  have hcc := (isControlledCurveOn_def _ _ _ _).mp hsc.isControlledCurveOn
  rw [isLipFutureCausalCurveOn_iff]
  refine ⟨hpos, hcc.2.1, ?_⟩
  let bad : Set ℝ := ((Finset.range (N + 1)).image (fun m : ℕ ↦ (m : ℝ)) : Finset ℝ)
  have hbad_null : MeasureTheory.volume bad = 0 := (Finset.finite_toSet _).measure_zero _
  have hae_not_bad : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Icc (0 : ℝ) (N : ℝ))), t ∉ bad :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr hbad_null)
  filter_upwards [ae_restrict_mem measurableSet_Icc, hae_not_bad] with t ht hnot_bad
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℝ) (smoothStepsCurve q₀ steps) t :=
    ((contMDiff_smoothStepsCurve q₀ steps).mdifferentiable one_ne_zero).mdifferentiableAt
  refine ⟨hmd, ?_⟩
  have ht_pos : 0 < t := lt_of_le_of_ne ht.1 fun h0 ↦ hnot_bad (by
    subst h0; exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨0, by simp, by simp⟩))
  have ht_lt : t < (N : ℝ) := lt_of_le_of_ne ht.2 fun hN ↦ hnot_bad (by
    subst hN; exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨N, by simp, rfl⟩))
  have hnat (m : ℕ) : t ≠ (m : ℝ) := fun hm ↦ hnot_bad (by
    subst hm
    have hm_le : m < N + 1 := by
      have : (m : ℝ) < (N : ℝ) := ht_lt
      exact Nat.lt_succ_of_le (Nat.cast_le.mp this.le)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm_le, rfl⟩))
  have hu_ne : smoothStepsControl steps t ≠ 0 :=
    smoothStepsControl_ne_zero_of_not_nat hnz ⟨ht_pos, ht_lt⟩ hnat
  rw [curveVelocity_smoothStepsCurve,
    ← isAdmissibleControlVec_iff_isFutureCausal _ hu_ne]
  exact isAdmissibleControlVec_smoothStepsControl hadm t

/-! ### 4. Unbounded Lorentzian Arc Lengths and Corollary 1 (No Longest Curve) -/

private noncomputable def dropZeroSteps :
    List (ℝ≥0 × (Fin 3 → ℝ)) → List (ℝ≥0 × (Fin 3 → ℝ))
  | [] => []
  | p :: rest => by
      classical
      exact if (p.1 : ℝ) = 0 then dropZeroSteps rest else p :: dropZeroSteps rest

private lemma prod_dropZeroSteps (raw : List (ℝ≥0 × (Fin 3 → ℝ))) :
    ((dropZeroSteps raw).map fun p ↦ lieExp ((p.1 : ℝ) • pauliDeriv p.2)).prod =
      (raw.map fun p ↦ lieExp ((p.1 : ℝ) • pauliDeriv p.2)).prod := by
  induction raw with
  | nil => rfl
  | cons p rest ih =>
    classical
    simp only [dropZeroSteps]
    split_ifs with h0
    · simp [h0, ih]
    · simp [ih]

private lemma mem_dropZeroSteps {raw : List (ℝ≥0 × (Fin 3 → ℝ))} {p : ℝ≥0 × (Fin 3 → ℝ)}
    (hp : p ∈ dropZeroSteps raw) : p ∈ raw ∧ (p.1 : ℝ) ≠ 0 := by
  induction raw with
  | nil => simp [dropZeroSteps] at hp
  | cons q rest ih =>
    classical
    simp only [dropZeroSteps] at hp
    split_ifs at hp with h0
    · obtain ⟨hm, hne⟩ := ih hp
      exact ⟨List.mem_cons_of_mem _ hm, hne⟩
    · rcases List.mem_cons.mp hp with rfl | hrest
      · exact ⟨List.mem_cons_self, h0⟩
      · obtain ⟨hm, hne⟩ := ih hrest
        exact ⟨List.mem_cons_of_mem _ hm, hne⟩

private def fourPiNNReal : ℝ≥0 := ⟨4 * Real.pi, by positivity⟩
@[simp] private lemma coe_fourPiNNReal : (fourPiNNReal : ℝ) = 4 * Real.pi := rfl
private def loopStep : ℝ≥0 × (Fin 3 → ℝ) := (fourPiNNReal, ![1, 0, 0])

private lemma prod_replicate_loopStep (k : ℕ) :
    ((List.replicate k loopStep).map fun p ↦ lieExp ((p.1 : ℝ) • pauliDeriv p.2)).prod =
      (1 : SU2) := by
  induction k with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.map_cons, List.prod_cons]
    have hhead : lieExp ((loopStep.1 : ℝ) • pauliDeriv loopStep.2) = 1 := by
      dsimp only [loopStep]; rw [coe_fourPiNNReal, lieExp_four_pi_pauliDeriv_e0]
    rw [hhead, one_mul, ih]

private lemma totalStepLength_replicate_loopStep_append (k : ℕ)
    (tail : List (ℝ≥0 × (Fin 3 → ℝ))) :
    totalStepLength (List.replicate k loopStep ++ tail) =
      (k : ℝ) * (4 * Real.pi) + totalStepLength tail := by
  induction k with
  | zero => simp [totalStepLength]
  | succ n ih =>
    have hloop : stepLength loopStep = 4 * Real.pi := by simp [stepLength, loopStep]
    simp only [List.replicate_succ, List.cons_append, totalStepLength, List.map_cons,
      List.sum_cons, hloop] at ih ⊢
    rw [ih]; push_cast; ring

private theorem exists_smooth_trajectory_bundle (q₀ q₁ : SU2) (M : ℝ) :
    ∃ (T : ℝ) (q : ℝ → SU2) (u : ℝ → Fin 3 → ℝ),
      0 < T ∧ IsSmoothControlledCurveOn q u 0 T ∧
        IsLipFutureCausalCurveOn su2TimeOrientation q 0 T ∧
        q 0 = q₀ ∧ q T = q₁ ∧ M < su2LorentzianLength q 0 T := by
  obtain ⟨l, hl⟩ := (reachableIn_def _ _ _ _).mp
    ((isCompletelyControllable_def _ _).mp completelyControllable_su2Timelike q₀ q₁)
  let raw : List (ℝ≥0 × (Fin 3 → ℝ)) := l.map fun p ↦ (p.1, pauliDeriv.symm p.2.1)
  have hraw_prod : (raw.map fun p ↦ lieExp ((p.1 : ℝ) • pauliDeriv p.2)).prod =
      (l.map fun p ↦ lieExp (I := 𝓘(ℝ, Fin 3 → ℝ))
        ((p.1 : ℝ) • (p.2 : LeftInvariantDerivation 𝓘(ℝ, Fin 3 → ℝ) SU2))).prod := by
    simp [raw, List.map_map, Function.comp_def]
  have hraw_mem {p : ℝ≥0 × (Fin 3 → ℝ)} (hp : p ∈ raw) :
      IsAdmissibleControlVec p.2 ∧ p.2 ≠ 0 := by
    obtain ⟨⟨τ, ⟨X, hX⟩⟩, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨w, hw0, hwsq, rfl⟩ := mem_su2TimelikeControlSet_iff.mp hX
    simp only [LinearEquiv.symm_apply_apply]
    refine ⟨(isAdmissibleControlVec_iff_nonneg_and_sq w).mpr ⟨hw0.le, hwsq.le⟩, fun hz ↦ ?_⟩
    linarith [show w 0 = 0 from congrFun hz 0]
  let tail := dropZeroSteps raw
  let k : ℕ := Nat.ceil (max 0 (M / (4 * Real.pi))) + 1
  let steps : List (ℝ≥0 × (Fin 3 → ℝ)) := List.replicate k loopStep ++ tail
  have hne : steps ≠ [] := by simp [steps, k]
  have hadm : ∀ p ∈ steps, IsAdmissibleControlVec p.2 := fun p hp ↦ by
    rcases List.mem_append.mp hp with hrep | htail
    · rw [(List.mem_replicate.mp hrep).2, loopStep, isAdmissibleControlVec_iff_nonneg_and_sq]
      norm_num
    · exact (hraw_mem (mem_dropZeroSteps htail).1).1
  have hnz : ∀ p ∈ steps, (p.1 : ℝ) ≠ 0 ∧ p.2 ≠ 0 := fun p hp ↦ by
    rcases List.mem_append.mp hp with hrep | htail
    · rw [(List.mem_replicate.mp hrep).2]
      refine ⟨by simp [loopStep, Real.pi_ne_zero], fun hz ↦ ?_⟩
      have : (![1, 0, 0] : Fin 3 → ℝ) 0 = 0 := congrFun hz 0
      norm_num at this
    · obtain ⟨hmem_raw, hτ_ne⟩ := mem_dropZeroSteps htail
      exact ⟨hτ_ne, (hraw_mem hmem_raw).2⟩
  set T : ℝ := (steps.length : ℝ)
  have hT_pos : 0 < T := Nat.cast_pos.mpr (List.length_pos_iff.mpr hne)
  have hsc := isSmoothControlledCurveOn_smoothStepsCurve q₀ hne hadm
  have hlip := isLipFutureCausalCurveOn_smoothStepsCurve q₀ hne hadm hnz
  have hq0 : smoothStepsCurve q₀ steps 0 = q₀ := smoothStepsCurve_of_nonpos q₀ steps le_rfl
  have hqT : smoothStepsCurve q₀ steps T = q₁ := by
    rw [smoothStepsCurve_end, List.map_append, List.prod_append, prod_replicate_loopStep,
      one_mul, prod_dropZeroSteps, hraw_prod, ← hl]
  have hlen : M < su2LorentzianLength (smoothStepsCurve q₀ steps) 0 T := by
    rw [su2LorentzianLength_eq_controlLorentzianLength hsc.isControlledCurveOn,
      controlLorentzianLength_smoothStepsControl, totalStepLength_replicate_loopStep_append]
    have h4pi : (0 : ℝ) < 4 * Real.pi := by positivity
    have hdiv : M / (4 * Real.pi) < (k : ℝ) := by
      have hceil : M / (4 * Real.pi) ≤ (Nat.ceil (max 0 (M / (4 * Real.pi))) : ℝ) :=
        (le_max_right 0 _).trans (Nat.le_ceil _)
      dsimp only [k]; push_cast; linarith
    have hk_mul : M < (k : ℝ) * (4 * Real.pi) := (div_lt_iff₀ h4pi).mp hdiv
    linarith [totalStepLength_nonneg tail]
  exact ⟨T, smoothStepsCurve q₀ steps, smoothStepsControl steps, hT_pos, hsc, hlip, hq0, hqT, hlen⟩

/-- Unboundedness of Lorentzian arc lengths of smooth ($C^1$) controlled trajectories joining any
two states `q₀, q₁ : SU2`. -/
theorem exists_smoothControlledCurveOn_length_gt (q₀ q₁ : SU2) (M : ℝ) :
    ∃ (T : ℝ) (q : ℝ → SU2) (u : ℝ → Fin 3 → ℝ),
      0 < T ∧ IsSmoothControlledCurveOn q u 0 T ∧ q 0 = q₀ ∧ q T = q₁ ∧
        M < su2LorentzianLength q 0 T := by
  obtain ⟨T, q, u, hT, hsc, -, hq0, hqT, hlen⟩ := exists_smooth_trajectory_bundle q₀ q₁ M
  exact ⟨T, q, u, hT, hsc, hq0, hqT, hlen⟩

/-- Every pair of states `q₀, q₁ : SU2` can be joined by a smooth controlled trajectory of positive
duration and strictly positive Lorentzian arc length. -/
theorem exists_smoothControlledCurveOn_pos_length (q₀ q₁ : SU2) :
    ∃ (T : ℝ) (q : ℝ → SU2) (u : ℝ → Fin 3 → ℝ),
      0 < T ∧ IsSmoothControlledCurveOn q u 0 T ∧ q 0 = q₀ ∧ q T = q₁ ∧
        0 < su2LorentzianLength q 0 T :=
  exists_smoothControlledCurveOn_length_gt q₀ q₁ 0

/-- Unboundedness of Lorentzian arc lengths of locally Lipschitz controlled trajectories joining
any two states `q₀, q₁ : SU2`. -/
theorem exists_controlledCurveOn_length_gt (q₀ q₁ : SU2) (M : ℝ) :
    ∃ (T : ℝ) (q : ℝ → SU2) (u : ℝ → Fin 3 → ℝ),
      0 < T ∧ IsControlledCurveOn q u 0 T ∧ q 0 = q₀ ∧ q T = q₁ ∧
        M < su2LorentzianLength q 0 T := by
  obtain ⟨T, q, u, hT, hsc, -, hq0, hqT, hlen⟩ := exists_smooth_trajectory_bundle q₀ q₁ M
  exact ⟨T, q, u, hT, hsc.isControlledCurveOn, hq0, hqT, hlen⟩

/-- Unboundedness of Lorentzian arc lengths of locally Lipschitz future-causal curves joining any
two states `q₀, q₁ : SU2`. -/
theorem exists_lipFutureCausalCurveOn_length_gt (q₀ q₁ : SU2) (M : ℝ) :
    ∃ (T : ℝ) (q : ℝ → SU2),
      0 < T ∧ IsLipFutureCausalCurveOn su2TimeOrientation q 0 T ∧ q 0 = q₀ ∧ q T = q₁ ∧
        M < su2LorentzianLength q 0 T := by
  obtain ⟨T, q, -, hT, -, hlip, hq0, hqT, hlen⟩ := exists_smooth_trajectory_bundle q₀ q₁ M
  exact ⟨T, q, hT, hlip, hq0, hqT, hlen⟩

/-- For any `q₀, q₁ : SU2`, there is no smooth ($C^1$) controlled trajectory maximizing
`su2LorentzianLength`. -/
theorem no_longest_smooth_controlled_curve (q₀ q₁ : SU2) :
    ¬ ∃ (T : ℝ) (q : ℝ → SU2) (u : ℝ → Fin 3 → ℝ),
      IsSmoothControlledCurveOn q u 0 T ∧ q 0 = q₀ ∧ q T = q₁ ∧
        ∀ (T' : ℝ) (q' : ℝ → SU2) (u' : ℝ → Fin 3 → ℝ),
          IsSmoothControlledCurveOn q' u' 0 T' → q' 0 = q₀ → q' T' = q₁ →
            su2LorentzianLength q' 0 T' ≤ su2LorentzianLength q 0 T := by
  rintro ⟨T, q, u, -, -, -, hmax⟩
  obtain ⟨T', q', u', -, hsc', hq0', hqT', hgt⟩ :=
    exists_smoothControlledCurveOn_length_gt q₀ q₁ (su2LorentzianLength q 0 T)
  exact not_lt_of_ge (hmax T' q' u' hsc' hq0' hqT') hgt

/-- For any `q₀, q₁ : SU2`, there is no locally Lipschitz controlled trajectory maximizing
`su2LorentzianLength`. -/
theorem no_longest_controlled_curve (q₀ q₁ : SU2) :
    ¬ ∃ (T : ℝ) (q : ℝ → SU2) (u : ℝ → Fin 3 → ℝ),
      IsControlledCurveOn q u 0 T ∧ q 0 = q₀ ∧ q T = q₁ ∧
        ∀ (T' : ℝ) (q' : ℝ → SU2) (u' : ℝ → Fin 3 → ℝ),
          IsControlledCurveOn q' u' 0 T' → q' 0 = q₀ → q' T' = q₁ →
            su2LorentzianLength q' 0 T' ≤ su2LorentzianLength q 0 T := by
  rintro ⟨T, q, u, -, -, -, hmax⟩
  obtain ⟨T', q', u', -, hcc', hq0', hqT', hgt⟩ :=
    exists_controlledCurveOn_length_gt q₀ q₁ (su2LorentzianLength q 0 T)
  exact not_lt_of_ge (hmax T' q' u' hcc' hq0' hqT') hgt

/-- For any `q₀, q₁ : SU2`, there is no locally Lipschitz future-causal curve maximizing
`su2LorentzianLength`. -/
theorem no_longest_lipFutureCausal_curve (q₀ q₁ : SU2) :
    ¬ ∃ (T : ℝ) (q : ℝ → SU2),
      IsLipFutureCausalCurveOn su2TimeOrientation q 0 T ∧ q 0 = q₀ ∧ q T = q₁ ∧
        ∀ (T' : ℝ) (q' : ℝ → SU2),
          IsLipFutureCausalCurveOn su2TimeOrientation q' 0 T' → q' 0 = q₀ → q' T' = q₁ →
            su2LorentzianLength q' 0 T' ≤ su2LorentzianLength q 0 T := by
  rintro ⟨T, q, -, -, -, hmax⟩
  obtain ⟨T', q', -, hlip', hq0', hqT', hgt⟩ :=
    exists_lipFutureCausalCurveOn_length_gt q₀ q₁ (su2LorentzianLength q 0 T)
  exact not_lt_of_ge (hmax T' q' hlip' hq0' hqT') hgt

end Papers.arxiv_2607_11592

end
