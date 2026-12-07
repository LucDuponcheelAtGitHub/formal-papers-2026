module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Bakr, Robin Wopalenski, "Exact
   Multimode Quantization of Superconducting Circuits via Boundary Admittance and Continued
   Fractions", arXiv:2601.04407 (v3), https://arxiv.org/abs/2601.04407. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Papers.arxiv_2601_04407.CauerExpansion
public import Papers.arxiv_2601_04407.PositiveReal

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Foster Interlacing, Residue Extraction, Purcell Interference, and Spin-Boson Scaling

Formalizes `arXiv:2601.04407v3`: Foster positive-realness and residue extraction (Sec. 5.1,
`\label{eq:foster_form}`–`\label{eq:foster_params}`), dimensionless Foster boundary conditions,
strict `(N + 1)`-mode interlacing, and the exact `N = 1` spectrum (Sec. 4.6,
`\label{eq:foster_general}`–`\label{eq:discriminant}`), effective modal capacitance (Sec. 5.5 &
6.3), multi-mode lossy admittance and
perturbative Purcell interference (Sec. 8.3–8.5, `\label{eq:Yin_multimode_lossy}`–
`\label{eq:Gamma_total}`), and spin-boson scaling (Sec. 10.2–10.3, `\label{eq:phase_noise}`–
`\label{eq:phi_from_residue}`).

## Formalization Notes

In `arXiv:2601.04407v3` (with concrete witnesses in `Papers.arxiv_2601_04407.Errata`):
1. `\label{eq:residue_result}`/`\label{eq:foster_params}` write residue `C_k * ω_k / 2` and
   `C_k = 2 |Res| / ω_k`; the exact residue is `C_k * ω_k^2 / 2` (`C_k = 2 * R / ω_k^2`).
2. `\label{eq:bc_intermediate}`/`\label{eq:bc_dimensionless}` write `+` instead of `-` before the
   modal sum after multiplying `\label{eq:foster_general}` by `i * ω * L_J`; the `-` sign matches
   `\label{eq:interlacing}` and `\label{eq:exact_frequencies}`–`\label{eq:discriminant}`.
-/

@[expose] public section

namespace Papers.arxiv_2601_04407

open Filter Topology

noncomputable section

/-! ### Section 1: Foster Admittance Positive-Realness and Residue Extraction -/

private lemma continuousAt_finset_sum_add {ι X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) (f : ι → X → E) (x : X)
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) : ContinuousAt (fun z ↦ ∑ i ∈ s, f i z) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a t ha ih =>
    rw [show (fun z ↦ ∑ i ∈ insert a t, f i z) = fun z ↦ f a z + ∑ i ∈ t, f i z from
      funext fun z ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i h ↦ hf i (Finset.mem_insert_of_mem h))

private lemma isPositiveReal_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, IsPositiveReal (f i)) : IsPositiveReal (fun z ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simpa [Finset.sum_insert ha] using isPositiveReal_add (hf a (Finset.mem_insert_self a t))
      (ih fun i h ↦ hf i (Finset.mem_insert_of_mem h))

/-- Lossless Foster admittance with `C_inf ≥ 0`, `C k ≥ 0`, `ω k > 0` is positive-real. -/
theorem isPositiveReal_fosterLosslessAdmittance {N : ℕ} {C_inf : ℝ} {C ω : Fin N → ℝ}
    (hC_inf : 0 ≤ C_inf) (hC : ∀ k, 0 ≤ C k) (hω : ∀ k, 0 < ω k) :
    IsPositiveReal (fosterLosslessAdmittance C_inf C ω) := by
  rw [fosterLosslessAdmittance_def]
  exact isPositiveReal_add (isPositiveReal_mul_id hC_inf)
    (isPositiveReal_finset_sum Finset.univ _ fun k _ ↦ isPositiveReal_seriesLC (hC k) (hω k))

/-- Adding a positive shunt DC inductance `(s * L0)⁻¹` preserves Foster positive-realness. -/
theorem isPositiveReal_fosterWithDC {N : ℕ} {C_inf L0 : ℝ} {C ω : Fin N → ℝ}
    (hC_inf : 0 ≤ C_inf) (hL0 : 0 < L0) (hC : ∀ k, 0 ≤ C k) (hω : ∀ k, 0 < ω k) :
    IsPositiveReal (fun s ↦ fosterLosslessAdmittance C_inf C ω s + (s * (L0 : ℂ))⁻¹) :=
  isPositiveReal_add (isPositiveReal_fosterLosslessAdmittance hC_inf hC hω)
    (isPositiveReal_inv_mul_id hL0)

/-- Exact Foster pole residue `lim_{s → I * ω k} (s - I * ω k) * Y(s) = C k * (ω k) ^ 2 / 2`. -/
theorem tendsto_fosterLosslessAdmittance_residue {N : ℕ} (C_inf : ℝ) (C ω : Fin N → ℝ)
    (hω : ∀ j, 0 < ω j) (hinj : Function.Injective ω) (k : Fin N) :
    Tendsto (fun s : ℂ ↦ (s - Complex.I * (ω k : ℂ)) * fosterLosslessAdmittance C_inf C ω s)
      (𝓝[≠] (Complex.I * (ω k : ℂ))) (𝓝 (((C k * (ω k) ^ 2 / 2 : ℝ) : ℂ))) := by
  set s0 : ℂ := Complex.I * (ω k : ℂ)
  have hs0 : s0 ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (hω k).ne')
  have h2s0 : s0 + s0 ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero hs0
  have hterm_k : Tendsto (fun s : ℂ ↦
      (s - s0) * (s * (C k : ℂ) * (ω k : ℂ) ^ 2 / (s ^ 2 + (ω k : ℂ) ^ 2)))
      (𝓝[≠] s0) (𝓝 (((C k * (ω k) ^ 2 / 2 : ℝ) : ℂ))) := by
    have hc : ContinuousAt (fun s : ℂ ↦ s * (C k : ℂ) * (ω k : ℂ) ^ 2 / (s + s0)) s0 :=
      ((continuousAt_id.mul continuousAt_const).mul continuousAt_const).div
        (continuousAt_id.add continuousAt_const) h2s0
    have hval : s0 * (C k : ℂ) * (ω k : ℂ) ^ 2 / (s0 + s0) = ((C k * (ω k) ^ 2 / 2 : ℝ) : ℂ) := by
      push_cast; field_simp [hs0, h2s0]; ring
    refine (hval ▸ hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hfac : s ^ 2 + (ω k : ℂ) ^ 2 = (s - s0) * (s + s0) := by
      dsimp [s0]; ring_nf; simp [Complex.I_sq]
    by_cases hp : s + s0 = 0
    · simp [hfac, hp]
    · rw [hfac]; field_simp [sub_ne_zero.mpr hs, hp]
  have hrest : ContinuousAt (fun s : ℂ ↦ (s - s0) * (s * (C_inf : ℂ)) + ∑ j ∈ Finset.univ.erase k,
      (s - s0) * (s * (C j : ℂ) * (ω j : ℂ) ^ 2 / (s ^ 2 + (ω j : ℂ) ^ 2))) s0 :=
    ((continuousAt_id.sub continuousAt_const).mul (continuousAt_id.mul continuousAt_const)).add
      (continuousAt_finset_sum_add _ _ s0 fun j hj ↦ by
        have hden : s0 ^ 2 + (ω j : ℂ) ^ 2 ≠ 0 := by
          rw [show s0 ^ 2 + (ω j : ℂ) ^ 2 = (((ω j) ^ 2 - (ω k) ^ 2 : ℝ) : ℂ) by
            dsimp [s0]; push_cast; ring_nf; simp [Complex.I_sq]]
          exact Complex.ofReal_ne_zero.mpr fun _ ↦ by
            rcases lt_or_gt_of_ne (fun h ↦ (Finset.mem_erase.mp hj).1 (hinj h)) with _ | _ <;>
              nlinarith [hω j, hω k]
        exact (continuousAt_id.sub continuousAt_const).mul
          (((continuousAt_id.mul continuousAt_const).mul continuousAt_const).div
            ((continuousAt_id.pow 2).add continuousAt_const) hden))
  have hadd := hterm_k.add (hrest.tendsto.mono_left (nhdsWithin_le_nhds (s := {s0}ᶜ)))
  simp only [sub_self, zero_mul, Finset.sum_const_zero, add_zero] at hadd
  refine hadd.congr fun s ↦ ?_
  rw [fosterLosslessAdmittance_apply, mul_add, Finset.mul_sum,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]; ring

/-- Recovery of branch capacitance `C` from the Foster pole residue `R = C * ω ^ 2 / 2`. -/
theorem foster_cap_from_residue {C ω R : ℝ} (hC : 0 ≤ C) (hω : 0 < ω) (hR : R = C * ω ^ 2 / 2) :
    C = 2 * R / ω ^ 2 ∧ C = 2 * |R| / ω ^ 2 := by
  have h1 : C = 2 * R / ω ^ 2 := by rw [hR]; field_simp [hω.ne']
  exact ⟨h1, by rw [abs_of_nonneg (show 0 ≤ R by rw [hR]; positivity)]; exact h1⟩

/-- Recovery of `(C, L)` from the Foster residue `R = C * ω ^ 2 / 2`, with `ω = 1 / √(L * C)`. -/
theorem foster_branch_recovery {C ω R : ℝ} (hC : 0 < C) (hω : 0 < ω) (hR : R = C * ω ^ 2 / 2) :
    C = 2 * R / ω ^ 2 ∧ C = 2 * |R| / ω ^ 2 ∧
      let L : ℝ := 1 / (ω ^ 2 * C); 0 < L ∧ ω = 1 / Real.sqrt (L * C) := by
  obtain ⟨h1, h2⟩ := foster_cap_from_residue hC.le hω hR
  exact ⟨h1, h2, one_div_pos.mpr (mul_pos (sq_pos_of_pos hω) hC), by
    rw [show 1 / (ω ^ 2 * C) * C = (ω⁻¹) ^ 2 by field_simp [hC.ne', hω.ne'],
      Real.sqrt_sq (inv_pos.mpr hω).le, one_div, inv_inv]⟩

/-! ### Section 2: Foster Susceptance, Dimensionless Boundary Condition, and Interlacing -/

/-- Lossless Foster susceptance `B(w) = Im[Y(I * w)]`. -/
def fosterSusceptance {N : ℕ} (CSigma : ℝ) (C ω : Fin N → ℝ) (w : ℝ) : ℝ :=
  w * CSigma + ∑ k : Fin N, w * C k * (ω k) ^ 2 / ((ω k) ^ 2 - w ^ 2)
@[simp] theorem fosterSusceptance_apply {N : ℕ} (CSigma : ℝ) (C ω : Fin N → ℝ) (w : ℝ) :
    fosterSusceptance CSigma C ω w =
      w * CSigma + ∑ k : Fin N, w * C k * (ω k) ^ 2 / ((ω k) ^ 2 - w ^ 2) := rfl
/-- Dimensionless Foster boundary-condition function in normalized frequency `u = ω / ω_p`. -/
def dimensionlessBC {N : ℕ} (p r : Fin N → ℝ) (u : ℝ) : ℝ :=
  1 - u ^ 2 - ∑ k : Fin N, u ^ 2 * p k * (r k) ^ 2 / ((r k) ^ 2 - u ^ 2)
@[simp] theorem dimensionlessBC_apply {N : ℕ} (p r : Fin N → ℝ) (u : ℝ) :
    dimensionlessBC p r u =
      1 - u ^ 2 - ∑ k : Fin N, u ^ 2 * p k * (r k) ^ 2 / ((r k) ^ 2 - u ^ 2) := rfl
/-- Foster characteristic function `H(x) = x + ∑ k, x * p k * (r k)^2 / ((r k)^2 - x)`. -/
def fosterCharFun {N : ℕ} (p r : Fin N → ℝ) (x : ℝ) : ℝ :=
  x + ∑ k : Fin N, x * p k * (r k) ^ 2 / ((r k) ^ 2 - x)
theorem fosterCharFun_def {N : ℕ} (p r : Fin N → ℝ) :
    fosterCharFun p r = fun x ↦ x + ∑ k : Fin N, x * p k * (r k) ^ 2 / ((r k) ^ 2 - x) := rfl
@[simp] theorem fosterCharFun_apply {N : ℕ} (p r : Fin N → ℝ) (x : ℝ) :
    fosterCharFun p r x = x + ∑ k : Fin N, x * p k * (r k) ^ 2 / ((r k) ^ 2 - x) := rfl

/-- Imaginary-axis evaluation away from poles: `Y(I * w) = I * B(w)`. -/
theorem fosterLosslessAdmittance_I_mul {N : ℕ} (CSigma : ℝ) (C ω : Fin N → ℝ) (w : ℝ)
    (hw : ∀ k, w ^ 2 ≠ (ω k) ^ 2) :
    fosterLosslessAdmittance CSigma C ω (Complex.I * (w : ℂ)) =
      Complex.I * (fosterSusceptance CSigma C ω w : ℂ) := by
  rw [fosterLosslessAdmittance_apply, fosterSusceptance_apply]; push_cast
  rw [mul_add, Finset.mul_sum]; congr 1; · ring
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hden : ((ω k : ℂ) ^ 2 - (w : ℂ) ^ 2) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (hw k).symm
    rw [show (Complex.I * (w : ℂ)) ^ 2 + (ω k : ℂ) ^ 2 = (ω k : ℂ) ^ 2 - (w : ℂ) ^ 2 by
      ring_nf; simp [Complex.I_sq]]; field_simp [hden]

/-- Identity relating `dimensionlessBC` and `fosterCharFun`. -/
theorem dimensionlessBC_eq_one_sub_fosterCharFun {N : ℕ} (p r : Fin N → ℝ) (u : ℝ) :
    dimensionlessBC p r u = 1 - fosterCharFun p r (u ^ 2) := by
  rw [dimensionlessBC_apply, fosterCharFun_apply]; ring

/-- Identity between `s * Y(s) + L_J⁻¹` at `s = I * (u * ω_p)` and `L_J⁻¹ * dimensionlessBC`. -/
theorem boundaryCondition_foster_eq_dimensionlessBC {N : ℕ} {LJ CSigma : ℝ}
    (hLJ : 0 < LJ) (hCSigma : 0 < CSigma) (C ω : Fin N → ℝ) (u : ℝ)
    (hu : ∀ k, (u * (1 / Real.sqrt (LJ * CSigma))) ^ 2 ≠ (ω k) ^ 2) :
    let ωp : ℝ := 1 / Real.sqrt (LJ * CSigma)
    (Complex.I * ((u * ωp : ℝ) : ℂ)) *
        fosterLosslessAdmittance CSigma C ω (Complex.I * ((u * ωp : ℝ) : ℂ)) + (LJ : ℂ)⁻¹ =
      ((LJ⁻¹ * dimensionlessBC (fun k ↦ C k / CSigma) (fun k ↦ ω k / ωp) u : ℝ) : ℂ) := by
  intro ωp
  have hωp : 0 < ωp := one_div_pos.mpr (Real.sqrt_pos.mpr (mul_pos hLJ hCSigma))
  have hLJ_inv : LJ⁻¹ = ωp ^ 2 * CSigma := by
    rw [show ωp ^ 2 = (LJ * CSigma)⁻¹ by
      dsimp [ωp]; rw [one_div, inv_pow, Real.sq_sqrt (mul_pos hLJ hCSigma).le]]
    field_simp [hLJ.ne', hCSigma.ne']
  rw [fosterLosslessAdmittance_I_mul CSigma C ω (u * ωp) hu,
    show (Complex.I * ((u * ωp : ℝ) : ℂ)) *
      (Complex.I * (fosterSusceptance CSigma C ω (u * ωp) : ℂ)) + (LJ : ℂ)⁻¹ =
      ((LJ⁻¹ - (u * ωp) * fosterSusceptance CSigma C ω (u * ωp) : ℝ) : ℂ) by
      push_cast; ring_nf; simp [Complex.I_sq]]
  congr 1; rw [fosterSusceptance_apply, dimensionlessBC_apply, mul_add, Finset.mul_sum,
    sub_add_eq_sub_sub, mul_sub, mul_sub, Finset.mul_sum, hLJ_inv]; congr 1; · ring
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hd1 : (ω k) ^ 2 - (u * ωp) ^ 2 ≠ 0 := sub_ne_zero.mpr (hu k).symm
    have hd2 : (ω k / ωp) ^ 2 - u ^ 2 ≠ 0 := by
      rw [show (ω k / ωp) ^ 2 - u ^ 2 = ((ω k) ^ 2 - (u * ωp) ^ 2) / ωp ^ 2 by
        field_simp [hωp.ne']]; exact div_ne_zero hd1 (pow_ne_zero 2 hωp.ne')
    field_simp [hCSigma.ne', hωp.ne', hd1, hd2]

/-- Equivalence of `s * Y(s) + L_J⁻¹ = 0` at `s = I * (u * ω_p)` and `dimensionlessBC = 0`. -/
theorem boundaryCondition_foster_iff_dimensionlessBC {N : ℕ} {LJ CSigma : ℝ}
    (hLJ : 0 < LJ) (hCSigma : 0 < CSigma) (C ω : Fin N → ℝ) (u : ℝ)
    (hu : ∀ k, (u * (1 / Real.sqrt (LJ * CSigma))) ^ 2 ≠ (ω k) ^ 2) :
    let ωp : ℝ := 1 / Real.sqrt (LJ * CSigma)
    (Complex.I * ((u * ωp : ℝ) : ℂ)) *
        fosterLosslessAdmittance CSigma C ω (Complex.I * ((u * ωp : ℝ) : ℂ)) + (LJ : ℂ)⁻¹ = 0 ↔
      dimensionlessBC (fun k ↦ C k / CSigma) (fun k ↦ ω k / ωp) u = 0 := by
  intro ωp; rw [boundaryCondition_foster_eq_dimensionlessBC hLJ hCSigma C ω u hu,
    Complex.ofReal_eq_zero, mul_eq_zero, inv_eq_zero, or_iff_right hLJ.ne']

/-- Derivative of `fosterCharFun p r` away from poles. -/
theorem hasDerivAt_fosterCharFun {N : ℕ} (p r : Fin N → ℝ) {x : ℝ} (hx : ∀ k, x ≠ (r k) ^ 2) :
    HasDerivAt (fosterCharFun p r)
      (1 + ∑ k : Fin N, p k * (r k) ^ 4 / ((r k) ^ 2 - x) ^ 2) x := by
  rw [fosterCharFun_def]; refine (hasDerivAt_id' x).add (HasDerivAt.fun_sum fun k _ ↦ ?_)
  convert (((hasDerivAt_id' x).mul_const (p k)).mul_const ((r k) ^ 2)).div
    ((hasDerivAt_id' x).const_sub ((r k) ^ 2)) (sub_ne_zero.mpr (hx k).symm) using 1; ring

/-- `fosterCharFun p r` is strictly increasing on any pole-free convex subset when `p ≥ 0`. -/
theorem strictMonoOn_fosterCharFun {N : ℕ} {p r : Fin N → ℝ} (hp : ∀ k, 0 ≤ p k)
    {s : Set ℝ} (hs_conv : Convex ℝ s) (hs_pole : ∀ x ∈ s, ∀ k, x ≠ (r k) ^ 2) :
    StrictMonoOn (fosterCharFun p r) s :=
  strictMonoOn_of_deriv_pos hs_conv
    (fun x hx ↦ (hasDerivAt_fosterCharFun p r (hs_pole x hx)).continuousAt.continuousWithinAt)
    fun x hx ↦ by
      rw [(hasDerivAt_fosterCharFun p r (hs_pole x (interior_subset hx))).deriv]
      linarith [Finset.sum_nonneg (s := Finset.univ) fun k _ ↦
        show 0 ≤ p k * (r k) ^ 4 / ((r k) ^ 2 - x) ^ 2 by positivity [hp k]]

private lemma continuousAt_fosterCharFun_other {N : ℕ} (p : Fin N → ℝ) {r : Fin N → ℝ}
    (hr : ∀ k, 0 < r k) (hr_mono : StrictMono r) (j : Fin N) :
    ContinuousAt (fun x : ℝ ↦ x + ∑ k ∈ Finset.univ.erase j,
      x * p k * (r k) ^ 2 / ((r k) ^ 2 - x)) ((r j) ^ 2) :=
  continuousAt_id.add <| continuousAt_finset_sum_add _ _ _ fun k hk ↦
    ((continuousAt_id.mul continuousAt_const).mul continuousAt_const).div
      (continuousAt_const.sub continuousAt_id) fun _ ↦ by
        rcases lt_or_gt_of_ne (Finset.mem_erase.mp hk).1 with _ | _ <;>
          nlinarith [hr_mono (by assumption), hr k, hr j]

private lemma exists_fosterCharFun_gt_one_left_of_pole {N : ℕ} {p r : Fin N → ℝ}
    (hp : ∀ k, 0 < p k) (hr : ∀ k, 0 < r k) (hr_mono : StrictMono r) (j : Fin N) {b : ℝ}
    (hb : b < (r j) ^ 2) : ∃ x ∈ Set.Ioo b ((r j) ^ 2), 1 < fosterCharFun p r x := by
  set a := (r j) ^ 2
  set g : ℝ → ℝ := fun x ↦ x + ∑ k ∈ Finset.univ.erase j, x * p k * (r k) ^ 2 / ((r k) ^ 2 - x)
  have hg := (continuousAt_fosterCharFun_other p hr hr_mono j).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Iio a))
  have hsub : Tendsto (fun x : ℝ ↦ a - x) (𝓝[<] a) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (sub_self a ▸ ((tendsto_const_nhds (x := a)).sub tendsto_id).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with x hx; exact sub_pos.mpr hx)
  have hpole : Tendsto (fun x : ℝ ↦ x * p j * a * (a - x)⁻¹) (𝓝[<] a) atTop :=
    (((continuousAt_id.mul continuousAt_const).mul continuousAt_const).tendsto.mono_left
      nhdsWithin_le_nhds).pos_mul_atTop
      (mul_pos (mul_pos (sq_pos_of_pos (hr j)) (hp j)) (sq_pos_of_pos (hr j)))
      (tendsto_inv_nhdsGT_zero.comp hsub)
  obtain ⟨x, ⟨⟨h1, h2⟩, h3⟩⟩ := ((hg.eventually (Ioi_mem_nhds (sub_one_lt (g a)))).and
    (hpole.eventually (eventually_gt_atTop (2 - g a))) |>.and (Ioo_mem_nhdsLT hb)).exists
  exact ⟨x, h3, by
    rw [fosterCharFun_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      div_eq_mul_inv]; dsimp [g, a] at h1 h2; linarith⟩

private lemma exists_fosterCharFun_lt_one_right_of_pole {N : ℕ} {p r : Fin N → ℝ}
    (hp : ∀ k, 0 < p k) (hr : ∀ k, 0 < r k) (hr_mono : StrictMono r) (i : Fin N) {c : ℝ}
    (hc : (r i) ^ 2 < c) : ∃ x ∈ Set.Ioo ((r i) ^ 2) c, fosterCharFun p r x < 1 := by
  set a := (r i) ^ 2
  set g : ℝ → ℝ := fun x ↦ x + ∑ k ∈ Finset.univ.erase i, x * p k * (r k) ^ 2 / ((r k) ^ 2 - x)
  have hg := (continuousAt_fosterCharFun_other p hr hr_mono i).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi a))
  have hsub : Tendsto (fun x : ℝ ↦ a - x) (𝓝[>] a) (𝓝[<] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (sub_self a ▸ ((tendsto_const_nhds (x := a)).sub tendsto_id).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with x hx; exact sub_neg.mpr hx)
  have hpole : Tendsto (fun x : ℝ ↦ x * p i * a * (a - x)⁻¹) (𝓝[>] a) atBot :=
    (((continuousAt_id.mul continuousAt_const).mul continuousAt_const).tendsto.mono_left
      nhdsWithin_le_nhds).pos_mul_atBot
      (mul_pos (mul_pos (sq_pos_of_pos (hr i)) (hp i)) (sq_pos_of_pos (hr i)))
      (tendsto_inv_nhdsLT_zero.comp hsub)
  obtain ⟨x, ⟨⟨h1, h2⟩, h3⟩⟩ := ((hg.eventually (Iio_mem_nhds (lt_add_one (g a)))).and
    (hpole.eventually (eventually_lt_atBot (-g a))) |>.and (Ioo_mem_nhdsGT hc)).exists
  exact ⟨x, h3, by
    rw [fosterCharFun_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      div_eq_mul_inv]; dsimp [g, a] at h1 h2; linarith⟩

private lemma exists_fosterCharFun_gt_one_above_poles {N : ℕ} {p r : Fin N → ℝ}
    (hp : ∀ k, 0 < p k) {B : ℝ} (hB_ge : ∀ k : Fin N, (r k) ^ 2 ≤ B) :
    ∃ x, B < x ∧ 1 < fosterCharFun p r x := by
  set M := ∑ k : Fin N, (1 + (r k) ^ 2) * p k * (r k) ^ 2; set x := max (B + 1) (M + 2)
  have hxB : B + 1 ≤ x := le_max_left _ _; have hxM : M + 2 ≤ x := le_max_right _ _
  refine ⟨x, by linarith, ?_⟩
  have hsum : -M ≤ ∑ k : Fin N, x * p k * (r k) ^ 2 / ((r k) ^ 2 - x) := by
    rw [show -M = ∑ k : Fin N, -((1 + (r k) ^ 2) * p k * (r k) ^ 2) by
      rw [Finset.sum_neg_distrib]]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hgap : 1 ≤ x - (r k) ^ 2 := by linarith [hB_ge k]
    have hdiv : x / (x - (r k) ^ 2) ≤ 1 + (r k) ^ 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg (r k)]
    rw [show x * p k * (r k) ^ 2 / ((r k) ^ 2 - x) =
      -(x / (x - (r k) ^ 2) * (p k * (r k) ^ 2)) by
      field_simp [show (r k) ^ 2 - x ≠ 0 by linarith, show x - (r k) ^ 2 ≠ 0 by linarith]; ring]
    nlinarith [show 0 ≤ p k * (r k) ^ 2 by positivity [hp k]]
  rw [fosterCharFun_apply]; linarith

private lemma existsUnique_pos_dimensionlessBC_on {N : ℕ} {p r : Fin N → ℝ}
    (hp : ∀ k, 0 ≤ p k) {s : Set ℝ} (hs_conv : Convex ℝ s)
    (hs_pole : ∀ x ∈ s, ∀ k, x ≠ (r k) ^ 2) (hs_nn : ∀ x ∈ s, 0 ≤ x)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ s) (hx₂ : x₂ ∈ s)
    (hf₁ : fosterCharFun p r x₁ ≤ 1) (hf₂ : 1 ≤ fosterCharFun p r x₂) :
    ∃! y : ℝ, 0 < y ∧ y ^ 2 ∈ s ∧ dimensionlessBC p r y = 0 := by
  have hmono := strictMonoOn_fosterCharFun hp hs_conv hs_pole
  have hle : x₁ ≤ x₂ := by by_contra hlt; push Not at hlt; linarith [hmono hx₂ hx₁ hlt]
  have hsub : Set.Icc x₁ x₂ ⊆ s := hs_conv.ordConnected.out hx₁ hx₂
  have hcont : ContinuousOn (fosterCharFun p r) (Set.Icc x₁ x₂) := fun y hy ↦
    (hasDerivAt_fosterCharFun p r (hs_pole y (hsub hy))).continuousAt.continuousWithinAt
  obtain ⟨x, hxm, hfx⟩ := intermediate_value_Icc hle hcont ⟨hf₁, hf₂⟩
  have hxs := hsub hxm
  have hx_pos : 0 < x := lt_of_le_of_ne (hs_nn x hxs) fun h0 ↦ by
    have : fosterCharFun p r 0 = 0 := by simp [fosterCharFun_apply]
    linarith [h0 ▸ hfx]
  exact ⟨Real.sqrt x, ⟨Real.sqrt_pos.mpr hx_pos, by rwa [Real.sq_sqrt hx_pos.le],
      by rw [dimensionlessBC_eq_one_sub_fosterCharFun, Real.sq_sqrt hx_pos.le, hfx, sub_self]⟩,
    fun y ⟨hy, hys, hbc⟩ ↦ by
      rw [← hmono.injOn hys hxs (by linarith [dimensionlessBC_eq_one_sub_fosterCharFun p r y]),
        Real.sqrt_sq hy.le]⟩

/-- Strict `(N + 1)`-mode interlacing theorem for `dimensionlessBC`: unique positive roots
`0 < u 0 < r 0 < u 1 < ... < r (N - 1) < u N`. -/
theorem existsUnique_interlacing_roots_dimensionlessBC {N : ℕ} {p r : Fin N → ℝ}
    (hp : ∀ k, 0 < p k) (hr : ∀ k, 0 < r k) (hr_mono : StrictMono r) :
    ∃! u : Fin (N + 1) → ℝ, (∀ m, 0 < u m) ∧ (∀ m, dimensionlessBC p r (u m) = 0) ∧
      (∀ k : Fin N, u k.castSucc < r k ∧ r k < u k.succ) := by
  have hp_nn : ∀ k, 0 ≤ p k := fun k ↦ (hp k).le
  have hr_sq : StrictMono (fun k : Fin N ↦ (r k) ^ 2) := fun i j hij ↦ by
    nlinarith [hr_mono hij, hr i, hr j]
  have hroot : ∀ m : Fin (N + 1), ∃! y : ℝ, 0 < y ∧ dimensionlessBC p r y = 0 ∧
      (∀ h : m.1 < N, y < r ⟨m.1, h⟩) ∧ (∀ h : 0 < m.1, r ⟨m.1 - 1, by omega⟩ < y) := fun m ↦ by
    by_cases hm0 : m.1 = 0
    · by_cases hN0 : N = 0
      · subst hN0; refine ⟨1, ⟨one_pos, by simp [dimensionlessBC_apply], by omega, by omega⟩,
          fun y ⟨hy, hbc, _, _⟩ ↦ ?_⟩
        rw [dimensionlessBC_apply, Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hbc
        nlinarith
      · set r0 : Fin N := ⟨0, Nat.pos_of_ne_zero hN0⟩
        obtain ⟨x₂, hx₂, hfx₂⟩ := exists_fosterCharFun_gt_one_left_of_pole hp hr hr_mono r0
          (sq_pos_of_pos (hr r0))
        obtain ⟨y, ⟨hy, hys, hbc⟩, hy_u⟩ := existsUnique_pos_dimensionlessBC_on hp_nn
          (convex_Ico 0 ((r r0) ^ 2)) (fun x hx k _ ↦ by
            linarith [hx.2, hr_sq.monotone (show r0 ≤ k from Nat.zero_le k.1)])
          (fun _ hx ↦ hx.1) ⟨le_rfl, sq_pos_of_pos (hr r0)⟩ ⟨hx₂.1.le, hx₂.2⟩
          (by simp [fosterCharFun_apply]) hfx₂.le
        exact ⟨y, ⟨hy, hbc, fun h ↦ by
            rw [(Fin.ext hm0 : (⟨m.1, h⟩ : Fin N) = r0)]; nlinarith [hys.2, hr r0], by omega⟩,
          fun z ⟨hz, hzc, hlt, _⟩ ↦ hy_u z ⟨hz, ⟨sq_nonneg z, by
            have : z < r r0 := by convert hlt (by omega) using 2; exact Fin.ext hm0.symm
            nlinarith [hz, hr r0]⟩, hzc⟩⟩
    · by_cases hmN : m.1 < N
      · set lo : Fin N := ⟨m.1 - 1, by omega⟩; set hi : Fin N := ⟨m.1, hmN⟩
        have hlohi : lo < hi := by change m.1 - 1 < m.1; omega
        obtain ⟨x₁, hx₁, hfx₁⟩ :=
          exists_fosterCharFun_lt_one_right_of_pole hp hr hr_mono lo (hr_sq hlohi)
        obtain ⟨x₂, hx₂, hfx₂⟩ :=
          exists_fosterCharFun_gt_one_left_of_pole hp hr hr_mono hi (hr_sq hlohi)
        obtain ⟨y, ⟨hy, hys, hbc⟩, hy_u⟩ := existsUnique_pos_dimensionlessBC_on hp_nn
          (convex_Ioo ((r lo) ^ 2) ((r hi) ^ 2)) (fun x hx k _ ↦ by
            by_cases hk : k ≤ lo
            · linarith [hx.1, hr_sq.monotone hk]
            · linarith [hx.2, hr_sq.monotone (show hi ≤ k by
                change m.1 ≤ k.1; change ¬k.1 ≤ m.1 - 1 at hk; omega)])
          (fun _ hx ↦ (lt_trans (sq_pos_of_pos (hr lo)) hx.1).le) hx₁ hx₂ hfx₁.le hfx₂.le
        exact ⟨y, ⟨hy, hbc, fun _ ↦ by nlinarith [hys.2, hr hi],
            fun _ ↦ by nlinarith [hys.1, hr lo]⟩,
          fun z ⟨hz, hzc, hlt, hgt⟩ ↦ hy_u z ⟨hz,
            ⟨by nlinarith [hgt (by omega), hr lo], by nlinarith [hlt hmN, hz]⟩, hzc⟩⟩
      · set lo : Fin N := ⟨m.1 - 1, by omega⟩
        have hlast : ∀ k : Fin N, k ≤ lo := fun k ↦ by change k.1 ≤ m.1 - 1; omega
        obtain ⟨x₁, hx₁, hfx₁⟩ :=
          exists_fosterCharFun_lt_one_right_of_pole hp hr hr_mono lo (lt_add_one ((r lo) ^ 2))
        obtain ⟨x₂, hx₂, hfx₂⟩ :=
          exists_fosterCharFun_gt_one_above_poles hp (fun k ↦ hr_sq.monotone (hlast k))
        obtain ⟨y, ⟨hy, hys, hbc⟩, hy_u⟩ := existsUnique_pos_dimensionlessBC_on hp_nn
          (convex_Ioi ((r lo) ^ 2)) (fun x hx k _ ↦ by
            have hx' : (r lo) ^ 2 < x := hx; linarith [hr_sq.monotone (hlast k)])
          (fun _ hx ↦ (lt_trans (sq_pos_of_pos (hr lo)) hx).le) hx₁.1 hx₂ hfx₁.le hfx₂.le
        exact ⟨y, ⟨hy, hbc, fun h ↦ absurd h hmN,
            fun _ ↦ by have : (r lo) ^ 2 < y ^ 2 := hys; nlinarith [hr lo]⟩,
          fun z ⟨hz, hzc, _, hgt⟩ ↦ hy_u z ⟨hz,
            show (r lo) ^ 2 < z ^ 2 by have := hgt (Nat.pos_of_ne_zero hm0); nlinarith [hr lo],
            hzc⟩⟩
  choose u hu hu_u using hroot
  exact ⟨u, ⟨fun m ↦ (hu m).1, fun m ↦ (hu m).2.1, fun k ↦ ⟨(hu k.castSucc).2.2.1 k.isLt,
      by simpa [Fin.val_succ] using (hu k.succ).2.2.2 (Nat.succ_pos k.1)⟩⟩,
    fun v ⟨hpv, hrv, hiv⟩ ↦ funext fun m ↦ hu_u m (v m) ⟨hpv m, hrv m,
      fun h ↦ (congrArg v (Fin.ext (show (⟨m.1, h⟩ : Fin N).castSucc.1 = m.1 from rfl))) ▸
        (hiv ⟨m.1, h⟩).1,
      fun h ↦ (congrArg v (Fin.ext (show (⟨m.1 - 1, by omega⟩ : Fin N).succ.1 = m.1 by
        simp; omega))) ▸ (hiv ⟨m.1 - 1, by omega⟩).2⟩⟩

/-- Exhaustiveness: every positive non-pole root of `dimensionlessBC p r` equals some `u m`. -/
theorem mem_range_interlacing_roots_of_dimensionlessBC_eq_zero {N : ℕ} {p r : Fin N → ℝ}
    (hp : ∀ k, 0 < p k) (hr : ∀ k, 0 < r k) (hr_mono : StrictMono r) {u : Fin (N + 1) → ℝ}
    (hu_pos : ∀ m, 0 < u m) (hu_root : ∀ m, dimensionlessBC p r (u m) = 0)
    (hu_inter : ∀ k : Fin N, u k.castSucc < r k ∧ r k < u k.succ)
    {w : ℝ} (hw_pos : 0 < w) (hw_ne : ∀ k, w ≠ r k) (hw_root : dimensionlessBC p r w = 0) :
    ∃ m : Fin (N + 1), w = u m := by
  classical
  set S : Finset (Fin N) := Finset.univ.filter (fun k : Fin N ↦ r k < w)
  set m : Fin (N + 1) := ⟨S.card, Nat.lt_succ_of_le ((Finset.card_le_univ S).trans (by simp))⟩
  have hdown : ∀ {k₁ k₂ : Fin N}, k₁ ≤ k₂ → k₂ ∈ S → k₁ ∈ S := fun hle hk₂ ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_le_of_lt (hr_mono.monotone hle) (Finset.mem_filter.mp hk₂).2⟩
  have hmem : ∀ k : Fin N, k ∈ S ↔ k.1 < m.1 := fun k ↦
    ⟨fun hk ↦ by
      have hc := Finset.card_le_card (show Finset.Iic k ⊆ S from
        fun j hj ↦ hdown (Finset.mem_Iic.mp hj) hk)
      rwa [Fin.card_Iic] at hc,
    fun hlt ↦ by
      by_contra hnot
      have hc := Finset.card_le_card (show S ⊆ Finset.Iio k from fun j hj ↦
        Finset.mem_Iio.mpr <| lt_of_not_ge fun hkj ↦ hnot (hdown hkj hj))
      rw [Fin.card_Iio] at hc; exact not_lt_of_ge hc hlt⟩
  have hsame : ∀ x ∈ Set.Icc (min (w ^ 2) ((u m) ^ 2)) (max (w ^ 2) ((u m) ^ 2)),
      ∀ k : Fin N, x ≠ (r k) ^ 2 := fun x hx k _ ↦ by
    by_cases hk : k.1 < m.1
    · have h1 : r k < w := (Finset.mem_filter.mp ((hmem k).mpr hk)).2
      set q : Fin N := ⟨m.1 - 1, by omega⟩
      have hkq : k ≤ q := by change k.1 ≤ m.1 - 1; omega
      have h2 : r k < u m := (hr_mono.monotone hkq).trans_lt
        ((hu_inter q).2.trans_eq (congrArg u (Fin.ext (by simp [q]; omega))))
      linarith [hx.1, lt_min (show (r k) ^ 2 < w ^ 2 by nlinarith [hr k])
        (show (r k) ^ 2 < (u m) ^ 2 by nlinarith [hr k])]
    · push Not at hk
      have h1 : w < r k := lt_of_le_of_ne (not_lt.mp fun h ↦ not_lt_of_ge hk
        ((hmem k).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩))) (hw_ne k)
      set q : Fin N := ⟨m.1, lt_of_le_of_lt hk k.isLt⟩
      have h2 : u m < r k := ((congrArg u (Fin.ext rfl : m = q.castSucc)).trans_lt
        (hu_inter q).1).trans_le (hr_mono.monotone hk)
      linarith [hx.2, max_lt (show w ^ 2 < (r k) ^ 2 by nlinarith [hw_pos])
        (show (u m) ^ 2 < (r k) ^ 2 by nlinarith [hu_pos m])]
  have hsq : w ^ 2 = (u m) ^ 2 :=
    (strictMonoOn_fosterCharFun (fun k ↦ (hp k).le) (convex_Icc _ _) hsame).injOn
      ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
      (by linarith [dimensionlessBC_eq_one_sub_fosterCharFun p r w,
        dimensionlessBC_eq_one_sub_fosterCharFun p r (u m), hu_root m])
  exact ⟨m, by nlinarith [hw_pos, hu_pos m]⟩

/-! ### Section 3: Exact Single-Mode Spectrum and Effective Modal Capacitance -/

/-- Discriminant `D = (ω_p^2 + ω_r^2 (1 + p))^2 - 4 ω_p^2 ω_r^2` (Eq. (1004)). -/
def singleModeDiscriminant (ωp ωr p : ℝ) : ℝ :=
  (ωp ^ 2 + ωr ^ 2 * (1 + p)) ^ 2 - 4 * ωp ^ 2 * ωr ^ 2
theorem singleModeDiscriminant_def (ωp ωr p : ℝ) :
    singleModeDiscriminant ωp ωr p = (ωp ^ 2 + ωr ^ 2 * (1 + p)) ^ 2 - 4 * ωp ^ 2 * ωr ^ 2 := rfl
/-- Lower dressed squared frequency `ω_-^2` for `N = 1` (Eq. (999)). -/
def singleModeFreqSqMinus (ωp ωr p : ℝ) : ℝ :=
  (ωp ^ 2 + ωr ^ 2 * (1 + p) - Real.sqrt (singleModeDiscriminant ωp ωr p)) / 2
theorem singleModeFreqSqMinus_def (ωp ωr p : ℝ) : singleModeFreqSqMinus ωp ωr p =
    (ωp ^ 2 + ωr ^ 2 * (1 + p) - Real.sqrt (singleModeDiscriminant ωp ωr p)) / 2 := rfl
/-- Upper dressed squared frequency `ω_+^2` for `N = 1` (Eq. (999)). -/
def singleModeFreqSqPlus (ωp ωr p : ℝ) : ℝ :=
  (ωp ^ 2 + ωr ^ 2 * (1 + p) + Real.sqrt (singleModeDiscriminant ωp ωr p)) / 2
theorem singleModeFreqSqPlus_def (ωp ωr p : ℝ) : singleModeFreqSqPlus ωp ωr p =
    (ωp ^ 2 + ωr ^ 2 * (1 + p) + Real.sqrt (singleModeDiscriminant ωp ωr p)) / 2 := rfl

/-- Strict positivity of `singleModeDiscriminant` for `ω_p, ω_r, p > 0`. -/
theorem singleModeDiscriminant_pos {ωp ωr p : ℝ} (hωp : 0 < ωp) (hωr : 0 < ωr) (hp : 0 < p) :
    0 < singleModeDiscriminant ωp ωr p := by
  rw [singleModeDiscriminant_def,
    show (ωp ^ 2 + ωr ^ 2 * (1 + p)) ^ 2 - 4 * ωp ^ 2 * ωr ^ 2 =
      (ωp ^ 2 - ωr ^ 2) ^ 2 + 2 * p * ωr ^ 2 * (ωp ^ 2 + ωr ^ 2) + p ^ 2 * ωr ^ 4 by ring]
  positivity

/-- Vieta sum and product identities for `singleModeFreqSqMinus` and `singleModeFreqSqPlus`. -/
theorem singleModeFreqSq_vieta {ωp ωr p : ℝ} (hωp : 0 < ωp) (hωr : 0 < ωr) (hp : 0 < p) :
    singleModeFreqSqMinus ωp ωr p + singleModeFreqSqPlus ωp ωr p = ωp ^ 2 + ωr ^ 2 * (1 + p) ∧
    singleModeFreqSqMinus ωp ωr p * singleModeFreqSqPlus ωp ωr p = ωp ^ 2 * ωr ^ 2 := by
  have hsq := Real.sq_sqrt (singleModeDiscriminant_pos hωp hωr hp).le
  rw [singleModeFreqSqMinus_def, singleModeFreqSqPlus_def]
  exact ⟨by ring, by
    rw [show ((ωp ^ 2 + ωr ^ 2 * (1 + p) - Real.sqrt (singleModeDiscriminant ωp ωr p)) / 2) *
        ((ωp ^ 2 + ωr ^ 2 * (1 + p) + Real.sqrt (singleModeDiscriminant ωp ωr p)) / 2) =
        ((ωp ^ 2 + ωr ^ 2 * (1 + p)) ^ 2 - Real.sqrt (singleModeDiscriminant ωp ωr p) ^ 2) / 4 by
      ring, hsq, singleModeDiscriminant_def]; ring⟩

/-- Strict interlacing `0 < ω_- < ω_r < ω_+` of the exact single-mode dressed frequencies. -/
theorem singleModeFreqSq_interlacing {ωp ωr p : ℝ} (hωp : 0 < ωp) (hωr : 0 < ωr) (hp : 0 < p) :
    0 < singleModeFreqSqMinus ωp ωr p ∧ singleModeFreqSqMinus ωp ωr p < ωr ^ 2 ∧
    ωr ^ 2 < singleModeFreqSqPlus ωp ωr p ∧ 0 < Real.sqrt (singleModeFreqSqMinus ωp ωr p) ∧
    Real.sqrt (singleModeFreqSqMinus ωp ωr p) < ωr ∧
    ωr < Real.sqrt (singleModeFreqSqPlus ωp ωr p) := by
  have hD := singleModeDiscriminant_pos hωp hωr hp
  have hsq := Real.sq_sqrt hD.le; have hrt := Real.sqrt_pos.mpr hD
  have hltS : Real.sqrt (singleModeDiscriminant ωp ωr p) < ωp ^ 2 + ωr ^ 2 * (1 + p) := by
    have : 0 < ωp ^ 2 + ωr ^ 2 * (1 + p) := by positivity
    have : singleModeDiscriminant ωp ωr p < (ωp ^ 2 + ωr ^ 2 * (1 + p)) ^ 2 := by
      rw [singleModeDiscriminant_def]; nlinarith [sq_pos_of_pos hωp, sq_pos_of_pos hωr]
    nlinarith
  have hdiff : (ωp ^ 2 - ωr ^ 2 + p * ωr ^ 2) ^ 2 < singleModeDiscriminant ωp ωr p := by
    rw [singleModeDiscriminant_def]
    linarith [show 0 < 4 * p * ωr ^ 4 by positivity,
      show (ωp ^ 2 + ωr ^ 2 * (1 + p)) ^ 2 - 4 * ωp ^ 2 * ωr ^ 2 -
        (ωp ^ 2 - ωr ^ 2 + p * ωr ^ 2) ^ 2 = 4 * p * ωr ^ 4 by ring]
  have hmp : 0 < singleModeFreqSqMinus ωp ωr p := by rw [singleModeFreqSqMinus_def]; linarith
  have hml : singleModeFreqSqMinus ωp ωr p < ωr ^ 2 := by
    rw [singleModeFreqSqMinus_def]; nlinarith
  have hpg : ωr ^ 2 < singleModeFreqSqPlus ωp ωr p := by rw [singleModeFreqSqPlus_def]; nlinarith
  exact ⟨hmp, hml, hpg, Real.sqrt_pos.mpr hmp,
    by simpa only [Real.sqrt_sq hωr.le] using Real.sqrt_lt_sqrt hmp.le hml,
    by simpa only [Real.sqrt_sq hωr.le] using Real.sqrt_lt_sqrt (sq_nonneg ωr) hpg⟩

/-- Exact single-mode splitting identity `(ω_+ - ω_-)^2 = (ω_p - ω_r)^2 + p * ω_r^2`. -/
theorem singleModeFreq_sub_sq {ωp ωr p : ℝ} (hωp : 0 < ωp) (hωr : 0 < ωr) (hp : 0 < p) :
    (Real.sqrt (singleModeFreqSqPlus ωp ωr p) - Real.sqrt (singleModeFreqSqMinus ωp ωr p)) ^ 2 =
      (ωp - ωr) ^ 2 + p * ωr ^ 2 := by
  obtain ⟨hsum, hprod⟩ := singleModeFreqSq_vieta hωp hωr hp
  obtain ⟨hmp, _, hpg, _, _, _⟩ := singleModeFreqSq_interlacing hωp hωr hp
  have hpp : 0 < singleModeFreqSqPlus ωp ωr p := lt_trans (sq_pos_of_pos hωr) hpg
  have hmul : Real.sqrt (singleModeFreqSqPlus ωp ωr p) *
      Real.sqrt (singleModeFreqSqMinus ωp ωr p) = ωp * ωr := by
    rw [← Real.sqrt_mul hpp.le, mul_comm, hprod, ← mul_pow, Real.sqrt_sq (mul_pos hωp hωr).le]
  rw [sub_sq, Real.sq_sqrt hpp.le, Real.sq_sqrt hmp.le]; linarith

/-- Equivalence between the `N = 1` boundary condition and `ω^2 ∈ {ω_-^2, ω_+^2}`. -/
theorem dimensionlessBC_finOne_iff {ωp ωr p w : ℝ} (hωp : 0 < ωp) (hωr : 0 < ωr) (hp : 0 < p)
    (hw : w ^ 2 ≠ ωr ^ 2) :
    dimensionlessBC (fun _ : Fin 1 ↦ p) (fun _ : Fin 1 ↦ ωr / ωp) (w / ωp) = 0 ↔
      w ^ 2 = singleModeFreqSqMinus ωp ωr p ∨ w ^ 2 = singleModeFreqSqPlus ωp ωr p := by
  obtain ⟨hsum, hprod⟩ := singleModeFreqSq_vieta hωp hωr hp
  have hsub : ωr ^ 2 - w ^ 2 ≠ 0 := sub_ne_zero.mpr hw.symm
  have hden : (ωr / ωp) ^ 2 - (w / ωp) ^ 2 ≠ 0 := by
    rw [show (ωr / ωp) ^ 2 - (w / ωp) ^ 2 = (ωr ^ 2 - w ^ 2) / ωp ^ 2 by field_simp [hωp.ne']]
    exact div_ne_zero hsub (pow_ne_zero 2 hωp.ne')
  rw [show dimensionlessBC (fun _ : Fin 1 ↦ p) (fun _ : Fin 1 ↦ ωr / ωp) (w / ωp) =
      (w ^ 4 - w ^ 2 * (ωp ^ 2 + ωr ^ 2 * (1 + p)) + ωp ^ 2 * ωr ^ 2) /
        (ωp ^ 2 * (ωr ^ 2 - w ^ 2)) by
      rw [dimensionlessBC_apply, Fin.sum_univ_one]; field_simp [hωp.ne', hden, hsub]; ring,
    div_eq_zero_iff, or_iff_left (mul_ne_zero (pow_ne_zero 2 hωp.ne') hsub),
    show w ^ 4 - w ^ 2 * (ωp ^ 2 + ωr ^ 2 * (1 + p)) + ωp ^ 2 * ωr ^ 2 =
      (w ^ 2 - singleModeFreqSqMinus ωp ωr p) * (w ^ 2 - singleModeFreqSqPlus ωp ωr p) by
      nlinarith [hsum, hprod], mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Effective modal capacitance `C_eff(w) = (1 / (2 * w)) * d/dw [w * B(w)]` (Eqs. 1314, 1425). -/
def fosterEffectiveCapacitance {N : ℕ} (CSigma : ℝ) (C ω : Fin N → ℝ) (w : ℝ) : ℝ :=
  (1 / (2 * w)) * deriv (fun t ↦ t * fosterSusceptance CSigma C ω t) w
theorem fosterEffectiveCapacitance_def {N : ℕ} (CSigma : ℝ) (C ω : Fin N → ℝ) (w : ℝ) :
    fosterEffectiveCapacitance CSigma C ω w =
      (1 / (2 * w)) * deriv (fun t ↦ t * fosterSusceptance CSigma C ω t) w := rfl

/-- Exact derivative of `t ↦ t * fosterSusceptance CSigma C ω t` away from Foster poles. -/
theorem hasDerivAt_mul_fosterSusceptance {N : ℕ} (CSigma : ℝ) (C ω : Fin N → ℝ) {w : ℝ}
    (hw : ∀ k, w ^ 2 ≠ (ω k) ^ 2) :
    HasDerivAt (fun t ↦ t * fosterSusceptance CSigma C ω t)
      (2 * w * (CSigma + ∑ k : Fin N, C k * (ω k) ^ 4 / ((ω k) ^ 2 - w ^ 2) ^ 2)) w := by
  rw [show (fun t ↦ t * fosterSusceptance CSigma C ω t) =
      fun t ↦ t ^ 2 * CSigma + ∑ k : Fin N, t ^ 2 * C k * (ω k) ^ 2 / ((ω k) ^ 2 - t ^ 2) by
    ext t; rw [fosterSusceptance_apply, mul_add, Finset.mul_sum]; congr 1; · ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * w) w := by simpa using hasDerivAt_pow 2 w
  convert (hsq.mul_const CSigma).add (HasDerivAt.fun_sum fun k _ ↦
    ((hsq.mul_const (C k)).mul_const ((ω k) ^ 2)).div
      (hsq.const_sub ((ω k) ^ 2)) (sub_ne_zero.mpr (hw k).symm)) using 1
  rw [mul_add, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Closed-form Foster effective capacitance `C_eff(w) = C_Σ + ∑ C_k ω_k^4 / (ω_k^2 - w^2)^2`. -/
theorem fosterEffectiveCapacitance_eq {N : ℕ} (CSigma : ℝ) (C ω : Fin N → ℝ) {w : ℝ}
    (hw0 : w ≠ 0) (hw : ∀ k, w ^ 2 ≠ (ω k) ^ 2) :
    fosterEffectiveCapacitance CSigma C ω w =
      CSigma + ∑ k : Fin N, C k * (ω k) ^ 4 / ((ω k) ^ 2 - w ^ 2) ^ 2 := by
  rw [fosterEffectiveCapacitance_def, (hasDerivAt_mul_fosterSusceptance CSigma C ω hw).deriv]
  field_simp [hw0]

/-- Lower bound `C_Σ ≤ C_eff(w)` and strict positivity `0 < C_eff(w)` away from poles. -/
theorem fosterEffectiveCapacitance_pos {N : ℕ} {CSigma : ℝ} {C ω : Fin N → ℝ}
    (hCSigma : 0 < CSigma) (hC : ∀ k, 0 ≤ C k) {w : ℝ} (hw0 : w ≠ 0)
    (hw : ∀ k, w ^ 2 ≠ (ω k) ^ 2) : CSigma ≤ fosterEffectiveCapacitance CSigma C ω w ∧
      0 < fosterEffectiveCapacitance CSigma C ω w := by
  rw [fosterEffectiveCapacitance_eq CSigma C ω hw0 hw]
  have : 0 ≤ ∑ k : Fin N, C k * (ω k) ^ 4 / ((ω k) ^ 2 - w ^ 2) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ by positivity [hC k]
  exact ⟨by linarith, by linarith⟩

/-! ### Section 4: Multi-Mode Lossy Admittance and Purcell Interference -/

/-- Multi-mode lossy Foster admittance with mode decay rates `κ` (Eq. (1996)). -/
def lossyFosterAdmittance {M : ℕ} (CSigma : ℝ) (C ω κ : Fin M → ℝ) (s : ℂ) : ℂ :=
  s * (CSigma : ℂ) +
    ∑ k : Fin M, s * (C k : ℂ) * (ω k : ℂ) ^ 2 / (s ^ 2 + s * (κ k : ℂ) + (ω k : ℂ) ^ 2)
@[simp] theorem lossyFosterAdmittance_apply {M : ℕ} (CSigma : ℝ) (C ω κ : Fin M → ℝ) (s : ℂ) :
    lossyFosterAdmittance CSigma C ω κ s = s * (CSigma : ℂ) +
      ∑ k : Fin M, s * (C k : ℂ) * (ω k : ℂ) ^ 2 / (s ^ 2 + s * (κ k : ℂ) + (ω k : ℂ) ^ 2) := rfl

/-- Exact multi-mode lossy conductance formula `G(w) = Re[Y(I * w)]` (Eq. (2003)). -/
theorem lossyFosterAdmittance_re_I_mul {M : ℕ} (CSigma : ℝ) (C ω κ : Fin M → ℝ) (w : ℝ) :
    (lossyFosterAdmittance CSigma C ω κ (Complex.I * (w : ℂ))).re =
      ∑ k : Fin M,
        w ^ 2 * C k * (ω k) ^ 2 * κ k / (((ω k) ^ 2 - w ^ 2) ^ 2 + w ^ 2 * (κ k) ^ 2) := by
  rw [lossyFosterAdmittance_apply, Complex.add_re, Complex.re_sum,
    show (Complex.I * (w : ℂ) * (CSigma : ℂ)).re = 0 by simp [Complex.mul_re], zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set z : ℂ := (Complex.I * (w : ℂ)) ^ 2 + Complex.I * (w : ℂ) * (κ k : ℂ) + (ω k : ℂ) ^ 2
  rw [div_eq_mul_inv, Complex.mul_re,
    show (Complex.I * (w : ℂ) * (C k : ℂ) * (ω k : ℂ) ^ 2).re = 0 by
      simp [sq, Complex.mul_re, Complex.mul_im],
    show (Complex.I * (w : ℂ) * (C k : ℂ) * (ω k : ℂ) ^ 2).im = w * C k * (ω k) ^ 2 by
      simp [sq, Complex.mul_re, Complex.mul_im], zero_mul, zero_sub, Complex.inv_im,
    Complex.normSq_apply, show z.re = (ω k) ^ 2 - w ^ 2 by
      dsimp [z]; simp [sq, Complex.mul_re, Complex.mul_im]; ring,
    show z.im = w * κ k by dsimp [z]; simp [sq, Complex.mul_re, Complex.mul_im]]; ring

/-- Without inter-mode coupling, `Re[Y(I * w)] > 0` for all `w ≠ 0`. -/
theorem lossyFosterConductance_pos {M : ℕ} (hM : 1 ≤ M) (CSigma : ℝ) {C ω κ : Fin M → ℝ}
    (hC : ∀ k, 0 < C k) (hω : ∀ k, 0 < ω k) (hκ : ∀ k, 0 < κ k) {w : ℝ} (hw : w ≠ 0) :
    0 < (lossyFosterAdmittance CSigma C ω κ (Complex.I * (w : ℂ))).re := by
  rw [lossyFosterAdmittance_re_I_mul]
  exact Finset.sum_pos (fun k _ ↦ div_pos (by positivity [sq_pos_of_ne_zero hw, hC k, hω k, hκ k])
    (add_pos_of_nonneg_of_pos (sq_nonneg _)
      (mul_pos (sq_pos_of_ne_zero hw) (sq_pos_of_pos (hκ k))))) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩

/-- Second-order perturbative qubit self-energy `Σ^(2)` (Eq. (2067)). -/
def selfEnergy2 {M : ℕ} (g Δ κ : Fin M → ℝ) : ℂ :=
  ∑ k : Fin M, (g k : ℂ) ^ 2 / ((Δ k : ℂ) + Complex.I * ((κ k / 2 : ℝ) : ℂ))
theorem selfEnergy2_def {M : ℕ} (g Δ κ : Fin M → ℝ) : selfEnergy2 g Δ κ =
    ∑ k : Fin M, (g k : ℂ) ^ 2 / ((Δ k : ℂ) + Complex.I * ((κ k / 2 : ℝ) : ℂ)) := rfl
/-- Third-order perturbative inter-mode interference self-energy `Σ^(3)` (Eq. (2079)). -/
def selfEnergy3 {M : ℕ} (g Δ κ : Fin M → ℝ) (J Φ : Fin M → Fin M → ℝ) : ℂ :=
  ∑ k : Fin M, ∑ l ∈ Finset.Ioi k, ((2 * g k * g l * J k l * Real.cos (Φ k l) : ℝ) : ℂ) /
    (((Δ k : ℂ) + Complex.I * ((κ k / 2 : ℝ) : ℂ)) *
      ((Δ l : ℂ) + Complex.I * ((κ l / 2 : ℝ) : ℂ)))
theorem selfEnergy3_def {M : ℕ} (g Δ κ : Fin M → ℝ) (J Φ : Fin M → Fin M → ℝ) :
    selfEnergy3 g Δ κ J Φ = ∑ k : Fin M, ∑ l ∈ Finset.Ioi k,
      ((2 * g k * g l * J k l * Real.cos (Φ k l) : ℝ) : ℂ) /
        (((Δ k : ℂ) + Complex.I * ((κ k / 2 : ℝ) : ℂ)) *
          ((Δ l : ℂ) + Complex.I * ((κ l / 2 : ℝ) : ℂ))) := rfl
/-- Single-mode direct Purcell decay rate `g^2 * κ / (Δ^2 + (κ / 2)^2)` (Eqs. 1984, 2072). -/
def purcellDirectRate (g Δ κ : ℝ) : ℝ := g ^ 2 * κ / (Δ ^ 2 + (κ / 2) ^ 2)
theorem purcellDirectRate_def (g Δ κ : ℝ) :
    purcellDirectRate g Δ κ = g ^ 2 * κ / (Δ ^ 2 + (κ / 2) ^ 2) := rfl
/-- Pairwise multi-mode Purcell interference decay-rate term `Γ_{kl}^{int}` (Eq. (2084)). -/
def purcellInterferenceRate (g₁ g₂ Δ₁ Δ₂ κ₁ κ₂ J Φ : ℝ) : ℝ :=
  2 * (κ₁ * Δ₂ + κ₂ * Δ₁) * g₁ * g₂ * J * Real.cos Φ /
    ((Δ₁ ^ 2 + (κ₁ / 2) ^ 2) * (Δ₂ ^ 2 + (κ₂ / 2) ^ 2))
theorem purcellInterferenceRate_def (g₁ g₂ Δ₁ Δ₂ κ₁ κ₂ J Φ : ℝ) :
    purcellInterferenceRate g₁ g₂ Δ₁ Δ₂ κ₁ κ₂ J Φ =
      2 * (κ₁ * Δ₂ + κ₂ * Δ₁) * g₁ * g₂ * J * Real.cos Φ /
        ((Δ₁ ^ 2 + (κ₁ / 2) ^ 2) * (Δ₂ ^ 2 + (κ₂ / 2) ^ 2)) := rfl
/-- Effective perturbative Purcell decay rate `Γ_eff = -2 * Im[Σ^(2) + Σ^(3)]` (Eq. (2091)). -/
def purcellEffectiveRate {M : ℕ} (g Δ κ : Fin M → ℝ) (J Φ : Fin M → Fin M → ℝ) : ℝ :=
  -2 * (selfEnergy2 g Δ κ + selfEnergy3 g Δ κ J Φ).im
theorem purcellEffectiveRate_def {M : ℕ} (g Δ κ : Fin M → ℝ) (J Φ : Fin M → Fin M → ℝ) :
    purcellEffectiveRate g Δ κ J Φ = -2 * (selfEnergy2 g Δ κ + selfEnergy3 g Δ κ J Φ).im := rfl

/-- Exact direct Purcell decay rate `-2 * Im[Σ^(2)]` (Eq. (2072)). -/
theorem neg_two_mul_im_selfEnergy2 {M : ℕ} (g Δ κ : Fin M → ℝ) :
    -2 * (selfEnergy2 g Δ κ).im = ∑ k : Fin M, purcellDirectRate (g k) (Δ k) (κ k) := by
  rw [selfEnergy2_def, Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set z : ℂ := (Δ k : ℂ) + Complex.I * ((κ k / 2 : ℝ) : ℂ)
  rw [show (g k : ℂ) ^ 2 = (((g k) ^ 2 : ℝ) : ℂ) by push_cast; rfl, div_eq_mul_inv,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.inv_im,
    Complex.normSq_apply, show z.re = Δ k by dsimp [z]; simp,
    show z.im = κ k / 2 by dsimp [z]; simp, purcellDirectRate_def]; ring

/-- Exact inter-mode interference decay rate `-2 * Im[Σ^(3)]` (Eq. (2084)). -/
theorem neg_two_mul_im_selfEnergy3 {M : ℕ} (g Δ κ : Fin M → ℝ) (J Φ : Fin M → Fin M → ℝ) :
    -2 * (selfEnergy3 g Δ κ J Φ).im = ∑ k : Fin M, ∑ l ∈ Finset.Ioi k,
      purcellInterferenceRate (g k) (g l) (Δ k) (Δ l) (κ k) (κ l) (J k l) (Φ k l) := by
  rw [selfEnergy3_def, Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  set z₁ : ℂ := (Δ k : ℂ) + Complex.I * ((κ k / 2 : ℝ) : ℂ)
  set z₂ : ℂ := (Δ l : ℂ) + Complex.I * ((κ l / 2 : ℝ) : ℂ)
  rw [div_eq_mul_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.inv_im, Complex.mul_im, map_mul, Complex.normSq_apply, Complex.normSq_apply,
    show z₁.re = Δ k by dsimp [z₁]; simp, show z₁.im = κ k / 2 by dsimp [z₁]; simp,
    show z₂.re = Δ l by dsimp [z₂]; simp, show z₂.im = κ l / 2 by dsimp [z₂]; simp,
    purcellInterferenceRate_def]; ring

/-- Decomposition of `purcellEffectiveRate` into direct and interference sums (Eq. (2091)). -/
theorem purcellEffectiveRate_eq {M : ℕ} (g Δ κ : Fin M → ℝ) (J Φ : Fin M → Fin M → ℝ) :
    purcellEffectiveRate g Δ κ J Φ = (∑ k : Fin M, purcellDirectRate (g k) (Δ k) (κ k)) +
      ∑ k : Fin M, ∑ l ∈ Finset.Ioi k,
        purcellInterferenceRate (g k) (g l) (Δ k) (Δ l) (κ k) (κ l) (J k l) (Φ k l) := by
  rw [purcellEffectiveRate_def, Complex.add_im, mul_add, neg_two_mul_im_selfEnergy2,
    neg_two_mul_im_selfEnergy3]

/-- Destructive interference sign criterion (Sec. 8.5): `Γ_{kl}^{int} < 0` iff
`(κ_k * Δ_l + κ_l * Δ_k) * cos(Φ_{kl}) < 0`. -/
theorem purcellInterferenceRate_neg_iff {g₁ g₂ Δ₁ Δ₂ κ₁ κ₂ J Φ : ℝ}
    (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hJ : 0 < J) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) :
    purcellInterferenceRate g₁ g₂ Δ₁ Δ₂ κ₁ κ₂ J Φ < 0 ↔
      (κ₁ * Δ₂ + κ₂ * Δ₁) * Real.cos Φ < 0 := by
  rw [purcellInterferenceRate_def, div_lt_iff₀ (by positivity), zero_mul,
    show 2 * (κ₁ * Δ₂ + κ₂ * Δ₁) * g₁ * g₂ * J * Real.cos Φ =
      (2 * g₁ * g₂ * J) * ((κ₁ * Δ₂ + κ₂ * Δ₁) * Real.cos Φ) by ring]
  have : 0 < 2 * g₁ * g₂ * J := by positivity
  exact ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩

/-- Complete two-mode Purcell suppression witness: `Γ_eff = 0` with `J 0 1 > 0` and
`-2 * Im[Σ^(2)] > 0`. -/
theorem exists_complete_purcell_suppression :
    ∃ (g Δ κ : Fin 2 → ℝ) (J Φ : Fin 2 → Fin 2 → ℝ), (∀ k, 0 < g k ∧ 0 < κ k) ∧ 0 < J 0 1 ∧
      0 < -2 * (selfEnergy2 g Δ κ).im ∧ purcellEffectiveRate g Δ κ J Φ = 0 := by
  let g : Fin 2 → ℝ := ![1, 1]; let Δ : Fin 2 → ℝ := ![1, -1]; let κ : Fin 2 → ℝ := ![4, 2]
  let J : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 9 / 2; let Φ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
  refine ⟨g, Δ, κ, J, Φ, fun k ↦ by fin_cases k <;> norm_num [g, κ], by norm_num [J], ?_, ?_⟩
  · rw [neg_two_mul_im_selfEnergy2, Fin.sum_univ_two]; norm_num [purcellDirectRate_def, g, Δ, κ]
  · rw [purcellEffectiveRate_eq, Fin.sum_univ_two, Fin.sum_univ_two,
      show Finset.Ioi (0 : Fin 2) = {1} by decide, show Finset.Ioi (1 : Fin 2) = ∅ by decide,
      Finset.sum_singleton, Finset.sum_empty]
    norm_num [purcellDirectRate_def, purcellInterferenceRate_def, g, Δ, κ, J, Φ]

/-! ### Section 5: Spin-Boson Coupling and Decay-Rate Identities -/

/-- Superconducting resistance quantum `R_Q = (2 * π * ℏ) / (2 * e)^2`. -/
def resistanceQuantum (hbar e : ℝ) : ℝ := (2 * Real.pi * hbar) / (2 * e) ^ 2
theorem resistanceQuantum_def (hbar e : ℝ) :
    resistanceQuantum hbar e = (2 * Real.pi * hbar) / (2 * e) ^ 2 := rfl
/-- Zero-temperature phase noise spectral density `S_φ(ω) = 8 * e^2 * Z_0 / (ℏ * ω)`. -/
def phaseNoiseSpectralDensity (hbar e Z0 ω : ℝ) : ℝ := 8 * e ^ 2 * Z0 / (hbar * ω)
theorem phaseNoiseSpectralDensity_def (hbar e Z0 ω : ℝ) :
    phaseNoiseSpectralDensity hbar e Z0 ω = 8 * e ^ 2 * Z0 / (hbar * ω) := rfl
/-- Dimensionless spin-boson coupling `α_SB = (R_Q / (4 * π^2 * Z_0)) * |φ_β|^2` (Eq. (2648)). -/
def spinBosonCoupling (hbar e Z0 phiBetaSq : ℝ) : ℝ :=
  (resistanceQuantum hbar e / (4 * Real.pi ^ 2 * Z0)) * phiBetaSq
theorem spinBosonCoupling_def (hbar e Z0 phiBetaSq : ℝ) : spinBosonCoupling hbar e Z0 phiBetaSq =
    (resistanceQuantum hbar e / (4 * Real.pi ^ 2 * Z0)) * phiBetaSq := rfl
/-- Fermi's golden rule decay rate `Γ_1` for transmission-line phase noise (Eq. (2641)). -/
def spinBosonDecayRateFGR (hbar e Z0 EJbeta Δ phi01Sq : ℝ) : ℝ :=
  (EJbeta ^ 2 / hbar ^ 2) * phi01Sq * phaseNoiseSpectralDensity hbar e Z0 Δ
theorem spinBosonDecayRateFGR_def (hbar e Z0 EJbeta Δ phi01Sq : ℝ) :
    spinBosonDecayRateFGR hbar e Z0 EJbeta Δ phi01Sq =
      (EJbeta ^ 2 / hbar ^ 2) * phi01Sq * phaseNoiseSpectralDensity hbar e Z0 Δ := rfl

/-- Derivation of `phaseNoiseSpectralDensity` from `S_V(ω) = 2 * ℏ * ω * Z_0` (Eq. (2636)). -/
theorem phaseNoiseSpectralDensity_eq {hbar e Z0 ω : ℝ} (hhbar : hbar ≠ 0) (hω : ω ≠ 0) :
    (2 * e / (hbar * ω)) ^ 2 * (2 * hbar * ω * Z0) = phaseNoiseSpectralDensity hbar e Z0 ω := by
  rw [phaseNoiseSpectralDensity_def]; field_simp [hhbar, hω]; ring

/-- Dimensional identity connecting Eq. (2641) to `Γ_1 / Δ = 2 * π * α_SB` (Eqs. 2648, 2653). -/
theorem spinBosonDecayRateFGR_div_eq {hbar e Z0 EJbeta Δ phi01Sq : ℝ}
    (hhbar : hbar ≠ 0) (he : e ≠ 0) (hZ0 : Z0 ≠ 0) (hΔ : Δ ≠ 0) :
    let RQ : ℝ := resistanceQuantum hbar e
    let phiBetaSq : ℝ := (8 * Real.pi ^ 2 * Z0 ^ 2 / RQ ^ 2) * (EJbeta / (hbar * Δ)) ^ 2 * phi01Sq
    spinBosonDecayRateFGR hbar e Z0 EJbeta Δ phi01Sq / Δ =
      2 * Real.pi * spinBosonCoupling hbar e Z0 phiBetaSq := by
  intro RQ phiBetaSq
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [spinBosonDecayRateFGR_def, phaseNoiseSpectralDensity_def, spinBosonCoupling_def]
  dsimp [phiBetaSq, RQ]; rw [resistanceQuantum_def]; field_simp [hhbar, he, hZ0, hΔ, hpi]; ring

/-- Extraction of `α_SB` and `2 * π * α_SB` from the admittance pole residue `R_Δ` (Eq. 2676). -/
theorem spinBosonCoupling_of_residue {hbar e Z0 Δ RΔ : ℝ}
    (hhbar : hbar ≠ 0) (he : e ≠ 0) (hZ0 : Z0 ≠ 0) (hΔ : Δ ≠ 0) :
    let RQ : ℝ := resistanceQuantum hbar e
    let phiBetaSq : ℝ := (4 * Real.pi ^ 2 * Z0 / RQ) * (RΔ / (2 * Δ))
    spinBosonCoupling hbar e Z0 phiBetaSq = RΔ / (2 * Δ) ∧
      2 * Real.pi * spinBosonCoupling hbar e Z0 phiBetaSq = Real.pi * RΔ / Δ := by
  intro RQ phiBetaSq
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hRQ : resistanceQuantum hbar e ≠ 0 := by
    rw [resistanceQuantum_def]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hhbar)
      (pow_ne_zero 2 (mul_ne_zero two_ne_zero he))
  have h1 : spinBosonCoupling hbar e Z0 phiBetaSq = RΔ / (2 * Δ) := by
    rw [spinBosonCoupling_def]; dsimp [phiBetaSq, RQ]; field_simp [hpi, hZ0, hRQ, hΔ]
  exact ⟨h1, by rw [h1]; field_simp [hΔ]⟩

end

end Papers.arxiv_2601_04407
