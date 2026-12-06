/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz Siedentop, "On Csanyi's and Arias'
   Functional for Ground States Energy of Multi-Particle Fermion Systems: Asymptotics",
   arXiv:2603.15301 (v1), https://arxiv.org/abs/2603.15301. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.LiebThirring.AtomicAsymptotics
public import PaperLib.Analysis.LiebThirring.CoulombBallIdentity
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2603_15301.Sandwich

import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Large-$Z$ Ground State Asymptotics for the Csányi–Arias Functional

This module combines the sandwich bounds established in `Papers.arxiv_2603_15301.Sandwich` with
the atomic asymptotic theorems in `PaperLib.Analysis.LiebThirring.AtomicAsymptotics` (Siedentop
2009/2014 proved unconditionally under standard Lean axioms, together with Fefferman–Seco
1990/1994 and Bach 1993 derived from the published external megatheorem
`PaperLib.LiebThirring.feffermanSeco_atomic_thirdOrder_bounds`) to derive the third-order
asymptotic expansion (Equation (18)):
$$E_{\mathrm{Q}}(2, Z) = E_{\mathrm{CA}}(2, Z) + o(Z^{5/3})
  = e_{\mathrm{TF}} Z^{7/3} + \frac{1}{2} Z^2 - c_{\mathrm{S}} Z^{5/3} + o(Z^{5/3}).$$

In addition, under standard Lean axioms alone (`propext`, `Classical.choice`, `Quot.sound`), this
module establishes $E_{\mathrm{CA}}(q, Z) - E_{\mathrm{HF}}(q, Z) = o(Z^{5/3})$, exact vacuum
evaluations at $Z = 0$, the unconditional $O(Z^3)$ difference bound
$E_{\mathrm{CA}}(q, Z) - E_{\mathrm{HF}}(q, Z) = O(Z^3)$, and a concrete counterexample
(`errata_feffermanDeLaLlave_repeated_arg_diverges`) showing divergence of the repeated-argument
Fefferman–de la Llave integrand printed at `ca.tex:189` contrasted with the repaired kernel.

## Main declarations

All declarations below are in `namespace Papers.arxiv_2603_15301`:

* Depending on the `PaperLib` megatheorem
  `PaperLib.LiebThirring.feffermanSeco_atomic_thirdOrder_bounds`:
  `atomicGroundStateEnergy_sub_csanyiAriasGroundStateEnergy_isLittleO`,
  `csanyiAriasGroundStateEnergy_asymptotics`,
  `csanyiArias_main_asymptotic_formula`.
* Under standard Lean axioms alone:
  `csanyiAriasGroundStateEnergy_sub_hartreeFockGroundStateEnergy_isLittleO`,
  `atomicGroundStateEnergy_sub_csanyiAriasGroundStateEnergy_zero`,
  `csanyiAriasGroundStateEnergy_sub_hartreeFockGroundStateEnergy_zero`,
  `csanyiAriasGroundStateEnergy_sub_hartreeFockGroundStateEnergy_isBigO_cube`,
  `errata_feffermanDeLaLlave_repeated_arg_diverges`.

## Source correspondence

Corresponds to `ca.tex` (`arXiv:2603.15301v1`):
* `ca.tex:247-297` (Equations (16)–(21)) — main asymptotic comparison and expansion.
* `ca.tex:185-198` (Equations (8)–(9)) — repeated-argument discrepancy disproof and
  repaired unit-separation witness.

## Formalization notes

* `ca.tex:189` prints $B_{r,\mathbf{z}}(\mathbf{x}) B_{r,\mathbf{z}}(\mathbf{x})$ instead of
  $B_{r,\mathbf{z}}(\mathbf{x}) B_{r,\mathbf{z}}(\mathbf{y})$ in Equation (8),
  causing the repeated-argument integral to diverge on $(0, \infty)$ for every
  $\mathbf{x}, \mathbf{y} \in \mathbb{R}^3$; disproved explicitly in
  `errata_feffermanDeLaLlave_repeated_arg_diverges`.
* `ca.tex:191` prose refers to $B_{r,\mathbf{z}}$ as the "unit ball" before lines 192–198 define it
  as the open ball of radius $r$ centered at $\mathbf{z}$ (`LiebThirring.ballIndicator`).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_15301

open Asymptotics Filter LiebThirring MeasureTheory Set
open scoped ENNReal

/-! ### 1. Large-$Z$ Csányi–Arias Asymptotics (Equation (18)) -/

section LargeZAsymptotics

/-- For every fixed spin multiplicity $q \ge 1$, the neutral quantum ground state energy and
Csányi–Arias ground state energy agree to $o(Z^{5/3})$ as $Z \to \infty$:
$$E_{\mathrm{Q}}(q, Z) - E_{\mathrm{CA}}(q, Z) = o(Z^{5/3}).$$ -/
theorem atomicGroundStateEnergy_sub_csanyiAriasGroundStateEnergy_isLittleO
    {q : ℕ} (hq : 1 ≤ q) :
    (fun Z : ℕ ↦ atomicGroundStateEnergy q Z - csanyiAriasGroundStateEnergy q Z) =o[atTop]
      fun Z : ℕ ↦ (Z : ℝ) ^ (5 / 3 : ℝ) :=
  isLittleO_of_sandwiched_muller_hartreeFock hq (csanyiAriasGroundStateEnergy_sandwich q)

/-- For every fixed spin multiplicity $q \ge 1$, the neutral Csányi–Arias and Hartree–Fock ground
state energies agree to $o(Z^{5/3})$ as $Z \to \infty$:
$$E_{\mathrm{CA}}(q, Z) - E_{\mathrm{HF}}(q, Z) = o(Z^{5/3}).$$ -/
theorem csanyiAriasGroundStateEnergy_sub_hartreeFockGroundStateEnergy_isLittleO
    {q : ℕ} (hq : 1 ≤ q) :
    (fun Z : ℕ ↦ csanyiAriasGroundStateEnergy q Z - hartreeFockGroundStateEnergy q Z) =o[atTop]
      fun Z : ℕ ↦ (Z : ℝ) ^ (5 / 3 : ℝ) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [(siedentop_muller_sub_hartreeFock_isLittleO hq).def hc] with Z hZ
  rcases csanyiAriasGroundStateEnergy_sandwich q Z with ⟨hlow, hupp⟩
  have hneg1 : csanyiAriasGroundStateEnergy q Z - hartreeFockGroundStateEnergy q Z ≤ 0 :=
    sub_nonpos.mpr hupp
  have hneg2 : mullerGroundStateEnergy q Z - hartreeFockGroundStateEnergy q Z ≤
      csanyiAriasGroundStateEnergy q Z - hartreeFockGroundStateEnergy q Z :=
    sub_le_sub_right hlow _
  have hnorm : ‖csanyiAriasGroundStateEnergy q Z - hartreeFockGroundStateEnergy q Z‖ ≤
      ‖mullerGroundStateEnergy q Z - hartreeFockGroundStateEnergy q Z‖ := by
    rw [Real.norm_of_nonpos hneg1, Real.norm_of_nonpos (hneg2.trans hneg1)]
    linarith
  exact hnorm.trans hZ

/-- **Third-order asymptotic expansion of the Csányi–Arias ground state energy** (`q = 2`):
$$E_{\mathrm{CA}}(2, Z) = e_{\mathrm{TF}} Z^{7/3} + \frac{1}{2} Z^2 - c_{\mathrm{S}} Z^{5/3} +
  o(Z^{5/3}) \qquad (Z \to \infty).$$ -/
theorem csanyiAriasGroundStateEnergy_asymptotics :
    (fun Z : ℕ ↦ csanyiAriasGroundStateEnergy 2 Z -
      (thomasFermiHydrogenEnergy * (Z : ℝ) ^ (7 / 3 : ℝ) +
        (1 / 2 : ℝ) * (Z : ℝ) ^ 2 - schwingerConst * (Z : ℝ) ^ (5 / 3 : ℝ))) =o[atTop]
      fun Z : ℕ ↦ (Z : ℝ) ^ (5 / 3 : ℝ) := by
  have h := feffermanSeco_atomicGroundState_asymptotics.sub
    (atomicGroundStateEnergy_sub_csanyiAriasGroundStateEnergy_isLittleO (q := 2) (by decide))
  refine h.congr_left fun Z ↦ ?_
  ring

/-- **Main asymptotic theorem** (Equation (18)): for spin-$1/2$ neutral atoms ($q = 2$),
$$E_{\mathrm{Q}}(2, Z) = E_{\mathrm{CA}}(2, Z) + o(Z^{5/3})
  = e_{\mathrm{TF}} Z^{7/3} + \frac{1}{2} Z^2 - c_{\mathrm{S}} Z^{5/3} + o(Z^{5/3}).$$ -/
theorem csanyiArias_main_asymptotic_formula :
    ((fun Z : ℕ ↦ atomicGroundStateEnergy 2 Z - csanyiAriasGroundStateEnergy 2 Z) =o[atTop]
        fun Z : ℕ ↦ (Z : ℝ) ^ (5 / 3 : ℝ)) ∧
      ((fun Z : ℕ ↦ csanyiAriasGroundStateEnergy 2 Z -
        (thomasFermiHydrogenEnergy * (Z : ℝ) ^ (7 / 3 : ℝ) +
          (1 / 2 : ℝ) * (Z : ℝ) ^ 2 - schwingerConst * (Z : ℝ) ^ (5 / 3 : ℝ))) =o[atTop]
        fun Z : ℕ ↦ (Z : ℝ) ^ (5 / 3 : ℝ)) ∧
      ((fun Z : ℕ ↦ atomicGroundStateEnergy 2 Z -
        (thomasFermiHydrogenEnergy * (Z : ℝ) ^ (7 / 3 : ℝ) +
          (1 / 2 : ℝ) * (Z : ℝ) ^ 2 - schwingerConst * (Z : ℝ) ^ (5 / 3 : ℝ))) =o[atTop]
        fun Z : ℕ ↦ (Z : ℝ) ^ (5 / 3 : ℝ)) :=
  ⟨atomicGroundStateEnergy_sub_csanyiAriasGroundStateEnergy_isLittleO (q := 2) (by decide),
    csanyiAriasGroundStateEnergy_asymptotics,
    feffermanSeco_atomicGroundState_asymptotics⟩

end LargeZAsymptotics

/-! ### 2. Unconditional Base Cases, Uniform $O(Z^3)$ Bound, and Printed Formula Discrepancy -/

section BaseCasesAndErrata

/-- Vacuum base case ($Z = 0$, proved under standard Lean axioms):
`atomicGroundStateEnergy q 0 - csanyiAriasGroundStateEnergy q 0 = 0`. -/
theorem atomicGroundStateEnergy_sub_csanyiAriasGroundStateEnergy_zero (q : ℕ) :
    atomicGroundStateEnergy q 0 - csanyiAriasGroundStateEnergy q 0 = 0 := by
  simp [atomicGroundStateEnergy_zero, csanyiAriasGroundStateEnergy_zero]

/-- Vacuum base case ($Z = 0$, proved under standard Lean axioms):
`csanyiAriasGroundStateEnergy q 0 - hartreeFockGroundStateEnergy q 0 = 0`. -/
theorem csanyiAriasGroundStateEnergy_sub_hartreeFockGroundStateEnergy_zero (q : ℕ) :
    csanyiAriasGroundStateEnergy q 0 - hartreeFockGroundStateEnergy q 0 = 0 := by
  simp [csanyiAriasGroundStateEnergy_zero, hartreeFockGroundStateEnergy_zero]

/-- Unconditional $O(Z^3)$ growth bound on the Csányi–Arias–Hartree–Fock energy difference
(proved under standard Lean axioms):
$$E_{\mathrm{CA}}(q, Z) - E_{\mathrm{HF}}(q, Z) = O(Z^3) \qquad (Z \to \infty).$$ -/
theorem csanyiAriasGroundStateEnergy_sub_hartreeFockGroundStateEnergy_isBigO_cube (q : ℕ) :
    (fun Z : ℕ ↦ csanyiAriasGroundStateEnergy q Z - hartreeFockGroundStateEnergy q Z) =O[atTop]
      fun Z : ℕ ↦ (Z : ℝ) ^ 3 := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨6, eventually_atTop.mpr ⟨1, fun Z hZ ↦ ?_⟩⟩
  have hZ1 : (1 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ
  have h0_le : csanyiAriasGroundStateEnergy q Z ≤ hartreeFockGroundStateEnergy q Z :=
    csanyiAriasGroundStateEnergy_le_hartreeFockGroundStateEnergy q Z
  have hhf_nonpos : hartreeFockGroundStateEnergy q Z ≤ 0 := hartreeFockGroundStateEnergy_nonpos q Z
  have hca_ge : -(4 * (Z : ℝ) ^ 2 + 2) * (Z : ℝ) ≤ csanyiAriasGroundStateEnergy q Z := by
    rw [csanyiAriasGroundStateEnergy_def]
    refine le_csInf ⟨0, 0, isParticleBoundedDensityMatrix_zero (Nat.cast_nonneg Z),
      csanyiAriasEnergy_zero_op _⟩ ?_
    rintro _ ⟨γ, hγ, rfl⟩
    exact csanyiAriasEnergy_ge_of_isParticleBoundedDensityMatrix (Nat.cast_nonneg Z) hγ
  have habs : ‖csanyiAriasGroundStateEnergy q Z - hartreeFockGroundStateEnergy q Z‖ ≤
      (4 * (Z : ℝ) ^ 2 + 2) * (Z : ℝ) := by
    rw [Real.norm_of_nonpos (sub_nonpos.mpr h0_le)]
    linarith
  have hcube : (4 * (Z : ℝ) ^ 2 + 2) * (Z : ℝ) ≤ 6 * ‖(Z : ℝ) ^ 3‖ := by
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [sq_nonneg ((Z : ℝ) - 1)]
  exact habs.trans hcube

/-- **Printed formula discrepancy disproof** (Equation (8), `ca.tex:189`, proved under standard
Lean axioms): `ca.tex:189` prints $B_{r,\mathbf{z}}(\mathbf{x}) B_{r,\mathbf{z}}(\mathbf{x})$ in
place of $B_{r,\mathbf{z}}(\mathbf{x}) B_{r,\mathbf{z}}(\mathbf{y})$. At $\mathbf{x} = 0$ and
$\mathbf{y} = (1, 0, 0) \in \mathbb{R}^3$ (where $\|\mathbf{x} - \mathbf{y}\|^{-1} = 1$):
1. the extended-real integral with repeated $\mathbf{x}$ diverges to $\infty \ne 1$;
2. the radial Bochner integrand fails to be integrable on $(0, \infty)$ and its totalized Bochner
   integral equals $0 \ne 1$;
3. replacing the second factor by $B_{r,\mathbf{z}}(\mathbf{y})$ restores exact equality to $1$
   in both the Bochner and extended-real formulations. -/
theorem errata_feffermanDeLaLlave_repeated_arg_diverges :
    let x : EuclideanSpace ℝ (Fin 3) := 0
    let y : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
    1 / ‖x - y‖ = 1 ∧
      ((ENNReal.ofReal Real.pi)⁻¹ *
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 / r ^ 5) *
          ∫⁻ z : EuclideanSpace ℝ (Fin 3),
            ENNReal.ofReal (ballIndicator r z x * ballIndicator r z x)) ≠ 1 ∧
      ¬ IntegrableOn
        (fun r : ℝ ↦ (1 / r ^ 5) *
          ∫ z : EuclideanSpace ℝ (Fin 3), ballIndicator r z x * ballIndicator r z x)
        (Set.Ioi (0 : ℝ)) ∧
      (1 / Real.pi) *
        (∫ r in Set.Ioi (0 : ℝ), (1 / r ^ 5) *
          ∫ z : EuclideanSpace ℝ (Fin 3), ballIndicator r z x * ballIndicator r z x) = 0 ∧
      (1 / Real.pi) *
        (∫ r in Set.Ioi (0 : ℝ), (1 / r ^ 5) *
          ∫ z : EuclideanSpace ℝ (Fin 3), ballIndicator r z x * ballIndicator r z y) = 1 ∧
      (ENNReal.ofReal Real.pi)⁻¹ *
        (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 / r ^ 5) *
          ∫⁻ z : EuclideanSpace ℝ (Fin 3),
            ENNReal.ofReal (ballIndicator r z x * ballIndicator r z y)) = 1 := by
  intro x y
  have hnorm : ‖x - y‖ = 1 := by
    dsimp only [x, y]
    rw [zero_sub, norm_neg]
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 0
  have henn_top :
      (ENNReal.ofReal Real.pi)⁻¹ *
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 / r ^ 5) *
          ∫⁻ z : EuclideanSpace ℝ (Fin 3),
            ENNReal.ofReal (ballIndicator r z x * ballIndicator r z x) = ∞ := by
    rw [lintegral_ballIndicator_self_eq_top,
      ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)]
  have hnot_int :
      ¬ IntegrableOn
        (fun r : ℝ ↦ (1 / r ^ 5) *
          ∫ z : EuclideanSpace ℝ (Fin 3), ballIndicator r z x * ballIndicator r z x)
        (Set.Ioi (0 : ℝ)) := by
    intro hint
    have hae : (fun r : ℝ ↦ ((4 / 3 : ℝ) * Real.pi)⁻¹ * ((1 / r ^ 5) *
        ∫ z : EuclideanSpace ℝ (Fin 3), ballIndicator r z x * ballIndicator r z x)) =ᵐ[
          volume.restrict (Set.Ioi (0 : ℝ))]
        fun r : ℝ ↦ r ^ (-2 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr_pos : 0 < r := hr
      have h2r : ‖x - x‖ < 2 * r := by rw [sub_self, norm_zero]; positivity
      rw [integral_ballIndicator_mul_eq hr_pos x x]
      split_ifs
      simp only [sub_self, norm_zero, zero_mul, sub_zero, zero_pow (by decide : 3 ≠ 0),
        zero_div, add_zero, Real.rpow_neg hr_pos.le,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      have hr_ne : r ≠ 0 := hr_pos.ne'
      field_simp
    exact not_integrableOn_Ioi_rpow (-2 : ℝ) ((hint.const_mul _).congr hae)
  have hboch_zero :
      (1 / Real.pi) *
        (∫ r in Set.Ioi (0 : ℝ), (1 / r ^ 5) *
          ∫ z : EuclideanSpace ℝ (Fin 3), ballIndicator r z x * ballIndicator r z x) = 0 := by
    rw [integral_undef hnot_int, mul_zero]
  have henn_one :
      (ENNReal.ofReal Real.pi)⁻¹ *
        (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 / r ^ 5) *
          ∫⁻ z : EuclideanSpace ℝ (Fin 3),
            ENNReal.ofReal (ballIndicator r z x * ballIndicator r z y)) = 1 := by
    rw [feffermanDeLaLlave_ennreal x y, ← ofReal_norm, hnorm, ENNReal.ofReal_one, inv_one]
  refine ⟨by rw [hnorm, div_one], ?_, hnot_int, hboch_zero, ?_, henn_one⟩
  · rw [henn_top]; exact ENNReal.top_ne_one
  · exact feffermanDeLaLlave_zero_single

end BaseCasesAndErrata

end Papers.arxiv_2603_15301

end
