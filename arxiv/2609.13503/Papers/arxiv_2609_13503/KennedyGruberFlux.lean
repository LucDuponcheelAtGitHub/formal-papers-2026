module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sai Shruthi Srinivasan, Siva Nadarajah, "A
   Kinetic Energy Preserving and Entropy Conserving Two-Point Flux for Multi-species
   Compressible Flow", arXiv:2609.13503 (v2), https://arxiv.org/abs/2609.13503v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13503.Thermodynamics

import Mathlib.Algebra.BigOperators.Fin

/-!
# Multi-Species Kennedy-Gruber Two-Point Flux and Remark 2

This module formalizes the Kennedy-Gruber multi-species two-point numerical flux
$\mathbf{f}^{\text{MS}_{\text{KG}}}$ and **Remark 2** from Section 1 (`introduction.tex:114-133`,
Eq. `\label{eq:ms-kg-flux}`) of Srinivasan and Nadarajah (`arXiv:2609.13503v2`), together with the
consistency errata analysis for the printed energy component and the full universal verification
of Remark 2 for both the verbatim printed flux (`msKgFlux`) and the consistent Kennedy-Gruber flux
(`msKgConsistentFlux`).

## Main declarations

* `msKgDensityFlux`, `msKgMomentumFlux`, `msKgEnergyFlux`, `msKgSpeciesFlux`, `msKgFlux`,
  `msKgFlux_symm`, `isSymmetricFlux_msKgFlux`, `satisfiesJamesonKEP_msKgFlux`,
  `tadmorShuffleResidual_msKgFlux_isothermal_uniform_vel`,
  `not_satisfiesTadmorShuffle_msKgFlux_of_isothermal_contact`,
  `not_satisfiesTadmorShuffle_msKgFlux_witness`, `remark_two_kg_kep_not_ec`: verbatim printed
  Eq. (16) Kennedy-Gruber flux and Remark 2.
* `msKgConsistentEnergyFlux`, `msKgConsistentFlux`, `msKgConsistentFlux_self`,
  `isConsistentFlux_msKgConsistentFlux`, `msKgConsistentFlux_symm`,
  `isSymmetricFlux_msKgConsistentFlux`, `satisfiesJamesonKEP_msKgConsistentFlux`,
  `tadmorShuffleResidual_msKgConsistentFlux_isothermal_uniform_vel`,
  `not_satisfiesTadmorShuffle_msKgConsistentFlux_of_isothermal_contact`,
  `not_satisfiesTadmorShuffle_msKgConsistentFlux_witness`,
  `remark_two_kgConsistent_kep_not_ec`: consistent Kennedy-Gruber flux repairing the printed
  Eq. (16) energy component, proving consistency, symmetry, universal Jameson KEP, and non-EC on
  isothermal contact waves for all `s : ℕ` and positive `r`.
* `msKgFlux_not_consistent_counterexample`: concrete 2-species counterexample showing that the
  verbatim printed Eq. (16) energy flux fails diagonal consistency while `msKgConsistentFlux` is
  consistent.

## Source correspondence

* `introduction.tex`:
  - `introduction.tex:114-133` (Remark 2, Eq. 16 `\label{eq:ms-kg-flux}`): `msKgFlux`,
    `msKgFlux_symm`, `satisfiesJamesonKEP_msKgFlux`, `not_satisfiesTadmorShuffle_msKgFlux_witness`,
    `remark_two_kg_kep_not_ec`, `msKgConsistentFlux`, `isConsistentFlux_msKgConsistentFlux`,
    `isSymmetricFlux_msKgConsistentFlux`, `satisfiesJamesonKEP_msKgConsistentFlux`,
    `remark_two_kgConsistent_kep_not_ec`, `msKgFlux_not_consistent_counterexample`.

## Formalization Notes

* `introduction.tex:125` (Eq. 16,
  Kennedy-Gruber energy flux `f_3`): The printed energy component
  `\overline{\rho}(\overline{e} + \overline{P})\overline{v}` omits the kinetic-energy contribution
  and multiplies `\overline{P}` by `\overline{\rho}`, failing diagonal consistency with the
  physical Euler flux `(\rho e + \frac{1}{2}\rho v^2 + P)v` on identical states
  (`msKgFlux_not_consistent_counterexample`). Replacing `f_3` by the standard Kennedy-Gruber
  energy flux `\overline{\rho}(\overline{e} + \frac{1}{2}(\bar{v})^2)\bar{v} + \overline{P}\bar{v}`
  (`msKgConsistentFlux`) restores diagonal consistency (`isConsistentFlux_msKgConsistentFlux`) and
  preserves symmetry (`isSymmetricFlux_msKgConsistentFlux`), universal Jameson KEP
  (`satisfiesJamesonKEP_msKgConsistentFlux`), and failure of Tadmor EC on isothermal contact waves
  (`remark_two_kgConsistent_kep_not_ec`).
-/

public section

namespace Papers.arxiv_2609_13503

open Real NumericalAnalysis.SummationByParts

/-! ### 1. Verbatim Kennedy-Gruber Multi-Species Flux $\mathbf{f}^{\text{MS}_{\text{KG}}}$ -/

/-- Total density flux $f_1 = \sum_{k=1}^{N_s} \overline{\rho_k} \bar{v}$ of the Kennedy-Gruber
multi-species flux (`introduction.tex:123`). -/
noncomputable def msKgDensityFlux {s : ℕ} (ρL : Fin (s + 1) → ℝ) (vL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR : ℝ) : ℝ :=
  ∑ k : Fin (s + 1), twoPointArith (ρL k) (ρR k) * twoPointArith vL vR

theorem msKgDensityFlux_def {s : ℕ} (ρL : Fin (s + 1) → ℝ) (vL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR : ℝ) : msKgDensityFlux ρL vL ρR vR =
      ∑ k : Fin (s + 1), twoPointArith (ρL k) (ρR k) * twoPointArith vL vR := by rfl

@[simp, grind =] theorem msKgDensityFlux_apply {s : ℕ} (ρL : Fin (s + 1) → ℝ) (vL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR : ℝ) : msKgDensityFlux ρL vL ρR vR =
      ∑ k : Fin (s + 1), twoPointArith (ρL k) (ρR k) * twoPointArith vL vR := by rfl

/-- Momentum flux $f_2 = \overline{P} + \bar{v} f_1$ of the Kennedy-Gruber multi-species flux
(`introduction.tex:124`). -/
noncomputable def msKgMomentumFlux {s : ℕ} (r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) : ℝ :=
  twoPointArith (pressure r ρL TL) (pressure r ρR TR) +
    twoPointArith vL vR * msKgDensityFlux ρL vL ρR vR

theorem msKgMomentumFlux_def {s : ℕ} (r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msKgMomentumFlux r ρL vL TL ρR vR TR = twoPointArith (pressure r ρL TL) (pressure r ρR TR) +
      twoPointArith vL vR * msKgDensityFlux ρL vL ρR vR := by rfl

@[simp, grind =] theorem msKgMomentumFlux_apply {s : ℕ} (r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msKgMomentumFlux r ρL vL TL ρR vR TR = twoPointArith (pressure r ρL TL) (pressure r ρR TR) +
      twoPointArith vL vR * msKgDensityFlux ρL vL ρR vR := by rfl

/-- Total energy flux $f_3 = \overline{\rho}(\overline{e} + \overline{P})\bar{v}$ of the
Kennedy-Gruber multi-species flux (`introduction.tex:125`). -/
noncomputable def msKgEnergyFlux {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) : ℝ :=
  twoPointArith (mixtureDensity ρL) (mixtureDensity ρR) *
    (twoPointArith (mixtureSpecificInternalEnergy e0 cv ρL TL)
      (mixtureSpecificInternalEnergy e0 cv ρR TR) +
      twoPointArith (pressure r ρL TL) (pressure r ρR TR)) * twoPointArith vL vR

theorem msKgEnergyFlux_def {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msKgEnergyFlux e0 cv r ρL vL TL ρR vR TR =
      twoPointArith (mixtureDensity ρL) (mixtureDensity ρR) *
        (twoPointArith (mixtureSpecificInternalEnergy e0 cv ρL TL)
          (mixtureSpecificInternalEnergy e0 cv ρR TR) +
          twoPointArith (pressure r ρL TL) (pressure r ρR TR)) * twoPointArith vL vR := by rfl

@[simp, grind =] theorem msKgEnergyFlux_apply {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msKgEnergyFlux e0 cv r ρL vL TL ρR vR TR =
      twoPointArith (mixtureDensity ρL) (mixtureDensity ρR) *
        (twoPointArith (mixtureSpecificInternalEnergy e0 cv ρL TL)
          (mixtureSpecificInternalEnergy e0 cv ρR TR) +
          twoPointArith (pressure r ρL TL) (pressure r ρR TR)) * twoPointArith vL vR := by rfl

/-- Species mass flux $f_{4,k} = \overline{\rho_k} \bar{v}$ for $k \in \{1, \dots, N_s - 1\}$ of
the Kennedy-Gruber multi-species flux (`introduction.tex:126-128`). -/
noncomputable def msKgSpeciesFlux {s : ℕ} (ρL : Fin (s + 1) → ℝ) (vL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR : ℝ) (k : Fin s) : ℝ :=
  twoPointArith (ρL k.castSucc) (ρR k.castSucc) * twoPointArith vL vR

theorem msKgSpeciesFlux_def {s : ℕ} (ρL : Fin (s + 1) → ℝ) (vL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR : ℝ) (k : Fin s) : msKgSpeciesFlux ρL vL ρR vR k =
      twoPointArith (ρL k.castSucc) (ρR k.castSucc) * twoPointArith vL vR := by rfl

@[simp, grind =] theorem msKgSpeciesFlux_apply {s : ℕ} (ρL : Fin (s + 1) → ℝ) (vL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR : ℝ) (k : Fin s) : msKgSpeciesFlux ρL vL ρR vR k =
      twoPointArith (ρL k.castSucc) (ρR k.castSucc) * twoPointArith vL vR := by rfl

/-- The verbatim Kennedy-Gruber multi-species two-point flux vector
$\mathbf{f}^{\text{MS}_{\text{KG}}}$ (`introduction.tex:119-131`). -/
noncomputable def msKgFlux {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) : Fin (s + 3) → ℝ :=
  msVec (msKgDensityFlux ρL vL ρR vR) (msKgMomentumFlux r ρL vL TL ρR vR TR)
    (msKgEnergyFlux e0 cv r ρL vL TL ρR vR TR) (msKgSpeciesFlux ρL vL ρR vR)

theorem msKgFlux_def {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msKgFlux e0 cv r ρL vL TL ρR vR TR =
      msVec (msKgDensityFlux ρL vL ρR vR) (msKgMomentumFlux r ρL vL TL ρR vR TR)
        (msKgEnergyFlux e0 cv r ρL vL TL ρR vR TR) (msKgSpeciesFlux ρL vL ρR vR) := by rfl

@[simp, grind =] theorem msKgFlux_zero {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msKgFlux e0 cv r ρL vL TL ρR vR TR 0 = msKgDensityFlux ρL vL ρR vR := by simp [msKgFlux_def]

@[simp, grind =] theorem msKgFlux_one {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msKgFlux e0 cv r ρL vL TL ρR vR TR 1 = msKgMomentumFlux r ρL vL TL ρR vR TR := by
  simp [msKgFlux_def]

@[simp, grind =] theorem msKgFlux_two {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msKgFlux e0 cv r ρL vL TL ρR vR TR 2 = msKgEnergyFlux e0 cv r ρL vL TL ρR vR TR := by
  simp [msKgFlux_def]

@[simp, grind =] theorem msKgFlux_species {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) (k : Fin s) :
    msKgFlux e0 cv r ρL vL TL ρR vR TR k.succ.succ.succ = msKgSpeciesFlux ρL vL ρR vR k := by
  simp [msKgFlux_def]

/-- Decomposition of the Kennedy-Gruber total density flux into the first `s` species fluxes and
the `Ns`-th species contribution. -/
theorem msKgDensityFlux_eq_sum_species_add_last {s : ℕ}
    (ρL : Fin (s + 1) → ℝ) (vL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR : ℝ) :
    msKgDensityFlux ρL vL ρR vR = (∑ k : Fin s, msKgSpeciesFlux ρL vL ρR vR k) +
      twoPointArith (ρL (Fin.last s)) (ρR (Fin.last s)) * twoPointArith vL vR := by
  rw [msKgDensityFlux_apply, Fin.sum_univ_castSucc]; rfl

/-! ### 2. Symmetry, Jameson KEP, and Non-EC of $\mathbf{f}^{\text{MS}_{\text{KG}}}$ -/

theorem msKgDensityFlux_symm {s : ℕ} (ρL : Fin (s + 1) → ℝ) (vL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR : ℝ) :
    msKgDensityFlux ρL vL ρR vR = msKgDensityFlux ρR vR ρL vL := by
  simp only [msKgDensityFlux_apply, twoPointArith_comm vL vR]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [twoPointArith_comm]

theorem msKgMomentumFlux_symm {s : ℕ} (r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msKgMomentumFlux r ρL vL TL ρR vR TR = msKgMomentumFlux r ρR vR TR ρL vL TL := by
  rw [msKgMomentumFlux_apply, msKgMomentumFlux_apply,
    twoPointArith_comm (pressure r ρL TL) (pressure r ρR TR),
    twoPointArith_comm vL vR, msKgDensityFlux_symm]

theorem msKgEnergyFlux_symm {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msKgEnergyFlux e0 cv r ρL vL TL ρR vR TR = msKgEnergyFlux e0 cv r ρR vR TR ρL vL TL := by
  rw [msKgEnergyFlux_apply, msKgEnergyFlux_apply,
    twoPointArith_comm (mixtureDensity ρL) (mixtureDensity ρR),
    twoPointArith_comm (mixtureSpecificInternalEnergy e0 cv ρL TL)
      (mixtureSpecificInternalEnergy e0 cv ρR TR),
    twoPointArith_comm (pressure r ρL TL) (pressure r ρR TR), twoPointArith_comm vL vR]

theorem msKgSpeciesFlux_symm {s : ℕ} (ρL : Fin (s + 1) → ℝ) (vL : ℝ)
    (ρR : Fin (s + 1) → ℝ) (vR : ℝ) (k : Fin s) :
    msKgSpeciesFlux ρL vL ρR vR k = msKgSpeciesFlux ρR vR ρL vL k := by
  rw [msKgSpeciesFlux_apply, msKgSpeciesFlux_apply, twoPointArith_comm (ρL k.castSucc),
    twoPointArith_comm vL vR]

/-- **Symmetry of the Kennedy-Gruber multi-species flux (`introduction.tex:119-131`)**:
Swapping the left and right states leaves `msKgFlux` invariant. -/
theorem msKgFlux_symm {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msKgFlux e0 cv r ρL vL TL ρR vR TR = msKgFlux e0 cv r ρR vR TR ρL vL TL := by
  rw [msKgFlux_def, msKgFlux_def, msVec_eq_iff]
  exact ⟨msKgDensityFlux_symm ρL vL ρR vR, msKgMomentumFlux_symm r ρL vL TL ρR vR TR,
    msKgEnergyFlux_symm e0 cv r ρL vL TL ρR vR TR, msKgSpeciesFlux_symm ρL vL ρR vR⟩

/-- `msKgFlux` is a symmetric two-point numerical flux on `admissiblePrimitiveStateSet s`. -/
theorem isSymmetricFlux_msKgFlux {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ) :
    IsSymmetricFlux (admissiblePrimitiveStateSet s)
      (fun qL qR ↦ msKgFlux e0 cv r qL.1 qL.2.1 qL.2.2 qR.1 qR.2.1 qR.2.2) :=
  fun qL _ qR _ ↦ msKgFlux_symm e0 cv r qL.1 qL.2.1 qL.2.2 qR.1 qR.2.1 qR.2.2

/-- **Jameson kinetic energy preservation of $\mathbf{f}^{\text{MS}_{\text{KG}}}$
(`introduction.tex:124`, `133`)**:
`msKgFlux` satisfies Jameson's KEP momentum condition $f_2 = \bar{v} f_1 + \overline{P}$
unconditionally for all left and right states. -/
theorem satisfiesJamesonKEP_msKgFlux {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    SatisfiesJamesonKEP r ρL vL TL ρR vR TR (msKgFlux e0 cv r ρL vL TL ρR vR TR) := by
  rw [satisfiesJamesonKEP_iff, msKgFlux_zero, msKgFlux_one, msKgMomentumFlux_apply, add_comm]

/-- Along an isothermal, uniform-velocity multi-species contact wave ($v_L = v_R = v$,
$T_L = T_R = T > 0$), any flux vector sharing the Kennedy-Gruber density, momentum, and species
mass components has Tadmor shuffle residual
$\sum_{k=1}^{N_s} r_k v [\rho_k] (\overline{\rho_k} / \rho_k^{\ln} - 1)$, independent of the
energy component $f_3$. -/
theorem tadmorShuffleResidual_kgFixed_isothermal_uniform_vel {s : ℕ}
    (e0 cv r : Fin (s + 1) → ℝ) {ρL ρR : Fin (s + 1) → ℝ} (v : ℝ) {T : ℝ}
    (hL : IsAdmissiblePrimitiveState ρL T) (hR : IsAdmissiblePrimitiveState ρR T) (f3 : ℝ) :
    tadmorShuffleResidual e0 cv r ρL v T ρR v T
        (msVec (msKgDensityFlux ρL v ρR v) (msKgMomentumFlux r ρL v T ρR v T)
          f3 (msKgSpeciesFlux ρL v ρR v)) =
      ∑ k : Fin (s + 1), r k * v * twoPointJump (ρL k) (ρR k) *
        (twoPointArith (ρL k) (ρR k) / Real.logMean (ρL k) (ρR k) - 1) := by
  rw [tadmorShuffleResidual_eq_chJump_expansion e0 cv r hL hR]
  simp only [twoPointJump_self, zero_mul, add_zero, mul_zero, Finset.sum_const_zero, sub_zero,
    twoPointArith_self]
  rw [msKgDensityFlux_eq_sum_species_add_last, Fin.sum_univ_castSucc]
  simp only [msKgSpeciesFlux_apply, twoPointArith_self, ← Finset.mul_sum]
  have hlast : twoPointJump (ρL (Fin.last s)) (ρR (Fin.last s)) *
      (r (Fin.last s) / Real.logMean (ρL (Fin.last s)) (ρR (Fin.last s)) *
        ((∑ k : Fin s, twoPointArith (ρL k.castSucc) (ρR k.castSucc) * v) +
          twoPointArith (ρL (Fin.last s)) (ρR (Fin.last s)) * v) -
        r (Fin.last s) / Real.logMean (ρL (Fin.last s)) (ρR (Fin.last s)) *
          ∑ k : Fin s, twoPointArith (ρL k.castSucc) (ρR k.castSucc) * v) -
      r (Fin.last s) * twoPointJump (ρL (Fin.last s)) (ρR (Fin.last s)) * v =
      r (Fin.last s) * v * twoPointJump (ρL (Fin.last s)) (ρR (Fin.last s)) *
        (twoPointArith (ρL (Fin.last s)) (ρR (Fin.last s)) /
          Real.logMean (ρL (Fin.last s)) (ρR (Fin.last s)) - 1) := by ring
  have hinit : (∑ k : Fin s, twoPointJump (ρL k.castSucc) (ρR k.castSucc) *
      (r k.castSucc / Real.logMean (ρL k.castSucc) (ρR k.castSucc)) *
      (twoPointArith (ρL k.castSucc) (ρR k.castSucc) * v)) -
      (∑ k : Fin s, r k.castSucc * twoPointJump (ρL k.castSucc) (ρR k.castSucc) * v) =
      ∑ k : Fin s, r k.castSucc * v * twoPointJump (ρL k.castSucc) (ρR k.castSucc) *
        (twoPointArith (ρL k.castSucc) (ρR k.castSucc) /
          Real.logMean (ρL k.castSucc) (ρR k.castSucc) - 1) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  linarith [hlast, hinit]

/-- Along an isothermal, uniform-velocity multi-species contact wave ($v_L = v_R = v$,
$T_L = T_R = T > 0$), the Tadmor shuffle residual of `msKgFlux` equals
$\sum_{k=1}^{N_s} r_k v [\rho_k] (\overline{\rho_k} / \rho_k^{\ln} - 1)$. -/
theorem tadmorShuffleResidual_msKgFlux_isothermal_uniform_vel {s : ℕ}
    (e0 cv r : Fin (s + 1) → ℝ) {ρL ρR : Fin (s + 1) → ℝ} (v : ℝ) {T : ℝ}
    (hL : IsAdmissiblePrimitiveState ρL T) (hR : IsAdmissiblePrimitiveState ρR T) :
    tadmorShuffleResidual e0 cv r ρL v T ρR v T (msKgFlux e0 cv r ρL v T ρR v T) =
      ∑ k : Fin (s + 1), r k * v * twoPointJump (ρL k) (ρR k) *
        (twoPointArith (ρL k) (ρR k) / Real.logMean (ρL k) (ρR k) - 1) :=
  tadmorShuffleResidual_kgFixed_isothermal_uniform_vel e0 cv r v hL hR _

private lemma isothermal_contact_sum_pos {s : ℕ} (r ρL ρR : Fin (s + 1) → ℝ) {v : ℝ}
    (hr : ∀ k : Fin (s + 1), 0 < r k) (hv : 0 < v)
    (hρR : ∀ k : Fin (s + 1), 0 < ρR k) (hρ : ∀ k : Fin (s + 1), ρR k < ρL k) :
    0 < ∑ k : Fin (s + 1), r k * v * twoPointJump (ρL k) (ρR k) *
      (twoPointArith (ρL k) (ρR k) / Real.logMean (ρL k) (ρR k) - 1) := by
  refine Finset.sum_pos (fun k _ ↦ ?_) Finset.univ_nonempty
  have hρL_pos : 0 < ρL k := lt_trans (hρR k) (hρ k)
  have hlog_pos : 0 < Real.logMean (ρL k) (ρR k) := Real.logMean_pos hρL_pos (hρR k)
  have hlt : Real.logMean (ρL k) (ρR k) < twoPointArith (ρL k) (ρR k) := by
    rw [twoPointArith_apply]
    exact Real.logMean_lt_arithMean hρL_pos (hρR k) (ne_of_gt (hρ k))
  have hratio : 0 < twoPointArith (ρL k) (ρR k) / Real.logMean (ρL k) (ρR k) - 1 :=
    sub_pos.mpr ((one_lt_div hlog_pos).mpr hlt)
  have hjump : 0 < twoPointJump (ρL k) (ρR k) := by
    rw [twoPointJump_apply]; exact sub_pos.mpr (hρ k)
  exact mul_pos (mul_pos (mul_pos (hr k) hv) hjump) hratio

/-- For any isothermal contact wave with $v > 0$, $T > 0$, $r_k > 0$, and
$\rho_{k,L} > \rho_{k,R} > 0$, `msKgFlux` violates the Tadmor shuffle condition
(`introduction.tex:114-116`, `133`). -/
theorem not_satisfiesTadmorShuffle_msKgFlux_of_isothermal_contact {s : ℕ}
    (e0 cv r : Fin (s + 1) → ℝ) {ρL ρR : Fin (s + 1) → ℝ} {v T : ℝ}
    (hr : ∀ k : Fin (s + 1), 0 < r k) (hv : 0 < v) (hT : 0 < T)
    (hρR : ∀ k : Fin (s + 1), 0 < ρR k) (hρ : ∀ k : Fin (s + 1), ρR k < ρL k) :
    ¬ SatisfiesTadmorShuffle e0 cv r ρL v T ρR v T (msKgFlux e0 cv r ρL v T ρR v T) := by
  have hL : IsAdmissiblePrimitiveState ρL T :=
    (isAdmissiblePrimitiveState_iff _ _).mpr ⟨fun k ↦ lt_trans (hρR k) (hρ k), hT⟩
  have hR : IsAdmissiblePrimitiveState ρR T := (isAdmissiblePrimitiveState_iff _ _).mpr ⟨hρR, hT⟩
  rw [satisfiesTadmorShuffle_iff_tadmorShuffleResidual_eq_zero,
    tadmorShuffleResidual_msKgFlux_isothermal_uniform_vel e0 cv r v hL hR]
  exact ne_of_gt (isothermal_contact_sum_pos r ρL ρR hr hv hρR hρ)

/-- Concrete admissible multi-species state pair witnessing that `msKgFlux` violates
`SatisfiesTadmorShuffle` (`introduction.tex:114-116`, `133`). -/
theorem not_satisfiesTadmorShuffle_msKgFlux_witness {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (hr : ∀ k : Fin (s + 1), 0 < r k) :
    ∃ (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ),
      IsAdmissiblePrimitiveState ρL TL ∧ IsAdmissiblePrimitiveState ρR TR ∧
      ¬ SatisfiesTadmorShuffle e0 cv r ρL vL TL ρR vR TR (msKgFlux e0 cv r ρL vL TL ρR vR TR) := by
  refine ⟨fun _ ↦ 2, 1, 1, fun _ ↦ 1, 1, 1, ?_, ?_, ?_⟩
  · exact (isAdmissiblePrimitiveState_iff _ _).mpr ⟨fun _ ↦ two_pos, zero_lt_one⟩
  · exact (isAdmissiblePrimitiveState_iff _ _).mpr ⟨fun _ ↦ zero_lt_one, zero_lt_one⟩
  · exact not_satisfiesTadmorShuffle_msKgFlux_of_isothermal_contact e0 cv r hr
      zero_lt_one zero_lt_one (fun _ ↦ zero_lt_one) (fun _ ↦ one_lt_two)

/-- **Remark 2 (`introduction.tex:114-116`, `133`) for verbatim `msKgFlux`**:
The verbatim Kennedy-Gruber multi-species two-point flux $\mathbf{f}^{\text{MS}_{\text{KG}}}$ is
symmetric and satisfies Jameson's kinetic energy preservation condition unconditionally for all
state pairs, but fails the Tadmor shuffle entropy conservation condition on physically admissible
multi-species states. -/
theorem remark_two_kg_kep_not_ec {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (hr : ∀ k : Fin (s + 1), 0 < r k) :
    IsSymmetricFlux (admissiblePrimitiveStateSet s)
      (fun qL qR ↦ msKgFlux e0 cv r qL.1 qL.2.1 qL.2.2 qR.1 qR.2.1 qR.2.2) ∧
    (∀ (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ),
      SatisfiesJamesonKEP r ρL vL TL ρR vR TR (msKgFlux e0 cv r ρL vL TL ρR vR TR)) ∧
    (∃ (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ),
      IsAdmissiblePrimitiveState ρL TL ∧ IsAdmissiblePrimitiveState ρR TR ∧
      ¬ SatisfiesTadmorShuffle e0 cv r ρL vL TL ρR vR TR (msKgFlux e0 cv r ρL vL TL ρR vR TR)) :=
  ⟨isSymmetricFlux_msKgFlux e0 cv r, satisfiesJamesonKEP_msKgFlux e0 cv r,
    not_satisfiesTadmorShuffle_msKgFlux_witness e0 cv r hr⟩

/-! ### 3. Consistent Kennedy-Gruber Flux Repair and Errata (`introduction.tex:125`) -/

/-- Consistent Kennedy-Gruber multi-species energy flux
`f_3 = \overline{\rho}(\overline{e} + \frac{1}{2}(\bar{v})^2)\bar{v} + \overline{P}\bar{v}`,
repairing the printed Eq. (16) energy component (`introduction.tex:125`). -/
noncomputable def msKgConsistentEnergyFlux {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) : ℝ :=
  twoPointArith (mixtureDensity ρL) (mixtureDensity ρR) *
      (twoPointArith (mixtureSpecificInternalEnergy e0 cv ρL TL)
          (mixtureSpecificInternalEnergy e0 cv ρR TR) +
        (1 / 2 : ℝ) * (twoPointArith vL vR) ^ 2) * twoPointArith vL vR +
    twoPointArith (pressure r ρL TL) (pressure r ρR TR) * twoPointArith vL vR

theorem msKgConsistentEnergyFlux_def {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msKgConsistentEnergyFlux e0 cv r ρL vL TL ρR vR TR =
      twoPointArith (mixtureDensity ρL) (mixtureDensity ρR) *
          (twoPointArith (mixtureSpecificInternalEnergy e0 cv ρL TL)
              (mixtureSpecificInternalEnergy e0 cv ρR TR) +
            (1 / 2 : ℝ) * (twoPointArith vL vR) ^ 2) * twoPointArith vL vR +
        twoPointArith (pressure r ρL TL) (pressure r ρR TR) * twoPointArith vL vR := by rfl

@[simp, grind =] theorem msKgConsistentEnergyFlux_apply {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msKgConsistentEnergyFlux e0 cv r ρL vL TL ρR vR TR =
      twoPointArith (mixtureDensity ρL) (mixtureDensity ρR) *
          (twoPointArith (mixtureSpecificInternalEnergy e0 cv ρL TL)
              (mixtureSpecificInternalEnergy e0 cv ρR TR) +
            (1 / 2 : ℝ) * (twoPointArith vL vR) ^ 2) * twoPointArith vL vR +
        twoPointArith (pressure r ρL TL) (pressure r ρR TR) * twoPointArith vL vR := by rfl

/-- Consistent Kennedy-Gruber multi-species two-point flux vector repairing the energy component
of printed Eq. (16) (`introduction.tex:125`). -/
noncomputable def msKgConsistentFlux {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) : Fin (s + 3) → ℝ :=
  msVec (msKgDensityFlux ρL vL ρR vR) (msKgMomentumFlux r ρL vL TL ρR vR TR)
    (msKgConsistentEnergyFlux e0 cv r ρL vL TL ρR vR TR) (msKgSpeciesFlux ρL vL ρR vR)

theorem msKgConsistentFlux_def {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msKgConsistentFlux e0 cv r ρL vL TL ρR vR TR =
      msVec (msKgDensityFlux ρL vL ρR vR) (msKgMomentumFlux r ρL vL TL ρR vR TR)
        (msKgConsistentEnergyFlux e0 cv r ρL vL TL ρR vR TR) (msKgSpeciesFlux ρL vL ρR vR) := by rfl

@[simp, grind =] theorem msKgConsistentFlux_zero {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msKgConsistentFlux e0 cv r ρL vL TL ρR vR TR 0 = msKgDensityFlux ρL vL ρR vR := by
  simp [msKgConsistentFlux_def]

@[simp, grind =] theorem msKgConsistentFlux_one {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msKgConsistentFlux e0 cv r ρL vL TL ρR vR TR 1 = msKgMomentumFlux r ρL vL TL ρR vR TR := by
  simp [msKgConsistentFlux_def]

@[simp, grind =] theorem msKgConsistentFlux_two {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msKgConsistentFlux e0 cv r ρL vL TL ρR vR TR 2 =
      msKgConsistentEnergyFlux e0 cv r ρL vL TL ρR vR TR := by
  simp [msKgConsistentFlux_def]

@[simp, grind =] theorem msKgConsistentFlux_species {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) (k : Fin s) :
    msKgConsistentFlux e0 cv r ρL vL TL ρR vR TR k.succ.succ.succ =
      msKgSpeciesFlux ρL vL ρR vR k := by
  simp [msKgConsistentFlux_def]

/-- Diagonal consistency of `msKgConsistentFlux` with `eulerPhysicalFlux` whenever
`mixtureDensity ρ ≠ 0`. -/
theorem msKgConsistentFlux_self {s : ℕ} (e0 cv r ρ : Fin (s + 1) → ℝ) (v T : ℝ)
    (hρ : mixtureDensity ρ ≠ 0) :
    msKgConsistentFlux e0 cv r ρ v T ρ v T = eulerPhysicalFlux e0 cv r ρ v T := by
  rw [msKgConsistentFlux_def, eulerPhysicalFlux_def, msVec_eq_iff]
  refine ⟨?_, ?_, ?_, fun k ↦ by simp [msKgSpeciesFlux_apply]⟩
  · simp only [msKgDensityFlux_apply, twoPointArith_self, ← Finset.sum_mul, mixtureDensity_apply]
  · simp only [msKgMomentumFlux_apply, msKgDensityFlux_apply, twoPointArith_self,
      ← Finset.sum_mul, mixtureDensity_apply]
    ring
  · rw [msKgConsistentEnergyFlux_apply, twoPointArith_self, twoPointArith_self, twoPointArith_self,
      twoPointArith_self, mixtureSpecificInternalEnergy_apply, totalEnergyDensity_apply]
    field_simp [hρ]

/-- `msKgConsistentFlux` is a consistent two-point numerical flux on
`admissiblePrimitiveStateSet s`. -/
theorem isConsistentFlux_msKgConsistentFlux {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ) :
    IsConsistentFlux (admissiblePrimitiveStateSet s)
      (fun q ↦ eulerPhysicalFlux e0 cv r q.1 q.2.1 q.2.2)
      (fun qL qR ↦ msKgConsistentFlux e0 cv r qL.1 qL.2.1 qL.2.2 qR.1 qR.2.1 qR.2.2) := by
  intro q hq
  rw [mem_admissiblePrimitiveStateSet_iff] at hq
  exact msKgConsistentFlux_self e0 cv r q.1 q.2.1 q.2.2 (ne_of_gt hq.mixtureDensity_pos)

theorem msKgConsistentEnergyFlux_symm {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msKgConsistentEnergyFlux e0 cv r ρL vL TL ρR vR TR =
      msKgConsistentEnergyFlux e0 cv r ρR vR TR ρL vL TL := by
  rw [msKgConsistentEnergyFlux_apply, msKgConsistentEnergyFlux_apply,
    twoPointArith_comm (mixtureDensity ρL) (mixtureDensity ρR),
    twoPointArith_comm (mixtureSpecificInternalEnergy e0 cv ρL TL)
      (mixtureSpecificInternalEnergy e0 cv ρR TR),
    twoPointArith_comm (pressure r ρL TL) (pressure r ρR TR), twoPointArith_comm vL vR]

/-- **Symmetry of `msKgConsistentFlux`**: swapping left and right states leaves
`msKgConsistentFlux` invariant. -/
theorem msKgConsistentFlux_symm {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    msKgConsistentFlux e0 cv r ρL vL TL ρR vR TR =
      msKgConsistentFlux e0 cv r ρR vR TR ρL vL TL := by
  rw [msKgConsistentFlux_def, msKgConsistentFlux_def, msVec_eq_iff]
  exact ⟨msKgDensityFlux_symm ρL vL ρR vR, msKgMomentumFlux_symm r ρL vL TL ρR vR TR,
    msKgConsistentEnergyFlux_symm e0 cv r ρL vL TL ρR vR TR, msKgSpeciesFlux_symm ρL vL ρR vR⟩

/-- `msKgConsistentFlux` is a symmetric two-point numerical flux on
`admissiblePrimitiveStateSet s`. -/
theorem isSymmetricFlux_msKgConsistentFlux {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ) :
    IsSymmetricFlux (admissiblePrimitiveStateSet s)
      (fun qL qR ↦ msKgConsistentFlux e0 cv r qL.1 qL.2.1 qL.2.2 qR.1 qR.2.1 qR.2.2) :=
  fun qL _ qR _ ↦ msKgConsistentFlux_symm e0 cv r qL.1 qL.2.1 qL.2.2 qR.1 qR.2.1 qR.2.2

/-- **Universal Jameson KEP for `msKgConsistentFlux`**: `msKgConsistentFlux` satisfies Jameson's
kinetic energy preservation condition $f_2 = \bar{v} f_1 + \overline{P}$ for all left and right
states. -/
theorem satisfiesJamesonKEP_msKgConsistentFlux {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ) :
    SatisfiesJamesonKEP r ρL vL TL ρR vR TR (msKgConsistentFlux e0 cv r ρL vL TL ρR vR TR) := by
  rw [satisfiesJamesonKEP_iff, msKgConsistentFlux_zero, msKgConsistentFlux_one,
    msKgMomentumFlux_apply, add_comm]

/-- Along an isothermal, uniform-velocity multi-species contact wave, the Tadmor shuffle residual
of `msKgConsistentFlux` equals
$\sum_{k=1}^{N_s} r_k v [\rho_k] (\overline{\rho_k} / \rho_k^{\ln} - 1)$. -/
theorem tadmorShuffleResidual_msKgConsistentFlux_isothermal_uniform_vel {s : ℕ}
    (e0 cv r : Fin (s + 1) → ℝ) {ρL ρR : Fin (s + 1) → ℝ} (v : ℝ) {T : ℝ}
    (hL : IsAdmissiblePrimitiveState ρL T) (hR : IsAdmissiblePrimitiveState ρR T) :
    tadmorShuffleResidual e0 cv r ρL v T ρR v T (msKgConsistentFlux e0 cv r ρL v T ρR v T) =
      ∑ k : Fin (s + 1), r k * v * twoPointJump (ρL k) (ρR k) *
        (twoPointArith (ρL k) (ρR k) / Real.logMean (ρL k) (ρR k) - 1) :=
  tadmorShuffleResidual_kgFixed_isothermal_uniform_vel e0 cv r v hL hR _

/-- For any isothermal contact wave with $v > 0$, $T > 0$, $r_k > 0$, and
$\rho_{k,L} > \rho_{k,R} > 0$, `msKgConsistentFlux` violates the Tadmor shuffle condition. -/
theorem not_satisfiesTadmorShuffle_msKgConsistentFlux_of_isothermal_contact {s : ℕ}
    (e0 cv r : Fin (s + 1) → ℝ) {ρL ρR : Fin (s + 1) → ℝ} {v T : ℝ}
    (hr : ∀ k : Fin (s + 1), 0 < r k) (hv : 0 < v) (hT : 0 < T)
    (hρR : ∀ k : Fin (s + 1), 0 < ρR k) (hρ : ∀ k : Fin (s + 1), ρR k < ρL k) :
    ¬ SatisfiesTadmorShuffle e0 cv r ρL v T ρR v T (msKgConsistentFlux e0 cv r ρL v T ρR v T) := by
  have hL : IsAdmissiblePrimitiveState ρL T :=
    (isAdmissiblePrimitiveState_iff _ _).mpr ⟨fun k ↦ lt_trans (hρR k) (hρ k), hT⟩
  have hR : IsAdmissiblePrimitiveState ρR T := (isAdmissiblePrimitiveState_iff _ _).mpr ⟨hρR, hT⟩
  rw [satisfiesTadmorShuffle_iff_tadmorShuffleResidual_eq_zero,
    tadmorShuffleResidual_msKgConsistentFlux_isothermal_uniform_vel e0 cv r v hL hR]
  exact ne_of_gt (isothermal_contact_sum_pos r ρL ρR hr hv hρR hρ)

/-- Concrete admissible multi-species state pair witnessing that `msKgConsistentFlux` violates
`SatisfiesTadmorShuffle` for arbitrary `s : ℕ` and positive `r`. -/
theorem not_satisfiesTadmorShuffle_msKgConsistentFlux_witness {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (hr : ∀ k : Fin (s + 1), 0 < r k) :
    ∃ (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ),
      IsAdmissiblePrimitiveState ρL TL ∧ IsAdmissiblePrimitiveState ρR TR ∧
      ¬ SatisfiesTadmorShuffle e0 cv r ρL vL TL ρR vR TR
        (msKgConsistentFlux e0 cv r ρL vL TL ρR vR TR) := by
  refine ⟨fun _ ↦ 2, 1, 1, fun _ ↦ 1, 1, 1, ?_, ?_, ?_⟩
  · exact (isAdmissiblePrimitiveState_iff _ _).mpr ⟨fun _ ↦ two_pos, zero_lt_one⟩
  · exact (isAdmissiblePrimitiveState_iff _ _).mpr ⟨fun _ ↦ zero_lt_one, zero_lt_one⟩
  · exact not_satisfiesTadmorShuffle_msKgConsistentFlux_of_isothermal_contact e0 cv r hr
      zero_lt_one zero_lt_one (fun _ ↦ zero_lt_one) (fun _ ↦ one_lt_two)

/-- **Remark 2 (`introduction.tex:114-116`, `133`) for the repaired consistent KG flux**:
For every `s : ℕ` and all positive `r`, `msKgConsistentFlux` is consistent with
`eulerPhysicalFlux`, symmetric, and satisfies Jameson's kinetic energy preservation condition
unconditionally for all state pairs, yet fails the Tadmor shuffle entropy conservation condition on
physically admissible multi-species states. -/
theorem remark_two_kgConsistent_kep_not_ec {s : ℕ} (e0 cv r : Fin (s + 1) → ℝ)
    (hr : ∀ k : Fin (s + 1), 0 < r k) :
    IsConsistentFlux (admissiblePrimitiveStateSet s)
      (fun q ↦ eulerPhysicalFlux e0 cv r q.1 q.2.1 q.2.2)
      (fun qL qR ↦ msKgConsistentFlux e0 cv r qL.1 qL.2.1 qL.2.2 qR.1 qR.2.1 qR.2.2) ∧
    IsSymmetricFlux (admissiblePrimitiveStateSet s)
      (fun qL qR ↦ msKgConsistentFlux e0 cv r qL.1 qL.2.1 qL.2.2 qR.1 qR.2.1 qR.2.2) ∧
    (∀ (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ),
      SatisfiesJamesonKEP r ρL vL TL ρR vR TR (msKgConsistentFlux e0 cv r ρL vL TL ρR vR TR)) ∧
    (∃ (ρL : Fin (s + 1) → ℝ) (vL TL : ℝ) (ρR : Fin (s + 1) → ℝ) (vR TR : ℝ),
      IsAdmissiblePrimitiveState ρL TL ∧ IsAdmissiblePrimitiveState ρR TR ∧
      ¬ SatisfiesTadmorShuffle e0 cv r ρL vL TL ρR vR TR
        (msKgConsistentFlux e0 cv r ρL vL TL ρR vR TR)) :=
  ⟨isConsistentFlux_msKgConsistentFlux e0 cv r, isSymmetricFlux_msKgConsistentFlux e0 cv r,
    satisfiesJamesonKEP_msKgConsistentFlux e0 cv r,
    not_satisfiesTadmorShuffle_msKgConsistentFlux_witness e0 cv r hr⟩

/-- **Errata counterexample for printed Eq. (16) (`introduction.tex:125`)**:
On a concrete 2-species admissible state `(ρ, v, T)` with `ρ = ![1, 1]`, `v = 1`, `T = 1`,
`msKgFlux` verbatim fails diagonal consistency (`msKgFlux ... ≠ eulerPhysicalFlux ...`), while
`msKgConsistentFlux` is consistent with `eulerPhysicalFlux`. -/
theorem msKgFlux_not_consistent_counterexample :
    let e0 : Fin 2 → ℝ := ![0, 0]
    let cv : Fin 2 → ℝ := ![1, 1]
    let r : Fin 2 → ℝ := ![1, 1]
    let ρ : Fin 2 → ℝ := ![1, 1]
    IsAdmissiblePrimitiveState ρ 1 ∧
      msKgFlux e0 cv r ρ 1 1 ρ 1 1 ≠ eulerPhysicalFlux e0 cv r ρ 1 1 ∧
      msKgConsistentFlux e0 cv r ρ 1 1 ρ 1 1 = eulerPhysicalFlux e0 cv r ρ 1 1 := by
  dsimp
  have hadm : IsAdmissiblePrimitiveState (![1, 1] : Fin 2 → ℝ) 1 := by
    rw [isAdmissiblePrimitiveState_iff]
    exact ⟨fun k ↦ by fin_cases k <;> norm_num, zero_lt_one⟩
  refine ⟨hadm, ?_, msKgConsistentFlux_self _ _ _ _ 1 1 (ne_of_gt hadm.mixtureDensity_pos)⟩
  intro hEq
  have h2 := congr_fun hEq 2
  simp only [msKgFlux_two, msKgEnergyFlux_apply, eulerPhysicalFlux_two, totalEnergyDensity_apply,
    mixtureInternalEnergyDensity_apply, mixtureSpecificInternalEnergy_apply,
    speciesInternalEnergy_apply, mixtureDensity_apply, pressure_apply, twoPointArith_apply] at h2
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero] at h2

end Papers.arxiv_2609_13503
