module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wang, Chi-Wang Shu, Qi Tang,
   "LGNO: A Local-Global Neural Operator for Hyperbolic Conservation Laws",
   arXiv:2606.18221 (v1), https://arxiv.org/abs/2606.18221. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CompressibleEuler.EntropyPair
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs

/-!
# Core Carrier Structures for Local--Global Neural Operators and Euler Systems

Defines the shared carrier structures, coordinate/admissibility equivalences, and canonical
`PaperLib` bridges used across `Papers.arxiv_2606_18221` for Hao Wang, Chi-Wang Shu, and Qi
Tang, *LGNO: A Local--Global Neural Operator for Hyperbolic Conservation Laws*
(`arXiv:2606.18221v2`):

1. **Euler carriers (`Papers.arxiv_2606_18221.Euler`)**: `idealGasGamma` ($\gamma = 7/5$),
   `EulerPrim1D/2D`, `EulerCons1D/2D`, `primConsEquiv1D/2D`, `flux1D`, `fluxF2D`, `fluxG2D`, and
   canonical bridges `EulerCons1D.toShared` / `EulerCons2D.toShared` to `CompressibleEuler`.
2. **Outflow ghost-pad & layer carriers (`Papers.arxiv_2606_18221.Outflow`)**: `FeatureMap4D`,
   `ghostWidth`, `GhostPadNetwork`, `GhostPadNetwork.PreservesConst`, and `OutflowLGNOLayer2D`.
3. **Periodic LGNO structures (`Papers.arxiv_2606_18221`)**: `LGNOLayer1D/2D` and `LGNO1D/2D`.

## Main declarations

- `Papers.arxiv_2606_18221.Euler`: `idealGasGamma`, `EulerPrim1D`, `EulerCons1D`,
  `primConsEquiv1D`, `flux1D`, `EulerPrim2D`, `EulerCons2D`, `primConsEquiv2D`, `fluxF2D`,
  `fluxG2D`, `mem_eulerAdmissibleSet_toShared1D_iff`, `eulerPressureOfCons_toShared1D`,
  `consToFin_eulerFlux_toShared1D`, `mem_eulerAdmissibleSet_toShared2D_iff`,
  `eulerPressureOfCons_toShared2D`, `consToFin_eulerFlux_zero_toShared2D`,
  `consToFin_eulerFlux_one_toShared2D`.
- `Papers.arxiv_2606_18221.Outflow`: `FeatureMap4D`, `ghostWidth`, `GhostPadNetwork`,
  `GhostPadNetwork.PreservesConst`, `OutflowLGNOLayer2D`.
- `Papers.arxiv_2606_18221`: `LGNOLayer1D`, `LGNOLayer2D`, `LGNO1D`, `LGNO2D`.

## Source correspondence

- `secs/methods.tex`:
  - Section 3.2 (`\label{subsec:hybrid_backbone}`, lines 38–220): `LGNOLayer1D`, `LGNOLayer2D`,
    `OutflowLGNOLayer2D`, `LGNO1D`, `LGNO2D`.
  - Section 3.3 (`\label{sec:outflow_padding}`, lines 222–292): `FeatureMap4D`, `ghostWidth`,
    `GhostPadNetwork`, `OutflowLGNOLayer2D`.
- `secs/results.tex`:
  - Section 4.4 (`\eqref{eq:euler1d_pde}`, lines 253–270) and Section 4.6
    (`\eqref{eq:euler2d_system}`, `\eqref{eq:euler2d_pressure}`, lines 416–439): `idealGasGamma`,
    `EulerPrim1D`, `EulerCons1D`, `primConsEquiv1D`, `flux1D`, `EulerPrim2D`, `EulerCons2D`,
    `primConsEquiv2D`, `fluxF2D`, `fluxG2D`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_18221

/-! ### 1. 1D and 2D Ideal-Gas Compressible Euler Carriers and Canonical Bridges -/

namespace Euler

/-- Standard diatomic ideal-gas adiabatic index $\gamma = 7/5 = 1.4$. -/
noncomputable def idealGasGamma : ℝ := 7 / 5

theorem idealGasGamma_def : idealGasGamma = 7 / 5 := by rfl

/-- The standard diatomic adiabatic index strictly exceeds `1`. -/
theorem one_lt_idealGasGamma : 1 < idealGasGamma := by norm_num [idealGasGamma_def]

/-- The standard diatomic adiabatic index is strictly positive. -/
theorem zero_lt_idealGasGamma : 0 < idealGasGamma := lt_trans zero_lt_one one_lt_idealGasGamma

/-- Primitive variable triple $(\rho, u, p)$ for the 1D compressible Euler equations. -/
@[ext]
structure EulerPrim1D where
  /-- Mass density $\rho$. -/
  rho : ℝ
  /-- Velocity $u$. -/
  u : ℝ
  /-- Thermodynamic pressure $p$. -/
  p : ℝ

/-- Physical admissibility of a 1D primitive Euler triple: positive density and pressure. -/
def EulerPrim1D.IsPhysical (w : EulerPrim1D) : Prop := 0 < w.rho ∧ 0 < w.p

@[simp, grind =]
theorem EulerPrim1D.isPhysical_iff (w : EulerPrim1D) : w.IsPhysical ↔ 0 < w.rho ∧ 0 < w.p := by
  rfl

/-- Coordinate equivalence between `EulerPrim1D` and `Fin 3 → ℝ`. -/
def EulerPrim1D.toVec : EulerPrim1D ≃ (Fin 3 → ℝ) where
  toFun w := ![w.rho, w.u, w.p]
  invFun v := ⟨v 0, v 1, v 2⟩
  left_inv w := by ext <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl

@[simp, grind =] theorem EulerPrim1D.toVec_zero (w : EulerPrim1D) : w.toVec 0 = w.rho := by rfl
@[simp, grind =] theorem EulerPrim1D.toVec_one (w : EulerPrim1D) : w.toVec 1 = w.u := by rfl
@[simp, grind =] theorem EulerPrim1D.toVec_two (w : EulerPrim1D) : w.toVec 2 = w.p := by rfl
@[simp, grind =] theorem EulerPrim1D.toVec_symm_rho (v : Fin 3 → ℝ) :
    (EulerPrim1D.toVec.symm v).rho = v 0 := by rfl
@[simp, grind =] theorem EulerPrim1D.toVec_symm_u (v : Fin 3 → ℝ) :
    (EulerPrim1D.toVec.symm v).u = v 1 := by rfl
@[simp, grind =] theorem EulerPrim1D.toVec_symm_p (v : Fin 3 → ℝ) :
    (EulerPrim1D.toVec.symm v).p = v 2 := by rfl

/-- Conserved variable triple $(\rho, m, E)$ for the 1D compressible Euler equations. -/
@[ext]
structure EulerCons1D where
  /-- Mass density $\rho$. -/
  rho : ℝ
  /-- Momentum density $m = \rho u$. -/
  m : ℝ
  /-- Total energy density $E$. -/
  energy : ℝ

/-- Physical admissibility of a 1D conserved Euler triple: positive density and positive internal
energy density $E - m^2 / (2\rho) > 0$. -/
def EulerCons1D.IsPhysical (U : EulerCons1D) : Prop :=
  0 < U.rho ∧ 0 < U.energy - U.m ^ 2 / (2 * U.rho)

@[simp, grind =]
theorem EulerCons1D.isPhysical_iff (U : EulerCons1D) :
    U.IsPhysical ↔ 0 < U.rho ∧ 0 < U.energy - U.m ^ 2 / (2 * U.rho) := by rfl

/-- Coordinate equivalence between `EulerCons1D` and `Fin 3 → ℝ`. -/
def EulerCons1D.toVec : EulerCons1D ≃ (Fin 3 → ℝ) where
  toFun U := ![U.rho, U.m, U.energy]
  invFun v := ⟨v 0, v 1, v 2⟩
  left_inv U := by ext <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl

@[simp, grind =] theorem EulerCons1D.toVec_zero (U : EulerCons1D) : U.toVec 0 = U.rho := by rfl
@[simp, grind =] theorem EulerCons1D.toVec_one (U : EulerCons1D) : U.toVec 1 = U.m := by rfl
@[simp, grind =] theorem EulerCons1D.toVec_two (U : EulerCons1D) : U.toVec 2 = U.energy := by rfl
@[simp, grind =] theorem EulerCons1D.toVec_symm_rho (v : Fin 3 → ℝ) :
    (EulerCons1D.toVec.symm v).rho = v 0 := by rfl
@[simp, grind =] theorem EulerCons1D.toVec_symm_m (v : Fin 3 → ℝ) :
    (EulerCons1D.toVec.symm v).m = v 1 := by rfl
@[simp, grind =] theorem EulerCons1D.toVec_symm_energy (v : Fin 3 → ℝ) :
    (EulerCons1D.toVec.symm v).energy = v 2 := by rfl

/-- Canonical equivalence between `EulerCons1D` and `ℝ × EuclideanSpace ℝ (Fin 1) × ℝ`. -/
noncomputable def EulerCons1D.toShared :
    EulerCons1D ≃ (ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :=
  EulerCons1D.toVec.trans (CompressibleEuler.finToCons (d := 1)).toEquiv

@[simp, grind =] theorem EulerCons1D.toShared_fst (U : EulerCons1D) :
    U.toShared.1 = U.rho := by
  simp [EulerCons1D.toShared, CompressibleEuler.finToCons_def]

@[simp, grind =] theorem EulerCons1D.toShared_mom (U : EulerCons1D) (i : Fin 1) :
    U.toShared.2.1 i = U.m := by
  fin_cases i; simp [EulerCons1D.toShared, CompressibleEuler.finToCons_def]

@[simp, grind =] theorem EulerCons1D.toShared_energy (U : EulerCons1D) :
    U.toShared.2.2 = U.energy := by
  simp [EulerCons1D.toShared, CompressibleEuler.finToCons_def]

private lemma norm_sq_toShared1D (U : EulerCons1D) : ‖U.toShared.2.1‖ ^ 2 = U.m ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]

/-- `EulerCons1D.IsPhysical` agrees with `CompressibleEuler.eulerAdmissibleSet 1`. -/
theorem mem_eulerAdmissibleSet_toShared1D_iff (U : EulerCons1D) :
    U.toShared ∈ CompressibleEuler.eulerAdmissibleSet 1 ↔ U.IsPhysical := by
  simp [CompressibleEuler.mem_eulerAdmissibleSet_iff, norm_sq_toShared1D]

/-- Ideal-gas total energy $E = p / (\gamma - 1) + \frac{1}{2}\rho u^2$ in 1D. -/
noncomputable def totalEnergy1D (γ : ℝ) (w : EulerPrim1D) : ℝ :=
  w.p / (γ - 1) + (1 / 2) * w.rho * w.u ^ 2

theorem totalEnergy1D_def (γ : ℝ) (w : EulerPrim1D) :
    totalEnergy1D γ w = w.p / (γ - 1) + (1 / 2) * w.rho * w.u ^ 2 := by rfl

/-- Ideal-gas pressure $p = (\gamma - 1)(E - m^2 / (2\rho))$ recovered from 1D conserved state. -/
noncomputable def pressureFromCons1D (γ : ℝ) (U : EulerCons1D) : ℝ :=
  (γ - 1) * (U.energy - U.m ^ 2 / (2 * U.rho))

theorem pressureFromCons1D_def (γ : ℝ) (U : EulerCons1D) :
    pressureFromCons1D γ U = (γ - 1) * (U.energy - U.m ^ 2 / (2 * U.rho)) := by rfl

/-- `pressureFromCons1D` agrees identically with `CompressibleEuler.eulerPressureOfCons`. -/
theorem eulerPressureOfCons_toShared1D (γ : ℝ) (U : EulerCons1D) :
    CompressibleEuler.eulerPressureOfCons γ U.toShared = pressureFromCons1D γ U := by
  rw [CompressibleEuler.eulerPressureOfCons_def, pressureFromCons1D_def, norm_sq_toShared1D,
    EulerCons1D.toShared_fst, EulerCons1D.toShared_energy]

/-- Conversion from 1D primitive variables $(\rho, u, p)$ to conserved variables $(\rho, m, E)$. -/
noncomputable def primToCons1D (γ : ℝ) (w : EulerPrim1D) : EulerCons1D :=
  ⟨w.rho, w.rho * w.u, totalEnergy1D γ w⟩

theorem primToCons1D_def (γ : ℝ) (w : EulerPrim1D) :
    primToCons1D γ w = ⟨w.rho, w.rho * w.u, totalEnergy1D γ w⟩ := by rfl

@[simp, grind =] theorem primToCons1D_rho (γ : ℝ) (w : EulerPrim1D) :
    (primToCons1D γ w).rho = w.rho := by rfl
@[simp, grind =] theorem primToCons1D_m (γ : ℝ) (w : EulerPrim1D) :
    (primToCons1D γ w).m = w.rho * w.u := by rfl
@[simp, grind =] theorem primToCons1D_energy (γ : ℝ) (w : EulerPrim1D) :
    (primToCons1D γ w).energy = totalEnergy1D γ w := by rfl

/-- Conversion from 1D conserved variables $(\rho, m, E)$ to primitive variables $(\rho, u, p)$. -/
noncomputable def consToPrim1D (γ : ℝ) (U : EulerCons1D) : EulerPrim1D :=
  ⟨U.rho, U.m / U.rho, pressureFromCons1D γ U⟩

theorem consToPrim1D_def (γ : ℝ) (U : EulerCons1D) :
    consToPrim1D γ U = ⟨U.rho, U.m / U.rho, pressureFromCons1D γ U⟩ := by rfl

@[simp, grind =] theorem consToPrim1D_rho (γ : ℝ) (U : EulerCons1D) :
    (consToPrim1D γ U).rho = U.rho := by rfl
@[simp, grind =] theorem consToPrim1D_u (γ : ℝ) (U : EulerCons1D) :
    (consToPrim1D γ U).u = U.m / U.rho := by rfl
@[simp, grind =] theorem consToPrim1D_p (γ : ℝ) (U : EulerCons1D) :
    (consToPrim1D γ U).p = pressureFromCons1D γ U := by rfl

/-- Recovering pressure from `primToCons1D γ w` yields `w.p` whenever $\gamma \ne 1$. -/
theorem pressureFromCons1D_primToCons1D {γ : ℝ} (hγ : γ ≠ 1) (w : EulerPrim1D) :
    pressureFromCons1D γ (primToCons1D γ w) = w.p := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  by_cases hρ : w.rho = 0
  · simp [pressureFromCons1D_def, primToCons1D_def, totalEnergy1D_def, hρ, mul_div_cancel₀ _ hγ1]
  · rw [pressureFromCons1D_def, primToCons1D_def, totalEnergy1D_def]
    field_simp [hγ1, hρ]; ring

/-- Left inverse `consToPrim1D γ (primToCons1D γ w) = w` for $\gamma \ne 1$ and $w.\rho \ne 0$. -/
theorem consToPrim1D_primToCons1D {γ : ℝ} (hγ : γ ≠ 1) {w : EulerPrim1D} (hρ : w.rho ≠ 0) :
    consToPrim1D γ (primToCons1D γ w) = w := by
  ext
  · exact consToPrim1D_rho γ _
  · simpa using mul_div_cancel_left₀ w.u hρ
  · simpa using pressureFromCons1D_primToCons1D hγ w

/-- Right inverse `primToCons1D γ (consToPrim1D γ U) = U` for $\gamma \ne 1$ and $U.\rho \ne 0$. -/
theorem primToCons1D_consToPrim1D {γ : ℝ} (hγ : γ ≠ 1) {U : EulerCons1D} (hρ : U.rho ≠ 0) :
    primToCons1D γ (consToPrim1D γ U) = U := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  ext
  · simp
  · simpa using mul_div_cancel₀ U.m hρ
  · rw [primToCons1D_energy, totalEnergy1D_def, consToPrim1D_rho, consToPrim1D_u, consToPrim1D_p,
      pressureFromCons1D_def]
    field_simp [hγ1, hρ]; ring

/-- `primToCons1D` preserves physical admissibility for $\gamma > 1$. -/
theorem isPhysical_primToCons1D {γ : ℝ} (hγ : 1 < γ) {w : EulerPrim1D} (hw : w.IsPhysical) :
    (primToCons1D γ w).IsPhysical := by
  refine ⟨hw.1, ?_⟩
  have hρ : w.rho ≠ 0 := hw.1.ne'
  have hsub : (primToCons1D γ w).energy - (primToCons1D γ w).m ^ 2 / (2 * (primToCons1D γ w).rho) =
      w.p / (γ - 1) := by
    rw [primToCons1D_energy, primToCons1D_m, primToCons1D_rho, totalEnergy1D_def]
    field_simp [hρ]; ring
  rw [hsub]; exact div_pos hw.2 (sub_pos.mpr hγ)

/-- `consToPrim1D` preserves physical admissibility for $\gamma > 1$. -/
theorem isPhysical_consToPrim1D {γ : ℝ} (hγ : 1 < γ) {U : EulerCons1D} (hU : U.IsPhysical) :
    (consToPrim1D γ U).IsPhysical :=
  ⟨hU.1, mul_pos (sub_pos.mpr hγ) hU.2⟩

/-- Bijection between physically admissible 1D primitive and conserved triples for $\gamma > 1$. -/
noncomputable def primConsEquiv1D {γ : ℝ} (hγ : 1 < γ) :
    {w : EulerPrim1D // w.IsPhysical} ≃ {U : EulerCons1D // U.IsPhysical} where
  toFun w := ⟨primToCons1D γ w.1, isPhysical_primToCons1D hγ w.2⟩
  invFun U := ⟨consToPrim1D γ U.1, isPhysical_consToPrim1D hγ U.2⟩
  left_inv w := Subtype.ext (consToPrim1D_primToCons1D hγ.ne' w.2.1.ne')
  right_inv U := Subtype.ext (primToCons1D_consToPrim1D hγ.ne' U.2.1.ne')

@[simp, grind =]
theorem primConsEquiv1D_coe {γ : ℝ} (hγ : 1 < γ) (w : {w : EulerPrim1D // w.IsPhysical}) :
    (primConsEquiv1D hγ w : EulerCons1D) = primToCons1D γ w.1 := by rfl
@[simp, grind =]
theorem primConsEquiv1D_symm_coe {γ : ℝ} (hγ : 1 < γ) (U : {U : EulerCons1D // U.IsPhysical}) :
    ((primConsEquiv1D hγ).symm U : EulerPrim1D) = consToPrim1D γ U.1 := by rfl

/-- One-dimensional compressible Euler flux $\mathbf{F}(\mathbf{U}) = (m, m^2/\rho + p, (E+p)u)$
in conserved variables. -/
noncomputable def flux1D (γ : ℝ) (U : EulerCons1D) : Fin 3 → ℝ :=
  ![U.m, U.m ^ 2 / U.rho + pressureFromCons1D γ U,
    (U.energy + pressureFromCons1D γ U) * (U.m / U.rho)]

theorem flux1D_def (γ : ℝ) (U : EulerCons1D) :
    flux1D γ U = ![U.m, U.m ^ 2 / U.rho + pressureFromCons1D γ U,
      (U.energy + pressureFromCons1D γ U) * (U.m / U.rho)] := by rfl

@[simp, grind =] theorem flux1D_zero (γ : ℝ) (U : EulerCons1D) : flux1D γ U 0 = U.m := by rfl
@[simp, grind =] theorem flux1D_one (γ : ℝ) (U : EulerCons1D) :
    flux1D γ U 1 = U.m ^ 2 / U.rho + pressureFromCons1D γ U := by rfl
@[simp, grind =] theorem flux1D_two (γ : ℝ) (U : EulerCons1D) :
    flux1D γ U 2 = (U.energy + pressureFromCons1D γ U) * (U.m / U.rho) := by rfl

/-- `flux1D` agrees with `CompressibleEuler.eulerFlux` on the canonical 1D conserved carrier. -/
theorem consToFin_eulerFlux_toShared1D (γ : ℝ) (U : EulerCons1D) :
    CompressibleEuler.consToFin (CompressibleEuler.eulerFlux γ 0 U.toShared) = flux1D γ U := by
  ext i; fin_cases i
  · simp
  · change (CompressibleEuler.consToFin (CompressibleEuler.eulerFlux γ 0 U.toShared))
        (0 : Fin 1).castSucc.succ = flux1D γ U 1
    rw [CompressibleEuler.consToFin_momentum_idx]
    simp [eulerPressureOfCons_toShared1D, div_mul_eq_mul_div, sq]
  · change (CompressibleEuler.consToFin (CompressibleEuler.eulerFlux γ 0 U.toShared))
        (Fin.last 2) = flux1D γ U 2
    rw [CompressibleEuler.consToFin_last_idx]
    simp [eulerPressureOfCons_toShared1D]

/-- One-dimensional compressible Euler flux $(\rho u, \rho u^2 + p, (E + p)u)$ in primitive
variables. -/
noncomputable def fluxPrim1D (γ : ℝ) (w : EulerPrim1D) : Fin 3 → ℝ :=
  ![w.rho * w.u, w.rho * w.u ^ 2 + w.p, (totalEnergy1D γ w + w.p) * w.u]

theorem fluxPrim1D_def (γ : ℝ) (w : EulerPrim1D) :
    fluxPrim1D γ w = ![w.rho * w.u, w.rho * w.u ^ 2 + w.p, (totalEnergy1D γ w + w.p) * w.u] := by
  rfl

@[simp, grind =] theorem fluxPrim1D_zero (γ : ℝ) (w : EulerPrim1D) :
    fluxPrim1D γ w 0 = w.rho * w.u := by rfl
@[simp, grind =] theorem fluxPrim1D_one (γ : ℝ) (w : EulerPrim1D) :
    fluxPrim1D γ w 1 = w.rho * w.u ^ 2 + w.p := by rfl
@[simp, grind =] theorem fluxPrim1D_two (γ : ℝ) (w : EulerPrim1D) :
    fluxPrim1D γ w 2 = (totalEnergy1D γ w + w.p) * w.u := by rfl

/-- Consistency of conserved and primitive 1D Euler fluxes when $\gamma \ne 1$ and $w.\rho \ne 0$.
-/
theorem flux1D_primToCons1D {γ : ℝ} (hγ : γ ≠ 1) {w : EulerPrim1D} (hρ : w.rho ≠ 0) :
    flux1D γ (primToCons1D γ w) = fluxPrim1D γ w := by
  have hm : (w.rho * w.u) ^ 2 / w.rho = w.rho * w.u ^ 2 := by field_simp [hρ]
  rw [flux1D_def, fluxPrim1D_def, primToCons1D_m, primToCons1D_rho, primToCons1D_energy,
    pressureFromCons1D_primToCons1D hγ w, mul_div_cancel_left₀ w.u hρ, hm]

/-- Primitive variable quadruple $(\rho, u, v, p)$ for the 2D compressible Euler equations. -/
@[ext]
structure EulerPrim2D where
  /-- Mass density $\rho$. -/
  rho : ℝ
  /-- Horizontal velocity component $u$. -/
  u : ℝ
  /-- Vertical velocity component $v$. -/
  v : ℝ
  /-- Thermodynamic pressure $p$. -/
  p : ℝ

/-- Physical admissibility of a 2D primitive Euler quadruple: positive density and pressure. -/
def EulerPrim2D.IsPhysical (w : EulerPrim2D) : Prop := 0 < w.rho ∧ 0 < w.p

@[simp, grind =]
theorem EulerPrim2D.isPhysical_iff (w : EulerPrim2D) : w.IsPhysical ↔ 0 < w.rho ∧ 0 < w.p := by
  rfl

/-- Coordinate equivalence between `EulerPrim2D` and `Fin 4 → ℝ`. -/
def EulerPrim2D.toVec : EulerPrim2D ≃ (Fin 4 → ℝ) where
  toFun w := ![w.rho, w.u, w.v, w.p]
  invFun f := ⟨f 0, f 1, f 2, f 3⟩
  left_inv w := by ext <;> rfl
  right_inv f := by ext i; fin_cases i <;> rfl

@[simp, grind =] theorem EulerPrim2D.toVec_zero (w : EulerPrim2D) : w.toVec 0 = w.rho := by rfl
@[simp, grind =] theorem EulerPrim2D.toVec_one (w : EulerPrim2D) : w.toVec 1 = w.u := by rfl
@[simp, grind =] theorem EulerPrim2D.toVec_two (w : EulerPrim2D) : w.toVec 2 = w.v := by rfl
@[simp, grind =] theorem EulerPrim2D.toVec_three (w : EulerPrim2D) : w.toVec 3 = w.p := by rfl
@[simp, grind =] theorem EulerPrim2D.toVec_symm_rho (f : Fin 4 → ℝ) :
    (EulerPrim2D.toVec.symm f).rho = f 0 := by rfl
@[simp, grind =] theorem EulerPrim2D.toVec_symm_u (f : Fin 4 → ℝ) :
    (EulerPrim2D.toVec.symm f).u = f 1 := by rfl
@[simp, grind =] theorem EulerPrim2D.toVec_symm_v (f : Fin 4 → ℝ) :
    (EulerPrim2D.toVec.symm f).v = f 2 := by rfl
@[simp, grind =] theorem EulerPrim2D.toVec_symm_p (f : Fin 4 → ℝ) :
    (EulerPrim2D.toVec.symm f).p = f 3 := by rfl

/-- Conserved variable quadruple $(\rho, m_x, m_y, E)$ for the 2D compressible Euler equations. -/
@[ext]
structure EulerCons2D where
  /-- Mass density $\rho$. -/
  rho : ℝ
  /-- Horizontal momentum density $m_x = \rho u$. -/
  mx : ℝ
  /-- Vertical momentum density $m_y = \rho v$. -/
  my : ℝ
  /-- Total energy density $E$. -/
  energy : ℝ

/-- Physical admissibility of a 2D conserved Euler quadruple: positive density and positive
internal energy density $E - (m_x^2 + m_y^2) / (2\rho) > 0$. -/
def EulerCons2D.IsPhysical (U : EulerCons2D) : Prop :=
  0 < U.rho ∧ 0 < U.energy - (U.mx ^ 2 + U.my ^ 2) / (2 * U.rho)

@[simp, grind =]
theorem EulerCons2D.isPhysical_iff (U : EulerCons2D) :
    U.IsPhysical ↔ 0 < U.rho ∧ 0 < U.energy - (U.mx ^ 2 + U.my ^ 2) / (2 * U.rho) := by rfl

/-- Coordinate equivalence between `EulerCons2D` and `Fin 4 → ℝ`. -/
def EulerCons2D.toVec : EulerCons2D ≃ (Fin 4 → ℝ) where
  toFun U := ![U.rho, U.mx, U.my, U.energy]
  invFun f := ⟨f 0, f 1, f 2, f 3⟩
  left_inv U := by ext <;> rfl
  right_inv f := by ext i; fin_cases i <;> rfl

@[simp, grind =] theorem EulerCons2D.toVec_zero (U : EulerCons2D) : U.toVec 0 = U.rho := by rfl
@[simp, grind =] theorem EulerCons2D.toVec_one (U : EulerCons2D) : U.toVec 1 = U.mx := by rfl
@[simp, grind =] theorem EulerCons2D.toVec_two (U : EulerCons2D) : U.toVec 2 = U.my := by rfl
@[simp, grind =] theorem EulerCons2D.toVec_three (U : EulerCons2D) : U.toVec 3 = U.energy := by rfl
@[simp, grind =] theorem EulerCons2D.toVec_symm_rho (f : Fin 4 → ℝ) :
    (EulerCons2D.toVec.symm f).rho = f 0 := by rfl
@[simp, grind =] theorem EulerCons2D.toVec_symm_mx (f : Fin 4 → ℝ) :
    (EulerCons2D.toVec.symm f).mx = f 1 := by rfl
@[simp, grind =] theorem EulerCons2D.toVec_symm_my (f : Fin 4 → ℝ) :
    (EulerCons2D.toVec.symm f).my = f 2 := by rfl
@[simp, grind =] theorem EulerCons2D.toVec_symm_energy (f : Fin 4 → ℝ) :
    (EulerCons2D.toVec.symm f).energy = f 3 := by rfl

/-- Canonical equivalence between `EulerCons2D` and `ℝ × EuclideanSpace ℝ (Fin 2) × ℝ`. -/
noncomputable def EulerCons2D.toShared :
    EulerCons2D ≃ (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :=
  EulerCons2D.toVec.trans (CompressibleEuler.finToCons (d := 2)).toEquiv

@[simp, grind =] theorem EulerCons2D.toShared_fst (U : EulerCons2D) :
    U.toShared.1 = U.rho := by simp [EulerCons2D.toShared, CompressibleEuler.finToCons_def]
@[simp, grind =] theorem EulerCons2D.toShared_mom_zero (U : EulerCons2D) :
    U.toShared.2.1 0 = U.mx := by simp [EulerCons2D.toShared, CompressibleEuler.finToCons_def]
@[simp, grind =] theorem EulerCons2D.toShared_mom_one (U : EulerCons2D) :
    U.toShared.2.1 1 = U.my := by simp [EulerCons2D.toShared, CompressibleEuler.finToCons_def]
@[simp, grind =] theorem EulerCons2D.toShared_energy (U : EulerCons2D) :
    U.toShared.2.2 = U.energy := by simp [EulerCons2D.toShared, CompressibleEuler.finToCons_def]

private lemma norm_sq_toShared2D (U : EulerCons2D) :
    ‖U.toShared.2.1‖ ^ 2 = U.mx ^ 2 + U.my ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

/-- `EulerCons2D.IsPhysical` agrees with `CompressibleEuler.eulerAdmissibleSet 2`. -/
theorem mem_eulerAdmissibleSet_toShared2D_iff (U : EulerCons2D) :
    U.toShared ∈ CompressibleEuler.eulerAdmissibleSet 2 ↔ U.IsPhysical := by
  simp [CompressibleEuler.mem_eulerAdmissibleSet_iff, norm_sq_toShared2D]

/-- Ideal-gas total energy $E = p / (\gamma - 1) + \frac{1}{2}\rho(u^2 + v^2)$ in 2D. -/
noncomputable def totalEnergy2D (γ : ℝ) (w : EulerPrim2D) : ℝ :=
  w.p / (γ - 1) + (1 / 2) * w.rho * (w.u ^ 2 + w.v ^ 2)

theorem totalEnergy2D_def (γ : ℝ) (w : EulerPrim2D) :
    totalEnergy2D γ w = w.p / (γ - 1) + (1 / 2) * w.rho * (w.u ^ 2 + w.v ^ 2) := by rfl

/-- Ideal-gas equation of state $p = (\gamma - 1)(E - (m_x^2 + m_y^2)/(2\rho))$ in 2D. -/
noncomputable def pressureFromCons2D (γ : ℝ) (U : EulerCons2D) : ℝ :=
  (γ - 1) * (U.energy - (U.mx ^ 2 + U.my ^ 2) / (2 * U.rho))

theorem pressureFromCons2D_def (γ : ℝ) (U : EulerCons2D) :
    pressureFromCons2D γ U = (γ - 1) * (U.energy - (U.mx ^ 2 + U.my ^ 2) / (2 * U.rho)) := by rfl

/-- `pressureFromCons2D` agrees identically with `CompressibleEuler.eulerPressureOfCons`. -/
theorem eulerPressureOfCons_toShared2D (γ : ℝ) (U : EulerCons2D) :
    CompressibleEuler.eulerPressureOfCons γ U.toShared = pressureFromCons2D γ U := by
  rw [CompressibleEuler.eulerPressureOfCons_def, pressureFromCons2D_def, norm_sq_toShared2D,
    EulerCons2D.toShared_fst, EulerCons2D.toShared_energy]

/-- Conversion from 2D primitive quadruple $(\rho, u, v, p)$ to conserved quadruple
$(\rho, \rho u, \rho v, E)$. -/
noncomputable def primToCons2D (γ : ℝ) (w : EulerPrim2D) : EulerCons2D :=
  ⟨w.rho, w.rho * w.u, w.rho * w.v, totalEnergy2D γ w⟩

theorem primToCons2D_def (γ : ℝ) (w : EulerPrim2D) :
    primToCons2D γ w = ⟨w.rho, w.rho * w.u, w.rho * w.v, totalEnergy2D γ w⟩ := by rfl

@[simp, grind =] theorem primToCons2D_rho (γ : ℝ) (w : EulerPrim2D) :
    (primToCons2D γ w).rho = w.rho := by rfl
@[simp, grind =] theorem primToCons2D_mx (γ : ℝ) (w : EulerPrim2D) :
    (primToCons2D γ w).mx = w.rho * w.u := by rfl
@[simp, grind =] theorem primToCons2D_my (γ : ℝ) (w : EulerPrim2D) :
    (primToCons2D γ w).my = w.rho * w.v := by rfl
@[simp, grind =] theorem primToCons2D_energy (γ : ℝ) (w : EulerPrim2D) :
    (primToCons2D γ w).energy = totalEnergy2D γ w := by rfl

/-- Conversion from 2D conserved quadruple $(\rho, m_x, m_y, E)$ to primitive quadruple
$(\rho, u, v, p)$. -/
noncomputable def consToPrim2D (γ : ℝ) (U : EulerCons2D) : EulerPrim2D :=
  ⟨U.rho, U.mx / U.rho, U.my / U.rho, pressureFromCons2D γ U⟩

theorem consToPrim2D_def (γ : ℝ) (U : EulerCons2D) :
    consToPrim2D γ U = ⟨U.rho, U.mx / U.rho, U.my / U.rho, pressureFromCons2D γ U⟩ := by rfl

@[simp, grind =] theorem consToPrim2D_rho (γ : ℝ) (U : EulerCons2D) :
    (consToPrim2D γ U).rho = U.rho := by rfl
@[simp, grind =] theorem consToPrim2D_u (γ : ℝ) (U : EulerCons2D) :
    (consToPrim2D γ U).u = U.mx / U.rho := by rfl
@[simp, grind =] theorem consToPrim2D_v (γ : ℝ) (U : EulerCons2D) :
    (consToPrim2D γ U).v = U.my / U.rho := by rfl
@[simp, grind =] theorem consToPrim2D_p (γ : ℝ) (U : EulerCons2D) :
    (consToPrim2D γ U).p = pressureFromCons2D γ U := by rfl

/-- Recovering pressure from `primToCons2D γ w` yields `w.p` whenever $\gamma \ne 1$. -/
theorem pressureFromCons2D_primToCons2D {γ : ℝ} (hγ : γ ≠ 1) (w : EulerPrim2D) :
    pressureFromCons2D γ (primToCons2D γ w) = w.p := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  by_cases hρ : w.rho = 0
  · simp [pressureFromCons2D_def, primToCons2D_def, totalEnergy2D_def, hρ, mul_div_cancel₀ _ hγ1]
  · rw [pressureFromCons2D_def, primToCons2D_def, totalEnergy2D_def]
    field_simp [hγ1, hρ]; ring

/-- Left inverse `consToPrim2D γ (primToCons2D γ w) = w` for $\gamma \ne 1$ and $w.\rho \ne 0$. -/
theorem consToPrim2D_primToCons2D {γ : ℝ} (hγ : γ ≠ 1) {w : EulerPrim2D} (hρ : w.rho ≠ 0) :
    consToPrim2D γ (primToCons2D γ w) = w := by
  ext
  · simp
  · simpa using mul_div_cancel_left₀ w.u hρ
  · simpa using mul_div_cancel_left₀ w.v hρ
  · simpa using pressureFromCons2D_primToCons2D hγ w

/-- Right inverse `primToCons2D γ (consToPrim2D γ U) = U` for $\gamma \ne 1$ and $U.\rho \ne 0$. -/
theorem primToCons2D_consToPrim2D {γ : ℝ} (hγ : γ ≠ 1) {U : EulerCons2D} (hρ : U.rho ≠ 0) :
    primToCons2D γ (consToPrim2D γ U) = U := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  ext
  · simp
  · simpa using mul_div_cancel₀ U.mx hρ
  · simpa using mul_div_cancel₀ U.my hρ
  · rw [primToCons2D_energy, totalEnergy2D_def, consToPrim2D_rho, consToPrim2D_u, consToPrim2D_v,
      consToPrim2D_p, pressureFromCons2D_def]
    field_simp [hγ1, hρ]; ring

/-- `primToCons2D` preserves physical admissibility for $\gamma > 1$. -/
theorem isPhysical_primToCons2D {γ : ℝ} (hγ : 1 < γ) {w : EulerPrim2D} (hw : w.IsPhysical) :
    (primToCons2D γ w).IsPhysical := by
  refine ⟨hw.1, ?_⟩
  have hρ : w.rho ≠ 0 := hw.1.ne'
  have hsub :
      (primToCons2D γ w).energy -
        ((primToCons2D γ w).mx ^ 2 + (primToCons2D γ w).my ^ 2) / (2 * (primToCons2D γ w).rho) =
      w.p / (γ - 1) := by
    rw [primToCons2D_energy, primToCons2D_mx, primToCons2D_my, primToCons2D_rho, totalEnergy2D_def]
    field_simp [hρ]; ring
  rw [hsub]; exact div_pos hw.2 (sub_pos.mpr hγ)

/-- `consToPrim2D` preserves physical admissibility for $\gamma > 1$. -/
theorem isPhysical_consToPrim2D {γ : ℝ} (hγ : 1 < γ) {U : EulerCons2D} (hU : U.IsPhysical) :
    (consToPrim2D γ U).IsPhysical :=
  ⟨hU.1, mul_pos (sub_pos.mpr hγ) hU.2⟩

/-- Bijection between physically admissible 2D primitive and conserved quadruples for $\gamma > 1$.
-/
noncomputable def primConsEquiv2D {γ : ℝ} (hγ : 1 < γ) :
    {w : EulerPrim2D // w.IsPhysical} ≃ {U : EulerCons2D // U.IsPhysical} where
  toFun w := ⟨primToCons2D γ w.1, isPhysical_primToCons2D hγ w.2⟩
  invFun U := ⟨consToPrim2D γ U.1, isPhysical_consToPrim2D hγ U.2⟩
  left_inv w := Subtype.ext (consToPrim2D_primToCons2D hγ.ne' w.2.1.ne')
  right_inv U := Subtype.ext (primToCons2D_consToPrim2D hγ.ne' U.2.1.ne')

@[simp, grind =]
theorem primConsEquiv2D_coe {γ : ℝ} (hγ : 1 < γ) (w : {w : EulerPrim2D // w.IsPhysical}) :
    (primConsEquiv2D hγ w : EulerCons2D) = primToCons2D γ w.1 := by rfl
@[simp, grind =]
theorem primConsEquiv2D_symm_coe {γ : ℝ} (hγ : 1 < γ) (U : {U : EulerCons2D // U.IsPhysical}) :
    ((primConsEquiv2D hγ).symm U : EulerPrim2D) = consToPrim2D γ U.1 := by rfl

/-- Horizontal 2D Euler flux $\mathbf{F}(\mathbf{U}) = (\rho u, \rho u^2 + p, \rho u v, (E+p)u)$
expressed in conserved variables. -/
noncomputable def fluxF2D (γ : ℝ) (U : EulerCons2D) : Fin 4 → ℝ :=
  ![U.mx, U.mx ^ 2 / U.rho + pressureFromCons2D γ U, U.mx * U.my / U.rho,
    (U.energy + pressureFromCons2D γ U) * (U.mx / U.rho)]
theorem fluxF2D_def (γ : ℝ) (U : EulerCons2D) :
    fluxF2D γ U = ![U.mx, U.mx ^ 2 / U.rho + pressureFromCons2D γ U, U.mx * U.my / U.rho,
      (U.energy + pressureFromCons2D γ U) * (U.mx / U.rho)] := by rfl

/-- Vertical 2D Euler flux $\mathbf{G}(\mathbf{U}) = (\rho v, \rho u v, \rho v^2 + p, (E+p)v)$
expressed in conserved variables. -/
noncomputable def fluxG2D (γ : ℝ) (U : EulerCons2D) : Fin 4 → ℝ :=
  ![U.my, U.mx * U.my / U.rho, U.my ^ 2 / U.rho + pressureFromCons2D γ U,
    (U.energy + pressureFromCons2D γ U) * (U.my / U.rho)]
theorem fluxG2D_def (γ : ℝ) (U : EulerCons2D) :
    fluxG2D γ U = ![U.my, U.mx * U.my / U.rho, U.my ^ 2 / U.rho + pressureFromCons2D γ U,
      (U.energy + pressureFromCons2D γ U) * (U.my / U.rho)] := by rfl

/-- `fluxF2D` agrees with `CompressibleEuler.eulerFlux γ 0` on the canonical 2D conserved carrier.
-/
theorem consToFin_eulerFlux_zero_toShared2D (γ : ℝ) (U : EulerCons2D) :
    CompressibleEuler.consToFin (CompressibleEuler.eulerFlux γ 0 U.toShared) = fluxF2D γ U := by
  ext i; fin_cases i
  · simp [fluxF2D_def]
  · change (CompressibleEuler.consToFin (CompressibleEuler.eulerFlux γ 0 U.toShared))
        (0 : Fin 2).castSucc.succ = fluxF2D γ U 1
    rw [CompressibleEuler.consToFin_momentum_idx]
    simp [fluxF2D_def, eulerPressureOfCons_toShared2D, div_mul_eq_mul_div, sq]
  · change (CompressibleEuler.consToFin (CompressibleEuler.eulerFlux γ 0 U.toShared))
        (1 : Fin 2).castSucc.succ = fluxF2D γ U 2
    rw [CompressibleEuler.consToFin_momentum_idx]
    simp [fluxF2D_def, div_mul_eq_mul_div]
  · change (CompressibleEuler.consToFin (CompressibleEuler.eulerFlux γ 0 U.toShared))
        (Fin.last 3) = fluxF2D γ U 3
    rw [CompressibleEuler.consToFin_last_idx]
    simp [fluxF2D_def, eulerPressureOfCons_toShared2D]

/-- `fluxG2D` agrees with `CompressibleEuler.eulerFlux γ 1` on the canonical 2D conserved carrier.
-/
theorem consToFin_eulerFlux_one_toShared2D (γ : ℝ) (U : EulerCons2D) :
    CompressibleEuler.consToFin (CompressibleEuler.eulerFlux γ 1 U.toShared) = fluxG2D γ U := by
  ext i; fin_cases i
  · simp [fluxG2D_def]
  · change (CompressibleEuler.consToFin (CompressibleEuler.eulerFlux γ 1 U.toShared))
        (0 : Fin 2).castSucc.succ = fluxG2D γ U 1
    rw [CompressibleEuler.consToFin_momentum_idx]; simp [fluxG2D_def]; ring
  · change (CompressibleEuler.consToFin (CompressibleEuler.eulerFlux γ 1 U.toShared))
        (1 : Fin 2).castSucc.succ = fluxG2D γ U 2
    rw [CompressibleEuler.consToFin_momentum_idx]
    simp [fluxG2D_def, eulerPressureOfCons_toShared2D, div_mul_eq_mul_div, sq]
  · change (CompressibleEuler.consToFin (CompressibleEuler.eulerFlux γ 1 U.toShared))
        (Fin.last 3) = fluxG2D γ U 3
    rw [CompressibleEuler.consToFin_last_idx]; simp [fluxG2D_def, eulerPressureOfCons_toShared2D]

/-- Horizontal 2D Euler flux $(\rho u, \rho u^2 + p, \rho u v, (E + p)u)$ in primitive variables. -/
noncomputable def fluxFPrim2D (γ : ℝ) (w : EulerPrim2D) : Fin 4 → ℝ :=
  ![w.rho * w.u, w.rho * w.u ^ 2 + w.p, w.rho * w.u * w.v, (totalEnergy2D γ w + w.p) * w.u]
theorem fluxFPrim2D_def (γ : ℝ) (w : EulerPrim2D) :
    fluxFPrim2D γ w =
      ![w.rho * w.u, w.rho * w.u ^ 2 + w.p, w.rho * w.u * w.v, (totalEnergy2D γ w + w.p) * w.u] :=
  by rfl

/-- Vertical 2D Euler flux $(\rho v, \rho u v, \rho v^2 + p, (E + p)v)$ in primitive variables. -/
noncomputable def fluxGPrim2D (γ : ℝ) (w : EulerPrim2D) : Fin 4 → ℝ :=
  ![w.rho * w.v, w.rho * w.u * w.v, w.rho * w.v ^ 2 + w.p, (totalEnergy2D γ w + w.p) * w.v]
theorem fluxGPrim2D_def (γ : ℝ) (w : EulerPrim2D) :
    fluxGPrim2D γ w =
      ![w.rho * w.v, w.rho * w.u * w.v, w.rho * w.v ^ 2 + w.p, (totalEnergy2D γ w + w.p) * w.v] :=
  by rfl

/-- Consistency of conserved and primitive horizontal 2D Euler fluxes when $\gamma \ne 1$ and
$w.\rho \ne 0$. -/
theorem fluxF2D_primToCons2D {γ : ℝ} (hγ : γ ≠ 1) {w : EulerPrim2D} (hρ : w.rho ≠ 0) :
    fluxF2D γ (primToCons2D γ w) = fluxFPrim2D γ w := by
  have h1 : (w.rho * w.u) ^ 2 / w.rho = w.rho * w.u ^ 2 := by field_simp [hρ]
  have h2 : w.rho * w.u * (w.rho * w.v) / w.rho = w.rho * w.u * w.v := by field_simp [hρ]
  rw [fluxF2D_def, fluxFPrim2D_def, primToCons2D_mx, primToCons2D_my, primToCons2D_rho,
    primToCons2D_energy, pressureFromCons2D_primToCons2D hγ w, mul_div_cancel_left₀ w.u hρ, h1, h2]

/-- Consistency of conserved and primitive vertical 2D Euler fluxes when $\gamma \ne 1$ and
$w.\rho \ne 0$. -/
theorem fluxG2D_primToCons2D {γ : ℝ} (hγ : γ ≠ 1) {w : EulerPrim2D} (hρ : w.rho ≠ 0) :
    fluxG2D γ (primToCons2D γ w) = fluxGPrim2D γ w := by
  have h1 : w.rho * w.u * (w.rho * w.v) / w.rho = w.rho * w.u * w.v := by field_simp [hρ]
  have h2 : (w.rho * w.v) ^ 2 / w.rho = w.rho * w.v ^ 2 := by field_simp [hρ]
  rw [fluxG2D_def, fluxGPrim2D_def, primToCons2D_mx, primToCons2D_my, primToCons2D_rho,
    primToCons2D_energy, pressureFromCons2D_primToCons2D hγ w, mul_div_cancel_left₀ w.v hρ, h1, h2]

end Euler

/-! ### 2. Batched 4D Feature Maps and Outflow Ghost-Pad Predictors -/

namespace Outflow

/-- Batched two-dimensional multi-channel latent feature map
$\mathbf{x} \in \mathbb{R}^{B \times d_h \times H \times W}$. -/
abbrev FeatureMap4D (B dH H W : ℕ) : Type := Fin B → Fin dH → Fin H → Fin W → ℝ

/-- Symmetric ghost-cell padding width $g_w = (k - 1) / 2$ for kernel size `k`. -/
def ghostWidth (k : ℕ) : ℕ := (k - 1) / 2
theorem ghostWidth_def (k : ℕ) : ghostWidth k = (k - 1) / 2 := by rfl

/-- For an odd kernel size $k = 2g_w + 1$, the symmetric ghost width equals `gw`. -/
@[simp, grind =] theorem ghostWidth_two_mul_add_one (gw : ℕ) : ghostWidth (2 * gw + 1) = gw := by
  rw [ghostWidth_def]; omega
/-- Every odd kernel size `k` is recovered from its ghost width via $2 g_w + 1 = k$. -/
theorem two_mul_ghostWidth_add_one {k : ℕ} (hk : Odd k) : 2 * ghostWidth k + 1 = k := by
  rcases hk with ⟨gw, rfl⟩; rw [ghostWidth_two_mul_add_one]
/-- Ghost width $g_w = 2$ for local convolution kernel size $k = 5$. -/
theorem ghostWidth_five : ghostWidth 5 = 2 := by rfl
/-- Ghost width $g_w = 3$ for the outflow 2D Euler local convolution kernel size $k = 7$. -/
theorem ghostWidth_seven : ghostWidth 7 = 3 := by rfl

/-- Directional ghost-cell predictor network $(\mathcal{G}_L, \mathcal{G}_R, \mathcal{G}_T,
\mathcal{G}_B)$ mapping boundary-adjacent context strips of width `c` to ghost strips of width
`gw`. -/
@[ext]
structure GhostPadNetwork (B dH H W c gw : ℕ) where
  /-- Left ghost-column predictor $\mathcal{G}_L$. -/
  predictLeft : FeatureMap4D B dH H c → FeatureMap4D B dH H gw
  /-- Right ghost-column predictor $\mathcal{G}_R$. -/
  predictRight : FeatureMap4D B dH H c → FeatureMap4D B dH H gw
  /-- Top ghost-row predictor $\mathcal{G}_T$ across width `W + 2 * gw`. -/
  predictTop : FeatureMap4D B dH c (W + 2 * gw) → FeatureMap4D B dH gw (W + 2 * gw)
  /-- Bottom ghost-row predictor $\mathcal{G}_B$ across width `W + 2 * gw`. -/
  predictBottom : FeatureMap4D B dH c (W + 2 * gw) → FeatureMap4D B dH gw (W + 2 * gw)

/-- Consistency property for `GhostPadNetwork`: each directional ghost predictor maps spatially
constant context strips to the same spatial constant. -/
def GhostPadNetwork.PreservesConst {B dH H W c gw : ℕ}
    (net : GhostPadNetwork B dH H W c gw) : Prop :=
  (∀ v : Fin B → Fin dH → ℝ, net.predictLeft (fun b ch _ _ ↦ v b ch) = fun b ch _ _ ↦ v b ch) ∧
  (∀ v : Fin B → Fin dH → ℝ, net.predictRight (fun b ch _ _ ↦ v b ch) = fun b ch _ _ ↦ v b ch) ∧
  (∀ v : Fin B → Fin dH → ℝ, net.predictTop (fun b ch _ _ ↦ v b ch) = fun b ch _ _ ↦ v b ch) ∧
  (∀ v : Fin B → Fin dH → ℝ, net.predictBottom (fun b ch _ _ ↦ v b ch) = fun b ch _ _ ↦ v b ch)
@[simp, grind =] theorem GhostPadNetwork.preservesConst_iff {B dH H W c gw : ℕ}
    (net : GhostPadNetwork B dH H W c gw) :
    net.PreservesConst ↔
      (∀ v : Fin B → Fin dH → ℝ, net.predictLeft (fun b ch _ _ ↦ v b ch) = fun b ch _ _ ↦ v b ch) ∧
      (∀ v : Fin B → Fin dH → ℝ, net.predictRight (fun b ch _ _ ↦ v b ch) = fun b ch _ _ ↦ v b ch) ∧
      (∀ v : Fin B → Fin dH → ℝ, net.predictTop (fun b ch _ _ ↦ v b ch) = fun b ch _ _ ↦ v b ch) ∧
      (∀ v : Fin B → Fin dH → ℝ,
        net.predictBottom (fun b ch _ _ ↦ v b ch) = fun b ch _ _ ↦ v b ch) := by rfl

/-- Two-dimensional nonperiodic outflow LGNO hidden layer $\mathcal{L}_\ell$ on
`Fin (2 * H) × Fin (2 * W)` with pre-DFT spectral padding `(padH, padW)` and coarse-grid ghost-pad
predictors `net₁`, `net₂`. -/
@[ext]
structure OutflowLGNOLayer2D (H W padH padW dH c gw : ℕ) where
  /-- Pointwise spectral-branch channel weight matrix $W_\ell^s$. -/
  Ws : Matrix (Fin dH) (Fin dH) ℝ
  /-- Modewise 2D complex Fourier multiplier $R_\ell(\mathbf{k})$ on the padded spectral grid
  `ZMod (2 * H + padH) × ZMod (2 * W + padW)`. -/
  R : (ZMod (2 * H + padH) × ZMod (2 * W + padW)) → Matrix (Fin dH) (Fin dH) ℂ
  /-- Fine-coarse local channel fusion matrix $W_\ell^c$. -/
  Wc : Matrix (Fin dH) (Fin (dH + dH)) ℝ
  /-- First coarse-grid ghost-cell padding network. -/
  net₁ : GhostPadNetwork 1 dH H W c gw
  /-- First 2D coarse-grid local convolution kernel $\mathrm{Conv}_{\ell,1}$. -/
  K₁ : Fin (2 * gw + 1) → Fin (2 * gw + 1) → Matrix (Fin dH) (Fin dH) ℝ
  /-- Bias vector of $\mathrm{Conv}_{\ell,1}$. -/
  b₁ : Fin dH → ℝ
  /-- Second coarse-grid ghost-cell padding network. -/
  net₂ : GhostPadNetwork 1 dH H W c gw
  /-- Second 2D coarse-grid local convolution kernel $\mathrm{Conv}_{\ell,2}$. -/
  K₂ : Fin (2 * gw + 1) → Fin (2 * gw + 1) → Matrix (Fin dH) (Fin dH) ℝ
  /-- Bias vector of $\mathrm{Conv}_{\ell,2}$. -/
  b₂ : Fin dH → ℝ
  /-- Global-branch coupling projection $A_\ell^g$. -/
  Ag : Matrix (Fin dH) (Fin dH) ℝ
  /-- Local-branch coupling projection $A_\ell^l$. -/
  Al : Matrix (Fin dH) (Fin dH) ℝ
  /-- Residual four-branch channel mixing matrix $M_\ell$. -/
  mix : Matrix (Fin dH) (Fin (4 * dH)) ℝ

end Outflow

/-! ### 3. 1D and 2D Local--Global Neural Operator Layer and Operator Structures -/

/-- One-dimensional LGNO hidden layer $\mathcal{L}_\ell$ on `ZMod (2 * M)`. -/
@[ext]
structure LGNOLayer1D (M dH r : ℕ) where
  /-- Pointwise spectral-branch channel weight matrix $W_\ell^s$. -/
  Ws : Matrix (Fin dH) (Fin dH) ℝ
  /-- Modewise complex Fourier multiplier $R_\ell(k)$. -/
  R : ZMod (2 * M) → Matrix (Fin dH) (Fin dH) ℂ
  /-- Fine-coarse local channel fusion matrix $W_\ell^c$. -/
  Wc : Matrix (Fin dH) (Fin (dH + dH)) ℝ
  /-- First coarse-grid local convolution kernel $\mathrm{Conv}_{\ell,1}$. -/
  K₁ : Fin (2 * r + 1) → Matrix (Fin dH) (Fin dH) ℝ
  /-- Bias vector of $\mathrm{Conv}_{\ell,1}$. -/
  b₁ : Fin dH → ℝ
  /-- Second coarse-grid local convolution kernel $\mathrm{Conv}_{\ell,2}$. -/
  K₂ : Fin (2 * r + 1) → Matrix (Fin dH) (Fin dH) ℝ
  /-- Bias vector of $\mathrm{Conv}_{\ell,2}$. -/
  b₂ : Fin dH → ℝ
  /-- Global-branch coupling projection $A_\ell^g$. -/
  Ag : Matrix (Fin dH) (Fin dH) ℝ
  /-- Local-branch coupling projection $A_\ell^l$. -/
  Al : Matrix (Fin dH) (Fin dH) ℝ
  /-- Residual four-branch channel mixing matrix $M_\ell$. -/
  mix : Matrix (Fin dH) (Fin (4 * dH)) ℝ

/-- Two-dimensional LGNO hidden layer $\mathcal{L}_\ell$ on `ZMod (2 * H) × ZMod (2 * W)`. -/
@[ext]
structure LGNOLayer2D (H W dH r : ℕ) where
  /-- Pointwise spectral-branch channel weight matrix $W_\ell^s$. -/
  Ws : Matrix (Fin dH) (Fin dH) ℝ
  /-- Modewise 2D complex Fourier multiplier $R_\ell(\mathbf{k})$. -/
  R : (ZMod (2 * H) × ZMod (2 * W)) → Matrix (Fin dH) (Fin dH) ℂ
  /-- Fine-coarse local channel fusion matrix $W_\ell^c$. -/
  Wc : Matrix (Fin dH) (Fin (dH + dH)) ℝ
  /-- First 2D coarse-grid local convolution kernel $\mathrm{Conv}_{\ell,1}$. -/
  K₁ : Fin (2 * r + 1) → Fin (2 * r + 1) → Matrix (Fin dH) (Fin dH) ℝ
  /-- Bias vector of $\mathrm{Conv}_{\ell,1}$. -/
  b₁ : Fin dH → ℝ
  /-- Second 2D coarse-grid local convolution kernel $\mathrm{Conv}_{\ell,2}$. -/
  K₂ : Fin (2 * r + 1) → Fin (2 * r + 1) → Matrix (Fin dH) (Fin dH) ℝ
  /-- Bias vector of $\mathrm{Conv}_{\ell,2}$. -/
  b₂ : Fin dH → ℝ
  /-- Global-branch coupling projection $A_\ell^g$. -/
  Ag : Matrix (Fin dH) (Fin dH) ℝ
  /-- Local-branch coupling projection $A_\ell^l$. -/
  Al : Matrix (Fin dH) (Fin dH) ℝ
  /-- Residual four-branch channel mixing matrix $M_\ell$. -/
  mix : Matrix (Fin dH) (Fin (4 * dH)) ℝ

/-- Full 1D periodic Local--Global Neural Operator on `ZMod (2 * M)`. -/
@[ext]
structure LGNO1D (M d dH dMid r : ℕ) where
  /-- Scalar activation function $\sigma : \mathbb{R} \to \mathbb{R}$. -/
  act : ℝ → ℝ
  /-- Pointwise lifting affine layer $P_\theta : \mathbb{R}^{d+2} \to \mathbb{R}^{d_h}$. -/
  lift : NeuralNetwork.AffineLayer (d + 2) dH
  /-- Sequence of hidden 1D LGNO layers. -/
  layers : List (LGNOLayer1D M dH r)
  /-- First output-head affine layer $Q_1 : \mathbb{R}^{d_h} \to \mathbb{R}^{d_{\mathrm{mid}}}$. -/
  head₁ : NeuralNetwork.AffineLayer dH dMid
  /-- Second output-head affine layer $Q_2 : \mathbb{R}^{d_{\mathrm{mid}}} \to \mathbb{R}^d$. -/
  head₂ : NeuralNetwork.AffineLayer dMid d

/-- Full 2D periodic Local--Global Neural Operator on `ZMod (2 * H) × ZMod (2 * W)`. -/
@[ext]
structure LGNO2D (H W d dH dMid r : ℕ) where
  /-- Scalar activation function $\sigma : \mathbb{R} \to \mathbb{R}$. -/
  act : ℝ → ℝ
  /-- Pointwise lifting affine layer $P_\theta : \mathbb{R}^{d+4} \to \mathbb{R}^{d_h}$. -/
  lift : NeuralNetwork.AffineLayer (d + 4) dH
  /-- Sequence of hidden 2D LGNO layers. -/
  layers : List (LGNOLayer2D H W dH r)
  /-- First output-head affine layer $Q_1 : \mathbb{R}^{d_h} \to \mathbb{R}^{d_{\mathrm{mid}}}$. -/
  head₁ : NeuralNetwork.AffineLayer dH dMid
  /-- Second output-head affine layer $Q_2 : \mathbb{R}^{d_{\mathrm{mid}}} \to \mathbb{R}^d$. -/
  head₂ : NeuralNetwork.AffineLayer dMid d

end Papers.arxiv_2606_18221
