module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph Saxton, Katarzyna Saxton, "Some
   remarks on structured Keyfitz-Kranzer systems", arXiv:2607.28860,
   https://arxiv.org/abs/2607.28860, DOI: https://doi.org/10.1007/s10659-026-10220-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2607_28860.DeltaShocksTheta

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Pressureless Gas Dynamics and Projective Plane Parametrization

Formalization of Section 5.2.2 (Pressureless Gas – Relativistic and Nonrelativistic Cases,
lines 1587–1678) and Appendix A (Projection, lines 1681–1738) of Ralph Saxton and Katarzyna
Saxton, *Some remarks on structured Keyfitz-Kranzer systems* (`arXiv:2607.28860`,
`Ohio-finref4.tex`). All results are proved under standard Lean
axioms.

## Main declarations

- **Relativistic pressureless gas (`\re{J}`, `\re{T0}`, `\re{3x3}`, `\re{gasrel}`,
  `\re{sgasrel}`)**: `lorentzFactor`, `relMassDensity`, `relEnthalpy`, `relEnergy`, `relState`,
  `relContinuity_spacetime_iff`, `relEnergy_spacetime_iff`, `relMomentum_spacetime_iff`,
  `relState_isClassicalKKSol_iff`, `relState_deltaRH`, `relState_exists_deltaRH`,
  `relState_speed_bounds`, `relState_gasrel_third_coord_eq`, `erratum_gasrel_counterexample`.
- **Nonrelativistic limit and pressureless gas (`\re{3x3n}`, `\re{gasnon}`, `\re{sgasnon}`,
  Remark)**: `lorentzFactor_asymptotic_beta`, `lorentzFactor_sq_asymptotic_beta`,
  `lorentzFactor_asymptotic_c`, `lorentzFactor_sq_asymptotic_c`, `nonrelEnergy`, `nonrelState`,
  `tendsto_relMassDensity_atTop`, `tendsto_relEnergy_sub_restEnergy_atTop`,
  `nonrelState_isClassicalKKSol_iff`, `nonrelState_deltaRH`, `nonrelState_exists_deltaRH`,
  `nonrelState_speed_bounds`, `nonrelState_zero_internal_energy_deficit`,
  `nonrelState_zero_internal_energy_overdetermined`.
- **Appendix A: Projective plane & Möbius parametrization (`\re{pox}`–`\re{stij}`)**:
  `projPlane`, `mobiusProj`, `mobiusInv`, `projPlane_tangent_curve`, `linearIndependent_projPlane`,
  `projPlane_tangent_curve_ne_zero`, `projTan_tangent_curve_eq_mobiusProj`,
  `mobiusInv_comp_mobiusProj`, `mobiusProj_comp_mobiusInv`, `hasDerivAt_mobiusProj`,
  `hasDerivAt_comp_mobiusProj`, `mobiusProj_lt_iff`, `angle_lt_iff_tan_lt_iff_mobiusProj_lt`,
  `strictMonoOn_comp_mobiusProj`, `strictAntiOn_comp_mobiusProj`, `projTan_deltaRH_alpha`,
  `projTan_deltaRH_tij`, `phiTilde_projTan_eq_stij`, `stij_eq_fin4_of_basis`.

## Source correspondence

- `Ohio-finref4.tex`: Section 5.2.2 (`lines 1587–1678`) and
  Appendix A (`lines 1681–1738`).

## Formalization Notes

- **`\re{gasrel}` (line 1638 of `Ohio-finref4.tex`, `arXiv:2607.28860`)**: The source prints
  $\varrho\Theta_\sigma = [v]\sqrt{E_- E_+}(1, s,
  (\rho_+\sqrt{E_-}+\rho_-\sqrt{E_+})/(\sqrt{E_-}+\sqrt{E_+}))$, omitting $E_+$ and $E_-$ from
  the third-coordinate denominator inside the vector (which should be
  $E_+\sqrt{E_-}+E_-\sqrt{E_+}$, matching `\re{lin}`/`\re{wherelin}`; multiplying by
  $\sqrt{E_- E_+}$ gives $(\rho_+\sqrt{E_-}+\rho_-\sqrt{E_+})/(\sqrt{E_-}+\sqrt{E_+})$). We
  prove the repaired `\re{gasrel}` (`relState_deltaRH`), the exact denominator cancellation
  (`relState_gasrel_third_coord_eq`), and a counterexample on physical relativistic states
  (`erratum_gasrel_counterexample`).
- Routine domain hypotheses (`E ≠ 0`, `ρ ≠ 0`, `0 < E_- E_+`, `0 < ρ_- ρ_+`,
  `e_j + τ f_j ≠ 0`, `f_i - τ_{ij} f_j ≠ 0`, and `0 < (e_j + τ_- f_j)(e_j + τ_+ f_j)`) are
  made explicit; line 1648's intermediate prose typo $\Gamma^2 e = \Gamma\rho c^2 + \Gamma^2 e$
  is formalized with $\Gamma^2 \epsilon$ (`relEnergy_eq_massDensity_mul_add`).
-/

@[expose] public section

noncomputable section

open Asymptotics Filter Metric Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2607_28860

section Helpers

private lemma one_sub_sq_div_pos {c v : ℝ} (hc : 0 < c) (hvm : -c < v) (hvp : v < c) :
    0 < 1 - (v / c) ^ 2 := by
  have hlt : |v / c| < 1 := by
    rw [abs_div, abs_of_pos hc, div_lt_one hc, abs_lt]
    exact ⟨hvm, hvp⟩
  nlinarith [abs_lt.mp hlt]

private lemma spacetime_div_eq_zero_iff {c : ℝ} (hc : c ≠ 0) {a b : ℝ × ℝ → ℝ} {t x : ℝ}
    (hbx : DifferentiableAt ℝ (fun y ↦ b (t, y)) x) :
    (1 / c) * deriv (fun s ↦ a (s, x)) t + deriv (fun y ↦ b (t, y) / c) x = 0 ↔
      deriv (fun s ↦ a (s, x)) t + deriv (fun y ↦ b (t, y)) x = 0 := by
  have hdx : deriv (fun y ↦ b (t, y) / c) x = deriv (fun y ↦ b (t, y)) x / c := by
    simp only [div_eq_mul_inv]
    exact deriv_mul_const hbx (c⁻¹)
  rw [hdx, show (1 / c) * deriv (fun s ↦ a (s, x)) t + deriv (fun y ↦ b (t, y)) x / c =
      c⁻¹ * (deriv (fun s ↦ a (s, x)) t + deriv (fun y ↦ b (t, y)) x) by ring,
    mul_eq_zero, or_iff_right (inv_ne_zero hc)]

private lemma fin3_state_isClassicalKKSol_iff {u0 v u2 : ℝ × ℝ → ℝ}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {S : Set (ℝ × ℝ)}
    (hu : ∀ p, u p = !₂[u0 p, u0 p * v p, u2 p])
    (hu0_ne : ∀ t x, (t, x) ∈ S → u0 (t, x) ≠ 0)
    (hu0_t : ∀ t x, (t, x) ∈ S → DifferentiableAt ℝ (fun s ↦ u0 (s, x)) t)
    (hu0_x : ∀ t x, (t, x) ∈ S → DifferentiableAt ℝ (fun y ↦ u0 (t, y)) x)
    (hvt : ∀ t x, (t, x) ∈ S → DifferentiableAt ℝ (fun s ↦ v (s, x)) t)
    (hvx : ∀ t x, (t, x) ∈ S → DifferentiableAt ℝ (fun y ↦ v (t, y)) x)
    (hu2_t : ∀ t x, (t, x) ∈ S → DifferentiableAt ℝ (fun s ↦ u2 (s, x)) t)
    (hu2_x : ∀ t x, (t, x) ∈ S → DifferentiableAt ℝ (fun y ↦ u2 (t, y)) x) :
    IsClassicalKKSol (fun w ↦ projTan w 1 0) u S ↔
      ∀ t x, (t, x) ∈ S →
        deriv (fun s ↦ u0 (s, x)) t + deriv (fun y ↦ u0 (t, y) * v (t, y)) x = 0 ∧
        deriv (fun s ↦ u0 (s, x) * v (s, x)) t +
          deriv (fun y ↦ u0 (t, y) * v (t, y) ^ 2) x = 0 ∧
        deriv (fun s ↦ u2 (s, x)) t + deriv (fun y ↦ u2 (t, y) * v (t, y)) x = 0 := by
  have hpi_diff : ∀ {f₀ f₁ f₂ : ℝ → ℝ} {z : ℝ},
      DifferentiableAt ℝ f₀ z → DifferentiableAt ℝ f₁ z → DifferentiableAt ℝ f₂ z →
      DifferentiableAt ℝ (fun r ↦ (!₂[f₀ r, f₁ r, f₂ r] : EuclideanSpace ℝ (Fin 3))) z := by
    intro f₀ f₁ f₂ z hf₀ hf₁ hf₂
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.differentiableAt.comp z ?_
    exact differentiableAt_pi.mpr fun k ↦ by fin_cases k <;> assumption
  have hfin3_eq_zero : ∀ a b c : ℝ,
      (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
    intro a b c; constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) h
      · simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) h
      · simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2) h
    · rintro ⟨rfl, rfl, rfl⟩; ext k; fin_cases k <;> rfl
  have hderiv_fin3 : ∀ {f₀ f₁ f₂ : ℝ → ℝ} {z : ℝ},
      DifferentiableAt ℝ f₀ z → DifferentiableAt ℝ f₁ z → DifferentiableAt ℝ f₂ z →
      deriv (fun r ↦ (!₂[f₀ r, f₁ r, f₂ r] : EuclideanSpace ℝ (Fin 3))) z =
        !₂[deriv f₀ z, deriv f₁ z, deriv f₂ z] := by
    intro f₀ f₁ f₂ z hf₀ hf₁ hf₂
    ext k
    have hcomp := (EuclideanSpace.proj k).hasFDerivAt.comp_hasDerivAt z
      (hpi_diff hf₀ hf₁ hf₂).hasDerivAt
    have hk : HasDerivAt (fun r ↦ (!₂[f₀ r, f₁ r, f₂ r] : EuclideanSpace ℝ (Fin 3)) k)
        ((deriv (fun r ↦ (!₂[f₀ r, f₁ r, f₂ r] : EuclideanSpace ℝ (Fin 3))) z) k) z := hcomp
    fin_cases k
    · exact hk.unique hf₀.hasDerivAt
    · exact hk.unique hf₁.hasDerivAt
    · exact hk.unique hf₂.hasDerivAt
  rw [isClassicalKKSol_iff]
  refine ⟨fun h t x htx ↦ ?_, fun h t x htx ↦ ?_⟩
  · have hne : u0 (t, x) ≠ 0 := hu0_ne t x htx
    have hev_u0 : ∀ᶠ y in 𝓝 x, u0 (t, y) ≠ 0 :=
      (hu0_x t x htx).continuousAt.eventually_ne hne
    have hflux_ev : (fun y ↦ projTan (u (t, y)) 1 0 • u (t, y)) =ᶠ[𝓝 x]
        (fun y ↦ !₂[u0 (t, y) * v (t, y), u0 (t, y) * v (t, y) ^ 2, u2 (t, y) * v (t, y)]) :=
      hev_u0.mono fun y hy ↦ by
        dsimp only; rw [hu (t, y)]; ext k; fin_cases k <;> (simp [projTan_apply, hy]; ring)
    have hdt_u : deriv (fun s ↦ u (s, x)) t =
        !₂[deriv (fun s ↦ u0 (s, x)) t, deriv (fun s ↦ u0 (s, x) * v (s, x)) t,
          deriv (fun s ↦ u2 (s, x)) t] := by
      simp only [hu]
      exact hderiv_fin3 (hu0_t t x htx) ((hu0_t t x htx).mul (hvt t x htx)) (hu2_t t x htx)
    have hdx_flux : deriv (fun y ↦ projTan (u (t, y)) 1 0 • u (t, y)) x =
        !₂[deriv (fun y ↦ u0 (t, y) * v (t, y)) x,
          deriv (fun y ↦ u0 (t, y) * v (t, y) ^ 2) x,
          deriv (fun y ↦ u2 (t, y) * v (t, y)) x] := by
      rw [hflux_ev.deriv_eq]
      exact hderiv_fin3 ((hu0_x t x htx).mul (hvx t x htx))
        ((hu0_x t x htx).mul ((hvx t x htx).pow 2)) ((hu2_x t x htx).mul (hvx t x htx))
    have hpde := (h t x htx).2.2
    rw [hdt_u, hdx_flux] at hpde
    have hsum : (!₂[deriv (fun s ↦ u0 (s, x)) t + deriv (fun y ↦ u0 (t, y) * v (t, y)) x,
        deriv (fun s ↦ u0 (s, x) * v (s, x)) t + deriv (fun y ↦ u0 (t, y) * v (t, y) ^ 2) x,
        deriv (fun s ↦ u2 (s, x)) t + deriv (fun y ↦ u2 (t, y) * v (t, y)) x] :
        EuclideanSpace ℝ (Fin 3)) = 0 := by
      convert hpde using 1; ext k; fin_cases k <;> simp
    exact (hfin3_eq_zero _ _ _).mp hsum
  · have hne : u0 (t, x) ≠ 0 := hu0_ne t x htx
    have hev_u0 : ∀ᶠ y in 𝓝 x, u0 (t, y) ≠ 0 :=
      (hu0_x t x htx).continuousAt.eventually_ne hne
    have hflux_ev : (fun y ↦ projTan (u (t, y)) 1 0 • u (t, y)) =ᶠ[𝓝 x]
        (fun y ↦ !₂[u0 (t, y) * v (t, y), u0 (t, y) * v (t, y) ^ 2, u2 (t, y) * v (t, y)]) :=
      hev_u0.mono fun y hy ↦ by
        dsimp only; rw [hu (t, y)]; ext k; fin_cases k <;> (simp [projTan_apply, hy]; ring)
    have hdiff_t : DifferentiableAt ℝ (fun s ↦ u (s, x)) t := by
      simp only [hu]
      exact hpi_diff (hu0_t t x htx) ((hu0_t t x htx).mul (hvt t x htx)) (hu2_t t x htx)
    have hdiff_x : DifferentiableAt ℝ (fun y ↦ projTan (u (t, y)) 1 0 • u (t, y)) x := by
      rw [hflux_ev.differentiableAt_iff]
      exact hpi_diff ((hu0_x t x htx).mul (hvx t x htx))
        ((hu0_x t x htx).mul ((hvx t x htx).pow 2)) ((hu2_x t x htx).mul (hvx t x htx))
    refine ⟨hdiff_t, hdiff_x, ?_⟩
    have hdt_u : deriv (fun s ↦ u (s, x)) t =
        !₂[deriv (fun s ↦ u0 (s, x)) t, deriv (fun s ↦ u0 (s, x) * v (s, x)) t,
          deriv (fun s ↦ u2 (s, x)) t] := by
      simp only [hu]
      exact hderiv_fin3 (hu0_t t x htx) ((hu0_t t x htx).mul (hvt t x htx)) (hu2_t t x htx)
    have hdx_flux : deriv (fun y ↦ projTan (u (t, y)) 1 0 • u (t, y)) x =
        !₂[deriv (fun y ↦ u0 (t, y) * v (t, y)) x,
          deriv (fun y ↦ u0 (t, y) * v (t, y) ^ 2) x,
          deriv (fun y ↦ u2 (t, y) * v (t, y)) x] := by
      rw [hflux_ev.deriv_eq]
      exact hderiv_fin3 ((hu0_x t x htx).mul (hvx t x htx))
        ((hu0_x t x htx).mul ((hvx t x htx).pow 2)) ((hu2_x t x htx).mul (hvx t x htx))
    rw [hdt_u, hdx_flux]
    obtain ⟨h0, h1, h2⟩ := h t x htx
    ext k; fin_cases k <;> simp [h0, h1, h2]

private lemma linear_speed_bounds {c a b vMinus vPlus : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hcM : vMinus < c) (hv : vPlus < vMinus) (hcP : -c < vPlus) :
    let s := (vMinus * a + vPlus * b) / (a + b);
    -c < vPlus ∧ vPlus < s ∧ s < vMinus ∧ vMinus < c := by
  dsimp only
  have hden : 0 < a + b := add_pos ha hb
  refine ⟨hcP, ?_, ?_, hcM⟩
  · rw [lt_div_iff₀ hden]; nlinarith
  · rw [div_lt_iff₀ hden]; nlinarith

end Helpers

section RelativisticPressurelessGas

/-- Relativistic Lorentz factor $\Gamma = (1 - (v / c)^2)^{-1/2}$. -/
def lorentzFactor (c v : ℝ) : ℝ := (1 - (v / c) ^ 2) ^ (-(1 / 2 : ℝ))

theorem lorentzFactor_def (c : ℝ) :
    lorentzFactor c = fun v ↦ (1 - (v / c) ^ 2) ^ (-(1 / 2 : ℝ)) := rfl

@[simp, grind =]
theorem lorentzFactor_apply (c v : ℝ) :
    lorentzFactor c v = (1 - (v / c) ^ 2) ^ (-(1 / 2 : ℝ)) := rfl

/-- Relativistic mass density $\rho = \rho_0 \Gamma$. -/
def relMassDensity (ρ₀ c v : ℝ) : ℝ := ρ₀ * lorentzFactor c v

theorem relMassDensity_def (ρ₀ c : ℝ) :
    relMassDensity ρ₀ c = fun v ↦ ρ₀ * lorentzFactor c v := rfl

@[grind =]
theorem relMassDensity_apply (ρ₀ c v : ℝ) :
    relMassDensity ρ₀ c v = ρ₀ * lorentzFactor c v := rfl

/-- Relativistic enthalpy $e = \rho_0 c^2 + \epsilon$. -/
def relEnthalpy (ρ₀ c ε : ℝ) : ℝ := ρ₀ * c ^ 2 + ε

theorem relEnthalpy_def (ρ₀ c : ℝ) :
    relEnthalpy ρ₀ c = fun ε ↦ ρ₀ * c ^ 2 + ε := rfl

@[simp, grind =]
theorem relEnthalpy_apply (ρ₀ c ε : ℝ) : relEnthalpy ρ₀ c ε = ρ₀ * c ^ 2 + ε := rfl

/-- Relativistic energy density $E = \Gamma^2 e = \Gamma^2 (\rho_0 c^2 + \epsilon)$. -/
def relEnergy (c ρ₀ ε v : ℝ) : ℝ := lorentzFactor c v ^ 2 * relEnthalpy ρ₀ c ε

theorem relEnergy_def (c ρ₀ ε : ℝ) :
    relEnergy c ρ₀ ε = fun v ↦ lorentzFactor c v ^ 2 * relEnthalpy ρ₀ c ε := rfl

@[grind =]
theorem relEnergy_apply (c ρ₀ ε v : ℝ) :
    relEnergy c ρ₀ ε v = lorentzFactor c v ^ 2 * relEnthalpy ρ₀ c ε := rfl

/-- Relativistic 3-component pressureless gas state `(E, E * v, ρ)` (`\re{3x3}`). -/
def relState (E v ρ : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[E, E * v, ρ]

theorem relState_def (E v : ℝ) : relState E v = fun ρ ↦ !₂[E, E * v, ρ] := rfl

@[simp, grind =]
theorem relState_apply (E v ρ : ℝ) : relState E v ρ = !₂[E, E * v, ρ] := rfl

theorem lorentzFactor_pos {c v : ℝ} (hc : 0 < c) (hvm : -c < v) (hvp : v < c) :
    0 < lorentzFactor c v :=
  Real.rpow_pos_of_pos (one_sub_sq_div_pos hc hvm hvp) _

theorem lorentzFactor_sq {c v : ℝ} (hc : 0 < c) (hvm : -c < v) (hvp : v < c) :
    lorentzFactor c v ^ 2 = (1 - (v / c) ^ 2)⁻¹ := by
  have hpos := one_sub_sq_div_pos hc hvm hvp
  rw [lorentzFactor_apply, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le]
  norm_num [Real.rpow_neg_one]

theorem relEnthalpy_pos {ρ₀ c ε : ℝ} (hρ : 0 < ρ₀) (hc : c ≠ 0) (hε : 0 ≤ ε) :
    0 < relEnthalpy ρ₀ c ε := by
  rw [relEnthalpy_apply]; have : 0 < c ^ 2 := sq_pos_of_ne_zero hc; positivity

theorem relMassDensity_pos {ρ₀ c v : ℝ} (hρ : 0 < ρ₀) (hc : 0 < c) (hvm : -c < v) (hvp : v < c) :
    0 < relMassDensity ρ₀ c v :=
  mul_pos hρ (lorentzFactor_pos hc hvm hvp)

theorem relEnergy_pos {c ρ₀ ε v : ℝ} (hc : 0 < c) (hρ : 0 < ρ₀) (hε : 0 ≤ ε) (hvm : -c < v)
    (hvp : v < c) : 0 < relEnergy c ρ₀ ε v :=
  mul_pos (sq_pos_of_pos (lorentzFactor_pos hc hvm hvp)) (relEnthalpy_pos hρ hc.ne' hε)

/-- Corrected identity from line 1648: $E = \Gamma^2 e = \Gamma \rho c^2 + \Gamma^2 \epsilon$. -/
theorem relEnergy_eq_massDensity_mul_add (c ρ₀ ε v : ℝ) :
    relEnergy c ρ₀ ε v =
      lorentzFactor c v * relMassDensity ρ₀ c v * c ^ 2 + lorentzFactor c v ^ 2 * ε := by
  rw [relEnergy_apply, relEnthalpy_apply, relMassDensity_apply]; ring

/-- Spacetime continuity equation `\partial_\mu J^\mu = 0` is equivalent to `\re{J}`. -/
theorem relContinuity_spacetime_iff {c : ℝ} (hc : c ≠ 0) {ρ v : ℝ × ℝ → ℝ} {t x : ℝ}
    (hdx : DifferentiableAt ℝ (fun y ↦ ρ (t, y) * v (t, y)) x) :
    (1 / c) * deriv (fun s ↦ ρ (s, x)) t + deriv (fun y ↦ ρ (t, y) * (v (t, y) / c)) x = 0 ↔
      deriv (fun s ↦ ρ (s, x)) t + deriv (fun y ↦ ρ (t, y) * v (t, y)) x = 0 := by
  simpa only [mul_div_assoc] using spacetime_div_eq_zero_iff (b := fun p ↦ ρ p * v p) hc hdx

/-- Spacetime Bianchi identity `\partial_\mu T^{\mu 0} = 0` is equivalent to `\re{T0}`. -/
theorem relEnergy_spacetime_iff {c : ℝ} (hc : c ≠ 0) {E v : ℝ × ℝ → ℝ} {t x : ℝ}
    (hdx : DifferentiableAt ℝ (fun y ↦ E (t, y) * v (t, y)) x) :
    (1 / c) * deriv (fun s ↦ E (s, x)) t + deriv (fun y ↦ E (t, y) * (v (t, y) / c)) x = 0 ↔
      deriv (fun s ↦ E (s, x)) t + deriv (fun y ↦ E (t, y) * v (t, y)) x = 0 :=
  relContinuity_spacetime_iff hc hdx

/-- Spacetime Bianchi identity `\partial_\mu T^{\mu 1} = 0` is equivalent to
$(E v)_t + (E v^2)_x = 0$. -/
theorem relMomentum_spacetime_iff {c : ℝ} (hc : c ≠ 0) {E v : ℝ × ℝ → ℝ} {t x : ℝ}
    (hdt : DifferentiableAt ℝ (fun s ↦ E (s, x) * v (s, x)) t)
    (hdx : DifferentiableAt ℝ (fun y ↦ E (t, y) * v (t, y) ^ 2) x) :
    (1 / c) * deriv (fun s ↦ E (s, x) * (v (s, x) / c)) t +
        deriv (fun y ↦ E (t, y) * (v (t, y) / c) ^ 2) x = 0 ↔
      deriv (fun s ↦ E (s, x) * v (s, x)) t +
        deriv (fun y ↦ E (t, y) * v (t, y) ^ 2) x = 0 := by
  have hdt' : deriv (fun s ↦ E (s, x) * (v (s, x) / c)) t =
      deriv (fun s ↦ E (s, x) * v (s, x)) t / c := by
    simp only [div_eq_mul_inv, ← mul_assoc]
    exact deriv_mul_const hdt (c⁻¹)
  have hdx' : deriv (fun y ↦ E (t, y) * (v (t, y) / c) ^ 2) x =
      deriv (fun y ↦ E (t, y) * v (t, y) ^ 2) x / c ^ 2 := by
    simp only [div_eq_mul_inv, mul_pow, ← mul_assoc]
    rw [deriv_mul_const hdx (c⁻¹ ^ 2), inv_pow]
  rw [hdt', hdx', show (1 / c) * (deriv (fun s ↦ E (s, x) * v (s, x)) t / c) +
      deriv (fun y ↦ E (t, y) * v (t, y) ^ 2) x / c ^ 2 =
      (c ^ 2)⁻¹ * (deriv (fun s ↦ E (s, x) * v (s, x)) t +
        deriv (fun y ↦ E (t, y) * v (t, y) ^ 2) x) by ring,
    mul_eq_zero, or_iff_right (inv_ne_zero (pow_ne_zero 2 hc))]

/-- Relativistic conservation laws (`\re{T0}`, `(Ev)_t + (Ev^2)_x = 0`, `\re{J}`) coincide with
the Keyfitz–Kranzer PDE `IsClassicalKKSol (fun u ↦ projTan u 1 0) u S` on `relState`. -/
theorem relState_isClassicalKKSol_iff {E v ρ : ℝ × ℝ → ℝ}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {S : Set (ℝ × ℝ)}
    (hu : ∀ p, u p = relState (E p) (v p) (ρ p))
    (hE : ∀ t x, (t, x) ∈ S → u (t, x) 0 = E (t, x) ∧ E (t, x) ≠ 0)
    (hEt : ∀ t x, (t, x) ∈ S → DifferentiableAt ℝ (fun s ↦ E (s, x)) t)
    (hEx : ∀ t x, (t, x) ∈ S → DifferentiableAt ℝ (fun y ↦ E (t, y)) x)
    (hvt : ∀ t x, (t, x) ∈ S → DifferentiableAt ℝ (fun s ↦ v (s, x)) t)
    (hvx : ∀ t x, (t, x) ∈ S → DifferentiableAt ℝ (fun y ↦ v (t, y)) x)
    (hρt : ∀ t x, (t, x) ∈ S → DifferentiableAt ℝ (fun s ↦ ρ (s, x)) t)
    (hρx : ∀ t x, (t, x) ∈ S → DifferentiableAt ℝ (fun y ↦ ρ (t, y)) x) :
    IsClassicalKKSol (fun w ↦ projTan w 1 0) u S ↔
      ∀ t x, (t, x) ∈ S →
        deriv (fun s ↦ E (s, x)) t + deriv (fun y ↦ E (t, y) * v (t, y)) x = 0 ∧
        deriv (fun s ↦ E (s, x) * v (s, x)) t +
          deriv (fun y ↦ E (t, y) * v (t, y) ^ 2) x = 0 ∧
        deriv (fun s ↦ ρ (s, x)) t + deriv (fun y ↦ ρ (t, y) * v (t, y)) x = 0 :=
  fin3_state_isClassicalKKSol_iff (fun p ↦ by simpa [relState_apply] using hu p)
    (fun t x htx ↦ (hE t x htx).2) hEt hEx hvt hvx hρt hρx

/-- Relativistic delta-shock speed `\re{sgasrel}` and repaired `\re{gasrel}`, derived from
`DeltaShocksTheta.deltaRH_linear_formulas`. -/
theorem relState_deltaRH {ΘMinus ΘPlus Θσ : EuclideanSpace ℝ (Fin 3)}
    {EMinus EPlus vMinus vPlus ρMinus ρPlus rMinus rPlus ρ : ℝ}
    (hEM : 0 < EMinus) (hEP : 0 < EPlus) (hv : vPlus < vMinus)
    (huM : rMinus • ΘMinus = relState EMinus vMinus ρMinus)
    (huP : rPlus • ΘPlus = relState EPlus vPlus ρPlus)
    (hρ : ρ ≠ 0) (hθ0 : Θσ 0 ≠ 0)
    (hs1 : vPlus < projTan Θσ 1 0) (hs2 : projTan Θσ 1 0 < vMinus)
    (hful : ρ • Θσ =
      ((projTan Θσ 1 0 - vPlus) * rPlus) • ΘPlus +
        ((vMinus - projTan Θσ 1 0) * rMinus) • ΘMinus) :
    let s := projTan Θσ 1 0
    s = (vMinus * √EMinus + vPlus * √EPlus) / (√EMinus + √EPlus) ∧
      ((vMinus - s) * rMinus) • ΘMinus + ((s - vPlus) * rPlus) • ΘPlus =
        ((vMinus - vPlus) * √(EMinus * EPlus)) •
          !₂[1, s, (ρPlus * √EMinus + ρMinus * √EPlus) /
            (EPlus * √EMinus + EMinus * √EPlus)] := by
  dsimp only
  have hprod : 0 < (rMinus • ΘMinus) 0 * (rPlus • ΘPlus) 0 := by
    rw [huM, huP]; simp [mul_pos hEM hEP]
  have hvM : (rMinus • ΘMinus) 1 / (rMinus • ΘMinus) 0 = vMinus := by
    rw [huM]; simp [mul_div_cancel_left₀ _ hEM.ne']
  have hvP : (rPlus • ΘPlus) 1 / (rPlus • ΘPlus) 0 = vPlus := by
    rw [huP]; simp [mul_div_cancel_left₀ _ hEP.ne']
  have hlin := deltaRH_linear_formulas (i := 1) (j := 0) hprod (by rwa [hvM, hvP]) hρ hθ0
    (by rwa [hvP]) (by rwa [hvM]) (by rwa [hvP, hvM])
  obtain ⟨hs_root, _, _, hwedge, hvec⟩ := hlin
  have hsM_pos : 0 < √EMinus := Real.sqrt_pos.mpr hEM
  have hsP_pos : 0 < √EPlus := Real.sqrt_pos.mpr hEP
  have hden1 : EPlus * √EMinus + EMinus * √EPlus ≠ 0 := by positivity
  have hden2 : √EMinus + √EPlus ≠ 0 := (add_pos hsM_pos hsP_pos).ne'
  have hs_eq : projTan Θσ 1 0 = (vMinus * √EMinus + vPlus * √EPlus) / (√EMinus + √EPlus) := by
    rw [hs_root, linearSpeedRoot_apply, huM, huP]
    simp only [Fin.isValue, relState_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      abs_of_pos hEM, abs_of_pos hEP]
    rw [div_eq_div_iff hden1 hden2]
    have hE1 : √EMinus ^ 2 = EMinus := Real.sq_sqrt hEM.le
    have hE2 : √EPlus ^ 2 = EPlus := Real.sq_sqrt hEP.le
    calc (EPlus * vPlus * √EMinus + EMinus * vMinus * √EPlus) * (√EMinus + √EPlus)
        = (vMinus * √EMinus + vPlus * √EPlus) *
            (EPlus * √EMinus + EMinus * √EPlus) +
            (vMinus - vPlus) * EPlus * (EMinus - √EMinus ^ 2) +
            (vPlus - vMinus) * EMinus * (EPlus - √EPlus ^ 2) := by ring
      _ = (vMinus * √EMinus + vPlus * √EPlus) *
            (EPlus * √EMinus + EMinus * √EPlus) := by
          rw [hE1, hE2]; ring
  refine ⟨hs_eq, ?_⟩
  rw [add_comm, ← hful]
  ext k; fin_cases k
  · change (ρ • Θσ) 0 = _
    rw [hvec 0, ← hwedge 0, huM, huP]
    simp [projTan_apply, hθ0, Real.sign_of_pos hEM, mul_div_cancel_left₀ _ hEM.ne',
      mul_div_cancel_left₀ _ hEP.ne']
  · change (ρ • Θσ) 1 = _
    rw [hvec 1, ← hwedge 1, hs_eq, huM, huP]
    simp [Real.sign_of_pos hEM, mul_div_cancel_left₀ _ hEM.ne', mul_div_cancel_left₀ _ hEP.ne']
  · change (ρ • Θσ) 2 = _
    rw [hvec 2, huM, huP, linearWedgeCoord_apply]
    simp [Real.sign_of_pos hEM, abs_of_pos hEM, abs_of_pos hEP, mul_div_cancel_left₀ _ hEM.ne',
      mul_div_cancel_left₀ _ hEP.ne']

/-- Direct fixed-point existence and verification for relativistic pressureless gas states. -/
theorem relState_exists_deltaRH {EMinus EPlus vMinus vPlus ρMinus ρPlus : ℝ}
    (hEM : 0 < EMinus) (hEP : 0 < EPlus) (hv : vPlus < vMinus) :
    let uMinus := relState EMinus vMinus ρMinus
    let uPlus := relState EPlus vPlus ρPlus
    let ΘMinus := ‖uMinus‖⁻¹ • uMinus
    let ΘPlus := ‖uPlus‖⁻¹ • uPlus
    let s := (vMinus * √EMinus + vPlus * √EPlus) / (√EMinus + √EPlus)
    let w : EuclideanSpace ℝ (Fin 3) :=
      ((vMinus - vPlus) * √(EMinus * EPlus)) •
        !₂[1, s, (ρPlus * √EMinus + ρMinus * √EPlus) / (EPlus * √EMinus + EMinus * √EPlus)]
    let Θσ := ‖w‖⁻¹ • w
    let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun u ↦ projTan u 1 0
    w ≠ 0 ∧ Θσ ∈ sphere 0 1 ∧ projTan Θσ 1 0 = s ∧ vPlus < s ∧ s < vMinus ∧
      alphaMinus φ ΘMinus ‖uMinus‖ Θσ • ΘMinus +
        alphaPlus φ ΘPlus ‖uPlus‖ Θσ • ΘPlus = w ∧
      kkFixedPointMap φ ΘMinus ΘPlus ‖uMinus‖ ‖uPlus‖ Θσ = Θσ := by
  dsimp only
  set uMinus := relState EMinus vMinus ρMinus
  set uPlus := relState EPlus vPlus ρPlus
  set ΘMinus := ‖uMinus‖⁻¹ • uMinus
  set ΘPlus := ‖uPlus‖⁻¹ • uPlus
  set s := (vMinus * √EMinus + vPlus * √EPlus) / (√EMinus + √EPlus)
  set w : EuclideanSpace ℝ (Fin 3) :=
    ((vMinus - vPlus) * √(EMinus * EPlus)) •
      !₂[1, s, (ρPlus * √EMinus + ρMinus * √EPlus) / (EPlus * √EMinus + EMinus * √EPlus)]
  set Θσ := ‖w‖⁻¹ • w
  set φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun u ↦ projTan u 1 0
  have huM_ne : uMinus ≠ 0 := by
    intro h0
    have hE0 : EMinus = 0 := by
      simpa [uMinus] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    exact hEM.ne' hE0
  have huP_ne : uPlus ≠ 0 := by
    intro h0
    have hE0 : EPlus = 0 := by
      simpa [uPlus] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    exact hEP.ne' hE0
  have hnormM : ‖uMinus‖ ≠ 0 := norm_ne_zero_iff.mpr huM_ne
  have hnormP : ‖uPlus‖ ≠ 0 := norm_ne_zero_iff.mpr huP_ne
  have hw0 : 0 < w 0 := by
    have : 0 < √(EMinus * EPlus) := Real.sqrt_pos.mpr (mul_pos hEM hEP)
    simpa [w] using mul_pos (sub_pos.mpr hv) this
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) h0; simp [hw0.ne'] at this
  have hnorm_w : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hΘσ_sph : Θσ ∈ sphere 0 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnorm_w), inv_mul_cancel₀ hnorm_w.ne']
  have htauσ : projTan Θσ 1 0 = s := by
    have hprod_ne : (vMinus - vPlus) * √(EMinus * EPlus) ≠ 0 :=
      mul_ne_zero (sub_pos.mpr hv).ne' (Real.sqrt_pos.mpr (mul_pos hEM hEP)).ne'
    simp only [Θσ, projTan_apply, w, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [mul_div_mul_left _ _ (inv_ne_zero hnorm_w.ne'), mul_one, mul_div_cancel_left₀ _ hprod_ne]
  have hφM : φ ΘMinus = vMinus := by
    simp only [φ, ΘMinus, projTan_apply, uMinus, relState_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [mul_div_mul_left (EMinus * vMinus) EMinus (inv_ne_zero (by simpa [uMinus] using hnormM)),
      mul_div_cancel_left₀ _ hEM.ne']
  have hφP : φ ΘPlus = vPlus := by
    simp only [φ, ΘPlus, projTan_apply, uPlus, relState_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [mul_div_mul_left (EPlus * vPlus) EPlus (inv_ne_zero (by simpa [uPlus] using hnormP)),
      mul_div_cancel_left₀ _ hEP.ne']
  have hφσ : φ Θσ = s := htauσ
  have hsM : 0 < √EMinus := Real.sqrt_pos.mpr hEM
  have hsP : 0 < √EPlus := Real.sqrt_pos.mpr hEP
  have hden_s : √EMinus + √EPlus ≠ 0 := (add_pos hsM hsP).ne'
  have hden_w : EPlus * √EMinus + EMinus * √EPlus ≠ 0 := by positivity
  have hE1 : √EMinus ^ 2 = EMinus := Real.sq_sqrt hEM.le
  have hE2 : √EPlus ^ 2 = EPlus := Real.sq_sqrt hEP.le
  have hsqrt_prod : √EMinus * √EPlus = √(EMinus * EPlus) := (Real.sqrt_mul hEM.le EPlus).symm
  have hcomb : alphaMinus φ ΘMinus ‖uMinus‖ Θσ • ΘMinus +
      alphaPlus φ ΘPlus ‖uPlus‖ Θσ • ΘPlus = w := by
    simp only [alphaMinus_apply, alphaPlus_apply, hφM, hφP, hφσ, ΘMinus, ΘPlus, smul_smul,
      mul_assoc, mul_inv_cancel₀ hnormM, mul_inv_cancel₀ hnormP, mul_one]
    ext k; fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        uMinus, uPlus, w, s, relState_apply, Matrix.cons_val_zero, mul_one]
      rw [← hsqrt_prod]; field_simp [hden_s]
      linear_combination -(vMinus - vPlus) * √EPlus * hE1 - (vMinus - vPlus) * √EMinus * hE2
    · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        uMinus, uPlus, w, s, relState_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [← hsqrt_prod]; field_simp [hden_s]
      linear_combination -vMinus * (vMinus - vPlus) * √EPlus * hE1 -
        vPlus * (vMinus - vPlus) * √EMinus * hE2
    · simp only [Fin.reduceFinMk, PiLp.add_apply, Fin.isValue, PiLp.smul_apply, smul_eq_mul,
        uMinus, uPlus, w, s, relState_apply, Matrix.cons_val_two, Matrix.cons_val_zero,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
        Matrix.cons_val_one]
      rw [← hsqrt_prod]; field_simp [hden_s, hden_w]
      linear_combination -(vMinus - vPlus) * (√EPlus * ρMinus + √EMinus * ρPlus) * √EPlus * hE1 -
        (vMinus - vPlus) * (√EPlus * ρMinus + √EMinus * ρPlus) * √EMinus * hE2
  have hfix : kkFixedPointMap φ ΘMinus ΘPlus ‖uMinus‖ ‖uPlus‖ Θσ = Θσ := by
    rw [kkFixedPointMap_apply, rhoAmp_apply, hcomb]
  obtain ⟨_, hs_gt, hs_lt, _⟩ := linear_speed_bounds (c := max (|vMinus| + 1) (|vPlus| + 1))
    hsM hsP (by linarith [le_abs_self vMinus, le_max_left (|vMinus| + 1) (|vPlus| + 1)]) hv
    (by linarith [neg_abs_le vPlus, le_max_right (|vMinus| + 1) (|vPlus| + 1)])
  exact ⟨hw_ne, hΘσ_sph, htauσ, hs_gt, hs_lt, hcomb, hfix⟩

/-- Speed bounds `-c < vPlus < s < vMinus < c` (`line 1674`) in the relativistic case. -/
theorem relState_speed_bounds {c EMinus EPlus vMinus vPlus : ℝ}
    (hEM : 0 < EMinus) (hEP : 0 < EPlus) (hcM : vMinus < c) (hv : vPlus < vMinus)
    (hcP : -c < vPlus) :
    let s := (vMinus * √EMinus + vPlus * √EPlus) / (√EMinus + √EPlus);
    -c < vPlus ∧ vPlus < s ∧ s < vMinus ∧ vMinus < c :=
  linear_speed_bounds (Real.sqrt_pos.mpr hEM) (Real.sqrt_pos.mpr hEP) hcM hv hcP

/-- Exact denominator identity explaining `\re{gasrel}` at line 1638: multiplying the true
3rd component by $\sqrt{E_- E_+}$ cancels $E_+\sqrt{E_-} + E_-\sqrt{E_+}$ to
$\sqrt{E_-} + \sqrt{E_+}$. -/
theorem relState_gasrel_third_coord_eq {EMinus EPlus ρMinus ρPlus : ℝ}
    (hEM : 0 < EMinus) (hEP : 0 < EPlus) :
    √(EMinus * EPlus) *
        ((ρPlus * √EMinus + ρMinus * √EPlus) / (EPlus * √EMinus + EMinus * √EPlus)) =
      (ρPlus * √EMinus + ρMinus * √EPlus) / (√EMinus + √EPlus) := by
  have hsM : 0 < √EMinus := Real.sqrt_pos.mpr hEM
  have hsP : 0 < √EPlus := Real.sqrt_pos.mpr hEP
  have hden1 : EPlus * √EMinus + EMinus * √EPlus ≠ 0 := by positivity
  have hden2 : √EMinus + √EPlus ≠ 0 := (add_pos hsM hsP).ne'
  rw [mul_div_assoc', div_eq_div_iff hden1 hden2, Real.sqrt_mul hEM.le EPlus]
  have hE1 : √EMinus ^ 2 = EMinus := Real.sq_sqrt hEM.le
  have hE2 : √EPlus ^ 2 = EPlus := Real.sq_sqrt hEP.le
  calc √EMinus * √EPlus * (ρPlus * √EMinus + ρMinus * √EPlus) * (√EMinus + √EPlus)
      = (ρPlus * √EMinus + ρMinus * √EPlus) *
          (√EPlus ^ 2 * √EMinus + √EMinus ^ 2 * √EPlus) := by ring
    _ = (ρPlus * √EMinus + ρMinus * √EPlus) * (EPlus * √EMinus + EMinus * √EPlus) := by
        rw [hE1, hE2]

/-- Physical counterexample refuting the unscaled third-coordinate denominator printed in
`\re{gasrel}` (line 1638): for `c = 5`, `vMinus = 3`, `vPlus = 0`, `ρ₀Minus = ρ₀Plus = 1`,
`εMinus = εPlus = 0`, the true 3rd coordinate is `10 / 3` while the printed formula yields
`625 / 6`. -/
theorem erratum_gasrel_counterexample :
    let c : ℝ := 5
    let vMinus : ℝ := 3
    let vPlus : ℝ := 0
    let EMinus := relEnergy c 1 0 vMinus
    let EPlus := relEnergy c 1 0 vPlus
    let ρMinus := relMassDensity 1 c vMinus
    let ρPlus := relMassDensity 1 c vPlus
    let s := (vMinus * √EMinus + vPlus * √EPlus) / (√EMinus + √EPlus)
    let wTrue : EuclideanSpace ℝ (Fin 3) :=
      ((vMinus - vPlus) * √(EMinus * EPlus)) •
        !₂[1, s, (ρPlus * √EMinus + ρMinus * √EPlus) /
          (EPlus * √EMinus + EMinus * √EPlus)]
    let wPrinted : EuclideanSpace ℝ (Fin 3) :=
      ((vMinus - vPlus) * √(EMinus * EPlus)) •
        !₂[1, s, (ρPlus * √EMinus + ρMinus * √EPlus) / (√EMinus + √EPlus)]
    0 < EMinus ∧ 0 < EPlus ∧ -c < vPlus ∧ vPlus < vMinus ∧ vMinus < c ∧
      wTrue 2 = 10 / 3 ∧ wPrinted 2 = 625 / 6 ∧ wPrinted ≠ wTrue := by
  dsimp only
  have hlM : lorentzFactor 5 3 = 5 / 4 := by
    rw [lorentzFactor_apply]
    have h16 : (1 - (3 / 5 : ℝ) ^ 2) = (16 / 25 : ℝ) := by norm_num
    rw [h16, show (16 / 25 : ℝ) = ((4 / 5 : ℝ) ^ 2) by norm_num, Real.rpow_neg (by positivity),
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    norm_num
  have hlP : lorentzFactor 5 0 = 1 := by norm_num [lorentzFactor_apply]
  have hEM : relEnergy 5 1 0 3 = 625 / 16 := by
    rw [relEnergy_apply, relEnthalpy_apply, hlM]; norm_num
  have hEP : relEnergy 5 1 0 0 = 25 := by
    rw [relEnergy_apply, relEnthalpy_apply, hlP]; norm_num
  have hsEM : √(relEnergy 5 1 0 3) = 25 / 4 := by
    rw [hEM, show (625 / 16 : ℝ) = (25 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsEP : √(relEnergy 5 1 0 0) = 5 := by
    rw [hEP, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsProd : √(relEnergy 5 1 0 3 * relEnergy 5 1 0 0) = 125 / 4 := by
    rw [hEM, hEP, show (625 / 16 * 25 : ℝ) = (125 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hρM : relMassDensity 1 5 3 = 5 / 4 := by rw [relMassDensity_apply, hlM]; norm_num
  have hρP : relMassDensity 1 5 0 = 1 := by rw [relMassDensity_apply, hlP]; norm_num
  refine ⟨by rw [hEM]; norm_num, by rw [hEP]; norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_⟩
  · simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Matrix.cons_val_one]
    rw [hsProd, hsEM, hsEP, hEM, hEP, hρM, hρP]; norm_num
  · simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Matrix.cons_val_one]
    rw [hsProd, hsEM, hsEP, hρM, hρP]; norm_num
  · intro heq
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) heq
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Matrix.cons_val_one] at h2
    rw [hsProd, hsEM, hsEP, hEM, hEP, hρM, hρP] at h2
    norm_num at h2

end RelativisticPressurelessGas

section NonrelativisticPressurelessGas

/-- Nonrelativistic energy density $\mathcal{E} = \frac{1}{2}\rho v^2 + \epsilon$. -/
def nonrelEnergy (ρ v ε : ℝ) : ℝ := ρ * v ^ 2 / 2 + ε

theorem nonrelEnergy_def (ρ v : ℝ) :
    nonrelEnergy ρ v = fun ε ↦ ρ * v ^ 2 / 2 + ε := rfl

@[simp, grind =]
theorem nonrelEnergy_apply (ρ v ε : ℝ) : nonrelEnergy ρ v ε = ρ * v ^ 2 / 2 + ε := rfl

/-- Nonrelativistic 3-component pressureless gas state `(\rho, \rho v, \mathcal{E})`
(`\re{3x3n}`). -/
def nonrelState (ρ v E : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[ρ, ρ * v, E]

theorem nonrelState_def (ρ v : ℝ) : nonrelState ρ v = fun E ↦ !₂[ρ, ρ * v, E] := rfl

@[simp, grind =]
theorem nonrelState_apply (ρ v E : ℝ) : nonrelState ρ v E = !₂[ρ, ρ * v, E] := rfl

/-- Low-velocity Taylor expansion $\Gamma(\beta) = 1 + \frac{1}{2}\beta^2 + o(\beta^2)$ as
$\beta \to 0$. -/
theorem lorentzFactor_asymptotic_beta :
    (fun β : ℝ ↦ lorentzFactor 1 β - (1 + β ^ 2 / 2)) =o[𝓝 0] fun β : ℝ ↦ β ^ 2 := by
  have hd_sub : HasDerivAt (fun u : ℝ ↦ 1 - u) (0 - 1) 0 :=
    (hasDerivAt_const (0 : ℝ) 1).sub (hasDerivAt_id (0 : ℝ))
  have hd_rpow : HasDerivAt (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ)))
      (1 * (-(1 / 2 : ℝ)) * (1 - 0 : ℝ) ^ (-(1 / 2 : ℝ) - 1)) (1 - 0) :=
    (hasDerivAt_id' (1 - 0 : ℝ)).rpow_const (Or.inl (by norm_num))
  have hd : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ (-(1 / 2 : ℝ))) (1 / 2) 0 :=
    (hd_rpow.comp 0 hd_sub).congr_deriv (by norm_num)
  have ho := hasDerivAt_iff_isLittleO.mp hd
  have hsq_tend : Tendsto (fun β : ℝ ↦ β ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_pow 2).continuousAt (x := (0 : ℝ)) |>.tendsto
  have hcomp := ho.comp_tendsto hsq_tend
  refine hcomp.congr' (Filter.Eventually.of_forall fun β ↦ ?_)
    (Filter.Eventually.of_forall fun β ↦ by simp)
  simp only [Function.comp_apply, lorentzFactor_apply, div_one, sub_zero]
  norm_num; ring

/-- Low-velocity Taylor expansion $\Gamma(\beta)^2 = 1 + \beta^2 + o(\beta^2)$ as
$\beta \to 0$. -/
theorem lorentzFactor_sq_asymptotic_beta :
    (fun β : ℝ ↦ lorentzFactor 1 β ^ 2 - (1 + β ^ 2)) =o[𝓝 0] fun β : ℝ ↦ β ^ 2 := by
  have hd_sub : HasDerivAt (fun u : ℝ ↦ 1 - u) (0 - 1) 0 :=
    (hasDerivAt_const (0 : ℝ) 1).sub (hasDerivAt_id (0 : ℝ))
  have hd_inv : HasDerivAt (fun u : ℝ ↦ (1 - u)⁻¹) (1 : ℝ) 0 :=
    (hd_sub.inv (by norm_num)).congr_deriv (by norm_num)
  have ho := hasDerivAt_iff_isLittleO.mp hd_inv
  have hsq_tend : Tendsto (fun β : ℝ ↦ β ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_pow 2).continuousAt (x := (0 : ℝ)) |>.tendsto
  have hcomp := ho.comp_tendsto hsq_tend
  have hev : ∀ᶠ β : ℝ in 𝓝 0, ((fun x' : ℝ ↦ (1 - x')⁻¹ - (1 - 0)⁻¹ - (x' - 0) • (1 : ℝ)) ∘
      fun β : ℝ ↦ β ^ 2) β = lorentzFactor 1 β ^ 2 - (1 + β ^ 2) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
      with β hβ
    have hsq := lorentzFactor_sq (c := 1) (v := β) zero_lt_one (by linarith [hβ.1]) hβ.2
    rw [div_one] at hsq; simp only [Function.comp_apply, hsq]; ring
  exact hcomp.congr' hev (Filter.Eventually.of_forall fun β ↦ by simp)

/-- Low-velocity Taylor expansion $\Gamma = 1 + \frac{1}{2}(v/c)^2 + o((v/c)^2)$ as
$c \to \infty$. -/
theorem lorentzFactor_asymptotic_c (v : ℝ) :
    (fun c : ℝ ↦ lorentzFactor c v - (1 + (v / c) ^ 2 / 2)) =o[atTop]
      fun c : ℝ ↦ (v / c) ^ 2 := by
  have ht : Tendsto (fun c : ℝ ↦ v / c) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := v)).mul tendsto_inv_atTop_zero
  exact (lorentzFactor_asymptotic_beta.comp_tendsto ht).congr'
    (Filter.Eventually.of_forall fun c ↦ by simp [lorentzFactor_apply, div_one])
    (Filter.Eventually.of_forall fun c ↦ rfl)

/-- Low-velocity Taylor expansion $\Gamma^2 = 1 + (v/c)^2 + o((v/c)^2)$ as $c \to \infty$. -/
theorem lorentzFactor_sq_asymptotic_c (v : ℝ) :
    (fun c : ℝ ↦ lorentzFactor c v ^ 2 - (1 + (v / c) ^ 2)) =o[atTop]
      fun c : ℝ ↦ (v / c) ^ 2 := by
  have ht : Tendsto (fun c : ℝ ↦ v / c) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := v)).mul tendsto_inv_atTop_zero
  exact (lorentzFactor_sq_asymptotic_beta.comp_tendsto ht).congr'
    (Filter.Eventually.of_forall fun c ↦ by simp [lorentzFactor_apply, div_one])
    (Filter.Eventually.of_forall fun c ↦ rfl)

theorem tendsto_lorentzFactor_atTop (v : ℝ) :
    Tendsto (fun c : ℝ ↦ lorentzFactor c v) atTop (𝓝 1) := by
  have ht : Tendsto (fun c : ℝ ↦ 1 - (v / c) ^ 2) atTop (𝓝 1) := by
    have hv : Tendsto (fun c : ℝ ↦ v / c) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := v)).mul tendsto_inv_atTop_zero
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hv.pow 2)
  have hr : ContinuousAt (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) 1 :=
    Real.continuousAt_rpow_const 1 _ (Or.inl one_ne_zero)
  rw [show (1 : ℝ) = (1 : ℝ) ^ (-(1 / 2 : ℝ)) by norm_num]
  exact hr.tendsto.comp ht

/-- Nonrelativistic limit of mass density: $\rho = \rho_0 \Gamma \to \rho_0$ as $c \to \infty$. -/
theorem tendsto_relMassDensity_atTop (ρ₀ v : ℝ) :
    Tendsto (fun c : ℝ ↦ relMassDensity ρ₀ c v) atTop (𝓝 ρ₀) := by
  simpa [relMassDensity_apply] using (tendsto_const_nhds (x := ρ₀)).mul
    (tendsto_lorentzFactor_atTop v)

/-- Nonrelativistic limit of relativistic energy minus rest-mass energy (`lines 1647–1657`):
$E - \rho c^2 \to \frac{1}{2}\rho_0 v^2 + \epsilon$ as $c \to \infty$. -/
theorem tendsto_relEnergy_sub_restEnergy_atTop (ρ₀ v ε : ℝ) :
    Tendsto (fun c : ℝ ↦ relEnergy c ρ₀ ε v - relMassDensity ρ₀ c v * c ^ 2) atTop
      (𝓝 (nonrelEnergy ρ₀ v ε)) := by
  have hdiff : (fun c : ℝ ↦ (lorentzFactor c v ^ 2 - lorentzFactor c v) - (v / c) ^ 2 / 2)
      =o[atTop] fun c : ℝ ↦ (v / c) ^ 2 :=
    ((lorentzFactor_sq_asymptotic_c v).sub (lorentzFactor_asymptotic_c v)).congr'
      (Filter.Eventually.of_forall fun c ↦ by ring) (Filter.Eventually.of_forall fun c ↦ rfl)
  have hkin : Tendsto (fun c : ℝ ↦ (lorentzFactor c v ^ 2 - lorentzFactor c v) * c ^ 2)
      atTop (𝓝 (v ^ 2 / 2)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hbound := isLittleO_iff.mp hdiff (div_pos hδ (by positivity : 0 < v ^ 2 + 1))
    obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp hbound
    refine ⟨max M₁ 1, fun c hc ↦ ?_⟩
    have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hc)
    have hM := hM₁ c (le_trans (le_max_left _ _) hc)
    simp only [Real.norm_eq_abs, abs_sq] at hM
    rw [Real.dist_eq, show (lorentzFactor c v ^ 2 - lorentzFactor c v) * c ^ 2 - v ^ 2 / 2 =
        c ^ 2 * ((lorentzFactor c v ^ 2 - lorentzFactor c v) - (v / c) ^ 2 / 2) by
        field_simp [hc_pos.ne'], abs_mul, abs_of_pos (sq_pos_of_pos hc_pos)]
    calc c ^ 2 * |(lorentzFactor c v ^ 2 - lorentzFactor c v) - (v / c) ^ 2 / 2|
        ≤ c ^ 2 * (δ / (v ^ 2 + 1) * (v / c) ^ 2) :=
          mul_le_mul_of_nonneg_left hM (sq_nonneg c)
      _ = δ * (v ^ 2 / (v ^ 2 + 1)) := by field_simp [hc_pos.ne']
      _ < δ * 1 := mul_lt_mul_of_pos_left (div_lt_one (by positivity) |>.mpr (by linarith)) hδ
      _ = δ := mul_one δ
  have htot := ((tendsto_const_nhds (x := ρ₀)).mul hkin).add
    (((tendsto_lorentzFactor_atTop v).pow 2).mul (tendsto_const_nhds (x := ε)))
  refine htot.congr' (Filter.Eventually.of_forall fun c ↦ ?_) |>.trans ?_
  · rw [relEnergy_apply, relEnthalpy_apply, relMassDensity_apply]; ring
  · exact (congrArg 𝓝 (by rw [nonrelEnergy_apply]; ring)).le

/-- Nonrelativistic conservation laws coincide with `IsClassicalKKSol (fun u ↦ projTan u 1 0)`
on `nonrelState`. -/
theorem nonrelState_isClassicalKKSol_iff {ρ v E : ℝ × ℝ → ℝ}
    {u : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {S : Set (ℝ × ℝ)}
    (hu : ∀ p, u p = nonrelState (ρ p) (v p) (E p))
    (hρ : ∀ t x, (t, x) ∈ S → u (t, x) 0 = ρ (t, x) ∧ ρ (t, x) ≠ 0)
    (hρt : ∀ t x, (t, x) ∈ S → DifferentiableAt ℝ (fun s ↦ ρ (s, x)) t)
    (hρx : ∀ t x, (t, x) ∈ S → DifferentiableAt ℝ (fun y ↦ ρ (t, y)) x)
    (hvt : ∀ t x, (t, x) ∈ S → DifferentiableAt ℝ (fun s ↦ v (s, x)) t)
    (hvx : ∀ t x, (t, x) ∈ S → DifferentiableAt ℝ (fun y ↦ v (t, y)) x)
    (hEt : ∀ t x, (t, x) ∈ S → DifferentiableAt ℝ (fun s ↦ E (s, x)) t)
    (hEx : ∀ t x, (t, x) ∈ S → DifferentiableAt ℝ (fun y ↦ E (t, y)) x) :
    IsClassicalKKSol (fun w ↦ projTan w 1 0) u S ↔
      ∀ t x, (t, x) ∈ S →
        deriv (fun s ↦ ρ (s, x)) t + deriv (fun y ↦ ρ (t, y) * v (t, y)) x = 0 ∧
        deriv (fun s ↦ ρ (s, x) * v (s, x)) t +
          deriv (fun y ↦ ρ (t, y) * v (t, y) ^ 2) x = 0 ∧
        deriv (fun s ↦ E (s, x)) t + deriv (fun y ↦ E (t, y) * v (t, y)) x = 0 :=
  fin3_state_isClassicalKKSol_iff (fun p ↦ by rw [hu p, nonrelState_apply])
    (fun t x htx ↦ (hρ t x htx).2) hρt hρx hvt hvx hEt hEx

/-- Nonrelativistic delta-shock speed `\re{sgasnon}` and vector `\re{gasnon}`, derived from
`DeltaShocksTheta.deltaRH_linear_formulas`. -/
theorem nonrelState_deltaRH {ΘMinus ΘPlus Θσ : EuclideanSpace ℝ (Fin 3)}
    {ρMinus ρPlus vMinus vPlus EMinus EPlus rMinus rPlus ρ : ℝ}
    (hρM : 0 < ρMinus) (hρP : 0 < ρPlus) (hv : vPlus < vMinus)
    (huM : rMinus • ΘMinus = nonrelState ρMinus vMinus EMinus)
    (huP : rPlus • ΘPlus = nonrelState ρPlus vPlus EPlus)
    (hρ : ρ ≠ 0) (hθ0 : Θσ 0 ≠ 0)
    (hs1 : vPlus < projTan Θσ 1 0) (hs2 : projTan Θσ 1 0 < vMinus)
    (hful : ρ • Θσ =
      ((projTan Θσ 1 0 - vPlus) * rPlus) • ΘPlus +
        ((vMinus - projTan Θσ 1 0) * rMinus) • ΘMinus) :
    let s := projTan Θσ 1 0
    s = (vMinus * √ρMinus + vPlus * √ρPlus) / (√ρMinus + √ρPlus) ∧
      ((vMinus - s) * rMinus) • ΘMinus + ((s - vPlus) * rPlus) • ΘPlus =
        ((vMinus - vPlus) * √(ρMinus * ρPlus)) •
          !₂[1, s, (EMinus * √ρPlus + EPlus * √ρMinus) /
            (ρPlus * √ρMinus + ρMinus * √ρPlus)] := by
  dsimp only
  have hprod : 0 < (rMinus • ΘMinus) 0 * (rPlus • ΘPlus) 0 := by
    rw [huM, huP]; simp [mul_pos hρM hρP]
  have hvM : (rMinus • ΘMinus) 1 / (rMinus • ΘMinus) 0 = vMinus := by
    rw [huM]; simp [mul_div_cancel_left₀ _ hρM.ne']
  have hvP : (rPlus • ΘPlus) 1 / (rPlus • ΘPlus) 0 = vPlus := by
    rw [huP]; simp [mul_div_cancel_left₀ _ hρP.ne']
  have hlin := deltaRH_linear_formulas (i := 1) (j := 0) hprod (by rwa [hvM, hvP]) hρ hθ0
    (by rwa [hvP]) (by rwa [hvM]) (by rwa [hvP, hvM])
  obtain ⟨hs_root, _, _, hwedge, hvec⟩ := hlin
  have hsM : 0 < √ρMinus := Real.sqrt_pos.mpr hρM
  have hsP : 0 < √ρPlus := Real.sqrt_pos.mpr hρP
  have hden1 : ρPlus * √ρMinus + ρMinus * √ρPlus ≠ 0 := by positivity
  have hden2 : √ρMinus + √ρPlus ≠ 0 := (add_pos hsM hsP).ne'
  have hs_eq : projTan Θσ 1 0 = (vMinus * √ρMinus + vPlus * √ρPlus) / (√ρMinus + √ρPlus) := by
    rw [hs_root, linearSpeedRoot_apply, huM, huP]
    simp only [Fin.isValue, nonrelState_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      abs_of_pos hρM, abs_of_pos hρP]
    rw [div_eq_div_iff hden1 hden2]
    have hR1 : √ρMinus ^ 2 = ρMinus := Real.sq_sqrt hρM.le
    have hR2 : √ρPlus ^ 2 = ρPlus := Real.sq_sqrt hρP.le
    calc (ρPlus * vPlus * √ρMinus + ρMinus * vMinus * √ρPlus) * (√ρMinus + √ρPlus)
        = (vMinus * √ρMinus + vPlus * √ρPlus) * (ρPlus * √ρMinus + ρMinus * √ρPlus) +
            (vMinus - vPlus) * ρPlus * (ρMinus - √ρMinus ^ 2) +
            (vPlus - vMinus) * ρMinus * (ρPlus - √ρPlus ^ 2) := by ring
      _ = (vMinus * √ρMinus + vPlus * √ρPlus) * (ρPlus * √ρMinus + ρMinus * √ρPlus) := by
          rw [hR1, hR2]; ring
  refine ⟨hs_eq, ?_⟩
  rw [add_comm, ← hful]
  ext k; fin_cases k
  · change (ρ • Θσ) 0 = _
    rw [hvec 0, ← hwedge 0, huM, huP]
    simp [projTan_apply, hθ0, Real.sign_of_pos hρM, mul_div_cancel_left₀ _ hρM.ne',
      mul_div_cancel_left₀ _ hρP.ne']
  · change (ρ • Θσ) 1 = _
    rw [hvec 1, ← hwedge 1, hs_eq, huM, huP]
    simp [Real.sign_of_pos hρM, mul_div_cancel_left₀ _ hρM.ne', mul_div_cancel_left₀ _ hρP.ne']
  · change (ρ • Θσ) 2 = _
    rw [hvec 2, huM, huP, linearWedgeCoord_apply]
    simp [Real.sign_of_pos hρM, abs_of_pos hρM, abs_of_pos hρP, mul_div_cancel_left₀ _ hρM.ne',
      mul_div_cancel_left₀ _ hρP.ne', add_comm]

/-- Direct fixed-point existence and verification for nonrelativistic pressureless gas states. -/
theorem nonrelState_exists_deltaRH {ρMinus ρPlus vMinus vPlus EMinus EPlus : ℝ}
    (hρM : 0 < ρMinus) (hρP : 0 < ρPlus) (hv : vPlus < vMinus) :
    let uMinus := nonrelState ρMinus vMinus EMinus
    let uPlus := nonrelState ρPlus vPlus EPlus
    let ΘMinus := ‖uMinus‖⁻¹ • uMinus
    let ΘPlus := ‖uPlus‖⁻¹ • uPlus
    let s := (vMinus * √ρMinus + vPlus * √ρPlus) / (√ρMinus + √ρPlus)
    let w : EuclideanSpace ℝ (Fin 3) :=
      ((vMinus - vPlus) * √(ρMinus * ρPlus)) •
        !₂[1, s, (EMinus * √ρPlus + EPlus * √ρMinus) / (ρPlus * √ρMinus + ρMinus * √ρPlus)]
    let Θσ := ‖w‖⁻¹ • w
    let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun u ↦ projTan u 1 0
    w ≠ 0 ∧ Θσ ∈ sphere 0 1 ∧ projTan Θσ 1 0 = s ∧ vPlus < s ∧ s < vMinus ∧
      alphaMinus φ ΘMinus ‖uMinus‖ Θσ • ΘMinus +
        alphaPlus φ ΘPlus ‖uPlus‖ Θσ • ΘPlus = w ∧
      kkFixedPointMap φ ΘMinus ΘPlus ‖uMinus‖ ‖uPlus‖ Θσ = Θσ := by
  dsimp only
  set uMinus := nonrelState ρMinus vMinus EMinus
  set uPlus := nonrelState ρPlus vPlus EPlus
  set ΘMinus := ‖uMinus‖⁻¹ • uMinus
  set ΘPlus := ‖uPlus‖⁻¹ • uPlus
  set s := (vMinus * √ρMinus + vPlus * √ρPlus) / (√ρMinus + √ρPlus)
  set w : EuclideanSpace ℝ (Fin 3) :=
    ((vMinus - vPlus) * √(ρMinus * ρPlus)) •
      !₂[1, s, (EMinus * √ρPlus + EPlus * √ρMinus) / (ρPlus * √ρMinus + ρMinus * √ρPlus)]
  set Θσ := ‖w‖⁻¹ • w
  set φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun u ↦ projTan u 1 0
  have huM_ne : uMinus ≠ 0 := by
    intro h0
    have hρ0 : ρMinus = 0 := by
      simpa [uMinus] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    exact hρM.ne' hρ0
  have huP_ne : uPlus ≠ 0 := by
    intro h0
    have hρ0 : ρPlus = 0 := by
      simpa [uPlus] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    exact hρP.ne' hρ0
  have hnormM : ‖uMinus‖ ≠ 0 := norm_ne_zero_iff.mpr huM_ne
  have hnormP : ‖uPlus‖ ≠ 0 := norm_ne_zero_iff.mpr huP_ne
  have hprod_ne : (vMinus - vPlus) * √(ρMinus * ρPlus) ≠ 0 :=
    mul_ne_zero (sub_pos.mpr hv).ne' (Real.sqrt_pos.mpr (mul_pos hρM hρP)).ne'
  have hw0 : 0 < w 0 := by
    have : 0 < √(ρMinus * ρPlus) := Real.sqrt_pos.mpr (mul_pos hρM hρP)
    simpa [w] using mul_pos (sub_pos.mpr hv) this
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) h0; simp [hw0.ne'] at this
  have hnorm_w : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hΘσ_sph : Θσ ∈ sphere 0 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnorm_w), inv_mul_cancel₀ hnorm_w.ne']
  have htauσ : projTan Θσ 1 0 = s := by
    simp only [Θσ, projTan_apply, w, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [mul_div_mul_left _ _ (inv_ne_zero hnorm_w.ne'), mul_one, mul_div_cancel_left₀ _ hprod_ne]
  have hφM : φ ΘMinus = vMinus := by
    simp only [φ, ΘMinus, projTan_apply, uMinus, nonrelState_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [mul_div_mul_left (ρMinus * vMinus) ρMinus (inv_ne_zero (by simpa [uMinus] using hnormM)),
      mul_div_cancel_left₀ _ hρM.ne']
  have hφP : φ ΘPlus = vPlus := by
    simp only [φ, ΘPlus, projTan_apply, uPlus, nonrelState_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [mul_div_mul_left (ρPlus * vPlus) ρPlus (inv_ne_zero (by simpa [uPlus] using hnormP)),
      mul_div_cancel_left₀ _ hρP.ne']
  have hφσ : φ Θσ = s := htauσ
  have hsM : 0 < √ρMinus := Real.sqrt_pos.mpr hρM
  have hsP : 0 < √ρPlus := Real.sqrt_pos.mpr hρP
  have hden_s : √ρMinus + √ρPlus ≠ 0 := (add_pos hsM hsP).ne'
  have hden_w : ρPlus * √ρMinus + ρMinus * √ρPlus ≠ 0 := by positivity
  have hR1 : √ρMinus ^ 2 = ρMinus := Real.sq_sqrt hρM.le
  have hR2 : √ρPlus ^ 2 = ρPlus := Real.sq_sqrt hρP.le
  have hsqrt_prod : √ρMinus * √ρPlus = √(ρMinus * ρPlus) := (Real.sqrt_mul hρM.le ρPlus).symm
  have hcomb : alphaMinus φ ΘMinus ‖uMinus‖ Θσ • ΘMinus +
      alphaPlus φ ΘPlus ‖uPlus‖ Θσ • ΘPlus = w := by
    simp only [alphaMinus_apply, alphaPlus_apply, hφM, hφP, hφσ, ΘMinus, ΘPlus, smul_smul,
      mul_assoc, mul_inv_cancel₀ hnormM, mul_inv_cancel₀ hnormP, mul_one]
    ext k; fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        uMinus, uPlus, w, s, nonrelState_apply, Matrix.cons_val_zero, mul_one]
      rw [← hsqrt_prod]; field_simp [hden_s]
      linear_combination -(vMinus - vPlus) * √ρPlus * hR1 - (vMinus - vPlus) * √ρMinus * hR2
    · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        uMinus, uPlus, w, s, nonrelState_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [← hsqrt_prod]; field_simp [hden_s]
      linear_combination -vMinus * (vMinus - vPlus) * √ρPlus * hR1 -
        vPlus * (vMinus - vPlus) * √ρMinus * hR2
    · simp only [Fin.reduceFinMk, PiLp.add_apply, Fin.isValue, PiLp.smul_apply, smul_eq_mul,
        uMinus, uPlus, w, s, nonrelState_apply, Matrix.cons_val_two, Matrix.cons_val_zero,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
        Matrix.cons_val_one]
      rw [← hsqrt_prod]; field_simp [hden_s, hden_w]
      linear_combination -(vMinus - vPlus) * (√ρPlus * EMinus + √ρMinus * EPlus) * √ρPlus * hR1 -
        (vMinus - vPlus) * (√ρPlus * EMinus + √ρMinus * EPlus) * √ρMinus * hR2
  have hfix : kkFixedPointMap φ ΘMinus ΘPlus ‖uMinus‖ ‖uPlus‖ Θσ = Θσ := by
    rw [kkFixedPointMap_apply, rhoAmp_apply, hcomb]
  obtain ⟨_, hs_gt, hs_lt, _⟩ := linear_speed_bounds (c := max (|vMinus| + 1) (|vPlus| + 1))
    hsM hsP (by linarith [le_abs_self vMinus, le_max_left (|vMinus| + 1) (|vPlus| + 1)]) hv
    (by linarith [neg_abs_le vPlus, le_max_right (|vMinus| + 1) (|vPlus| + 1)])
  exact ⟨hw_ne, hΘσ_sph, htauσ, hs_gt, hs_lt, hcomb, hfix⟩

/-- Speed bounds `-c < vPlus < s < vMinus < c` (`line 1674`) in the nonrelativistic case. -/
theorem nonrelState_speed_bounds {c ρMinus ρPlus vMinus vPlus : ℝ}
    (hρM : 0 < ρMinus) (hρP : 0 < ρPlus) (hcM : vMinus < c) (hv : vPlus < vMinus)
    (hcP : -c < vPlus) :
    let s := (vMinus * √ρMinus + vPlus * √ρPlus) / (√ρMinus + √ρPlus);
    -c < vPlus ∧ vPlus < s ∧ s < vMinus ∧ vMinus < c :=
  linear_speed_bounds (Real.sqrt_pos.mpr hρM) (Real.sqrt_pos.mpr hρP) hcM hv hcP

/-- Energy-deficit identity (`Remark`, lines 1675–1678): when internal energy vanishes
(`εMinus = εPlus = 0`), the singular energy ratio `w 2 / w 0` strictly exceeds `s^2 / 2` by the
exact positive kinetic dissipation `(√(ρMinus * ρPlus) * (vMinus - vPlus)^2) /
(2 * (√ρMinus + √ρPlus)^2)`. -/
theorem nonrelState_zero_internal_energy_deficit {ρMinus ρPlus vMinus vPlus : ℝ}
    (hρM : 0 < ρMinus) (hρP : 0 < ρPlus) (hv : vPlus < vMinus) :
    let EMinus := nonrelEnergy ρMinus vMinus 0
    let EPlus := nonrelEnergy ρPlus vPlus 0
    let s := (vMinus * √ρMinus + vPlus * √ρPlus) / (√ρMinus + √ρPlus)
    let w : EuclideanSpace ℝ (Fin 3) :=
      ((vMinus - vPlus) * √(ρMinus * ρPlus)) •
        !₂[1, s, (EMinus * √ρPlus + EPlus * √ρMinus) / (ρPlus * √ρMinus + ρMinus * √ρPlus)]
    w 2 / w 0 - s ^ 2 / 2 =
        (√(ρMinus * ρPlus) * (vMinus - vPlus) ^ 2) / (2 * (√ρMinus + √ρPlus) ^ 2) ∧
      0 < w 2 / w 0 - s ^ 2 / 2 := by
  dsimp only
  have hsM : 0 < √ρMinus := Real.sqrt_pos.mpr hρM
  have hsP : 0 < √ρPlus := Real.sqrt_pos.mpr hρP
  have hden_s : √ρMinus + √ρPlus ≠ 0 := (add_pos hsM hsP).ne'
  have hden_w : ρPlus * √ρMinus + ρMinus * √ρPlus ≠ 0 := by positivity
  have hprod_ne : (vMinus - vPlus) * √(ρMinus * ρPlus) ≠ 0 :=
    mul_ne_zero (sub_pos.mpr hv).ne' (Real.sqrt_pos.mpr (mul_pos hρM hρP)).ne'
  have hR1 : √ρMinus ^ 2 = ρMinus := Real.sq_sqrt hρM.le
  have hR2 : √ρPlus ^ 2 = ρPlus := Real.sq_sqrt hρP.le
  have hratio : (nonrelEnergy ρMinus vMinus 0 * √ρPlus + nonrelEnergy ρPlus vPlus 0 * √ρMinus) /
      (ρPlus * √ρMinus + ρMinus * √ρPlus) =
      (√ρMinus * vMinus ^ 2 + √ρPlus * vPlus ^ 2) / (2 * (√ρMinus + √ρPlus)) := by
    simp only [nonrelEnergy_apply, add_zero]
    rw [div_eq_div_iff hden_w (by positivity : 2 * (√ρMinus + √ρPlus) ≠ 0)]
    calc (ρMinus * vMinus ^ 2 / 2 * √ρPlus + ρPlus * vPlus ^ 2 / 2 * √ρMinus) *
            (2 * (√ρMinus + √ρPlus))
        = (√ρMinus * vMinus ^ 2 + √ρPlus * vPlus ^ 2) * (ρPlus * √ρMinus + ρMinus * √ρPlus) +
            (ρMinus - √ρMinus ^ 2) *
              (√ρPlus * (√ρMinus + √ρPlus) * vMinus ^ 2 -
                √ρPlus * (√ρMinus * vMinus ^ 2 + √ρPlus * vPlus ^ 2)) +
            (ρPlus - √ρPlus ^ 2) *
              (√ρMinus * (√ρMinus + √ρPlus) * vPlus ^ 2 -
                √ρMinus * (√ρMinus * vMinus ^ 2 + √ρPlus * vPlus ^ 2)) := by ring
      _ = (√ρMinus * vMinus ^ 2 + √ρPlus * vPlus ^ 2) * (ρPlus * √ρMinus + ρMinus * √ρPlus) := by
          rw [hR1, hR2]; ring
  have hid : ((nonrelEnergy ρMinus vMinus 0 * √ρPlus + nonrelEnergy ρPlus vPlus 0 * √ρMinus) /
        (ρPlus * √ρMinus + ρMinus * √ρPlus)) -
        ((vMinus * √ρMinus + vPlus * √ρPlus) / (√ρMinus + √ρPlus)) ^ 2 / 2 =
      (√(ρMinus * ρPlus) * (vMinus - vPlus) ^ 2) / (2 * (√ρMinus + √ρPlus) ^ 2) := by
    rw [hratio, div_pow, Real.sqrt_mul hρM.le ρPlus]
    field_simp [hden_s]; ring
  have hw_div : (((vMinus - vPlus) * √(ρMinus * ρPlus)) •
        (!₂[1, (vMinus * √ρMinus + vPlus * √ρPlus) / (√ρMinus + √ρPlus),
          (nonrelEnergy ρMinus vMinus 0 * √ρPlus + nonrelEnergy ρPlus vPlus 0 * √ρMinus) /
            (ρPlus * √ρMinus + ρMinus * √ρPlus)] : EuclideanSpace ℝ (Fin 3))) 2 /
      (((vMinus - vPlus) * √(ρMinus * ρPlus)) •
        (!₂[1, (vMinus * √ρMinus + vPlus * √ρPlus) / (√ρMinus + √ρPlus),
          (nonrelEnergy ρMinus vMinus 0 * √ρPlus + nonrelEnergy ρPlus vPlus 0 * √ρMinus) /
            (ρPlus * √ρMinus + ρMinus * √ρPlus)] : EuclideanSpace ℝ (Fin 3))) 0 =
      (nonrelEnergy ρMinus vMinus 0 * √ρPlus + nonrelEnergy ρPlus vPlus 0 * √ρMinus) /
        (ρPlus * √ρMinus + ρMinus * √ρPlus) := by
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_two, Matrix.cons_val_zero,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      Matrix.cons_val_one]
    rw [mul_div_mul_left _ _ hprod_ne, div_one]
  rw [hw_div, hid]
  exact ⟨rfl, by positivity⟩

/-- Overdetermination of the zero-internal-energy (`ε = 0`) pressureless system (`Remark`,
lines 1675–1678): no admissible delta-shock solution `(ρ, Θσ)` can lie on the zero-internal-energy
manifold `(ρ • Θσ) 2 = (ρ • Θσ) 1 ^ 2 / (2 * (ρ • Θσ) 0)`. -/
theorem nonrelState_zero_internal_energy_overdetermined
    {ΘMinus ΘPlus Θσ : EuclideanSpace ℝ (Fin 3)}
    {ρMinus ρPlus vMinus vPlus rMinus rPlus ρ : ℝ}
    (hρM : 0 < ρMinus) (hρP : 0 < ρPlus) (hv : vPlus < vMinus)
    (huM : rMinus • ΘMinus = nonrelState ρMinus vMinus (nonrelEnergy ρMinus vMinus 0))
    (huP : rPlus • ΘPlus = nonrelState ρPlus vPlus (nonrelEnergy ρPlus vPlus 0))
    (hρ : ρ ≠ 0) (hθ0 : Θσ 0 ≠ 0)
    (hs1 : vPlus < projTan Θσ 1 0) (hs2 : projTan Θσ 1 0 < vMinus)
    (hful : ρ • Θσ =
      ((projTan Θσ 1 0 - vPlus) * rPlus) • ΘPlus +
        ((vMinus - projTan Θσ 1 0) * rMinus) • ΘMinus) :
    (ρ • Θσ) 2 ≠ (ρ • Θσ) 1 ^ 2 / (2 * (ρ • Θσ) 0) := by
  obtain ⟨hs_eq, hvec⟩ := nonrelState_deltaRH hρM hρP hv huM huP hρ hθ0 hs1 hs2 hful
  have hw_eq : ρ • Θσ =
      ((vMinus - vPlus) * √(ρMinus * ρPlus)) •
        !₂[1, projTan Θσ 1 0,
          (nonrelEnergy ρMinus vMinus 0 * √ρPlus + nonrelEnergy ρPlus vPlus 0 * √ρMinus) /
            (ρPlus * √ρMinus + ρMinus * √ρPlus)] := by
    rw [hful, add_comm, hvec]
  obtain ⟨_, hpos⟩ := nonrelState_zero_internal_energy_deficit hρM hρP hv
  rw [← hs_eq, ← hw_eq] at hpos
  have hw0 : (ρ • Θσ) 0 ≠ 0 := by simp [hρ, hθ0]
  have hs_def : projTan Θσ 1 0 = (ρ • Θσ) 1 / (ρ • Θσ) 0 := by
    simp only [projTan_apply, PiLp.smul_apply, smul_eq_mul]
    exact (mul_div_mul_left _ _ hρ).symm
  intro hman
  rw [hman, hs_def] at hpos
  have hzero : ((ρ • Θσ) 1 ^ 2 / (2 * (ρ • Θσ) 0)) / (ρ • Θσ) 0 -
      ((ρ • Θσ) 1 / (ρ • Θσ) 0) ^ 2 / 2 = 0 := by
    field_simp [hw0]; ring
  linarith

end NonrelativisticPressurelessGas

section ProjectivePlaneAndMobius

variable {n : ℕ}

/-- Orthogonal projection `P_{ij}(u) = u_i e_i + u_j e_j` onto the `ij`-coordinate plane
(`\re{pox}`). -/
def projPlane (i j : Fin n) (u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single i (u i) + EuclideanSpace.single j (u j)

theorem projPlane_def (i j : Fin n) :
    projPlane i j = fun u ↦ EuclideanSpace.single i (u i) + EuclideanSpace.single j (u j) := rfl

@[simp, grind =]
theorem projPlane_apply (i j : Fin n) (u : EuclideanSpace ℝ (Fin n)) :
    projPlane i j u = EuclideanSpace.single i (u i) + EuclideanSpace.single j (u j) := rfl

/-- Möbius ratio `\tau_{ij}(\tau) = (e_i + \tau f_i) / (e_j + \tau f_j)` (`\re{fin5}`). -/
def mobiusProj (e f : EuclideanSpace ℝ (Fin n)) (i j : Fin n) (τ : ℝ) : ℝ :=
  (e i + τ * f i) / (e j + τ * f j)

theorem mobiusProj_def (e f : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    mobiusProj e f i j = fun τ ↦ (e i + τ * f i) / (e j + τ * f j) := rfl

@[simp, grind =]
theorem mobiusProj_apply (e f : EuclideanSpace ℝ (Fin n)) (i j : Fin n) (τ : ℝ) :
    mobiusProj e f i j τ = (e i + τ * f i) / (e j + τ * f j) := rfl

/-- Inverse Möbius map `\tau(\tau_{ij}) = (\tau_{ij} e_j - e_i) / (f_i - \tau_{ij} f_j)`
(`\re{fin6}`). -/
def mobiusInv (e f : EuclideanSpace ℝ (Fin n)) (i j : Fin n) (τij : ℝ) : ℝ :=
  (τij * e j - e i) / (f i - τij * f j)

theorem mobiusInv_def (e f : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    mobiusInv e f i j = fun τij ↦ (τij * e j - e i) / (f i - τij * f j) := rfl

@[simp, grind =]
theorem mobiusInv_apply (e f : EuclideanSpace ℝ (Fin n)) (i j : Fin n) (τij : ℝ) :
    mobiusInv e f i j τij = (τij * e j - e i) / (f i - τij * f j) := rfl

/-- Coordinate `i` of `projPlane i j u` equals `u i` when `i ≠ j`. -/
theorem projPlane_coord_left {i j : Fin n} (hij : i ≠ j) (u : EuclideanSpace ℝ (Fin n)) :
    projPlane i j u i = u i := by
  simp [projPlane_apply, hij.symm]

/-- Coordinate `j` of `projPlane i j u` equals `u j` when `i ≠ j`. -/
theorem projPlane_coord_right {i j : Fin n} (hij : i ≠ j) (u : EuclideanSpace ℝ (Fin n)) :
    projPlane i j u j = u j := by
  simp [projPlane_apply, hij]

theorem projPlane_coord_of_ne {i j k : Fin n} (hki : k ≠ i) (hkj : k ≠ j)
    (u : EuclideanSpace ℝ (Fin n)) : projPlane i j u k = 0 := by
  simp [projPlane_apply, hki, hkj]

/-- Projection formula `\re{pox}` for `Θ(γ) = (1 + τ^2)^{-1/2} (e + τ • f)`. -/
theorem projPlane_tangent_curve (e f : EuclideanSpace ℝ (Fin n)) (i j : Fin n) (τ : ℝ) :
    projPlane i j ((1 + τ ^ 2) ^ (-(1 / 2 : ℝ)) • (e + τ • f)) =
      (1 + τ ^ 2) ^ (-(1 / 2 : ℝ)) •
        (EuclideanSpace.single i (e i + f i * τ) + EuclideanSpace.single j (e j + f j * τ)) := by
  ext k
  simp only [projPlane_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  split_ifs <;> ring

/-- Linear independence of `projPlane i j e` and `projPlane i j f` when `i ≠ j` and
`e j * f i ≠ e i * f j` (`line 1693`). -/
theorem linearIndependent_projPlane {e f : EuclideanSpace ℝ (Fin n)} {i j : Fin n}
    (hij : i ≠ j) (hdet : e j * f i ≠ e i * f j) :
    LinearIndependent ℝ ![projPlane i j e, projPlane i j f] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hg
  have hj := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) hg
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, projPlane_coord_left hij, projPlane_coord_right hij,
    PiLp.zero_apply] at hi hj
  have h1 : (e j * f i - e i * f j) * g 0 = 0 := by linear_combination f i * hj - f j * hi
  have h2 : (e j * f i - e i * f j) * g 1 = 0 := by linear_combination e j * hi - e i * hj
  have hg0 : g 0 = 0 := (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hdet)
  have hg1 : g 1 = 0 := (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hdet)
  intro k; fin_cases k <;> assumption

/-- Nonvanishing of `projPlane i j ((1 + τ^2)^{-1/2} (e + τ • f))` (`line 1686`). -/
theorem projPlane_tangent_curve_ne_zero {e f : EuclideanSpace ℝ (Fin n)} {i j : Fin n}
    (hij : i ≠ j) (hdet : e j * f i ≠ e i * f j) (τ : ℝ) :
    projPlane i j ((1 + τ ^ 2) ^ (-(1 / 2 : ℝ)) • (e + τ • f)) ≠ 0 := by
  intro h0
  have hrpow : (1 + τ ^ 2) ^ (-(1 / 2 : ℝ)) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) h0
  have hj := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) h0
  simp only [projPlane_coord_left hij, projPlane_coord_right hij, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, mul_eq_zero, or_iff_right hrpow] at hi hj
  apply hdet
  linear_combination f i * hj - f j * hi

/-- Projective ratio of `(1 + τ^2)^{-1/2} (e + τ • f)` equals `mobiusProj e f i j τ`
(`\re{fin5}`). -/
theorem projTan_tangent_curve_eq_mobiusProj (e f : EuclideanSpace ℝ (Fin n)) (i j : Fin n)
    (τ : ℝ) :
    projTan ((1 + τ ^ 2) ^ (-(1 / 2 : ℝ)) • (e + τ • f)) i j = mobiusProj e f i j τ := by
  have hrpow : (1 + τ ^ 2) ^ (-(1 / 2 : ℝ)) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  simp only [projTan_apply, mobiusProj_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  rw [mul_div_mul_left _ _ hrpow]

/-- Left inverse `mobiusInv ∘ mobiusProj = id` (`\re{fin6}`). -/
theorem mobiusInv_comp_mobiusProj {e f : EuclideanSpace ℝ (Fin n)} {i j : Fin n}
    (hdet : e j * f i ≠ e i * f j) {τ : ℝ} (hden : e j + τ * f j ≠ 0) :
    mobiusInv e f i j (mobiusProj e f i j τ) = τ := by
  rw [mobiusInv_apply, mobiusProj_apply]
  have hden' : f i - (e i + τ * f i) / (e j + τ * f j) * f j ≠ 0 := by
    intro h0; apply hdet
    have hm := congrArg (· * (e j + τ * f j)) h0
    rw [sub_mul, mul_right_comm _ (f j), div_mul_cancel₀ _ hden, zero_mul] at hm
    linarith
  rw [div_eq_iff hden']
  apply mul_right_cancel₀ hden
  rw [sub_mul, mul_assoc τ, sub_mul, mul_right_comm _ (e j), div_mul_cancel₀ _ hden,
    mul_right_comm _ (f j), div_mul_cancel₀ _ hden]
  ring

/-- Right inverse `mobiusProj ∘ mobiusInv = id` (`\re{fin5}` and `\re{fin6}`). -/
theorem mobiusProj_comp_mobiusInv {e f : EuclideanSpace ℝ (Fin n)} {i j : Fin n}
    (hdet : e j * f i ≠ e i * f j) {τij : ℝ} (hden : f i - τij * f j ≠ 0) :
    mobiusProj e f i j (mobiusInv e f i j τij) = τij := by
  rw [mobiusProj_apply, mobiusInv_apply]
  have hden' : e j + (τij * e j - e i) / (f i - τij * f j) * f j ≠ 0 := by
    intro h0; apply hdet
    have hm := congrArg (· * (f i - τij * f j)) h0
    rw [add_mul, mul_right_comm _ (f j), div_mul_cancel₀ _ hden, zero_mul] at hm
    linarith
  rw [div_eq_iff hden']
  apply mul_right_cancel₀ hden
  rw [add_mul, mul_assoc τij, add_mul, mul_right_comm _ (f i), div_mul_cancel₀ _ hden,
    mul_right_comm _ (f j), div_mul_cancel₀ _ hden]
  ring

/-- Derivative of the Möbius projection `dτ_{ij}/dτ = (e_j f_i - e_i f_j)/(e_j + τ f_j)^2`
(`line 1713`). -/
theorem hasDerivAt_mobiusProj (e f : EuclideanSpace ℝ (Fin n)) (i j : Fin n) {τ : ℝ}
    (hden : e j + τ * f j ≠ 0) :
    HasDerivAt (mobiusProj e f i j) ((e j * f i - e i * f j) / (e j + τ * f j) ^ 2) τ := by
  have hd_num : HasDerivAt (fun t : ℝ ↦ e i + t * f i) (0 + 1 * f i) τ :=
    (hasDerivAt_const τ (e i)).add ((hasDerivAt_id τ).mul_const (f i))
  have hd_den : HasDerivAt (fun t : ℝ ↦ e j + t * f j) (0 + 1 * f j) τ :=
    (hasDerivAt_const τ (e j)).add ((hasDerivAt_id τ).mul_const (f j))
  refine (hd_num.fun_div hd_den hden).congr_deriv ?_
  ring

/-- Chain rule `\tilde{\phi}'(\tau) = \tilde{\phi}'(\tau_{ij}) \frac{e_j f_i - e_i f_j}
{(e_j + \tau f_j)^2}` (`\re{tox}`, `line 1713`). -/
theorem hasDerivAt_comp_mobiusProj {φtilde : ℝ → ℝ} {e f : EuclideanSpace ℝ (Fin n)}
    {i j : Fin n} {τ : ℝ} (hφ : DifferentiableAt ℝ φtilde (mobiusProj e f i j τ))
    (hden : e j + τ * f j ≠ 0) :
    HasDerivAt (fun t ↦ φtilde (mobiusProj e f i j t))
      (deriv φtilde (mobiusProj e f i j τ) * ((e j * f i - e i * f j) / (e j + τ * f j) ^ 2))
      τ :=
  hφ.hasDerivAt.comp τ (hasDerivAt_mobiusProj e f i j hden)

/-- Order preservation `τ_- < τ_+ ↔ τ_{ij-} < τ_{ij+}` when `e_j f_i > e_i f_j` and the
denominator keeps constant sign `(e_j + τ_- f_j)(e_j + τ_+ f_j) > 0` (`line 1714`). -/
theorem mobiusProj_lt_iff {e f : EuclideanSpace ℝ (Fin n)} {i j : Fin n}
    (hdet : e i * f j < e j * f i) {τMinus τPlus : ℝ}
    (hden : 0 < (e j + τMinus * f j) * (e j + τPlus * f j)) :
    mobiusProj e f i j τMinus < mobiusProj e f i j τPlus ↔ τMinus < τPlus := by
  have hdiff : mobiusProj e f i j τPlus - mobiusProj e f i j τMinus =
      (e j * f i - e i * f j) * (τPlus - τMinus) /
        ((e j + τMinus * f j) * (e j + τPlus * f j)) := by
    rw [mobiusProj_apply, mobiusProj_apply,
      div_sub_div _ _ (right_ne_zero_of_mul hden.ne') (left_ne_zero_of_mul hden.ne')]
    exact congrArg₂ (· / ·) (by ring) (by ring)
  rw [← sub_pos, hdiff, div_pos_iff_of_pos_right hden,
    mul_pos_iff_of_pos_left (sub_pos.mpr hdet), sub_pos]

/-- Combined angle–tangent–projective ordering `γ_- < γ_+ ↔ τ_- < τ_+ ↔ τ_{ij-} < τ_{ij+}`
(`line 1714`). -/
theorem angle_lt_iff_tan_lt_iff_mobiusProj_lt {e f : EuclideanSpace ℝ (Fin n)} {i j : Fin n}
    (hdet : e i * f j < e j * f i) {γMinus γPlus : ℝ}
    (hγM : γMinus ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hγP : γPlus ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hden : 0 < (e j + Real.tan γMinus * f j) * (e j + Real.tan γPlus * f j)) :
    (γMinus < γPlus ↔ Real.tan γMinus < Real.tan γPlus) ∧
      (Real.tan γMinus < Real.tan γPlus ↔
        mobiusProj e f i j (Real.tan γMinus) < mobiusProj e f i j (Real.tan γPlus)) :=
  ⟨(Real.strictMonoOn_tan.lt_iff_lt hγM hγP).symm, (mobiusProj_lt_iff hdet hden).symm⟩

/-- Monotonicity transfer (`line 1714`): if `e_j f_i > e_i f_j` and `(φtilde ∘ mobiusProj)' > 0`
on `(τMinus, τPlus)` where `e_j + τ f_j` does not vanish on `[τMinus, τPlus]`, then `φtilde` is
strictly increasing on `[mobiusProj τMinus, mobiusProj τPlus]`. -/
theorem strictMonoOn_comp_mobiusProj {φtilde : ℝ → ℝ} {e f : EuclideanSpace ℝ (Fin n)}
    {i j : Fin n} {τMinus τPlus : ℝ} (hdet : e i * f j < e j * f i) (hτ : τMinus < τPlus)
    (hden_Icc : ∀ τ ∈ Icc τMinus τPlus, e j + τ * f j ≠ 0)
    (hφ_cont : ContinuousOn φtilde (Icc (mobiusProj e f i j τMinus) (mobiusProj e f i j τPlus)))
    (hφ_diff : ∀ τ ∈ Ioo τMinus τPlus,
      DifferentiableAt ℝ φtilde (mobiusProj e f i j τ))
    (hderiv_pos : ∀ τ ∈ Ioo τMinus τPlus,
      0 < deriv (fun t ↦ φtilde (mobiusProj e f i j t)) τ) :
    StrictMonoOn φtilde (Icc (mobiusProj e f i j τMinus) (mobiusProj e f i j τPlus)) := by
  have hden_prod : ∀ a ∈ Icc τMinus τPlus, ∀ b ∈ Icc τMinus τPlus,
      0 < (e j + a * f j) * (e j + b * f j) := by
    intro a ha b hb
    by_contra hle; push Not at hle
    have ha_ne : e j + a * f j ≠ 0 := hden_Icc a ha
    have hb_ne : e j + b * f j ≠ 0 := hden_Icc b hb
    have hlt : (e j + a * f j) * (e j + b * f j) < 0 :=
      lt_of_le_of_ne hle (mul_ne_zero ha_ne hb_ne)
    set ga := e j + a * f j
    set gb := e j + b * f j
    have hden_ab : |ga| + |gb| ≠ 0 := (add_pos (abs_pos.mpr ha_ne) (abs_pos.mpr hb_ne)).ne'
    set τ₀ := (|gb| * a + |ga| * b) / (|ga| + |gb|)
    have hτ₀_ge : min a b ≤ τ₀ := by
      rw [le_div_iff₀ (add_pos (abs_pos.mpr ha_ne) (abs_pos.mpr hb_ne))]
      nlinarith [min_le_left a b, min_le_right a b, abs_nonneg ga, abs_nonneg gb]
    have hτ₀_le : τ₀ ≤ max a b := by
      rw [div_le_iff₀ (add_pos (abs_pos.mpr ha_ne) (abs_pos.mpr hb_ne))]
      nlinarith [le_max_left a b, le_max_right a b, abs_nonneg ga, abs_nonneg gb]
    have hτ₀_mem : τ₀ ∈ Icc τMinus τPlus :=
      ⟨le_trans (le_min ha.1 hb.1) hτ₀_ge, le_trans hτ₀_le (max_le ha.2 hb.2)⟩
    apply hden_Icc τ₀ hτ₀_mem
    have hnum0 : |gb| * ga + |ga| * gb = 0 := by
      rcases mul_neg_iff.mp hlt with ⟨hga, hgb⟩ | ⟨hga, hgb⟩
      · rw [abs_of_pos hga, abs_of_neg hgb]; ring
      · rw [abs_of_neg hga, abs_of_pos hgb]; ring
    calc e j + τ₀ * f j
        = e j * ((|ga| + |gb|) / (|ga| + |gb|)) +
            ((|gb| * a + |ga| * b) / (|ga| + |gb|)) * f j := by
          rw [div_self hden_ab, mul_one]
      _ = (|gb| * ga + |ga| * gb) / (|ga| + |gb|) := by dsimp [ga, gb]; ring
      _ = 0 := by rw [hnum0, zero_div]
  have hmob_mono : StrictMonoOn (mobiusProj e f i j) (Icc τMinus τPlus) :=
    fun a ha b hb hab ↦ (mobiusProj_lt_iff hdet (hden_prod a ha b hb)).mpr hab
  have hmob_cont : ContinuousOn (mobiusProj e f i j) (Icc τMinus τPlus) :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousOn.div
      (continuous_const.add (continuous_id.mul continuous_const)).continuousOn hden_Icc
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hφ_cont fun y hy ↦ ?_
  rw [interior_Icc] at hy
  obtain ⟨τ, hτ_mem, rfl⟩ := intermediate_value_Ioo hτ.le hmob_cont hy
  have hd := hasDerivAt_comp_mobiusProj (hφ_diff τ hτ_mem)
    (hden_Icc τ (Ioo_subset_Icc_self hτ_mem))
  have hpos_fac : 0 < (e j * f i - e i * f j) / (e j + τ * f j) ^ 2 :=
    div_pos (sub_pos.mpr hdet) (sq_pos_of_ne_zero (hden_Icc τ (Ioo_subset_Icc_self hτ_mem)))
  have hdp := hderiv_pos τ hτ_mem
  rw [hd.deriv] at hdp
  exact (mul_pos_iff_of_pos_right hpos_fac).mp hdp

/-- Antitonicity transfer (`line 1714`): if `e_j f_i > e_i f_j` and `(φtilde ∘ mobiusProj)' < 0`
on `(τMinus, τPlus)` where `e_j + τ f_j` does not vanish on `[τMinus, τPlus]`, then `φtilde` is
strictly decreasing on `[mobiusProj τMinus, mobiusProj τPlus]`. -/
theorem strictAntiOn_comp_mobiusProj {φtilde : ℝ → ℝ} {e f : EuclideanSpace ℝ (Fin n)}
    {i j : Fin n} {τMinus τPlus : ℝ} (hdet : e i * f j < e j * f i) (hτ : τMinus < τPlus)
    (hden_Icc : ∀ τ ∈ Icc τMinus τPlus, e j + τ * f j ≠ 0)
    (hφ_cont : ContinuousOn φtilde (Icc (mobiusProj e f i j τMinus) (mobiusProj e f i j τPlus)))
    (hφ_diff : ∀ τ ∈ Ioo τMinus τPlus,
      DifferentiableAt ℝ φtilde (mobiusProj e f i j τ))
    (hderiv_neg : ∀ τ ∈ Ioo τMinus τPlus,
      deriv (fun t ↦ φtilde (mobiusProj e f i j t)) τ < 0) :
    StrictAntiOn φtilde (Icc (mobiusProj e f i j τMinus) (mobiusProj e f i j τPlus)) := by
  have hmono := strictMonoOn_comp_mobiusProj (φtilde := fun y ↦ -φtilde y) hdet hτ hden_Icc
    hφ_cont.neg (fun τ hτ' ↦ (hφ_diff τ hτ').neg) fun τ hτ' ↦ by
      have hd := (hφ_diff τ hτ').hasDerivAt.comp τ
        (hasDerivAt_mobiusProj e f i j (hden_Icc τ (Ioo_subset_Icc_self hτ')))
      have hd_neg : HasDerivAt (fun t ↦ -φtilde (mobiusProj e f i j t))
          (-(deriv φtilde (mobiusProj e f i j τ) *
            ((e j * f i - e i * f j) / (e j + τ * f j) ^ 2))) τ := hd.neg
      rw [hd_neg.deriv, ← hd.deriv]
      exact neg_pos.mpr (hderiv_neg τ hτ')
  exact fun a ha b hb hab ↦ neg_lt_neg_iff.mp (hmono ha hb hab)

/-- Quotient formula `\re{more}` for `\tau_{ij\sigma}` in terms of `\alpha_\pm`. -/
theorem projTan_deltaRH_alpha {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {ΘMinus ΘPlus Θσ : EuclideanSpace ℝ (Fin n)} {rMinus rPlus ρ : ℝ} {i j : Fin n}
    (hful : ρ • Θσ =
      ((φ Θσ - φ ΘPlus) * rPlus) • ΘPlus + ((φ ΘMinus - φ Θσ) * rMinus) • ΘMinus)
    (hden : alphaPlus φ ΘPlus rPlus Θσ * ΘPlus j +
      alphaMinus φ ΘMinus rMinus Θσ * ΘMinus j ≠ 0) :
    projTan Θσ i j =
      (alphaPlus φ ΘPlus rPlus Θσ * ΘPlus i + alphaMinus φ ΘMinus rMinus Θσ * ΘMinus i) /
        (alphaPlus φ ΘPlus rPlus Θσ * ΘPlus j + alphaMinus φ ΘMinus rMinus Θσ * ΘMinus j) := by
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hful
  have hj := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) hful
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi hj
  have hj' : ρ * Θσ j ≠ 0 := by
    rw [hj]; simpa [alphaPlus_apply, alphaMinus_apply] using hden
  have hρ : ρ ≠ 0 := left_ne_zero_of_mul hj'
  have hθj : Θσ j ≠ 0 := right_ne_zero_of_mul hj'
  rw [projTan_apply, ← mul_div_mul_left (Θσ i) (Θσ j) hρ, hi, hj]
  simp [alphaPlus_apply, alphaMinus_apply]

/-- Self-consistency equation `\re{tij}` for `\tau_{ij\sigma}` when
`\phi(\Theta_\sigma) = \tilde{\phi}(\tau_{ij\sigma})`. -/
theorem projTan_deltaRH_tij {φ : EuclideanSpace ℝ (Fin n) → ℝ} {φtilde : ℝ → ℝ}
    {ΘMinus ΘPlus Θσ : EuclideanSpace ℝ (Fin n)} {rMinus rPlus ρ : ℝ} {i j : Fin n}
    (hφσ : φ Θσ = φtilde (projTan Θσ i j))
    (hful : ρ • Θσ =
      ((φ Θσ - φ ΘPlus) * rPlus) • ΘPlus + ((φ ΘMinus - φ Θσ) * rMinus) • ΘMinus)
    (hden : ((φ ΘMinus * rMinus * ΘMinus j - φ ΘPlus * rPlus * ΘPlus j) -
      φtilde (projTan Θσ i j) * (rMinus * ΘMinus j - rPlus * ΘPlus j)) ≠ 0) :
    let τijσ := projTan Θσ i j
    τijσ =
      ((φtilde τijσ - φ ΘPlus) * rPlus * ΘPlus i -
          (φtilde τijσ - φ ΘMinus) * rMinus * ΘMinus i) /
        ((φtilde τijσ - φ ΘPlus) * rPlus * ΘPlus j -
          (φtilde τijσ - φ ΘMinus) * rMinus * ΘMinus j) ∧
    τijσ =
      ((φ ΘMinus * rMinus * ΘMinus i - φ ΘPlus * rPlus * ΘPlus i) -
          φtilde τijσ * (rMinus * ΘMinus i - rPlus * ΘPlus i)) /
        ((φ ΘMinus * rMinus * ΘMinus j - φ ΘPlus * rPlus * ΘPlus j) -
          φtilde τijσ * (rMinus * ΘMinus j - rPlus * ΘPlus j)) := by
  dsimp only
  have hden' : alphaPlus φ ΘPlus rPlus Θσ * ΘPlus j +
      alphaMinus φ ΘMinus rMinus Θσ * ΘMinus j ≠ 0 := by
    simp only [alphaPlus_apply, alphaMinus_apply, hφσ]
    rw [show (φtilde (projTan Θσ i j) - φ ΘPlus) * rPlus * ΘPlus j +
        (φ ΘMinus - φtilde (projTan Θσ i j)) * rMinus * ΘMinus j =
      (φ ΘMinus * rMinus * ΘMinus j - φ ΘPlus * rPlus * ΘPlus j) -
        φtilde (projTan Θσ i j) * (rMinus * ΘMinus j - rPlus * ΘPlus j) by ring]
    exact hden
  have hq := projTan_deltaRH_alpha (i := i) (j := j) hful hden'
  simp only [alphaPlus_apply, alphaMinus_apply, hφσ] at hq
  refine ⟨?_, ?_⟩
  · exact hq.trans (congrArg₂ (· / ·) (by ring) (by ring))
  · exact hq.trans (congrArg₂ (· / ·) (by ring) (by ring))

/-- Projective shock-speed equation `\re{stij}`:
`\tilde{\phi}(\tau_{ij\sigma}) = ([\phi r \Theta_j] \tau_{ij\sigma} - [\phi r \Theta_i]) /
([r \Theta_j] \tau_{ij\sigma} - [r \Theta_i])`. -/
theorem phiTilde_projTan_eq_stij {φ : EuclideanSpace ℝ (Fin n) → ℝ} {φtilde : ℝ → ℝ}
    {ΘMinus ΘPlus Θσ : EuclideanSpace ℝ (Fin n)} {rMinus rPlus ρ : ℝ} {i j : Fin n}
    (hφσ : φ Θσ = φtilde (projTan Θσ i j))
    (hful : ρ • Θσ =
      ((φ Θσ - φ ΘPlus) * rPlus) • ΘPlus + ((φ ΘMinus - φ Θσ) * rMinus) • ΘMinus)
    (hρ : ρ ≠ 0) (hj : Θσ j ≠ 0)
    (hden : ((rMinus * ΘMinus j - rPlus * ΘPlus j) * projTan Θσ i j -
      (rMinus * ΘMinus i - rPlus * ΘPlus i)) ≠ 0) :
    let τijσ := projTan Θσ i j
    φtilde τijσ =
      ((φ ΘMinus * rMinus * ΘMinus j - φ ΘPlus * rPlus * ΘPlus j) * τijσ -
          (φ ΘMinus * rMinus * ΘMinus i - φ ΘPlus * rPlus * ΘPlus i)) /
        ((rMinus * ΘMinus j - rPlus * ΘPlus j) * τijσ -
          (rMinus * ΘMinus i - rPlus * ΘPlus i)) := by
  dsimp only
  rw [← hφσ]
  exact deltaRH_speed_projTan hful hρ hj hden

/-- Footnote on line 1736: substituting
`\tau_{ij\sigma} = \mathrm{mobiusProj}\,e\,f\,i\,j\,\tau_\sigma` with
`\Theta_\pm = \cos\gamma_\pm\,e + \sin\gamma_\pm\,f` transforms `\re{stij}` into `\re{fin4}`. -/
theorem stij_eq_fin4_of_basis {e f ΘMinus ΘPlus : EuclideanSpace ℝ (Fin n)}
    {rMinus rPlus φMinus φPlus γMinus γPlus τσ : ℝ} {i j : Fin n}
    (hM : ΘMinus = Real.cos γMinus • e + Real.sin γMinus • f)
    (hP : ΘPlus = Real.cos γPlus • e + Real.sin γPlus • f)
    (hdet : e j * f i - e i * f j ≠ 0) (hden_tau : e j + τσ * f j ≠ 0)
    (hden_fin4 : ((rMinus * Real.cos γMinus - rPlus * Real.cos γPlus) * τσ -
      (rMinus * Real.sin γMinus - rPlus * Real.sin γPlus)) ≠ 0) :
    let τijσ := mobiusProj e f i j τσ
    ((rMinus * ΘMinus j - rPlus * ΘPlus j) * τijσ - (rMinus * ΘMinus i - rPlus * ΘPlus i)) ≠ 0 ∧
      ((φMinus * rMinus * ΘMinus j - φPlus * rPlus * ΘPlus j) * τijσ -
          (φMinus * rMinus * ΘMinus i - φPlus * rPlus * ΘPlus i)) /
        ((rMinus * ΘMinus j - rPlus * ΘPlus j) * τijσ -
          (rMinus * ΘMinus i - rPlus * ΘPlus i)) =
      ((φMinus * rMinus * Real.cos γMinus - φPlus * rPlus * Real.cos γPlus) * τσ -
          (φMinus * rMinus * Real.sin γMinus - φPlus * rPlus * Real.sin γPlus)) /
        ((rMinus * Real.cos γMinus - rPlus * Real.cos γPlus) * τσ -
          (rMinus * Real.sin γMinus - rPlus * Real.sin γPlus)) := by
  dsimp only
  have hMi : ΘMinus i = Real.cos γMinus * e i + Real.sin γMinus * f i := by simp [hM]
  have hMj : ΘMinus j = Real.cos γMinus * e j + Real.sin γMinus * f j := by simp [hM]
  have hPi : ΘPlus i = Real.cos γPlus * e i + Real.sin γPlus * f i := by simp [hP]
  have hPj : ΘPlus j = Real.cos γPlus * e j + Real.sin γPlus * f j := by simp [hP]
  have hden_id : (rMinus * ΘMinus j - rPlus * ΘPlus j) * mobiusProj e f i j τσ -
      (rMinus * ΘMinus i - rPlus * ΘPlus i) =
      ((e j * f i - e i * f j) / (e j + τσ * f j)) *
        ((rMinus * Real.cos γMinus - rPlus * Real.cos γPlus) * τσ -
          (rMinus * Real.sin γMinus - rPlus * Real.sin γPlus)) := by
    rw [mobiusProj_apply, mul_div_assoc', div_sub' hden_tau, div_mul_eq_mul_div,
      hMi, hMj, hPi, hPj]
    exact congrArg (· / (e j + τσ * f j)) (by ring)
  have hnum_id : (φMinus * rMinus * ΘMinus j - φPlus * rPlus * ΘPlus j) * mobiusProj e f i j τσ -
      (φMinus * rMinus * ΘMinus i - φPlus * rPlus * ΘPlus i) =
      ((e j * f i - e i * f j) / (e j + τσ * f j)) *
        ((φMinus * rMinus * Real.cos γMinus - φPlus * rPlus * Real.cos γPlus) * τσ -
          (φMinus * rMinus * Real.sin γMinus - φPlus * rPlus * Real.sin γPlus)) := by
    rw [mobiusProj_apply, mul_div_assoc', div_sub' hden_tau, div_mul_eq_mul_div,
      hMi, hMj, hPi, hPj]
    exact congrArg (· / (e j + τσ * f j)) (by ring)
  have hfac : (e j * f i - e i * f j) / (e j + τσ * f j) ≠ 0 := div_ne_zero hdet hden_tau
  refine ⟨?_, ?_⟩
  · rw [hden_id]; exact mul_ne_zero hfac hden_fin4
  · rw [hnum_id, hden_id, mul_div_mul_left _ _ hfac]

/-- Concrete `Fin 2` counterexample for the sign printed in Footnote 1 (`line 1512` of
`Ohio-finref4.tex`): for $\Theta_- = (1, 0)$, $\Theta_+ = (0, 1)$, $\gamma_- = 0$,
$\gamma_+ = \pi / 2$ ($\beta = \pi / 2 \in (0, \pi)$), the printed vector
$\mathbf{e}_{\mathrm{printed}} = (\sin \beta)^{-1}(\Theta_+ \sin \gamma_- - \Theta_- \sin \gamma_+)$
equals $-\Theta_-$, so $\cos \gamma_-\, \mathbf{e}_{\mathrm{printed}} + \sin \gamma_-\, \mathbf{f}
\neq \Theta_-$, whereas the sign-repaired `kkBasisE` reconstructs $\Theta_-$ and $\Theta_+$. -/
theorem erratum_kkBasisE_counterexample :
    let ΘMinus : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let ΘPlus : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    let γMinus : ℝ := 0
    let γPlus : ℝ := Real.pi / 2
    let ePrinted : EuclideanSpace ℝ (Fin 2) :=
      (Real.sin (γPlus - γMinus))⁻¹ • (Real.sin γMinus • ΘPlus - Real.sin γPlus • ΘMinus)
    ΘMinus ∈ Metric.sphere 0 1 ∧ ΘPlus ∈ Metric.sphere 0 1 ∧
      γPlus - γMinus ∈ Set.Ioo 0 Real.pi ∧ ⟪ΘMinus, ΘPlus⟫ = Real.cos (γPlus - γMinus) ∧
      ePrinted = -kkBasisE γMinus γPlus ΘMinus ΘPlus ∧
      Real.cos γMinus • ePrinted + Real.sin γMinus • kkBasisF γMinus γPlus ΘMinus ΘPlus ≠ ΘMinus ∧
      Real.cos γMinus • kkBasisE γMinus γPlus ΘMinus ΘPlus +
        Real.sin γMinus • kkBasisF γMinus γPlus ΘMinus ΘPlus = ΘMinus := by
  intro ΘMinus ΘPlus γMinus γPlus ePrinted
  have hM : ΘMinus ∈ Metric.sphere 0 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num [ΘMinus]
  have hP : ΘPlus ∈ Metric.sphere 0 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num [ΘPlus]
  have hβ : γPlus - γMinus ∈ Set.Ioo 0 Real.pi := by
    dsimp [γMinus, γPlus]; constructor <;> linarith [Real.pi_pos]
  have hdot : ⟪ΘMinus, ΘPlus⟫ = Real.cos (γPlus - γMinus) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [ΘMinus, ΘPlus, γMinus, γPlus]
  have he : ePrinted = -kkBasisE γMinus γPlus ΘMinus ΘPlus := by
    simp only [ePrinted, kkBasisE_apply]; module
  exact ⟨hM, hP, hβ, hdot, he,
    he ▸ neg_kkBasisE_fails_reconstruction hM hP hβ hdot (by simp [γMinus]),
    cos_smul_kkBasisE_add_sin_smul_kkBasisF_left hβ⟩

end ProjectivePlaneAndMobius

end Papers.arxiv_2607_28860
