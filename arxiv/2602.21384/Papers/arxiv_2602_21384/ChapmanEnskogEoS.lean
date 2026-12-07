module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick E. Farrell, Josef Málek, Ondřej
   Souček, Umberto Zerbinati, "A kinetic interpretation of thermomechanical restrictions of
   continua", arXiv:2602.21384 (v1), https://arxiv.org/abs/2602.21384. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_21384.MaxwellianMoments
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Chapman–Enskog Equations of State and First-Order Clausius–Duhem Identity

Section 5 (`\label{sec:EoS}`, `paper.tex:504–776`) of `arXiv:2602.21384v2`: Knudsen scaling,
Remark 7, Proposition 1, Propositions 2–3 $\mathcal{O}(\mathrm{Kn}^2)$ closures with a joint
non-vacuity witness, caloric/thermal/ideal-gas EoS, Stokes' hypothesis, Remark 9, and Theorem 1.

## Main declarations

- `mostProbableSpeed`, `knudsen_tau_relation`, `bgkCollisionOp_rescaled`,
  `HasZeroHydroMoments.integral_peculiar_eq_zero`,
  `HasZeroHydroMoments.integral_norm_peculiar_sq_eq_zero`,
  `HasZeroHydroMoments.integral_mul_log_localMaxwellian_eq_zero`.
- `isExpansionIndependent_massDensity`, `isExpansionIndependent_momentumDensity`,
  `isExpansionIndependent_bulkVelocity`, `isExpansionIndependent_internalEnergyDensity`,
  `isExpansionIndependent_specificInternalEnergy`.
- `entropyDensity_firstOrder_sub_isBigO`, `specificEntropy_firstOrder_sub_isBigO`,
  `entropyFlux_localMaxwellian_eq_heatFlux`, `entropyFlux_firstOrder_sub_heatFlux_isBigO`,
  `exists_nonzero_bounded_solvable_perturbation`.
- `specificEntropy_localMaxwellian`, `caloricInternalEnergy_specificEntropy_localMaxwellian`,
  `hasDerivAt_caloricInternalEnergy_entropy`, `deriv_caloricInternalEnergy_entropy`,
  `thermal_eos_prefactor_erratum_ne`, `hasDerivAt_caloricInternalEnergy_density`,
  `thermodynamicPressure_eq_idealGasPressure`, `isExpansionIndependent_kineticPressure`,
  `cauchyStress_eq_deviatoric_add_mechanicalPressure`, `mechanicalPressure_cauchyStress`,
  `newtonianStress`, `newtonianStress_eq_grad_symm`, `mechanicalPressure_newtonianStress`,
  `polyatomic_pressure_discrepancy`.
- `entropyFlux_eq_inv_temp_smul_heatFlux`, `materialDerivScalar_caloricInternalEnergy`,
  `clausius_duhem_entropy_production`.

## Source correspondence

- `paper.tex` (`arXiv:2602.21384v2`), Section 5 (`\label{sec:EoS}`, Remark 7, Propositions 1–3,
  Remark 9, Theorem 1 `\label{prop:RSConstraint}`).

## Formalization Notes

- Section 5.3 (`\label{eq:thermal_equation_of_state}`, `paper.tex:677`): writes prefactor
  $\frac{4}{9 R_s}$ instead of $\frac{1}{R_s} = \frac{3}{2} \cdot \frac{2}{3 R_s}$. For
  $R_s, \rho > 0$, `thermal_eos_prefactor_erratum_ne` disproves $\frac{4}{9 R_s}$, while
  `deriv_caloricInternalEnergy_entropy` proves $\frac{1}{R_s}$ and $\frac{2 e}{3 R_s}$.
-/

public section

namespace Papers.arxiv_2602_21384

open MeasureTheory Matrix Real Asymptotics Filter
open scoped Matrix.Norms.Frobenius InnerProductSpace Topology

local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "Mat3" => Matrix (Fin 3) (Fin 3) ℝ

private lemma int_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V3 → E} (c : ℝ)
    (hf : Integrable f) : Integrable (fun v ↦ c • f v) := hf.smul c
private lemma int_add {E : Type*} [NormedAddCommGroup E] {f g : V3 → E}
    (hf : Integrable f) (hg : Integrable g) : Integrable (fun v ↦ f v + g v) := hf.add hg
private lemma ig_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : V3 → E}
    (hf : Integrable f) (hg : Integrable g) : (∫ v, f v + g v) = (∫ v, f v) + ∫ v, g v :=
  integral_add hf hg
private lemma ig_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : V3 → E}
    (hf : Integrable f) (hg : Integrable g) : (∫ v, f v - g v) = (∫ v, f v) - ∫ v, g v :=
  integral_sub hf hg
private noncomputable def γ0 (m ρ e : ℝ) : ℝ :=
  Real.log (ρ / m) - (3 / 2 : ℝ) * Real.log ((4 / 3 : ℝ) * Real.pi * e)

/-! ### Knudsen Scaling and Remark 7 Solvability Identities -/

/-- Most probable molecular thermal speed $V_\theta = \sqrt{2 R_s \theta}$ (`paper.tex:515`). -/
noncomputable def mostProbableSpeed (Rs θ : ℝ) : ℝ := √(2 * Rs * θ)
theorem mostProbableSpeed_def (Rs θ : ℝ) : mostProbableSpeed Rs θ = √(2 * Rs * θ) := by rfl
@[simp, grind =]
theorem mostProbableSpeed_apply (Rs θ : ℝ) : mostProbableSpeed Rs θ = √(2 * Rs * θ) := by rfl

/-- Knudsen number and relaxation time relation (`\label{eq:tau_Kn}`, `paper.tex:518`). -/
theorem knudsen_tau_relation {L Rs θ lam τBar Kn : ℝ} (hL : L ≠ 0)
    (hV : mostProbableSpeed Rs θ ≠ 0) (hlam : lam = mostProbableSpeed Rs θ * τBar)
    (hKn : Kn = lam / L) :
    Kn = τBar * mostProbableSpeed Rs θ / L ∧ τBar = Kn * L / mostProbableSpeed Rs θ := by
  subst hlam hKn; exact ⟨by ring, by field_simp⟩

/-- Rescaled BGK operator under $\tau = \mathrm{Kn}\,\tilde{\tau}$ (`paper.tex:527–529`). -/
theorem bgkCollisionOp_rescaled {τ Kn τTilde : ℝ} (hτ : τ = Kn * τTilde) (f f0 : V3 → ℝ)
    (v : V3) : bgkCollisionOp τ f f0 v = -(1 / (Kn * τTilde)) * (f v - f0 v) := by
  rw [hτ, bgkCollisionOp_apply]

/-- Remark 7 (`paper.tex:546`): `HasZeroHydroMoments g` implies $\int g(v)(v - u)\,dv = 0$. -/
theorem HasZeroHydroMoments.integral_peculiar_eq_zero {g : V3 → ℝ} (hg : HasZeroHydroMoments g)
    (hg0 : Integrable g) (hg1 : Integrable (fun v ↦ g v • v)) (u : V3) :
    (∫ v, g v • (v - u)) = 0 := by
  rcases hasZeroHydroMoments_iff.mp hg with ⟨hz0, hz1, _⟩
  rw [show (fun v ↦ g v • (v - u)) = fun v ↦ g v • v - g v • u by ext v i; simp [smul_sub],
    ig_sub hg1 (hg0.smul_const u), integral_smul_const, hz0, hz1, zero_smul, sub_zero]

private lemma norm_pec_sq_mul (u : V3) (g : V3 → ℝ) (v : V3) : ‖v - u‖ ^ 2 * g v =
    (‖v‖ ^ 2 * g v - 2 * innerSL ℝ u (g v • v)) + ‖u‖ ^ 2 * g v := by
  simp only [innerSL_apply_apply, real_inner_smul_right, norm_sub_sq_real, real_inner_comm u v]
  ring

private lemma int_norm_pec_sq {g : V3 → ℝ} (hg0 : Integrable g) (hg1 : Integrable (fun v ↦ g v • v))
    (hg2 : Integrable (fun v ↦ ‖v‖ ^ 2 * g v)) (u : V3) :
    Integrable (fun v ↦ ‖v - u‖ ^ 2 * g v) :=
  ((hg2.sub (((innerSL ℝ u).integrable_comp hg1).const_mul 2)).add (hg0.const_mul (‖u‖ ^ 2))).congr
    (Eventually.of_forall fun v ↦ (norm_pec_sq_mul u g v).symm)

private lemma ig_norm_pec_sq {g : V3 → ℝ} (hg0 : Integrable g) (hg1 : Integrable (fun v ↦ g v • v))
    (hg2 : Integrable (fun v ↦ ‖v‖ ^ 2 * g v)) (u : V3) : (∫ v, ‖v - u‖ ^ 2 * g v) =
    (∫ v, ‖v‖ ^ 2 * g v) - 2 * ⟪u, ∫ v, g v • v⟫_ℝ + ‖u‖ ^ 2 * ∫ v, g v := by
  have h1 : Integrable (fun v ↦ 2 * innerSL ℝ u (g v • v)) :=
    ((innerSL ℝ u).integrable_comp hg1).const_mul 2
  have h2 : Integrable (fun v ↦ ‖v‖ ^ 2 * g v - 2 * innerSL ℝ u (g v • v)) := hg2.sub h1
  have h3 : Integrable (fun v ↦ ‖u‖ ^ 2 * g v) := hg0.const_mul (‖u‖ ^ 2)
  rw [funext (norm_pec_sq_mul u g), ig_add h2 h3, ig_sub hg2 h1,
    integral_const_mul, (innerSL ℝ u).integral_comp_comm hg1, innerSL_apply_apply,
    integral_const_mul]

/-- Remark 7 (`paper.tex:550`): `HasZeroHydroMoments g` implies $\int \lVert v - u \rVert^2 g = 0$.
-/
theorem HasZeroHydroMoments.integral_norm_peculiar_sq_eq_zero {g : V3 → ℝ}
    (hg : HasZeroHydroMoments g) (hg0 : Integrable g) (hg1 : Integrable (fun v ↦ g v • v))
    (hg2 : Integrable (fun v ↦ ‖v‖ ^ 2 * g v)) (u : V3) : (∫ v, ‖v - u‖ ^ 2 * g v) = 0 := by
  rcases hasZeroHydroMoments_iff.mp hg with ⟨hz0, hz1, hz2⟩
  rw [ig_norm_pec_sq hg0 hg1 hg2 u, hz0, hz1, hz2, inner_zero_right]; ring

private lemma mul_log_f0 {m ρ e : ℝ} (hm : 0 < m) (hρ : 0 < ρ) (he : 0 < e) (u : V3) (g : V3 → ℝ)
    (v : V3) : g v * Real.log (localMaxwellian m ρ u e v) =
    γ0 m ρ e * g v - (1 / ((4 / 3 : ℝ) * e)) * (‖v - u‖ ^ 2 * g v) := by
  rw [log_localMaxwellian hm hρ he]; dsimp [γ0]; ring

/-- Orthogonality of a solvable perturbation `g` against $\log f^{(0)}$ (`paper.tex:615`). -/
theorem HasZeroHydroMoments.integral_mul_log_localMaxwellian_eq_zero {m ρ e : ℝ} (hm : 0 < m)
    (hρ : 0 < ρ) (he : 0 < e) {g : V3 → ℝ} (hg : HasZeroHydroMoments g) (hg0 : Integrable g)
    (hg1 : Integrable (fun v ↦ g v • v)) (hg2 : Integrable (fun v ↦ ‖v‖ ^ 2 * g v)) (u : V3) :
    (∫ v, g v * Real.log (localMaxwellian m ρ u e v)) = 0 := by
  rw [funext (mul_log_f0 hm hρ he u g),
    ig_sub (hg0.const_mul _) ((int_norm_pec_sq hg0 hg1 hg2 u).const_mul _), integral_const_mul,
    integral_const_mul, (hasZeroHydroMoments_iff.mp hg).1,
    hg.integral_norm_peculiar_sq_eq_zero hg0 hg1 hg2 u]; ring

/-! ### Proposition 1: Expansion Independence of Hydrodynamic Moments -/

private lemma ig_ceSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ψ : V3 → E}
    {fSeq : ℕ → V3 → ℝ} (Kn : ℝ) (h0 : Integrable (fun v ↦ fSeq 0 v • ψ v))
    (hi : ∀ i, 1 ≤ i → Integrable (fun v ↦ fSeq i v • ψ v) ∧ (∫ v, fSeq i v • ψ v) = 0)
    (k : ℕ) : (∫ v, cePartialSum Kn fSeq k v • ψ v) = ∫ v, fSeq 0 v • ψ v := by
  suffices h : ∀ n, Integrable (fun v ↦ cePartialSum Kn fSeq n v • ψ v) ∧
      (∫ v, cePartialSum Kn fSeq n v • ψ v) = ∫ v, fSeq 0 v • ψ v from (h k).2
  intro n; induction n with
  | zero => exact ⟨h0.congr (Eventually.of_forall fun _ ↦ by simp [cePartialSum_apply]),
      integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [cePartialSum_apply])⟩
  | succ n ih =>
    obtain ⟨hin, hzn⟩ := hi (n + 1) (by omega)
    have hs : (fun v ↦ cePartialSum Kn fSeq (n + 1) v • ψ v) = fun v ↦
        cePartialSum Kn fSeq n v • ψ v + Kn ^ (n + 1) • (fSeq (n + 1) v • ψ v) := by
      ext v; simp [cePartialSum_apply, Finset.sum_range_succ, add_smul, mul_smul]
    exact ⟨hs ▸ ih.1.add (int_smul _ hin),
      by rw [hs, ig_add ih.1 (int_smul _ hin), ih.2, integral_smul, hzn, smul_zero, add_zero]⟩

private lemma int_pec_f0 {e : ℝ} (he : 0 < e) (m ρ : ℝ) (u : V3) :
    Integrable (fun v : V3 ↦ localMaxwellian m ρ u e v • (v - u)) := by
  rw [integrable_euclidean3_iff]; intro i
  refine (integrable_monomial_peculiar_localMaxwellian he m ρ u (Pi.single i 1)).congr
    (Eventually.of_forall fun v ↦ ?_)
  simp only [monomialEval_apply, Fin.prod_univ_three, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  fin_cases i <;> simp [mul_comm]

private lemma int_vel_f0 {e : ℝ} (he : 0 < e) (m ρ : ℝ) (u : V3) :
    Integrable (fun v ↦ localMaxwellian m ρ u e v • v) :=
  ((int_pec_f0 he m ρ u).add ((integrable_localMaxwellian he m ρ u).smul_const u)).congr
    (Eventually.of_forall fun v ↦ by ext i; simp [smul_eq_mul]; ring)

/-- Proposition 1 (`paper.tex:566–577`): `massDensity m` is expansion-independent. -/
theorem isExpansionIndependent_massDensity {m ρ e : ℝ} (hm : m ≠ 0) (he : 0 < e) {u : V3}
    {f : V3 → ℝ} {fSeq : ℕ → V3 → ℝ} (hf0 : fSeq 0 = localMaxwellian m ρ u e)
    (hmass : massDensity m f = ρ) (hsolv : ∀ i, 1 ≤ i → HasZeroHydroMoments (fSeq i))
    (hint0 : ∀ i, 1 ≤ i → Integrable (fSeq i)) (Kn : ℝ) :
    IsExpansionIndependent (massDensity m) Kn f fSeq := by
  rw [isExpansionIndependent_iff]; intro k
  have h := ig_ceSum (ψ := fun _ ↦ (1 : ℝ)) (fSeq := fSeq) Kn
    (by rw [hf0]; simpa only [smul_eq_mul, mul_one] using integrable_localMaxwellian he m ρ u)
    (fun i hi ↦ ⟨by simpa only [smul_eq_mul, mul_one] using hint0 i hi,
      by simpa only [smul_eq_mul, mul_one] using (hasZeroHydroMoments_iff.mp (hsolv i hi)).1⟩) k
  simp only [smul_eq_mul, mul_one] at h; rw [hmass, massDensity_apply, integral_const_mul, h,
    ← integral_const_mul, hf0, ← massDensity_apply, massDensity_localMaxwellian hm he]

/-- Proposition 1 (`paper.tex:579–584`): `momentumDensity m` is expansion-independent. -/
theorem isExpansionIndependent_momentumDensity {m ρ e : ℝ} (hm : m ≠ 0) (he : 0 < e) {u : V3}
    {f : V3 → ℝ} {fSeq : ℕ → V3 → ℝ} (hf0 : fSeq 0 = localMaxwellian m ρ u e)
    (hmom : momentumDensity m f = ρ • u) (hsolv : ∀ i, 1 ≤ i → HasZeroHydroMoments (fSeq i))
    (hint1 : ∀ i, 1 ≤ i → Integrable (fun v ↦ fSeq i v • v)) (Kn : ℝ) :
    IsExpansionIndependent (momentumDensity m) Kn f fSeq := by
  rw [isExpansionIndependent_iff]; intro k
  have h := ig_ceSum (ψ := id) (fSeq := fSeq) Kn (hf0 ▸ int_vel_f0 he m ρ u)
    (fun i hi ↦ ⟨hint1 i hi, (hasZeroHydroMoments_iff.mp (hsolv i hi)).2.1⟩) k
  dsimp only [id] at h; rw [hmom, momentumDensity_apply]; simp_rw [mul_smul]
  rw [integral_smul, h, ← integral_smul]; simp_rw [← mul_smul]
  rw [hf0, ← momentumDensity_apply, momentumDensity_localMaxwellian hm he]

/-- Proposition 1 (`paper.tex:566, 579–584`): `bulkVelocity m` is expansion-independent. -/
theorem isExpansionIndependent_bulkVelocity {m ρ e : ℝ} (hm : m ≠ 0) (he : 0 < e) {u : V3}
    {f : V3 → ℝ} {fSeq : ℕ → V3 → ℝ} (hf0 : fSeq 0 = localMaxwellian m ρ u e)
    (hmass : massDensity m f = ρ) (hmom : momentumDensity m f = ρ • u)
    (hsolv : ∀ i, 1 ≤ i → HasZeroHydroMoments (fSeq i)) (hint0 : ∀ i, 1 ≤ i → Integrable (fSeq i))
    (hint1 : ∀ i, 1 ≤ i → Integrable (fun v ↦ fSeq i v • v)) (Kn : ℝ) :
    IsExpansionIndependent (bulkVelocity m) Kn f fSeq := by
  rw [isExpansionIndependent_iff]; intro k
  rw [bulkVelocity_apply, bulkVelocity_apply,
    isExpansionIndependent_iff.mp
      (isExpansionIndependent_massDensity hm he hf0 hmass hsolv hint0 Kn) k,
    isExpansionIndependent_iff.mp
      (isExpansionIndependent_momentumDensity hm he hf0 hmom hsolv hint1 Kn) k]

/-- Proposition 1 (`paper.tex:586–594`): `internalEnergyDensity m u` is expansion-independent. -/
theorem isExpansionIndependent_internalEnergyDensity {m ρ e : ℝ} (hm : m ≠ 0) (he : 0 < e)
    {u : V3} {f : V3 → ℝ} {fSeq : ℕ → V3 → ℝ} (hf0 : fSeq 0 = localMaxwellian m ρ u e)
    (henergy : internalEnergyDensity m u f = ρ * e)
    (hsolv : ∀ i, 1 ≤ i → HasZeroHydroMoments (fSeq i)) (hint0 : ∀ i, 1 ≤ i → Integrable (fSeq i))
    (hint1 : ∀ i, 1 ≤ i → Integrable (fun v ↦ fSeq i v • v))
    (hint2 : ∀ i, 1 ≤ i → Integrable (fun v ↦ ‖v‖ ^ 2 * fSeq i v)) (Kn : ℝ) :
    IsExpansionIndependent (internalEnergyDensity m u) Kn f fSeq := by
  rw [isExpansionIndependent_iff]; intro k
  have h := ig_ceSum (ψ := fun v ↦ ‖v - u‖ ^ 2) (fSeq := fSeq) Kn
    (by rw [hf0]; simpa only [smul_eq_mul, mul_comm] using
      integrable_norm_peculiar_sq_localMaxwellian he m ρ u)
    (fun i hi ↦ ⟨by simpa only [smul_eq_mul, mul_comm] using
        int_norm_pec_sq (hint0 i hi) (hint1 i hi) (hint2 i hi) u,
      by simp only [smul_eq_mul, mul_comm (fSeq i _)]; exact
        (hsolv i hi).integral_norm_peculiar_sq_eq_zero (hint0 i hi) (hint1 i hi) (hint2 i hi) u⟩)
    k
  simp only [smul_eq_mul, mul_comm _ (‖_ - u‖ ^ 2)] at h; rw [henergy, internalEnergyDensity_apply]
  simp_rw [mul_assoc]; rw [integral_const_mul, h, ← integral_const_mul]; simp_rw [← mul_assoc]
  rw [hf0, ← internalEnergyDensity_apply, internalEnergyDensity_localMaxwellian hm he]

/-- Proposition 1 (`paper.tex:566, 586–594`): `specificInternalEnergy m` is expansion-independent.
-/
theorem isExpansionIndependent_specificInternalEnergy {m ρ e : ℝ} (hm : m ≠ 0) (hρ : ρ ≠ 0)
    (he : 0 < e) {u : V3} {f : V3 → ℝ} {fSeq : ℕ → V3 → ℝ} (hf0 : fSeq 0 = localMaxwellian m ρ u e)
    (hmass : massDensity m f = ρ) (hmom : momentumDensity m f = ρ • u)
    (henergy : internalEnergyDensity m u f = ρ * e)
    (hsolv : ∀ i, 1 ≤ i → HasZeroHydroMoments (fSeq i)) (hint0 : ∀ i, 1 ≤ i → Integrable (fSeq i))
    (hint1 : ∀ i, 1 ≤ i → Integrable (fun v ↦ fSeq i v • v))
    (hint2 : ∀ i, 1 ≤ i → Integrable (fun v ↦ ‖v‖ ^ 2 * fSeq i v)) (Kn : ℝ) :
    IsExpansionIndependent (specificInternalEnergy m) Kn f fSeq := by
  rw [isExpansionIndependent_iff]; intro k
  have huf : bulkVelocity m f = u := by rw [bulkVelocity_apply, hmass, hmom, inv_smul_smul₀ hρ]
  rw [specificInternalEnergy_apply, specificInternalEnergy_apply, huf,
    ← isExpansionIndependent_iff.mp
      (isExpansionIndependent_bulkVelocity hm he hf0 hmass hmom hsolv hint0 hint1 Kn) k, huf,
    isExpansionIndependent_iff.mp
      (isExpansionIndependent_massDensity hm he hf0 hmass hsolv hint0 Kn) k,
    isExpansionIndependent_iff.mp
      (isExpansionIndependent_internalEnergyDensity hm he hf0 henergy hsolv hint0 hint1 hint2 Kn)
      k]

/-! ### Propositions 2 and 3: First-Order Entropy and Entropy Flux Asymptotics -/

private lemma cont_f0 (m ρ : ℝ) (u : V3) (e : ℝ) : Continuous (localMaxwellian m ρ u e) := by
  rw [funext (localMaxwellian_apply m ρ u e)]; fun_prop

private lemma int_log_f0 {m ρ e : ℝ} (hm : 0 < m) (hρ : 0 < ρ) (he : 0 < e) (u : V3) :
    Integrable (fun v ↦ Real.log (localMaxwellian m ρ u e v) * localMaxwellian m ρ u e v) :=
  (((integrable_localMaxwellian he m ρ u).const_mul (γ0 m ρ e)).sub
    ((integrable_norm_peculiar_sq_localMaxwellian he m ρ u).const_mul
      (1 / ((4 / 3 : ℝ) * e)))).congr (Eventually.of_forall fun v ↦ by
    dsimp only [Pi.sub_apply]; rw [mul_comm (Real.log _), mul_log_f0 hm hρ he u])

private lemma int_smul_bdd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f0 f1 : V3 → ℝ}
    (ψ : V3 → E) {M : ℝ} (hf0 : ∀ v, 0 ≤ f0 v) (hf1 : Measurable f1)
    (hψ : AEStronglyMeasurable ψ volume) (hM : ∀ v, |f1 v| ≤ M * f0 v)
    (hint : Integrable (fun v ↦ f0 v • ψ v)) : Integrable (fun v ↦ f1 v • ψ v) :=
  (hint.norm.const_mul M).mono' (hf1.aestronglyMeasurable.smul hψ) (Eventually.of_forall fun v ↦ by
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf0 v)]
    exact (mul_le_mul_of_nonneg_right (hM v) (norm_nonneg _)).trans_eq (by ring))

private lemma bdd_pert_int {m ρ e M : ℝ} (hm : 0 < m) (hρ : 0 < ρ) (he : 0 < e) {u : V3}
    {f1 : V3 → ℝ} (hmeas : Measurable f1) (hM : ∀ v, |f1 v| ≤ M * localMaxwellian m ρ u e v) :
    Integrable f1 ∧ Integrable (fun v ↦ f1 v • v) ∧ Integrable (fun v ↦ ‖v‖ ^ 2 * f1 v) ∧
      Integrable (fun v ↦ f1 v * Real.log (localMaxwellian m ρ u e v)) := by
  have hf0_nn : ∀ v, 0 ≤ localMaxwellian m ρ u e v := fun v ↦ (localMaxwellian_pos hm hρ he u v).le
  have h2f0 : Integrable (fun v ↦ localMaxwellian m ρ u e v • (‖v‖ ^ 2 : ℝ)) :=
    (((integrable_norm_peculiar_sq_localMaxwellian he m ρ u).add
      (((innerSL ℝ u).integrable_comp (int_vel_f0 he m ρ u)).const_mul 2)).sub
      ((integrable_localMaxwellian he m ρ u).const_mul (‖u‖ ^ 2))).congr
      (Eventually.of_forall fun v ↦ by
        have := norm_pec_sq_mul u (localMaxwellian m ρ u e) v
        simp only [Pi.add_apply, Pi.sub_apply, smul_eq_mul]; linarith)
  refine ⟨(int_smul_bdd (fun _ ↦ (1 : ℝ)) hf0_nn hmeas aestronglyMeasurable_const hM
      (by simpa only [smul_eq_mul, mul_one] using integrable_localMaxwellian he m ρ u)).congr
      (Eventually.of_forall fun _ ↦ mul_one _),
    int_smul_bdd id hf0_nn hmeas measurable_id.aestronglyMeasurable hM (int_vel_f0 he m ρ u),
    (int_smul_bdd (fun v ↦ (‖v‖ ^ 2 : ℝ)) hf0_nn hmeas
      (continuous_norm.pow 2).measurable.aestronglyMeasurable hM h2f0).congr
      (Eventually.of_forall fun _ ↦ mul_comm _ _),
    int_smul_bdd (fun v ↦ Real.log (localMaxwellian m ρ u e v)) hf0_nn hmeas
      (Real.measurable_log.comp (cont_f0 m ρ u e).measurable).aestronglyMeasurable hM
      ((int_log_f0 hm hρ he u).congr (Eventually.of_forall fun _ ↦ mul_comm _ _))⟩

private lemma log_rem_bds {t : ℝ} (ht : |t| ≤ 1 / 2) :
    0 < 1 + t ∧ 0 ≤ (1 + t) * Real.log (1 + t) - t ∧ (1 + t) * Real.log (1 + t) - t ≤ t ^ 2 := by
  have hp : 0 < 1 + t := by linarith [(abs_le.mp ht).1]
  have hu := mul_le_mul_of_nonneg_left
    (show Real.log (1 + t) ≤ t by linarith [Real.log_le_sub_one_of_pos hp]) hp.le
  have hl := mul_le_mul_of_nonneg_left
    (Real.log_inv (1 + t) ▸ Real.log_le_sub_one_of_pos (inv_pos.mpr hp)) hp.le
  rw [show (1 + t) * ((1 + t)⁻¹ - 1) = -t by have := hp.ne'; field_simp; ring] at hl
  exact ⟨hp, by linarith, by nlinarith⟩

private lemma ig_mul_log_pert_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m ρ e M Cw : ℝ} (hm : 0 < m) (hρ : 0 < ρ) (he : 0 < e) (hM_pos : 0 < M) {u : V3}
    {f1 : V3 → ℝ} {w : V3 → E} (hmeas : Measurable f1)
    (hM : ∀ v, |f1 v| ≤ M * localMaxwellian m ρ u e v) (hw_meas : AEStronglyMeasurable w volume)
    (hw_bdd : ∀ v, ‖w v‖ ≤ Cw * (1 + ‖v - u‖ ^ 2))
    (h0 : Integrable (fun v ↦
      (localMaxwellian m ρ u e v * Real.log (localMaxwellian m ρ u e v)) • w v))
    (h1 : Integrable (fun v ↦ (f1 v * (Real.log (localMaxwellian m ρ u e v) + 1)) • w v)) :
    (fun Kn : ℝ ↦ (∫ v, ((localMaxwellian m ρ u e v + Kn * f1 v) *
        Real.log (localMaxwellian m ρ u e v + Kn * f1 v)) • w v) -
      ((∫ v, (localMaxwellian m ρ u e v * Real.log (localMaxwellian m ρ u e v)) • w v) +
        Kn • ∫ v, (f1 v * (Real.log (localMaxwellian m ρ u e v) + 1)) • w v)) =O[𝓝 0]
      (fun Kn ↦ Kn ^ 2) := by
  have hf0_pos := localMaxwellian_pos hm hρ he u; set f0 := localMaxwellian m ρ u e
  set rem : ℝ → V3 → ℝ := fun Kn v ↦
    f0 v * ((1 + Kn * f1 v / f0 v) * Real.log (1 + Kn * f1 v / f0 v) - Kn * f1 v / f0 v)
  have hdom : Integrable (fun v ↦ (1 + ‖v - u‖ ^ 2) * f0 v) :=
    ((integrable_localMaxwellian he m ρ u).add
      (integrable_norm_peculiar_sq_localMaxwellian he m ρ u)).congr
      (Eventually.of_forall fun v ↦ by simp only [Pi.add_apply]; ring)
  refine IsBigO.of_bound (Cw * M ^ 2 * ∫ v, (1 + ‖v - u‖ ^ 2) * f0 v) ?_
  filter_upwards [Icc_mem_nhds (neg_neg_of_pos (by positivity : 0 < 1 / (2 * M)))
    (by positivity : 0 < 1 / (2 * M))] with Kn hKn
  have htv : ∀ v, |Kn * f1 v / f0 v| ≤ 1 / 2 := fun v ↦ by
    rw [abs_div, abs_mul, abs_of_pos (hf0_pos v), div_le_iff₀ (hf0_pos v)]
    exact (mul_le_mul (abs_le.mpr hKn) (hM v) (abs_nonneg _) (by positivity)).trans_eq
      (by field_simp)
  have hf0_m := (cont_f0 m ρ u e).measurable
  have hq : Measurable fun v ↦ Kn * f1 v / f0 v := (hmeas.const_mul Kn).div hf0_m
  have hRb : ∀ v, ‖rem Kn v • w v‖ ≤ (Cw * (Kn ^ 2 * M ^ 2)) * ((1 + ‖v - u‖ ^ 2) * f0 v) :=
    fun v ↦ by
      obtain ⟨_, hnn, hub⟩ := log_rem_bds (htv v)
      have h1 : |Kn * f1 v / f0 v| ≤ |Kn| * M := by
        rw [abs_div, abs_mul, abs_of_pos (hf0_pos v), div_le_iff₀ (hf0_pos v)]
        exact (mul_le_mul_of_nonneg_left (hM v) (abs_nonneg _)).trans_eq (by ring)
      have hR : |rem Kn v| ≤ (Kn ^ 2 * M ^ 2) * f0 v := by
        dsimp only [rem]; rw [abs_mul, abs_of_pos (hf0_pos v), abs_of_nonneg hnn, mul_comm]
        exact mul_le_mul_of_nonneg_right (hub.trans (by
          nlinarith [sq_abs (Kn * f1 v / f0 v), sq_abs Kn, abs_nonneg (Kn * f1 v / f0 v)]))
          (hf0_pos v).le
      rw [norm_smul, Real.norm_eq_abs]; exact (mul_le_mul hR (hw_bdd v) (norm_nonneg _)
        (mul_nonneg (by positivity) (hf0_pos v).le)).trans_eq (by ring)
  have hRi : Integrable (fun v ↦ rem Kn v • w v) :=
    (hdom.const_mul _).mono' ((hf0_m.mul (((measurable_const.add hq).mul
      (Real.measurable_log.comp (measurable_const.add hq))).sub hq)).aestronglyMeasurable.smul
      hw_meas) (Eventually.of_forall hRb)
  have h1s := int_smul Kn h1
  have hsp : (fun v ↦ ((f0 v + Kn * f1 v) * Real.log (f0 v + Kn * f1 v)) • w v) = fun v ↦
      ((f0 v * Real.log (f0 v)) • w v + Kn • ((f1 v * (Real.log (f0 v) + 1)) • w v)) +
        rem Kn v • w v := by
    ext v; have h1p := (log_rem_bds (htv v)).1.ne'; have := (hf0_pos v).ne'
    rw [show (f0 v + Kn * f1 v) * Real.log (f0 v + Kn * f1 v) =
        f0 v * Real.log (f0 v) + Kn * (f1 v * (Real.log (f0 v) + 1)) + rem Kn v by
      rw [show f0 v + Kn * f1 v = f0 v * (1 + Kn * f1 v / f0 v) by field_simp,
        Real.log_mul ‹_› h1p]; dsimp only [rem]; field_simp; ring, add_smul, add_smul, mul_smul Kn]
  rw [hsp, ig_add (int_add h0 h1s) hRi, ig_add h0 h1s, integral_smul, add_sub_cancel_left,
    Real.norm_eq_abs (Kn ^ 2), abs_of_nonneg (sq_nonneg Kn)]
  exact (norm_integral_le_integral_norm _).trans ((integral_mono_ae hRi.norm (hdom.const_mul _)
    (Eventually.of_forall hRb)).trans_eq (by rw [integral_const_mul]; ring))

/-- Proposition 2 (`\label{proposition-entropy}`, `paper.tex:598–620`), entropy density form:
$\rho \eta^{(1)} - \rho \eta^{(0)} = \mathcal{O}(\mathrm{Kn}^2)$ as $\mathrm{Kn} \to 0$. -/
theorem entropyDensity_firstOrder_sub_isBigO {m ρ e : ℝ} (hm : 0 < m) (hρ : 0 < ρ) (he : 0 < e)
    (kB : ℝ) (u : V3) {f1 : V3 → ℝ} (hsolv : HasZeroHydroMoments f1) (hmeas : Measurable f1)
    (hbdd : ∃ M > 0, ∀ v, |f1 v| ≤ M * localMaxwellian m ρ u e v) :
    (fun Kn : ℝ ↦ entropyDensity kB (fun v ↦ localMaxwellian m ρ u e v + Kn * f1 v) -
      entropyDensity kB (localMaxwellian m ρ u e)) =O[𝓝 0] (fun Kn ↦ Kn ^ 2) := by
  rcases hbdd with ⟨M, hM_pos, hM⟩
  obtain ⟨hint0, hint1, hint2, hint_log⟩ := bdd_pert_int hm hρ he hmeas hM
  have hz_lin : (∫ v, (f1 v * (Real.log (localMaxwellian m ρ u e v) + 1)) • (-kB : ℝ)) = 0 := by
    rw [show (fun v ↦ (f1 v * (Real.log (localMaxwellian m ρ u e v) + 1)) • (-kB : ℝ)) = fun v ↦
        (-kB) * (f1 v * Real.log (localMaxwellian m ρ u e v)) + (-kB) * f1 v by
        ext v; simp [smul_eq_mul]; ring,
      ig_add (hint_log.const_mul _) (hint0.const_mul _), integral_const_mul, integral_const_mul,
      hsolv.integral_mul_log_localMaxwellian_eq_zero hm hρ he hint0 hint1 hint2 u,
      (hasZeroHydroMoments_iff.mp hsolv).1]; ring
  refine (ig_mul_log_pert_isBigO (Cw := |kB|) (w := fun _ ↦ (-kB : ℝ)) hm hρ he hM_pos hmeas hM
    aestronglyMeasurable_const
    (fun v ↦ by rw [Real.norm_eq_abs, abs_neg]; nlinarith [abs_nonneg kB, sq_nonneg ‖v - u‖])
    (((int_log_f0 hm hρ he u).const_mul (-kB)).congr
      (Eventually.of_forall fun v ↦ by simp [smul_eq_mul]; ring))
    (((hint_log.add hint0).const_mul (-kB)).congr
      (Eventually.of_forall fun v ↦ by simp [Pi.add_apply, smul_eq_mul]; ring))).congr'
    (Eventually.of_forall fun Kn ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [hz_lin, smul_zero, add_zero, entropyDensity_apply, entropyDensity_apply,
    ← integral_neg, ← integral_neg]
  congr 1 <;> exact integral_congr_ae (Eventually.of_forall fun v ↦ by simp [smul_eq_mul]; ring)

/-- Proposition 2 (`\label{proposition-entropy}`, `paper.tex:598–620`), specific entropy form:
$\eta^{(1)} - \eta^{(0)} = \mathcal{O}(\mathrm{Kn}^2)$ as $\mathrm{Kn} \to 0$. -/
theorem specificEntropy_firstOrder_sub_isBigO {m ρ e : ℝ} (hm : 0 < m) (hρ : 0 < ρ) (he : 0 < e)
    (kB : ℝ) (u : V3) {f1 : V3 → ℝ} (hsolv : HasZeroHydroMoments f1) (hmeas : Measurable f1)
    (hbdd : ∃ M > 0, ∀ v, |f1 v| ≤ M * localMaxwellian m ρ u e v) :
    (fun Kn : ℝ ↦ specificEntropy m kB (fun v ↦ localMaxwellian m ρ u e v + Kn * f1 v) -
      specificEntropy m kB (localMaxwellian m ρ u e)) =O[𝓝 0] (fun Kn ↦ Kn ^ 2) := by
  rcases hbdd with ⟨M, hM_pos, hM⟩; obtain ⟨hint0, _, _, _⟩ := bdd_pert_int hm hρ he hmeas hM
  rcases isBigO_iff.mp
    (entropyDensity_firstOrder_sub_isBigO hm hρ he kB u hsolv hmeas ⟨M, hM_pos, hM⟩) with ⟨c, hc⟩
  refine isBigO_iff.mpr ⟨|ρ⁻¹| * c, ?_⟩; filter_upwards [hc] with Kn hKn
  have hmass1 : massDensity m (fun v ↦ localMaxwellian m ρ u e v + Kn * f1 v) = ρ := by
    rw [massDensity_apply, show (fun v ↦ m * (localMaxwellian m ρ u e v + Kn * f1 v)) = fun v ↦
        m * localMaxwellian m ρ u e v + (m * Kn) * f1 v by ext v; ring,
      ig_add ((integrable_localMaxwellian he m ρ u).const_mul m) (hint0.const_mul _),
      ← massDensity_apply, massDensity_localMaxwellian hm.ne' he, integral_const_mul,
      (hasZeroHydroMoments_iff.mp hsolv).1, mul_zero, add_zero]
  rw [specificEntropy_apply, specificEntropy_apply, hmass1, massDensity_localMaxwellian hm.ne' he,
    ← mul_sub, Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul_of_nonneg_left hKn (abs_nonneg _)).trans_eq (by ring)

private lemma int_q_f0 {e : ℝ} (he : 0 < e) (m ρ : ℝ) (u : V3) :
    Integrable (fun v ↦ ((1 / 2 : ℝ) * m * ‖v - u‖ ^ 2 * localMaxwellian m ρ u e v) • (v - u)) := by
  rw [integrable_euclidean3_iff]; intro i
  refine (integrable_fin3_sum fun j ↦ (integrable_monomial_peculiar_localMaxwellian he m ρ u
    (Pi.single j 2 + Pi.single i 1)).const_mul ((1 / 2 : ℝ) * m)).congr
    (Eventually.of_forall fun v ↦ ?_)
  dsimp only; rw [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity), Finset.mul_sum, Finset.sum_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, monomialEval_apply, Fin.prod_univ_three]
  fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma phi_pec_decomp {m ρ e : ℝ} (hm : 0 < m) (hρ : 0 < ρ) (he : 0 < e) (kB c : ℝ)
    (u : V3) (g : V3 → ℝ) (v : V3) :
    (g v * (Real.log (localMaxwellian m ρ u e v) + c)) • ((-kB) • (v - u)) =
      (-kB * (γ0 m ρ e + c)) • (g v • (v - u)) +
        ((3 / 2 : ℝ) * (specificGasConstant kB m / e)) •
          (((1 / 2 : ℝ) * m * ‖v - u‖ ^ 2 * g v) • (v - u)) := by
  ext i; have := hm.ne'; have := he.ne'
  simp only [log_localMaxwellian hm hρ he, γ0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    specificGasConstant_apply]; field_simp; ring

/-- Proposition 3 (`\label{prop:evenness_entorpy_flux}`, `paper.tex:626, 633–635`):
$\vec{\Phi}^{(0)} = \frac{3 R_s}{2 e} \vec{Q}^{(0)}$. -/
theorem entropyFlux_localMaxwellian_eq_heatFlux {m ρ e : ℝ} (hm : 0 < m) (hρ : 0 < ρ)
    (he : 0 < e) (kB : ℝ) (u : V3) :
    entropyFlux kB u (localMaxwellian m ρ u e) =
      ((3 / 2 : ℝ) * (specificGasConstant kB m / e)) • heatFlux m u (localMaxwellian m ρ u e) := by
  set cQ := (3 / 2 : ℝ) * (specificGasConstant kB m / e); set c0 := -kB * (γ0 m ρ e + 0)
  rw [entropyFlux_apply, show (fun v ↦ (-kB * localMaxwellian m ρ u e v *
        Real.log (localMaxwellian m ρ u e v)) • (v - u)) = fun v ↦
      c0 • (localMaxwellian m ρ u e v • (v - u)) +
        cQ • (((1 / 2 : ℝ) * m * ‖v - u‖ ^ 2 * localMaxwellian m ρ u e v) • (v - u)) from
      funext fun v ↦ (show (-kB * localMaxwellian m ρ u e v *
            Real.log (localMaxwellian m ρ u e v)) • (v - u) =
          (localMaxwellian m ρ u e v * (Real.log (localMaxwellian m ρ u e v) + 0)) •
            ((-kB) • (v - u)) by ext i; simp [smul_eq_mul]; ring).trans
        (phi_pec_decomp hm hρ he kB 0 u (localMaxwellian m ρ u e) v),
    ig_add (int_smul c0 (int_pec_f0 he m ρ u)) (int_smul cQ (int_q_f0 he m ρ u)),
    integral_smul, integral_peculiar_localMaxwellian he m ρ u, smul_zero, zero_add, integral_smul,
    heatFlux_apply]

/-- Proposition 3 (`\label{prop:evenness_entorpy_flux}`, `paper.tex:626, 638–647`):
$\vec{\Phi}^{(1)} - \frac{3 R_s}{2 e} \vec{Q}^{(1)} = \mathcal{O}(\mathrm{Kn}^2)$ as
$\mathrm{Kn} \to 0$. -/
theorem entropyFlux_firstOrder_sub_heatFlux_isBigO {m ρ e : ℝ} (hm : 0 < m) (hρ : 0 < ρ)
    (he : 0 < e) (kB : ℝ) (u : V3) {f1 : V3 → ℝ} (hsolv : HasZeroHydroMoments f1)
    (hmeas : Measurable f1) (hbdd : ∃ M > 0, ∀ v, |f1 v| ≤ M * localMaxwellian m ρ u e v) :
    (fun Kn : ℝ ↦ entropyFlux kB u (fun v ↦ localMaxwellian m ρ u e v + Kn * f1 v) -
      ((3 / 2 : ℝ) * (specificGasConstant kB m / e)) •
        heatFlux m u (fun v ↦ localMaxwellian m ρ u e v + Kn * f1 v)) =O[𝓝 0]
      (fun Kn ↦ Kn ^ 2) := by
  rcases hbdd with ⟨M, hM_pos, hM⟩; obtain ⟨hint0, hint1, _, _⟩ := bdd_pert_int hm hρ he hmeas hM
  have hint_w1 : Integrable (fun v ↦ f1 v • (v - u)) :=
    (hint1.sub (hint0.smul_const u)).congr (Eventually.of_forall fun v ↦ by ext i; simp [smul_sub])
  have hint_q0 := int_q_f0 he m ρ u
  have hint_q1 : Integrable (fun v ↦ ((1 / 2 : ℝ) * m * ‖v - u‖ ^ 2 * f1 v) • (v - u)) :=
    (int_smul_bdd (fun v ↦ ((1 / 2 : ℝ) * m * ‖v - u‖ ^ 2) • (v - u))
      (fun v ↦ (localMaxwellian_pos hm hρ he u v).le) hmeas (by fun_prop) hM
      (hint_q0.congr (Eventually.of_forall fun v ↦ by
        ext i; simp only [PiLp.smul_apply, smul_eq_mul]; ring))).congr
      (Eventually.of_forall fun v ↦ by ext i; simp only [PiLp.smul_apply, smul_eq_mul]; ring)
  set cQ := (3 / 2 : ℝ) * (specificGasConstant kB m / e)
  have hw0 := int_smul (-kB * (γ0 m ρ e + 0)) (int_pec_f0 he m ρ u)
  have hw1 := int_smul (-kB * (γ0 m ρ e + 1)) hint_w1
  have hq0 := int_smul cQ hint_q0; have hq1 := int_smul cQ hint_q1
  have hmain := ig_mul_log_pert_isBigO (Cw := |kB|) (w := fun v ↦ (-kB) • (v - u))
    hm hρ he hM_pos hmeas hM (by fun_prop) (fun v ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_neg]; exact mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg (‖v - u‖ - 1), norm_nonneg (v - u)]) (abs_nonneg kB))
    ((hw0.add hq0).congr (Eventually.of_forall fun v ↦ by
      simpa only [Pi.add_apply, add_zero] using
        (phi_pec_decomp hm hρ he kB 0 u (localMaxwellian m ρ u e) v).symm))
    ((hw1.add hq1).congr (Eventually.of_forall fun v ↦ by
      simpa only [Pi.add_apply] using (phi_pec_decomp hm hρ he kB 1 u f1 v).symm))
  have h1_eval : (∫ v, (f1 v * (Real.log (localMaxwellian m ρ u e v) + 1)) • ((-kB) • (v - u))) =
      cQ • heatFlux m u f1 := by
    rw [funext fun v ↦ phi_pec_decomp hm hρ he kB 1 u f1 v, ig_add hw1 hq1, integral_smul,
      hsolv.integral_peculiar_eq_zero hint0 hint1 u, smul_zero, zero_add, integral_smul,
      heatFlux_apply]
  refine hmain.congr' (Eventually.of_forall fun Kn ↦ ?_) EventuallyEq.rfl; dsimp only
  have hphi0 : (∫ v, (localMaxwellian m ρ u e v * Real.log (localMaxwellian m ρ u e v)) •
      ((-kB) • (v - u))) = cQ • heatFlux m u (localMaxwellian m ρ u e) := by
    rw [show (fun v ↦ (localMaxwellian m ρ u e v * Real.log (localMaxwellian m ρ u e v)) •
        ((-kB) • (v - u))) = fun v ↦ (-kB * localMaxwellian m ρ u e v *
        Real.log (localMaxwellian m ρ u e v)) • (v - u) by ext v i; simp [smul_eq_mul]; ring,
      ← entropyFlux_apply, entropyFlux_localMaxwellian_eq_heatFlux hm hρ he kB u]
  have hq_lin : heatFlux m u (fun v ↦ localMaxwellian m ρ u e v + Kn * f1 v) =
      heatFlux m u (localMaxwellian m ρ u e) + Kn • heatFlux m u f1 := by
    rw [heatFlux_apply, show (fun v ↦ ((1 / 2 : ℝ) * m * ‖v - u‖ ^ 2 *
        (localMaxwellian m ρ u e v + Kn * f1 v)) • (v - u)) = fun v ↦
        ((1 / 2 : ℝ) * m * ‖v - u‖ ^ 2 * localMaxwellian m ρ u e v) • (v - u) +
        Kn • (((1 / 2 : ℝ) * m * ‖v - u‖ ^ 2 * f1 v) • (v - u)) from
        funext fun v ↦ by ext i; simp [smul_eq_mul]; ring,
      ig_add hint_q0 (int_smul Kn hint_q1), integral_smul, ← heatFlux_apply, ← heatFlux_apply]
  rw [hphi0, h1_eval, hq_lin, entropyFlux_apply,
    show (fun v ↦ ((localMaxwellian m ρ u e v + Kn * f1 v) *
        Real.log (localMaxwellian m ρ u e v + Kn * f1 v)) • ((-kB) • (v - u))) = fun v ↦
      (-kB * (localMaxwellian m ρ u e v + Kn * f1 v) *
        Real.log (localMaxwellian m ρ u e v + Kn * f1 v)) • (v - u) by
      ext v i; simp [smul_eq_mul]; ring]
  ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private noncomputable def coordFlip (i : Fin 3) : V3 ≃ₗᵢ[ℝ] V3 where
  toFun w := WithLp.toLp 2 fun j ↦ if j = i then -w j else w j
  map_add' _ _ := by ext j; dsimp; split_ifs <;> ring
  map_smul' _ _ := by ext j; dsimp; split_ifs <;> simp
  invFun w := WithLp.toLp 2 fun j ↦ if j = i then -w j else w j
  left_inv _ := by ext j; dsimp; split_ifs <;> ring
  right_inv _ := by ext j; dsimp; split_ifs <;> ring
  norm_map' w := by
    simp only [EuclideanSpace.norm_eq]
    exact congr_arg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ by dsimp; split_ifs <;> simp)

private lemma ig_coordFlip_zero (i : Fin 3) {G : V3 → ℝ} (hG : ∀ w, G (coordFlip i w) = -G w) :
    (∫ w, G w) = 0 := by
  have h1 := MeasureTheory.integral_comp (coordFlip i) G
  have h2 : (∫ w, G (coordFlip i w)) = -∫ w, G w := by simp_rw [hG, integral_neg]
  linarith

/-- Joint non-vacuity witness for Propositions 1–3: for $m, \rho, e > 0$ and $u \in \mathbb{R}^3$,
$f^{(1)}(v) = \frac{(v_0 - u_0)(v_1 - u_1)}{1 + \lVert v - u \rVert^2} f^{(0)}(v)$ is nonzero,
measurable, satisfies `HasZeroHydroMoments`, and obeys $|f^{(1)}| \le 1 \cdot f^{(0)}$. -/
theorem exists_nonzero_bounded_solvable_perturbation {m ρ e : ℝ} (hm : 0 < m) (hρ : 0 < ρ)
    (he : 0 < e) (u : V3) :
    ∃ f1 : V3 → ℝ, f1 ≠ 0 ∧ HasZeroHydroMoments f1 ∧ Continuous f1 ∧ Measurable f1 ∧
      ∀ v, |f1 v| ≤ 1 * localMaxwellian m ρ u e v := by
  set f1 : V3 → ℝ := fun v ↦
    ((v 0 - u 0) * (v 1 - u 1) / (1 + ‖v - u‖ ^ 2)) * localMaxwellian m ρ u e v
  have hf1_cont : Continuous f1 := (Continuous.div
    (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.sub continuous_const).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.sub continuous_const))
    (continuous_const.add ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2))
    fun v ↦ (by positivity : (1 : ℝ) + ‖v - u‖ ^ 2 ≠ 0)).mul (cont_f0 m ρ u e)
  have hf1_bdd : ∀ v, |f1 v| ≤ 1 * localMaxwellian m ρ u e v := fun v ↦ by
    have h0 : |v 0 - u 0| ≤ ‖v - u‖ := by simpa using PiLp.norm_apply_le (v - u) 0
    have h1 : |v 1 - u 1| ≤ ‖v - u‖ := by simpa using PiLp.norm_apply_le (v - u) 1
    have hden : 0 < 1 + ‖v - u‖ ^ 2 := by positivity
    dsimp only [f1]; rw [abs_mul, abs_div, abs_of_pos hden,
      abs_of_pos (localMaxwellian_pos hm hρ he u v), one_mul]
    refine mul_le_of_le_one_left (localMaxwellian_pos hm hρ he u v).le ((div_le_one hden).mpr ?_)
    rw [abs_mul]; exact (mul_le_mul h0 h1 (abs_nonneg _) (norm_nonneg _)).trans (by nlinarith)
  have hf1_ne : f1 ≠ 0 := fun hzero ↦ by
    set v₀ := u + EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
    have hv : f1 v₀ = 0 := by simpa using congr_fun hzero v₀
    have hpos : 0 < f1 v₀ := mul_pos (div_pos (by simp [v₀, EuclideanSpace.single])
      (by linarith [sq_nonneg ‖v₀ - u‖])) (localMaxwellian_pos hm hρ he u v₀)
    linarith
  obtain ⟨hint0, hint1, hint2, _⟩ := bdd_pert_int hm hρ he hf1_cont.measurable hf1_bdd
  set g0 : V3 → ℝ := fun w ↦ f1 (w + u)
  have hcf : ∀ i w j, (coordFlip i w) j = if j = i then -w j else w j := fun _ _ _ ↦ rfl
  have hfl : (∀ w, g0 (coordFlip 0 w) = -g0 w) ∧ ∀ w, g0 (coordFlip 1 w) = -g0 w :=
    ⟨fun w ↦ by simp only [g0, f1, PiLp.add_apply, add_sub_cancel_right, hcf, ↓reduceIte,
        (by decide : ¬(1 : Fin 3) = 0), localMaxwellian_apply, (coordFlip 0).norm_map]; ring,
     fun w ↦ by simp only [g0, f1, PiLp.add_apply, add_sub_cancel_right, hcf, ↓reduceIte,
        (by decide : ¬(0 : Fin 3) = 1), localMaxwellian_apply, (coordFlip 1).norm_map]; ring⟩
  have hz0 : ∫ v, f1 v = 0 := by
    rw [← integral_add_right_eq_self f1 u]; exact ig_coordFlip_zero 0 hfl.1
  have hint_pec1 : Integrable (fun v ↦ f1 v • (v - u)) :=
    (hint1.sub (hint0.smul_const u)).congr (Eventually.of_forall fun v ↦ by ext j; simp [smul_sub])
  have hpec1 : ∫ v, f1 v • (v - u) = 0 := by
    ext j; rw [integral_euclidean3_apply hint_pec1 j, PiLp.zero_apply,
      ← integral_add_right_eq_self (fun v ↦ (f1 v • (v - u)) j) u,
      show (fun w ↦ (f1 (w + u) • (w + u - u)) j) = fun w ↦ g0 w * w j by ext w; simp [g0]]
    fin_cases j
    · exact ig_coordFlip_zero 1 fun w ↦ by simp [hfl.2, hcf]
    · exact ig_coordFlip_zero 0 fun w ↦ by simp [hfl.1, hcf]
    · exact ig_coordFlip_zero 0 fun w ↦ by simp [hfl.1, hcf]
  have hz1 : ∫ v, f1 v • v = 0 := by
    rw [show (fun v ↦ f1 v • v) = fun v ↦ f1 v • (v - u) + f1 v • u by
        ext v j; simp [smul_eq_mul]; ring,
      ig_add hint_pec1 (hint0.smul_const u), hpec1, integral_smul_const, hz0, zero_smul, add_zero]
  have hpec2 : ∫ v, ‖v - u‖ ^ 2 * f1 v = 0 := by
    rw [← integral_add_right_eq_self (fun v ↦ ‖v - u‖ ^ 2 * f1 v) u]
    exact ig_coordFlip_zero 0 fun w ↦ by
      simp only [add_sub_cancel_right]; rw [(coordFlip 0).norm_map w]
      change ‖w‖ ^ 2 * g0 (coordFlip 0 w) = -(‖w‖ ^ 2 * g0 w); rw [hfl.1 w]; ring
  have hz2 : ∫ v, ‖v‖ ^ 2 * f1 v = 0 := by
    have := ig_norm_pec_sq hint0 hint1 hint2 u; rw [hpec2, hz0, hz1, inner_zero_right] at this
    linarith
  exact ⟨f1, hf1_ne, hasZeroHydroMoments_iff.mpr ⟨hz0, hz1, hz2⟩, hf1_cont,
    hf1_cont.measurable, hf1_bdd⟩

/-! ### Sections 5.2–5.4: Caloric & Thermal EoS, Ideal Gas Law, and Stokes' Hypothesis -/

/-- Equilibrium specific entropy $\eta^{(0)}$ of `localMaxwellian`. -/
theorem specificEntropy_localMaxwellian {m ρ e : ℝ} (hm : 0 < m) (hρ : 0 < ρ) (he : 0 < e)
    (kB : ℝ) (u : V3) : specificEntropy m kB (localMaxwellian m ρ u e) = specificGasConstant kB m *
      ((3 / 2 : ℝ) * Real.log ((2 / 3 : ℝ) * e * ρ ^ (-(2 / 3 : ℝ))) +
        ((3 / 2 : ℝ) * (Real.log (2 * Real.pi) + 1) + Real.log m)) := by
  rw [specificEntropy_apply, massDensity_localMaxwellian hm.ne' he,
    entropyDensity_localMaxwellian hm hρ he]; have := hρ.ne'; field_simp

/-- Inversion into `caloricInternalEnergy` (`\label{eq:eos0}`, `paper.tex:659–662`), with
redefined constant $C = R_s (\frac{3}{2}(\log(2\pi) + 1) + \log m)$. -/
theorem caloricInternalEnergy_specificEntropy_localMaxwellian {kB m ρ e : ℝ} (hkB : 0 < kB)
    (hm : 0 < m) (hρ : 0 < ρ) (he : 0 < e) (u : V3) :
    caloricInternalEnergy (specificGasConstant kB m)
        (specificGasConstant kB m * ((3 / 2 : ℝ) * (Real.log (2 * Real.pi) + 1) + Real.log m))
        ρ (specificEntropy m kB (localMaxwellian m ρ u e)) = e := by
  set Rs := specificGasConstant kB m
  have hRs : Rs ≠ 0 := by
    dsimp [Rs]; rw [specificGasConstant_apply]; exact div_ne_zero hkB.ne' hm.ne'
  rw [specificEntropy_localMaxwellian hm hρ he, caloricInternalEnergy_apply,
    show (2 / (3 * Rs)) * (Rs * ((3 / 2 : ℝ) * Real.log ((2 / 3 : ℝ) * e * ρ ^ (-(2 / 3 : ℝ))) +
      ((3 / 2 : ℝ) * (Real.log (2 * Real.pi) + 1) + Real.log m)) -
      Rs * ((3 / 2 : ℝ) * (Real.log (2 * Real.pi) + 1) + Real.log m)) =
      Real.log ((2 / 3 : ℝ) * e * ρ ^ (-(2 / 3 : ℝ))) by field_simp; ring,
    Real.exp_log (mul_pos (by positivity) (Real.rpow_pos_of_pos hρ _))]
  have hrpow : ρ ^ (2 / 3 : ℝ) * ρ ^ (-(2 / 3 : ℝ)) = 1 := by rw [← Real.rpow_add hρ]; norm_num
  linear_combination e * hrpow

/-- Entropy derivative of `caloricInternalEnergy` (`paper.tex:668, 677`). -/
theorem hasDerivAt_caloricInternalEnergy_entropy (Rs C ρ η : ℝ) :
    HasDerivAt (caloricInternalEnergy Rs C ρ)
      ((1 / Rs) * ρ ^ (2 / 3 : ℝ) * Real.exp ((2 / (3 * Rs)) * (η - C))) η := by
  rw [funext (caloricInternalEnergy_apply Rs C ρ)]
  refine (((Real.hasDerivAt_exp _).comp η (by
    simpa using ((hasDerivAt_id η).sub_const C).const_mul (2 / (3 * Rs)))).const_mul
    ((3 / 2 : ℝ) * ρ ^ (2 / 3 : ℝ))).congr_deriv ?_
  rw [show (2 : ℝ) / (3 * Rs) = (2 / 3 : ℝ) * Rs⁻¹ by ring]; ring

/-- Repaired thermal EoS (`\label{eq:thermal_equation_of_state}`, `paper.tex:677`). -/
theorem deriv_caloricInternalEnergy_entropy (Rs C ρ η : ℝ) :
    deriv (caloricInternalEnergy Rs C ρ) η =
      (1 / Rs) * ρ ^ (2 / 3 : ℝ) * Real.exp ((2 / (3 * Rs)) * (η - C)) ∧
    deriv (caloricInternalEnergy Rs C ρ) η = (2 / (3 * Rs)) * caloricInternalEnergy Rs C ρ η := by
  have hd := (hasDerivAt_caloricInternalEnergy_entropy Rs C ρ η).deriv
  exact ⟨hd, by
    rw [hd, caloricInternalEnergy_apply,
      show (2 : ℝ) / (3 * Rs) = (2 / 3 : ℝ) * Rs⁻¹ by ring]; ring⟩

/-- Counterexample for `\label{eq:thermal_equation_of_state}` (`paper.tex:677`): for $R_s, \rho > 0$
the printed $\frac{4}{9 R_s}$ prefactor is unequal to $\frac{2}{3 R_s} e(\rho, \eta)$. -/
theorem thermal_eos_prefactor_erratum_ne {Rs ρ : ℝ} (hRs : 0 < Rs) (hρ : 0 < ρ) (C η : ℝ) :
    (4 / (9 * Rs)) * ρ ^ (2 / 3 : ℝ) * Real.exp ((2 / (3 * Rs)) * (η - C)) ≠
      (2 / (3 * Rs)) * caloricInternalEnergy Rs C ρ η := by
  rw [caloricInternalEnergy_apply]
  have hpos : 0 < Rs⁻¹ * ρ ^ (2 / 3 : ℝ) * Real.exp ((2 / (3 * Rs)) * (η - C)) :=
    mul_pos (mul_pos (inv_pos.mpr hRs) (Real.rpow_pos_of_pos hρ _)) (Real.exp_pos _)
  have hdiff : (2 / (3 * Rs)) * ((3 / 2 : ℝ) * ρ ^ (2 / 3 : ℝ) *
        Real.exp ((2 / (3 * Rs)) * (η - C))) -
      (4 / (9 * Rs)) * ρ ^ (2 / 3 : ℝ) * Real.exp ((2 / (3 * Rs)) * (η - C)) =
      (5 / 9 : ℝ) * (Rs⁻¹ * ρ ^ (2 / 3 : ℝ) * Real.exp ((2 / (3 * Rs)) * (η - C))) := by
    have := hRs.ne'; field_simp; ring
  linarith

/-- Density derivative of `caloricInternalEnergy` for $\rho > 0$. -/
theorem hasDerivAt_caloricInternalEnergy_density {ρ : ℝ} (hρ : 0 < ρ) (Rs C η : ℝ) :
    HasDerivAt (fun r ↦ caloricInternalEnergy Rs C r η)
      ((2 / 3 : ℝ) * caloricInternalEnergy Rs C ρ η / ρ) ρ := by
  rw [show (fun r ↦ caloricInternalEnergy Rs C r η) =
    fun r ↦ (3 / 2 : ℝ) * r ^ (2 / 3 : ℝ) * Real.exp ((2 / (3 * Rs)) * (η - C)) from
    funext fun r ↦ caloricInternalEnergy_apply Rs C r η]
  refine (((Real.hasDerivAt_rpow_const (x := ρ) (p := (2 / 3 : ℝ)) (Or.inl hρ.ne')).const_mul
    (3 / 2 : ℝ)).mul_const (Real.exp ((2 / (3 * Rs)) * (η - C)))).congr_deriv ?_
  rw [caloricInternalEnergy_apply, Real.rpow_sub hρ, Real.rpow_one]; ring

/-- Thermodynamic pressure and ideal gas law. -/
theorem thermodynamicPressure_eq_idealGasPressure {ρ : ℝ} (hρ : 0 < ρ) (Rs C η θ : ℝ)
    (he : caloricInternalEnergy Rs C ρ η = (3 / 2 : ℝ) * Rs * θ) :
    ρ ^ 2 * deriv (fun r ↦ caloricInternalEnergy Rs C r η) ρ =
      (2 / 3 : ℝ) * caloricInternalEnergy Rs C ρ η * ρ ∧
    ρ ^ 2 * deriv (fun r ↦ caloricInternalEnergy Rs C r η) ρ = idealGasPressure Rs θ ρ := by
  have hp1 : ρ ^ 2 * deriv (fun r ↦ caloricInternalEnergy Rs C r η) ρ =
      (2 / 3 : ℝ) * caloricInternalEnergy Rs C ρ η * ρ := by
    rw [(hasDerivAt_caloricInternalEnergy_density hρ Rs C η).deriv]; have := hρ.ne'; field_simp
  exact ⟨hp1, by rw [hp1, he, idealGasPressure_apply]; ring⟩

/-- Remark 8 (`paper.tex:693–696`): kinetic pressure $\frac{2}{3} \rho e$ is expansion-independent.
-/
theorem isExpansionIndependent_kineticPressure {m ρ e : ℝ} (hm : m ≠ 0) (he : 0 < e) {u : V3}
    {f : V3 → ℝ} {fSeq : ℕ → V3 → ℝ} (hf0 : fSeq 0 = localMaxwellian m ρ u e)
    (henergy : internalEnergyDensity m u f = ρ * e)
    (hsolv : ∀ i, 1 ≤ i → HasZeroHydroMoments (fSeq i)) (hint0 : ∀ i, 1 ≤ i → Integrable (fSeq i))
    (hint1 : ∀ i, 1 ≤ i → Integrable (fun v ↦ fSeq i v • v))
    (hint2 : ∀ i, 1 ≤ i → Integrable (fun v ↦ ‖v‖ ^ 2 * fSeq i v)) (Kn : ℝ) :
    IsExpansionIndependent (fun g ↦ (2 / 3 : ℝ) * internalEnergyDensity m u g) Kn f fSeq := by
  rw [isExpansionIndependent_iff]; intro k
  rw [isExpansionIndependent_iff.mp
    (isExpansionIndependent_internalEnergyDensity hm he hf0 henergy hsolv hint0 hint1 hint2 Kn) k]

/-- Spherical-deviatoric split $\mathbb{T} = \mathbb{T}^d + \hat{p} \mathbb{I}$ (`paper.tex:701`).
-/
theorem cauchyStress_eq_deviatoric_add_mechanicalPressure (T : Mat3) :
    T = Elasticity.deviatoric T + mechanicalPressure T • (1 : Mat3) := by
  ext i j; simp only [Matrix.add_apply, Elasticity.deviatoric_apply, Fintype.card_fin,
    Nat.cast_ofNat, mechanicalPressure_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Stokes' hypothesis (`\label{eq:stokes_hypothesis_calculation}`, `paper.tex:709–712`). -/
theorem mechanicalPressure_cauchyStress (m : ℝ) (u : V3) {f : V3 → ℝ}
    (hint : ∀ i : Fin 3, Integrable (fun v ↦ (v i - u i) ^ 2 * f v)) :
    mechanicalPressure (cauchyStress m u f) = -(2 / 3 : ℝ) * internalEnergyDensity m u f := by
  have henergy :
      internalEnergyDensity m u f = ∑ i : Fin 3, (m / 2) * ∫ v, (v i - u i) ^ 2 * f v := by
    rw [internalEnergyDensity_apply, show (fun v ↦ (m / 2) * ‖v - u‖ ^ 2 * f v) =
        fun v ↦ ∑ i : Fin 3, (m / 2) * ((v i - u i) ^ 2 * f v) by
        ext v; rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ by positivity),
          Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]; ring,
      integral_fin3_sum fun i ↦ (hint i).const_mul (m / 2)]
    exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul (m / 2) _
  have hdiag : ∀ i : Fin 3, cauchyStress m u f i i = -m * ∫ v, (v i - u i) ^ 2 * f v := fun i ↦ by
    rw [cauchyStress_apply, show (fun v ↦ m * (v i - u i) * (v i - u i) * f v) =
      fun v ↦ m * ((v i - u i) ^ 2 * f v) by ext v; ring, integral_const_mul]; ring
  rw [mechanicalPressure_apply, Matrix.trace, Fin.sum_univ_three, Matrix.diag_apply,
    Matrix.diag_apply, Matrix.diag_apply, hdiag 0, hdiag 1, hdiag 2, henergy, Fin.sum_univ_three]
  ring

/-- Compressible Newtonian Cauchy stress tensor (`paper.tex:716`). -/
noncomputable def newtonianStress (p ν ζ : ℝ) (gradU : Mat3) : Mat3 :=
  (-p) • 1 + (2 * ν) • Elasticity.deviatoric (Matrix.infinitesimalStrain gradU) +
    (ζ * gradU.trace) • 1

theorem newtonianStress_def (p ν ζ : ℝ) (gradU : Mat3) : newtonianStress p ν ζ gradU =
    (-p) • 1 + (2 * ν) • Elasticity.deviatoric (Matrix.infinitesimalStrain gradU) +
      (ζ * gradU.trace) • 1 := by rfl

@[simp, grind =]
theorem newtonianStress_apply (p ν ζ : ℝ) (gradU : Mat3) (i j : Fin 3) :
    newtonianStress p ν ζ gradU i j = -p * (1 : Mat3) i j +
      (2 * ν) * Elasticity.deviatoric (Matrix.infinitesimalStrain gradU) i j +
      (ζ * gradU.trace) * (1 : Mat3) i j := by simp [newtonianStress_def]

/-- Symmetrized velocity-gradient form of `newtonianStress` (`paper.tex:716`). -/
theorem newtonianStress_eq_grad_symm (p ν ζ : ℝ) (gradU : Mat3) :
    newtonianStress p ν ζ gradU = (-p) • 1 +
      ν • (gradU + gradUᵀ - ((2 / 3 : ℝ) * gradU.trace) • (1 : Mat3)) + (ζ * gradU.trace) • 1 := by
  ext i j; simp only [newtonianStress_apply, Elasticity.deviatoric_apply, Fintype.card_fin,
    Nat.cast_ofNat, Matrix.trace_infinitesimalStrain, Matrix.infinitesimalStrain_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
  ring

/-- Mechanical pressure of `newtonianStress` and bulk-viscosity characterization (`paper.tex:718`).
-/
theorem mechanicalPressure_newtonianStress (p ν ζ : ℝ) (gradU : Mat3) :
    mechanicalPressure (newtonianStress p ν ζ gradU) = -p + ζ * gradU.trace ∧
    (gradU.trace ≠ 0 → (mechanicalPressure (newtonianStress p ν ζ gradU) = -p ↔ ζ = 0)) := by
  have hp : mechanicalPressure (newtonianStress p ν ζ gradU) = -p + ζ * gradU.trace := by
    rw [mechanicalPressure_apply, newtonianStress_def, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Elasticity.trace_deviatoric,
      Matrix.trace_one, Fintype.card_fin]; simp only [smul_eq_mul, Nat.cast_ofNat]; ring
  exact ⟨hp, fun htr ↦ by
    rw [hp]; exact ⟨fun h ↦ (mul_eq_zero.mp (by linarith)).resolve_right htr,
      fun hζ ↦ by subst hζ; ring⟩⟩

/-- Remark 9 (`paper.tex:720–726`): polyatomic pressure discrepancy
$\hat{p} + p = \rho R_s (\theta - \theta_{\mathrm{tr}})$. -/
theorem polyatomic_pressure_discrepancy (Rs ρ θ θ_tr : ℝ) :
    (-(2 / 3 : ℝ) * ρ * ((3 / 2 : ℝ) * Rs * θ_tr)) + idealGasPressure Rs θ ρ =
      ρ * Rs * (θ - θ_tr) ∧
    (ρ ≠ 0 → Rs ≠ 0 →
      (-(2 / 3 : ℝ) * ρ * ((3 / 2 : ℝ) * Rs * θ_tr) = -idealGasPressure Rs θ ρ ↔ θ_tr = θ)) := by
  have hdiff : (-(2 / 3 : ℝ) * ρ * ((3 / 2 : ℝ) * Rs * θ_tr)) + idealGasPressure Rs θ ρ =
      ρ * Rs * (θ - θ_tr) := by rw [idealGasPressure_apply]; ring
  refine ⟨hdiff, fun hρ hRs ↦ ⟨fun h ↦ ?_, fun hθ ↦ by subst hθ; rw [idealGasPressure_apply]; ring⟩⟩
  rcases mul_eq_zero.mp (show ρ * Rs * (θ - θ_tr) = 0 by linarith) with h0 | h0
  · exact False.elim ((mul_ne_zero hρ hRs) h0)
  · linarith

/-! ### Section 5.5 Theorem 1: First-Order Entropy Flux and Clausius–Duhem Identity -/

/-- Theorem 1, part 1 (`\label{eq:newj14}`, `paper.tex:752`): under $e = \frac{3}{2} R_s \theta$,
$\frac{3 R_s}{2 e} \vec{Q} = \theta^{-1} \vec{Q}$. -/
theorem entropyFlux_eq_inv_temp_smul_heatFlux {Rs θ e : ℝ} (hRs : Rs ≠ 0) (hθ : θ ≠ 0)
    (he : e = (3 / 2 : ℝ) * Rs * θ) (Q : V3) : ((3 / 2 : ℝ) * (Rs / e)) • Q = θ⁻¹ • Q := by
  subst he; congr 1; field_simp

private lemma hasFDerivAt_caloric {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Rs C : ℝ) {ρ₀ η₀ : E → ℝ} {ρ' η' : E →L[ℝ] ℝ} {x : E} (hρ : HasFDerivAt ρ₀ ρ' x)
    (hη : HasFDerivAt η₀ η' x) (hρ_pos : 0 < ρ₀ x) :
    HasFDerivAt (fun y ↦ caloricInternalEnergy Rs C (ρ₀ y) (η₀ y))
      (((2 / 3 : ℝ) * caloricInternalEnergy Rs C (ρ₀ x) (η₀ x) / ρ₀ x) • ρ' +
        ((2 / (3 * Rs)) * caloricInternalEnergy Rs C (ρ₀ x) (η₀ x)) • η') x := by
  have hr :=
    (Real.hasDerivAt_rpow_const (p := (2 / 3 : ℝ)) (Or.inl hρ_pos.ne')).comp_hasFDerivAt x hρ
  have hx :=
    (Real.hasDerivAt_exp _).comp_hasFDerivAt x ((hη.sub_const C).const_mul (2 / (3 * Rs)))
  rw [show (fun y ↦ caloricInternalEnergy Rs C (ρ₀ y) (η₀ y)) = fun y ↦
    (3 / 2 : ℝ) * ((ρ₀ y) ^ (2 / 3 : ℝ) * Real.exp ((2 / (3 * Rs)) * (η₀ y - C))) by
    ext y; rw [caloricInternalEnergy_apply]; ring]
  refine ((hr.mul hx).const_mul (3 / 2 : ℝ)).congr_fderiv ?_
  ext h; simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply,
    caloricInternalEnergy_apply, Real.rpow_sub hρ_pos, Real.rpow_one]
  have := hρ_pos.ne'; field_simp; ring

/-- Gibbs material-derivative chain rule (`paper.tex:761`). -/
theorem materialDerivScalar_caloricInternalEnergy (Rs C : ℝ) (u : V3 → ℝ → V3)
    (ρ η e θ p : V3 → ℝ → ℝ) (x : V3) (t : ℝ) (hρ_pos : 0 < ρ x t)
    (hρ_t : DifferentiableAt ℝ (ρ x) t) (hη_t : DifferentiableAt ℝ (η x) t)
    (hρ_x : DifferentiableAt ℝ (fun y ↦ ρ y t) x) (hη_x : DifferentiableAt ℝ (fun y ↦ η y t) x)
    (he : ∀ y s, e y s = caloricInternalEnergy Rs C (ρ y s) (η y s))
    (hθ : θ x t = (2 / (3 * Rs)) * e x t) (hp : p x t = (2 / 3 : ℝ) * e x t * ρ x t) :
    materialDerivScalar u e x t = (p x t / (ρ x t) ^ 2) * materialDerivScalar u ρ x t +
      θ x t * materialDerivScalar u η x t := by
  have hdt := (hasFDerivAt_caloric Rs C hρ_t.hasDerivAt.hasFDerivAt
    hη_t.hasDerivAt.hasFDerivAt hρ_pos).hasDerivAt.deriv
  simp only [add_apply, smul_apply, ContinuousLinearMap.toSpanSingleton_apply_one,
    smul_eq_mul] at hdt
  have hdx := (hasFDerivAt_caloric Rs C hρ_x.hasFDerivAt hη_x.hasFDerivAt hρ_pos).fderiv
  have hgrad : spatialGradScalar (fun y ↦ e y t) x =
      ((2 / 3 : ℝ) * caloricInternalEnergy Rs C (ρ x t) (η x t) / ρ x t) •
        spatialGradScalar (fun y ↦ ρ y t) x +
      ((2 / (3 * Rs)) * caloricInternalEnergy Rs C (ρ x t) (η x t)) •
        spatialGradScalar (fun y ↦ η y t) x := by
    ext i; simp only [spatialGradScalar_apply, funext fun y ↦ he y t, hdx, add_apply, smul_apply,
      PiLp.add_apply, PiLp.smul_apply]
  have hp_div : p x t / (ρ x t) ^ 2 =
      (2 / 3 : ℝ) * caloricInternalEnergy Rs C (ρ x t) (η x t) / ρ x t := by
    rw [hp, he x t]; have := hρ_pos.ne'; field_simp
  rw [materialDerivScalar_apply, materialDerivScalar_apply, materialDerivScalar_apply, hgrad,
    funext (he x), hdt, inner_add_right, real_inner_smul_right, real_inner_smul_right, hp_div,
    hθ, he x t]; ring

private lemma fderivDiv_smul {φ : V3 → ℝ} {F : V3 → V3} {x : V3} (hφ : DifferentiableAt ℝ φ x)
    (hF : DifferentiableAt ℝ F x) : fderivDivergence (fun y ↦ φ y • F y) x =
    ⟪F x, spatialGradScalar φ x⟫_ℝ + φ x * fderivDivergence F x := by
  rw [fderivDivergence_apply, fderivDivergence_apply, PiLp.inner_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmul : HasFDerivAt (fun y ↦ φ y * F y j) _ x :=
    hφ.hasFDerivAt.mul ((EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hF).hasFDerivAt
  rw [show (fun y ↦ (φ y • F y) j) = fun y ↦ φ y * F y j by ext y; simp [smul_eq_mul], hmul.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, spatialGradScalar_apply]
  change φ x * fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single j 1) +
      F x j * fderiv ℝ φ x (EuclideanSpace.single j 1) =
    fderiv ℝ φ x (EuclideanSpace.single j 1) * F x j +
      φ x * fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single j 1); ring

private lemma trace_defMat_eq_fderivDiv {F : V3 → V3} {x : V3} (hF : DifferentiableAt ℝ F x) :
    (Matrix.deformationMatrix F x).trace = fderivDivergence F x := by
  rw [Matrix.trace, fderivDivergence_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmv :=
    congr_arg (fun w : V3 ↦ w j) (Matrix.deformationMatrix_mulVec F x (EuclideanSpace.single j 1))
  have hlhs : ((Matrix.deformationMatrix F x).toEuclideanLin (EuclideanSpace.single j 1)) j =
      Matrix.deformationMatrix F x j j := by
    change ((Matrix.deformationMatrix F x) *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) j = _
    simp [Matrix.mulVec, dotProduct, EuclideanSpace.single]
  have hcomp : HasFDerivAt (fun y ↦ F y j) _ x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x hF.hasFDerivAt
  rw [Matrix.diag_apply, ← hlhs, hmv, hcomp.fderiv, ContinuousLinearMap.comp_apply]; rfl

/-- Theorem 1, part 2 (`\label{prop:RSConstraint}`, `paper.tex:739–772`):
continuum Clausius–Duhem entropy production identity
$\theta \xi = (\mathbb{T} + p \mathbb{I}) : \mathbb{D} - \vec{Q} \cdot
\frac{\nabla_{\vec{x}} \theta}{\theta}$. -/
theorem clausius_duhem_entropy_production (Rs C : ℝ) (u Q : V3 → ℝ → V3)
    (ρ η e θ p : V3 → ℝ → ℝ) (T : V3 → ℝ → Mat3) (x : V3) (t ξ : ℝ)
    (hρ_pos : 0 < ρ x t) (hθ_ne : θ x t ≠ 0) (hT_symm : (T x t).IsSymm)
    (hρ_t : DifferentiableAt ℝ (ρ x) t) (hη_t : DifferentiableAt ℝ (η x) t)
    (hρ_x : DifferentiableAt ℝ (fun y ↦ ρ y t) x) (hη_x : DifferentiableAt ℝ (fun y ↦ η y t) x)
    (hu_x : DifferentiableAt ℝ (fun y ↦ u y t) x) (hQ_x : DifferentiableAt ℝ (fun y ↦ Q y t) x)
    (he : ∀ y s, e y s = caloricInternalEnergy Rs C (ρ y s) (η y s))
    (hθ : ∀ y, θ y t = (2 / (3 * Rs)) * e y t) (hp : p x t = (2 / 3 : ℝ) * e x t * ρ x t)
    (hmass : deriv (ρ x) t + fderivDivergence (fun y ↦ ρ y t • u y t) x = 0)
    (henergy : ρ x t * materialDerivScalar u e x t -
      ⟪T x t, Matrix.deformationMatrix (fun y ↦ u y t) x⟫_ℝ +
      fderivDivergence (fun y ↦ Q y t) x = 0)
    (hentropy : ρ x t * materialDerivScalar u η x t +
      fderivDivergence (fun y ↦ (θ y t)⁻¹ • Q y t) x = ξ) :
    θ x t * ξ = ⟪T x t + p x t • (1 : Mat3),
        Matrix.infinitesimalStrain (Matrix.deformationMatrix (fun y ↦ u y t) x)⟫_ℝ -
      ⟪Q x t, (θ x t)⁻¹ • spatialGradScalar (fun y ↦ θ y t) x⟫_ℝ := by
  have hgibbs := congr_arg (ρ x t * ·) (materialDerivScalar_caloricInternalEnergy Rs C u ρ η e θ p
    x t hρ_pos hρ_t hη_t hρ_x hη_x he (hθ x) hp)
  have hmass_mat : materialDerivScalar u ρ x t = -ρ x t * fderivDivergence (fun y ↦ u y t) x := by
    have := fderivDiv_smul hρ_x hu_x; rw [materialDerivScalar_apply]; linarith
  have hθ_diff : DifferentiableAt ℝ (fun y ↦ θ y t) x := by
    rw [show (fun y ↦ θ y t) = fun y ↦ (2 / (3 * Rs)) * caloricInternalEnergy Rs C (ρ y t) (η y t)
      from funext fun y ↦ by rw [hθ y, he y t]]
    exact (hasFDerivAt_caloric Rs C hρ_x.hasFDerivAt hη_x.hasFDerivAt
      hρ_pos).differentiableAt.const_mul _
  have hinv_fderiv : HasFDerivAt (fun y ↦ (θ y t)⁻¹)
      (-((θ x t) ^ 2)⁻¹ • fderiv ℝ (fun y ↦ θ y t) x) x :=
    (hasDerivAt_inv hθ_ne).comp_hasFDerivAt x hθ_diff.hasFDerivAt
  have hdiv_Qθ : θ x t * fderivDivergence (fun y ↦ (θ y t)⁻¹ • Q y t) x =
      -⟪Q x t, (θ x t)⁻¹ • spatialGradScalar (fun y ↦ θ y t) x⟫_ℝ +
        fderivDivergence (fun y ↦ Q y t) x := by
    have hgrad_inv : spatialGradScalar (fun y ↦ (θ y t)⁻¹) x =
        (-((θ x t) ^ 2)⁻¹) • spatialGradScalar (fun y ↦ θ y t) x := by
      ext j; simp only [spatialGradScalar_apply, PiLp.smul_apply, smul_eq_mul, hinv_fderiv.fderiv,
        smul_apply]
    rw [fderivDiv_smul hinv_fderiv.differentiableAt hQ_x, hgrad_inv, real_inner_smul_right,
      real_inner_smul_right]; field_simp
  set H := Matrix.deformationMatrix (fun y ↦ u y t) x
  have hsymm_Tp : (T x t + p x t • (1 : Mat3)).IsSymm := by
    ext i j; simp [hT_symm.apply i j, Matrix.one_apply, eq_comm]
  have hstrain : ⟪T x t + p x t • (1 : Mat3), Matrix.infinitesimalStrain H⟫_ℝ =
      ⟪T x t, H⟫_ℝ + p x t * fderivDivergence (fun y ↦ u y t) x := by
    rw [show ⟪T x t + p x t • (1 : Mat3), Matrix.infinitesimalStrain H⟫_ℝ =
        ⟪T x t + p x t • (1 : Mat3), H⟫_ℝ by
      simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.infinitesimalStrain_apply,
        Fin.sum_univ_three, hsymm_Tp.apply 1 0, hsymm_Tp.apply 2 0, hsymm_Tp.apply 2 1]; ring,
      inner_add_left, show ⟪p x t • (1 : Mat3), H⟫_ℝ = p x t * H.trace by
        rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.trace]
        simp [Matrix.one_apply, Finset.mul_sum],
      trace_defMat_eq_fderivDiv hu_x]
  have hρ_ne : ρ x t ≠ 0 := hρ_pos.ne'
  have hp_term : ρ x t * ((p x t / (ρ x t) ^ 2) * materialDerivScalar u ρ x t) =
      -p x t * fderivDivergence (fun y ↦ u y t) x := by rw [hmass_mat]; field_simp
  have hent_mul := congr_arg (θ x t * ·) hentropy
  linarith

end Papers.arxiv_2602_21384
