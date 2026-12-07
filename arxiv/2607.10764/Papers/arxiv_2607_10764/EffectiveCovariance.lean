module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changhao He, Xiaojuan Zhang, Francois Chin
   Po Shin, "A Unified Dual Framework for Sparse-Array Near-Field Beam Focusing With Spatial
   Interference Suppression", arXiv:2607.10764 (v1), https://arxiv.org/abs/2607.10764v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2607_10764.MetricsProgram

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Effective Covariance, Slater Condition, and Semi-Infinite Beamforming Lagrangian

This module formalizes Section III-A and the Lagrangian / dual-function algebra of Section III-B
of `arXiv:2607.10764v1` under standard Lean axioms:
1. **Effective Covariance**: `effectiveCovariance`, Hermitian symmetry,
   quadratic form, positive semidefiniteness, atomic moment evaluation, and strict positive
   definiteness criteria (`posDef_effectiveCovariance_of_pos`,
   `posDef_effectiveCovariance_of_span`).
2. **Slater–Robinson Condition**: `HasSlaterBeamCondition` and the interior
   witness `w₀ = 0` (`hasSlaterBeamCondition_of_pos`).
3. **Lagrangian, Stationarity, and Closed-Form Dual Function**:
   `beamLagrangian`, `beamDualFunction`, `IsBeamDualFeasible`, `IsBeamDualOptimal`,
   `forall_beamLagrangian_le_iff_stationarity`, `isMax_beamLagrangian_iff_of_posDef`, and
   `beamDualFunction_eq_closedForm_of_posDef`.

## Main declarations

- `Papers.arxiv_2607_10764.effectiveCovariance`,
  `Papers.arxiv_2607_10764.posSemidef_effectiveCovariance`,
  `Papers.arxiv_2607_10764.posDef_effectiveCovariance_of_pos`,
  `Papers.arxiv_2607_10764.posDef_effectiveCovariance_of_span`.
- `Papers.arxiv_2607_10764.HasSlaterBeamCondition`,
  `Papers.arxiv_2607_10764.hasSlaterBeamCondition_of_pos`.
- `Papers.arxiv_2607_10764.beamLagrangian`, `Papers.arxiv_2607_10764.beamDualFunction`,
  `Papers.arxiv_2607_10764.IsBeamDualFeasible`, `Papers.arxiv_2607_10764.IsBeamDualOptimal`,
  `Papers.arxiv_2607_10764.beamDualFunction_eq_closedForm_of_posDef`.

## Source correspondence

Anchored to `_used_paper_TWC_FULL.tex`:
- Section III-A, effective covariance (lines 1369–1390): `effectiveCovariance`,
  `quadForm_effectiveCovariance`, `posSemidef_effectiveCovariance`,
  `posDef_effectiveCovariance_of_pos`, `posDef_effectiveCovariance_of_span`.
- Section III-B, Slater condition (lines 1454–1487): `HasSlaterBeamCondition`,
  `hasSlaterBeamCondition_of_pos`.
- Section III-B, Lagrangian & dual (lines 1560–1578): `beamLagrangian`, `beamDualFunction`,
  `forall_beamLagrangian_le_iff_stationarity`, `isMax_beamLagrangian_iff_of_posDef`,
  `beamDualFunction_eq_closedForm_of_posDef`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_10764

open MeasureTheory Matrix Set
open scoped ComplexConjugate ComplexOrder InnerProductSpace Topology
/-! ### 1. Effective Covariance Operator and Slater Condition -/

section Covariance
variable {M : ℕ} {Q : Type*} [MeasurableSpace Q]

/-- Effective covariance $R_{\mathrm{eff}}(\mu, \nu) = \int_{\mathcal{G}} a(q) a(q)^H\, d\mu(q) +
\nu I \in \mathbb{C}^{M \times M}$. -/
noncomputable def effectiveCovariance (a : Q → Fin M → ℂ) (G : Set Q) (μ : Measure Q) (ν : ℝ) :
    Matrix (Fin M) (Fin M) ℂ := steeringMomentMatrix a (μ.restrict G) + (ν : ℂ) • 1

theorem effectiveCovariance_def (a : Q → Fin M → ℂ) (G : Set Q) (μ : Measure Q) (ν : ℝ) :
    effectiveCovariance a G μ ν = steeringMomentMatrix a (μ.restrict G) + (ν : ℂ) • 1 := by rfl

@[simp, grind =]
theorem effectiveCovariance_apply (a : Q → Fin M → ℂ) (G : Set Q) (μ : Measure Q) (ν : ℝ)
    (i j : Fin M) : effectiveCovariance a G μ ν i j =
      (∫ q in G, a q i * star (a q j) ∂μ) + (ν : ℂ) * (1 : Matrix (Fin M) (Fin M) ℂ) i j := by
  rw [effectiveCovariance_def, Matrix.add_apply, steeringMomentMatrix_apply, Matrix.smul_apply,
    smul_eq_mul]

/-- `effectiveCovariance a G μ ν` is Hermitian for every measure $\mu$ and $\nu \in \mathbb{R}$. -/
theorem isHermitian_effectiveCovariance (a : Q → Fin M → ℂ) (G : Set Q) (μ : Measure Q) (ν : ℝ) :
    (effectiveCovariance a G μ ν).IsHermitian := by
  refine (isHermitian_steeringMomentMatrix a (μ.restrict G)).add ?_
  rw [IsHermitian, conjTranspose_smul, conjTranspose_one, RCLike.star_def, Complex.conj_ofReal]

/-- Quadratic form evaluation $w^H R_{\mathrm{eff}}(\mu, \nu) w =
\int_{\mathcal{G}} |a(q)^H w|^2\, d\mu(q) + \nu \|w\|_2^2$. -/
theorem quadForm_effectiveCovariance {a : Q → Fin M → ℂ} {G : Set Q} {μ : Measure Q}
    (ha : ∀ i j, IntegrableOn (fun q ↦ a q i * star (a q j)) G μ) (ν : ℝ) (w : Fin M → ℂ) :
    star w ⬝ᵥ (effectiveCovariance a G μ ν *ᵥ w) =
        (((∫ q in G, ‖star (a q) ⬝ᵥ w‖ ^ 2 ∂μ) + ν * vecNormSq w : ℝ) : ℂ) ∧
      (star w ⬝ᵥ (effectiveCovariance a G μ ν *ᵥ w)).re =
        (∫ q in G, ‖star (a q) ⬝ᵥ w‖ ^ 2 ∂μ) + ν * vecNormSq w := by
  have h : star w ⬝ᵥ (effectiveCovariance a G μ ν *ᵥ w) =
      (((∫ q in G, ‖star (a q) ⬝ᵥ w‖ ^ 2 ∂μ) + ν * vecNormSq w : ℝ) : ℂ) := by
    rw [effectiveCovariance_def, add_mulVec, dotProduct_add, (quadForm_steeringMomentMatrix ha w).1,
      smul_mulVec, one_mulVec, dotProduct_smul, (star_dotProduct_self_eq_vecNormSq w).1,
      smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
  exact ⟨h, by rw [h, Complex.ofReal_re]⟩

/-- $R_{\mathrm{eff}}(\mu, \nu) \succeq 0$ whenever $\nu \ge 0$ and steering products are integrable
on $\mathcal{G}$. -/
theorem posSemidef_effectiveCovariance {a : Q → Fin M → ℂ} {G : Set Q} {μ : Measure Q} {ν : ℝ}
    (ha : ∀ i j, IntegrableOn (fun q ↦ a q i * star (a q j)) G μ) (hν : 0 ≤ ν) :
    (effectiveCovariance a G μ ν).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_effectiveCovariance a G μ ν, fun w ↦ ?_⟩
  rw [(quadForm_effectiveCovariance ha ν w).1]
  exact RCLike.ofReal_nonneg.mpr
    (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (mul_nonneg hν (vecNormSq_nonneg w)))

/-- Strict diagonal loading $\nu > 0$ makes $R_{\mathrm{eff}}(\mu, \nu)$ positive definite. -/
theorem posDef_effectiveCovariance_of_pos {a : Q → Fin M → ℂ} {G : Set Q} {μ : Measure Q} {ν : ℝ}
    (ha : ∀ i j, IntegrableOn (fun q ↦ a q i * star (a q j)) G μ) (hν : 0 < ν) :
    (effectiveCovariance a G μ ν).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_effectiveCovariance a G μ ν, fun w hw ↦ ?_⟩
  rw [(quadForm_effectiveCovariance ha ν w).1]
  exact RCLike.ofReal_pos.mpr (add_pos_of_nonneg_of_pos
    (integral_nonneg fun _ ↦ sq_nonneg _) (mul_pos hν (vecNormSq_pos_iff.mpr hw)))

/-- Restriction, finiteness, mass, and moment matrix for finite non-negative Dirac sums on $G$. -/
theorem atomic_sum_restrict_and_moment {ι : Type*} [MeasurableSingletonClass Q] (s : Finset ι)
    (c : ι → ℝ) (q_pt : ι → Q) {G : Set Q} (hG_meas : MeasurableSet G)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hq : ∀ i ∈ s, q_pt i ∈ G) (a : Q → Fin M → ℂ) :
    let μ_atom : Measure Q := ∑ i ∈ s, ENNReal.ofReal (c i) • Measure.dirac (q_pt i)
    μ_atom.restrict G = μ_atom ∧ IsFiniteMeasure μ_atom ∧ μ_atom.real G = ∑ i ∈ s, c i ∧
      steeringMomentMatrix a μ_atom = ∑ i ∈ s, (c i : ℂ) • steeringOuterProd (a (q_pt i)) := by
  classical
  have hint_fn : ∀ (t : Finset ι) (f : Q → ℂ),
      Integrable f (∑ i ∈ t, ENNReal.ofReal (c i) • Measure.dirac (q_pt i)) := fun t f ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert j t' hj iht =>
      rw [Finset.sum_insert hj]
      exact ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top).add_measure iht
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, ⟨by simp⟩, by simp, by ext p r; simp [steeringMomentMatrix_apply]⟩
  | @insert i₀ s' hi₀ ih =>
    have hc₀ := hc i₀ (Finset.mem_insert_self i₀ s')
    have hq₀ := hq i₀ (Finset.mem_insert_self i₀ s')
    obtain ⟨hrest', hfin', hreal', hmom'⟩ := ih (fun i hi ↦ hc i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hq i (Finset.mem_insert_of_mem hi))
    let μ₀ : Measure Q := ENNReal.ofReal (c i₀) • Measure.dirac (q_pt i₀)
    let μ' : Measure Q := ∑ i ∈ s', ENNReal.ofReal (c i) • Measure.dirac (q_pt i)
    have hfin₀ : IsFiniteMeasure μ₀ := ⟨by simp [μ₀, ENNReal.ofReal_lt_top]⟩
    have : IsFiniteMeasure μ' := hfin'
    have hrest₀ : μ₀.restrict G = μ₀ := by
      simp [μ₀, Measure.restrict_smul, restrict_dirac' hG_meas, hq₀]
    have hreal_add : (μ₀ + μ').real G = c i₀ + ∑ i ∈ s', c i := by
      rw [measureReal_add_apply, hreal']
      simp [μ₀, Measure.real, Measure.dirac_apply' _ hG_meas, hq₀, ENNReal.toReal_ofReal hc₀]
    have hmom_add : steeringMomentMatrix a (μ₀ + μ') = (c i₀ : ℂ) • steeringOuterProd (a (q_pt i₀))
        + ∑ i ∈ s', (c i : ℂ) • steeringOuterProd (a (q_pt i)) := by
      ext p r; rw [steeringMomentMatrix_apply, Matrix.add_apply, integral_add_measure
        ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top) (hint_fn s' _)]
      have hv₀ : ∫ q, a q p * star (a q r) ∂μ₀ = (c i₀ : ℂ) * (a (q_pt i₀) p * star (a (q_pt i₀) r))
          := by simp [μ₀, integral_smul_measure, ENNReal.toReal_ofReal hc₀, Complex.real_smul]
      rw [hv₀, ← steeringMomentMatrix_apply a μ' p r, hmom', Matrix.smul_apply,
        steeringOuterProd_apply, smul_eq_mul]
    simpa only [Finset.sum_insert hi₀] using
      ⟨by rw [Measure.restrict_add, hrest₀, hrest'], inferInstance, hreal_add, hmom_add⟩

end Covariance

private theorem continuousOn_star_dotProduct {M : ℕ} {Q : Type*} [TopologicalSpace Q]
    {a : Q → Fin M → ℂ} {G : Set Q} (ha : ContinuousOn a G) (w : Fin M → ℂ) :
    ContinuousOn (fun q ↦ star (a q) ⬝ᵥ w) G :=
  (by simp_rw [dotProduct]; fun_prop : Continuous fun u : Fin M → ℂ ↦ star u ⬝ᵥ w).comp_continuousOn
    ha

section BorelCovariance
variable {M : ℕ} {Q : Type*} [TopologicalSpace Q] [T2Space Q] [MeasurableSpace Q]
  [OpensMeasurableSpace Q]

/-- Entrywise steering products are integrable on compact $\mathcal{G}$ when $a$ is continuous on
$\mathcal{G}$ and $\mu|_{\mathcal{G}}$ is finite. -/
theorem integrableOn_steering_mul_star_of_isCompact {a : Q → Fin M → ℂ} {G : Set Q} {μ : Measure Q}
    (hG : IsCompact G) (ha : ContinuousOn a G) [IsFiniteMeasure (μ.restrict G)] (i j : Fin M) :
    IntegrableOn (fun q ↦ a q i * star (a q j)) G μ :=
  (((continuous_apply i).comp_continuousOn ha).mul
    (continuous_star.comp_continuousOn ((continuous_apply j).comp_continuousOn ha))
      |>.integrableOn_of_subset_isCompact hG hG.measurableSet Subset.rfl
        (by rw [← Measure.restrict_apply_univ]; exact measure_ne_top _ univ))

/-- When $\nu \ge 0$ and $a(\mathrm{supp}(\mu|_{\mathcal{G}}))$ spans $\mathbb{C}^M$,
$R_{\mathrm{eff}}(\mu, \nu)$ is strictly positive definite. -/
theorem posDef_effectiveCovariance_of_span {a : Q → Fin M → ℂ} {G : Set Q} {μ : Measure Q} {ν : ℝ}
    (hG : IsCompact G) (ha : ContinuousOn a G) [IsFiniteMeasure (μ.restrict G)]
    (hν : 0 ≤ ν) (hspan : Submodule.span ℂ (a '' (μ.restrict G).support) = ⊤) :
    (effectiveCovariance a G μ ν).PosDef := by
  have hint := integrableOn_steering_mul_star_of_isCompact (μ := μ) hG ha
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_effectiveCovariance a G μ ν, fun w hw ↦ ?_⟩
  let f : Q → ℝ := fun q ↦ ‖star (a q) ⬝ᵥ w‖ ^ 2
  rw [(quadForm_effectiveCovariance hint ν w).1]; refine RCLike.ofReal_pos.mpr ?_
  by_contra hnotpos; rw [not_lt] at hnotpos
  have hle0 : (∫ q in G, f q ∂μ) + ν * vecNormSq w ≤ 0 := hnotpos
  have hf_cont : ContinuousOn f G :=
    (continuous_norm.pow 2).comp_continuousOn (continuousOn_star_dotProduct ha w)
  have hfin : μ G ≠ ⊤ := by rw [← Measure.restrict_apply_univ]; exact measure_ne_top _ univ
  have hint0 : ∫ q in G, f q ∂μ = 0 := le_antisymm
    (by linarith [mul_nonneg hν (vecNormSq_nonneg w)]) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hf_ae : f =ᵐ[μ.restrict G] 0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    (hf_cont.integrableOn_of_subset_isCompact hG hG.measurableSet Subset.rfl hfin)).mp hint0
  have hsupp :=
    Measure.support_subset_of_isClosed hG.isClosed (ae_restrict_mem (μ := μ) hG.measurableSet)
  have horth : ∀ q ∈ (μ.restrict G).support, star w ⬝ᵥ a q = 0 := fun q₀ hq₀ ↦ by
    by_contra hne
    have hpos : 0 < f q₀ := by
      have hc : star (star w ⬝ᵥ a q₀) = star (a q₀) ⬝ᵥ w := by simp [dotProduct, mul_comm]
      dsimp [f]; rw [← hc, norm_star]; exact pow_pos (norm_pos_iff.mpr hne) 2
    obtain ⟨U, hUo, hqU, hUG⟩ := continuousOn_iff.mp hf_cont q₀ (hsupp hq₀) (Ioi 0) isOpen_Ioi hpos
    have hU0 : (μ.restrict G) U = 0 := by
      have hUG0 : (μ.restrict G) (U ∩ G) = 0 :=
        measure_mono_null (fun q hq ↦ (hUG hq).ne') (ae_iff.mp hf_ae)
      simpa [Measure.restrict_apply' hG.measurableSet, inter_assoc] using hUG0
    exact ((Measure.mem_support_iff_forall q₀).mp hq₀ U (hUo.mem_nhds hqU)).ne' hU0
  let φ : (Fin M → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := (star w ⬝ᵥ ·), map_add' := dotProduct_add _,
      map_smul' := fun _ _ ↦ by simp [dotProduct_smul] }
  have hker : Submodule.span ℂ (a '' (μ.restrict G).support) ≤ LinearMap.ker φ :=
    Submodule.span_le.mpr fun _ ⟨q, hq, hqa⟩ ↦ hqa ▸ horth q hq
  rw [hspan, top_le_iff] at hker
  have hw0 : star w ⬝ᵥ w = 0 := LinearMap.congr_fun (LinearMap.ker_eq_top.mp hker) w
  rw [(star_dotProduct_self_eq_vecNormSq w).1, Complex.ofReal_eq_zero, vecNormSq_eq_zero_iff] at hw0
  exact hw hw0

end BorelCovariance

/-- Strict interior Slater–Robinson condition: $\exists w_0 \in \mathbb{C}^M$ with
$|a(q)^H w_0|^2 < \tau$ ($\forall q \in \mathcal{G}$) and $\|w_0\|_2^2 < P_{\mathrm{tot}}$. -/
@[expose]
def HasSlaterBeamCondition {M : ℕ} {Q : Type*} (a : Q → Fin M → ℂ) (G : Set Q) (τ P_tot : ℝ) :
    Prop := ∃ w₀ : Fin M → ℂ, (∀ q ∈ G, ‖star (a q) ⬝ᵥ w₀‖ ^ 2 < τ) ∧ vecNormSq w₀ < P_tot

theorem hasSlaterBeamCondition_def {M : ℕ} {Q : Type*} (a : Q → Fin M → ℂ) (G : Set Q)
    (τ P_tot : ℝ) : HasSlaterBeamCondition a G τ P_tot =
      ∃ w₀ : Fin M → ℂ, (∀ q ∈ G, ‖star (a q) ⬝ᵥ w₀‖ ^ 2 < τ) ∧ vecNormSq w₀ < P_tot := by rfl

@[grind =]
theorem hasSlaterBeamCondition_iff {M : ℕ} {Q : Type*} {a : Q → Fin M → ℂ} {G : Set Q}
    {τ P_tot : ℝ} : HasSlaterBeamCondition a G τ P_tot ↔
      ∃ w₀ : Fin M → ℂ, (∀ q ∈ G, ‖star (a q) ⬝ᵥ w₀‖ ^ 2 < τ) ∧ vecNormSq w₀ < P_tot := by rfl

/-- `HasSlaterBeamCondition` holds with $w_0 = 0$ whenever $\tau > 0$ and $P_{\mathrm{tot}} > 0$. -/
theorem hasSlaterBeamCondition_of_pos {M : ℕ} {Q : Type*} (a : Q → Fin M → ℂ) (G : Set Q)
    {τ P_tot : ℝ} (hτ : 0 < τ) (hP : 0 < P_tot) : HasSlaterBeamCondition a G τ P_tot :=
  ⟨0, fun _ _ ↦ by simpa using hτ, by simpa [vecNormSq_eq_zero_iff.mpr rfl] using hP⟩

/-! ### 2. Lagrangian, Wirtinger Stationarity, and Closed-Form Dual Function -/

private theorem re_hermitian_quadForm_add {M : ℕ} {R : Matrix (Fin M) (Fin M) ℂ}
    (hR : R.IsHermitian) (u d : Fin M → ℂ) :
    (star (u + d) ⬝ᵥ (R *ᵥ (u + d))).re =
      (star u ⬝ᵥ (R *ᵥ u)).re + 2 * (star (R *ᵥ u) ⬝ᵥ d).re + (star d ⬝ᵥ (R *ᵥ d)).re := by
  have h1 : star u ⬝ᵥ (R *ᵥ d) = star (R *ᵥ u) ⬝ᵥ d := by rw [dotProduct_mulVec, star_mulVec, hR.eq]
  have h2 : star d ⬝ᵥ (R *ᵥ u) = star (star (R *ᵥ u) ⬝ᵥ d) := by simp [dotProduct, mul_comm]
  have hexp : star (u + d) ⬝ᵥ (R *ᵥ (u + d)) = star u ⬝ᵥ (R *ᵥ u) +
      (star (R *ᵥ u) ⬝ᵥ d + star (star (R *ᵥ u) ⬝ᵥ d)) + star d ⬝ᵥ (R *ᵥ d) := by
    rw [star_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h1, h2]; ring
  rw [hexp, Complex.add_re, Complex.add_re, Complex.add_re, RCLike.star_def, Complex.conj_re]; ring

section DualAlgebra
variable {M : ℕ} {Q : Type*} [MeasurableSpace Q]

/-- The Lagrangian $\mathcal{L}(w, \mu, \nu) = \mathrm{Re}(a_t^H w) -
\mathrm{Re}(w^H R_{\mathrm{eff}}(\mu, \nu) w) + \tau \mu(\mathcal{G}) + \nu P_{\mathrm{tot}}$. -/
noncomputable def beamLagrangian (a_t : Fin M → ℂ) (a : Q → Fin M → ℂ) (G : Set Q) (τ P_tot : ℝ)
    (w : Fin M → ℂ) (μ : Measure Q) (ν : ℝ) : ℝ :=
  (star a_t ⬝ᵥ w).re - (star w ⬝ᵥ (effectiveCovariance a G μ ν *ᵥ w)).re + τ * μ.real G + ν * P_tot

theorem beamLagrangian_def (a_t : Fin M → ℂ) (a : Q → Fin M → ℂ) (G : Set Q) (τ P_tot : ℝ)
    (w : Fin M → ℂ) (μ : Measure Q) (ν : ℝ) :
    beamLagrangian a_t a G τ P_tot w μ ν = (star a_t ⬝ᵥ w).re -
      (star w ⬝ᵥ (effectiveCovariance a G μ ν *ᵥ w)).re + τ * μ.real G + ν * P_tot := by rfl

/-- Primal-slack decomposition of `beamLagrangian`. -/
theorem beamLagrangian_eq_primal_add_slack (a_t : Fin M → ℂ) {a : Q → Fin M → ℂ} {G : Set Q}
    (τ P_tot : ℝ) (w : Fin M → ℂ) {μ : Measure Q} (ν : ℝ) [IsFiniteMeasure (μ.restrict G)]
    (ha : ∀ i j, IntegrableOn (fun q ↦ a q i * star (a q j)) G μ) :
    beamLagrangian a_t a G τ P_tot w μ ν = (star a_t ⬝ᵥ w).re +
      (∫ q in G, (τ - ‖star (a q) ⬝ᵥ w‖ ^ 2) ∂μ) + ν * (P_tot - vecNormSq w) := by
  have hfin : μ G ≠ ⊤ := by rw [← Measure.restrict_apply_univ]; exact measure_ne_top _ univ
  have hc : IntegrableOn (fun q ↦ ((‖star (a q) ⬝ᵥ w‖ ^ 2 : ℝ) : ℂ)) G μ := by
    rw [show (fun q ↦ ((‖star (a q) ⬝ᵥ w‖ ^ 2 : ℝ) : ℂ)) =
        fun q ↦ ∑ i : Fin M, ∑ j : Fin M, star (w i) * (a q i * star (a q j)) * w j by
      ext q; rw [← quadForm_steeringOuterProd]
      simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      ((ha i j).const_mul (star (w i))).mul_const (w j)
  have hint_sq : IntegrableOn (fun q ↦ ‖star (a q) ⬝ᵥ w‖ ^ 2) G μ :=
    Complex.reCLM.integrable_comp hc
  rw [beamLagrangian_def, (quadForm_effectiveCovariance ha ν w).2,
    integral_sub (integrableOn_const hfin) hint_sq, setIntegral_const, smul_eq_mul]; ring

/-- Exact Wirtinger completion-of-the-square identity around any $w^\star$ satisfying
$R_{\mathrm{eff}}(\mu, \nu) w^\star = \tfrac{1}{2} a_t$. -/
theorem beamLagrangian_eq_sub_quadForm_of_stationarity (a_t : Fin M → ℂ) (a : Q → Fin M → ℂ)
    (G : Set Q) (τ P_tot : ℝ) {w_star : Fin M → ℂ} {μ : Measure Q} {ν : ℝ}
    (hstat : effectiveCovariance a G μ ν *ᵥ w_star = ((1 / 2 : ℝ) : ℂ) • a_t) (w : Fin M → ℂ) :
    beamLagrangian a_t a G τ P_tot w μ ν = beamLagrangian a_t a G τ P_tot w_star μ ν -
      (star (w - w_star) ⬝ᵥ (effectiveCovariance a G μ ν *ᵥ (w - w_star))).re := by
  have hw : beamLagrangian a_t a G τ P_tot w μ ν =
      beamLagrangian a_t a G τ P_tot (w_star + (w - w_star)) μ ν := by rw [add_sub_cancel]
  have hquad := re_hermitian_quadForm_add (isHermitian_effectiveCovariance a G μ ν) w_star
    (w - w_star)
  have hlin : 2 * (star (effectiveCovariance a G μ ν *ᵥ w_star) ⬝ᵥ (w - w_star)).re =
      (star a_t ⬝ᵥ (w - w_star)).re := by
    rw [hstat, star_smul, smul_dotProduct, RCLike.star_def, Complex.conj_ofReal, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; linarith
  rw [hw, beamLagrangian_def, beamLagrangian_def, dotProduct_add, Complex.add_re, hquad, hlin]; ring

/-- When $R_{\mathrm{eff}}(\mu, \nu) \succeq 0$, $w \mapsto \mathcal{L}(w, \mu, \nu)$ is bounded
above if and only if $R_{\mathrm{eff}}(\mu, \nu) w^\star = \tfrac{1}{2} a_t$ is solvable. -/
theorem bddAbove_range_beamLagrangian_iff {a_t : Fin M → ℂ} {a : Q → Fin M → ℂ} {G : Set Q}
    {τ P_tot : ℝ} {μ : Measure Q} {ν : ℝ} (hpsd : (effectiveCovariance a G μ ν).PosSemidef) :
    BddAbove (Set.range fun w ↦ beamLagrangian a_t a G τ P_tot w μ ν) ↔
      ∃ w_star, effectiveCovariance a G μ ν *ᵥ w_star = ((1 / 2 : ℝ) : ℂ) • a_t := by
  constructor
  · rintro ⟨B, hB⟩
    let R := effectiveCovariance a G μ ν
    have hR : R.IsHermitian := hpsd.isHermitian
    have hker : ∀ z : Fin M → ℂ, R *ᵥ z = 0 → star z ⬝ᵥ a_t = 0 := fun z hz ↦ by
      have hre0 : ∀ u : Fin M → ℂ, R *ᵥ u = 0 → (star a_t ⬝ᵥ u).re = 0 := fun u hu ↦ by
        by_contra hne
        let c0 := τ * μ.real G + ν * P_tot
        have hle : beamLagrangian a_t a G τ P_tot ((((|B - c0| + 1) / (star a_t ⬝ᵥ u).re : ℝ) : ℂ) •
          u) μ ν ≤ B := hB ⟨_, rfl⟩
        rw [beamLagrangian_def, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, mulVec_smul, hu, smul_zero, dotProduct_zero,
          Complex.zero_re, sub_zero, div_mul_cancel₀ _ hne] at hle
        linarith [le_abs_self (B - c0)]
      have hreI := hre0 (Complex.I • z) (by rw [mulVec_smul, hz, smul_zero])
      rw [dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im] at hreI
      rw [← show star (star a_t ⬝ᵥ z) = star z ⬝ᵥ a_t by simp [dotProduct, mul_comm], star_eq_zero]
      exact Complex.ext (by simpa using hre0 z hz) (by simp; linarith)
    let b := hR.eigenvectorBasis
    let y : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 (((1 / 2 : ℝ) : ℂ) • a_t)
    let w_euc : EuclideanSpace ℂ (Fin M) := ∑ k : Fin M,
      (if hR.eigenvalues k = 0 then 0 else (hR.eigenvalues k : ℂ)⁻¹ * ⟪b k, y⟫_ℂ) • b k
    refine ⟨w_euc.ofLp, ?_⟩
    have hmul : R *ᵥ w_euc.ofLp = (∑ k : Fin M, ⟪b k, y⟫_ℂ • b k).ofLp := by
      simp only [w_euc, WithLp.ofLp_sum, WithLp.ofLp_smul, mulVec_sum, mulVec_smul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · have hbk : R *ᵥ (b k).ofLp = 0 := by rw [hR.mulVec_eigenvectorBasis k, hk, zero_smul]
        have hin : ⟪b k, y⟫_ℂ = ((1 / 2 : ℝ) : ℂ) * (star (b k).ofLp ⬝ᵥ a_t) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp [y]
        rw [zero_smul, hin, hker (b k).ofLp hbk, mul_zero, zero_smul]
      · rw [hR.mulVec_eigenvectorBasis k]
        have hne : (hR.eigenvalues k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
        ext m; simp only [Pi.smul_apply, smul_eq_mul, RCLike.real_smul_eq_coe_mul]
        calc
          ((hR.eigenvalues k : ℂ)⁻¹ * ⟪b k, y⟫_ℂ) * ((hR.eigenvalues k : ℂ) * (b k).ofLp m)
            = ((hR.eigenvalues k : ℂ) * (hR.eigenvalues k : ℂ)⁻¹) * (⟪b k, y⟫_ℂ * (b k).ofLp m) :=
              by ring
          _ = ⟪b k, y⟫_ℂ * (b k).ofLp m := by rw [mul_inv_cancel₀ hne, one_mul]
    rw [hmul, b.sum_repr' y]
  · rintro ⟨w_star, hstat⟩
    refine ⟨beamLagrangian a_t a G τ P_tot w_star μ ν, ?_⟩
    rintro _ ⟨w, rfl⟩; dsimp only
    rw [beamLagrangian_eq_sub_quadForm_of_stationarity a_t a G τ P_tot hstat w]
    have hnn : 0 ≤ (star (w - w_star) ⬝ᵥ (effectiveCovariance a G μ ν *ᵥ (w - w_star))).re := by
      simpa using (RCLike.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg (w - w_star))).1
    linarith

/-- When $R_{\mathrm{eff}}(\mu, \nu) \succeq 0$, $w^\star$ maximizes
$w \mapsto \mathcal{L}(w, \mu, \nu)$ iff $R_{\mathrm{eff}}(\mu, \nu) w^\star = \tfrac{1}{2} a_t$. -/
theorem forall_beamLagrangian_le_iff_stationarity {a_t : Fin M → ℂ} {a : Q → Fin M → ℂ} {G : Set Q}
    {τ P_tot : ℝ} {μ : Measure Q} {ν : ℝ} (hpsd : (effectiveCovariance a G μ ν).PosSemidef)
    (w_star : Fin M → ℂ) :
    (∀ w, beamLagrangian a_t a G τ P_tot w μ ν ≤ beamLagrangian a_t a G τ P_tot w_star μ ν) ↔
      effectiveCovariance a G μ ν *ᵥ w_star = ((1 / 2 : ℝ) : ℂ) • a_t := by
  refine ⟨fun hmax ↦ ?_, fun hstat w ↦ ?_⟩
  · obtain ⟨w₀, hw₀⟩ := (bddAbove_range_beamLagrangian_iff (τ := τ) (P_tot := P_tot) hpsd).mp
      ⟨_, by rintro _ ⟨w, rfl⟩; exact hmax w⟩
    have hsq := beamLagrangian_eq_sub_quadForm_of_stationarity a_t a G τ P_tot hw₀ w_star
    have hnn : 0 ≤ (star (w_star - w₀) ⬝ᵥ (effectiveCovariance a G μ ν *ᵥ (w_star - w₀))).re := by
      simpa using (RCLike.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg (w_star - w₀))).1
    have hq0 : star (w_star - w₀) ⬝ᵥ (effectiveCovariance a G μ ν *ᵥ (w_star - w₀)) = 0 :=
      Complex.ext (by rw [Complex.zero_re]; linarith [hmax w₀])
        (by rw [Complex.zero_im]; simpa using
          hpsd.isHermitian.im_star_dotProduct_mulVec_self (w_star - w₀))
    have hker := hpsd.dotProduct_mulVec_zero_iff.mp hq0
    rw [mulVec_sub, sub_eq_zero] at hker; exact hker.trans hw₀
  · rw [beamLagrangian_eq_sub_quadForm_of_stationarity a_t a G τ P_tot hstat w]
    have hnn : 0 ≤ (star (w - w_star) ⬝ᵥ (effectiveCovariance a G μ ν *ᵥ (w - w_star))).re := by
      simpa using (RCLike.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg (w - w_star))).1
    linarith

/-- Dual objective $g(\mu, \nu) = \sup_{w \in \mathbb{C}^M} \mathcal{L}(w, \mu, \nu)$. -/
noncomputable def beamDualFunction (a_t : Fin M → ℂ) (a : Q → Fin M → ℂ) (G : Set Q) (τ P_tot : ℝ)
    (μ : Measure Q) (ν : ℝ) : ℝ := sSup (Set.range fun w ↦ beamLagrangian a_t a G τ P_tot w μ ν)

theorem beamDualFunction_def (a_t : Fin M → ℂ) (a : Q → Fin M → ℂ) (G : Set Q) (τ P_tot : ℝ)
    (μ : Measure Q) (ν : ℝ) : beamDualFunction a_t a G τ P_tot μ ν =
      sSup (Set.range fun w ↦ beamLagrangian a_t a G τ P_tot w μ ν) := by rfl

/-- Dual feasibility predicate: $\mu|_{\mathcal{G}}$ finite, $\nu \ge 0$, and $\mathcal{L}(\cdot,
\mu, \nu)$ bounded above. -/
@[expose]
def IsBeamDualFeasible (a_t : Fin M → ℂ) (a : Q → Fin M → ℂ) (G : Set Q) (τ P_tot : ℝ)
    (μ : Measure Q) (ν : ℝ) : Prop :=
  IsFiniteMeasure (μ.restrict G) ∧ 0 ≤ ν ∧
    BddAbove (Set.range fun w ↦ beamLagrangian a_t a G τ P_tot w μ ν)

@[grind =]
theorem isBeamDualFeasible_iff {a_t : Fin M → ℂ} {a : Q → Fin M → ℂ} {G : Set Q} {τ P_tot : ℝ}
    {μ : Measure Q} {ν : ℝ} : IsBeamDualFeasible a_t a G τ P_tot μ ν ↔
      IsFiniteMeasure (μ.restrict G) ∧ 0 ≤ ν ∧
        BddAbove (Set.range fun w ↦ beamLagrangian a_t a G τ P_tot w μ ν) := by rfl

/-- Dual optimality predicate minimizing `beamDualFunction` over all dual-feasible $(\mu, \nu)$. -/
@[expose]
def IsBeamDualOptimal (a_t : Fin M → ℂ) (a : Q → Fin M → ℂ) (G : Set Q) (τ P_tot : ℝ)
    (μ_star : Measure Q) (ν_star : ℝ) : Prop :=
  IsBeamDualFeasible a_t a G τ P_tot μ_star ν_star ∧ ∀ μ ν, IsBeamDualFeasible a_t a G τ P_tot μ ν →
    beamDualFunction a_t a G τ P_tot μ_star ν_star ≤ beamDualFunction a_t a G τ P_tot μ ν

@[grind =]
theorem isBeamDualOptimal_iff {a_t : Fin M → ℂ} {a : Q → Fin M → ℂ} {G : Set Q} {τ P_tot : ℝ}
    {μ_star : Measure Q} {ν_star : ℝ} : IsBeamDualOptimal a_t a G τ P_tot μ_star ν_star ↔
      IsBeamDualFeasible a_t a G τ P_tot μ_star ν_star ∧
        ∀ μ ν, IsBeamDualFeasible a_t a G τ P_tot μ ν →
          beamDualFunction a_t a G τ P_tot μ_star ν_star ≤
            beamDualFunction a_t a G τ P_tot μ ν := by rfl

/-- Evaluation of `beamDualFunction` at any stationary point $w^\star$ when $R_{\mathrm{eff}}
\succeq 0$. -/
theorem beamDualFunction_eq_of_stationarity {a_t : Fin M → ℂ} {a : Q → Fin M → ℂ} {G : Set Q}
    (τ P_tot : ℝ) {μ : Measure Q} {ν : ℝ} {w_star : Fin M → ℂ}
    (hpsd : (effectiveCovariance a G μ ν).PosSemidef)
    (hstat : effectiveCovariance a G μ ν *ᵥ w_star = ((1 / 2 : ℝ) : ℂ) • a_t) :
    beamDualFunction a_t a G τ P_tot μ ν = beamLagrangian a_t a G τ P_tot w_star μ ν ∧
      beamDualFunction a_t a G τ P_tot μ ν =
        (1 / 2) * (star a_t ⬝ᵥ w_star).re + τ * μ.real G + ν * P_tot := by
  have hmax :=
    (forall_beamLagrangian_le_iff_stationarity (τ := τ) (P_tot := P_tot) hpsd w_star).mpr hstat
  have heq₁ : beamDualFunction a_t a G τ P_tot μ ν = beamLagrangian a_t a G τ P_tot w_star μ ν :=
    le_antisymm (csSup_le (range_nonempty _) fun _ ⟨w, hw⟩ ↦ hw ▸ hmax w)
      (le_csSup ⟨_, by rintro _ ⟨w, rfl⟩; exact hmax w⟩ ⟨w_star, rfl⟩)
  have hq : (star w_star ⬝ᵥ (effectiveCovariance a G μ ν *ᵥ w_star)).re =
      (1 / 2) * (star a_t ⬝ᵥ w_star).re := by
    rw [hstat, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, show star w_star ⬝ᵥ a_t = star (star a_t ⬝ᵥ w_star) by
        simp [dotProduct, mul_comm], RCLike.star_def, Complex.conj_re]
  exact ⟨heq₁, by rw [heq₁, beamLagrangian_def, hq]; ring⟩

/-- Unique Lagrangian maximizer $w^\star = \tfrac{1}{2} R_{\mathrm{eff}}(\mu, \nu)^{-1} a_t$ when
$R_{\mathrm{eff}}(\mu, \nu) \succ 0$. -/
theorem isMax_beamLagrangian_iff_of_posDef {a_t : Fin M → ℂ} {a : Q → Fin M → ℂ} {G : Set Q}
    {τ P_tot : ℝ} {μ : Measure Q} {ν : ℝ} (hpd : (effectiveCovariance a G μ ν).PosDef)
    (w : Fin M → ℂ) :
    (∀ u, beamLagrangian a_t a G τ P_tot u μ ν ≤ beamLagrangian a_t a G τ P_tot w μ ν) ↔
      w = ((1 / 2 : ℝ) : ℂ) • ((effectiveCovariance a G μ ν)⁻¹ *ᵥ a_t) := by
  rw [forall_beamLagrangian_le_iff_stationarity hpd.posSemidef w]
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
  refine ⟨fun hstat ↦ ?_, fun h ↦ by rw [h, mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ hunit,
    one_mulVec]⟩
  simpa [mulVec_mulVec, nonsing_inv_mul _ hunit, mulVec_smul] using
    congrArg ((effectiveCovariance a G μ ν)⁻¹ *ᵥ ·) hstat

/-- Closed-form dual objective $g(\mu, \nu) = \tfrac{1}{4} \mathrm{Re}(a_t^H
R_{\mathrm{eff}}(\mu, \nu)^{-1} a_t) + \tau \mu(\mathcal{G}) + \nu P_{\mathrm{tot}}$ whenever
$R_{\mathrm{eff}}(\mu, \nu) \succ 0$. -/
theorem beamDualFunction_eq_closedForm_of_posDef (a_t : Fin M → ℂ) {a : Q → Fin M → ℂ} {G : Set Q}
    (τ P_tot : ℝ) {μ : Measure Q} {ν : ℝ} (hpd : (effectiveCovariance a G μ ν).PosDef) :
    beamDualFunction a_t a G τ P_tot μ ν =
      (1 / 4) * (star a_t ⬝ᵥ ((effectiveCovariance a G μ ν)⁻¹ *ᵥ a_t)).re +
        τ * μ.real G + ν * P_tot := by
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
  let w_star := ((1 / 2 : ℝ) : ℂ) • ((effectiveCovariance a G μ ν)⁻¹ *ᵥ a_t)
  have hstat : effectiveCovariance a G μ ν *ᵥ w_star = ((1 / 2 : ℝ) : ℂ) • a_t := by
    rw [mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ hunit, one_mulVec]
  rw [(beamDualFunction_eq_of_stationarity τ P_tot hpd.posSemidef hstat).2]
  simp [w_star, dotProduct_smul]; ring

end DualAlgebra


end Papers.arxiv_2607_10764
