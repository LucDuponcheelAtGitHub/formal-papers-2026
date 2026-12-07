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
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Continuum Balance Laws and the BGK H-Theorem

Formalizes Sections 3 and 4 of `arXiv:2602.21384v2`: macroscopic balance laws derived from the
Boltzmann/BGK equation, moment decompositions of
stress, total energy, energy flux, and entropy flux, convective reductions from conservative laws,
and the BGK H-theorem together
with Remark 4 heat-bath and Clausius inequalities on
bounded Gauss–Green domains (plus a non-vacuous swirling-ball witness).

Note on normal convention in Remark 4 (`\label{eq:thermal_bath}`, `paper.tex:478`): the boundary
term `∫_{∂Ω} Φ · n dS` uses the inward unit normal `n = -D.outwardNormal`, formalized explicitly
in `deriv_integratedEntropy_ge_boundary_flux`.

## Main declarations

- `integral_mass_peculiar_of_moments`, `integral_peculiar_of_moments`,
  `integral_momentum_flux_decomp`, `totalEnergyDensity_eq_internal_add_kinetic`,
  `totalEnergyFlux_eq_heatFlux_sub_stress_add_convective`, `integral_entropy_flux_decomp`.
- `integral_mass_bgkCollisionOp`, `integral_momentum_bgkCollisionOp`,
  `integral_energy_bgkCollisionOp`.
- `kinetic_transport_integral`, `conservative_mass_balance_of_bgk`,
  `conservative_momentum_balance_of_bgk`, `kinetic_energy_balance_of_bgk`,
  `kinetic_entropy_balance_of_bgk`.
- `fderivDivergence_smul`, `tensorDivergence_smul_vecOuter`, `fderivDivergence_symm_mulVec`,
  `convective_momentum_balance_of_conservative`, `convective_entropy_balance_of_conservative`,
  `internal_energy_balance_of_conservative`.
- `integral_sub_mul_log_localMaxwellian_eq_zero`, `bgkEntropyProduction_eq_relative_integral`,
  `bgkEntropyProduction_nonneg`, `bgkEntropyProduction_eq_zero_iff`,
  `bgkEntropyProduction_eq_zero_iff_of_continuous`.
- `integratedEntropy`, `integratedEntropy_def`, `integratedEntropy_apply`,
  `deriv_integratedEntropy_ge_boundary_flux`, `deriv_integratedEntropy_nonneg_of_isolated`,
  `exists_swirling_ball3_clausius_witness`.

## Source correspondence

- `paper.tex` (`arXiv:2602.21384v2`), Section 3 (`paper.tex:334–442`,
  `\label{eq:balance_law_mass}`–`\label{eq:BGK_entropy_production}`) and Section 4
  (`paper.tex:443–500`, `\label{eq:expression_for_xi}`–`\label{eq:clausius_inequality}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_21384
open Filter MeasureTheory Matrix Metric Real Set
open scoped ContDiff Matrix.Norms.Frobenius InnerProductSpace Topology
local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "ev" => Eventually.of_forall
local notation "eS" => fun j : Fin 3 ↦ EuclideanSpace.single j (1 : ℝ)
local notation "pE" => fun j : Fin 3 ↦ (EuclideanSpace.proj j : V3 →L[ℝ] ℝ)

private lemma imul {c : ℝ} {f : V3 → ℝ} {g : V3 → V3} (h : Integrable (fun v ↦ f v • g v)) :
    Integrable (fun v ↦ (c * f v) • g v) :=
  (h.smul c).congr (ev fun _ ↦ by simp [Pi.smul_apply, mul_smul])
private lemma iAdd {E : Type*} [NormedAddCommGroup E] {f g : V3 → E}
    (hf : Integrable f) (hg : Integrable g) : Integrable (fun v ↦ f v + g v) := hf.add hg
private lemma iSub {E : Type*} [NormedAddCommGroup E] {f g : V3 → E}
    (hf : Integrable f) (hg : Integrable g) : Integrable (fun v ↦ f v - g v) := hf.sub hg
private lemma igAdd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : V3 → E}
    (hf : Integrable f) (hg : Integrable g) :
    (∫ v, f v + g v) = (∫ v, f v) + ∫ v, g v := integral_add hf hg
private lemma igSub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : V3 → E}
    (hf : Integrable f) (hg : Integrable g) :
    (∫ v, f v - g v) = (∫ v, f v) - ∫ v, g v := integral_sub hf hg
private lemma impec {m : ℝ} {u : V3} {f : V3 → ℝ} (hf : Integrable f)
    (hfv : Integrable (fun v ↦ f v • v)) : Integrable (fun v ↦ (m * f v) • (v - u)) :=
  (iSub (imul (c := m) hfv) ((hf.const_mul m).smul_const u)).congr
    (ev fun v ↦ (smul_sub (m * f v) v u).symm)
private lemma nsq (u v : V3) : ‖v‖ ^ 2 = ‖v - u‖ ^ 2 + 2 * ⟪u, v - u⟫_ℝ + ‖u‖ ^ 2 := by
  conv_lhs => rw [show v = (v - u) + u from (sub_add_cancel v u).symm]
  rw [norm_add_sq_real, real_inner_comm]
private lemma insq {u : V3} {f : V3 → ℝ} (hf : Integrable f) (hfv : Integrable (fun v ↦ f v • v))
    (h2 : Integrable (fun v ↦ ‖v - u‖ ^ 2 * f v)) : Integrable (fun v ↦ ‖v‖ ^ 2 * f v) := by
  have hp : Integrable (fun v ↦ f v • (v - u)) :=
    (iSub hfv (hf.smul_const u)).congr (ev fun v ↦ (smul_sub (f v) v u).symm)
  exact (iAdd (iAdd h2 (((innerSL ℝ u).integrable_comp hp).const_mul 2))
    (hf.const_mul (‖u‖ ^ 2))).congr (ev fun v ↦ by
      dsimp only; rw [innerSL_apply_apply, inner_smul_right, nsq u v]; ring)
private lemma ie3 {F : V3 → V3} (hF : Integrable F) (i : Fin 3) :
    (∫ v, F v) i = ∫ v, F v i := integral_euclidean3_apply hF i
private lemma dcoord {F : V3 → V3} {x : V3} (hF : DifferentiableAt ℝ F x) (j : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ F y j) x :=
  ((pE j).hasFDerivAt.comp x hF.hasFDerivAt).differentiableAt
private lemma dlin {F G : V3 → V3} {x : V3} (s : ℝ) (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) : fderivDivergence (fun y ↦ F y + s • G y) x =
      fderivDivergence F x + s * fderivDivergence G x := by
  simp only [fderivDivergence_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change fderiv ℝ (fun y ↦ F y j + s * G y j) x (eS j) = _
  rw [((dcoord hF j).hasFDerivAt.fun_add ((dcoord hG j).hasFDerivAt.const_mul s)).fderiv]; rfl
private lemma dadd {F G : V3 → V3} {x : V3} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) : fderivDivergence (fun y ↦ F y + G y) x =
      fderivDivergence F x + fderivDivergence G x := by simpa using dlin 1 hF hG
private lemma dsub {F G : V3 → V3} {x : V3} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) : fderivDivergence (fun y ↦ F y - G y) x =
      fderivDivergence F x - fderivDivergence G x := by
  simpa [sub_eq_add_neg] using dlin (-1 : ℝ) hF hG
private lemma ivel2 {m : ℝ} {u : V3} {f : V3 → ℝ} (hf : Integrable f)
    (hfv : Integrable (fun v ↦ f v • v))
    (hfw2 : ∀ i j : Fin 3, Integrable (fun v ↦ (v i - u i) * (v j - u j) * f v)) (i j : Fin 3) :
    Integrable (fun v ↦ m * v i * v j * f v) ∧ (∫ v, m * v i * v j * f v) =
      -cauchyStress m u f i j + u j * (∫ v, m * (v i - u i) * f v) +
        u i * (∫ v, m * (v j - u j) * f v) + u i * u j * massDensity m f := by
  have hw : ∀ k, Integrable (fun v ↦ m * (v k - u k) * f v) := fun k ↦
    ((integrable_euclidean3_iff.mp (impec (m := m) (u := u) hf hfv)) k).congr
      (ev fun _ ↦ by simp [smul_eq_mul]; ring)
  have h1 := (hfw2 i j).const_mul m; have h2 := (hw i).const_mul (u j)
  have h3 := (hw j).const_mul (u i); have h4 := (hf.const_mul m).const_mul (u i * u j)
  have heq : (fun v ↦ m * v i * v j * f v) = fun v ↦
      (m * ((v i - u i) * (v j - u j) * f v) + u j * (m * (v i - u i) * f v)) +
        (u i * (m * (v j - u j) * f v) + u i * u j * (m * f v)) := by ext v; ring
  refine ⟨heq ▸ iAdd (iAdd h1 h2) (iAdd h3 h4), ?_⟩
  rw [heq, igAdd (iAdd h1 h2) (iAdd h3 h4), igAdd h1 h2, igAdd h3 h4, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, cauchyStress_apply,
    massDensity_apply, show m * ∫ v, (v i - u i) * (v j - u j) * f v =
      ∫ v, m * (v i - u i) * (v j - u j) * f v by
    rw [← integral_const_mul]; exact integral_congr_ae (ev fun _ ↦ by ring)]; ring
private lemma ivelf0 {e : ℝ} (he : 0 < e) (m ρ : ℝ) (u : V3) :
    Integrable (fun v ↦ localMaxwellian m ρ u e v • v) := by
  have hw : Integrable (fun v ↦ localMaxwellian m ρ u e v • (v - u)) :=
    integrable_euclidean3_iff.mpr fun i ↦
      (integrable_monomial_peculiar_localMaxwellian he m ρ u (Pi.single i 1)).congr (ev fun v ↦ by
        dsimp only; rw [monomialEval_apply, Fin.prod_univ_three, PiLp.smul_apply, smul_eq_mul]
        fin_cases i <;> simp <;> ring)
  exact (iAdd hw ((integrable_localMaxwellian he m ρ u).smul_const u)).congr
    (ev fun v ↦ by ext i; dsimp only; simp [smul_eq_mul]; ring)
private lemma aesm_deriv {μ : Measure V3} {t δ : ℝ} (hδ : 0 < δ) {g : V3 → ℝ → ℝ}
    (hm : ∀ s ∈ ball t δ, AEStronglyMeasurable (fun v ↦ g v s) μ)
    (hd : ∀ᵐ v ∂μ, DifferentiableAt ℝ (g v) t) :
    AEStronglyMeasurable (fun v ↦ deriv (g v) t) μ := by
  let h : ℕ → ℝ := fun n ↦ (δ / 2) * ((n : ℝ) + 1)⁻¹
  have hp : ∀ n, 0 < h n := fun _ ↦ mul_pos (half_pos hδ) (inv_pos.mpr (by positivity))
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n v ↦ (h n)⁻¹ * (g v (t + h n) - g v t))
    (fun n ↦ ((hm _ ?_).sub (hm t (mem_ball_self hδ))).const_mul (h n)⁻¹) ?_
  · rw [mem_ball, dist_self_add_left, Real.norm_eq_abs, abs_of_pos (hp n)]
    have h1 : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    dsimp only [h]; linarith [mul_le_mul_of_nonneg_left h1 (half_pos hδ).le]
  · filter_upwards [hd] with v hv
    refine (hasDerivAt_iff_tendsto_slope_zero.mp hv.hasDerivAt).comp (tendsto_nhdsWithin_iff.mpr
      ⟨?_, ev fun n ↦ (hp n).ne'⟩)
    simpa [h] using (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)).const_mul (δ / 2)
private lemma aesm_fderiv {x : V3} {δ : ℝ} (hδ : 0 < δ) {g : V3 → V3 → ℝ}
    (hm : ∀ y ∈ ball x δ, AEStronglyMeasurable (fun v ↦ g y v))
    (hd : ∀ v, DifferentiableAt ℝ (fun y ↦ g y v) x) :
    AEStronglyMeasurable (fun v ↦ fderiv ℝ (fun y ↦ g y v) x) := by
  have hc : ∀ k : Fin 3, AEStronglyMeasurable (fun v ↦ fderiv ℝ (fun y ↦ g y v) x (eS k)) :=
    fun k ↦ by
      set ek := eS k; have hx0 : x + (0 : ℝ) • ek = x := by simp
      have hγ : HasDerivAt (fun s : ℝ ↦ x + s • ek) ek (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ek).const_add x
      have hdc : ∀ v, HasDerivAt (fun s ↦ g (x + s • ek) v)
          (fderiv ℝ (fun y ↦ g y v) x ek) (0 : ℝ) := fun v ↦ by
        have hf0 : HasFDerivAt (fun y ↦ g y v) (fderiv ℝ (fun y ↦ g y v) x)
            (x + (0 : ℝ) • ek) := hx0.symm ▸ (hd v).hasFDerivAt
        exact hf0.comp_hasDerivAt (0 : ℝ) hγ
      refine (aesm_deriv hδ (g := fun v s ↦ g (x + s • ek) v) (fun s hs ↦ hm _ ?_)
        (ev fun v ↦ (hdc v).differentiableAt)).congr (ev fun v ↦ (hdc v).deriv)
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
      simpa [ek, mem_ball, dist_self_add_left, norm_smul, PiLp.norm_single, Real.norm_eq_abs]
        using hs
  rw [show (fun v ↦ fderiv ℝ (fun y ↦ g y v) x) =
      fun v ↦ ∑ k : Fin 3, (fderiv ℝ (fun y ↦ g y v) x (eS k)) • pE k by
    ext v w; conv_lhs =>
      rw [(show w = ∑ k : Fin 3, w k • eS k by
        ext j; fin_cases j <;> simp [EuclideanSpace.single, Fin.sum_univ_three]), map_sum]
    simp [Fin.sum_univ_three, mul_comm]]
  exact Finset.univ.aestronglyMeasurable_fun_sum fun k _ ↦ (hc k).smul_const _

/-- Vanishing of $\int_{\mathbb{R}^3} m f(v)(v - u)\,dv$ under moments $(\rho, \rho u)$. -/
theorem integral_mass_peculiar_of_moments {m ρ : ℝ} {u : V3} {f : V3 → ℝ}
    (hρ : massDensity m f = ρ) (hu : momentumDensity m f = ρ • u) (hf : Integrable f)
    (hfv : Integrable (fun v ↦ f v • v)) : (∫ v, (m * f v) • (v - u)) = 0 := by
  rw [show (fun v ↦ (m * f v) • (v - u)) = fun v ↦ (m * f v) • v - (m * f v) • u by
    ext v i; simp [smul_sub], igSub (imul (c := m) hfv) ((hf.const_mul m).smul_const u),
    ← momentumDensity_apply, hu, integral_smul_const, ← massDensity_apply, hρ, sub_self]

/-- Vanishing of $\int_{\mathbb{R}^3} f(v)(v - u)\,dv$ for $m \neq 0$ under matching moments. -/
theorem integral_peculiar_of_moments {m ρ : ℝ} (hm : m ≠ 0) {u : V3} {f : V3 → ℝ}
    (hρ : massDensity m f = ρ) (hu : momentumDensity m f = ρ • u) (hf : Integrable f)
    (hfv : Integrable (fun v ↦ f v • v)) : (∫ v, f v • (v - u)) = 0 := by
  have h := integral_mass_peculiar_of_moments hρ hu hf hfv
  rw [show (fun v ↦ (m * f v) • (v - u)) = fun v ↦ m • (f v • (v - u)) by
    ext v i; simp [mul_smul], integral_smul] at h
  exact (smul_eq_zero.mp h).resolve_left hm

/-- Decomposition $\int_{\mathbb{R}^3} m v \otimes v f(v)\,dv = -\mathbb{T} + \rho u \otimes u$. -/
theorem integral_momentum_flux_decomp {m ρ : ℝ} {u : V3} {f : V3 → ℝ} (hρ : massDensity m f = ρ)
    (hu : momentumDensity m f = ρ • u) (hf : Integrable f) (hfv : Integrable (fun v ↦ f v • v))
    (hfw2 : ∀ i j : Fin 3, Integrable (fun v ↦ (v i - u i) * (v j - u j) * f v)) :
    (Matrix.of fun i j ↦ ∫ v, m * v i * v j * f v) = -cauchyStress m u f + ρ • vecOuter u u := by
  have hz : ∀ k : Fin 3, (∫ v, m * (v k - u k) * f v) = 0 := fun k ↦ by
    rw [show (fun v ↦ m * (v k - u k) * f v) = fun v ↦ ((m * f v) • (v - u)) k by
      ext v; simp [smul_eq_mul]; ring, ← ie3 (impec hf hfv) k,
      integral_mass_peculiar_of_moments hρ hu hf hfv, PiLp.zero_apply]
  ext i j; simp only [Matrix.of_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
    vecOuter_apply, smul_eq_mul, (ivel2 hf hfv hfw2 i j).2, hz, hρ]; ring

/-- Decomposition $\mathcal{E} = \rho e + \frac{1}{2} \rho \lVert u \rVert^2$. -/
theorem totalEnergyDensity_eq_internal_add_kinetic {m ρ : ℝ} {u : V3} {f : V3 → ℝ}
    (hρ : massDensity m f = ρ) (hu : momentumDensity m f = ρ • u) (hf : Integrable f)
    (hfv : Integrable (fun v ↦ f v • v)) (hfw2 : Integrable (fun v ↦ ‖v - u‖ ^ 2 * f v)) :
    totalEnergyDensity m f = internalEnergyDensity m u f + (1 / 2 : ℝ) * ρ * ‖u‖ ^ 2 := by
  have hpec := impec (m := m) (u := u) hf hfv
  have h1 : Integrable (fun v ↦ (m / 2) * (‖v - u‖ ^ 2 * f v)) := hfw2.const_mul (m / 2)
  have h2 : Integrable (fun v ↦ (innerSL ℝ u) ((m * f v) • (v - u))) :=
    (innerSL ℝ u).integrable_comp hpec
  have h3 : Integrable (fun v ↦ ((1 / 2 : ℝ) * ‖u‖ ^ 2) * (m * f v)) :=
    (hf.const_mul m).const_mul ((1 / 2 : ℝ) * ‖u‖ ^ 2)
  rw [totalEnergyDensity_apply, show (fun v ↦ (1 / 2 : ℝ) * m * ‖v‖ ^ 2 * f v) = fun v ↦
      ((m / 2) * (‖v - u‖ ^ 2 * f v) + (innerSL ℝ u) ((m * f v) • (v - u))) +
        ((1 / 2 : ℝ) * ‖u‖ ^ 2) * (m * f v) by
      ext v; simp only [innerSL_apply_apply, inner_smul_right, nsq u v]; ring,
    igAdd (iAdd h1 h2) h3, igAdd h1 h2, (innerSL ℝ u).integral_comp_comm hpec,
    integral_mass_peculiar_of_moments hρ hu hf hfv, map_zero, add_zero,
    integral_const_mul ((1 / 2 : ℝ) * ‖u‖ ^ 2), ← massDensity_apply m f, hρ,
    internalEnergyDensity_apply, integral_const_mul, show (m / 2) * ∫ v, ‖v - u‖ ^ 2 * f v =
      ∫ v, (m / 2) * ‖v - u‖ ^ 2 * f v by
      rw [← integral_const_mul]; exact integral_congr_ae (ev fun _ ↦ by ring)]; ring

/-- Decomposition $\mathcal{F}=\vec{Q}-\mathbb{T}u+\rho e u+\frac{1}{2}\rho\lVert u\rVert^2 u$. -/
theorem totalEnergyFlux_eq_heatFlux_sub_stress_add_convective {m ρ e : ℝ} {u : V3} {f : V3 → ℝ}
    (hρ : massDensity m f = ρ) (hu : momentumDensity m f = ρ • u)
    (he : internalEnergyDensity m u f = ρ * e) (hf : Integrable f)
    (hfv : Integrable (fun v ↦ f v • v))
    (hfw2 : ∀ i j : Fin 3, Integrable (fun v ↦ (v i - u i) * (v j - u j) * f v))
    (hfw3 : Integrable (fun v ↦ (‖v - u‖ ^ 2 * f v) • (v - u))) :
    totalEnergyFlux m f = heatFlux m u f - (cauchyStress m u f).toEuclideanLin u +
      (ρ * e) • u + ((1 / 2 : ℝ) * ρ * ‖u‖ ^ 2) • u := by
  have hfw2_n : Integrable (fun v ↦ ‖v - u‖ ^ 2 * f v) :=
    (show (fun v ↦ ‖v - u‖ ^ 2 * f v) = fun v ↦ ∑ j : Fin 3, (v j - u j) * (v j - u j) * f v by
      ext v; rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [sq]) ▸ integrable_fin3_sum fun j ↦ hfw2 j j
  have hcu : ∀ i : Fin 3, (fun v ↦ ((m * ⟪u, v - u⟫_ℝ * f v) • (v - u)) i) =
      fun v ↦ ∑ j : Fin 3, u j * (m * ((v i - u i) * (v j - u j) * f v)) := fun i ↦ by
    ext v; simp only [PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, PiLp.sub_apply,
      RCLike.inner_apply, conj_trivial, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hA1 : Integrable (fun v ↦ ((1 / 2 : ℝ) * m * ‖v - u‖ ^ 2 * f v) • (v - u)) :=
    (imul (c := (1 / 2 : ℝ) * m) hfw3).congr (ev fun _ ↦ by dsimp only; simp [mul_assoc])
  have hA2 : Integrable (fun v ↦ (m * ⟪u, v - u⟫_ℝ * f v) • (v - u)) :=
    integrable_euclidean3_iff.mpr fun i ↦ (hcu i).symm ▸
      integrable_fin3_sum fun j ↦ ((hfw2 i j).const_mul m).const_mul (u j)
  have hA3 : Integrable (fun v ↦ ((1 / 2 : ℝ) * ‖u‖ ^ 2) • ((m * f v) • (v - u))) :=
    (impec (m := m) (u := u) hf hfv).smul ((1 / 2 : ℝ) * ‖u‖ ^ 2)
  have hBu : Integrable (fun v ↦ ((1 / 2 : ℝ) * m * ‖v‖ ^ 2 * f v) • u) :=
    (((insq hf hfv hfw2_n).const_mul ((1 / 2 : ℝ) * m)).congr
      (ev fun _ ↦ by dsimp only; ring)).smul_const u
  have hint2 : (∫ v, (m * ⟪u, v - u⟫_ℝ * f v) • (v - u)) =
      -(cauchyStress m u f).toEuclideanLin u := by
    ext i; rw [ie3 hA2 i, PiLp.neg_apply, hcu i,
      integral_fin3_sum fun j ↦ ((hfw2 i j).const_mul m).const_mul (u j)]
    change _ = -((cauchyStress m u f *ᵥ u.ofLp) i)
    rw [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_const_mul, cauchyStress_apply, integral_congr_ae (ev fun v ↦
        show m * ((v i - u i) * (v j - u j) * f v) = m * (v i - u i) * (v j - u j) * f v by ring)]
      ring
  rw [totalEnergyFlux_apply, show (fun v ↦ ((1 / 2 : ℝ) * m * ‖v‖ ^ 2 * f v) • v) = fun v ↦
      (((1 / 2 : ℝ) * m * ‖v - u‖ ^ 2 * f v) • (v - u) + (m * ⟪u, v - u⟫_ℝ * f v) • (v - u)) +
        (((1 / 2 : ℝ) * ‖u‖ ^ 2) • ((m * f v) • (v - u)) +
          ((1 / 2 : ℝ) * m * ‖v‖ ^ 2 * f v) • u) by
      ext v i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, nsq u v]
      ring,
    igAdd (iAdd hA1 hA2) (iAdd hA3 hBu), igAdd hA1 hA2, igAdd hA3 hBu,
    ← heatFlux_apply, hint2, integral_smul, integral_mass_peculiar_of_moments hρ hu hf hfv,
    smul_zero, zero_add, integral_smul_const, ← totalEnergyDensity_apply,
    totalEnergyDensity_eq_internal_add_kinetic hρ hu hf hfv hfw2_n, he, add_smul]; abel

/-- Decomposition $\int_{\mathbb{R}^3} (-k_B f \log f) v\,dv = (\rho \eta) u + \vec{\Phi}$. -/
theorem integral_entropy_flux_decomp {kB : ℝ} (u : V3) {f : V3 → ℝ}
    (hflog : Integrable (fun v ↦ kB * Real.log (f v) * f v))
    (hflux : Integrable (fun v ↦ (-kB * f v * Real.log (f v)) • (v - u))) :
    (∫ v, (-kB * f v * Real.log (f v)) • v) = entropyDensity kB f • u + entropyFlux kB u f := by
  have h1 : Integrable (fun v ↦ (-(kB * Real.log (f v) * f v)) • u) :=
    (hflog.neg.congr (ev fun _ ↦ by simp [Pi.neg_apply])).smul_const u
  rw [show (fun v ↦ (-kB * f v * Real.log (f v)) • v) = fun v ↦
      (-(kB * Real.log (f v) * f v)) • u + (-kB * f v * Real.log (f v)) • (v - u) by
      ext v i; simp [smul_eq_mul]; ring, igAdd h1 hflux, integral_smul_const,
    ← entropyFlux_apply, entropyDensity_apply, ← integral_neg]

/-- Mass conservation $\int_{\mathbb{R}^3} m Q_{\mathrm{BGK}}(f, f^{(0)})\,dv = 0$. -/
theorem integral_mass_bgkCollisionOp {m e ρ : ℝ} (hm : m ≠ 0) (he : 0 < e) (τ : ℝ) (u : V3)
    {f : V3 → ℝ} (hρ : massDensity m f = ρ) (hf : Integrable f) :
    (∫ v, m * bgkCollisionOp τ f (localMaxwellian m ρ u e) v) = 0 := by
  rw [show (fun v ↦ m * bgkCollisionOp τ f (localMaxwellian m ρ u e) v) = fun v ↦ -(1 / τ) *
      (m * f v - m * localMaxwellian m ρ u e v) by ext v; rw [bgkCollisionOp_apply]; ring,
    integral_const_mul, igSub (hf.const_mul m) ((integrable_localMaxwellian he m ρ u).const_mul m),
    ← massDensity_apply, ← massDensity_apply, hρ, massDensity_localMaxwellian hm he, sub_self,
    mul_zero]

/-- Momentum conservation $\int_{\mathbb{R}^3} m v Q_{\mathrm{BGK}}(f, f^{(0)})(v)\,dv = 0$. -/
theorem integral_momentum_bgkCollisionOp {m e ρ : ℝ} (hm : m ≠ 0) (he : 0 < e) (τ : ℝ) (u : V3)
    {f : V3 → ℝ} (hu : momentumDensity m f = ρ • u) (hfv : Integrable (fun v ↦ f v • v)) :
    (∫ v, (m * bgkCollisionOp τ f (localMaxwellian m ρ u e) v) • v) = 0 := by
  rw [show (fun v ↦ (m * bgkCollisionOp τ f (localMaxwellian m ρ u e) v) • v) =
      fun v ↦ (-(1 / τ)) • ((m * f v) • v - (m * localMaxwellian m ρ u e v) • v) by
        ext v i; simp [bgkCollisionOp_apply, smul_eq_mul]; ring,
    integral_smul, igSub (imul hfv) (imul (ivelf0 he m ρ u)), ← momentumDensity_apply,
    ← momentumDensity_apply, hu, momentumDensity_localMaxwellian hm he, sub_self, smul_zero]

/-- Energy conservation $\int \frac{1}{2} m \lVert v \rVert^2 Q_{\mathrm{BGK}}\,dv = 0$. -/
theorem integral_energy_bgkCollisionOp {m e ρ : ℝ} (hm : m ≠ 0) (he : 0 < e) (τ : ℝ) (u : V3)
    {f : V3 → ℝ} (hρ : massDensity m f = ρ) (hu : momentumDensity m f = ρ • u)
    (hef : internalEnergyDensity m u f = ρ * e) (hf : Integrable f)
    (hfv : Integrable (fun v ↦ f v • v)) (hfw2 : Integrable (fun v ↦ ‖v - u‖ ^ 2 * f v)) :
    (∫ v, (1 / 2 : ℝ) * m * ‖v‖ ^ 2 * bgkCollisionOp τ f (localMaxwellian m ρ u e) v) = 0 := by
  have hIf : Integrable (fun v ↦ (1 / 2 : ℝ) * m * ‖v‖ ^ 2 * f v) :=
    ((insq hf hfv hfw2).const_mul ((1 / 2 : ℝ) * m)).congr (ev fun _ ↦ by dsimp only; ring)
  have hIf0 : Integrable (fun v ↦ (1 / 2 : ℝ) * m * ‖v‖ ^ 2 * localMaxwellian m ρ u e v) :=
    ((insq (integrable_localMaxwellian he m ρ u) (ivelf0 he m ρ u)
      (integrable_norm_peculiar_sq_localMaxwellian he m ρ u)).const_mul ((1 / 2 : ℝ) * m)).congr
      (ev fun _ ↦ by dsimp only; ring)
  rw [show (fun v ↦ (1 / 2 : ℝ) * m * ‖v‖ ^ 2 * bgkCollisionOp τ f (localMaxwellian m ρ u e) v) =
      fun v ↦ -(1 / τ) * ((1 / 2 : ℝ) * m * ‖v‖ ^ 2 * f v -
        (1 / 2 : ℝ) * m * ‖v‖ ^ 2 * localMaxwellian m ρ u e v) by
        ext v; rw [bgkCollisionOp_apply]; ring,
    integral_const_mul, igSub hIf hIf0, ← totalEnergyDensity_apply,
    ← totalEnergyDensity_apply, totalEnergyDensity_eq_internal_add_kinetic hρ hu hf hfv hfw2, hef,
    totalEnergyDensity_localMaxwellian hm he]; ring

/-- Velocity-space Leibniz transport identity for $D_v[g(\cdot, v, \cdot)](x, t)$. -/
theorem kinetic_transport_integral {g : V3 → V3 → ℝ → ℝ} {x : V3} {t δ : ℝ} {Bt Bx : V3 → ℝ}
    (hδ : 0 < δ) (hg_t : ∀ s ∈ ball t δ, Integrable (fun v ↦ g x v s))
    (hg_x : ∀ y ∈ ball x δ, Integrable (fun v ↦ g y v t))
    (hgv_x : ∀ y ∈ ball x δ, Integrable (fun v ↦ g y v t • v))
    (hgt_diff : ∀ v, ∀ s ∈ ball t δ, DifferentiableAt ℝ (fun r ↦ g x v r) s)
    (hgx_diff : ∀ v, ∀ y ∈ ball x δ, DifferentiableAt ℝ (fun z ↦ g z v t) y)
    (hBt : Integrable Bt) (hgt_le : ∀ v, ∀ s ∈ ball t δ, ‖deriv (fun r ↦ g x v r) s‖ ≤ Bt v)
    (hBx : Integrable Bx)
    (hgx_le : ∀ v, ∀ y ∈ ball x δ, ‖v‖ * ‖fderiv ℝ (fun z ↦ g z v t) y‖ ≤ Bx v) :
    Integrable (fun v ↦ kineticDerivScalar v (fun y s ↦ g y v s) x t) ∧
      deriv (fun s ↦ ∫ v, g x v s) t + fderivDivergence (fun y ↦ ∫ v, g y v t • v) x =
        ∫ v, kineticDerivScalar v (fun y s ↦ g y v s) x t := by
  obtain ⟨ht_int, ht_has⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds t hδ)
    (eventually_of_mem (ball_mem_nhds t hδ) fun s hs ↦ (hg_t s hs).aestronglyMeasurable)
    (hg_t t (mem_ball_self hδ)) (aesm_deriv hδ (fun s hs ↦ (hg_t s hs).aestronglyMeasurable)
      (ev fun v ↦ hgt_diff v t (mem_ball_self hδ))) (ev hgt_le) hBt
    (ev fun v s hs ↦ (hgt_diff v s hs).hasDerivAt)
  have hx_meas := aesm_fderiv hδ (fun y hy ↦ (hg_x y hy).aestronglyMeasurable)
    (fun v ↦ hgx_diff v x (mem_ball_self hδ))
  have hcoord : ∀ j : Fin 3, Integrable (fun v ↦ v j * spatialGradScalar (fun z ↦ g z v t) x j) ∧
      fderiv ℝ (fun y ↦ (∫ v, g y v t • v) j) x (eS j) =
        ∫ v, v j * spatialGradScalar (fun z ↦ g z v t) x j := fun j ↦ by
    let F' : V3 → V3 → (V3 →L[ℝ] ℝ) := fun y v ↦ v j • fderiv ℝ (fun z ↦ g z v t) y
    have hFj : ∀ y ∈ ball x δ, Integrable (fun v ↦ v j * g y v t) := fun y hy ↦
      ((integrable_euclidean3_iff.mp (hgv_x y hy)) j).congr
        (ev fun _ ↦ by simp [smul_eq_mul, mul_comm])
    have hF'm : AEStronglyMeasurable (F' x) := (pE j).continuous.aestronglyMeasurable.smul hx_meas
    have hF'le : ∀ v, ∀ y ∈ ball x δ, ‖F' y v‖ ≤ Bx v := fun v y hy ↦ by
      rw [norm_smul]; exact (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v j)
        (norm_nonneg _)).trans (hgx_le v y hy)
    have hF'i := hBx.mono' hF'm (ev fun v ↦ hF'le v x (mem_ball_self hδ))
    have hhas := hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun y v ↦ v j * g y v t)
      (F' := F') (ball_mem_nhds x hδ) (eventually_of_mem (ball_mem_nhds x hδ) fun y hy ↦
        (hFj y hy).aestronglyMeasurable) (hFj x (mem_ball_self hδ)) hF'm (ev hF'le) hBx
      (ev fun v y hy ↦ (hgx_diff v y hy).hasFDerivAt.const_smul (v j))
    have hev : (fun y ↦ (∫ v, g y v t • v) j) =ᶠ[𝓝 x] (fun y ↦ ∫ v, v j * g y v t) :=
      eventually_of_mem (ball_mem_nhds x hδ) fun y hy ↦ by
        dsimp only; rw [ie3 (hgv_x y hy) j]
        exact integral_congr_ae (ev fun _ ↦ by simp [smul_eq_mul, mul_comm])
    let evj := ContinuousLinearMap.apply ℝ ℝ (eS j)
    have hintj : Integrable (fun v ↦ v j * spatialGradScalar (fun z ↦ g z v t) x j) :=
      (evj.integrable_comp hF'i).congr (ev fun _ ↦ by simp [F', evj, spatialGradScalar_apply])
    refine ⟨hintj, ?_⟩
    rw [hev.fderiv_eq, hhas.fderiv]; exact (evj.integral_comp_comm hF'i).symm.trans
      (integral_congr_ae (ev fun _ ↦ by simp [F', evj, spatialGradScalar_apply]))
  have hinner : (fun v ↦ ⟪v, spatialGradScalar (fun z ↦ g z v t) x⟫_ℝ) =
      fun v ↦ ∑ j : Fin 3, v j * spatialGradScalar (fun z ↦ g z v t) x j := by
    ext v; simp [PiLp.inner_apply, mul_comm]
  have hx_int := hinner ▸ integrable_fin3_sum fun j ↦ (hcoord j).1
  have hdiv : fderivDivergence (fun y ↦ ∫ v, g y v t • v) x =
      ∫ v, ⟪v, spatialGradScalar (fun z ↦ g z v t) x⟫_ℝ := by
    rw [fderivDivergence_apply, hinner, integral_fin3_sum fun j ↦ (hcoord j).1]
    exact Finset.sum_congr rfl fun j _ ↦ (hcoord j).2
  exact ⟨(iAdd ht_int hx_int).congr (ev fun _ ↦ by simp [kineticDerivScalar_apply]),
    by rw [ht_has.deriv, hdiv, ← igAdd ht_int hx_int]
       exact integral_congr_ae (ev fun _ ↦ by simp [kineticDerivScalar_apply])⟩

section KineticBGKTransport
variable {f : V3 → V3 → ℝ → ℝ} {ρ τ e : V3 → ℝ → ℝ} {u : V3 → ℝ → V3}
  {x : V3} {m kB t δ : ℝ} {Bt Bx : V3 → ℝ}

private lemma div_congr {F G : V3 → V3} {x : V3} (h : F =ᶠ[𝓝 x] G) :
    fderivDivergence F x = fderivDivergence G x := by
  simp only [fderivDivergence_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (fun y ↦ F y j) =ᶠ[𝓝 x] (fun y ↦ G y j) := h.mono fun _ hy ↦ congrArg (· j) hy
  exact congrArg (fun L : V3 →L[ℝ] ℝ ↦ L (eS j)) hj.fderiv_eq

private lemma kwt (ψ : V3 → ℝ) (hδ : 0 < δ)
    (hg_t : ∀ s ∈ ball t δ, Integrable (fun v ↦ ψ v * f x v s))
    (hg_x : ∀ y ∈ ball x δ, Integrable (fun v ↦ ψ v * f y v t))
    (hgv_x : ∀ y ∈ ball x δ, Integrable (fun v ↦ (ψ v * f y v t) • v))
    (hft_diff : ∀ v, ∀ s ∈ ball t δ, DifferentiableAt ℝ (fun r ↦ f x v r) s)
    (hfx_diff : ∀ v, ∀ y ∈ ball x δ, DifferentiableAt ℝ (fun z ↦ f z v t) y)
    (hBt : Integrable Bt) (hft_le : ∀ v, ∀ s ∈ ball t δ, |ψ v| * ‖deriv (fun r ↦ f x v r) s‖ ≤ Bt v)
    (hBx : Integrable Bx)
    (hfx_le : ∀ v, ∀ y ∈ ball x δ, ‖v‖ * (|ψ v| * ‖fderiv ℝ (fun z ↦ f z v t) y‖) ≤ Bx v) :
    deriv (fun s ↦ ∫ v, ψ v * f x v s) t + fderivDivergence (fun y ↦ ∫ v, (ψ v * f y v t) • v) x =
      ∫ v, ψ v * kineticDerivScalar v (fun y s ↦ f y v s) x t := by
  rw [(kinetic_transport_integral (g := fun y v s ↦ ψ v * f y v s) hδ hg_t hg_x hgv_x
    (fun v s hs ↦ (hft_diff v s hs).const_mul (ψ v))
    (fun v y hy ↦ (hfx_diff v y hy).const_mul (ψ v)) hBt
    (fun v s hs ↦ by rw [deriv_const_mul_field, norm_mul, Real.norm_eq_abs]; exact hft_le v s hs)
    hBx (fun v y hy ↦ by
      rw [((hfx_diff v y hy).hasFDerivAt.const_mul (ψ v)).fderiv, norm_smul, Real.norm_eq_abs]
      exact hfx_le v y hy)).2]
  refine integral_congr_ae (ev fun v ↦ ?_)
  have hgrad : spatialGradScalar (fun y ↦ ψ v * f y v t) x =
      ψ v • spatialGradScalar (fun y ↦ f y v t) x := by
    ext i; simp only [spatialGradScalar_apply, PiLp.smul_apply, smul_eq_mul]
    rw [((hfx_diff v x (mem_ball_self hδ)).hasFDerivAt.const_mul (ψ v)).fderiv, smul_apply,
      smul_eq_mul]
  dsimp only; simp only [kineticDerivScalar_apply, deriv_const_mul_field, hgrad, inner_smul_right]
  ring

/-- Conservative continuity equation $\partial_t \rho + \nabla_x \cdot (\rho u) = 0$ from BGK. -/
theorem conservative_mass_balance_of_bgk (hm : m ≠ 0) (he : 0 < e x t) (hδ : 0 < δ)
    (hbgk : ∀ v, kineticDerivScalar v (fun y s ↦ f y v s) x t =
      bgkCollisionOp (τ x t) (fun w ↦ f x w t) (localMaxwellian m (ρ x t) (u x t) (e x t)) v)
    (hρ : ∀ s ∈ ball t δ, massDensity m (fun v ↦ f x v s) = ρ x s)
    (hu : ∀ y ∈ ball x δ, momentumDensity m (fun v ↦ f y v t) = ρ y t • u y t)
    (hf : ∀ y ∈ ball x δ, ∀ s ∈ ball t δ, Integrable (fun v ↦ f y v s))
    (hfv_x : ∀ y ∈ ball x δ, Integrable (fun v ↦ f y v t • v))
    (hft_diff : ∀ v, ∀ s ∈ ball t δ, DifferentiableAt ℝ (fun r ↦ f x v r) s)
    (hfx_diff : ∀ v, ∀ y ∈ ball x δ, DifferentiableAt ℝ (fun z ↦ f z v t) y)
    (hBt : Integrable Bt) (hft_le : ∀ v, ∀ s ∈ ball t δ, ‖deriv (fun r ↦ f x v r) s‖ ≤ Bt v)
    (hBx : Integrable Bx)
    (hfx_le : ∀ v, ∀ y ∈ ball x δ, ‖v‖ * ‖fderiv ℝ (fun z ↦ f z v t) y‖ ≤ Bx v) :
    deriv (ρ x) t + fderivDivergence (fun y ↦ ρ y t • u y t) x = 0 := by
  have hx : x ∈ ball x δ := mem_ball_self hδ; have ht : t ∈ ball t δ := mem_ball_self hδ
  have hev_t : (fun s ↦ ∫ v, m * f x v s) =ᶠ[𝓝 t] ρ x :=
    eventually_of_mem (ball_mem_nhds t hδ) fun s hs ↦ by dsimp; rw [← massDensity_apply, hρ s hs]
  have hev_x : (fun y ↦ ∫ v, (m * f y v t) • v) =ᶠ[𝓝 x] (fun y ↦ ρ y t • u y t) :=
    eventually_of_mem (ball_mem_nhds x hδ) fun y hy ↦ by
      dsimp; rw [← momentumDensity_apply, hu y hy]
  rw [← hev_t.deriv_eq, ← div_congr hev_x, kwt (fun _ ↦ m) hδ
      (fun s hs ↦ (hf x hx s hs).const_mul m) (fun y hy ↦ (hf y hy t ht).const_mul m)
      (fun y hy ↦ imul (hfv_x y hy)) hft_diff hfx_diff (hBt.const_mul |m|)
      (fun v s hs ↦ mul_le_mul_of_nonneg_left (hft_le v s hs) (abs_nonneg m)) (hBx.const_mul |m|)
      (fun v y hy ↦ by linarith [mul_le_mul_of_nonneg_left (hfx_le v y hy) (abs_nonneg m)]),
    ← integral_mass_bgkCollisionOp hm he (τ x t) (u x t) (hρ t ht) (hf x hx t ht)]
  exact integral_congr_ae (ev fun v ↦ by dsimp only; rw [hbgk v])

/-- Conservative momentum balance $\partial_t(\rho u)+\nabla\cdot(-\mathbb{T}+\rho u\otimes u)=0$.
-/
theorem conservative_momentum_balance_of_bgk (hm : m ≠ 0) (he : 0 < e x t) (hδ : 0 < δ)
    (hbgk : ∀ v, kineticDerivScalar v (fun y s ↦ f y v s) x t =
      bgkCollisionOp (τ x t) (fun w ↦ f x w t) (localMaxwellian m (ρ x t) (u x t) (e x t)) v)
    (hρ : ∀ y ∈ ball x δ, massDensity m (fun v ↦ f y v t) = ρ y t)
    (hu : ∀ y ∈ ball x δ, ∀ s ∈ ball t δ, momentumDensity m (fun v ↦ f y v s) = ρ y s • u y s)
    (hf_x : ∀ y ∈ ball x δ, Integrable (fun v ↦ f y v t))
    (hfv : ∀ y ∈ ball x δ, ∀ s ∈ ball t δ, Integrable (fun v ↦ f y v s • v))
    (hfw2_x : ∀ y ∈ ball x δ, ∀ i j : Fin 3,
      Integrable (fun v ↦ (v i - u y t i) * (v j - u y t j) * f y v t))
    (hft_diff : ∀ v, ∀ s ∈ ball t δ, DifferentiableAt ℝ (fun r ↦ f x v r) s)
    (hfx_diff : ∀ v, ∀ y ∈ ball x δ, DifferentiableAt ℝ (fun z ↦ f z v t) y)
    (hBt : Integrable Bt) (hft_le : ∀ v, ∀ s ∈ ball t δ, ‖v‖ * ‖deriv (fun r ↦ f x v r) s‖ ≤ Bt v)
    (hBx : Integrable Bx)
    (hfx_le : ∀ v, ∀ y ∈ ball x δ, ‖v‖ ^ 2 * ‖fderiv ℝ (fun z ↦ f z v t) y‖ ≤ Bx v) :
    (WithLp.toLp 2 fun i ↦ deriv (fun s ↦ (ρ x s • u x s) i) t) +
      tensorDivergence (fun y ↦ -cauchyStress m (u y t) (fun v ↦ f y v t) +
        ρ y t • vecOuter (u y t) (u y t)) x = 0 := by
  have hx : x ∈ ball x δ := mem_ball_self hδ; have ht : t ∈ ball t δ := mem_ball_self hδ
  ext i; simp only [PiLp.add_apply, PiLp.zero_apply, tensorDivergence_apply]
  have hvv : ∀ y ∈ ball x δ, Integrable (fun v ↦ ((m * v i) * f y v t) • v) := fun y hy ↦
    integrable_euclidean3_iff.mpr fun j ↦ (ivel2 (hf_x y hy) (hfv y hy t ht)
      (hfw2_x y hy) i j).1.congr (ev fun _ ↦ by simp [smul_eq_mul]; ring)
  have hev_t : (fun s ↦ ∫ v, (m * v i) * f x v s) =ᶠ[𝓝 t] (fun s ↦ (ρ x s • u x s) i) :=
    eventually_of_mem (ball_mem_nhds t hδ) fun s hs ↦ by
      dsimp only; rw [← hu x hx s hs, momentumDensity_apply, ie3 (imul (hfv x hx s hs)) i]
      exact integral_congr_ae (ev fun _ ↦ by simp [smul_eq_mul]; ring)
  have hev_x : (fun y ↦ ∫ v, ((m * v i) * f y v t) • v) =ᶠ[𝓝 x] fun y ↦ WithLp.toLp 2 fun j ↦
      (-cauchyStress m (u y t) (fun v ↦ f y v t) + ρ y t • vecOuter (u y t) (u y t)) i j :=
    eventually_of_mem (ball_mem_nhds x hδ) fun y hy ↦ by
      ext j; have hd := congrArg (fun M ↦ M i j) (integral_momentum_flux_decomp (hρ y hy)
        (hu y hy t ht) (hf_x y hy) (hfv y hy t ht) (hfw2_x y hy))
      simp only [Matrix.of_apply] at hd; rw [ie3 (hvv y hy) j]
      change _ = (-cauchyStress _ _ _ + _) i j; rw [← hd]
      exact integral_congr_ae (ev fun _ ↦ by simp [smul_eq_mul]; ring)
  have he3m : ∀ {f : V3 → ℝ}, Integrable (fun v ↦ f v • v) →
      Integrable (fun v ↦ (m * v i) * f v) := fun h ↦
    ((integrable_euclidean3_iff.mp (imul (c := m) h)) i).congr
      (ev fun _ ↦ by simp [smul_eq_mul]; ring)
  rw [← hev_t.deriv_eq, ← div_congr hev_x, kwt (fun v ↦ m * v i) hδ
      (fun s hs ↦ he3m (hfv x hx s hs)) (fun y hy ↦ he3m (hfv y hy t ht)) hvv hft_diff hfx_diff
      (hBt.const_mul |m|) (fun v s hs ↦ by
        rw [abs_mul, mul_assoc]; exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (PiLp.norm_apply_le v i) (norm_nonneg _)) (abs_nonneg m)).trans
          (mul_le_mul_of_nonneg_left (hft_le v s hs) (abs_nonneg m)))
      (hBx.const_mul |m|) (fun v y hy ↦ by
        have h1 : ‖v‖ * (|m * v i| * ‖fderiv ℝ (fun z ↦ f z v t) y‖) ≤
            |m| * (‖v‖ ^ 2 * ‖fderiv ℝ (fun z ↦ f z v t) y‖) := by
          rw [abs_mul, show |m| * (‖v‖ ^ 2 * ‖fderiv ℝ (fun z ↦ f z v t) y‖) =
            ‖v‖ * (|m| * ‖v‖ * ‖fderiv ℝ (fun z ↦ f z v t) y‖) by ring]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (PiLp.norm_apply_le v i) (abs_nonneg m)) (norm_nonneg _)) (norm_nonneg _)
        exact h1.trans (mul_le_mul_of_nonneg_left (hfx_le v y hy) (abs_nonneg m)))]
  have hmom0 := congrArg (· i) (integral_momentum_bgkCollisionOp hm he (τ x t) (u x t)
    (hu x hx t ht) (hfv x hx t ht))
  have hbgki : Integrable (fun v ↦ (m * bgkCollisionOp (τ x t) (fun w ↦ f x w t)
      (localMaxwellian m (ρ x t) (u x t) (e x t)) v) • v) :=
    ((iSub (imul (c := m) (hfv x hx t ht))
      (imul (c := m) (ivelf0 he m (ρ x t) (u x t)))).smul (-(1 / τ x t))).congr
      (ev fun _ ↦ by ext k; dsimp only; simp [bgkCollisionOp_apply, smul_eq_mul]; ring)
  rw [ie3 hbgki i, PiLp.zero_apply] at hmom0; rw [← hmom0]
  exact integral_congr_ae (ev fun v ↦ by
    dsimp only; rw [hbgk v, PiLp.smul_apply, smul_eq_mul]; ring)

/-- Conservative total energy balance $\partial_t \mathcal{E} + \nabla_x \cdot \mathcal{F} = 0$. -/
theorem kinetic_energy_balance_of_bgk (hm : m ≠ 0) (he : 0 < e x t) (hδ : 0 < δ)
    (hbgk : ∀ v, kineticDerivScalar v (fun y s ↦ f y v s) x t =
      bgkCollisionOp (τ x t) (fun w ↦ f x w t) (localMaxwellian m (ρ x t) (u x t) (e x t)) v)
    (hρ : massDensity m (fun v ↦ f x v t) = ρ x t)
    (hu : momentumDensity m (fun v ↦ f x v t) = ρ x t • u x t)
    (hef : internalEnergyDensity m (u x t) (fun v ↦ f x v t) = ρ x t * e x t)
    (hf : Integrable (fun v ↦ f x v t)) (hfv : Integrable (fun v ↦ f x v t • v))
    (hfw2 : Integrable (fun v ↦ ‖v - u x t‖ ^ 2 * f x v t))
    (hE : ∀ y ∈ ball x δ, ∀ s ∈ ball t δ, Integrable (fun v ↦ (1 / 2 : ℝ) * m * ‖v‖ ^ 2 * f y v s))
    (hF_x : ∀ y ∈ ball x δ, Integrable (fun v ↦ ((1 / 2 : ℝ) * m * ‖v‖ ^ 2 * f y v t) • v))
    (hft_diff : ∀ v, ∀ s ∈ ball t δ, DifferentiableAt ℝ (fun r ↦ f x v r) s)
    (hfx_diff : ∀ v, ∀ y ∈ ball x δ, DifferentiableAt ℝ (fun z ↦ f z v t) y)
    (hBt : Integrable Bt)
    (hft_le : ∀ v, ∀ s ∈ ball t δ, ‖v‖ ^ 2 * ‖deriv (fun r ↦ f x v r) s‖ ≤ Bt v)
    (hBx : Integrable Bx)
    (hfx_le : ∀ v, ∀ y ∈ ball x δ, ‖v‖ ^ 3 * ‖fderiv ℝ (fun z ↦ f z v t) y‖ ≤ Bx v) :
    deriv (fun s ↦ totalEnergyDensity m (fun v ↦ f x v s)) t +
      fderivDivergence (fun y ↦ totalEnergyFlux m (fun v ↦ f y v t)) x = 0 := by
  have hnn : 0 ≤ (1 / 2 : ℝ) * |m| := by positivity
  simp only [totalEnergyDensity_apply, totalEnergyFlux_apply]
  rw [kwt (fun v ↦ (1 / 2 : ℝ) * m * ‖v‖ ^ 2) hδ (fun s hs ↦ hE x (mem_ball_self hδ) s hs)
      (fun y hy ↦ hE y hy t (mem_ball_self hδ)) hF_x hft_diff hfx_diff
      (hBt.const_mul ((1 / 2 : ℝ) * |m|)) (fun v s hs ↦ by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2),
          abs_of_nonneg (sq_nonneg ‖v‖)]; linarith [mul_le_mul_of_nonneg_left (hft_le v s hs) hnn])
      (hBx.const_mul ((1 / 2 : ℝ) * |m|)) (fun v y hy ↦ by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2),
          abs_of_nonneg (sq_nonneg ‖v‖)]; linarith [mul_le_mul_of_nonneg_left (hfx_le v y hy) hnn]),
    ← integral_energy_bgkCollisionOp hm he (τ x t) (u x t) hρ hu hef hf hfv hfw2]
  exact integral_congr_ae (ev fun v ↦ by dsimp only; rw [hbgk v])

/-- Conservative entropy balance $\partial_t(\rho\eta)+\nabla_x\cdot\int(-k_B f\log f)v\,dv=\xi$. -/
theorem kinetic_entropy_balance_of_bgk (hm : m ≠ 0) (he : 0 < e x t) (hδ : 0 < δ)
    (hbgk : ∀ v, kineticDerivScalar v (fun y s ↦ f y v s) x t =
      bgkCollisionOp (τ x t) (fun w ↦ f x w t) (localMaxwellian m (ρ x t) (u x t) (e x t)) v)
    (hf_pos : ∀ y ∈ ball x δ, ∀ s ∈ ball t δ, ∀ v, 0 < f y v s)
    (hρ : massDensity m (fun v ↦ f x v t) = ρ x t) (hf : Integrable (fun v ↦ f x v t))
    (hflog : ∀ y ∈ ball x δ, ∀ s ∈ ball t δ,
      Integrable (fun v ↦ kB * Real.log (f y v s) * f y v s))
    (hflux_x : ∀ y ∈ ball x δ, Integrable (fun v ↦ (-kB * f y v t * Real.log (f y v t)) • v))
    (hft_diff : ∀ v, ∀ s ∈ ball t δ, DifferentiableAt ℝ (fun r ↦ f x v r) s)
    (hfx_diff : ∀ v, ∀ y ∈ ball x δ, DifferentiableAt ℝ (fun z ↦ f z v t) y)
    (hBt : Integrable Bt)
    (hft_le : ∀ v, ∀ s ∈ ball t δ,
      ‖-kB * (Real.log (f x v s) + 1) * deriv (fun r ↦ f x v r) s‖ ≤ Bt v)
    (hBx : Integrable Bx)
    (hfx_le : ∀ v, ∀ y ∈ ball x δ,
      ‖v‖ * ‖(-kB * (Real.log (f y v t) + 1)) • fderiv ℝ (fun z ↦ f z v t) y‖ ≤ Bx v) :
    deriv (fun s ↦ entropyDensity kB (fun v ↦ f x v s)) t +
      fderivDivergence (fun y ↦ ∫ v, (-kB * f y v t * Real.log (f y v t)) • v) x =
      bgkEntropyProduction kB (τ x t) (fun v ↦ f x v t)
        (localMaxwellian m (ρ x t) (u x t) (e x t)) := by
  have hx : x ∈ ball x δ := mem_ball_self hδ; have ht : t ∈ ball t δ := mem_ball_self hδ
  let g := fun y v s ↦ -kB * (f y v s * Real.log (f y v s))
  have hgt : ∀ v, ∀ s ∈ ball t δ, HasDerivAt (fun r ↦ g x v r)
      (-kB * ((Real.log (f x v s) + 1) * deriv (fun r ↦ f x v r) s)) s := fun v s hs ↦
    ((Real.hasDerivAt_mul_log (hf_pos x hx s hs v).ne').comp s
      (hft_diff v s hs).hasDerivAt).const_mul (-kB)
  have hgx : ∀ v, ∀ y ∈ ball x δ, HasFDerivAt (fun z ↦ g z v t)
      ((-kB * (Real.log (f y v t) + 1)) • fderiv ℝ (fun z ↦ f z v t) y) y := fun v y hy ↦
    (((Real.hasDerivAt_mul_log (hf_pos y hy t ht v).ne').comp_hasFDerivAt y
      (hfx_diff v y hy).hasFDerivAt).const_mul (-kB)).congr_fderiv
        (by ext w; simp [smul_eq_mul]; ring)
  obtain ⟨htr_int, htr_eq⟩ := kinetic_transport_integral (g := g) hδ
    (fun s hs ↦ (hflog x hx s hs).neg.congr (ev fun _ ↦ by simp [g]; ring))
    (fun y hy ↦ (hflog y hy t ht).neg.congr (ev fun _ ↦ by simp [g]; ring))
    (fun y hy ↦ (hflux_x y hy).congr (ev fun _ ↦ by simp [g, mul_assoc]))
    (fun v s hs ↦ (hgt v s hs).differentiableAt) (fun v y hy ↦ (hgx v y hy).differentiableAt)
    hBt (fun v s hs ↦ by rw [(hgt v s hs).deriv, ← mul_assoc]; exact hft_le v s hs)
    hBx (fun v y hy ↦ by rw [(hgx v y hy).fderiv]; exact hfx_le v y hy)
  rw [show (fun s ↦ entropyDensity kB (fun v ↦ f x v s)) = fun s ↦ ∫ v, g x v s by
      ext s; rw [entropyDensity_apply, ← integral_neg]
      exact integral_congr_ae (ev fun _ ↦ by simp only [g]; ring),
    show (fun y ↦ ∫ v, (-kB * f y v t * Real.log (f y v t)) • v) = fun y ↦ ∫ v, g y v t • v by
      ext y i; simp only [g, mul_assoc], htr_eq]
  let Q := bgkCollisionOp (τ x t) (fun w ↦ f x w t) (localMaxwellian m (ρ x t) (u x t) (e x t))
  have hkd : ∀ v, kineticDerivScalar v (fun y s ↦ g y v s) x t =
      (-kB * Q v * Real.log (f x v t)) + (-(kB / m)) * (m * Q v) := fun v ↦ by
    have hgrad : spatialGradScalar (fun y ↦ g y v t) x =
        (-kB * (Real.log (f x v t) + 1)) • spatialGradScalar (fun y ↦ f y v t) x := by
      ext i; rw [spatialGradScalar_apply, (hgx v x hx).fderiv]; simp [spatialGradScalar_apply]
    have h1 := hbgk v; rw [kineticDerivScalar_apply] at h1
    rw [kineticDerivScalar_apply, (hgt v t ht).deriv, hgrad, inner_smul_right,
      show -kB * ((Real.log (f x v t) + 1) * deriv (fun r ↦ f x v r) t) +
        (-kB * (Real.log (f x v t) + 1)) * ⟪v, spatialGradScalar (fun y ↦ f y v t) x⟫_ℝ =
        -kB * (Real.log (f x v t) + 1) * Q v by
        linear_combination -kB * (Real.log (f x v t) + 1) * h1]
    field_simp; ring
  have hint_Q : Integrable (fun v ↦ (-(kB / m)) * (m * Q v)) :=
    ((((iSub hf (integrable_localMaxwellian he m (ρ x t) (u x t))).const_mul
      (-(1 / τ x t))).const_mul m).const_mul (-(kB / m))).congr
      (ev fun _ ↦ by dsimp only; simp only [Q, bgkCollisionOp_apply])
  have hint_main : Integrable (fun v ↦ -kB * Q v * Real.log (f x v t)) :=
    (iSub htr_int hint_Q).congr (ev fun v ↦ by dsimp only; simp only [hkd v, add_sub_cancel_right])
  rw [show (fun v ↦ kineticDerivScalar v (fun y s ↦ g y v s) x t) = fun v ↦
      (-kB * Q v * Real.log (f x v t)) + (-(kB / m)) * (m * Q v) by ext v; exact hkd v,
    igAdd hint_main hint_Q, integral_const_mul (-(kB / m)),
    integral_mass_bgkCollisionOp hm he (τ x t) (u x t) hρ hf, mul_zero, add_zero,
    bgkEntropyProduction_apply]

end KineticBGKTransport

/-! ### Continuum Divergence Product Rules and Convective Balance Reductions -/

/-- Scalar–vector divergence product rule for $\nabla\cdot(\varphi F)$. -/
theorem fderivDivergence_smul {φ : V3 → ℝ} {F : V3 → V3} {x : V3}
    (hφ : DifferentiableAt ℝ φ x) (hF : DifferentiableAt ℝ F x) :
    fderivDivergence (fun y ↦ φ y • F y) x =
      φ x * fderivDivergence F x + ⟪F x, spatialGradScalar φ x⟫_ℝ := by
  rw [fderivDivergence_apply, fderivDivergence_apply, Finset.mul_sum, PiLp.inner_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [PiLp.smul_apply, smul_eq_mul]
  rw [(hφ.hasFDerivAt.fun_mul (dcoord hF j).hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, spatialGradScalar_apply, RCLike.inner_apply, conj_trivial,
    smul_eq_mul]; ring

private lemma defMat_apply {u : V3 → V3} {x : V3} (hu : DifferentiableAt ℝ u x) (i j : Fin 3) :
    Matrix.deformationMatrix u x i j = fderiv ℝ (fun y ↦ u y i) x (eS j) := by
  have hpi : HasFDerivAt (fun y ↦ u y i) ((pE i).comp (fderiv ℝ u x)) x :=
    (pE i).hasFDerivAt.comp x hu.hasFDerivAt
  have hmul := congrArg (· i) (Matrix.deformationMatrix_mulVec u x (eS j))
  change (Matrix.deformationMatrix u x *ᵥ (eS j).ofLp) i = ((pE i).comp (fderiv ℝ u x)) (eS j)
    at hmul
  rw [← hpi.fderiv] at hmul; simpa [Matrix.mulVec, dotProduct, PiLp.single_apply] using hmul

/-- Dyadic tensor divergence product rule for $\nabla\cdot(\varphi a\otimes b)$. -/
theorem tensorDivergence_smul_vecOuter {φ : V3 → ℝ} {a b : V3 → V3} {x : V3}
    (hφ : DifferentiableAt ℝ φ x) (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    tensorDivergence (fun y ↦ φ y • vecOuter (a y) (b y)) x =
      fderivDivergence (fun y ↦ φ y • b y) x • a x +
        φ x • (Matrix.deformationMatrix a x).toEuclideanLin (b x) := by
  ext i; rw [tensorDivergence_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
    smul_eq_mul, show (fun y ↦ WithLp.toLp 2 fun j ↦ (φ y • vecOuter (a y) (b y)) i j) =
      fun y ↦ a y i • (φ y • b y) by ext y j; simp [vecOuter_apply, smul_eq_mul]; ring,
    fderivDivergence_smul (dcoord ha i) (hφ.fun_smul hb), inner_smul_left, RCLike.conj_to_real,
    PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [show (∑ j : Fin 3, spatialGradScalar (fun y ↦ a y i) x j * b x j) =
      ((Matrix.deformationMatrix a x).toEuclideanLin (b x)) i by
      change _ = (Matrix.deformationMatrix a x *ᵥ (b x).ofLp) i; rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [spatialGradScalar_apply, defMat_apply ha i j]]
  ring

/-- Divergence product rule for a symmetric tensor $\mathbb{T}$ acting on $u$. -/
theorem fderivDivergence_symm_mulVec {T : V3 → Matrix (Fin 3) (Fin 3) ℝ} {u : V3 → V3} {x : V3}
    (hTsymm : ∀ y, (T y).IsSymm)
    (hT : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ T y i j) x) (hu : DifferentiableAt ℝ u x) :
    fderivDivergence (fun y ↦ (T y).toEuclideanLin (u y)) x =
      ⟪tensorDivergence T x, u x⟫_ℝ + ⟪T x, Matrix.deformationMatrix u x⟫_ℝ := by
  have hui := dcoord hu; rw [fderivDivergence_apply]
  have hterm : ∀ j : Fin 3, fderiv ℝ (fun y ↦ ((T y).toEuclideanLin (u y)) j) x (eS j) =
      ∑ i : Fin 3, (fderiv ℝ (fun y ↦ T y i j) x (eS j) * u x i +
        T x i j * Matrix.deformationMatrix u x i j) := fun j ↦ by
    have hfun : (fun y ↦ ((T y).toEuclideanLin (u y)) j) =
        fun y ↦ ∑ i : Fin 3, T y i j * u y i := by
      ext y; change (T y *ᵥ (u y).ofLp) j = _; rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [(hTsymm y).apply j i]
    rw [hfun, (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      ((hT i j).fun_mul (hui i)).hasFDerivAt).fderiv, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [((hT i j).hasFDerivAt.fun_mul (hui i).hasFDerivAt).fderiv, add_apply, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul, defMat_apply hu i j]; ring
  simp_rw [hterm]; rw [Finset.sum_comm]; simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [PiLp.inner_apply, Matrix.frobenius_real_inner_eq_sum_mul]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [tensorDivergence_apply, fderivDivergence_apply]; simp [mul_comm]

section ContinuumBalance
variable {ρ e η ξ : V3 → ℝ → ℝ} {u Q Φ : V3 → ℝ → V3}
  {T : V3 → ℝ → Matrix (Fin 3) (Fin 3) ℝ} {x : V3} {t : ℝ}

private lemma scalar_conv {φ : V3 → ℝ → ℝ}
    (hρ_t : DifferentiableAt ℝ (ρ x) t) (hφ_t : DifferentiableAt ℝ (φ x) t)
    (hρ_x : DifferentiableAt ℝ (fun y ↦ ρ y t) x) (hφ_x : DifferentiableAt ℝ (fun y ↦ φ y t) x)
    (hu_x : DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hmass : deriv (ρ x) t + fderivDivergence (fun y ↦ ρ y t • u y t) x = 0) :
    deriv (fun s ↦ ρ x s * φ x s) t + fderivDivergence (fun y ↦ (ρ y t * φ y t) • u y t) x =
      ρ x t * materialDerivScalar u φ x t := by
  rw [(hρ_t.hasDerivAt.fun_mul hφ_t.hasDerivAt).deriv,
    show (fun y ↦ (ρ y t * φ y t) • u y t) = fun y ↦ φ y t • (ρ y t • u y t) by
      ext y i; simp [smul_eq_mul]; ring,
    fderivDivergence_smul hφ_x (hρ_x.fun_smul hu_x), inner_smul_left, RCLike.conj_to_real,
    materialDerivScalar_apply]
  linear_combination φ x t * hmass

/-- Convective linear momentum balance $\rho \frac{du}{dt} - \nabla_x \cdot \mathbb{T} = 0$. -/
theorem convective_momentum_balance_of_conservative
    (hρ_t : DifferentiableAt ℝ (ρ x) t) (hu_t : ∀ i : Fin 3, DifferentiableAt ℝ (fun s ↦ u x s i) t)
    (hρ_x : DifferentiableAt ℝ (fun y ↦ ρ y t) x) (hu_x : DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hT_x : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ T y t i j) x)
    (hmass : deriv (ρ x) t + fderivDivergence (fun y ↦ ρ y t • u y t) x = 0)
    (hmom : (WithLp.toLp 2 fun i ↦ deriv (fun s ↦ (ρ x s • u x s) i) t) +
      tensorDivergence (fun y ↦ -T y t + ρ y t • vecOuter (u y t) (u y t)) x = 0) :
    ρ x t • materialDerivVec u u x t - tensorDivergence (fun y ↦ T y t) x = 0 := by
  have ht_prod : (WithLp.toLp 2 fun i ↦ deriv (fun s ↦ (ρ x s • u x s) i) t) =
      deriv (ρ x) t • u x t + ρ x t • WithLp.toLp 2 fun i ↦ deriv (fun s ↦ u x s i) t := by
    ext i; simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    exact (hρ_t.hasDerivAt.fun_mul (hu_t i).hasDerivAt).deriv
  have hdiv_T : tensorDivergence (fun y ↦ -T y t + ρ y t • vecOuter (u y t) (u y t)) x =
      -tensorDivergence (fun y ↦ T y t) x +
        tensorDivergence (fun y ↦ ρ y t • vecOuter (u y t) (u y t)) x := by
    ext i; simp only [tensorDivergence_apply, PiLp.add_apply, PiLp.neg_apply]
    have hTrow : DifferentiableAt ℝ (fun y ↦ WithLp.toLp 2 fun j ↦ T y t i j) x := by
      rw [show (fun y ↦ WithLp.toLp 2 fun j ↦ T y t i j) =
          fun y ↦ ∑ j : Fin 3, T y t i j • eS j by
        ext y k; fin_cases k <;> simp [EuclideanSpace.single, Fin.sum_univ_three]]
      exact DifferentiableAt.fun_sum fun j _ ↦ (hT_x i j).smul_const _
    have hUrow : DifferentiableAt ℝ
        (fun y ↦ WithLp.toLp 2 fun j ↦ (ρ y t • vecOuter (u y t) (u y t)) i j) x := by
      rw [show (fun y ↦ WithLp.toLp 2 fun j ↦ (ρ y t • vecOuter (u y t) (u y t)) i j) =
          fun y ↦ (ρ y t * u y t i) • u y t by
        ext y j; simp [vecOuter_apply, smul_eq_mul, mul_assoc]]
      exact (hρ_x.fun_mul (dcoord hu_x i)).fun_smul hu_x
    rw [show (fun y ↦ WithLp.toLp 2 fun j ↦ (-T y t + ρ y t • vecOuter (u y t) (u y t)) i j) =
        fun y ↦ (WithLp.toLp 2 fun j ↦ (ρ y t • vecOuter (u y t) (u y t)) i j) -
          WithLp.toLp 2 fun j ↦ T y t i j by ext y j; simp [sub_eq_add_neg, add_comm],
      dsub hUrow hTrow]; ring
  rw [ht_prod, hdiv_T, tensorDivergence_smul_vecOuter hρ_x hu_x hu_x] at hmom
  ext i; have hmomi := congrArg (· i) hmom
  simp only [materialDerivVec_def, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply,
    PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hmomi ⊢
  linear_combination hmomi - u x t i * hmass

/-- Convective entropy balance $\rho d\eta/dt + \nabla_x \cdot \vec{\Phi} = \xi$. -/
theorem convective_entropy_balance_of_conservative
    (hρ_t : DifferentiableAt ℝ (ρ x) t) (hη_t : DifferentiableAt ℝ (η x) t)
    (hρ_x : DifferentiableAt ℝ (fun y ↦ ρ y t) x) (hη_x : DifferentiableAt ℝ (fun y ↦ η y t) x)
    (hu_x : DifferentiableAt ℝ (fun y ↦ u y t) x) (hΦ_x : DifferentiableAt ℝ (fun y ↦ Φ y t) x)
    (hmass : deriv (ρ x) t + fderivDivergence (fun y ↦ ρ y t • u y t) x = 0)
    (hent : deriv (fun s ↦ ρ x s * η x s) t +
      fderivDivergence (fun y ↦ (ρ y t * η y t) • u y t + Φ y t) x = ξ x t) :
    ρ x t * materialDerivScalar u η x t + fderivDivergence (fun y ↦ Φ y t) x = ξ x t := by
  rw [dadd ((hρ_x.fun_mul hη_x).fun_smul hu_x) hΦ_x] at hent
  linarith [scalar_conv hρ_t hη_t hρ_x hη_x hu_x hmass]

/-- Internal energy evolution $\rho de/dt - \mathbb{T}:\nabla_x u + \nabla_x\cdot\vec{Q} = 0$. -/
theorem internal_energy_balance_of_conservative (hTsymm : ∀ y, (T y t).IsSymm)
    (hρ_t : DifferentiableAt ℝ (ρ x) t) (he_t : DifferentiableAt ℝ (e x) t)
    (hu_t : ∀ i : Fin 3, DifferentiableAt ℝ (fun s ↦ u x s i) t)
    (hρ_x : DifferentiableAt ℝ (fun y ↦ ρ y t) x) (he_x : DifferentiableAt ℝ (fun y ↦ e y t) x)
    (hu_x : DifferentiableAt ℝ (fun y ↦ u y t) x) (hQ_x : DifferentiableAt ℝ (fun y ↦ Q y t) x)
    (hT_x : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ T y t i j) x)
    (hmass : deriv (ρ x) t + fderivDivergence (fun y ↦ ρ y t • u y t) x = 0)
    (hmom : ρ x t • materialDerivVec u u x t - tensorDivergence (fun y ↦ T y t) x = 0)
    (henergy : deriv (fun s ↦ (1 / 2 : ℝ) * ρ x s * ‖u x s‖ ^ 2 + ρ x s * e x s) t +
      fderivDivergence (fun y ↦ ((1 / 2 : ℝ) * ρ y t * ‖u y t‖ ^ 2) • u y t +
        (ρ y t * e y t) • u y t - (T y t).toEuclideanLin (u y t) + Q y t) x = 0) :
    ρ x t * materialDerivScalar u e x t -
      ⟪T x t, Matrix.deformationMatrix (fun y ↦ u y t) x⟫_ℝ +
      fderivDivergence (fun y ↦ Q y t) x = 0 := by
  let k : V3 → ℝ → ℝ := fun y s ↦ (1 / 2 : ℝ) * ‖u y s‖ ^ 2; have hui_x := dcoord hu_x
  have hu_tVec : HasDerivAt (u x) (WithLp.toLp 2 fun i ↦ deriv (fun s ↦ u x s i) t) t := by
    have hsum : u x = fun s ↦ ∑ i : Fin 3, u x s i • eS i := by
      ext s j; fin_cases j <;> simp [EuclideanSpace.single, Fin.sum_univ_three]
    rw [hsum]
    refine (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      (hu_t i).hasDerivAt.smul_const (eS i)).congr_deriv ?_
    ext j; fin_cases j <;> simp [EuclideanSpace.single, Fin.sum_univ_three]
  have hk_t : HasDerivAt (k x)
      ⟪u x t, WithLp.toLp 2 fun i ↦ deriv (fun s ↦ u x s i) t⟫_ℝ t := by
    simpa [k] using (hu_tVec.norm_sq).const_mul (1 / 2 : ℝ)
  have hk_x : HasFDerivAt (fun y ↦ k y t)
      ((innerSL ℝ (u x t)).comp (fderiv ℝ (fun y ↦ u y t) x)) x := by
    simpa [k] using ((hu_x.hasFDerivAt.norm_sq).const_mul (1 / 2 : ℝ)).congr_fderiv
      (by ext w; simp [smul_eq_mul])
  have hk_mat : materialDerivScalar u k x t = ⟪materialDerivVec u u x t, u x t⟫_ℝ := by
    rw [materialDerivScalar_apply, hk_t.deriv, materialDerivVec_def, inner_add_left,
      real_inner_comm (u x t)]
    congr 1; rw [PiLp.inner_apply]
    simp_rw [spatialGradScalar_apply, hk_x.fderiv, ContinuousLinearMap.coe_comp,
      Function.comp_apply, innerSL_apply_apply, RCLike.inner_apply, conj_trivial]
    rw [show (∑ j : Fin 3, ⟪u x t, fderiv ℝ (fun y ↦ u y t) x (eS j)⟫_ℝ * u x t j) =
        ⟪u x t, fderiv ℝ (fun y ↦ u y t) x (∑ j : Fin 3, u x t j • eS j)⟫_ℝ by
      simp [map_sum, map_smul, inner_sum, inner_smul_right, mul_comm]]
    rw [show (∑ j : Fin 3, u x t j • eS j) = u x t by
      ext l; fin_cases l <;> simp [EuclideanSpace.single, Fin.sum_univ_three],
      ← Matrix.deformationMatrix_mulVec, real_inner_comm]
  have hTu : DifferentiableAt ℝ (fun y ↦ (T y t).toEuclideanLin (u y t)) x := by
    rw [show (fun y ↦ (T y t).toEuclideanLin (u y t)) = fun y ↦
        ∑ i : Fin 3, (∑ j : Fin 3, T y t i j * u y t j) • eS i by
      ext y l; change (T y t *ᵥ (u y t).ofLp) l = _
      fin_cases l <;> simp [Matrix.mulVec, dotProduct, EuclideanSpace.single, Fin.sum_univ_three]]
    exact DifferentiableAt.fun_sum fun i _ ↦
      (DifferentiableAt.fun_sum fun j _ ↦ (hT_x i j).fun_mul (hui_x j)).smul_const _
  have hF1 := (hρ_x.fun_mul hk_x.differentiableAt).fun_smul hu_x
  have hF2 := (hρ_x.fun_mul he_x).fun_smul hu_x
  rw [show deriv (fun s ↦ (1 / 2 : ℝ) * ρ x s * ‖u x s‖ ^ 2 + ρ x s * e x s) t =
        deriv (fun s ↦ ρ x s * k x s) t + deriv (fun s ↦ ρ x s * e x s) t by
      rw [show (fun s ↦ (1 / 2 : ℝ) * ρ x s * ‖u x s‖ ^ 2 + ρ x s * e x s) =
        fun s ↦ ρ x s * k x s + ρ x s * e x s by ext s; dsimp [k]; ring]
      exact (((hρ_t.mul hk_t.differentiableAt).hasDerivAt).add (hρ_t.mul he_t).hasDerivAt).deriv,
    show (fun y ↦ ((1 / 2 : ℝ) * ρ y t * ‖u y t‖ ^ 2) • u y t + (ρ y t * e y t) • u y t -
        (T y t).toEuclideanLin (u y t) + Q y t) = fun y ↦ (((fun z ↦ (ρ z t * k z t) • u z t) y +
        (fun z ↦ (ρ z t * e z t) • u z t) y) - (fun z ↦ (T z t).toEuclideanLin (u z t)) y) +
        Q y t by ext y i; simp only [k, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul]; ring,
    dadd ((hF1.fun_add hF2).fun_sub hTu) hQ_x, dsub (hF1.fun_add hF2) hTu, dadd hF1 hF2,
    fderivDivergence_symm_mulVec hTsymm hT_x hu_x] at henergy
  have hmom_u : ⟪ρ x t • materialDerivVec u u x t - tensorDivergence (fun y ↦ T y t) x, u x t⟫_ℝ =
      0 := by rw [hmom, inner_zero_left]
  rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, ← hk_mat] at hmom_u
  linarith [scalar_conv hρ_t hk_t.differentiableAt hρ_x hk_x.differentiableAt hu_x hmass,
    scalar_conv hρ_t he_t hρ_x he_x hu_x hmass]

end ContinuumBalance

/-! ### BGK H-Theorem and Bounded-Domain Second-Law Formulations -/

section HTheorem
variable {kB τ m ρ e : ℝ} {u : V3} {f : V3 → ℝ}

private lemma int_sub_log_f0 (hm : 0 < m) (hρ : 0 < ρ) (he : 0 < e) (hf : Integrable f)
    (hfw2 : Integrable (fun v ↦ ‖v - u‖ ^ 2 * f v)) : Integrable (fun v ↦
      (localMaxwellian m ρ u e v - f v) * Real.log (localMaxwellian m ρ u e v)) := by
  set γ := Real.log (ρ / m) - (3 / 2 : ℝ) * Real.log ((4 / 3 : ℝ) * Real.pi * e)
  exact (iSub ((iSub (integrable_localMaxwellian he m ρ u) hf).const_mul γ)
    ((iSub (integrable_norm_peculiar_sq_localMaxwellian he m ρ u) hfw2).const_mul
      (((4 / 3 : ℝ) * e)⁻¹))).congr (ev fun v ↦ by
    dsimp only; rw [log_localMaxwellian hm hρ he u v]; dsimp [γ]; ring)

/-- Orthogonality $\int_{\mathbb{R}^3} (f^{(0)}(v) - f(v)) \log f^{(0)}(v)\,dv = 0$. -/
theorem integral_sub_mul_log_localMaxwellian_eq_zero (hm : 0 < m) (hρ : 0 < ρ) (he : 0 < e)
    (hmass : massDensity m f = ρ) (henergy : internalEnergyDensity m u f = ρ * e)
    (hf : Integrable f) (hfw2 : Integrable (fun v ↦ ‖v - u‖ ^ 2 * f v)) :
    (∫ v, (localMaxwellian m ρ u e v - f v) * Real.log (localMaxwellian m ρ u e v)) = 0 := by
  set γ := Real.log (ρ / m) - (3 / 2 : ℝ) * Real.log ((4 / 3 : ℝ) * Real.pi * e)
  have hf0 := integrable_localMaxwellian he m ρ u
  have hf0w2 := integrable_norm_peculiar_sq_localMaxwellian he m ρ u
  have hf_int : (∫ v, f v) = ρ / m := by
    rw [massDensity_apply, integral_const_mul] at hmass; exact eq_div_of_mul_eq hm.ne' (by linarith)
  have hfw2_int : (∫ v, ‖v - u‖ ^ 2 * f v) = 2 * ρ * e / m := by
    rw [internalEnergyDensity_apply, show (fun v ↦ (m / 2) * ‖v - u‖ ^ 2 * f v) =
      fun v ↦ (m / 2) * (‖v - u‖ ^ 2 * f v) by ext v; ring, integral_const_mul] at henergy
    exact eq_div_of_mul_eq hm.ne' (by linarith)
  rw [show (fun v ↦ (localMaxwellian m ρ u e v - f v) * Real.log (localMaxwellian m ρ u e v)) =
      fun v ↦ γ * (localMaxwellian m ρ u e v - f v) -
        ((4 / 3 : ℝ) * e)⁻¹ * (‖v - u‖ ^ 2 * localMaxwellian m ρ u e v - ‖v - u‖ ^ 2 * f v) by
      ext v; rw [log_localMaxwellian hm hρ he u v]; dsimp [γ]; ring,
    igSub ((iSub hf0 hf).const_mul γ) ((iSub hf0w2 hfw2).const_mul ((4 / 3 : ℝ) * e)⁻¹),
    integral_const_mul, integral_const_mul, igSub hf0 hf, igSub hf0w2 hfw2,
    integral_localMaxwellian he, hf_int, integral_norm_peculiar_sq_localMaxwellian he, hfw2_int]
  ring

/-- Symmetrized BGK entropy production $\xi = \tau^{-1}\int k_B(f-f^{(0)})\log(f/f^{(0)})\,dv$. -/
theorem bgkEntropyProduction_eq_relative_integral (hm : 0 < m) (hρ : 0 < ρ) (he : 0 < e)
    (kB τ : ℝ) (hmass : massDensity m f = ρ) (henergy : internalEnergyDensity m u f = ρ * e)
    (hf : Integrable f) (hfw2 : Integrable (fun v ↦ ‖v - u‖ ^ 2 * f v))
    (hflog : Integrable (fun v ↦ (f v - localMaxwellian m ρ u e v) * Real.log (f v))) :
    bgkEntropyProduction kB τ f (localMaxwellian m ρ u e) =
      (1 / τ) * ∫ v, kB * (f v - localMaxwellian m ρ u e v) *
        (Real.log (f v) - Real.log (localMaxwellian m ρ u e v)) := by
  rw [show (fun v ↦ kB * (f v - localMaxwellian m ρ u e v) *
        (Real.log (f v) - Real.log (localMaxwellian m ρ u e v))) =
      fun v ↦ kB * ((f v - localMaxwellian m ρ u e v) * Real.log (f v)) +
        kB * ((localMaxwellian m ρ u e v - f v) * Real.log (localMaxwellian m ρ u e v)) by
      ext v; ring,
    igAdd (hflog.const_mul kB) ((int_sub_log_f0 hm hρ he hf hfw2).const_mul kB),
    integral_const_mul, integral_const_mul,
    integral_sub_mul_log_localMaxwellian_eq_zero hm hρ he hmass henergy hf hfw2, mul_zero, add_zero,
    bgkEntropyProduction_eq_inv_tau_integral, ← integral_const_mul kB]
  congr 1; exact integral_congr_ae (ev fun _ ↦ by ring)

private lemma mul_sub_log_nn_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (a - b) * (Real.log a - Real.log b) ∧
      ((a - b) * (Real.log a - Real.log b) = 0 ↔ a = b) := by
  rcases lt_trichotomy a b with h | rfl | h
  · have hp := mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (Real.log_lt_log ha h))
    exact ⟨hp.le, iff_of_false hp.ne' h.ne⟩
  · simp
  · have hp := mul_pos (sub_pos.mpr h) (sub_pos.mpr (Real.log_lt_log hb h))
    exact ⟨hp.le, iff_of_false hp.ne' h.ne'⟩

/-- BGK H-theorem: `0 ≤ bgkEntropyProduction kB τ f (localMaxwellian m ρ u e)`. -/
theorem bgkEntropyProduction_nonneg (hkB : 0 < kB) (hτ : 0 < τ) (hm : 0 < m) (hρ : 0 < ρ)
    (he : 0 < e) (hf_pos : ∀ v, 0 < f v) (hmass : massDensity m f = ρ)
    (henergy : internalEnergyDensity m u f = ρ * e) (hf : Integrable f)
    (hfw2 : Integrable (fun v ↦ ‖v - u‖ ^ 2 * f v))
    (hflog : Integrable (fun v ↦ (f v - localMaxwellian m ρ u e v) * Real.log (f v))) :
    0 ≤ bgkEntropyProduction kB τ f (localMaxwellian m ρ u e) := by
  rw [bgkEntropyProduction_eq_relative_integral hm hρ he kB τ hmass henergy hf hfw2 hflog]
  refine mul_nonneg (by positivity) (integral_nonneg fun v ↦ ?_); rw [mul_assoc]
  exact mul_nonneg hkB.le (mul_sub_log_nn_iff (hf_pos v) (localMaxwellian_pos hm hρ he u v)).1

/-- BGK equilibrium characterization: entropy production vanishes iff `f =ᵐ[volume] f⁽⁰⁾`. -/
theorem bgkEntropyProduction_eq_zero_iff (hkB : 0 < kB) (hτ : 0 < τ) (hm : 0 < m) (hρ : 0 < ρ)
    (he : 0 < e) (hf_pos : ∀ v, 0 < f v) (hmass : massDensity m f = ρ)
    (henergy : internalEnergyDensity m u f = ρ * e) (hf : Integrable f)
    (hfw2 : Integrable (fun v ↦ ‖v - u‖ ^ 2 * f v))
    (hflog : Integrable (fun v ↦ (f v - localMaxwellian m ρ u e v) * Real.log (f v))) :
    bgkEntropyProduction kB τ f (localMaxwellian m ρ u e) = 0 ↔
      f =ᵐ[volume] localMaxwellian m ρ u e := by
  have hint : Integrable (fun v ↦ kB * (f v - localMaxwellian m ρ u e v) *
      (Real.log (f v) - Real.log (localMaxwellian m ρ u e v))) :=
    (iAdd (hflog.const_mul kB) ((int_sub_log_f0 hm hρ he hf hfw2).const_mul kB)).congr
      (ev fun _ ↦ by dsimp only; ring)
  have hnn : 0 ≤ᵐ[volume] fun v ↦ kB * (f v - localMaxwellian m ρ u e v) *
      (Real.log (f v) - Real.log (localMaxwellian m ρ u e v)) := ev fun v ↦ by
    simp only [Pi.zero_apply]; rw [mul_assoc]
    exact mul_nonneg hkB.le (mul_sub_log_nn_iff (hf_pos v) (localMaxwellian_pos hm hρ he u v)).1
  rw [bgkEntropyProduction_eq_relative_integral hm hρ he kB τ hmass henergy hf hfw2 hflog,
    mul_eq_zero, or_iff_right (one_div_ne_zero hτ.ne'), integral_eq_zero_iff_of_nonneg_ae hnn hint]
  refine ⟨fun h ↦ h.mono fun v hv ↦ ?_, fun h ↦ h.mono fun _ hv ↦ by simp [hv]⟩
  dsimp only [Pi.zero_apply] at hv; rw [mul_assoc, mul_eq_zero] at hv
  exact (mul_sub_log_nn_iff (hf_pos v) (localMaxwellian_pos hm hρ he u v)).2.mp
    (hv.resolve_left hkB.ne')

/-- Pointwise BGK equilibrium characterization for continuous strictly positive $f$. -/
theorem bgkEntropyProduction_eq_zero_iff_of_continuous (hkB : 0 < kB) (hτ : 0 < τ) (hm : 0 < m)
    (hρ : 0 < ρ) (he : 0 < e) (hcont : Continuous f) (hf_pos : ∀ v, 0 < f v)
    (hmass : massDensity m f = ρ) (henergy : internalEnergyDensity m u f = ρ * e)
    (hf : Integrable f) (hfw2 : Integrable (fun v ↦ ‖v - u‖ ^ 2 * f v))
    (hflog : Integrable (fun v ↦ (f v - localMaxwellian m ρ u e v) * Real.log (f v))) :
    bgkEntropyProduction kB τ f (localMaxwellian m ρ u e) = 0 ↔ f = localMaxwellian m ρ u e := by
  have hf0_cont : Continuous (localMaxwellian m ρ u e) := by
    rw [funext (localMaxwellian_def m ρ u e)]
    exact continuous_const.mul (Real.continuous_exp.comp
      (((continuous_id.sub continuous_const).norm.pow 2).neg.div_const _))
  exact (bgkEntropyProduction_eq_zero_iff hkB hτ hm hρ he hf_pos hmass henergy hf hfw2
    hflog).trans (Continuous.ae_eq_iff_eq volume hcont hf0_cont)

end HTheorem

/-- Total entropy $H(t) = \int_\Omega \rho(x, t) \eta(x, t)\,dx$ on $\Omega$. -/
noncomputable def integratedEntropy (Ω : Set V3) (ρ η : V3 → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in Ω, ρ x t * η x t
theorem integratedEntropy_def (Ω : Set V3) (ρ η : V3 → ℝ → ℝ) (t : ℝ) :
    integratedEntropy Ω ρ η t = ∫ x in Ω, ρ x t * η x t := by rfl
@[simp, grind =]
theorem integratedEntropy_apply (Ω : Set V3) (ρ η : V3 → ℝ → ℝ) (t : ℝ) :
    integratedEntropy Ω ρ η t = ∫ x in Ω, ρ x t * η x t := by rfl

section SecondLawDomains
variable {Ω : Set V3} {D : GaussGreenBundle 3} {ρ η ξ : V3 → ℝ → ℝ}
  {u Φ : V3 → ℝ → V3} {B : V3 → ℝ} {t δ : ℝ}

/-- Heat-bath inequality (`-D.outwardNormal` is inward normal into $\Omega$). -/
theorem deriv_integratedEntropy_ge_boundary_flux (hΩ_meas : MeasurableSet Ω)
    (hΩ : IsGaussGreenBoundaryDomain Ω D) (hδ : 0 < δ) (hρ_c1 : ContDiff ℝ 1 (fun y ↦ ρ y t))
    (hη_c1 : ContDiff ℝ 1 (fun y ↦ η y t)) (hu_c1 : ContDiff ℝ 1 (fun y ↦ u y t))
    (hΦ_c1 : ContDiff ℝ 1 (fun y ↦ Φ y t))
    (hρη_int : ∀ s ∈ ball t δ, IntegrableOn (fun x ↦ ρ x s * η x s) Ω volume)
    (hρ_t : ∀ x ∈ Ω, ∀ s ∈ ball t δ, DifferentiableAt ℝ (ρ x) s)
    (hη_t : ∀ x ∈ Ω, ∀ s ∈ ball t δ, DifferentiableAt ℝ (η x) s) (hB : IntegrableOn B Ω volume)
    (hρη_le : ∀ x ∈ Ω, ∀ s ∈ ball t δ, ‖deriv (fun r ↦ ρ x r * η x r) s‖ ≤ B x)
    (hmass : ∀ x ∈ Ω, deriv (ρ x) t + fderivDivergence (fun y ↦ ρ y t • u y t) x = 0)
    (hent : ∀ x ∈ Ω,
      ρ x t * materialDerivScalar u η x t + fderivDivergence (fun y ↦ Φ y t) x = ξ x t)
    (hξ_nonneg : ∀ x ∈ Ω, 0 ≤ ξ x t)
    (hu_wall : ∀ x ∈ frontier Ω, ⟪u x t, D.outwardNormal x⟫_ℝ = 0) :
    (∫ x in frontier Ω, ⟪Φ x t, -D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure) ≤
      deriv (integratedEntropy Ω ρ η) t := by
  obtain ⟨ht_int, ht_has⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds t hδ)
    (eventually_of_mem (ball_mem_nhds t hδ) fun s hs ↦ (hρη_int s hs).aestronglyMeasurable)
    (hρη_int t (mem_ball_self hδ))
    (aesm_deriv (μ := volume.restrict Ω) hδ (fun s hs ↦ (hρη_int s hs).aestronglyMeasurable)
      ((ae_restrict_mem hΩ_meas).mono fun x hx ↦
        (hρ_t x hx t (mem_ball_self hδ)).mul (hη_t x hx t (mem_ball_self hδ))))
    ((ae_restrict_mem hΩ_meas).mono hρη_le) hB
    ((ae_restrict_mem hΩ_meas).mono fun x hx s hs ↦
      ((hρ_t x hx s hs).mul (hη_t x hx s hs)).hasDerivAt)
  let J := fun y ↦ (ρ y t * η y t) • u y t + Φ y t
  obtain ⟨hdiv_int, _, hgg⟩ := (isGaussGreenBoundaryDomain_iff.mp hΩ).2.2.2.2.2.2.2 J
    (((hρ_c1.mul hη_c1).smul hu_c1).add hΦ_c1)
  have hpt : ∀ x ∈ Ω, deriv (fun r ↦ ρ x r * η x r) t + fderivDivergence J x = ξ x t :=
    fun x hx ↦ by
      have hρx := hρ_c1.differentiable one_ne_zero x
      have hηx := hη_c1.differentiable one_ne_zero x; have hux := hu_c1.differentiable one_ne_zero x
      rw [show fderivDivergence J x = fderivDivergence (fun y ↦ (ρ y t * η y t) • u y t) x +
            fderivDivergence (fun y ↦ Φ y t) x from dadd ((hρx.fun_mul hηx).fun_smul hux)
          (hΦ_c1.differentiable one_ne_zero x), ← hent x hx]
      linarith [scalar_conv (hρ_t x hx t (mem_ball_self hδ)) (hη_t x hx t (mem_ball_self hδ))
        hρx hηx hux (hmass x hx)]
  have hξ_ge : 0 ≤ (∫ x in Ω, deriv (fun r ↦ ρ x r * η x r) t) +
      ∫ x in Ω, fderivDivergence J x := by
    rw [← integral_add ht_int hdiv_int, setIntegral_congr_fun hΩ_meas hpt]
    exact setIntegral_nonneg hΩ_meas hξ_nonneg
  have hbd : (∫ x in frontier Ω, ⟪Φ x t, -D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure) =
      -∫ x in frontier Ω, ⟪J x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure := by
    rw [← integral_neg]; refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx ↦ ?_
    simp only [J, inner_neg_right, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      hu_wall x hx, mul_zero, zero_add]
  rw [show integratedEntropy Ω ρ η = fun s ↦ ∫ x in Ω, ρ x s * η x s from
    funext (integratedEntropy_def Ω ρ η), ht_has.deriv]; linarith

/-- Clausius' inequality $\frac{d}{dt} H(t) \ge 0$ for an isolated Gauss–Green domain. -/
theorem deriv_integratedEntropy_nonneg_of_isolated (hΩ_meas : MeasurableSet Ω)
    (hΩ : IsGaussGreenBoundaryDomain Ω D) (hδ : 0 < δ) (hρ_c1 : ContDiff ℝ 1 (fun y ↦ ρ y t))
    (hη_c1 : ContDiff ℝ 1 (fun y ↦ η y t)) (hu_c1 : ContDiff ℝ 1 (fun y ↦ u y t))
    (hΦ_c1 : ContDiff ℝ 1 (fun y ↦ Φ y t))
    (hρη_int : ∀ s ∈ ball t δ, IntegrableOn (fun x ↦ ρ x s * η x s) Ω volume)
    (hρ_t : ∀ x ∈ Ω, ∀ s ∈ ball t δ, DifferentiableAt ℝ (ρ x) s)
    (hη_t : ∀ x ∈ Ω, ∀ s ∈ ball t δ, DifferentiableAt ℝ (η x) s) (hB : IntegrableOn B Ω volume)
    (hρη_le : ∀ x ∈ Ω, ∀ s ∈ ball t δ, ‖deriv (fun r ↦ ρ x r * η x r) s‖ ≤ B x)
    (hmass : ∀ x ∈ Ω, deriv (ρ x) t + fderivDivergence (fun y ↦ ρ y t • u y t) x = 0)
    (hent : ∀ x ∈ Ω,
      ρ x t * materialDerivScalar u η x t + fderivDivergence (fun y ↦ Φ y t) x = ξ x t)
    (hξ_nonneg : ∀ x ∈ Ω, 0 ≤ ξ x t)
    (hu_wall : ∀ x ∈ frontier Ω, ⟪u x t, D.outwardNormal x⟫_ℝ = 0)
    (hΦ_iso : ∀ x ∈ frontier Ω, ⟪Φ x t, D.outwardNormal x⟫_ℝ = 0) :
    0 ≤ deriv (integratedEntropy Ω ρ η) t := by
  have h := deriv_integratedEntropy_ge_boundary_flux hΩ_meas hΩ hδ hρ_c1 hη_c1 hu_c1 hΦ_c1 hρη_int
    hρ_t hη_t hB hρη_le hmass hent hξ_nonneg hu_wall
  rwa [setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
    rw [inner_neg_right, hΦ_iso x hx, neg_zero]] at h

end SecondLawDomains

/-- Non-vacuous ball witness satisfying balance laws, isolation, and Clausius' inequality. -/
theorem exists_swirling_ball3_clausius_witness (x₀ : V3) {R ρ₀ α : ℝ} (hR : 0 < R)
    (hρ₀ : 0 < ρ₀) (hα : 0 < α) (t : ℝ) :
    ∃ (ρ η ξ : V3 → ℝ → ℝ) (u Φ : V3 → ℝ → V3),
      (∃ y ∈ ball x₀ R, u y t ≠ 0) ∧ (∀ x ∈ ball x₀ R, 0 < ρ x t ∧ 0 < ξ x t) ∧
      (∀ x ∈ ball x₀ R, deriv (ρ x) t + fderivDivergence (fun y ↦ ρ y t • u y t) x = 0) ∧
      (∀ x ∈ ball x₀ R,
        ρ x t * materialDerivScalar u η x t + fderivDivergence (fun y ↦ Φ y t) x = ξ x t) ∧
      (∀ x ∈ frontier (ball x₀ R),
        ⟪u x t, (ballGaussGreenBundle3 x₀ R).outwardNormal x⟫_ℝ = 0 ∧
          ⟪Φ x t, (ballGaussGreenBundle3 x₀ R).outwardNormal x⟫_ℝ = 0) ∧
      0 ≤ deriv (integratedEntropy (ball x₀ R) ρ η) t := by
  let L : V3 →L[ℝ] V3 := -(pE 1).smulRight (eS 0) + (pE 0).smulRight (eS 1)
  let ρ : V3 → ℝ → ℝ := fun _ _ ↦ ρ₀; let η : V3 → ℝ → ℝ := fun _ s ↦ α * s
  let ξ : V3 → ℝ → ℝ := fun _ _ ↦ ρ₀ * α
  let u : V3 → ℝ → V3 := fun y _ ↦ L (y - x₀); let Φ : V3 → ℝ → V3 := fun _ _ ↦ 0
  have hη_has : ∀ s : ℝ, HasDerivAt (fun r ↦ α * r) α s := fun s ↦
    ((hasDerivAt_id s).const_mul α).congr_deriv (mul_one α)
  have hmass : ∀ x ∈ ball x₀ R,
      deriv (ρ x) t + fderivDivergence (fun y ↦ ρ y t • u y t) x = 0 := fun x _ ↦ by
    rw [show deriv (ρ x) t = 0 by simp [ρ], zero_add, fderivDivergence_apply]
    have hj : ∀ j : Fin 3, fderiv ℝ (fun y ↦ (ρ₀ • u y t) j) x (eS j) =
        (ρ₀ • L (eS j)) j := fun j ↦ by
      have hhas : HasFDerivAt (fun y ↦ (ρ₀ • u y t) j)
          ((ρ₀ • (pE j).comp L).comp (ContinuousLinearMap.id ℝ _)) x :=
        (ρ₀ • (pE j).comp L).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀)
      rw [hhas.fderiv]; simp
    rw [Fin.sum_univ_three, hj 0, hj 1, hj 2]; simp [L, EuclideanSpace.single]
  have hent : ∀ x ∈ ball x₀ R, ρ x t * materialDerivScalar u η x t +
      fderivDivergence (fun y ↦ Φ y t) x = ξ x t := fun x _ ↦ by
    have hgrad0 : spatialGradScalar (fun y ↦ η y t) x = 0 := by ext i; simp [η]
    rw [materialDerivScalar_apply, hgrad0, inner_zero_right, add_zero,
      show fderivDivergence (fun y ↦ Φ y t) x = 0 by simp [Φ, fderivDivergence_apply], add_zero]
    simp only [ρ, η, ξ, (hη_has t).deriv]
  have hwall : ∀ x ∈ frontier (ball x₀ R),
      ⟪u x t, (ballGaussGreenBundle3 x₀ R).outwardNormal x⟫_ℝ = 0 ∧
      ⟪Φ x t, (ballGaussGreenBundle3 x₀ R).outwardNormal x⟫_ℝ = 0 := fun x _ ↦ by
    have hd : ⟪L (x - x₀), x - x₀⟫_ℝ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [L, EuclideanSpace.single]; ring
    exact ⟨by
      rw [ballGaussGreenBundle3_outwardNormal, inner_smul_right]; dsimp [u]; rw [hd, mul_zero],
      by simp [Φ]⟩
  have : Fact (volume (ball x₀ R) < ⊤) := ⟨measure_ball_lt_top⟩
  refine ⟨ρ, η, ξ, u, Φ, ⟨x₀ + (R / 2) • eS 0, ?_, ?_⟩, fun _ _ ↦ ⟨hρ₀, mul_pos hρ₀ hα⟩, hmass,
    hent, hwall, deriv_integratedEntropy_nonneg_of_isolated (Ω := ball x₀ R)
      (D := ballGaussGreenBundle3 x₀ R) (ρ := ρ) (η := η) (ξ := ξ) (u := u) (Φ := Φ)
      (B := fun _ ↦ ρ₀ * α) (t := t) (δ := 1) isOpen_ball.measurableSet
      (isGaussGreenBoundaryDomain_ball3 x₀ hR) one_pos contDiff_const contDiff_const
      (L.contDiff.comp (contDiff_id.sub contDiff_const)) contDiff_const
      (fun s _ ↦ integrable_const (ρ₀ * (α * s))) (fun _ _ _ _ ↦ differentiableAt_const ρ₀)
      (fun _ _ s _ ↦ (hη_has s).differentiableAt) (integrable_const _) (fun _ _ s _ ↦ by
        dsimp only [ρ, η]; rw [((hη_has s).const_mul ρ₀).deriv, Real.norm_eq_abs,
          abs_of_pos (mul_pos hρ₀ hα)]) hmass hent (fun _ _ ↦ (mul_pos hρ₀ hα).le)
      (fun x hx ↦ (hwall x hx).1) (fun x hx ↦ (hwall x hx).2)⟩
  · rw [mem_ball, dist_self_add_left, norm_smul, PiLp.norm_single, Real.norm_eq_abs, norm_one,
      mul_one, abs_of_pos (half_pos hR)]; exact half_lt_self hR
  · intro h0; have h1 := congrArg (· 1) h0
    simp [u, L, EuclideanSpace.single] at h1; linarith

end Papers.arxiv_2602_21384
