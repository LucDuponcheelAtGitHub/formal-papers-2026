module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhinav Chakraborty, Subha Maity, "The
   Statistical Cost of Adaptation in Multi-Source Transfer Learning", arXiv:2605.09471 (v1),
   https://arxiv.org/abs/2605.09471v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09471.RestrictedTwoSourceDefs
public import Papers.arxiv_2605_09471.ModelSelection
public import Papers.arxiv_2605_09471.OracleRate
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.Statistics.HighDimensional.MinimaxRisk
import Mathlib.Basic.Real.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Intrinsic Cost of Adaptation for Fixed Number of Source Domains

Formalizes the fixed-$m$ adaptation theory of Section 3 (`adapt-temp.tex`, lines 5--247) and
Appendix A (`supp-sec-3.tex`, lines 4--311) under standard Lean axioms:

1. **Scalar two-point lower bound**: `scalarTwoPointLaw`,
   `scalarTwoPoint_klDiv_eq`, and `scalar_twoPoint_lower_bound`.
2. **Two-source single-pair and symmetric-closure bounds**: `symmClosureTwoSource`,
   `intrinsicCost_pair_swap_ratio_ge`, and `intrinsicCost_symmClosure_ge`.
3. **Fixed-$m$ two-sided adaptation cost**:
   `one_div_eighty_le_intrinsicCost`, `intrinsicCost_fixed_m_lower`,
   `intrinsicCost_fixed_m_lower_of_qual`, `intrinsicCost_fixed_m_upper`, and
   `intrinsicCost_fixed_m_two_sided`.
4. **Large-$\tau$ necessity counterexample and Gaussian non-vacuity witness**:
   `allPooled_estimator_adaptationCost_le`, `allPooled_adaptationCost_unitCube_le`,
   `fixedM_large_tau_counterexample`, `fixedM_refutes_unconditional_lower_bound`, and
   `fixedM_adaptation_gaussian_witness`.

## Source correspondence

- `JMLR-sections/adapt-temp.tex` (`arXiv:2605.09471v1`):
  - Theorem 6 (lines 14--24): `intrinsicCost_fixed_m_lower`,
    `intrinsicCost_fixed_m_lower_of_qual`, `intrinsicCost_fixed_m_upper`,
    `intrinsicCost_fixed_m_two_sided`.
  - Eq. (3.1) and Eq. (3.2) (lines
    169--214): `intrinsicCost_pair_swap_ratio_ge`.
  - Eq. (3.3) (lines 224--238): `symmClosureTwoSource`,
    `intrinsicCost_symmClosure_ge`.
- `JMLR-supp/supp-sec-3.tex` (`arXiv:2605.09471v1`):
  - Lemma 27 (lines 112--294): `scalarTwoPointLaw`,
    `scalarTwoPoint_klDiv_eq`, `scalar_twoPoint_lower_bound`.
  - Appendix B.1 (proof of Theorem 6) (lines 4--311): `intrinsicCost_fixed_m_lower`,
    `intrinsicCost_fixed_m_upper`, `intrinsicCost_fixed_m_two_sided`.

## Necessity of the target-noise bound

The proof of Theorem 6 uses the small-signal regime $g_2 \le \tau / (2\sqrt{n_0})$
inside $[0, 1]^m$, requiring $\tau / \sqrt{n_0}$ to be bounded (guaranteed by the standing
assumption $d\tau^2 / n_0 \le 1$ of `setup_v3.tex:69`, which gives $\tau \le \sqrt{n_0} \le
2\sqrt{n_0}$). `allPooled_adaptationCost_unitCube_le`, `fixedM_large_tau_counterexample`, and
`fixedM_refutes_unconditional_lower_bound` establish that this target-noise bound is
mathematically necessary rather than a mere proof convenience: without bounding $\tau / \sqrt{n_0}$,
the all-pooled estimator achieves `intrinsicCost ≤ 8` uniformly in $n_{\mathrm{src}} \ge 1$ at
$d = 1, m = 2, n_0 = 1, C_\tau = 1, \tau = \sqrt{1 + 2 n_{\mathrm{src}}}$.
-/

public section

noncomputable section

open InformationTheory MeasureTheory ProbabilityTheory Filter Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal ProbabilityTheory

namespace Papers.arxiv_2605_09471

private lemma posDef_smul_one_matrix {d : ℕ} {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  have hdiag : c • (1 : Matrix (Fin d) (Fin d) ℝ) = Matrix.diagonal fun _ : Fin d ↦ c := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag]; exact Matrix.PosDef.diagonal fun _ ↦ hc

private lemma inv_smul_one_matrix {d : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hc, one_smul]

private lemma targetMean_pi_gaussian {d m : ℕ}
    (θ : Fin (m + 1) → EuclideanSpace ℝ (Fin d))
    (S : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ) :
    targetMean (Measure.pi fun k ↦ multivariateGaussian (θ k) (S k)) = θ 0 := by
  have hmp := measurePreserving_eval (fun k ↦ multivariateGaussian (θ k) (S k)) 0
  have heq : (∫ ω, ω 0 ∂Measure.pi fun k ↦ multivariateGaussian (θ k) (S k)) =
      ∫ x, x ∂(Measure.pi fun k ↦ multivariateGaussian (θ k) (S k)).map (Function.eval 0) :=
    (integral_map (μ := Measure.pi fun k ↦ multivariateGaussian (θ k) (S k))
      (φ := Function.eval 0) (f := id)
      (measurable_pi_apply 0).aemeasurable aestronglyMeasurable_id).symm
  rw [targetMean_def, heq, hmp.map_eq]
  exact integral_id_multivariateGaussian

/-! ### 1. Scalar Two-Point Lower Bound -/

section ScalarTwoPoint

/-- Joint product Gaussian law of $(\widetilde{\theta}_0, \widetilde{\theta}_1,
\widetilde{\theta}_2)$ on $(\mathbb{R}^1)^3$ with means $(\theta_0 e_0, g_1 e_0, g_2 e_0)$ and
variances $(\tau^2 / n_0, \tau^2 / n_1, \tau^2 / n_2)$. -/
def scalarTwoPointLaw (θ₀ g₁ g₂ τ : ℝ) (n₀ n₁ n₂ : ℕ) :
    Measure (Fin 3 → EuclideanSpace ℝ (Fin 1)) :=
  Measure.pi
    ![multivariateGaussian (θ₀ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
        ((τ ^ 2 / (n₀ : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)),
      multivariateGaussian (g₁ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
        ((τ ^ 2 / (n₁ : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)),
      multivariateGaussian (g₂ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
        ((τ ^ 2 / (n₂ : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ))]

lemma scalarTwoPointLaw_def (θ₀ g₁ g₂ τ : ℝ) (n₀ n₁ n₂ : ℕ) :
    scalarTwoPointLaw θ₀ g₁ g₂ τ n₀ n₁ n₂ =
      Measure.pi
        ![multivariateGaussian (θ₀ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
            ((τ ^ 2 / (n₀ : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)),
          multivariateGaussian (g₁ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
            ((τ ^ 2 / (n₁ : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)),
          multivariateGaussian (g₂ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
            ((τ ^ 2 / (n₂ : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ))] := by rfl

@[simp, grind =]
theorem scalarTwoPointLaw_apply (θ₀ g₁ g₂ τ : ℝ) (n₀ n₁ n₂ : ℕ)
    (s : Set (Fin 3 → EuclideanSpace ℝ (Fin 1))) :
    scalarTwoPointLaw θ₀ g₁ g₂ τ n₀ n₁ n₂ s =
      Measure.pi
        ![multivariateGaussian (θ₀ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
            ((τ ^ 2 / (n₀ : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)),
          multivariateGaussian (g₁ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
            ((τ ^ 2 / (n₁ : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)),
          multivariateGaussian (g₂ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
            ((τ ^ 2 / (n₂ : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ))] s := by rfl

private lemma scalarTwoPointLaw_eq_pi (θ₀ g₁ g₂ τ : ℝ) (n₀ n₁ n₂ : ℕ) :
    scalarTwoPointLaw θ₀ g₁ g₂ τ n₀ n₁ n₂ =
      Measure.pi fun k : Fin 3 ↦
        multivariateGaussian
          (![θ₀, g₁, g₂] k • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
          ((τ ^ 2 / ((![n₀, n₁, n₂] k : ℕ) : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  rw [scalarTwoPointLaw_def]
  congr 1; ext k; fin_cases k <;> rfl

/-- `scalarTwoPointLaw` is always a probability measure. -/
instance instIsProbabilityMeasureScalarTwoPointLaw (θ₀ g₁ g₂ τ : ℝ) (n₀ n₁ n₂ : ℕ) :
    IsProbabilityMeasure (scalarTwoPointLaw θ₀ g₁ g₂ τ n₀ n₁ n₂) := by
  rw [scalarTwoPointLaw_eq_pi]
  infer_instance

/-- Target mean of `scalarTwoPointLaw θ₀ g₁ g₂ τ n₀ n₁ n₂` is `θ₀ • e₀`. -/
theorem targetMean_scalarTwoPointLaw (θ₀ g₁ g₂ τ : ℝ) (n₀ n₁ n₂ : ℕ) :
    targetMean (scalarTwoPointLaw θ₀ g₁ g₂ τ n₀ n₁ n₂) =
      θ₀ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  rw [scalarTwoPointLaw_eq_pi, targetMean_pi_gaussian]
  rfl

/-- Exact KL divergence between the two scalar two-point laws (`supp-sec-3.tex:20`). -/
theorem scalarTwoPoint_klDiv_eq {n₀ : ℕ} (hn₀ : 1 ≤ n₀) (n₁ n₂ : ℕ)
    {τ : ℝ} (hτ : 0 < τ) (g₁ g₂ : ℝ) :
    klDiv (scalarTwoPointLaw 0 g₁ g₂ τ n₀ n₁ n₂)
        (scalarTwoPointLaw (g₁ + g₂) g₁ g₂ τ n₀ n₁ n₂) =
      ENNReal.ofReal ((n₀ : ℝ) * (g₁ + g₂) ^ 2 / (2 * τ ^ 2)) := by
  have hn₀_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let m₀ : Fin 3 → ℝ := ![0, g₁, g₂]
  let m₁ : Fin 3 → ℝ := ![g₁ + g₂, g₁, g₂]
  let S : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ := fun k ↦
    (τ ^ 2 / ((![n₀, n₁, n₂] k : ℕ) : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hS₀_pos : (S 0).PosDef :=
    posDef_smul_one_matrix (div_pos (sq_pos_of_pos hτ) hn₀_pos)
  rw [scalarTwoPointLaw_eq_pi, scalarTwoPointLaw_eq_pi,
    klDiv_pi_eq_sum (fun k ↦ multivariateGaussian (m₀ k • e₀) (S k))
      (fun k ↦ multivariateGaussian (m₁ k • e₀) (S k)),
    Fin.sum_univ_three]
  have hk1 : klDiv (multivariateGaussian (m₀ 1 • e₀) (S 1))
      (multivariateGaussian (m₁ 1 • e₀) (S 1)) = 0 := by simp [m₀, m₁]
  have hk2 : klDiv (multivariateGaussian (m₀ 2 • e₀) (S 2))
      (multivariateGaussian (m₁ 2 • e₀) (S 2)) = 0 := by simp [m₀, m₁]
  rw [hk1, hk2, add_zero, add_zero]
  simp only [m₀, m₁, Matrix.cons_val_zero]
  rw [klDiv_multivariateGaussian_same_cov ((0 : ℝ) • e₀) ((g₁ + g₂) • e₀) hS₀_pos]
  have hS₀_inv : (S 0)⁻¹ = ((n₀ : ℝ) / τ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    dsimp only [S]; simp only [Matrix.cons_val_zero]
    rw [inv_smul_one_matrix (div_pos (sq_pos_of_pos hτ) hn₀_pos).ne', inv_div]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hquad :
      ⟪(g₁ + g₂) • e₀ - (0 : ℝ) • e₀,
          (S 0)⁻¹.toEuclideanLin ((g₁ + g₂) • e₀ - (0 : ℝ) • e₀)⟫_ℝ =
        ((n₀ : ℝ) / τ ^ 2) * (g₁ + g₂) ^ 2 := by
    simp only [zero_smul, sub_zero, hS₀_inv, map_smul, LinearMap.smul_apply, Matrix.toLpLin_one,
      LinearMap.id_apply, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he₀_norm, one_pow, mul_one]
    ring
  rw [hquad]
  congr 1
  ring

/-- **Scalar two-point lower bound**: when `1 ≤ n₀`, `0 < τ`, and
`0 ≤ g₁ ≤ g₂ ≤ τ / (2 * √n₀)`, any measurable estimator incurs squared risk at least
`(1 / 16) * g₂ ^ 2` at one of `θ₀ = 0` or `θ₀ = (g₁ + g₂) • e₀`. -/
theorem scalar_twoPoint_lower_bound {n₀ : ℕ} (hn₀ : 1 ≤ n₀) (n₁ n₂ : ℕ)
    {τ : ℝ} (hτ : 0 < τ) {g₁ g₂ : ℝ} (hg₁ : 0 ≤ g₁) (hg₁₂ : g₁ ≤ g₂)
    (hg₂ : g₂ ≤ τ / (2 * Real.sqrt n₀))
    {est : (Fin 3 → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1)}
    (hest : Measurable est) :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    ENNReal.ofReal ((1 / 16 : ℝ) * g₂ ^ 2) ≤
      max (transferSqRisk est 0 (scalarTwoPointLaw 0 g₁ g₂ τ n₀ n₁ n₂))
        (transferSqRisk est ((g₁ + g₂) • e₀)
          (scalarTwoPointLaw (g₁ + g₂) g₁ g₂ τ n₀ n₁ n₂)) := by
  intro e₀
  have hn₀_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  let Δ : ℝ := g₁ + g₂
  have hg₂_nn : 0 ≤ g₂ := hg₁.trans hg₁₂
  have hΔ_ge : g₂ ≤ Δ := by dsimp [Δ]; linarith
  have hΔ_le : Δ ≤ 2 * g₂ := by dsimp [Δ]; linarith
  have hΔ_nn : 0 ≤ Δ := hg₂_nn.trans hΔ_ge
  let P₀ := scalarTwoPointLaw 0 g₁ g₂ τ n₀ n₁ n₂
  let P₁ := scalarTwoPointLaw Δ g₁ g₂ τ n₀ n₁ n₂
  have hkl : klDiv P₀ P₁ ≤ ENNReal.ofReal (1 / 2) := by
    rw [scalarTwoPoint_klDiv_eq hn₀ n₁ n₂ hτ g₁ g₂]
    refine ENNReal.ofReal_le_ofReal ?_
    have hΔ_cap : Δ ≤ τ / Real.sqrt n₀ := by
      calc Δ ≤ 2 * g₂ := hΔ_le
        _ ≤ 2 * (τ / (2 * Real.sqrt n₀)) := by linarith
        _ = τ / Real.sqrt n₀ := by field_simp [(Real.sqrt_pos.mpr hn₀_pos).ne']
    have hΔ_sq : Δ ^ 2 ≤ τ ^ 2 / (n₀ : ℝ) := by
      have h1 := pow_le_pow_left₀ hΔ_nn hΔ_cap 2
      rwa [div_pow, Real.sq_sqrt hn₀_pos.le] at h1
    calc (n₀ : ℝ) * Δ ^ 2 / (2 * τ ^ 2)
        ≤ (n₀ : ℝ) * (τ ^ 2 / (n₀ : ℝ)) / (2 * τ ^ 2) := by gcongr
      _ = 1 / 2 := by field_simp [hn₀_pos.ne', hτ.ne']
  let Q₀ : Measure (EuclideanSpace ℝ (Fin 1)) := P₀.map est
  let Q₁ : Measure (EuclideanSpace ℝ (Fin 1)) := P₁.map est
  have _ : IsProbabilityMeasure Q₀ :=
    ⟨by rw [Measure.map_apply hest MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure Q₁ :=
    ⟨by rw [Measure.map_apply hest MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let K : Kernel Bool (EuclideanSpace ℝ (Fin 1)) :=
    Kernel.piecewise (s := {false}) (measurableSet_singleton false)
      (Kernel.const Bool Q₀) (Kernel.const Bool Q₁)
  have hK_false : K false = Q₀ := by simp [K, Kernel.piecewise_apply]
  have hK_true : K true = Q₁ := by simp [K, Kernel.piecewise_apply]
  let ψ : Bool → EuclideanSpace ℝ (Fin 1) := fun b ↦ if b then Δ • e₀ else 0
  let ℓ : Bool → EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ :=
    fun b y ↦ ENNReal.ofReal (‖y - ψ b‖ ^ 2)
  have hsep : IsLossSeparated ℓ (ENNReal.ofReal ((Δ / 2) ^ 2)) false true := by
    let Φ : ℝ≥0 → ℝ≥0∞ := fun u ↦ ENNReal.ofReal ((u : ℝ) ^ 2)
    have hΦ_mono : Monotone Φ := fun a b hab ↦
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ a.2 hab 2)
    have hℓ_ge : ∀ b y, Φ (nndist (ψ b) y) ≤ ℓ b y := fun b y ↦ by
      dsimp only [Φ, ℓ]
      rw [coe_nndist, dist_eq_norm, norm_sub_rev]
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    have hdist : 2 * ((⟨Δ / 2, div_nonneg hΔ_nn zero_le_two⟩ : ℝ≥0) : ℝ) ≤
        dist (ψ false) (ψ true) := by
      simp only [ψ, Bool.false_eq_true, ↓reduceIte, dist_zero_left, norm_smul, he₀_norm,
        mul_one, Real.norm_eq_abs, abs_of_nonneg hΔ_nn]
      linarith
    exact isLossSeparated_of_two_mul_le_dist hΦ_mono hℓ_ge hdist
  have hmeas_false : Measurable (ℓ false) := by dsimp [ℓ, ψ]; fun_prop
  have hmeas_true : Measurable (ℓ true) := by dsimp [ℓ, ψ]; fun_prop
  have hkl_K : klDiv (K false) (K true) ≤ ENNReal.ofReal (1 / 2) := by
    rw [hK_false, hK_true]
    exact (klDiv_map_le P₀ P₁ hest).trans hkl
  have hlecam := le_cam_estimatorRisk_add_ge_of_klDiv_le (P := K) (κ := Kernel.id)
    (L := (Δ / 2) ^ 2) (sq_nonneg _) hsep hmeas_false (by norm_num : (0 : ℝ) ≤ 1 / 2) hkl_K
  have herf : estimatorRisk ℓ K Kernel.id false = transferSqRisk est 0 P₀ := by
    rw [estimatorRisk_id_right, hK_false, lintegral_map hmeas_false hest, transferSqRisk_def]
    rfl
  have hert : estimatorRisk ℓ K Kernel.id true = transferSqRisk est (Δ • e₀) P₁ := by
    rw [estimatorRisk_id_right, hK_true, lintegral_map hmeas_true hest, transferSqRisk_def]
    rfl
  rw [herf, hert] at hlecam
  have hsqrt : (1 : ℝ) - √((1 / 2 : ℝ) / 2) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) / 2 = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hle_lhs : 2 * ((1 / 16 : ℝ) * g₂ ^ 2) ≤
      (Δ / 2) ^ 2 * max (1 - √((1 / 2 : ℝ) / 2)) 0 := by
    rw [hsqrt, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hsq : g₂ ^ 2 ≤ Δ ^ 2 := pow_le_pow_left₀ hg₂_nn hΔ_ge 2
    linarith
  have h2_le := (ENNReal.ofReal_le_ofReal hle_lhs).trans hlecam
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat] at h2_le
  set M := max (transferSqRisk est 0 P₀) (transferSqRisk est (Δ • e₀) P₁)
  have h2M : 2 * ENNReal.ofReal ((1 / 16 : ℝ) * g₂ ^ 2) ≤ 2 * M :=
    h2_le.trans ((add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq (two_mul M).symm)
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp h2M

end ScalarTwoPoint

/-! ### 2. Two-Source Single-Pair and Symmetric-Closure Bounds -/

section TwoSourceClosure

/-- Symmetric closure $\mathcal{G}^{\mathrm{symm}} := \mathcal{G} \cup \{(g_2, g_1) :
(g_1, g_2) \in \mathcal{G}\}$ of a two-source bias set `G : Set (Fin 2 → ℝ)`. -/
def symmClosureTwoSource (G : Set (Fin 2 → ℝ)) : Set (Fin 2 → ℝ) :=
  G ∪ (swapTwoSource '' G)

lemma symmClosureTwoSource_def (G : Set (Fin 2 → ℝ)) :
    symmClosureTwoSource G = G ∪ (swapTwoSource '' G) := by rfl

@[simp, grind =]
theorem mem_symmClosureTwoSource_iff (G : Set (Fin 2 → ℝ)) (g : Fin 2 → ℝ) :
    g ∈ symmClosureTwoSource G ↔ g ∈ G ∨ g ∈ swapTwoSource '' G := by rfl

/-- If `g ∈ G`, then `swapTwoSource g ∈ symmClosureTwoSource G`. -/
theorem swapTwoSource_mem_symmClosureTwoSource {G : Set (Fin 2 → ℝ)} {g : Fin 2 → ℝ}
    (hg : g ∈ G) : swapTwoSource g ∈ symmClosureTwoSource G :=
  Or.inr ⟨g, hg, rfl⟩

/-- Monotonicity of `intrinsicCost` with respect to bias-set inclusion. -/
theorem intrinsicCost_mono_biasSet {d m : ℕ} {H₁ H₂ : Set (Fin m → ℝ)} (hsub : H₁ ⊆ H₂)
    (n : Fin (m + 1) → ℕ) (τ Cτ : ℝ) :
    intrinsicCost d m H₁ n τ Cτ ≤ intrinsicCost d m H₂ n τ Cτ :=
  le_intrinsicCost fun _ hest ↦
    (intrinsicCost_le hest).trans (adaptationCost_le fun _ hh ↦ le_adaptationCost (hsub hh))

/-- **Single-pair adaptation-cost ratio lower bound**: for
`1 ≤ d`, `1 ≤ n₀`, `1 ≤ n_src`, `0 < τ`, `1/2 ≤ Cτ`, and `0 ≤ g 0 ≤ g 1 ≤ τ / (2 * √n₀)`,
`intrinsicCost d 2 {g, swapTwoSource g} ![n₀, n_src, n_src] τ Cτ` is at least
`(3 / 64) * (g 1 ^ 2 / min (d τ² / n₀) (max (d τ² / n_src) (g 0 ^ 2)))`. -/
theorem intrinsicCost_pair_swap_ratio_ge {d n₀ n_src : ℕ} (hd : 1 ≤ d) (hn₀ : 1 ≤ n₀)
    (hn_src : 1 ≤ n_src) {τ Cτ : ℝ} (hτ : 0 < τ) (hCτ : 1 / 2 ≤ Cτ)
    {g : Fin 2 → ℝ} (hg0 : 0 ≤ g 0) (hg01 : g 0 ≤ g 1)
    (hg1 : g 1 ≤ τ / (2 * Real.sqrt n₀)) :
    ENNReal.ofReal
        ((3 / 64 : ℝ) *
          (g 1 ^ 2 /
            min ((d : ℝ) * τ ^ 2 / (n₀ : ℝ))
              (max ((d : ℝ) * τ ^ 2 / (n_src : ℝ)) (g 0 ^ 2)))) ≤
      intrinsicCost d 2 {g, swapTwoSource g} ![n₀, n_src, n_src] τ Cτ := by
  rw [← mul_div_assoc]
  exact intrinsicCost_pair_swap_ge hd hn₀ hn_src hτ hCτ hg0 hg01 hg1

/-- Pointwise form of Eq. (3.3) on `symmClosureTwoSource G`. -/
theorem intrinsicCost_symmClosure_ge_of_mem {d n₀ n_src : ℕ} (hd : 1 ≤ d) (hn₀ : 1 ≤ n₀)
    (hn_src : 1 ≤ n_src) {τ Cτ : ℝ} (hτ : 0 < τ) (hCτ : 1 / 2 ≤ Cτ)
    {G : Set (Fin 2 → ℝ)} {g : Fin 2 → ℝ} (hg : g ∈ G) (hg0 : 0 ≤ g 0)
    (hg01 : g 0 ≤ g 1) (hg1 : g 1 ≤ τ / (2 * Real.sqrt n₀)) :
    ENNReal.ofReal
        ((3 / 64 : ℝ) *
          (g 1 ^ 2 /
            min ((d : ℝ) * τ ^ 2 / (n₀ : ℝ))
              (max ((d : ℝ) * τ ^ 2 / (n_src : ℝ)) (g 0 ^ 2)))) ≤
      intrinsicCost d 2 (symmClosureTwoSource G) ![n₀, n_src, n_src] τ Cτ := by
  have hsub : ({g, swapTwoSource g} : Set (Fin 2 → ℝ)) ⊆ symmClosureTwoSource G := by
    intro x hx
    rcases hx with rfl | rfl
    · exact Or.inl hg
    · exact swapTwoSource_mem_symmClosureTwoSource hg
  exact (intrinsicCost_pair_swap_ratio_ge hd hn₀ hn_src hτ hCτ hg0 hg01 hg1).trans
    (intrinsicCost_mono_biasSet hsub ![n₀, n_src, n_src] τ Cτ)

/-- **Symmetric-closure adaptation-cost lower bound**: for
any `G ⊆ {g | 0 ≤ g 0 ∧ g 0 ≤ g 1 ∧ g 1 ≤ τ / (2 * √n₀)}`, `symmClosureTwoSource G` has
intrinsic adaptation cost at least the supremum of the two-source ratio bound over `g ∈ G`. -/
theorem intrinsicCost_symmClosure_ge {d n₀ n_src : ℕ} (hd : 1 ≤ d) (hn₀ : 1 ≤ n₀)
    (hn_src : 1 ≤ n_src) {τ Cτ : ℝ} (hτ : 0 < τ) (hCτ : 1 / 2 ≤ Cτ)
    {G : Set (Fin 2 → ℝ)}
    (hG : G ⊆ {g | 0 ≤ g 0 ∧ g 0 ≤ g 1 ∧ g 1 ≤ τ / (2 * Real.sqrt n₀)}) :
    ⨆ g : G, ENNReal.ofReal
        ((3 / 64 : ℝ) *
          (g.1 1 ^ 2 /
            min ((d : ℝ) * τ ^ 2 / (n₀ : ℝ))
              (max ((d : ℝ) * τ ^ 2 / (n_src : ℝ)) (g.1 0 ^ 2)))) ≤
      intrinsicCost d 2 (symmClosureTwoSource G) ![n₀, n_src, n_src] τ Cτ := by
  refine iSup_le fun g ↦ ?_
  obtain ⟨hg0, hg01, hg1⟩ := hG g.2
  exact intrinsicCost_symmClosure_ge_of_mem hd hn₀ hn_src hτ hCτ g.2 hg0 hg01 hg1

end TwoSourceClosure

/-! ### 3. Fixed-$m$ Two-Sided Adaptation Cost -/

section FixedMCost

/-- **Base oracle-rate lower bound on intrinsic cost**: whenever `0 ∈ H`, `1 ≤ d`, `1 ≤ m`,
`1 ≤ n k`, `0 < τ`, and `1 / 2 ≤ Cτ`, `intrinsicCost d m H n τ Cτ ≥ 1 / 80`. -/
theorem one_div_eighty_le_intrinsicCost {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {H : Set (Fin m → ℝ)} (h0 : (0 : Fin m → ℝ) ∈ H) {n : Fin (m + 1) → ℕ}
    (hn : ∀ k, 1 ≤ n k) {τ Cτ : ℝ} (hτ : 0 < τ) (hCτ : 1 / 2 ≤ Cτ) :
    ENNReal.ofReal (1 / 80 : ℝ) ≤ intrinsicCost d m H n τ Cτ := by
  have hr_pos : 0 < oracleRate d m 0 n τ := oracleRate_pos hd 0 hn hτ
  have hr_ne0 : ENNReal.ofReal (oracleRate d m 0 n τ) ≠ 0 := (ENNReal.ofReal_pos.mpr hr_pos).ne'
  refine le_intrinsicCost fun est hest ↦ ?_
  have hlow :=
    (oracle_minimax_rate_lower hd hm (h := (0 : Fin m → ℝ)) (fun _ ↦ le_rfl) hn hτ hCτ).trans
      (oracleMinimaxERisk_le hest)
  have hmul : ENNReal.ofReal (1 / 80 : ℝ) * ENNReal.ofReal (oracleRate d m 0 n τ) ≤
      ⨆ P : transferClass d m 0 n τ Cτ, transferSqRisk est (targetMean P.1) P.1 := by
    rwa [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 80)]
  exact ((ENNReal.le_div_iff_mul_le (Or.inl hr_ne0) (Or.inl ENNReal.ofReal_ne_top)).mpr hmul).trans
    (le_adaptationCost h0)

private lemma card_filter_lt_half (m : ℕ) :
    (Finset.univ.filter fun k : Fin m ↦ k.val < m / 2).card = m / 2 := by
  refine (Finset.card_bij (fun (i : Fin (m / 2)) _ ↦
      ⟨i.val, lt_of_lt_of_le i.isLt (Nat.div_le_self m 2)⟩)
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
    (fun _ _ _ _ hij ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) hij))
    (fun k hk ↦ ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)).symm.trans
    (by simp)

private lemma card_filter_half_le (m : ℕ) :
    (Finset.univ.filter fun k : Fin m ↦ m / 2 ≤ k.val).card = m - m / 2 := by
  have hsum : (Finset.univ.filter fun k : Fin m ↦ k.val < m / 2).card +
      (Finset.univ.filter fun k : Fin m ↦ m / 2 ≤ k.val).card = m := by
    have hnot : (Finset.univ.filter fun k : Fin m ↦ m / 2 ≤ k.val) =
        Finset.univ.filter fun k : Fin m ↦ ¬ (k.val < m / 2) := by
      ext k; simp [not_lt]
    rw [hnot]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun k : Fin m ↦ k.val < m / 2)
  rw [card_filter_lt_half m] at hsum
  omega

private lemma oracleRate_halfSplit_le {d m n₀ n_src : ℕ} (hm : 2 ≤ m) (hn_src : 1 ≤ n_src)
    (τ : ℝ) {h : Fin m → ℝ}
    (A : Finset (Fin m)) (hA_zero : ∀ k ∈ A, h k = 0) (hA_card : m ≤ 3 * A.card) :
    let n_vec : Fin (m + 1) → ℕ := Fin.cases n₀ (fun _ : Fin m ↦ n_src)
    oracleRate d m h n_vec τ ≤ 3 * (d : ℝ) * τ ^ 2 / ((m : ℝ) * (n_src : ℝ)) := by
  intro n_vec
  let S : Finset (Fin (m + 1)) := insert 0 (A.image Fin.succ)
  have hS_mem : S ∈ sourceSubsets m := by simp [S]
  have hsup : (insert 0 S).sup' (Finset.insert_nonempty 0 S) (padBias h) = 0 := by
    refine le_antisymm (Finset.sup'_le _ _ fun k hk ↦ ?_) ?_
    · rw [Finset.insert_eq_of_mem (Finset.mem_insert_self 0 _)] at hk
      rcases Finset.mem_insert.mp hk with rfl | hkA
      · simp [padBias_zero]
      · obtain ⟨j, hjA, rfl⟩ := Finset.mem_image.mp hkA
        rw [padBias_succ, hA_zero j hjA]
    · simp [padBias_zero]
  have hS_sum : ∑ k ∈ S, (n_vec k : ℝ) = (n₀ : ℝ) + (A.card : ℝ) * (n_src : ℝ) := by
    rw [Finset.sum_insert (by simp),
      Finset.sum_image (fun _ _ _ _ heq ↦ Fin.succ_injective _ heq)]
    simp [n_vec, Finset.sum_const, nsmul_eq_mul]
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm_le_card : (m : ℝ) ≤ 3 * (A.card : ℝ) := by exact_mod_cast hA_card
  have hA_ge : (m : ℝ) / 3 ≤ (A.card : ℝ) := by linarith
  have hns_pos : (0 : ℝ) < n_src := by exact_mod_cast hn_src
  have hden_le : (m : ℝ) * (n_src : ℝ) / 3 ≤ ∑ k ∈ S, (n_vec k : ℝ) := by
    rw [hS_sum]
    calc (m : ℝ) * (n_src : ℝ) / 3 = ((m : ℝ) / 3) * (n_src : ℝ) := by ring
      _ ≤ (A.card : ℝ) * (n_src : ℝ) := mul_le_mul_of_nonneg_right hA_ge hns_pos.le
      _ ≤ (n₀ : ℝ) + (A.card : ℝ) * (n_src : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n₀]
  refine (oracleRate_le d m h n_vec τ hS_mem).trans ?_
  rw [oracleRateTerm_def, hsup, zero_pow two_ne_zero, add_zero]
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le).trans_eq ?_
  field_simp [hm_pos.ne', hns_pos.ne']

/-- **Fixed-$m$ lower bound**: for all `1 ≤ d`, `2 ≤ m`, `1 ≤ n₀`,
`1 ≤ n_src`, `0 < τ`, `1 / 2 ≤ Cτ`, and `τ ≤ 2 * √n₀`, the intrinsic adaptation cost over
`[0, 1]^m` satisfies
`(1 / 160) * max (n_src / (d * n₀)) 1 ≤ intrinsicCost d m (unitCubeBiasClass m) n_vec τ Cτ`. -/
theorem intrinsicCost_fixed_m_lower {d m n₀ n_src : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m)
    (hn₀ : 1 ≤ n₀) (hn_src : 1 ≤ n_src) {τ Cτ : ℝ} (hτ : 0 < τ) (hCτ : 1 / 2 ≤ Cτ)
    (hτ_small : τ ≤ 2 * Real.sqrt n₀) :
    let n_vec : Fin (m + 1) → ℕ := Fin.cases n₀ (fun _ : Fin m ↦ n_src)
    ENNReal.ofReal ((1 / 160 : ℝ) * max ((n_src : ℝ) / ((d : ℝ) * (n₀ : ℝ))) 1) ≤
      intrinsicCost d m (unitCubeBiasClass m) n_vec τ Cτ := by
  intro n_vec
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hn₀_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  have hns_pos : (0 : ℝ) < n_src := by exact_mod_cast hn_src
  have hn_all : ∀ k, 1 ≤ n_vec k := Fin.cases hn₀ (fun _ ↦ hn_src)
  have hbase : ENNReal.ofReal (1 / 80 : ℝ) ≤
      intrinsicCost d m (unitCubeBiasClass m) n_vec τ Cτ :=
    one_div_eighty_le_intrinsicCost hd (by omega)
      ((mem_unitCubeBiasClass_iff m 0).mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩) hn_all hτ hCτ
  let r : ℝ := τ / (2 * Real.sqrt n₀)
  have hr_pos : 0 < r := div_pos hτ (by positivity)
  have hr_le_one : r ≤ 1 := (div_le_one (by positivity)).mpr hτ_small
  let hA : Fin m → ℝ := fun k ↦ if k.val < m / 2 then 0 else r
  let hB : Fin m → ℝ := fun k ↦ if k.val < m / 2 then r else 0
  have hhA_nn : ∀ k, 0 ≤ hA k := fun k ↦ by dsimp [hA]; split_ifs <;> linarith
  have hhB_nn : ∀ k, 0 ≤ hB k := fun k ↦ by dsimp [hB]; split_ifs <;> linarith
  have hhA_mem : hA ∈ unitCubeBiasClass m := (mem_unitCubeBiasClass_iff m hA).mpr fun k ↦
    ⟨hhA_nn k, by dsimp [hA]; split_ifs <;> linarith⟩
  have hhB_mem : hB ∈ unitCubeBiasClass m := (mem_unitCubeBiasClass_iff m hB).mpr fun k ↦
    ⟨hhB_nn k, by dsimp [hB]; split_ifs <;> linarith⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  let v : EuclideanSpace ℝ (Fin d) := r • e₀
  have hv_norm : ‖v‖ = r := by
    simp [v, e₀, norm_smul, PiLp.norm_single, abs_of_nonneg hr_pos.le]
  let θA : Fin (m + 1) → EuclideanSpace ℝ (Fin d) :=
    Fin.cases v (fun k : Fin m ↦ if k.val < m / 2 then v else 0)
  let θB : Fin (m + 1) → EuclideanSpace ℝ (Fin d) :=
    Fin.cases 0 (fun k : Fin m ↦ if k.val < m / 2 then v else 0)
  have hθA_ball : θA ∈ biasBall d m hA := by
    rw [mem_biasBall_iff]; intro k
    simp only [θA, hA, Fin.cases_succ, Fin.cases_zero]
    split_ifs <;> simp [hv_norm]
  have hθB_ball : θB ∈ biasBall d m hB := by
    rw [mem_biasBall_iff]; intro k
    simp only [θB, hB, Fin.cases_succ, Fin.cases_zero, sub_zero]
    split_ifs <;> simp [hv_norm]
  let S : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ :=
    fun k ↦ (τ ^ 2 / (n_vec k : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)
  let PA : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :=
    Measure.pi fun k ↦ multivariateGaussian (θA k) (S k)
  let PB : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :=
    Measure.pi fun k ↦ multivariateGaussian (θB k) (S k)
  have hPA_mem : PA ∈ transferClass d m hA n_vec τ Cτ :=
    multivariateGaussian_pi_mem_transferClass hθA_ball hτ hCτ hn_all
  have hPB_mem : PB ∈ transferClass d m hB n_vec τ Cτ :=
    multivariateGaussian_pi_mem_transferClass hθB_ball hτ hCτ hn_all
  have hkl : klDiv PA PB ≤ ENNReal.ofReal (1 / 8) := by
    have hS0_pos : (S 0).PosDef := by
      refine posDef_smul_one_matrix (div_pos (sq_pos_of_pos hτ) ?_)
      dsimp only [n_vec]
      rw [Fin.cases_zero]
      exact hn₀_pos
    rw [klDiv_pi_eq_sum (fun k ↦ multivariateGaussian (θA k) (S k))
        (fun k ↦ multivariateGaussian (θB k) (S k)),
      Fin.sum_univ_succ]
    have hsrc_zero : ∀ k : Fin m,
        klDiv (multivariateGaussian (θA k.succ) (S k.succ))
          (multivariateGaussian (θB k.succ) (S k.succ)) = 0 := fun k ↦ by
      simp [θA, θB]
    simp_rw [hsrc_zero, Finset.sum_const_zero, add_zero]
    simp only [θA, θB, Fin.cases_zero]
    rw [klDiv_multivariateGaussian_same_cov v 0 hS0_pos]
    have hS0_inv : (S 0)⁻¹ = ((n₀ : ℝ) / τ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      dsimp only [S, n_vec]; simp only [Fin.cases_zero]
      rw [inv_smul_one_matrix (div_pos (sq_pos_of_pos hτ) hn₀_pos).ne', inv_div]
    have hquad : ⟪(0 : EuclideanSpace ℝ (Fin d)) - v, (S 0)⁻¹.toEuclideanLin (0 - v)⟫_ℝ =
        ((n₀ : ℝ) / τ ^ 2) * r ^ 2 := by
      rw [hS0_inv, map_smul, LinearMap.smul_apply,
        show (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin = LinearMap.id from Matrix.toLpLin_one 2,
        LinearMap.id_apply, real_inner_smul_right, real_inner_self_eq_norm_sq, zero_sub,
        norm_neg, hv_norm]
    rw [hquad]
    have hr_sq : r ^ 2 = τ ^ 2 / (4 * (n₀ : ℝ)) := by
      dsimp only [r]; rw [div_pow, mul_pow, Real.sq_sqrt hn₀_pos.le]; ring
    rw [hr_sq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hval : 2⁻¹ * (((n₀ : ℝ) / τ ^ 2) * (τ ^ 2 / (4 * (n₀ : ℝ)))) = 1 / 8 := by
      field_simp [hn₀_pos.ne', hτ.ne']; ring
    linarith
  have hA_rate : oracleRate d m hA n_vec τ ≤ 3 * (d : ℝ) * τ ^ 2 / ((m : ℝ) * (n_src : ℝ)) :=
    oracleRate_halfSplit_le hm hn_src τ
      (Finset.univ.filter fun k : Fin m ↦ k.val < m / 2)
      (fun k hk ↦ by simp [hA, (Finset.mem_filter.mp hk).2])
      (by rw [card_filter_lt_half]; omega)
  have hB_rate : oracleRate d m hB n_vec τ ≤ 3 * (d : ℝ) * τ ^ 2 / ((m : ℝ) * (n_src : ℝ)) :=
    oracleRate_halfSplit_le hm hn_src τ
      (Finset.univ.filter fun k : Fin m ↦ m / 2 ≤ k.val)
      (fun k hk ↦ by
        have hk_not : ¬ k.val < m / 2 := not_lt.mpr (Finset.mem_filter.mp hk).2
        simp [hB, hk_not])
      (by rw [card_filter_half_le]; omega)
  have hratio_bound :
      ENNReal.ofReal ((1 / 64 : ℝ) * ((n_src : ℝ) / ((d : ℝ) * (n₀ : ℝ)))) ≤
        intrinsicCost d m (unitCubeBiasClass m) n_vec τ Cτ := by
    refine le_intrinsicCost fun est hest ↦ ?_
    let QA : Measure (EuclideanSpace ℝ (Fin d)) := PA.map est
    let QB : Measure (EuclideanSpace ℝ (Fin d)) := PB.map est
    have _ : IsProbabilityMeasure QA :=
      ⟨by rw [Measure.map_apply hest MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have _ : IsProbabilityMeasure QB :=
      ⟨by rw [Measure.map_apply hest MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    let K : Kernel Bool (EuclideanSpace ℝ (Fin d)) :=
      Kernel.piecewise (s := {true}) (measurableSet_singleton true)
        (Kernel.const Bool QA) (Kernel.const Bool QB)
    have hK_true : K true = QA := by simp [K, Kernel.piecewise_apply]
    have hK_false : K false = QB := by simp [K, Kernel.piecewise_apply]
    let ψ : Bool → EuclideanSpace ℝ (Fin d) := fun b ↦ if b then v else 0
    let ℓ : Bool → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      fun b y ↦ ENNReal.ofReal (‖y - ψ b‖ ^ 2)
    have hsep : IsLossSeparated ℓ (ENNReal.ofReal ((r / 2) ^ 2)) true false := by
      let Φ : ℝ≥0 → ℝ≥0∞ := fun u ↦ ENNReal.ofReal ((u : ℝ) ^ 2)
      have hΦ_mono : Monotone Φ := fun a b hab ↦
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ a.2 hab 2)
      have hℓ_ge : ∀ b y, Φ (nndist (ψ b) y) ≤ ℓ b y := fun b y ↦ by
        dsimp only [Φ, ℓ]; rw [coe_nndist, dist_eq_norm, norm_sub_rev]
      have hdist :
          2 * ((⟨r / 2, div_nonneg hr_pos.le zero_le_two⟩ : ℝ≥0) : ℝ) ≤
            dist (ψ true) (ψ false) := by
        simp only [ψ, ↓reduceIte, Bool.false_eq_true, dist_zero_right, hv_norm]; linarith
      exact isLossSeparated_of_two_mul_le_dist hΦ_mono hℓ_ge hdist
    have hmeas_ℓ : Measurable (ℓ true) := by dsimp [ℓ, ψ]; fun_prop
    have hmeas_ℓf : Measurable (ℓ false) := by dsimp [ℓ, ψ]; fun_prop
    have hkl_K : klDiv (K true) (K false) ≤ ENNReal.ofReal (1 / 8) := by
      rw [hK_true, hK_false]; exact (klDiv_map_le PA PB hest).trans hkl
    have hlecam := le_cam_estimatorRisk_add_ge_of_klDiv_le (P := K) (κ := Kernel.id)
      (L := (r / 2) ^ 2) (sq_nonneg _) hsep hmeas_ℓ (by norm_num : (0 : ℝ) ≤ 1 / 8) hkl_K
    have hert : estimatorRisk ℓ K Kernel.id true = transferSqRisk est (targetMean PA) PA := by
      rw [estimatorRisk_id_right, hK_true, lintegral_map hmeas_ℓ hest, transferSqRisk_def,
        targetMean_pi_gaussian]
      rfl
    have herf : estimatorRisk ℓ K Kernel.id false = transferSqRisk est (targetMean PB) PB := by
      rw [estimatorRisk_id_right, hK_false, lintegral_map hmeas_ℓf hest, transferSqRisk_def,
        targetMean_pi_gaussian]
      rfl
    rw [hert, herf] at hlecam
    have hsqrt : (1 : ℝ) - √((1 / 8 : ℝ) / 2) = 3 / 4 := by
      rw [show (1 / 8 : ℝ) / 2 = (1 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    have hlhs : (r / 2) ^ 2 * max (1 - √((1 / 8 : ℝ) / 2)) 0 = 2 * ((3 / 32 : ℝ) * r ^ 2) := by
      rw [hsqrt, max_eq_left (by norm_num)]; ring
    rw [hlhs, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat] at hlecam
    set M := max (transferSqRisk est (targetMean PA) PA) (transferSqRisk est (targetMean PB) PB)
    have h2M : 2 * ENNReal.ofReal ((3 / 32 : ℝ) * r ^ 2) ≤ 2 * M :=
      hlecam.trans ((add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq (two_mul M).symm)
    have hmax := (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp h2M
    have hr_val : (3 / 32 : ℝ) * r ^ 2 = (3 / 128 : ℝ) * τ ^ 2 / (n₀ : ℝ) := by
      dsimp only [r]; rw [div_pow, mul_pow, Real.sq_sqrt hn₀_pos.le]; ring
    have hcost_le :
        (1 / 64 : ℝ) * ((n_src : ℝ) / ((d : ℝ) * (n₀ : ℝ))) ≤
          ((3 / 32 : ℝ) * r ^ 2) / (3 * (d : ℝ) * τ ^ 2 / ((m : ℝ) * (n_src : ℝ))) := by
      rw [hr_val, show ((3 / 128 : ℝ) * τ ^ 2 / (n₀ : ℝ)) /
          (3 * (d : ℝ) * τ ^ 2 / ((m : ℝ) * (n_src : ℝ))) =
          (1 / 128 : ℝ) * (m : ℝ) * ((n_src : ℝ) / ((d : ℝ) * (n₀ : ℝ))) by
        field_simp [hτ.ne', hd_pos.ne', hn₀_pos.ne', hm_pos.ne', hns_pos.ne']]
      nlinarith [show (0 : ℝ) ≤ (n_src : ℝ) / ((d : ℝ) * (n₀ : ℝ)) by positivity]
    rcases le_max_iff.mp hmax with h1 | h2
    · have hor_pos := oracleRate_pos hd hA hn_all hτ
      have hratio : ENNReal.ofReal ((1 / 64 : ℝ) * ((n_src : ℝ) / ((d : ℝ) * (n₀ : ℝ)))) ≤
          ENNReal.ofReal ((3 / 32 : ℝ) * r ^ 2) / ENNReal.ofReal (oracleRate d m hA n_vec τ) := by
        rw [← ENNReal.ofReal_div_of_pos hor_pos]
        refine ENNReal.ofReal_le_ofReal (hcost_le.trans ?_)
        exact div_le_div_of_nonneg_left (by positivity) hor_pos hA_rate
      have hsup : ENNReal.ofReal ((3 / 32 : ℝ) * r ^ 2) ≤
          ⨆ Q : transferClass d m hA n_vec τ Cτ, transferSqRisk est (targetMean Q.1) Q.1 :=
        h1.trans (le_iSup (fun Q : transferClass d m hA n_vec τ Cτ ↦
          transferSqRisk est (targetMean Q.1) Q.1) ⟨PA, hPA_mem⟩)
      exact (hratio.trans (ENNReal.div_le_div_right hsup _)).trans (le_adaptationCost hhA_mem)
    · have hor_pos := oracleRate_pos hd hB hn_all hτ
      have hratio : ENNReal.ofReal ((1 / 64 : ℝ) * ((n_src : ℝ) / ((d : ℝ) * (n₀ : ℝ)))) ≤
          ENNReal.ofReal ((3 / 32 : ℝ) * r ^ 2) / ENNReal.ofReal (oracleRate d m hB n_vec τ) := by
        rw [← ENNReal.ofReal_div_of_pos hor_pos]
        refine ENNReal.ofReal_le_ofReal (hcost_le.trans ?_)
        exact div_le_div_of_nonneg_left (by positivity) hor_pos hB_rate
      have hsup : ENNReal.ofReal ((3 / 32 : ℝ) * r ^ 2) ≤
          ⨆ Q : transferClass d m hB n_vec τ Cτ, transferSqRisk est (targetMean Q.1) Q.1 :=
        h2.trans (le_iSup (fun Q : transferClass d m hB n_vec τ Cτ ↦
          transferSqRisk est (targetMean Q.1) Q.1) ⟨PB, hPB_mem⟩)
      exact (hratio.trans (ENNReal.div_le_div_right hsup _)).trans (le_adaptationCost hhB_mem)
  rcases le_total ((n_src : ℝ) / ((d : ℝ) * (n₀ : ℝ))) 1 with hle | hge
  · rw [max_eq_right hle, mul_one]
    exact (ENNReal.ofReal_le_ofReal (by norm_num : (1 / 160 : ℝ) ≤ 1 / 80)).trans hbase
  · rw [max_eq_left hge]
    exact (ENNReal.ofReal_le_ofReal (by nlinarith)).trans hratio_bound

/-- Fixed-$m$ lower bound derived directly from the standing target-noise hypothesis
`d * τ ^ 2 / n₀ ≤ 1` (`setup_v3.tex:69`). -/
theorem intrinsicCost_fixed_m_lower_of_qual {d m n₀ n_src : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m)
    (hn₀ : 1 ≤ n₀) (hn_src : 1 ≤ n_src) {τ Cτ : ℝ} (hτ : 0 < τ) (hCτ : 1 / 2 ≤ Cτ)
    (hqual : (d : ℝ) * τ ^ 2 / (n₀ : ℝ) ≤ 1) :
    let n_vec : Fin (m + 1) → ℕ := Fin.cases n₀ (fun _ : Fin m ↦ n_src)
    ENNReal.ofReal ((1 / 160 : ℝ) * max ((n_src : ℝ) / ((d : ℝ) * (n₀ : ℝ))) 1) ≤
      intrinsicCost d m (unitCubeBiasClass m) n_vec τ Cτ := by
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hn₀_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  have hτ2_le : τ ^ 2 ≤ (n₀ : ℝ) := by
    have hdiv : τ ^ 2 / (n₀ : ℝ) ≤ 1 := by
      calc τ ^ 2 / (n₀ : ℝ) = 1 * (τ ^ 2 / (n₀ : ℝ)) := (one_mul _).symm
        _ ≤ (d : ℝ) * (τ ^ 2 / (n₀ : ℝ)) := mul_le_mul_of_nonneg_right hd_ge1 (by positivity)
        _ = (d : ℝ) * τ ^ 2 / (n₀ : ℝ) := (mul_div_assoc _ _ _).symm
        _ ≤ 1 := hqual
    exact (div_le_one hn₀_pos).mp hdiv
  have hτ_small : τ ≤ 2 * Real.sqrt n₀ := by
    have h1 : τ ≤ Real.sqrt n₀ := (Real.le_sqrt_of_sq_le hτ2_le)
    linarith [Real.sqrt_nonneg (n₀ : ℝ)]
  exact intrinsicCost_fixed_m_lower hd hm hn₀ hn_src hτ hCτ hτ_small

/-- **Fixed-$m$ upper bound**: specializing
`ModelSelection.intrinsicCost_unitCubeBiasClass_le` yields
`intrinsicCost d m (unitCubeBiasClass m) n_vec τ Cτ ≤
unsplitCostConst Cτ * m ^ 2 * max (n_src / (d * n₀)) 1`. -/
theorem intrinsicCost_fixed_m_upper {d m n₀ n_src : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hn₀ : 1 ≤ n₀) (hn_src : 1 ≤ n_src) {τ Cτ : ℝ} (hτ : 0 < τ) (hCτ : 0 < Cτ) :
    let n_vec : Fin (m + 1) → ℕ := Fin.cases n₀ (fun _ : Fin m ↦ n_src)
    intrinsicCost d m (unitCubeBiasClass m) n_vec τ Cτ ≤
      ENNReal.ofReal (unsplitCostConst Cτ * (m : ℝ) ^ 2 *
        max ((n_src : ℝ) / ((d : ℝ) * (n₀ : ℝ))) 1) := by
  intro n_vec
  refine (intrinsicCost_unitCubeBiasClass_le hd hm hn₀ hn_src hτ hCτ).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_sq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hprod : min 1 ((m : ℝ) / (d : ℝ)) * ((m : ℝ) * (n_src : ℝ) / (n₀ : ℝ)) ≤
      (m : ℝ) ^ 2 * ((n_src : ℝ) / ((d : ℝ) * (n₀ : ℝ))) := by
    have hmin : min 1 ((m : ℝ) / (d : ℝ)) ≤ (m : ℝ) / (d : ℝ) := min_le_right _ _
    have hnn : 0 ≤ (m : ℝ) * (n_src : ℝ) / (n₀ : ℝ) := by positivity
    exact (mul_le_mul_of_nonneg_right hmin hnn).trans_eq (by ring)
  have hmax : max (min 1 ((m : ℝ) / (d : ℝ)) * ((m : ℝ) * (n_src : ℝ) / (n₀ : ℝ))) 1 ≤
      (m : ℝ) ^ 2 * max ((n_src : ℝ) / ((d : ℝ) * (n₀ : ℝ))) 1 := by
    refine max_le ?_ ?_
    · exact hprod.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _))
    · exact hm_sq.trans (le_mul_of_one_le_right (sq_nonneg _) (le_max_right _ _))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hmax (unsplitCostConst_pos hCτ).le

/-- **Two-sided fixed-$m$ adaptation cost theorem**: for all
`1 ≤ d`, `2 ≤ m`, `1 ≤ n₀`, `1 ≤ n_src`, `0 < τ`, `1 / 2 ≤ Cτ`, and `τ ≤ 2 * √n₀`,
`intrinsicCost d m (unitCubeBiasClass m) (Fin.cases n₀ (fun _ ↦ n_src)) τ Cτ` is bounded below
and above by `m`-dependent constants times `max (n_src / (d * n₀)) 1`. -/
theorem intrinsicCost_fixed_m_two_sided {d m n₀ n_src : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m)
    (hn₀ : 1 ≤ n₀) (hn_src : 1 ≤ n_src) {τ Cτ : ℝ} (hτ : 0 < τ) (hCτ : 1 / 2 ≤ Cτ)
    (hτ_small : τ ≤ 2 * Real.sqrt n₀) :
    let n_vec : Fin (m + 1) → ℕ := Fin.cases n₀ (fun _ : Fin m ↦ n_src)
    ENNReal.ofReal ((1 / 160 : ℝ) * max ((n_src : ℝ) / ((d : ℝ) * (n₀ : ℝ))) 1) ≤
        intrinsicCost d m (unitCubeBiasClass m) n_vec τ Cτ ∧
      intrinsicCost d m (unitCubeBiasClass m) n_vec τ Cτ ≤
        ENNReal.ofReal (unsplitCostConst Cτ * (m : ℝ) ^ 2 *
          max ((n_src : ℝ) / ((d : ℝ) * (n₀ : ℝ))) 1) :=
  ⟨intrinsicCost_fixed_m_lower hd hm hn₀ hn_src hτ hCτ hτ_small,
    intrinsicCost_fixed_m_upper hd (by omega) hn₀ hn_src hτ (by linarith)⟩

end FixedMCost

/-! ### 4. Large-$\tau$ Necessity Counterexample and Gaussian Non-Vacuity Witness -/

section LargeTauAndWitness

/-- **All-pooled adaptation cost upper bound**: pooling all domains via
`oracleSubsetWeightedEstimator n_vec Finset.univ` achieves adaptation cost at most
`max (4 * Cτ) 1 * (1 + (n₀ + m * n_src) / (d * τ ^ 2))` over `unitCubeBiasClass m`. -/
theorem allPooled_estimator_adaptationCost_le {d m n₀ n_src : ℕ} (hd : 1 ≤ d) (hn₀ : 1 ≤ n₀)
    (hn_src : 1 ≤ n_src) {τ : ℝ} (hτ : 0 < τ) (Cτ : ℝ) :
    let n_vec : Fin (m + 1) → ℕ := Fin.cases n₀ (fun _ : Fin m ↦ n_src)
    adaptationCost d m (unitCubeBiasClass m) n_vec τ Cτ
        (oracleSubsetWeightedEstimator n_vec Finset.univ) ≤
      ENNReal.ofReal
        (max (4 * Cτ) 1 * (1 + ((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) / ((d : ℝ) * τ ^ 2))) := by
  intro n_vec
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hn_all : ∀ k, 1 ≤ n_vec k := Fin.cases hn₀ (fun _ ↦ hn_src)
  have hsum_n : ∑ k : Fin (m + 1), (n_vec k : ℝ) = (n₀ : ℝ) + (m : ℝ) * (n_src : ℝ) := by
    rw [Fin.sum_univ_succ]; simp [n_vec, Finset.sum_const, nsmul_eq_mul]
  have hN_pos : 0 < (n₀ : ℝ) + (m : ℝ) * (n_src : ℝ) := by positivity
  refine adaptationCost_le fun h hh ↦ ?_
  have hh_bnd : ∀ j : Fin m, 0 ≤ h j ∧ h j ≤ 1 := (mem_unitCubeBiasClass_iff m h).mp hh
  have hr_pos : 0 < oracleRate d m h n_vec τ := oracleRate_pos hd h hn_all hτ
  have hr_ne0 : ENNReal.ofReal (oracleRate d m h n_vec τ) ≠ 0 := (ENNReal.ofReal_pos.mpr hr_pos).ne'
  refine (ENNReal.div_le_iff_le_mul (Or.inl hr_ne0) (Or.inl ENNReal.ofReal_ne_top)).mpr ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg ((le_max_right (4 * Cτ) 1).trans' zero_le_one)
    (by positivity))]
  refine iSup_le fun P ↦ ?_
  have hint := integrable_norm_sub_sq_oracleSubsetWeightedEstimator P.2 Finset.univ
  rw [transferSqRisk_eq_ofReal_transferRiskReal hint]
  refine ENNReal.ofReal_le_ofReal ?_
  have hmse := oracleSubsetWeightedEstimator_transferRiskReal_le P.2 (univ_mem_sourceSubsets m)
  have hsup_le : (insert 0 (Finset.univ : Finset (Fin (m + 1)))).sup'
      (Finset.insert_nonempty 0 Finset.univ) (padBias h) ≤ 1 := by
    refine Finset.sup'_le _ _ fun k _ ↦ ?_
    cases k using Fin.cases with
    | zero => simp [padBias_zero]
    | succ j => rw [padBias_succ]; exact (hh_bnd j).2
  have hsup_nn : 0 ≤ (insert 0 (Finset.univ : Finset (Fin (m + 1)))).sup'
      (Finset.insert_nonempty 0 Finset.univ) (padBias h) := by
    simpa [padBias_zero] using Finset.le_sup' (padBias h)
      (Finset.mem_insert_self 0 (Finset.univ : Finset (Fin (m + 1))))
  have hterm_le : oracleRateTerm d m h n_vec τ Finset.univ ≤
      (d : ℝ) * τ ^ 2 / ((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) + 1 := by
    rw [oracleRateTerm_def, hsum_n]
    have hsq : ((insert 0 (Finset.univ : Finset (Fin (m + 1)))).sup'
        (Finset.insert_nonempty 0 Finset.univ) (padBias h)) ^ 2 ≤ 1 := by
      nlinarith [pow_le_pow_left₀ hsup_nn hsup_le 2]
    linarith
  have hr_ge : (d : ℝ) * τ ^ 2 / ((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) ≤ oracleRate d m h n_vec τ :=
    hsum_n ▸ oracleRate_ge_allPooled d m h hn_all τ
  have h1_le : 1 ≤ (((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) / ((d : ℝ) * τ ^ 2)) *
      oracleRate d m h n_vec τ := by
    calc (1 : ℝ) = (((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) / ((d : ℝ) * τ ^ 2)) *
          ((d : ℝ) * τ ^ 2 / ((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ))) := by
          field_simp [hN_pos.ne', hd_pos.ne', hτ.ne']
      _ ≤ (((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) / ((d : ℝ) * τ ^ 2)) *
          oracleRate d m h n_vec τ := by gcongr
  have hcomb : oracleRateTerm d m h n_vec τ Finset.univ ≤
      (1 + ((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) / ((d : ℝ) * τ ^ 2)) *
        oracleRate d m h n_vec τ := by
    calc oracleRateTerm d m h n_vec τ Finset.univ
        ≤ (d : ℝ) * τ ^ 2 / ((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) + 1 := hterm_le
      _ ≤ oracleRate d m h n_vec τ +
          (((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) / ((d : ℝ) * τ ^ 2)) *
            oracleRate d m h n_vec τ := add_le_add hr_ge h1_le
      _ = (1 + ((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) / ((d : ℝ) * τ ^ 2)) *
          oracleRate d m h n_vec τ := by ring
  exact hmse.trans ((mul_le_mul_of_nonneg_left hcomb (by positivity)).trans_eq (by ring))

/-- **All-pooled intrinsic cost upper bound**: `intrinsicCost d m (unitCubeBiasClass m) n_vec τ Cτ`
is bounded above by `max (4 * Cτ) 1 * (1 + (n₀ + m * n_src) / (d * τ ^ 2))`. -/
theorem allPooled_adaptationCost_unitCube_le {d m n₀ n_src : ℕ} (hd : 1 ≤ d) (hn₀ : 1 ≤ n₀)
    (hn_src : 1 ≤ n_src) {τ : ℝ} (hτ : 0 < τ) (Cτ : ℝ) :
    let n_vec : Fin (m + 1) → ℕ := Fin.cases n₀ (fun _ : Fin m ↦ n_src)
    intrinsicCost d m (unitCubeBiasClass m) n_vec τ Cτ ≤
      ENNReal.ofReal
        (max (4 * Cτ) 1 * (1 + ((n₀ : ℝ) + (m : ℝ) * (n_src : ℝ)) / ((d : ℝ) * τ ^ 2))) := by
  intro n_vec
  exact (intrinsicCost_le (measurable_oracleSubsetWeightedEstimator n_vec Finset.univ)).trans
    (allPooled_estimator_adaptationCost_le hd hn₀ hn_src hτ Cτ)

/-- **Large-$\tau$ counterexample**: at `d = 1`, `m = 2`, `n₀ = 1`,
`Cτ = 1`, and `τ = √(1 + 2 * n_src)`, the intrinsic adaptation cost over `[0, 1]^2` is at most
`8` for every `n_src ≥ 1`. -/
theorem fixedM_large_tau_counterexample {n_src : ℕ} (hn_src : 1 ≤ n_src) :
    intrinsicCost 1 2 (unitCubeBiasClass 2) (Fin.cases 1 (fun _ : Fin 2 ↦ n_src))
        (Real.sqrt (1 + 2 * (n_src : ℝ))) 1 ≤
      ENNReal.ofReal 8 := by
  have hpos : 0 < 1 + 2 * (n_src : ℝ) := by positivity
  have hτ_pos : 0 < Real.sqrt (1 + 2 * (n_src : ℝ)) := Real.sqrt_pos.mpr hpos
  refine (allPooled_adaptationCost_unitCube_le le_rfl le_rfl hn_src hτ_pos 1).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [Real.sq_sqrt hpos.le]
  have hmax : max (4 * (1 : ℝ)) 1 = 4 := by norm_num
  have heq : ((1 : ℕ) + (2 : ℕ) * (n_src : ℝ)) / ((1 : ℕ) * (1 + 2 * (n_src : ℝ))) = 1 := by
    simp only [Nat.cast_one, Nat.cast_ofNat, one_mul]
    exact div_self hpos.ne'
  rw [hmax, heq]
  norm_num

/-- **Necessity of bounding $\tau / \sqrt{n_0}$ in Theorem 6**: no universal
constant `c_L > 0` can satisfy `c_L * max (n_src / (d * n₀)) 1 ≤ intrinsicCost d 2
(unitCubeBiasClass 2) (Fin.cases n₀ (fun _ ↦ n_src)) τ Cτ` uniformly over all `τ > 0` and
`Cτ ≥ 1 / 2` without the target-noise bound `τ ≤ 2 * √n₀` (or `d * τ ^ 2 / n₀ ≤ 1`). -/
theorem fixedM_refutes_unconditional_lower_bound :
    ¬ ∃ c_L : ℝ, 0 < c_L ∧
      ∀ (d n₀ n_src : ℕ), 1 ≤ d → 1 ≤ n₀ → 1 ≤ n_src → ∀ (τ Cτ : ℝ), 0 < τ → 1 / 2 ≤ Cτ →
        ENNReal.ofReal (c_L * max ((n_src : ℝ) / ((d : ℝ) * (n₀ : ℝ))) 1) ≤
          intrinsicCost d 2 (unitCubeBiasClass 2)
            (Fin.cases n₀ (fun _ : Fin 2 ↦ n_src)) τ Cτ := by
  rintro ⟨c_L, hc_L, hbound⟩
  let n_src : ℕ := Nat.ceil (16 / c_L) + 1
  have hn_src : 1 ≤ n_src := Nat.le_add_left 1 _
  let τ : ℝ := Real.sqrt (1 + 2 * (n_src : ℝ))
  have hτ_pos : 0 < τ := Real.sqrt_pos.mpr (by positivity)
  have hlow := (hbound 1 1 n_src le_rfl le_rfl hn_src τ 1 hτ_pos (by norm_num)).trans
    (fixedM_large_tau_counterexample hn_src)
  have hns_real : 16 / c_L < (n_src : ℝ) := by
    have hceil : 16 / c_L ≤ (Nat.ceil (16 / c_L) : ℝ) := Nat.le_ceil (16 / c_L)
    push_cast [n_src]
    linarith
  have hprod : 16 < c_L * (n_src : ℝ) := (div_lt_iff₀ hc_L).mp hns_real |>.trans_eq (mul_comm _ _)
  have hmax : max ((n_src : ℝ) / (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ))) 1 = (n_src : ℝ) := by
    simp only [Nat.cast_one, mul_one, div_one]
    exact max_eq_left (by exact_mod_cast hn_src)
  rw [hmax] at hlow
  have hreal : c_L * (n_src : ℝ) ≤ 8 := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hlow
  linarith

/-- **Gaussian non-vacuity witness for Theorem 6**: at `d = 2, m = 2, n₀ = 4,
n_src = 16, τ = 1, Cτ = 1`, all hypotheses of `intrinsicCost_fixed_m_two_sided` (together with
`d * τ ^ 2 / n₀ ≤ 1`) hold jointly with a concrete product Gaussian distribution
`P ∈ transferClass 2 2 h n_vec 1 1` and heterogeneous biases `h = ![1 / 4, 1 / 2]`. -/
theorem fixedM_adaptation_gaussian_witness :
    let h : Fin 2 → ℝ := ![1 / 4, 1 / 2]
    let n_vec : Fin 3 → ℕ := Fin.cases 4 (fun _ : Fin 2 ↦ 16)
    let θ : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![0, EuclideanSpace.single 0 (1 / 4 : ℝ), EuclideanSpace.single 1 (1 / 2 : ℝ)]
    let P : Measure (Fin 3 → EuclideanSpace ℝ (Fin 2)) :=
      Measure.pi fun k ↦ multivariateGaussian (θ k)
        (((1 : ℝ) ^ 2 / (n_vec k : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (1 ≤ 2 ∧ 2 ≤ 2 ∧ 1 ≤ 4 ∧ 1 ≤ 16 ∧ (0 : ℝ) < 1 ∧ (1 / 2 : ℝ) ≤ 1 ∧
      (1 : ℝ) ≤ 2 * Real.sqrt ((4 : ℕ) : ℝ) ∧
      (2 : ℝ) * (1 : ℝ) ^ 2 / (4 : ℝ) ≤ 1) ∧
      h ∈ unitCubeBiasClass 2 ∧ θ ∈ biasBall 2 2 h ∧
      P ∈ transferClass 2 2 h n_vec 1 1 ∧ targetMean P = 0 ∧
      ENNReal.ofReal (1 / 80 : ℝ) ≤ intrinsicCost 2 2 (unitCubeBiasClass 2) n_vec 1 1 ∧
      intrinsicCost 2 2 (unitCubeBiasClass 2) n_vec 1 1 ≤
        ENNReal.ofReal (8 * unsplitCostConst 1) := by
  intro h n_vec θ P
  have hh : h ∈ unitCubeBiasClass 2 := by
    rw [mem_unitCubeBiasClass_iff]; intro k; fin_cases k <;> norm_num [h]
  have hθ : θ ∈ biasBall 2 2 h := by
    rw [mem_biasBall_iff]; intro k; fin_cases k <;> simp [θ, h, PiLp.norm_single]
  have hn : ∀ k : Fin 3, 1 ≤ n_vec k := fun k ↦ by fin_cases k <;> decide
  have hP : P ∈ transferClass 2 2 h n_vec 1 1 :=
    multivariateGaussian_pi_mem_transferClass hθ zero_lt_one (by norm_num) hn
  have hmean : targetMean P = 0 := by
    rw [targetMean_pi_gaussian]; rfl
  have hsqrt4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have htwo := intrinsicCost_fixed_m_two_sided (d := 2) (m := 2) (n₀ := 4) (n_src := 16)
    (τ := 1) (Cτ := 1) (by decide) (by decide) (by decide) (by decide) zero_lt_one (by norm_num)
    (by rw [hsqrt4]; norm_num)
  dsimp only at htwo
  have hlow : ENNReal.ofReal (1 / 80 : ℝ) ≤ intrinsicCost 2 2 (unitCubeBiasClass 2) n_vec 1 1 := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans htwo.1
    norm_num
  have hup : intrinsicCost 2 2 (unitCubeBiasClass 2) n_vec 1 1 ≤
      ENNReal.ofReal (8 * unsplitCostConst 1) := by
    refine htwo.2.trans (ENNReal.ofReal_le_ofReal ?_)
    norm_num
    linarith
  exact ⟨⟨by decide, by decide, by decide, by decide, zero_lt_one, by norm_num,
    by rw [hsqrt4]; norm_num, by norm_num⟩, hh, hθ, hP, hmean, hlow, hup⟩

end LargeTauAndWitness

end Papers.arxiv_2605_09471

end
