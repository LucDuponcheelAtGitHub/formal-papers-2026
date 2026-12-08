module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Germain, Joonhyun La, Angeliki
   Menegaki, "A review on the kinetic theory of oscillator chains", arXiv:2606.01358 (v1),
   https://arxiv.org/abs/2606.01358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01358.Prerequisites.Analysis.PDE.PhononBoltzmann
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2606_01358.DenominatorMinusBounds
public import Papers.arxiv_2606_01358.HydrodynamicIdentities
public import Papers.arxiv_2606_01358.LinearizedDuhamel
public import Papers.arxiv_2606_01358.LinearizedOperator
public import Papers.arxiv_2606_01358.RayleighJeansMoments
public import Papers.arxiv_2606_01358.WeightedCollisionBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2606_01358.CollisionalInvariants
import Papers.arxiv_2606_01358.KineticWaveProperties
import Papers.arxiv_2606_01358.LinearizedOperatorL2
import Papers.arxiv_2606_01358.LocalWellPosedness
import Papers.arxiv_2606_01358.WeightedKernelOperators

/-!
# Nonlinear Perturbation Expansion, Conservation Laws, and Bounds

Formalizes the perturbation operator algebraic decomposition, quadratic source discrepancy,
conservation laws, and weighted $L^\infty$ bounds of Section 8.5 (`arXiv:2606.01358v1`, lines
3233–3327, 3385–3390) around a strictly positive Rayleigh–Jeans equilibrium
$\mathfrak{f}_{\beta,\gamma}$ under standard Lean axioms:

* Exact quadratic and cubic operators `fputPerturbQuad`, `fputPerturbCubic`, the six-monomial
  integral formula (`fputPerturbQuad_eq_integral`), and the full perturbation expansion
  (`fputCollisionOp_rayleighJeans_perturbation`).
* **Quadratic Perturbation Counterexample** (`counterexample_printed_fputPerturbQuad`): for all
  $\beta,\gamma>0$, at $g \equiv 1$ and $\xi_0 = \pi$, `fputPerturbQuad` vanishes while
  `fputPerturbQuadPrinted` is strictly negative.
* Extension of weak symmetrization and phonon mass/energy conservation to
  $\omega^{-1/2} L^\infty(\mathbb{T})$, yielding orthogonality to $\ker L$.
* Weighted $L^\infty$ bounds, interpolation (`weightedLinftyNorm_neg_one_third_le`), and local
  Lipschitz estimates for `fputPerturbQuad` and `fputPerturbCubic`.
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory PhononBoltzmann NormedSpace
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2606_01358

private abbrev T := AddCircle (2 * Real.pi)
local notation "μB" => brillouinMeasure
local instance instFactTwoPiPosPert : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance instFactOneLeTwoPert : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-! ### 0. Shared Measurability and Weighted Trilinear Estimates -/

section SharedHelpers

private lemma measurable_fputResonantMap_uncurry_pert :
    Measurable (Function.uncurry fputResonantMap) :=
  measurable_uncurry_fputResonantMap

private lemma measurable_fputFourthFreq_uncurry_pert :
    Measurable (Function.uncurry fputFourthFreq) :=
  (show Function.uncurry fputFourthFreq = Function.uncurry fputResonantMap ∘ Prod.swap from
    funext fun p ↦ fputFourthFreq_eq_swap p.1 p.2) ▸
    measurable_fputResonantMap_uncurry_pert.comp measurable_swap

private lemma qmp_fputFourthFreq_pert :
    QuasiMeasurePreserving (Function.uncurry fputFourthFreq) (Measure.prod μB μB) μB :=
  (show Function.uncurry fputFourthFreq = Function.uncurry fputResonantMap ∘ Prod.swap from
    funext fun p ↦ fputFourthFreq_eq_swap p.1 p.2) ▸
    quasiMeasurePreserving_fputResonantMap.comp
      Measure.measurePreserving_swap.quasiMeasurePreserving

private lemma measurable_fputResonantWeight_uncurry_pert :
    Measurable (Function.uncurry fputResonantWeight) := by
  have h1 : Measurable fun p : T × T ↦ toIcoTwoPi p.1 / 2 :=
    (measurable_toIcoTwoPi.comp measurable_fst).div_const 2
  have h2 : Measurable fun p : T × T ↦ toIcoTwoPi p.2 / 2 :=
    (measurable_toIcoTwoPi.comp measurable_snd).div_const 2
  have hD : Measurable (Function.uncurry fputDenominatorPlus) := by
    rw [show Function.uncurry fputDenominatorPlus = fun p : T × T ↦
        (Real.cos (toIcoTwoPi p.1 / 2) + Real.cos (toIcoTwoPi p.2 / 2)) ^ 2 +
          4 * Real.sin (toIcoTwoPi p.1 / 2) * Real.sin (toIcoTwoPi p.2 / 2) from
      funext fun ⟨_, _⟩ ↦ fputDenominatorPlus_def _ _]; fun_prop
  have hm0 := measurable_fputDispersion.comp (measurable_fst : Measurable (Prod.fst : T × T → T))
  have hm2 := measurable_fputDispersion.comp (measurable_snd : Measurable (Prod.snd : T × T → T))
  have hm1 := measurable_fputDispersion.comp measurable_fputResonantMap_uncurry_pert
  have hm3 := measurable_fputDispersion.comp measurable_fputFourthFreq_uncurry_pert
  have hmF := Real.continuous_sqrt.measurable.comp hD
  change Measurable fun p : T × T ↦ fputResonantWeight p.1 p.2
  simp_rw [fputResonantWeight_def]; fun_prop

private lemma fputResonantWeight_le_half_sqrt (ξ₀ ξ₂ : T) :
    fputResonantWeight ξ₀ ξ₂ ≤
      (1 / 2 : ℝ) * fputDispersion ξ₀ ^ (1 / 2 : ℝ) * fputDispersion ξ₂ ^ (1 / 2 : ℝ) *
        fputDispersion (fputResonantMap ξ₀ ξ₂) * fputDispersion (fputFourthFreq ξ₀ ξ₂) := by
  set ω₀ := fputDispersion ξ₀; set ω₁ := fputDispersion (fputResonantMap ξ₀ ξ₂)
  set ω₂ := fputDispersion ξ₂; set ω₃ := fputDispersion (fputFourthFreq ξ₀ ξ₂)
  have h0 : 0 ≤ ω₀ := fputDispersion_nonneg _; have h1 : 0 ≤ ω₁ := fputDispersion_nonneg _
  have h2 : 0 ≤ ω₂ := fputDispersion_nonneg _; have h3 : 0 ≤ ω₃ := fputDispersion_nonneg _
  rcases eq_or_lt_of_le h0 with h00 | h0p
  · rw [fputResonantWeight_def, show fputDispersion ξ₀ = 0 from h00.symm]
    simp only [zero_mul, zero_div]; positivity
  rcases eq_or_lt_of_le h2 with h20 | h2p
  · rw [fputResonantWeight_def, show fputDispersion ξ₂ = 0 from h20.symm]
    simp only [mul_zero, zero_mul, zero_div]; positivity
  have hden := two_mul_sqrt_disp_le_sqrt_fputDenominatorPlus ξ₀ ξ₂
  rw [fputResonantWeight_def, div_le_iff₀ ((mul_pos zero_lt_two
    (Real.sqrt_pos.2 (mul_pos h0p h2p))).trans_le hden)]
  have hhalf : ω₀ ^ (1 / 2 : ℝ) * ω₂ ^ (1 / 2 : ℝ) * Real.sqrt (ω₀ * ω₂) = ω₀ * ω₂ := by
    rw [Real.sqrt_eq_rpow, Real.mul_rpow h0 h2,
      show ω₀ ^ (1 / 2 : ℝ) * ω₂ ^ (1 / 2 : ℝ) * (ω₀ ^ (1 / 2 : ℝ) * ω₂ ^ (1 / 2 : ℝ)) =
        (ω₀ ^ (1 / 2 : ℝ) * ω₀ ^ (1 / 2 : ℝ)) * (ω₂ ^ (1 / 2 : ℝ) * ω₂ ^ (1 / 2 : ℝ)) by ring,
      ← Real.rpow_add h0p, ← Real.rpow_add h2p]; norm_num
  calc ω₀ * ω₁ * ω₂ * ω₃
      = ((1 / 2 : ℝ) * ω₀ ^ (1 / 2 : ℝ) * ω₂ ^ (1 / 2 : ℝ) * ω₁ * ω₃) *
          (2 * Real.sqrt (ω₀ * ω₂)) := by linear_combination (ω₁ * ω₃) * hhalf.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)

private lemma aestronglyMeasurable_trilinear_prod {f₁ f₂ f₃ : T → ℝ}
    (hf₁ : AEStronglyMeasurable f₁ μB) (hf₂ : AEStronglyMeasurable f₂ μB)
    (hf₃ : AEStronglyMeasurable f₃ μB) :
    AEStronglyMeasurable (Function.uncurry (fputCollisionTrilinearIntegrand f₁ f₂ f₃))
      (Measure.prod μB μB) := by
  have h1 := measurable_fputResonantMap_uncurry_pert
  have h3 := measurable_fputFourthFreq_uncurry_pert
  have hW := measurable_fputResonantWeight_uncurry_pert
  set m₁ := hf₁.mk; set m₂ := hf₂.mk; set m₃ := hf₃.mk
  have hm_mk : Measurable (Function.uncurry (fputCollisionTrilinearIntegrand m₁ m₂ m₃)) := by
    have hm1 := hf₁.stronglyMeasurable_mk.measurable
    have hm2 := hf₂.stronglyMeasurable_mk.measurable
    have hm3 := hf₃.stronglyMeasurable_mk.measurable
    rw [show Function.uncurry (fputCollisionTrilinearIntegrand m₁ m₂ m₃) =
        fun p : T × T ↦ Function.uncurry fputResonantWeight p *
          (m₁ (Function.uncurry fputResonantMap p) * m₂ p.2 * m₃ (Function.uncurry fputFourthFreq p)
            + m₁ p.1 * m₂ p.2 * m₃ (Function.uncurry fputFourthFreq p)
            - m₁ p.1 * m₂ (Function.uncurry fputResonantMap p) * m₃ p.2
            - m₁ p.1 * m₂ (Function.uncurry fputResonantMap p) *
              m₃ (Function.uncurry fputFourthFreq p)) from
      funext fun p ↦ by
        rw [Function.uncurry_apply_pair, fputCollisionTrilinearIntegrand_def,
          Function.uncurry_apply_pair, fputResonantWeight_def]; rfl]; fun_prop
  refine hm_mk.aestronglyMeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf₁.ae_eq_mk.symm,
    Measure.quasiMeasurePreserving_snd.ae hf₂.ae_eq_mk.symm,
    Measure.quasiMeasurePreserving_snd.ae hf₃.ae_eq_mk.symm,
    quasiMeasurePreserving_fputResonantMap.ae hf₁.ae_eq_mk.symm,
    quasiMeasurePreserving_fputResonantMap.ae hf₂.ae_eq_mk.symm,
    qmp_fputFourthFreq_pert.ae hf₃.ae_eq_mk.symm] with p a0 b2 c2 a1 b1 c3
  simp only [Function.uncurry] at a1 b1 c3 ⊢
  rw [fputCollisionTrilinearIntegrand_def, fputCollisionTrilinearIntegrand_def]
  dsimp only [m₁, m₂, m₃]; rw [a0, b2, c2, a1, b1, c3]

private lemma ae_prod_trilinear_integrand_bounds {u v w : T → ℝ}
    (hu : MemWeightedLinfty (-(1 / 2 : ℝ)) u) (hv : MemWeightedLinfty (-(1 / 2 : ℝ)) v)
    (hw : MemWeightedLinfty (-(1 / 2 : ℝ)) w) :
    let M := weightedLinftyNorm (-(1 / 2 : ℝ)) u * weightedLinftyNorm (-(1 / 2 : ℝ)) v *
      weightedLinftyNorm (-(1 / 2 : ℝ)) w
    ∀ᵐ p : T × T ∂(Measure.prod μB μB),
      |fputCollisionTrilinearIntegrand u v w p.1 p.2| ≤ 2 * M ∧
      |fputCollisionTrilinearIntegrand u v w p.1 p.2| ≤
        4 * M * fputDispersion p.1 ^ (1 / 2 : ℝ) * fputDispersion p.2 ^ (-(1 / 2 : ℝ)) := by
  set Mu := weightedLinftyNorm (-(1 / 2 : ℝ)) u; set Mv := weightedLinftyNorm (-(1 / 2 : ℝ)) v
  set Mw := weightedLinftyNorm (-(1 / 2 : ℝ)) w; set M := Mu * Mv * Mw
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (weightedLinftyNorm_nonneg _ _)
    (weightedLinftyNorm_nonneg _ _)) (weightedLinftyNorm_nonneg _ _)
  have hbu := ae_abs_le_weightedLinftyNorm_mul_rpow hu
  have hbv := ae_abs_le_weightedLinftyNorm_mul_rpow hv
  have hbw := ae_abs_le_weightedLinftyNorm_mul_rpow hw
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_fputDispersion_pos,
    Measure.quasiMeasurePreserving_snd.ae ae_fputDispersion_pos,
    quasiMeasurePreserving_fputResonantMap.ae ae_fputDispersion_pos,
    qmp_fputFourthFreq_pert.ae ae_fputDispersion_pos,
    Measure.quasiMeasurePreserving_fst.ae hbu, quasiMeasurePreserving_fputResonantMap.ae hbu,
    Measure.quasiMeasurePreserving_snd.ae hbv, quasiMeasurePreserving_fputResonantMap.ae hbv,
    Measure.quasiMeasurePreserving_snd.ae hbw, qmp_fputFourthFreq_pert.ae hbw]
    with p h0 h2 h1 h3 u0 u1 v2 v1 w2 w3
  dsimp only [Function.uncurry] at h1 h3 u1 v1 w3
  set ω₀ := fputDispersion p.1; set ω₁ := fputDispersion (fputResonantMap p.1 p.2)
  set ω₂ := fputDispersion p.2; set ω₃ := fputDispersion (fputFourthFreq p.1 p.2)
  set P := ω₀ ^ (-(1 / 2 : ℝ)) * ω₁ ^ (-(1 / 2 : ℝ)) * ω₂ ^ (-(1 / 2 : ℝ)) * ω₃ ^ (-(1 / 2 : ℝ))
  have hge1 : ∀ {ξ : T}, 0 < fputDispersion ξ → 1 ≤ fputDispersion ξ ^ (-(1 / 2 : ℝ)) := by
    intro ξ hξ
    simpa using Real.rpow_le_rpow_of_exponent_ge hξ (fputDispersion_le_one ξ)
      (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  have h3le : ∀ {a b d e1 e2 e3 e4 : ℝ}, |a| ≤ Mu * e1 → |b| ≤ Mv * e2 → |d| ≤ Mw * e3 →
      1 ≤ e4 → 0 ≤ e1 → 0 ≤ e2 → 0 ≤ e3 → e1 * e2 * e3 * e4 = P → |a * b * d| ≤ M * P := by
    intro a b d e1 e2 e3 e4 ha hb hd he4 h1' h2' h3' hP
    calc |a * b * d| = |a| * |b| * |d| := by rw [abs_mul, abs_mul]
      _ ≤ (Mu * e1) * (Mv * e2) * (Mw * e3) :=
          mul_le_mul (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)) hd
            (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans ha) ((abs_nonneg _).trans hb))
      _ = M * (e1 * e2 * e3) * 1 := by dsimp only [M]; ring
      _ ≤ M * (e1 * e2 * e3) * e4 := mul_le_mul_of_nonneg_left he4 (by positivity)
      _ = M * P := by rw [← hP]; ring
  set t1 := u (fputResonantMap p.1 p.2) * v p.2 * w (fputFourthFreq p.1 p.2)
  set t2 := u p.1 * v p.2 * w (fputFourthFreq p.1 p.2)
  set t3 := u p.1 * v (fputResonantMap p.1 p.2) * w p.2
  set t4 := u p.1 * v (fputResonantMap p.1 p.2) * w (fputFourthFreq p.1 p.2)
  have hbr : |t1 + t2 - t3 - t4| ≤ 4 * M * P := by
    have ht1 := h3le u1 v2 w3 (hge1 h0) (by positivity) (by positivity) (by positivity) (by ring)
    have ht2 := h3le u0 v2 w3 (hge1 h1) (by positivity) (by positivity) (by positivity) (by ring)
    have ht3 := h3le u0 v1 w2 (hge1 h3) (by positivity) (by positivity) (by positivity) (by ring)
    have ht4 := h3le u0 v1 w3 (hge1 h2) (by positivity) (by positivity) (by positivity) (by ring)
    linarith [abs_sub (t1 + t2 - t3) t4, abs_sub (t1 + t2) t3, abs_add_le t1 t2]
  have hcan : ∀ {ω : ℝ}, 0 < ω → ω ^ (1 / 2 : ℝ) * ω ^ (-(1 / 2 : ℝ)) = 1 := fun hω ↦ by
    rw [← Real.rpow_add hω, add_neg_cancel, Real.rpow_zero]
  have hred : ∀ {ω : ℝ}, 0 < ω → ω * ω ^ (-(1 / 2 : ℝ)) = ω ^ (1 / 2 : ℝ) := fun {ω} hω ↦ by
    rw [show ω * ω ^ (-(1 / 2 : ℝ)) = ω ^ (1 : ℝ) * ω ^ (-(1 / 2 : ℝ)) by rw [Real.rpow_one],
      ← Real.rpow_add hω]; norm_num
  have hWP : fputResonantWeight p.1 p.2 * P ≤ (1 / 2 : ℝ) * ω₁ ^ (1 / 2 : ℝ) * ω₃ ^ (1 / 2 : ℝ) :=
    calc fputResonantWeight p.1 p.2 * P
        ≤ ((1 / 2 : ℝ) * ω₀ ^ (1 / 2 : ℝ) * ω₂ ^ (1 / 2 : ℝ) * ω₁ * ω₃) * P :=
          mul_le_mul_of_nonneg_right (fputResonantWeight_le_half_sqrt p.1 p.2) (by positivity)
      _ = (1 / 2 : ℝ) * (ω₀ ^ (1 / 2 : ℝ) * ω₀ ^ (-(1 / 2 : ℝ))) *
            (ω₂ ^ (1 / 2 : ℝ) * ω₂ ^ (-(1 / 2 : ℝ))) * (ω₁ * ω₁ ^ (-(1 / 2 : ℝ))) *
            (ω₃ * ω₃ ^ (-(1 / 2 : ℝ))) := by dsimp only [P]; ring
      _ = (1 / 2 : ℝ) * ω₁ ^ (1 / 2 : ℝ) * ω₃ ^ (1 / 2 : ℝ) := by
          rw [hcan h0, hcan h2, hred h1, hred h3, mul_one, mul_one]
  have hcore : |fputCollisionTrilinearIntegrand u v w p.1 p.2| ≤
      2 * M * (ω₁ ^ (1 / 2 : ℝ) * ω₃ ^ (1 / 2 : ℝ)) := by
    rw [fputCollisionTrilinearIntegrand_def]; dsimp only
    rw [← fputResonantWeight_def p.1 p.2, abs_mul, abs_of_nonneg (fputResonantWeight_nonneg _ _)]
    have h1' : fputResonantWeight p.1 p.2 * |t1 + t2 - t3 - t4| ≤
        4 * M * (fputResonantWeight p.1 p.2 * P) := by
      linarith [mul_le_mul_of_nonneg_left hbr (fputResonantWeight_nonneg p.1 p.2)]
    exact h1'.trans ((mul_le_mul_of_nonneg_left hWP (by positivity)).trans_eq (by ring))
  have h13_le : ω₁ ^ (1 / 2 : ℝ) * ω₃ ^ (1 / 2 : ℝ) ≤ 1 :=
    (mul_le_mul (Real.rpow_le_one h1.le (fputDispersion_le_one _) (by norm_num))
      (Real.rpow_le_one h3.le (fputDispersion_le_one _) (by norm_num))
      (by positivity) zero_le_one).trans_eq (mul_one 1)
  have htriple : ω₁ ^ (1 / 2 : ℝ) * ω₃ ^ (1 / 2 : ℝ) ≤
      2 * ω₀ ^ (1 / 2 : ℝ) * ω₂ ^ (-(1 / 2 : ℝ)) := by
    have ht := Real.rpow_le_rpow (by positivity) (fputDispersion_triple_le p.1 p.2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Real.mul_rpow (by positivity) h3.le, Real.mul_rpow h1.le h2.le,
      Real.mul_rpow (by norm_num) h0.le, h4] at ht
    calc ω₁ ^ (1 / 2 : ℝ) * ω₃ ^ (1 / 2 : ℝ)
        = (ω₁ ^ (1 / 2 : ℝ) * ω₂ ^ (1 / 2 : ℝ) * ω₃ ^ (1 / 2 : ℝ)) * ω₂ ^ (-(1 / 2 : ℝ)) := by
            linear_combination -(ω₁ ^ (1 / 2 : ℝ) * ω₃ ^ (1 / 2 : ℝ)) * hcan h2
      _ ≤ (2 * ω₀ ^ (1 / 2 : ℝ)) * ω₂ ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right ht (by positivity)
  exact ⟨hcore.trans ((mul_le_mul_of_nonneg_left h13_le (by positivity)).trans_eq (mul_one _)),
    hcore.trans ((mul_le_mul_of_nonneg_left htriple (by positivity)).trans_eq (by ring))⟩

private lemma integrable_trilinear_prod_of_memWeightedLinfty {f₁ f₂ f₃ : T → ℝ}
    (hf₁ : MemWeightedLinfty (-(1 / 2 : ℝ)) f₁) (hf₂ : MemWeightedLinfty (-(1 / 2 : ℝ)) f₂)
    (hf₃ : MemWeightedLinfty (-(1 / 2 : ℝ)) f₃) :
    Integrable (Function.uncurry (fputCollisionTrilinearIntegrand f₁ f₂ f₃))
      (Measure.prod μB μB) :=
  (integrable_const _).mono'
    (aestronglyMeasurable_trilinear_prod ((memWeightedLinfty_iff _ _).mp hf₁).1
      ((memWeightedLinfty_iff _ _).mp hf₂).1 ((memWeightedLinfty_iff _ _).mp hf₃).1)
    ((ae_prod_trilinear_integrand_bounds hf₁ hf₂ hf₃).mono fun _ hp ↦ by
      simpa only [Function.uncurry, Real.norm_eq_abs] using hp.1)

private lemma integrable_trilinear_slice_ae {f₁ f₂ f₃ : T → ℝ}
    (hf₁ : MemWeightedLinfty (-(1 / 2 : ℝ)) f₁) (hf₂ : MemWeightedLinfty (-(1 / 2 : ℝ)) f₂)
    (hf₃ : MemWeightedLinfty (-(1 / 2 : ℝ)) f₃) :
    ∀ᵐ ξ₀ ∂μB, Integrable (fputCollisionTrilinearIntegrand f₁ f₂ f₃ ξ₀) μB :=
  (integrable_trilinear_prod_of_memWeightedLinfty hf₁ hf₂ hf₃).prod_right_ae

private lemma integral_inv_sqrt_disp_pos :
    0 < ∫ ξ : T, fputDispersion ξ ^ (-(1 / 2 : ℝ)) ∂μB := by
  have hi := integrable_fputDispersion_rpow (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
  refine Real.two_pi_pos.trans_le ?_
  calc (2 * Real.pi : ℝ) = ∫ _ : T, (1 : ℝ) ∂μB := by
        rw [integral_const, smul_eq_mul, mul_one, measureReal_def, brillouinMeasure_univ,
          ENNReal.toReal_ofReal Real.two_pi_pos.le]
    _ ≤ ∫ ξ : T, fputDispersion ξ ^ (-(1 / 2 : ℝ)) ∂μB :=
        integral_mono_ae (integrable_const 1) hi (ae_fputDispersion_pos.mono fun ξ hpos ↦ by
          simpa using Real.rpow_le_rpow_of_exponent_ge hpos (fputDispersion_le_one ξ)
            (by norm_num : -(1 / 2 : ℝ) ≤ 0))

private lemma fputCollisionTrilinear_weighted_half_bound {u v w : T → ℝ}
    (hu : MemWeightedLinfty (-(1 / 2 : ℝ)) u) (hv : MemWeightedLinfty (-(1 / 2 : ℝ)) v)
    (hw : MemWeightedLinfty (-(1 / 2 : ℝ)) w) :
    MemWeightedLinfty (1 / 2 : ℝ) (fputCollisionTrilinear u v w) ∧
      weightedLinftyNorm (1 / 2 : ℝ) (fputCollisionTrilinear u v w) ≤
        4 * (∫ ξ : T, fputDispersion ξ ^ (-(1 / 2 : ℝ)) ∂μB) *
          weightedLinftyNorm (-(1 / 2 : ℝ)) u * weightedLinftyNorm (-(1 / 2 : ℝ)) v *
          weightedLinftyNorm (-(1 / 2 : ℝ)) w := by
  set M := weightedLinftyNorm (-(1 / 2 : ℝ)) u * weightedLinftyNorm (-(1 / 2 : ℝ)) v *
    weightedLinftyNorm (-(1 / 2 : ℝ)) w
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (weightedLinftyNorm_nonneg _ _)
    (weightedLinftyNorm_nonneg _ _)) (weightedLinftyNorm_nonneg _ _)
  have hI_int := integrable_fputDispersion_rpow (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
  have hI_pos := integral_inv_sqrt_disp_pos
  have hmp := aestronglyMeasurable_trilinear_prod ((memWeightedLinfty_iff _ _).mp hu).1
    ((memWeightedLinfty_iff _ _).mp hv).1 ((memWeightedLinfty_iff _ _).mp hw).1
  have hm : AEStronglyMeasurable (fputCollisionTrilinear u v w) μB :=
    (funext (fputCollisionTrilinear_def u v w)).symm ▸ hmp.integral_prod_right'
  have hbd := weightedLinftyNorm_le_of_ae_bound (α := 1 / 2) hm
    (show 0 ≤ 4 * M * ∫ ξ : T, fputDispersion ξ ^ (-(1 / 2 : ℝ)) ∂μB by positivity) ?_
  · exact ⟨hbd.1, hbd.2.trans_eq (by dsimp only [M]; ring)⟩
  · filter_upwards [Measure.ae_ae_of_ae_prod (ae_prod_trilinear_integrand_bounds hu hv hw),
      integrable_trilinear_slice_ae hu hv hw] with ξ₀ hslice hi
    rw [fputCollisionTrilinear_def]
    have hn := norm_integral_le_integral_norm (μ := μB) (fputCollisionTrilinearIntegrand u v w ξ₀)
    simp only [Real.norm_eq_abs] at hn
    exact hn.trans ((integral_mono_ae hi.abs (hI_int.const_mul _)
      (hslice.mono fun _ h ↦ h.2)).trans_eq (by rw [integral_const_mul]; ring))

private lemma memWeightedLinfty_one : MemWeightedLinfty 0 (fun _ : T ↦ (1 : ℝ)) := by
  simpa only [Real.rpow_zero] using (memWeightedLinfty_fputDispersion_rpow 0).1

private lemma memWeightedLinfty_continuous_mul {α : ℝ} {φ g : T → ℝ} (hφ : Continuous φ)
    {M : ℝ} (hM : 0 ≤ M) (hφM : ∀ ξ, |φ ξ| ≤ M) (hg : MemWeightedLinfty α g) :
    MemWeightedLinfty α (fun ξ ↦ φ ξ * g ξ) ∧
      weightedLinftyNorm α (fun ξ ↦ φ ξ * g ξ) ≤ M * weightedLinftyNorm α g := by
  refine weightedLinftyNorm_le_of_ae_bound
    (hφ.measurable.aestronglyMeasurable.mul ((memWeightedLinfty_iff _ _).mp hg).1)
    (mul_nonneg hM (weightedLinftyNorm_nonneg α g)) ?_
  filter_upwards [ae_abs_le_weightedLinftyNorm_mul_rpow hg] with ξ hξ
  rw [abs_mul]; exact (mul_le_mul (hφM ξ) hξ (abs_nonneg _) hM).trans_eq (by ring)

private lemma memWeightedLinfty_rayleighJeans_mul_bound {α β γ C : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) (hC : 0 ≤ C)
    (hhi : ∀ ξ, rayleighJeans fputDispersion β γ ξ ≤ C) {g : T → ℝ} (hg : MemWeightedLinfty α g) :
    MemWeightedLinfty α (fun ξ ↦ rayleighJeans fputDispersion β γ ξ * g ξ) ∧
      weightedLinftyNorm α (fun ξ ↦ rayleighJeans fputDispersion β γ ξ * g ξ) ≤
        C * weightedLinftyNorm α g :=
  memWeightedLinfty_continuous_mul (rayleighJeans_fput_continuous hpos) hC
    (fun ξ ↦ by rw [abs_of_pos (rayleighJeans_fput_pos hpos ξ)]; exact hhi ξ) hg

private lemma memWeightedLinfty_rayleighJeans_mul {α β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) {g : T → ℝ} (hg : MemWeightedLinfty α g) :
    MemWeightedLinfty α (fun ξ ↦ rayleighJeans fputDispersion β γ ξ * g ξ) :=
  let ⟨_, _, hc, hle, hbd⟩ := exists_bounds_rayleighJeans_fput hpos
  (memWeightedLinfty_rayleighJeans_mul_bound hpos (hc.le.trans hle) (fun ξ ↦ (hbd ξ).2) hg).1

private lemma memWeightedLinfty_inv_rayleighJeans_mul_bound {α β γ c : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) (hc : 0 < c)
    (hlo : ∀ ξ, c ≤ rayleighJeans fputDispersion β γ ξ) {g : T → ℝ} (hg : MemWeightedLinfty α g) :
    MemWeightedLinfty α (fun ξ ↦ (rayleighJeans fputDispersion β γ ξ)⁻¹ * g ξ) ∧
      weightedLinftyNorm α (fun ξ ↦ (rayleighJeans fputDispersion β γ ξ)⁻¹ * g ξ) ≤
        c⁻¹ * weightedLinftyNorm α g :=
  memWeightedLinfty_continuous_mul (φ := fun ξ ↦ (rayleighJeans fputDispersion β γ ξ)⁻¹)
    ((rayleighJeans_fput_continuous hpos).inv₀ fun ξ ↦ (rayleighJeans_fput_pos hpos ξ).ne')
    (inv_nonneg.2 hc.le) (fun ξ ↦ by
      rw [abs_of_pos (inv_pos.2 (rayleighJeans_fput_pos hpos ξ))]; exact inv_anti₀ hc (hlo ξ)) hg

private lemma memWeightedLinfty_inv_rayleighJeans_mul {α β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) {g : T → ℝ} (hg : MemWeightedLinfty α g) :
    MemWeightedLinfty α (fun ξ ↦ (rayleighJeans fputDispersion β γ ξ)⁻¹ * g ξ) :=
  let ⟨_, _, hc, _, hbd⟩ := exists_bounds_rayleighJeans_fput hpos
  (memWeightedLinfty_inv_rayleighJeans_mul_bound hpos hc (fun ξ ↦ (hbd ξ).1) hg).1

private lemma integral_add3 {f₁ f₂ f₃ : T → ℝ} (h₁ : Integrable f₁ μB) (h₂ : Integrable f₂ μB)
    (h₃ : Integrable f₃ μB) :
    ∫ ξ, (f₁ ξ + f₂ ξ + f₃ ξ) ∂μB = (∫ ξ, f₁ ξ ∂μB) + (∫ ξ, f₂ ξ ∂μB) + ∫ ξ, f₃ ξ ∂μB := by
  rw [integral_add (show Integrable (fun ξ ↦ f₁ ξ + f₂ ξ) μB from h₁.add h₂) h₃, integral_add h₁ h₂]

end SharedHelpers

/-! ### 1. Exact Quadratic & Cubic Perturbation Operators and Full Expansion -/

section PerturbationExpansion

/-- Exact quadratic perturbation operator $\mathcal{Q}_{\mathrm{exact}}(g)$ obtained by expanding
$\mathfrak{f}_{\beta,\gamma}^{-1}\mathcal{C}(\mathfrak{f}_{\beta,\gamma}(1+g))$. -/
def fputPerturbQuad (β γ : ℝ) (g : AddCircle (2 * Real.pi) → ℝ)
    (ξ₀ : AddCircle (2 * Real.pi)) : ℝ :=
  let f := rayleighJeans fputDispersion β γ; let fg := fun ξ ↦ f ξ * g ξ
  (f ξ₀)⁻¹ * (fputCollisionTrilinear f fg fg ξ₀ + fputCollisionTrilinear fg f fg ξ₀ +
    fputCollisionTrilinear fg fg f ξ₀)

theorem fputPerturbQuad_def (β γ : ℝ) (g : AddCircle (2 * Real.pi) → ℝ)
    (ξ₀ : AddCircle (2 * Real.pi)) :
    fputPerturbQuad β γ g ξ₀ =
      (rayleighJeans fputDispersion β γ ξ₀)⁻¹ *
        (fputCollisionTrilinear (rayleighJeans fputDispersion β γ)
            (fun ξ ↦ rayleighJeans fputDispersion β γ ξ * g ξ)
            (fun ξ ↦ rayleighJeans fputDispersion β γ ξ * g ξ) ξ₀ +
          fputCollisionTrilinear (fun ξ ↦ rayleighJeans fputDispersion β γ ξ * g ξ)
            (rayleighJeans fputDispersion β γ)
            (fun ξ ↦ rayleighJeans fputDispersion β γ ξ * g ξ) ξ₀ +
          fputCollisionTrilinear (fun ξ ↦ rayleighJeans fputDispersion β γ ξ * g ξ)
            (fun ξ ↦ rayleighJeans fputDispersion β γ ξ * g ξ)
            (rayleighJeans fputDispersion β γ) ξ₀) := by rfl

@[simp, grind =] theorem fputPerturbQuad_zero (β γ : ℝ) : fputPerturbQuad β γ 0 = 0 := by
  ext ξ₀; rw [fputPerturbQuad_def, Pi.zero_apply]
  simp only [Pi.zero_apply, mul_zero, fputCollisionTrilinear_def,
    fputCollisionTrilinearIntegrand_def, zero_mul, add_zero, sub_zero, integral_zero]

/-- Exact cubic perturbation operator $\mathcal{C}_{\mathrm{exact}}(g) =
\mathfrak{f}_{\beta,\gamma}^{-1}\mathcal{C}(\mathfrak{f}_{\beta,\gamma} g)$. -/
def fputPerturbCubic (β γ : ℝ) (g : AddCircle (2 * Real.pi) → ℝ)
    (ξ₀ : AddCircle (2 * Real.pi)) : ℝ :=
  (rayleighJeans fputDispersion β γ ξ₀)⁻¹ *
    fputCollisionOp (fun ξ ↦ rayleighJeans fputDispersion β γ ξ * g ξ) ξ₀

theorem fputPerturbCubic_def (β γ : ℝ) (g : AddCircle (2 * Real.pi) → ℝ)
    (ξ₀ : AddCircle (2 * Real.pi)) :
    fputPerturbCubic β γ g ξ₀ =
      (rayleighJeans fputDispersion β γ ξ₀)⁻¹ *
        fputCollisionOp (fun ξ ↦ rayleighJeans fputDispersion β γ ξ * g ξ) ξ₀ := by rfl

@[simp, grind =] theorem fputPerturbCubic_zero (β γ : ℝ) : fputPerturbCubic β γ 0 = 0 := by
  ext ξ₀
  rw [fputPerturbCubic_def, Pi.zero_apply,
    show (fun ξ ↦ rayleighJeans fputDispersion β γ ξ * (0 : T → ℝ) ξ) = 0 by ext ξ; simp,
    fputCollisionOp_zero, Pi.zero_apply, mul_zero]

/-- Almost-everywhere congruence of `fputPerturbQuad`. -/
theorem fputPerturbQuad_congr_ae (β γ : ℝ) {g₁ g₂ : AddCircle (2 * Real.pi) → ℝ}
    (hg : g₁ =ᵐ[brillouinMeasure] g₂) :
    fputPerturbQuad β γ g₁ =ᵐ[brillouinMeasure] fputPerturbQuad β γ g₂ := by
  have hfg := hg.mono fun ξ hξ ↦ congrArg (rayleighJeans fputDispersion β γ ξ * ·) hξ
  filter_upwards [fputCollisionTrilinear_congr_ae EventuallyEq.rfl hfg hfg,
    fputCollisionTrilinear_congr_ae hfg EventuallyEq.rfl hfg,
    fputCollisionTrilinear_congr_ae hfg hfg EventuallyEq.rfl] with ξ₀ h1 h2 h3
  rw [fputPerturbQuad_def, fputPerturbQuad_def, h1, h2, h3]

/-- Almost-everywhere congruence of `fputPerturbCubic`. -/
theorem fputPerturbCubic_congr_ae (β γ : ℝ) {g₁ g₂ : AddCircle (2 * Real.pi) → ℝ}
    (hg : g₁ =ᵐ[brillouinMeasure] g₂) :
    fputPerturbCubic β γ g₁ =ᵐ[brillouinMeasure] fputPerturbCubic β γ g₂ := by
  have hfg := hg.mono fun ξ hξ ↦ congrArg (rayleighJeans fputDispersion β γ ξ * ·) hξ
  filter_upwards [fputCollisionOp_congr_ae hfg] with ξ₀ h0
  rw [fputPerturbCubic_def, fputPerturbCubic_def, h0]

/-- The exact quadratic perturbation operator vanishes identically on the constant perturbation
$g \equiv 1$. -/
theorem fputPerturbQuad_const_one {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    (ξ₀ : AddCircle (2 * Real.pi)) :
    fputPerturbQuad β γ (fun _ ↦ (1 : ℝ)) ξ₀ = 0 := by
  rw [fputPerturbQuad_def, show (fun ξ ↦ rayleighJeans fputDispersion β γ ξ * (1 : ℝ)) =
      rayleighJeans fputDispersion β γ from funext fun _ ↦ mul_one _,
    fputCollisionTrilinear_diag, fputCollisionOp_rayleighJeans_eq_zero hpos]
  simp

/-- Pointwise algebraic identity decomposing the sum of the three quadratic trilinear integrands
into all six quadratic monomials $g_i g_j$ ($0 \le i < j \le 3$). -/
theorem fputPerturbQuad_integrand_eq (β γ : ℝ) (g : AddCircle (2 * Real.pi) → ℝ)
    (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    let f := rayleighJeans fputDispersion β γ; let fg := fun ξ ↦ f ξ * g ξ
    let ξ₁ := fputResonantMap ξ₀ ξ₂; let ξ₃ := fputFourthFreq ξ₀ ξ₂
    fputCollisionTrilinearIntegrand f fg fg ξ₀ ξ₂ +
      fputCollisionTrilinearIntegrand fg f fg ξ₀ ξ₂ +
      fputCollisionTrilinearIntegrand fg fg f ξ₀ ξ₂ =
      fputResonantWeight ξ₀ ξ₂ *
        (f ξ₁ * f ξ₂ * f ξ₃ * (g ξ₂ * g ξ₃ + g ξ₁ * g ξ₃ + g ξ₁ * g ξ₂) +
          f ξ₀ * f ξ₂ * f ξ₃ * (g ξ₂ * g ξ₃ + g ξ₀ * g ξ₃ + g ξ₀ * g ξ₂) -
          f ξ₀ * f ξ₁ * f ξ₃ * (g ξ₁ * g ξ₃ + g ξ₀ * g ξ₃ + g ξ₀ * g ξ₁) -
          f ξ₀ * f ξ₁ * f ξ₂ * (g ξ₁ * g ξ₂ + g ξ₀ * g ξ₂ + g ξ₀ * g ξ₁)) := by
  dsimp only
  rw [fputCollisionTrilinearIntegrand_def, fputCollisionTrilinearIntegrand_def,
    fputCollisionTrilinearIntegrand_def, fputResonantWeight_def]; ring

/-- Explicit six-monomial integral representation of `fputPerturbQuad` for
$g \in \omega^{-1/2} L^\infty(\mathbb{T})$. -/
theorem fputPerturbQuad_eq_integral {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    {g : AddCircle (2 * Real.pi) → ℝ} (hg : MemWeightedLinfty (-(1 / 2 : ℝ)) g) :
    fputPerturbQuad β γ g =ᵐ[brillouinMeasure] fun ξ₀ ↦
      let f := rayleighJeans fputDispersion β γ
      (f ξ₀)⁻¹ * ∫ ξ₂, fputResonantWeight ξ₀ ξ₂ *
        let ξ₁ := fputResonantMap ξ₀ ξ₂; let ξ₃ := fputFourthFreq ξ₀ ξ₂
        (f ξ₁ * f ξ₂ * f ξ₃ * (g ξ₂ * g ξ₃ + g ξ₁ * g ξ₃ + g ξ₁ * g ξ₂) +
          f ξ₀ * f ξ₂ * f ξ₃ * (g ξ₂ * g ξ₃ + g ξ₀ * g ξ₃ + g ξ₀ * g ξ₂) -
          f ξ₀ * f ξ₁ * f ξ₃ * (g ξ₁ * g ξ₃ + g ξ₀ * g ξ₃ + g ξ₀ * g ξ₁) -
          f ξ₀ * f ξ₁ * f ξ₂ * (g ξ₁ * g ξ₂ + g ξ₀ * g ξ₂ + g ξ₀ * g ξ₁))
        ∂brillouinMeasure := by
  set f := rayleighJeans fputDispersion β γ; set fg : T → ℝ := fun ξ ↦ f ξ * g ξ
  have hf := memWeightedLinfty_rayleighJeans hpos (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  have hfg := memWeightedLinfty_rayleighJeans_mul hpos hg
  filter_upwards [integrable_trilinear_slice_ae hf hfg hfg,
    integrable_trilinear_slice_ae hfg hf hfg,
    integrable_trilinear_slice_ae hfg hfg hf] with ξ₀ h1 h2 h3
  rw [fputPerturbQuad_def]
  change (f ξ₀)⁻¹ * (fputCollisionTrilinear f fg fg ξ₀ + fputCollisionTrilinear fg f fg ξ₀ +
    fputCollisionTrilinear fg fg f ξ₀) = _
  rw [fputCollisionTrilinear_def, fputCollisionTrilinear_def, fputCollisionTrilinear_def,
    ← integral_add3 h1 h2 h3]
  exact congrArg ((f ξ₀)⁻¹ * ·) (integral_congr_ae (Eventually.of_forall
    (fputPerturbQuad_integrand_eq β γ g ξ₀)))

/-- Exact nonlinear perturbation expansion
$\mathfrak{f}_{\beta,\gamma}^{-1}\mathcal{C}(\mathfrak{f}_{\beta,\gamma}(1+g)) =
L g + \mathcal{Q}_{\mathrm{exact}}(g) + \mathcal{C}_{\mathrm{exact}}(g)$ almost everywhere for
$g \in \omega^{-1/2} L^\infty(\mathbb{T})$. -/
theorem fputCollisionOp_rayleighJeans_perturbation {β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) {g : AddCircle (2 * Real.pi) → ℝ}
    (hg : MemWeightedLinfty (-(1 / 2 : ℝ)) g) :
    (fun ξ₀ ↦ (rayleighJeans fputDispersion β γ ξ₀)⁻¹ *
        fputCollisionOp (fun ξ ↦ rayleighJeans fputDispersion β γ ξ * (1 + g ξ)) ξ₀)
      =ᵐ[brillouinMeasure]
    fun ξ₀ ↦ fputLinearizedOp β γ g ξ₀ + fputPerturbQuad β γ g ξ₀ +
      fputPerturbCubic β γ g ξ₀ := by
  set f := rayleighJeans fputDispersion β γ; set fg : T → ℝ := fun ξ ↦ f ξ * g ξ
  have hf := memWeightedLinfty_rayleighJeans hpos (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  have hfg := memWeightedLinfty_rayleighJeans_mul hpos hg
  filter_upwards [integrable_trilinear_slice_ae hf hf hf, integrable_trilinear_slice_ae hfg hf hf,
    integrable_trilinear_slice_ae hf hfg hf, integrable_trilinear_slice_ae hf hf hfg,
    integrable_trilinear_slice_ae hf hfg hfg, integrable_trilinear_slice_ae hfg hf hfg,
    integrable_trilinear_slice_ae hfg hfg hf, integrable_trilinear_slice_ae hfg hfg hfg]
    with ξ₀ h000 h100 h010 h001 h011 h101 h110 h111
  set i0 := fputCollisionTrilinearIntegrand f f f ξ₀
  set iL : T → ℝ := fun ξ₂ ↦ fputCollisionTrilinearIntegrand fg f f ξ₀ ξ₂ +
    fputCollisionTrilinearIntegrand f fg f ξ₀ ξ₂ + fputCollisionTrilinearIntegrand f f fg ξ₀ ξ₂
  set iQ : T → ℝ := fun ξ₂ ↦ fputCollisionTrilinearIntegrand f fg fg ξ₀ ξ₂ +
    fputCollisionTrilinearIntegrand fg f fg ξ₀ ξ₂ + fputCollisionTrilinearIntegrand fg fg f ξ₀ ξ₂
  set iC := fputCollisionTrilinearIntegrand fg fg fg ξ₀
  have hL : Integrable iL μB := (h100.add h010).add h001
  have hQ : Integrable iQ μB := (h011.add h101).add h110
  have hlin : fputLinearizedOp β γ g ξ₀ = (f ξ₀)⁻¹ * ∫ ξ₂, iL ξ₂ ∂μB := by
    rw [fputLinearizedOp_def, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall
      (fputLinearizedIntegrand_eq_sum_trilinear hpos g ξ₀))
  have h0_eq : ∫ ξ₂, i0 ξ₂ ∂μB = 0 := by
    rw [show ∫ ξ₂, i0 ξ₂ ∂μB = fputCollisionTrilinear f f f ξ₀ from
        (fputCollisionTrilinear_def f f f ξ₀).symm,
      fputCollisionTrilinear_diag, fputCollisionOp_rayleighJeans_eq_zero hpos]; rfl
  have hsum : fputCollisionOp (fun ξ ↦ f ξ * (1 + g ξ)) ξ₀ =
      ((∫ ξ₂, i0 ξ₂ ∂μB) + ∫ ξ₂, iL ξ₂ ∂μB) + (∫ ξ₂, iQ ξ₂ ∂μB) + ∫ ξ₂, iC ξ₂ ∂μB := by
    have hint_sum : ∫ ξ₂, fputCollisionIntegrand (fun ξ ↦ f ξ * (1 + g ξ)) ξ₀ ξ₂ ∂μB =
        ∫ ξ₂, (i0 ξ₂ + iL ξ₂ + iQ ξ₂ + iC ξ₂) ∂μB :=
      integral_congr_ae (Eventually.of_forall fun ξ₂ ↦ by
        simp only [fputCollisionIntegrand_def]
        dsimp only [i0, iL, iQ, iC, fg]
        simp only [fputCollisionTrilinearIntegrand_def]; ring)
    calc fputCollisionOp (fun ξ ↦ f ξ * (1 + g ξ)) ξ₀
        = ∫ ξ₂, (i0 ξ₂ + iL ξ₂ + iQ ξ₂ + iC ξ₂) ∂μB := by
          rw [fputCollisionOp_def, hint_sum]
      _ = ∫ ξ₂, (i0 ξ₂ + iL ξ₂) ∂μB + ∫ ξ₂, iQ ξ₂ ∂μB + ∫ ξ₂, iC ξ₂ ∂μB :=
          integral_add3 (h000.add hL) hQ h111
      _ = ((∫ ξ₂, i0 ξ₂ ∂μB) + ∫ ξ₂, iL ξ₂ ∂μB) + (∫ ξ₂, iQ ξ₂ ∂μB) + ∫ ξ₂, iC ξ₂ ∂μB := by
          rw [integral_add h000 hL]
  have hQ_eq : ∫ ξ₂, iQ ξ₂ ∂μB = fputCollisionTrilinear f fg fg ξ₀ +
      fputCollisionTrilinear fg f fg ξ₀ + fputCollisionTrilinear fg fg f ξ₀ := by
    have h1 := integral_add3 h011 h101 h110
    simpa only [iQ, fputCollisionTrilinear_def] using h1
  have hC_eq : ∫ ξ₂, iC ξ₂ ∂μB = fputCollisionOp fg ξ₀ := by
    rw [← fputCollisionTrilinear_diag fg, fputCollisionTrilinear_def]
  rw [hsum, h0_eq, zero_add, hQ_eq, hC_eq, hlin, fputPerturbQuad_def, fputPerturbCubic_def]
  dsimp only [f, fg]; ring

end PerturbationExpansion

/-! ### 2. Counterexample to the Printed Quadratic Term (line 3239) -/

section QuadraticPerturbationDiscrepancy

/-- Printed two-term quadratic operator from Section 8.5 (`arXiv:2606.01358v1`, line 3239), which
omits the cross-monomials and $\mathfrak{f}$ weights of `fputPerturbQuad`. -/
def fputPerturbQuadPrinted (β γ : ℝ) (g : AddCircle (2 * Real.pi) → ℝ)
    (ξ₀ : AddCircle (2 * Real.pi)) : ℝ :=
  (2 / rayleighJeans fputDispersion β γ ξ₀) *
    ∫ ξ₂, fputResonantWeight ξ₀ ξ₂ *
      (rayleighJeans fputDispersion β γ ξ₂ *
          rayleighJeans fputDispersion β γ (fputFourthFreq ξ₀ ξ₂) *
          g ξ₂ * g (fputFourthFreq ξ₀ ξ₂) -
        rayleighJeans fputDispersion β γ ξ₀ *
          rayleighJeans fputDispersion β γ (fputResonantMap ξ₀ ξ₂) *
          g ξ₀ * g (fputResonantMap ξ₀ ξ₂)) ∂brillouinMeasure

theorem fputPerturbQuadPrinted_def (β γ : ℝ) (g : AddCircle (2 * Real.pi) → ℝ)
    (ξ₀ : AddCircle (2 * Real.pi)) :
    fputPerturbQuadPrinted β γ g ξ₀ =
      (2 / rayleighJeans fputDispersion β γ ξ₀) *
        ∫ ξ₂, fputResonantWeight ξ₀ ξ₂ *
          (rayleighJeans fputDispersion β γ ξ₂ *
              rayleighJeans fputDispersion β γ (fputFourthFreq ξ₀ ξ₂) *
              g ξ₂ * g (fputFourthFreq ξ₀ ξ₂) -
            rayleighJeans fputDispersion β γ ξ₀ *
              rayleighJeans fputDispersion β γ (fputResonantMap ξ₀ ξ₂) *
              g ξ₀ * g (fputResonantMap ξ₀ ξ₂)) ∂brillouinMeasure := by rfl

/-- **Quadratic Perturbation Counterexample** (`arXiv:2606.01358v1`, Section 8.5, line 3239): for
every $\beta > 0$ and $\gamma > 0$, at the constant perturbation $g \equiv 1$ and $\xi_0 = \pi$,
the exact quadratic operator `fputPerturbQuad` vanishes identically while the printed two-term
expression `fputPerturbQuadPrinted` is strictly negative. -/
theorem counterexample_printed_fputPerturbQuad {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    fputPerturbQuad β γ (fun _ ↦ (1 : ℝ)) (Real.pi : AddCircle (2 * Real.pi)) = 0 ∧
      fputPerturbQuadPrinted β γ (fun _ ↦ (1 : ℝ)) (Real.pi : AddCircle (2 * Real.pi)) < 0 := by
  have hpos : ∀ ξ : T, 0 < β * fputDispersion ξ + γ :=
    fun ξ ↦ add_pos_of_nonneg_of_pos (mul_nonneg hβ.le (fputDispersion_nonneg ξ)) hγ
  refine ⟨fputPerturbQuad_const_one hpos (Real.pi : T), ?_⟩
  set ξ₀ : T := (Real.pi : T); set f := rayleighJeans fputDispersion β γ
  have hω₀ : fputDispersion ξ₀ = 1 := fputDispersion_pi
  rw [fputPerturbQuadPrinted_def]
  refine mul_neg_of_pos_of_neg (div_pos zero_lt_two (rayleighJeans_fput_pos hpos ξ₀)) ?_
  set H : T → ℝ := fun ξ₂ ↦ fputResonantWeight ξ₀ ξ₂ *
    (f ξ₂ * f (fputFourthFreq ξ₀ ξ₂) * 1 * 1 - f ξ₀ * f (fputResonantMap ξ₀ ξ₂) * 1 * 1)
  change ∫ ξ₂, H ξ₂ ∂μB < 0
  have hH_eq : ∀ ξ₂ : T, -H ξ₂ = fputResonantWeight ξ₀ ξ₂ *
      (β ^ 2 * (1 - fputDispersion ξ₂) * (1 - fputDispersion (fputFourthFreq ξ₀ ξ₂)) *
        (f ξ₀ * f (fputResonantMap ξ₀ ξ₂) * f ξ₂ * f (fputFourthFreq ξ₀ ξ₂))) := fun ξ₂ ↦ by
    set ω₁ := fputDispersion (fputResonantMap ξ₀ ξ₂)
    set ω₂ := fputDispersion ξ₂; set ω₃ := fputDispersion (fputFourthFreq ξ₀ ξ₂)
    have hcons : 1 + ω₁ = ω₂ + ω₃ := hω₀ ▸ fputResonantMap_energy_conservation ξ₀ ξ₂
    set d₀ := β * 1 + γ; set d₁ := β * ω₁ + γ; set d₂ := β * ω₂ + γ; set d₃ := β * ω₃ + γ
    have h0 : d₀ ≠ 0 := (hω₀ ▸ hpos ξ₀).ne'; have h1 : d₁ ≠ 0 := (hpos _).ne'
    have h2 : d₂ ≠ 0 := (hpos _).ne'; have h3 : d₃ ≠ 0 := (hpos _).ne'
    have hnum : d₀ * d₁ - d₂ * d₃ = -(β ^ 2 * (1 - ω₂) * (1 - ω₃)) := by
      dsimp only [d₀, d₁, d₂, d₃]; linear_combination (β ^ 2 + β * γ) * hcons
    dsimp only [H, f]
    rw [mul_one, mul_one, mul_one, mul_one, rayleighJeans_def, rayleighJeans_def,
      rayleighJeans_def, rayleighJeans_def, hω₀,
      show d₂⁻¹ * d₃⁻¹ - d₀⁻¹ * d₁⁻¹ =
          (d₀ * d₁ - d₂ * d₃) * (d₀⁻¹ * d₁⁻¹ * d₂⁻¹ * d₃⁻¹) by field_simp [h0, h1, h2, h3], hnum]
    ring
  have hneg_nn : ∀ ξ₂ : T, 0 ≤ -H ξ₂ := fun ξ₂ ↦ by
    rw [hH_eq ξ₂]
    have := fputResonantWeight_nonneg ξ₀ ξ₂; have := sub_nonneg.2 (fputDispersion_le_one ξ₂)
    have := sub_nonneg.2 (fputDispersion_le_one (fputFourthFreq ξ₀ ξ₂))
    have := (rayleighJeans_fput_pos hpos ξ₀).le; have := (rayleighJeans_fput_pos hpos ξ₂).le
    have := (rayleighJeans_fput_pos hpos (fputResonantMap ξ₀ ξ₂)).le
    have := (rayleighJeans_fput_pos hpos (fputFourthFreq ξ₀ ξ₂)).le; positivity
  have hH_int : Integrable H μB := by
    obtain ⟨_, C, hC0, hCle, hbd⟩ := exists_bounds_rayleighJeans_fput hpos
    have hC : 0 ≤ C := hC0.le.trans hCle
    have hmk : Measurable fun ξ₂ : T ↦ (ξ₀, ξ₂) := (measurable_const (a := ξ₀)).prodMk measurable_id
    have hm1 := measurable_fputResonantMap_uncurry_pert.comp hmk
    have hm3 := measurable_fputFourthFreq_uncurry_pert.comp hmk
    have hmW := measurable_fputResonantWeight_uncurry_pert.comp hmk
    have hmf := (rayleighJeans_fput_continuous hpos).measurable
    have hmH : Measurable H := by dsimp only [H]; fun_prop
    refine (integrable_const (2 * C ^ 2)).mono' hmH.aestronglyMeasurable
      (Eventually.of_forall fun ξ₂ ↦ ?_)
    have hmul : ∀ a b, |f a * f b| ≤ C ^ 2 := fun a b ↦ by
      rw [abs_mul, sq]
      exact mul_le_mul (by rw [abs_of_pos (rayleighJeans_fput_pos hpos a)]; exact (hbd a).2)
        (by rw [abs_of_pos (rayleighJeans_fput_pos hpos b)]; exact (hbd b).2) (abs_nonneg _) hC
    rw [Real.norm_eq_abs]; dsimp only [H]
    rw [mul_one, mul_one, mul_one, mul_one, abs_mul,
      abs_of_nonneg (fputResonantWeight_nonneg ξ₀ ξ₂)]
    have hdiff : |f ξ₂ * f (fputFourthFreq ξ₀ ξ₂) - f ξ₀ * f (fputResonantMap ξ₀ ξ₂)| ≤ 2 * C ^ 2 :=
      (abs_sub _ _).trans (by
        linarith [hmul ξ₂ (fputFourthFreq ξ₀ ξ₂), hmul ξ₀ (fputResonantMap ξ₀ ξ₂)])
    exact (mul_le_mul (fputResonantWeight_def ξ₀ ξ₂ ▸ (fputWeight_le ξ₀ ξ₂).2) hdiff
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  set S : Set T := toIcoTwoPi ⁻¹' Ioo 0 Real.pi
  have hS_pos : 0 < μB S := by
    rw [← lintegral_indicator_one (measurable_toIcoTwoPi measurableSet_Ioo),
      lintegral_brillouinMeasure_eq_setLIntegral_Ioo _ 0, zero_add]
    refine (ENNReal.ofReal_pos.2 Real.pi_pos).trans_le ?_
    calc ENNReal.ofReal Real.pi = ∫⁻ _ in Ioo (0 : ℝ) Real.pi, (1 : ℝ≥0∞) ∂volume := by
          rw [setLIntegral_one, Real.volume_Ioo, sub_zero]
      _ ≤ ∫⁻ x in Ioo (0 : ℝ) Real.pi, S.indicator (1 : T → ℝ≥0∞) (x : T) ∂volume :=
          setLIntegral_mono' measurableSet_Ioo fun x hx ↦ by
            rw [indicator_of_mem (show (x : T) ∈ S from by
              simpa [S, toIcoTwoPi_coe_of_mem ⟨hx.1.le, by linarith [Real.pi_pos, hx.2]⟩] using hx),
              Pi.one_apply]
      _ ≤ _ := lintegral_mono_set (Ioo_subset_Ioo_right (by linarith [Real.pi_pos]))
  have hstrict : ∀ ξ₂ ∈ S, 0 < -H ξ₂ := fun ξ₂ hx₂ ↦ by
    set x₂ := toIcoTwoPi ξ₂; rw [hH_eq]
    have hx₀_eq : toIcoTwoPi ξ₀ = Real.pi :=
      toIcoTwoPi_coe_of_mem ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
    have hWpos : 0 < fputResonantWeight ξ₀ ξ₂ := fputResonantWeight_pos
      (fun h ↦ Real.pi_pos.ne' (by simpa [hx₀_eq, toIcoTwoPi_zero] using congrArg toIcoTwoPi h))
      (fun h ↦ hx₂.1.ne' (by simpa [x₂, toIcoTwoPi_zero] using congrArg toIcoTwoPi h))
      (fun h ↦ by have := congrArg toIcoTwoPi h; rw [hx₀_eq] at this; linarith [hx₂.2])
    have hω_lt : ∀ {x : ℝ}, 0 < x → x < Real.pi → fputDispersion (x : T) < 1 := fun h1 h2 ↦ by
      rw [fputDispersion_coe_Ioo ⟨h1, by linarith [Real.pi_pos]⟩, ← Real.sin_pi_div_two]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) le_rfl (by linarith)
    have hb := fputBranchGt_bounds_on_triangle hx₂.1 hx₂.2 (by linarith [Real.pi_pos])
    have h4_eq : fputFourthFreq ξ₀ ξ₂ = ((Real.pi + fputBranchGt Real.pi x₂ - x₂ : ℝ) : T) := by
      have h1 : fputResonantMap ξ₀ ξ₂ = (fputBranchGt Real.pi x₂ : T) := by
        rw [fputResonantMap_def, hx₀_eq, ← fputBranchGt_eq_fputResonantReal hx₂.2.le]
      have hx₂_eq : ξ₂ = (x₂ : T) := (coe_toIcoTwoPi ξ₂).symm
      rw [fputFourthFreq_def, h1]
      conv_lhs => rw [show ξ₀ = (Real.pi : T) from rfl]; rhs; rw [hx₂_eq]
      simp only [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_sub]
    have := sub_pos.2 (coe_toIcoTwoPi ξ₂ ▸ hω_lt hx₂.1 hx₂.2)
    have := sub_pos.2 (h4_eq ▸ hω_lt hb.2.1 hb.2.2)
    have := rayleighJeans_fput_pos hpos ξ₀; have := rayleighJeans_fput_pos hpos ξ₂
    have := rayleighJeans_fput_pos hpos (fputResonantMap ξ₀ ξ₂)
    have := rayleighJeans_fput_pos hpos (fputFourthFreq ξ₀ ξ₂); positivity
  have hneg_pos : 0 < ∫ ξ₂, (-H ξ₂) ∂μB :=
    ((setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hneg_nn)
        hH_int.neg.integrableOn).2
      (hS_pos.trans_le (measure_mono fun ξ₂ hξ₂ ↦ ⟨(hstrict ξ₂ hξ₂).ne', hξ₂⟩))).trans_le
      (setIntegral_le_integral hH_int.neg (Eventually.of_forall hneg_nn))
  rw [integral_neg] at hneg_pos; linarith

end QuadraticPerturbationDiscrepancy

/-! ### 3. Weighted Mass & Energy Conservation and Orthogonality to $\ker L$ -/

section WeightedConservation

/-- Four-way weak symmetrization of `PhononBoltzmann.fputCollisionOp` extended to
$f \in \omega^{-1/2} L^\infty(\mathbb{T})$. -/
theorem integral_mul_fputCollisionOp_of_memWeightedLinfty
    {f φ : AddCircle (2 * Real.pi) → ℝ} (hf : MemWeightedLinfty (-(1 / 2 : ℝ)) f)
    (hφ : Continuous φ) :
    ∫ ξ₀, φ ξ₀ * fputCollisionOp f ξ₀ ∂brillouinMeasure =
      (1 / 4 : ℝ) * ∫ p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi),
        (φ p.1 + φ (fputResonantMap p.1 p.2) - φ p.2 - φ (fputFourthFreq p.1 p.2)) *
          fputCollisionIntegrand f p.1 p.2 ∂(Measure.prod brillouinMeasure brillouinMeasure) := by
  obtain ⟨Mφ, hMφ⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  set Cφ := max Mφ 0; set μ2 := Measure.prod μB μB
  have hCφ : ∀ ξ, |φ ξ| ≤ Cφ := fun ξ ↦ (Real.norm_eq_abs _ ▸ hMφ ξ trivial).trans (le_max_left _ _)
  have hint := (show Function.uncurry (fputCollisionTrilinearIntegrand f f f) =
      Function.uncurry (fputCollisionIntegrand f) from
    funext fun p ↦ fputCollisionTrilinearIntegrand_diag f p.1 p.2) ▸
      integrable_trilinear_prod_of_memWeightedLinfty hf hf hf
  have hI : ∀ {ψ : T × T → ℝ} {C : ℝ}, Measurable ψ → (∀ p, |ψ p| ≤ C) →
      Integrable (fun p : T × T ↦ ψ p * fputCollisionIntegrand f p.1 p.2) μ2 := fun hm hb ↦
    (hint.norm.const_mul _).mono' (hm.aestronglyMeasurable.mul hint.aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hb p) (abs_nonneg _))
  have hI1 := hI (hφ.measurable.comp measurable_fst) fun p ↦ hCφ p.1
  have hI2 := hI (hφ.measurable.comp measurable_snd) fun p ↦ hCφ p.2
  have hIa := hI ((hφ.measurable.comp measurable_fst).sub (hφ.measurable.comp measurable_snd))
    (C := 2 * Cφ) fun p ↦ by
      simp only [Pi.sub_apply, Function.comp_apply]
      exact (abs_sub _ _).trans (by linarith [hCφ p.1, hCφ p.2])
  have hIb := hI ((hφ.measurable.comp measurable_fputResonantMap_uncurry_pert).sub
    (hφ.measurable.comp measurable_fputFourthFreq_uncurry_pert)) (C := 2 * Cφ) fun p ↦ by
      simp only [Pi.sub_apply, Function.comp_apply]
      exact (abs_sub _ _).trans
        (by linarith [hCφ (Function.uncurry fputResonantMap p),
          hCφ (Function.uncurry fputFourthFreq p)])
  have h1 : ∫ ξ₀, φ ξ₀ * fputCollisionOp f ξ₀ ∂μB =
      ∫ p : T × T, φ p.1 * fputCollisionIntegrand f p.1 p.2 ∂μ2 := by
    calc ∫ ξ₀, φ ξ₀ * fputCollisionOp f ξ₀ ∂μB
        = ∫ ξ₀, ∫ ξ₂, φ ξ₀ * fputCollisionIntegrand f ξ₀ ξ₂ ∂μB ∂μB :=
          integral_congr_ae (Eventually.of_forall fun ξ₀ ↦ by
            dsimp only; rw [fputCollisionOp_def, ← integral_const_mul])
      _ = ∫ p : T × T, φ p.1 * fputCollisionIntegrand f p.1 p.2 ∂μ2 :=
          (MeasureTheory.integral_prod _ hI1).symm
  have hsw : ∫ p : T × T, φ p.1 * fputCollisionIntegrand f p.1 p.2 ∂μ2 =
      -∫ p : T × T, φ p.2 * fputCollisionIntegrand f p.1 p.2 ∂μ2 := by
    conv_lhs => rw [← MeasureTheory.integral_prod_swap
      (fun p : T × T ↦ φ p.1 * fputCollisionIntegrand f p.1 p.2)]
    rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun p ↦ by
      dsimp [Prod.swap]; rw [fputCollisionIntegrand_def, fputCollisionIntegrand_def,
        fputFourthFreq_eq_swap p.2 p.1, fputFourthFreq_eq_swap p.1 p.2,
        fputDenominatorPlus_comm p.2 p.1]; ring)
  have hinv : ∫ p : T × T, (φ p.1 - φ p.2) * fputCollisionIntegrand f p.1 p.2 ∂μ2 =
      ∫ p : T × T, (φ (fputResonantMap p.1 p.2) - φ (fputFourthFreq p.1 p.2)) *
        fputCollisionIntegrand f p.1 p.2 ∂μ2 := by
    have hfaesm := ((memWeightedLinfty_iff _ _).mp hf).1
    set fm := hfaesm.mk; have hm_fm := hfaesm.stronglyMeasurable_mk.measurable
    let F : T × T × T × T → ℝ := fun q ↦
      (φ q.1 - φ q.2.2.1) * cubicCollisionBracket fm q.1 q.2.1 q.2.2.1 q.2.2.2
    have hFm : Measurable F := by
      have hmφ := hφ.measurable; dsimp only [F]; simp_rw [cubicCollisionBracket_def]; fun_prop
    have hae_br : ∀ᵐ p : T × T ∂μ2, fputCollisionIntegrand f p.1 p.2 =
        cubicCollisionBracket fm p.1 (fputResonantMap p.1 p.2) p.2 (fputFourthFreq p.1 p.2) *
          (fputDispersion p.1 * fputDispersion (fputResonantMap p.1 p.2) * fputDispersion p.2 *
            fputDispersion (fputFourthFreq p.1 p.2) /
            Real.sqrt (fputDenominatorPlus p.1 p.2)) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hfaesm.ae_eq_mk,
        Measure.quasiMeasurePreserving_snd.ae hfaesm.ae_eq_mk,
        quasiMeasurePreserving_fputResonantMap.ae hfaesm.ae_eq_mk,
        qmp_fputFourthFreq_pert.ae hfaesm.ae_eq_mk] with p h0 h2 h1 h3
      dsimp only [Function.uncurry] at h1 h3
      rw [fputCollisionIntegrand_def, cubicCollisionBracket_def]; dsimp only
      rw [h0, h2, h1, h3]; ring
    exact (integral_congr_ae (hae_br.mono fun p hp ↦ by dsimp only [F]; rw [hp]; ring)).trans
      ((integral_fputWeight_involution hFm).trans (integral_congr_ae (hae_br.mono fun p hp ↦ by
        dsimp only [F]
        rw [hp, cubicCollisionBracket_def, cubicCollisionBracket_def]; ring)).symm)
  have hsub : ∫ p : T × T, (φ p.1 - φ p.2) * fputCollisionIntegrand f p.1 p.2 ∂μ2 =
      (∫ p : T × T, φ p.1 * fputCollisionIntegrand f p.1 p.2 ∂μ2) -
      ∫ p : T × T, φ p.2 * fputCollisionIntegrand f p.1 p.2 ∂μ2 :=
    (integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)).trans (integral_sub hI1 hI2)
  have hadd : ∫ p : T × T, (φ p.1 + φ (fputResonantMap p.1 p.2) - φ p.2 -
        φ (fputFourthFreq p.1 p.2)) * fputCollisionIntegrand f p.1 p.2 ∂μ2 =
      (∫ p : T × T, (φ p.1 - φ p.2) * fputCollisionIntegrand f p.1 p.2 ∂μ2) +
      ∫ p : T × T, (φ (fputResonantMap p.1 p.2) - φ (fputFourthFreq p.1 p.2)) *
        fputCollisionIntegrand f p.1 p.2 ∂μ2 :=
    (integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)).trans (integral_add hIa hIb)
  linarith

/-- Conservation of phonon mass $\int_{\mathbb{T}} \mathcal{C}(f)(\xi)\,\mathrm{d}\xi = 0$ for
$f \in \omega^{-1/2} L^\infty(\mathbb{T})$. -/
theorem phononMass_fputCollisionOp_eq_zero_of_memWeightedLinfty
    {f : AddCircle (2 * Real.pi) → ℝ} (hf : MemWeightedLinfty (-(1 / 2 : ℝ)) f) :
    phononMass (fputCollisionOp f) = 0 := by
  rw [phononMass_def]
  simpa using integral_mul_fputCollisionOp_of_memWeightedLinfty (φ := fun _ ↦ (1 : ℝ)) hf
    continuous_const

/-- Conservation of phonon energy
$\int_{\mathbb{T}} \omega(\xi)\,\mathcal{C}(f)(\xi)\,\mathrm{d}\xi = 0$ for
$f \in \omega^{-1/2} L^\infty(\mathbb{T})$. -/
theorem phononEnergy_fputCollisionOp_eq_zero_of_memWeightedLinfty
    {f : AddCircle (2 * Real.pi) → ℝ} (hf : MemWeightedLinfty (-(1 / 2 : ℝ)) f) :
    phononEnergy fputDispersion (fputCollisionOp f) = 0 := by
  rw [phononEnergy_def,
    integral_mul_fputCollisionOp_of_memWeightedLinfty hf continuous_fputDispersion]
  simp [show ∀ p : T × T, (fputDispersion p.1 + fputDispersion (fputResonantMap p.1 p.2) -
      fputDispersion p.2 - fputDispersion (fputFourthFreq p.1 p.2)) *
      fputCollisionIntegrand f p.1 p.2 = 0 from fun p ↦ by
    rw [show fputDispersion p.1 + fputDispersion (fputResonantMap p.1 p.2) -
        fputDispersion p.2 - fputDispersion (fputFourthFreq p.1 p.2) = 0 by
      linarith [fputResonantMap_energy_conservation p.1 p.2], zero_mul]]

private lemma memWeightedLinfty_zero_perturb_pieces {β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) {g : T → ℝ}
    (hg : MemWeightedLinfty (-(1 / 2 : ℝ)) g) :
    MemWeightedLinfty 0 (fputLinearizedOp β γ g) ∧
      MemWeightedLinfty 0 (fputPerturbQuad β γ g) ∧
      MemWeightedLinfty 0 (fputPerturbCubic β γ g) := by
  set f := rayleighJeans fputDispersion β γ; set fg : T → ℝ := fun ξ ↦ f ξ * g ξ
  have hf := memWeightedLinfty_rayleighJeans hpos (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  have hfg := memWeightedLinfty_rayleighJeans_mul hpos hg
  have h0 : ∀ {u v w : T → ℝ}, MemWeightedLinfty (-(1 / 2 : ℝ)) u →
      MemWeightedLinfty (-(1 / 2 : ℝ)) v → MemWeightedLinfty (-(1 / 2 : ℝ)) w →
      MemWeightedLinfty 0 (fputCollisionTrilinear u v w) :=
    fun hu hv hw ↦ (fputCollisionTrilinear_weighted_half_bound hu hv hw).1.mono (by norm_num)
  have hQ : MemWeightedLinfty 0 (fputPerturbQuad β γ g) := memWeightedLinfty_inv_rayleighJeans_mul
    hpos (((h0 hf hfg hfg).add (h0 hfg hf hfg)).add (h0 hfg hfg hf))
  have hC : MemWeightedLinfty 0 (fputPerturbCubic β γ g) :=
    memWeightedLinfty_inv_rayleighJeans_mul hpos (fputCollisionTrilinear_diag fg ▸ h0 hfg hfg hfg)
  have hf1g : MemWeightedLinfty (-(1 / 2 : ℝ)) (fun ξ ↦ f ξ * (1 + g ξ)) :=
    (show (fun ξ ↦ f ξ * (1 + g ξ)) = f + fg from funext fun _ ↦ by simp [fg, mul_add]) ▸
      hf.add hfg
  refine ⟨(((memWeightedLinfty_inv_rayleighJeans_mul hpos
      (fputCollisionTrilinear_diag _ ▸ h0 hf1g hf1g hf1g)).sub hQ).sub hC).congr_ae ?_, hQ, hC⟩
  filter_upwards [fputCollisionOp_rayleighJeans_perturbation hpos hg] with ξ₀ hξ₀
  simp only [Pi.sub_apply]; linarith

private lemma integral_phi_rayleighJeans_perturb_eq_zero {β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) {g φ : T → ℝ}
    (hg : MemWeightedLinfty (-(1 / 2 : ℝ)) g) (hφc : Continuous φ)
    (hcons : ∀ f : T → ℝ, MemWeightedLinfty (-(1 / 2 : ℝ)) f →
      ∫ ξ, φ ξ * fputCollisionOp f ξ ∂μB = 0) :
    (∫ ξ, φ ξ * rayleighJeans fputDispersion β γ ξ * fputPerturbQuad β γ g ξ ∂μB = 0) ∧
      (∫ ξ, φ ξ * rayleighJeans fputDispersion β γ ξ * fputPerturbCubic β γ g ξ ∂μB = 0) := by
  set f := rayleighJeans fputDispersion β γ
  have hf := memWeightedLinfty_rayleighJeans hpos (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  have hC : ∀ z : T → ℝ, MemWeightedLinfty (-(1 / 2 : ℝ)) z →
      ∫ ξ, φ ξ * f ξ * fputPerturbCubic β γ z ξ ∂μB = 0 := fun z hz ↦ by
    rw [show (fun ξ ↦ φ ξ * f ξ * fputPerturbCubic β γ z ξ) =
        fun ξ ↦ φ ξ * fputCollisionOp (fun ζ ↦ f ζ * z ζ) ξ from funext fun ξ ↦ by
      rw [fputPerturbCubic_def, mul_assoc,
        mul_inv_cancel_left₀ (rayleighJeans_fput_pos hpos ξ).ne']]
    exact hcons _ (memWeightedLinfty_rayleighJeans_mul hpos hz)
  have hint_mul : ∀ h : T → ℝ, MemWeightedLinfty 0 h →
      Integrable (fun ξ ↦ φ ξ * f ξ * h ξ) μB := fun h hh ↦ by
    have hpf := hφc.mul (rayleighJeans_fput_continuous hpos)
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hpf.continuousOn
    refine (integrable_const (max M 0 * weightedLinftyNorm 0 h)).mono'
      (hpf.measurable.aestronglyMeasurable.mul ((memWeightedLinfty_iff _ _).mp hh).1) ?_
    filter_upwards [ae_abs_le_weightedLinftyNorm_mul_rpow hh] with ξ hξ
    rw [Real.rpow_zero, mul_one] at hξ; rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((Real.norm_eq_abs _ ▸ hM ξ trivial).trans (le_max_left _ _))
      hξ (abs_nonneg _) (le_max_right _ _)
  have hsum_zero : ∀ z : T → ℝ, MemWeightedLinfty (-(1 / 2 : ℝ)) z →
      ∫ ξ, φ ξ * f ξ * fputLinearizedOp β γ z ξ ∂μB +
        ∫ ξ, φ ξ * f ξ * fputPerturbQuad β γ z ξ ∂μB = 0 := fun z hz ↦ by
    obtain ⟨hL0, hQ0, hC0⟩ := memWeightedLinfty_zero_perturb_pieces hpos hz
    have h0 := hcons _ ((show (fun ξ ↦ f ξ * (1 + z ξ)) = f + fun ξ ↦ f ξ * z ξ from
      funext fun _ ↦ by simp [mul_add]) ▸ hf.add (memWeightedLinfty_rayleighJeans_mul hpos hz))
    have hae : (fun ξ ↦ φ ξ * fputCollisionOp (fun ζ ↦ f ζ * (1 + z ζ)) ξ) =ᵐ[μB]
        fun ξ ↦ φ ξ * f ξ * fputLinearizedOp β γ z ξ +
          φ ξ * f ξ * fputPerturbQuad β γ z ξ + φ ξ * f ξ * fputPerturbCubic β γ z ξ := by
      filter_upwards [fputCollisionOp_rayleighJeans_perturbation hpos hz] with ξ hξ
      have hmul := congrArg (fun x ↦ φ ξ * f ξ * x) hξ
      rw [mul_assoc (φ ξ) (f ξ), mul_inv_cancel_left₀ (rayleighJeans_fput_pos hpos ξ).ne'] at hmul
      linear_combination hmul
    rw [integral_congr_ae hae, integral_add3 (hint_mul _ hL0) (hint_mul _ hQ0) (hint_mul _ hC0),
      hC z hz, add_zero] at h0; exact h0
  have hplus := hsum_zero g hg; have hminus := hsum_zero (-g) hg.neg
  have hL_int : ∫ ξ, φ ξ * f ξ * fputLinearizedOp β γ (-g) ξ ∂μB =
      -∫ ξ, φ ξ * f ξ * fputLinearizedOp β γ g ξ ∂μB := by
    rw [← integral_neg]; refine integral_congr_ae (Eventually.of_forall fun ξ₀ ↦ ?_)
    have hL : fputLinearizedOp β γ (-g) ξ₀ = -fputLinearizedOp β γ g ξ₀ := by
      rw [fputLinearizedOp_def, fputLinearizedOp_def, ← integral_neg]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
        simp only [fputLinearizedIntegrand_def, Pi.neg_apply]; ring)
    dsimp only; rw [hL, mul_neg]
  have hQ_int : ∫ ξ, φ ξ * f ξ * fputPerturbQuad β γ (-g) ξ ∂μB =
      ∫ ξ, φ ξ * f ξ * fputPerturbQuad β γ g ξ ∂μB := by
    refine integral_congr_ae ?_
    filter_upwards [fputPerturbQuad_eq_integral hpos hg.neg,
      fputPerturbQuad_eq_integral hpos hg] with ξ₀ h1 h2
    rw [h1, h2]; dsimp only
    refine congrArg (φ ξ₀ * f ξ₀ * ·)
      (congrArg ((f ξ₀)⁻¹ * ·) (integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)))
    dsimp only [Pi.neg_apply]; ring
  rw [hL_int, hQ_int] at hminus; exact ⟨by linarith, hC g hg⟩

/-- Mass orthogonality of the quadratic and cubic perturbation terms against
$\mathfrak{f}_{\beta,\gamma}$ for $g \in \omega^{-1/2} L^\infty(\mathbb{T})$. -/
theorem integral_rayleighJeans_mul_perturbNonlinear_eq_zero {β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) {g : AddCircle (2 * Real.pi) → ℝ}
    (hg : MemWeightedLinfty (-(1 / 2 : ℝ)) g) :
    (∫ ξ, rayleighJeans fputDispersion β γ ξ * fputPerturbQuad β γ g ξ ∂brillouinMeasure = 0) ∧
      (∫ ξ, rayleighJeans fputDispersion β γ ξ *
        fputPerturbCubic β γ g ξ ∂brillouinMeasure = 0) := by
  simpa using integral_phi_rayleighJeans_perturb_eq_zero (φ := fun _ ↦ (1 : ℝ)) hpos hg
    continuous_const fun f hf ↦ by
      simpa [phononMass_def] using phononMass_fputCollisionOp_eq_zero_of_memWeightedLinfty hf

/-- Energy orthogonality of the quadratic and cubic perturbation terms against
$\omega \mathfrak{f}_{\beta,\gamma}$ for $g \in \omega^{-1/2} L^\infty(\mathbb{T})$. -/
theorem integral_disp_mul_rayleighJeans_mul_perturbNonlinear_eq_zero {β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) {g : AddCircle (2 * Real.pi) → ℝ}
    (hg : MemWeightedLinfty (-(1 / 2 : ℝ)) g) :
    (∫ ξ, fputDispersion ξ * rayleighJeans fputDispersion β γ ξ *
        fputPerturbQuad β γ g ξ ∂brillouinMeasure = 0) ∧
      (∫ ξ, fputDispersion ξ * rayleighJeans fputDispersion β γ ξ *
        fputPerturbCubic β γ g ξ ∂brillouinMeasure = 0) :=
  integral_phi_rayleighJeans_perturb_eq_zero hpos hg continuous_fputDispersion fun f hf ↦ by
    simpa [phononEnergy_def] using phononEnergy_fputCollisionOp_eq_zero_of_memWeightedLinfty hf

/-- The $L^2(\mathbb{T})$ lifts of `fputPerturbQuad β γ g`, `fputPerturbCubic β γ g`, and their
sum all lie in `(rayleighJeansSpanL2 β γ hpos)ᗮ` for $g \in \omega^{-1/2} L^\infty(\mathbb{T})$. -/
theorem perturbNonlinear_mem_orthogonal_rayleighJeansSpanL2 {β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) {g : AddCircle (2 * Real.pi) → ℝ}
    (hg : MemWeightedLinfty (-(1 / 2 : ℝ)) g) :
    lpTopToTwo (weightedLpLift 0 (fputPerturbQuad β γ g)) ∈ (rayleighJeansSpanL2 β γ hpos)ᗮ ∧
      lpTopToTwo (weightedLpLift 0 (fputPerturbCubic β γ g)) ∈ (rayleighJeansSpanL2 β γ hpos)ᗮ ∧
      lpTopToTwo (weightedLpLift 0 (fputPerturbQuad β γ g + fputPerturbCubic β γ g)) ∈
        (rayleighJeansSpanL2 β γ hpos)ᗮ := by
  obtain ⟨_, hQ0, hC0⟩ := memWeightedLinfty_zero_perturb_pieces hpos hg
  obtain ⟨hMQ, hMC⟩ := integral_rayleighJeans_mul_perturbNonlinear_eq_zero hpos hg
  obtain ⟨hEQ, hEC⟩ := integral_disp_mul_rayleighJeans_mul_perturbNonlinear_eq_zero hpos hg
  have horth : ∀ h : T → ℝ, MemWeightedLinfty 0 h →
      (∫ ξ, rayleighJeans fputDispersion β γ ξ * h ξ ∂μB = 0) →
      (∫ ξ, fputDispersion ξ * rayleighJeans fputDispersion β γ ξ * h ξ ∂μB = 0) →
      lpTopToTwo (weightedLpLift 0 h) ∈ (rayleighJeansSpanL2 β γ hpos)ᗮ := fun h hh hM hE ↦ by
    rw [Submodule.mem_orthogonal]; intro z hz
    obtain ⟨a, b, rfl⟩ := mem_rayleighJeansSpanL2_iff.mp hz
    have hcoe : (lpTopToTwo (weightedLpLift 0 h) : T → ℝ) =ᵐ[μB] h := by
      filter_upwards [lpTopToTwo_coeFn (weightedLpLift 0 h), coeFn_weightedLpLift hh] with ξ h1 h2
      rw [h1, h2, neg_zero, Real.rpow_zero, one_mul]
    have hi : ∀ (v : Lp ℝ 2 μB) (φ : T → ℝ), (v : T → ℝ) =ᵐ[μB] φ →
        (∫ ξ, φ ξ * h ξ ∂μB = 0) → ⟪v, lpTopToTwo (weightedLpLift 0 h)⟫_ℝ = 0 :=
      fun v φ hv h0 ↦ by
        rw [MeasureTheory.L2.inner_def]
        refine (integral_congr_ae ?_).trans h0
        filter_upwards [hv, hcoe] with ξ h1 h2
        rw [RCLike.inner_apply, conj_trivial, h1, h2, mul_comm]
    rw [inner_add_left, inner_smul_left, inner_smul_left,
      hi _ _ (rayleighJeansL2_coeFn β γ hpos) hM,
      hi _ _ (dispMulRayleighJeansL2_coeFn β γ hpos) hE]; simp
  have hQ_orth := horth _ hQ0 hMQ hEQ; have hC_orth := horth _ hC0 hMC hEC
  exact ⟨hQ_orth, hC_orth, by
    rw [weightedLpLift_add hQ0 hC0, map_add]; exact Submodule.add_mem _ hQ_orth hC_orth⟩

end WeightedConservation

/-! ### 4. Weighted $L^\infty$ Bounds and Lipschitz Estimates for $\mathcal{Q}$ and $\mathcal{C}$ -/

section WeightedNonlinearBounds

/-- Interpolation inequality
$\|\omega^{1/3} g\|_{L^\infty} \le \|\omega^{1/6} g\|_{L^\infty}^{1/2}
\|\omega^{1/2} g\|_{L^\infty}^{1/2}$. -/
theorem weightedLinftyNorm_neg_one_third_le {g : AddCircle (2 * Real.pi) → ℝ}
    (hg : MemWeightedLinfty (-(1 / 6 : ℝ)) g) :
    weightedLinftyNorm (-(1 / 3 : ℝ)) g ≤
      weightedLinftyNorm (-(1 / 6 : ℝ)) g ^ (1 / 2 : ℝ) *
        weightedLinftyNorm (-(1 / 2 : ℝ)) g ^ (1 / 2 : ℝ) := by
  set M₁ := weightedLinftyNorm (-(1 / 6 : ℝ)) g; set M₂ := weightedLinftyNorm (-(1 / 2 : ℝ)) g
  have hM₁ := weightedLinftyNorm_nonneg (-(1 / 6 : ℝ)) g
  have hM₂ := weightedLinftyNorm_nonneg (-(1 / 2 : ℝ)) g
  refine (weightedLinftyNorm_le_of_ae_bound ((memWeightedLinfty_iff _ _).mp hg).1
    (by positivity) ?_).2
  filter_upwards [ae_abs_le_weightedLinftyNorm_mul_rpow hg,
    ae_abs_le_weightedLinftyNorm_mul_rpow (hg.mono (by norm_num : -(1 / 2 : ℝ) ≤ -(1 / 6 : ℝ))),
    ae_fputDispersion_pos] with ξ h1 h2 hpos
  set ω := fputDispersion ξ
  calc |g ξ| = Real.sqrt (|g ξ| * |g ξ|) := (Real.sqrt_mul_self (abs_nonneg _)).symm
    _ ≤ Real.sqrt ((M₁ * ω ^ (-(1 / 6 : ℝ))) * (M₂ * ω ^ (-(1 / 2 : ℝ)))) :=
        Real.sqrt_le_sqrt (mul_le_mul h1 h2 (abs_nonneg _) (by positivity))
    _ = M₁ ^ (1 / 2 : ℝ) * M₂ ^ (1 / 2 : ℝ) * ω ^ (-(1 / 3 : ℝ)) := by
        rw [show (M₁ * ω ^ (-(1 / 6 : ℝ))) * (M₂ * ω ^ (-(1 / 2 : ℝ))) =
            (M₁ * M₂) * (ω ^ (-(1 / 6 : ℝ)) * ω ^ (-(1 / 2 : ℝ))) by ring,
          ← Real.rpow_add hpos, Real.sqrt_eq_rpow,
          Real.mul_rpow (mul_nonneg hM₁ hM₂) (Real.rpow_nonneg hpos.le _),
          Real.mul_rpow hM₁ hM₂, ← Real.rpow_mul hpos.le]
        congr 2; norm_num

private def fputPerturbTrilin (β γ : ℝ) (u v w : T → ℝ) (ξ₀ : T) : ℝ :=
  (rayleighJeans fputDispersion β γ ξ₀)⁻¹ *
    fputCollisionTrilinear (fun ξ ↦ rayleighJeans fputDispersion β γ ξ * u ξ)
      (fun ξ ↦ rayleighJeans fputDispersion β γ ξ * v ξ)
      (fun ξ ↦ rayleighJeans fputDispersion β γ ξ * w ξ) ξ₀

private lemma fputPerturbTrilin_bound {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    ∃ K : ℝ, 0 < K ∧ ∀ u v w : T → ℝ,
      MemWeightedLinfty (-(1 / 2 : ℝ)) u → MemWeightedLinfty (-(1 / 2 : ℝ)) v →
      MemWeightedLinfty (-(1 / 2 : ℝ)) w →
      MemWeightedLinfty (1 / 2 : ℝ) (fputPerturbTrilin β γ u v w) ∧
        weightedLinftyNorm (1 / 2 : ℝ) (fputPerturbTrilin β γ u v w) ≤
          K * (weightedLinftyNorm (-(1 / 2 : ℝ)) u * weightedLinftyNorm (-(1 / 2 : ℝ)) v *
            weightedLinftyNorm (-(1 / 2 : ℝ)) w) := by
  obtain ⟨c, C, hc, hle, hbd⟩ := exists_bounds_rayleighJeans_fput hpos
  have hC : 0 < C := hc.trans_le hle; have hI₀ := integral_inv_sqrt_disp_pos
  refine ⟨4 * c⁻¹ * C ^ 3 * ∫ ξ : T, fputDispersion ξ ^ (-(1 / 2 : ℝ)) ∂μB, by positivity,
    fun u v w hu hv hw ↦ ?_⟩
  obtain ⟨hfu, hbu⟩ := memWeightedLinfty_rayleighJeans_mul_bound hpos hC.le (fun ξ ↦ (hbd ξ).2) hu
  obtain ⟨hfv, hbv⟩ := memWeightedLinfty_rayleighJeans_mul_bound hpos hC.le (fun ξ ↦ (hbd ξ).2) hv
  obtain ⟨hfw, hbw⟩ := memWeightedLinfty_rayleighJeans_mul_bound hpos hC.le (fun ξ ↦ (hbd ξ).2) hw
  obtain ⟨ht_mem, ht_bd⟩ := fputCollisionTrilinear_weighted_half_bound hfu hfv hfw
  obtain ⟨hi_mem, hi_bd⟩ :=
    memWeightedLinfty_inv_rayleighJeans_mul_bound hpos hc (fun ξ ↦ (hbd ξ).1) ht_mem
  have hMu := weightedLinftyNorm_nonneg (-(1 / 2 : ℝ)) u
  have hMv := weightedLinftyNorm_nonneg (-(1 / 2 : ℝ)) v
  have hMw := weightedLinftyNorm_nonneg (-(1 / 2 : ℝ)) w
  have hprod := mul_le_mul (mul_le_mul hbu hbv (weightedLinftyNorm_nonneg _ _) (by positivity))
    hbw (weightedLinftyNorm_nonneg _ _) (by positivity)
  refine ⟨hi_mem, hi_bd.trans ((mul_le_mul_of_nonneg_left ht_bd (inv_nonneg.2 hc.le)).trans ?_)⟩
  have h1 := mul_le_mul_of_nonneg_left hprod
    (show 0 ≤ 4 * c⁻¹ * ∫ ξ : T, fputDispersion ξ ^ (-(1 / 2 : ℝ)) ∂μB by positivity)
  linarith

private def fputPerturbQuadBilin (β γ : ℝ) (g h : T → ℝ) : T → ℝ :=
  fputPerturbTrilin β γ (fun _ ↦ 1) g h + fputPerturbTrilin β γ g (fun _ ↦ 1) h +
    fputPerturbTrilin β γ g h (fun _ ↦ 1)

private lemma fputPerturbQuadBilin_bound {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    ∃ K : ℝ, 0 < K ∧ ∀ g h : T → ℝ,
      MemWeightedLinfty (-(1 / 2 : ℝ)) g → MemWeightedLinfty (-(1 / 2 : ℝ)) h →
      MemWeightedLinfty (1 / 2 : ℝ) (fputPerturbQuadBilin β γ g h) ∧
        weightedLinftyNorm (1 / 2 : ℝ) (fputPerturbQuadBilin β γ g h) ≤
          K * weightedLinftyNorm (-(1 / 2 : ℝ)) g * weightedLinftyNorm (-(1 / 2 : ℝ)) h := by
  obtain ⟨K, hK, htr⟩ := fputPerturbTrilin_bound hpos
  refine ⟨3 * K, by positivity, fun g h hg hh ↦ ?_⟩
  have h1 : MemWeightedLinfty (-(1 / 2 : ℝ)) (fun _ : T ↦ (1 : ℝ)) :=
    memWeightedLinfty_one.mono (by norm_num)
  have h1n : weightedLinftyNorm (-(1 / 2 : ℝ)) (fun _ : T ↦ (1 : ℝ)) ≤ 1 :=
    (weightedLinftyNorm_mono_exponent (by norm_num) memWeightedLinfty_one).trans
      (by simpa only [Real.rpow_zero] using (memWeightedLinfty_fputDispersion_rpow 0).2.le)
  obtain ⟨m1, b1⟩ := htr _ g h h1 hg hh; obtain ⟨m2, b2⟩ := htr g _ h hg h1 hh
  obtain ⟨m3, b3⟩ := htr g h _ hg hh h1
  have hM := mul_nonneg (weightedLinftyNorm_nonneg (-(1 / 2 : ℝ)) g)
    (weightedLinftyNorm_nonneg (-(1 / 2 : ℝ)) h)
  have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1n hM) hK.le
  have hb1' : weightedLinftyNorm (1 / 2 : ℝ) (fputPerturbTrilin β γ (fun _ ↦ 1) g h) ≤
      K * (weightedLinftyNorm (-(1 / 2 : ℝ)) g * weightedLinftyNorm (-(1 / 2 : ℝ)) h) := by
    linarith [b1.trans_eq (by ring : K * (weightedLinftyNorm (-(1 / 2 : ℝ)) (fun _ : T ↦ (1 : ℝ)) *
      weightedLinftyNorm (-(1 / 2 : ℝ)) g * weightedLinftyNorm (-(1 / 2 : ℝ)) h) =
      K * (weightedLinftyNorm (-(1 / 2 : ℝ)) (fun _ : T ↦ (1 : ℝ)) *
      (weightedLinftyNorm (-(1 / 2 : ℝ)) g * weightedLinftyNorm (-(1 / 2 : ℝ)) h)))]
  have hb2' : weightedLinftyNorm (1 / 2 : ℝ) (fputPerturbTrilin β γ g (fun _ ↦ 1) h) ≤
      K * (weightedLinftyNorm (-(1 / 2 : ℝ)) g * weightedLinftyNorm (-(1 / 2 : ℝ)) h) := by
    linarith [b2.trans_eq (by ring : K * (weightedLinftyNorm (-(1 / 2 : ℝ)) g *
      weightedLinftyNorm (-(1 / 2 : ℝ)) (fun _ : T ↦ (1 : ℝ)) *
      weightedLinftyNorm (-(1 / 2 : ℝ)) h) =
      K * (weightedLinftyNorm (-(1 / 2 : ℝ)) (fun _ : T ↦ (1 : ℝ)) *
      (weightedLinftyNorm (-(1 / 2 : ℝ)) g * weightedLinftyNorm (-(1 / 2 : ℝ)) h)))]
  have hb3' : weightedLinftyNorm (1 / 2 : ℝ) (fputPerturbTrilin β γ g h (fun _ ↦ 1)) ≤
      K * (weightedLinftyNorm (-(1 / 2 : ℝ)) g * weightedLinftyNorm (-(1 / 2 : ℝ)) h) := by
    linarith [b3.trans_eq (by ring : K * (weightedLinftyNorm (-(1 / 2 : ℝ)) g *
      weightedLinftyNorm (-(1 / 2 : ℝ)) h *
      weightedLinftyNorm (-(1 / 2 : ℝ)) (fun _ : T ↦ (1 : ℝ))) =
      K * (weightedLinftyNorm (-(1 / 2 : ℝ)) (fun _ : T ↦ (1 : ℝ)) *
      (weightedLinftyNorm (-(1 / 2 : ℝ)) g * weightedLinftyNorm (-(1 / 2 : ℝ)) h)))]
  refine ⟨(m1.add m2).add m3, ?_⟩
  calc weightedLinftyNorm (1 / 2 : ℝ) (fputPerturbQuadBilin β γ g h)
      ≤ weightedLinftyNorm (1 / 2 : ℝ)
          (fputPerturbTrilin β γ (fun _ ↦ 1) g h + fputPerturbTrilin β γ g (fun _ ↦ 1) h) +
          weightedLinftyNorm (1 / 2 : ℝ) (fputPerturbTrilin β γ g h (fun _ ↦ 1)) :=
        weightedLinftyNorm_add_le (m1.add m2) m3
    _ ≤ weightedLinftyNorm (1 / 2 : ℝ) (fputPerturbTrilin β γ (fun _ ↦ 1) g h) +
          weightedLinftyNorm (1 / 2 : ℝ) (fputPerturbTrilin β γ g (fun _ ↦ 1) h) +
          weightedLinftyNorm (1 / 2 : ℝ) (fputPerturbTrilin β γ g h (fun _ ↦ 1)) := by
        linarith [weightedLinftyNorm_add_le m1 m2]
    _ ≤ 3 * K * weightedLinftyNorm (-(1 / 2 : ℝ)) g * weightedLinftyNorm (-(1 / 2 : ℝ)) h := by
        linarith

/-- **Weighted quadratic bound** (Section 8.5, lines 3292–3293):
$\|\omega^{-1/2} \mathcal{Q}_{\mathrm{exact}}(g)\|_{L^\infty} \le
C \|\omega^{1/2} g\|_{L^\infty}^2$. -/
theorem exists_fputPerturbQuad_weighted_bound {β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : AddCircle (2 * Real.pi) → ℝ,
      MemWeightedLinfty (-(1 / 2 : ℝ)) g →
      MemWeightedLinfty (1 / 2 : ℝ) (fputPerturbQuad β γ g) ∧
        weightedLinftyNorm (1 / 2 : ℝ) (fputPerturbQuad β γ g) ≤
          C * weightedLinftyNorm (-(1 / 2 : ℝ)) g ^ 2 := by
  obtain ⟨K, hK, hbd⟩ := fputPerturbQuadBilin_bound hpos
  refine ⟨K, hK, fun g hg ↦ ?_⟩
  have heq : fputPerturbQuad β γ g = fputPerturbQuadBilin β γ g g := funext fun ξ₀ ↦ by
    simp only [fputPerturbQuad_def, fputPerturbQuadBilin, fputPerturbTrilin, Pi.add_apply, mul_one]
    ring
  rw [heq]; obtain ⟨hm, hle⟩ := hbd g g hg hg; exact ⟨hm, hle.trans_eq (by ring)⟩

private lemma fputPerturbTrilin_sub_ae {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    {u₁ v₁ w₁ u₂ v₂ w₂ : T → ℝ}
    (hu₁ : MemWeightedLinfty (-(1 / 2 : ℝ)) u₁) (hv₁ : MemWeightedLinfty (-(1 / 2 : ℝ)) v₁)
    (hw₁ : MemWeightedLinfty (-(1 / 2 : ℝ)) w₁) (hu₂ : MemWeightedLinfty (-(1 / 2 : ℝ)) u₂)
    (hv₂ : MemWeightedLinfty (-(1 / 2 : ℝ)) v₂) (hw₂ : MemWeightedLinfty (-(1 / 2 : ℝ)) w₂) :
    fputPerturbTrilin β γ u₁ v₁ w₁ - fputPerturbTrilin β γ u₂ v₂ w₂ =ᵐ[μB]
      fputPerturbTrilin β γ (u₁ - u₂) v₁ w₁ + fputPerturbTrilin β γ u₂ (v₁ - v₂) w₁ +
        fputPerturbTrilin β γ u₂ v₂ (w₁ - w₂) := by
  have hm := fun {z : T → ℝ} (hz : MemWeightedLinfty (-(1 / 2 : ℝ)) z) ↦
    memWeightedLinfty_rayleighJeans_mul hpos hz
  filter_upwards [integrable_trilinear_slice_ae (hm hu₁) (hm hv₁) (hm hw₁),
    integrable_trilinear_slice_ae (hm hu₂) (hm hv₂) (hm hw₂),
    integrable_trilinear_slice_ae (hm (hu₁.sub hu₂)) (hm hv₁) (hm hw₁),
    integrable_trilinear_slice_ae (hm hu₂) (hm (hv₁.sub hv₂)) (hm hw₁),
    integrable_trilinear_slice_ae (hm hu₂) (hm hv₂) (hm (hw₁.sub hw₂))] with ξ₀ i1 i2 ia ib ic
  rw [Pi.sub_apply, Pi.add_apply, Pi.add_apply]
  simp only [fputPerturbTrilin]; rw [← mul_sub, ← mul_add, ← mul_add]; congr 1
  simp only [fputCollisionTrilinear_def]
  rw [← integral_sub i1 i2, ← integral_add3 ia ib ic]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    simp only [fputCollisionTrilinearIntegrand_def, Pi.sub_apply]; ring)

/-- Local Lipschitz estimate for `fputPerturbQuad` from $\omega^{-1/2} L^\infty$ into
$\omega^{1/2} L^\infty$. -/
theorem exists_fputPerturbQuad_lipschitz_weighted {β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g h : AddCircle (2 * Real.pi) → ℝ,
      MemWeightedLinfty (-(1 / 2 : ℝ)) g → MemWeightedLinfty (-(1 / 2 : ℝ)) h →
      weightedLinftyNorm (1 / 2 : ℝ) (fputPerturbQuad β γ g - fputPerturbQuad β γ h) ≤
        C * (weightedLinftyNorm (-(1 / 2 : ℝ)) g + weightedLinftyNorm (-(1 / 2 : ℝ)) h) *
          weightedLinftyNorm (-(1 / 2 : ℝ)) (g - h) := by
  obtain ⟨K, hK, hbd⟩ := fputPerturbQuadBilin_bound hpos
  refine ⟨K, hK, fun g h hg hh ↦ ?_⟩
  have h1 : MemWeightedLinfty (-(1 / 2 : ℝ)) (fun _ : T ↦ (1 : ℝ)) :=
    memWeightedLinfty_one.mono (by norm_num)
  have hsub_ae : fputPerturbQuad β γ g - fputPerturbQuad β γ h =ᵐ[μB]
      fputPerturbQuadBilin β γ (g - h) g + fputPerturbQuadBilin β γ h (g - h) := by
    have h0 : ∀ u v w : T → ℝ, (∀ ξ, u ξ = 0) ∨ (∀ ξ, v ξ = 0) ∨ (∀ ξ, w ξ = 0) →
        fputPerturbTrilin β γ u v w = 0 := fun u v w hz ↦ funext fun ξ₀ ↦ by
      simp only [fputPerturbTrilin, fputCollisionTrilinear_def, Pi.zero_apply]
      have : fputCollisionTrilinearIntegrand (fun ξ ↦ rayleighJeans fputDispersion β γ ξ * u ξ)
          (fun ξ ↦ rayleighJeans fputDispersion β γ ξ * v ξ)
          (fun ξ ↦ rayleighJeans fputDispersion β γ ξ * w ξ) ξ₀ = 0 := funext fun _ ↦ by
        rcases hz with h | h | h <;> simp [fputCollisionTrilinearIntegrand_def, h]
      simp [this]
    filter_upwards [fputPerturbTrilin_sub_ae hpos h1 hg hg h1 hh hh,
      fputPerturbTrilin_sub_ae hpos hg h1 hg hh h1 hh,
      fputPerturbTrilin_sub_ae hpos hg hg h1 hh hh h1] with ξ₀ e1 e2 e3
    have z1 : fputPerturbTrilin β γ ((fun _ ↦ 1) - fun _ ↦ 1) g g ξ₀ = 0 :=
      congrFun (h0 _ _ _ (Or.inl fun _ ↦ sub_self _)) ξ₀
    have z2 : fputPerturbTrilin β γ h ((fun _ ↦ 1) - fun _ ↦ 1) g ξ₀ = 0 :=
      congrFun (h0 _ _ _ (Or.inr (Or.inl fun _ ↦ sub_self _))) ξ₀
    have z3 : fputPerturbTrilin β γ h h ((fun _ ↦ 1) - fun _ ↦ 1) ξ₀ = 0 :=
      congrFun (h0 _ _ _ (Or.inr (Or.inr fun _ ↦ sub_self _))) ξ₀
    simp only [Pi.sub_apply, Pi.add_apply] at e1 e2 e3 ⊢
    simp only [fputPerturbQuad_def, fputPerturbQuadBilin, fputPerturbTrilin, Pi.add_apply, mul_one]
    simp only [fputPerturbTrilin, mul_one] at e1 e2 e3 z1 z2 z3
    linear_combination e1 + e2 + e3 + z1 + z2 + z3
  obtain ⟨hm1, hb1⟩ := hbd (g - h) g (hg.sub hh) hg
  obtain ⟨hm2, hb2⟩ := hbd h (g - h) hh (hg.sub hh)
  rw [weightedLinftyNorm_congr_ae hsub_ae]
  linarith [weightedLinftyNorm_add_le hm1 hm2, hb1, hb2]

/-- **Weighted cubic bound** (Section 8.5, lines 3298–3299):
$\|\omega^{-1/2} \mathcal{C}_{\mathrm{exact}}(g)\|_{L^\infty} \le
C \|\omega^{1/6} g\|_{L^\infty} \|\omega^{1/3} g\|_{L^\infty} \|\omega^{1/2} g\|_{L^\infty}$. -/
theorem exists_fputPerturbCubic_weighted_bound {β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : AddCircle (2 * Real.pi) → ℝ,
      MemWeightedLinfty (-(1 / 6 : ℝ)) g →
      MemWeightedLinfty (1 / 2 : ℝ) (fputPerturbCubic β γ g) ∧
        weightedLinftyNorm (1 / 2 : ℝ) (fputPerturbCubic β γ g) ≤
          C * weightedLinftyNorm (-(1 / 6 : ℝ)) g * weightedLinftyNorm (-(1 / 3 : ℝ)) g *
            weightedLinftyNorm (-(1 / 2 : ℝ)) g := by
  obtain ⟨K, hK, htr⟩ := fputPerturbTrilin_bound hpos
  refine ⟨K, hK, fun g hg ↦ ?_⟩
  have hg3 : MemWeightedLinfty (-(1 / 3 : ℝ)) g := hg.mono (by norm_num)
  have hg2 : MemWeightedLinfty (-(1 / 2 : ℝ)) g := hg3.mono (by norm_num)
  obtain ⟨hm, hle⟩ := htr g g g hg2 hg2 hg2
  rw [show fputPerturbCubic β γ g = fputPerturbTrilin β γ g g g from
    funext fun ξ₀ ↦ by rw [fputPerturbCubic_def, fputPerturbTrilin, fputCollisionTrilinear_diag]]
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul (weightedLinftyNorm_mono_exponent (by norm_num : -(1 / 2 : ℝ) ≤ -(1 / 6 : ℝ)) hg)
      (weightedLinftyNorm_mono_exponent (by norm_num : -(1 / 2 : ℝ) ≤ -(1 / 3 : ℝ)) hg3)
      (weightedLinftyNorm_nonneg _ _) (weightedLinftyNorm_nonneg _ _))
    (weightedLinftyNorm_nonneg (-(1 / 2 : ℝ)) g)
  exact ⟨hm, hle.trans ((mul_le_mul_of_nonneg_left hmul hK.le).trans_eq (by ring))⟩

/-- Local cubic Lipschitz estimate for `fputPerturbCubic` from $\omega^{-1/6} L^\infty$ into
$\omega^{1/2} L^\infty$. -/
theorem exists_fputPerturbCubic_lipschitz_weighted {β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g h : AddCircle (2 * Real.pi) → ℝ,
      MemWeightedLinfty (-(1 / 6 : ℝ)) g → MemWeightedLinfty (-(1 / 6 : ℝ)) h →
      weightedLinftyNorm (1 / 2 : ℝ) (fputPerturbCubic β γ g - fputPerturbCubic β γ h) ≤
        C * (weightedLinftyNorm (-(1 / 6 : ℝ)) g ^ 2 +
            weightedLinftyNorm (-(1 / 6 : ℝ)) g * weightedLinftyNorm (-(1 / 6 : ℝ)) h +
            weightedLinftyNorm (-(1 / 6 : ℝ)) h ^ 2) *
          weightedLinftyNorm (-(1 / 6 : ℝ)) (g - h) := by
  obtain ⟨K, hK, htr0⟩ := fputPerturbTrilin_bound hpos
  have h12 : -(1 / 2 : ℝ) ≤ -(1 / 6 : ℝ) := by norm_num
  have htr : ∀ u v w : T → ℝ, MemWeightedLinfty (-(1 / 6 : ℝ)) u →
      MemWeightedLinfty (-(1 / 6 : ℝ)) v → MemWeightedLinfty (-(1 / 6 : ℝ)) w →
      MemWeightedLinfty (1 / 2 : ℝ) (fputPerturbTrilin β γ u v w) ∧
        weightedLinftyNorm (1 / 2 : ℝ) (fputPerturbTrilin β γ u v w) ≤
          K * (weightedLinftyNorm (-(1 / 6 : ℝ)) u * weightedLinftyNorm (-(1 / 6 : ℝ)) v *
            weightedLinftyNorm (-(1 / 6 : ℝ)) w) := fun u v w hu hv hw ↦ by
    obtain ⟨hm, hle⟩ := htr0 u v w (hu.mono h12) (hv.mono h12) (hw.mono h12)
    have hprod := mul_le_mul
      (mul_le_mul (weightedLinftyNorm_mono_exponent h12 hu)
        (weightedLinftyNorm_mono_exponent h12 hv)
        (weightedLinftyNorm_nonneg _ _) (weightedLinftyNorm_nonneg _ _))
      (weightedLinftyNorm_mono_exponent h12 hw) (weightedLinftyNorm_nonneg _ _)
      (mul_nonneg (weightedLinftyNorm_nonneg _ _) (weightedLinftyNorm_nonneg _ _))
    exact ⟨hm, hle.trans (mul_le_mul_of_nonneg_left hprod hK.le)⟩
  refine ⟨K, hK, fun g h hg hh ↦ ?_⟩
  have hceq : ∀ z : T → ℝ, fputPerturbCubic β γ z = fputPerturbTrilin β γ z z z := fun z ↦
    funext fun ξ₀ ↦ by rw [fputPerturbCubic_def, fputPerturbTrilin, fputCollisionTrilinear_diag]
  rw [hceq g, hceq h, weightedLinftyNorm_congr_ae
    (fputPerturbTrilin_sub_ae hpos (hg.mono h12) (hg.mono h12) (hg.mono h12)
      (hh.mono h12) (hh.mono h12) (hh.mono h12))]
  obtain ⟨m1, b1⟩ := htr (g - h) g g (hg.sub hh) hg hg
  obtain ⟨m2, b2⟩ := htr h (g - h) g hh (hg.sub hh) hg
  obtain ⟨m3, b3⟩ := htr h h (g - h) hh hh (hg.sub hh)
  linarith [weightedLinftyNorm_add_le (m1.add m2) m3, weightedLinftyNorm_add_le m1 m2, b1, b2, b3]

end WeightedNonlinearBounds

end Papers.arxiv_2606_01358
