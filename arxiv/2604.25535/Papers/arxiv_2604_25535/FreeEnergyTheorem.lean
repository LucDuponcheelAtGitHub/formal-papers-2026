module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Hachem, "The SK model with a sparse
   variance profile: free energy and AMP-based magnetization estimation at high temperature",
   arXiv:2604.25535 (v2), https://arxiv.org/abs/2604.25535. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25535.FreeEnergyGuerra

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Asymptotic Free Energy Theorem and Doubly Stochastic Reduction

Proof of **Theorem 2** via Guerra's interpolation, coordinatewise Gaussian
integration by parts, and replica overlap concentration (**Lemma 8**), together with the doubly
stochastic reduction (**Corollary 3**).

## Main declarations

- `Papers.arxiv_2604_25535.theorem_freeEnergy`: **Theorem 2**: boundedness of
  $\boldsymbol{F}_n$ and convergence $F_n - \boldsymbol{F}_n \to 0$.
- `Papers.arxiv_2604_25535.cRow_eq_one_of_doublyStochastic`,
  `Papers.arxiv_2604_25535.asympFreeEnergy_eq_bistoFreeEnergy`,
  `Papers.arxiv_2604_25535.not_mem_doublyStochastic_one_of_isVarianceProfile`,
  `Papers.arxiv_2604_25535.corollary_bisto`: **Corollary 3** and the $n = 1$ zero-diagonal
  verification.

## Source correspondence

- Walid Hachem, *The SK model with a sparse variance profile: free energy and AMP-based
  magnetization estimation at high temperature*, `arXiv:2604.25535v2`:
  - Section 1 (`arxiv.tex`, lines 344--383): Theorem 2 and Corollary 3.
  - Section 2.2 (`arxiv.tex`, lines 925--974): proof of Theorem 2.

## Formalization Notes

- At $n = 1$, a $1 \times 1$ zero-diagonal matrix is identically $0$ and cannot be doubly
  stochastic (`not_mem_doublyStochastic_one_of_isVarianceProfile`); hence `corollary_bisto` assumes
  $S^{(n)}$ is doubly stochastic for $n \ge 2$ (`arxiv.tex`, lines 371--383).
- In `arxiv.tex`, line 714 prints $\sigma^2\sigma^2$ where $\sigma^1\sigma^2$ is intended (a benign
  typographical slip; the v2 revision already fixed the Guerra cross-term factor $t/4$).
-/

public section

namespace Papers.arxiv_2604_25535

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology ENNReal NNReal BigOperators

/-! ### Proof of Theorem 2 -/

/-- **Theorem 2** (`arxiv.tex`, lines 344--360 and 925--974):
Under Assumptions 1 and 2, the deterministic asymptotic free energy
$\boldsymbol{F}_n = \mathrm{asympFreeEnergy}\ t\ h\ (S^{(n)})\ (q^{(n)})$ is uniformly bounded in
$n > 0$, and $F_n - \boldsymbol{F}_n \to 0$ as $n \to \infty$. -/
theorem theorem_freeEnergy {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ}
    {Cs t : ℝ} (hK : SatisfiesAssK S K Cs) (ht : SatisfiesAssHT t S) (h : ℝ)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ} (hW : IsSKMatrixSeq t S P W) :
    (∃ B : ℝ, ∀ n : ℕ, 0 < n →
        |asympFreeEnergy t h (S n) (overlapSol t h (S n))| ≤ B) ∧
      Tendsto (fun n ↦ skFreeEnergy (P n) (W n) h -
        asympFreeEnergy t h (S n) (overlapSol t h (S n))) atTop (𝓝 0) := by
  classical
  have ht_pos : 0 < t := ht.pos
  have ht0 : 0 ≤ t := ht_pos.le
  have hcRow0 : 0 ≤ cRow S := hK.cRow_nonneg
  have hbdd_F : ∃ B : ℝ, ∀ n : ℕ, 0 < n →
      |asympFreeEnergy t h (S n) (overlapSol t h (S n))| ≤ B := by
    refine ⟨Real.log 2 + (Real.sqrt (t * cRow S) * Real.sqrt (2 / Real.pi) + |h|) +
        (t / 4) * cRow S, fun n hn ↦ ?_⟩
    have hS_vp := hK.isVarianceProfile hn
    have hcontr := mul_rowSumNorm_lt_one hK ht.toNonneg hn
    let q := overlapSol t h (S n)
    have hq_norm : ‖q‖ ≤ t * cRow S :=
      (norm_overlapSol_le ht0 hcontr hS_vp.nonneg).trans
        (mul_le_mul_of_nonneg_left (hK.rowSumNorm_le_cRow hn) ht0)
    have hq_nn : ∀ i : Fin n, 0 ≤ q i :=
      (isOverlapSolution_overlapSol (h := h) ht0 hcontr hS_vp.nonneg).nonneg
    have hq_le : ∀ i : Fin n, q i ≤ t * cRow S := fun i ↦ by
      have hi := norm_le_pi_norm q i
      rw [Real.norm_eq_abs, abs_of_nonneg (hq_nn i)] at hi
      exact hi.trans hq_norm
    have hterm_log : ∀ i : Fin n,
        |∫ ξ, Real.log (Real.cosh (Real.sqrt (q i) * ξ + h)) ∂gaussianReal 0 1| ≤
          Real.sqrt (t * cRow S) * Real.sqrt (2 / Real.pi) + |h| := fun i ↦ by
      have hint_abs :
          Integrable (fun ξ : ℝ ↦ Real.sqrt (q i) * |ξ| + |h|) (gaussianReal 0 1) :=
        ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul _).fun_add
          (integrable_const _)
      calc |∫ ξ, Real.log (Real.cosh (Real.sqrt (q i) * ξ + h)) ∂gaussianReal 0 1|
          ≤ ∫ ξ, |Real.log (Real.cosh (Real.sqrt (q i) * ξ + h))| ∂gaussianReal 0 1 :=
            abs_integral_le_integral_abs
        _ ≤ ∫ ξ, (Real.sqrt (q i) * |ξ| + |h|) ∂gaussianReal 0 1 := by
            refine integral_mono (integrable_log_cosh_comp _ h).abs hint_abs fun ξ ↦ ?_
            have hlc := abs_log_cosh_le (Real.sqrt (q i) * ξ + h)
            rw [abs_of_nonneg hlc.1]
            calc Real.log (Real.cosh (Real.sqrt (q i) * ξ + h))
                ≤ |Real.sqrt (q i) * ξ + h| := hlc.2
              _ ≤ |Real.sqrt (q i) * ξ| + |h| := abs_add_le _ _
              _ = Real.sqrt (q i) * |ξ| + |h| := by
                  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        _ = Real.sqrt (q i) * (∫ ξ, |ξ| ∂gaussianReal 0 1) + |h| := by
            rw [integral_add
                ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul _)
                (integrable_const _),
              integral_const_mul, integral_const, probReal_univ, one_smul]
        _ = Real.sqrt (q i) * Real.sqrt (2 / Real.pi) + |h| := by
            rw [TauCeti.Probability.integral_abs_gaussianReal 1, NNReal.coe_one, mul_one]
        _ ≤ Real.sqrt (t * cRow S) * Real.sqrt (2 / Real.pi) + |h| := by
            gcongr; exact hq_le i
    have hmid_bdd : |(n : ℝ)⁻¹ * ∑ i : Fin n,
        ∫ ξ, Real.log (Real.cosh (Real.sqrt (q i) * ξ + h)) ∂gaussianReal 0 1| ≤
        Real.sqrt (t * cRow S) * Real.sqrt (2 / Real.pi) + |h| := by
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [abs_mul, abs_inv, abs_of_pos hn']
      calc (n : ℝ)⁻¹ * |∑ i : Fin n,
              ∫ ξ, Real.log (Real.cosh (Real.sqrt (q i) * ξ + h)) ∂gaussianReal 0 1|
          ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
              |∫ ξ, Real.log (Real.cosh (Real.sqrt (q i) * ξ + h)) ∂gaussianReal 0 1| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn'.le)
        _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n,
              (Real.sqrt (t * cRow S) * Real.sqrt (2 / Real.pi) + |h|) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm_log i)
              (inv_nonneg.mpr hn'.le)
        _ = Real.sqrt (t * cRow S) * Real.sqrt (2 / Real.pi) + |h| := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              inv_mul_cancel_left₀ hn'.ne']
    have hquad_bdd : |(t / (4 * (n : ℝ))) *
        dotProduct (1 - skOverlapFun h ∘ q) (S n *ᵥ (1 - skOverlapFun h ∘ q))| ≤
        (t / 4) * cRow S := by
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hu_bdd : ∀ j : Fin n, |(1 - skOverlapFun h ∘ q) j| ≤ 1 := fun j ↦ by
        simp only [Pi.sub_apply, Pi.one_apply, Function.comp_apply]
        have hg0 := skOverlapFun_nonneg h (q j)
        have hg1 := skOverlapFun_le_one h (q j)
        rw [abs_of_nonneg (by linarith)]; linarith
      have hdot_le : |dotProduct (1 - skOverlapFun h ∘ q) (S n *ᵥ (1 - skOverlapFun h ∘ q))| ≤
          (n : ℝ) * cRow S := by
        calc |∑ i : Fin n, (1 - skOverlapFun h ∘ q) i *
                ∑ j : Fin n, S n i j * (1 - skOverlapFun h ∘ q) j|
            ≤ ∑ i : Fin n, |(1 - skOverlapFun h ∘ q) i *
                ∑ j : Fin n, S n i j * (1 - skOverlapFun h ∘ q) j| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin n, 1 * ∑ j : Fin n, S n i j * 1 := Finset.sum_le_sum fun i _ ↦ by
              rw [abs_mul]
              refine mul_le_mul (hu_bdd i) ?_ (abs_nonneg _) zero_le_one
              calc |∑ j : Fin n, S n i j * (1 - skOverlapFun h ∘ q) j|
                  ≤ ∑ j : Fin n, |S n i j * (1 - skOverlapFun h ∘ q) j| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ j : Fin n, S n i j * 1 := Finset.sum_le_sum fun j _ ↦ by
                    rw [abs_mul, abs_of_nonneg (hS_vp.nonneg i j)]
                    exact mul_le_mul_of_nonneg_left (hu_bdd j) (hS_vp.nonneg i j)
          _ ≤ ∑ _i : Fin n, cRow S := Finset.sum_le_sum fun i _ ↦ by
              simp_rw [one_mul, mul_one]
              exact (sum_row_le_rowSumNorm_of_nonneg hS_vp.nonneg i).trans
                (hK.rowSumNorm_le_cRow hn)
          _ = (n : ℝ) * cRow S := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [abs_mul, abs_of_pos (by positivity : 0 < t / (4 * (n : ℝ)))]
      calc (t / (4 * (n : ℝ))) *
              |dotProduct (1 - skOverlapFun h ∘ q) (S n *ᵥ (1 - skOverlapFun h ∘ q))|
          ≤ (t / (4 * (n : ℝ))) * ((n : ℝ) * cRow S) :=
            mul_le_mul_of_nonneg_left hdot_le (by positivity)
        _ = (t / 4) * cRow S := by field_simp [hn'.ne']
    rw [asympFreeEnergy_def]
    refine (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add
        (by rw [abs_of_nonneg (Real.log_nonneg one_le_two)]) hmid_bdd)) hquad_bdd)
  refine ⟨hbdd_F, ?_⟩
  obtain ⟨C_r12, hC_r12_pos, hR12⟩ := lemma_R12 hK ht.toNonneg h
  have hmain_bound : ∀ {n : ℕ}, 0 < n →
      |skFreeEnergy (P n) (W n) h - asympFreeEnergy t h (S n) (overlapSol t h (S n))| ≤
        (1 / 2 : ℝ) * Real.sqrt (C_r12 / Real.sqrt (K n)) := by
    intro n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hS_vp := hK.isVarianceProfile hn
    have hcontr := mul_rowSumNorm_lt_one hK ht.toNonneg hn
    let q := overlapSol t h (S n)
    have hq_sol := isOverlapSolution_overlapSol (h := h) ht0 hcontr hS_vp.nonneg
    have hq_nn : ∀ i : Fin n, 0 ≤ q i := hq_sol.nonneg
    let μ_all : Measure (UpperTriIdx n ⊕ Fin n → ℝ) :=
      Measure.pi fun _ : UpperTriIdx n ⊕ Fin n ↦ gaussianReal 0 1
    let φ : ℝ → ℝ := fun u ↦
      (n : ℝ)⁻¹ * ∫ z, Real.log (interpPartition u (guerraFieldMat t (S n) z) h
        (guerraFieldVec q z)) ∂μ_all
    have hphi_zero : φ 0 = Real.log 2 +
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          ∫ ξ, Real.log (Real.cosh (Real.sqrt (q i) * ξ + h)) ∂gaussianReal 0 1 := by
      have hpt : ∀ z, Real.log (interpPartition 0 (guerraFieldMat t (S n) z) h
            (guerraFieldVec q z)) =
          n * Real.log 2 +
            ∑ i : Fin n, Real.log (Real.cosh (Real.sqrt (q i) * z (Sum.inr i) + h)) := fun z ↦ by
        rw [interpPartition_zero_eq, Real.log_mul (by positivity)
            (Finset.prod_pos fun _ _ ↦ Real.cosh_pos _).ne',
          Real.log_pow, Real.log_prod fun i _ ↦ (Real.cosh_pos _).ne']
        simp only [guerraFieldVec_def, canonicalSKField_apply]
      have hev : ∀ i : Fin n,
          MeasurePreserving (fun z : UpperTriIdx n ⊕ Fin n → ℝ ↦ z (Sum.inr i))
            μ_all (gaussianReal 0 1) :=
        fun i ↦ measurePreserving_eval (fun _ : UpperTriIdx n ⊕ Fin n ↦ gaussianReal 0 1)
          (Sum.inr i)
      have hterm_int : ∀ i : Fin n, Integrable (fun z : UpperTriIdx n ⊕ Fin n → ℝ ↦
          Real.log (Real.cosh (Real.sqrt (q i) * z (Sum.inr i) + h))) μ_all := fun i ↦
        (hev i).integrable_comp_of_integrable (integrable_log_cosh_comp (Real.sqrt (q i)) h)
      have hterm_val : ∀ i : Fin n,
          (∫ z : UpperTriIdx n ⊕ Fin n → ℝ,
            Real.log (Real.cosh (Real.sqrt (q i) * z (Sum.inr i) + h)) ∂μ_all) =
          ∫ ξ, Real.log (Real.cosh (Real.sqrt (q i) * ξ + h)) ∂gaussianReal 0 1 := fun i ↦ by
        have hm : AEMeasurable (fun z : UpperTriIdx n ⊕ Fin n → ℝ ↦ z (Sum.inr i)) μ_all :=
          (measurable_pi_apply _).aemeasurable
        have hg : AEStronglyMeasurable
            (fun ξ : ℝ ↦ Real.log (Real.cosh (Real.sqrt (q i) * ξ + h))) (gaussianReal 0 1) :=
          ((Real.continuous_cosh.comp
            ((continuous_const.mul continuous_id).add continuous_const)).log
            fun ξ ↦ (Real.cosh_pos _).ne').measurable.aestronglyMeasurable
        rw [← (hev i).map_eq] at hg
        rw [← integral_map hm hg, (hev i).map_eq]
      dsimp only [φ]
      simp_rw [hpt]
      rw [integral_add (integrable_const _) (integrable_sum_finset _ fun i _ ↦ hterm_int i),
        integral_const, probReal_univ, one_smul,
        integral_sum_finset _ fun i _ ↦ hterm_int i]
      simp_rw [hterm_val, mul_add, ← mul_assoc, inv_mul_cancel₀ hn'.ne', one_mul]
    have hphi_one : φ 1 = skFreeEnergy (P n) (W n) h := by
      dsimp only [φ]
      rw [skFreeEnergy_def]
      congr 1
      have hW_law := ((isSKMatrixSeq_def t S P W).mp hW n hn).hasLaw_canonical ht0 hS_vp
      have hmeas_log_sk : Measurable fun M : Matrix (Fin n) (Fin n) ℝ ↦
          Real.log (skPartition M h) := by
        simp_rw [skPartition_eq_sum]
        exact ((continuous_sum_finset _ fun σ _ ↦ by
          simp_rw [skHamiltonian_eq]
          exact Real.continuous_exp.comp ((continuous_const.mul
            (continuous_sum_finset _ fun i _ ↦ continuous_sum_finset _ fun j _ ↦
              ((show Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j from
                (continuous_apply j).comp (continuous_apply i)).mul
                continuous_const).mul continuous_const)).add continuous_const)).log
          fun M ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne').measurable
      have h1 : ∫ ω, Real.log (skPartition (W n ω) h) ∂(P n) =
          ∫ g : UpperTriIdx n → ℝ, Real.log (skPartition (canonicalSKMatrix t (S n) g) h)
            ∂stdUpperGaussianMeasure n := by
        change ∫ ω, ((fun M ↦ Real.log (skPartition M h)) ∘ W n) ω ∂(P n) = _
        rw [hW_law.integral_comp hmeas_log_sk.aestronglyMeasurable,
          integral_map (measurable_canonicalSKMatrix t (S n)).aemeasurable
            hmeas_log_sk.aestronglyMeasurable]
      rw [h1]
      have hmp_sum : MeasurePreserving
          (MeasurableEquiv.sumPiEquivProdPi (fun _ : UpperTriIdx n ⊕ Fin n ↦ ℝ))
          μ_all ((stdUpperGaussianMeasure n).prod (stdFieldGaussianMeasure n)) := by
        rw [stdUpperGaussianMeasure_def, stdFieldGaussianMeasure_def]
        exact measurePreserving_sumPiEquivProdPi _
      have h2 : (∫ z : UpperTriIdx n ⊕ Fin n → ℝ,
            Real.log (interpPartition 1 (guerraFieldMat t (S n) z) h (guerraFieldVec q z))
              ∂μ_all) =
          ∫ p : (UpperTriIdx n → ℝ) × (Fin n → ℝ),
            Real.log (skPartition (canonicalSKMatrix t (S n) p.1) h)
              ∂((stdUpperGaussianMeasure n).prod (stdFieldGaussianMeasure n)) := by
        rw [← hmp_sum.integral_comp' (fun p : (UpperTriIdx n → ℝ) × (Fin n → ℝ) ↦
          Real.log (skPartition (canonicalSKMatrix t (S n) p.1) h))]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
        simp only [interpPartition_one, guerraFieldMat_def]
        rfl
      rw [h2]
      simpa using integral_prod_mul (μ := stdUpperGaussianMeasure n)
        (ν := stdFieldGaussianMeasure n)
        (fun g ↦ Real.log (skPartition (canonicalSKMatrix t (S n) g) h)) (fun _ ↦ (1 : ℝ))
    have hcont_u : Continuous fun p : ℝ × Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦
        Real.log (interpPartition p.1 p.2.1 h p.2.2) :=
      continuous_log_interpPartition_u_pair h
    have hlog_meas : ∀ u : ℝ, Measurable fun z : UpperTriIdx n ⊕ Fin n → ℝ ↦
        Real.log (interpPartition u (guerraFieldMat t (S n) z) h
          (guerraFieldVec q z)) := fun u ↦ by
      simp_rw [guerraFieldMat_def, guerraFieldVec_def]
      exact (hcont_u.comp (continuous_const.prodMk continuous_id)).measurable.comp
        (measurable_canonicalPair t (S n) q)
    have hlog_int : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        Integrable (fun z : UpperTriIdx n ⊕ Fin n → ℝ ↦
          Real.log (interpPartition u (guerraFieldMat t (S n) z) h (guerraFieldVec q z))) μ_all :=
      fun u hu ↦ (integrable_log_interpPartition_bound t (S n) q h).mono'
        (hlog_meas u).aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs]; exact abs_log_interpPartition_le hu _ h _)
    have hphi_cont : ContinuousOn φ (Set.Icc 0 1) := by
      refine continuousOn_const.mul (MeasureTheory.continuousOn_of_dominated
        (bound := fun z : UpperTriIdx n ⊕ Fin n → ℝ ↦
          n * Real.log 2 +
            (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, |guerraFieldMat t (S n) z i j|) +
            n * |h| + ∑ i : Fin n, |guerraFieldVec q z i|)
        (fun u _ ↦ (hlog_meas u).aestronglyMeasurable)
        (fun u hu ↦ Filter.Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs]; exact abs_log_interpPartition_le hu _ h _)
        (integrable_log_interpPartition_bound t (S n) q h)
        (Filter.Eventually.of_forall fun z ↦ ?_))
      exact (hcont_u.comp (continuous_id.prodMk
        (continuous_const (y := (guerraFieldMat t (S n) z, guerraFieldVec q z))))).continuousOn
    let φ' : ℝ → ℝ := fun u ↦ (n : ℝ)⁻¹ * ∫ z, guerraLogDeriv t (S n) q h u z ∂μ_all
    have hphi_deriv : ∀ u₀ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (φ' u₀) u₀ := by
      intro u₀ hu₀
      let δ : ℝ := min u₀ (1 - u₀) / 2
      have hδ_pos : 0 < δ := half_pos (lt_min hu₀.1 (sub_pos.mpr hu₀.2))
      let s : Set ℝ := Metric.ball u₀ δ
      have hs : s ∈ 𝓝 u₀ := Metric.ball_mem_nhds u₀ hδ_pos
      have hs_sub : ∀ u ∈ s, u₀ / 2 < u ∧ (1 - u₀) / 2 < 1 - u := fun u hu ↦ by
        rw [Metric.mem_ball, Real.dist_eq] at hu
        have h1 : |u - u₀| < u₀ / 2 :=
          hu.trans_le (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
        have h2 : |u - u₀| < (1 - u₀) / 2 :=
          hu.trans_le (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
        exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h2).2]⟩
      let bound : (UpperTriIdx n ⊕ Fin n → ℝ) → ℝ := fun z ↦
        (1 / (2 * Real.sqrt (u₀ / 2))) * ∑ e : UpperTriIdx n,
            Real.sqrt (t * S n e.1.1 e.1.2) * |z (Sum.inl e)| +
          (1 / (2 * Real.sqrt ((1 - u₀) / 2))) * ∑ i : Fin n,
            Real.sqrt (q i) * |z (Sum.inr i)|
      have hbound_int : Integrable bound μ_all :=
        ((integrable_sum_finset Finset.univ fun e _ ↦
            (integrable_pi_gaussianReal_abs_coord (Sum.inl e)).const_mul _).const_mul _).fun_add
          ((integrable_sum_finset Finset.univ fun i _ ↦
            (integrable_pi_gaussianReal_abs_coord (Sum.inr i)).const_mul _).const_mul _)
      have hF'_meas :
          AEStronglyMeasurable (fun z ↦ guerraLogDeriv t (S n) q h u₀ z) μ_all := by
        simp_rw [guerraLogDeriv_def, guerraFieldMat_def, guerraFieldVec_def]
        refine Measurable.aestronglyMeasurable ?_
        have h1 : Measurable fun z : UpperTriIdx n ⊕ Fin n → ℝ ↦
            (1 / (2 * Real.sqrt u₀)) * ∑ e : UpperTriIdx n,
              Real.sqrt (t * S n e.1.1 e.1.2) * z (Sum.inl e) *
                interpExpect u₀ (canonicalSKMatrix t (S n) fun r ↦ z (Sum.inl r)) h
                  (canonicalSKField q fun k ↦ z (Sum.inr k))
                  (fun σ ↦ isingSpin (σ e.1.1) * isingSpin (σ e.1.2)) :=
          measurable_const.mul (Finset.measurable_sum Finset.univ fun e _ ↦
            (measurable_const.mul (measurable_pi_apply (Sum.inl e))).mul
              ((continuous_interpExpect_u_pair h (fun σ : Fin n → Bool ↦
                  isingSpin (σ e.1.1) * isingSpin (σ e.1.2))).measurable.comp
                (measurable_const.prodMk (measurable_canonicalPair t (S n) q))))
        have h2 : Measurable fun z : UpperTriIdx n ⊕ Fin n → ℝ ↦
            (1 / (2 * Real.sqrt (1 - u₀))) * ∑ i : Fin n,
              Real.sqrt (q i) * z (Sum.inr i) *
                interpExpect u₀ (canonicalSKMatrix t (S n) fun r ↦ z (Sum.inl r)) h
                  (canonicalSKField q fun k ↦ z (Sum.inr k))
                  (fun σ ↦ isingSpin (σ i)) :=
          measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
            (measurable_const.mul (measurable_pi_apply (Sum.inr i))).mul
              ((continuous_interpExpect_u_pair h
                (fun σ : Fin n → Bool ↦ isingSpin (σ i))).measurable.comp
                (measurable_const.prodMk (measurable_canonicalPair t (S n) q))))
        exact h1.sub h2
      have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ_all)
        (F := fun u z ↦ Real.log (interpPartition u (guerraFieldMat t (S n) z) h
          (guerraFieldVec q z)))
        (F' := fun u z ↦ guerraLogDeriv t (S n) q h u z)
        (x₀ := u₀) (s := s) (bound := bound) hs
        (Filter.Eventually.of_forall fun u ↦ (hlog_meas u).aestronglyMeasurable)
        (hlog_int u₀ ⟨hu₀.1.le, hu₀.2.le⟩)
        hF'_meas
        (Filter.Eventually.of_forall fun z u hu ↦ ?_)
        hbound_int
        (Filter.Eventually.of_forall fun z u hu ↦ ?_)
      · exact hparam.2.const_mul (n : ℝ)⁻¹
      · have hlu := hs_sub u hu
        have hu_pos : 0 < u := (half_pos hu₀.1).trans hlu.1
        have h1mu_pos : 0 < 1 - u := (half_pos (sub_pos.mpr hu₀.2)).trans hlu.2
        have hc1_pos : 0 < 1 / (2 * Real.sqrt u) :=
          div_pos one_pos (mul_pos two_pos (Real.sqrt_pos.mpr hu_pos))
        have hc2_pos : 0 < 1 / (2 * Real.sqrt (1 - u)) :=
          div_pos one_pos (mul_pos two_pos (Real.sqrt_pos.mpr h1mu_pos))
        have hc1 : 1 / (2 * Real.sqrt u) ≤ 1 / (2 * Real.sqrt (u₀ / 2)) :=
          one_div_le_one_div_of_le (mul_pos two_pos (Real.sqrt_pos.mpr (half_pos hu₀.1)))
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlu.1.le) zero_le_two)
        have hc2 : 1 / (2 * Real.sqrt (1 - u)) ≤ 1 / (2 * Real.sqrt ((1 - u₀) / 2)) :=
          one_div_le_one_div_of_le
            (mul_pos two_pos (Real.sqrt_pos.mpr (half_pos (sub_pos.mpr hu₀.2))))
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlu.2.le) zero_le_two)
        rw [Real.norm_eq_abs, guerraLogDeriv_def]
        dsimp only [bound]
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_pos hc1_pos]
          refine mul_le_mul hc1
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_))
            (abs_nonneg _) (by positivity)
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
            (abs_interpExpect_le_one _ _ _ _ fun σ ↦ by
              rw [abs_mul, abs_isingSpin, abs_isingSpin, mul_one])
        · rw [abs_mul, abs_of_pos hc2_pos]
          refine mul_le_mul hc2
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_))
            (abs_nonneg _) (by positivity)
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
            (abs_interpExpect_le_one _ _ _ _ fun σ ↦ by rw [abs_isingSpin])
      · have hlu := hs_sub u hu
        exact hasDerivAt_log_interpPartition
          ⟨(half_pos hu₀.1).trans hlu.1, sub_pos.mp ((half_pos (sub_pos.mpr hu₀.2)).trans hlu.2)⟩
          (S n) q h z
    have hrem_bound : ∀ u₀ ∈ Set.Ioo (0 : ℝ) 1,
        |φ' u₀ - (t / (4 * (n : ℝ))) *
          dotProduct (1 - skOverlapFun h ∘ q) (S n *ᵥ (1 - skOverlapFun h ∘ q))| ≤
        (1 / 2 : ℝ) * Real.sqrt (C_r12 / Real.sqrt (K n)) := by
      intro u₀ hu₀
      dsimp only [φ']
      rw [guerra_deriv_identity hu₀ ht0 hS_vp h hq_sol]
      have hsub_eq :
          (t / (4 * (n : ℝ))) *
              dotProduct (1 - skOverlapFun h ∘ q) (S n *ᵥ (1 - skOverlapFun h ∘ q)) -
            (4 * (n : ℝ))⁻¹ * ∫ z : UpperTriIdx n ⊕ Fin n → ℝ,
              ∫ σ₁, ∫ σ₂,
                dotProduct (fun i ↦ isingSpin (σ₁ i) * isingSpin (σ₂ i) - skOverlapFun h (q i))
                  (replicaOverlap t (S n) σ₁ σ₂ - q)
                ∂(interpGibbsMeasure u₀ (guerraFieldMat t (S n) z) h (guerraFieldVec q z))
                ∂(interpGibbsMeasure u₀ (guerraFieldMat t (S n) z) h (guerraFieldVec q z))
              ∂μ_all -
            (t / (4 * (n : ℝ))) *
              dotProduct (1 - skOverlapFun h ∘ q) (S n *ᵥ (1 - skOverlapFun h ∘ q)) =
          -((4 : ℝ)⁻¹ * ∫ z : UpperTriIdx n ⊕ Fin n → ℝ,
              ∫ σ₁, ∫ σ₂,
                (n : ℝ)⁻¹ *
                  dotProduct (fun i ↦ isingSpin (σ₁ i) * isingSpin (σ₂ i) - skOverlapFun h (q i))
                    (replicaOverlap t (S n) σ₁ σ₂ - q)
                ∂(interpGibbsMeasure u₀ (guerraFieldMat t (S n) z) h (guerraFieldVec q z))
                ∂(interpGibbsMeasure u₀ (guerraFieldMat t (S n) z) h (guerraFieldVec q z))
              ∂μ_all) := by
        simp_rw [integral_const_mul]
        ring
      rw [hsub_eq, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4⁻¹)]
      let norm_diff (W₀ : Matrix (Fin n) (Fin n) ℝ) (η₀ : Fin n → ℝ) : ℝ :=
        ∫ σ₁, ∫ σ₂, normN (replicaOverlap t (S n) σ₁ σ₂ - q)
          ∂(interpGibbsMeasure u₀ W₀ h η₀) ∂(interpGibbsMeasure u₀ W₀ h η₀)
      let norm_diff_sq (W₀ : Matrix (Fin n) (Fin n) ℝ) (η₀ : Fin n → ℝ) : ℝ :=
        ∫ σ₁, ∫ σ₂, normN (replicaOverlap t (S n) σ₁ σ₂ - q) ^ 2
          ∂(interpGibbsMeasure u₀ W₀ h η₀) ∂(interpGibbsMeasure u₀ W₀ h η₀)
      let abs_inner (W₀ : Matrix (Fin n) (Fin n) ℝ) (η₀ : Fin n → ℝ) : ℝ :=
        ∫ σ₁, ∫ σ₂,
          (n : ℝ)⁻¹ *
            dotProduct (fun i ↦ isingSpin (σ₁ i) * isingSpin (σ₂ i) - skOverlapFun h (q i))
              (replicaOverlap t (S n) σ₁ σ₂ - q)
          ∂(interpGibbsMeasure u₀ W₀ h η₀) ∂(interpGibbsMeasure u₀ W₀ h η₀)
      have hinner_cont : Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦
          abs_inner p.1 p.2 := by
        have heq : (fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦ abs_inner p.1 p.2) =
            fun p ↦ ∑ σ₁ : Fin n → Bool, ∑ σ₂ : Fin n → Bool,
              ((n : ℝ)⁻¹ *
                dotProduct (fun i ↦ isingSpin (σ₁ i) * isingSpin (σ₂ i) - skOverlapFun h (q i))
                  (replicaOverlap t (S n) σ₁ σ₂ - q)) *
                ((interpGibbsMeasure u₀ p.1 h p.2).real {σ₁} *
                  (interpGibbsMeasure u₀ p.1 h p.2).real {σ₂}) := by
          ext p; dsimp only [abs_inner]
          rw [integral_fintype Integrable.of_finite]
          refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
          rw [smul_eq_mul, integral_fintype Integrable.of_finite, Finset.mul_sum]
          exact Finset.sum_congr rfl fun σ₂ _ ↦ by rw [smul_eq_mul]; ring
        rw [heq]
        exact continuous_sum_finset _ fun σ₁ _ ↦ continuous_sum_finset _ fun σ₂ _ ↦
          continuous_const.mul ((continuous_interpGibbs_singleton u₀ h σ₁).mul
            (continuous_interpGibbs_singleton u₀ h σ₂))
      have hnd_cont : Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦
          norm_diff p.1 p.2 := by
        have heq : (fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦ norm_diff p.1 p.2) =
            fun p ↦ ∑ σ₁ : Fin n → Bool, ∑ σ₂ : Fin n → Bool,
              normN (replicaOverlap t (S n) σ₁ σ₂ - q) *
                ((interpGibbsMeasure u₀ p.1 h p.2).real {σ₁} *
                  (interpGibbsMeasure u₀ p.1 h p.2).real {σ₂}) := by
          ext p; dsimp only [norm_diff]
          rw [integral_fintype Integrable.of_finite]
          refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
          rw [smul_eq_mul, integral_fintype Integrable.of_finite, Finset.mul_sum]
          exact Finset.sum_congr rfl fun σ₂ _ ↦ by rw [smul_eq_mul]; ring
        rw [heq]
        exact continuous_sum_finset _ fun σ₁ _ ↦ continuous_sum_finset _ fun σ₂ _ ↦
          continuous_const.mul ((continuous_interpGibbs_singleton u₀ h σ₁).mul
            (continuous_interpGibbs_singleton u₀ h σ₂))
      have hnd_sq_cont : Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦
          norm_diff_sq p.1 p.2 := by
        have heq : (fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦ norm_diff_sq p.1 p.2) =
            fun p ↦ ∑ σ₁ : Fin n → Bool, ∑ σ₂ : Fin n → Bool,
              normN (replicaOverlap t (S n) σ₁ σ₂ - q) ^ 2 *
                ((interpGibbsMeasure u₀ p.1 h p.2).real {σ₁} *
                  (interpGibbsMeasure u₀ p.1 h p.2).real {σ₂}) := by
          ext p; dsimp only [norm_diff_sq]
          rw [integral_fintype Integrable.of_finite]
          refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
          rw [smul_eq_mul, integral_fintype Integrable.of_finite, Finset.mul_sum]
          exact Finset.sum_congr rfl fun σ₂ _ ↦ by rw [smul_eq_mul]; ring
        rw [heq]
        exact continuous_sum_finset _ fun σ₁ _ ↦ continuous_sum_finset _ fun σ₂ _ ↦
          continuous_const.mul ((continuous_interpGibbs_singleton u₀ h σ₁).mul
            (continuous_interpGibbs_singleton u₀ h σ₂))
      let M_ub : ℝ := ∑ σ₁ : Fin n → Bool, ∑ σ₂ : Fin n → Bool,
        2 * normN (replicaOverlap t (S n) σ₁ σ₂ - q)
      have hinner_pt : ∀ W₀ η₀, |abs_inner W₀ η₀| ≤ 2 * norm_diff W₀ η₀ := fun W₀ η₀ ↦ by
        dsimp only [abs_inner, norm_diff]
        let μG := interpGibbsMeasure u₀ W₀ h η₀
        have hcs : ∀ σ₁ σ₂ : Fin n → Bool,
            |(n : ℝ)⁻¹ *
              dotProduct (fun i ↦ isingSpin (σ₁ i) * isingSpin (σ₂ i) - skOverlapFun h (q i))
                (replicaOverlap t (S n) σ₁ σ₂ - q)| ≤
            2 * normN (replicaOverlap t (S n) σ₁ σ₂ - q) := fun σ₁ σ₂ ↦ by
          have h1 := abs_inv_mul_dotProduct_le_normN hn
            (fun i ↦ isingSpin (σ₁ i) * isingSpin (σ₂ i) - skOverlapFun h (q i))
            (replicaOverlap t (S n) σ₁ σ₂ - q)
          have h2 :
              normN (fun i ↦ isingSpin (σ₁ i) * isingSpin (σ₂ i) - skOverlapFun h (q i)) ≤ 2 := by
            refine (normN_le_sup_norm hn _).trans ?_
            rw [pi_norm_le_iff_of_nonneg (by positivity)]
            intro i; rw [Real.norm_eq_abs]
            have hg0 := skOverlapFun_nonneg h (q i)
            have hg1 := skOverlapFun_le_one h (q i)
            have hs1 : |isingSpin (σ₁ i) * isingSpin (σ₂ i)| = 1 := by
              rw [abs_mul, abs_isingSpin, abs_isingSpin, mul_one]
            exact (abs_sub _ _).trans (by linarith [abs_of_nonneg hg0])
          exact h1.trans (mul_le_mul_of_nonneg_right h2 (normN_nonneg _))
        calc |∫ σ₁, ∫ σ₂,
                (n : ℝ)⁻¹ *
                  dotProduct (fun i ↦ isingSpin (σ₁ i) * isingSpin (σ₂ i) - skOverlapFun h (q i))
                    (replicaOverlap t (S n) σ₁ σ₂ - q) ∂μG ∂μG|
            ≤ ∫ σ₁, |∫ σ₂,
                (n : ℝ)⁻¹ *
                  dotProduct (fun i ↦ isingSpin (σ₁ i) * isingSpin (σ₂ i) - skOverlapFun h (q i))
                    (replicaOverlap t (S n) σ₁ σ₂ - q) ∂μG| ∂μG :=
              abs_integral_le_integral_abs
          _ ≤ ∫ σ₁, ∫ σ₂,
                |(n : ℝ)⁻¹ *
                  dotProduct (fun i ↦ isingSpin (σ₁ i) * isingSpin (σ₂ i) - skOverlapFun h (q i))
                    (replicaOverlap t (S n) σ₁ σ₂ - q)| ∂μG ∂μG :=
              integral_mono Integrable.of_finite Integrable.of_finite
                fun σ₁ ↦ abs_integral_le_integral_abs
          _ ≤ ∫ σ₁, ∫ σ₂, 2 * normN (replicaOverlap t (S n) σ₁ σ₂ - q) ∂μG ∂μG :=
              integral_mono Integrable.of_finite Integrable.of_finite fun σ₁ ↦
                integral_mono Integrable.of_finite Integrable.of_finite fun σ₂ ↦ hcs σ₁ σ₂
          _ = 2 * ∫ σ₁, ∫ σ₂, normN (replicaOverlap t (S n) σ₁ σ₂ - q) ∂μG ∂μG := by
              simp_rw [integral_const_mul]
      have hnd_pt_sq : ∀ W₀ η₀, norm_diff W₀ η₀ ^ 2 ≤ norm_diff_sq W₀ η₀ := fun W₀ η₀ ↦ by
        let μG := interpGibbsMeasure u₀ W₀ h η₀
        let μprod : Measure ((Fin n → Bool) × (Fin n → Bool)) := μG.prod μG
        have heq_nd : norm_diff W₀ η₀ =
            ∫ p : (Fin n → Bool) × (Fin n → Bool),
              normN (replicaOverlap t (S n) p.1 p.2 - q) ∂μprod := by
          dsimp only [norm_diff]
          exact (integral_prod (fun p : (Fin n → Bool) × (Fin n → Bool) ↦
            normN (replicaOverlap t (S n) p.1 p.2 - q)) Integrable.of_finite).symm
        have heq_nd_sq : norm_diff_sq W₀ η₀ =
            ∫ p : (Fin n → Bool) × (Fin n → Bool),
              normN (replicaOverlap t (S n) p.1 p.2 - q) ^ 2 ∂μprod := by
          dsimp only [norm_diff_sq]
          exact (integral_prod (fun p : (Fin n → Bool) × (Fin n → Bool) ↦
            normN (replicaOverlap t (S n) p.1 p.2 - q) ^ 2) Integrable.of_finite).symm
        rw [heq_nd, heq_nd_sq]
        have hcv := (convexOn_pow 2).map_integral_le (continuous_pow 2).continuousOn isClosed_Ici
          (Filter.Eventually.of_forall fun _ ↦ Set.mem_Ici.mpr (normN_nonneg _))
          (Integrable.of_finite : Integrable (fun p : (Fin n → Bool) × (Fin n → Bool) ↦
            normN (replicaOverlap t (S n) p.1 p.2 - q)) μprod)
          (Integrable.of_finite : Integrable (fun p : (Fin n → Bool) × (Fin n → Bool) ↦
            normN (replicaOverlap t (S n) p.1 p.2 - q) ^ 2) μprod)
        simpa [Function.comp_def] using hcv
      have hnd_bdd : ∀ W₀ η₀, |norm_diff W₀ η₀| ≤ M_ub := fun W₀ η₀ ↦ by
        have h1 : |norm_diff W₀ η₀| ≤
            ∑ σ₁ : Fin n → Bool, ∑ σ₂ : Fin n → Bool,
              normN (replicaOverlap t (S n) σ₁ σ₂ - q) := by
          dsimp only [norm_diff]
          rw [abs_of_nonneg (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ normN_nonneg _)]
          calc ∫ σ₁, ∫ σ₂, normN (replicaOverlap t (S n) σ₁ σ₂ - q)
                  ∂(interpGibbsMeasure u₀ W₀ h η₀) ∂(interpGibbsMeasure u₀ W₀ h η₀)
              ≤ ∫ _σ₁, (∑ τ₁ : Fin n → Bool, ∑ τ₂ : Fin n → Bool,
                    normN (replicaOverlap t (S n) τ₁ τ₂ - q))
                  ∂(interpGibbsMeasure u₀ W₀ h η₀) :=
                integral_mono Integrable.of_finite (integrable_const _) fun σ₁ ↦
                  (integral_mono Integrable.of_finite (integrable_const _) fun σ₂ ↦
                    (Finset.single_le_sum (f := fun τ₂ ↦ normN (replicaOverlap t (S n) σ₁ τ₂ - q))
                      (fun _ _ ↦ normN_nonneg _) (Finset.mem_univ σ₂)).trans
                      (Finset.single_le_sum (f := fun τ₁ ↦ ∑ τ₂ : Fin n → Bool,
                        normN (replicaOverlap t (S n) τ₁ τ₂ - q))
                        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ normN_nonneg _)
                        (Finset.mem_univ σ₁))).trans_eq (by simp)
            _ = _ := by simp
        refine h1.trans (Finset.sum_le_sum fun σ₁ _ ↦ Finset.sum_le_sum fun σ₂ _ ↦ ?_)
        nlinarith [normN_nonneg (replicaOverlap t (S n) σ₁ σ₂ - q)]
      have hnd_sq_bdd : ∀ W₀ η₀, |norm_diff_sq W₀ η₀| ≤ M_ub ^ 2 + 1 := fun W₀ η₀ ↦ by
        dsimp only [norm_diff_sq]
        rw [abs_of_nonneg (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
        have hle : ∀ σ₁ σ₂ : Fin n → Bool,
            normN (replicaOverlap t (S n) σ₁ σ₂ - q) ^ 2 ≤ M_ub ^ 2 + 1 := fun σ₁ σ₂ ↦ by
          have h1 : normN (replicaOverlap t (S n) σ₁ σ₂ - q) ≤ M_ub := by
            have h2 := (Finset.single_le_sum (f := fun τ₂ ↦
                2 * normN (replicaOverlap t (S n) σ₁ τ₂ - q))
              (fun _ _ ↦ mul_nonneg zero_le_two (normN_nonneg _)) (Finset.mem_univ σ₂)).trans
              (Finset.single_le_sum (f := fun τ₁ ↦ ∑ τ₂ : Fin n → Bool,
                2 * normN (replicaOverlap t (S n) τ₁ τ₂ - q))
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                  mul_nonneg zero_le_two (normN_nonneg _))
                (Finset.mem_univ σ₁))
            dsimp only [M_ub]; linarith [normN_nonneg (replicaOverlap t (S n) σ₁ σ₂ - q)]
          have hsq := pow_le_pow_left₀ (normN_nonneg _) h1 2
          linarith
        calc ∫ σ₁, ∫ σ₂, normN (replicaOverlap t (S n) σ₁ σ₂ - q) ^ 2
                ∂(interpGibbsMeasure u₀ W₀ h η₀) ∂(interpGibbsMeasure u₀ W₀ h η₀)
            ≤ ∫ _σ₁, (M_ub ^ 2 + 1) ∂(interpGibbsMeasure u₀ W₀ h η₀) :=
              integral_mono Integrable.of_finite (integrable_const _) fun σ₁ ↦
                (integral_mono Integrable.of_finite (integrable_const _) (hle σ₁)).trans_eq
                  (by simp)
          _ = M_ub ^ 2 + 1 := by simp
      have hinner_int_all : Integrable (fun z : UpperTriIdx n ⊕ Fin n → ℝ ↦
          abs_inner (guerraFieldMat t (S n) z) (guerraFieldVec q z)) μ_all := by
        simp_rw [guerraFieldMat_def, guerraFieldVec_def]
        exact integrable_all_cont_bound t (S n) q (F := abs_inner) hinner_cont
          (B := 2 * M_ub) fun W₀ η₀ ↦ (hinner_pt W₀ η₀).trans (by
            have h1 := hnd_bdd W₀ η₀
            rw [abs_of_nonneg (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ normN_nonneg _)]
              at h1
            linarith)
      have hnd_int_all : Integrable (fun z : UpperTriIdx n ⊕ Fin n → ℝ ↦
          norm_diff (guerraFieldMat t (S n) z) (guerraFieldVec q z)) μ_all := by
        simp_rw [guerraFieldMat_def, guerraFieldVec_def]
        exact integrable_all_cont_bound t (S n) q (F := norm_diff) hnd_cont hnd_bdd
      have hnd_sq_int_all : Integrable (fun z : UpperTriIdx n ⊕ Fin n → ℝ ↦
          norm_diff_sq (guerraFieldMat t (S n) z) (guerraFieldVec q z)) μ_all := by
        simp_rw [guerraFieldMat_def, guerraFieldVec_def]
        exact integrable_all_cont_bound t (S n) q (F := norm_diff_sq) hnd_sq_cont hnd_sq_bdd
      have hcan_I := isInterpolatedSKField_canonical (q := q) ht0 hS_vp hq_nn
      have hR12_can := hR12 hn ⟨hu₀.1.le, hu₀.2.le⟩ hcan_I
      have hmp_sum : MeasurePreserving
          (MeasurableEquiv.sumPiEquivProdPi (fun _ : UpperTriIdx n ⊕ Fin n ↦ ℝ))
          μ_all ((stdUpperGaussianMeasure n).prod (stdFieldGaussianMeasure n)) := by
        rw [stdUpperGaussianMeasure_def, stdFieldGaussianMeasure_def]
        exact measurePreserving_sumPiEquivProdPi _
      have hnd_sq_eq : (∫ z : UpperTriIdx n ⊕ Fin n → ℝ,
            norm_diff_sq (guerraFieldMat t (S n) z) (guerraFieldVec q z) ∂μ_all) =
          ∫ p : (UpperTriIdx n → ℝ) × (Fin n → ℝ),
            norm_diff_sq (canonicalSKMatrix t (S n) p.1) (canonicalSKField q p.2)
              ∂((stdUpperGaussianMeasure n).prod (stdFieldGaussianMeasure n)) := by
        rw [← hmp_sum.integral_comp' (fun p : (UpperTriIdx n → ℝ) × (Fin n → ℝ) ↦
          norm_diff_sq (canonicalSKMatrix t (S n) p.1) (canonicalSKField q p.2))]
        simp only [guerraFieldMat_def, guerraFieldVec_def]
        rfl
      have h1 : |∫ z, abs_inner (guerraFieldMat t (S n) z) (guerraFieldVec q z) ∂μ_all| ≤
          2 * ∫ z, norm_diff (guerraFieldMat t (S n) z) (guerraFieldVec q z) ∂μ_all := by
        calc |∫ z, abs_inner (guerraFieldMat t (S n) z) (guerraFieldVec q z) ∂μ_all|
            ≤ ∫ z, |abs_inner (guerraFieldMat t (S n) z) (guerraFieldVec q z)| ∂μ_all :=
              abs_integral_le_integral_abs
          _ ≤ ∫ z, 2 * norm_diff (guerraFieldMat t (S n) z) (guerraFieldVec q z) ∂μ_all :=
              integral_mono hinner_int_all.abs (hnd_int_all.const_mul 2)
                fun z ↦ hinner_pt _ _
          _ = 2 * ∫ z, norm_diff (guerraFieldMat t (S n) z) (guerraFieldVec q z) ∂μ_all :=
              integral_const_mul _ _
      have h2 : ∫ z, norm_diff (guerraFieldMat t (S n) z) (guerraFieldVec q z) ∂μ_all ≤
          Real.sqrt
            (∫ z, norm_diff_sq (guerraFieldMat t (S n) z) (guerraFieldVec q z) ∂μ_all) := by
        refine Real.le_sqrt_of_sq_le ?_
        have hcv := (convexOn_pow 2).map_integral_le (continuous_pow 2).continuousOn isClosed_Ici
          (Filter.Eventually.of_forall fun z ↦ Set.mem_Ici.mpr (by
            dsimp only [norm_diff]
            exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ normN_nonneg _))
          hnd_int_all (by
            simp_rw [Function.comp_def, guerraFieldMat_def, guerraFieldVec_def]
            exact integrable_all_cont_bound t (S n) q
              (F := fun W₀ η₀ ↦ norm_diff W₀ η₀ ^ 2) (hnd_cont.pow 2) (B := M_ub ^ 2 + 1)
              fun W₀ η₀ ↦ by
                have hb := hnd_bdd W₀ η₀
                rw [abs_pow]
                exact (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans (by linarith))
        refine hcv.trans (integral_mono ?_ hnd_sq_int_all fun z ↦ hnd_pt_sq _ _)
        simp_rw [guerraFieldMat_def, guerraFieldVec_def]
        exact integrable_all_cont_bound t (S n) q
          (F := fun W₀ η₀ ↦ norm_diff W₀ η₀ ^ 2) (hnd_cont.pow 2) (B := M_ub ^ 2 + 1)
          fun W₀ η₀ ↦ by
            rw [abs_pow]
            exact (pow_le_pow_left₀ (abs_nonneg _) (hnd_bdd W₀ η₀) 2).trans (by linarith)
      have h3 : (∫ z, norm_diff_sq (guerraFieldMat t (S n) z) (guerraFieldVec q z) ∂μ_all) ≤
          C_r12 / Real.sqrt (K n) := by
        rw [hnd_sq_eq]; exact hR12_can
      have h4 : Real.sqrt (∫ z, norm_diff_sq (guerraFieldMat t (S n) z) (guerraFieldVec q z)
            ∂μ_all) ≤ Real.sqrt (C_r12 / Real.sqrt (K n)) := Real.sqrt_le_sqrt h3
      have h5 := h1.trans (mul_le_mul_of_nonneg_left (h2.trans h4) zero_le_two)
      calc (4 : ℝ)⁻¹ * |∫ z, abs_inner (guerraFieldMat t (S n) z) (guerraFieldVec q z) ∂μ_all|
          ≤ 4⁻¹ * (2 * Real.sqrt (C_r12 / Real.sqrt (K n))) :=
            mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = (1 / 2 : ℝ) * Real.sqrt (C_r12 / Real.sqrt (K n)) := by ring
    let Q_const : ℝ := (t / (4 * (n : ℝ))) *
      dotProduct (1 - skOverlapFun h ∘ q) (S n *ᵥ (1 - skOverlapFun h ∘ q))
    let ψ : ℝ → ℝ := fun u ↦ φ u - Q_const * u
    have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) :=
      hphi_cont.sub (continuousOn_const.mul continuousOn_id)
    have hψ_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ψ (φ' u - Q_const) u := fun u hu ↦
      ((hphi_deriv u hu).sub ((hasDerivAt_id u).const_mul Q_const)).congr_deriv (by ring)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ (fun u ↦ φ' u - Q_const) zero_lt_one
      hψ_cont hψ_deriv
    have hdiff_eq : skFreeEnergy (P n) (W n) h - asympFreeEnergy t h (S n) q =
        ψ 1 - ψ 0 := by
      dsimp only [ψ, Q_const]
      rw [hphi_one, hphi_zero, asympFreeEnergy_def]
      ring
    have hslope_eq : ψ 1 - ψ 0 = φ' c - Q_const := by
      field_simp [one_ne_zero] at hslope
      linarith
    rw [hdiff_eq, hslope_eq]
    exact hrem_bound c hc
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hK.isSparsityScale.tendsto_atTop.eventually_gt_atTop
    ((C_r12 / (2 * ε) ^ 2) ^ 2))
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one (le_of_max_le_right hn)
  have hKn_gt : (C_r12 / (2 * ε) ^ 2) ^ 2 < K n := hN n (le_of_max_le_left hn)
  have hKn_pos : 0 < K n := hK.isSparsityScale.pos hn_pos
  have hsqrt_gt : C_r12 / (2 * ε) ^ 2 < Real.sqrt (K n) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ C_r12 / (2 * ε) ^ 2)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hKn_gt
  have hdiv_lt : C_r12 / Real.sqrt (K n) < (2 * ε) ^ 2 :=
    (div_lt_iff₀ (Real.sqrt_pos.mpr hKn_pos)).mpr
      ((div_lt_iff₀ (by positivity : 0 < (2 * ε) ^ 2)).mp hsqrt_gt |>.trans_eq (mul_comm _ _))
  have hrt_lt : Real.sqrt (C_r12 / Real.sqrt (K n)) < 2 * ε := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * ε)]
    exact Real.sqrt_lt_sqrt (div_nonneg hC_r12_pos.le (Real.sqrt_nonneg _)) hdiv_lt
  rw [Real.dist_eq, sub_zero]
  exact (hmain_bound hn_pos).trans_lt (by linarith)

/-! ### Doubly stochastic reduction (Corollary 3) -/

/-- If $(S^{(n)})$ is a variance-profile sequence and $S^{(n)}$ is doubly stochastic for all
$n \ge 2$, then $\boldsymbol{C}_{\mathrm{row}} = \sup_{n > 0} \lvert\!\lvert\!\lvert S^{(n)}
\rvert\!\rvert\!\rvert = 1$. -/
theorem cRow_eq_one_of_doublyStochastic {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ}
    (hS_vp : IsVarianceProfileSeq S)
    (hS_ds : ∀ n : ℕ, 2 ≤ n → S n ∈ doublyStochastic ℝ (Fin n)) :
    cRow S = 1 := by
  have hle : cRow S ≤ 1 := by
    rw [cRow_def]
    refine ciSup_le fun n ↦ ?_
    rcases Nat.lt_or_ge n.1 2 with hn2 | hn2
    · have hn1 : n.1 = 1 := by omega
      have hvp1 := isVarianceProfileSeq_iff.mp hS_vp 1 zero_lt_one
      rw [rowSumNorm_le_iff _ zero_le_one]
      intro i
      rcases n with ⟨m, hm⟩
      dsimp only at hn1 i ⊢
      subst hn1
      have hi0 : i = (0 : Fin 1) := Subsingleton.elim i 0
      subst hi0
      simp [hvp1.diag_zero 0]
    · have hds := hS_ds n.1 hn2
      rw [rowSumNorm_le_iff _ zero_le_one]
      intro i
      have hsum := sum_row_of_mem_doublyStochastic hds i
      exact (calc ∑ j : Fin n.1, |S n.1 i j|
          = ∑ j : Fin n.1, S n.1 i j :=
            Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (nonneg_of_mem_doublyStochastic hds)
        _ = 1 := hsum).le
  have hge : 1 ≤ cRow S := by
    rw [cRow_def]
    have hbdd : BddAbove (Set.range fun n : {n : ℕ // 0 < n} ↦ rowSumNorm (S n.1)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨n, rfl⟩
      rcases Nat.lt_or_ge n.1 2 with hn2 | hn2
      · have hn1 : n.1 = 1 := by omega
        have hvp1 := isVarianceProfileSeq_iff.mp hS_vp 1 zero_lt_one
        rw [rowSumNorm_le_iff _ zero_le_one]
        intro i
        rcases n with ⟨m, hm⟩
        dsimp only at hn1 i ⊢
        subst hn1
        have hi0 : i = (0 : Fin 1) := Subsingleton.elim i 0
        subst hi0
        simp [hvp1.diag_zero 0]
      · have hds := hS_ds n.1 hn2
        rw [rowSumNorm_le_iff _ zero_le_one]
        intro i
        exact (calc ∑ j : Fin n.1, |S n.1 i j|
            = ∑ j : Fin n.1, S n.1 i j :=
              Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (nonneg_of_mem_doublyStochastic hds)
          _ = 1 := sum_row_of_mem_doublyStochastic hds i).le
    have h2 : 1 ≤ rowSumNorm (S 2) := by
      have hds2 := hS_ds 2 le_rfl
      have hS2_nn : ∀ i j : Fin 2, 0 ≤ S 2 i j := fun _ _ ↦ nonneg_of_mem_doublyStochastic hds2
      calc (1 : ℝ) = ∑ j : Fin 2, S 2 0 j := (sum_row_of_mem_doublyStochastic hds2 0).symm
        _ ≤ rowSumNorm (S 2) := sum_row_le_rowSumNorm_of_nonneg hS2_nn 0
    exact h2.trans (le_ciSup hbdd ⟨2, by decide⟩)
  exact le_antisymm hle hge

/-- For any $n > 0$, $0 < t < \log 2$, and doubly stochastic matrix $S$,
$\mathrm{asympFreeEnergy}\ t\ h\ S\ (\mathrm{overlapSol}\ t\ h\ S) =
\mathrm{bistoFreeEnergy}\ t\ h\ (\mathrm{scalarOverlapSol}\ t\ h)$. -/
theorem asympFreeEnergy_eq_bistoFreeEnergy {n : ℕ} (hn : 0 < n) {t : ℝ} (ht_pos : 0 < t)
    (ht_log : t < Real.log 2) (h : ℝ) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS_ds : S ∈ doublyStochastic ℝ (Fin n)) :
    asympFreeEnergy t h S (overlapSol t h S) =
      bistoFreeEnergy t h (scalarOverlapSol t h) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hS_nn : ∀ i j : Fin n, 0 ≤ S i j := fun _ _ ↦ nonneg_of_mem_doublyStochastic hS_ds
  have hS_row : ∀ i : Fin n, ∑ j : Fin n, S i j = 1 := sum_row_of_mem_doublyStochastic hS_ds
  have hq_const : overlapSol t h S = fun _ ↦ scalarOverlapSol t h :=
    overlapSol_eq_const_scalarOverlapSol (h := h) ht_pos.le ht_log hS_nn hS_row
  have hsc := isScalarOverlapSolution_scalarOverlapSol (h := h) ht_pos.le
    (ht_log.trans log_two_lt_one)
  have hg_eq : skOverlapFun h (scalarOverlapSol t h) = scalarOverlapSol t h / t := by
    have h1 := (isScalarOverlapSolution_iff.mp hsc).2
    field_simp [ht_pos.ne'] at h1 ⊢
    linarith
  rw [asympFreeEnergy_def, bistoFreeEnergy_def, hq_const]
  have hmid : (n : ℝ)⁻¹ * ∑ _i : Fin n,
      ∫ ξ, Real.log (Real.cosh (Real.sqrt (scalarOverlapSol t h) * ξ + h)) ∂gaussianReal 0 1 =
      ∫ ξ, Real.log (Real.cosh (Real.sqrt (scalarOverlapSol t h) * ξ + h)) ∂gaussianReal 0 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ hn'.ne']
  have hquad : (t / (4 * (n : ℝ))) *
      dotProduct (1 - skOverlapFun h ∘ (fun _ ↦ scalarOverlapSol t h))
        (S *ᵥ (1 - skOverlapFun h ∘ (fun _ ↦ scalarOverlapSol t h))) =
      (t / 4) * (1 - scalarOverlapSol t h / t) ^ 2 := by
    simp only [dotProduct, Pi.sub_apply, Pi.one_apply, Function.comp_apply, Matrix.mulVec, hg_eq]
    have hrow_sum : ∀ i : Fin n,
        (∑ j : Fin n, S i j * (1 - scalarOverlapSol t h / t)) = 1 - scalarOverlapSol t h / t :=
      fun i ↦ by rw [← Finset.sum_mul, hS_row i, one_mul]
    simp_rw [hrow_sum]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn'.ne']
  rw [hmid, hquad]

/-- Any $1 \times 1$ variance-profile matrix is identically zero and cannot be doubly stochastic,
explaining the $n \ge 2$ hypothesis in `corollary_bisto` (`arxiv.tex`, lines 371--383). -/
theorem not_mem_doublyStochastic_one_of_isVarianceProfile {S : Matrix (Fin 1) (Fin 1) ℝ}
    (hS : IsVarianceProfile S) :
    S = 0 ∧ S ∉ doublyStochastic ℝ (Fin 1) := by
  have hzero : S = 0 := by
    ext i j
    fin_cases i; fin_cases j
    exact hS.diag_zero 0
  refine ⟨hzero, fun hds ↦ ?_⟩
  have hsum := sum_row_of_mem_doublyStochastic hds 0
  simp [hzero] at hsum

/-- **Corollary 3** (`arxiv.tex`, lines 371--383):
If $S^{(n)}$ is doubly stochastic for all $n \ge 2$ (noting $S^{(1)} = 0$ cannot be doubly
stochastic by zero diagonal; see `not_mem_doublyStochastic_one_of_isVarianceProfile`),
then under Assumptions 1 and 2 ($0 < t < \log 2$),
$F_n \to \log 2 + \mathbb{E}\log\cosh(\sqrt{q}\,\xi + h) + \frac{t}{4}(1 - q/t)^2$ where $q$ is
the unique solution to $q = t g(q)$ on $\mathbb{R}_+$. -/
theorem corollary_bisto {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ}
    {Cs t : ℝ} (hK : SatisfiesAssK S K Cs) (ht_pos : 0 < t) (ht_log : t < Real.log 2)
    (hS_ds : ∀ n : ℕ, 2 ≤ n → S n ∈ doublyStochastic ℝ (Fin n)) (h : ℝ)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ} (hW : IsSKMatrixSeq t S P W) :
    Tendsto (fun n ↦ skFreeEnergy (P n) (W n) h) atTop
      (𝓝 (bistoFreeEnergy t h (scalarOverlapSol t h))) := by
  have hcRow : cRow S = 1 := cRow_eq_one_of_doublyStochastic hK.isVarianceProfileSeq hS_ds
  have ht_ass : SatisfiesAssHT t S := by
    rw [satisfiesAssHT_iff, hcRow, mul_one]
    exact ⟨ht_pos, ht_log⟩
  have hF_diff := (theorem_freeEnergy hK ht_ass h hW).2
  have hF_ev : ∀ᶠ n in atTop,
      asympFreeEnergy t h (S n) (overlapSol t h (S n)) =
        bistoFreeEnergy t h (scalarOverlapSol t h) := by
    rw [eventually_atTop]
    refine ⟨2, fun n hn ↦ asympFreeEnergy_eq_bistoFreeEnergy (by omega) ht_pos ht_log h
      (hS_ds n hn)⟩
  have hlim_sub : Tendsto (fun n ↦ skFreeEnergy (P n) (W n) h -
      bistoFreeEnergy t h (scalarOverlapSol t h)) atTop (𝓝 0) :=
    hF_diff.congr' (hF_ev.mono fun n hn ↦ by rw [hn])
  simpa using hlim_sub.add (tendsto_const_nhds (x := bistoFreeEnergy t h (scalarOverlapSol t h)))

end Papers.arxiv_2604_25535
