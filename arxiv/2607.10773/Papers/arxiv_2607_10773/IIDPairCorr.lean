module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqin Tang, Qing-Long Zhou, "Weak
   Inhomogeneous Poissonian Pair Correlation and Equidistribution", arXiv:2607.10773,
   https://arxiv.org/abs/2607.10773. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10773.Autocorrelation
public import Mathlib.Probability.Moments.Variance

import Papers.arxiv_2607_10773.SubseqSandwich
import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.PSeries

/-!
# Independent Pair Correlation Variance Bound and Almost-Sure Limit

This module formalizes the second half of Lemma 3.1 (`\label{lemma for theorem 1.2}`) of
Tang and Zhou (`arXiv:2607.10773v2`), proved under standard Lean axioms:

- **Variance bound (`variance_weakPairCorrFn_le`)**: expresses $R_N(\gamma, s, \delta)$ as a scaled
  sum of indicator variables over `(Finset.Icc 1 N).offDiag`, shows disjoint index pairs have zero
  covariance via `iIndepFun`, bounds overlapping-pair covariances via the $L^2(\mathbb{T})$
  Cauchy--Schwarz bound on `circleAutocorr g`, and obtains
  $\mathrm{Var}[R_N(\gamma, s, \delta); \mathbb{P}] \le C / N^{1 - \delta}$ for all $N \ge 1$.
- **Almost-sure convergence (`ae_tendsto_weakPairCorrFn_of_iIndep_dist`)**: applies Chebyshev's
  inequality and the first Borel--Cantelli lemma along $M_m = (m + 1)^k$ with
  $k = \lceil 2 / (1 - \delta) \rceil + 1$ for every positive rational
  $s = q \in \mathbb{Q}_{>0}$, then extends to all $s > 0$ via `tendsto_weakPairCorrFn_of_subseq`
  for every $\gamma \in \mathbb{R}$ (including $\gamma \in (0, 1 / 2]$).

## Main declarations

- `Papers.«arxiv-2607.10773».variance_weakPairCorrFn_le_explicit`
- `Papers.«arxiv-2607.10773».variance_weakPairCorrFn_le`
- `Papers.«arxiv-2607.10773».ae_tendsto_weakPairCorrFn_of_iIndep_dist`

## Source correspondence

- Section 3 (`\label{lemma for theorem 1.2}`): `variance_weakPairCorrFn_le`,
  `ae_tendsto_weakPairCorrFn_of_iIndep_dist`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace Papers.arxiv_2607_10773

/-! ### Pair Indicators and Covariance Estimates -/

private noncomputable def pairIndicator {Ω : Type*} (X : ℕ → Ω → ℝ) (γ s δ : ℝ) (N : ℕ)
    (p : ℕ × ℕ) (ω : Ω) : ℝ :=
  (Metric.closedBall (γ : UnitAddCircle) (s / (N : ℝ) ^ δ)).indicator (fun _ ↦ (1 : ℝ))
    ((X p.1 ω - X p.2 ω : ℝ) : UnitAddCircle)

private lemma weakPairCorrFn_eq_inv_mul_sum {Ω : Type*} (X : ℕ → Ω → ℝ) (γ s δ : ℝ) (N : ℕ)
    (ω : Ω) :
    weakPairCorrFn (fun n ↦ X n ω) γ s δ N =
      ((N : ℝ) ^ ((2 : ℝ) - δ))⁻¹ *
        ∑ p ∈ (Finset.Icc 1 N).offDiag, pairIndicator X γ s δ N p ω := by
  classical
  rw [weakPairCorrFn_def, div_eq_inv_mul]
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [pairIndicator, Set.indicator_apply, Metric.mem_closedBall, dist_eq_norm,
    ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq, Real.distInt_def,
    apply_ite ((↑) : ℕ → ℝ), Nat.cast_one, Nat.cast_zero]

private lemma measurable_pairIndicator {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ n : ℕ, Measurable (X n)) (γ s δ : ℝ) (N : ℕ) (p : ℕ × ℕ) :
    Measurable (pairIndicator X γ s δ N p) := by
  have hdiff : Measurable fun ω ↦ ((X p.1 ω - X p.2 ω : ℝ) : UnitAddCircle) :=
    AddCircle.measurable_mk'.comp ((hX_meas p.1).sub (hX_meas p.2))
  exact (measurable_const.indicator measurableSet_closedBall).comp hdiff

private lemma pairIndicator_nonneg {Ω : Type*} (X : ℕ → Ω → ℝ) (γ s δ : ℝ) (N : ℕ)
    (p : ℕ × ℕ) (ω : Ω) :
    0 ≤ pairIndicator X γ s δ N p ω :=
  Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

private lemma pairIndicator_le_one {Ω : Type*} (X : ℕ → Ω → ℝ) (γ s δ : ℝ) (N : ℕ)
    (p : ℕ × ℕ) (ω : Ω) :
    pairIndicator X γ s δ N p ω ≤ 1 := by
  classical
  rw [pairIndicator, Set.indicator_apply]
  split_ifs <;> norm_num

private lemma memLp_pairIndicator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} (hX_meas : ∀ n : ℕ, Measurable (X n))
    (γ s δ : ℝ) (N : ℕ) (p : ℕ × ℕ) :
    MemLp (pairIndicator X γ s δ N p) 2 P :=
  memLp_of_bounded
    (Filter.Eventually.of_forall fun ω ↦
      ⟨pairIndicator_nonneg X γ s δ N p ω, pairIndicator_le_one X γ s δ N p ω⟩)
    (measurable_pairIndicator hX_meas γ s δ N p).aestronglyMeasurable 2

private lemma memLp_weakPairCorrFn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} (hX_meas : ∀ n : ℕ, Measurable (X n))
    (γ s δ : ℝ) (N : ℕ) :
    MemLp (fun ω ↦ weakPairCorrFn (fun n ↦ X n ω) γ s δ N) 2 P := by
  have heq : (fun ω ↦ weakPairCorrFn (fun n ↦ X n ω) γ s δ N) =
      fun ω ↦ ((N : ℝ) ^ ((2 : ℝ) - δ))⁻¹ *
        ∑ p ∈ (Finset.Icc 1 N).offDiag, pairIndicator X γ s δ N p ω :=
    funext fun ω ↦ weakPairCorrFn_eq_inv_mul_sum X γ s δ N ω
  rw [heq]
  refine MemLp.const_mul ?_ _
  have hsum_fn :
      (fun ω ↦ ∑ p ∈ (Finset.Icc 1 N).offDiag, pairIndicator X γ s δ N p ω) =
        ∑ p ∈ (Finset.Icc 1 N).offDiag, pairIndicator X γ s δ N p := by
    ext ω
    simp only [Finset.sum_apply]
  rw [hsum_fn]
  refine Finset.sum_induction (fun p ↦ pairIndicator X γ s δ N p)
    (fun f ↦ MemLp f 2 P) (fun _ _ hf hg ↦ hf.add hg) MemLp.zero ?_
  intro p _
  exact memLp_pairIndicator hX_meas γ s δ N p

private lemma indepFun_pairIndicator_of_disjoint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ n : ℕ, Measurable (X n))
    (hX_indep : ProbabilityTheory.iIndepFun X P) (γ s δ : ℝ) (N : ℕ) {p q : ℕ × ℕ}
    (hdisj : Disjoint ({p.1, p.2} : Finset ℕ) {q.1, q.2}) :
    IndepFun (pairIndicator X γ s δ N p) (pairIndicator X γ s δ N q) P := by
  let S : Finset ℕ := {p.1, p.2}
  let T : Finset ℕ := {q.1, q.2}
  have hind := hX_indep.indepFun_finset S T hdisj hX_meas
  let φ : (S → ℝ) → ℝ := fun f ↦
    (Metric.closedBall (γ : UnitAddCircle) (s / (N : ℝ) ^ δ)).indicator (fun _ ↦ (1 : ℝ))
      ((f ⟨p.1, by simp [S]⟩ - f ⟨p.2, by simp [S]⟩ : ℝ) : UnitAddCircle)
  let ψ : (T → ℝ) → ℝ := fun f ↦
    (Metric.closedBall (γ : UnitAddCircle) (s / (N : ℝ) ^ δ)).indicator (fun _ ↦ (1 : ℝ))
      ((f ⟨q.1, by simp [T]⟩ - f ⟨q.2, by simp [T]⟩ : ℝ) : UnitAddCircle)
  have hφ : Measurable φ :=
    (measurable_const.indicator measurableSet_closedBall).comp
      (AddCircle.measurable_mk'.comp
        ((measurable_pi_apply _).sub (measurable_pi_apply _)))
  have hψ : Measurable ψ :=
    (measurable_const.indicator measurableSet_closedBall).comp
      (AddCircle.measurable_mk'.comp
        ((measurable_pi_apply _).sub (measurable_pi_apply _)))
  exact hind.comp hφ hψ

private lemma circleAutocorr_le_eLpNorm_sq {g : ℝ → ℝ}
    (hg0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g x)
    (hgL2 : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) (t : UnitAddCircle) :
    circleAutocorr g t ≤ (eLpNorm (circleLiftDensity g) 2 volume).toReal ^ 2 := by
  have hG : MemLp (circleLiftDensity g) 2 (volume : Measure UnitAddCircle) :=
    memLp_circleLiftDensity hgL2
  have hle_eLp : ‖circleAutocorr g t‖ₑ ≤
      eLpNorm (circleLiftDensity g) 2 (volume : Measure UnitAddCircle) *
        eLpNorm (circleLiftDensity g) 2 (volume : Measure UnitAddCircle) := by
    rw [circleAutocorr_def]
    calc
      ‖∫ x : UnitAddCircle, circleLiftDensity g x * circleLiftDensity g (x + t)‖ₑ
          ≤ ∫⁻ x : UnitAddCircle,
              ‖circleLiftDensity g x * circleLiftDensity g (x + t)‖ₑ :=
            eNorm_integral_le_lintegral_eNorm _
      _ ≤ eLpNorm (fun x : UnitAddCircle ↦
              circleLiftDensity g x * circleLiftDensity g (x + t)) 1
            (volume : Measure UnitAddCircle) :=
          lintegral_eNorm_le_eLpNorm_one
      _ ≤ eLpNorm (circleLiftDensity g) 2 (volume : Measure UnitAddCircle) *
            eLpNorm (fun x : UnitAddCircle ↦ circleLiftDensity g (x + t)) 2
              (volume : Measure UnitAddCircle) := by
          have hmul := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos (· * ·) (1 : NNReal)
            continuous_mul (μ := (volume : Measure UnitAddCircle))
            (ae_of_all (volume : Measure UnitAddCircle) fun x ↦ by
              simpa only [NNReal.coe_one, one_mul] using norm_mul_le _ _)
            (r := 1) zero_lt_one (f := circleLiftDensity g)
            (g := fun x : UnitAddCircle ↦ circleLiftDensity g (x + t)) (p := 2) (q := 2)
          simpa only [ENNReal.coe_one, one_mul] using hmul
      _ = eLpNorm (circleLiftDensity g) 2 (volume : Measure UnitAddCircle) *
            eLpNorm (circleLiftDensity g) 2 (volume : Measure UnitAddCircle) := by
          congr 1
          exact eLpNorm_comp_measurePreserving hG.aestronglyMeasurable
            (measurePreserving_add_right volume t)
  have hne : eLpNorm (circleLiftDensity g) 2 (volume : Measure UnitAddCircle) *
      eLpNorm (circleLiftDensity g) 2 (volume : Measure UnitAddCircle) ≠ ⊤ :=
    ENNReal.mul_ne_top hG.eLpNorm_ne_top hG.eLpNorm_ne_top
  have hreal := ENNReal.toReal_mono hne hle_eLp
  rw [Real.eNorm_of_nonneg (circleAutocorr_nonneg hg0 t),
    ENNReal.toReal_ofReal (circleAutocorr_nonneg hg0 t),
    ENNReal.toReal_mul, ← sq] at hreal
  exact hreal

private lemma integral_pairIndicator_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {G g : ℝ → ℝ}
    (hX_meas : ∀ n : ℕ, Measurable (X n))
    (hX_indep : ProbabilityTheory.iIndepFun X P)
    (hX_dist : ∀ n : ℕ, HasDistFunOnUnit (X n) P G)
    (hG : IsAbsContDistFunWithDensity G g)
    (hgL2 : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (γ : ℝ) {s : ℝ} (hs0 : 0 < s) (δ : ℝ) {N : ℕ} (hN : 1 ≤ N)
    {p : ℕ × ℕ} (hp : p ∈ (Finset.Icc 1 N).offDiag) :
    ∫ ω, pairIndicator X γ s δ N p ω ∂P ≤
      2 * (s / (N : ℝ) ^ δ) * (eLpNorm (circleLiftDensity g) 2 volume).toReal ^ 2 := by
  let r : ℝ := s / (N : ℝ) ^ δ
  let B : Set UnitAddCircle := Metric.closedBall (γ : UnitAddCircle) r
  let E : Set Ω := {ω | ((X p.1 ω - X p.2 ω : ℝ) : UnitAddCircle) ∈ B}
  have hEm : MeasurableSet E :=
    measurableSet_closedBall.preimage
      (AddCircle.measurable_mk'.comp ((hX_meas p.1).sub (hX_meas p.2)))
  have hind : (fun ω ↦ pairIndicator X γ s δ N p ω) = E.indicator 1 := by
    classical
    funext ω
    by_cases hω : ((X p.1 ω - X p.2 ω : ℝ) : UnitAddCircle) ∈ B
    · have hball : ((X p.1 ω - X p.2 ω : ℝ) : UnitAddCircle) ∈
          Metric.closedBall (γ : UnitAddCircle) (s / (N : ℝ) ^ δ) := hω
      rw [pairIndicator, Set.indicator_of_mem hball,
        Set.indicator_of_mem (show ω ∈ E from hω), Pi.one_apply]
    · have hball : ((X p.1 ω - X p.2 ω : ℝ) : UnitAddCircle) ∉
          Metric.closedBall (γ : UnitAddCircle) (s / (N : ℝ) ^ δ) := hω
      rw [pairIndicator, Set.indicator_of_notMem hball,
        Set.indicator_of_notMem (show ω ∉ E from hω)]
  have hp_ne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
  rw [hind, integral_indicator_one hEm,
    measureReal_sub_mem_closedBall hX_meas hX_indep hX_dist hG hgL2 hp_ne (γ : UnitAddCircle) r]
  let L2sq : ℝ := (eLpNorm (circleLiftDensity g) 2 volume).toReal ^ 2
  have hL2sq_nn : 0 ≤ L2sq := sq_nonneg _
  have hint_B : IntegrableOn (circleAutocorr g) B (volume : Measure UnitAddCircle) :=
    ((continuous_circleAutocorr hgL2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn
  have hmono : ∫ t in B, circleAutocorr g t ≤ ∫ _ in B, L2sq :=
    setIntegral_mono_on hint_B integrableOn_const measurableSet_closedBall fun t _ ↦
      circleAutocorr_le_eLpNorm_sq hG.1 hgL2 t
  have hr_nn : 0 ≤ r := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    exact div_nonneg hs0.le (Real.rpow_nonneg hNpos.le _)
  have hvol : volume.real B ≤ 2 * r := by
    rw [Measure.real, AddCircle.volume_closedBall]
    have hle : ENNReal.ofReal (min 1 (2 * r)) ≤ ENNReal.ofReal (2 * r) :=
      ENNReal.ofReal_le_ofReal (min_le_right _ _)
    calc
      (ENNReal.ofReal (min 1 (2 * r))).toReal
          ≤ (ENNReal.ofReal (2 * r)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      _ = 2 * r := ENNReal.toReal_ofReal (by linarith)
  calc
    ∫ t in B, circleAutocorr g t ≤ ∫ _ in B, L2sq := hmono
    _ = volume.real B * L2sq := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ (2 * r) * L2sq := mul_le_mul_of_nonneg_right hvol hL2sq_nn

private lemma covariance_pairIndicator_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {G g : ℝ → ℝ}
    (hX_meas : ∀ n : ℕ, Measurable (X n))
    (hX_indep : ProbabilityTheory.iIndepFun X P)
    (hX_dist : ∀ n : ℕ, HasDistFunOnUnit (X n) P G)
    (hG : IsAbsContDistFunWithDensity G g)
    (hgL2 : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (γ : ℝ) {s : ℝ} (hs0 : 0 < s) (δ : ℝ) {N : ℕ} (hN : 1 ≤ N)
    {p q : ℕ × ℕ} (hp : p ∈ (Finset.Icc 1 N).offDiag) :
    cov[pairIndicator X γ s δ N p, pairIndicator X γ s δ N q; P] ≤
      2 * (s / (N : ℝ) ^ δ) * (eLpNorm (circleLiftDensity g) 2 volume).toReal ^ 2 := by
  have hp_mem := memLp_pairIndicator (P := P) hX_meas γ s δ N p
  have hq_mem := memLp_pairIndicator (P := P) hX_meas γ s δ N q
  rw [ProbabilityTheory.covariance_eq_sub hp_mem hq_mem]
  have hp_int_nn : 0 ≤ ∫ ω, pairIndicator X γ s δ N p ω ∂P :=
    integral_nonneg fun ω ↦ pairIndicator_nonneg X γ s δ N p ω
  have hq_int_nn : 0 ≤ ∫ ω, pairIndicator X γ s δ N q ω ∂P :=
    integral_nonneg fun ω ↦ pairIndicator_nonneg X γ s δ N q ω
  have hcov_le :
      (∫ ω, (pairIndicator X γ s δ N p * pairIndicator X γ s δ N q) ω ∂P) -
        (∫ ω, pairIndicator X γ s δ N p ω ∂P) *
          (∫ ω, pairIndicator X γ s δ N q ω ∂P) ≤
        ∫ ω, pairIndicator X γ s δ N p ω * pairIndicator X γ s δ N q ω ∂P := by
    dsimp only [Pi.mul_apply]
    have hmul_nn : 0 ≤ (∫ ω, pairIndicator X γ s δ N p ω ∂P) *
        (∫ ω, pairIndicator X γ s δ N q ω ∂P) := mul_nonneg hp_int_nn hq_int_nn
    linarith
  have hint_mono :
      ∫ ω, pairIndicator X γ s δ N p ω * pairIndicator X γ s δ N q ω ∂P ≤
        ∫ ω, pairIndicator X γ s δ N p ω ∂P := by
    refine integral_mono (hp_mem.integrable_mul hq_mem)
      (hp_mem.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)) fun ω ↦ ?_
    exact mul_le_of_le_one_right (pairIndicator_nonneg X γ s δ N p ω)
      (pairIndicator_le_one X γ s δ N q ω)
  exact hcov_le.trans (hint_mono.trans
    (integral_pairIndicator_le hX_meas hX_indep hX_dist hG hgL2 γ hs0 δ hN hp))

private lemma card_nonDisjoint_offDiag_le (N : ℕ) :
    (((Finset.Icc 1 N).offDiag ×ˢ (Finset.Icc 1 N).offDiag).filter fun pq ↦
      ¬ Disjoint ({pq.1.1, pq.1.2} : Finset ℕ) {pq.2.1, pq.2.2}).card ≤ 4 * N ^ 3 := by
  let S : Finset (ℕ × ℕ) := (Finset.Icc 1 N).offDiag
  let I : Finset ℕ := Finset.Icc 1 N
  have hI_card : I.card = N := by simp [I]
  have hS_sub : S ⊆ I ×ˢ I := fun p hp ↦
    Finset.mem_product.mpr ⟨(Finset.mem_offDiag.mp hp).1, (Finset.mem_offDiag.mp hp).2.1⟩
  have hS_card : S.card ≤ N ^ 2 := by
    calc
      S.card ≤ (I ×ˢ I).card := Finset.card_le_card hS_sub
      _ = N * N := by simp [hI_card]
      _ = N ^ 2 := (sq N).symm
  have hcard_eq :
      ((S ×ˢ S).filter fun pq ↦
        ¬ Disjoint ({pq.1.1, pq.1.2} : Finset ℕ) {pq.2.1, pq.2.2}).card =
        ∑ p ∈ S, (S.filter fun q ↦ ¬ Disjoint ({p.1, p.2} : Finset ℕ) {q.1, q.2}).card := by
    classical
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.card_filter]
  have hfiber : ∀ p ∈ S,
      (S.filter fun q ↦ ¬ Disjoint ({p.1, p.2} : Finset ℕ) {q.1, q.2}).card ≤ 4 * N := by
    intro p _
    let U : Finset (ℕ × ℕ) :=
      (({p.1} ×ˢ I) ∪ ({p.2} ×ˢ I)) ∪ ((I ×ˢ {p.1}) ∪ (I ×ˢ {p.2}))
    have hsub : (S.filter fun q ↦ ¬ Disjoint ({p.1, p.2} : Finset ℕ) {q.1, q.2}) ⊆ U := by
      intro q hq
      simp only [Finset.mem_filter, S, Finset.mem_offDiag, Finset.not_disjoint_iff,
        Finset.mem_insert, Finset.mem_singleton] at hq
      obtain ⟨⟨hq1, hq2, _⟩, k, hk1, hk2⟩ := hq
      simp only [U, Finset.mem_union, Finset.mem_product, Finset.mem_singleton, I]
      rcases hk1 with rfl | rfl <;> rcases hk2 with hk | hk
      · left; left; exact ⟨hk.symm, hq2⟩
      · right; left; exact ⟨hq1, hk.symm⟩
      · left; right; exact ⟨hk.symm, hq2⟩
      · right; right; exact ⟨hq1, hk.symm⟩
    have hU : U.card ≤ 4 * N := by
      have h1 : (({p.1} ×ˢ I) ∪ ({p.2} ×ˢ I)).card ≤ N + N :=
        (Finset.card_union_le _ _).trans (by simp [hI_card])
      have h2 : ((I ×ˢ {p.1}) ∪ (I ×ˢ {p.2})).card ≤ N + N :=
        (Finset.card_union_le _ _).trans (by simp [hI_card])
      exact ((Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)).trans (by omega)
    exact (Finset.card_le_card hsub).trans hU
  calc
    ((S ×ˢ S).filter fun pq ↦
        ¬ Disjoint ({pq.1.1, pq.1.2} : Finset ℕ) {pq.2.1, pq.2.2}).card
        = ∑ p ∈ S, (S.filter fun q ↦ ¬ Disjoint ({p.1, p.2} : Finset ℕ) {q.1, q.2}).card :=
          hcard_eq
    _ ≤ ∑ _p ∈ S, 4 * N := Finset.sum_le_sum hfiber
    _ = S.card * (4 * N) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ N ^ 2 * (4 * N) := Nat.mul_le_mul_right _ hS_card
    _ = 4 * N ^ 3 := by ring

/-! ### Variance Bound for `weakPairCorrFn` -/

/-- Explicit variance bound for the weak inhomogeneous pair correlation function of i.i.d.
random variables with $L^2([0, 1])$ density $g$:
$$\mathrm{Var}[R_N(\gamma, s, \delta); \mathbb{P}] \le
  \frac{8 s \|g_{\mathbb{T}}\|_{L^2(\mathbb{T})}^2}{N^{1 - \delta}} \qquad (N \ge 1).$$ -/
theorem variance_weakPairCorrFn_le_explicit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {G g : ℝ → ℝ}
    (hX_meas : ∀ n : ℕ, Measurable (X n))
    (hX_indep : ProbabilityTheory.iIndepFun X P)
    (hX_dist : ∀ n : ℕ, HasDistFunOnUnit (X n) P G)
    (hG : IsAbsContDistFunWithDensity G g)
    (hgL2 : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (γ : ℝ) {s : ℝ} (hs0 : 0 < s) (δ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ProbabilityTheory.variance (fun ω ↦ weakPairCorrFn (fun n ↦ X n ω) γ s δ N) P ≤
      8 * s * (eLpNorm (circleLiftDensity g) 2 volume).toReal ^ 2 / (N : ℝ) ^ ((1 : ℝ) - δ) := by
  classical
  let S : Finset (ℕ × ℕ) := (Finset.Icc 1 N).offDiag
  have heq : (fun ω ↦ weakPairCorrFn (fun n ↦ X n ω) γ s δ N) =
      fun ω ↦ ((N : ℝ) ^ ((2 : ℝ) - δ))⁻¹ * ∑ p ∈ S, pairIndicator X γ s δ N p ω :=
    funext fun ω ↦ weakPairCorrFn_eq_inv_mul_sum X γ s δ N ω
  rw [heq, ProbabilityTheory.variance_const_mul]
  have hsum_var :
      ProbabilityTheory.variance (fun ω ↦ ∑ p ∈ S, pairIndicator X γ s δ N p ω) P =
        ∑ p ∈ S, ∑ q ∈ S, cov[pairIndicator X γ s δ N p, pairIndicator X γ s δ N q; P] := by
    have hmem : ∀ p ∈ S, MemLp (pairIndicator X γ s δ N p) 2 P :=
      fun p _ ↦ memLp_pairIndicator hX_meas γ s δ N p
    have hsum_fn :
        (fun ω ↦ ∑ p ∈ S, pairIndicator X γ s δ N p ω) = ∑ p ∈ S, pairIndicator X γ s δ N p := by
      ext ω
      simp only [Finset.sum_apply]
    rw [hsum_fn]
    exact ProbabilityTheory.variance_sum' (μ := P) (s := S) hmem
  rw [hsum_var]
  let Mbound : ℝ :=
    2 * (s / (N : ℝ) ^ δ) * (eLpNorm (circleLiftDensity g) 2 volume).toReal ^ 2
  have hprod_sum :
      ∑ p ∈ S, ∑ q ∈ S, cov[pairIndicator X γ s δ N p, pairIndicator X γ s δ N q; P] =
        ∑ pq ∈ (S ×ˢ S).filter (fun pq ↦
            Disjoint ({pq.1.1, pq.1.2} : Finset ℕ) {pq.2.1, pq.2.2}),
          cov[pairIndicator X γ s δ N pq.1, pairIndicator X γ s δ N pq.2; P] +
        ∑ pq ∈ (S ×ˢ S).filter (fun pq ↦
            ¬ Disjoint ({pq.1.1, pq.1.2} : Finset ℕ) {pq.2.1, pq.2.2}),
          cov[pairIndicator X γ s δ N pq.1, pairIndicator X γ s δ N pq.2; P] := by
    rw [← Finset.sum_product']
    exact (Finset.sum_filter_add_sum_filter_not (S ×ˢ S)
      (fun pq ↦ Disjoint ({pq.1.1, pq.1.2} : Finset ℕ) {pq.2.1, pq.2.2})
      (fun pq ↦ cov[pairIndicator X γ s δ N pq.1, pairIndicator X γ s δ N pq.2; P])).symm
  have hdisj_zero :
      ∑ pq ∈ (S ×ˢ S).filter (fun pq ↦
          Disjoint ({pq.1.1, pq.1.2} : Finset ℕ) {pq.2.1, pq.2.2}),
        cov[pairIndicator X γ s δ N pq.1, pairIndicator X γ s δ N pq.2; P] = 0 := by
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    have hdisj := (Finset.mem_filter.mp hpq).2
    exact (indepFun_pairIndicator_of_disjoint hX_meas hX_indep γ s δ N hdisj).covariance_eq_zero
      (memLp_pairIndicator hX_meas γ s δ N pq.1) (memLp_pairIndicator hX_meas γ s δ N pq.2)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hMbound_nn : 0 ≤ Mbound := by
    have hr_nn : 0 ≤ s / (N : ℝ) ^ δ := div_nonneg hs0.le (Real.rpow_nonneg hNpos.le _)
    exact mul_nonneg (mul_nonneg (by norm_num) hr_nn) (sq_nonneg _)
  have hnd_le :
      ∑ pq ∈ (S ×ˢ S).filter (fun pq ↦
          ¬ Disjoint ({pq.1.1, pq.1.2} : Finset ℕ) {pq.2.1, pq.2.2}),
        cov[pairIndicator X γ s δ N pq.1, pairIndicator X γ s δ N pq.2; P] ≤
        4 * (N : ℝ) ^ 3 * Mbound := by
    have h1 :
        ∑ pq ∈ (S ×ˢ S).filter (fun pq ↦
            ¬ Disjoint ({pq.1.1, pq.1.2} : Finset ℕ) {pq.2.1, pq.2.2}),
          cov[pairIndicator X γ s δ N pq.1, pairIndicator X γ s δ N pq.2; P] ≤
          ∑ _pq ∈ (S ×ˢ S).filter (fun pq ↦
              ¬ Disjoint ({pq.1.1, pq.1.2} : Finset ℕ) {pq.2.1, pq.2.2}), Mbound := by
      refine Finset.sum_le_sum fun pq hpq ↦ ?_
      have hp : pq.1 ∈ S := (Finset.mem_product.mp (Finset.mem_filter.mp hpq).1).1
      exact covariance_pairIndicator_le hX_meas hX_indep hX_dist hG hgL2 γ hs0 δ hN hp
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hcardR :
        (((S ×ˢ S).filter fun pq ↦
          ¬ Disjoint ({pq.1.1, pq.1.2} : Finset ℕ) {pq.2.1, pq.2.2}).card : ℝ) ≤
          4 * (N : ℝ) ^ 3 := by
      exact_mod_cast card_nonDisjoint_offDiag_le N
    exact h1.trans (mul_le_mul_of_nonneg_right hcardR hMbound_nn)
  rw [hprod_sum, hdisj_zero, zero_add]
  have hscale :
      (((N : ℝ) ^ ((2 : ℝ) - δ))⁻¹) ^ 2 * (4 * (N : ℝ) ^ 3 * Mbound) =
        8 * s * (eLpNorm (circleLiftDensity g) 2 volume).toReal ^ 2 / (N : ℝ) ^ ((1 : ℝ) - δ) := by
    have hpow2 : ((N : ℝ) ^ ((2 : ℝ) - δ)) ^ 2 = (N : ℝ) ^ ((4 : ℝ) - 2 * δ) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ ((2 : ℝ) - δ)) 2,
        ← Real.rpow_mul hNpos.le, Nat.cast_ofNat]
      congr 1
      ring
    have hpow3 : (N : ℝ) ^ (3 : ℕ) = (N : ℝ) ^ (3 : ℝ) := (Real.rpow_natCast (N : ℝ) 3).symm
    have hpow_div :
        (N : ℝ) ^ (3 : ℝ) / (N : ℝ) ^ δ / (N : ℝ) ^ ((4 : ℝ) - 2 * δ) =
          ((N : ℝ) ^ ((1 : ℝ) - δ))⁻¹ := by
      rw [← Real.rpow_sub hNpos, ← Real.rpow_sub hNpos, ← Real.rpow_neg hNpos.le]
      congr 1
      ring
    simp only [Mbound, inv_pow, hpow2, hpow3]
    calc
      ((N : ℝ) ^ ((4 : ℝ) - 2 * δ))⁻¹ *
          (4 * (N : ℝ) ^ (3 : ℝ) *
            (2 * (s / (N : ℝ) ^ δ) * (eLpNorm (circleLiftDensity g) 2 volume).toReal ^ 2))
          = (8 * s * (eLpNorm (circleLiftDensity g) 2 volume).toReal ^ 2) *
              ((N : ℝ) ^ (3 : ℝ) / (N : ℝ) ^ δ / (N : ℝ) ^ ((4 : ℝ) - 2 * δ)) := by ring
      _ = (8 * s * (eLpNorm (circleLiftDensity g) 2 volume).toReal ^ 2) *
            ((N : ℝ) ^ ((1 : ℝ) - δ))⁻¹ := by rw [hpow_div]
      _ = 8 * s * (eLpNorm (circleLiftDensity g) 2 volume).toReal ^ 2 /
            (N : ℝ) ^ ((1 : ℝ) - δ) := (div_eq_mul_inv _ _).symm
  exact (mul_le_mul_of_nonneg_left hnd_le (sq_nonneg _)).trans_eq hscale

/-- Variance bound for `weakPairCorrFn` of i.i.d. random variables with $L^2([0, 1])$ density:
there exists a constant $C \ge 0$ independent of $N$ such that
$\mathrm{Var}[R_N(\gamma, s, \delta); \mathbb{P}] \le C / N^{1 - \delta}$ for all $N \ge 1$. -/
theorem variance_weakPairCorrFn_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {G g : ℝ → ℝ}
    (hX_meas : ∀ n : ℕ, Measurable (X n))
    (hX_indep : ProbabilityTheory.iIndepFun X P)
    (hX_dist : ∀ n : ℕ, HasDistFunOnUnit (X n) P G)
    (hG : IsAbsContDistFunWithDensity G g)
    (hgL2 : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (γ : ℝ) {s : ℝ} (hs0 : 0 < s) (δ : ℝ) :
    ∃ C ≥ 0, ∀ N : ℕ, 1 ≤ N →
      ProbabilityTheory.variance (fun ω ↦ weakPairCorrFn (fun n ↦ X n ω) γ s δ N) P ≤
        C / (N : ℝ) ^ ((1 : ℝ) - δ) :=
  ⟨8 * s * (eLpNorm (circleLiftDensity g) 2 volume).toReal ^ 2, by positivity,
    fun _ hN ↦ variance_weakPairCorrFn_le_explicit hX_meas hX_indep hX_dist hG hgL2 γ hs0 δ hN⟩

/-! ### Chebyshev, Borel--Cantelli, and Almost-Sure Convergence -/

private lemma subseqPow_mono (k : ℕ) : Monotone (fun m : ℕ ↦ (m + 1) ^ k) :=
  fun _ _ hab ↦ Nat.pow_le_pow_left (Nat.add_le_add_right hab 1) k

private lemma subseqPow_tendsto_atTop {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun m : ℕ ↦ (m + 1) ^ k) atTop atTop :=
  (tendsto_pow_atTop hk).comp (tendsto_add_atTop_nat 1)

private lemma subseqPow_ratio_tendsto (k : ℕ) :
    Tendsto (fun m : ℕ ↦ (((m + 1 + 1) ^ k : ℕ) : ℝ) / (((m + 1) ^ k : ℕ) : ℝ))
      atTop (nhds 1) := by
  have hbase : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2) / ((m : ℝ) + 1)) atTop (nhds 1) := by
    have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun m : ℕ ↦ 1 + ((m : ℝ) + 1)⁻¹) atTop (nhds 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add hinv
    refine h1.congr' (Filter.Eventually.of_forall fun m ↦ ?_)
    have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm_ne]
    ring
  have hpow : Tendsto (fun m : ℕ ↦ (((m : ℝ) + 2) / ((m : ℝ) + 1)) ^ k) atTop (nhds 1) := by
    simpa only [one_pow] using hbase.pow k
  refine hpow.congr' (Filter.Eventually.of_forall fun m ↦ ?_)
  push_cast
  rw [div_pow]
  ring

private lemma summable_measureReal_bad_event
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {G g : ℝ → ℝ} {γ δ : ℝ} (hδ1 : δ < 1)
    (hX_meas : ∀ n : ℕ, Measurable (X n))
    (hX_indep : ProbabilityTheory.iIndepFun X P)
    (hX_dist : ∀ n : ℕ, HasDistFunOnUnit (X n) P G)
    (hG : IsAbsContDistFunWithDensity G g)
    (hgL2 : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    {q : ℚ} (hq : 0 < q) (j : ℕ) :
    let k : ℕ := Nat.ceil (2 / (1 - δ)) + 1
    let M : ℕ → ℕ := fun m ↦ (m + 1) ^ k
    Summable fun m : ℕ ↦
      P.real {ω | ((j : ℝ) + 1)⁻¹ ≤
        |weakPairCorrFn (fun n ↦ X n ω) γ (q : ℝ) δ (M m) -
          ∫ ω', weakPairCorrFn (fun n ↦ X n ω') γ (q : ℝ) δ (M m) ∂P|} := by
  intro k M
  have hq_pos : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq
  obtain ⟨C, hC0, hC⟩ :=
    variance_weakPairCorrFn_le hX_meas hX_indep hX_dist hG hgL2 γ hq_pos δ
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hk_mul : 2 ≤ (k : ℝ) * (1 - δ) := by
    have hceil : 2 / (1 - δ) ≤ (k : ℝ) := by
      have hle := Nat.le_ceil (2 / (1 - δ))
      have hcast : (Nat.ceil (2 / (1 - δ)) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast Nat.le_succ (Nat.ceil (2 / (1 - δ)))
      exact hle.trans hcast
    exact (div_le_iff₀ h1δ).mp hceil
  have hsum_nat : Summable fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) := by
    have h2 : Summable fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    exact (summable_nat_add_iff 1).mpr h2
  have hsum_bound :
      Summable fun m : ℕ ↦ (C * ((j : ℝ) + 1) ^ 2) * (((m + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) :=
    hsum_nat.mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun m ↦ ?_) hsum_bound
  have hMm_pos : 1 ≤ M m := Nat.one_le_pow _ _ (Nat.succ_pos m)
  have hj_pos : (0 : ℝ) < ((j : ℝ) + 1)⁻¹ := by positivity
  have hmem : MemLp (fun ω ↦ weakPairCorrFn (fun n ↦ X n ω) γ (q : ℝ) δ (M m)) 2 P :=
    memLp_weakPairCorrFn hX_meas γ (q : ℝ) δ (M m)
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hmem hj_pos
  have hreal :
      P.real {ω | ((j : ℝ) + 1)⁻¹ ≤
          |weakPairCorrFn (fun n ↦ X n ω) γ (q : ℝ) δ (M m) -
            ∫ ω', weakPairCorrFn (fun n ↦ X n ω') γ (q : ℝ) δ (M m) ∂P|} ≤
        ProbabilityTheory.variance
            (fun ω ↦ weakPairCorrFn (fun n ↦ X n ω) γ (q : ℝ) δ (M m)) P /
          (((j : ℝ) + 1)⁻¹) ^ 2 := by
    rw [Measure.real_def]
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    rwa [ENNReal.toReal_ofReal (div_nonneg (ProbabilityTheory.variance_nonneg _ _) (sq_nonneg _))]
      at hle
  have hvar_m := hC (M m) hMm_pos
  have hm1_ge : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hpow_ge : ((m + 1 : ℕ) : ℝ) ^ (2 : ℝ) ≤ (M m : ℝ) ^ (1 - δ) := by
    have hM_eq : (M m : ℝ) = ((m + 1 : ℕ) : ℝ) ^ (k : ℝ) := by
      simp only [M, Nat.cast_pow, Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
    rw [hM_eq, ← Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hm1_ge hk_mul
  have hpow2_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ (2 : ℝ) := by positivity
  have hvar_bound :
      ProbabilityTheory.variance
          (fun ω ↦ weakPairCorrFn (fun n ↦ X n ω) γ (q : ℝ) δ (M m)) P ≤
        C * ((m + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
    refine hvar_m.trans ?_
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hC0 hpow2_pos hpow_ge
  have hdiv_sq :
      (C * ((m + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) / (((j : ℝ) + 1)⁻¹) ^ 2 =
        (C * ((j : ℝ) + 1) ^ 2) * (((m + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) := by
    rw [inv_pow, div_inv_eq_mul]
    ring
  calc
    P.real {ω | ((j : ℝ) + 1)⁻¹ ≤
        |weakPairCorrFn (fun n ↦ X n ω) γ (q : ℝ) δ (M m) -
          ∫ ω', weakPairCorrFn (fun n ↦ X n ω') γ (q : ℝ) δ (M m) ∂P|}
        ≤ ProbabilityTheory.variance
            (fun ω ↦ weakPairCorrFn (fun n ↦ X n ω) γ (q : ℝ) δ (M m)) P /
          (((j : ℝ) + 1)⁻¹) ^ 2 := hreal
    _ ≤ (C * ((m + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) / (((j : ℝ) + 1)⁻¹) ^ 2 :=
          div_le_div_of_nonneg_right hvar_bound (sq_nonneg _)
    _ = (C * ((j : ℝ) + 1) ^ 2) * (((m + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) := hdiv_sq

/-- Almost-sure convergence of the weak inhomogeneous pair correlation function for i.i.d. random
variables with common $L^2([0, 1])$ density $g$ (Lemma 3.1, `\label{lemma for theorem 1.2}`). -/
theorem ae_tendsto_weakPairCorrFn_of_iIndep_dist
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {G g : ℝ → ℝ} {γ δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hX_meas : ∀ n : ℕ, Measurable (X n))
    (hX_indep : ProbabilityTheory.iIndepFun X P)
    (hX_dist : ∀ n : ℕ, HasDistFunOnUnit (X n) P G)
    (hG : IsAbsContDistFunWithDensity G g)
    (hgL2 : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    ∀ᵐ ω ∂P, ∀ s : ℝ, 0 < s →
      Tendsto (weakPairCorrFn (fun n ↦ X n ω) γ s δ) atTop
        (nhds (2 * s * ∫ x in (0 : ℝ)..1, g x * g (Int.fract (x + γ)))) := by
  let k : ℕ := Nat.ceil (2 / (1 - δ)) + 1
  let M : ℕ → ℕ := fun m ↦ (m + 1) ^ k
  have hk_ne : k ≠ 0 := Nat.succ_ne_zero _
  have hM_mono : Monotone M := subseqPow_mono k
  have hM_top : Tendsto M atTop atTop := subseqPow_tendsto_atTop hk_ne
  have hM_ratio : Tendsto (fun m : ℕ ↦ (M (m + 1) : ℝ) / (M m : ℝ)) atTop (nhds 1) :=
    subseqPow_ratio_tendsto k
  let L : ℝ := 2 * ∫ x in (0 : ℝ)..1, g x * g (Int.fract (x + γ))
  have hL0 : 0 ≤ L := by
    have hc : 0 ≤ circleAutocorr g (γ : UnitAddCircle) :=
      circleAutocorr_nonneg hG.1 (γ : UnitAddCircle)
    rw [circleAutocorr_coe] at hc
    exact mul_nonneg (by norm_num) hc
  have hae_qj :
      ∀ (q : ℚ) (_hq : 0 < q) (j : ℕ),
        ∀ᵐ ω ∂P, ∀ᶠ m in atTop,
          |weakPairCorrFn (fun n ↦ X n ω) γ (q : ℝ) δ (M m) -
            ∫ ω', weakPairCorrFn (fun n ↦ X n ω') γ (q : ℝ) δ (M m) ∂P| <
            ((j : ℝ) + 1)⁻¹ := by
    intro q hq j
    let E : ℕ → Set Ω := fun m ↦
      {ω | ((j : ℝ) + 1)⁻¹ ≤
        |weakPairCorrFn (fun n ↦ X n ω) γ (q : ℝ) δ (M m) -
          ∫ ω', weakPairCorrFn (fun n ↦ X n ω') γ (q : ℝ) δ (M m) ∂P|}
    have hsum : Summable (fun m ↦ P.real (E m)) :=
      summable_measureReal_bad_event hδ1 hX_meas hX_indep hX_dist hG hgL2 hq j
    have hzero : P (limsup E atTop) = 0 :=
      ProbabilityTheory.measure_limsup_eq_zero_of_summable_measureReal hsum
    have hae_notMem : ∀ᵐ ω ∂P, ω ∉ limsup E atTop := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using hzero
    filter_upwards [hae_notMem] with ω hω
    rw [Filter.mem_limsup_iff_frequently_mem, Filter.not_frequently] at hω
    filter_upwards [hω] with m hm
    simpa only [E, Set.mem_ofPred_eq, not_le] using hm
  have hae_all :
      ∀ᵐ ω ∂P, ∀ q : ℚ, 0 < q → ∀ j : ℕ, ∀ᶠ m in atTop,
        |weakPairCorrFn (fun n ↦ X n ω) γ (q : ℝ) δ (M m) -
          ∫ ω', weakPairCorrFn (fun n ↦ X n ω') γ (q : ℝ) δ (M m) ∂P| <
          ((j : ℝ) + 1)⁻¹ := by
    rw [ae_all_iff]
    intro q
    by_cases hq : 0 < q
    · have hae_j : ∀ᵐ ω ∂P, ∀ j : ℕ, ∀ᶠ m in atTop,
          |weakPairCorrFn (fun n ↦ X n ω) γ (q : ℝ) δ (M m) -
            ∫ ω', weakPairCorrFn (fun n ↦ X n ω') γ (q : ℝ) δ (M m) ∂P| <
            ((j : ℝ) + 1)⁻¹ := ae_all_iff.mpr (hae_qj q hq)
      filter_upwards [hae_j] with ω hω _
      exact hω
    · exact ae_of_all _ fun ω hq' ↦ absurd hq' hq
  filter_upwards [hae_all] with ω hω
  have h_rat :
      ∀ q : ℚ, 0 < q →
        Tendsto (fun m : ℕ ↦ weakPairCorrFn (fun n ↦ X n ω) γ (q : ℝ) δ (M m))
          atTop (nhds (L * (q : ℝ))) := by
    intro q hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq
    have hlim_exp :
        Tendsto (fun m : ℕ ↦ ∫ ω', weakPairCorrFn (fun n ↦ X n ω') γ (q : ℝ) δ (M m) ∂P)
          atTop (nhds (L * (q : ℝ))) := by
      have hfull := tendsto_integral_weakPairCorrFn hX_meas hX_indep hX_dist hG hgL2 γ hq_pos hδ0
      have heqL :
          2 * (q : ℝ) * ∫ x in (0 : ℝ)..1, g x * g (Int.fract (x + γ)) = L * (q : ℝ) := by
        dsimp only [L]
        ring
      rw [heqL] at hfull
      exact hfull.comp hM_top
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hε)
    have hj' : ((j : ℝ) + 1)⁻¹ < ε / 2 := by simpa only [one_div] using hj
    have h1 := hω q hq j
    have h2 : ∀ᶠ m : ℕ in atTop,
        |∫ ω', weakPairCorrFn (fun n ↦ X n ω') γ (q : ℝ) δ (M m) ∂P - L * (q : ℝ)| <
          ε / 2 := by
      have hev := eventually_atTop.mpr
        (Metric.tendsto_atTop.mp hlim_exp (ε / 2) (half_pos hε))
      filter_upwards [hev] with m hm
      simpa only [Real.dist_eq] using hm
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (h1.and h2)
    refine ⟨m₀, fun m hm ↦ ?_⟩
    obtain ⟨hm1, hm2⟩ := hm₀ m hm
    rw [Real.dist_eq]
    have htri :
        |weakPairCorrFn (fun n ↦ X n ω) γ (q : ℝ) δ (M m) - L * (q : ℝ)| ≤
          |weakPairCorrFn (fun n ↦ X n ω) γ (q : ℝ) δ (M m) -
            ∫ ω', weakPairCorrFn (fun n ↦ X n ω') γ (q : ℝ) δ (M m) ∂P| +
          |∫ ω', weakPairCorrFn (fun n ↦ X n ω') γ (q : ℝ) δ (M m) ∂P - L * (q : ℝ)| := by
      simpa only [sub_add_sub_cancel] using abs_add_le
        (weakPairCorrFn (fun n ↦ X n ω) γ (q : ℝ) δ (M m) -
          ∫ ω', weakPairCorrFn (fun n ↦ X n ω') γ (q : ℝ) δ (M m) ∂P)
        (∫ ω', weakPairCorrFn (fun n ↦ X n ω') γ (q : ℝ) δ (M m) ∂P - L * (q : ℝ))
    linarith
  intro s hs
  have hs_lim :=
    tendsto_weakPairCorrFn_of_subseq hδ0 hδ1 hL0 hM_mono hM_top hM_ratio h_rat s hs
  have heqL : L * s = 2 * s * ∫ x in (0 : ℝ)..1, g x * g (Int.fract (x + γ)) := by
    dsimp only [L]
    ring
  rwa [heqL] at hs_lim

end Papers.arxiv_2607_10773
