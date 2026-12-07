module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Dick, Friedrich Pillichshammer, "The
   $L\log L$-Luxemburg Discrepancy for Nonnegative Weights Suffers from the Curse of
   Dimensionality", arXiv:2610.21717v1, https://arxiv.org/abs/2610.21717v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2610_21717.Duality

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Normalized Information Complexity, Well-Definedness, Curse of Dimensionality, and Integration

This module formalizes the normalized information complexity of the $L\log L$-Luxemburg discrepancy
for nonnegative quadrature weights and equal quasi-Monte Carlo (QMC) weights, proves its
unconditional well-definedness via a Monte Carlo $L_2$-variance averaging bound, defines the curse
of dimensionality predicate, and establishes the discrepancy–integration complexity identities on
the anchored Sobolev–Orlicz space $\mathcal{F}_d$ under standard Lean axioms.

Specifically, by averaging the squared local QMC discrepancy against the $N$-fold product of
`cubeMeasure d` and combining Tonelli–Fubini exchange with the constant-$1$ embedding
$L_2([0, 1]^d) \hookrightarrow L^\Phi([0, 1]^d)$, we prove that every $N \ge 1$ and $d \in
\mathbb{N}$ admits an $N$-point configuration in $[0, 1]^d$ whose QMC $L\log L$-Luxemburg
discrepancy is bounded above by $(N \cdot 2^d)^{-1/2}$. Combined with the $L_1$ initial-discrepancy
lower bound $2^{-d} \le \kappa \, \mathrm{disc}_\Phi(0, d)$, this yields an explicit finite QMC
sample size $N = \lfloor \kappa^2 \varepsilon^{-2} 2^d \rfloor + 1$ achieving relative error at
most $\varepsilon$ for every $\varepsilon > 0$, ensuring that the admissible sample-size sets are
nonempty, the minimum complexities are attained in $\{1, 2, \ldots\}$, and the $d$-th root sequences
$N_{\Phi, +}(\varepsilon, d)^{1/d}$ and $N_{\Phi, \mathrm{qmc}}(\varepsilon, d)^{1/d}$ are
eventually bounded and cobounded as $d \to \infty$. Finally, discrepancy–integration duality
identifies the minimal nonnegative-weight worst-case integration error $e^+(N, d)$ and integration
complexity $N_{\mathrm{int}, +}(\varepsilon, d)$ on $\mathcal{F}_d$ with
$\mathrm{disc}_{\Phi, +}(N, d)$ and $N_{\Phi, +}(\varepsilon, d)$ for all $d \ge 1$.

## Main declarations

* `Papers.arxiv_2610_21717.exists_qmc_luxemburgDiscrepancy_le_inv_sqrt`,
  `Papers.arxiv_2610_21717.minDiscrepancyQMC_le_inv_sqrt`,
  `Papers.arxiv_2610_21717.minDiscrepancyNonneg_le_inv_sqrt`,
  `Papers.arxiv_2610_21717.minDiscrepancyQMC_floor_add_one_le`,
  `Papers.arxiv_2610_21717.exists_minDiscrepancyQMC_le`,
  `Papers.arxiv_2610_21717.nonempty_admissibleQMC`,
  `Papers.arxiv_2610_21717.nonempty_admissibleNonneg`.
* `Papers.arxiv_2610_21717.infoComplexityNonneg`,
  `Papers.arxiv_2610_21717.infoComplexityQMC`,
  `Papers.arxiv_2610_21717.one_le_infoComplexityNonneg`,
  `Papers.arxiv_2610_21717.minDiscrepancyNonneg_infoComplexityNonneg_le`,
  `Papers.arxiv_2610_21717.infoComplexityNonneg_le_of_le`,
  `Papers.arxiv_2610_21717.one_le_infoComplexityQMC`,
  `Papers.arxiv_2610_21717.minDiscrepancyQMC_infoComplexityQMC_le`,
  `Papers.arxiv_2610_21717.infoComplexityQMC_le_of_le`,
  `Papers.arxiv_2610_21717.infoComplexityNonneg_le_infoComplexityQMC`,
  `Papers.arxiv_2610_21717.infoComplexityNonneg_anti`,
  `Papers.arxiv_2610_21717.infoComplexityQMC_anti`,
  `Papers.arxiv_2610_21717.infoComplexityQMC_le_upper`,
  `Papers.arxiv_2610_21717.isBoundedUnder_le_infoComplexityQMC_root`,
  `Papers.arxiv_2610_21717.isCoboundedUnder_ge_infoComplexityNonneg_root`,
  `Papers.arxiv_2610_21717.isCoboundedUnder_ge_infoComplexityQMC_root`.
* `Papers.arxiv_2610_21717.SuffersCurseOfDimensionality`,
  `Papers.arxiv_2610_21717.suffersCurseOfDimensionality_iff`,
  `Papers.arxiv_2610_21717.SuffersCurseOfDimensionality.mono`,
  `Papers.arxiv_2610_21717.suffersCurseOfDimensionality_of_anti_of_div_mul_pow_le`.
* `Papers.arxiv_2610_21717.minIntegrationErrorNonneg`,
  `Papers.arxiv_2610_21717.integrationComplexityNonneg`,
  `Papers.arxiv_2610_21717.minIntegrationErrorNonneg_eq_minDiscrepancyNonneg`,
  `Papers.arxiv_2610_21717.integrationComplexityNonneg_eq_infoComplexityNonneg`,
  `Papers.arxiv_2610_21717.suffersCurseOfDimensionality_integrationComplexityNonneg_iff`.

## Source correspondence

Corresponds to `LlogLintractabilityv8.tex`:
* Section 2 (`\label{eq:complexity}`, lines 157–167): `infoComplexityNonneg`,
  `infoComplexityQMC`, `nonempty_admissibleQMC`, `nonempty_admissibleNonneg`,
  `one_le_infoComplexityNonneg`, `minDiscrepancyNonneg_infoComplexityNonneg_le`,
  `one_le_infoComplexityQMC`, `minDiscrepancyQMC_infoComplexityQMC_le`,
  `infoComplexityNonneg_le_infoComplexityQMC`, `infoComplexityQMC_le_upper`.
* Section 2 (line 169 & line 188): `SuffersCurseOfDimensionality`,
  `suffersCurseOfDimensionality_iff`, `suffersCurseOfDimensionality_of_anti_of_div_mul_pow_le`.
* Section 2 (lines 193–198): `minIntegrationErrorNonneg`, `integrationComplexityNonneg`,
  `minIntegrationErrorNonneg_eq_minDiscrepancyNonneg`,
  `integrationComplexityNonneg_eq_infoComplexityNonneg`,
  `suffersCurseOfDimensionality_integrationComplexityNonneg_iff`.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_21717

/-! ### Unconditional Monte Carlo Existence and Discrepancy Decay -/

private lemma measurableSet_coordLt_left {d : ℕ} (t : Fin d → ℝ) :
    MeasurableSet {x : Fin d → ℝ | coordLt x t} := by
  have heq : {x : Fin d → ℝ | coordLt x t} = Set.univ.pi fun j : Fin d ↦ Set.Iio (t j) := by
    ext x; simp [coordLt_iff]
  rw [heq]
  exact (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Iio).measurableSet

private lemma cubeMeasure_coordLt_left {d : ℕ} {t : Fin d → ℝ} (ht : t ∈ unitCube d) :
    cubeMeasure d {x : Fin d → ℝ | coordLt x t} = ENNReal.ofReal (boxVolume d t) := by
  have heq : {x : Fin d → ℝ | coordLt x t} = Set.univ.pi fun j : Fin d ↦ Set.Iio (t j) := by
    ext x; simp [coordLt_iff]
  rw [heq, cubeMeasure_eq_pi, Measure.pi_pi]
  have h1d : ∀ j : Fin d,
      volume.restrict (Set.Icc (0 : ℝ) 1) (Set.Iio (t j)) = ENNReal.ofReal (t j) := fun j ↦ by
    have htj := mem_unitCube.1 ht j
    have hinter : Set.Iio (t j) ∩ Set.Icc (0 : ℝ) 1 = Set.Ico (0 : ℝ) (t j) := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans htj.2⟩⟩
    rw [Measure.restrict_apply measurableSet_Iio, hinter, Real.volume_Ico, sub_zero]
  simp_rw [h1d]
  rw [← ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (mem_unitCube.1 ht j).1, boxVolume_def]

private def centeredBoxIndicator {d : ℕ} (t x : Fin d → ℝ) : ℝ :=
  Set.indicator {s : Fin d → ℝ | coordLt s t} (fun _ ↦ (1 : ℝ)) x - boxVolume d t

private lemma measurable_centeredBoxIndicator {d : ℕ} (t : Fin d → ℝ) :
    Measurable (centeredBoxIndicator t) :=
  (measurable_const.indicator (measurableSet_coordLt_left t)).sub measurable_const

private lemma abs_centeredBoxIndicator_le_one {d : ℕ} {t : Fin d → ℝ} (ht : t ∈ unitCube d)
    (x : Fin d → ℝ) : |centeredBoxIndicator t x| ≤ 1 := by
  have hv0 : 0 ≤ boxVolume d t := boxVolume_nonneg ht
  have hv1 : boxVolume d t ≤ 1 := boxVolume_le_one ht
  dsimp [centeredBoxIndicator]
  by_cases hx : x ∈ {s : Fin d → ℝ | coordLt s t}
  · rw [Set.indicator_of_mem hx, abs_le]; constructor <;> linarith
  · rw [Set.indicator_of_notMem hx, abs_le]; constructor <;> linarith

private lemma integral_centeredBoxIndicator {d : ℕ} {t : Fin d → ℝ} (ht : t ∈ unitCube d) :
    ∫ x, centeredBoxIndicator t x ∂cubeMeasure d = 0 := by
  have hind_int : Integrable
      (Set.indicator {s : Fin d → ℝ | coordLt s t} (fun _ ↦ (1 : ℝ))) (cubeMeasure d) :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_coordLt_left t)
  dsimp [centeredBoxIndicator]
  rw [integral_sub hind_int (integrable_const _),
    integral_indicator (measurableSet_coordLt_left t), setIntegral_const, Measure.real,
    cubeMeasure_coordLt_left ht, ENNReal.toReal_ofReal (boxVolume_nonneg ht), smul_eq_mul, mul_one,
    integral_const, probReal_univ, one_smul, sub_self]

private lemma integral_centeredBoxIndicator_sq_le {d : ℕ} {t : Fin d → ℝ} (ht : t ∈ unitCube d) :
    ∫ x, (centeredBoxIndicator t x) ^ 2 ∂cubeMeasure d ≤ boxVolume d t := by
  set S : Set (Fin d → ℝ) := {s : Fin d → ℝ | coordLt s t}
  have hS : MeasurableSet S := measurableSet_coordLt_left t
  have hind_int : Integrable (S.indicator fun _ ↦ (1 : ℝ)) (cubeMeasure d) :=
    (integrable_const (1 : ℝ)).indicator hS
  have hind_val : ∫ x, S.indicator (fun _ ↦ (1 : ℝ)) x ∂cubeMeasure d = boxVolume d t := by
    rw [integral_indicator hS, setIntegral_const, Measure.real, cubeMeasure_coordLt_left ht,
      ENNReal.toReal_ofReal (boxVolume_nonneg ht), smul_eq_mul, mul_one]
  have hpt : ∀ x, (centeredBoxIndicator t x) ^ 2 =
      (1 - 2 * boxVolume d t) * S.indicator (fun _ ↦ (1 : ℝ)) x + (boxVolume d t) ^ 2 := fun x ↦ by
    dsimp [centeredBoxIndicator]
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]; ring
    · rw [Set.indicator_of_notMem hx]; ring
  simp_rw [hpt]
  rw [integral_add (hind_int.const_mul _) (integrable_const _), integral_const_mul, hind_val,
    integral_const, probReal_univ, one_smul]
  nlinarith [sq_nonneg (boxVolume d t)]

private lemma discrepancyFun_qmcWeights_eq_sum_centeredBoxIndicator {N d : ℕ} (hN : 1 ≤ N)
    (P : Fin N → Fin d → ℝ) (t : Fin d → ℝ) :
    discrepancyFun P (qmcWeights N) t =
      (1 / (N : ℝ)) * ∑ k : Fin N, centeredBoxIndicator t (P k) := by
  rw [discrepancyFun_def, weightedCount_def]
  have hind_eq : ∀ k : Fin N,
      Set.indicator {s | coordLt (P k) s} (fun _ ↦ qmcWeights N k) t =
        (1 / (N : ℝ)) * Set.indicator {s | coordLt s t} (fun _ ↦ (1 : ℝ)) (P k) := fun k ↦ by
    by_cases hk : coordLt (P k) t
    · have h1 : t ∈ {s | coordLt (P k) s} := hk
      have h2 : P k ∈ {s | coordLt s t} := hk
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, qmcWeights_apply, mul_one]
    · have h1 : t ∉ {s | coordLt (P k) s} := hk
      have h2 : P k ∉ {s | coordLt s t} := hk
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, mul_zero]
  simp_rw [hind_eq, centeredBoxIndicator, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [mul_sub, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h1 : (1 / (N : ℝ)) * ((N : ℝ) * boxVolume d t) = boxVolume d t := by field_simp [hN0]
  rw [h1]

private lemma integral_pi_centeredBoxIndicator_mul {N d : ℕ} {t : Fin d → ℝ} (ht : t ∈ unitCube d)
    (k l : Fin N) :
    ∫ P : Fin N → Fin d → ℝ, centeredBoxIndicator t (P k) * centeredBoxIndicator t (P l)
      ∂(Measure.pi fun _ : Fin N ↦ cubeMeasure d) =
      if k = l then ∫ x, (centeredBoxIndicator t x) ^ 2 ∂cubeMeasure d else 0 := by
  classical
  by_cases hkl : k = l
  · subst hkl
    rw [ite_eq_left_iff.2 fun h ↦ (h rfl).elim]
    let g : Fin N → (Fin d → ℝ) → ℝ := fun i x ↦
      if i = k then (centeredBoxIndicator t x) ^ 2 else 1
    have hprod_pt : ∀ P : Fin N → Fin d → ℝ,
        centeredBoxIndicator t (P k) * centeredBoxIndicator t (P k) = ∏ i : Fin N, g i (P i) :=
      fun P ↦ by
        rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ g i (P i)) (Finset.mem_univ k)]
        have herase : ∏ i ∈ Finset.univ.erase k, g i (P i) = 1 :=
          Finset.prod_eq_one fun i hi ↦ by simp [g, Finset.ne_of_mem_erase hi]
        rw [herase, mul_one]; simp [g, sq]
    simp_rw [hprod_pt]
    rw [MeasureTheory.integral_fin_nat_prod_eq_prod]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have herase_int : (∏ i ∈ Finset.univ.erase k, ∫ x, g i x ∂cubeMeasure d) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        simp [g, Finset.ne_of_mem_erase hi]
    rw [herase_int, mul_one]; simp [g]
  · rw [ite_eq_right_iff.2 fun h ↦ (hkl h).elim]
    let g : Fin N → (Fin d → ℝ) → ℝ := fun i x ↦
      if i = k then centeredBoxIndicator t x else if i = l then centeredBoxIndicator t x else 1
    have hprod_pt : ∀ P : Fin N → Fin d → ℝ,
        centeredBoxIndicator t (P k) * centeredBoxIndicator t (P l) = ∏ i : Fin N, g i (P i) :=
      fun P ↦ by
        rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ g i (P i)) (Finset.mem_univ k),
          ← Finset.mul_prod_erase (Finset.univ.erase k) (fun i ↦ g i (P i))
            (Finset.mem_erase.2 ⟨Ne.symm hkl, Finset.mem_univ l⟩)]
        have herase : ∏ i ∈ (Finset.univ.erase k).erase l, g i (P i) = 1 :=
          Finset.prod_eq_one fun i hi ↦ by
            have hil : i ≠ l := Finset.ne_of_mem_erase hi
            have hik : i ≠ k := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
            simp [g, hik, hil]
        rw [herase, mul_one]
        simp [g, Ne.symm hkl]
    simp_rw [hprod_pt]
    rw [MeasureTheory.integral_fin_nat_prod_eq_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    simp [g, integral_centeredBoxIndicator ht]

private lemma integral_pi_discrepancyFun_qmc_sq_le {N d : ℕ} (hN : 1 ≤ N) {t : Fin d → ℝ}
    (ht : t ∈ unitCube d) :
    ∫ P : Fin N → Fin d → ℝ, (discrepancyFun P (qmcWeights N) t) ^ 2
      ∂(Measure.pi fun _ : Fin N ↦ cubeMeasure d) ≤ boxVolume d t / (N : ℝ) := by
  classical
  let μN : Measure (Fin N → Fin d → ℝ) := Measure.pi fun _ : Fin N ↦ cubeMeasure d
  have hpt : ∀ P : Fin N → Fin d → ℝ,
      (discrepancyFun P (qmcWeights N) t) ^ 2 =
        (1 / (N : ℝ)) ^ 2 *
          ∑ k : Fin N, ∑ l : Fin N, centeredBoxIndicator t (P k) * centeredBoxIndicator t (P l) :=
    fun P ↦ by
      rw [discrepancyFun_qmcWeights_eq_sum_centeredBoxIndicator hN P t, mul_pow,
        pow_two (∑ k : Fin N, centeredBoxIndicator t (P k)), Finset.sum_mul_sum]
  have hint_pair : ∀ k l : Fin N,
      Integrable (fun P : Fin N → Fin d → ℝ ↦
        centeredBoxIndicator t (P k) * centeredBoxIndicator t (P l)) μN := fun k l ↦ by
    have hm : Measurable (fun P : Fin N → Fin d → ℝ ↦
        centeredBoxIndicator t (P k) * centeredBoxIndicator t (P l)) :=
      ((measurable_centeredBoxIndicator t).comp (measurable_pi_apply k)).mul
        ((measurable_centeredBoxIndicator t).comp (measurable_pi_apply l))
    exact (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (Eventually.of_forall fun P ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [abs_centeredBoxIndicator_le_one ht (P k),
        abs_centeredBoxIndicator_le_one ht (P l), abs_nonneg (centeredBoxIndicator t (P k)),
        abs_nonneg (centeredBoxIndicator t (P l))])
  simp_rw [hpt]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦ hint_pair k l]
  have hinner : ∀ k : Fin N,
      (∫ P, (∑ l : Fin N, centeredBoxIndicator t (P k) * centeredBoxIndicator t (P l)) ∂μN) =
        ∫ x, (centeredBoxIndicator t x) ^ 2 ∂cubeMeasure d := fun k ↦ by
    rw [integral_finsetSum Finset.univ fun l _ ↦ hint_pair k l]
    dsimp [μN]
    simp_rw [integral_pi_centeredBoxIndicator_mul ht k]
    simp
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  calc (1 / (N : ℝ)) ^ 2 * ((N : ℝ) * ∫ x, (centeredBoxIndicator t x) ^ 2 ∂cubeMeasure d)
      ≤ (1 / (N : ℝ)) ^ 2 * ((N : ℝ) * boxVolume d t) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (integral_centeredBoxIndicator_sq_le ht) hN_pos.le)
          (sq_nonneg _)
    _ = boxVolume d t / (N : ℝ) := by field_simp [hN_pos.ne']

private lemma measurable_uncurry_discrepancyFun_sq (N d : ℕ) (a : Fin N → ℝ) :
    Measurable (fun p : (Fin N → Fin d → ℝ) × (Fin d → ℝ) ↦ (discrepancyFun p.1 a p.2) ^ 2) := by
  have hm_ind : ∀ k : Fin N,
      Measurable (fun p : (Fin N → Fin d → ℝ) × (Fin d → ℝ) ↦
        Set.indicator {s | coordLt (p.1 k) s} (fun _ ↦ a k) p.2) := fun k ↦ by
    let Ek : Set ((Fin N → Fin d → ℝ) × (Fin d → ℝ)) := {p | coordLt (p.1 k) p.2}
    have hEk_eq : Ek =
        ⋂ j : Fin d, {p : (Fin N → Fin d → ℝ) × (Fin d → ℝ) | p.1 k j < p.2 j} := by
      ext p; simp [Ek, coordLt_iff]
    have hEk_meas : MeasurableSet Ek := by
      rw [hEk_eq]
      exact MeasurableSet.iInter fun j ↦
        measurableSet_lt
          ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp measurable_fst))
          ((measurable_pi_apply j).comp measurable_snd)
    have hfun_eq : (fun p : (Fin N → Fin d → ℝ) × (Fin d → ℝ) ↦
        Set.indicator {s | coordLt (p.1 k) s} (fun _ ↦ a k) p.2) =
        Ek.indicator (fun _ ↦ a k) := by
      ext p
      by_cases hp : coordLt (p.1 k) p.2
      · have h1 : p.2 ∈ {s | coordLt (p.1 k) s} := hp
        have h2 : p ∈ Ek := hp
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · have h1 : p.2 ∉ {s | coordLt (p.1 k) s} := hp
        have h2 : p ∉ Ek := hp
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    rw [hfun_eq]
    exact measurable_const.indicator hEk_meas
  have hm_disc : Measurable (fun p : (Fin N → Fin d → ℝ) × (Fin d → ℝ) ↦
      discrepancyFun p.1 a p.2) := by
    have heq : (fun p : (Fin N → Fin d → ℝ) × (Fin d → ℝ) ↦ discrepancyFun p.1 a p.2) =
        fun p ↦ (∑ k : Fin N, Set.indicator {s | coordLt (p.1 k) s} (fun _ ↦ a k) p.2) -
          boxVolume d p.2 := by
      ext p; rw [discrepancyFun_def, weightedCount_def]
    rw [heq]
    exact (Finset.measurable_sum Finset.univ fun k _ ↦ hm_ind k).sub
      ((measurable_boxVolume d).comp measurable_snd)
  exact hm_disc.pow_const 2

/-- **Monte Carlo $L_2$-discrepancy existence**: for every $N \ge 1$ and $d \in \mathbb{N}$, there
exists an $N$-point configuration $\mathcal{P} \subseteq [0, 1]^d$ whose squared equal-weight QMC
local discrepancy satisfies
$$\int_{[0, 1]^d} \Delta_{\mathcal{P}, \mathrm{qmc}}(\boldsymbol{t})^2\,\mathrm{d}\boldsymbol{t}
  \le \frac{1}{N \cdot 2^d}.$$ -/
theorem exists_qmc_l2_discrepancy_le {N d : ℕ} (hN : 1 ≤ N) :
    ∃ P : Fin N → Fin d → ℝ, (∀ k, P k ∈ unitCube d) ∧
      ∫ t, (discrepancyFun P (qmcWeights N) t) ^ 2 ∂cubeMeasure d ≤
        1 / ((N : ℝ) * (2 : ℝ) ^ d) := by
  classical
  let μN : Measure (Fin N → Fin d → ℝ) := Measure.pi fun _ : Fin N ↦ cubeMeasure d
  let F : (Fin N → Fin d → ℝ) × (Fin d → ℝ) → ℝ :=
    fun p ↦ (discrepancyFun p.1 (qmcWeights N) p.2) ^ 2
  have hF_meas : Measurable F := measurable_uncurry_discrepancyFun_sq N d (qmcWeights N)
  set M : ℝ := (∑ k : Fin N, |qmcWeights N k|) + 1
  have hae_snd : ∀ᵐ p ∂μN.prod (cubeMeasure d), p.2 ∈ unitCube d :=
    Measure.quasiMeasurePreserving_snd.tendsto_ae (ae_mem_unitCube d)
  have hF_int : Integrable F (μN.prod (cubeMeasure d)) :=
    (integrable_const (M ^ 2)).mono' hF_meas.aestronglyMeasurable
      (hae_snd.mono fun p hp ↦ by
        have hb := abs_discrepancyFun_le p.1 (qmcWeights N) hp
        dsimp [F]
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        nlinarith [abs_nonneg (discrepancyFun p.1 (qmcWeights N) p.2)])
  let g : (Fin N → Fin d → ℝ) → ℝ := fun P ↦ ∫ t, F (P, t) ∂cubeMeasure d
  have hg_int : Integrable g μN := hF_int.integral_prod_left
  have hint_bv : Integrable (fun t ↦ boxVolume d t / (N : ℝ)) (cubeMeasure d) :=
    (integrable_of_memOrlicz_llogL (memOrlicz_boxVolume d)).div_const (N : ℝ)
  have havg_le : ∫ P, g P ∂μN ≤ 1 / ((N : ℝ) * (2 : ℝ) ^ d) := by
    dsimp [g]
    rw [integral_integral_swap (f := fun P t ↦ F (P, t)) hF_int]
    calc ∫ t, (∫ P, F (P, t) ∂μN) ∂cubeMeasure d
        ≤ ∫ t, boxVolume d t / (N : ℝ) ∂cubeMeasure d :=
          integral_mono_ae hF_int.swap.integral_prod_left hint_bv
            ((ae_mem_unitCube d).mono fun t ht ↦ integral_pi_discrepancyFun_qmc_sq_le hN ht)
      _ = (∫ t, boxVolume d t ∂cubeMeasure d) / (N : ℝ) := integral_div (N : ℝ) (boxVolume d)
      _ = 1 / ((N : ℝ) * (2 : ℝ) ^ d) := by
          rw [integral_boxVolume, div_div, mul_comm ((2 : ℝ) ^ d) (N : ℝ)]
  set c : ℝ := 1 / ((N : ℝ) * (2 : ℝ) ^ d)
  have hae_cube : ∀ᵐ P ∂μN, ∀ k : Fin N, P k ∈ unitCube d := by
    refine ae_all_iff.2 fun k ↦ ?_
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ cubeMeasure d) k
    exact hmp.quasiMeasurePreserving.tendsto_ae (ae_mem_unitCube d)
  by_contra hno
  push Not at hno
  let S : Set (Fin N → Fin d → ℝ) := {P | ∀ k : Fin N, P k ∈ unitCube d}
  let g' : (Fin N → Fin d → ℝ) → ℝ := fun P ↦ if P ∈ S then g P else c + 1
  have hg'_ae : g' =ᵐ[μN] g := hae_cube.mono fun P hP ↦ by
    dsimp [g']; exact ite_eq_left_iff.2 fun h ↦ (h hP).elim
  have hg'_int : Integrable g' μN := hg_int.congr hg'_ae.symm
  have hpos_pt : ∀ P, 0 < g' P - c := fun P ↦ by
    dsimp [g']
    split_ifs with hP
    · exact sub_pos.2 (hno P hP)
    · linarith
  have hsupp : Function.support (fun P ↦ g' P - c) = Set.univ :=
    Set.eq_univ_of_forall fun P ↦ (hpos_pt P).ne'
  have hint_pos : 0 < ∫ P, (g' P - c) ∂μN := by
    rw [integral_pos_iff_support_of_nonneg (fun P ↦ (hpos_pt P).le)
      (hg'_int.sub (integrable_const c)), hsupp]
    simp
  rw [integral_sub hg'_int (integrable_const c), integral_congr_ae hg'_ae, integral_const,
    probReal_univ, one_smul] at hint_pos
  linarith

/-- **Unconditional Monte Carlo QMC existence bound**: for every $N \ge 1$ and $d \in \mathbb{N}$,
there exists an $N$-point configuration $\mathcal{P} \subseteq [0, 1]^d$ such that
$$D_N^\Phi(\mathcal{P}, \{1/N, \ldots, 1/N\}) \le \frac{1}{\sqrt{N \cdot 2^d}}.$$ -/
theorem exists_qmc_luxemburgDiscrepancy_le_inv_sqrt {N d : ℕ} (hN : 1 ≤ N) :
    ∃ P : Fin N → Fin d → ℝ, (∀ k, P k ∈ unitCube d) ∧
      luxemburgDiscrepancy P (qmcWeights N) ≤ 1 / Real.sqrt ((N : ℝ) * (2 : ℝ) ^ d) := by
  obtain ⟨P, hP, hl2⟩ := exists_qmc_l2_discrepancy_le hN
  obtain ⟨M, hM⟩ := exists_bound_discrepancyFun P (qmcWeights N)
  have hmemLp : MemLp (discrepancyFun P (qmcWeights N)) (ENNReal.ofReal 2) (cubeMeasure d) :=
    MemLp.of_bound (measurable_discrepancyFun P (qmcWeights N)).aestronglyMeasurable M
      ((ae_mem_unitCube d).mono fun t ht ↦ by rw [Real.norm_eq_abs]; exact hM t ht)
  refine ⟨P, hP, ?_⟩
  rw [luxemburgDiscrepancy_def]
  calc llogLNorm d (discrepancyFun P (qmcWeights N))
      ≤ Real.sqrt (∫ t, (discrepancyFun P (qmcWeights N) t) ^ 2 ∂cubeMeasure d) :=
        llogLNorm_le_l2Norm hmemLp
    _ ≤ Real.sqrt (1 / ((N : ℝ) * (2 : ℝ) ^ d)) := Real.sqrt_le_sqrt hl2
    _ = 1 / Real.sqrt ((N : ℝ) * (2 : ℝ) ^ d) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]

/-- Minimal QMC $L\log L$-Luxemburg discrepancy decays at rate $(N \cdot 2^d)^{-1/2}$ for all
$N \ge 1$ and $d \in \mathbb{N}$. -/
theorem minDiscrepancyQMC_le_inv_sqrt {N d : ℕ} (hN : 1 ≤ N) :
    minDiscrepancyQMC N d ≤ 1 / Real.sqrt ((N : ℝ) * (2 : ℝ) ^ d) := by
  obtain ⟨P, hP, hdisc⟩ := exists_qmc_luxemburgDiscrepancy_le_inv_sqrt hN
  exact (minDiscrepancyQMC_le hP).trans hdisc

/-- Minimal nonnegative-weight $L\log L$-Luxemburg discrepancy decays at rate $(N \cdot 2^d)^{-1/2}$
for all $N \ge 1$ and $d \in \mathbb{N}$. -/
theorem minDiscrepancyNonneg_le_inv_sqrt {N d : ℕ} (hN : 1 ≤ N) :
    minDiscrepancyNonneg N d ≤ 1 / Real.sqrt ((N : ℝ) * (2 : ℝ) ^ d) :=
  (minDiscrepancyNonneg_le_minDiscrepancyQMC N d).trans (minDiscrepancyQMC_le_inv_sqrt hN)

/-- Explicit sample-size sufficiency: for every $\varepsilon > 0$ and $d \in \mathbb{N}$, choosing
$N = \lfloor \kappa^2 \varepsilon^{-2} 2^d \rfloor + 1$ yields
$\mathrm{disc}_{\Phi, \mathrm{qmc}}(N, d) \le \varepsilon \, \mathrm{disc}_\Phi(0, d)$. -/
theorem minDiscrepancyQMC_floor_add_one_le {ε : ℝ} (hε : 0 < ε) (d : ℕ) :
    minDiscrepancyQMC (Nat.floor (kappa ^ 2 / ε ^ 2 * (2 : ℝ) ^ d) + 1) d ≤
      ε * initialDiscrepancy d := by
  set N : ℕ := Nat.floor (kappa ^ 2 / ε ^ 2 * (2 : ℝ) ^ d) + 1
  have hN1 : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
  have hk_pos : 0 < kappa := kappa_pos
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ d := pow_pos two_pos d
  have hlt_N : kappa ^ 2 / ε ^ 2 * (2 : ℝ) ^ d < (N : ℝ) := by
    dsimp [N]; rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one (kappa ^ 2 / ε ^ 2 * (2 : ℝ) ^ d)
  have hsq_le : (kappa / ε * (2 : ℝ) ^ d) ^ 2 ≤ (N : ℝ) * (2 : ℝ) ^ d := by
    have hmul := mul_lt_mul_of_pos_right hlt_N hpow_pos
    have hring : (kappa / ε * (2 : ℝ) ^ d) ^ 2 =
        kappa ^ 2 / ε ^ 2 * (2 : ℝ) ^ d * (2 : ℝ) ^ d := by ring
    linarith
  have hbase_pos : 0 < kappa / ε * (2 : ℝ) ^ d := by positivity
  have hsqrt_ge : kappa / ε * (2 : ℝ) ^ d ≤ Real.sqrt ((N : ℝ) * (2 : ℝ) ^ d) := by
    rw [← Real.sqrt_sq hbase_pos.le]
    exact Real.sqrt_le_sqrt hsq_le
  have hinv_le : 1 / Real.sqrt ((N : ℝ) * (2 : ℝ) ^ d) ≤ (ε / kappa) * (1 / (2 : ℝ) ^ d) := by
    calc 1 / Real.sqrt ((N : ℝ) * (2 : ℝ) ^ d)
        ≤ 1 / (kappa / ε * (2 : ℝ) ^ d) := one_div_le_one_div_of_le hbase_pos hsqrt_ge
      _ = (ε / kappa) * (1 / (2 : ℝ) ^ d) := by field_simp [hk_pos.ne', hε.ne', hpow_pos.ne']
  calc minDiscrepancyQMC N d
      ≤ 1 / Real.sqrt ((N : ℝ) * (2 : ℝ) ^ d) := minDiscrepancyQMC_le_inv_sqrt hN1
    _ ≤ (ε / kappa) * (1 / (2 : ℝ) ^ d) := hinv_le
    _ ≤ (ε / kappa) * (kappa * initialDiscrepancy d) :=
        mul_le_mul_of_nonneg_left (two_pow_inv_le_kappa_mul_initialDiscrepancy d) (by positivity)
    _ = ε * initialDiscrepancy d := by field_simp [hk_pos.ne']

/-- For every $\varepsilon > 0$ and $d \in \mathbb{N}$, there exists $N \ge 1$ such that
$\mathrm{disc}_{\Phi, \mathrm{qmc}}(N, d) \le \varepsilon \, \mathrm{disc}_\Phi(0, d)$. -/
theorem exists_minDiscrepancyQMC_le {ε : ℝ} (hε : 0 < ε) (d : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ minDiscrepancyQMC N d ≤ ε * initialDiscrepancy d :=
  ⟨Nat.floor (kappa ^ 2 / ε ^ 2 * (2 : ℝ) ^ d) + 1, Nat.succ_le_succ (Nat.zero_le _),
    minDiscrepancyQMC_floor_add_one_le hε d⟩

/-- For every $\varepsilon > 0$ and $d \in \mathbb{N}$, there exists $N \ge 1$ such that
$\mathrm{disc}_{\Phi, +}(N, d) \le \varepsilon \, \mathrm{disc}_\Phi(0, d)$. -/
theorem exists_minDiscrepancyNonneg_le {ε : ℝ} (hε : 0 < ε) (d : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ minDiscrepancyNonneg N d ≤ ε * initialDiscrepancy d := by
  obtain ⟨N, hN, hle⟩ := exists_minDiscrepancyQMC_le hε d
  exact ⟨N, hN, (minDiscrepancyNonneg_le_minDiscrepancyQMC N d).trans hle⟩

/-- Nonemptiness of the admissible QMC sample-size set for every $\varepsilon > 0$ and
$d \in \mathbb{N}$. -/
theorem nonempty_admissibleQMC {ε : ℝ} (hε : 0 < ε) (d : ℕ) :
    {N : ℕ | 1 ≤ N ∧ minDiscrepancyQMC N d ≤ ε * initialDiscrepancy d}.Nonempty :=
  exists_minDiscrepancyQMC_le hε d

/-- Nonemptiness of the admissible nonnegative-weight sample-size set for every $\varepsilon > 0$
and $d \in \mathbb{N}$. -/
theorem nonempty_admissibleNonneg {ε : ℝ} (hε : 0 < ε) (d : ℕ) :
    {N : ℕ | 1 ≤ N ∧ minDiscrepancyNonneg N d ≤ ε * initialDiscrepancy d}.Nonempty :=
  exists_minDiscrepancyNonneg_le hε d

/-! ### Normalized Information Complexity and Guarded Attainment Properties -/

/-- Normalized $L\log L$-Luxemburg information complexity for arbitrary nonnegative quadrature
weights:
$$N_{\Phi, +}(\varepsilon, d) = \min\{N \in \mathbb{N}_{\ge 1} :
  \mathrm{disc}_{\Phi, +}(N, d) \le \varepsilon \, \mathrm{disc}_\Phi(0, d)\}.$$ -/
def infoComplexityNonneg (ε : ℝ) (d : ℕ) : ℕ :=
  sInf {N : ℕ | 1 ≤ N ∧ minDiscrepancyNonneg N d ≤ ε * initialDiscrepancy d}

theorem infoComplexityNonneg_def (ε : ℝ) (d : ℕ) :
    infoComplexityNonneg ε d =
      sInf {N : ℕ | 1 ≤ N ∧ minDiscrepancyNonneg N d ≤ ε * initialDiscrepancy d} := (rfl)

/-- Normalized $L\log L$-Luxemburg information complexity for equal QMC weights:
$$N_{\Phi, \mathrm{qmc}}(\varepsilon, d) = \min\{N \in \mathbb{N}_{\ge 1} :
  \mathrm{disc}_{\Phi, \mathrm{qmc}}(N, d) \le \varepsilon \, \mathrm{disc}_\Phi(0, d)\}.$$ -/
def infoComplexityQMC (ε : ℝ) (d : ℕ) : ℕ :=
  sInf {N : ℕ | 1 ≤ N ∧ minDiscrepancyQMC N d ≤ ε * initialDiscrepancy d}

theorem infoComplexityQMC_def (ε : ℝ) (d : ℕ) :
    infoComplexityQMC ε d =
      sInf {N : ℕ | 1 ≤ N ∧ minDiscrepancyQMC N d ≤ ε * initialDiscrepancy d} := (rfl)

/-- Attainment of `infoComplexityNonneg ε d` in the admissible sample-size set for
$\varepsilon > 0$. -/
theorem infoComplexityNonneg_mem {ε : ℝ} (hε : 0 < ε) (d : ℕ) :
    infoComplexityNonneg ε d ∈
      {N : ℕ | 1 ≤ N ∧ minDiscrepancyNonneg N d ≤ ε * initialDiscrepancy d} := by
  rw [infoComplexityNonneg_def]
  exact Nat.sInf_mem (nonempty_admissibleNonneg hε d)

/-- Strict positivity $1 \le N_{\Phi, +}(\varepsilon, d)$ for every $\varepsilon > 0$ and
$d \in \mathbb{N}$. -/
theorem one_le_infoComplexityNonneg {ε : ℝ} (hε : 0 < ε) (d : ℕ) :
    1 ≤ infoComplexityNonneg ε d :=
  (infoComplexityNonneg_mem hε d).1

/-- Strict positivity $0 < N_{\Phi, +}(\varepsilon, d)$ for every $\varepsilon > 0$ and
$d \in \mathbb{N}$. -/
theorem infoComplexityNonneg_pos {ε : ℝ} (hε : 0 < ε) (d : ℕ) :
    0 < infoComplexityNonneg ε d :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_infoComplexityNonneg hε d)

/-- Attainment of the error threshold
$\mathrm{disc}_{\Phi, +}(N_{\Phi, +}(\varepsilon, d), d) \le
\varepsilon \, \mathrm{disc}_\Phi(0, d)$ for $\varepsilon > 0$. -/
theorem minDiscrepancyNonneg_infoComplexityNonneg_le {ε : ℝ} (hε : 0 < ε) (d : ℕ) :
    minDiscrepancyNonneg (infoComplexityNonneg ε d) d ≤ ε * initialDiscrepancy d :=
  (infoComplexityNonneg_mem hε d).2

/-- Minimality of `infoComplexityNonneg ε d` among all positive sample sizes achieving relative
discrepancy at most $\varepsilon$. -/
theorem infoComplexityNonneg_le_of_le {ε : ℝ} {N d : ℕ} (hN : 1 ≤ N)
    (hle : minDiscrepancyNonneg N d ≤ ε * initialDiscrepancy d) :
    infoComplexityNonneg ε d ≤ N := by
  rw [infoComplexityNonneg_def]
  exact Nat.sInf_le ⟨hN, hle⟩

/-- Lower-bound characterization of `infoComplexityNonneg ε d` for $\varepsilon > 0$. -/
theorem le_infoComplexityNonneg_iff {ε : ℝ} (hε : 0 < ε) {M d : ℕ} :
    M ≤ infoComplexityNonneg ε d ↔
      ∀ N : ℕ, 1 ≤ N → minDiscrepancyNonneg N d ≤ ε * initialDiscrepancy d → M ≤ N :=
  ⟨fun hM _ hN hle ↦ hM.trans (infoComplexityNonneg_le_of_le hN hle),
    fun hall ↦ hall _ (one_le_infoComplexityNonneg hε d)
      (minDiscrepancyNonneg_infoComplexityNonneg_le hε d)⟩

/-- Strict lower-bound criterion: if every $1 \le k \le N$ has
$\mathrm{disc}_{\Phi, +}(k, d) > \varepsilon \, \mathrm{disc}_\Phi(0, d)$ (with $\varepsilon > 0$),
then $N < N_{\Phi, +}(\varepsilon, d)$. -/
theorem lt_infoComplexityNonneg_of_gt {ε : ℝ} (hε : 0 < ε) {N d : ℕ}
    (hgt : ∀ k : ℕ, 1 ≤ k → k ≤ N → ε * initialDiscrepancy d < minDiscrepancyNonneg k d) :
    N < infoComplexityNonneg ε d := by
  by_contra hle
  push Not at hle
  exact (hgt _ (one_le_infoComplexityNonneg hε d) hle).not_ge
    (minDiscrepancyNonneg_infoComplexityNonneg_le hε d)

/-- Attainment of `infoComplexityQMC ε d` in the admissible QMC sample-size set for
$\varepsilon > 0$. -/
theorem infoComplexityQMC_mem {ε : ℝ} (hε : 0 < ε) (d : ℕ) :
    infoComplexityQMC ε d ∈
      {N : ℕ | 1 ≤ N ∧ minDiscrepancyQMC N d ≤ ε * initialDiscrepancy d} := by
  rw [infoComplexityQMC_def]
  exact Nat.sInf_mem (nonempty_admissibleQMC hε d)

/-- Strict positivity $1 \le N_{\Phi, \mathrm{qmc}}(\varepsilon, d)$ for every $\varepsilon > 0$ and
$d \in \mathbb{N}$. -/
theorem one_le_infoComplexityQMC {ε : ℝ} (hε : 0 < ε) (d : ℕ) :
    1 ≤ infoComplexityQMC ε d :=
  (infoComplexityQMC_mem hε d).1

/-- Strict positivity $0 < N_{\Phi, \mathrm{qmc}}(\varepsilon, d)$ for every $\varepsilon > 0$ and
$d \in \mathbb{N}$. -/
theorem infoComplexityQMC_pos {ε : ℝ} (hε : 0 < ε) (d : ℕ) :
    0 < infoComplexityQMC ε d :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_infoComplexityQMC hε d)

/-- Attainment of the QMC error threshold
$\mathrm{disc}_{\Phi, \mathrm{qmc}}(N_{\Phi, \mathrm{qmc}}(\varepsilon, d), d) \le
\varepsilon \, \mathrm{disc}_\Phi(0, d)$ for $\varepsilon > 0$. -/
theorem minDiscrepancyQMC_infoComplexityQMC_le {ε : ℝ} (hε : 0 < ε) (d : ℕ) :
    minDiscrepancyQMC (infoComplexityQMC ε d) d ≤ ε * initialDiscrepancy d :=
  (infoComplexityQMC_mem hε d).2

/-- Minimality of `infoComplexityQMC ε d` among all positive sample sizes achieving QMC relative
discrepancy at most $\varepsilon$. -/
theorem infoComplexityQMC_le_of_le {ε : ℝ} {N d : ℕ} (hN : 1 ≤ N)
    (hle : minDiscrepancyQMC N d ≤ ε * initialDiscrepancy d) :
    infoComplexityQMC ε d ≤ N := by
  rw [infoComplexityQMC_def]
  exact Nat.sInf_le ⟨hN, hle⟩

/-- Lower-bound characterization of `infoComplexityQMC ε d` for $\varepsilon > 0$. -/
theorem le_infoComplexityQMC_iff {ε : ℝ} (hε : 0 < ε) {M d : ℕ} :
    M ≤ infoComplexityQMC ε d ↔
      ∀ N : ℕ, 1 ≤ N → minDiscrepancyQMC N d ≤ ε * initialDiscrepancy d → M ≤ N :=
  ⟨fun hM _ hN hle ↦ hM.trans (infoComplexityQMC_le_of_le hN hle),
    fun hall ↦ hall _ (one_le_infoComplexityQMC hε d)
      (minDiscrepancyQMC_infoComplexityQMC_le hε d)⟩

/-- Since equal QMC weights form a subclass of nonnegative weights,
$N_{\Phi, +}(\varepsilon, d) \le N_{\Phi, \mathrm{qmc}}(\varepsilon, d)$ for every $\varepsilon > 0$
and $d \in \mathbb{N}$. -/
theorem infoComplexityNonneg_le_infoComplexityQMC {ε : ℝ} (hε : 0 < ε) (d : ℕ) :
    infoComplexityNonneg ε d ≤ infoComplexityQMC ε d :=
  infoComplexityNonneg_le_of_le (one_le_infoComplexityQMC hε d)
    ((minDiscrepancyNonneg_le_minDiscrepancyQMC _ d).trans
      (minDiscrepancyQMC_infoComplexityQMC_le hε d))

/-- Antitonicity of `infoComplexityNonneg` in the error threshold $\varepsilon > 0$. -/
theorem infoComplexityNonneg_anti {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hle : ε₁ ≤ ε₂) (d : ℕ) :
    infoComplexityNonneg ε₂ d ≤ infoComplexityNonneg ε₁ d :=
  infoComplexityNonneg_le_of_le (one_le_infoComplexityNonneg hε₁ d)
    ((minDiscrepancyNonneg_infoComplexityNonneg_le hε₁ d).trans
      (mul_le_mul_of_nonneg_right hle (initialDiscrepancy_nonneg d)))

/-- Antitonicity of `infoComplexityQMC` in the error threshold $\varepsilon > 0$. -/
theorem infoComplexityQMC_anti {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hle : ε₁ ≤ ε₂) (d : ℕ) :
    infoComplexityQMC ε₂ d ≤ infoComplexityQMC ε₁ d :=
  infoComplexityQMC_le_of_le (one_le_infoComplexityQMC hε₁ d)
    ((minDiscrepancyQMC_infoComplexityQMC_le hε₁ d).trans
      (mul_le_mul_of_nonneg_right hle (initialDiscrepancy_nonneg d)))

/-- Explicit exponential upper bound
$N_{\Phi, \mathrm{qmc}}(\varepsilon, d) \le \lfloor \kappa^2 \varepsilon^{-2} 2^d \rfloor + 1$
for every $\varepsilon > 0$ and $d \in \mathbb{N}$. -/
theorem infoComplexityQMC_le_upper {ε : ℝ} (hε : 0 < ε) (d : ℕ) :
    infoComplexityQMC ε d ≤ Nat.floor (kappa ^ 2 / ε ^ 2 * (2 : ℝ) ^ d) + 1 :=
  infoComplexityQMC_le_of_le (Nat.succ_le_succ (Nat.zero_le _))
    (minDiscrepancyQMC_floor_add_one_le hε d)

/-- Explicit exponential upper bound
$N_{\Phi, +}(\varepsilon, d) \le \lfloor \kappa^2 \varepsilon^{-2} 2^d \rfloor + 1$
for every $\varepsilon > 0$ and $d \in \mathbb{N}$. -/
theorem infoComplexityNonneg_le_upper {ε : ℝ} (hε : 0 < ε) (d : ℕ) :
    infoComplexityNonneg ε d ≤ Nat.floor (kappa ^ 2 / ε ^ 2 * (2 : ℝ) ^ d) + 1 :=
  (infoComplexityNonneg_le_infoComplexityQMC hε d).trans (infoComplexityQMC_le_upper hε d)

/-- Eventual upper boundedness of $d \mapsto N_{\Phi, \mathrm{qmc}}(\varepsilon, d)^{1/d}$ as
$d \to \infty$ for every $\varepsilon > 0$. -/
theorem isBoundedUnder_le_infoComplexityQMC_root {ε : ℝ} (hε : 0 < ε) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun d : ℕ ↦ (infoComplexityQMC ε d : ℝ) ^ (1 / (d : ℝ))) := by
  set M : ℝ := max (kappa ^ 2 / ε ^ 2 + 1) 1
  have hM1 : 1 ≤ M := le_max_right _ _
  refine ⟨M * 2, ?_⟩
  rw [Filter.eventually_map]
  filter_upwards [Filter.eventually_ge_atTop 1] with d hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hd_ne : d ≠ 0 := by omega
  have hfl_nn : 0 ≤ kappa ^ 2 / ε ^ 2 * (2 : ℝ) ^ d := by positivity
  have hN_le : (infoComplexityQMC ε d : ℝ) ≤ (M * 2) ^ d := by
    have hu : (infoComplexityQMC ε d : ℝ) ≤ kappa ^ 2 / ε ^ 2 * (2 : ℝ) ^ d + 1 := by
      have hcast := Nat.cast_le (α := ℝ).2 (infoComplexityQMC_le_upper hε d)
      rw [Nat.cast_add, Nat.cast_one] at hcast
      linarith [Nat.floor_le hfl_nn]
    have h2d1 : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ one_le_two
    have hM_pow : M ≤ M ^ d := le_self_pow₀ hM1 hd_ne
    calc (infoComplexityQMC ε d : ℝ)
        ≤ kappa ^ 2 / ε ^ 2 * (2 : ℝ) ^ d + 1 := hu
      _ ≤ kappa ^ 2 / ε ^ 2 * (2 : ℝ) ^ d + (2 : ℝ) ^ d := by linarith
      _ = (kappa ^ 2 / ε ^ 2 + 1) * (2 : ℝ) ^ d := by ring
      _ ≤ M * (2 : ℝ) ^ d := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ M ^ d * (2 : ℝ) ^ d := mul_le_mul_of_nonneg_right hM_pow (by positivity)
      _ = (M * 2) ^ d := (mul_pow M 2 d).symm
  calc (infoComplexityQMC ε d : ℝ) ^ (1 / (d : ℝ))
      ≤ ((M * 2) ^ d) ^ (1 / (d : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hN_le (one_div_nonneg.2 hd_pos.le)
    _ = ((M * 2) ^ (d : ℝ)) ^ (1 / (d : ℝ)) := by rw [Real.rpow_natCast]
    _ = (M * 2) ^ ((d : ℝ) * (1 / (d : ℝ))) := (Real.rpow_mul (by positivity) _ _).symm
    _ = M * 2 := by rw [mul_one_div_cancel hd_pos.ne', Real.rpow_one]

/-- Eventual upper boundedness of $d \mapsto N_{\Phi, +}(\varepsilon, d)^{1/d}$ as $d \to \infty$
for every $\varepsilon > 0$. -/
theorem isBoundedUnder_le_infoComplexityNonneg_root {ε : ℝ} (hε : 0 < ε) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun d : ℕ ↦ (infoComplexityNonneg ε d : ℝ) ^ (1 / (d : ℝ))) := by
  refine (isBoundedUnder_le_infoComplexityQMC_root hε).mono_le (Eventually.of_forall fun d ↦ ?_)
  exact Real.rpow_le_rpow (Nat.cast_nonneg _)
    (Nat.cast_le.2 (infoComplexityNonneg_le_infoComplexityQMC hε d)) (by positivity)

/-- Coboundedness of $d \mapsto N_{\Phi, +}(\varepsilon, d)^{1/d}$ under `(· ≥ ·)` along
`Filter.atTop` for $\varepsilon > 0$, guarding `Filter.liminf` on $\mathbb{R}$ against unbounded
junk values. -/
theorem isCoboundedUnder_ge_infoComplexityNonneg_root {ε : ℝ} (hε : 0 < ε) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun d : ℕ ↦ (infoComplexityNonneg ε d : ℝ) ^ (1 / (d : ℝ))) :=
  (isBoundedUnder_le_infoComplexityNonneg_root hε).isCoboundedUnder_ge

/-- Coboundedness of $d \mapsto N_{\Phi, \mathrm{qmc}}(\varepsilon, d)^{1/d}$ under `(· ≥ ·)` along
`Filter.atTop` for $\varepsilon > 0$, guarding `Filter.liminf` on $\mathbb{R}$ against unbounded
junk values. -/
theorem isCoboundedUnder_ge_infoComplexityQMC_root {ε : ℝ} (hε : 0 < ε) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun d : ℕ ↦ (infoComplexityQMC ε d : ℝ) ^ (1 / (d : ℝ))) :=
  (isBoundedUnder_le_infoComplexityQMC_root hε).isCoboundedUnder_ge

/-- Lower boundedness of $d \mapsto N_{\Phi, +}(\varepsilon, d)^{1/d}$ under `(· ≥ ·)` along
`Filter.atTop`. -/
theorem isBoundedUnder_ge_infoComplexityNonneg_root (ε : ℝ) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun d : ℕ ↦ (infoComplexityNonneg ε d : ℝ) ^ (1 / (d : ℝ))) :=
  isBoundedUnder_of ⟨0, fun d ↦ Real.rpow_nonneg (Nat.cast_nonneg (infoComplexityNonneg ε d)) _⟩

/-- Lower boundedness of $d \mapsto N_{\Phi, \mathrm{qmc}}(\varepsilon, d)^{1/d}$ under `(· ≥ ·)`
along `Filter.atTop`. -/
theorem isBoundedUnder_ge_infoComplexityQMC_root (ε : ℝ) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun d : ℕ ↦ (infoComplexityQMC ε d : ℝ) ^ (1 / (d : ℝ))) :=
  isBoundedUnder_of ⟨0, fun d ↦ Real.rpow_nonneg (Nat.cast_nonneg (infoComplexityQMC ε d)) _⟩

/-! ### Curse of Dimensionality Predicate -/

/-- A complexity function `comp : ℝ → ℕ → ℕ` **suffers from the curse of dimensionality** if there
exist $C > 0$, $\gamma > 0$, and $\varepsilon_0 \in (0, 1)$ such that for every
$\varepsilon \in (0, \varepsilon_0)$ and infinitely many $d \in \mathbb{N}$,
`comp ε d ≥ C * (1 + γ) ^ d`. -/
def SuffersCurseOfDimensionality (comp : ℝ → ℕ → ℕ) : Prop :=
  ∃ C > 0, ∃ γ > 0, ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1,
    ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ᶠ d in Filter.atTop, C * (1 + γ) ^ d ≤ (comp ε d : ℝ)

theorem suffersCurseOfDimensionality_def (comp : ℝ → ℕ → ℕ) :
    SuffersCurseOfDimensionality comp =
      (∃ C > 0, ∃ γ > 0, ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ᶠ d in Filter.atTop, C * (1 + γ) ^ d ≤ (comp ε d : ℝ)) := (rfl)

@[simp, grind =] theorem suffersCurseOfDimensionality_iff {comp : ℝ → ℕ → ℕ} :
    SuffersCurseOfDimensionality comp ↔
      ∃ C > 0, ∃ γ > 0, ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ᶠ d in Filter.atTop, C * (1 + γ) ^ d ≤ (comp ε d : ℝ) :=
  Iff.rfl

/-- Eventual domination preserves `SuffersCurseOfDimensionality`. -/
theorem SuffersCurseOfDimensionality.mono {comp₁ comp₂ : ℝ → ℕ → ℕ}
    (h : SuffersCurseOfDimensionality comp₁)
    (hle : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ d in Filter.atTop, comp₁ ε d ≤ comp₂ ε d) :
    SuffersCurseOfDimensionality comp₂ := by
  rcases h with ⟨C, hC, γ, hγ, ε₀, hε₀, hall⟩
  refine ⟨C, hC, γ, hγ, ε₀, hε₀, fun ε hε ↦ ?_⟩
  have hε1 : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε.1, hε.2.trans hε₀.2⟩
  exact (hall ε hε).mp ((hle ε hε1).mono fun d hd h1 ↦ h1.trans (by exact_mod_cast hd))

/-- If `infoComplexityNonneg` suffers from the curse of dimensionality, then so does
`infoComplexityQMC`. -/
theorem suffersCurseOfDimensionality_infoComplexityQMC_of_nonneg
    (h : SuffersCurseOfDimensionality infoComplexityNonneg) :
    SuffersCurseOfDimensionality infoComplexityQMC :=
  h.mono fun _ hε ↦ Eventually.of_forall fun d ↦ infoComplexityNonneg_le_infoComplexityQMC hε.1 d

private lemma quad_bernoulli_le_pow {δ : ℝ} (hδ : 0 ≤ δ) (d : ℕ) :
    1 + (d : ℝ) * δ + (d : ℝ) * ((d : ℝ) - 1) / 2 * δ ^ 2 ≤ (1 + δ) ^ d := by
  induction d with
  | zero => simp
  | succ n ih =>
    have hn : (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 * δ ^ 3 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp
      · have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn_pos
        exact mul_nonneg (div_nonneg (mul_nonneg (by positivity) (by linarith)) zero_le_two)
          (pow_nonneg hδ 3)
    have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + δ)
    have hring : (1 + (n : ℝ) * δ + (n : ℝ) * ((n : ℝ) - 1) / 2 * δ ^ 2) * (1 + δ) =
        1 + ((n : ℝ) + 1) * δ + ((n : ℝ) + 1) * ((n : ℝ) + 1 - 1) / 2 * δ ^ 2 +
          (n : ℝ) * ((n : ℝ) - 1) / 2 * δ ^ 3 := by ring
    rw [pow_succ (1 + δ) n, Nat.cast_add, Nat.cast_one]
    linarith

/-- Criterion absorbing a polynomial $1 / d$ prefactor into the exponential base: if `comp` is
antitone on $(0, 1)$ and at some $\varepsilon_0 \in (0, 1)$ satisfies
$\mathrm{comp}(\varepsilon_0, d) \ge (c / d) \beta^d$ eventually as $d \to \infty$ with $c > 0$ and
$\beta > 1$, then `comp` suffers from the curse of dimensionality. -/
theorem suffersCurseOfDimensionality_of_anti_of_div_mul_pow_le {comp : ℝ → ℕ → ℕ}
    (hanti : ∀ ⦃ε₁ ε₂ : ℝ⦄, 0 < ε₁ → ε₁ ≤ ε₂ → ε₂ < 1 → ∀ d : ℕ, comp ε₂ d ≤ comp ε₁ d)
    {ε₀ c β : ℝ} (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1) (hc : 0 < c) (hβ : 1 < β)
    (hbound : ∀ᶠ (d : ℕ) in Filter.atTop, (c / (d : ℝ)) * β ^ d ≤ (comp ε₀ d : ℝ)) :
    SuffersCurseOfDimensionality comp := by
  set γ : ℝ := (β - 1) / 2
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  have h1γ_pos : 0 < 1 + γ := by linarith
  have h1γ_lt : 1 + γ < β := by dsimp [γ]; linarith
  set δ : ℝ := β / (1 + γ) - 1
  have hδ_pos : 0 < δ := sub_pos.2 ((one_lt_div h1γ_pos).2 h1γ_lt)
  have h1δ_eq : 1 + δ = β / (1 + γ) := by dsimp [δ]; ring
  set d₁ : ℕ := Nat.ceil (2 / δ ^ 2) + 2
  have hev_exp : ∀ᶠ (d : ℕ) in Filter.atTop, c * (1 + γ) ^ d ≤ (comp ε₀ d : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop d₁, hbound] with d hd hbd
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (by dsimp [d₁] at hd; omega)
    have h1γd_pos : (0 : ℝ) < (1 + γ) ^ d := pow_pos h1γ_pos d
    have hd_sub : 2 / δ ^ 2 ≤ (d : ℝ) - 1 := by
      have hceil := Nat.le_ceil (2 / δ ^ 2)
      have hd_cast : ((Nat.ceil (2 / δ ^ 2) : ℝ) + 2) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hfactor : 1 ≤ ((d : ℝ) - 1) / 2 * δ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hd_sub (div_nonneg (sq_nonneg δ) zero_le_two)
      have hlhs : (2 / δ ^ 2) * (δ ^ 2 / 2) = 1 := by field_simp [hδ_pos.ne']
      have hrhs : ((d : ℝ) - 1) * (δ ^ 2 / 2) = ((d : ℝ) - 1) / 2 * δ ^ 2 := by ring
      linarith
    have hd_le_pow : (d : ℝ) ≤ (β / (1 + γ)) ^ d := by
      have hqb := quad_bernoulli_le_pow hδ_pos.le d
      rw [h1δ_eq] at hqb
      have hdmul : (d : ℝ) ≤ (d : ℝ) * (((d : ℝ) - 1) / 2 * δ ^ 2) :=
        le_mul_of_one_le_right hd_pos.le hfactor
      have hring : (d : ℝ) * (((d : ℝ) - 1) / 2 * δ ^ 2) =
          (d : ℝ) * ((d : ℝ) - 1) / 2 * δ ^ 2 := by ring
      have hnn : 0 ≤ 1 + (d : ℝ) * δ := by positivity
      linarith
    have hpow_le : (1 + γ) ^ d ≤ (1 / (d : ℝ)) * β ^ d := by
      rw [div_pow] at hd_le_pow
      have hm := mul_le_mul_of_nonneg_right hd_le_pow h1γd_pos.le
      rw [div_mul_cancel₀ _ h1γd_pos.ne'] at hm
      rw [one_div_mul_eq_div, le_div_iff₀ hd_pos]
      linarith
    calc c * (1 + γ) ^ d
        ≤ c * ((1 / (d : ℝ)) * β ^ d) := mul_le_mul_of_nonneg_left hpow_le hc.le
      _ = (c / (d : ℝ)) * β ^ d := by ring
      _ ≤ (comp ε₀ d : ℝ) := hbd
  refine ⟨c, hc, γ, hγ_pos, ε₀, hε₀, fun ε hε ↦ ?_⟩
  exact (hev_exp.mono fun d hd ↦ hd.trans
    (by exact_mod_cast hanti hε.1 hε.2.le hε₀.2 d)).frequently

/-! ### Numerical Integration Worst-Case Complexity and Duality Identities -/

/-- Minimal $N$-point worst-case integration error for linear quadrature rules with nonnegative
weights on the anchored Sobolev–Orlicz space $\mathcal{F}_d$:
$$e^+(N, d) = \inf_{\substack{\boldsymbol{x}_1, \ldots, \boldsymbol{x}_N \in [0, 1]^d \\
  a_1, \ldots, a_N \ge 0}} e(Q_{\mathcal{P}, \mathcal{A}}; \mathcal{F}_d).$$ -/
def minIntegrationErrorNonneg (N d : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ),
    (∀ k, P k ∈ unitCube d) ∧ (∀ k, 0 ≤ a k) ∧ v = worstCaseError P a}

theorem minIntegrationErrorNonneg_def (N d : ℕ) :
    minIntegrationErrorNonneg N d =
      sInf {v : ℝ | ∃ (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ),
        (∀ k, P k ∈ unitCube d) ∧ (∀ k, 0 ≤ a k) ∧ v = worstCaseError P a} := (rfl)

/-- Normalized numerical-integration information complexity for linear quadrature rules with
nonnegative weights on $\mathcal{F}_d$:
$$N_{\mathrm{int}, +}(\varepsilon, d) = \min\{N \in \mathbb{N}_{\ge 1} :
  e^+(N, d) \le \varepsilon \, e(0; \mathcal{F}_d)\}.$$ -/
def integrationComplexityNonneg (ε : ℝ) (d : ℕ) : ℕ :=
  sInf {N : ℕ | 1 ≤ N ∧ minIntegrationErrorNonneg N d ≤ ε * initialIntegrationError d}

theorem integrationComplexityNonneg_def (ε : ℝ) (d : ℕ) :
    integrationComplexityNonneg ε d =
      sInf {N : ℕ | 1 ≤ N ∧ minIntegrationErrorNonneg N d ≤ ε * initialIntegrationError d} := (rfl)

/-- Nonnegativity of `worstCaseError P a` whenever all nodes lie in $[0, 1]^d$. -/
theorem worstCaseError_nonneg {N d : ℕ} {P : Fin N → Fin d → ℝ} (hP : ∀ k, P k ∈ unitCube d)
    (a : Fin N → ℝ) : 0 ≤ worstCaseError P a := by
  set S : Set ℝ := {v : ℝ | ∃ f : AnchoredSobolevOrlicz d,
    ‖f‖ ≤ 1 ∧ v = |cubeIntegralFun d f - quadratureRule P a f|}
  have h0 : (0 : ℝ) ∈ S := ⟨0, by simp, by simp [cubeIntegralFun_def, quadratureRule_def]⟩
  have hb : BddAbove S := ⟨luxemburgDiscrepancy (reflectedPoints P) a, by
    rintro _ ⟨f, hfn, rfl⟩
    exact (abs_integrationError_le hP a f).trans
      ((mul_le_mul_of_nonneg_right hfn (luxemburgDiscrepancy_nonneg _ _)).trans_eq (one_mul _))⟩
  rw [worstCaseError_def]
  exact le_csSup hb h0

/-- Nonemptiness of the admissible value set defining `minIntegrationErrorNonneg N d`. -/
theorem nonempty_minIntegrationErrorNonnegSet (N d : ℕ) :
    {v : ℝ | ∃ (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ),
      (∀ k, P k ∈ unitCube d) ∧ (∀ k, 0 ≤ a k) ∧ v = worstCaseError P a}.Nonempty :=
  ⟨_, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ zero_mem_unitCube d, fun _ ↦ le_rfl, rfl⟩

/-- Lower boundedness of the admissible value set defining `minIntegrationErrorNonneg N d`. -/
theorem bddBelow_minIntegrationErrorNonnegSet (N d : ℕ) :
    BddBelow {v : ℝ | ∃ (P : Fin N → Fin d → ℝ) (a : Fin N → ℝ),
      (∀ k, P k ∈ unitCube d) ∧ (∀ k, 0 ≤ a k) ∧ v = worstCaseError P a} :=
  ⟨0, fun _ ⟨_, a, hP, _, hv⟩ ↦ hv ▸ worstCaseError_nonneg hP a⟩

/-- Nonnegativity of `minIntegrationErrorNonneg N d`. -/
theorem minIntegrationErrorNonneg_nonneg (N d : ℕ) : 0 ≤ minIntegrationErrorNonneg N d := by
  rw [minIntegrationErrorNonneg_def]
  exact le_csInf (nonempty_minIntegrationErrorNonnegSet N d)
    fun _ ⟨_, a, hP, _, hv⟩ ↦ hv ▸ worstCaseError_nonneg hP a

/-- Infimum upper bound: any $N$-point quadrature rule in $[0, 1]^d$ with nonnegative weights
dominates `minIntegrationErrorNonneg N d`. -/
theorem minIntegrationErrorNonneg_le {N d : ℕ} {P : Fin N → Fin d → ℝ} {a : Fin N → ℝ}
    (hP : ∀ k, P k ∈ unitCube d) (ha : ∀ k, 0 ≤ a k) :
    minIntegrationErrorNonneg N d ≤ worstCaseError P a := by
  rw [minIntegrationErrorNonneg_def]
  exact csInf_le (bddBelow_minIntegrationErrorNonnegSet N d) ⟨P, a, hP, ha, rfl⟩

/-- **Minimal worst-case error duality**: for every $d \ge 1$ and $N \in \mathbb{N}$,
$e^+(N, d) = \mathrm{disc}_{\Phi, +}(N, d)$. -/
theorem minIntegrationErrorNonneg_eq_minDiscrepancyNonneg {N d : ℕ} (hd : 1 ≤ d) :
    minIntegrationErrorNonneg N d = minDiscrepancyNonneg N d := by
  rw [minIntegrationErrorNonneg_def]
  exact sInf_worstCaseError_nonneg_eq_minDiscrepancyNonneg hd

/-- Consistency at $N = 0$: for $d \ge 1$, $e^+(0, d) = e(0; \mathcal{F}_d)$. -/
theorem minIntegrationErrorNonneg_zero {d : ℕ} (hd : 1 ≤ d) :
    minIntegrationErrorNonneg 0 d = initialIntegrationError d := by
  rw [minIntegrationErrorNonneg_eq_minDiscrepancyNonneg hd, minDiscrepancyNonneg_zero,
    initialIntegrationError_eq_initialDiscrepancy hd]

/-- **Integration–discrepancy complexity identity**: for every $d \ge 1$ and $\varepsilon \in
\mathbb{R}$, $N_{\mathrm{int}, +}(\varepsilon, d) = N_{\Phi, +}(\varepsilon, d)$. -/
theorem integrationComplexityNonneg_eq_infoComplexityNonneg {ε : ℝ} {d : ℕ} (hd : 1 ≤ d) :
    integrationComplexityNonneg ε d = infoComplexityNonneg ε d := by
  rw [integrationComplexityNonneg_def, infoComplexityNonneg_def,
    initialIntegrationError_eq_initialDiscrepancy hd]
  simp_rw [minIntegrationErrorNonneg_eq_minDiscrepancyNonneg hd]

/-- Strict positivity $1 \le N_{\mathrm{int}, +}(\varepsilon, d)$ for $\varepsilon > 0$ and
$d \ge 1$. -/
theorem one_le_integrationComplexityNonneg {ε : ℝ} (hε : 0 < ε) {d : ℕ} (hd : 1 ≤ d) :
    1 ≤ integrationComplexityNonneg ε d := by
  rw [integrationComplexityNonneg_eq_infoComplexityNonneg hd]
  exact one_le_infoComplexityNonneg hε d

/-- Attainment of the error threshold
$e^+(N_{\mathrm{int}, +}(\varepsilon, d), d) \le \varepsilon \, e(0; \mathcal{F}_d)$ for
$\varepsilon > 0$ and $d \ge 1$. -/
theorem minIntegrationErrorNonneg_integrationComplexityNonneg_le {ε : ℝ} (hε : 0 < ε) {d : ℕ}
    (hd : 1 ≤ d) :
    minIntegrationErrorNonneg (integrationComplexityNonneg ε d) d ≤
      ε * initialIntegrationError d := by
  rw [minIntegrationErrorNonneg_eq_minDiscrepancyNonneg hd,
    integrationComplexityNonneg_eq_infoComplexityNonneg hd,
    initialIntegrationError_eq_initialDiscrepancy hd]
  exact minDiscrepancyNonneg_infoComplexityNonneg_le hε d

/-- Minimality of `integrationComplexityNonneg ε d` among all positive sample sizes achieving
relative worst-case integration error at most $\varepsilon$. -/
theorem integrationComplexityNonneg_le_of_le {ε : ℝ} {N d : ℕ} (hN : 1 ≤ N)
    (hle : minIntegrationErrorNonneg N d ≤ ε * initialIntegrationError d) :
    integrationComplexityNonneg ε d ≤ N := by
  rw [integrationComplexityNonneg_def]
  exact Nat.sInf_le ⟨hN, hle⟩

/-- Equivalence of the curse of dimensionality between nonnegative-weight integration complexity on
$\mathcal{F}_d$ and nonnegative-weight $L\log L$-Luxemburg discrepancy complexity. -/
theorem suffersCurseOfDimensionality_integrationComplexityNonneg_iff :
    SuffersCurseOfDimensionality integrationComplexityNonneg ↔
      SuffersCurseOfDimensionality infoComplexityNonneg := by
  refine ⟨fun h ↦ h.mono fun _ _ ↦ ?_, fun h ↦ h.mono fun _ _ ↦ ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop 1] with d hd
    rw [integrationComplexityNonneg_eq_infoComplexityNonneg hd]
  · filter_upwards [Filter.eventually_ge_atTop 1] with d hd
    rw [integrationComplexityNonneg_eq_infoComplexityNonneg hd]

end Papers.arxiv_2610_21717
