module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiaosheng Zhang, Lin Zhou, Xuelong Li,
   "Exact Second-Order Asymptotics for Covert Communication over DMCs with Variational Distance
   Constraints", arXiv:2609.24675 (v2), https://arxiv.org/abs/2609.24675v2. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.InformationTheory.ChannelCoding.Basic
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Channel Model, Covert Codes, and Pulse-Position Modulation

This module formalizes the finite-alphabet divergences, product distributions, binary-input
discrete memoryless covert communication channel model, covert coding definitions, and
pulse-position modulation (PPM) input and warden output distributions from Section II of
Zhang, Zhou, and Li (`arXiv:2609.24675v2`).

## Main declarations

* `klPMF`, `tvPMF`, `chiSqPMF`: KL divergence, variational distance, and chi-squared divergence
  on finite-alphabet PMFs, together with bridges to `InformationTheory.klDiv` and
  `ProbabilityTheory.probTvDist`.
* `prodPMF`, `constProdPMF`, `channelProdPMF`, `tensorPMF`, `tvPMF_tensor_right`,
  `tvPMF_append`, `tvPMF_prod_const_right`: finite product PMFs, memoryless channel extensions,
  and invariance of variational distance under tensoring with a common distribution.
* `BinaryCovertDMC`, `exists_binaryCovertDMC_bsc`: binary-input covert communication channel with
  all standing non-degeneracy assumptions and an explicit asymmetric BSC witness.
* `CovertCode`, `IsReliable`, `IsCovertCodeV`, `IsCovertCodeD`, `maxMsgSizeV`, `maxMsgSizeD`:
  secret-key-assisted covert block codes, reliability and covertness criteria, and nonemptiness
  and finiteness of the achievable message-size set.
* `ppmBlockPMF`, `ppmBlockProdPMF`, `ppmWardenDist`, `ppmInputPMF`,
  `ppmInputPMF_bind_wardenChannel`, `tvPMF_ppmWardenDist_eq`: weight-one PPM blocks, full-length
  PPM warden output and input laws, their channel pushforward identity, and trailing-zero removal
  for variational distance.

## Source correspondence

* Section II.A–C of `latex_0920.tex` (`arXiv:2609.24675v2`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Real

namespace Papers.arxiv_2609_24675

/-! ### Divergences on finite-alphabet PMFs -/

private lemma toMeasure_ac_of_pmf_ac {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P Q : PMF α) (hac : ∀ x, Q x = 0 → P x = 0) :
    P.toMeasure ≪ Q.toMeasure := by
  intro s hs
  have hs_meas : MeasurableSet s := (Set.toFinite s).measurableSet
  rw [PMF.toMeasure_apply_eq_zero_iff P hs_meas]
  rw [PMF.toMeasure_apply_eq_zero_iff Q hs_meas] at hs
  rw [Set.disjoint_left] at hs ⊢
  intro x hxP hx_s
  have hQ0 : Q x = 0 := by
    by_contra hne
    exact hs ((Q.mem_support_iff x).mpr hne) hx_s
  exact hxP (hac x hQ0)

section Divergences

variable {α : Type*} [Fintype α]

/-- Kullback–Leibler divergence `∑ x, P(x) * log (P(x) / Q(x))` on finite-alphabet PMFs
(using Lean's totalized `0 * log 0 = 0`; valid as KL divergence when `∀ x, Q x = 0 → P x = 0`). -/
noncomputable def klPMF (P Q : PMF α) : ℝ :=
  ∑ x : α, (P x).toReal * Real.log ((P x).toReal / (Q x).toReal)

/-- Definitional unfolding of `klPMF`. -/
theorem klPMF_def (P Q : PMF α) :
    klPMF P Q = ∑ x : α, (P x).toReal * Real.log ((P x).toReal / (Q x).toReal) := rfl

/-- The KL divergence of a finite-alphabet PMF with itself vanishes. -/
@[simp, grind =]
theorem klPMF_self (P : PMF α) : klPMF P P = 0 := by
  rw [klPMF_def]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases h : (P x).toReal = 0
  · simp [h]
  · simp [div_self h]

/-- Under absolute continuity `∀ x, Q x = 0 → P x = 0`, `klPMF P Q` equals the real value of
Mathlib's measure-theoretic `InformationTheory.klDiv P.toMeasure Q.toMeasure`. -/
theorem klPMF_eq_toReal_klDiv [MeasurableSpace α] [MeasurableSingletonClass α]
    (P Q : PMF α) (hac : ∀ x, Q x = 0 → P x = 0) :
    klPMF P Q = (InformationTheory.klDiv P.toMeasure Q.toMeasure).toReal := by
  have h_ac : P.toMeasure ≪ Q.toMeasure := toMeasure_ac_of_pmf_ac P Q hac
  have h_eq : P.toMeasure Set.univ = Q.toMeasure Set.univ := by simp
  rw [InformationTheory.toReal_klDiv_of_measure_eq h_ac h_eq,
    integral_fintype Integrable.of_finite, klPMF_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul, Measure.real, PMF.toMeasure_apply_singleton P x (measurableSet_singleton x)]
  by_cases hQ : Q x = 0
  · have hP : P x = 0 := hac x hQ
    simp [hP]
  · have hQ_meas : Q.toMeasure {x} ≠ 0 := by
      rwa [PMF.toMeasure_apply_singleton Q x (measurableSet_singleton x)]
    have hQ_top : Q.toMeasure {x} ≠ ∞ := measure_ne_top Q.toMeasure {x}
    rw [Measure.llr_eq_log_real_div_real_singleton P.toMeasure Q.toMeasure x hQ_meas hQ_top,
      Measure.real, Measure.real,
      PMF.toMeasure_apply_singleton P x (measurableSet_singleton x),
      PMF.toMeasure_apply_singleton Q x (measurableSet_singleton x)]

/-- Nonnegativity of `klPMF P Q` under `∀ x, Q x = 0 → P x = 0`. -/
theorem klPMF_nonneg (P Q : PMF α) (hac : ∀ x, Q x = 0 → P x = 0) :
    0 ≤ klPMF P Q := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  rw [klPMF_eq_toReal_klDiv P Q hac]
  exact ENNReal.toReal_nonneg

/-- Under `∀ x, Q x = 0 → P x = 0`, `klPMF P Q = 0` if and only if `P = Q`. -/
theorem klPMF_eq_zero_iff (P Q : PMF α) (hac : ∀ x, Q x = 0 → P x = 0) :
    klPMF P Q = 0 ↔ P = Q := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have h_ac : P.toMeasure ≪ Q.toMeasure := toMeasure_ac_of_pmf_ac P Q hac
  have h_ne_top : InformationTheory.klDiv P.toMeasure Q.toMeasure ≠ ∞ :=
    InformationTheory.klDiv_ne_top h_ac Integrable.of_finite
  rw [klPMF_eq_toReal_klDiv P Q hac, ENNReal.toReal_eq_zero_iff, or_iff_left h_ne_top,
    InformationTheory.klDiv_eq_zero_iff, PMF.toMeasure_inj]

/-- Strict positivity of `klPMF P Q` when `∀ x, Q x = 0 → P x = 0` and `P ≠ Q`. -/
theorem klPMF_pos_of_ne (P Q : PMF α) (hac : ∀ x, Q x = 0 → P x = 0) (hne : P ≠ Q) :
    0 < klPMF P Q :=
  lt_of_le_of_ne (klPMF_nonneg P Q hac) (Ne.symm (mt (klPMF_eq_zero_iff P Q hac).mp hne))

/-- Variational (total-variation) distance `(1 / 2) * ∑ x, |P(x) - Q(x)|` on finite-alphabet
PMFs. -/
noncomputable def tvPMF (P Q : PMF α) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : α, |(P x).toReal - (Q x).toReal|

/-- Definitional unfolding of `tvPMF`. -/
theorem tvPMF_def (P Q : PMF α) :
    tvPMF P Q = (1 / 2 : ℝ) * ∑ x : α, |(P x).toReal - (Q x).toReal| := rfl

/-- On any finite measurable space with measurable singletons, `tvPMF P Q` equals Mathlib's
normalized total-variation distance `ProbabilityTheory.probTvDist P.toMeasure Q.toMeasure`. -/
theorem tvPMF_eq_probTvDist [MeasurableSpace α] [MeasurableSingletonClass α] (P Q : PMF α) :
    tvPMF P Q = ProbabilityTheory.probTvDist P.toMeasure Q.toMeasure := by
  rw [tvPMF_def, InformationTheory.probTvDist_eq_half_sum_abs]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Measure.real, Measure.real,
    PMF.toMeasure_apply_singleton P x (measurableSet_singleton x),
    PMF.toMeasure_apply_singleton Q x (measurableSet_singleton x)]

/-- Variational distance `tvPMF P Q` is nonnegative. -/
theorem tvPMF_nonneg (P Q : PMF α) : 0 ≤ tvPMF P Q := by
  rw [tvPMF_def]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Variational distance `tvPMF P Q` is at most `1`. -/
theorem tvPMF_le_one (P Q : PMF α) : tvPMF P Q ≤ 1 := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  rw [tvPMF_eq_probTvDist]
  exact probTvDist_le_one P.toMeasure Q.toMeasure

/-- Variational distance from a PMF to itself is zero. -/
@[simp, grind =]
theorem tvPMF_self (P : PMF α) : tvPMF P P = 0 := by
  simp [tvPMF_def]

/-- Symmetry of variational distance `tvPMF`. -/
theorem tvPMF_symm (P Q : PMF α) : tvPMF P Q = tvPMF Q P := by
  simp only [tvPMF_def, abs_sub_comm]

/-- Triangle inequality for variational distance `tvPMF`. -/
theorem tvPMF_triangle (P Q R : PMF α) : tvPMF P R ≤ tvPMF P Q + tvPMF Q R := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  simp_rw [tvPMF_eq_probTvDist]
  exact probTvDist_triangle P.toMeasure Q.toMeasure R.toMeasure

/-- Variational distance vanishes if and only if the two PMFs are equal. -/
@[simp, grind =]
theorem tvPMF_eq_zero_iff (P Q : PMF α) : tvPMF P Q = 0 ↔ P = Q := by
  rw [tvPMF_def, mul_eq_zero]
  refine ⟨fun h ↦ PMF.ext fun x ↦ ?_, fun h ↦ by subst h; simp⟩
  have hsum : ∑ y : α, |(P y).toReal - (Q y).toReal| = 0 := h.resolve_left (by norm_num)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _] at hsum
  have hx := sub_eq_zero.mp (abs_eq_zero.mp (hsum x (Finset.mem_univ x)))
  exact (ENNReal.toReal_eq_toReal_iff' (P.apply_ne_top x) (Q.apply_ne_top x)).mp hx

/-- Overlap identity `tvPMF P Q = 1 - ∑ x, min (P x).toReal (Q x).toReal`. -/
theorem tvPMF_eq_one_sub_sum_min (P Q : PMF α) :
    tvPMF P Q = 1 - ∑ x : α, min (P x).toReal (Q x).toReal := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  rw [tvPMF_eq_probTvDist, InformationTheory.probTvDist_eq_one_sub_sum_min]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Measure.real, Measure.real,
    PMF.toMeasure_apply_singleton P x (measurableSet_singleton x),
    PMF.toMeasure_apply_singleton Q x (measurableSet_singleton x)]

/-- Pearson chi-squared divergence `∑ x, (P(x) - Q(x))^2 / Q(x)` on finite-alphabet PMFs. -/
noncomputable def chiSqPMF (P Q : PMF α) : ℝ :=
  ∑ x : α, ((P x).toReal - (Q x).toReal) ^ 2 / (Q x).toReal

/-- Definitional unfolding of `chiSqPMF`. -/
theorem chiSqPMF_def (P Q : PMF α) :
    chiSqPMF P Q = ∑ x : α, ((P x).toReal - (Q x).toReal) ^ 2 / (Q x).toReal := rfl

/-- Chi-squared divergence `chiSqPMF P Q` is nonnegative. -/
theorem chiSqPMF_nonneg (P Q : PMF α) : 0 ≤ chiSqPMF P Q := by
  rw [chiSqPMF_def]
  exact Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) ENNReal.toReal_nonneg

/-- Chi-squared divergence from a PMF to itself is zero. -/
@[simp, grind =]
theorem chiSqPMF_self (P : PMF α) : chiSqPMF P P = 0 := by
  simp [chiSqPMF_def]

/-- Under `∀ x, Q x = 0 → P x = 0`, `chiSqPMF P Q = 0` if and only if `P = Q`. -/
theorem chiSqPMF_eq_zero_iff (P Q : PMF α) (hac : ∀ x, Q x = 0 → P x = 0) :
    chiSqPMF P Q = 0 ↔ P = Q := by
  refine ⟨fun h ↦ PMF.ext fun x ↦ ?_, fun h ↦ by subst h; simp⟩
  rw [chiSqPMF_def, Finset.sum_eq_zero_iff_of_nonneg
    fun _ _ ↦ div_nonneg (sq_nonneg _) ENNReal.toReal_nonneg] at h
  by_cases hQ : Q x = 0
  · rw [hac x hQ, hQ]
  · have hQ_pos : 0 < (Q x).toReal := ENNReal.toReal_pos hQ (Q.apply_ne_top x)
    have hdiv := h x (Finset.mem_univ x)
    rw [div_eq_zero_iff] at hdiv
    have hsq := sub_eq_zero.mp (sq_eq_zero_iff.mp (hdiv.resolve_right hQ_pos.ne'))
    exact (ENNReal.toReal_eq_toReal_iff' (P.apply_ne_top x) (Q.apply_ne_top x)).mp hsq

/-- Strict positivity of `chiSqPMF P Q` when `∀ x, Q x = 0 → P x = 0` and `P ≠ Q`. -/
theorem chiSqPMF_pos_of_ne (P Q : PMF α) (hac : ∀ x, Q x = 0 → P x = 0) (hne : P ≠ Q) :
    0 < chiSqPMF P Q :=
  lt_of_le_of_ne (chiSqPMF_nonneg P Q) (Ne.symm (mt (chiSqPMF_eq_zero_iff P Q hac).mp hne))

/-- Second-moment identity `chiSqPMF P Q = ∑ x, P(x)^2 / Q(x) - 1` when
`∀ x, Q x = 0 → P x = 0`. -/
theorem chiSqPMF_eq_sum_sq_div_sub_one (P Q : PMF α) (hac : ∀ x, Q x = 0 → P x = 0) :
    chiSqPMF P Q = ∑ x : α, (P x).toReal ^ 2 / (Q x).toReal - 1 := by
  rw [chiSqPMF_def]
  have hterm : ∑ x : α, ((P x).toReal - (Q x).toReal) ^ 2 / (Q x).toReal =
      ∑ x : α, ((P x).toReal ^ 2 / (Q x).toReal - 2 * (P x).toReal + (Q x).toReal) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hQ : Q x = 0
    · have hP : P x = 0 := hac x hQ
      simp [hP, hQ]
    · have hQ_pos : (Q x).toReal ≠ 0 := (ENNReal.toReal_pos hQ (Q.apply_ne_top x)).ne'
      field_simp [hQ_pos]
      ring
  rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    P.sum_toReal_eq_one, Q.sum_toReal_eq_one]
  ring

end Divergences

/-! ### Product PMFs, product channels, and variational distance tensor invariance -/

section ProductPMFs

private theorem hasSum_prodPMF_aux :
    ∀ (n : ℕ) {β : Fin n → Type*} (q : ∀ i, PMF (β i)),
      ∑' f : ∀ i, β i, ∏ i, q i (f i) = 1
  | 0, _, _ => by rw [tsum_fintype]; simp
  | n + 1, β, q => by
    rw [← (Fin.consEquiv β).tsum_eq, _root_.tsum_prod']
    have hprod : ∀ (x : β 0) (g : ∀ j : Fin n, β j.succ),
        (∏ i : Fin (n + 1), q i (Fin.consEquiv β (x, g) i)) =
          q 0 x * ∏ j : Fin n, q j.succ (g j) := fun _ _ ↦ Fin.prod_univ_succ _
    simp_rw [hprod, ENNReal.tsum_mul_left, hasSum_prodPMF_aux n (fun j ↦ q j.succ),
      mul_one, (q 0).tsum_coe]

/-- Finite independent product probability mass function `∏ i, p i (x i)` on `ι → α`. -/
noncomputable def prodPMF {ι α : Type*} [Fintype ι] (p : ι → PMF α) : PMF (ι → α) :=
  ⟨fun x ↦ ∏ i, p i (x i), CompleteLattice.summable.hasSum_iff.2 <| by
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    let ev : (Fin (Fintype.card ι) → α) ≃ (ι → α) := Equiv.piCongrLeft (fun _ ↦ α) e
    rw [← ev.tsum_eq]
    have hcongr : ∀ g : Fin (Fintype.card ι) → α,
        (∏ i, p i (ev g i)) = ∏ j, p (e j) (g j) := fun g ↦
      (e.prod_comp _).symm.trans (Finset.prod_congr rfl fun j _ ↦ by simp [ev])
    simp_rw [hcongr]
    exact hasSum_prodPMF_aux (Fintype.card ι) (fun j ↦ p (e j))⟩

/-- Definitional unfolding of `prodPMF`. -/
theorem prodPMF_def {ι α : Type*} [Fintype ι] (p : ι → PMF α) :
    (prodPMF p : (ι → α) → ℝ≥0∞) = fun x ↦ ∏ i, p i (x i) := rfl

/-- Pointwise evaluation of `prodPMF`. -/
@[simp, grind =]
theorem prodPMF_apply {ι α : Type*} [Fintype ι] (p : ι → PMF α) (x : ι → α) :
    prodPMF p x = ∏ i, p i (x i) := rfl

/-- Real-valued pointwise evaluation of `prodPMF`. -/
theorem toReal_prodPMF_apply {ι α : Type*} [Fintype ι] (p : ι → PMF α) (x : ι → α) :
    (prodPMF p x).toReal = ∏ i, (p i (x i)).toReal := by
  rw [prodPMF_apply, ENNReal.toReal_prod]

private theorem tsum_prod_indicator_aux {α : Type*} :
    ∀ (n : ℕ) (q : Fin n → PMF α) (s : Fin n → Set α),
      (∑' x : Fin n → α, ∏ i, (s i).indicator (q i) (x i)) =
        ∏ i : Fin n, ∑' a : α, (s i).indicator (q i) a
  | 0, _, _ => by rw [tsum_fintype]; simp
  | n + 1, q, s => by
    rw [← (Fin.consEquiv (fun _ ↦ α)).tsum_eq, _root_.tsum_prod']
    have hprod : ∀ (a : α) (g : Fin n → α),
        (∏ i : Fin (n + 1), (s i).indicator (q i) (Fin.consEquiv (fun _ ↦ α) (a, g) i)) =
          (s 0).indicator (q 0) a * ∏ j : Fin n, (s j.succ).indicator (q j.succ) (g j) :=
      fun _ _ ↦ Fin.prod_univ_succ _
    simp_rw [hprod, ENNReal.tsum_mul_left, tsum_prod_indicator_aux n (fun j ↦ q j.succ)
      (fun j ↦ s j.succ), Fin.prod_univ_succ]
    exact ENNReal.tsum_mul_right

/-- The measure associated with `prodPMF p` equals Mathlib's product measure `Measure.pi`. -/
theorem prodPMF_toMeasure {ι α : Type*} [Fintype ι] [MeasurableSpace α] (p : ι → PMF α) :
    (prodPMF p).toMeasure = Measure.pi fun i ↦ (p i).toMeasure := by
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  have hpi_meas : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [(prodPMF p).toMeasure_apply hpi_meas]
  have hind : ∀ x : ι → α,
      (Set.univ.pi s).indicator (prodPMF p) x = ∏ i, (s i).indicator (p i) (x i) := by
    classical
    intro x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx, prodPMF_apply]
      exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hx i trivial) _).symm
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hx
      obtain ⟨i₀, hi₀⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  simp_rw [hind]
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let ev : (Fin (Fintype.card ι) → α) ≃ (ι → α) := Equiv.piCongrLeft (fun _ ↦ α) e
  rw [← ev.tsum_eq]
  have hcongr : ∀ g : Fin (Fintype.card ι) → α,
      (∏ i, (s i).indicator (p i) (ev g i)) =
        ∏ j, (s (e j)).indicator (p (e j)) (g j) := fun g ↦
    (e.prod_comp _).symm.trans (Finset.prod_congr rfl fun j _ ↦ by simp [ev])
  simp_rw [hcongr, tsum_prod_indicator_aux, ← e.prod_comp]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact ((p (e i)).toMeasure_apply (hs (e i))).symm

/-- `n`-fold i.i.d. product PMF `q^{⊗ n}` on `Fin n → α`. -/
noncomputable def constProdPMF {α : Type*} (q : PMF α) (n : ℕ) : PMF (Fin n → α) :=
  prodPMF (fun _ : Fin n ↦ q)

/-- Definitional unfolding of `constProdPMF`. -/
theorem constProdPMF_def {α : Type*} (q : PMF α) (n : ℕ) :
    constProdPMF q n = prodPMF (fun _ : Fin n ↦ q) := rfl

/-- Pointwise evaluation of `constProdPMF`. -/
@[simp, grind =]
theorem constProdPMF_apply {α : Type*} (q : PMF α) (n : ℕ) (x : Fin n → α) :
    constProdPMF q n x = ∏ i, q (x i) := rfl

/-- Measure associated with `constProdPMF q n`. -/
theorem constProdPMF_toMeasure {α : Type*} [MeasurableSpace α] (q : PMF α) (n : ℕ) :
    (constProdPMF q n).toMeasure = Measure.pi fun _ : Fin n ↦ q.toMeasure :=
  prodPMF_toMeasure (fun _ : Fin n ↦ q)

/-- `n`-fold memoryless channel extension `W^{⊗ n}` evaluated at input sequence `x`. -/
noncomputable def channelProdPMF {α β : Type*} (W : α → PMF β) {n : ℕ}
    (x : Fin n → α) : PMF (Fin n → β) :=
  prodPMF (fun i ↦ W (x i))

/-- Definitional unfolding of `channelProdPMF`. -/
theorem channelProdPMF_def {α β : Type*} (W : α → PMF β) {n : ℕ} (x : Fin n → α) :
    channelProdPMF W x = prodPMF (fun i ↦ W (x i)) := rfl

/-- Pointwise evaluation of `channelProdPMF`. -/
@[simp, grind =]
theorem channelProdPMF_apply {α β : Type*} (W : α → PMF β) {n : ℕ}
    (x : Fin n → α) (y : Fin n → β) :
    channelProdPMF W x y = ∏ i, W (x i) (y i) := rfl

/-- Real-valued pointwise evaluation of `channelProdPMF`. -/
theorem toReal_channelProdPMF_apply {α β : Type*} (W : α → PMF β) {n : ℕ}
    (x : Fin n → α) (y : Fin n → β) :
    (channelProdPMF W x y).toReal = ∏ i, (W (x i) (y i)).toReal := by
  rw [channelProdPMF_apply, ENNReal.toReal_prod]

/-- Independent product `P ⊗ Q` on `α × β`. -/
noncomputable def tensorPMF {α β : Type*} (P : PMF α) (Q : PMF β) : PMF (α × β) :=
  P.bind fun a ↦ Q.map fun b ↦ (a, b)

/-- Definitional unfolding of `tensorPMF`. -/
theorem tensorPMF_def {α β : Type*} (P : PMF α) (Q : PMF β) :
    tensorPMF P Q = P.bind fun a ↦ Q.map fun b ↦ (a, b) := rfl

/-- Pointwise evaluation of `tensorPMF`. -/
@[simp, grind =]
theorem tensorPMF_apply {α β : Type*} (P : PMF α) (Q : PMF β) (z : α × β) :
    tensorPMF P Q z = P z.1 * Q z.2 := by
  classical
  rw [tensorPMF_def, PMF.bind_apply, tsum_eq_single z.1]
  · rw [PMF.map_apply, tsum_eq_single z.2]
    · simp
    · intro b hb
      simp [show z ≠ (z.1, b) from fun h ↦ hb (congrArg Prod.snd h).symm]
  · intro a ha
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun b ↦ by
      simp [show z ≠ (a, b) from fun h ↦ ha (congrArg Prod.fst h).symm], mul_zero]

/-- Real-valued pointwise evaluation of `tensorPMF`. -/
theorem toReal_tensorPMF_apply {α β : Type*} (P : PMF α) (Q : PMF β) (z : α × β) :
    (tensorPMF P Q z).toReal = (P z.1).toReal * (Q z.2).toReal := by
  rw [tensorPMF_apply, ENNReal.toReal_mul]

/-- Mapping two PMFs along a bijection preserves variational distance `tvPMF`. -/
theorem tvPMF_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (P Q : PMF α) :
    tvPMF (P.map e) (Q.map e) = tvPMF P Q := by
  classical
  have hmap : ∀ (R : PMF α) (y : β), (R.map e) y = R (e.symm y) := fun R y ↦ by
    rw [PMF.map_apply, tsum_eq_single (e.symm y)]
    · simp
    · intro x hx
      have heq : y ≠ e x := fun h ↦ hx (e.eq_symm_apply.mpr h.symm)
      simp [heq]
  rw [tvPMF_def, tvPMF_def]
  congr 1
  refine Fintype.sum_equiv e.symm _ _ fun y ↦ ?_
  simp [hmap]

/-- Tensoring two distributions with the same second marginal `Q` preserves variational
distance. -/
theorem tvPMF_tensor_right {α β : Type*} [Fintype α] [Fintype β]
    (P R : PMF α) (Q : PMF β) :
    tvPMF (tensorPMF P Q) (tensorPMF R Q) = tvPMF P R := by
  rw [tvPMF_def, tvPMF_def, Fintype.sum_prod_type]
  congr 1
  have hpt : ∀ (a : α) (b : β),
      |(tensorPMF P Q (a, b)).toReal - (tensorPMF R Q (a, b)).toReal| =
        |(P a).toReal - (R a).toReal| * (Q b).toReal := fun a b ↦ by
    rw [toReal_tensorPMF_apply, toReal_tensorPMF_apply, ← sub_mul, abs_mul,
      abs_of_nonneg ENNReal.toReal_nonneg]
  simp_rw [hpt, ← Finset.mul_sum, Q.sum_toReal_eq_one, mul_one]

/-- Appending an independent distribution `Q` on `Fin r → α` preserves variational distance. -/
theorem tvPMF_append {α : Type*} [Fintype α] {k r : ℕ}
    (P R : PMF (Fin k → α)) (Q : PMF (Fin r → α)) :
    tvPMF ((tensorPMF P Q).map (Fin.appendEquiv k r))
      ((tensorPMF R Q).map (Fin.appendEquiv k r)) = tvPMF P R := by
  rw [tvPMF_map_equiv, tvPMF_tensor_right]

/-- Tensoring two distributions on `Fin k → α` with the same `Q₀^{⊗ r}` preserves variational
distance. -/
theorem tvPMF_prod_const_right {α : Type*} [Fintype α] {k r : ℕ}
    (P R : PMF (Fin k → α)) (q : PMF α) :
    tvPMF ((tensorPMF P (constProdPMF q r)).map (Fin.appendEquiv k r))
      ((tensorPMF R (constProdPMF q r)).map (Fin.appendEquiv k r)) = tvPMF P R :=
  tvPMF_append P R (constProdPMF q r)

end ProductPMFs

/-! ### Binary-input covert communication channel -/

section CovertChannel

/-- A binary-input covert communication channel `(Bool, W_{Y|X}, W_{Z|X}, Y, Z)` satisfying the
standing absolute-continuity and non-degeneracy conditions `Q₁ ≪ Q₀`, `Q₁ ≠ Q₀`, `P₁ ≪ P₀`,
`D_P > 0`, and `V_P > 0`. -/
structure BinaryCovertDMC (Y Z : Type*) [Fintype Y] [Fintype Z] where
  /-- Main channel from transmitter to legitimate receiver (`false` = innocent symbol `0`). -/
  mainChannel : Bool → PMF Y
  /-- Warden's channel from transmitter to warden (`false` = innocent symbol `0`). -/
  wardenChannel : Bool → PMF Z
  /-- Standing absolute continuity `Q₁ ≪ Q₀` at the warden. -/
  warden_ac : ∀ z, wardenChannel false z = 0 → wardenChannel true z = 0
  /-- Standing non-degeneracy `Q₁ ≠ Q₀` at the warden. -/
  warden_ne : wardenChannel true ≠ wardenChannel false
  /-- Standing absolute continuity `P₁ ≪ P₀` at the legitimate receiver. -/
  main_ac : ∀ y, mainChannel false y = 0 → mainChannel true y = 0
  /-- Standing positivity `D_P = D(P₁ ‖ P₀) > 0`. -/
  klMain_pos : 0 < klPMF (mainChannel true) (mainChannel false)
  /-- Standing positivity of the channel dispersion `V_P > 0`. -/
  varentropyMain_pos :
    0 < ∑ y : Y, (mainChannel true y).toReal *
      (Real.log ((mainChannel true y).toReal / (mainChannel false y).toReal) -
        klPMF (mainChannel true) (mainChannel false)) ^ 2

namespace BinaryCovertDMC

variable {Y Z : Type*} [Fintype Y] [Fintype Z] (C : BinaryCovertDMC Y Z)

/-- Legitimate receiver's output distribution `P₀ = W_{Y|X}(· | 0)` for the innocent symbol. -/
noncomputable def P₀ : PMF Y := C.mainChannel false

/-- Legitimate receiver's output distribution `P₁ = W_{Y|X}(· | 1)` for the non-innocent
symbol. -/
noncomputable def P₁ : PMF Y := C.mainChannel true

/-- Warden's output distribution `Q₀ = W_{Z|X}(· | 0)` for the innocent symbol. -/
noncomputable def Q₀ : PMF Z := C.wardenChannel false

/-- Warden's output distribution `Q₁ = W_{Z|X}(· | 1)` for the non-innocent symbol. -/
noncomputable def Q₁ : PMF Z := C.wardenChannel true

/-- Definitional unfolding of `BinaryCovertDMC.P₀`. -/
theorem P₀_def : C.P₀ = C.mainChannel false := rfl

/-- Definitional unfolding of `BinaryCovertDMC.P₁`. -/
theorem P₁_def : C.P₁ = C.mainChannel true := rfl

/-- Definitional unfolding of `BinaryCovertDMC.Q₀`. -/
theorem Q₀_def : C.Q₀ = C.wardenChannel false := rfl

/-- Definitional unfolding of `BinaryCovertDMC.Q₁`. -/
theorem Q₁_def : C.Q₁ = C.wardenChannel true := rfl

/-- Legitimate-channel KL divergence `D_P = D(P₁ ‖ P₀)`. -/
noncomputable def D_P : ℝ := klPMF C.P₁ C.P₀

/-- Warden-channel KL divergence `D_Q = D(Q₁ ‖ Q₀)`. -/
noncomputable def D_Q : ℝ := klPMF C.Q₁ C.Q₀

/-- Legitimate-channel varentropy `V_P = Var_{P₁}[log(P₁(Y) / P₀(Y))]`. -/
noncomputable def V_P : ℝ :=
  ∑ y : Y, (C.P₁ y).toReal * (Real.log ((C.P₁ y).toReal / (C.P₀ y).toReal) - C.D_P) ^ 2

/-- Warden-channel chi-squared divergence `χ₂(Q₁ ‖ Q₀)`. -/
noncomputable def chiSqWarden : ℝ := chiSqPMF C.Q₁ C.Q₀

/-- Definitional unfolding of `BinaryCovertDMC.D_P`. -/
theorem D_P_def : C.D_P = klPMF C.P₁ C.P₀ := rfl

/-- Definitional unfolding of `BinaryCovertDMC.D_Q`. -/
theorem D_Q_def : C.D_Q = klPMF C.Q₁ C.Q₀ := rfl

/-- Definitional unfolding of `BinaryCovertDMC.V_P`. -/
theorem V_P_def :
    C.V_P = ∑ y : Y, (C.P₁ y).toReal *
      (Real.log ((C.P₁ y).toReal / (C.P₀ y).toReal) - C.D_P) ^ 2 := rfl

/-- Definitional unfolding of `BinaryCovertDMC.chiSqWarden`. -/
theorem chiSqWarden_def : C.chiSqWarden = chiSqPMF C.Q₁ C.Q₀ := rfl

/-- Positivity `0 < D_P`. -/
theorem D_P_pos : 0 < C.D_P := C.klMain_pos

/-- Positivity `0 < D_Q`, deduced from `Q₁ ≪ Q₀` and `Q₁ ≠ Q₀`. -/
theorem D_Q_pos : 0 < C.D_Q :=
  klPMF_pos_of_ne C.Q₁ C.Q₀ C.warden_ac C.warden_ne

/-- Positivity `0 < V_P`. -/
theorem V_P_pos : 0 < C.V_P := C.varentropyMain_pos

/-- Positivity `0 < χ₂(Q₁ ‖ Q₀)`, deduced from `Q₁ ≪ Q₀` and `Q₁ ≠ Q₀`. -/
theorem chiSqWarden_pos : 0 < C.chiSqWarden :=
  chiSqPMF_pos_of_ne C.Q₁ C.Q₀ C.warden_ac C.warden_ne

end BinaryCovertDMC

/-- Binary symmetric channel `BSC(p)` on `Bool` for crossover probability `p ∈ [0, 1]`. -/
noncomputable def bscChannel (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Bool → PMF Bool :=
  fun x ↦ PMF.ofFintype
    (fun y : Bool ↦ ENNReal.ofReal (if y = x then 1 - p else p))
    (by cases x <;> simp [← ENNReal.ofReal_add, hp0, sub_nonneg.mpr hp1])

/-- Pointwise evaluation of `bscChannel`. -/
@[simp, grind =]
theorem bscChannel_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x y : Bool) :
    bscChannel p hp0 hp1 x y = ENNReal.ofReal (if y = x then 1 - p else p) := rfl

/-- Real-valued pointwise evaluation of `bscChannel`. -/
theorem toReal_bscChannel_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x y : Bool) :
    (bscChannel p hp0 hp1 x y).toReal = if y = x then 1 - p else p := by
  rw [bscChannel_apply, ENNReal.toReal_ofReal]
  split_ifs <;> linarith

/-- Joint non-vacuity witness: there exists a `BinaryCovertDMC Bool Bool` instantiated with
`mainChannel = BSC(1/10)` and `wardenChannel = BSC(3/10)` satisfying all standing assumptions. -/
theorem exists_binaryCovertDMC_bsc :
    ∃ C : BinaryCovertDMC Bool Bool,
      C.mainChannel = bscChannel (1 / 10) (by norm_num) (by norm_num) ∧
        C.wardenChannel = bscChannel (3 / 10) (by norm_num) (by norm_num) := by
  let Wmain := bscChannel (1 / 10) (by norm_num) (by norm_num)
  let Wward := bscChannel (3 / 10) (by norm_num) (by norm_num)
  have hward_ac : ∀ z, Wward false z = 0 → Wward true z = 0 := by
    intro z hz
    cases z <;> simp [Wward, ENNReal.ofReal_eq_zero] at hz <;> norm_num at hz
  have hward_ne : Wward true ≠ Wward false := by
    intro h
    have htrue := congrArg (fun p : PMF Bool ↦ (p true).toReal) h
    simp [Wward] at htrue
    norm_num at htrue
  have hmain_ac : ∀ y, Wmain false y = 0 → Wmain true y = 0 := by
    intro y hy
    cases y <;> simp [Wmain, ENNReal.ofReal_eq_zero] at hy; norm_num at hy
  have hmain_ne : Wmain true ≠ Wmain false := by
    intro h
    have htrue := congrArg (fun p : PMF Bool ↦ (p true).toReal) h
    simp [Wmain] at htrue
    norm_num at htrue
  have hkl_pos : 0 < klPMF (Wmain true) (Wmain false) :=
    klPMF_pos_of_ne (Wmain true) (Wmain false) hmain_ac hmain_ne
  have hvar_pos : 0 < ∑ y : Bool, (Wmain true y).toReal *
      (Real.log ((Wmain true y).toReal / (Wmain false y).toReal) -
        klPMF (Wmain true) (Wmain false)) ^ 2 := by
    have hnn : 0 ≤ ∑ y : Bool, (Wmain true y).toReal *
        (Real.log ((Wmain true y).toReal / (Wmain false y).toReal) -
          klPMF (Wmain true) (Wmain false)) ^ 2 :=
      Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    have hsum0 := (Finset.sum_eq_zero_iff_of_nonneg
      fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)).mp h0.symm
    have hf := hsum0 false (Finset.mem_univ false)
    have ht := hsum0 true (Finset.mem_univ true)
    have hpf : (Wmain true false).toReal = 1 / 10 := by simp [Wmain]
    have hpt : (Wmain true true).toReal = 9 / 10 := by simp [Wmain]; norm_num
    have hqf : (Wmain false false).toReal = 9 / 10 := by simp [Wmain]; norm_num
    have hqt : (Wmain false true).toReal = 1 / 10 := by simp [Wmain]
    rw [hpf, hqf] at hf
    rw [hpt, hqt] at ht
    have hkl_f : Real.log ((1 / 10 : ℝ) / (9 / 10)) = klPMF (Wmain true) (Wmain false) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hf).resolve_left (by norm_num)))
    have hkl_t : Real.log ((9 / 10 : ℝ) / (1 / 10)) = klPMF (Wmain true) (Wmain false) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp ht).resolve_left (by norm_num)))
    have hlog_eq : Real.log ((1 / 10 : ℝ) / (9 / 10)) = Real.log ((9 / 10 : ℝ) / (1 / 10)) :=
      hkl_f.trans hkl_t.symm
    have hratio := Real.log_injOn_pos (by norm_num) (by norm_num) hlog_eq
    norm_num at hratio
  exact ⟨⟨Wmain, Wward, hward_ac, hward_ne, hmain_ac, hkl_pos, hvar_pos⟩, rfl, rfl⟩

end CovertChannel

/-! ### Covert codes, reliability, covertness, and optimal message sizes -/

section CovertCodes

/-- Uniform probability mass function on `Fin m` for `0 < m`. -/
noncomputable def uniformFinPMF (m : ℕ) (hm : 0 < m) : PMF (Fin m) :=
  PMF.ofFintype (fun _ : Fin m ↦ ((m : ℕ) : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hm.ne') (ENNReal.natCast_ne_top m))

/-- Definitional unfolding of `uniformFinPMF`. -/
theorem uniformFinPMF_def (m : ℕ) (hm : 0 < m) :
    (uniformFinPMF m hm : Fin m → ℝ≥0∞) = fun _ ↦ ((m : ℕ) : ℝ≥0∞)⁻¹ := rfl

/-- Pointwise evaluation of `uniformFinPMF`. -/
@[simp, grind =]
theorem uniformFinPMF_apply (m : ℕ) (hm : 0 < m) (i : Fin m) :
    uniformFinPMF m hm i = ((m : ℕ) : ℝ≥0∞)⁻¹ := rfl

/-- Real-valued pointwise evaluation of `uniformFinPMF`. -/
theorem toReal_uniformFinPMF_apply (m : ℕ) (hm : 0 < m) (i : Fin m) :
    (uniformFinPMF m hm i).toReal = 1 / (m : ℝ) := by
  rw [uniformFinPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-- Secret-key-assisted `(M, K, n)` covert block code consisting of positive parameters `M, K, n`,
an encoder `Fin K → Fin M → (Fin n → Bool)`, and a decoder `(Fin n → Y) → Fin K → Fin M`. -/
structure CovertCode (Y Z : Type*) (M K n : ℕ) where
  /-- Positive message set size. -/
  M_pos : 0 < M
  /-- Positive secret-key set size. -/
  K_pos : 0 < K
  /-- Positive blocklength. -/
  n_pos : 0 < n
  /-- Encoder mapping key `s` and message `w` to a binary length-`n` codeword. -/
  encoder : Fin K → Fin M → (Fin n → Bool)
  /-- Decoder mapping received sequence `y` and key `s` to a message estimate. -/
  decoder : (Fin n → Y) → Fin K → Fin M

namespace CovertCode

variable {Y Z : Type*} [Fintype Y] [Fintype Z] {M K n : ℕ}

/-- Uniform distribution on `Fin K × Fin M` for a `CovertCode` (since `0 < K` and `0 < M`). -/
noncomputable def uniformKeyMsgPMF (code : CovertCode Y Z M K n) : PMF (Fin K × Fin M) :=
  tensorPMF (uniformFinPMF K code.K_pos) (uniformFinPMF M code.M_pos)

/-- Warden's induced output distribution `P̂_{Z^n}` averaged uniformly over key `S` and
message `W`. -/
noncomputable def inducedWardenDist (C : BinaryCovertDMC Y Z)
    (code : CovertCode Y Z M K n) : PMF (Fin n → Z) :=
  code.uniformKeyMsgPMF.bind fun p ↦ channelProdPMF C.wardenChannel (code.encoder p.1 p.2)

/-- Definitional unfolding of `CovertCode.inducedWardenDist`. -/
theorem inducedWardenDist_def (C : BinaryCovertDMC Y Z) (code : CovertCode Y Z M K n) :
    code.inducedWardenDist C =
      code.uniformKeyMsgPMF.bind fun p ↦ channelProdPMF C.wardenChannel (code.encoder p.1 p.2) :=
  rfl

/-- Pointwise formula for `CovertCode.inducedWardenDist`. -/
theorem inducedWardenDist_apply (C : BinaryCovertDMC Y Z) (code : CovertCode Y Z M K n)
    (z : Fin n → Z) :
    code.inducedWardenDist C z =
      ((K : ℕ) : ℝ≥0∞)⁻¹ * ((M : ℕ) : ℝ≥0∞)⁻¹ *
        ∑ s : Fin K, ∑ w : Fin M, channelProdPMF C.wardenChannel (code.encoder s w) z := by
  rw [inducedWardenDist_def, PMF.bind_apply, tsum_fintype, Fintype.sum_prod_type]
  simp_rw [uniformKeyMsgPMF, tensorPMF_apply, uniformFinPMF_apply, ← Finset.mul_sum]

/-- Real-valued pointwise formula for `CovertCode.inducedWardenDist`. -/
theorem toReal_inducedWardenDist_apply (C : BinaryCovertDMC Y Z)
    (code : CovertCode Y Z M K n) (z : Fin n → Z) :
    (code.inducedWardenDist C z).toReal =
      (1 / ((K : ℝ) * (M : ℝ))) *
        ∑ s : Fin K, ∑ w : Fin M, (channelProdPMF C.wardenChannel (code.encoder s w) z).toReal := by
  rw [inducedWardenDist_apply, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun s _ ↦ ENNReal.sum_ne_top.mpr fun w _ ↦
      (channelProdPMF C.wardenChannel (code.encoder s w)).apply_ne_top z]
  simp_rw [ENNReal.toReal_sum fun w _ ↦
    (channelProdPMF C.wardenChannel (code.encoder _ w)).apply_ne_top z]
  ring

/-- The induced warden output distribution is always absolutely continuous with respect to
`Q₀^{⊗ n}` because `Q₁ ≪ Q₀`. -/
theorem inducedWardenDist_ac (C : BinaryCovertDMC Y Z) (code : CovertCode Y Z M K n)
    (z : Fin n → Z) (hz : constProdPMF C.Q₀ n z = 0) :
    code.inducedWardenDist C z = 0 := by
  rw [constProdPMF_apply, Finset.prod_eq_zero_iff] at hz
  obtain ⟨i, _, hi⟩ := hz
  have hi_both : ∀ b : Bool, C.wardenChannel b (z i) = 0 := fun b ↦ by
    cases b
    · exact hi
    · exact C.warden_ac (z i) hi
  rw [inducedWardenDist_apply, mul_eq_zero]
  right
  refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
  rw [channelProdPMF_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hi_both (code.encoder s w i))

/-- Conditional decoding error probability `Pr{φ(Y^n, s) ≠ w | S = s, W = w}`. -/
noncomputable def errProb (C : BinaryCovertDMC Y Z) (code : CovertCode Y Z M K n)
    (s : Fin K) (w : Fin M) : ℝ :=
  ∑ y : Fin n → Y, if code.decoder y s ≠ w then
    (channelProdPMF C.mainChannel (code.encoder s w) y).toReal else 0

/-- Definitional unfolding of `CovertCode.errProb`. -/
theorem errProb_def (C : BinaryCovertDMC Y Z) (code : CovertCode Y Z M K n)
    (s : Fin K) (w : Fin M) :
    code.errProb C s w = ∑ y : Fin n → Y, if code.decoder y s ≠ w then
      (channelProdPMF C.mainChannel (code.encoder s w) y).toReal else 0 := rfl

/-- Every per-pair error probability `code.errProb C s w` is nonnegative. -/
theorem errProb_nonneg (C : BinaryCovertDMC Y Z) (code : CovertCode Y Z M K n)
    (s : Fin K) (w : Fin M) : 0 ≤ code.errProb C s w := by
  rw [errProb_def]
  exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- Every per-pair error probability `code.errProb C s w` is at most `1`. -/
theorem errProb_le_one (C : BinaryCovertDMC Y Z) (code : CovertCode Y Z M K n)
    (s : Fin K) (w : Fin M) : code.errProb C s w ≤ 1 := by
  rw [errProb_def]
  refine (Finset.sum_le_sum fun y _ ↦ ?_).trans_eq
    (channelProdPMF C.mainChannel (code.encoder s w)).sum_toReal_eq_one
  split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]

/-- Complementary success-probability representation of `code.errProb C s w`. -/
theorem errProb_eq_one_sub (C : BinaryCovertDMC Y Z) (code : CovertCode Y Z M K n)
    (s : Fin K) (w : Fin M) :
    code.errProb C s w = 1 - ∑ y : Fin n → Y, if code.decoder y s = w then
      (channelProdPMF C.mainChannel (code.encoder s w) y).toReal else 0 := by
  rw [errProb_def, ← (channelProdPMF C.mainChannel (code.encoder s w)).sum_toReal_eq_one,
    eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases h : code.decoder y s = w <;> simp [h]

/-- Maximum decoding error probability `P_{err}^*` over all `(s, w) ∈ Fin K × Fin M`. -/
noncomputable def maxErrProb (C : BinaryCovertDMC Y Z) (code : CovertCode Y Z M K n) : ℝ :=
  sSup (Set.range fun p : Fin K × Fin M ↦ code.errProb C p.1 p.2)

/-- Definitional unfolding of `CovertCode.maxErrProb`. -/
theorem maxErrProb_def (C : BinaryCovertDMC Y Z) (code : CovertCode Y Z M K n) :
    code.maxErrProb C = sSup (Set.range fun p : Fin K × Fin M ↦ code.errProb C p.1 p.2) := rfl

private theorem bddAbove_range_errProb (C : BinaryCovertDMC Y Z)
    (code : CovertCode Y Z M K n) :
    BddAbove (Set.range fun p : Fin K × Fin M ↦ code.errProb C p.1 p.2) :=
  ⟨1, by rintro _ ⟨p, rfl⟩; exact code.errProb_le_one C p.1 p.2⟩

/-- Each per-pair error probability is bounded above by `code.maxErrProb C`. -/
theorem errProb_le_maxErrProb (C : BinaryCovertDMC Y Z) (code : CovertCode Y Z M K n)
    (s : Fin K) (w : Fin M) : code.errProb C s w ≤ code.maxErrProb C :=
  le_csSup (bddAbove_range_errProb C code) ⟨(s, w), rfl⟩

/-- Upper-bound characterization of `code.maxErrProb C ≤ ε`. -/
theorem maxErrProb_le_iff (C : BinaryCovertDMC Y Z) (code : CovertCode Y Z M K n) {ε : ℝ} :
    code.maxErrProb C ≤ ε ↔ ∀ s w, code.errProb C s w ≤ ε := by
  have hne : (Set.range fun p : Fin K × Fin M ↦ code.errProb C p.1 p.2).Nonempty :=
    ⟨code.errProb C ⟨0, code.K_pos⟩ ⟨0, code.M_pos⟩,
      ⟨(⟨0, code.K_pos⟩, ⟨0, code.M_pos⟩), rfl⟩⟩
  rw [maxErrProb_def, csSup_le_iff (bddAbove_range_errProb C code) hne]
  exact ⟨fun h s w ↦ h _ ⟨(s, w), rfl⟩, by rintro h _ ⟨⟨s, w⟩, rfl⟩; exact h s w⟩

/-- Maximum error probability `code.maxErrProb C` is nonnegative. -/
theorem maxErrProb_nonneg (C : BinaryCovertDMC Y Z) (code : CovertCode Y Z M K n) :
    0 ≤ code.maxErrProb C :=
  (code.errProb_nonneg C ⟨0, code.K_pos⟩ ⟨0, code.M_pos⟩).trans
    (code.errProb_le_maxErrProb C ⟨0, code.K_pos⟩ ⟨0, code.M_pos⟩)

/-- Maximum error probability `code.maxErrProb C` is at most `1`. -/
theorem maxErrProb_le_one (C : BinaryCovertDMC Y Z) (code : CovertCode Y Z M K n) :
    code.maxErrProb C ≤ 1 :=
  (code.maxErrProb_le_iff C).mpr fun s w ↦ code.errProb_le_one C s w

end CovertCode

section ReliabilityAndCovertness

variable {Y Z : Type*} [Fintype Y] [Fintype Z] {M K n : ℕ}

/-- A code is `ε`-reliable if its maximum decoding error probability is at most `ε`. -/
def IsReliable (C : BinaryCovertDMC Y Z) (code : CovertCode Y Z M K n) (ε : ℝ) : Prop :=
  code.maxErrProb C ≤ ε

/-- Definitional unfolding of `IsReliable`. -/
theorem isReliable_def (C : BinaryCovertDMC Y Z) (code : CovertCode Y Z M K n) (ε : ℝ) :
    IsReliable C code ε = (code.maxErrProb C ≤ ε) := rfl

/-- Characterization of `IsReliable`. -/
@[simp, grind =]
theorem isReliable_iff (C : BinaryCovertDMC Y Z) (code : CovertCode Y Z M K n) (ε : ℝ) :
    IsReliable C code ε ↔ code.maxErrProb C ≤ ε := Iff.rfl

/-- An `(M, K, n, ε, δ)_V` covert code under variational distance. -/
def IsCovertCodeV (C : BinaryCovertDMC Y Z) (code : CovertCode Y Z M K n) (ε δ : ℝ) : Prop :=
  IsReliable C code ε ∧ tvPMF (code.inducedWardenDist C) (constProdPMF C.Q₀ n) ≤ δ

/-- Definitional unfolding of `IsCovertCodeV`. -/
theorem isCovertCodeV_def (C : BinaryCovertDMC Y Z) (code : CovertCode Y Z M K n) (ε δ : ℝ) :
    IsCovertCodeV C code ε δ =
      (IsReliable C code ε ∧ tvPMF (code.inducedWardenDist C) (constProdPMF C.Q₀ n) ≤ δ) := rfl

/-- Characterization of `IsCovertCodeV`. -/
@[simp, grind =]
theorem isCovertCodeV_iff (C : BinaryCovertDMC Y Z) (code : CovertCode Y Z M K n) (ε δ : ℝ) :
    IsCovertCodeV C code ε δ ↔
      IsReliable C code ε ∧ tvPMF (code.inducedWardenDist C) (constProdPMF C.Q₀ n) ≤ δ := Iff.rfl

/-- An `(M, K, n, ε, δ)_D` covert code under Kullback–Leibler divergence. -/
def IsCovertCodeD (C : BinaryCovertDMC Y Z) (code : CovertCode Y Z M K n) (ε δ : ℝ) : Prop :=
  IsReliable C code ε ∧ klPMF (code.inducedWardenDist C) (constProdPMF C.Q₀ n) ≤ δ

/-- Definitional unfolding of `IsCovertCodeD`. -/
theorem isCovertCodeD_def (C : BinaryCovertDMC Y Z) (code : CovertCode Y Z M K n) (ε δ : ℝ) :
    IsCovertCodeD C code ε δ =
      (IsReliable C code ε ∧ klPMF (code.inducedWardenDist C) (constProdPMF C.Q₀ n) ≤ δ) := rfl

/-- Characterization of `IsCovertCodeD`. -/
@[simp, grind =]
theorem isCovertCodeD_iff (C : BinaryCovertDMC Y Z) (code : CovertCode Y Z M K n) (ε δ : ℝ) :
    IsCovertCodeD C code ε δ ↔
      IsReliable C code ε ∧ klPMF (code.inducedWardenDist C) (constProdPMF C.Q₀ n) ≤ δ := Iff.rfl

/-- Largest achievable message set size `M_V^*(n, ε, δ)` under variational distance. -/
noncomputable def maxMsgSizeV (C : BinaryCovertDMC Y Z) (n : ℕ) (ε δ : ℝ) : ℕ :=
  sSup {M : ℕ | ∃ (K : ℕ) (code : CovertCode Y Z M K n), IsCovertCodeV C code ε δ}

/-- Definitional unfolding of `maxMsgSizeV`. -/
theorem maxMsgSizeV_def (C : BinaryCovertDMC Y Z) (n : ℕ) (ε δ : ℝ) :
    maxMsgSizeV C n ε δ =
      sSup {M : ℕ | ∃ (K : ℕ) (code : CovertCode Y Z M K n), IsCovertCodeV C code ε δ} := rfl

/-- Largest achievable message set size `M_D^*(n, ε, δ)` under KL divergence. -/
noncomputable def maxMsgSizeD (C : BinaryCovertDMC Y Z) (n : ℕ) (ε δ : ℝ) : ℕ :=
  sSup {M : ℕ | ∃ (K : ℕ) (code : CovertCode Y Z M K n), IsCovertCodeD C code ε δ}

/-- Definitional unfolding of `maxMsgSizeD`. -/
theorem maxMsgSizeD_def (C : BinaryCovertDMC Y Z) (n : ℕ) (ε δ : ℝ) :
    maxMsgSizeD C n ε δ =
      sSup {M : ℕ | ∃ (K : ℕ) (code : CovertCode Y Z M K n), IsCovertCodeD C code ε δ} := rfl

private def trivialCovertCode (Y Z : Type*) (n : ℕ) (hn : 0 < n) : CovertCode Y Z 1 1 n where
  M_pos := Nat.one_pos
  K_pos := Nat.one_pos
  n_pos := hn
  encoder := fun _ _ _ ↦ false
  decoder := fun _ _ ↦ 0

private lemma trivialCovertCode_maxErrProb (C : BinaryCovertDMC Y Z) (n : ℕ) (hn : 0 < n) :
    (trivialCovertCode Y Z n hn).maxErrProb C = 0 := by
  refine le_antisymm ?_ ((trivialCovertCode Y Z n hn).maxErrProb_nonneg C)
  rw [(trivialCovertCode Y Z n hn).maxErrProb_le_iff C]
  intro s w
  rw [CovertCode.errProb_def]
  exact le_of_eq (Finset.sum_eq_zero fun y _ ↦ ite_eq_right (not_not.mpr (Subsingleton.elim _ _)))

private lemma trivialCovertCode_inducedWardenDist (C : BinaryCovertDMC Y Z) (n : ℕ) (hn : 0 < n) :
    (trivialCovertCode Y Z n hn).inducedWardenDist C = constProdPMF C.Q₀ n := by
  ext z
  rw [CovertCode.inducedWardenDist_apply]
  simp only [Nat.cast_one, inv_one, one_mul, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton]
  rfl

/-- For `0 < n`, `0 ≤ ε`, and `0 ≤ δ`, the `(1, 1, n)` all-innocent code witnesses nonemptiness
of the variational-distance achievable message-size set. -/
theorem msgSizeSetV_nonempty (C : BinaryCovertDMC Y Z) {n : ℕ} (hn : 0 < n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    1 ∈ {M : ℕ | ∃ (K : ℕ) (code : CovertCode Y Z M K n), IsCovertCodeV C code ε δ} := by
  refine ⟨1, trivialCovertCode Y Z n hn, ?_, ?_⟩
  · rw [isReliable_iff, trivialCovertCode_maxErrProb]
    exact hε
  · rw [trivialCovertCode_inducedWardenDist, tvPMF_self]
    exact hδ

/-- For `0 < n`, `0 ≤ ε`, and `0 ≤ δ`, the `(1, 1, n)` all-innocent code witnesses nonemptiness
of the KL-divergence achievable message-size set. -/
theorem msgSizeSetD_nonempty (C : BinaryCovertDMC Y Z) {n : ℕ} (hn : 0 < n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    1 ∈ {M : ℕ | ∃ (K : ℕ) (code : CovertCode Y Z M K n), IsCovertCodeD C code ε δ} := by
  refine ⟨1, trivialCovertCode Y Z n hn, ?_, ?_⟩
  · rw [isReliable_iff, trivialCovertCode_maxErrProb]
    exact hε
  · rw [trivialCovertCode_inducedWardenDist, klPMF_self]
    exact hδ

/-- Any `ε`-reliable `(M, K, n)` code with `ε < 1` satisfies
`(M : ℝ) ≤ (Fintype.card Y : ℝ) ^ n / (1 - ε)`. -/
theorem isReliable_card_le (C : BinaryCovertDMC Y Z) {code : CovertCode Y Z M K n}
    {ε : ℝ} (hε : ε < 1) (hrel : IsReliable C code ε) :
    (M : ℝ) ≤ (Fintype.card Y : ℝ) ^ n / (1 - ε) := by
  have h1mε : 0 < 1 - ε := sub_pos.mpr hε
  let s₀ : Fin K := ⟨0, code.K_pos⟩
  have herr : ∀ w : Fin M, 1 - ε ≤ ∑ y : Fin n → Y,
      if code.decoder y s₀ = w then (1 : ℝ) else 0 := fun w ↦ by
    have hw : code.errProb C s₀ w ≤ ε :=
      (code.errProb_le_maxErrProb C s₀ w).trans hrel
    rw [code.errProb_eq_one_sub C s₀ w] at hw
    have hsucc : 1 - ε ≤ ∑ y : Fin n → Y, if code.decoder y s₀ = w then
        (channelProdPMF C.mainChannel (code.encoder s₀ w) y).toReal else 0 := by linarith
    refine hsucc.trans (Finset.sum_le_sum fun y _ ↦ ?_)
    split_ifs
    · rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)
    · exact le_rfl
  have hsum : (M : ℝ) * (1 - ε) ≤ (Fintype.card Y : ℝ) ^ n := by
    calc (M : ℝ) * (1 - ε)
        = ∑ _w : Fin M, (1 - ε) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ ≤ ∑ w : Fin M, ∑ y : Fin n → Y, if code.decoder y s₀ = w then (1 : ℝ) else 0 :=
          Finset.sum_le_sum fun w _ ↦ herr w
      _ = ∑ y : Fin n → Y, ∑ w : Fin M, if code.decoder y s₀ = w then (1 : ℝ) else 0 :=
          Finset.sum_comm
      _ = ∑ _y : Fin n → Y, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          simp
      _ = (Fintype.card Y : ℝ) ^ n := by simp
  exact (le_div_iff₀ h1mε).mpr hsum

/-- When `ε < 1`, the set of message sizes achievable under variational distance is bounded
above. -/
theorem msgSizeSetV_bddAbove (C : BinaryCovertDMC Y Z) (n : ℕ) {ε : ℝ} (hε : ε < 1) (δ : ℝ) :
    BddAbove {M : ℕ | ∃ (K : ℕ) (code : CovertCode Y Z M K n), IsCovertCodeV C code ε δ} := by
  refine ⟨Nat.ceil ((Fintype.card Y : ℝ) ^ n / (1 - ε)), ?_⟩
  rintro M ⟨K, code, hrel, -⟩
  exact Nat.cast_le.mp ((isReliable_card_le C hε hrel).trans (Nat.le_ceil _))

/-- When `ε < 1`, the set of message sizes achievable under KL divergence is bounded above. -/
theorem msgSizeSetD_bddAbove (C : BinaryCovertDMC Y Z) (n : ℕ) {ε : ℝ} (hε : ε < 1) (δ : ℝ) :
    BddAbove {M : ℕ | ∃ (K : ℕ) (code : CovertCode Y Z M K n), IsCovertCodeD C code ε δ} := by
  refine ⟨Nat.ceil ((Fintype.card Y : ℝ) ^ n / (1 - ε)), ?_⟩
  rintro M ⟨K, code, hrel, -⟩
  exact Nat.cast_le.mp ((isReliable_card_le C hε hrel).trans (Nat.le_ceil _))

/-- When `0 < n`, `0 ≤ ε < 1`, and `0 ≤ δ`, `1 ≤ maxMsgSizeV C n ε δ`. -/
theorem one_le_maxMsgSizeV (C : BinaryCovertDMC Y Z) {n : ℕ} (hn : 0 < n)
    {ε δ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hδ : 0 ≤ δ) :
    1 ≤ maxMsgSizeV C n ε δ :=
  le_csSup (msgSizeSetV_bddAbove C n hε1 δ) (msgSizeSetV_nonempty C hn hε0 hδ)

/-- When `0 < n`, `0 ≤ ε < 1`, and `0 ≤ δ`, there exists an `(M, K, n, ε, δ)_V` code achieving
`M = maxMsgSizeV C n ε δ`. -/
theorem exists_covertCodeV_maxMsgSizeV (C : BinaryCovertDMC Y Z) {n : ℕ} (hn : 0 < n)
    {ε δ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hδ : 0 ≤ δ) :
    ∃ (K : ℕ) (code : CovertCode Y Z (maxMsgSizeV C n ε δ) K n), IsCovertCodeV C code ε δ :=
  Nat.sSup_mem ⟨1, msgSizeSetV_nonempty C hn hε0 hδ⟩ (msgSizeSetV_bddAbove C n hε1 δ)

/-- When `0 < n`, `0 ≤ ε < 1`, and `0 ≤ δ`, `(maxMsgSizeV C n ε δ : ℝ) ≤ |Y|^n / (1 - ε)`. -/
theorem maxMsgSizeV_le (C : BinaryCovertDMC Y Z) {n : ℕ} (hn : 0 < n)
    {ε δ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hδ : 0 ≤ δ) :
    (maxMsgSizeV C n ε δ : ℝ) ≤ (Fintype.card Y : ℝ) ^ n / (1 - ε) := by
  obtain ⟨K, code, hcode⟩ := exists_covertCodeV_maxMsgSizeV C hn hε0 hε1 hδ
  exact isReliable_card_le C hε1 hcode.1

/-- When `0 < n`, `0 ≤ ε < 1`, and `0 ≤ δ`, `1 ≤ maxMsgSizeD C n ε δ`. -/
theorem one_le_maxMsgSizeD (C : BinaryCovertDMC Y Z) {n : ℕ} (hn : 0 < n)
    {ε δ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hδ : 0 ≤ δ) :
    1 ≤ maxMsgSizeD C n ε δ :=
  le_csSup (msgSizeSetD_bddAbove C n hε1 δ) (msgSizeSetD_nonempty C hn hε0 hδ)

/-- When `0 < n`, `0 ≤ ε < 1`, and `0 ≤ δ`, there exists an `(M, K, n, ε, δ)_D` code achieving
`M = maxMsgSizeD C n ε δ`. -/
theorem exists_covertCodeD_maxMsgSizeD (C : BinaryCovertDMC Y Z) {n : ℕ} (hn : 0 < n)
    {ε δ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hδ : 0 ≤ δ) :
    ∃ (K : ℕ) (code : CovertCode Y Z (maxMsgSizeD C n ε δ) K n), IsCovertCodeD C code ε δ :=
  Nat.sSup_mem ⟨1, msgSizeSetD_nonempty C hn hε0 hδ⟩ (msgSizeSetD_bddAbove C n hε1 δ)

end ReliabilityAndCovertness

end CovertCodes

/-! ### Pulse-position modulation (PPM) -/

section PPM

/-- Length-`m`, weight-one PPM block output distribution `P_m`: chooses a uniform coordinate
`j : Fin m` to send `Q₁` and sends `Q₀` on all remaining coordinates. -/
noncomputable def ppmBlockPMF {Z : Type*} (Q₀ Q₁ : PMF Z) (m : ℕ) (hm : 0 < m) :
    PMF (Fin m → Z) :=
  (uniformFinPMF m hm).bind fun j ↦ prodPMF fun k ↦ if k = j then Q₁ else Q₀

/-- Definitional unfolding of `ppmBlockPMF`. -/
theorem ppmBlockPMF_def {Z : Type*} (Q₀ Q₁ : PMF Z) (m : ℕ) (hm : 0 < m) :
    ppmBlockPMF Q₀ Q₁ m hm =
      (uniformFinPMF m hm).bind fun j ↦ prodPMF fun k ↦ if k = j then Q₁ else Q₀ := rfl

/-- Pointwise `ℝ≥0∞` evaluation of `ppmBlockPMF`. -/
theorem ppmBlockPMF_apply {Z : Type*} (Q₀ Q₁ : PMF Z) (m : ℕ) (hm : 0 < m)
    (z : Fin m → Z) :
    ppmBlockPMF Q₀ Q₁ m hm z =
      ((m : ℕ) : ℝ≥0∞)⁻¹ * ∑ j : Fin m, Q₁ (z j) * ∏ k ∈ Finset.univ.erase j, Q₀ (z k) := by
  rw [ppmBlockPMF_def, PMF.bind_apply, tsum_fintype]
  simp_rw [uniformFinPMF_apply, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [prodPMF_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ite_eq_left rfl]
  congr 1
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [ite_eq_right (Finset.ne_of_mem_erase hk)]

/-- Pointwise real-valued formula for `ppmBlockPMF`:
`(ppmBlockPMF Q₀ Q₁ m hm z).toReal` equals `(1 / m) * ∑ j, Q₁(z j) * ∏ k ≠ j, Q₀(z k)`. -/
theorem toReal_ppmBlockPMF_apply {Z : Type*} (Q₀ Q₁ : PMF Z) (m : ℕ) (hm : 0 < m)
    (z : Fin m → Z) :
    (ppmBlockPMF Q₀ Q₁ m hm z).toReal =
      (1 / (m : ℝ)) * ∑ j : Fin m, (Q₁ (z j)).toReal *
        ∏ k ∈ Finset.univ.erase j, (Q₀ (z k)).toReal := by
  have hne : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      Q₁ (z j) * ∏ k ∈ Finset.univ.erase j, Q₀ (z k) ≠ ∞ := fun j _ ↦
    ENNReal.mul_ne_top (Q₁.apply_ne_top _)
      (ENNReal.prod_ne_top fun k _ ↦ Q₀.apply_ne_top _)
  rw [ppmBlockPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    one_div, ENNReal.toReal_sum hne]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_prod]

/-- `l`-fold i.i.d. product `P_m^{⊗ l}` of length-`m` PPM block distributions. -/
noncomputable def ppmBlockProdPMF {Z : Type*} (Q₀ Q₁ : PMF Z) (m l : ℕ) (hm : 0 < m) :
    PMF (Fin l → (Fin m → Z)) :=
  constProdPMF (ppmBlockPMF Q₀ Q₁ m hm) l

/-- Definitional unfolding of `ppmBlockProdPMF`. -/
theorem ppmBlockProdPMF_def {Z : Type*} (Q₀ Q₁ : PMF Z) (m l : ℕ) (hm : 0 < m) :
    ppmBlockProdPMF Q₀ Q₁ m l hm = constProdPMF (ppmBlockPMF Q₀ Q₁ m hm) l := rfl

/-- Pointwise evaluation of `ppmBlockProdPMF`. -/
@[simp, grind =]
theorem ppmBlockProdPMF_apply {Z : Type*} (Q₀ Q₁ : PMF Z) (m l : ℕ) (hm : 0 < m)
    (z : Fin l → Fin m → Z) :
    ppmBlockProdPMF Q₀ Q₁ m l hm z = ∏ i : Fin l, ppmBlockPMF Q₀ Q₁ m hm (z i) := rfl

/-- Canonical index bijection `(Fin l × Fin m) ⊕ Fin (n - m * l) ≃ Fin n` decomposing a length-`n`
codeword into `l` blocks of length `m` followed by `n - m * l` trailing symbols. -/
def ppmIndexEquiv (n m l : ℕ) (hml : m * l ≤ n) :
    (Fin l × Fin m) ⊕ Fin (n - m * l) ≃ Fin n :=
  ((Equiv.sumCongr (finProdFinEquiv.trans (finCongr (mul_comm l m))) (Equiv.refl _)).trans
    finSumFinEquiv).trans (finCongr (Nat.add_sub_cancel' hml))

/-- Canonical equivalence `(Fin l → Fin m → Z) × (Fin (n - m * l) → Z) ≃ (Fin n → Z)` packing
`l` blocks of length `m` and a trailing segment of length `n - m * l` into `Fin n → Z`. -/
def ppmCanonicalEquiv (n m l : ℕ) (hml : m * l ≤ n) (Z : Type*) :
    (Fin l → Fin m → Z) × (Fin (n - m * l) → Z) ≃ (Fin n → Z) where
  toFun p k := match (ppmIndexEquiv n m l hml).symm k with
    | Sum.inl (i, j) => p.1 i j
    | Sum.inr s => p.2 s
  invFun z :=
    (fun i j ↦ z (ppmIndexEquiv n m l hml (Sum.inl (i, j))),
      fun s ↦ z (ppmIndexEquiv n m l hml (Sum.inr s)))
  left_inv p := by
    ext i j
    · simp
    · simp
  right_inv z := by
    ext k
    dsimp only
    cases h : (ppmIndexEquiv n m l hml).symm k with
    | inl ij =>
      have hk : k = ppmIndexEquiv n m l hml (Sum.inl ij) :=
        (Equiv.symm_apply_eq _).mp h
      simp [hk]
    | inr s =>
      have hk : k = ppmIndexEquiv n m l hml (Sum.inr s) :=
        (Equiv.symm_apply_eq _).mp h
      simp [hk]

/-- Full-length PPM warden output distribution `P_{Z,PPM}^{n, l} = P_m^{⊗ l} ⊗ Q₀^{⊗ (n - m l)}`
on `Fin n → Z`. -/
noncomputable def ppmWardenDist {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) (n m l : ℕ) (hm : 0 < m) (hml : m * l ≤ n) :
    PMF (Fin n → Z) :=
  (tensorPMF (ppmBlockProdPMF C.Q₀ C.Q₁ m l hm) (constProdPMF C.Q₀ (n - m * l))).map
    (ppmCanonicalEquiv n m l hml Z)

/-- Definitional unfolding of `ppmWardenDist`. -/
theorem ppmWardenDist_def {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) (n m l : ℕ) (hm : 0 < m) (hml : m * l ≤ n) :
    ppmWardenDist C n m l hm hml =
      (tensorPMF (ppmBlockProdPMF C.Q₀ C.Q₁ m l hm) (constProdPMF C.Q₀ (n - m * l))).map
        (ppmCanonicalEquiv n m l hml Z) := rfl

/-- Deterministic binary PPM codeword with `true` at coordinate `pos i` in block `i` and `false`
elsewhere. -/
def ppmCodeword (n m l : ℕ) (hml : m * l ≤ n) (pos : Fin l → Fin m) : Fin n → Bool :=
  ppmCanonicalEquiv n m l hml Bool (fun i j ↦ decide (j = pos i), fun _ ↦ false)

/-- Full-length PPM input distribution on `Fin n → Bool`, choosing one `true` position uniformly
and independently in each of `l` blocks of length `m` and setting all remaining `n - m * l`
positions to `false`. -/
noncomputable def ppmInputPMF (n m l : ℕ) (hm : 0 < m) (_hl : 0 < l) (hml : m * l ≤ n) :
    PMF (Fin n → Bool) :=
  (constProdPMF (uniformFinPMF m hm) l).map (ppmCodeword n m l hml)

/-- Definitional unfolding of `ppmInputPMF`. -/
theorem ppmInputPMF_def (n m l : ℕ) (hm : 0 < m) (hl : 0 < l) (hml : m * l ≤ n) :
    ppmInputPMF n m l hm hl hml =
      (constProdPMF (uniformFinPMF m hm) l).map (ppmCodeword n m l hml) := rfl

private lemma channelProdPMF_ppmCodeword {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) (n m l : ℕ) (hml : m * l ≤ n) (pos : Fin l → Fin m)
    (z : Fin n → Z) :
    channelProdPMF C.wardenChannel (ppmCodeword n m l hml pos) z =
      (∏ i : Fin l, ∏ j : Fin m,
        (if j = pos i then C.Q₁ else C.Q₀)
          (((ppmCanonicalEquiv n m l hml Z).symm z).1 i j)) *
      constProdPMF C.Q₀ (n - m * l) ((ppmCanonicalEquiv n m l hml Z).symm z).2 := by
  rw [channelProdPMF_apply, ← (ppmIndexEquiv n m l hml).prod_comp, Fintype.prod_sum_type,
    Fintype.prod_prod_type, constProdPMF_apply]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    have hcode : ppmCodeword n m l hml pos (ppmIndexEquiv n m l hml (Sum.inl (i, j))) =
        decide (j = pos i) := by
      simp [ppmCodeword, ppmCanonicalEquiv]
    have hsymm : ((ppmCanonicalEquiv n m l hml Z).symm z).1 i j =
        z (ppmIndexEquiv n m l hml (Sum.inl (i, j))) := rfl
    rw [hcode, hsymm]
    split_ifs with hij
    · simp [hij, BinaryCovertDMC.Q₁_def]
    · simp [hij, BinaryCovertDMC.Q₀_def]
  · refine Finset.prod_congr rfl fun s _ ↦ ?_
    have hcode : ppmCodeword n m l hml pos (ppmIndexEquiv n m l hml (Sum.inr s)) = false := by
      simp [ppmCodeword, ppmCanonicalEquiv]
    rw [hcode, BinaryCovertDMC.Q₀_def]
    rfl

/-- Passing the PPM input distribution `ppmInputPMF` through the warden's memoryless channel
`channelProdPMF C.wardenChannel` induces `ppmWardenDist C n m l hm hml`. -/
theorem ppmInputPMF_bind_wardenChannel {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) (n m l : ℕ) (hm : 0 < m) (hl : 0 < l) (hml : m * l ≤ n) :
    (ppmInputPMF n m l hm hl hml).bind (channelProdPMF C.wardenChannel) =
      ppmWardenDist C n m l hm hml := by
  classical
  ext z
  rw [ppmInputPMF_def, PMF.bind_map, PMF.bind_apply, tsum_fintype]
  have hmap : ppmWardenDist C n m l hm hml z =
      ppmBlockProdPMF C.Q₀ C.Q₁ m l hm ((ppmCanonicalEquiv n m l hml Z).symm z).1 *
      constProdPMF C.Q₀ (n - m * l) ((ppmCanonicalEquiv n m l hml Z).symm z).2 := by
    rw [ppmWardenDist_def, PMF.map_apply, tsum_eq_single ((ppmCanonicalEquiv n m l hml Z).symm z)]
    · simp
    · intro p hp
      have hne : z ≠ ppmCanonicalEquiv n m l hml Z p :=
        fun h ↦ hp ((ppmCanonicalEquiv n m l hml Z).eq_symm_apply.mpr h.symm)
      simp [hne]
  rw [hmap]
  dsimp only [Function.comp_apply]
  simp_rw [channelProdPMF_ppmCodeword, constProdPMF_apply, ← mul_assoc, ← Finset.sum_mul]
  congr 1
  have hprod : ∑ pos : Fin l → Fin m,
      (∏ i : Fin l, uniformFinPMF m hm (pos i)) *
        (∏ i : Fin l, ∏ j : Fin m,
          (if j = pos i then C.Q₁ else C.Q₀)
            (((ppmCanonicalEquiv n m l hml Z).symm z).1 i j)) =
      ∑ pos : Fin l → Fin m,
        ∏ i : Fin l, uniformFinPMF m hm (pos i) *
          ∏ j : Fin m, (if j = pos i then C.Q₁ else C.Q₀)
            (((ppmCanonicalEquiv n m l hml Z).symm z).1 i j) :=
    Finset.sum_congr rfl fun pos _ ↦ Finset.prod_mul_distrib.symm
  rw [hprod, ← Fintype.prod_sum (fun i k ↦ uniformFinPMF m hm k *
    ∏ j : Fin m, (if j = k then C.Q₁ else C.Q₀)
      (((ppmCanonicalEquiv n m l hml Z).symm z).1 i j)), ppmBlockProdPMF_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [ppmBlockPMF_def, PMF.bind_apply, tsum_fintype]
  simp_rw [prodPMF_apply]

private lemma constProdPMF_canonicalEquiv {Z : Type*} (Q₀ : PMF Z) (n m l : ℕ) (hml : m * l ≤ n) :
    (tensorPMF (constProdPMF (constProdPMF Q₀ m) l) (constProdPMF Q₀ (n - m * l))).map
      (ppmCanonicalEquiv n m l hml Z) = constProdPMF Q₀ n := by
  classical
  ext z
  rw [PMF.map_apply, tsum_eq_single ((ppmCanonicalEquiv n m l hml Z).symm z)]
  · rw [ite_eq_left ((ppmCanonicalEquiv n m l hml Z).apply_symm_apply z).symm, tensorPMF_apply,
      constProdPMF_apply, constProdPMF_apply, constProdPMF_apply]
    simp_rw [constProdPMF_apply]
    symm
    rw [← (ppmIndexEquiv n m l hml).prod_comp, Fintype.prod_sum_type, Fintype.prod_prod_type]
    rfl
  · intro p hp
    have hne : z ≠ ppmCanonicalEquiv n m l hml Z p :=
      fun h ↦ hp ((ppmCanonicalEquiv n m l hml Z).eq_symm_apply.mpr h.symm)
    simp [hne]

/-- Tensor invariance of variational distance for the PPM warden output distribution:
appending `n - m * l` innocent symbols `Q₀` does not change the variational distance from
`Q₀^{⊗ n}`. -/
theorem tvPMF_ppmWardenDist_eq {Y Z : Type*} [Fintype Y] [Fintype Z]
    (C : BinaryCovertDMC Y Z) (n m l : ℕ) (hm : 0 < m) (hml : m * l ≤ n) :
    tvPMF (ppmWardenDist C n m l hm hml) (constProdPMF C.Q₀ n) =
      tvPMF (ppmBlockProdPMF C.Q₀ C.Q₁ m l hm) (constProdPMF (constProdPMF C.Q₀ m) l) := by
  rw [ppmWardenDist_def, ← constProdPMF_canonicalEquiv C.Q₀ n m l hml, tvPMF_map_equiv,
    tvPMF_tensor_right]

/-- First-component projection of `(ppmCanonicalEquiv n m l hml α).symm`. -/
@[simp, grind =]
theorem ppmCanonicalEquiv_symm_inl {α : Type*} (n m l : ℕ) (hml : m * l ≤ n)
    (y : Fin n → α) (i : Fin l) (j : Fin m) :
    ((ppmCanonicalEquiv n m l hml α).symm y).1 i j =
      y (ppmIndexEquiv n m l hml (Sum.inl (i, j))) := rfl

/-- Second-component projection of `(ppmCanonicalEquiv n m l hml α).symm`. -/
@[simp, grind =]
theorem ppmCanonicalEquiv_symm_inr {α : Type*} (n m l : ℕ) (hml : m * l ≤ n)
    (y : Fin n → α) (s : Fin (n - m * l)) :
    ((ppmCanonicalEquiv n m l hml α).symm y).2 s =
      y (ppmIndexEquiv n m l hml (Sum.inr s)) := rfl

/-- Definitional unfolding of `ppmCodeword`. -/
theorem ppmCodeword_def (n m l : ℕ) (hml : m * l ≤ n) (pos : Fin l → Fin m) :
    ppmCodeword n m l hml pos =
      ppmCanonicalEquiv n m l hml Bool (fun i j ↦ decide (j = pos i), fun _ ↦ false) := rfl

/-- Value of a PPM codeword on block `i`, coordinate `j`. -/
@[simp, grind =]
theorem ppmCodeword_inl (n m l : ℕ) (hml : m * l ≤ n) (pos : Fin l → Fin m)
    (i : Fin l) (j : Fin m) :
    ppmCodeword n m l hml pos (ppmIndexEquiv n m l hml (Sum.inl (i, j))) =
      decide (j = pos i) := by
  rw [ppmCodeword_def]
  simp [ppmCanonicalEquiv]

/-- Value of a PPM codeword on a trailing innocent coordinate `s`. -/
@[simp, grind =]
theorem ppmCodeword_inr (n m l : ℕ) (hml : m * l ≤ n) (pos : Fin l → Fin m)
    (s : Fin (n - m * l)) :
    ppmCodeword n m l hml pos (ppmIndexEquiv n m l hml (Sum.inr s)) = false := by
  rw [ppmCodeword_def]
  simp [ppmCanonicalEquiv]

end PPM

end Papers.arxiv_2609_24675

end
