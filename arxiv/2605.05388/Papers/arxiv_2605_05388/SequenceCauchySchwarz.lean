module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jnaneshwar Baslingker, Bálint Virág, "The
   Efron-Stein inequality for identically distributed pairs", arXiv:2605.05388,
   https://arxiv.org/abs/2605.05388. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_05388.HybridSequence
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.Independence.Integration

/-! Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jnaneshwar Baslingker, Bálint Virág, "The
   Efron-Stein inequality for identically distributed pairs", arXiv:2605.05388,
   https://arxiv.org/abs/2605.05388. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Cauchy--Schwarz Inequality for Hybrid and Arbitrary Sequences

Formalizes the sequence Cauchy--Schwarz bound (Equation (2)) for arbitrary and hybrid
interpolation sequences together with Rademacher non-vacuity witnesses, from
Jnaneshwar Baslingker and Bálint Virág, *The Efron-Stein inequality for identically distributed
pairs* (`arXiv:2605.05388`, `Efron-Stein.tex`, lines 113--116).

## Main declarations

* `Papers.arxiv_2605_05388.lintegral_sub_sq_le_mul_sum_sq`:
  unconditional `ℝ≥0∞` `lintegral` Cauchy--Schwarz bound
  $\int^- (Z_n - Z_0)^2 \le n \sum_{i=1}^n \int^- (Z_i - Z_{i-1})^2$.
* `Papers.arxiv_2605_05388.lintegral_hybridInterp_last_sub_zero_sq_le`:
  specialization to the hybrid interpolation sequence `hybridInterp f X Y`.
* `Papers.arxiv_2605_05388.integral_norm_sub_sq_le_mul_sum_sq`,
  `Papers.arxiv_2605_05388.integral_sub_sq_le_mul_sum_sq`,
  `Papers.arxiv_2605_05388.integral_hybridInterp_last_sub_zero_sq_le`:
  Bochner integral forms assuming step-difference square integrability.
* `Papers.arxiv_2605_05388.exists_rademacher_exchangeablePair_hybridInterp_witness`,
  `Papers.arxiv_2605_05388.exists_rademacher_sumElim_pairs_witness`:
  joint non-vacuity witnesses on Rademacher product spaces.

## Source correspondence

* `Efron-Stein.tex` (Equation (2), lines 113--116):
  `Papers.arxiv_2605_05388.lintegral_sub_sq_le_mul_sum_sq`,
  `Papers.arxiv_2605_05388.lintegral_hybridInterp_last_sub_zero_sq_le`,
  `Papers.arxiv_2605_05388.integral_norm_sub_sq_le_mul_sum_sq`,
  `Papers.arxiv_2605_05388.integral_sub_sq_le_mul_sum_sq`,
  `Papers.arxiv_2605_05388.integral_hybridInterp_last_sub_zero_sq_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_05388

open MeasureTheory ProbabilityTheory
open scoped ENNReal

section CauchySchwarz

private lemma sum_fin_succ_sub_castSucc {E : Type*} [AddCommGroup E] :
    ∀ {n : ℕ} (z : Fin (n + 1) → E),
      ∑ i : Fin n, (z i.succ - z i.castSucc) = z (Fin.last n) - z 0
  | 0, z => by simp
  | n + 1, z => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_fin_succ_sub_castSucc (fun i : Fin (n + 1) ↦ z i.castSucc)
    simp only [Fin.castSucc_succ, Fin.castSucc_zero, Fin.succ_last] at ih ⊢
    rw [ih]
    abel

private lemma norm_sub_sq_le_card_mul_sum_sq {E : Type*} [NormedAddCommGroup E]
    {n : ℕ} (z : Fin (n + 1) → E) :
    ‖z (Fin.last n) - z 0‖ ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, ‖z i.succ - z i.castSucc‖ ^ 2 := by
  have htel : z (Fin.last n) - z 0 = ∑ i : Fin n, (z i.succ - z i.castSucc) :=
    (sum_fin_succ_sub_castSucc z).symm
  have htri : ‖z (Fin.last n) - z 0‖ ≤ ∑ i : Fin n, ‖z i.succ - z i.castSucc‖ := by
    rw [htel]
    exact norm_sum_le Finset.univ fun i : Fin n ↦ z i.succ - z i.castSucc
  have hsq : ‖z (Fin.last n) - z 0‖ ^ 2 ≤ (∑ i : Fin n, ‖z i.succ - z i.castSucc‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
    (f := fun i ↦ ‖z i.succ - z i.castSucc‖)
  rw [Finset.card_univ, Fintype.card_fin] at hcs
  exact hsq.trans hcs

/-- **Unconditional Cauchy--Schwarz inequality for finite sequences (`ℝ≥0∞` `lintegral` form)**:
for any sequence `Z : Fin (n + 1) → Ω → ℝ` of almost-everywhere measurable random variables on any
measure space `(Ω, P)`, without any integrability assumptions,
`∫⁻ ω, ENNReal.ofReal ((Z (Fin.last n) ω - Z 0 ω) ^ 2) ∂P` is at most
`(n : ℝ≥0∞) * ∑ i : Fin n, ∫⁻ ω, ENNReal.ofReal ((Z i.succ ω - Z i.castSucc ω) ^ 2) ∂P`. -/
theorem lintegral_sub_sq_le_mul_sum_sq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (Z : Fin (n + 1) → Ω → ℝ) (hZ : ∀ i, AEMeasurable (Z i) P) :
    ∫⁻ ω, ENNReal.ofReal ((Z (Fin.last n) ω - Z 0 ω) ^ 2) ∂P ≤
      (n : ℝ≥0∞) * ∑ i : Fin n, ∫⁻ ω, ENNReal.ofReal ((Z i.succ ω - Z i.castSucc ω) ^ 2) ∂P := by
  have hpt : ∀ ω, ENNReal.ofReal ((Z (Fin.last n) ω - Z 0 ω) ^ 2) ≤
      (n : ℝ≥0∞) * ∑ i : Fin n, ENNReal.ofReal ((Z i.succ ω - Z i.castSucc ω) ^ 2) := by
    intro ω
    have hreal := norm_sub_sq_le_card_mul_sum_sq (fun i ↦ Z i ω)
    simp only [Real.norm_eq_abs, sq_abs] at hreal
    calc ENNReal.ofReal ((Z (Fin.last n) ω - Z 0 ω) ^ 2)
        ≤ ENNReal.ofReal ((n : ℝ) * ∑ i : Fin n, (Z i.succ ω - Z i.castSucc ω) ^ 2) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal (n : ℝ) *
            ENNReal.ofReal (∑ i : Fin n, (Z i.succ ω - Z i.castSucc ω) ^ 2) :=
          ENNReal.ofReal_mul (Nat.cast_nonneg n)
      _ = (n : ℝ≥0∞) * ∑ i : Fin n, ENNReal.ofReal ((Z i.succ ω - Z i.castSucc ω) ^ 2) := by
          rw [ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sq_nonneg _]
  have hae : ∀ i : Fin n,
      AEMeasurable (fun ω ↦ ENNReal.ofReal ((Z i.succ ω - Z i.castSucc ω) ^ 2)) P := fun i ↦
    ENNReal.measurable_ofReal.comp_aemeasurable (((hZ i.succ).sub (hZ i.castSucc)).pow_const 2)
  calc ∫⁻ ω, ENNReal.ofReal ((Z (Fin.last n) ω - Z 0 ω) ^ 2) ∂P
      ≤ ∫⁻ ω, (n : ℝ≥0∞) *
          ∑ i : Fin n, ENNReal.ofReal ((Z i.succ ω - Z i.castSucc ω) ^ 2) ∂P :=
        lintegral_mono hpt
    _ = (n : ℝ≥0∞) *
          ∫⁻ ω, ∑ i : Fin n, ENNReal.ofReal ((Z i.succ ω - Z i.castSucc ω) ^ 2) ∂P :=
        lintegral_const_mul' (n : ℝ≥0∞) _ (ENNReal.natCast_ne_top n)
    _ = (n : ℝ≥0∞) *
          ∑ i : Fin n, ∫⁻ ω, ENNReal.ofReal ((Z i.succ ω - Z i.castSucc ω) ^ 2) ∂P := by
        rw [lintegral_finsetSum' Finset.univ fun i _ ↦ hae i]

/-- **Cauchy--Schwarz inequality for the hybrid interpolation sequence (`ℝ≥0∞` `lintegral` form)**,
specializing `lintegral_sub_sq_le_mul_sum_sq` to `hybridInterp f X Y`. -/
theorem lintegral_hybridInterp_last_sub_zero_sq_le {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {α : Fin n → Type*} [∀ j, MeasurableSpace (α j)] {P : Measure Ω}
    {f : (∀ j, α j) → ℝ} (hf : Measurable f)
    {X Y : ∀ i, Ω → α i} (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P) :
    ∫⁻ ω, ENNReal.ofReal
        ((hybridInterp f X Y (Fin.last n) ω - hybridInterp f X Y 0 ω) ^ 2) ∂P ≤
      (n : ℝ≥0∞) * ∑ i : Fin n, ∫⁻ ω, ENNReal.ofReal
        ((hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω) ^ 2) ∂P :=
  lintegral_sub_sq_le_mul_sum_sq (hybridInterp f X Y)
    (fun i ↦ aemeasurable_hybridInterp hf hX hY i)

/-- **Cauchy--Schwarz inequality for finite sequences in a normed group (`ℝ`-valued Bochner
integral form)**: if each `Z i` is a.e. strongly measurable and each step difference squared norm
`‖Z i.succ - Z i.castSucc‖ ^ 2` is integrable, then `‖Z (Fin.last n) - Z 0‖ ^ 2` is integrable
and its expectation is at most `n * ∑ i, ∫ ω, ‖Z i.succ ω - Z i.castSucc ω‖ ^ 2 ∂P`. -/
theorem integral_norm_sub_sq_le_mul_sum_sq {n : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} (Z : Fin (n + 1) → Ω → E)
    (hZ : ∀ i, AEStronglyMeasurable (Z i) P)
    (hint : ∀ i : Fin n, Integrable (fun ω ↦ ‖Z i.succ ω - Z i.castSucc ω‖ ^ 2) P) :
    ∫ ω, ‖Z (Fin.last n) ω - Z 0 ω‖ ^ 2 ∂P ≤
      (n : ℝ) * ∑ i : Fin n, ∫ ω, ‖Z i.succ ω - Z i.castSucc ω‖ ^ 2 ∂P := by
  have hint_sum : Integrable (fun ω ↦ (n : ℝ) * ∑ i : Fin n, ‖Z i.succ ω - Z i.castSucc ω‖ ^ 2)
      P :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hint i).const_mul (n : ℝ)
  have hint_last : Integrable (fun ω ↦ ‖Z (Fin.last n) ω - Z 0 ω‖ ^ 2) P := by
    refine hint_sum.mono' (((hZ (Fin.last n)).sub (hZ 0)).norm.pow 2) (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact norm_sub_sq_le_card_mul_sum_sq (fun i ↦ Z i ω)
  calc ∫ ω, ‖Z (Fin.last n) ω - Z 0 ω‖ ^ 2 ∂P
      ≤ ∫ ω, (n : ℝ) * ∑ i : Fin n, ‖Z i.succ ω - Z i.castSucc ω‖ ^ 2 ∂P :=
        integral_mono hint_last hint_sum fun ω ↦ norm_sub_sq_le_card_mul_sum_sq (fun i ↦ Z i ω)
    _ = (n : ℝ) * ∫ ω, ∑ i : Fin n, ‖Z i.succ ω - Z i.castSucc ω‖ ^ 2 ∂P :=
        integral_const_mul (n : ℝ) _
    _ = (n : ℝ) * ∑ i : Fin n, ∫ ω, ‖Z i.succ ω - Z i.castSucc ω‖ ^ 2 ∂P := by
        rw [integral_finsetSum Finset.univ fun i _ ↦ hint i]

/-- **Cauchy--Schwarz inequality for finite real-valued sequences (Bochner integral form)**:
if each `Z i` is a.e. measurable and each step difference `(Z i.succ - Z i.castSucc) ^ 2` is
integrable, then `(Z (Fin.last n) - Z 0) ^ 2` is integrable and
`∫ ω, (Z (Fin.last n) ω - Z 0 ω) ^ 2 ∂P ≤ n * ∑ i, ∫ ω, (Z i.succ ω - Z i.castSucc ω) ^ 2 ∂P`. -/
theorem integral_sub_sq_le_mul_sum_sq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (Z : Fin (n + 1) → Ω → ℝ) (hZ : ∀ i, AEMeasurable (Z i) P)
    (hint : ∀ i : Fin n, Integrable (fun ω ↦ (Z i.succ ω - Z i.castSucc ω) ^ 2) P) :
    ∫ ω, (Z (Fin.last n) ω - Z 0 ω) ^ 2 ∂P ≤
      (n : ℝ) * ∑ i : Fin n, ∫ ω, (Z i.succ ω - Z i.castSucc ω) ^ 2 ∂P := by
  have hnorm := integral_norm_sub_sq_le_mul_sum_sq Z (fun i ↦ (hZ i).aestronglyMeasurable)
    (fun i ↦ by simpa only [Real.norm_eq_abs, sq_abs] using hint i)
  simpa only [Real.norm_eq_abs, sq_abs] using hnorm

/-- **Cauchy--Schwarz inequality for the hybrid interpolation sequence (Bochner integral form)**,
specializing `integral_sub_sq_le_mul_sum_sq` to `hybridInterp f X Y`. -/
theorem integral_hybridInterp_last_sub_zero_sq_le {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {α : Fin n → Type*} [∀ j, MeasurableSpace (α j)] {P : Measure Ω}
    {f : (∀ j, α j) → ℝ} (hf : Measurable f)
    {X Y : ∀ i, Ω → α i} (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hint : ∀ i : Fin n,
      Integrable (fun ω ↦ (hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω) ^ 2) P) :
    ∫ ω, (hybridInterp f X Y (Fin.last n) ω - hybridInterp f X Y 0 ω) ^ 2 ∂P ≤
      (n : ℝ) * ∑ i : Fin n,
        ∫ ω, (hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω) ^ 2 ∂P :=
  integral_sub_sq_le_mul_sum_sq (hybridInterp f X Y)
    (fun i ↦ aemeasurable_hybridInterp hf hX hY i) hint

end CauchySchwarz

section Witnesses

private lemma rademacher_pair_exchangeable :
    IsExchangeablePair (fun x : ℝ ↦ x) (fun x : ℝ ↦ -x) TauCeti.Probability.rademacherMeasure := by
  rw [isExchangeablePair_iff]
  let g : ℝ → ℝ × ℝ := fun x ↦ (x, -x)
  let h : ℝ → ℝ × ℝ := fun x ↦ (-x, x)
  have hg : Measurable g := measurable_id.prodMk measurable_neg
  have hh : Measurable h := measurable_neg.prodMk measurable_id
  refine ⟨hg.aemeasurable, hh.aemeasurable, ?_⟩
  have hcomp : h = g ∘ (fun x : ℝ ↦ -x) := by
    ext x <;> simp [g, h]
  change Measure.map g TauCeti.Probability.rademacherMeasure =
    Measure.map h TauCeti.Probability.rademacherMeasure
  rw [hcomp, ← Measure.map_map hg measurable_neg, TauCeti.Probability.rademacherMeasure_map_neg]

/-- Joint non-vacuity witness on `Fin 2 → ℝ` equipped with the product Rademacher measure:
the coordinate projections `X i ω = ω i` and negated coordinates `Y i ω = -ω i` form
mutually independent, non-independent-within-pair exchangeable pairs, and for `f x = x 0 + x 1`
the hybrid interpolation sequence satisfies the Cauchy--Schwarz inequality with nondegenerate
values `8 ≤ 2 * (4 + 4)`. -/
theorem exists_rademacher_exchangeablePair_hybridInterp_witness :
    ∃ (P : Measure (Fin 2 → ℝ)) (X Y : Fin 2 → (Fin 2 → ℝ) → ℝ) (f : (Fin 2 → ℝ) → ℝ),
      P = (Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) ∧
      IsProbabilityMeasure P ∧
      (∀ i, Measurable (X i)) ∧
      (∀ i, Measurable (Y i)) ∧
      Measurable f ∧
      (∀ i, IsExchangeablePair (X i) (Y i) P) ∧
      iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P ∧
      (∀ i, ¬ IndepFun (X i) (Y i) P) ∧
      (∫ ω, (hybridInterp f X Y (Fin.last 2) ω - hybridInterp f X Y 0 ω) ^ 2 ∂P = 8) ∧
      ((2 : ℝ) * ∑ i : Fin 2,
        ∫ ω, (hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω) ^ 2 ∂P = 16) ∧
      (∫ ω, (hybridInterp f X Y (Fin.last 2) ω - hybridInterp f X Y 0 ω) ^ 2 ∂P ≤
        (2 : ℝ) * ∑ i : Fin 2,
          ∫ ω, (hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω) ^ 2 ∂P) := by
  let μ : Fin 2 → Measure ℝ := fun _ ↦ TauCeti.Probability.rademacherMeasure
  let P : Measure (Fin 2 → ℝ) := Measure.pi μ
  let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
  let Y : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ -ω i
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 + x 1
  have hX : ∀ i, Measurable (X i) := fun i ↦ measurable_pi_apply i
  have hY : ∀ i, Measurable (Y i) := fun i ↦ (measurable_pi_apply i).neg
  have hf : Measurable f := (measurable_pi_apply 0).add (measurable_pi_apply 1)
  have hexch : ∀ i, IsExchangeablePair (X i) (Y i) P := by
    intro i
    have hmp := measurePreserving_eval μ i
    rw [isExchangeablePair_iff]
    refine ⟨((hX i).prodMk (hY i)).aemeasurable, ((hY i).prodMk (hX i)).aemeasurable, ?_⟩
    let g : ℝ → ℝ × ℝ := fun x ↦ (x, -x)
    let h : ℝ → ℝ × ℝ := fun x ↦ (-x, x)
    have hg : Measurable g := measurable_id.prodMk measurable_neg
    have hh : Measurable h := measurable_neg.prodMk measurable_id
    change Measure.map (g ∘ fun ω ↦ ω i) P = Measure.map (h ∘ fun ω ↦ ω i) P
    rw [← Measure.map_map hg (measurable_pi_apply i),
      ← Measure.map_map hh (measurable_pi_apply i), hmp.map_eq]
    exact rademacher_pair_exchangeable.map_eq
  have hindPairs : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P :=
    iIndepFun_pi (X := fun (_ : Fin 2) (x : ℝ) ↦ (x, -x))
      (fun _ ↦ (measurable_id.prodMk measurable_neg).aemeasurable)
  have hnotInd : ∀ i, ¬ IndepFun (X i) (Y i) P := by
    intro i hi
    have hEq := hi.measure_inter_preimage_eq_mul {(1 : ℝ)} {(1 : ℝ)}
      (measurableSet_singleton 1) (measurableSet_singleton 1)
    have hL : P (X i ⁻¹' {(1 : ℝ)} ∩ Y i ⁻¹' {(1 : ℝ)}) = 0 := by
      have hempty : X i ⁻¹' {(1 : ℝ)} ∩ Y i ⁻¹' {(1 : ℝ)} = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, X, Y,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        linarith
      rw [hempty, measure_empty]
    have hmp := measurePreserving_eval μ i
    have hPX : P (X i ⁻¹' {(1 : ℝ)}) = 1 / 2 := by
      rw [← Measure.map_apply (hX i) (measurableSet_singleton 1), hmp.map_eq,
        TauCeti.Probability.rademacherMeasure_singleton]
      simp
    have hPY : P (Y i ⁻¹' {(1 : ℝ)}) = 1 / 2 := by
      have hmapY : P.map (Y i) = TauCeti.Probability.rademacherMeasure := by
        rw [show Y i = (fun x : ℝ ↦ -x) ∘ X i from rfl,
          ← Measure.map_map measurable_neg (hX i), hmp.map_eq,
          TauCeti.Probability.rademacherMeasure_map_neg]
      rw [← Measure.map_apply (hY i) (measurableSet_singleton 1), hmapY,
        TauCeti.Probability.rademacherMeasure_singleton]
      simp
    rw [hL, hPX, hPY] at hEq
    norm_num at hEq
  have hsq_coord : ∀ i : Fin 2, ∫ ω, (ω i) ^ 2 ∂P = 1 := by
    intro i
    have hmap : P.map (fun ω : Fin 2 → ℝ ↦ ω i) = TauCeti.Probability.rademacherMeasure :=
      (measurePreserving_eval μ i).map_eq
    have hint_id :
        (∫ ω, (ω i) ^ 2 ∂P) = ∫ x : ℝ, x ^ 2 ∂TauCeti.Probability.rademacherMeasure := by
      rw [← hmap, integral_map (measurable_pi_apply i).aemeasurable
        (continuous_pow 2 : Continuous fun x : ℝ ↦ x ^ 2).measurable.aestronglyMeasurable]
    rw [hint_id]
    simp
  have hint_coord : ∀ i : Fin 2, Integrable (X i) P := fun i ↦
    (measurePreserving_eval μ i).integrable_comp_of_integrable
      (TauCeti.Probability.integrable_rademacherMeasure id)
  have hprod_coord : ∫ ω, ω 0 * ω 1 ∂P = 0 := by
    have hind01 : IndepFun (X 0) (X 1) P :=
      (iIndepFun_pi (X := fun (_ : Fin 2) (x : ℝ) ↦ x)
        (fun _ ↦ measurable_id.aemeasurable)).indepFun (by decide)
    have hmean0 : ∫ ω, X 0 ω ∂P = 0 := by
      have hmap0 : P.map (X 0) = TauCeti.Probability.rademacherMeasure :=
        (measurePreserving_eval μ 0).map_eq
      rw [show (∫ ω, X 0 ω ∂P) = ∫ x, x ∂P.map (X 0) from
        (integral_map (hX 0).aemeasurable measurable_id.aestronglyMeasurable).symm, hmap0]
      exact TauCeti.Probability.integral_id_rademacherMeasure
    rw [show (fun ω ↦ ω 0 * ω 1) = (fun ω ↦ X 0 ω * X 1 ω) from rfl,
      hind01.integral_fun_mul_eq_mul_integral (hX 0).aestronglyMeasurable
        (hX 1).aestronglyMeasurable,
      hmean0, zero_mul]
  have hint_sq : ∀ i : Fin 2, Integrable (fun ω ↦ (ω i) ^ 2) P := fun i ↦
    (measurePreserving_eval μ i).integrable_comp_of_integrable
      (TauCeti.Probability.integrable_pow_rademacherMeasure 2)
  have hint_mul : Integrable (fun ω ↦ ω 0 * ω 1) P := by
    have hind01 : IndepFun (X 0) (X 1) P :=
      (iIndepFun_pi (X := fun (_ : Fin 2) (x : ℝ) ↦ x)
        (fun _ ↦ measurable_id.aemeasurable)).indepFun (by decide)
    exact hind01.integrable_mul (hint_coord 0) (hint_coord 1)
  have hLHS : ∫ ω, (hybridInterp f X Y (Fin.last 2) ω - hybridInterp f X Y 0 ω) ^ 2 ∂P = 8 := by
    have hfn : (fun ω ↦ (hybridInterp f X Y (Fin.last 2) ω - hybridInterp f X Y 0 ω) ^ 2) =
        fun ω ↦ (4 * (ω 0) ^ 2 + 8 * (ω 0 * ω 1)) + 4 * (ω 1) ^ 2 := by
      ext ω
      simp only [hybridInterp_last, hybridInterp_zero, f, X, Y]
      ring
    have hint12 : Integrable (fun ω ↦ 4 * (ω 0) ^ 2 + 8 * (ω 0 * ω 1)) P :=
      ((hint_sq 0).const_mul 4).add (hint_mul.const_mul 8)
    rw [hfn, integral_add hint12 ((hint_sq 1).const_mul 4),
      integral_add ((hint_sq 0).const_mul 4) (hint_mul.const_mul 8),
      integral_const_mul, integral_const_mul, integral_const_mul,
      hsq_coord 0, hsq_coord 1, hprod_coord]
    norm_num
  have hstep0_fn : (fun ω ↦ (hybridInterp f X Y (0 : Fin 2).succ ω -
      hybridInterp f X Y (0 : Fin 2).castSucc ω) ^ 2) = fun ω ↦ 4 * (ω 0) ^ 2 := by
    ext ω
    simp [hybridInterp_apply, hybridCoord_apply, f, X, Y]
    ring
  have hstep1_fn : (fun ω ↦ (hybridInterp f X Y (1 : Fin 2).succ ω -
      hybridInterp f X Y (1 : Fin 2).castSucc ω) ^ 2) = fun ω ↦ 4 * (ω 1) ^ 2 := by
    ext ω
    simp [hybridInterp_apply, hybridCoord_apply, f, X, Y]
    ring
  have hstep0 : ∫ ω, (hybridInterp f X Y (0 : Fin 2).succ ω -
      hybridInterp f X Y (0 : Fin 2).castSucc ω) ^ 2 ∂P = 4 := by
    rw [hstep0_fn, integral_const_mul, hsq_coord 0]
    norm_num
  have hstep1 : ∫ ω, (hybridInterp f X Y (1 : Fin 2).succ ω -
      hybridInterp f X Y (1 : Fin 2).castSucc ω) ^ 2 ∂P = 4 := by
    rw [hstep1_fn, integral_const_mul, hsq_coord 1]
    norm_num
  have hRHS : (2 : ℝ) * ∑ i : Fin 2,
      ∫ ω, (hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω) ^ 2 ∂P = 16 := by
    rw [Fin.sum_univ_two, hstep0, hstep1]
    norm_num
  have hint_steps : ∀ i : Fin 2, Integrable
      (fun ω ↦ (hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω) ^ 2) P := by
    intro i
    fin_cases i
    · change Integrable (fun ω ↦ (hybridInterp f X Y (0 : Fin 2).succ ω -
        hybridInterp f X Y (0 : Fin 2).castSucc ω) ^ 2) P
      rw [hstep0_fn]
      exact (hint_sq 0).const_mul 4
    · change Integrable (fun ω ↦ (hybridInterp f X Y (1 : Fin 2).succ ω -
        hybridInterp f X Y (1 : Fin 2).castSucc ω) ^ 2) P
      rw [hstep1_fn]
      exact (hint_sq 1).const_mul 4
  have hCS := integral_hybridInterp_last_sub_zero_sq_le hf
    (fun i ↦ (hX i).aemeasurable) (fun i ↦ (hY i).aemeasurable) hint_steps
  exact ⟨P, X, Y, f, rfl, inferInstance, hX, hY, hf, hexch, hindPairs, hnotInd,
    hLHS, hRHS, hCS⟩

/-- Non-vacuity witness on `(Fin 2 ⊕ Fin 2) → ℝ` with product Rademacher law exercising
`iIndepFun_pairs_of_sumElim`, `iIndepFun.map_pair_eq_pi`,
`isExchangeablePair_of_indepFun_of_identDistrib`, and `lintegral_hybridInterp_last_sub_zero_sq_le`
jointly. -/
theorem exists_rademacher_sumElim_pairs_witness :
    ∃ (P : Measure (Fin 2 ⊕ Fin 2 → ℝ)) (X Y : Fin 2 → (Fin 2 ⊕ Fin 2 → ℝ) → ℝ)
      (f : (Fin 2 → ℝ) → ℝ),
      P = (Measure.pi fun _ : Fin 2 ⊕ Fin 2 ↦ TauCeti.Probability.rademacherMeasure) ∧
      iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P ∧
      P.map (fun ω i ↦ (X i ω, Y i ω)) =
        Measure.pi (fun i ↦ P.map (fun ω ↦ (X i ω, Y i ω))) ∧
      (∀ i, IsExchangeablePair (X i) (Y i) P) ∧
      ∫⁻ ω, ENNReal.ofReal
          ((hybridInterp f X Y (Fin.last 2) ω - hybridInterp f X Y 0 ω) ^ 2) ∂P ≤
        (2 : ℝ≥0∞) * ∑ i : Fin 2, ∫⁻ ω, ENNReal.ofReal
          ((hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω) ^ 2) ∂P := by
  let μ : Fin 2 ⊕ Fin 2 → Measure ℝ := fun _ ↦ TauCeti.Probability.rademacherMeasure
  let P : Measure (Fin 2 ⊕ Fin 2 → ℝ) := Measure.pi μ
  let X : Fin 2 → (Fin 2 ⊕ Fin 2 → ℝ) → ℝ := fun i ω ↦ ω (Sum.inl i)
  let Y : Fin 2 → (Fin 2 ⊕ Fin 2 → ℝ) → ℝ := fun i ω ↦ ω (Sum.inr i)
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 + x 1
  have hX : ∀ i, Measurable (X i) := fun i ↦ measurable_pi_apply (Sum.inl i)
  have hY : ∀ i, Measurable (Y i) := fun i ↦ measurable_pi_apply (Sum.inr i)
  have hf : Measurable f := (measurable_pi_apply 0).add (measurable_pi_apply 1)
  have hindSum : iIndepFun (Sum.elim X Y) P := by
    have hpi : iIndepFun (fun (k : Fin 2 ⊕ Fin 2) (ω : Fin 2 ⊕ Fin 2 → ℝ) ↦ ω k) P :=
      iIndepFun_pi (X := fun (_ : Fin 2 ⊕ Fin 2) (x : ℝ) ↦ x) fun _ ↦ measurable_id.aemeasurable
    have heq : Sum.elim X Y = fun (k : Fin 2 ⊕ Fin 2) (ω : Fin 2 ⊕ Fin 2 → ℝ) ↦ ω k :=
      funext fun k ↦ by rcases k with i | i <;> rfl
    rw [heq]
    exact hpi
  have hindPairs : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P :=
    iIndepFun_pairs_of_sumElim hX hY hindSum
  have hmap : P.map (fun ω i ↦ (X i ω, Y i ω)) =
      Measure.pi (fun i ↦ P.map (fun ω ↦ (X i ω, Y i ω))) :=
    iIndepFun.map_pair_eq_pi (fun i ↦ (hX i).aemeasurable)
      (fun i ↦ (hY i).aemeasurable) hindPairs
  have hexch : ∀ i, IsExchangeablePair (X i) (Y i) P := fun i ↦ by
    refine isExchangeablePair_of_indepFun_of_identDistrib
      (hindSum.indepFun Sum.inl_ne_inr) ?_
    refine ⟨(hX i).aemeasurable, (hY i).aemeasurable, ?_⟩
    rw [show X i = (fun ω : Fin 2 ⊕ Fin 2 → ℝ ↦ ω (Sum.inl i)) from rfl,
      show Y i = (fun ω : Fin 2 ⊕ Fin 2 → ℝ ↦ ω (Sum.inr i)) from rfl,
      (measurePreserving_eval μ (Sum.inl i)).map_eq,
      (measurePreserving_eval μ (Sum.inr i)).map_eq]
  exact ⟨P, X, Y, f, rfl, hindPairs, hmap, hexch,
    lintegral_hybridInterp_last_sub_zero_sq_le hf
      (fun i ↦ (hX i).aemeasurable) (fun i ↦ (hY i).aemeasurable)⟩

end Witnesses

end Papers.arxiv_2605_05388
