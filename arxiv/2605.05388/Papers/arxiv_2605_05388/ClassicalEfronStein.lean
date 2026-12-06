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

public import Papers.arxiv_2605_05388.ExchangeableEfronStein
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2605_05388.RademacherEfronStein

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
# Classical Efron--Stein Inequality for Independent Identically Distributed Copies

Formalizes the classical Efron--Stein inequality from
`Efron-Stein.tex` (*The Efron-Stein inequality for identically
distributed pairs*, Jnaneshwar Baslingker and Bálint Virág, `arXiv:2605.05388`) as a specialization
of `Papers.arxiv_2605_05388.efronStein_exchangeable_lintegral`.

## Main declarations

* **Classical Efron--Stein inequality**:
  - `Papers.arxiv_2605_05388.efronStein_indep_lintegral`: unconditional `ℝ≥0∞` `lintegral` form
    for $2n$ mutually independent random variables $(X_i, Y_i)$ with $X_i \stackrel{d}{=} Y_i$ and
    any measurable $f$.
  - `Papers.arxiv_2605_05388.efronStein_indep`: `ℝ`-valued Bochner integral form assuming
    step-difference square integrability.
  - `Papers.arxiv_2605_05388.efronStein_indep_of_bdd`: specialization to bounded measurable $f$.
* **Non-vacuity witness**:
  - `Papers.arxiv_2605_05388.exists_efronStein_indep_witness`:
    joint witness on i.i.d. Rademacher variables $X_0, X_1, Y_0, Y_1$ and
    $f(x) = x_0 x_1 + x_0$.

## Source correspondence

* `Efron-Stein.tex`:
  - Theorem 1 (lines 40--45):
    `Papers.arxiv_2605_05388.efronStein_indep_lintegral`,
    `Papers.arxiv_2605_05388.efronStein_indep`,
    `Papers.arxiv_2605_05388.efronStein_indep_of_bdd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_05388

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

/-! ### 1. Classical Efron--Stein Inequality -/

section ClassicalEfronStein

/-- **Classical Efron--Stein inequality (`ℝ≥0∞` `lintegral` form)**: for $2n$ mutually independent
random variables `X 1, ..., X n, Y 1, ..., Y n` with `X i` identically distributed to `Y i` and any
measurable `f : (Fin n → α) → ℝ`,
`∫⁻ ω, ENNReal.ofReal ((hybridInterp f X Y (Fin.last n) ω - hybridInterp f X Y 0 ω) ^ 2) ∂P ≤
∑ i : Fin n, ∫⁻ ω, ENNReal.ofReal
  ((hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω) ^ 2) ∂P`. -/
theorem efronStein_indep_lintegral {n : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Fin n → Ω → α}
    (hind : iIndepFun (Sum.elim X Y) P) (hident : ∀ i, IdentDistrib (X i) (Y i) P P)
    {f : (Fin n → α) → ℝ} (hf : Measurable f) :
    ∫⁻ ω, ENNReal.ofReal
        ((hybridInterp f X Y (Fin.last n) ω - hybridInterp f X Y 0 ω) ^ 2) ∂P ≤
      ∑ i : Fin n, ∫⁻ ω, ENNReal.ofReal
        ((hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω) ^ 2) ∂P := by
  have hX : ∀ i, AEMeasurable (X i) P := fun i ↦ (hident i).aemeasurable_fst
  have hY : ∀ i, AEMeasurable (Y i) P := fun i ↦ (hident i).aemeasurable_snd
  have hexch : ∀ i, IsExchangeablePair (X i) (Y i) P := fun i ↦
    isExchangeablePair_of_indepFun_of_identDistrib (hind.indepFun Sum.inl_ne_inr) (hident i)
  exact efronStein_exchangeable_lintegral hX hY hexch
    (iIndepFun_pairs_of_sumElim₀ hX hY hind) hf

/-- **Classical Efron--Stein inequality (`ℝ`-valued Bochner integral form)**: assuming each step
increment `(hybridInterp f X Y i.succ - hybridInterp f X Y i.castSucc)^2` is integrable,
`∫ ω, (Z_n - Z_0)^2 ∂P ≤ ∑ i, ∫ ω, (Z_{i+1} - Z_i)^2 ∂P`. -/
theorem efronStein_indep {n : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Fin n → Ω → α}
    (hind : iIndepFun (Sum.elim X Y) P) (hident : ∀ i, IdentDistrib (X i) (Y i) P P)
    {f : (Fin n → α) → ℝ} (hf : Measurable f)
    (hint : ∀ i : Fin n, Integrable
      (fun ω ↦ (hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω) ^ 2) P) :
    ∫ ω, (hybridInterp f X Y (Fin.last n) ω - hybridInterp f X Y 0 ω) ^ 2 ∂P ≤
      ∑ i : Fin n,
        ∫ ω, (hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω) ^ 2 ∂P := by
  have hX : ∀ i, AEMeasurable (X i) P := fun i ↦ (hident i).aemeasurable_fst
  have hY : ∀ i, AEMeasurable (Y i) P := fun i ↦ (hident i).aemeasurable_snd
  have hexch : ∀ i, IsExchangeablePair (X i) (Y i) P := fun i ↦
    isExchangeablePair_of_indepFun_of_identDistrib (hind.indepFun Sum.inl_ne_inr) (hident i)
  exact efronStein_exchangeable hX hY hexch (iIndepFun_pairs_of_sumElim₀ hX hY hind) hf hint

/-- **Classical Efron--Stein inequality (bounded `f`)**: specialization of
`Papers.arxiv_2605_05388.efronStein_indep` when `f` is bounded. -/
theorem efronStein_indep_of_bdd {n : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Fin n → Ω → α}
    (hind : iIndepFun (Sum.elim X Y) P) (hident : ∀ i, IdentDistrib (X i) (Y i) P P)
    {f : (Fin n → α) → ℝ} (hf : Measurable f) (hbdd : ∃ C, ∀ x, |f x| ≤ C) :
    ∫ ω, (hybridInterp f X Y (Fin.last n) ω - hybridInterp f X Y 0 ω) ^ 2 ∂P ≤
      ∑ i : Fin n,
        ∫ ω, (hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω) ^ 2 ∂P := by
  have hX : ∀ i, AEMeasurable (X i) P := fun i ↦ (hident i).aemeasurable_fst
  have hY : ∀ i, AEMeasurable (Y i) P := fun i ↦ (hident i).aemeasurable_snd
  have hexch : ∀ i, IsExchangeablePair (X i) (Y i) P := fun i ↦
    isExchangeablePair_of_indepFun_of_identDistrib (hind.indepFun Sum.inl_ne_inr) (hident i)
  exact efronStein_exchangeable_of_bdd hX hY hexch
    (iIndepFun_pairs_of_sumElim₀ hX hY hind) hf hbdd

end ClassicalEfronStein

/-! ### 2. Non-Vacuity Witness -/

section Witnesses

private lemma rademacher_pi_coord_sq_ae {ι : Type*} [Fintype ι]
    (P : Measure (ι → ℝ)) (hP : P = Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure)
    (k : ι) : ∀ᵐ ω ∂P, (ω k) ^ 2 = 1 := by
  subst hP
  have hmap : (Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure).map
      (fun ω : ι → ℝ ↦ ω k) = TauCeti.Probability.rademacherMeasure :=
    (measurePreserving_eval (fun _ : ι ↦ TauCeti.Probability.rademacherMeasure) k).map_eq
  filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hmap]
    with ω hω
  rcases hω with h | h <;> simp [h]

private lemma rademacher_pi_coord_mean {ι : Type*} [Fintype ι]
    (P : Measure (ι → ℝ)) (hP : P = Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure)
    (k : ι) : ∫ ω, ω k ∂P = 0 := by
  subst hP
  have hmap : (Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure).map
      (fun ω : ι → ℝ ↦ ω k) = TauCeti.Probability.rademacherMeasure :=
    (measurePreserving_eval (fun _ : ι ↦ TauCeti.Probability.rademacherMeasure) k).map_eq
  rw [show (∫ ω : ι → ℝ, ω k ∂Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure) =
      ∫ x : ℝ, x ∂(Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure).map
        (fun ω : ι → ℝ ↦ ω k) from
      (integral_map (φ := fun ω : ι → ℝ ↦ ω k) (measurable_pi_apply k).aemeasurable
        measurable_id.aestronglyMeasurable).symm,
    hmap]
  exact TauCeti.Probability.integral_id_rademacherMeasure

private lemma rademacher_pi_coord_mul_mean {ι : Type*} [Fintype ι]
    (P : Measure (ι → ℝ)) (hP : P = Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure)
    {j k : ι} (hjk : j ≠ k) : ∫ ω, ω j * ω k ∂P = 0 := by
  have hpi : iIndepFun (fun (i : ι) (ω : ι → ℝ) ↦ ω i) P := by
    rw [hP]
    exact iIndepFun_pi (X := fun (_ : ι) (x : ℝ) ↦ x) fun _ ↦ measurable_id.aemeasurable
  rw [(hpi.indepFun hjk).integral_fun_mul_eq_mul_integral
    (measurable_pi_apply j).aestronglyMeasurable (measurable_pi_apply k).aestronglyMeasurable,
    rademacher_pi_coord_mean P hP j, zero_mul]

/-- Non-vacuity witness for `Papers.arxiv_2605_05388.efronStein_indep` on i.i.d. Rademacher
variables `X 0, X 1, Y 0, Y 1` and the non-additive polynomial `f x = x 0 * x 1 + x 0`, realizing
`4 ≤ 6` (`4 + 2`). -/
theorem exists_efronStein_indep_witness :
    ∃ (P : Measure (Fin 2 ⊕ Fin 2 → ℝ)) (X Y : Fin 2 → (Fin 2 ⊕ Fin 2 → ℝ) → ℝ)
      (f : (Fin 2 → ℝ) → ℝ),
      P = (Measure.pi fun _ : Fin 2 ⊕ Fin 2 ↦ TauCeti.Probability.rademacherMeasure) ∧
      IsProbabilityMeasure P ∧
      iIndepFun (Sum.elim X Y) P ∧
      (∀ i, IdentDistrib (X i) (Y i) P P) ∧
      (∫ ω, (hybridInterp f X Y (Fin.last 2) ω - hybridInterp f X Y 0 ω) ^ 2 ∂P = 4) ∧
      (∑ i : Fin 2,
        ∫ ω, (hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω) ^ 2 ∂P = 6) ∧
      (∫ ω, (hybridInterp f X Y (Fin.last 2) ω - hybridInterp f X Y 0 ω) ^ 2 ∂P ≤
        ∑ i : Fin 2,
          ∫ ω, (hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω) ^ 2 ∂P) := by
  let μ : Fin 2 ⊕ Fin 2 → Measure ℝ := fun _ ↦ TauCeti.Probability.rademacherMeasure
  let P : Measure (Fin 2 ⊕ Fin 2 → ℝ) := Measure.pi μ
  let X : Fin 2 → (Fin 2 ⊕ Fin 2 → ℝ) → ℝ := fun i ω ↦ ω (Sum.inl i)
  let Y : Fin 2 → (Fin 2 ⊕ Fin 2 → ℝ) → ℝ := fun i ω ↦ ω (Sum.inr i)
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 * x 1 + x 0
  have hX : ∀ i, Measurable (X i) := fun i ↦ measurable_pi_apply (Sum.inl i)
  have hY : ∀ i, Measurable (Y i) := fun i ↦ measurable_pi_apply (Sum.inr i)
  have hf : Measurable f :=
    ((measurable_pi_apply 0).mul (measurable_pi_apply 1)).add (measurable_pi_apply 0)
  have hpi : iIndepFun (fun (k : Fin 2 ⊕ Fin 2) (ω : Fin 2 ⊕ Fin 2 → ℝ) ↦ ω k) P :=
    iIndepFun_pi (X := fun (_ : Fin 2 ⊕ Fin 2) (x : ℝ) ↦ x) fun _ ↦ measurable_id.aemeasurable
  have hindSum : iIndepFun (Sum.elim X Y) P := by
    have heq : Sum.elim X Y = fun (k : Fin 2 ⊕ Fin 2) (ω : Fin 2 ⊕ Fin 2 → ℝ) ↦ ω k :=
      funext fun k ↦ by rcases k with i | i <;> rfl
    rw [heq]
    exact hpi
  have hident : ∀ i, IdentDistrib (X i) (Y i) P P := fun i ↦ by
    refine ⟨(hX i).aemeasurable, (hY i).aemeasurable, ?_⟩
    rw [show X i = (fun ω : Fin 2 ⊕ Fin 2 → ℝ ↦ ω (Sum.inl i)) from rfl,
      show Y i = (fun ω : Fin 2 ⊕ Fin 2 → ℝ ↦ ω (Sum.inr i)) from rfl,
      (measurePreserving_eval μ (Sum.inl i)).map_eq,
      (measurePreserving_eval μ (Sum.inr i)).map_eq]
  have hsq : ∀ k : Fin 2 ⊕ Fin 2, ∀ᵐ ω ∂P, (ω k) ^ 2 = 1 := rademacher_pi_coord_sq_ae P rfl
  have hmean : ∀ k : Fin 2 ⊕ Fin 2, ∫ ω, ω k ∂P = 0 := rademacher_pi_coord_mean P rfl
  have hmul : ∀ {j k : Fin 2 ⊕ Fin 2}, j ≠ k → ∫ ω, ω j * ω k ∂P = 0 :=
    fun hjk ↦ rademacher_pi_coord_mul_mean P rfl hjk
  have hLHS : ∫ ω, (hybridInterp f X Y (Fin.last 2) ω - hybridInterp f X Y 0 ω) ^ 2 ∂P = 4 := by
    have hae : (fun ω ↦ (hybridInterp f X Y (Fin.last 2) ω - hybridInterp f X Y 0 ω) ^ 2) =ᵐ[P]
        fun ω ↦ (2 + 2 * ω (Sum.inl 1)) + (2 + 2 * ω (Sum.inr 1)) -
          2 * (ω (Sum.inl 0) * (ω (Sum.inr 0) * ((ω (Sum.inl 1) + 1) * (ω (Sum.inr 1) + 1)))) := by
      filter_upwards [hsq (Sum.inl 0), hsq (Sum.inl 1), hsq (Sum.inr 0), hsq (Sum.inr 1)]
        with ω h0 h1 h2 h3
      simp only [hybridInterp_last, hybridInterp_zero, f, X, Y]
      calc _ = (ω (Sum.inl 0)) ^ 2 * (ω (Sum.inl 1) + 1) ^ 2 +
              (ω (Sum.inr 0)) ^ 2 * (ω (Sum.inr 1) + 1) ^ 2 -
              2 * (ω (Sum.inl 0) * (ω (Sum.inr 0) *
                ((ω (Sum.inl 1) + 1) * (ω (Sum.inr 1) + 1)))) := by ring
        _ = (1 * ((ω (Sum.inl 1)) ^ 2 + 2 * ω (Sum.inl 1) + 1)) +
              (1 * ((ω (Sum.inr 1)) ^ 2 + 2 * ω (Sum.inr 1) + 1)) -
              2 * (ω (Sum.inl 0) * (ω (Sum.inr 0) *
                ((ω (Sum.inl 1) + 1) * (ω (Sum.inr 1) + 1)))) := by rw [h0, h2]; ring
        _ = (2 + 2 * ω (Sum.inl 1)) + (2 + 2 * ω (Sum.inr 1)) -
              2 * (ω (Sum.inl 0) * (ω (Sum.inr 0) *
                ((ω (Sum.inl 1) + 1) * (ω (Sum.inr 1) + 1)))) := by rw [h1, h3]; ring
    have hcross : ∫ ω, ω (Sum.inl 0) * (ω (Sum.inr 0) *
        ((ω (Sum.inl 1) + 1) * (ω (Sum.inr 1) + 1))) ∂P = 0 := by
      let S : Finset (Fin 2 ⊕ Fin 2) := {Sum.inl 0}
      let T : Finset (Fin 2 ⊕ Fin 2) := {Sum.inl 1, Sum.inr 0, Sum.inr 1}
      have hindST := hpi.indepFun_finset S T (by decide) measurable_pi_apply
      let φ : (S → ℝ) → ℝ := fun u ↦ u ⟨Sum.inl 0, by simp [S]⟩
      let ψ : (T → ℝ) → ℝ := fun v ↦ v ⟨Sum.inr 0, by simp [T]⟩ *
        ((v ⟨Sum.inl 1, by simp [T]⟩ + 1) * (v ⟨Sum.inr 1, by simp [T]⟩ + 1))
      have hφ : Measurable φ := measurable_pi_apply _
      have hψ : Measurable ψ := (measurable_pi_apply _).mul
        (((measurable_pi_apply _).add_const 1).mul ((measurable_pi_apply _).add_const 1))
      have hind_comp := hindST.comp hφ hψ
      have heq : (fun ω : Fin 2 ⊕ Fin 2 → ℝ ↦ ω (Sum.inl 0) * (ω (Sum.inr 0) *
          ((ω (Sum.inl 1) + 1) * (ω (Sum.inr 1) + 1)))) =
          fun ω ↦ (φ ∘ fun a (i : S) ↦ a ↑i) ω * (ψ ∘ fun a (j : T) ↦ a ↑j) ω := rfl
      rw [heq, hind_comp.integral_fun_mul_eq_mul_integral
          (hφ.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)).aestronglyMeasurable
          (hψ.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)).aestronglyMeasurable]
      change (∫ ω, ω (Sum.inl 0) ∂P) * _ = 0
      rw [hmean (Sum.inl 0), zero_mul]
    have hA : Integrable (fun ω : Fin 2 ⊕ Fin 2 → ℝ ↦ 2 + 2 * ω (Sum.inl 1)) P :=
      (integrable_const 2).add ((integrable_rademacher_pi _).const_mul 2)
    have hB : Integrable (fun ω : Fin 2 ⊕ Fin 2 → ℝ ↦ 2 + 2 * ω (Sum.inr 1)) P :=
      (integrable_const 2).add ((integrable_rademacher_pi _).const_mul 2)
    have h12 : Integrable (fun ω ↦ (2 + 2 * ω (Sum.inl 1)) + (2 + 2 * ω (Sum.inr 1))) P :=
      hA.add hB
    rw [integral_congr_ae hae, integral_sub h12 ((integrable_rademacher_pi _).const_mul 2),
      integral_add hA hB,
      integral_add (integrable_const 2) ((integrable_rademacher_pi _).const_mul 2),
      integral_add (integrable_const 2) ((integrable_rademacher_pi _).const_mul 2),
      integral_const, integral_const_mul, integral_const_mul,
      integral_const_mul, hmean (Sum.inl 1), hmean (Sum.inr 1), hcross]
    simp [probReal_univ]
    norm_num
  have hstep0 : ∫ ω, (hybridInterp f X Y (0 : Fin 2).succ ω -
      hybridInterp f X Y (0 : Fin 2).castSucc ω) ^ 2 ∂P = 4 := by
    have hae : (fun ω ↦ (hybridInterp f X Y (0 : Fin 2).succ ω -
        hybridInterp f X Y (0 : Fin 2).castSucc ω) ^ 2) =ᵐ[P]
        fun ω ↦ ((4 + 4 * ω (Sum.inr 1)) - 4 * (ω (Sum.inl 0) * ω (Sum.inr 0))) -
          4 * ((ω (Sum.inl 0) * ω (Sum.inr 0)) * ω (Sum.inr 1)) := by
      filter_upwards [hsq (Sum.inl 0), hsq (Sum.inr 0), hsq (Sum.inr 1)] with ω h0 h2 h3
      simp only [hybridInterp_apply, hybridCoord_apply, f, X, Y]
      norm_num
      calc _ = ((ω (Sum.inl 0)) ^ 2 - 2 * (ω (Sum.inl 0) * ω (Sum.inr 0)) +
              (ω (Sum.inr 0)) ^ 2) * ((ω (Sum.inr 1)) ^ 2 + 2 * ω (Sum.inr 1) + 1) := by ring
        _ = ((4 + 4 * ω (Sum.inr 1)) - 4 * (ω (Sum.inl 0) * ω (Sum.inr 0))) -
              4 * ((ω (Sum.inl 0) * ω (Sum.inr 0)) * ω (Sum.inr 1)) := by
            rw [h0, h2, h3]; ring
    have htriple : ∫ ω, (ω (Sum.inl 0) * ω (Sum.inr 0)) * ω (Sum.inr 1) ∂P = 0 := by
      have hind := hpi.indepFun_mul_left measurable_pi_apply (Sum.inl 0) (Sum.inr 0) (Sum.inr 1)
        (by decide) (by decide)
      change ∫ ω : Fin 2 ⊕ Fin 2 → ℝ,
          ((fun ω : Fin 2 ⊕ Fin 2 → ℝ ↦ ω (Sum.inl 0)) *
            (fun ω : Fin 2 ⊕ Fin 2 → ℝ ↦ ω (Sum.inr 0))) ω *
          (fun ω : Fin 2 ⊕ Fin 2 → ℝ ↦ ω (Sum.inr 1)) ω ∂P = 0
      rw [hind.integral_fun_mul_eq_mul_integral
          (((measurable_pi_apply (Sum.inl 0)).mul
            (measurable_pi_apply (Sum.inr 0))).aestronglyMeasurable)
          (measurable_pi_apply _).aestronglyMeasurable,
        hmean (Sum.inr 1), mul_zero]
    have hA : Integrable (fun ω : Fin 2 ⊕ Fin 2 → ℝ ↦ 4 + 4 * ω (Sum.inr 1)) P :=
      (integrable_const 4).add ((integrable_rademacher_pi _).const_mul 4)
    have hB : Integrable (fun ω : Fin 2 ⊕ Fin 2 → ℝ ↦ 4 * (ω (Sum.inl 0) * ω (Sum.inr 0))) P :=
      (integrable_rademacher_pi _).const_mul 4
    have h12 : Integrable
        (fun ω ↦ (4 + 4 * ω (Sum.inr 1)) - 4 * (ω (Sum.inl 0) * ω (Sum.inr 0))) P :=
      hA.sub hB
    rw [integral_congr_ae hae, integral_sub h12 ((integrable_rademacher_pi _).const_mul 4),
      integral_sub hA hB,
      integral_add (integrable_const 4) ((integrable_rademacher_pi _).const_mul 4),
      integral_const, probReal_univ, integral_const_mul, integral_const_mul, integral_const_mul,
      hmean (Sum.inr 1), hmul Sum.inl_ne_inr, htriple]
    norm_num
  have hstep1 : ∫ ω, (hybridInterp f X Y (1 : Fin 2).succ ω -
      hybridInterp f X Y (1 : Fin 2).castSucc ω) ^ 2 ∂P = 2 := by
    have hae : (fun ω ↦ (hybridInterp f X Y (1 : Fin 2).succ ω -
        hybridInterp f X Y (1 : Fin 2).castSucc ω) ^ 2) =ᵐ[P]
        fun ω ↦ 2 - 2 * (ω (Sum.inl 1) * ω (Sum.inr 1)) := by
      filter_upwards [hsq (Sum.inl 0), hsq (Sum.inl 1), hsq (Sum.inr 1)] with ω h0 h1 h3
      simp only [hybridInterp_apply, hybridCoord_apply, f, X, Y]
      norm_num
      calc _ = (ω (Sum.inl 0)) ^ 2 *
              ((ω (Sum.inl 1)) ^ 2 - 2 * (ω (Sum.inl 1) * ω (Sum.inr 1)) +
                (ω (Sum.inr 1)) ^ 2) := by ring
        _ = 2 - 2 * (ω (Sum.inl 1) * ω (Sum.inr 1)) := by rw [h0, h1, h3]; ring
    rw [integral_congr_ae hae, integral_sub (integrable_const 2)
        ((integrable_rademacher_pi _).const_mul 2),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
      hmul Sum.inl_ne_inr]
    norm_num
  have hRHS : ∑ i : Fin 2,
      ∫ ω, (hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω) ^ 2 ∂P = 6 := by
    rw [Fin.sum_univ_two, hstep0, hstep1]
    norm_num
  have hES := efronStein_indep hindSum hident hf (fun _ ↦ integrable_rademacher_pi _)
  exact ⟨P, X, Y, f, rfl, inferInstance, hindSum, hident, hLHS, hRHS, hES⟩

end Witnesses

end Papers.arxiv_2605_05388
