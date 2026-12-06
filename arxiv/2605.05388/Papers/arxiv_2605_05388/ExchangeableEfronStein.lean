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

import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2605_05388.RademacherEfronStein
import TauCeti.MeasureTheory.Integral.Pi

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
# Efron--Stein Inequality for Independent Exchangeable Pairs

Formalizes the sign-flip coupling, truncation contraction, and the Efron--Stein inequality for
independent exchangeable pairs from
`Efron-Stein.tex` (*The Efron-Stein inequality for identically
distributed pairs*, Jnaneshwar Baslingker and Bálint Virág, `arXiv:2605.05388`).

## Main declarations

* **Sign-flip coupling and clamping contraction**:
  - `Papers.arxiv_2605_05388.swapIfNeg`,
    `Papers.arxiv_2605_05388.swapIfNeg_def`,
    `Papers.arxiv_2605_05388.swapIfNeg_one`,
    `Papers.arxiv_2605_05388.swapIfNeg_neg_one`,
    `Papers.arxiv_2605_05388.swapIfNeg_neg`,
    `Papers.arxiv_2605_05388.measurable_swapIfNeg`:
    sign-conditioned pair swap coupling on `α × α`.
  - `Papers.arxiv_2605_05388.abs_clamp_sub_clamp_le`:
    contraction property $|(-b \vee (b \wedge x)) - (-b \vee (b \wedge y))| \le |x - y|$ for
    truncation.
* **Efron--Stein inequality for independent exchangeable pairs**:
  - `Papers.arxiv_2605_05388.efronStein_exchangeable_lintegral`: unconditional `ℝ≥0∞` `lintegral`
    form for independent exchangeable pairs $(X_i, Y_i)$ on arbitrary dependent measurable spaces
    $\alpha_i$ and any measurable $f$.
  - `Papers.arxiv_2605_05388.efronStein_exchangeable`: `ℝ`-valued Bochner integral form assuming
    step-difference square integrability.
  - `Papers.arxiv_2605_05388.efronStein_exchangeable_of_bdd`: specialization to bounded measurable
    $f$.
* **Non-vacuity witness**:
  - `Papers.arxiv_2605_05388.exists_efronStein_exchangeable_witness`:
    joint witness on correlated Rademacher pairs $Y_i = -X_i$ and $f(x) = x_0 x_1 + x_0$.

## Source correspondence

* `Efron-Stein.tex`:
  - Truncation contraction lemma (line 87):
    `Papers.arxiv_2605_05388.abs_clamp_sub_clamp_le`.
  - Theorem 2 (lines 48--53, 80--88):
    `Papers.arxiv_2605_05388.efronStein_exchangeable_lintegral`,
    `Papers.arxiv_2605_05388.efronStein_exchangeable`,
    `Papers.arxiv_2605_05388.efronStein_exchangeable_of_bdd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_05388

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

/-! ### 1. Sign-Flip Coupling and Truncation Contraction -/

section CouplingAndTruncation

/-- Sign-conditioned coordinate swap on `α × α`: keeps `p` when `ε = 1` and returns `p.swap`
otherwise. -/
@[expose, nolint defsWithUnderscore]
noncomputable def swapIfNeg {α : Type*} (ε : ℝ) (p : α × α) : α × α :=
  if ε = 1 then p else p.swap

/-- Definitional expansion of `Papers.arxiv_2605_05388.swapIfNeg`. -/
theorem swapIfNeg_def {α : Type*} (ε : ℝ) (p : α × α) :
    swapIfNeg ε p = if ε = 1 then p else p.swap :=
  rfl

/-- Evaluating `Papers.arxiv_2605_05388.swapIfNeg` at `1` returns the pair unchanged. -/
@[simp, grind =]
theorem swapIfNeg_one {α : Type*} (p : α × α) : swapIfNeg 1 p = p := by
  simp [swapIfNeg_def]

/-- Evaluating `Papers.arxiv_2605_05388.swapIfNeg` at `-1` swaps the pair. -/
@[simp, grind =]
theorem swapIfNeg_neg_one {α : Type*} (p : α × α) : swapIfNeg (-1) p = p.swap := by
  rw [swapIfNeg_def, ite_eq_right_iff]
  intro h
  norm_num at h

/-- For `ε ∈ {1, -1}`, negating the sign swaps the output of
`Papers.arxiv_2605_05388.swapIfNeg`. -/
theorem swapIfNeg_neg {α : Type*} {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (p : α × α) :
    swapIfNeg (-ε) p = (swapIfNeg ε p).swap := by
  rcases hε with rfl | rfl <;> simp

/-- Joint measurability of `Papers.arxiv_2605_05388.swapIfNeg` in `(ε, p)`. -/
theorem measurable_swapIfNeg {α : Type*} [MeasurableSpace α] :
    Measurable (fun q : ℝ × α × α ↦ swapIfNeg q.1 q.2) := by
  simp_rw [swapIfNeg_def]
  exact Measurable.ite ((measurableSet_singleton (1 : ℝ)).preimage measurable_fst)
    measurable_snd (measurable_swap.comp measurable_snd)

private lemma measurable_comp_swapIfNeg {γ α : Type*} [MeasurableSpace γ] [MeasurableSpace α]
    {ε : γ → ℝ} {p : γ → α × α} (hε : Measurable ε) (hp : Measurable p) :
    Measurable (fun x ↦ swapIfNeg (ε x) (p x)) :=
  measurable_swapIfNeg.comp (hε.prodMk hp)

private lemma measurePreserving_pi_swapIfNeg {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i × α i))
    [∀ i, IsProbabilityMeasure (μ i)] (hswap : ∀ i, (μ i).map Prod.swap = μ i)
    {ε : Fin n → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    MeasurePreserving (fun p i ↦ swapIfNeg (ε i) (p i)) (Measure.pi μ) (Measure.pi μ) := by
  refine measurePreserving_pi μ μ fun i ↦ ?_
  have hm : Measurable (swapIfNeg (ε i) : α i × α i → α i × α i) :=
    measurable_comp_swapIfNeg measurable_const measurable_id
  refine ⟨hm, ?_⟩
  rcases hε i with hi | hi
  · have hfun : (swapIfNeg (ε i) : α i × α i → α i × α i) = id := funext fun p ↦ by
      rw [hi, swapIfNeg_one, id_eq]
    rw [hfun, Measure.map_id]
  · have hfun : (swapIfNeg (ε i) : α i × α i → α i × α i) = Prod.swap := funext fun p ↦ by
      rw [hi, swapIfNeg_neg_one]
    rw [hfun, hswap i]

/-- Clamping onto `[-b, b]` via `x ↦ max (-b) (min b x)` is a `1`-Lipschitz contraction on `ℝ`. -/
theorem abs_clamp_sub_clamp_le (b x y : ℝ) :
    |max (-b) (min b x) - max (-b) (min b y)| ≤ |x - y| := by
  have hmax : ∀ a u v : ℝ, |max a u - max a v| ≤ |u - v| := by
    intro a u v
    rcases le_total u a with hu | hu <;> rcases le_total v a with hv | hv
    · rw [max_eq_left hu, max_eq_left hv, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [max_eq_left hu, max_eq_right hv, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hv),
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hu.trans hv))]
      linarith
    · rw [max_eq_right hu, max_eq_left hv, abs_of_nonneg (sub_nonneg.mpr hu),
        abs_of_nonneg (sub_nonneg.mpr (hv.trans hu))]
      linarith
    · rw [max_eq_right hu, max_eq_right hv]
  have hmin : ∀ a u v : ℝ, |min a u - min a v| ≤ |u - v| := by
    intro a u v
    rcases le_total a u with hu | hu <;> rcases le_total a v with hv | hv
    · rw [min_eq_left hu, min_eq_left hv, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [min_eq_left hu, min_eq_right hv, abs_of_nonneg (sub_nonneg.mpr hv),
        abs_of_nonneg (sub_nonneg.mpr (hv.trans hu))]
      linarith
    · rw [min_eq_right hu, min_eq_left hv, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu),
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hu.trans hv))]
      linarith
    · rw [min_eq_right hu, min_eq_right hv]
  exact (hmax (-b) (min b x) (min b y)).trans (hmin b x y)

end CouplingAndTruncation

/-! ### 2. Efron--Stein Inequality for Independent Exchangeable Pairs -/

section ExchangeableEfronStein

private lemma rademacherPi_ae_pm_one (n : ℕ) :
    ∀ᵐ ε ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure),
      ∀ i : Fin n, ε i = 1 ∨ ε i = -1 := by
  rw [ae_all_iff]
  intro i
  have hmap : (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure).map
      (fun ε : Fin n → ℝ ↦ ε i) = TauCeti.Probability.rademacherMeasure :=
    (measurePreserving_eval (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) i).map_eq
  exact TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hmap

private lemma measurable_swapIfNeg_diff_sq {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] {f : (∀ i, α i) → ℝ} (hf : Measurable f) :
    Measurable (fun q : (∀ i : Fin n, α i × α i) × (Fin n → ℝ) ↦
      ENNReal.ofReal ((f (fun i ↦ (swapIfNeg (q.2 i) (q.1 i)).1) -
        f (fun i ↦ (swapIfNeg (-q.2 i) (q.1 i)).1)) ^ 2)) := by
  have hm1 : Measurable (fun q : (∀ i : Fin n, α i × α i) × (Fin n → ℝ) ↦
      fun i ↦ (swapIfNeg (q.2 i) (q.1 i)).1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_fst.comp
      (measurable_comp_swapIfNeg ((measurable_pi_apply i).comp measurable_snd)
        ((measurable_pi_apply i).comp measurable_fst))
  have hm2 : Measurable (fun q : (∀ i : Fin n, α i × α i) × (Fin n → ℝ) ↦
      fun i ↦ (swapIfNeg (-q.2 i) (q.1 i)).1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_fst.comp
      (measurable_comp_swapIfNeg (((measurable_pi_apply i).comp measurable_snd).neg)
        ((measurable_pi_apply i).comp measurable_fst))
  exact ENNReal.measurable_ofReal.comp (((hf.comp hm1).sub (hf.comp hm2)).pow_const 2)

private lemma measurable_swapIfNeg_step_sq {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] {f : (∀ i, α i) → ℝ} (hf : Measurable f) (i : Fin n) :
    Measurable (fun q : (∀ j : Fin n, α j × α j) × (Fin n → ℝ) ↦
      ENNReal.ofReal ((f (fun j ↦ (swapIfNeg (q.2 j) (q.1 j)).1) -
        f (fun j ↦ (swapIfNeg (Function.update q.2 i (-q.2 i) j) (q.1 j)).1)) ^ 2)) := by
  have hm1 : Measurable (fun q : (∀ j : Fin n, α j × α j) × (Fin n → ℝ) ↦
      fun j ↦ (swapIfNeg (q.2 j) (q.1 j)).1) :=
    measurable_pi_iff.mpr fun j ↦ measurable_fst.comp
      (measurable_comp_swapIfNeg ((measurable_pi_apply j).comp measurable_snd)
        ((measurable_pi_apply j).comp measurable_fst))
  have hm2 : Measurable (fun q : (∀ j : Fin n, α j × α j) × (Fin n → ℝ) ↦
      fun j ↦ (swapIfNeg (Function.update q.2 i (-q.2 i) j) (q.1 j)).1) := by
    refine measurable_pi_iff.mpr fun j ↦ measurable_fst.comp (measurable_comp_swapIfNeg ?_
      ((measurable_pi_apply j).comp measurable_fst))
    by_cases hj : j = i
    · simp only [hj, Function.update_self]
      exact measurable_neg.comp ((measurable_pi_apply i).comp measurable_snd)
    · simp only [Function.update_of_ne hj]
      exact (measurable_pi_apply j).comp measurable_snd
  exact ENNReal.measurable_ofReal.comp (((hf.comp hm1).sub (hf.comp hm2)).pow_const 2)

private lemma measurable_pair_coord_diff_sq {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] {f : (∀ i, α i) → ℝ} (hf : Measurable f) (i : Fin n) :
    Measurable (fun q : ∀ j : Fin n, α j × α j ↦
      ENNReal.ofReal ((f (fun j ↦ (q j).1) -
        f (Function.update (fun j ↦ (q j).1) i (q i).2)) ^ 2)) := by
  refine ENNReal.measurable_ofReal.comp (((hf.comp ?_).sub (hf.comp ?_)).pow_const 2)
  · exact measurable_pi_iff.mpr fun j ↦ measurable_fst.comp (measurable_pi_apply j)
  · refine measurable_pi_iff.mpr fun j ↦ ?_
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      change Measurable (fun q : ∀ j : Fin n, α j × α j ↦ Prod.snd (q j))
      exact measurable_snd.comp (measurable_pi_apply j)
    · simp only [Function.update_of_ne hj]
      exact measurable_fst.comp (measurable_pi_apply j)

private lemma lintegral_swapIfNeg_lhs {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i × α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (hswap : ∀ i, (μ i).map Prod.swap = μ i) {f : (∀ i, α i) → ℝ} (hf : Measurable f) :
    ∫⁻ p, ENNReal.ofReal ((f (fun i ↦ (p i).1) - f (fun i ↦ (p i).2)) ^ 2) ∂Measure.pi μ =
      ∫⁻ p, ∫⁻ ε, ENNReal.ofReal ((f (fun i ↦ (swapIfNeg (ε i) (p i)).1) -
        f (fun i ↦ (swapIfNeg (-ε i) (p i)).1)) ^ 2)
        ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) ∂Measure.pi μ := by
  let ν : Measure (Fin n → ℝ) :=
    Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure
  have hm_lhs : Measurable (fun p : ∀ i : Fin n, α i × α i ↦
      ENNReal.ofReal ((f (fun i ↦ (p i).1) - f (fun i ↦ (p i).2)) ^ 2)) := by
    refine ENNReal.measurable_ofReal.comp (((hf.comp ?_).sub (hf.comp ?_)).pow_const 2)
    · exact measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)
    · exact measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i)
  have hconst :
      ∫⁻ p, ENNReal.ofReal ((f (fun i ↦ (p i).1) - f (fun i ↦ (p i).2)) ^ 2) ∂Measure.pi μ =
        ∫⁻ ε, ∫⁻ p, ENNReal.ofReal ((f (fun i ↦ (p i).1) - f (fun i ↦ (p i).2)) ^ 2)
          ∂Measure.pi μ ∂ν := by
    simp [lintegral_const, measure_univ]
  have hcongr :
      ∫⁻ ε, ∫⁻ p, ENNReal.ofReal ((f (fun i ↦ (p i).1) - f (fun i ↦ (p i).2)) ^ 2)
          ∂Measure.pi μ ∂ν =
        ∫⁻ ε, ∫⁻ p, ENNReal.ofReal ((f (fun i ↦ (swapIfNeg (ε i) (p i)).1) -
          f (fun i ↦ (swapIfNeg (-ε i) (p i)).1)) ^ 2) ∂Measure.pi μ ∂ν := by
    refine lintegral_congr_ae ((rademacherPi_ae_pm_one n).mono fun ε hε ↦ ?_)
    have hmp := measurePreserving_pi_swapIfNeg μ hswap hε
    rw [← hmp.lintegral_comp hm_lhs]
    refine lintegral_congr fun p ↦ ?_
    have hswap1 : (fun i ↦ (swapIfNeg (-ε i) (p i)).1) = fun i ↦ (swapIfNeg (ε i) (p i)).2 := by
      ext i
      rw [swapIfNeg_neg (hε i), Prod.fst_swap]
    rw [hswap1]
  exact hconst.trans (hcongr.trans
    (lintegral_lintegral_swap (measurable_swapIfNeg_diff_sq hf).aemeasurable).symm)

private lemma lintegral_swapIfNeg_step {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i × α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (hswap : ∀ i, (μ i).map Prod.swap = μ i) {f : (∀ i, α i) → ℝ} (hf : Measurable f)
    (i : Fin n) :
    ∫⁻ p, ∫⁻ ε, ENNReal.ofReal
        ((f (fun j ↦ (swapIfNeg (ε j) (p j)).1) -
          f (fun j ↦ (swapIfNeg (Function.update ε i (-ε i) j) (p j)).1)) ^ 2)
        ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) ∂Measure.pi μ =
      ∫⁻ q, ENNReal.ofReal ((f (fun j ↦ (q j).1) -
        f (Function.update (fun j ↦ (q j).1) i (q i).2)) ^ 2) ∂Measure.pi μ := by
  let ν : Measure (Fin n → ℝ) :=
    Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure
  rw [lintegral_lintegral_swap (measurable_swapIfNeg_step_sq hf i).aemeasurable]
  have hinner : ∀ᵐ ε ∂ν,
      ∫⁻ p, ENNReal.ofReal ((f (fun j ↦ (swapIfNeg (ε j) (p j)).1) -
          f (fun j ↦ (swapIfNeg (Function.update ε i (-ε i) j) (p j)).1)) ^ 2) ∂Measure.pi μ =
        ∫⁻ q, ENNReal.ofReal ((f (fun j ↦ (q j).1) -
          f (Function.update (fun j ↦ (q j).1) i (q i).2)) ^ 2) ∂Measure.pi μ := by
    refine (rademacherPi_ae_pm_one n).mono fun ε hε ↦ ?_
    have hmp := measurePreserving_pi_swapIfNeg μ hswap hε
    rw [← hmp.lintegral_comp (measurable_pair_coord_diff_sq hf i)]
    refine lintegral_congr fun p ↦ ?_
    have hupd : (fun j ↦ (swapIfNeg (Function.update ε i (-ε i) j) (p j)).1) =
        Function.update (fun j ↦ (swapIfNeg (ε j) (p j)).1) i (swapIfNeg (ε i) (p i)).2 := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp [swapIfNeg_neg (hε j)]
      · simp [Function.update_of_ne hj]
    rw [hupd]
  rw [lintegral_congr_ae hinner, lintegral_const, measure_univ, mul_one]

/-- **Efron--Stein inequality for independent exchangeable pairs (`ℝ≥0∞` `lintegral` form)**:
for independent exchangeable pairs `(X i, Y i)` on arbitrary dependent measurable spaces `α i` and
any measurable function `f : (∀ i, α i) → ℝ`,
`∫⁻ ω, ENNReal.ofReal ((hybridInterp f X Y (Fin.last n) ω - hybridInterp f X Y 0 ω) ^ 2) ∂P ≤
∑ i : Fin n, ∫⁻ ω, ENNReal.ofReal
  ((hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω) ^ 2) ∂P`. -/
theorem efronStein_exchangeable_lintegral {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ∀ i, Ω → α i} (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hexch : ∀ i, IsExchangeablePair (X i) (Y i) P)
    (hind : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) :
    ∫⁻ ω, ENNReal.ofReal
        ((hybridInterp f X Y (Fin.last n) ω - hybridInterp f X Y 0 ω) ^ 2) ∂P ≤
      ∑ i : Fin n, ∫⁻ ω, ENNReal.ofReal
        ((hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω) ^ 2) ∂P := by
  let μ : ∀ i : Fin n, Measure (α i × α i) := fun i ↦ P.map (fun ω ↦ (X i ω, Y i ω))
  have hswap_eq : ∀ i : Fin n, (μ i).map Prod.swap = μ i := by
    intro i
    dsimp [μ]
    rw [AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable
      ((hX i).prodMk (hY i))]
    exact (hexch i).map_eq.symm
  let ν : Measure (Fin n → ℝ) :=
    Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure
  have hpairs_law : P.map (fun ω i ↦ (X i ω, Y i ω)) = Measure.pi μ :=
    iIndepFun.map_pair_eq_pi hX hY hind
  have hpairs_ae : AEMeasurable (fun ω i ↦ (X i ω, Y i ω)) P :=
    aemeasurable_pi_iff.mpr fun i ↦ (hX i).prodMk (hY i)
  have hm_lhs : Measurable (fun p : ∀ i : Fin n, α i × α i ↦
      ENNReal.ofReal ((f (fun i ↦ (p i).1) - f (fun i ↦ (p i).2)) ^ 2)) := by
    refine ENNReal.measurable_ofReal.comp (((hf.comp ?_).sub (hf.comp ?_)).pow_const 2)
    · exact measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)
    · exact measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i)
  have hlhs_map :
      ∫⁻ ω, ENNReal.ofReal
          ((hybridInterp f X Y (Fin.last n) ω - hybridInterp f X Y 0 ω) ^ 2) ∂P =
        ∫⁻ p, ENNReal.ofReal
          ((f (fun i ↦ (p i).1) - f (fun i ↦ (p i).2)) ^ 2) ∂Measure.pi μ := by
    rw [← hpairs_law, lintegral_map' hm_lhs.aemeasurable hpairs_ae]
    refine lintegral_congr fun ω ↦ ?_
    simp
  have hrad_step :
      ∫⁻ p, ∫⁻ ε, ENNReal.ofReal ((f (fun i ↦ (swapIfNeg (ε i) (p i)).1) -
          f (fun i ↦ (swapIfNeg (-ε i) (p i)).1)) ^ 2) ∂ν ∂Measure.pi μ ≤
        ∑ i : Fin n, ∫⁻ p, ∫⁻ ε, ENNReal.ofReal
          ((f (fun j ↦ (swapIfNeg (ε j) (p j)).1) -
            f (fun j ↦ (swapIfNeg (Function.update ε i (-ε i) j) (p j)).1)) ^ 2)
          ∂ν ∂Measure.pi μ := by
    calc ∫⁻ p, ∫⁻ ε, ENNReal.ofReal ((f (fun i ↦ (swapIfNeg (ε i) (p i)).1) -
            f (fun i ↦ (swapIfNeg (-ε i) (p i)).1)) ^ 2) ∂ν ∂Measure.pi μ
        ≤ ∫⁻ p, ∑ i : Fin n, ∫⁻ ε, ENNReal.ofReal
            ((f (fun j ↦ (swapIfNeg (ε j) (p j)).1) -
              f (fun j ↦ (swapIfNeg (Function.update ε i (-ε i) j) (p j)).1)) ^ 2)
            ∂ν ∂Measure.pi μ :=
          lintegral_mono fun p ↦ lintegral_rademacher_pi_sub_neg_sq_le
            (fun ε ↦ f (fun i ↦ (swapIfNeg (ε i) (p i)).1))
      _ = ∑ i : Fin n, ∫⁻ p, ∫⁻ ε, ENNReal.ofReal
            ((f (fun j ↦ (swapIfNeg (ε j) (p j)).1) -
              f (fun j ↦ (swapIfNeg (Function.update ε i (-ε i) j) (p j)).1)) ^ 2)
            ∂ν ∂Measure.pi μ :=
          lintegral_finsetSum' Finset.univ fun i _ ↦
            (Measurable.lintegral_prod_right' (ν := ν)
              (measurable_swapIfNeg_step_sq hf i)).aemeasurable
  have hrhs_term : ∀ i : Fin n,
      ∫⁻ q, ENNReal.ofReal ((f (fun j ↦ (q j).1) -
          f (Function.update (fun j ↦ (q j).1) i (q i).2)) ^ 2) ∂Measure.pi μ =
        ∫⁻ ω, ENNReal.ofReal
          ((hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω) ^ 2) ∂P := by
    intro i
    let η : Fin n → ℝ := fun j ↦ if (j : ℕ) ≤ (i : ℕ) then 1 else -1
    have hη : ∀ j, η j = 1 ∨ η j = -1 := fun j ↦ by
      dsimp [η]
      split_ifs <;> simp
    have hmp_η := measurePreserving_pi_swapIfNeg μ hswap_eq hη
    have hcomp_m : Measurable (fun p : ∀ j : Fin n, α j × α j ↦
        ENNReal.ofReal ((f (fun j ↦ (swapIfNeg (η j) (p j)).1) -
          f (Function.update (fun j ↦ (swapIfNeg (η j) (p j)).1) i
            (swapIfNeg (η i) (p i)).2)) ^ 2)) :=
      (measurable_pair_coord_diff_sq hf i).comp (measurable_pi_iff.mpr fun j ↦
        measurable_comp_swapIfNeg measurable_const (measurable_pi_apply j))
    rw [← hmp_η.lintegral_comp (measurable_pair_coord_diff_sq hf i)]
    change ∫⁻ p, ENNReal.ofReal ((f (fun j ↦ (swapIfNeg (η j) (p j)).1) -
        f (Function.update (fun j ↦ (swapIfNeg (η j) (p j)).1) i
          (swapIfNeg (η i) (p i)).2)) ^ 2) ∂Measure.pi μ = _
    rw [← hpairs_law, lintegral_map' hcomp_m.aemeasurable hpairs_ae]
    refine lintegral_congr fun ω ↦ ?_
    have h1 : (fun j ↦ (swapIfNeg (η j) (X j ω, Y j ω)).1) = hybridCoord X Y i.succ ω := by
      ext j
      dsimp [η]
      by_cases hj : (j : ℕ) ≤ (i : ℕ) <;> simp [hj]
    have h2 : Function.update (hybridCoord X Y i.succ ω) i
          (swapIfNeg (η i) (X i ω, Y i ω)).2 =
        hybridCoord X Y i.castSucc ω := by
      rw [hybridCoord_castSucc_eq_update]
      congr 1
      dsimp [η]
      simp
    dsimp only
    rw [h1, h2, hybridInterp_apply, hybridInterp_apply]
  calc ∫⁻ ω, ENNReal.ofReal
        ((hybridInterp f X Y (Fin.last n) ω - hybridInterp f X Y 0 ω) ^ 2) ∂P
      = ∫⁻ p, ENNReal.ofReal ((f (fun i ↦ (p i).1) - f (fun i ↦ (p i).2)) ^ 2)
          ∂Measure.pi μ := hlhs_map
    _ = ∫⁻ p, ∫⁻ ε, ENNReal.ofReal ((f (fun i ↦ (swapIfNeg (ε i) (p i)).1) -
          f (fun i ↦ (swapIfNeg (-ε i) (p i)).1)) ^ 2) ∂ν ∂Measure.pi μ :=
        lintegral_swapIfNeg_lhs μ hswap_eq hf
    _ ≤ ∑ i : Fin n, ∫⁻ p, ∫⁻ ε, ENNReal.ofReal
          ((f (fun j ↦ (swapIfNeg (ε j) (p j)).1) -
            f (fun j ↦ (swapIfNeg (Function.update ε i (-ε i) j) (p j)).1)) ^ 2)
          ∂ν ∂Measure.pi μ := hrad_step
    _ = ∑ i : Fin n, ∫⁻ ω, ENNReal.ofReal
          ((hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω) ^ 2) ∂P :=
        Finset.sum_congr rfl fun i _ ↦
          (lintegral_swapIfNeg_step μ hswap_eq hf i).trans (hrhs_term i)

/-- **Efron--Stein inequality for independent exchangeable pairs (`ℝ`-valued Bochner integral
form)**: assuming each step increment
`(hybridInterp f X Y i.succ - hybridInterp f X Y i.castSucc)^2` is integrable,
`(hybridInterp f X Y (Fin.last n) - hybridInterp f X Y 0)^2` is also integrable and satisfies
`∫ ω, (Z_n - Z_0)^2 ∂P ≤ ∑ i, ∫ ω, (Z_{i+1} - Z_i)^2 ∂P`. -/
theorem efronStein_exchangeable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ∀ i, Ω → α i} (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hexch : ∀ i, IsExchangeablePair (X i) (Y i) P)
    (hind : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    {f : (∀ i, α i) → ℝ} (hf : Measurable f)
    (hint : ∀ i : Fin n, Integrable
      (fun ω ↦ (hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω) ^ 2) P) :
    ∫ ω, (hybridInterp f X Y (Fin.last n) ω - hybridInterp f X Y 0 ω) ^ 2 ∂P ≤
      ∑ i : Fin n,
        ∫ ω, (hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω) ^ 2 ∂P := by
  have hlin := efronStein_exchangeable_lintegral hX hY hexch hind hf
  have hlhs_ae : AEMeasurable
      (fun ω ↦ (hybridInterp f X Y (Fin.last n) ω - hybridInterp f X Y 0 ω) ^ 2) P :=
    (((aemeasurable_hybridInterp hf hX hY (Fin.last n)).sub
      (aemeasurable_hybridInterp hf hX hY 0)).pow_const 2)
  have hrhs_eq : ∀ i : Fin n,
      ∫⁻ ω, ENNReal.ofReal
          ((hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω) ^ 2) ∂P =
        ENNReal.ofReal (∫ ω,
          (hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω) ^ 2 ∂P) := fun i ↦
    (ofReal_integral_eq_lintegral_ofReal (hint i) (ae_of_all P fun _ ↦ sq_nonneg _)).symm
  simp_rw [hrhs_eq] at hlin
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _] at hlin
  have hint_lhs : Integrable
      (fun ω ↦ (hybridInterp f X Y (Fin.last n) ω - hybridInterp f X Y 0 ω) ^ 2) P := by
    refine ⟨hlhs_ae.aestronglyMeasurable, ?_⟩
    have hen : (fun ω ↦ ‖(hybridInterp f X Y (Fin.last n) ω - hybridInterp f X Y 0 ω) ^ 2‖ₑ) =
        fun ω ↦ ENNReal.ofReal
          ((hybridInterp f X Y (Fin.last n) ω - hybridInterp f X Y 0 ω) ^ 2) := by
      ext ω
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    rw [hasFiniteIntegral_def, hen]
    exact hlin.trans_lt ENNReal.ofReal_lt_top
  have hlhs_eq :
      ∫⁻ ω, ENNReal.ofReal
          ((hybridInterp f X Y (Fin.last n) ω - hybridInterp f X Y 0 ω) ^ 2) ∂P =
        ENNReal.ofReal (∫ ω,
          (hybridInterp f X Y (Fin.last n) ω - hybridInterp f X Y 0 ω) ^ 2 ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hint_lhs (ae_of_all P fun _ ↦ sq_nonneg _)).symm
  rw [hlhs_eq] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff
    (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)).mp hlin

/-- **Efron--Stein inequality for independent exchangeable pairs (bounded `f`)**:
specialization of `Papers.arxiv_2605_05388.efronStein_exchangeable` when `f` is bounded. -/
theorem efronStein_exchangeable_of_bdd {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ∀ i, Ω → α i} (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hexch : ∀ i, IsExchangeablePair (X i) (Y i) P)
    (hind : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) (hbdd : ∃ C, ∀ x, |f x| ≤ C) :
    ∫ ω, (hybridInterp f X Y (Fin.last n) ω - hybridInterp f X Y 0 ω) ^ 2 ∂P ≤
      ∑ i : Fin n,
        ∫ ω, (hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω) ^ 2 ∂P := by
  obtain ⟨C, hC⟩ := hbdd
  refine efronStein_exchangeable hX hY hexch hind hf fun i ↦ ?_
  refine (integrable_const ((2 * C) ^ 2)).mono' ?_ (ae_of_all P fun ω ↦ ?_)
  · exact (((aemeasurable_hybridInterp hf hX hY i.succ).sub
      (aemeasurable_hybridInterp hf hX hY i.castSucc)).pow_const 2).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hab : |hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω| ≤ 2 * C := by
      calc |hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω|
          ≤ |hybridInterp f X Y i.succ ω| + |hybridInterp f X Y i.castSucc ω| := abs_sub _ _
        _ ≤ C + C := add_le_add (hC _) (hC _)
        _ = 2 * C := by ring
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hab 2

end ExchangeableEfronStein

/-! ### 3. Non-Vacuity Witness -/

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

/-- Non-vacuity witness for `Papers.arxiv_2605_05388.efronStein_exchangeable` on correlated
Rademacher pairs `Y i = -X i` (`¬ IndepFun (X i) (Y i) P`) and the non-additive polynomial
`f x = x 0 * x 1 + x 0`, realizing `4 ≤ 12` (`8 + 4`). -/
theorem exists_efronStein_exchangeable_witness :
    ∃ (P : Measure (Fin 2 → ℝ)) (X Y : Fin 2 → (Fin 2 → ℝ) → ℝ) (f : (Fin 2 → ℝ) → ℝ),
      P = (Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) ∧
      IsProbabilityMeasure P ∧
      (∀ i, IsExchangeablePair (X i) (Y i) P) ∧
      iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P ∧
      (∀ i, ¬ IndepFun (X i) (Y i) P) ∧
      (∫ ω, (hybridInterp f X Y (Fin.last 2) ω - hybridInterp f X Y 0 ω) ^ 2 ∂P = 4) ∧
      (∑ i : Fin 2,
        ∫ ω, (hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω) ^ 2 ∂P = 12) ∧
      (∫ ω, (hybridInterp f X Y (Fin.last 2) ω - hybridInterp f X Y 0 ω) ^ 2 ∂P ≤
        ∑ i : Fin 2,
          ∫ ω, (hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω) ^ 2 ∂P) := by
  let μ : Fin 2 → Measure ℝ := fun _ ↦ TauCeti.Probability.rademacherMeasure
  let P : Measure (Fin 2 → ℝ) := Measure.pi μ
  let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
  let Y : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ -ω i
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 * x 1 + x 0
  have hX : ∀ i, Measurable (X i) := fun i ↦ measurable_pi_apply i
  have hY : ∀ i, Measurable (Y i) := fun i ↦ (measurable_pi_apply i).neg
  have hf : Measurable f :=
    ((measurable_pi_apply 0).mul (measurable_pi_apply 1)).add (measurable_pi_apply 0)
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
    have hcomp : h = g ∘ (fun x : ℝ ↦ -x) := by ext x <;> simp [g, h]
    rw [hcomp, ← Measure.map_map hg measurable_neg, TauCeti.Probability.rademacherMeasure_map_neg]
  have hindPairs : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P :=
    iIndepFun_pi (X := fun (_ : Fin 2) (x : ℝ) ↦ (x, -x))
      (fun _ ↦ (measurable_id.prodMk measurable_neg).aemeasurable)
  have hnotInd : ∀ i, ¬ IndepFun (X i) (Y i) P := by
    intro i hi
    have hEq := hi.measure_inter_preimage_eq_mul {(1 : ℝ)} {(1 : ℝ)}
      (measurableSet_singleton 1) (measurableSet_singleton 1)
    have hempty : X i ⁻¹' {(1 : ℝ)} ∩ Y i ⁻¹' {(1 : ℝ)} = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, X, Y,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro h1 h2
      linarith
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
    rw [hempty, measure_empty, hPX, hPY] at hEq
    norm_num at hEq
  have hsq : ∀ i : Fin 2, ∀ᵐ ω ∂P, (ω i) ^ 2 = 1 := rademacher_pi_coord_sq_ae P rfl
  have hmean1 : ∫ ω, ω 1 ∂P = 0 := rademacher_pi_coord_mean P rfl 1
  have hLHS : ∫ ω, (hybridInterp f X Y (Fin.last 2) ω - hybridInterp f X Y 0 ω) ^ 2 ∂P = 4 := by
    have hae : (fun ω ↦ (hybridInterp f X Y (Fin.last 2) ω - hybridInterp f X Y 0 ω) ^ 2) =ᵐ[P]
        fun _ ↦ (4 : ℝ) := by
      filter_upwards [hsq 0] with ω h0
      simp only [hybridInterp_last, hybridInterp_zero, f, X, Y]
      calc _ = 4 * (ω 0) ^ 2 := by ring
        _ = 4 := by rw [h0]; ring
    rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hstep0 : ∫ ω, (hybridInterp f X Y (0 : Fin 2).succ ω -
      hybridInterp f X Y (0 : Fin 2).castSucc ω) ^ 2 ∂P = 8 := by
    have hae : (fun ω ↦ (hybridInterp f X Y (0 : Fin 2).succ ω -
        hybridInterp f X Y (0 : Fin 2).castSucc ω) ^ 2) =ᵐ[P] fun ω ↦ 8 - 8 * ω 1 := by
      filter_upwards [hsq 0, hsq 1] with ω h0 h1
      simp only [hybridInterp_apply, hybridCoord_apply, f, X, Y]
      norm_num
      calc _ = 4 * (ω 0) ^ 2 - 8 * (ω 0) ^ 2 * ω 1 + 4 * (ω 0) ^ 2 * (ω 1) ^ 2 := by ring
        _ = 8 - 8 * ω 1 := by rw [h0, h1]; ring
    rw [integral_congr_ae hae, integral_sub (integrable_const 8)
        ((integrable_rademacher_pi _).const_mul 8),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, hmean1]
    norm_num
  have hstep1 : ∫ ω, (hybridInterp f X Y (1 : Fin 2).succ ω -
      hybridInterp f X Y (1 : Fin 2).castSucc ω) ^ 2 ∂P = 4 := by
    have hae : (fun ω ↦ (hybridInterp f X Y (1 : Fin 2).succ ω -
        hybridInterp f X Y (1 : Fin 2).castSucc ω) ^ 2) =ᵐ[P] fun _ ↦ (4 : ℝ) := by
      filter_upwards [hsq 0, hsq 1] with ω h0 h1
      simp only [hybridInterp_apply, hybridCoord_apply, f, X, Y]
      norm_num
      calc _ = 4 * (ω 0) ^ 2 * (ω 1) ^ 2 := by ring
        _ = 4 := by rw [h0, h1]; ring
    rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hRHS : ∑ i : Fin 2,
      ∫ ω, (hybridInterp f X Y i.succ ω - hybridInterp f X Y i.castSucc ω) ^ 2 ∂P = 12 := by
    rw [Fin.sum_univ_two, hstep0, hstep1]
    norm_num
  have hES := efronStein_exchangeable (fun i ↦ (hX i).aemeasurable) (fun i ↦ (hY i).aemeasurable)
    hexch hindPairs hf (fun _ ↦ integrable_rademacher_pi _)
  exact ⟨P, X, Y, f, rfl, inferInstance, hexch, hindPairs, hnotInd, hLHS, hRHS, hES⟩

end Witnesses

end Papers.arxiv_2605_05388
