module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tehila Dahan, Bassel Hamoud, Roie Reshef,
   Martin Jaggi, Kfir Y. Levy, "Local MixVR: Breaking the Communication-Sample Dependence in
   Distributed Learning", arXiv:2606.01128v1, https://arxiv.org/abs/2606.01128. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01128.Convergence
public import Papers.arxiv_2606_01128.Defs
public import Papers.arxiv_2606_01128.Filtration
import Papers.arxiv_2606_01128.Smoothness
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import TauCeti.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Step variance bounds and expectation convergence lemmas (`arXiv:2606.01128v1`)

This module proves the single-step gradient-variance and smoothness-variance bounds
(`eq:variance-decomp-intuition`, `eq:case-split-second-term`) and the expectation forms of
repaired **Lemma D.2 (`lem:dist`)**, repaired **Lemma D.3 (`lem:diff`)**, and
**Lemma F.1 (`lem:reg-mu`)**.
-/

public section

open MeasureTheory Finset InnerProductSpace Cslib.MachineLearning
open scoped RealInnerProductSpace NNReal Gradient

namespace Papers.arxiv_2606_01128

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Z]

/-! ### Single-step variance & smoothness-variance bounds (`main.tex:1150-1174`) -/

section StepVarianceBounds

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- Minibatch variance reduction over `K_avg` i.i.d. draws from `D`:
if `∫ h = 0` and `∫ ‖h‖² ≤ V`, then `∫ ‖(1 / K_avg) ∑_k h (b k)‖² ≤ V / K_avg`. -/
theorem integral_batch_norm_sq_le {K_avg : ℕ} (hKavg : 0 < K_avg) {D : Measure Z}
    [IsProbabilityMeasure D] {h : Z → E} (hh : MemLp h 2 D) (hzero : ∫ z, h z ∂D = 0)
    {V : ℝ} (hV : ∫ z, ‖h z‖ ^ 2 ∂D ≤ V) :
    ∫ b : Fin K_avg → Z, ‖(K_avg : ℝ)⁻¹ • ∑ k : Fin K_avg, h (b k)‖ ^ 2
        ∂Measure.pi (fun _ : Fin K_avg => D) ≤ V / (K_avg : ℝ) := by
  set ν := Measure.pi (fun _ : Fin K_avg => D)
  have hKpos : (0 : ℝ) < K_avg := by exact_mod_cast hKavg
  have hcomp_lp : ∀ k : Fin K_avg, MemLp (fun b : Fin K_avg → Z => h (b k)) 2 ν := fun k =>
    hh.comp_measurePreserving (measurePreserving_eval (fun _ : Fin K_avg => D) k)
  have hortho : ∀ k l : Fin K_avg, k ≠ l → ∫ b, ⟪h (b k), h (b l)⟫ ∂ν = 0 := by
    intro k l hkl
    set Ψ : (Fin K_avg → Z) → Z → ℝ := fun b z => ⟪h (b k), h z⟫
    have hΨ_indep : ∀ b z, Ψ (Function.update b l z) = Ψ b := by
      intro b z; funext z'; simp only [Ψ, Function.update_of_ne hkl]
    have hint : Integrable (fun b => Ψ b (b l)) ν := (hcomp_lp k).integrable_inner (hcomp_lp l)
    change ∫ b, Ψ b (b l) ∂ν = 0
    rw [show ν = Measure.pi (fun _ : Fin K_avg => D) from rfl,
      integral_apply_eval_eq_integral_integral _ hΨ_indep hint]
    have h0 : ∀ b : Fin K_avg → Z, ∫ z, Ψ b z ∂D = 0 := fun b => by
      have hcomm := (innerSL ℝ (h (b k))).integral_comp_comm (hh.integrable one_le_two)
      simp only [innerSL_apply_apply] at hcomm
      change ∫ z, ⟪h (b k), h z⟫ ∂D = 0
      rw [hcomm, hzero, inner_zero_right]
    simp [h0]
  have hnorm : ∀ b : Fin K_avg → Z,
      ‖(K_avg : ℝ)⁻¹ • ∑ k : Fin K_avg, h (b k)‖ ^ 2 =
        ((K_avg : ℝ) ^ 2)⁻¹ * ∑ k : Fin K_avg, ∑ l : Fin K_avg, ⟪h (b k), h (b l)⟫ := fun b => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hKpos.le), mul_pow, inv_pow,
      ← real_inner_self_eq_norm_sq, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun k _ => inner_sum _ _ _
  simp_rw [hnorm]
  rw [integral_const_mul, integral_finsetSum]
  · have hdiag : ∀ k : Fin K_avg,
        ∫ b, ∑ l : Fin K_avg, ⟪h (b k), h (b l)⟫ ∂ν = ∫ z, ‖h z‖ ^ 2 ∂D := by
      intro k
      rw [integral_finsetSum _ fun l _ => (hcomp_lp k).integrable_inner (hcomp_lp l),
        Finset.sum_eq_single k]
      · simp_rw [real_inner_self_eq_norm_sq]
        exact integral_comp_measurePreserving
          (measurePreserving_eval (fun _ : Fin K_avg => D) k)
          (hh.integrable_norm_pow (by norm_num)).aestronglyMeasurable
      · intro l _ hlk; exact hortho k l (Ne.symm hlk)
      · intro habs; exact absurd (Finset.mem_univ k) habs
    simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsimp : ((K_avg : ℝ) ^ 2)⁻¹ * ((K_avg : ℝ) * ∫ z, ‖h z‖ ^ 2 ∂D) =
        (∫ z, ‖h z‖ ^ 2 ∂D) / (K_avg : ℝ) := by field_simp
    rw [hsimp]
    exact div_le_div_of_nonneg_right hV hKpos.le
  · intro k _
    exact integrable_finsetSum _ fun l _ => (hcomp_lp k).integrable_inner (hcomp_lp l)

/-- Step-1 gradient variance bound for `v_τ^(i)` (`main.tex:1150-1154`). -/
theorem integral_norm_sq_vIter_le {T M K_avg : ℕ} {D : Measure Z} [IsProbabilityMeasure D]
    {g : E → Z → E} {gradF : E → E} {L : ℝ≥0} {x₀ : E} {σ : ℝ}
    (hg_meas : Measurable (Function.uncurry g))
    (hLip : ∀ z, LipschitzWith L (fun x => g x z))
    (hLipF : LipschitzWith L gradF)
    (hg0 : MemLp (fun z => g x₀ z) 2 D)
    (hunbiased : ∀ x, ∫ z, g x z ∂D = gradF x)
    (hvar : ∀ x, ∫ z, ‖g x z - gradF x‖ ^ 2 ∂D ≤ σ ^ 2)
    (K_loc : ℕ) (hKavg : 0 < K_avg) (η_fn β_fn γ_fn : ℕ → ℝ)
    {τ : ℕ} (hτ1 : 1 ≤ τ) (hτT : τ ≤ T) (i : Fin M) :
    ∫ S, ‖vIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ i‖ ^ 2 ∂sampleMeasure T M K_avg D ≤
      if isSync K_loc τ then σ ^ 2 / (K_avg : ℝ) else σ ^ 2 := by
  set μ := sampleMeasure T M K_avg D
  have hlp := (memLp_iter_quantities (T := T) (M := M) (K_avg := K_avg) (D := D)
    hg_meas hLip hLipF hg0 K_loc hKavg η_fn β_fn γ_fn τ i).2.2.1
  have hint : Integrable (fun S => ‖vIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ i‖ ^ 2) μ :=
    hlp.integrable_norm_pow (by norm_num)
  have hcond : 0 < τ ∧ τ - 1 < T := ⟨hτ1, by omega⟩
  set k : Fin T := ⟨τ - 1, by omega⟩
  set Φ : SampleSpace T M K_avg Z → StepSample M K_avg Z → ℝ := fun S step =>
    let pt := evalPoint g K_loc hKavg η_fn β_fn γ_fn x₀ S τ i
    if isSync K_loc τ then
      ‖(K_avg : ℝ)⁻¹ • ∑ m : Fin K_avg, (g pt (step i m) - gradF pt)‖ ^ 2
    else
      ‖g pt (step i ⟨0, hKavg⟩) - gradF pt‖ ^ 2
  have hΦ_eq : (fun S => ‖vIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ i‖ ^ 2) =
      fun S => Φ S (S k) := by
    ext S
    by_cases hsync : isSync K_loc τ
    · simp only [vIter_of_isSync _ _ _ _ _ _ _ _ _ hτ1 hτT hsync, Φ, hsync, ite_true, k]
    · simp only [vIter_of_not_isSync _ _ _ _ _ _ _ _ _ hτ1 hτT hsync, Φ, hsync, ite_false, k]
  have hΦ_indep : ∀ S step, Φ (Function.update S k step) = Φ S := by
    intro S step; funext step'
    have hk_le : τ - 1 ≤ k.1 := le_rfl
    simp only [Φ, evalPoint_update_of_le _ _ _ _ _ _ _ _ hk_le]
  rw [hΦ_eq]
  have hint' : Integrable (fun S => Φ S (S k)) μ := by rwa [← hΦ_eq]
  rw [show μ = Measure.pi (fun _ : Fin T => stepMeasure M K_avg D) from rfl,
    integral_apply_eval_eq_integral_integral _ hΦ_indep hint']
  have hg_lp : ∀ x, MemLp (fun z => g x z - gradF x) 2 D := fun x => by
    have hm : AEStronglyMeasurable (fun z => g x z) D :=
      (hg_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hdom : MemLp (fun z => ‖g x₀ z‖ + (L : ℝ) * ‖x - x₀‖) 2 D :=
      hg0.norm.add (memLp_const _)
    have hx : MemLp (fun z => g x z) 2 D := hdom.mono' hm (Filter.Eventually.of_forall fun z => by
      have hdist : ‖g x z - g x₀ z‖ ≤ (L : ℝ) * ‖x - x₀‖ := by
        simpa [dist_eq_norm] using (hLip z).dist_le_mul x x₀
      calc ‖g x z‖ = ‖g x₀ z + (g x z - g x₀ z)‖ := by abel_nf
        _ ≤ ‖g x₀ z‖ + ‖g x z - g x₀ z‖ := norm_add_le _ _
        _ ≤ ‖g x₀ z‖ + (L : ℝ) * ‖x - x₀‖ := by linarith)
    exact hx.sub (memLp_const _)
  have hinner : ∀ S : SampleSpace T M K_avg Z,
      ∫ step, Φ S step ∂stepMeasure M K_avg D ≤
        if isSync K_loc τ then σ ^ 2 / (K_avg : ℝ) else σ ^ 2 := by
    intro S
    have hmp := measurePreserving_eval (fun _ : Fin M => Measure.pi fun _ : Fin K_avg => D) i
    rw [show stepMeasure M K_avg D =
      Measure.pi (fun _ : Fin M => Measure.pi fun _ : Fin K_avg => D) from rfl]
    by_cases hsync : isSync K_loc τ
    · simp only [Φ, hsync, ite_true]
      set pt := evalPoint g K_loc hKavg η_fn β_fn γ_fn x₀ S τ i
      have hbatch_lp : MemLp (fun b : Fin K_avg → Z =>
          (K_avg : ℝ)⁻¹ • ∑ m : Fin K_avg, (g pt (b m) - gradF pt)) 2
          (Measure.pi fun _ : Fin K_avg => D) :=
        (memLp_finsetSum Finset.univ fun m _ =>
          (hg_lp pt).comp_measurePreserving
            (measurePreserving_eval (fun _ : Fin K_avg => D) m)).const_smul _
      rw [integral_comp_measurePreserving hmp
        (hbatch_lp.integrable_norm_pow (by norm_num)).aestronglyMeasurable]
      have hzero : ∫ z, (g pt z - gradF pt) ∂D = 0 := by
        have hg_int : Integrable (fun z => g pt z) D := by
          have h := ((hg_lp pt).add (memLp_const (gradF pt))).integrable one_le_two
          have heq : ((fun z => g pt z - gradF pt) + fun _ => gradF pt) = fun z => g pt z := by
            ext z; simp
          rwa [heq] at h
        rw [integral_sub hg_int (integrable_const _), hunbiased pt, integral_const, probReal_univ,
          one_smul, sub_self]
      exact integral_batch_norm_sq_le hKavg (hg_lp pt) hzero (hvar pt)
    · simp only [Φ, hsync, ite_false]
      set pt := evalPoint g K_loc hKavg η_fn β_fn γ_fn x₀ S τ i
      have hmp2 := (measurePreserving_eval (fun _ : Fin K_avg => D) ⟨0, hKavg⟩).comp hmp
      have heq := integral_comp_measurePreserving hmp2 (g := fun z => ‖g pt z - gradF pt‖ ^ 2)
        ((hg_lp pt).integrable_norm_pow (by norm_num)).aestronglyMeasurable
      exact le_of_eq_of_le heq (hvar pt)
  calc ∫ S, ∫ step, Φ S step ∂stepMeasure M K_avg D
        ∂Measure.pi (fun _ : Fin T => stepMeasure M K_avg D)
      ≤ ∫ _S, (if isSync K_loc τ then σ ^ 2 / (K_avg : ℝ) else σ ^ 2)
          ∂Measure.pi (fun _ : Fin T => stepMeasure M K_avg D) :=
        integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun S => integral_nonneg fun step => by
            simp only [Φ]; split_ifs <;> exact sq_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall hinner)
    _ = if isSync K_loc τ then σ ^ 2 / (K_avg : ℝ) else σ ^ 2 := by
        simp [integral_const, probReal_univ]

/-- Step-2 smoothness-variance bound for `v_τ^(i) - ṽ_{τ-1}^(i)` (`eq:case-split-second-term`,
`main.tex:1168-1174`). -/
theorem integral_norm_sq_vIter_sub_vTildeIter_le {T M K_avg : ℕ} {D : Measure Z}
    [IsProbabilityMeasure D] {g : E → Z → E} {gradF : E → E} {L : ℝ≥0} {x₀ : E} {σ_L : ℝ}
    (hg_meas : Measurable (Function.uncurry g))
    (hLip : ∀ z, LipschitzWith L (fun x => g x z))
    (hLipF : LipschitzWith L gradF)
    (hg0 : MemLp (fun z => g x₀ z) 2 D)
    (hunbiased : ∀ x, ∫ z, g x z ∂D = gradF x)
    (hsigL : ∀ x y, ∫ z, ‖(g x z - gradF x) - (g y z - gradF y)‖ ^ 2 ∂D ≤
      σ_L ^ 2 * ‖x - y‖ ^ 2)
    (K_loc : ℕ) (hKavg : 0 < K_avg) (η_fn β_fn γ_fn : ℕ → ℝ)
    {τ : ℕ} (hτ1 : 1 ≤ τ) (hτT : τ ≤ T) (i : Fin M) :
    ∫ S, ‖vIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ i -
          vTildeIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ i‖ ^ 2
        ∂sampleMeasure T M K_avg D ≤
      (if isSync K_loc τ then σ_L ^ 2 / (K_avg : ℝ) else σ_L ^ 2) *
        ∫ S, ‖evalPoint g K_loc hKavg η_fn β_fn γ_fn x₀ S τ i -
              prevBxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S τ i‖ ^ 2
          ∂sampleMeasure T M K_avg D := by
  set μ := sampleMeasure T M K_avg D
  have hq := memLp_iter_quantities (T := T) (M := M) (K_avg := K_avg) (D := D)
    hg_meas hLip hLipF hg0 K_loc hKavg η_fn β_fn γ_fn τ i
  have hprev_lp := (memLp_localMixVRRun (T := T) (M := M) (K_avg := K_avg) (D := D)
    hg_meas hLip hg0 K_loc hKavg η_fn β_fn γ_fn (τ - 1)).2.2.1 i
  have hint : Integrable (fun S =>
      ‖vIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ i -
        vTildeIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ i‖ ^ 2) μ :=
    (hq.2.2.1.sub hq.2.2.2.1).integrable_norm_pow (by norm_num)
  have hdist_int : Integrable (fun S =>
      ‖evalPoint g K_loc hKavg η_fn β_fn γ_fn x₀ S τ i -
        prevBxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S τ i‖ ^ 2) μ :=
    (hq.1.sub hprev_lp).integrable_norm_pow (by norm_num)
  have hcond : 0 < τ ∧ τ - 1 < T := ⟨hτ1, by omega⟩
  set k : Fin T := ⟨τ - 1, by omega⟩
  set Φ : SampleSpace T M K_avg Z → StepSample M K_avg Z → ℝ := fun S step =>
    let pt₁ := evalPoint g K_loc hKavg η_fn β_fn γ_fn x₀ S τ i
    let pt₂ := prevBxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S τ i
    if isSync K_loc τ then
      ‖(K_avg : ℝ)⁻¹ • ∑ m : Fin K_avg,
        ((g pt₁ (step i m) - gradF pt₁) - (g pt₂ (step i m) - gradF pt₂))‖ ^ 2
    else
      ‖(g pt₁ (step i ⟨0, hKavg⟩) - gradF pt₁) - (g pt₂ (step i ⟨0, hKavg⟩) - gradF pt₂)‖ ^ 2
  have hΦ_eq : (fun S => ‖vIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ i -
      vTildeIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ i‖ ^ 2) = fun S => Φ S (S k) := by
    ext S
    by_cases hsync : isSync K_loc τ
    · simp only [vIter_of_isSync _ _ _ _ _ _ _ _ _ hτ1 hτT hsync,
        vTildeIter_of_isSync _ _ _ _ _ _ _ _ _ hτ1 hτT hsync, Φ, hsync, ite_true, k]
      rw [← smul_sub, ← Finset.sum_sub_distrib]
    · simp only [vIter_of_not_isSync _ _ _ _ _ _ _ _ _ hτ1 hτT hsync,
        vTildeIter_of_not_isSync _ _ _ _ _ _ _ _ _ hτ1 hτT hsync, Φ, hsync, ite_false, k]
  have hΦ_indep : ∀ S step, Φ (Function.update S k step) = Φ S := by
    intro S step; funext step'
    have hk_le : τ - 1 ≤ k.1 := le_rfl
    simp only [Φ,
      evalPoint_update_of_le _ _ _ _ _ _ _ _ hk_le,
      prevBxIter_update_of_le _ _ _ _ _ _ _ _ hk_le]
  rw [hΦ_eq]
  have hint' : Integrable (fun S => Φ S (S k)) μ := by rwa [← hΦ_eq]
  rw [show μ = Measure.pi (fun _ : Fin T => stepMeasure M K_avg D) from rfl,
    integral_apply_eval_eq_integral_integral _ hΦ_indep hint']
  have hg_lp : ∀ x, MemLp (fun z => g x z - gradF x) 2 D := fun x => by
    have hm : AEStronglyMeasurable (fun z => g x z) D :=
      (hg_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hdom : MemLp (fun z => ‖g x₀ z‖ + (L : ℝ) * ‖x - x₀‖) 2 D :=
      hg0.norm.add (memLp_const _)
    have hx : MemLp (fun z => g x z) 2 D := hdom.mono' hm (Filter.Eventually.of_forall fun z => by
      have hdist : ‖g x z - g x₀ z‖ ≤ (L : ℝ) * ‖x - x₀‖ := by
        simpa [dist_eq_norm] using (hLip z).dist_le_mul x x₀
      calc ‖g x z‖ = ‖g x₀ z + (g x z - g x₀ z)‖ := by abel_nf
        _ ≤ ‖g x₀ z‖ + ‖g x z - g x₀ z‖ := norm_add_le _ _
        _ ≤ ‖g x₀ z‖ + (L : ℝ) * ‖x - x₀‖ := by linarith)
    exact hx.sub (memLp_const _)
  have hinner : ∀ S : SampleSpace T M K_avg Z,
      ∫ step, Φ S step ∂stepMeasure M K_avg D ≤
        (if isSync K_loc τ then σ_L ^ 2 / (K_avg : ℝ) else σ_L ^ 2) *
          ‖evalPoint g K_loc hKavg η_fn β_fn γ_fn x₀ S τ i -
            prevBxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S τ i‖ ^ 2 := by
    intro S
    have hmp := measurePreserving_eval (fun _ : Fin M => Measure.pi fun _ : Fin K_avg => D) i
    rw [show stepMeasure M K_avg D =
      Measure.pi (fun _ : Fin M => Measure.pi fun _ : Fin K_avg => D) from rfl]
    set pt₁ := evalPoint g K_loc hKavg η_fn β_fn γ_fn x₀ S τ i
    set pt₂ := prevBxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S τ i
    by_cases hsync : isSync K_loc τ
    · simp only [Φ, hsync, ite_true]
      have hbatch_lp : MemLp (fun b : Fin K_avg → Z =>
          (K_avg : ℝ)⁻¹ • ∑ m : Fin K_avg,
            ((g pt₁ (b m) - gradF pt₁) - (g pt₂ (b m) - gradF pt₂))) 2
          (Measure.pi fun _ : Fin K_avg => D) :=
        (memLp_finsetSum Finset.univ fun m _ =>
          ((hg_lp pt₁).sub (hg_lp pt₂)).comp_measurePreserving
            (measurePreserving_eval (fun _ : Fin K_avg => D) m)).const_smul _
      rw [integral_comp_measurePreserving hmp
        (hbatch_lp.integrable_norm_pow (by norm_num)).aestronglyMeasurable]
      have hzero : ∫ z, ((g pt₁ z - gradF pt₁) - (g pt₂ z - gradF pt₂)) ∂D = 0 := by
        have h1 : ∫ z, (g pt₁ z - gradF pt₁) ∂D = 0 := by
          have hg1 : Integrable (fun z => g pt₁ z) D := by
            have h := ((hg_lp pt₁).add (memLp_const (gradF pt₁))).integrable one_le_two
            have heq : ((fun z => g pt₁ z - gradF pt₁) + fun _ => gradF pt₁) =
                fun z => g pt₁ z := by ext z; simp
            rwa [heq] at h
          rw [integral_sub hg1 (integrable_const _), hunbiased pt₁, integral_const, probReal_univ,
            one_smul, sub_self]
        have h2 : ∫ z, (g pt₂ z - gradF pt₂) ∂D = 0 := by
          have hg2 : Integrable (fun z => g pt₂ z) D := by
            have h := ((hg_lp pt₂).add (memLp_const (gradF pt₂))).integrable one_le_two
            have heq : ((fun z => g pt₂ z - gradF pt₂) + fun _ => gradF pt₂) =
                fun z => g pt₂ z := by ext z; simp
            rwa [heq] at h
          rw [integral_sub hg2 (integrable_const _), hunbiased pt₂, integral_const, probReal_univ,
            one_smul, sub_self]
        rw [integral_sub ((hg_lp pt₁).integrable one_le_two) ((hg_lp pt₂).integrable one_le_two),
          h1, h2, sub_self]
      have hbd := integral_batch_norm_sq_le hKavg ((hg_lp pt₁).sub (hg_lp pt₂)) hzero
        (hsigL pt₁ pt₂)
      simpa [div_mul_eq_mul_div] using hbd
    · simp only [Φ, hsync, ite_false]
      have hmp2 := (measurePreserving_eval (fun _ : Fin K_avg => D) ⟨0, hKavg⟩).comp hmp
      have heq := integral_comp_measurePreserving hmp2
        (g := fun z => ‖(g pt₁ z - gradF pt₁) - (g pt₂ z - gradF pt₂)‖ ^ 2)
        (((hg_lp pt₁).sub (hg_lp pt₂)).integrable_norm_pow (by norm_num)).aestronglyMeasurable
      exact le_of_eq_of_le heq (hsigL pt₁ pt₂)
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun S => integral_nonneg fun step => by
      simp only [Φ]; split_ifs <;> exact sq_nonneg _)
    (hdist_int.const_mul _) (Filter.Eventually.of_forall hinner)

end StepVarianceBounds

/-! ### Expectation forms of Lemmas D.2, D.3, and F.1 -/

section ExpectationBounds

/-- Parameterized expectation form of repaired **Lemma D.2 (`lem:dist`)** for `x_t^(i)` and
`x̄_t^(i)` under `0 < η` and `η ≤ 1 / (2 L k)` for all `1 ≤ k < T`. -/
theorem lemma_dist_alpha {T M K_avg : ℕ} (hM : 0 < M) {D : Measure Z} [IsProbabilityMeasure D]
    {g : E → Z → E} {f : E → ℝ} {L : ℝ≥0} {x₀ xStar : E}
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ Set.univ f) (hf : Differentiable ℝ f)
    (hLipF : LipschitzWith L (∇ f)) (hmin : ∀ y, f xStar ≤ f y)
    (hg_meas : Measurable (Function.uncurry g))
    (hLip : ∀ z, LipschitzWith L (fun x => g x z))
    (hg0 : MemLp (fun z => g x₀ z) 2 D)
    (K_loc : ℕ) (hKavg : 0 < K_avg) {η α : ℝ} (hη : 0 < η) (hα : 2 ≤ α)
    (hηL : ∀ k : ℕ, 1 ≤ k → k < T → η ≤ 1 / (2 * (L : ℝ) * (k : ℝ)))
    (β_fn : ℕ → ℝ) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    (M : ℝ)⁻¹ * ∑ i : Fin M,
        ∫ S, ‖xIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t i - xStar‖ ^ 2
          ∂sampleMeasure T M K_avg D ≤
      (α / (α - 1)) * ‖x₀ - xStar‖ ^ 2 +
        (α ^ 2 / (α - 1)) * η ^ 2 * (t : ℝ) *
          ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 t,
            (k : ℝ) ^ 2 *
              ∫ S, ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i‖ ^ 2
                ∂sampleMeasure T M K_avg D) ∧
    (M : ℝ)⁻¹ * ∑ i : Fin M,
        ∫ S, ‖bxIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t i - xStar‖ ^ 2
          ∂sampleMeasure T M K_avg D ≤
      (α / (α - 1)) * ‖x₀ - xStar‖ ^ 2 +
        (α ^ 2 / (α - 1)) * η ^ 2 * (t : ℝ) *
          ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 t,
            (k : ℝ) ^ 2 *
              ∫ S, ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i‖ ^ 2
                ∂sampleMeasure T M K_avg D) := by
  set μ := sampleMeasure T M K_avg D
  have hrun := memLp_localMixVRRun (T := T) (M := M) (K_avg := K_avg) (D := D)
    hg_meas hLip hg0 K_loc hKavg (etaSched η) β_fn gammaSched (t - 1)
  have heps_int : ∀ (i : Fin M) (k : ℕ), Integrable (fun S =>
      (k : ℝ) ^ 2 * ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i‖ ^ 2) μ :=
    fun i k => ((memLp_iter_quantities (T := T) (M := M) (K_avg := K_avg) (D := D)
      hg_meas hLip hLipF hg0 K_loc hKavg (etaSched η) β_fn gammaSched k i).2.1.integrable_norm_pow
      (by norm_num)).const_mul _
  have hrhs_int : Integrable (fun S =>
      (α / (α - 1)) * ‖x₀ - xStar‖ ^ 2 +
        (α ^ 2 / (α - 1)) * η ^ 2 * (t : ℝ) *
          ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 t,
            (k : ℝ) ^ 2 *
              ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i‖ ^ 2)) μ :=
    (integrable_const _).add
      (((integrable_finsetSum Finset.univ fun i _ =>
        integrable_finsetSum _ fun k _ => heps_int i k).const_mul _).const_mul _)
  have hrhs_eval :
      ∫ S, ((α / (α - 1)) * ‖x₀ - xStar‖ ^ 2 +
          (α ^ 2 / (α - 1)) * η ^ 2 * (t : ℝ) *
            ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 t,
              (k : ℝ) ^ 2 *
                ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i‖ ^ 2)) ∂μ =
        (α / (α - 1)) * ‖x₀ - xStar‖ ^ 2 +
          (α ^ 2 / (α - 1)) * η ^ 2 * (t : ℝ) *
            ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 t,
              (k : ℝ) ^ 2 *
                ∫ S, ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i‖ ^ 2
                  ∂μ) := by
    rw [integral_add (integrable_const _)
      (((integrable_finsetSum Finset.univ fun i _ =>
        integrable_finsetSum _ fun k _ => heps_int i k).const_mul _).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => heps_int i k]
    congr 3
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun k _ => heps_int i k]
    refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
  have hx_int : ∀ i : Fin M, Integrable (fun S =>
      ‖xIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t i - xStar‖ ^ 2) μ := fun i =>
    ((hrun.1 i).sub (memLp_const _)).integrable_norm_pow (by norm_num)
  have hbx_int : ∀ i : Fin M, Integrable (fun S =>
      ‖bxIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t i - xStar‖ ^ 2) μ := fun i =>
    ((hrun.2.1 i).sub (memLp_const _)).integrable_norm_pow (by norm_num)
  constructor
  · have hlhs : (M : ℝ)⁻¹ * ∑ i : Fin M,
        ∫ S, ‖xIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t i - xStar‖ ^ 2 ∂μ =
        ∫ S, ((M : ℝ)⁻¹ * ∑ i : Fin M,
          ‖xIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t i - xStar‖ ^ 2) ∂μ := by
      rw [integral_const_mul, integral_finsetSum _ fun i _ => hx_int i]
    rw [hlhs, ← hrhs_eval]
    exact integral_mono ((integrable_finsetSum Finset.univ fun i _ => hx_int i).const_mul _)
      hrhs_int fun S =>
      lemma_dist_x_pathwise_alpha hM g hL hconv hf hLipF hmin K_loc hKavg hη hα hηL β_fn x₀ S
        ht1 htT
  · have hlhs : (M : ℝ)⁻¹ * ∑ i : Fin M,
        ∫ S, ‖bxIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t i - xStar‖ ^ 2 ∂μ =
        ∫ S, ((M : ℝ)⁻¹ * ∑ i : Fin M,
          ‖bxIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t i - xStar‖ ^ 2) ∂μ := by
      rw [integral_const_mul, integral_finsetSum _ fun i _ => hbx_int i]
    rw [hlhs, ← hrhs_eval]
    refine integral_mono ((integrable_finsetSum Finset.univ fun i _ => hbx_int i).const_mul _)
      hrhs_int fun S => ?_
    refine avg_norm_sq_bxIter_le_of_xIter hM g K_loc hKavg (etaSched η) β_fn x₀ xStar S
      (B := fun τ => (α / (α - 1)) * ‖x₀ - xStar‖ ^ 2 +
        (α ^ 2 / (α - 1)) * η ^ 2 * (τ : ℝ) *
          ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 τ,
            (k : ℝ) ^ 2 *
              ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i‖ ^ 2))
      (fun s₁ s₂ hs => by
        have hα1 : 0 < α - 1 := by linarith
        have hsR : (s₁ : ℝ) ≤ (s₂ : ℝ) := Nat.cast_le.2 hs
        have hsum_le :
            ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 s₁,
                (k : ℝ) ^ 2 *
                  ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i‖ ^ 2) ≤
              (M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 s₂,
                (k : ℝ) ^ 2 *
                  ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hs)
              fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)
        have hsum_nn :
            0 ≤ (M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 s₁,
              (k : ℝ) ^ 2 *
                ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i‖ ^ 2 :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            mul_nonneg (sq_nonneg _) (sq_nonneg _))
        gcongr)
      (fun τ hτ1 hτT => lemma_dist_x_pathwise_alpha hM g hL hconv hf hLipF hmin K_loc hKavg hη
        hα hηL β_fn x₀ S hτ1 hτT) ht1 htT

/-- **Expectation form of repaired Lemma D.2 (`lem:dist`, `main.tex:947-955`)**:
under the sharp step-size condition `η ≤ 1 / (2 L T)`, for any `1 ≤ t ≤ T`:
* `E‖x_t - xStar‖² ≤ (1 / M) ∑_i E‖x_t^(i) - xStar‖² ≤ D̃_t²`,
* `E‖x̄_t - xStar‖² ≤ (1 / M) ∑_i E‖x̄_t^(i) - xStar‖² ≤ D̃_t²`. -/
theorem lemma_dist {T M K_avg : ℕ} (hM : 0 < M) {D : Measure Z} [IsProbabilityMeasure D]
    {g : E → Z → E} {f : E → ℝ} {L : ℝ≥0} {x₀ xStar : E}
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ Set.univ f) (hf : Differentiable ℝ f)
    (hLipF : LipschitzWith L (∇ f)) (hmin : ∀ y, f xStar ≤ f y)
    (hg_meas : Measurable (Function.uncurry g))
    (hLip : ∀ z, LipschitzWith L (fun x => g x z))
    (hg0 : MemLp (fun z => g x₀ z) 2 D)
    (K_loc : ℕ) (hKavg : 0 < K_avg) {η : ℝ} (hη : 0 < η)
    (hηL : ∀ k : ℕ, 1 ≤ k → k < T → η ≤ 1 / (2 * (L : ℝ) * (k : ℝ)))
    (β_fn : ℕ → ℝ) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    (∫ S, ‖xAvg g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t - xStar‖ ^ 2
        ∂sampleMeasure T M K_avg D ≤
      (M : ℝ)⁻¹ * ∑ i : Fin M,
        ∫ S, ‖xIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t i - xStar‖ ^ 2
          ∂sampleMeasure T M K_avg D ∧
    (M : ℝ)⁻¹ * ∑ i : Fin M,
        ∫ S, ‖xIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t i - xStar‖ ^ 2
          ∂sampleMeasure T M K_avg D ≤
      tildeDSq (T := T) (M := M) (K_avg := K_avg) D g (∇ f) K_loc hKavg (etaSched η) β_fn
        gammaSched x₀ xStar η t) ∧
    (∫ S, ‖bxAvg g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t - xStar‖ ^ 2
        ∂sampleMeasure T M K_avg D ≤
      (M : ℝ)⁻¹ * ∑ i : Fin M,
        ∫ S, ‖bxIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t i - xStar‖ ^ 2
          ∂sampleMeasure T M K_avg D ∧
    (M : ℝ)⁻¹ * ∑ i : Fin M,
        ∫ S, ‖bxIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t i - xStar‖ ^ 2
          ∂sampleMeasure T M K_avg D ≤
      tildeDSq (T := T) (M := M) (K_avg := K_avg) D g (∇ f) K_loc hKavg (etaSched η) β_fn
        gammaSched x₀ xStar η t) := by
  set μ := sampleMeasure T M K_avg D
  have hrun := memLp_localMixVRRun (T := T) (M := M) (K_avg := K_avg) (D := D)
    hg_meas hLip hg0 K_loc hKavg (etaSched η) β_fn gammaSched (t - 1)
  have h2 := lemma_dist_alpha hM hL hconv hf hLipF hmin hg_meas hLip hg0 K_loc hKavg hη
    (α := 2) le_rfl hηL β_fn ht1 htT
  have hD_eq :
      (2 / (2 - 1 : ℝ)) * ‖x₀ - xStar‖ ^ 2 +
        (2 ^ 2 / (2 - 1 : ℝ)) * η ^ 2 * (t : ℝ) *
          ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 t,
            (k : ℝ) ^ 2 *
              ∫ S, ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i‖ ^ 2 ∂μ) =
        tildeDSq (T := T) (M := M) (K_avg := K_avg) D g (∇ f) K_loc hKavg (etaSched η) β_fn
          gammaSched x₀ xStar η t := by
    rw [tildeDSq_eq_add]; ring
  have hx_int : ∀ i : Fin M, Integrable (fun S =>
      ‖xIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t i - xStar‖ ^ 2) μ := fun i =>
    ((hrun.1 i).sub (memLp_const _)).integrable_norm_pow (by norm_num)
  have hbx_int : ∀ i : Fin M, Integrable (fun S =>
      ‖bxIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t i - xStar‖ ^ 2) μ := fun i =>
    ((hrun.2.1 i).sub (memLp_const _)).integrable_norm_pow (by norm_num)
  have hxAvg_int : Integrable (fun S =>
      ‖xAvg g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t - xStar‖ ^ 2) μ :=
    (((memLp_finsetSum Finset.univ fun i _ => hrun.1 i).const_smul _).sub
      (memLp_const _)).integrable_norm_pow (by norm_num)
  have hbxAvg_int : Integrable (fun S =>
      ‖bxAvg g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t - xStar‖ ^ 2) μ :=
    (((memLp_finsetSum Finset.univ fun i _ => hrun.2.1 i).const_smul _).sub
      (memLp_const _)).integrable_norm_pow (by norm_num)
  refine ⟨⟨?_, hD_eq ▸ h2.1⟩, ⟨?_, hD_eq ▸ h2.2⟩⟩
  · rw [← integral_finsetSum _ fun i _ => hx_int i, ← integral_const_mul]
    exact integral_mono hxAvg_int
      ((integrable_finsetSum Finset.univ fun i _ => hx_int i).const_mul _)
      fun S => (lemma_dist_x_pathwise hM g hL hconv hf hLipF hmin K_loc hKavg hη hηL β_fn x₀ S
        ht1 htT).1
  · rw [← integral_finsetSum _ fun i _ => hbx_int i, ← integral_const_mul]
    exact integral_mono hbxAvg_int
      ((integrable_finsetSum Finset.univ fun i _ => hbx_int i).const_mul _)
      fun S => (lemma_dist_bx_pathwise hM g hL hconv hf hLipF hmin K_loc hKavg hη hηL β_fn x₀ S
        ht1 htT).1

/-- **Expectation form of repaired Lemma D.3 (`lem:diff`, `main.tex:1001-1008`)**
(parameterized by `α ≥ 2`, with `α = 2` giving the exact `tildeDSq` bound). -/
theorem lemma_diff_alpha {T M K_avg : ℕ} (hM : 0 < M) {D : Measure Z} [IsProbabilityMeasure D]
    {g : E → Z → E} {f : E → ℝ} {L : ℝ≥0} {x₀ xStar : E}
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ Set.univ f) (hf : Differentiable ℝ f)
    (hLipF : LipschitzWith L (∇ f)) (hmin : ∀ y, f xStar ≤ f y)
    (hg_meas : Measurable (Function.uncurry g))
    (hLip : ∀ z, LipschitzWith L (fun x => g x z))
    (hg0 : MemLp (fun z => g x₀ z) 2 D)
    (K_loc : ℕ) (hKavg : 0 < K_avg) {η α : ℝ} (hη : 0 < η) (hα : 2 ≤ α)
    (hηL : ∀ k : ℕ, 1 ≤ k → k < T → η ≤ 1 / (2 * (L : ℝ) * (k : ℝ)))
    (β_fn : ℕ → ℝ) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    (M : ℝ)⁻¹ * ∑ i : Fin M,
        ∫ S, ‖bxIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t i -
              bxAvg g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t‖ ^ 2
          ∂sampleMeasure T M K_avg D ≤
      4 * (K_loc : ℝ) ^ 2 *
        ((α / (α - 1)) * ‖x₀ - xStar‖ ^ 2 +
          (α ^ 2 / (α - 1)) * η ^ 2 * (t : ℝ) *
            ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 t,
              (k : ℝ) ^ 2 *
                ∫ S, ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i‖ ^ 2
                  ∂sampleMeasure T M K_avg D)) / (t : ℝ) ^ 2 := by
  set μ := sampleMeasure T M K_avg D
  have hrun := memLp_localMixVRRun (T := T) (M := M) (K_avg := K_avg) (D := D)
    hg_meas hLip hg0 K_loc hKavg (etaSched η) β_fn gammaSched (t - 1)
  have hbxAvg_lp : MemLp (fun S => bxAvg g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t) 2 μ :=
    (memLp_finsetSum Finset.univ fun j _ => hrun.2.1 j).const_smul _
  have hdiff_int : ∀ i : Fin M, Integrable (fun S =>
      ‖bxIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t i -
        bxAvg g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t‖ ^ 2) μ := fun i =>
    ((hrun.2.1 i).sub hbxAvg_lp).integrable_norm_pow (by norm_num)
  have heps_int : ∀ (i : Fin M) (k : ℕ), Integrable (fun S =>
      (k : ℝ) ^ 2 * ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i‖ ^ 2) μ :=
    fun i k => ((memLp_iter_quantities (T := T) (M := M) (K_avg := K_avg) (D := D)
      hg_meas hLip hLipF hg0 K_loc hKavg (etaSched η) β_fn gammaSched k i).2.1.integrable_norm_pow
      (by norm_num)).const_mul _
  set Bpath : SampleSpace T M K_avg Z → ℝ := fun S =>
    (α / (α - 1)) * ‖x₀ - xStar‖ ^ 2 +
      (α ^ 2 / (α - 1)) * η ^ 2 * (t : ℝ) *
        ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 t,
          (k : ℝ) ^ 2 *
            ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i‖ ^ 2)
  have hB_int : Integrable Bpath μ :=
    (integrable_const _).add
      (((integrable_finsetSum Finset.univ fun i _ =>
        integrable_finsetSum _ fun k _ => heps_int i k).const_mul _).const_mul _)
  have hB_eval :
      ∫ S, Bpath S ∂μ =
        (α / (α - 1)) * ‖x₀ - xStar‖ ^ 2 +
          (α ^ 2 / (α - 1)) * η ^ 2 * (t : ℝ) *
            ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 t,
              (k : ℝ) ^ 2 *
                ∫ S, ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i‖ ^ 2
                  ∂μ) := by
    simp only [Bpath]
    rw [integral_add (integrable_const _)
      (((integrable_finsetSum Finset.univ fun i _ =>
        integrable_finsetSum _ fun k _ => heps_int i k).const_mul _).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => heps_int i k]
    congr 3
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun k _ => heps_int i k]
    refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
  have hlhs :
      (M : ℝ)⁻¹ * ∑ i : Fin M,
          ∫ S, ‖bxIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t i -
                bxAvg g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t‖ ^ 2 ∂μ =
        ∫ S, ((M : ℝ)⁻¹ * ∑ i : Fin M,
          ‖bxIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t i -
            bxAvg g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t‖ ^ 2) ∂μ := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hdiff_int i]
  rw [hlhs, ← hB_eval, show 4 * (K_loc : ℝ) ^ 2 * (∫ S, Bpath S ∂μ) / (t : ℝ) ^ 2 =
      ∫ S, (4 * (K_loc : ℝ) ^ 2 * Bpath S / (t : ℝ) ^ 2) ∂μ by
    rw [show (fun S => 4 * (K_loc : ℝ) ^ 2 * Bpath S / (t : ℝ) ^ 2) =
      fun S => (4 * (K_loc : ℝ) ^ 2 / (t : ℝ) ^ 2) * Bpath S by ext S; ring,
      integral_const_mul]; ring]
  refine integral_mono ((integrable_finsetSum Finset.univ fun i _ => hdiff_int i).const_mul _)
    ((hB_int.const_mul _).div_const _) fun S => ?_
  have hα1 : 0 < α - 1 := by linarith
  have hB0 : 0 ≤ Bpath S :=
    add_nonneg (by positivity)
      (mul_nonneg (by positivity) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          mul_nonneg (sq_nonneg _) (sq_nonneg _))))
  refine avg_norm_sq_bxIter_sub_bxAvg_le hM g K_loc hKavg (etaSched η) β_fn x₀ xStar S ht1 htT
    hB0 fun τ hτ1 hτt => ?_
  have hdist := lemma_dist_x_pathwise_alpha hM g hL hconv hf hLipF hmin K_loc hKavg hη hα hηL
    β_fn x₀ S hτ1 (hτt.trans htT)
  refine hdist.trans ?_
  have hτtR : (τ : ℝ) ≤ (t : ℝ) := Nat.cast_le.2 hτt
  have hsum_le :
      ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 τ,
          (k : ℝ) ^ 2 *
            ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i‖ ^ 2) ≤
        (M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 t,
          (k : ℝ) ^ 2 *
            ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hτt)
        fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)
  have hsum_nn :
      0 ≤ (M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 τ,
        (k : ℝ) ^ 2 *
          ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i‖ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (sq_nonneg _) (sq_nonneg _))
  simp only [Bpath]
  gcongr

/-- **Expectation form of repaired Lemma D.3 (`lem:diff`, `main.tex:1001-1008`)**:
under the sharp step-size condition `η ≤ 1 / (2 L T)`, for any `1 ≤ t ≤ T`:
`(1 / M) ∑_i E‖x̄_t^(i) - x̄_t‖² ≤ 4 K_loc² D̃_t² / t²`. -/
theorem lemma_diff {T M K_avg : ℕ} (hM : 0 < M) {D : Measure Z} [IsProbabilityMeasure D]
    {g : E → Z → E} {f : E → ℝ} {L : ℝ≥0} {x₀ xStar : E}
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ Set.univ f) (hf : Differentiable ℝ f)
    (hLipF : LipschitzWith L (∇ f)) (hmin : ∀ y, f xStar ≤ f y)
    (hg_meas : Measurable (Function.uncurry g))
    (hLip : ∀ z, LipschitzWith L (fun x => g x z))
    (hg0 : MemLp (fun z => g x₀ z) 2 D)
    (K_loc : ℕ) (hKavg : 0 < K_avg) {η : ℝ} (hη : 0 < η)
    (hηL : ∀ k : ℕ, 1 ≤ k → k < T → η ≤ 1 / (2 * (L : ℝ) * (k : ℝ)))
    (β_fn : ℕ → ℝ) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    (M : ℝ)⁻¹ * ∑ i : Fin M,
        ∫ S, ‖bxIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t i -
              bxAvg g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t‖ ^ 2
          ∂sampleMeasure T M K_avg D ≤
      4 * (K_loc : ℝ) ^ 2 *
        tildeDSq (T := T) (M := M) (K_avg := K_avg) D g (∇ f) K_loc hKavg (etaSched η) β_fn
          gammaSched x₀ xStar η t / (t : ℝ) ^ 2 := by
  have h := lemma_diff_alpha hM hL hconv hf hLipF hmin hg_meas hLip hg0 K_loc hKavg hη
    (α := 2) le_rfl hηL β_fn ht1 htT
  convert h using 1
  rw [tildeDSq_eq_add]
  ring

/-- Tight expectation form of **Lemma F.1 (`lem:reg-mu`)**:
under `0 < η ≤ 1 / (2 L T)`,
`E[Δ_T] ≤ (1 / M) ∑_i E[Δ_T^(i)] ≤ 2 D_1² / (η T²) + (6 η / (T M)) ∑_i ∑_{τ=1}^T τ² E‖ε_τ^(i)‖²`. -/
theorem lemma_regret_bound_tight {T M K_avg : ℕ} (hT : 1 ≤ T) (hM : 0 < M) {D : Measure Z}
    [IsProbabilityMeasure D] {g : E → Z → E} {f : E → ℝ} {L : ℝ≥0} {x₀ xStar : E}
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ Set.univ f) (hf : Differentiable ℝ f)
    (hLipF : LipschitzWith L (∇ f)) (hmin : ∀ y, f xStar ≤ f y)
    (hg_meas : Measurable (Function.uncurry g))
    (hLip : ∀ z, LipschitzWith L (fun x => g x z))
    (hg0 : MemLp (fun z => g x₀ z) 2 D)
    (K_loc : ℕ) (hKavg : 0 < K_avg) {η : ℝ} (hη : 0 < η)
    (hηL : η ≤ 1 / (2 * (L : ℝ) * (T : ℝ))) (β_fn : ℕ → ℝ) :
    ∫ S, deltaGlobal g f xStar K_loc hKavg (etaSched η) β_fn gammaSched x₀ S T
        ∂sampleMeasure T M K_avg D ≤
      (M : ℝ)⁻¹ * ∑ i : Fin M,
        ∫ S, deltaIter g f xStar K_loc hKavg (etaSched η) β_fn gammaSched x₀ S T i
          ∂sampleMeasure T M K_avg D ∧
    (M : ℝ)⁻¹ * ∑ i : Fin M,
        ∫ S, deltaIter g f xStar K_loc hKavg (etaSched η) β_fn gammaSched x₀ S T i
          ∂sampleMeasure T M K_avg D ≤
      2 * ‖x₀ - xStar‖ ^ 2 / (η * (T : ℝ) ^ 2) +
        6 * η / ((T : ℝ) * (M : ℝ)) * ∑ i : Fin M, ∑ τ ∈ Finset.Icc 1 T,
          (τ : ℝ) ^ 2 *
            ∫ S, ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i‖ ^ 2
              ∂sampleMeasure T M K_avg D := by
  set μ := sampleMeasure T M K_avg D
  have hrun := memLp_localMixVRRun (T := T) (M := M) (K_avg := K_avg) (D := D)
    hg_meas hLip hg0 K_loc hKavg (etaSched η) β_fn gammaSched (T - 1)
  have hbxAvg_lp : MemLp (fun S => bxAvg g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S T) 2 μ :=
    (memLp_finsetSum Finset.univ fun i _ => hrun.2.1 i).const_smul _
  have hdg_int : Integrable (fun S =>
      deltaGlobal g f xStar K_loc hKavg (etaSched η) β_fn gammaSched x₀ S T) μ :=
    integrable_gap_of_memLp hf hLipF hmin hbxAvg_lp
  have hdi_int : ∀ i : Fin M, Integrable (fun S =>
      deltaIter g f xStar K_loc hKavg (etaSched η) β_fn gammaSched x₀ S T i) μ := fun i =>
    integrable_gap_of_memLp hf hLipF hmin
      (memLp_iter_quantities (T := T) (M := M) (K_avg := K_avg) (D := D)
        hg_meas hLip hLipF hg0 K_loc hKavg (etaSched η) β_fn gammaSched T i).1
  have heps_int : ∀ (i : Fin M) (τ : ℕ), Integrable (fun S =>
      (τ : ℝ) ^ 2 * ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i‖ ^ 2) μ :=
    fun i τ => ((memLp_iter_quantities (T := T) (M := M) (K_avg := K_avg) (D := D)
      hg_meas hLip hLipF hg0 K_loc hKavg (etaSched η) β_fn gammaSched τ i).2.1.integrable_norm_pow
      (by norm_num)).const_mul _
  constructor
  · rw [← integral_finsetSum _ fun i _ => hdi_int i, ← integral_const_mul]
    exact integral_mono hdg_int
      ((integrable_finsetSum Finset.univ fun i _ => hdi_int i).const_mul _)
      fun S => (lemma_regret_bound_pathwise_tight hT hM g hL hconv hf hLipF hmin K_loc hKavg hη
        hηL β_fn x₀ S).1
  · have hlhs : (M : ℝ)⁻¹ * ∑ i : Fin M,
        ∫ S, deltaIter g f xStar K_loc hKavg (etaSched η) β_fn gammaSched x₀ S T i ∂μ =
        ∫ S, ((M : ℝ)⁻¹ * ∑ i : Fin M,
          deltaIter g f xStar K_loc hKavg (etaSched η) β_fn gammaSched x₀ S T i) ∂μ := by
      rw [integral_const_mul, integral_finsetSum _ fun i _ => hdi_int i]
    have hrhs_int : Integrable (fun S =>
        2 * ‖x₀ - xStar‖ ^ 2 / (η * (T : ℝ) ^ 2) +
          6 * η / ((T : ℝ) * (M : ℝ)) * ∑ i : Fin M, ∑ τ ∈ Finset.Icc 1 T,
            (τ : ℝ) ^ 2 *
              ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i‖ ^ 2) μ :=
      (integrable_const _).add
        ((integrable_finsetSum Finset.univ fun i _ =>
          integrable_finsetSum _ fun τ _ => heps_int i τ).const_mul _)
    have hrhs_eq :
        ∫ S, (2 * ‖x₀ - xStar‖ ^ 2 / (η * (T : ℝ) ^ 2) +
            6 * η / ((T : ℝ) * (M : ℝ)) * ∑ i : Fin M, ∑ τ ∈ Finset.Icc 1 T,
              (τ : ℝ) ^ 2 *
                ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i‖ ^ 2) ∂μ =
          2 * ‖x₀ - xStar‖ ^ 2 / (η * (T : ℝ) ^ 2) +
            6 * η / ((T : ℝ) * (M : ℝ)) * ∑ i : Fin M, ∑ τ ∈ Finset.Icc 1 T,
              (τ : ℝ) ^ 2 *
                ∫ S, ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i‖ ^ 2
                  ∂μ := by
      rw [integral_add (integrable_const _)
        ((integrable_finsetSum Finset.univ fun i _ =>
          integrable_finsetSum _ fun τ _ => heps_int i τ).const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul,
        integral_finsetSum _ fun i _ => integrable_finsetSum _ fun τ _ => heps_int i τ]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun τ _ => heps_int i τ]
      refine Finset.sum_congr rfl fun τ _ => integral_const_mul _ _
    rw [hlhs, ← hrhs_eq]
    exact integral_mono ((integrable_finsetSum Finset.univ fun i _ => hdi_int i).const_mul _)
      hrhs_int fun S =>
      (lemma_regret_bound_pathwise_tight hT hM g hL hconv hf hLipF hmin K_loc hKavg hη hηL
        β_fn x₀ S).2

/-- **Expectation form of Lemma F.1 (`lem:reg-mu`, `main.tex:1231-1238`)**:
under `0 < η ≤ 1 / (8 L T)`,
`E[Δ_T] ≤ (1 / M) ∑_i E[Δ_T^(i)] ≤
  4 D_1² / (η T²) + (12 η / (T M)) ∑_i ∑_{τ=1}^T τ² E‖ε_τ^(i)‖²`. -/
theorem lemma_regret_bound {T M K_avg : ℕ} (hT : 1 ≤ T) (hM : 0 < M) {D : Measure Z}
    [IsProbabilityMeasure D] {g : E → Z → E} {f : E → ℝ} {L : ℝ≥0} {x₀ xStar : E}
    (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ Set.univ f) (hf : Differentiable ℝ f)
    (hLipF : LipschitzWith L (∇ f)) (hmin : ∀ y, f xStar ≤ f y)
    (hg_meas : Measurable (Function.uncurry g))
    (hLip : ∀ z, LipschitzWith L (fun x => g x z))
    (hg0 : MemLp (fun z => g x₀ z) 2 D)
    (K_loc : ℕ) (hKavg : 0 < K_avg) {η : ℝ} (hη : 0 < η)
    (hηL : η ≤ 1 / (8 * (L : ℝ) * (T : ℝ))) (β_fn : ℕ → ℝ) :
    ∫ S, deltaGlobal g f xStar K_loc hKavg (etaSched η) β_fn gammaSched x₀ S T
        ∂sampleMeasure T M K_avg D ≤
      (M : ℝ)⁻¹ * ∑ i : Fin M,
        ∫ S, deltaIter g f xStar K_loc hKavg (etaSched η) β_fn gammaSched x₀ S T i
          ∂sampleMeasure T M K_avg D ∧
    (M : ℝ)⁻¹ * ∑ i : Fin M,
        ∫ S, deltaIter g f xStar K_loc hKavg (etaSched η) β_fn gammaSched x₀ S T i
          ∂sampleMeasure T M K_avg D ≤
      4 * ‖x₀ - xStar‖ ^ 2 / (η * (T : ℝ) ^ 2) +
        12 * η / ((T : ℝ) * (M : ℝ)) * ∑ i : Fin M, ∑ τ ∈ Finset.Icc 1 T,
          (τ : ℝ) ^ 2 *
            ∫ S, ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i‖ ^ 2
              ∂sampleMeasure T M K_avg D := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hη2 : η ≤ 1 / (2 * (L : ℝ) * (T : ℝ)) := by
    refine hηL.trans ?_
    have h2 : 2 * (L : ℝ) * (T : ℝ) ≤ 8 * (L : ℝ) * (T : ℝ) := by nlinarith
    exact one_div_le_one_div_of_le (by positivity) h2
  have ⟨h1, h2⟩ := lemma_regret_bound_tight hT hM hL hconv hf hLipF hmin hg_meas hLip hg0
    K_loc hKavg hη hη2 β_fn
  refine ⟨h1, h2.trans ?_⟩
  have hD_nn : 0 ≤ ‖x₀ - xStar‖ ^ 2 / (η * (T : ℝ) ^ 2) := by positivity
  have hE_nn : 0 ≤ η / ((T : ℝ) * (M : ℝ)) * ∑ i : Fin M, ∑ τ ∈ Finset.Icc 1 T,
      (τ : ℝ) ^ 2 *
        ∫ S, ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i‖ ^ 2
          ∂sampleMeasure T M K_avg D :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
  have hre1 : 2 * ‖x₀ - xStar‖ ^ 2 / (η * (T : ℝ) ^ 2) =
      2 * (‖x₀ - xStar‖ ^ 2 / (η * (T : ℝ) ^ 2)) := by ring
  have hre2 : 4 * ‖x₀ - xStar‖ ^ 2 / (η * (T : ℝ) ^ 2) =
      4 * (‖x₀ - xStar‖ ^ 2 / (η * (T : ℝ) ^ 2)) := by ring
  have hre3 : 6 * η / ((T : ℝ) * (M : ℝ)) * ∑ i : Fin M, ∑ τ ∈ Finset.Icc 1 T,
      (τ : ℝ) ^ 2 *
        ∫ S, ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i‖ ^ 2
          ∂sampleMeasure T M K_avg D =
      6 * (η / ((T : ℝ) * (M : ℝ)) * ∑ i : Fin M, ∑ τ ∈ Finset.Icc 1 T,
        (τ : ℝ) ^ 2 *
          ∫ S, ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i‖ ^ 2
            ∂sampleMeasure T M K_avg D) := by ring
  have hre4 : 12 * η / ((T : ℝ) * (M : ℝ)) * ∑ i : Fin M, ∑ τ ∈ Finset.Icc 1 T,
      (τ : ℝ) ^ 2 *
        ∫ S, ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i‖ ^ 2
          ∂sampleMeasure T M K_avg D =
      12 * (η / ((T : ℝ) * (M : ℝ)) * ∑ i : Fin M, ∑ τ ∈ Finset.Icc 1 T,
        (τ : ℝ) ^ 2 *
          ∫ S, ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i‖ ^ 2
            ∂sampleMeasure T M K_avg D) := by ring
  linarith

end ExpectationBounds

end Papers.arxiv_2606_01128
