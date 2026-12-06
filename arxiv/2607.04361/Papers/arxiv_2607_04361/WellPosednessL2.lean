module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstic, "Approximate Feedback
   Linearization for a Nonlinear Hyperbolic PDE Class -- Part I: Volterra Truncation",
   arXiv:2607.04361 (v1), https://arxiv.org/abs/2607.04361. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_04361.L2Operators
public import Papers.arxiv_2607_04361.TransportSystem
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Closed-Loop Well-Posedness in $L^2(0, 1)$

This module establishes local well-posedness, arbitrary-horizon uniqueness in closed $L^2(0, 1)$
balls, time-concatenation, the maximal $L^2$ canonical mild solution on $[0, T_{\max})$, and
the $L^2$ continuation criterion inside a ball for the truncated Volterra backstepping closed-loop
system under standard Lean axioms.

## Main declarations

* `Papers.arxiv-2607.04361.local_wellposed_l2_on`,
  `Papers.arxiv-2607.04361.exists_local_mildSol_l2`: local existence,
  `=ᵐ[unitIntervalMeasure]` uniqueness on $[0, \tau]$, and explicit lower bound `tauLowerBoundL2`.
* `Papers.arxiv-2607.04361.unique_l2CanonicalMildSolOn_of_le_R`: arbitrary-horizon a.e. uniqueness
  inside $\overline{B}_R^{(2)}$ on $[0, T]$.
* `Papers.arxiv-2607.04361.AdmissibleHorizonL2`, `Papers.arxiv-2607.04361.tmaxL2`,
  `Papers.arxiv-2607.04361.maximalMildSolL2`, `Papers.arxiv-2607.04361.tmaxL2_pos`,
  `Papers.arxiv-2607.04361.maximalMildSolL2_isL2CanonicalMildSolIio`,
  `Papers.arxiv-2607.04361.maximalMildSolL2_l2Norm_le`: maximal $L^2$ canonical mild solution on
  $[0, T_{\max})$.
* `Papers.arxiv-2607.04361.tmaxL2_eq_top_of_bound_lt`: $L^2$ continuation criterion inside a
  ball (Lemma 12 part 2).

## Source correspondence

Formalizes Section 10 (`sec:L2`) of `arXiv:2607.04361v1`:
* Lemma 12 (`lem:wellposedL2`, `eq:tau_lb_L2`, `eq:selfmapL2`, `eq:X2def`):
  `local_wellposed_l2_on`, `exists_local_mildSol_l2`, `unique_l2CanonicalMildSolOn_of_le_R`,
  `AdmissibleHorizonL2`, `tmaxL2`, `maximalMildSolL2`, `tmaxL2_pos`,
  `maximalMildSolL2_isL2CanonicalMildSolIio`, `maximalMildSolL2_l2Norm_le`,
  `tmaxL2_eq_top_of_bound_lt`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter Finset
open scoped ENNReal Topology

namespace Papers.arxiv_2607_04361

/-! ## Section 1: Measurability, Integrability, and $L^2(0, 1)$ Mild-Operator Estimates -/

private lemma ae_mem_unitInterval :
    ∀ᵐ x ∂unitIntervalMeasure, x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [unitIntervalMeasure_def]
  exact self_mem_ae_restrict measurableSet_Icc

private lemma l2Norm_congr_ae {u₁ u₂ : ℝ → ℝ} (h : u₁ =ᵐ[unitIntervalMeasure] u₂) :
    l2Norm u₁ = l2Norm u₂ := by
  rw [l2Norm_def, l2Norm_def, eLpNorm_congr_ae h]

private lemma l2Norm_le_of_ae_bound {u : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hu : MemL201 u)
    (h : ∀ᵐ x ∂unitIntervalMeasure, |u x| ≤ M) :
    l2Norm u ≤ M := by
  have hinf : MemLinf01 u := by
    rw [memLinf01_def]
    refine memLp_top_of_bound ((memL201_def u).mp hu).aestronglyMeasurable M ?_
    filter_upwards [h] with x hx
    rwa [Real.norm_eq_abs]
  exact (l2Norm_le_linfNorm hinf).trans (linfNorm_le_of_ae_bound hM h)

private lemma ae_eq_of_l2Norm_sub_eq_zero {u₁ u₂ : ℝ → ℝ}
    (hu₁ : MemL201 u₁) (hu₂ : MemL201 u₂) (h0 : l2Norm (u₁ - u₂) = 0) :
    u₁ =ᵐ[unitIntervalMeasure] u₂ := by
  have hsub : MemLp (u₁ - u₂) 2 unitIntervalMeasure := (memL201_def _).mp (hu₁.sub hu₂)
  have hnorm : ‖hsub.toLp (u₁ - u₂)‖ = 0 := by rw [Lp.norm_toLp, ← l2Norm_def]; exact h0
  have hlp0 : hsub.toLp (u₁ - u₂) = 0 := norm_eq_zero.mp hnorm
  have hae : u₁ - u₂ =ᵐ[unitIntervalMeasure] (0 : ℝ → ℝ) :=
    hsub.coeFn_toLp.symm.trans (hlp0 ▸ Lp.coeFn_zero ℝ 2 unitIntervalMeasure)
  filter_upwards [hae] with x hx
  exact sub_eq_zero.mp hx

private lemma measurable_volterraTerm_comp {n : ℕ} {g : ℝ → (Fin n → ℝ) → ℝ}
    (hg : Measurable (Function.uncurry g)) {v : ℝ → ℝ → ℝ}
    (hv_meas : Measurable (Function.uncurry v)) :
    Measurable fun p : ℝ × ℝ ↦ volterraTerm n g (v p.1) p.2 := by
  set S : Set ((ℝ × ℝ) × (Fin n → ℝ)) := {q | q.2 ∈ simplex n q.1.2}
  have hS : MeasurableSet S := by
    have h1 : IsClosed {q : (ℝ × ℝ) × (Fin n → ℝ) | ∀ i, q.2 i ∈ Set.Icc 0 q.1.2} := by
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun i ↦ ?_
      have hEq : {q : (ℝ × ℝ) × (Fin n → ℝ) | q.2 i ∈ Set.Icc 0 q.1.2} =
          {q : (ℝ × ℝ) × (Fin n → ℝ) | (0 : ℝ) ≤ q.2 i} ∩ {q | q.2 i ≤ q.1.2} := by
        ext q; simp [Set.mem_Icc]
      rw [hEq]
      exact (isClosed_le continuous_const ((continuous_apply i).comp continuous_snd)).inter
        (isClosed_le ((continuous_apply i).comp continuous_snd)
          (continuous_snd.comp continuous_fst))
    have h2 : IsClosed {q : (ℝ × ℝ) × (Fin n → ℝ) |
        ∀ i j : Fin n, i ≤ j → q.2 j ≤ q.2 i} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
        isClosed_le ((continuous_apply j).comp continuous_snd)
          ((continuous_apply i).comp continuous_snd)
    exact (h1.inter h2).measurableSet
  have hEq : (fun p : ℝ × ℝ ↦ volterraTerm n g (v p.1) p.2) = fun p ↦
      ∫ ξ, S.indicator (fun q ↦ g q.1.2 q.2 * tensorProd n (v q.1.1) q.2) (p, ξ) := by
    ext p
    rw [volterraTerm_apply, ← integral_indicator (measurableSet_simplex n p.2)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    by_cases hξ : ξ ∈ simplex n p.2
    · have hq : (p, ξ) ∈ S := hξ
      rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hq]
    · have hq : (p, ξ) ∉ S := hξ
      rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hq]
  rw [hEq]
  have hg_meas : Measurable fun q : (ℝ × ℝ) × (Fin n → ℝ) ↦ g q.1.2 q.2 :=
    hg.comp ((continuous_snd.comp continuous_fst).measurable.prodMk measurable_snd)
  have htp : Measurable fun q : (ℝ × ℝ) × (Fin n → ℝ) ↦
      tensorProd n (v q.1.1) q.2 := by
    simp_rw [tensorProd_apply]
    refine Finset.measurable_prod _ fun i _ ↦ ?_
    exact hv_meas.comp ((continuous_fst.comp continuous_fst).measurable.prodMk
      ((measurable_pi_apply i : Measurable fun ξ : Fin n → ℝ ↦ ξ i).comp measurable_snd))
  have hind : Measurable (Function.uncurry fun (p : ℝ × ℝ) (ξ : Fin n → ℝ) ↦
      S.indicator (fun q ↦ g q.1.2 q.2 * tensorProd n (v q.1.1) q.2) (p, ξ)) :=
    (hg_meas.mul htp).indicator hS
  exact hind.stronglyMeasurable.integral_prod_right.measurable

private lemma measurable_plantF_comp {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) {v : ℝ → ℝ → ℝ} (hv_meas : Measurable (Function.uncurry v)) :
    Measurable fun p : ℝ × ℝ ↦ plantF f (v p.1) p.2 := by
  have hterm : ∀ n : ℕ, Measurable fun p : ℝ × ℝ ↦
      volterraTerm (n + 2) (f (n + 2)) (v p.1) p.2 :=
    fun n ↦ measurable_volterraTerm_comp (hf.measurable_uncurry (n + 2)) hv_meas
  have hEq : (fun p : ℝ × ℝ ↦ plantF f (v p.1) p.2) =
      fun p ↦ ∑' n : ℕ, volterraTerm (n + 2) (f (n + 2)) (v p.1) p.2 := by
    ext p; rw [plantF_def]
  rw [hEq]
  exact Measurable.tsum hterm

private lemma measurable_truncVolterraK_comp {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) (N : ℕ) {v : ℝ → ℝ → ℝ}
    (hv_meas : Measurable (Function.uncurry v)) :
    Measurable fun p : ℝ × ℝ ↦ truncVolterraK f N (v p.1) p.2 := by
  have hEq : (fun p : ℝ × ℝ ↦ truncVolterraK f N (v p.1) p.2) =
      fun p ↦ ∑ n ∈ Finset.Icc 2 N, volterraTerm n (controllerKernel f n) (v p.1) p.2 := by
    ext p; rw [truncVolterraK_def]
  rw [hEq]
  exact Finset.measurable_sum _ fun n _ ↦
    measurable_volterraTerm_comp (measurable_controllerKernel hf n) hv_meas

private lemma measurable_Icc_shifted_int {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) {v : ℝ → ℝ → ℝ} (hv_meas : Measurable (Function.uncurry v))
    {lo hi : ℝ × ℝ → ℝ} (hlo : Measurable lo) (hhi : Measurable hi) :
    Measurable fun p : ℝ × ℝ ↦
      ∫ s in Set.Icc (lo p) (hi p), plantF f (v s) (p.2 + p.1 - s) := by
  have hF : Measurable fun p : ℝ × ℝ ↦ plantF f (v p.1) p.2 := measurable_plantF_comp hf hv_meas
  have hEq : (fun p : ℝ × ℝ ↦
      ∫ s in Set.Icc (lo p) (hi p), plantF f (v s) (p.2 + p.1 - s)) =
      fun p ↦ ∫ s, (if lo p ≤ s ∧ s ≤ hi p then plantF f (v s) (p.2 + p.1 - s) else 0) := by
    ext p
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    simp [Set.indicator, Set.mem_Icc]
  rw [hEq]
  have hcond : MeasurableSet {q : (ℝ × ℝ) × ℝ | lo q.1 ≤ q.2 ∧ q.2 ≤ hi q.1} :=
    (measurableSet_le (hlo.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hhi.comp measurable_fst))
  have harg : Measurable fun q : (ℝ × ℝ) × ℝ ↦
      plantF f (v q.2) (q.1.2 + q.1.1 - q.2) :=
    hF.comp (measurable_snd.prodMk
      (((measurable_snd.comp measurable_fst).add (measurable_fst.comp measurable_fst)).sub
        measurable_snd))
  have hite : Measurable (Function.uncurry fun (p : ℝ × ℝ) (s : ℝ) ↦
      if lo p ≤ s ∧ s ≤ hi p then plantF f (v s) (p.2 + p.1 - s) else 0) :=
    Measurable.ite hcond harg measurable_const
  exact hite.stronglyMeasurable.integral_prod_right.measurable

private lemma measurable_mildOp {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) (N : ℕ) {u0 : ℝ → ℝ} (hu0 : Measurable u0)
    {v : ℝ → ℝ → ℝ} (hv_meas : Measurable (Function.uncurry v)) :
    Measurable (Function.uncurry (mildOp f N u0 v)) := by
  have hKN : Measurable fun p : ℝ × ℝ ↦ truncVolterraK f N (v p.1) p.2 :=
    measurable_truncVolterraK_comp hf N hv_meas
  have hset : MeasurableSet {p : ℝ × ℝ | p.2 + p.1 ≤ 1} :=
    measurableSet_le (measurable_snd.add measurable_fst) measurable_const
  have hleft : Measurable fun p : ℝ × ℝ ↦
      u0 (p.2 + p.1) + ∫ s in Set.Icc 0 p.1, plantF f (v s) (p.2 + p.1 - s) :=
    (hu0.comp (measurable_snd.add measurable_fst)).add
      (measurable_Icc_shifted_int hf hv_meas measurable_const measurable_fst)
  have hright : Measurable fun p : ℝ × ℝ ↦
      truncVolterraK f N (v (p.1 - (1 - p.2))) 1 +
        ∫ s in Set.Icc (p.1 - (1 - p.2)) p.1, plantF f (v s) (p.2 + p.1 - s) := by
    have hshift : Measurable fun p : ℝ × ℝ ↦ p.1 - (1 - p.2) :=
      measurable_fst.sub (measurable_const.sub measurable_snd)
    exact (hKN.comp (hshift.prodMk measurable_const)).add
      (measurable_Icc_shifted_int hf hv_meas hshift measurable_fst)
  have hEq : Function.uncurry (mildOp f N u0 v) = fun p : ℝ × ℝ ↦
      if p.2 + p.1 ≤ 1 then
        u0 (p.2 + p.1) + ∫ s in Set.Icc 0 p.1, plantF f (v s) (p.2 + p.1 - s)
      else
        truncVolterraK f N (v (p.1 - (1 - p.2))) 1 +
          ∫ s in Set.Icc (p.1 - (1 - p.2)) p.1, plantF f (v s) (p.2 + p.1 - s) := by
    ext ⟨t, x⟩; rw [Function.uncurry_apply_pair, mildOp_def]
  rw [hEq]
  exact Measurable.ite hset hleft hright

private lemma plantF_slice_integrableOn_l2 {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ}
    {D_f rho_f R τ : ℝ} (hf : PlantAssump f D_f rho_f) (hR : R ∈ Set.Ico 0 rho_f)
    {u : ℝ → ℝ → ℝ}
    (hu_rep : ∃ v : ℝ → ℝ → ℝ, Measurable (Function.uncurry v) ∧
      ∀ s ∈ Set.Icc 0 τ, u s =ᵐ[unitIntervalMeasure] v s)
    (hu_mem : ∀ s ∈ Set.Icc 0 τ, MemL201 (u s)) (hu_bd : ∀ s ∈ Set.Icc 0 τ, l2Norm (u s) ≤ R)
    {a b t x : ℝ} (ha : 0 ≤ a) (hb : b ≤ t) (ht : t ≤ τ) (_hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hlo : 0 ≤ x + t - b) (hhi : x + t - a ≤ 1) :
    IntegrableOn (fun s ↦ plantF f (u s) (x + t - s)) (Set.Icc a b) volume := by
  obtain ⟨v, hv_meas, hv_ae⟩ := hu_rep
  have hm : Measurable fun s ↦ plantF f (v s) (x + t - s) :=
    (measurable_plantF_comp hf hv_meas).comp
      (measurable_id.prodMk (measurable_const.sub measurable_id))
  have hint_v : IntegrableOn (fun s ↦ plantF f (v s) (x + t - s)) (Set.Icc a b) volume := by
    refine Measure.integrableOn_of_bounded (isCompact_Icc.measure_lt_top.ne) hm.aestronglyMeasurable
      (M := plantBoundMF D_f rho_f R) ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall fun s hs ↦ ?_
    rw [Real.norm_eq_abs]
    have hs_τ : s ∈ Set.Icc 0 τ := ⟨ha.trans hs.1, (hs.2.trans hb).trans ht⟩
    have hz : x + t - s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [← plantF_congr_ae f (hv_ae s hs_τ) hz]
    exact abs_plantF_le_of_l2Norm hf hR (hu_mem s hs_τ) (hu_bd s hs_τ) hz
  refine hint_v.congr_fun (fun s hs ↦ ?_) measurableSet_Icc
  have hs_τ : s ∈ Set.Icc 0 τ := ⟨ha.trans hs.1, (hs.2.trans hb).trans ht⟩
  exact (plantF_congr_ae f (hv_ae s hs_τ) ⟨by linarith [hs.2], by linarith [hs.1]⟩).symm

private lemma rBar2_bounds {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f R : ℝ}
    (hf : PlantAssump f D_f rho_f)
    (hR : R ∈ Set.Ioo 0
      (rBar2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f)) :
    R ∈ Set.Ioo 0 (r2Star (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK) ∧
      R ∈ Set.Ioo 0 (rho_f / 2) ∧
      R ∈ Set.Ico 0 (1 / (Real.sqrt 2 * controllerCK D_f rho_f)) ∧
      R ∈ Set.Ico 0 (1 / controllerCK D_f rho_f) ∧
      R ∈ Set.Ico 0 rho_f := by
  have h2star : R ∈ Set.Ioo 0
      (r2Star (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK) :=
    ⟨hR.1, hR.2.trans_le (by rw [rBar2_def]; exact min_le_left _ _)⟩
  have hhalf : R ∈ Set.Ioo 0 (rho_f / 2) :=
    ⟨hR.1, hR.2.trans_le (by rw [rBar2_def]; exact min_le_right _ _)⟩
  have hIco2 : R ∈ Set.Ico 0 (1 / (Real.sqrt 2 * controllerCK D_f rho_f)) :=
    ⟨hR.1.le, h2star.2.trans (r2Star_lt_inv_sqrt_two_CK hf.controllerDK_pos hf.controllerCK_pos)⟩
  have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_two
  have hinv : 1 / (Real.sqrt 2 * controllerCK D_f rho_f) ≤ 1 / controllerCK D_f rho_f :=
    one_div_le_one_div_of_le hf.controllerCK_pos
      (le_mul_of_one_le_left hf.controllerCK_pos.le hsqrt2)
  exact ⟨h2star, hhalf, hIco2, ⟨hR.1.le, hIco2.2.trans_le hinv⟩,
    ⟨hR.1.le, by linarith [hf.rho_f_pos, hhalf.2]⟩⟩

private lemma mildOp_selfMap_l2 {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f R τ : ℝ}
    (hf : PlantAssump f D_f rho_f) {N : ℕ} (hN : 2 ≤ N)
    (hR : R ∈ Set.Ioo 0
      (rBar2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    (hτ1 : τ ≤ 1)
    {u0 u0' : ℝ → ℝ} (hu0 : MemL201 u0) (_hu0'_meas : Measurable u0')
    (hu0'_ae : u0' =ᵐ[unitIntervalMeasure] u0)
    (hτ_bd : Real.sqrt τ *
      (truncControllerBoundBKN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N R +
        plantBoundMF D_f rho_f R) ≤ R - l2Norm u0)
    {v : ℝ → ℝ → ℝ} (hv_meas : Measurable (Function.uncurry v))
    (hv_mem : ∀ s ∈ Set.Icc 0 τ, MemL201 (v s))
    (hv_bd : ∀ s ∈ Set.Icc 0 τ, l2Norm (v s) ≤ R)
    {t : ℝ} (ht : t ∈ Set.Icc 0 τ) :
    MemL201 (mildOp f N u0' v t) ∧ l2Norm (mildOp f N u0' v t) ≤ R := by
  obtain ⟨_, _, _, hR_Ico, hR_rho⟩ := rBar2_bounds hf hR
  set BKN := truncControllerBoundBKN (controllerDK D_f) (controllerCK D_f rho_f)
    controllerUpsilonK N R
  set MF := plantBoundMF D_f rho_f R
  have hBKN_nn : 0 ≤ BKN :=
    truncControllerBoundBKN_nonneg hf.controllerDK_pos.le hf.controllerCK_pos.le hR.1.le N
  have hMF_nn : 0 ≤ MF := (plantBoundMF_pos hf.D_f_pos ⟨hR.1, hR_rho.2⟩).le
  have hu0'_mem : MemL201 u0' :=
    (memL201_def u0').mpr (((memL201_def u0).mp hu0).ae_eq hu0'_ae.symm)
  have hu0'_norm : l2Norm u0' = l2Norm u0 := l2Norm_congr_ae hu0'_ae
  let b : ℝ → ℝ := fun s ↦ if s ∈ Set.Icc 0 τ then truncVolterraK f N (v s) 1 else 0
  have hb_meas : Measurable b :=
    Measurable.ite measurableSet_Icc
      ((measurable_truncVolterraK_comp hf N hv_meas).comp (measurable_id.prodMk measurable_const))
      measurable_const
  have hb_bd : ∀ s : ℝ, |b s| ≤ BKN := fun s ↦ by
    dsimp only [b]
    split_ifs with hs
    · exact abs_truncVolterraK_unit_le_of_l2Norm hf hR_Ico (hv_mem s hs) (hv_bd s hs) hN
    · rwa [abs_zero]
  have hb_mem : MemLinfIci0 b := by
    rw [memLinfIci0_def]
    exact memLp_top_of_bound hb_meas.aestronglyMeasurable BKN
      (Filter.Eventually.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact hb_bd s)
  let intF : ℝ → ℝ := fun x ↦
    if x + t ≤ 1 then ∫ s in Set.Icc 0 t, plantF f (v s) (x + t - s)
    else ∫ s in Set.Icc (t - (1 - x)) t, plantF f (v s) (x + t - s)
  have hintF_meas : Measurable intF := by
    have hset : MeasurableSet {x : ℝ | x + t ≤ 1} :=
      measurableSet_le (measurable_id.add measurable_const) measurable_const
    have h1 : Measurable fun x : ℝ ↦ ∫ s in Set.Icc 0 t, plantF f (v s) (x + t - s) :=
      (measurable_Icc_shifted_int hf hv_meas measurable_const measurable_fst).comp
        (measurable_const.prodMk measurable_id)
    have h2 : Measurable fun x : ℝ ↦
        ∫ s in Set.Icc (t - (1 - x)) t, plantF f (v s) (x + t - s) :=
      (measurable_Icc_shifted_int hf hv_meas
        (measurable_fst.sub (measurable_const.sub measurable_snd)) measurable_fst).comp
        (measurable_const.prodMk measurable_id)
    exact Measurable.ite hset h1 h2
  have hintF_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |intF x| ≤ t * MF := fun x hx ↦ by
    dsimp only [intF]
    split_ifs with hxt
    · have hint := plantF_slice_integrableOn_l2 hf hR_rho
        ⟨v, hv_meas, fun _ _ ↦ Filter.EventuallyEq.rfl⟩ hv_mem hv_bd le_rfl le_rfl ht.2 hx
        (by linarith [hx.1]) (by linarith [hxt])
      refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on hint.abs
        (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc
        fun s hs ↦ abs_plantF_le_of_l2Norm hf hR_rho (hv_mem s ⟨hs.1, hs.2.trans ht.2⟩)
          (hv_bd s ⟨hs.1, hs.2.trans ht.2⟩)
          ⟨by linarith [hx.1, hs.2], by linarith [hxt, hs.1]⟩).trans ?_)
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal ht.1]
    · have hgt : 1 < x + t := lt_of_not_ge hxt
      have ht_lo : 0 ≤ t - (1 - x) := by linarith
      have hint := plantF_slice_integrableOn_l2 hf hR_rho
        ⟨v, hv_meas, fun _ _ ↦ Filter.EventuallyEq.rfl⟩ hv_mem hv_bd ht_lo le_rfl ht.2 hx
        (by linarith [hx.1]) (by linarith)
      refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on hint.abs
        (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc
        fun s hs ↦ abs_plantF_le_of_l2Norm hf hR_rho
          (hv_mem s ⟨ht_lo.trans hs.1, hs.2.trans ht.2⟩)
          (hv_bd s ⟨ht_lo.trans hs.1, hs.2.trans ht.2⟩)
          ⟨by linarith [hx.1, hs.2], by linarith [hs.1]⟩).trans ?_)
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
        show t - (t - (1 - x)) = 1 - x by ring, ENNReal.toReal_ofReal (by linarith [hx.2])]
      exact mul_le_mul_of_nonneg_right (by linarith) hMF_nn
  have hintF_mem : MemL201 intF :=
    memL201_of_memLinf01 (memLinf01_of_forall_Icc hintF_meas.aestronglyMeasurable hintF_bd)
  have hintF_l2 : l2Norm intF ≤ t * MF :=
    l2Norm_le_of_forall_Icc (mul_nonneg ht.1 hMF_nn) hintF_mem hintF_bd
  have htr_mem : MemL201 (transportSol u0' b t) := memL201_transportSol hu0'_mem hb_mem ht.1
  have ht1 : t ≤ 1 := ht.2.trans hτ1
  have htr_sq : l2Norm (transportSol u0' b t) ^ 2 ≤ l2Norm u0 ^ 2 + t * BKN ^ 2 := by
    rw [l2Norm_sq_transportSol_eq hu0'_mem hb_mem ht.1, max_eq_right (sub_nonneg.mpr ht1),
      max_eq_left (sub_nonpos.mpr ht1)]
    refine add_le_add ?_ ?_
    · have hshift : (∫ x in Set.Icc 0 (1 - t), |u0' (x + t)| ^ 2) =
          ∫ y in Set.Icc t 1, |u0' y| ^ 2 := by
        rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
        have hind_eq : (fun x ↦ (Set.Icc 0 (1 - t)).indicator (fun x ↦ |u0' (x + t)| ^ 2) x) =
            fun x ↦ (Set.Icc t 1).indicator (fun z ↦ |u0' z| ^ 2) (x + t) := by
          ext x
          by_cases hx : x ∈ Set.Icc 0 (1 - t)
          · have hx' : x + t ∈ Set.Icc t 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
            rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
          · have hx' : x + t ∉ Set.Icc t 1 := fun h ↦ hx ⟨by linarith [h.1], by linarith [h.2]⟩
            rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
        rw [hind_eq, integral_add_right_eq_self]
      have hu0'_int : IntegrableOn (fun y ↦ |u0' y| ^ 2) (Set.Icc 0 1) volume := by
        have hlp : MemLp u0' 2 (volume.restrict (Set.Icc 0 1)) := by
          change MemLp u0' 2 unitIntervalMeasure
          exact (memL201_def u0').mp hu0'_mem
        simpa [IntegrableOn, sq_abs] using MemLp.integrable_sq hlp
      rw [hshift, ← hu0'_norm, l2Norm_sq_eq_integral hu0'_mem]
      exact setIntegral_mono_set hu0'_int (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall (Set.Icc_subset_Icc_left ht.1))
    · have hb2_int : IntegrableOn (fun s ↦ |b s| ^ 2) (Set.Icc 0 t) volume :=
        Measure.integrableOn_of_bounded (isCompact_Icc.measure_lt_top.ne)
          (continuous_abs.measurable.comp hb_meas |>.pow_const 2).aestronglyMeasurable
          (M := BKN ^ 2) (by
            rw [ae_restrict_iff' measurableSet_Icc]
            refine Filter.Eventually.of_forall fun s _ ↦ ?_
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hb_bd s) 2)
      refine (setIntegral_mono_on hb2_int
        (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc
        fun s _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hb_bd s) 2).trans_eq ?_
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal ht.1]
  have htr_le : l2Norm (transportSol u0' b t) ≤ l2Norm u0 + Real.sqrt t * BKN := by
    have hsq_le : l2Norm (transportSol u0' b t) ^ 2 ≤ (l2Norm u0 + Real.sqrt t * BKN) ^ 2 := by
      have hrt : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.1
      have hprod : 0 ≤ 2 * l2Norm u0 * (Real.sqrt t * BKN) :=
        mul_nonneg (mul_nonneg zero_le_two (l2Norm_nonneg u0))
          (mul_nonneg (Real.sqrt_nonneg t) hBKN_nn)
      have hexp : l2Norm u0 ^ 2 + t * BKN ^ 2 ≤ (l2Norm u0 + Real.sqrt t * BKN) ^ 2 := by
        calc
          l2Norm u0 ^ 2 + t * BKN ^ 2
            = l2Norm u0 ^ 2 + (Real.sqrt t * BKN) ^ 2 := by rw [mul_pow, hrt]
          _ ≤ l2Norm u0 ^ 2 + (Real.sqrt t * BKN) ^ 2 + 2 * l2Norm u0 * (Real.sqrt t * BKN) :=
              le_add_of_nonneg_right hprod
          _ = (l2Norm u0 + Real.sqrt t * BKN) ^ 2 := by ring
      exact htr_sq.trans hexp
    have hnn : 0 ≤ l2Norm u0 + Real.sqrt t * BKN :=
      add_nonneg (l2Norm_nonneg u0) (mul_nonneg (Real.sqrt_nonneg t) hBKN_nn)
    nlinarith [l2Norm_nonneg (transportSol u0' b t), hnn, hsq_le]
  have hae_eq : mildOp f N u0' v t =ᵐ[unitIntervalMeasure] transportSol u0' b t + intF := by
    rw [Filter.EventuallyEq, unitIntervalMeasure_def, ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    simp only [Pi.add_apply]
    by_cases hxt : x + t ≤ 1
    · rw [mildOp_of_le f N u0' v hxt, transportSol_of_le u0' b hxt]
      dsimp only [intF]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hxt h]
    · have hgt : 1 < x + t := lt_of_not_ge hxt
      have ht_lo : t - (1 - x) ∈ Set.Icc 0 τ := ⟨by linarith, by linarith [hx.2, ht.2]⟩
      rw [mildOp_of_gt f N u0' v hgt, transportSol_of_gt u0' b hgt]
      dsimp only [b, intF]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ht_lo h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hxt]
  have hmild_mem : MemL201 (mildOp f N u0' v t) :=
    (memL201_def _).mpr (((memL201_def _).mp (htr_mem.add hintF_mem)).ae_eq hae_eq.symm)
  refine ⟨hmild_mem, ?_⟩
  rw [l2Norm_congr_ae hae_eq]
  have hsqrt_le : Real.sqrt t ≤ Real.sqrt τ := Real.sqrt_le_sqrt ht.2
  have ht_le_sqrt : t ≤ Real.sqrt τ :=
    ht.2.trans (Real.le_sqrt_of_sq_le (by nlinarith [ht.1, ht.2]))
  calc
    l2Norm (transportSol u0' b t + intF)
      ≤ l2Norm (transportSol u0' b t) + l2Norm intF := l2Norm_add_le htr_mem hintF_mem
    _ ≤ (l2Norm u0 + Real.sqrt t * BKN) + t * MF := add_le_add htr_le hintF_l2
    _ ≤ l2Norm u0 + Real.sqrt τ * (BKN + MF) := by
          have h1 := mul_le_mul_of_nonneg_right hsqrt_le hBKN_nn
          have h2 := mul_le_mul_of_nonneg_right ht_le_sqrt hMF_nn
          linarith
    _ ≤ R := by linarith

private lemma abs_mildOp_sub_le_l2_on_step {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ}
    {D_f rho_f R τ : ℝ} (hf : PlantAssump f D_f rho_f) {N : ℕ}
    (hR : R ∈ Set.Ioo 0
      (rBar2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    (u0 : ℝ → ℝ) {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁_rep : ∃ v₁ : ℝ → ℝ → ℝ, Measurable (Function.uncurry v₁) ∧
      ∀ s ∈ Set.Icc 0 τ, u₁ s =ᵐ[unitIntervalMeasure] v₁ s)
    (hu₂_rep : ∃ v₂ : ℝ → ℝ → ℝ, Measurable (Function.uncurry v₂) ∧
      ∀ s ∈ Set.Icc 0 τ, u₂ s =ᵐ[unitIntervalMeasure] v₂ s)
    (hu₁_mem : ∀ s ∈ Set.Icc 0 τ, MemL201 (u₁ s))
    (hu₂_mem : ∀ s ∈ Set.Icc 0 τ, MemL201 (u₂ s))
    (hu₁_bd : ∀ s ∈ Set.Icc 0 τ, l2Norm (u₁ s) ≤ R)
    (hu₂_bd : ∀ s ∈ Set.Icc 0 τ, l2Norm (u₂ s) ≤ R)
    {a d : ℝ} (hd : ∀ s ∈ Set.Icc 0 τ, l2Norm (u₁ s - u₂ s) ≤ d)
    (ha_eq : ∀ s ∈ Set.Ico 0 (min a τ), u₁ s =ᵐ[unitIntervalMeasure] u₂ s)
    (hd_nn : 0 ≤ d) {t x : ℝ} (ht : t ∈ Set.Icc 0 τ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |mildOp f N u0 u₁ t x - mildOp f N u0 u₂ t x| ≤
      (lipKN2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N R +
        (t - max 0 (min a t)) * plantLipLF2 D_f rho_f R) * d := by
  obtain ⟨_, hR_half, _, _, hR_rho⟩ := rBar2_bounds hf hR
  set LF2 := plantLipLF2 D_f rho_f R
  set LKN2 := lipKN2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N R
  have hLF2_nn : 0 ≤ LF2 := by
    rw [show LF2 = plantLipLF2 D_f rho_f R from rfl, plantLipLF2_def]
    exact (plantLipLF_pos hf.D_f_pos hR_half).le
  have hLKN2_nn : 0 ≤ LKN2 := by
    rw [show LKN2 = lipKN2 (controllerDK D_f) (controllerCK D_f rho_f)
        controllerUpsilonK N R from rfl, lipKN2_def]
    exact truncControllerLipKN_nonneg hf.controllerDK_pos.le
      (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hf.controllerCK_pos).le hR.1.le N
  have h_split_int : ∀ (lo : ℝ) (hlo : 0 ≤ lo) (hlos : lo ≤ t)
      (hxlo : 0 ≤ x + t - t) (hxhi : x + t - lo ≤ 1),
      |(∫ s in Set.Icc lo t, plantF f (u₁ s) (x + t - s)) -
          (∫ s in Set.Icc lo t, plantF f (u₂ s) (x + t - s))| ≤
        (t - max 0 (min a t)) * (LF2 * d) := by
    intro lo hlo hlos hxlo hxhi
    have h1 := plantF_slice_integrableOn_l2 hf hR_rho hu₁_rep hu₁_mem hu₁_bd hlo le_rfl ht.2 hx
      hxlo hxhi
    have h2 := plantF_slice_integrableOn_l2 hf hR_rho hu₂_rep hu₂_mem hu₂_bd hlo le_rfl ht.2 hx
      hxlo hxhi
    rw [← integral_sub h1 h2]
    set m0 := max (0 : ℝ) (min a t)
    set lo' := max lo m0
    have hm0_le : m0 ≤ t := max_le ht.1 (min_le_right a t)
    have hlo'_le : lo' ≤ t := max_le hlos hm0_le
    have hlo'_eq : (∫ s in Set.Icc lo' t,
          plantF f (u₁ s) (x + t - s) - plantF f (u₂ s) (x + t - s)) =
        ∫ s in Set.Icc lo t,
          plantF f (u₁ s) (x + t - s) - plantF f (u₂ s) (x + t - s) := by
      rcases le_total lo m0 with hle | hge
      · have hlo'_eq' : lo' = m0 := max_eq_right hle
        rw [hlo'_eq']
        have hun : Set.Icc lo t = Set.Ico lo m0 ∪ Set.Icc m0 t :=
          (Set.Ico_union_Icc_eq_Icc hle hm0_le).symm
        have hdisj : Disjoint (Set.Ico lo m0) (Set.Icc m0 t) :=
          Set.disjoint_left.mpr fun _ h1' h2' ↦ h1'.2.not_ge h2'.1
        have hint1 := (h1.sub h2).mono_set (Set.Ico_subset_Icc_self.trans
          (Set.Icc_subset_Icc_right hm0_le))
        have hint2 := (h1.sub h2).mono_set (Set.Icc_subset_Icc_left hle)
        rw [hun]
        have hun_int := setIntegral_union hdisj measurableSet_Icc hint1 hint2
        have hzero : (∫ s in Set.Ico lo m0,
            plantF f (u₁ s) (x + t - s) - plantF f (u₂ s) (x + t - s)) = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
          have hm0_pos : 0 < m0 := hlo.trans_lt (hs.1.trans_lt hs.2)
          have hmin_pos : 0 < min a t := by
            by_contra hle; push Not at hle
            dsimp only [m0] at hm0_pos
            rw [max_eq_left hle] at hm0_pos
            exact lt_irrefl 0 hm0_pos
          have hmin_eq : m0 = min a t := max_eq_right hmin_pos.le
          have hs_min : s ∈ Set.Ico 0 (min a τ) :=
            ⟨hlo.trans hs.1, (hmin_eq ▸ hs.2).trans_le (min_le_min_left a ht.2)⟩
          have hz : x + t - s ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by linarith [hx.1, hs.2, hm0_le], by linarith [hxhi, hlo, hs.1]⟩
          rw [plantF_congr_ae f (ha_eq s hs_min) hz, sub_self]
        change (∫ s in Set.Icc m0 t,
              plantF f (u₁ s) (x + t - s) - plantF f (u₂ s) (x + t - s)) =
            (∫ s in Set.Ico lo m0 ∪ Set.Icc m0 t,
              plantF f (u₁ s) (x + t - s) - plantF f (u₂ s) (x + t - s))
        rw [show (∫ s in Set.Ico lo m0 ∪ Set.Icc m0 t,
              plantF f (u₁ s) (x + t - s) - plantF f (u₂ s) (x + t - s)) =
            (∫ s in Set.Ico lo m0,
              plantF f (u₁ s) (x + t - s) - plantF f (u₂ s) (x + t - s)) +
            (∫ s in Set.Icc m0 t,
              plantF f (u₁ s) (x + t - s) - plantF f (u₂ s) (x + t - s)) from hun_int,
          hzero, zero_add]
      · have hlo'_eq' : lo' = lo := max_eq_left hge
        rw [hlo'_eq']
    rw [← hlo'_eq]
    refine abs_integral_le_integral_abs.trans ?_
    have hsub_int : IntegrableOn (fun s ↦ |plantF f (u₁ s) (x + t - s) -
        plantF f (u₂ s) (x + t - s)|) (Set.Icc lo' t) volume :=
      IntegrableOn.mono_set (h1.sub h2).abs (Set.Icc_subset_Icc_left (le_max_left lo m0))
    have hmono : (∫ s in Set.Icc lo' t,
          |plantF f (u₁ s) (x + t - s) - plantF f (u₂ s) (x + t - s)|) ≤
        ∫ _ in Set.Icc lo' t, LF2 * d := by
      refine setIntegral_mono_on hsub_int
        (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc fun s hs ↦ ?_
      have hs_lo : lo ≤ s := (le_max_left lo m0).trans hs.1
      have hs_τ : s ∈ Set.Icc 0 τ := ⟨hlo.trans hs_lo, hs.2.trans ht.2⟩
      have hz : x + t - s ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [hx.1, hs.2], by linarith [hxhi, hs_lo]⟩
      have hlip := abs_plantF_sub_le_l2Norm hf ⟨hR_half.1.le, hR_half.2⟩
        (hu₁_mem s hs_τ) (hu₂_mem s hs_τ) (hu₁_bd s hs_τ) (hu₂_bd s hs_τ) hz
      exact hlip.trans (mul_le_mul_of_nonneg_left (hd s hs_τ) hLF2_nn)
    refine hmono.trans ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hlo'_le)]
    have hlen : t - lo' ≤ t - m0 := by linarith [le_max_right lo m0]
    exact mul_le_mul_of_nonneg_right hlen (mul_nonneg hLF2_nn hd_nn)
  by_cases hxt : x + t ≤ 1
  · rw [mildOp_of_le f N u0 u₁ hxt, mildOp_of_le f N u0 u₂ hxt, add_sub_add_left_eq_sub]
    have hint := h_split_int 0 le_rfl ht.1 (by linarith [hx.1]) (by linarith [hxt])
    refine hint.trans ?_
    nlinarith [mul_nonneg hLKN2_nn hd_nn]
  · have hgt : 1 < x + t := lt_of_not_ge hxt
    rw [mildOp_of_gt f N u0 u₁ hgt, mildOp_of_gt f N u0 u₂ hgt]
    have ht_lo : 0 ≤ t - (1 - x) := by linarith
    have ht_τ : t - (1 - x) ∈ Set.Icc 0 τ := ⟨ht_lo, by linarith [hx.2, ht.2]⟩
    have hsub_eq :
        (truncVolterraK f N (u₁ (t - (1 - x))) 1 +
            ∫ s in Set.Icc (t - (1 - x)) t, plantF f (u₁ s) (x + t - s)) -
          (truncVolterraK f N (u₂ (t - (1 - x))) 1 +
            ∫ s in Set.Icc (t - (1 - x)) t, plantF f (u₂ s) (x + t - s)) =
        (truncVolterraK f N (u₁ (t - (1 - x))) 1 - truncVolterraK f N (u₂ (t - (1 - x))) 1) +
          ((∫ s in Set.Icc (t - (1 - x)) t, plantF f (u₁ s) (x + t - s)) -
            (∫ s in Set.Icc (t - (1 - x)) t, plantF f (u₂ s) (x + t - s))) := by ring
    rw [hsub_eq]
    have hKN := (abs_truncVolterraK_sub_le_l2Norm hf N hR.1.le (hu₁_mem _ ht_τ) (hu₂_mem _ ht_τ)
      (hu₁_bd _ ht_τ) (hu₂_bd _ ht_τ) ⟨zero_le_one, le_rfl⟩).trans
      (mul_le_mul_of_nonneg_left (hd _ ht_τ) hLKN2_nn)
    have hint := h_split_int (t - (1 - x)) ht_lo (by linarith [hx.2]) (by linarith [hx.1])
      (by linarith)
    exact (abs_add_le _ _).trans ((add_le_add hKN hint).trans_eq (by ring))

private lemma abs_mildOp_sub_le_l2 {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f R τ : ℝ}
    (hf : PlantAssump f D_f rho_f) {N : ℕ}
    (hR : R ∈ Set.Ioo 0
      (rBar2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    (u0 : ℝ → ℝ) {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁_rep : ∃ v₁ : ℝ → ℝ → ℝ, Measurable (Function.uncurry v₁) ∧
      ∀ s ∈ Set.Icc 0 τ, u₁ s =ᵐ[unitIntervalMeasure] v₁ s)
    (hu₂_rep : ∃ v₂ : ℝ → ℝ → ℝ, Measurable (Function.uncurry v₂) ∧
      ∀ s ∈ Set.Icc 0 τ, u₂ s =ᵐ[unitIntervalMeasure] v₂ s)
    (hu₁_mem : ∀ s ∈ Set.Icc 0 τ, MemL201 (u₁ s))
    (hu₂_mem : ∀ s ∈ Set.Icc 0 τ, MemL201 (u₂ s))
    (hu₁_bd : ∀ s ∈ Set.Icc 0 τ, l2Norm (u₁ s) ≤ R)
    (hu₂_bd : ∀ s ∈ Set.Icc 0 τ, l2Norm (u₂ s) ≤ R)
    {d : ℝ} (hd : ∀ s ∈ Set.Icc 0 τ, l2Norm (u₁ s - u₂ s) ≤ d)
    (hd_nn : 0 ≤ d) {t x : ℝ} (ht : t ∈ Set.Icc 0 τ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |mildOp f N u0 u₁ t x - mildOp f N u0 u₂ t x| ≤
      (lipKN2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N R +
        τ * plantLipLF2 D_f rho_f R) * d := by
  obtain ⟨_, hR_half, _, _, _⟩ := rBar2_bounds hf hR
  have hLF2_nn : 0 ≤ plantLipLF2 D_f rho_f R := by
    rw [plantLipLF2_def]; exact (plantLipLF_pos hf.D_f_pos hR_half).le
  have h0 := abs_mildOp_sub_le_l2_on_step (N := N) hf hR u0 hu₁_rep hu₂_rep hu₁_mem hu₂_mem
    hu₁_bd hu₂_bd (a := 0) hd
    (fun s hs ↦ absurd hs.2 (not_lt.mpr (hs.1.trans' (min_le_left 0 τ)))) hd_nn ht hx
  refine h0.trans (mul_le_mul_of_nonneg_right ?_ hd_nn)
  have hmin0 : max (0 : ℝ) (min 0 t) = 0 := max_eq_left (min_le_left 0 t)
  rw [hmin0, sub_zero]
  exact add_le_add_right (mul_le_mul_of_nonneg_right ht.2 hLF2_nn) _

private lemma mildOp_congr_ae_u0 (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    {u0 u0' : ℝ → ℝ} (hu0 : u0' =ᵐ[unitIntervalMeasure] u0) (v : ℝ → ℝ → ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    mildOp f N u0 v t =ᵐ[unitIntervalMeasure] mildOp f N u0' v t := by
  have hu0' : ∀ᵐ y ∂volume, y ∈ Set.Icc (0 : ℝ) 1 → u0' y = u0 y := by
    rw [← ae_restrict_iff' measurableSet_Icc, ← unitIntervalMeasure_def]
    exact hu0
  have hshift := (measurePreserving_add_right volume t).quasiMeasurePreserving.ae hu0'
  have hshift_r : ∀ᵐ x ∂unitIntervalMeasure,
      x + t ∈ Set.Icc (0 : ℝ) 1 → u0' (x + t) = u0 (x + t) := by
    rw [unitIntervalMeasure_def]; exact ae_restrict_of_ae hshift
  filter_upwards [hshift_r, ae_mem_unitInterval] with x hx hmem
  by_cases hxt : x + t ≤ 1
  · rw [mildOp_of_le f N u0 v hxt, mildOp_of_le f N u0' v hxt,
      hx ⟨by linarith [hmem.1], hxt⟩]
  · have hgt : 1 < x + t := lt_of_not_ge hxt
    rw [mildOp_of_gt f N u0 v hgt, mildOp_of_gt f N u0' v hgt]

/-! ## Section 2: Arbitrary-Horizon Uniqueness and Local Well-Posedness (`lem:wellposedL2`) -/

private lemma ae_eq_on_add_step_of_le_R
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f R T : ℝ} {N : ℕ} {u0 : ℝ → ℝ}
    (hf : PlantAssump f D_f rho_f)
    (hR : R ∈ Set.Ioo 0
      (rBar2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsL2CanonicalMildSolOn f N u0 T u₁)
    (hu₂ : IsL2CanonicalMildSolOn f N u0 T u₂)
    (hb₁ : ∀ t ∈ Set.Icc 0 T, l2Norm (u₁ t) ≤ R)
    (hb₂ : ∀ t ∈ Set.Icc 0 T, l2Norm (u₂ t) ≤ R)
    {a : ℝ} (ha0 : 0 ≤ a)
    (hprev : ∀ t ∈ Set.Ico 0 (min a T), u₁ t =ᵐ[unitIntervalMeasure] u₂ t) :
    let δ := (1 - lipKN2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N R) /
      (2 * plantLipLF2 D_f rho_f R)
    ∀ t ∈ Set.Icc 0 (min (a + δ) T), u₁ t =ᵐ[unitIntervalMeasure] u₂ t := by
  intro δ t ht
  obtain ⟨h2star, hhalf, hIco2, _, _⟩ := rBar2_bounds hf hR
  let LKN2 := lipKN2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N R
  let LF2 := plantLipLF2 D_f rho_f R
  have hLKN2_nn : 0 ≤ LKN2 := by
    dsimp only [LKN2]; rw [lipKN2_def]
    exact truncControllerLipKN_nonneg hf.controllerDK_pos.le
      (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hf.controllerCK_pos).le hR.1.le N
  have hLKN2_lt : LKN2 < 1 :=
    (lipKN2_le_lipK2 hf.controllerDK_pos hf.controllerCK_pos hIco2).trans_lt
      (lipK2_lt_one hf.controllerDK_pos hf.controllerCK_pos h2star)
  have hLF2_pos : 0 < LF2 := by
    dsimp only [LF2]; rw [plantLipLF2_def]
    exact plantLipLF_pos hf.D_f_pos hhalf
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hLKN2_lt) (mul_pos zero_lt_two hLF2_pos)
  let θ : ℝ := LKN2 + δ * LF2
  have hθ_nn : 0 ≤ θ := add_nonneg hLKN2_nn (mul_nonneg hδ_pos.le hLF2_pos.le)
  have hθ_eq : θ = (1 + LKN2) / 2 := by
    dsimp only [θ, δ, LKN2, LF2]
    have hne : plantLipLF2 D_f rho_f R ≠ 0 := hLF2_pos.ne'
    field_simp [hne]
    ring
  have hθ_lt : θ < 1 := by linarith
  set b := min (a + δ) T
  have hbT : b ≤ T := min_le_right _ _
  have hu₁_b : IsL2CanonicalMildSolOn f N u0 b u₁ := hu₁.mono hbT
  have hu₂_b : IsL2CanonicalMildSolOn f N u0 b u₂ := hu₂.mono hbT
  have hstep : ∀ d : ℝ, 0 ≤ d → (∀ s ∈ Set.Icc 0 b, l2Norm (u₁ s - u₂ s) ≤ d) →
      ∀ s ∈ Set.Icc 0 b, l2Norm (u₁ s - u₂ s) ≤ θ * d := by
    intro d hd_nn hd s hs
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans hbT⟩
    have hae_m₁ : u₁ s =ᵐ[unitIntervalMeasure] mildOp f N u0 u₁ s := hu₁_b.ae_eq_mildOp hs
    have hae_m₂ : u₂ s =ᵐ[unitIntervalMeasure] mildOp f N u0 u₂ s := hu₂_b.ae_eq_mildOp hs
    have hae_sub : u₁ s - u₂ s =ᵐ[unitIntervalMeasure]
        fun y ↦ mildOp f N u0 u₁ s y - mildOp f N u0 u₂ s y := by
      filter_upwards [hae_m₁, hae_m₂] with y hy1 hy2
      simp only [Pi.sub_apply, hy1, hy2]
    refine l2Norm_le_of_ae_bound (mul_nonneg hθ_nn hd_nn)
      ((hu₁.memL201 hsT).sub (hu₂.memL201 hsT)) ?_
    filter_upwards [hae_sub, ae_mem_unitInterval] with y hy hy_mem
    rw [hy]
    have h_prev_b : ∀ r ∈ Set.Ico 0 (min a b), u₁ r =ᵐ[unitIntervalMeasure] u₂ r := by
      intro r hr
      exact hprev r ⟨hr.1, hr.2.trans_le (min_le_min_left a hbT)⟩
    have hm_le := abs_mildOp_sub_le_l2_on_step (N := N) hf hR u0
      hu₁_b.measurable_rep hu₂_b.measurable_rep
      (fun r hr ↦ hu₁_b.memL201 hr) (fun r hr ↦ hu₂_b.memL201 hr)
      (fun r hr ↦ hb₁ r ⟨hr.1, hr.2.trans hbT⟩) (fun r hr ↦ hb₂ r ⟨hr.1, hr.2.trans hbT⟩)
      hd h_prev_b hd_nn hs hy_mem
    refine hm_le.trans (mul_le_mul_of_nonneg_right ?_ hd_nn)
    have hmin_le : s - max 0 (min a s) ≤ δ := by
      rcases le_total a s with has | hsa
      · rw [min_eq_left has, max_eq_right ha0]
        linarith [hs.2, min_le_left (a + δ) T]
      · rw [min_eq_right hsa, max_eq_right hs.1, sub_self]; exact hδ_pos.le
    exact add_le_add_right (mul_le_mul_of_nonneg_right hmin_le hLF2_pos.le) LKN2
  have hpow : ∀ k : ℕ, ∀ s ∈ Set.Icc 0 b, l2Norm (u₁ s - u₂ s) ≤ θ ^ k * (2 * R) := by
    intro k
    induction k with
    | zero =>
      intro s hs
      have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans hbT⟩
      rw [pow_zero, one_mul]
      exact (l2Norm_sub_le (hu₁.memL201 hsT) (hu₂.memL201 hsT)).trans
        (by linarith [hb₁ s hsT, hb₂ s hsT])
    | succ k ih =>
      intro s hs
      have h_ord := hstep (θ ^ k * (2 * R))
        (mul_nonneg (pow_nonneg hθ_nn k) (by linarith [hR.1])) ih s hs
      exact h_ord.trans_eq (by rw [pow_succ']; ring)
  have hlim : Tendsto (fun k : ℕ ↦ θ ^ k * (2 * R)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_nn hθ_lt).mul_const (2 * R)
  have hzero : l2Norm (u₁ t - u₂ t) = 0 :=
    le_antisymm (ge_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦ hpow k t ht))
      (l2Norm_nonneg _)
  have htT : t ∈ Set.Icc 0 T := ⟨ht.1, ht.2.trans hbT⟩
  exact ae_eq_of_l2Norm_sub_eq_zero (hu₁.memL201 htT) (hu₂.memL201 htT) hzero

/-- Arbitrary-horizon `=ᵐ[unitIntervalMeasure]` uniqueness of $L^2$ canonical mild solutions
inside $\overline{B}_R^{(2)}$ on $[0, T]$ for $R \in (0, \bar r_2)$. -/
theorem unique_l2CanonicalMildSolOn_of_le_R
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f R T : ℝ} {N : ℕ} {u0 : ℝ → ℝ}
    (hf : PlantAssump f D_f rho_f) (hN : 2 ≤ N)
    (hR : R ∈ Set.Ioo 0
      (rBar2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsL2CanonicalMildSolOn f N u0 T u₁)
    (hu₂ : IsL2CanonicalMildSolOn f N u0 T u₂)
    (hb₁ : ∀ t ∈ Set.Icc 0 T, l2Norm (u₁ t) ≤ R)
    (hb₂ : ∀ t ∈ Set.Icc 0 T, l2Norm (u₂ t) ≤ R) :
    ∀ t ∈ Set.Icc 0 T, u₁ t =ᵐ[unitIntervalMeasure] u₂ t := by
  have _ := hN
  obtain ⟨h2star, hhalf, hIco2, _, _⟩ := rBar2_bounds hf hR
  set δ : ℝ := (1 - lipKN2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N R) /
    (2 * plantLipLF2 D_f rho_f R)
  have hLKN2_lt : lipKN2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N R < 1 :=
    (lipKN2_le_lipK2 hf.controllerDK_pos hf.controllerCK_pos hIco2).trans_lt
      (lipK2_lt_one hf.controllerDK_pos hf.controllerCK_pos h2star)
  have hLF2_pos : 0 < plantLipLF2 D_f rho_f R := by
    rw [plantLipLF2_def]; exact plantLipLF_pos hf.D_f_pos hhalf
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hLKN2_lt) (mul_pos zero_lt_two hLF2_pos)
  have hstep_n : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 (min ((n : ℝ) * δ) T),
      u₁ t =ᵐ[unitIntervalMeasure] u₂ t := by
    intro n
    induction n with
    | zero =>
      intro t ht
      rw [Nat.cast_zero, zero_mul] at ht
      have ht_le0 : t ≤ 0 := ht.2.trans (min_le_left 0 T)
      have ht0 : t = 0 := le_antisymm ht_le0 ht.1
      subst ht0
      have hT0 : 0 ≤ T := ht.2.trans (min_le_right 0 T)
      exact (hu₁.initial_ae hT0).trans (hu₂.initial_ae hT0).symm
    | succ n ih =>
      have hsucc := ae_eq_on_add_step_of_le_R hf hR hu₁ hu₂ hb₁ hb₂
        (mul_nonneg (Nat.cast_nonneg n) hδ_pos.le) (fun s hs ↦ ih s ⟨hs.1, hs.2.le⟩)
      simpa [Nat.cast_succ, add_mul, one_mul] using hsucc
  intro t ht
  obtain ⟨k, hk⟩ := exists_nat_gt (T / δ)
  have hkT : T ≤ (k : ℝ) * δ := ((div_lt_iff₀ hδ_pos).mp hk).le
  exact hstep_n k t (by rwa [min_eq_right hkT])

private lemma theta_l2_lt_one {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f R τ : ℝ}
    (hf : PlantAssump f D_f rho_f) {N : ℕ}
    (hR : R ∈ Set.Ioo 0
      (rBar2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    (hτ_contr : τ ≤ (1 - lipKN2 (controllerDK D_f) (controllerCK D_f rho_f)
        controllerUpsilonK N R) / (2 * plantLipLF2 D_f rho_f R)) :
    lipKN2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N R +
      τ * plantLipLF2 D_f rho_f R < 1 := by
  obtain ⟨h2star, hhalf, hIco2, _, _⟩ := rBar2_bounds hf hR
  have hLKN2_lt : lipKN2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N R < 1 :=
    (lipKN2_le_lipK2 hf.controllerDK_pos hf.controllerCK_pos hIco2).trans_lt
      (lipK2_lt_one hf.controllerDK_pos hf.controllerCK_pos h2star)
  have hLF2_pos : 0 < plantLipLF2 D_f rho_f R := by
    rw [plantLipLF2_def]; exact plantLipLF_pos hf.D_f_pos hhalf
  have hmul : τ * plantLipLF2 D_f rho_f R ≤
      (1 - lipKN2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N R) / 2 := by
    have h := mul_le_mul_of_nonneg_right hτ_contr hLF2_pos.le
    have hne : plantLipLF2 D_f rho_f R ≠ 0 := hLF2_pos.ne'
    refine h.trans_eq ?_; field_simp [hne]
  linarith

private lemma mildOp_selfMap_sqrt_bound {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ}
    {D_f rho_f R τ u0Norm : ℝ} (hf : PlantAssump f D_f rho_f) {N : ℕ}
    (hR : R ∈ Set.Ioo 0
      (rBar2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    (hu0_lt : u0Norm < R)
    (hτ_self : τ ≤ ((R - u0Norm) / (truncControllerBoundBKN (controllerDK D_f)
      (controllerCK D_f rho_f) controllerUpsilonK N R + plantBoundMF D_f rho_f R)) ^ 2) :
    Real.sqrt τ * (truncControllerBoundBKN (controllerDK D_f) (controllerCK D_f rho_f)
      controllerUpsilonK N R + plantBoundMF D_f rho_f R) ≤ R - u0Norm := by
  obtain ⟨_, _, _, _, hR_rho⟩ := rBar2_bounds hf hR
  have hBKN_nn : 0 ≤ truncControllerBoundBKN (controllerDK D_f) (controllerCK D_f rho_f)
      controllerUpsilonK N R :=
    truncControllerBoundBKN_nonneg hf.controllerDK_pos.le hf.controllerCK_pos.le hR.1.le N
  have hMF_pos : 0 < plantBoundMF D_f rho_f R := plantBoundMF_pos hf.D_f_pos ⟨hR.1, hR_rho.2⟩
  have hden_pos : 0 < truncControllerBoundBKN (controllerDK D_f) (controllerCK D_f rho_f)
      controllerUpsilonK N R + plantBoundMF D_f rho_f R := by linarith
  have hdiv_nn : 0 ≤ (R - u0Norm) / (truncControllerBoundBKN (controllerDK D_f)
      (controllerCK D_f rho_f) controllerUpsilonK N R + plantBoundMF D_f rho_f R) :=
    div_nonneg (sub_nonneg.mpr hu0_lt.le) hden_pos.le
  have hsqrt : Real.sqrt τ ≤ (R - u0Norm) / (truncControllerBoundBKN (controllerDK D_f)
      (controllerCK D_f rho_f) controllerUpsilonK N R + plantBoundMF D_f rho_f R) := by
    calc Real.sqrt τ ≤ Real.sqrt (((R - u0Norm) / (truncControllerBoundBKN (controllerDK D_f)
            (controllerCK D_f rho_f) controllerUpsilonK N R + plantBoundMF D_f rho_f R)) ^ 2) :=
          Real.sqrt_le_sqrt hτ_self
      _ = _ := Real.sqrt_sq hdiv_nn
  exact (mul_le_mul_of_nonneg_right hsqrt hden_pos.le).trans_eq
    (div_mul_cancel₀ _ hden_pos.ne')

/-- Local existence and `=ᵐ[unitIntervalMeasure]` uniqueness of the $L^2$ canonical mild
solution on any horizon `0 < τ ≤ tauLowerBoundL2`. -/
theorem local_wellposed_l2_on
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f R τ : ℝ} {N : ℕ} {u0 : ℝ → ℝ}
    (hf : PlantAssump f D_f rho_f) (hN : 2 ≤ N)
    (hR : R ∈ Set.Ioo 0
      (rBar2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    (hu0 : MemL201 u0) (hu0_lt : l2Norm u0 < R)
    (hτ0 : 0 < τ)
    (hτ : τ ≤ tauLowerBoundL2 D_f rho_f (controllerDK D_f) (controllerCK D_f rho_f)
      controllerUpsilonK N R (l2Norm u0)) :
    ∃ u : ℝ → ℝ → ℝ,
      IsL2CanonicalMildSolOn f N u0 τ u ∧
      (∀ t ∈ Set.Icc 0 τ, l2Norm (u t) ≤ R) ∧
      ∀ u' : ℝ → ℝ → ℝ, IsL2CanonicalMildSolOn f N u0 τ u' →
        (∀ t ∈ Set.Icc 0 τ, l2Norm (u' t) ≤ R) →
        ∀ t ∈ Set.Icc 0 τ, u' t =ᵐ[unitIntervalMeasure] u t := by
  obtain ⟨_, hhalf, _, _, _⟩ := rBar2_bounds hf hR
  have hLF2_nn : 0 ≤ plantLipLF2 D_f rho_f R := by
    rw [plantLipLF2_def]; exact (plantLipLF_pos hf.D_f_pos hhalf).le
  have hLKN2_nn : 0 ≤ lipKN2 (controllerDK D_f) (controllerCK D_f rho_f)
      controllerUpsilonK N R := by
    rw [lipKN2_def]
    exact truncControllerLipKN_nonneg hf.controllerDK_pos.le
      (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hf.controllerCK_pos).le hR.1.le N
  rw [tauLowerBoundL2_def] at hτ
  have hτ1 : τ ≤ 1 := hτ.trans (min_le_left _ _)
  have hτ_self := hτ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ_contr := hτ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hτ_bd := mildOp_selfMap_sqrt_bound hf hR hu0_lt hτ_self
  let θ₂ : ℝ := lipKN2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N R +
    τ * plantLipLF2 D_f rho_f R
  have hθ_nn : 0 ≤ θ₂ := add_nonneg hLKN2_nn (mul_nonneg hτ0.le hLF2_nn)
  have hθ_lt : θ₂ < 1 := theta_l2_lt_one hf hR hτ_contr
  let u0' : ℝ → ℝ := ((memL201_def u0).mp hu0).aestronglyMeasurable.mk u0
  have hu0'_meas : Measurable u0' :=
    ((memL201_def u0).mp hu0).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hu0'_ae : u0' =ᵐ[unitIntervalMeasure] u0 :=
    ((memL201_def u0).mp hu0).aestronglyMeasurable.ae_eq_mk.symm
  let v : ℕ → ℝ → ℝ → ℝ := Nat.rec (fun _ _ ↦ 0) fun _ vk t x ↦
    if t ∈ Set.Icc 0 τ ∧ x ∈ Set.Icc (0 : ℝ) 1 then mildOp f N u0' vk t x else 0
  have hv_zero : ∀ t x, v 0 t x = 0 := fun _ _ ↦ rfl
  have hv_succ : ∀ k t x, v (k + 1) t x =
      if t ∈ Set.Icc 0 τ ∧ x ∈ Set.Icc (0 : ℝ) 1 then
        mildOp f N u0' (v k) t x else 0 := fun _ _ _ ↦ rfl
  have hset_box : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 τ ∧ p.2 ∈ Set.Icc (0 : ℝ) 1} :=
    (measurableSet_Icc.preimage measurable_fst).inter
      (measurableSet_Icc.preimage measurable_snd)
  have hv_props : ∀ k : ℕ, Measurable (Function.uncurry (v k)) ∧
      (∀ t, MemL201 (v k t)) ∧ (∀ t, l2Norm (v k t) ≤ R) := by
    intro k
    induction k with
    | zero =>
      refine ⟨measurable_const, fun _ ↦ memL201_zero,
        fun _ ↦ by change l2Norm 0 ≤ R; rw [l2Norm_zero]; exact hR.1.le⟩
    | succ k ih =>
      obtain ⟨hk_meas, hk_mem, hk_bd⟩ := ih
      have hm_op : Measurable (Function.uncurry (mildOp f N u0' (v k))) :=
        measurable_mildOp hf N hu0'_meas hk_meas
      have hv_meas : Measurable (Function.uncurry (v (k + 1))) := by
        have hEq : Function.uncurry (v (k + 1)) = fun p : ℝ × ℝ ↦
            if p.1 ∈ Set.Icc 0 τ ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 then
              Function.uncurry (mildOp f N u0' (v k)) p else 0 := by
          ext ⟨t, x⟩; exact hv_succ k t x
        rw [hEq]
        exact Measurable.ite hset_box hm_op measurable_const
      have hv_ae_mild : ∀ t ∈ Set.Icc 0 τ,
          v (k + 1) t =ᵐ[unitIntervalMeasure] mildOp f N u0' (v k) t := by
        intro t ht
        rw [Filter.EventuallyEq, unitIntervalMeasure_def, ae_restrict_iff' measurableSet_Icc]
        refine Filter.Eventually.of_forall fun x hx ↦ ?_
        rw [hv_succ, ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht, hx⟩ h]
      have hv_step : ∀ t, MemL201 (v (k + 1) t) ∧ l2Norm (v (k + 1) t) ≤ R := by
        intro t
        by_cases ht : t ∈ Set.Icc 0 τ
        · have hsm := mildOp_selfMap_l2 hf hN hR hτ1 hu0 hu0'_meas hu0'_ae hτ_bd hk_meas
            (fun s _ ↦ hk_mem s) (fun s _ ↦ hk_bd s) ht
          exact ⟨(memL201_def _).mpr (((memL201_def _).mp hsm.1).ae_eq (hv_ae_mild t ht).symm),
            by rw [l2Norm_congr_ae (hv_ae_mild t ht)]; exact hsm.2⟩
        · have h0 : v (k + 1) t = 0 := funext fun x ↦ by
            rw [hv_succ, ite_eq_right_iff.mpr fun h ↦ absurd h.1 ht]; rfl
          rw [h0, l2Norm_zero]; exact ⟨memL201_zero, hR.1.le⟩
      exact ⟨hv_meas, fun t ↦ (hv_step t).1, fun t ↦ (hv_step t).2⟩
  have hv_diff : ∀ k : ℕ, ∀ t x, |v (k + 2) t x - v (k + 1) t x| ≤ R * θ₂ ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro t x
      have h10 : ∀ s ∈ Set.Icc 0 τ, l2Norm (v 1 s - v 0 s) ≤ R := fun s _ ↦ by
        have hsub0 : v 1 s - v 0 s = v 1 s := funext fun y ↦ by
          simp only [Pi.sub_apply, hv_zero, sub_zero]
        rw [hsub0]; exact (hv_props 1).2.2 s
      rw [show (0 : ℕ) + 2 = 1 + 1 from rfl, show (0 : ℕ) + 1 = 0 + 1 from rfl,
        hv_succ 1, hv_succ 0, pow_one]
      split_ifs with h
      · refine (abs_mildOp_sub_le_l2 (N := N) hf hR u0'
          ⟨v 1, (hv_props 1).1, fun _ _ ↦ EventuallyEq.rfl⟩
          ⟨v 0, (hv_props 0).1, fun _ _ ↦ EventuallyEq.rfl⟩
          (fun s _ ↦ (hv_props 1).2.1 s) (fun s _ ↦ (hv_props 0).2.1 s)
          (fun s _ ↦ (hv_props 1).2.2 s) (fun s _ ↦ (hv_props 0).2.2 s)
          h10 hR.1.le h.1 h.2).trans_eq (mul_comm _ _)
      · rw [sub_self, abs_zero]; exact mul_nonneg hR.1.le hθ_nn
    | succ k ih =>
      intro t x
      have h_l2_diff : ∀ s ∈ Set.Icc 0 τ,
          l2Norm (v (k + 2) s - v (k + 1) s) ≤ R * θ₂ ^ (k + 1) := fun s _ ↦
        l2Norm_le_of_ae_bound (mul_nonneg hR.1.le (pow_nonneg hθ_nn (k + 1)))
          (((hv_props (k + 2)).2.1 s).sub ((hv_props (k + 1)).2.1 s))
          (Filter.Eventually.of_forall fun y ↦ ih s y)
      rw [hv_succ (k + 2), hv_succ (k + 1)]
      split_ifs with h
      · have hsub := abs_mildOp_sub_le_l2 (N := N) hf hR u0'
          ⟨v (k + 2), (hv_props (k + 2)).1, fun _ _ ↦ EventuallyEq.rfl⟩
          ⟨v (k + 1), (hv_props (k + 1)).1, fun _ _ ↦ EventuallyEq.rfl⟩
          (fun s _ ↦ (hv_props (k + 2)).2.1 s) (fun s _ ↦ (hv_props (k + 1)).2.1 s)
          (fun s _ ↦ (hv_props (k + 2)).2.2 s) (fun s _ ↦ (hv_props (k + 1)).2.2 s)
          h_l2_diff (mul_nonneg hR.1.le (pow_nonneg hθ_nn (k + 1))) h.1 h.2
        refine hsub.trans_eq ?_; rw [pow_succ']; ring
      · rw [sub_self, abs_zero]; exact mul_nonneg hR.1.le (pow_nonneg hθ_nn (k + 2))
  let v_lim : ℝ → ℝ → ℝ := fun t x ↦ v 1 t x + ∑' k : ℕ, (v (k + 2) t x - v (k + 1) t x)
  have hv_sum : ∀ t x, Summable fun k : ℕ ↦ v (k + 2) t x - v (k + 1) t x := fun t x ↦
    Summable.of_norm_bounded (((summable_geometric_of_lt_one hθ_nn hθ_lt).mul_left θ₂).mul_left R)
      fun k ↦ by
        rw [Real.norm_eq_abs, show R * (θ₂ * θ₂ ^ k) = R * θ₂ ^ (k + 1) by rw [pow_succ']]
        exact hv_diff k t x
  have hv_tel : ∀ (K : ℕ) (t x : ℝ),
      v 1 t x + ∑ k ∈ Finset.range K, (v (k + 2) t x - v (k + 1) t x) = v (K + 1) t x :=
    fun K t x ↦ by
      have hsub : ∑ k ∈ Finset.range K, (v (k + 2) t x - v (k + 1) t x) =
          v (K + 1) t x - v 1 t x := by
        simpa only [zero_add, show ∀ k : ℕ, k + 1 + 1 = k + 2 from fun _ ↦ rfl] using
          Finset.sum_range_sub (fun k ↦ v (k + 1) t x) K
      linarith
  have hv_tend : ∀ t x, Tendsto (fun K : ℕ ↦ v (K + 1) t x) atTop (𝓝 (v_lim t x)) := fun t x ↦
    (((hv_sum t x).hasSum.tendsto_sum_nat).const_add (v 1 t x)).congr (fun K ↦ hv_tel K t x)
  have hv_lim_meas : Measurable (Function.uncurry v_lim) :=
    measurable_of_tendsto_metrizable (fun K ↦ (hv_props (K + 1)).1)
      (tendsto_pi_nhds.mpr fun ⟨t, x⟩ ↦ hv_tend t x)
  have hv_lim_unif : ∀ K : ℕ, ∀ t x,
      |v_lim t x - v (K + 1) t x| ≤ R * (θ₂ ^ (K + 1) / (1 - θ₂)) := by
    intro K t x
    have hsum_eq : v_lim t x - v (K + 1) t x =
        ∑' j : ℕ, (v (K + j + 2) t x - v (K + j + 1) t x) := by
      have h1 := (hv_sum t x).sum_add_tsum_nat_add K
      have h2 : (∑' j : ℕ, (v (K + j + 2) t x - v (K + j + 1) t x)) =
          ∑' j : ℕ, (v (j + K + 2) t x - v (j + K + 1) t x) :=
        tsum_congr fun j ↦ by rw [add_comm K j]
      have h3 := hv_tel K t x
      dsimp only [v_lim]; linarith
    rw [hsum_eq]
    have hmaj : Summable fun j : ℕ ↦ R * (θ₂ ^ (K + 1) * θ₂ ^ j) :=
      ((summable_geometric_of_lt_one hθ_nn hθ_lt).mul_left (θ₂ ^ (K + 1))).mul_left R
    have hnorm_bd : |∑' j : ℕ, (v (K + j + 2) t x - v (K + j + 1) t x)| ≤
        ∑' j : ℕ, R * (θ₂ ^ (K + 1) * θ₂ ^ j) := by
      rw [← Real.norm_eq_abs]
      refine tsum_of_norm_bounded hmaj.hasSum fun j ↦ ?_
      rw [Real.norm_eq_abs]; refine (hv_diff (K + j) t x).trans_eq ?_
      rw [show K + j + 1 = (K + 1) + j by omega, pow_add]
    refine hnorm_bd.trans_eq ?_
    rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hθ_nn hθ_lt]; ring
  have hv_lim_mem : ∀ t, MemL201 (v_lim t) := fun t ↦ by
    have hm : Measurable (v_lim t - v 1 t) :=
      (hv_lim_meas.comp (measurable_const.prodMk measurable_id)).sub
        ((hv_props 1).1.comp (measurable_const.prodMk measurable_id))
    have hdiff_l2 : MemL201 (v_lim t - v 1 t) := memL201_of_memLinf01
      (memLinf01_of_forall_Icc hm.aestronglyMeasurable fun x _ ↦ by
        rw [Pi.sub_apply]; exact hv_lim_unif 0 t x)
    have hEq : v_lim t = (v_lim t - v 1 t) + v 1 t :=
      funext fun x ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [hEq]; exact hdiff_l2.add ((hv_props 1).2.1 t)
  have hv_lim_bd : ∀ t, l2Norm (v_lim t) ≤ R := fun t ↦ by
    have hle_R : ∀ K : ℕ, l2Norm (v_lim t) ≤ R + R * (θ₂ ^ (K + 1) / (1 - θ₂)) := fun K ↦ by
      have hdiff_l2 := (hv_lim_mem t).sub ((hv_props (K + 1)).2.1 t)
      have hdiff_bd := l2Norm_le_of_ae_bound
        (mul_nonneg hR.1.le (div_nonneg (pow_nonneg hθ_nn _) (sub_pos.mpr hθ_lt).le))
        hdiff_l2 (Filter.Eventually.of_forall fun x ↦ hv_lim_unif K t x)
      have hEq : v_lim t = v (K + 1) t + (v_lim t - v (K + 1) t) :=
        funext fun x ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring
      have htri : l2Norm (v_lim t) ≤ l2Norm (v (K + 1) t) + l2Norm (v_lim t - v (K + 1) t) := by
        conv_lhs => rw [hEq]
        exact l2Norm_add_le ((hv_props (K + 1)).2.1 t) hdiff_l2
      linarith [(hv_props (K + 1)).2.2 t]
    have htend : Tendsto (fun K : ℕ ↦ R + R * (θ₂ ^ (K + 1) / (1 - θ₂))) atTop (𝓝 R) := by
      have hpow := ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ_nn hθ_lt).comp
        (tendsto_add_atTop_nat 1)).div_const (1 - θ₂)
      simpa using tendsto_const_nhds.add (hpow.const_mul R)
    exact ge_of_tendsto htend (Filter.Eventually.of_forall hle_R)
  have hv_lim_fix : ∀ t ∈ Set.Icc 0 τ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      v_lim t x = mildOp f N u0' v_lim t x := by
    intro t ht x hx
    have hdiff_le : ∀ K : ℕ, |v (K + 2) t x - mildOp f N u0' v_lim t x| ≤
        θ₂ * (R * (θ₂ ^ (K + 1) / (1 - θ₂))) := fun K ↦ by
      have hv_eq : v (K + 2) t x = mildOp f N u0' (v (K + 1)) t x := by
        rw [show K + 2 = (K + 1) + 1 from rfl, hv_succ (K + 1) t x,
          ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨ht, hx⟩ hnot]
      rw [hv_eq]
      refine abs_mildOp_sub_le_l2 (N := N) hf hR u0'
        ⟨v (K + 1), (hv_props (K + 1)).1, fun _ _ ↦ EventuallyEq.rfl⟩
        ⟨v_lim, hv_lim_meas, fun _ _ ↦ EventuallyEq.rfl⟩
        (fun s _ ↦ (hv_props (K + 1)).2.1 s) (fun s _ ↦ hv_lim_mem s)
        (fun s _ ↦ (hv_props (K + 1)).2.2 s) (fun s _ ↦ hv_lim_bd s) ?_
        (mul_nonneg hR.1.le (div_nonneg (pow_nonneg hθ_nn _) (sub_pos.mpr hθ_lt).le)) ht hx
      intro s _
      refine l2Norm_le_of_ae_bound
        (mul_nonneg hR.1.le (div_nonneg (pow_nonneg hθ_nn _) (sub_pos.mpr hθ_lt).le))
        (((hv_props (K + 1)).2.1 s).sub (hv_lim_mem s)) (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [Pi.sub_apply, abs_sub_comm]; exact hv_lim_unif K s y
    have htend_rhs : Tendsto (fun K : ℕ ↦ θ₂ * (R * (θ₂ ^ (K + 1) / (1 - θ₂)))) atTop (𝓝 0) := by
      have hpow := ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ_nn hθ_lt).comp
        (tendsto_add_atTop_nat 1)).div_const (1 - θ₂)
      simpa using (hpow.const_mul R).const_mul θ₂
    have htend_lhs : Tendsto (fun K : ℕ ↦ |v (K + 2) t x - mildOp f N u0' v_lim t x|) atTop
        (𝓝 |v_lim t x - mildOp f N u0' v_lim t x|) :=
      (continuous_abs.tendsto _).comp
        (((hv_tend t x).comp (tendsto_add_atTop_nat 1)).sub tendsto_const_nhds)
    exact sub_eq_zero.mp
      (abs_nonpos_iff.mp (le_of_tendsto_of_tendsto' htend_lhs htend_rhs hdiff_le))
  let u : ℝ → ℝ → ℝ := fun t x ↦
    if t ∈ Set.Icc 0 τ ∧ x ∈ Set.Icc (0 : ℝ) 1 then mildOp f N u0 v_lim t x else 0
  have hu_ae_v : ∀ t ∈ Set.Icc 0 τ, u t =ᵐ[unitIntervalMeasure] v_lim t := fun t ht ↦ by
    have h_u_eq_mild : ∀ x ∈ Set.Icc (0 : ℝ) 1, u t x = mildOp f N u0 v_lim t x := fun x hx ↦
      ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨ht, hx⟩ hnot
    filter_upwards [mildOp_congr_ae_u0 f N hu0'_ae v_lim ht.1, ae_mem_unitInterval] with x hx hmem
    rw [h_u_eq_mild x hmem, hx, hv_lim_fix t ht x hmem]
  have hu_mem : ∀ t ∈ Set.Icc 0 τ, MemL201 (u t) := fun t ht ↦
    (memL201_def _).mpr (((memL201_def _).mp (hv_lim_mem t)).ae_eq (hu_ae_v t ht).symm)
  have hu_bd : ∀ t ∈ Set.Icc 0 τ, l2Norm (u t) ≤ R := fun t ht ↦ by
    rw [l2Norm_congr_ae (hu_ae_v t ht)]; exact hv_lim_bd t
  have hu_ae_mild : ∀ t ∈ Set.Icc 0 τ,
      u t =ᵐ[unitIntervalMeasure] mildOp f N u0 u t := fun t ht ↦ by
    rw [Filter.EventuallyEq, unitIntervalMeasure_def, ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    change (if t ∈ Set.Icc 0 τ ∧ x ∈ Set.Icc (0 : ℝ) 1 then mildOp f N u0 v_lim t x else 0) = _
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨ht, hx⟩ hnot]
    exact (mildOp_congr_ae f N u0 hu_ae_v ht hx).symm
  have hu_sol : IsL2CanonicalMildSolOn f N u0 τ u :=
    (isL2CanonicalMildSolOn_iff _ _ _ _ _).mpr
      ⟨hu_mem, ⟨R, hR.1.le, hu_bd⟩, ⟨v_lim, hv_lim_meas, hu_ae_v⟩, hu_ae_mild⟩
  exact ⟨u, hu_sol, hu_bd, fun u' hu' hb' ↦
    unique_l2CanonicalMildSolOn_of_le_R hf hN hR hu' hu_sol hb' hu_bd⟩

/-- Local existence and uniqueness of an $L^2$ canonical mild solution with time horizon
$\tau \ge \tau_{\mathrm{lb}}^{(2)}(R, \|u_0\|_{L^2(0, 1)}) > 0$. -/
theorem exists_local_mildSol_l2
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f R : ℝ} {N : ℕ} {u0 : ℝ → ℝ}
    (hf : PlantAssump f D_f rho_f) (hN : 2 ≤ N)
    (hR : R ∈ Set.Ioo 0
      (rBar2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    (hu0 : MemL201 u0) (hu0_lt : l2Norm u0 < R) :
    ∃ τ > 0,
      tauLowerBoundL2 D_f rho_f (controllerDK D_f) (controllerCK D_f rho_f)
        controllerUpsilonK N R (l2Norm u0) ≤ τ ∧
      ∃ u : ℝ → ℝ → ℝ,
        IsL2CanonicalMildSolOn f N u0 τ u ∧
        (∀ t ∈ Set.Icc 0 τ, l2Norm (u t) ≤ R) ∧
        ∀ u' : ℝ → ℝ → ℝ, IsL2CanonicalMildSolOn f N u0 τ u' →
          (∀ t ∈ Set.Icc 0 τ, l2Norm (u' t) ≤ R) →
          ∀ t ∈ Set.Icc 0 τ, u' t =ᵐ[unitIntervalMeasure] u t := by
  let τ : ℝ := tauLowerBoundL2 D_f rho_f (controllerDK D_f) (controllerCK D_f rho_f)
    controllerUpsilonK N R (l2Norm u0)
  have hτ0 : 0 < τ :=
    tauLowerBoundL2_pos hf.D_f_pos hf.controllerDK_pos hf.controllerCK_pos hR hu0_lt
  exact ⟨τ, hτ0, le_rfl, local_wellposed_l2_on hf hN hR hu0 hu0_lt hτ0 le_rfl⟩

/-! ## Section 3: $L^2$ Time-Shift Concatenation, Maximal Solution, and Continuation -/

private lemma measurePreserving_shift_Icc (c a b : ℝ) :
    MeasurePreserving (fun x : ℝ ↦ x + c)
      (volume.restrict (Set.Icc (a - c) (b - c))) (volume.restrict (Set.Icc a b)) := by
  have hpre : (fun x : ℝ ↦ x + c) ⁻¹' Set.Icc a b = Set.Icc (a - c) (b - c) := by
    ext x; simp only [Set.mem_preimage, Set.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [← hpre]
  exact {
    measurable := measurable_add_const c
    map_eq := Measure.ext fun A hA ↦ by
      rw [Measure.map_apply (measurable_add_const c) hA,
        Measure.restrict_apply (hA.preimage (measurable_add_const c)), Measure.restrict_apply hA]
      exact (measurePreserving_add_right volume c).measure_preimage
        (hA.inter measurableSet_Icc).nullMeasurableSet }

private lemma isL2CanonicalMildSolOn_shift_concat
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f R : ℝ}
    (hf : PlantAssump f D_f rho_f)
    (hR : R ∈ Set.Ioo 0
      (rBar2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    {N : ℕ} {u0 : ℝ → ℝ} {t0 δ : ℝ}
    (ht0 : 0 ≤ t0) (_hδ : 0 ≤ δ) {u w : ℝ → ℝ → ℝ}
    (hu : IsL2CanonicalMildSolOn f N u0 t0 u)
    (hw : IsL2CanonicalMildSolOn f N (u t0) δ w)
    (hbu : ∀ t ∈ Set.Icc 0 t0, l2Norm (u t) ≤ R)
    (hbw : ∀ t ∈ Set.Icc 0 δ, l2Norm (w t) ≤ R) :
    let u_ext : ℝ → ℝ → ℝ := fun t x ↦ if t ≤ t0 then u t x else w (t - t0) x
    IsL2CanonicalMildSolOn f N u0 (t0 + δ) u_ext ∧
      ∀ t ∈ Set.Icc 0 (t0 + δ), l2Norm (u_ext t) ≤ R := by
  intro u_ext
  obtain ⟨_, _, _, _, hR_rho⟩ := rBar2_bounds hf hR
  have hmem_bd : ∀ t ∈ Set.Icc 0 (t0 + δ), MemL201 (u_ext t) ∧ l2Norm (u_ext t) ≤ R := fun t ht ↦ by
    by_cases hle : t ≤ t0
    · rw [show u_ext t = u t from funext fun x ↦ ite_eq_left_iff.mpr fun h ↦ absurd hle h]
      exact ⟨hu.memL201 ⟨ht.1, hle⟩, hbu t ⟨ht.1, hle⟩⟩
    · rw [show u_ext t = w (t - t0) from
        funext fun x ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hle]
      have hs : t - t0 ∈ Set.Icc 0 δ := ⟨by linarith [not_le.mp hle], by linarith [ht.2]⟩
      exact ⟨hw.memL201 hs, hbw (t - t0) hs⟩
  have hmem : ∀ t ∈ Set.Icc 0 (t0 + δ), MemL201 (u_ext t) := fun t ht ↦ (hmem_bd t ht).1
  have hbd_R : ∀ t ∈ Set.Icc 0 (t0 + δ), l2Norm (u_ext t) ≤ R := fun t ht ↦ (hmem_bd t ht).2
  obtain ⟨vu, hvu_meas, hvu_ae⟩ := hu.measurable_rep
  obtain ⟨vw, hvw_meas, hvw_ae⟩ := hw.measurable_rep
  let v_ext : ℝ → ℝ → ℝ := fun t x ↦ if t ≤ t0 then vu t x else vw (t - t0) x
  have hv_meas : Measurable (Function.uncurry v_ext) := by
    have hEq : Function.uncurry v_ext = fun p : ℝ × ℝ ↦
        if p.1 ≤ t0 then Function.uncurry vu p else Function.uncurry vw (p.1 - t0, p.2) := by
      ext ⟨t, x⟩; rfl
    rw [hEq]
    exact Measurable.ite (measurableSet_le measurable_fst measurable_const) hvu_meas
      (hvw_meas.comp ((measurable_fst.sub measurable_const).prodMk measurable_snd))
  have hv_ae : ∀ t ∈ Set.Icc 0 (t0 + δ), u_ext t =ᵐ[unitIntervalMeasure] v_ext t := fun t ht ↦ by
    by_cases hle : t ≤ t0
    · rw [show u_ext t = u t from funext fun x ↦ ite_eq_left_iff.mpr fun h ↦ absurd hle h,
        show v_ext t = vu t from funext fun x ↦ ite_eq_left_iff.mpr fun h ↦ absurd hle h]
      exact hvu_ae t ⟨ht.1, hle⟩
    · rw [show u_ext t = w (t - t0) from
          funext fun x ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hle,
        show v_ext t = vw (t - t0) from
          funext fun x ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hle]
      exact hvw_ae (t - t0) ⟨by linarith [not_le.mp hle], by linarith [ht.2]⟩
  have hcongr_u : ∀ {s : ℝ}, s ∈ Set.Icc 0 t0 → u_ext s = u s := fun {s} hs ↦
    funext fun y ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h
  have hae_mild : ∀ t ∈ Set.Icc 0 (t0 + δ),
      u_ext t =ᵐ[unitIntervalMeasure] mildOp f N u0 u_ext t := by
    intro t ht
    by_cases hle : t ≤ t0
    · rw [hcongr_u ⟨ht.1, hle⟩]
      refine (hu.ae_eq_mildOp ⟨ht.1, hle⟩).trans ?_
      rw [Filter.EventuallyEq, unitIntervalMeasure_def, ae_restrict_iff' measurableSet_Icc]
      exact Filter.Eventually.of_forall fun x hx ↦
        mildOp_congr_ae f N u0 (fun s hs ↦ by rw [hcongr_u hs]) ⟨ht.1, hle⟩ hx
    · have ht_gt : t0 < t := lt_of_not_ge hle
      set σ := t - t0
      have hσ : σ ∈ Set.Icc 0 δ := ⟨by linarith, by linarith [ht.2]⟩
      have hu_eq : u_ext t = w σ := funext fun x ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hle
      have hshift_u_t0 : (fun x ↦ u t0 (x + σ)) =ᵐ[volume.restrict (Set.Icc 0 (1 - σ))]
          fun x ↦ mildOp f N u0 u t0 (x + σ) := by
        have h_res := hu.ae_eq_mildOp ⟨ht0, le_rfl⟩
        rw [Filter.EventuallyEq, unitIntervalMeasure_def] at h_res
        have hmp := measurePreserving_shift_Icc σ σ 1
        rw [sub_self] at hmp
        exact hmp.quasiMeasurePreserving.ae (h_res.filter_mono
          (ae_mono (Measure.restrict_mono (Set.Icc_subset_Icc_left hσ.1) le_rfl)))
      have h_int_v : ∀ {x lo : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ lo → lo ≤ t →
          x + t - lo ≤ 1 →
          IntegrableOn (fun s ↦ plantF f (u_ext s) (x + t - s)) (Set.Icc lo t) volume :=
        fun {x lo} hx hlo _ hxhi ↦
          plantF_slice_integrableOn_l2 hf hR_rho ⟨v_ext, hv_meas, hv_ae⟩
            hmem hbd_R hlo le_rfl ht.2 hx (by linarith [hx.1]) hxhi
      have h_shift_int : ∀ (x lo : ℝ), 0 ≤ lo → lo ≤ σ → x + σ - lo ≤ 1 →
          (∫ r in Set.Icc lo σ, plantF f (w r) (x + σ - r)) =
            ∫ s in Set.Ioc (t0 + lo) t, plantF f (u_ext s) (x + t - s) := by
        intro x lo _ _ _
        have h_congr_Ioc : (∫ s in Set.Ioc (t0 + lo) t, plantF f (u_ext s) (x + t - s)) =
            ∫ s in Set.Ioc (t0 + lo) t, plantF f (w (s - t0)) (x + t - s) := by
          refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
          have hns : ¬ s ≤ t0 := not_le.mpr (by linarith [hs.1])
          rw [show u_ext s = w (s - t0) from
            funext fun y ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hns]
        rw [h_congr_Ioc, restrict_Ioc_eq_restrict_Icc]
        have hmp := measurePreserving_shift_Icc t0 (t0 + lo) t
        rw [show t0 + lo - t0 = lo by ring, show t - t0 = σ from rfl] at hmp
        refine Eq.trans ?_ (hmp.integral_comp (Homeomorph.addRight t0).measurableEmbedding
          (fun s ↦ plantF f (w (s - t0)) (x + t - s)))
        refine setIntegral_congr_fun measurableSet_Icc fun r _ ↦ ?_
        rw [show r + t0 - t0 = r by ring, show x + t - (r + t0) = x + σ - r by simp [σ]; ring]
      have h_int_u : ∀ (x lo : ℝ), 0 ≤ lo → lo ≤ t0 → x + t - lo ≤ 1 →
          (∫ s in Set.Icc lo t0, plantF f (u s) (x + t - s)) =
            ∫ s in Set.Icc lo t0, plantF f (u_ext s) (x + t - s) := fun x lo hlo _ _ ↦
        setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
          rw [hcongr_u ⟨hlo.trans hs.1, hs.2⟩]
      have hm_tail : ∀ x ∈ Set.Icc (0 : ℝ) 1, 1 < x + σ →
          mildOp f N (u t0) w σ x = mildOp f N u0 u_ext t x := fun x hx hgtσ ↦ by
        rw [mildOp_of_gt f N (u t0) w hgtσ,
          mildOp_of_gt f N u0 u_ext (by linarith [ht0, hgtσ])]
        have h_shift_lo : t0 + (σ - (1 - x)) = t - (1 - x) := by simp only [σ]; ring
        have h_not_le : ¬ t - (1 - x) ≤ t0 := not_le.mpr (by linarith [hgtσ])
        have h_uext_bdy : u_ext (t - (1 - x)) = w (σ - (1 - x)) := funext fun y ↦ by
          dsimp only [u_ext]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h h_not_le,
            show t - (1 - x) - t0 = σ - (1 - x) by simp [σ]; ring]
        have hshift := h_shift_int x (σ - (1 - x)) (by linarith [hgtσ])
          (by linarith [hx.2]) (by linarith)
        rw [h_shift_lo, restrict_Ioc_eq_restrict_Icc] at hshift
        rw [h_uext_bdy, hshift]
      have hm_eq : mildOp f N (u t0) w σ =ᵐ[unitIntervalMeasure] mildOp f N u0 u_ext t := by
        by_cases hσ1 : σ ≤ 1
        · have hae1 : ∀ᵐ x ∂volume.restrict (Set.Icc 0 (1 - σ)),
              mildOp f N (u t0) w σ x = mildOp f N u0 u_ext t x := by
            filter_upwards [hshift_u_t0, self_mem_ae_restrict measurableSet_Icc]
              with x hxt0 hxmem
            have hx : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hxmem.1, by linarith [hxmem.2, hσ.1]⟩
            have hxσ : x + σ ≤ 1 := by linarith [hxmem.2]
            rw [mildOp_of_le f N (u t0) w hxσ, hxt0]
            have hσ_shift : x + σ + t0 = x + t := by simp only [σ]; ring
            by_cases hxt : x + t ≤ 1
            · rw [mildOp_of_le f N u0 u (by linarith [hσ_shift]), mildOp_of_le f N u0 u_ext hxt]
              have h_left_eq : (∫ s in Set.Icc 0 t0, plantF f (u s) (x + σ + t0 - s)) =
                  ∫ s in Set.Icc 0 t0, plantF f (u_ext s) (x + t - s) := by
                simp_rw [hσ_shift]; exact h_int_u x 0 le_rfl ht0 (by linarith [hxt])
              have hint_tot := h_int_v hx le_rfl ht.1 (by linarith [hxt])
              have hdisj : Disjoint (Set.Icc 0 t0) (Set.Ioc t0 t) :=
                Set.disjoint_left.mpr fun _ h1' h2' ↦ h1'.2.not_gt h2'.1
              have h_union := setIntegral_union hdisj measurableSet_Ioc
                (hint_tot.mono_set (Set.Icc_subset_Icc_right ht_gt.le))
                (hint_tot.mono_set fun _ hr ↦ ⟨ht0.trans hr.1.le, hr.2⟩)
              rw [Set.Icc_union_Ioc_eq_Icc ht0 ht_gt.le] at h_union
              have hshift := h_shift_int x 0 le_rfl hσ.1 (by linarith [hxt])
              rw [add_zero] at hshift
              rw [h_left_eq, hσ_shift, hshift, add_assoc, ← h_union]
            · have hgt : 1 < x + t := lt_of_not_ge hxt
              rw [mildOp_of_gt f N u0 u (by linarith [hσ_shift]),
                mildOp_of_gt f N u0 u_ext hgt]
              have h_lo_eq : t0 - (1 - (x + σ)) = t - (1 - x) := by simp only [σ]; ring
              have h_lo_le : t - (1 - x) ≤ t0 := by linarith [hxσ]
              have h_lo_nn : 0 ≤ t - (1 - x) := by linarith
              rw [h_lo_eq, hσ_shift]
              have h_left_eq := h_int_u x (t - (1 - x)) h_lo_nn h_lo_le (by linarith)
              have hcongr_bdy : u (t - (1 - x)) = u_ext (t - (1 - x)) :=
                (hcongr_u ⟨h_lo_nn, h_lo_le⟩).symm
              have hint_tot := h_int_v hx h_lo_nn (by linarith [hx.2]) (by linarith)
              have hdisj : Disjoint (Set.Icc (t - (1 - x)) t0) (Set.Ioc t0 t) :=
                Set.disjoint_left.mpr fun _ h1' h2' ↦ h1'.2.not_gt h2'.1
              have h_union := setIntegral_union hdisj measurableSet_Ioc
                (hint_tot.mono_set (Set.Icc_subset_Icc_right ht_gt.le))
                (hint_tot.mono_set fun _ hr ↦ ⟨h_lo_le.trans hr.1.le, hr.2⟩)
              rw [Set.Icc_union_Ioc_eq_Icc h_lo_le ht_gt.le] at h_union
              have hshift := h_shift_int x 0 le_rfl hσ.1 (by linarith [hxσ])
              rw [add_zero] at hshift
              rw [hcongr_bdy, h_left_eq, hshift, add_assoc, ← h_union]
          have hae2 : ∀ᵐ x ∂volume.restrict (Set.Ioc (1 - σ) 1),
              mildOp f N (u t0) w σ x = mildOp f N u0 u_ext t x := by
            filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with x hxmem
            exact hm_tail x ⟨(sub_nonneg.mpr hσ1).trans hxmem.1.le, hxmem.2⟩
              (by linarith [hxmem.1])
          rw [Filter.EventuallyEq, unitIntervalMeasure_def,
            (Set.Icc_union_Ioc_eq_Icc (sub_nonneg.mpr hσ1) (by linarith [hσ.1])).symm,
            ae_restrict_union_iff]
          exact ⟨hae1, hae2⟩
        · have hσ_gt : 1 < σ := lt_of_not_ge hσ1
          rw [Filter.EventuallyEq, unitIntervalMeasure_def, ae_restrict_iff' measurableSet_Icc]
          exact Filter.Eventually.of_forall fun x hx ↦ hm_tail x hx (by linarith [hx.1, hσ_gt])
      rw [hu_eq]
      exact (hw.ae_eq_mildOp hσ).trans hm_eq
  exact ⟨(isL2CanonicalMildSolOn_iff _ _ _ _ _).mpr
    ⟨hmem, ⟨R, hR.1.le, hbd_R⟩, ⟨v_ext, hv_meas, hv_ae⟩, hae_mild⟩, hbd_R⟩

/-- Predicate asserting that `τ > 0` admits an $L^2$ canonical mild solution
remaining in $\overline{B}_R^{(2)}$. -/
def AdmissibleHorizonL2 (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    (R : ℝ) (u0 : ℝ → ℝ) (τ : ℝ) : Prop :=
  0 < τ ∧ ∃ u : ℝ → ℝ → ℝ, IsL2CanonicalMildSolOn f N u0 τ u ∧
    ∀ t ∈ Set.Icc 0 τ, l2Norm (u t) ≤ R

theorem admissibleHorizonL2_iff (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    (R : ℝ) (u0 : ℝ → ℝ) (τ : ℝ) :
    AdmissibleHorizonL2 f N R u0 τ ↔
      0 < τ ∧ ∃ u : ℝ → ℝ → ℝ, IsL2CanonicalMildSolOn f N u0 τ u ∧
        ∀ t ∈ Set.Icc 0 τ, l2Norm (u t) ≤ R := by rfl

/-- Maximal existence time $T_{\max}^{(2)} \in [0, \infty]$ of the $L^2$ canonical mild
solution inside $\overline{B}_R^{(2)}$. -/
noncomputable def tmaxL2 (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    (R : ℝ) (u0 : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ τ ∈ {τ : ℝ | AdmissibleHorizonL2 f N R u0 τ}, ENNReal.ofReal τ

theorem tmaxL2_def (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    (R : ℝ) (u0 : ℝ → ℝ) :
    tmaxL2 f N R u0 =
      ⨆ τ ∈ {τ : ℝ | AdmissibleHorizonL2 f N R u0 τ}, ENNReal.ofReal τ := by rfl

/-- Maximal $L^2$ canonical mild solution defined by gluing canonicalized local solutions inside
$\overline{B}_R^{(2)}$. -/
noncomputable def maximalMildSolL2 (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    (R : ℝ) (u0 : ℝ → ℝ) (t x : ℝ) : ℝ := by
  classical
  exact if h : ∃ τ : ℝ, AdmissibleHorizonL2 f N R u0 τ ∧ t ∈ Set.Icc 0 τ then
    if x ∈ Set.Icc (0 : ℝ) 1 then
      mildOp f N u0 h.choose_spec.1.2.choose t x
    else 0
  else 0

/-- Strict positivity $T_{\max}^{(2)} > 0$ of the maximal $L^2$ existence horizon. -/
theorem tmaxL2_pos
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f R : ℝ} {N : ℕ} {u0 : ℝ → ℝ}
    (hf : PlantAssump f D_f rho_f) (hN : 2 ≤ N)
    (hR : R ∈ Set.Ioo 0
      (rBar2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    (hu0 : MemL201 u0) (hu0_lt : l2Norm u0 < R) :
    0 < tmaxL2 f N R u0 := by
  obtain ⟨τ, hτ0, _, u, hu, hbu, _⟩ := exists_local_mildSol_l2 hf hN hR hu0 hu0_lt
  rw [tmaxL2_def]
  exact (ENNReal.ofReal_pos.mpr hτ0).trans_le
    (le_iSup₂ (f := fun τ _ ↦ ENNReal.ofReal τ) τ ⟨hτ0, u, hu, hbu⟩)

private lemma exists_admissibleL2_gt_of_lt_tmaxL2
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {N : ℕ} {R : ℝ} {u0 : ℝ → ℝ} {τ : ℝ}
    (hτ_lt : ENNReal.ofReal τ < tmaxL2 f N R u0) :
    ∃ τ' : ℝ, τ < τ' ∧ AdmissibleHorizonL2 f N R u0 τ' := by
  rw [tmaxL2_def] at hτ_lt
  obtain ⟨τ', hτ'⟩ := lt_iSup_iff.mp hτ_lt
  obtain ⟨hadm, hlt⟩ := lt_iSup_iff.mp hτ'
  have hτ_le : τ < τ' := by
    by_contra hle; push Not at hle
    exact hlt.not_ge (ENNReal.ofReal_le_ofReal hle)
  exact ⟨τ', hτ_le, hadm⟩

private lemma maximalMildSolL2_eq_mildOp_of_admissible
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f R : ℝ} {N : ℕ} {u0 : ℝ → ℝ}
    (hf : PlantAssump f D_f rho_f) (hN : 2 ≤ N)
    (hR : R ∈ Set.Ioo 0
      (rBar2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    {τ : ℝ} (hadm : AdmissibleHorizonL2 f N R u0 τ)
    {u : ℝ → ℝ → ℝ} (hu : IsL2CanonicalMildSolOn f N u0 τ u)
    (hbu : ∀ t ∈ Set.Icc 0 τ, l2Norm (u t) ≤ R)
    {t : ℝ} (ht : t ∈ Set.Icc 0 τ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    maximalMildSolL2 f N R u0 t x = mildOp f N u0 u t x := by
  classical
  have hex : ∃ τ' : ℝ, AdmissibleHorizonL2 f N R u0 τ' ∧ t ∈ Set.Icc 0 τ' := ⟨τ, hadm, ht⟩
  have hdef : maximalMildSolL2 f N R u0 t x =
      mildOp f N u0 hex.choose_spec.1.2.choose t x := by
    dsimp only [maximalMildSolL2]
    split_ifs
    rfl
  rw [hdef]
  set τ' := hex.choose
  set u' := hex.choose_spec.1.2.choose
  have ht' : t ∈ Set.Icc 0 τ' := hex.choose_spec.2
  have hu' : IsL2CanonicalMildSolOn f N u0 τ' u' := hex.choose_spec.1.2.choose_spec.1
  have hbu' : ∀ s ∈ Set.Icc 0 τ', l2Norm (u' s) ≤ R := hex.choose_spec.1.2.choose_spec.2
  have hae_s : ∀ s ∈ Set.Icc 0 t, u' s =ᵐ[unitIntervalMeasure] u s :=
    unique_l2CanonicalMildSolOn_of_le_R hf hN hR (hu'.mono ht'.2) (hu.mono ht.2)
      (fun s hs ↦ hbu' s ⟨hs.1, hs.2.trans ht'.2⟩)
      (fun s hs ↦ hbu s ⟨hs.1, hs.2.trans ht.2⟩)
  exact mildOp_congr_ae f N u0 hae_s ⟨ht.1, le_rfl⟩ hx

private lemma maximalMildSolL2_isL2CanonicalMildSolOn_of_admissible
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f R : ℝ} {N : ℕ} {u0 : ℝ → ℝ}
    (hf : PlantAssump f D_f rho_f) (hN : 2 ≤ N)
    (hR : R ∈ Set.Ioo 0
      (rBar2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    {τ : ℝ} (hadm : AdmissibleHorizonL2 f N R u0 τ) :
    IsL2CanonicalMildSolOn f N u0 τ (maximalMildSolL2 f N R u0) ∧
      ∀ t ∈ Set.Icc 0 τ, l2Norm (maximalMildSolL2 f N R u0 t) ≤ R := by
  have hadm' := hadm
  obtain ⟨_, u, hu, hbu⟩ := hadm
  have hae_eq : ∀ t ∈ Set.Icc 0 τ,
      maximalMildSolL2 f N R u0 t =ᵐ[unitIntervalMeasure] u t := fun t ht ↦
    (by
      rw [Filter.EventuallyEq, unitIntervalMeasure_def, ae_restrict_iff' measurableSet_Icc]
      exact Filter.Eventually.of_forall fun x hx ↦
        maximalMildSolL2_eq_mildOp_of_admissible hf hN hR hadm' hu hbu ht hx :
      maximalMildSolL2 f N R u0 t =ᵐ[unitIntervalMeasure] mildOp f N u0 u t).trans
      (hu.ae_eq_mildOp ht).symm
  have hmem : ∀ t ∈ Set.Icc 0 τ, MemL201 (maximalMildSolL2 f N R u0 t) := fun t ht ↦
    (memL201_def _).mpr (((memL201_def _).mp (hu.memL201 ht)).ae_eq (hae_eq t ht).symm)
  have hbd_R : ∀ t ∈ Set.Icc 0 τ, l2Norm (maximalMildSolL2 f N R u0 t) ≤ R := fun t ht ↦ by
    rw [l2Norm_congr_ae (hae_eq t ht)]; exact hbu t ht
  obtain ⟨v, hv_meas, hv_ae⟩ := hu.measurable_rep
  have hae_mild : ∀ t ∈ Set.Icc 0 τ,
      maximalMildSolL2 f N R u0 t =ᵐ[unitIntervalMeasure]
        mildOp f N u0 (maximalMildSolL2 f N R u0) t := by
    intro t ht
    rw [Filter.EventuallyEq, unitIntervalMeasure_def, ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    rw [maximalMildSolL2_eq_mildOp_of_admissible hf hN hR hadm' hu hbu ht hx]
    exact mildOp_congr_ae f N u0 (fun s hs ↦ (hae_eq s hs).symm) ht hx
  refine ⟨(isL2CanonicalMildSolOn_iff _ _ _ _ _).mpr ⟨hmem, ⟨R, hR.1.le, hbd_R⟩,
    ⟨v, hv_meas, fun t ht ↦ (hae_eq t ht).trans (hv_ae t ht)⟩, hae_mild⟩, hbd_R⟩

/-- The maximal trajectory `maximalMildSolL2` is an $L^2$ canonical mild solution on
`[0, T_max^(2))`. -/
theorem maximalMildSolL2_isL2CanonicalMildSolIio
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f R : ℝ} {N : ℕ} {u0 : ℝ → ℝ}
    (hf : PlantAssump f D_f rho_f) (hN : 2 ≤ N)
    (hR : R ∈ Set.Ioo 0
      (rBar2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    (_hu0 : MemL201 u0) (_hu0_lt : l2Norm u0 < R) :
    IsL2CanonicalMildSolIio f N u0 (tmaxL2 f N R u0) (maximalMildSolL2 f N R u0) := by
  rw [isL2CanonicalMildSolIio_iff]
  intro τ _ hτ_lt
  obtain ⟨τ', hτ_le, hadm⟩ := exists_admissibleL2_gt_of_lt_tmaxL2 hτ_lt
  exact (maximalMildSolL2_isL2CanonicalMildSolOn_of_admissible hf hN hR hadm).1.mono hτ_le.le

/-- Along `[0, T_max^(2))`, the maximal $L^2$ canonical mild solution stays inside
$\overline{B}_R^{(2)}$. -/
theorem maximalMildSolL2_l2Norm_le
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f R : ℝ} {N : ℕ} {u0 : ℝ → ℝ}
    (hf : PlantAssump f D_f rho_f) (hN : 2 ≤ N)
    (hR : R ∈ Set.Ioo 0
      (rBar2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    (_hu0 : MemL201 u0) (_hu0_lt : l2Norm u0 < R)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : ENNReal.ofReal t < tmaxL2 f N R u0) :
    l2Norm (maximalMildSolL2 f N R u0 t) ≤ R := by
  obtain ⟨τ', ht_le, hadm⟩ := exists_admissibleL2_gt_of_lt_tmaxL2 ht
  exact (maximalMildSolL2_isL2CanonicalMildSolOn_of_admissible hf hN hR hadm).2 t ⟨ht0, ht_le.le⟩

/-- $L^2$ continuation criterion inside a ball (Lemma 12 part 2): if `maximalMildSolL2`
satisfies a strict uniform bound `l2Norm (u t) ≤ q < R` on `[0, T_max^(2))`, then
`T_max^(2) = ⊤`. -/
theorem tmaxL2_eq_top_of_bound_lt
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f R q : ℝ} {N : ℕ} {u0 : ℝ → ℝ}
    (hf : PlantAssump f D_f rho_f) (hN : 2 ≤ N)
    (hR : R ∈ Set.Ioo 0
      (rBar2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    (hu0 : MemL201 u0) (hu0_lt : l2Norm u0 < R)
    (hq : q < R)
    (hbound : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < tmaxL2 f N R u0 →
      l2Norm (maximalMildSolL2 f N R u0 t) ≤ q) :
    tmaxL2 f N R u0 = ⊤ := by
  by_contra hne
  obtain ⟨_, _, _, _, hR_rho⟩ := rBar2_bounds hf hR
  set T : ℝ := (tmaxL2 f N R u0).toReal
  have hT_pos : 0 < T := ENNReal.toReal_pos (tmaxL2_pos hf hN hR hu0 hu0_lt).ne' hne
  have hT_eq : ENNReal.ofReal T = tmaxL2 f N R u0 := ENNReal.ofReal_toReal hne
  set q' : ℝ := max q 0
  have hq'_lt : q' < R := max_lt hq hR.1
  set τstar : ℝ := tauLowerBoundL2 D_f rho_f (controllerDK D_f) (controllerCK D_f rho_f)
    controllerUpsilonK N R q'
  have hτstar_pos : 0 < τstar :=
    tauLowerBoundL2_pos hf.D_f_pos hf.controllerDK_pos hf.controllerCK_pos hR hq'_lt
  set t0 : ℝ := max 0 (T - τstar / 2)
  have ht0_nn : 0 ≤ t0 := le_max_left _ _
  have ht0_lt_max : ENNReal.ofReal t0 < tmaxL2 f N R u0 := by
    rw [← hT_eq]
    exact ENNReal.ofReal_lt_ofReal_iff hT_pos |>.mpr (max_lt hT_pos (by linarith))
  have h_on_t0 : IsL2CanonicalMildSolOn f N u0 t0 (maximalMildSolL2 f N R u0) :=
    (isL2CanonicalMildSolIio_iff _ _ _ _ _).mp
      (maximalMildSolL2_isL2CanonicalMildSolIio hf hN hR hu0 hu0_lt) t0 ht0_nn ht0_lt_max
  have hbu_t0 : ∀ t ∈ Set.Icc 0 t0, l2Norm (maximalMildSolL2 f N R u0 t) ≤ R := fun t ht ↦
    maximalMildSolL2_l2Norm_le hf hN hR hu0 hu0_lt ht.1
      ((ENNReal.ofReal_le_ofReal ht.2).trans_lt ht0_lt_max)
  have hu_t0_le_q : l2Norm (maximalMildSolL2 f N R u0 t0) ≤ q' :=
    (hbound t0 ht0_nn ht0_lt_max).trans (le_max_left q 0)
  have hτstar_le : τstar ≤ tauLowerBoundL2 D_f rho_f (controllerDK D_f) (controllerCK D_f rho_f)
      controllerUpsilonK N R (l2Norm (maximalMildSolL2 f N R u0 t0)) := by
    dsimp only [τstar]; rw [tauLowerBoundL2_def, tauLowerBoundL2_def]
    refine min_le_min le_rfl (min_le_min ?_ le_rfl)
    have hBKN_nn := truncControllerBoundBKN_nonneg hf.controllerDK_pos.le
      hf.controllerCK_pos.le hR.1.le (Upsilon_K := controllerUpsilonK) N
    have hMF_pos := plantBoundMF_pos hf.D_f_pos ⟨hR.1, hR_rho.2⟩
    have hden_pos : 0 < truncControllerBoundBKN (controllerDK D_f) (controllerCK D_f rho_f)
        controllerUpsilonK N R + plantBoundMF D_f rho_f R := by linarith
    refine pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hq'_lt.le) hden_pos.le) ?_ 2
    exact div_le_div_of_nonneg_right (sub_le_sub_left hu_t0_le_q R) hden_pos.le
  obtain ⟨w, hw, hbw, _⟩ := local_wellposed_l2_on hf hN hR (h_on_t0.memL201 ⟨ht0_nn, le_rfl⟩)
    (lt_of_le_of_lt hu_t0_le_q hq'_lt) hτstar_pos hτstar_le
  obtain ⟨hconcat, hbconcat⟩ := isL2CanonicalMildSolOn_shift_concat hf hR ht0_nn hτstar_pos.le
    h_on_t0 hw hbu_t0 hbw
  have hext_pos : 0 < t0 + τstar := by linarith
  have h_le_tmax : ENNReal.ofReal (t0 + τstar) ≤ tmaxL2 f N R u0 := by
    rw [tmaxL2_def]
    exact le_iSup₂ (f := fun τ _ ↦ ENNReal.ofReal τ) (t0 + τstar) ⟨hext_pos, _, hconcat, hbconcat⟩
  have h_gt_tmax : tmaxL2 f N R u0 < ENNReal.ofReal (t0 + τstar) := by
    rw [← hT_eq]
    exact ENNReal.ofReal_lt_ofReal_iff hext_pos |>.mpr
      (by linarith [le_max_right (0 : ℝ) (T - τstar / 2)])
  exact h_gt_tmax.not_ge h_le_tmax

end Papers.arxiv_2607_04361
