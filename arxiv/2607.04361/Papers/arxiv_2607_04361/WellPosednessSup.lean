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

public import Papers.arxiv_2607_04361.SupNormOperators
public import Papers.arxiv_2607_04361.TransportSystem
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Closed-Loop Well-Posedness in $L^\infty(0, 1)$

This module establishes local well-posedness, arbitrary-horizon uniqueness in closed sup-norm
balls, time-shift invariance and concatenation, the maximal canonical mild solution on
$[0, T_{\max})$, and the continuation criterion inside a ball for the truncated Volterra
backstepping closed-loop system under standard Lean axioms.

## Main declarations

* `Papers.arxiv-2607.04361.local_wellposed_sup_on`,
  `Papers.arxiv-2607.04361.exists_local_mildSol_sup`: local existence, pointwise uniqueness on
  $[0, \tau] \times [0, 1]$, and explicit time lower bound `tauLowerBound`.
* `Papers.arxiv-2607.04361.unique_canonicalMildSolOn_of_le_R`: arbitrary-horizon uniqueness in
  $\overline{B}_R$ on $[0, T]$.
* `Papers.arxiv-2607.04361.AdmissibleHorizonSup`, `Papers.arxiv-2607.04361.tmaxSup`,
  `Papers.arxiv-2607.04361.maximalMildSol`, `Papers.arxiv-2607.04361.tmaxSup_pos`,
  `Papers.arxiv-2607.04361.maximalMildSol_isCanonicalMildSolIio`,
  `Papers.arxiv-2607.04361.maximalMildSol_linfNorm_le`: maximal canonical mild solution on
  $[0, T_{\max})$.
* `Papers.arxiv-2607.04361.tmaxSup_eq_top_of_bound_lt`: continuation criterion inside a ball
  (Lemma 8).

## Source correspondence

Formalizes Section 8 (`sec:wellposed`) of `arXiv:2607.04361v1`:
* Lemma 7 (`lem:wellposed`, `eq:tau_lb`): `local_wellposed_sup_on`,
  `exists_local_mildSol_sup`, `unique_canonicalMildSolOn_of_le_R`.
* Lemma 8 (`lem:continuation`, `eq:cont_hyp`): `AdmissibleHorizonSup`, `tmaxSup`,
  `maximalMildSol`, `tmaxSup_pos`, `maximalMildSol_isCanonicalMildSolIio`,
  `maximalMildSol_linfNorm_le`, `tmaxSup_eq_top_of_bound_lt`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter Finset
open scoped ENNReal Topology

namespace Papers.arxiv_2607_04361

/-! ## Section 1: Measurable Clamping, Picard Helpers, and Contraction Estimates -/

private lemma ae_mem_unitInterval :
    ∀ᵐ x ∂unitIntervalMeasure, x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [unitIntervalMeasure_def]
  exact self_mem_ae_restrict measurableSet_Icc

private lemma measurable_clamp {u0 : ℝ → ℝ} (hu0 : MemLinf01 u0) :
    let u0' := fun x ↦ max (-linfNorm u0) (min (linfNorm u0) (hu0.aestronglyMeasurable.mk u0 x))
    Measurable u0' ∧ u0' =ᵐ[unitIntervalMeasure] u0 ∧ ∀ z, |u0' z| ≤ linfNorm u0 := by
  intro u0'
  have hmk : Measurable (hu0.aestronglyMeasurable.mk u0) := hu0.aestronglyMeasurable.measurable_mk
  refine ⟨(measurable_const.max (measurable_const.min hmk)), ?_, fun z ↦ ?_⟩
  · filter_upwards [hu0.aestronglyMeasurable.ae_eq_mk, ae_abs_le_linfNorm hu0] with x hx hbd
    dsimp only [u0']
    rw [← hx]
    have hab : -linfNorm u0 ≤ u0 x ∧ u0 x ≤ linfNorm u0 := abs_le.mp hbd
    rw [min_eq_right hab.2, max_eq_right hab.1]
  · dsimp only [u0']
    have hnn : 0 ≤ linfNorm u0 := linfNorm_nonneg u0
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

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
    have hi : Measurable fun q : (ℝ × ℝ) × (Fin n → ℝ) ↦ q.2 i :=
      (measurable_pi_apply i).comp measurable_snd
    exact hv_meas.comp ((measurable_fst.comp measurable_fst).prodMk hi)
  exact ((hg_meas.mul htp).indicator hS).stronglyMeasurable.integral_prod_right'.measurable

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

private lemma measurable_mildOp {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f : ℝ}
    (hf : PlantAssump f D_f rho_f) (N : ℕ) {u0 : ℝ → ℝ} (hu0 : Measurable u0)
    {v : ℝ → ℝ → ℝ} (hv_meas : Measurable (Function.uncurry v)) :
    Measurable (Function.uncurry (mildOp f N u0 v)) := by
  have hF : Measurable fun p : ℝ × ℝ ↦ plantF f (v p.1) p.2 := measurable_plantF_comp hf hv_meas
  have hKN : Measurable fun p : ℝ × ℝ ↦ truncVolterraK f N (v p.1) p.2 :=
    measurable_truncVolterraK_comp hf N hv_meas
  have hset : MeasurableSet {p : ℝ × ℝ | p.2 + p.1 ≤ 1} :=
    measurableSet_le (measurable_snd.add measurable_fst) measurable_const
  have hIcc_int : ∀ (lo hi : ℝ × ℝ → ℝ), Measurable lo → Measurable hi →
      Measurable fun p : ℝ × ℝ ↦ ∫ s in Set.Icc (lo p) (hi p), plantF f (v s) (p.2 + p.1 - s) := by
    intro lo hi hlo hhi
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
    have hite : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
        if lo q.1 ≤ q.2 ∧ q.2 ≤ hi q.1 then plantF f (v q.2) (q.1.2 + q.1.1 - q.2) else 0) :=
      Measurable.ite hcond harg measurable_const
    exact hite.stronglyMeasurable.integral_prod_right'.measurable
  have hleft : Measurable fun p : ℝ × ℝ ↦
      u0 (p.2 + p.1) + ∫ s in Set.Icc 0 p.1, plantF f (v s) (p.2 + p.1 - s) :=
    (hu0.comp (measurable_snd.add measurable_fst)).add
      (hIcc_int (fun _ ↦ 0) (fun p ↦ p.1) measurable_const measurable_fst)
  have hright : Measurable fun p : ℝ × ℝ ↦
      truncVolterraK f N (v (p.1 - (1 - p.2))) 1 +
        ∫ s in Set.Icc (p.1 - (1 - p.2)) p.1, plantF f (v s) (p.2 + p.1 - s) := by
    have hshift : Measurable fun p : ℝ × ℝ ↦ p.1 - (1 - p.2) :=
      measurable_fst.sub (measurable_const.sub measurable_snd)
    refine (hKN.comp (hshift.prodMk measurable_const)).add ?_
    exact hIcc_int (fun p ↦ p.1 - (1 - p.2)) (fun p ↦ p.1) hshift measurable_fst
  have hEq : Function.uncurry (mildOp f N u0 v) = fun p : ℝ × ℝ ↦
      if p.2 + p.1 ≤ 1 then
        u0 (p.2 + p.1) + ∫ s in Set.Icc 0 p.1, plantF f (v s) (p.2 + p.1 - s)
      else
        truncVolterraK f N (v (p.1 - (1 - p.2))) 1 +
          ∫ s in Set.Icc (p.1 - (1 - p.2)) p.1, plantF f (v s) (p.2 + p.1 - s) := by
    ext ⟨t, x⟩; rw [Function.uncurry_apply_pair, mildOp_def]
  rw [hEq]
  exact Measurable.ite hset hleft hright

private lemma plantF_slice_integrableOn {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f R τ : ℝ}
    (hf : PlantAssump f D_f rho_f) (hR : R ∈ Set.Ico 0 rho_f) {v : ℝ → ℝ → ℝ}
    (hv_meas : Measurable (Function.uncurry v)) (hv_mem : ∀ s ∈ Set.Icc 0 τ, MemLinf01 (v s))
    (hv_bd : ∀ s ∈ Set.Icc 0 τ, linfNorm (v s) ≤ R) {a b t x : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ t) (ht : t ≤ τ)
    (hlo : x + t - b ≥ 0) (hhi : x + t - a ≤ 1) :
    IntegrableOn (fun s ↦ plantF f (v s) (x + t - s)) (Set.Icc a b) volume := by
  have hm : Measurable fun s ↦ plantF f (v s) (x + t - s) :=
    (measurable_plantF_comp hf hv_meas).comp
      (measurable_id.prodMk (measurable_const.sub measurable_id))
  refine Measure.integrableOn_of_bounded (isCompact_Icc.measure_lt_top.ne)
    hm.aestronglyMeasurable (M := plantBoundMF D_f rho_f R) ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Filter.Eventually.of_forall fun s hs ↦ ?_
  rw [Real.norm_eq_abs]
  have hs_τ : s ∈ Set.Icc 0 τ := ⟨ha.trans hs.1, (hs.2.trans hb).trans ht⟩
  exact abs_plantF_le hf hR (hv_mem s hs_τ) (hv_bd s hs_τ) ⟨by linarith [hs.2], by linarith [hs.1]⟩

private lemma mem_Ico_inv_CK_of_mem_Ioo_rBar {D_f rho_f R : ℝ}
    (hDf : 0 < D_f) (hrho : 0 < rho_f)
    (hR : R ∈ Set.Ioo 0
      (rBar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f)) :
    R ∈ Set.Ico 0 (1 / controllerCK D_f rho_f) :=
  ⟨hR.1.le, (mem_Ioo_rStar_of_mem_Ioo_rBar hR).2.trans
    (rStar_lt_inv_CK (controllerDK_pos hDf) (controllerCK_pos hDf hrho))⟩

private lemma mem_Ico_rho_of_mem_Ioo_rBar {D_f rho_f R : ℝ}
    (hR : R ∈ Set.Ioo 0
      (rBar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f)) :
    R ∈ Set.Ico 0 rho_f :=
  ⟨hR.1.le, lt_rho_f_of_mem_Ioo_rBar hR⟩

private lemma abs_mildOp_le_bound {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f R τ : ℝ}
    (hf : PlantAssump f D_f rho_f) {N : ℕ} (hN : 2 ≤ N)
    (hR : R ∈ Set.Ioo 0 (rBar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    {u0 : ℝ → ℝ} (hu0_bd : ∀ z, |u0 z| ≤ linfNorm u0)
    {v : ℝ → ℝ → ℝ} (hv_meas : Measurable (Function.uncurry v))
    (hv_mem : ∀ s ∈ Set.Icc 0 τ, MemLinf01 (v s)) (hv_bd : ∀ s ∈ Set.Icc 0 τ, linfNorm (v s) ≤ R)
    {t x : ℝ} (ht : t ∈ Set.Icc 0 τ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |mildOp f N u0 v t x| ≤
      max (linfNorm u0) (truncControllerBoundBKN (controllerDK D_f) (controllerCK D_f rho_f)
        controllerUpsilonK N R) + τ * plantBoundMF D_f rho_f R := by
  have hR_Ico := mem_Ico_inv_CK_of_mem_Ioo_rBar hf.D_f_pos hf.rho_f_pos hR
  have hR_rho := mem_Ico_rho_of_mem_Ioo_rBar hR
  have hMF_nn : 0 ≤ plantBoundMF D_f rho_f R :=
    (plantBoundMF_pos hf.D_f_pos ⟨hR.1, lt_rho_f_of_mem_Ioo_rBar hR⟩).le
  by_cases hxt : x + t ≤ 1
  · rw [mildOp_of_le f N u0 v hxt]
    have hint : IntegrableOn (fun s ↦ plantF f (v s) (x + t - s)) (Set.Icc 0 t) volume :=
      plantF_slice_integrableOn hf hR_rho hv_meas hv_mem hv_bd le_rfl le_rfl ht.2
        (by linarith [hx.1]) (by linarith [hxt])
    have hint_bd : |∫ s in Set.Icc 0 t, plantF f (v s) (x + t - s)| ≤
        τ * plantBoundMF D_f rho_f R := by
      refine abs_integral_le_integral_abs.trans ?_
      have hmono : (∫ s in Set.Icc 0 t, |plantF f (v s) (x + t - s)|) ≤
          ∫ _ in Set.Icc 0 t, plantBoundMF D_f rho_f R := by
        refine setIntegral_mono_on hint.abs
          (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
          measurableSet_Icc fun s hs ↦ abs_plantF_le hf hR_rho (hv_mem s ⟨hs.1, hs.2.trans ht.2⟩)
            (hv_bd s ⟨hs.1, hs.2.trans ht.2⟩) ⟨by linarith [hx.1, hs.2], by linarith [hxt, hs.1]⟩
      refine hmono.trans ?_
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal ht.1]
      exact mul_le_mul_of_nonneg_right ht.2 hMF_nn
    exact (abs_add_le _ _).trans (add_le_add ((hu0_bd _).trans (le_max_left _ _)) hint_bd)
  · have hgt : 1 < x + t := lt_of_not_ge hxt
    rw [mildOp_of_gt f N u0 v hgt]
    have ht_lo : 0 ≤ t - (1 - x) := by linarith
    have ht_τ : t - (1 - x) ∈ Set.Icc 0 τ := ⟨ht_lo, by linarith [hx.2, ht.2]⟩
    have hint : IntegrableOn (fun s ↦ plantF f (v s) (x + t - s))
        (Set.Icc (t - (1 - x)) t) volume :=
      plantF_slice_integrableOn hf hR_rho hv_meas hv_mem hv_bd ht_lo le_rfl ht.2
        (by linarith [hx.1]) (by linarith)
    have hint_bd : |∫ s in Set.Icc (t - (1 - x)) t, plantF f (v s) (x + t - s)| ≤
        τ * plantBoundMF D_f rho_f R := by
      refine abs_integral_le_integral_abs.trans ?_
      have hmono : (∫ s in Set.Icc (t - (1 - x)) t, |plantF f (v s) (x + t - s)|) ≤
          ∫ _ in Set.Icc (t - (1 - x)) t, plantBoundMF D_f rho_f R := by
        refine setIntegral_mono_on hint.abs
          (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
          measurableSet_Icc fun s hs ↦ abs_plantF_le hf hR_rho
            (hv_mem s ⟨ht_lo.trans hs.1, hs.2.trans ht.2⟩)
            (hv_bd s ⟨ht_lo.trans hs.1, hs.2.trans ht.2⟩)
            ⟨by linarith [hx.1, hs.2], by linarith [hs.1]⟩
      refine hmono.trans ?_
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
        show t - (t - (1 - x)) = 1 - x by ring, ENNReal.toReal_ofReal (by linarith [hx.2])]
      have hlen : 1 - x ≤ τ := by linarith [hx.2, ht.2, ht_lo]
      exact mul_le_mul_of_nonneg_right hlen hMF_nn
    have hKN := abs_truncVolterraK_unit_le hf hR_Ico (hv_mem (t - (1 - x)) ht_τ)
      (hv_bd (t - (1 - x)) ht_τ) hN
    exact (abs_add_le _ _).trans (add_le_add (hKN.trans (le_max_right _ _)) hint_bd)

private lemma abs_mildOp_sub_le {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f R τ : ℝ}
    (hf : PlantAssump f D_f rho_f) {N : ℕ} (hN : 2 ≤ N)
    (hR : R ∈ Set.Ioo 0 (rBar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    (u0 : ℝ → ℝ) {v₁ v₂ : ℝ → ℝ → ℝ}
    (hv₁_meas : Measurable (Function.uncurry v₁)) (hv₂_meas : Measurable (Function.uncurry v₂))
    (hv₁_mem : ∀ s ∈ Set.Icc 0 τ, MemLinf01 (v₁ s))
    (hv₂_mem : ∀ s ∈ Set.Icc 0 τ, MemLinf01 (v₂ s))
    (hv₁_bd : ∀ s ∈ Set.Icc 0 τ, linfNorm (v₁ s) ≤ R)
    (hv₂_bd : ∀ s ∈ Set.Icc 0 τ, linfNorm (v₂ s) ≤ R)
    {d : ℝ} (hd : ∀ s ∈ Set.Icc 0 τ, linfNorm (v₁ s - v₂ s) ≤ d)
    {t x : ℝ} (ht : t ∈ Set.Icc 0 τ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |mildOp f N u0 v₁ t x - mildOp f N u0 v₂ t x| ≤
      (truncControllerLipKN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N R +
        τ * plantLipLF D_f rho_f R) * d := by
  have hR_Ico := mem_Ico_inv_CK_of_mem_Ioo_rBar hf.D_f_pos hf.rho_f_pos hR
  have hR_rho := mem_Ico_rho_of_mem_Ioo_rBar hR
  have hKN_nn : 0 ≤ truncControllerLipKN (controllerDK D_f) (controllerCK D_f rho_f)
      controllerUpsilonK N R :=
    truncControllerLipKN_nonneg hf.controllerDK_pos.le hf.controllerCK_pos.le hR.1.le N
  have hLF_nn : 0 ≤ plantLipLF D_f rho_f R :=
    (plantLipLF_pos hf.D_f_pos ⟨hR.1, lt_rho_f_of_mem_Ioo_rBar hR⟩).le
  have hd_nn : 0 ≤ d := (linfNorm_nonneg _).trans (hd t ht)
  by_cases hxt : x + t ≤ 1
  · rw [mildOp_of_le f N u0 v₁ hxt, mildOp_of_le f N u0 v₂ hxt]
    have h1 := plantF_slice_integrableOn hf hR_rho hv₁_meas hv₁_mem hv₁_bd (x := x) le_rfl le_rfl
      ht.2 (by linarith [hx.1]) (by linarith [hxt])
    have h2 := plantF_slice_integrableOn hf hR_rho hv₂_meas hv₂_mem hv₂_bd (x := x) le_rfl le_rfl
      ht.2 (by linarith [hx.1]) (by linarith [hxt])
    rw [add_sub_add_left_eq_sub, ← integral_sub h1 h2]
    refine abs_integral_le_integral_abs.trans ?_
    have hmono : (∫ s in Set.Icc 0 t, |plantF f (v₁ s) (x + t - s) -
        plantF f (v₂ s) (x + t - s)|) ≤ ∫ _ in Set.Icc 0 t, plantLipLF D_f rho_f R * d := by
      refine setIntegral_mono_on (h1.sub h2).abs
        (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc fun s hs ↦ ?_
      have hs_τ : s ∈ Set.Icc 0 τ := ⟨hs.1, hs.2.trans ht.2⟩
      have hlip := abs_plantF_sub_le hf hR_rho (hv₁_mem s hs_τ) (hv₂_mem s hs_τ)
        (hv₁_bd s hs_τ) (hv₂_bd s hs_τ) (x := x + t - s)
        ⟨by linarith [hx.1, hs.2], by linarith [hxt, hs.1]⟩
      exact hlip.trans (mul_le_mul_of_nonneg_left (hd s hs_τ) hLF_nn)
    refine hmono.trans ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal ht.1]
    have hle1 : t * (plantLipLF D_f rho_f R * d) ≤ τ * (plantLipLF D_f rho_f R * d) :=
      mul_le_mul_of_nonneg_right ht.2 (mul_nonneg hLF_nn hd_nn)
    nlinarith [mul_nonneg hKN_nn hd_nn]
  · have hgt : 1 < x + t := lt_of_not_ge hxt
    rw [mildOp_of_gt f N u0 v₁ hgt, mildOp_of_gt f N u0 v₂ hgt]
    have ht_lo : 0 ≤ t - (1 - x) := by linarith
    have ht_τ : t - (1 - x) ∈ Set.Icc 0 τ := ⟨ht_lo, by linarith [hx.2, ht.2]⟩
    have h1 := plantF_slice_integrableOn hf hR_rho hv₁_meas hv₁_mem hv₁_bd (x := x) ht_lo le_rfl
      ht.2 (by linarith [hx.1]) (by linarith)
    have h2 := plantF_slice_integrableOn hf hR_rho hv₂_meas hv₂_mem hv₂_bd (x := x) ht_lo le_rfl
      ht.2 (by linarith [hx.1]) (by linarith)
    have hsub_eq :
        (truncVolterraK f N (v₁ (t - (1 - x))) 1 +
            ∫ s in Set.Icc (t - (1 - x)) t, plantF f (v₁ s) (x + t - s)) -
          (truncVolterraK f N (v₂ (t - (1 - x))) 1 +
            ∫ s in Set.Icc (t - (1 - x)) t, plantF f (v₂ s) (x + t - s)) =
        (truncVolterraK f N (v₁ (t - (1 - x))) 1 - truncVolterraK f N (v₂ (t - (1 - x))) 1) +
          ∫ s in Set.Icc (t - (1 - x)) t,
            plantF f (v₁ s) (x + t - s) - plantF f (v₂ s) (x + t - s) := by
      rw [integral_sub h1 h2]; ring
    rw [hsub_eq]
    have hKN := (abs_truncVolterraK_unit_sub_le hf hR_Ico (hv₁_mem _ ht_τ) (hv₂_mem _ ht_τ)
      (hv₁_bd _ ht_τ) (hv₂_bd _ ht_τ) hN).trans
      (mul_le_mul_of_nonneg_left (hd _ ht_τ) hKN_nn)
    have hint_bd : |∫ s in Set.Icc (t - (1 - x)) t,
        plantF f (v₁ s) (x + t - s) - plantF f (v₂ s) (x + t - s)| ≤
        τ * (plantLipLF D_f rho_f R * d) := by
      refine abs_integral_le_integral_abs.trans ?_
      have hmono : (∫ s in Set.Icc (t - (1 - x)) t,
          |plantF f (v₁ s) (x + t - s) - plantF f (v₂ s) (x + t - s)|) ≤
          ∫ _ in Set.Icc (t - (1 - x)) t, plantLipLF D_f rho_f R * d := by
        refine setIntegral_mono_on (h1.sub h2).abs
          (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc
          fun s hs ↦ ?_
        have hs_τ : s ∈ Set.Icc 0 τ := ⟨ht_lo.trans hs.1, hs.2.trans ht.2⟩
        have hlip := abs_plantF_sub_le hf hR_rho (hv₁_mem s hs_τ) (hv₂_mem s hs_τ)
          (hv₁_bd s hs_τ) (hv₂_bd s hs_τ) (x := x + t - s)
          ⟨by linarith [hx.1, hs.2], by linarith [hs.1]⟩
        exact hlip.trans (mul_le_mul_of_nonneg_left (hd s hs_τ) hLF_nn)
      refine hmono.trans ?_
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
        show t - (t - (1 - x)) = 1 - x by ring, ENNReal.toReal_ofReal (by linarith [hx.2])]
      exact mul_le_mul_of_nonneg_right (by linarith [hx.2, ht.2, ht_lo]) (mul_nonneg hLF_nn hd_nn)
    exact (abs_add_le _ _).trans ((add_le_add hKN hint_bd).trans_eq (by ring))

private lemma mildOp_theta_lt_one {D_f rho_f R τ : ℝ} {N : ℕ}
    (hDf : 0 < D_f) (hCK : 0 < controllerCK D_f rho_f) (hDK : 0 < controllerDK D_f)
    (hR : R ∈ Set.Ioo 0 (rBar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    (hτ : τ ≤ (1 - truncControllerLipKN (controllerDK D_f) (controllerCK D_f rho_f)
        controllerUpsilonK N R) / (2 * plantLipLF D_f rho_f R)) :
    truncControllerLipKN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N R +
      τ * plantLipLF D_f rho_f R < 1 := by
  have hR_star := mem_Ioo_rStar_of_mem_Ioo_rBar hR
  have hR_Ico : R ∈ Set.Ico 0 (1 / controllerCK D_f rho_f) :=
    ⟨hR.1.le, hR_star.2.trans (rStar_lt_inv_CK hDK hCK)⟩
  have hR_rho : R ∈ Set.Ioo 0 rho_f := ⟨hR.1, lt_rho_f_of_mem_Ioo_rBar hR⟩
  have hKN_lt : truncControllerLipKN (controllerDK D_f) (controllerCK D_f rho_f)
      controllerUpsilonK N R < 1 :=
    (truncControllerLipKN_le_lipK hDK hCK hR_Ico).trans_lt (lipK_lt_one hDK hCK hR_star)
  have hLF_pos : 0 < plantLipLF D_f rho_f R := plantLipLF_pos hDf hR_rho
  have hmul : τ * plantLipLF D_f rho_f R ≤
      (1 - truncControllerLipKN (controllerDK D_f) (controllerCK D_f rho_f)
        controllerUpsilonK N R) / 2 := by
    have h1 := mul_le_mul_of_nonneg_right hτ hLF_pos.le
    refine h1.trans_eq ?_
    field_simp [hLF_pos.ne']
  linarith

private lemma mildOp_selfMap_bound {D_f rho_f R u0Norm τ : ℝ} {N : ℕ}
    (hDf : 0 < D_f) (hR : R ∈ Set.Ioo 0
      (rBar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    (hτ : τ ≤ (R - max u0Norm (truncControllerBoundBKN (controllerDK D_f)
        (controllerCK D_f rho_f) controllerUpsilonK N R)) / plantBoundMF D_f rho_f R) :
    max u0Norm (truncControllerBoundBKN (controllerDK D_f) (controllerCK D_f rho_f)
        controllerUpsilonK N R) + τ * plantBoundMF D_f rho_f R ≤ R := by
  have hR_rho : R ∈ Set.Ioo 0 rho_f := ⟨hR.1, lt_rho_f_of_mem_Ioo_rBar hR⟩
  have hMF_pos : 0 < plantBoundMF D_f rho_f R := plantBoundMF_pos hDf hR_rho
  have hmul : τ * plantBoundMF D_f rho_f R ≤
      R - max u0Norm (truncControllerBoundBKN (controllerDK D_f) (controllerCK D_f rho_f)
        controllerUpsilonK N R) := by
    have h1 := mul_le_mul_of_nonneg_right hτ hMF_pos.le
    refine h1.trans_eq ?_
    rw [div_mul_cancel₀ _ hMF_pos.ne']
  linarith

/-! ## Section 2: Arbitrary-Horizon Uniqueness and Local Well-Posedness (Lemma 7) -/

private lemma eq_on_add_step_of_le_R
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f R T : ℝ} {N : ℕ} {u0 : ℝ → ℝ}
    (hf : PlantAssump f D_f rho_f) (hN : 2 ≤ N)
    (hR : R ∈ Set.Ioo 0
      (rBar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsCanonicalMildSolOn f N u0 T u₁)
    (hu₂ : IsCanonicalMildSolOn f N u0 T u₂)
    (hb₁ : ∀ t ∈ Set.Icc 0 T, linfNorm (u₁ t) ≤ R)
    (hb₂ : ∀ t ∈ Set.Icc 0 T, linfNorm (u₂ t) ≤ R)
    {a : ℝ} (_ha0 : 0 ≤ a)
    (hprev : ∀ t ∈ Set.Icc 0 (min a T), ∀ x ∈ Set.Icc (0 : ℝ) 1, u₁ t x = u₂ t x) :
    let δ := (1 - truncControllerLipKN (controllerDK D_f) (controllerCK D_f rho_f)
      controllerUpsilonK N R) / (2 * plantLipLF D_f rho_f R)
    ∀ t ∈ Set.Icc 0 (min (a + δ) T), ∀ x ∈ Set.Icc (0 : ℝ) 1, u₁ t x = u₂ t x := by
  intro δ t ht x hx
  have hDK : 0 < controllerDK D_f := hf.controllerDK_pos
  have hCK : 0 < controllerCK D_f rho_f := hf.controllerCK_pos
  have hR_Ico := mem_Ico_inv_CK_of_mem_Ioo_rBar hf.D_f_pos hf.rho_f_pos hR
  have hR_rho := mem_Ico_rho_of_mem_Ioo_rBar hR
  have hKN_nn : 0 ≤ truncControllerLipKN (controllerDK D_f) (controllerCK D_f rho_f)
      controllerUpsilonK N R := truncControllerLipKN_nonneg hDK.le hCK.le hR.1.le N
  have hKN_lt : truncControllerLipKN (controllerDK D_f) (controllerCK D_f rho_f)
      controllerUpsilonK N R < 1 :=
    (truncControllerLipKN_le_lipK hDK hCK hR_Ico).trans_lt
      (lipK_lt_one hDK hCK (mem_Ioo_rStar_of_mem_Ioo_rBar hR))
  have hLF_pos : 0 < plantLipLF D_f rho_f R :=
    plantLipLF_pos hf.D_f_pos ⟨hR.1, lt_rho_f_of_mem_Ioo_rBar hR⟩
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hKN_lt) (mul_pos zero_lt_two hLF_pos)
  set θ : ℝ := truncControllerLipKN (controllerDK D_f) (controllerCK D_f rho_f)
    controllerUpsilonK N R + δ * plantLipLF D_f rho_f R
  have hθ_nn : 0 ≤ θ := add_nonneg hKN_nn (mul_nonneg hδ_pos.le hLF_pos.le)
  have hθ_lt : θ < 1 := mildOp_theta_lt_one hf.D_f_pos hCK hDK hR le_rfl
  set b := min (a + δ) T
  obtain ⟨v₁, hv₁_meas, hv₁_ae⟩ := hu₁.measurable_rep
  obtain ⟨v₂, hv₂_meas, hv₂_ae⟩ := hu₂.measurable_rep
  have h_ae_v : ∀ s ∈ Set.Icc 0 b, v₁ s =ᵐ[unitIntervalMeasure] u₁ s ∧
      v₂ s =ᵐ[unitIntervalMeasure] u₂ s := by
    intro s hs
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
    exact ⟨(hv₁_ae s hsT).symm, (hv₂_ae s hsT).symm⟩
  have h_mem_v : ∀ s ∈ Set.Icc 0 b, MemLinf01 (v₁ s) ∧ MemLinf01 (v₂ s) := by
    intro s hs
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
    have hm₁ := hu₁.memLinf01 hsT
    have hm₂ := hu₂.memLinf01 hsT
    rw [memLinf01_def] at hm₁ hm₂ ⊢
    exact ⟨hm₁.ae_eq (h_ae_v s hs).1.symm, hm₂.ae_eq (h_ae_v s hs).2.symm⟩
  have h_bd_v : ∀ s ∈ Set.Icc 0 b, linfNorm (v₁ s) ≤ R ∧ linfNorm (v₂ s) ≤ R := by
    intro s hs
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
    rw [linfNorm_def, linfNorm_def, eLpNorm_congr_ae (h_ae_v s hs).1,
      eLpNorm_congr_ae (h_ae_v s hs).2, ← linfNorm_def, ← linfNorm_def]
    exact ⟨hb₁ s hsT, hb₂ s hsT⟩
  have h_step_bd : ∀ d : ℝ, 0 ≤ d →
      (∀ s ∈ Set.Icc 0 b, linfNorm (u₁ s - u₂ s) ≤ d) →
      ∀ s ∈ Set.Icc 0 b, ∀ y ∈ Set.Icc (0 : ℝ) 1, |u₁ s y - u₂ s y| ≤ θ * d := by
    intro d hd_nn hd s hs y hy
    by_cases hsa : s ≤ min a T
    · rw [hprev s ⟨hs.1, hsa⟩ y hy, sub_self, abs_zero]
      exact mul_nonneg hθ_nn hd_nn
    · have hs_gt : min a T < s := lt_of_not_ge hsa
      have ha_lt_T : a < T := by
        by_contra hT_le_a; push Not at hT_le_a
        rw [min_eq_right hT_le_a] at hs_gt
        linarith [hs.2, min_le_right (a + δ) T]
      have hsa_gt : a < s := by rwa [min_eq_left ha_lt_T.le] at hs_gt
      have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
      rw [hu₁.eq_mildOp hsT hy, hu₂.eq_mildOp hsT hy]
      rw [mildOp_congr_ae f N u0 (fun r hr ↦ (h_ae_v r hr).1.symm) hs hy,
        mildOp_congr_ae f N u0 (fun r hr ↦ (h_ae_v r hr).2.symm) hs hy]
      have h_linf_d : ∀ r ∈ Set.Icc 0 b, linfNorm (v₁ r - v₂ r) ≤
          if r ≤ a then 0 else d := by
        intro r hr
        split_ifs with hra
        · refine linfNorm_le_of_ae_bound le_rfl ?_
          filter_upwards [(h_ae_v r hr).1, (h_ae_v r hr).2, ae_mem_unitInterval]
            with z hz1 hz2 hzx
          have hr_min : r ∈ Set.Icc 0 (min a T) := ⟨hr.1, le_min hra (hra.trans ha_lt_T.le)⟩
          simp only [Pi.sub_apply]
          rw [hz1, hz2, hprev r hr_min z hzx, sub_self, abs_zero]
        · rw [linfNorm_def, eLpNorm_congr_ae ((h_ae_v r hr).1.sub (h_ae_v r hr).2), ← linfNorm_def]
          exact hd r hr
      have h_eq_F : ∀ r ∈ Set.Icc 0 a, ∀ z ∈ Set.Icc (0 : ℝ) 1,
          plantF f (v₁ r) z = plantF f (v₂ r) z := by
        intro r hr z hz
        have hr_b : r ∈ Set.Icc 0 b := ⟨hr.1, (hr.2.trans hsa_gt.le).trans hs.2⟩
        refine plantF_congr_ae f ?_ hz
        filter_upwards [(h_ae_v r hr_b).1, (h_ae_v r hr_b).2, ae_mem_unitInterval]
          with w hw1 hw2 hwx
        rw [hw1, hw2, hprev r ⟨hr.1, le_min hr.2 (hr.2.trans ha_lt_T.le)⟩ w hwx]
      have h_split_int : ∀ (lo : ℝ) (hlo : 0 ≤ lo) (hlos : lo ≤ s)
          (hxlo : y + s - s ≥ 0) (hxhi : y + s - lo ≤ 1),
          |(∫ r in Set.Icc lo s, plantF f (v₁ r) (y + s - r)) -
              ∫ r in Set.Icc lo s, plantF f (v₂ r) (y + s - r)| ≤
            δ * (plantLipLF D_f rho_f R * d) := by
        intro lo hlo hlos hxlo hxhi
        have h1 := plantF_slice_integrableOn hf hR_rho hv₁_meas
          (fun r hr ↦ (h_mem_v r hr).1) (fun r hr ↦ (h_bd_v r hr).1) (x := y)
          hlo le_rfl hs.2 hxlo hxhi
        have h2 := plantF_slice_integrableOn hf hR_rho hv₂_meas
          (fun r hr ↦ (h_mem_v r hr).2) (fun r hr ↦ (h_bd_v r hr).2) (x := y)
          hlo le_rfl hs.2 hxlo hxhi
        rw [← integral_sub h1 h2]
        have hlo_a : (∫ r in Set.Icc (max lo a) s,
              plantF f (v₁ r) (y + s - r) - plantF f (v₂ r) (y + s - r)) =
            ∫ r in Set.Icc lo s,
              plantF f (v₁ r) (y + s - r) - plantF f (v₂ r) (y + s - r) := by
          rcases le_total lo a with hloa | halo
          · rw [max_eq_right hloa]
            have hun : Set.Icc lo a ∪ Set.Ioc a s = Set.Icc lo s :=
              Set.Icc_union_Ioc_eq_Icc hloa hsa_gt.le
            have hdisj : Disjoint (Set.Icc lo a) (Set.Ioc a s) :=
              Set.disjoint_left.mpr fun _ h1' h2' ↦ h1'.2.not_gt h2'.1
            have hint1 : IntegrableOn (fun r ↦ plantF f (v₁ r) (y + s - r) -
                plantF f (v₂ r) (y + s - r)) (Set.Icc lo a) volume :=
              (h1.sub h2).mono_set (Set.Icc_subset_Icc_right hsa_gt.le)
            have hint2 : IntegrableOn (fun r ↦ plantF f (v₁ r) (y + s - r) -
                plantF f (v₂ r) (y + s - r)) (Set.Ioc a s) volume :=
              (h1.sub h2).mono_set fun _ hr ↦ ⟨hloa.trans hr.1.le, hr.2⟩
            rw [← hun, setIntegral_union hdisj measurableSet_Ioc hint1 hint2]
            have hzero1 : (∫ r in Set.Icc lo a,
                plantF f (v₁ r) (y + s - r) - plantF f (v₂ r) (y + s - r)) = 0 := by
              refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
              rw [h_eq_F r ⟨hlo.trans hr.1, hr.2⟩ _ ⟨by linarith [hy.1, hr.2, hsa_gt],
                by linarith [hxhi, hlo, hr.1]⟩, sub_self]
            rw [hzero1, zero_add, restrict_Ioc_eq_restrict_Icc]
          · rw [max_eq_left halo]
        rw [← hlo_a]
        refine abs_integral_le_integral_abs.trans ?_
        have hsub_int : IntegrableOn (fun r ↦ |plantF f (v₁ r) (y + s - r) -
            plantF f (v₂ r) (y + s - r)|) (Set.Icc (max lo a) s) volume :=
          ((h1.sub h2).mono_set (Set.Icc_subset_Icc_left (le_max_left lo a))).abs
        have hmono : (∫ r in Set.Icc (max lo a) s,
              |plantF f (v₁ r) (y + s - r) - plantF f (v₂ r) (y + s - r)|) ≤
            ∫ _ in Set.Icc (max lo a) s, plantLipLF D_f rho_f R * d := by
          refine setIntegral_mono_on hsub_int
            (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
            measurableSet_Icc fun r hr ↦ ?_
          have hr_lo : lo ≤ r := (le_max_left lo a).trans hr.1
          have hr_b : r ∈ Set.Icc 0 b := ⟨hlo.trans hr_lo, hr.2.trans hs.2⟩
          have hlip := abs_plantF_sub_le hf hR_rho (h_mem_v r hr_b).1 (h_mem_v r hr_b).2
            (h_bd_v r hr_b).1 (h_bd_v r hr_b).2 (x := y + s - r)
            ⟨by linarith [hy.1, hr.2], by linarith [hxhi, hr_lo]⟩
          have hrd : linfNorm (v₁ r - v₂ r) ≤ d := by
            refine (h_linf_d r hr_b).trans ?_
            split_ifs <;> [exact hd_nn; exact le_rfl]
          exact hlip.trans (mul_le_mul_of_nonneg_left hrd hLF_pos.le)
        refine hmono.trans ?_
        have hma : max lo a ≤ s := max_le hlos hsa_gt.le
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hma)]
        have hlen : s - max lo a ≤ δ := by
          linarith [le_max_right lo a, hs.2, min_le_left (a + δ) T]
        exact mul_le_mul_of_nonneg_right hlen (mul_nonneg hLF_pos.le hd_nn)
      by_cases hys : y + s ≤ 1
      · rw [mildOp_of_le f N u0 v₁ hys, mildOp_of_le f N u0 v₂ hys, add_sub_add_left_eq_sub]
        have hint := h_split_int 0 le_rfl hs.1 (by linarith [hy.1]) (by linarith [hys])
        refine hint.trans ?_
        have h0 : 0 ≤ truncControllerLipKN (controllerDK D_f) (controllerCK D_f rho_f)
            controllerUpsilonK N R * d := mul_nonneg hKN_nn hd_nn
        dsimp only [θ]
        linarith
      · have hgt : 1 < y + s := lt_of_not_ge hys
        rw [mildOp_of_gt f N u0 v₁ hgt, mildOp_of_gt f N u0 v₂ hgt]
        have hs_lo : 0 ≤ s - (1 - y) := by linarith
        have hs_b : s - (1 - y) ∈ Set.Icc 0 b := ⟨hs_lo, by linarith [hy.2, hs.2]⟩
        have hsub_eq :
            (truncVolterraK f N (v₁ (s - (1 - y))) 1 +
                ∫ r in Set.Icc (s - (1 - y)) s, plantF f (v₁ r) (y + s - r)) -
              (truncVolterraK f N (v₂ (s - (1 - y))) 1 +
                ∫ r in Set.Icc (s - (1 - y)) s, plantF f (v₂ r) (y + s - r)) =
            (truncVolterraK f N (v₁ (s - (1 - y))) 1 -
                truncVolterraK f N (v₂ (s - (1 - y))) 1) +
              ((∫ r in Set.Icc (s - (1 - y)) s, plantF f (v₁ r) (y + s - r)) -
                ∫ r in Set.Icc (s - (1 - y)) s, plantF f (v₂ r) (y + s - r)) := by ring
        rw [hsub_eq]
        have hKN := abs_truncVolterraK_unit_sub_le hf hR_Ico (h_mem_v _ hs_b).1 (h_mem_v _ hs_b).2
          (h_bd_v _ hs_b).1 (h_bd_v _ hs_b).2 hN
        have h_linf_bd : linfNorm (v₁ (s - (1 - y)) - v₂ (s - (1 - y))) ≤ d := by
          refine (h_linf_d _ hs_b).trans ?_
          split_ifs <;> [exact hd_nn; exact le_rfl]
        have hKN' := hKN.trans (mul_le_mul_of_nonneg_left h_linf_bd hKN_nn)
        have hint := h_split_int (s - (1 - y)) hs_lo (by linarith [hy.2]) (by linarith [hy.1])
          (by linarith)
        refine (abs_add_le _ _).trans ((add_le_add hKN' hint).trans_eq ?_)
        dsimp only [θ]; ring
  have h_linf_iter : ∀ k : ℕ, ∀ s ∈ Set.Icc 0 b,
      linfNorm (u₁ s - u₂ s) ≤ θ ^ k * (2 * R) := by
    intro k
    induction k with
    | zero =>
      intro s hs
      have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
      rw [pow_zero, one_mul]
      have hsub := linfNorm_sub_le (hu₁.memLinf01 hsT) (hu₂.memLinf01 hsT)
      linarith [hb₁ s hsT, hb₂ s hsT]
    | succ k ih =>
      intro s hs
      have hd_nn : 0 ≤ θ ^ k * (2 * R) := mul_nonneg (pow_nonneg hθ_nn k) (by linarith [hR.1])
      refine linfNorm_le_of_forall_Icc (mul_nonneg (pow_nonneg hθ_nn _) (by linarith [hR.1]))
        fun y hy ↦ ?_
      rw [pow_succ', mul_assoc]
      exact h_step_bd (θ ^ k * (2 * R)) hd_nn ih s hs y hy
  have h_zero : ∀ s ∈ Set.Icc 0 b, linfNorm (u₁ s - u₂ s) = 0 := by
    intro s hs
    have hle : linfNorm (u₁ s - u₂ s) ≤ 0 := by
      have htend : Tendsto (fun k : ℕ ↦ θ ^ k * (2 * R)) atTop (𝓝 (0 * (2 * R))) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_nn hθ_lt).mul tendsto_const_nhds
      rw [zero_mul] at htend
      exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun k ↦ h_linf_iter k s hs
    exact le_antisymm hle (linfNorm_nonneg _)
  have h_step_zero := h_step_bd 0 le_rfl (fun s hs ↦ (h_zero s hs).le) t ht x hx
  rw [mul_zero] at h_step_zero
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h_step_zero)

/-- Arbitrary-horizon uniqueness of canonical mild solutions inside the closed sup-norm ball
$\overline{B}_R$ on $[0, T]$. -/
theorem unique_canonicalMildSolOn_of_le_R
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f R T : ℝ} {N : ℕ} {u0 : ℝ → ℝ}
    (hf : PlantAssump f D_f rho_f) (hN : 2 ≤ N)
    (hR : R ∈ Set.Ioo 0
      (rBar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsCanonicalMildSolOn f N u0 T u₁)
    (hu₂ : IsCanonicalMildSolOn f N u0 T u₂)
    (hb₁ : ∀ t ∈ Set.Icc 0 T, linfNorm (u₁ t) ≤ R)
    (hb₂ : ∀ t ∈ Set.Icc 0 T, linfNorm (u₂ t) ≤ R) :
    ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc (0 : ℝ) 1, u₁ t x = u₂ t x := by
  by_cases hT0 : T < 0
  · intro t ht; linarith [ht.1, ht.2]
  · push Not at hT0
    have hR_Ico := mem_Ico_inv_CK_of_mem_Ioo_rBar hf.D_f_pos hf.rho_f_pos hR
    have hKN_lt : truncControllerLipKN (controllerDK D_f) (controllerCK D_f rho_f)
        controllerUpsilonK N R < 1 :=
      (truncControllerLipKN_le_lipK hf.controllerDK_pos hf.controllerCK_pos hR_Ico).trans_lt
        (lipK_lt_one hf.controllerDK_pos hf.controllerCK_pos (mem_Ioo_rStar_of_mem_Ioo_rBar hR))
    have hLF_pos : 0 < plantLipLF D_f rho_f R :=
      plantLipLF_pos hf.D_f_pos ⟨hR.1, lt_rho_f_of_mem_Ioo_rBar hR⟩
    set δ : ℝ := (1 - truncControllerLipKN (controllerDK D_f) (controllerCK D_f rho_f)
      controllerUpsilonK N R) / (2 * plantLipLF D_f rho_f R)
    have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hKN_lt) (mul_pos zero_lt_two hLF_pos)
    have h_ind : ∀ k : ℕ, ∀ t ∈ Set.Icc 0 (min ((k : ℝ) * δ) T),
        ∀ x ∈ Set.Icc (0 : ℝ) 1, u₁ t x = u₂ t x := by
      intro k
      induction k with
      | zero =>
        intro t ht x hx
        have ht0 : t = 0 := by
          have : min ((0 : ℕ) * δ) T = 0 := by simp [hT0]
          linarith [ht.1, ht.2, this]
        subst ht0
        rw [hu₁.initial hT0 x hx, hu₂.initial hT0 x hx]
      | succ k ih =>
        have hkδ : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδ_pos.le
        have hstep := eq_on_add_step_of_le_R hf hN hR hu₁ hu₂ hb₁ hb₂ hkδ ih
        simpa [Nat.cast_add, add_mul, one_mul] using hstep
    obtain ⟨k, hk⟩ := exists_nat_gt (T / δ)
    have hkδ : T ≤ (k : ℝ) * δ := ((div_lt_iff₀ hδ_pos).mp hk).le
    intro t ht x hx
    exact h_ind k t ⟨ht.1, ht.2.trans (le_min hkδ le_rfl)⟩ x hx

/-- Local existence and uniqueness on any horizon `0 < τ ≤ tauLowerBound`. -/
theorem local_wellposed_sup_on
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f R τ : ℝ} {N : ℕ} {u0 : ℝ → ℝ}
    (hf : PlantAssump f D_f rho_f) (hN : 2 ≤ N)
    (hR : R ∈ Set.Ioo 0
      (rBar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    (hu0 : MemLinf01 u0) (_hu0_lt : linfNorm u0 < R)
    (hτ0 : 0 < τ)
    (hτ : τ ≤ tauLowerBound D_f rho_f (controllerDK D_f) (controllerCK D_f rho_f)
      controllerUpsilonK N R (linfNorm u0)) :
    ∃ u : ℝ → ℝ → ℝ,
      IsCanonicalMildSolOn f N u0 τ u ∧
      (∀ t ∈ Set.Icc 0 τ, linfNorm (u t) ≤ R) ∧
      ∀ u' : ℝ → ℝ → ℝ, IsCanonicalMildSolOn f N u0 τ u' →
        (∀ t ∈ Set.Icc 0 τ, linfNorm (u' t) ≤ R) →
        ∀ t ∈ Set.Icc 0 τ, ∀ x ∈ Set.Icc (0 : ℝ) 1, u' t x = u t x := by
  have hDK : 0 < controllerDK D_f := hf.controllerDK_pos
  have hCK : 0 < controllerCK D_f rho_f := hf.controllerCK_pos
  have hKN_nn : 0 ≤ truncControllerLipKN (controllerDK D_f) (controllerCK D_f rho_f)
      controllerUpsilonK N R := truncControllerLipKN_nonneg hDK.le hCK.le hR.1.le N
  have hLF_pos : 0 < plantLipLF D_f rho_f R :=
    plantLipLF_pos hf.D_f_pos ⟨hR.1, lt_rho_f_of_mem_Ioo_rBar hR⟩
  rw [tauLowerBound_def] at hτ
  have hτ_self := hτ.trans (min_le_left _ _)
  have hτ_contr := hτ.trans (min_le_right _ _)
  set θ : ℝ := truncControllerLipKN (controllerDK D_f) (controllerCK D_f rho_f)
    controllerUpsilonK N R + τ * plantLipLF D_f rho_f R
  have hθ_nn : 0 ≤ θ := add_nonneg hKN_nn (mul_nonneg hτ0.le hLF_pos.le)
  have hθ_lt : θ < 1 := mildOp_theta_lt_one hf.D_f_pos hCK hDK hR hτ_contr
  obtain ⟨hu0'_meas, hu0'_ae, hu0'_bd⟩ := measurable_clamp hu0
  set u0' : ℝ → ℝ := fun x ↦
    max (-linfNorm u0) (min (linfNorm u0) (hu0.aestronglyMeasurable.mk u0 x))
  have hu0'_linf : linfNorm u0' = linfNorm u0 := by
    rw [linfNorm_def, linfNorm_def, eLpNorm_congr_ae hu0'_ae]
  have hτ_self' : τ ≤ (R - max (linfNorm u0') (truncControllerBoundBKN (controllerDK D_f)
      (controllerCK D_f rho_f) controllerUpsilonK N R)) / plantBoundMF D_f rho_f R := by
    rwa [hu0'_linf]
  let v : ℕ → ℝ → ℝ → ℝ := Nat.rec (fun _ _ ↦ 0) fun _ vk t x ↦
    if t ∈ Set.Icc 0 τ ∧ x ∈ Set.Icc (0 : ℝ) 1 then mildOp f N u0' vk t x else 0
  have hv_zero : ∀ t x, v 0 t x = 0 := fun _ _ ↦ rfl
  have hv_succ : ∀ k t x, v (k + 1) t x =
      if t ∈ Set.Icc 0 τ ∧ x ∈ Set.Icc (0 : ℝ) 1 then
        mildOp f N u0' (v k) t x else 0 := fun _ _ _ ↦ rfl
  have hv_props : ∀ k : ℕ, Measurable (Function.uncurry (v k)) ∧
      (∀ t x, |v k t x| ≤ R) ∧
      (∀ t, MemLinf01 (v k t)) ∧
      (∀ t, linfNorm (v k t) ≤ R) := by
    intro k
    induction k with
    | zero =>
      have hv0_eq : ∀ t, v 0 t = (0 : ℝ → ℝ) := fun _ ↦ rfl
      refine ⟨measurable_const, fun t x ↦ by rw [hv_zero, abs_zero]; exact hR.1.le,
        fun t ↦ by rw [hv0_eq t]; exact memLinf01_zero,
        fun t ↦ by rw [hv0_eq t, linfNorm_zero]; exact hR.1.le⟩
    | succ k ih =>
      rcases ih with ⟨hk_meas, _, hk_mem, hk_linf⟩
      have hm_op : Measurable (Function.uncurry (mildOp f N u0' (v k))) :=
        measurable_mildOp hf N hu0'_meas hk_meas
      have hset : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 τ ∧ p.2 ∈ Set.Icc (0 : ℝ) 1} :=
        (measurableSet_Icc.preimage measurable_fst).inter
          (measurableSet_Icc.preimage measurable_snd)
      have hv_meas : Measurable (Function.uncurry (v (k + 1))) := by
        have hEq : Function.uncurry (v (k + 1)) = fun p : ℝ × ℝ ↦
            if p.1 ∈ Set.Icc 0 τ ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 then
              Function.uncurry (mildOp f N u0' (v k)) p else 0 := by
          ext ⟨t, x⟩; exact hv_succ k t x
        rw [hEq]
        exact Measurable.ite hset hm_op measurable_const
      have hv_pt : ∀ t x, |v (k + 1) t x| ≤ R := by
        intro t x
        rw [hv_succ]
        split_ifs with h
        · have hu0'_bd' : ∀ z, |u0' z| ≤ linfNorm u0' := by
            rw [hu0'_linf]; exact hu0'_bd
          exact (abs_mildOp_le_bound hf hN hR hu0'_bd' hk_meas (fun s _ ↦ hk_mem s)
            (fun s _ ↦ hk_linf s) h.1 h.2).trans
            (mildOp_selfMap_bound hf.D_f_pos hR hτ_self')
        · rw [abs_zero]; exact hR.1.le
      have hv_mem : ∀ t, MemLinf01 (v (k + 1) t) := fun t ↦
        memLinf01_of_forall_Icc
          (hv_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          fun x _ ↦ hv_pt t x
      have hv_linf : ∀ t, linfNorm (v (k + 1) t) ≤ R :=
        fun t ↦ linfNorm_le_of_forall_Icc hR.1.le fun x _ ↦ hv_pt t x
      exact ⟨hv_meas, hv_pt, hv_mem, hv_linf⟩
  have hv_diff : ∀ k : ℕ, ∀ t x, |v (k + 1) t x - v k t x| ≤ R * θ ^ k := by
    intro k
    induction k with
    | zero =>
      intro t x
      rw [pow_zero, mul_one, hv_zero, sub_zero]
      exact (hv_props 1).2.1 t x
    | succ k ih =>
      intro t x
      have h_linf_diff : ∀ s ∈ Set.Icc 0 τ, linfNorm (v (k + 1) s - v k s) ≤ R * θ ^ k :=
        fun s _ ↦ linfNorm_le_of_forall_Icc (mul_nonneg hR.1.le (pow_nonneg hθ_nn k))
          fun y _ ↦ ih s y
      rw [hv_succ (k + 1), hv_succ k]
      split_ifs with h
      · have hsub := abs_mildOp_sub_le hf hN hR u0' (hv_props (k + 1)).1 (hv_props k).1
          (fun s _ ↦ (hv_props (k + 1)).2.2.1 s) (fun s _ ↦ (hv_props k).2.2.1 s)
          (fun s _ ↦ (hv_props (k + 1)).2.2.2 s) (fun s _ ↦ (hv_props k).2.2.2 s)
          h_linf_diff h.1 h.2
        refine hsub.trans_eq ?_
        rw [pow_succ']
        ring
      · rw [sub_self, abs_zero]
        exact mul_nonneg hR.1.le (pow_nonneg hθ_nn (k + 1))
  let v_lim : ℝ → ℝ → ℝ := fun t x ↦ ∑' k : ℕ, (v (k + 1) t x - v k t x)
  have hv_sum : ∀ t x, Summable fun k : ℕ ↦ v (k + 1) t x - v k t x := by
    intro t x
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hθ_nn hθ_lt).mul_left R)
      fun k ↦ ?_
    rw [Real.norm_eq_abs]
    exact hv_diff k t x
  have hv_tend : ∀ t x, Tendsto (fun K : ℕ ↦ v K t x) atTop (𝓝 (v_lim t x)) := by
    intro t x
    have htel : ∀ K : ℕ, ∑ k ∈ Finset.range K, (v (k + 1) t x - v k t x) = v K t x := by
      intro K
      rw [Finset.sum_range_sub (fun k ↦ v k t x) K, hv_zero, sub_zero]
    have ht := (hv_sum t x).hasSum.tendsto_sum_nat
    simpa [htel] using ht
  have hv_lim_meas : Measurable (Function.uncurry v_lim) := by
    refine measurable_of_tendsto_metrizable (fun K ↦ (hv_props K).1) ?_
    rw [tendsto_pi_nhds]
    intro ⟨t, x⟩
    exact hv_tend t x
  have hv_lim_pt : ∀ t x, |v_lim t x| ≤ R := by
    intro t x
    have hle : Tendsto (fun K : ℕ ↦ |v K t x|) atTop (𝓝 |v_lim t x|) :=
      (continuous_abs.tendsto (v_lim t x)).comp (hv_tend t x)
    exact le_of_tendsto hle (Filter.Eventually.of_forall fun K ↦ (hv_props K).2.1 t x)
  have hv_lim_mem : ∀ t, MemLinf01 (v_lim t) := fun t ↦
    memLinf01_of_forall_Icc
      ((hv_lim_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      fun x _ ↦ hv_lim_pt t x
  have hv_lim_linf : ∀ t, linfNorm (v_lim t) ≤ R := fun t ↦
    linfNorm_le_of_forall_Icc hR.1.le fun x _ ↦ hv_lim_pt t x
  have hv_lim_unif : ∀ K : ℕ, ∀ t x, |v_lim t x - v K t x| ≤
      R * (θ ^ K / (1 - θ)) := by
    intro K t x
    have hsum_eq : v_lim t x - v K t x =
        ∑' j : ℕ, (v (K + j + 1) t x - v (K + j) t x) := by
      have h1 := (hv_sum t x).sum_add_tsum_nat_add K
      rw [Finset.sum_range_sub (fun k ↦ v k t x) K, hv_zero, sub_zero] at h1
      have h2 : (∑' j : ℕ, (v (K + j + 1) t x - v (K + j) t x)) =
          ∑' j : ℕ, (v (j + K + 1) t x - v (j + K) t x) := by
        refine tsum_congr fun j ↦ ?_; rw [add_comm K j]
      have h3 : v K t x + ∑' j : ℕ, (v (j + K + 1) t x - v (j + K) t x) = v_lim t x := h1
      linarith
    rw [hsum_eq]
    have hmaj : Summable fun j : ℕ ↦ R * (θ ^ K * θ ^ j) :=
      ((summable_geometric_of_lt_one hθ_nn hθ_lt).mul_left (θ ^ K)).mul_left R
    have hbd : ∀ j : ℕ, |v (K + j + 1) t x - v (K + j) t x| ≤ R * (θ ^ K * θ ^ j) := fun j ↦ by
      refine (hv_diff (K + j) t x).trans_eq ?_
      rw [pow_add]
    have hnorm_bd : |∑' j : ℕ, (v (K + j + 1) t x - v (K + j) t x)| ≤
        ∑' j : ℕ, R * (θ ^ K * θ ^ j) := by
      rw [← Real.norm_eq_abs]
      refine tsum_of_norm_bounded hmaj.hasSum fun j ↦ ?_
      rw [Real.norm_eq_abs]
      exact hbd j
    refine hnorm_bd.trans_eq ?_
    rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hθ_nn hθ_lt]
    ring
  have hv_lim_fix : ∀ t ∈ Set.Icc 0 τ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      v_lim t x = mildOp f N u0' v_lim t x := by
    intro t ht x hx
    have hdiff_le : ∀ K : ℕ, |v (K + 1) t x - mildOp f N u0' v_lim t x| ≤
        θ * (R * (θ ^ K / (1 - θ))) := by
      intro K
      have hv_eq : v (K + 1) t x = mildOp f N u0' (v K) t x := by
        rw [hv_succ, ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨ht, hx⟩ hnot]
      rw [hv_eq]
      refine abs_mildOp_sub_le hf hN hR u0' (hv_props K).1 hv_lim_meas
        (fun s _ ↦ (hv_props K).2.2.1 s) (fun s _ ↦ hv_lim_mem s)
        (fun s _ ↦ (hv_props K).2.2.2 s) (fun s _ ↦ hv_lim_linf s) ?_ ht hx
      intro s _
      refine linfNorm_le_of_forall_Icc
        (mul_nonneg hR.1.le (div_nonneg (pow_nonneg hθ_nn K) (sub_pos.mpr hθ_lt).le))
        fun y _ ↦ ?_
      rw [Pi.sub_apply, abs_sub_comm]
      exact hv_lim_unif K s y
    have htend_rhs : Tendsto (fun K : ℕ ↦ θ * (R * (θ ^ K / (1 - θ)))) atTop (𝓝 0) := by
      have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_nn hθ_lt).div_const (1 - θ)
      simpa using (h0.const_mul R).const_mul θ
    have htend_lhs : Tendsto (fun K : ℕ ↦ |v (K + 1) t x - mildOp f N u0' v_lim t x|) atTop
        (𝓝 |v_lim t x - mildOp f N u0' v_lim t x|) :=
      (continuous_abs.tendsto _).comp
        (((hv_tend t x).comp (tendsto_add_atTop_nat 1)).sub tendsto_const_nhds)
    have hzero : |v_lim t x - mildOp f N u0' v_lim t x| ≤ 0 :=
      le_of_tendsto_of_tendsto' htend_lhs htend_rhs hdiff_le
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hzero)
  let u : ℝ → ℝ → ℝ := fun t x ↦
    if t ∈ Set.Icc 0 τ ∧ x ∈ Set.Icc (0 : ℝ) 1 then mildOp f N u0 v_lim t x else 0
  have hu_ae_v : ∀ t ∈ Set.Icc 0 τ, u t =ᵐ[unitIntervalMeasure] v_lim t := by
    intro t ht
    have h_u_eq_mild : ∀ x ∈ Set.Icc (0 : ℝ) 1, u t x = mildOp f N u0 v_lim t x := fun x hx ↦ by
      simp only [u, ht, hx, and_self, ↓reduceIte]
    have h_v_eq_mild : ∀ x ∈ Set.Icc (0 : ℝ) 1, v_lim t x = mildOp f N u0' v_lim t x :=
      hv_lim_fix t ht
    by_cases h_x_le : t ≤ 1
    · have hu0_shift : (fun x ↦ u0 (x + t)) =ᵐ[volume.restrict (Set.Icc 0 (1 - t))]
          fun x ↦ u0' (x + t) := by
        have hmp : MeasurePreserving (fun x : ℝ ↦ x + t)
            (volume.restrict (Set.Icc 0 (1 - t))) (volume.restrict (Set.Icc t 1)) := by
          have hpre : (fun x : ℝ ↦ x + t) ⁻¹' Set.Icc t 1 = Set.Icc 0 (1 - t) := by
            ext x; simp only [Set.mem_preimage, Set.mem_Icc]; constructor <;> intro ⟨a, b⟩ <;>
              exact ⟨by linarith, by linarith⟩
          rw [← hpre]
          exact {
            measurable := measurable_add_const t
            map_eq := Measure.ext fun A hA ↦ by
              rw [Measure.map_apply (measurable_add_const t) hA,
                Measure.restrict_apply (hA.preimage (measurable_add_const t)),
                Measure.restrict_apply hA]
              exact (measurePreserving_add_right volume t).measure_preimage
                (hA.inter measurableSet_Icc).nullMeasurableSet }
        have h_res := hu0'_ae.symm.filter_mono (ae_mono (Measure.restrict_mono
          (Set.Icc_subset_Icc_left ht.1) le_rfl))
        exact hmp.quasiMeasurePreserving.ae h_res
      have hae1 : ∀ᵐ x ∂volume.restrict (Set.Icc 0 (1 - t)), u t x = v_lim t x := by
        filter_upwards [hu0_shift, self_mem_ae_restrict measurableSet_Icc] with x hx hmem
        have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hmem.1, by linarith [hmem.2, ht.1]⟩
        have hxt : x + t ≤ 1 := by linarith [hmem.2]
        rw [h_u_eq_mild x hx01, h_v_eq_mild x hx01, mildOp_of_le f N u0 v_lim hxt,
          mildOp_of_le f N u0' v_lim hxt, hx]
      have hae2 : ∀ᵐ x ∂volume.restrict (Set.Ioc (1 - t) 1), u t x = v_lim t x := by
        filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with x hmem
        have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hmem.1, h_x_le], hmem.2⟩
        have hgt : 1 < x + t := by linarith [hmem.1]
        rw [h_u_eq_mild x hx01, h_v_eq_mild x hx01, mildOp_of_gt f N u0 v_lim hgt,
          mildOp_of_gt f N u0' v_lim hgt]
      rw [Filter.EventuallyEq, unitIntervalMeasure_def,
        (Set.Icc_union_Ioc_eq_Icc (sub_nonneg.mpr h_x_le) (by linarith [ht.1])).symm,
        ae_restrict_union_iff]
      exact ⟨hae1, hae2⟩
    · have h_gt1 : 1 < t := lt_of_not_ge h_x_le
      rw [Filter.EventuallyEq, unitIntervalMeasure_def, ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall fun x hx ↦ ?_
      have hgt : 1 < x + t := by linarith [hx.1, h_gt1]
      rw [h_u_eq_mild x hx, h_v_eq_mild x hx, mildOp_of_gt f N u0 v_lim hgt,
        mildOp_of_gt f N u0' v_lim hgt]
  have hu_mem : ∀ t ∈ Set.Icc 0 τ, MemLinf01 (u t) := by
    intro t ht
    rw [memLinf01_def]
    exact ((memLinf01_def _).mp (hv_lim_mem t)).ae_eq (hu_ae_v t ht).symm
  have hu_linf : ∀ t ∈ Set.Icc 0 τ, linfNorm (u t) ≤ R := by
    intro t ht
    rw [linfNorm_def, eLpNorm_congr_ae (hu_ae_v t ht), ← linfNorm_def]
    exact hv_lim_linf t
  have hu_eq : ∀ t ∈ Set.Icc 0 τ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      u t x = mildOp f N u0 u t x := by
    intro t ht x hx
    have h_u_eq : u t x = mildOp f N u0 v_lim t x := by simp only [u, ht, hx, and_self, ↓reduceIte]
    rw [h_u_eq]
    exact (mildOp_congr_ae f N u0 hu_ae_v ht hx).symm
  have hu_sol : IsCanonicalMildSolOn f N u0 τ u := by
    rw [isCanonicalMildSolOn_iff]
    exact ⟨hu_mem, ⟨R, hR.1.le, hu_linf⟩, ⟨v_lim, hv_lim_meas, hu_ae_v⟩, hu_eq⟩
  exact ⟨u, hu_sol, hu_linf, fun u' hu' hb' ↦
    unique_canonicalMildSolOn_of_le_R hf hN hR hu' hu_sol hb' hu_linf⟩

/-- Existence and uniqueness of a local canonical mild solution with time horizon
$\tau \ge \tau_{\mathrm{lb}}(R, \|u_0\|_\infty) > 0$. -/
theorem exists_local_mildSol_sup
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f R : ℝ} {N : ℕ} {u0 : ℝ → ℝ}
    (hf : PlantAssump f D_f rho_f) (hN : 2 ≤ N)
    (hR : R ∈ Set.Ioo 0
      (rBar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    (hu0 : MemLinf01 u0) (hu0_lt : linfNorm u0 < R) :
    ∃ τ > 0,
      tauLowerBound D_f rho_f (controllerDK D_f) (controllerCK D_f rho_f)
        controllerUpsilonK N R (linfNorm u0) ≤ τ ∧
      ∃ u : ℝ → ℝ → ℝ,
        IsCanonicalMildSolOn f N u0 τ u ∧
        (∀ t ∈ Set.Icc 0 τ, linfNorm (u t) ≤ R) ∧
        ∀ u' : ℝ → ℝ → ℝ, IsCanonicalMildSolOn f N u0 τ u' →
          (∀ t ∈ Set.Icc 0 τ, linfNorm (u' t) ≤ R) →
          ∀ t ∈ Set.Icc 0 τ, ∀ x ∈ Set.Icc (0 : ℝ) 1, u' t x = u t x := by
  set τ := tauLowerBound D_f rho_f (controllerDK D_f) (controllerCK D_f rho_f)
    controllerUpsilonK N R (linfNorm u0)
  have hτ0 : 0 < τ :=
    tauLowerBound_pos hf.D_f_pos hf.controllerDK_pos hf.controllerCK_pos hR hu0_lt
  exact ⟨τ, hτ0, le_rfl, local_wellposed_sup_on hf hN hR hu0 hu0_lt hτ0 le_rfl⟩

/-! ## Section 3: Time-Shift Invariance and Solution Concatenation -/

private lemma isCanonicalMildSolOn_shift_concat
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f R : ℝ}
    (hf : PlantAssump f D_f rho_f)
    (hR : R ∈ Set.Ioo 0
      (rBar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    {N : ℕ} {u0 : ℝ → ℝ} {t0 δ : ℝ}
    (ht0 : 0 ≤ t0) (_hδ : 0 ≤ δ) {u w : ℝ → ℝ → ℝ}
    (hu : IsCanonicalMildSolOn f N u0 t0 u)
    (hw : IsCanonicalMildSolOn f N (u t0) δ w)
    (hbu : ∀ t ∈ Set.Icc 0 t0, linfNorm (u t) ≤ R)
    (hbw : ∀ t ∈ Set.Icc 0 δ, linfNorm (w t) ≤ R) :
    let u_ext : ℝ → ℝ → ℝ := fun t x ↦ if t ≤ t0 then u t x else w (t - t0) x
    IsCanonicalMildSolOn f N u0 (t0 + δ) u_ext ∧
      ∀ t ∈ Set.Icc 0 (t0 + δ), linfNorm (u_ext t) ≤ R := by
  intro u_ext
  have hR_rho : R ∈ Set.Ico 0 rho_f := ⟨hR.1.le, lt_rho_f_of_mem_Ioo_rBar hR⟩
  have hmem : ∀ t ∈ Set.Icc 0 (t0 + δ), MemLinf01 (u_ext t) := by
    intro t ht
    by_cases hle : t ≤ t0
    · have hEq : u_ext t = u t := funext fun x ↦ ite_eq_left_iff.mpr fun h ↦ absurd hle h
      rw [hEq]
      exact hu.memLinf01 ⟨ht.1, hle⟩
    · have hEq : u_ext t = w (t - t0) :=
        funext fun x ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hle
      rw [hEq]
      exact hw.memLinf01 ⟨by linarith [not_le.mp hle], by linarith [ht.2]⟩
  have hbd_R : ∀ t ∈ Set.Icc 0 (t0 + δ), linfNorm (u_ext t) ≤ R := by
    intro t ht
    by_cases hle : t ≤ t0
    · have hEq : u_ext t = u t := funext fun x ↦ ite_eq_left_iff.mpr fun h ↦ absurd hle h
      rw [hEq]
      exact hbu t ⟨ht.1, hle⟩
    · have hEq : u_ext t = w (t - t0) :=
        funext fun x ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hle
      rw [hEq]
      exact hbw (t - t0) ⟨by linarith [not_le.mp hle], by linarith [ht.2]⟩
  obtain ⟨vu, hvu_meas, hvu_ae⟩ := hu.measurable_rep
  obtain ⟨vw, hvw_meas, hvw_ae⟩ := hw.measurable_rep
  let v_ext : ℝ → ℝ → ℝ := fun t x ↦ if t ≤ t0 then vu t x else vw (t - t0) x
  have hv_meas : Measurable (Function.uncurry v_ext) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.1 ≤ t0} :=
      measurableSet_le measurable_fst measurable_const
    have hEq : Function.uncurry v_ext = fun p : ℝ × ℝ ↦
        if p.1 ≤ t0 then Function.uncurry vu p else Function.uncurry vw (p.1 - t0, p.2) := by
      ext ⟨t, x⟩; rfl
    rw [hEq]
    exact Measurable.ite hset hvu_meas
      (hvw_meas.comp ((measurable_fst.sub measurable_const).prodMk measurable_snd))
  have hv_ae : ∀ t ∈ Set.Icc 0 (t0 + δ), u_ext t =ᵐ[unitIntervalMeasure] v_ext t := by
    intro t ht
    by_cases hle : t ≤ t0
    · have hEq1 : u_ext t = u t := funext fun x ↦ ite_eq_left_iff.mpr fun h ↦ absurd hle h
      have hEq2 : v_ext t = vu t := funext fun x ↦ ite_eq_left_iff.mpr fun h ↦ absurd hle h
      rw [hEq1, hEq2]
      exact hvu_ae t ⟨ht.1, hle⟩
    · have hEq1 : u_ext t = w (t - t0) :=
        funext fun x ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hle
      have hEq2 : v_ext t = vw (t - t0) :=
        funext fun x ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hle
      rw [hEq1, hEq2]
      exact hvw_ae (t - t0) ⟨by linarith [not_le.mp hle], by linarith [ht.2]⟩
  have hv_mem : ∀ s ∈ Set.Icc 0 (t0 + δ), MemLinf01 (v_ext s) := fun s hs ↦
    ((memLinf01_def _).mp (hmem s hs)).ae_eq (hv_ae s hs)
  have hv_bd : ∀ s ∈ Set.Icc 0 (t0 + δ), linfNorm (v_ext s) ≤ R := by
    intro s hs
    rw [linfNorm_def, eLpNorm_congr_ae (hv_ae s hs).symm, ← linfNorm_def]
    exact hbd_R s hs
  have heq : ∀ t ∈ Set.Icc 0 (t0 + δ), ∀ x ∈ Set.Icc (0 : ℝ) 1,
      u_ext t x = mildOp f N u0 u_ext t x := by
    intro t ht x hx
    have hcongr_u : ∀ {s : ℝ}, s ∈ Set.Icc 0 t0 → u_ext s = u s := fun {s} hs ↦
      funext fun y ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h
    by_cases hle : t ≤ t0
    · have hu_eq : u_ext t x = u t x := ite_eq_left_iff.mpr fun h ↦ absurd hle h
      rw [hu_eq, hu.eq_mildOp ⟨ht.1, hle⟩ hx]
      refine mildOp_congr_ae f N u0 (fun s hs ↦ ?_) ⟨ht.1, hle⟩ hx
      rw [hcongr_u hs]
    · have ht_gt : t0 < t := lt_of_not_ge hle
      set σ := t - t0
      have hσ : σ ∈ Set.Icc 0 δ := ⟨by linarith, by linarith [ht.2]⟩
      have hu_eq : u_ext t x = w σ x := ite_eq_right_iff.mpr fun h ↦ absurd h hle
      rw [hu_eq, hw.eq_mildOp hσ hx]
      have h_shift_int : ∀ lo : ℝ, 0 ≤ lo → lo ≤ σ →
          x + σ - lo ≤ 1 →
          (∫ r in Set.Icc lo σ, plantF f (w r) (x + σ - r)) =
            ∫ s in Set.Ioc (t0 + lo) t, plantF f (u_ext s) (x + t - s) := by
        intro lo _ _ _
        have h_congr_Ioc : (∫ s in Set.Ioc (t0 + lo) t, plantF f (u_ext s) (x + t - s)) =
            ∫ s in Set.Ioc (t0 + lo) t, plantF f (w (s - t0)) (x + t - s) := by
          refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
          have hns : ¬ s ≤ t0 := not_le.mpr (by linarith [hs.1])
          have hEqs : u_ext s = w (s - t0) :=
            funext fun y ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hns
          rw [hEqs]
        rw [h_congr_Ioc, restrict_Ioc_eq_restrict_Icc]
        have hpre : (fun r : ℝ ↦ r + t0) ⁻¹' Set.Icc (t0 + lo) t = Set.Icc lo σ := by
          ext r; simp only [Set.mem_preimage, Set.mem_Icc, σ]
          constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
        have hmp : MeasurePreserving (fun r : ℝ ↦ r + t0)
            (volume.restrict (Set.Icc lo σ)) (volume.restrict (Set.Icc (t0 + lo) t)) := by
          rw [← hpre]
          exact {
            measurable := measurable_add_const t0
            map_eq := Measure.ext fun A hA ↦ by
              rw [Measure.map_apply (measurable_add_const t0) hA,
                Measure.restrict_apply (hA.preimage (measurable_add_const t0)),
                Measure.restrict_apply hA]
              exact (measurePreserving_add_right volume t0).measure_preimage
                (hA.inter measurableSet_Icc).nullMeasurableSet }
        have he := hmp.integral_comp (Homeomorph.addRight t0).measurableEmbedding
          (fun s ↦ plantF f (w (s - t0)) (x + t - s))
        refine Eq.trans ?_ he
        refine setIntegral_congr_fun measurableSet_Icc fun r _ ↦ ?_
        rw [show r + t0 - t0 = r by ring, show x + t - (r + t0) = x + σ - r by simp [σ]; ring]
      have h_int_v : ∀ lo : ℝ, 0 ≤ lo → lo ≤ t → x + t - lo ≤ 1 →
          IntegrableOn (fun s ↦ plantF f (u_ext s) (x + t - s)) (Set.Icc lo t) volume := by
        intro lo hlo hlot hxhi
        have hslice := plantF_slice_integrableOn hf hR_rho hv_meas hv_mem hv_bd (x := x) hlo
          le_rfl ht.2 (by linarith [hx.1]) hxhi
        refine hslice.congr_fun (fun s hs ↦ ?_) measurableSet_Icc
        have hs_ext : s ∈ Set.Icc 0 (t0 + δ) := ⟨hlo.trans hs.1, hs.2.trans ht.2⟩
        exact plantF_congr_ae f (hv_ae s hs_ext).symm
          ⟨by linarith [hx.1, hs.2], by linarith [hxhi, hs.1]⟩
      have h_int_u : ∀ lo : ℝ, 0 ≤ lo → lo ≤ t0 → x + t - lo ≤ 1 →
          (∫ s in Set.Icc lo t0, plantF f (u s) (x + t - s)) =
            ∫ s in Set.Icc lo t0, plantF f (u_ext s) (x + t - s) := by
        intro lo hlo _ _
        refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
        rw [hcongr_u ⟨hlo.trans hs.1, hs.2⟩]
      by_cases hxσ : x + σ ≤ 1
      · rw [mildOp_of_le f N (u t0) w hxσ]
        have hxσ01 : x + σ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1, hσ.1], hxσ⟩
        rw [hu.eq_mildOp ⟨ht0, le_rfl⟩ hxσ01]
        have hσ_shift : x + σ + t0 = x + t := by simp only [σ]; ring
        by_cases hxt : x + t ≤ 1
        · rw [mildOp_of_le f N u0 u (by linarith [hσ_shift]), mildOp_of_le f N u0 u_ext hxt]
          have h_left_eq : (∫ s in Set.Icc 0 t0, plantF f (u s) (x + σ + t0 - s)) =
              ∫ s in Set.Icc 0 t0, plantF f (u_ext s) (x + t - s) := by
            simp_rw [hσ_shift]
            exact h_int_u 0 le_rfl ht0 (by linarith [hxt])
          have hint_tot := h_int_v 0 le_rfl ht.1 (by linarith [hxt])
          have hdisj : Disjoint (Set.Icc 0 t0) (Set.Ioc t0 t) :=
            Set.disjoint_left.mpr fun z h1' h2' ↦ h1'.2.not_gt h2'.1
          have h_union := setIntegral_union hdisj measurableSet_Ioc
            (hint_tot.mono_set (Set.Icc_subset_Icc_right ht_gt.le))
            (hint_tot.mono_set fun _ hr ↦ ⟨ht0.trans hr.1.le, hr.2⟩)
          rw [Set.Icc_union_Ioc_eq_Icc ht0 ht_gt.le] at h_union
          have hshift := h_shift_int 0 le_rfl hσ.1 (by linarith [hxt])
          rw [add_zero] at hshift
          rw [h_left_eq, hσ_shift, hshift, add_assoc, ← h_union]
        · have hgt : 1 < x + t := lt_of_not_ge hxt
          rw [mildOp_of_gt f N u0 u (by linarith [hσ_shift]), mildOp_of_gt f N u0 u_ext hgt]
          have h_lo_eq : t0 - (1 - (x + σ)) = t - (1 - x) := by simp only [σ]; ring
          have h_lo_le : t - (1 - x) ≤ t0 := by linarith [hxσ]
          have h_lo_nn : 0 ≤ t - (1 - x) := by linarith
          rw [h_lo_eq, hσ_shift]
          have h_left_eq := h_int_u (t - (1 - x)) h_lo_nn h_lo_le (by linarith)
          have hcongr_bdy : u (t - (1 - x)) = u_ext (t - (1 - x)) :=
            (hcongr_u ⟨h_lo_nn, h_lo_le⟩).symm
          have hint_tot := h_int_v (t - (1 - x)) h_lo_nn (by linarith [hx.2]) (by linarith)
          have hdisj : Disjoint (Set.Icc (t - (1 - x)) t0) (Set.Ioc t0 t) :=
            Set.disjoint_left.mpr fun z h1' h2' ↦ h1'.2.not_gt h2'.1
          have h_union := setIntegral_union hdisj measurableSet_Ioc
            (hint_tot.mono_set (Set.Icc_subset_Icc_right ht_gt.le))
            (hint_tot.mono_set fun _ hr ↦ ⟨h_lo_le.trans hr.1.le, hr.2⟩)
          rw [Set.Icc_union_Ioc_eq_Icc h_lo_le ht_gt.le] at h_union
          have hshift := h_shift_int 0 le_rfl hσ.1 (by linarith [hxσ])
          rw [add_zero] at hshift
          rw [hcongr_bdy, h_left_eq, hshift, add_assoc, ← h_union]
      · have hgt_σ : 1 < x + σ := lt_of_not_ge hxσ
        have hgt_t : 1 < x + t := by linarith [ht0]
        rw [mildOp_of_gt f N (u t0) w hgt_σ, mildOp_of_gt f N u0 u_ext hgt_t]
        have h_lo_σ : 0 ≤ σ - (1 - x) := by linarith
        have h_shift_lo : t0 + (σ - (1 - x)) = t - (1 - x) := by simp only [σ]; ring
        have h_not_le : ¬ t - (1 - x) ≤ t0 := not_le.mpr (by linarith)
        have h_uext_bdy : u_ext (t - (1 - x)) = w (σ - (1 - x)) := by
          ext y
          dsimp only [u_ext]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h h_not_le,
            show t - (1 - x) - t0 = σ - (1 - x) by simp [σ]; ring]
        have hshift := h_shift_int (σ - (1 - x)) h_lo_σ (by linarith [hx.2]) (by linarith)
        rw [h_shift_lo, restrict_Ioc_eq_restrict_Icc] at hshift
        rw [h_uext_bdy, hshift]
  have hsol : IsCanonicalMildSolOn f N u0 (t0 + δ) u_ext := by
    rw [isCanonicalMildSolOn_iff]
    exact ⟨hmem, ⟨R, hR.1.le, hbd_R⟩, ⟨v_ext, hv_meas, hv_ae⟩, heq⟩
  exact ⟨hsol, hbd_R⟩

/-! ## Section 4: Maximal Solution and Continuation Inside a Ball (Lemma 8) -/

/-- Predicate asserting that `τ > 0` admits a canonical mild solution remaining in
$\overline{B}_R$. -/
def AdmissibleHorizonSup (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    (R : ℝ) (u0 : ℝ → ℝ) (τ : ℝ) : Prop :=
  0 < τ ∧ ∃ u : ℝ → ℝ → ℝ, IsCanonicalMildSolOn f N u0 τ u ∧
    ∀ t ∈ Set.Icc 0 τ, linfNorm (u t) ≤ R

theorem admissibleHorizonSup_iff (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    (R : ℝ) (u0 : ℝ → ℝ) (τ : ℝ) :
    AdmissibleHorizonSup f N R u0 τ ↔
      0 < τ ∧ ∃ u : ℝ → ℝ → ℝ, IsCanonicalMildSolOn f N u0 τ u ∧
        ∀ t ∈ Set.Icc 0 τ, linfNorm (u t) ≤ R := by rfl

/-- Maximal existence time $T_{\max} \in [0, \infty]$ of the canonical mild solution inside
$\overline{B}_R$. -/
noncomputable def tmaxSup (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    (R : ℝ) (u0 : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ τ ∈ {τ : ℝ | AdmissibleHorizonSup f N R u0 τ}, ENNReal.ofReal τ

theorem tmaxSup_def (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    (R : ℝ) (u0 : ℝ → ℝ) :
    tmaxSup f N R u0 =
      ⨆ τ ∈ {τ : ℝ | AdmissibleHorizonSup f N R u0 τ}, ENNReal.ofReal τ := by rfl

/-- Maximal canonical mild solution defined by gluing all admissible local solutions in
$\overline{B}_R$. -/
noncomputable def maximalMildSol (f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ) (N : ℕ)
    (R : ℝ) (u0 : ℝ → ℝ) (t x : ℝ) : ℝ := by
  classical
  exact if h : ∃ τ : ℝ, t ≤ τ ∧ AdmissibleHorizonSup f N R u0 τ then
    h.choose_spec.2.2.choose t x
  else 0

theorem tmaxSup_pos
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f R : ℝ} {N : ℕ} {u0 : ℝ → ℝ}
    (hf : PlantAssump f D_f rho_f) (hN : 2 ≤ N)
    (hR : R ∈ Set.Ioo 0
      (rBar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    (hu0 : MemLinf01 u0) (hu0_lt : linfNorm u0 < R) :
    0 < tmaxSup f N R u0 := by
  obtain ⟨τ, hτ0, _, u, hu, hbu, _⟩ := exists_local_mildSol_sup hf hN hR hu0 hu0_lt
  have hadm : AdmissibleHorizonSup f N R u0 τ := ⟨hτ0, u, hu, hbu⟩
  have hpos : 0 < ENNReal.ofReal τ := ENNReal.ofReal_pos.mpr hτ0
  rw [tmaxSup_def]
  exact hpos.trans_le (le_iSup₂ (f := fun τ _ ↦ ENNReal.ofReal τ) τ hadm)

private lemma exists_admissible_gt_of_lt_tmaxSup
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {N : ℕ} {R : ℝ} {u0 : ℝ → ℝ} {τ : ℝ}
    (hτ_lt : ENNReal.ofReal τ < tmaxSup f N R u0) :
    ∃ τ' : ℝ, τ < τ' ∧ AdmissibleHorizonSup f N R u0 τ' := by
  rw [tmaxSup_def] at hτ_lt
  obtain ⟨τ', hτ'⟩ := lt_iSup_iff.mp hτ_lt
  obtain ⟨hadm, hlt⟩ := lt_iSup_iff.mp hτ'
  have hτ_le : τ < τ' := by
    by_contra hle; push Not at hle
    exact hlt.not_ge (ENNReal.ofReal_le_ofReal hle)
  exact ⟨τ', hτ_le, hadm⟩

private lemma maximalMildSol_eq_of_admissible
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f R : ℝ} {N : ℕ} {u0 : ℝ → ℝ}
    (hf : PlantAssump f D_f rho_f) (hN : 2 ≤ N)
    (hR : R ∈ Set.Ioo 0
      (rBar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    {τ : ℝ} (hadm : AdmissibleHorizonSup f N R u0 τ)
    {u : ℝ → ℝ → ℝ} (hu : IsCanonicalMildSolOn f N u0 τ u)
    (hbu : ∀ t ∈ Set.Icc 0 τ, linfNorm (u t) ≤ R)
    {t : ℝ} (ht : t ∈ Set.Icc 0 τ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    maximalMildSol f N R u0 t x = u t x := by
  classical
  have hex : ∃ τ' : ℝ, t ≤ τ' ∧ AdmissibleHorizonSup f N R u0 τ' := ⟨τ, ht.2, hadm⟩
  have hdef : maximalMildSol f N R u0 t x = hex.choose_spec.2.2.choose t x := by
    change (if h : ∃ τ' : ℝ, t ≤ τ' ∧ AdmissibleHorizonSup f N R u0 τ' then
      h.choose_spec.2.2.choose t x else 0) = _
    split_ifs
    rfl
  rw [hdef]
  set τ' := hex.choose
  set u' := hex.choose_spec.2.2.choose
  have hτ'_le : t ≤ τ' := hex.choose_spec.1
  have hu' : IsCanonicalMildSolOn f N u0 τ' u' := hex.choose_spec.2.2.choose_spec.1
  have hbu' : ∀ s ∈ Set.Icc 0 τ', linfNorm (u' s) ≤ R := hex.choose_spec.2.2.choose_spec.2
  have hu_t : IsCanonicalMildSolOn f N u0 t u := hu.mono ht.2
  have hu'_t : IsCanonicalMildSolOn f N u0 t u' := hu'.mono hτ'_le
  exact unique_canonicalMildSolOn_of_le_R hf hN hR hu'_t hu_t
    (fun s hs ↦ hbu' s ⟨hs.1, hs.2.trans hτ'_le⟩)
    (fun s hs ↦ hbu s ⟨hs.1, hs.2.trans ht.2⟩)
    t ⟨ht.1, le_rfl⟩ x hx

private lemma maximalMildSol_isCanonicalMildSolOn_of_admissible
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f R : ℝ} {N : ℕ} {u0 : ℝ → ℝ}
    (hf : PlantAssump f D_f rho_f) (hN : 2 ≤ N)
    (hR : R ∈ Set.Ioo 0
      (rBar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    {τ : ℝ} (hadm : AdmissibleHorizonSup f N R u0 τ) :
    IsCanonicalMildSolOn f N u0 τ (maximalMildSol f N R u0) ∧
      ∀ t ∈ Set.Icc 0 τ, linfNorm (maximalMildSol f N R u0 t) ≤ R := by
  have hadm' := hadm
  obtain ⟨_, u, hu, hbu⟩ := hadm
  have hae_eq : ∀ t ∈ Set.Icc 0 τ,
      maximalMildSol f N R u0 t =ᵐ[unitIntervalMeasure] u t := by
    intro t ht
    rw [Filter.EventuallyEq, unitIntervalMeasure_def, ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun x hx ↦
      maximalMildSol_eq_of_admissible hf hN hR hadm' hu hbu ht hx
  have hmem : ∀ t ∈ Set.Icc 0 τ, MemLinf01 (maximalMildSol f N R u0 t) := by
    intro t ht
    rw [memLinf01_def]
    exact ((memLinf01_def _).mp (hu.memLinf01 ht)).ae_eq (hae_eq t ht).symm
  have hbd_R : ∀ t ∈ Set.Icc 0 τ, linfNorm (maximalMildSol f N R u0 t) ≤ R := by
    intro t ht
    rw [linfNorm_def, eLpNorm_congr_ae (hae_eq t ht), ← linfNorm_def]
    exact hbu t ht
  obtain ⟨v, hv_meas, hv_ae⟩ := hu.measurable_rep
  have hmeas : ∃ v' : ℝ → ℝ → ℝ, Measurable (Function.uncurry v') ∧
      ∀ t ∈ Set.Icc 0 τ, maximalMildSol f N R u0 t =ᵐ[unitIntervalMeasure] v' t :=
    ⟨v, hv_meas, fun t ht ↦ (hae_eq t ht).trans (hv_ae t ht)⟩
  have heq : ∀ t ∈ Set.Icc 0 τ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      maximalMildSol f N R u0 t x = mildOp f N u0 (maximalMildSol f N R u0) t x := by
    intro t ht x hx
    rw [maximalMildSol_eq_of_admissible hf hN hR hadm' hu hbu ht hx, hu.eq_mildOp ht hx]
    exact mildOp_congr_ae f N u0 (fun s hs ↦ (hae_eq s hs).symm) ht hx
  refine ⟨?_, hbd_R⟩
  rw [isCanonicalMildSolOn_iff]
  exact ⟨hmem, ⟨R, hR.1.le, hbd_R⟩, hmeas, heq⟩

/-- The maximal trajectory `maximalMildSol` is a canonical mild solution on `[0, T_max)`. -/
theorem maximalMildSol_isCanonicalMildSolIio
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f R : ℝ} {N : ℕ} {u0 : ℝ → ℝ}
    (hf : PlantAssump f D_f rho_f) (hN : 2 ≤ N)
    (hR : R ∈ Set.Ioo 0
      (rBar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    (_hu0 : MemLinf01 u0) (_hu0_lt : linfNorm u0 < R) :
    IsCanonicalMildSolIio f N u0 (tmaxSup f N R u0) (maximalMildSol f N R u0) := by
  rw [isCanonicalMildSolIio_iff]
  intro τ _ hτ_lt
  obtain ⟨τ', hτ_le, hadm⟩ := exists_admissible_gt_of_lt_tmaxSup hτ_lt
  exact (maximalMildSol_isCanonicalMildSolOn_of_admissible hf hN hR hadm).1.mono hτ_le.le

/-- Along `[0, T_max)`, the maximal canonical mild solution stays inside $\overline{B}_R$. -/
theorem maximalMildSol_linfNorm_le
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f R : ℝ} {N : ℕ} {u0 : ℝ → ℝ}
    (hf : PlantAssump f D_f rho_f) (hN : 2 ≤ N)
    (hR : R ∈ Set.Ioo 0
      (rBar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    (_hu0 : MemLinf01 u0) (_hu0_lt : linfNorm u0 < R)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : ENNReal.ofReal t < tmaxSup f N R u0) :
    linfNorm (maximalMildSol f N R u0 t) ≤ R := by
  obtain ⟨τ', ht_le, hadm⟩ := exists_admissible_gt_of_lt_tmaxSup ht
  exact (maximalMildSol_isCanonicalMildSolOn_of_admissible hf hN hR hadm).2 t ⟨ht0, ht_le.le⟩

/-- Continuation criterion inside a ball (Lemma 8): if `maximalMildSol` satisfies a strict uniform
bound `linfNorm (u t) ≤ q < R` on `[0, T_max)`, then `T_max = ⊤`. -/
theorem tmaxSup_eq_top_of_bound_lt
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f R q : ℝ} {N : ℕ} {u0 : ℝ → ℝ}
    (hf : PlantAssump f D_f rho_f) (hN : 2 ≤ N)
    (hR : R ∈ Set.Ioo 0
      (rBar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    (hu0 : MemLinf01 u0) (hu0_lt : linfNorm u0 < R)
    (hq : q < R)
    (hbound : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < tmaxSup f N R u0 →
      linfNorm (maximalMildSol f N R u0 t) ≤ q) :
    tmaxSup f N R u0 = ⊤ := by
  by_contra hne
  set T : ℝ := (tmaxSup f N R u0).toReal
  have hT_pos : 0 < T :=
    ENNReal.toReal_pos (tmaxSup_pos hf hN hR hu0 hu0_lt).ne' hne
  have hT_eq : ENNReal.ofReal T = tmaxSup f N R u0 := ENNReal.ofReal_toReal hne
  set q' : ℝ := max q 0
  have hq'_lt : q' < R := max_lt hq hR.1
  set τstar : ℝ := tauLowerBound D_f rho_f (controllerDK D_f) (controllerCK D_f rho_f)
    controllerUpsilonK N R q'
  have hτstar_pos : 0 < τstar :=
    tauLowerBound_pos hf.D_f_pos hf.controllerDK_pos hf.controllerCK_pos hR hq'_lt
  set t0 : ℝ := max 0 (T - τstar / 2)
  have ht0_nn : 0 ≤ t0 := le_max_left _ _
  have ht0_lt_T : t0 < T := max_lt hT_pos (by linarith)
  have ht0_lt_max : ENNReal.ofReal t0 < tmaxSup f N R u0 := by
    rw [← hT_eq]
    exact ENNReal.ofReal_lt_ofReal_iff hT_pos |>.mpr ht0_lt_T
  have hsol_max := maximalMildSol_isCanonicalMildSolIio hf hN hR hu0 hu0_lt
  rw [isCanonicalMildSolIio_iff] at hsol_max
  have h_on_t0 : IsCanonicalMildSolOn f N u0 t0 (maximalMildSol f N R u0) :=
    hsol_max t0 ht0_nn ht0_lt_max
  have hbu_t0 : ∀ t ∈ Set.Icc 0 t0, linfNorm (maximalMildSol f N R u0 t) ≤ R := by
    intro t ht
    have ht_lt_max : ENNReal.ofReal t < tmaxSup f N R u0 :=
      (ENNReal.ofReal_le_ofReal ht.2).trans_lt ht0_lt_max
    exact maximalMildSol_linfNorm_le hf hN hR hu0 hu0_lt ht.1 ht_lt_max
  have hu_t0_mem : MemLinf01 (maximalMildSol f N R u0 t0) :=
    h_on_t0.memLinf01 ⟨ht0_nn, le_rfl⟩
  have hu_t0_le_q : linfNorm (maximalMildSol f N R u0 t0) ≤ q' :=
    (hbound t0 ht0_nn ht0_lt_max).trans (le_max_left q 0)
  have hu_t0_lt_R : linfNorm (maximalMildSol f N R u0 t0) < R :=
    lt_of_le_of_lt hu_t0_le_q hq'_lt
  have hτstar_le : τstar ≤ tauLowerBound D_f rho_f (controllerDK D_f) (controllerCK D_f rho_f)
      controllerUpsilonK N R (linfNorm (maximalMildSol f N R u0 t0)) := by
    dsimp only [τstar]
    rw [tauLowerBound_def, tauLowerBound_def]
    refine min_le_min ?_ le_rfl
    have hMF_pos : 0 < plantBoundMF D_f rho_f R :=
      plantBoundMF_pos hf.D_f_pos ⟨hR.1, lt_rho_f_of_mem_Ioo_rBar hR⟩
    refine div_le_div_of_nonneg_right ?_ hMF_pos.le
    exact sub_le_sub_left (max_le_max_right _ hu_t0_le_q) R
  obtain ⟨w, hw, hbw, _⟩ :=
    local_wellposed_sup_on hf hN hR hu_t0_mem hu_t0_lt_R hτstar_pos hτstar_le
  obtain ⟨hconcat, hbconcat⟩ := isCanonicalMildSolOn_shift_concat hf hR ht0_nn hτstar_pos.le
    h_on_t0 hw hbu_t0 hbw
  have hext_pos : 0 < t0 + τstar := by linarith
  have hadm_ext : AdmissibleHorizonSup f N R u0 (t0 + τstar) :=
    ⟨hext_pos, _, hconcat, hbconcat⟩
  have h_le_tmax : ENNReal.ofReal (t0 + τstar) ≤ tmaxSup f N R u0 := by
    rw [tmaxSup_def]
    exact le_iSup₂ (f := fun τ _ ↦ ENNReal.ofReal τ) (t0 + τstar) hadm_ext
  have h_gt_T : T < t0 + τstar := by linarith [le_max_right (0 : ℝ) (T - τstar / 2)]
  have h_gt_tmax : tmaxSup f N R u0 < ENNReal.ofReal (t0 + τstar) := by
    rw [← hT_eq]
    exact ENNReal.ofReal_lt_ofReal_iff hext_pos |>.mpr h_gt_T
  exact h_gt_tmax.not_ge h_le_tmax

end Papers.arxiv_2607_04361
