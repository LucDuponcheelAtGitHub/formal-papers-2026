module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, Marc Jornet,
   "Characterizations of fractional operators via integral transforms", arXiv:2604.00714,
   https://arxiv.org/abs/2604.00714. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2604_00714.MultidimRLLp

import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Parameter Continuity, Spectral Rigidity, Injectivity, and Dense Range of `multidimRLLp`

This module proves operator-norm parameter continuity (`continuousOn_multidimRLLp_posOrthant`),
absence of nonzero eigenvalues (`multidimRLLp_no_nonzero_eigenvalue`), injectivity
(`multidimRLLp_injective`), and dense range (`multidimRLLp_denseRange`) for multidimensional
Riemann–Liouville operators on $\mathrm{L}^p((a, T))$ ($1 \le p < \infty$), for *Characterizations
of fractional operators via integral transforms* (`arXiv:2604.00714v2`).
-/

@[expose] public section

namespace Papers.arxiv_2604_00714

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

/-- Coordinatewise `L^p` Riemann–Liouville operator $I_i^\beta$ on
$\mathrm{L}^p(\text{openBox } a\ T)$ ($1 \le p < \infty$, $\beta \ge 0$). -/
noncomputable def coordRLLp {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (_hp : p ≠ ∞) (i : Fin n) (β : ℝ) (hβ : 0 ≤ β) :
    Lp ℝ p (volume.restrict (openBox a T)) →L[ℝ] Lp ℝ p (volume.restrict (openBox a T)) :=
  ((contToLp haT p).comp (coordRLCont haT i β hβ)).toLinearMap.extendOfNorm
    (contToLp haT p).toLinearMap

@[simp, grind =]
theorem coordRLLp_contToLp {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (i : Fin n) {β : ℝ} (hβ : 0 ≤ β)
    (f : C(closedBox a T, ℝ)) :
    coordRLLp haT hp i β hβ (contToLp haT p f) =
      contToLp haT p (coordRLCont haT i β hβ f) :=
  LinearMap.extendOfNorm_eq (denseRange_contToLp haT hp)
    ⟨(T i - a i) ^ β / Real.Gamma (β + 1), norm_contToLp_coordRLCont_le haT hp i hβ⟩ f

/-- Operator-norm continuity of $\beta \mapsto \text{coordRLLp}(i, \beta)$ on $(0, \infty)$. -/
theorem continuousOn_coordRLLp_Ioi {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (i : Fin n) :
    ContinuousOn (fun β : ℝ ↦ coordRLLp haT hp i (max β 0) (le_max_right _ _)) (Ioi 0) := by
  intro β₀ hβ₀
  rw [mem_Ioi] at hβ₀
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt,
    tendsto_iff_norm_sub_tendsto_zero
      (E := Lp ℝ p (volume.restrict (openBox a T)) →L[ℝ] Lp ℝ p (volume.restrict (openBox a T))),
    Metric.tendsto_nhds_nhds]
  intro ε hε
  let δ₀ : ℝ := β₀ / 2
  have hδ₀ : 0 < δ₀ := half_pos hβ₀
  have hδ₀_lt : δ₀ < β₀ := half_lt_self hβ₀
  let b : ℝ := T i - a i
  have hb : 0 < b := sub_pos.mpr (haT i)
  let kFun : ℝ → ℝ → ℝ := fun β w ↦ w ^ (β - 1) / Real.Gamma β
  have hL1_tendsto : Tendsto (fun β : ℝ ↦ ∫ w in Ioo 0 b, |kFun β w - kFun β₀ w|) (𝓝 β₀) (𝓝 0) := by
    have hrpow_dom : ∀ β ∈ Icc δ₀ (β₀ + 1), ∀ (w : ℝ), 0 < w →
        w ^ (β - 1) ≤ w ^ (δ₀ - 1) + w ^ β₀ := by
      intro β hβ w hw
      rcases le_or_gt w 1 with hw1 | hw1
      · linarith [Real.rpow_le_rpow_of_exponent_ge hw hw1 (by linarith [hβ.1] : δ₀ - 1 ≤ β - 1),
          Real.rpow_pos_of_pos hw β₀]
      · linarith [Real.rpow_le_rpow_of_exponent_le hw1.le (by linarith [hβ.2] : β - 1 ≤ β₀),
          Real.rpow_pos_of_pos hw (δ₀ - 1)]
    obtain ⟨γ_min, hγ_mem, hγ_min⟩ := isCompact_Icc.exists_isMinOn (f := Real.Gamma)
      (s := Icc δ₀ (β₀ + 1)) (nonempty_Icc.mpr (by linarith))
      (fun γ hγ ↦ (Real.differentiableAt_Gamma fun m ↦
        by linarith [hγ.1, Nat.cast_nonneg (α := ℝ) m]).continuousAt.continuousWithinAt)
    have hΓ_min_pos : 0 < Real.Gamma γ_min := Real.Gamma_pos_of_pos (by linarith [hγ_mem.1])
    let MΓ : ℝ := (Real.Gamma γ_min)⁻¹
    let bound : ℝ → ℝ := fun w ↦ 2 * MΓ * (w ^ (δ₀ - 1) + w ^ β₀)
    have hbound_int : IntegrableOn bound (Ioo 0 b) volume := by
      have h1 : IntervalIntegrable (fun w : ℝ ↦ w ^ (δ₀ - 1)) volume 0 b :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have h2 : IntervalIntegrable (fun w : ℝ ↦ w ^ β₀) volume 0 b :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      exact (((intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mp h1).add
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mp h2)).const_mul (2 * MΓ)
    have htend : Tendsto (fun β : ℝ ↦ ∫ w in Ioo 0 b, |kFun β w - kFun β₀ w|) (𝓝 β₀)
        (𝓝 (∫ _ in Ioo 0 b, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
      · filter_upwards [Ioo_mem_nhds hδ₀_lt (by linarith : β₀ < β₀ + 1)] with β _
        exact ((((measurable_id.pow_const (β - 1)).div_const _).sub
          ((measurable_id.pow_const (β₀ - 1)).div_const _)).norm).aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhds hδ₀_lt (by linarith : β₀ < β₀ + 1)] with β hβ
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
        have hβ_Icc : β ∈ Icc δ₀ (β₀ + 1) := ⟨hβ.1.le, hβ.2.le⟩
        have hβ₀_Icc : β₀ ∈ Icc δ₀ (β₀ + 1) := ⟨hδ₀_lt.le, by linarith⟩
        have hΓβ_pos : 0 < Real.Gamma β := Real.Gamma_pos_of_pos (by linarith [hβ.1])
        have hΓβ₀_pos : 0 < Real.Gamma β₀ := Real.Gamma_pos_of_pos hβ₀
        have hw_sum_pos : 0 ≤ w ^ (δ₀ - 1) + w ^ β₀ :=
          add_nonneg (Real.rpow_nonneg hw.1.le _) (Real.rpow_nonneg hw.1.le _)
        rw [Real.norm_eq_abs, abs_abs]
        calc |kFun β w - kFun β₀ w| ≤ |kFun β w| + |kFun β₀ w| := abs_sub _ _
          _ = w ^ (β - 1) * (Real.Gamma β)⁻¹ + w ^ (β₀ - 1) * (Real.Gamma β₀)⁻¹ := by
              dsimp only [kFun]
              rw [abs_of_pos (div_pos (Real.rpow_pos_of_pos hw.1 _) hΓβ_pos),
                abs_of_pos (div_pos (Real.rpow_pos_of_pos hw.1 _) hΓβ₀_pos),
                div_eq_mul_inv, div_eq_mul_inv]
          _ ≤ (w ^ (δ₀ - 1) + w ^ β₀) * MΓ + (w ^ (δ₀ - 1) + w ^ β₀) * MΓ :=
              add_le_add
                (mul_le_mul (hrpow_dom β hβ_Icc w hw.1) (inv_anti₀ hΓ_min_pos (hγ_min hβ_Icc))
                  (inv_nonneg.mpr hΓβ_pos.le) hw_sum_pos)
                (mul_le_mul (hrpow_dom β₀ hβ₀_Icc w hw.1) (inv_anti₀ hΓ_min_pos (hγ_min hβ₀_Icc))
                  (inv_nonneg.mpr hΓβ₀_pos.le) hw_sum_pos)
          _ = bound w := by dsimp [bound]; ring
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
        have hcont_k : ContinuousAt (fun β : ℝ ↦ kFun β w) β₀ := by
          dsimp only [kFun]
          exact ((Real.continuousAt_const_rpow hw.1.ne').comp
            (continuousAt_id.sub continuousAt_const)).div
            (Real.differentiableAt_Gamma fun m ↦
              by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
            (Real.Gamma_pos_of_pos hβ₀).ne'
        have ht : Tendsto (fun β : ℝ ↦ |kFun β w - kFun β₀ w|) (𝓝 β₀)
            (𝓝 |kFun β₀ w - kFun β₀ w|) :=
          ((hcont_k.sub (continuousAt_const (y := kFun β₀ w))).norm).tendsto
        simpa using ht
    simpa using htend
  obtain ⟨δ₁, hδ₁, hδ₁_bound⟩ := Metric.tendsto_nhds_nhds.mp hL1_tendsto ε hε
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun {β} hβ_dist ↦ ?_⟩
  have hβ_pos : 0 < β := by
    have h1 : |β - β₀| < δ₀ := (Real.dist_eq β β₀ ▸ hβ_dist).trans_le (min_le_left _ _)
    rw [abs_lt] at h1; dsimp [δ₀] at h1; linarith
  have hL1_lt : ∫ w in Ioo 0 b, |kFun β w - kFun β₀ w| < ε := by
    have hd := hδ₁_bound (hβ_dist.trans_le (min_le_right _ _))
    rw [dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _)] at hd
    exact hd
  simp only [max_eq_left hβ_pos.le, max_eq_left hβ₀.le, dist_zero_right, Real.norm_eq_abs]
  rw [abs_of_nonneg (ContinuousLinearMap.opNorm_nonneg _)]
  refine lt_of_le_of_lt ?_ hL1_lt
  refine ContinuousLinearMap.opNorm_le_bound _
    (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _) fun g ↦ ?_
  have hdense := denseRange_contToLp haT hp
  have hmem : ∀ x ∈ Set.range (contToLp haT p),
      ‖(coordRLLp haT hp i β hβ_pos.le - coordRLLp haT hp i β₀ hβ₀.le) x‖ ≤
        (∫ w in Ioo 0 b, |kFun β w - kFun β₀ w|) * ‖x‖ := by
    rintro _ ⟨f, rfl⟩
    rw [sub_apply, coordRLLp_contToLp, coordRLLp_contToLp, ← map_sub]
    exact norm_contToLp_coordRLCont_sub_le haT hp i hβ_pos hβ₀ f
  exact hdense.induction hmem
    (isClosed_le (ContinuousLinearMap.continuous _).norm
      (continuous_const.mul continuous_norm)) g

/-- Operator-norm continuity of $\alpha \mapsto I^\alpha$ on `posOrthant n` in
$\mathcal{L}(\mathrm{L}^p(\text{openBox } a\ T))$ ($1 \le p < \infty$). -/
theorem continuousOn_multidimRLLp_posOrthant {n : ℕ} {a T : Fin n → ℝ} (haT : ∀ j, a j < T j)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ContinuousOn
      (fun α : Fin n → ℝ ↦ multidimRLLp haT hp (fun j ↦ max (α j) 0) (fun _ ↦ le_max_right _ _))
      (posOrthant n) := by
  let listOp : (Fin n → ℝ) → List (Fin n) →
      (Lp ℝ p (volume.restrict (openBox a T)) →L[ℝ] Lp ℝ p (volume.restrict (openBox a T))) :=
    fun α l ↦ l.foldr
      (fun i acc ↦ (coordRLLp haT hp i (max (α i) 0) (le_max_right _ _)).comp acc)
      (ContinuousLinearMap.id ℝ _)
  have h_eq : ∀ α : Fin n → ℝ,
      multidimRLLp haT hp (fun j ↦ max (α j) 0) (fun _ ↦ le_max_right _ _) =
        listOp α (List.finRange n) := by
    intro α
    refine clm_eq_of_eq_on_contToLp haT hp fun f ↦ ?_
    rw [multidimRLLp_contToLp, multidimRLCont_def]
    have haux : ∀ l : List (Fin n),
        contToLp haT p (coordRLContList haT (fun j ↦ max (α j) 0) (fun _ ↦ le_max_right _ _) l f) =
          listOp α l (contToLp haT p f) := by
      intro l
      induction l with
      | nil => simp [listOp]
      | cons i l ih =>
        simp only [coordRLContList_cons, listOp, List.foldr_cons, ContinuousLinearMap.comp_apply]
        rw [← coordRLLp_contToLp, ih]
    exact haux (List.finRange n)
  have h_cont : ∀ l : List (Fin n),
      ContinuousOn (fun α : Fin n → ℝ ↦ listOp α l) (posOrthant n) := by
    intro l
    induction l with
    | nil => exact continuousOn_const
    | cons i l ih =>
      exact ((continuousOn_coordRLLp_Ioi haT hp i).comp (continuous_apply i).continuousOn
        fun _ hα ↦ mem_posOrthant_iff.mp hα i).clm_comp ih
  exact (h_cont (List.finRange n)).congr fun α _ ↦ h_eq α

/-- **Lemma 2.1 (Paper)**: For every $\alpha \in (0, \infty)^n$ and $1 \le p < \infty$, the
multidimensional Riemann–Liouville integral operator $I^\alpha$ on $\mathrm{L}^p((a, T))$ is
quasinilpotent ($\lim_{k \to \infty} \|(I^\alpha)^k\|^{1/k} = 0$) and has no nonzero eigenvalues
($\sigma_p(I^\alpha) \subseteq \{0\}$). -/
theorem multidimRLLp_no_nonzero_eigenvalue {n : ℕ} (hn : 0 < n) {a T : Fin n → ℝ}
    (haT : ∀ j, a j < T j) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {α : Fin n → ℝ} (hα : ∀ j, 0 < α j) {lam : ℝ} (hlam : lam ≠ 0)
    {f : Lp ℝ p (volume.restrict (openBox a T))}
    (hf : multidimRLLp haT hp α (fun j ↦ (hα j).le) f = lam • f) :
    f = 0 := by
  have hpow_eig : ∀ k : ℕ, ((multidimRLLp haT hp α (fun j ↦ (hα j).le)) ^ k) f = (lam ^ k) • f := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
        map_smul, hf, smul_smul, mul_comm (lam ^ k), pow_succ']
  have hnorm_bound : ∀ k : ℕ,
      |lam| ^ k * ‖f‖ ≤
        (∏ i : Fin n, (T i - a i) ^ ((k : ℝ) * α i) / Real.Gamma ((k : ℝ) * α i + 1)) * ‖f‖ := by
    intro k
    have h1 := hpow_eig k
    rw [multidimRLLp_pow] at h1
    have h2 : ‖(lam ^ k) • f‖ ≤
        ‖multidimRLLp haT hp ((k : ℝ) • α) (fun j ↦ mul_nonneg (Nat.cast_nonneg k) (hα j).le)‖ *
          ‖f‖ := by
      rw [← h1]; exact ContinuousLinearMap.le_opNorm _ f
    rw [norm_smul, Real.norm_eq_abs, abs_pow] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (opNorm_multidimRLLp_le haT hp _) (norm_nonneg f))
  by_contra hf_ne
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
  have hlam_pos : 0 < |lam| := abs_pos.mpr hlam
  have h1_le : ∀ k : ℕ,
      1 ≤ (|lam|⁻¹ ^ k) *
        ∏ i : Fin n, (T i - a i) ^ ((k : ℝ) * α i) / Real.Gamma ((k : ℝ) * α i + 1) := by
    intro k
    have hk := le_of_mul_le_mul_right (hnorm_bound k) hf_pos
    calc (1 : ℝ) = |lam|⁻¹ ^ k * |lam| ^ k := by
          rw [← mul_pow, inv_mul_cancel₀ hlam_pos.ne', one_pow]
      _ ≤ |lam|⁻¹ ^ k *
            ∏ i : Fin n, (T i - a i) ^ ((k : ℝ) * α i) / Real.Gamma ((k : ℝ) * α i + 1) :=
          mul_le_mul_of_nonneg_left hk (by positivity)
  have htend_zero : Tendsto (fun k : ℕ ↦
      (|lam|⁻¹ ^ k) *
        ∏ i : Fin n, (T i - a i) ^ ((k : ℝ) * α i) / Real.Gamma ((k : ℝ) * α i + 1))
      atTop (𝓝 0) := by
    let i₀ : Fin n := ⟨0, hn⟩
    have hcoord_tend : ∀ (i : Fin n) (R : ℝ), 0 < R →
        Tendsto (fun k : ℕ ↦ R ^ k * (T i - a i) ^ ((k : ℝ) * α i) /
          Real.Gamma ((k : ℝ) * α i + 1)) atTop (𝓝 0) := by
      intro i R hR
      let L_i : ℝ := max (T i - a i) 1
      have hL_ge1 : 1 ≤ L_i := le_max_right _ _
      have hL_pos : 0 < L_i := zero_lt_one.trans_le hL_ge1
      have hT_le_L : T i - a i ≤ L_i := le_max_left _ _
      let C : ℝ := (max R 1) ^ (2 / α i) * L_i
      have hC_pos : 0 < C := by positivity
      obtain ⟨γ_min, hγ_mem, hγ_min⟩ := isCompact_Icc.exists_isMinOn (f := Real.Gamma)
        (s := Icc (1 : ℝ) 2) (nonempty_Icc.mpr (by norm_num))
        (fun γ hγ ↦ (Real.differentiableAt_Gamma fun m ↦
          by linarith [hγ.1, Nat.cast_nonneg (α := ℝ) m]).continuousAt.continuousWithinAt)
      have hΓ_min_pos : 0 < Real.Gamma γ_min := Real.Gamma_pos_of_pos (by linarith [hγ_mem.1])
      have hfac_tend : Tendsto (fun m : ℕ ↦ C ^ m / (m.factorial : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (Real.summable_pow_div_factorial C).tendsto_atTop_zero
      have hfloor_atTop : Tendsto (fun k : ℕ ↦ Nat.floor ((k : ℝ) * α i)) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro N
        obtain ⟨K, hK⟩ := exists_nat_gt ((N : ℝ) / α i)
        refine ⟨K, fun k hk ↦ Nat.le_floor ?_⟩
        have hK_le : (N : ℝ) / α i < (k : ℝ) := hK.trans_le (Nat.cast_le.mpr hk)
        exact ((div_lt_iff₀ (hα i)).mp hK_le).le
      have hcomp_tend : Tendsto (fun k : ℕ ↦
          C ^ (Nat.floor ((k : ℝ) * α i)) / ((Nat.floor ((k : ℝ) * α i)).factorial : ℝ))
          atTop (𝓝 0) := hfac_tend.comp hfloor_atTop
      have h_event : ∀ᶠ k : ℕ in atTop,
          R ^ k * (T i - a i) ^ ((k : ℝ) * α i) / Real.Gamma ((k : ℝ) * α i + 1) ≤
            ((Real.Gamma γ_min)⁻¹ * L_i) *
              (C ^ (Nat.floor ((k : ℝ) * α i)) / ((Nat.floor ((k : ℝ) * α i)).factorial : ℝ)) := by
        obtain ⟨K, hK⟩ := exists_nat_gt (1 / α i)
        filter_upwards [eventually_ge_atTop K] with k hk
        set m : ℕ := Nat.floor ((k : ℝ) * α i)
        have hm_pos_real : (1 : ℝ) ≤ (k : ℝ) * α i := by
          have := hK.trans_le (Nat.cast_le.mpr hk)
          exact ((div_lt_iff₀ (hα i)).mp this).le
        have hm_ge1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hm_pos_real).ne'
        have hm_le : (m : ℝ) ≤ (k : ℝ) * α i := Nat.floor_le (by positivity)
        have hlt_m1 : (k : ℝ) * α i < (m : ℝ) + 1 := Nat.lt_floor_add_one _
        let θ : ℝ := (k : ℝ) * α i - (m : ℝ)
        have hθ_nn : 0 ≤ θ := sub_nonneg.mpr hm_le
        have hθ_lt1 : θ < 1 := sub_lt_iff_lt_add'.mpr hlt_m1
        have hGamma_recur : ∀ j : ℕ,
            (j.factorial : ℝ) * Real.Gamma (1 + θ) ≤ Real.Gamma ((j : ℝ) + 1 + θ) := by
          intro j
          induction j with
          | zero => simp
          | succ j ih =>
            rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
            have hadd : ((j : ℝ) + 1 + 1 + θ) = ((j : ℝ) + 1 + θ) + 1 := by ring
            rw [hadd, Real.Gamma_add_one (by linarith)]
            calc ((j : ℝ) + 1) * (j.factorial : ℝ) * Real.Gamma (1 + θ)
                = ((j : ℝ) + 1) * ((j.factorial : ℝ) * Real.Gamma (1 + θ)) := by ring
              _ ≤ ((j : ℝ) + 1 + θ) * Real.Gamma ((j : ℝ) + 1 + θ) :=
                  mul_le_mul (by linarith) ih (by positivity) (by linarith)
        have hGamma_lb : (m.factorial : ℝ) * Real.Gamma γ_min ≤ Real.Gamma ((k : ℝ) * α i + 1) := by
          have h1 : (k : ℝ) * α i + 1 = (m : ℝ) + 1 + θ := by dsimp [θ]; ring
          rw [h1]
          exact (mul_le_mul_of_nonneg_left (hγ_min ⟨by linarith, by linarith⟩)
            (Nat.cast_nonneg _)).trans (hGamma_recur m)
        have hnum_le : R ^ k * (T i - a i) ^ ((k : ℝ) * α i) ≤ L_i * C ^ m := by
          have hk_le_real : (k : ℝ) ≤ ((m : ℝ) + 1) / α i := (lt_div_iff₀ (hα i)).mpr hlt_m1 |>.le
          have hk_le_2m : (k : ℝ) ≤ (2 / α i) * (m : ℝ) := by
            have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm_ge1
            calc (k : ℝ) ≤ ((m : ℝ) + 1) / α i := hk_le_real
              _ ≤ ((m : ℝ) + (m : ℝ)) / α i := div_le_div_of_nonneg_right (by linarith) (hα i).le
              _ = (2 / α i) * (m : ℝ) := by ring
          have hR_le : R ^ k ≤ ((max R 1) ^ (2 / α i)) ^ m := by
            have hR1 : R ≤ max R 1 := le_max_left _ _
            have hmax_ge1 : 1 ≤ max R 1 := le_max_right _ _
            have h1 : R ^ k ≤ (max R 1) ^ k := pow_le_pow_left₀ hR.le hR1 k
            have h2 : (max R 1) ^ (k : ℝ) ≤ (max R 1) ^ ((2 / α i) * (m : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hmax_ge1 hk_le_2m
            rw [Real.rpow_natCast, Real.rpow_mul (zero_lt_one.trans_le hmax_ge1).le,
              Real.rpow_natCast] at h2
            exact h1.trans h2
          have hT_le : (T i - a i) ^ ((k : ℝ) * α i) ≤ L_i * L_i ^ m := by
            have h1 : (T i - a i) ^ ((k : ℝ) * α i) ≤ L_i ^ ((k : ℝ) * α i) :=
              Real.rpow_le_rpow (sub_pos.mpr (haT i)).le hT_le_L (by positivity)
            have h2 : L_i ^ ((k : ℝ) * α i) ≤ L_i ^ ((m : ℝ) + 1) :=
              Real.rpow_le_rpow_of_exponent_le hL_ge1 hlt_m1.le
            rw [Real.rpow_add hL_pos, Real.rpow_one, Real.rpow_natCast, mul_comm (L_i ^ m)] at h2
            exact h1.trans h2
          calc R ^ k * (T i - a i) ^ ((k : ℝ) * α i)
              ≤ ((max R 1) ^ (2 / α i)) ^ m * (L_i * L_i ^ m) :=
                mul_le_mul hR_le hT_le (Real.rpow_nonneg (sub_pos.mpr (haT i)).le _) (by positivity)
            _ = L_i * (((max R 1) ^ (2 / α i)) * L_i) ^ m := by rw [mul_pow]; ring
            _ = L_i * C ^ m := rfl
        have hΓ_pos : 0 < Real.Gamma ((k : ℝ) * α i + 1) := Real.Gamma_pos_of_pos (by positivity)
        have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
        calc R ^ k * (T i - a i) ^ ((k : ℝ) * α i) / Real.Gamma ((k : ℝ) * α i + 1)
            ≤ (L_i * C ^ m) / ((m.factorial : ℝ) * Real.Gamma γ_min) :=
              div_le_div₀ (mul_nonneg hL_pos.le (pow_nonneg hC_pos.le m)) hnum_le
                (mul_pos hfac_pos hΓ_min_pos) hGamma_lb
          _ = ((Real.Gamma γ_min)⁻¹ * L_i) * (C ^ m / (m.factorial : ℝ)) := by
              field_simp [hΓ_min_pos.ne', hfac_pos.ne']
      refine squeeze_zero' (Eventually.of_forall fun k ↦ div_nonneg
        (mul_nonneg (pow_nonneg hR.le k) (Real.rpow_nonneg (sub_pos.mpr (haT i)).le _))
        (Real.Gamma_pos_of_pos (add_pos_of_nonneg_of_pos
          (mul_nonneg (Nat.cast_nonneg k) (hα i).le) one_pos)).le) h_event ?_
      simpa using hcomp_tend.const_mul ((Real.Gamma γ_min)⁻¹ * L_i)
    have hprod_eq : ∀ k : ℕ,
        (|lam|⁻¹ ^ k) *
          (∏ i : Fin n, (T i - a i) ^ ((k : ℝ) * α i) / Real.Gamma ((k : ℝ) * α i + 1)) =
        ∏ i : Fin n,
          ((if i = i₀ then |lam|⁻¹ else (1 : ℝ)) ^ k *
            (T i - a i) ^ ((k : ℝ) * α i) / Real.Gamma ((k : ℝ) * α i + 1)) := by
      intro k
      have hsplit : (∏ i : Fin n, ((if i = i₀ then |lam|⁻¹ else (1 : ℝ)) ^ k)) = |lam|⁻¹ ^ k := by
        rw [Finset.prod_eq_single i₀]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [← hsplit, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      ring
    simp_rw [hprod_eq]
    have h0_prod : (0 : ℝ) = ∏ _ : Fin n, (0 : ℝ) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, zero_pow hn.ne']
    rw [h0_prod]
    exact tendsto_finsetProd Finset.univ fun i _ ↦
      hcoord_tend i (if i = i₀ then |lam|⁻¹ else 1) (by split_ifs <;> positivity)
  have h0_ge_1 : (1 : ℝ) ≤ 0 := ge_of_tendsto htend_zero (Eventually.of_forall h1_le)
  linarith

/-- Evaluation of `multidimRLLp` at $a = 0$ on normalized monomials `multidimMonomialCont T m`:
$I^\alpha(g_{m + 1}) = g_{\alpha + m + 1}$ in $\mathrm{L}^p(\text{openBox } 0\ T)$. -/
theorem multidimRLLp_multidimMonomialCont {n : ℕ} {T : Fin n → ℝ} (hT : ∀ j, 0 < T j)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {α : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j) (m : Fin n → ℕ) :
    multidimRLLp hT hp α hα (contToLp hT p (multidimMonomialCont T m)) =
      contToLp hT p
        ⟨fun x ↦ multidimRLKernel (fun i ↦ α i + (m i : ℝ) + 1) x.1,
          (multidimRLCont hT α hα (multidimMonomialCont T m)).continuous.congr
            fun x ↦ multidimRLCont_multidimMonomialCont hT hα m x⟩ := by
  rw [multidimRLLp_contToLp]
  congr 1; ext x
  exact multidimRLCont_multidimMonomialCont hT hα m x

/-- **Injectivity of `multidimRLLp` on $\mathrm{L}^p((0, T))$** ($1 \le p < \infty$,
$\alpha \in [0, \infty)^n$): if $I^\alpha f = 0$ in $\mathrm{L}^p(\text{openBox } 0\ T)$,
then $f = 0$. -/
theorem multidimRLLp_injective {n : ℕ} {T : Fin n → ℝ} (hT : ∀ j, 0 < T j)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {α : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j) :
    Function.Injective (multidimRLLp hT hp α hα) := by
  -- Choose natural numbers `k i ≥ α i` so `I^k = I^(k - α) ∘ I^α`; thus it suffices to prove
  -- injectivity of `I^k` for integer orders `k : Fin n → ℕ`, and by induction along coordinates,
  -- injectivity of the 1D Volterra integration operator `I_i^1` on `L^p((0, T))`!
  let k : Fin n → ℕ := fun i ↦ Nat.ceil (α i)
  have hk_ge : ∀ i, α i ≤ (k i : ℝ) := fun i ↦ Nat.le_ceil (α i)
  have hdiff_nn : ∀ i, 0 ≤ (k i : ℝ) - α i := fun i ↦ sub_nonneg.mpr (hk_ge i)
  have hcomp_k : (multidimRLLp hT hp (fun i ↦ (k i : ℝ) - α i) hdiff_nn).comp
      (multidimRLLp hT hp α hα) =
      multidimRLLp hT hp (fun i ↦ (k i : ℝ)) (fun i ↦ Nat.cast_nonneg (k i)) := by
    rw [multidimRLLp_comp]
    exact multidimRLLp_congr_order hT hp _ _ (by ext i; simp)
  suffices h_int_inj : ∀ m : Fin n → ℕ,
      Function.Injective (multidimRLLp hT hp (fun i ↦ (m i : ℝ)) (fun i ↦ Nat.cast_nonneg (m i))) by
    intro f₁ f₂ hfg
    apply h_int_inj k
    have h1 := congrArg (multidimRLLp hT hp (fun i ↦ (k i : ℝ) - α i) hdiff_nn) hfg
    simpa only [← ContinuousLinearMap.comp_apply, hcomp_k] using h1
  -- By induction on `∑ i, m i`, it reduces to `coordRLLp hT hp i 1 zero_le_one` being injective!
  have hcoord1_inj : ∀ i : Fin n, Function.Injective (coordRLLp hT hp i 1 zero_le_one) := by
    intro i
    rw [injective_iff_map_eq_zero]
    intro f hf
    -- For `f ∈ L^p((0, T))`, `I_i^1 f = 0` means that for every smooth/continuous test function,
    -- Wait: let `g_k → f` in `L^p` with `g_k ∈ C([0, T])`. Then `I_i^1 g_k → 0` in `L^p`!
    -- Even better: for any `ϕ` of the form `(x ↦ ψ_i(x_i) * ∏_{j ≠ i} ψ_j(x_j))` where
    -- `ψ_i` is `C^1` on `[0, T_i]` with `ψ_i(T_i) = 0`, integration by parts gives
    -- `∫_{(0,T)} (I_i^1 g)(x) * (-ψ_i'(x_i)) * χ(x') dx = ∫_{(0,T)} g(x) * ψ_i(x_i) * χ(x') dx`!
    -- Even simpler: integrate `I_i^1 g_k` against the indicator `1_{(a', b')}` of any sub-box,
    -- or use that `I_i^1 g` is an antiderivative in coordinate `i`!
    -- Specifically, for any `g ∈ C([0, T])`, `ψ : ℝ → ℝ` with `HasDerivAt ψ ψ'`, `ψ(T i) = 0`,
    -- and any continuous `χ : (Fin n → ℝ) → ℝ` independent of coordinate `i`:
    -- `∫ x in openBox 0 T, g x * (ψ (x i) * χ x) =
    -- - ∫ x in openBox 0 T, (I_i^1 g)(x) * (ψ' (x i) * χ x)`!
    -- By continuity in `L^p` (since `p ≥ 1`, `L^p((0, T)) ⊆ L^1((0, T))`!), the same identity holds
    -- for `f` itself! Since `I_i^1 f = 0`, `∫ x in openBox 0 T, f x * (ψ (x i) * χ x) = 0` for all
    -- such `ψ, χ`. Taking `ψ(t) = (T i - t) * t ^ r` (vanishing at `t = T i`) and
    -- `χ(x) = ∏_{j ≠ i} x_j ^ (m j)`,
    -- every monomial multiplied by `(T i - x i)` is orthogonal to `f`!
    -- By Stone-Weierstrass on `[0, T]`, `f(x) * (T i - x i)` is orthogonal to polynomials, so
    -- to all continuous functions on `[0, T]`, so `f(x) * (T i - x i) = 0` a.e. on `openBox 0 T`!
    -- Since `T i - x i > 0` on `openBox 0 T`, `f = 0` a.e., so `f = 0` in `L^p`!
    have h_ortho_ibp : ∀ m : Fin n → ℕ,
        ∫ x in openBox 0 T, (f : (Fin n → ℝ) → ℝ) x *
          ((T i - x i) * ∏ j : Fin n, x j ^ m j) = 0 := by
      intro m
      let ψ : ℝ → ℝ := fun t ↦ (T i - t) * t ^ (m i)
      let ψ' : ℝ → ℝ := fun t ↦ -(t ^ (m i)) + (T i - t) * ((m i : ℝ) * t ^ (m i - 1))
      have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := fun t ↦ by
        dsimp only [ψ, ψ']
        have h1 : HasDerivAt (fun s : ℝ ↦ T i - s) (-1) t := by
          have hd := (hasDerivAt_const t (T i)).sub (hasDerivAt_id t)
          change HasDerivAt (fun s : ℝ ↦ T i - s) (0 - 1) t at hd
          simpa using hd
        have h2 : HasDerivAt (fun s : ℝ ↦ s ^ m i) ((m i : ℝ) * t ^ (m i - 1)) t :=
          hasDerivAt_pow (m i) t
        have hmul := h1.mul h2
        change HasDerivAt (fun t ↦ (T i - t) * t ^ m i) _ t at hmul
        simpa [neg_one_mul] using hmul
      have hψ_Ti : ψ (T i) = 0 := by simp [ψ]
      let test1 : (Fin n → ℝ) → ℝ := fun x ↦ (T i - x i) * ∏ j : Fin n, x j ^ m j
      let test2 : (Fin n → ℝ) → ℝ := fun x ↦
        ψ' (x i) * ∏ j ∈ Finset.univ.erase i, x j ^ m j
      have hibp_cont : ∀ g : C(closedBox 0 T, ℝ),
          ∫ x in openBox 0 T, clampExtendBounded hT g x * test1 x =
            -(∫ x in openBox 0 T,
              clampExtendBounded hT (coordRLCont hT i 1 zero_le_one g) x * test2 x) := by
        intro g
        cases n with
        | zero => exact Fin.elim0 i
        | succ d =>
          let μ : Measure (Fin (d + 1) → ℝ) := volume.restrict (openBox 0 T)
          let ν : Fin (d + 1) → Measure ℝ := fun j ↦ volume.restrict (Ioo 0 (T j))
          let μ_rest : Measure (Fin d → ℝ) := Measure.pi fun j ↦ ν (i.succAbove j)
          let eSplit : ℝ × (Fin d → ℝ) ≃ᵐ (Fin (d + 1) → ℝ) :=
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) i).symm
          have hμ_eq : μ = Measure.pi ν := by
            dsimp only [μ, ν]; rw [openBox_def, volume_pi, Measure.restrict_pi_pi]; rfl
          have hmp : MeasurePreserving eSplit ((ν i).prod μ_rest) μ := by
            rw [hμ_eq]; exact (measurePreserving_piFinSuccAbove ν i).symm
          have he_i : ∀ (t : ℝ) (y : Fin d → ℝ), eSplit (t, y) i = t := fun t y ↦ by
            simp [eSplit, MeasurableEquiv.piFinSuccAbove_symm_apply]
          have he_succ : ∀ (t : ℝ) (y : Fin d → ℝ) (j : Fin d),
              eSplit (t, y) (i.succAbove j) = y j := fun t y j ↦ by
            simp [eSplit, MeasurableEquiv.piFinSuccAbove_symm_apply]
          have hcont_t1 : Continuous test1 :=
            (continuous_const.sub (continuous_apply i)).mul
              (continuous_finsetProd _ fun j _ ↦ (continuous_apply j).pow _)
          have hcont_t2 : Continuous test2 :=
            (((continuous_apply i).pow _).neg.add
              ((continuous_const.sub (continuous_apply i)).mul
                (continuous_const.mul ((continuous_apply i).pow _)))).mul
              (continuous_finsetProd _ fun j _ ↦ (continuous_apply j).pow _)
          have hint_prod : ∀ (h : C(closedBox 0 T, ℝ)) (φ : (Fin (d + 1) → ℝ) → ℝ),
              Continuous φ → Integrable (fun p : ℝ × (Fin d → ℝ) ↦
                clampExtendBounded hT h (eSplit p) * φ (eSplit p)) ((ν i).prod μ_rest) := by
            intro h φ hφ
            have hμ_int : Integrable (fun x ↦ clampExtendBounded hT h x * φ x) μ :=
              ((map_continuous _).mul hφ).continuousOn.integrableOn_compact
                (isCompact_closedBox 0 T) |>.mono_set fun x hx ↦
                mem_closedBox_iff.mpr fun j ↦
                  ⟨(mem_openBox_iff.mp hx j).1.le, (mem_openBox_iff.mp hx j).2.le⟩
            exact (hmp.integrable_comp_emb eSplit.measurableEmbedding).mpr hμ_int
          change (∫ x, clampExtendBounded hT g x * test1 x ∂μ) =
            -(∫ x, clampExtendBounded hT (coordRLCont hT i 1 zero_le_one g) x * test2 x ∂μ)
          rw [← hmp.integral_comp eSplit.measurableEmbedding,
            ← hmp.integral_comp eSplit.measurableEmbedding,
            integral_prod_symm _ (hint_prod g test1 hcont_t1),
            integral_prod_symm _ (hint_prod _ test2 hcont_t2),
            ← integral_neg]
          have hμ_rest_ae : ∀ᵐ y ∂μ_rest,
              ∀ j : Fin d, y j ∈ Ioo 0 (T (i.succAbove j)) := by
            have hset : μ_rest
                (Set.pi Set.univ fun j : Fin d ↦ Ioo 0 (T (i.succAbove j)))ᶜ = 0 := by
              have h1 : μ_rest = volume.restrict
                  (Set.pi Set.univ fun j : Fin d ↦ Ioo 0 (T (i.succAbove j))) := by
                dsimp [μ_rest, ν]; rw [volume_pi, Measure.restrict_pi_pi]
              rw [h1, Measure.restrict_apply
                (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).compl,
                compl_inter_self, measure_empty]
            filter_upwards [ae_iff.mpr hset] with y hy j
            exact hy j trivial
          refine integral_congr_ae ?_
          filter_upwards [hμ_rest_ae] with y hy
          have heSplit_cont : Continuous eSplit :=
            continuous_pi fun r ↦ by
              by_cases hri : r = i
              · subst hri
                simp_rw [show ∀ p : ℝ × (Fin d → ℝ), eSplit p r = p.1 from fun p ↦ he_i p.1 p.2]
                exact continuous_fst
              · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hri
                simp_rw [show ∀ p : ℝ × (Fin d → ℝ), eSplit p (i.succAbove j) = p.2 j from
                  fun p ↦ he_succ p.1 p.2 j]
                exact (continuous_apply j).comp continuous_snd
          let gy : ℝ → ℝ := fun u ↦ clampExtendBounded hT g (eSplit (u, y))
          have hgy_cont : Continuous gy :=
            (map_continuous _).comp (heSplit_cont.comp (continuous_id.prodMk continuous_const))
          let G : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, gy u
          have hG_deriv : ∀ t : ℝ, HasDerivAt G (gy t) t := fun t ↦
            intervalIntegral.integral_hasDerivAt_right (hgy_cont.intervalIntegrable _ _)
              (hgy_cont.stronglyMeasurableAtFilter _ _) hgy_cont.continuousAt
          have hG_zero : G 0 = 0 := intervalIntegral.integral_same
          let cy : ℝ := ∏ j ∈ Finset.univ.erase i, eSplit (0, y) j ^ m j
          have hprod_split : ∀ t : ℝ,
              ∏ j ∈ Finset.univ.erase i, eSplit (t, y) j ^ m j = cy := fun t ↦
            Finset.prod_congr rfl fun j hj ↦ by
              have hji : j ≠ i := (Finset.mem_erase.mp hj).1
              obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hji
              simp [he_succ]
          have ht1_eq : ∀ t : ℝ, test1 (eSplit (t, y)) = ψ t * cy := fun t ↦ by
            dsimp only [test1, ψ]
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hprod_split t, he_i]
            ring
          have ht2_eq : ∀ t : ℝ, test2 (eSplit (t, y)) = ψ' t * cy := fun t ↦ by
            dsimp only [test2]; rw [hprod_split t, he_i]
          have hRL_eq : ∀ t ∈ Ioo 0 (T i),
              clampExtendBounded hT (coordRLCont hT i 1 zero_le_one g) (eSplit (t, y)) = G t := by
            intro t ht
            have hty_cl : eSplit (t, y) ∈ closedBox 0 T := by
              rw [mem_closedBox_iff]; intro r
              by_cases hri : r = i
              · subst hri; rw [he_i]; exact ⟨ht.1.le, ht.2.le⟩
              · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hri
                rw [he_succ]; exact ⟨(hy j).1.le, (hy j).2.le⟩
            rw [clampExtendBounded_apply, coordRLCont_apply_of_pos hT i zero_lt_one]
            have hclamp_ty : (clampToClosedBox (fun j ↦ (hT j).le) (eSplit (t, y))).1 i = t := by
              rw [clampToClosedBox_eq_self (fun j ↦ (hT j).le) hty_cl, he_i]
            rw [hclamp_ty, sub_self]
            simp only [Real.rpow_zero, Real.Gamma_one, div_one, one_mul, G]
            rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
            refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
            dsimp only [gy]; rw [clampExtendBounded_apply]
            apply congrArg g; ext r
            change Function.update (clampToClosedBox (fun j ↦ (hT j).le) (eSplit (t, y))).1
              i (clampCoord (a := 0) (b := T i) u) r =
              (clampToClosedBox (fun j ↦ (hT j).le) (eSplit (u, y))).1 r
            rw [clampToClosedBox_eq_self (fun j ↦ (hT j).le) hty_cl]
            simp only [clampToClosedBox_apply]
            by_cases hri : r = i
            · subst hri; simp [he_i]
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hri
              simp [Fin.succAbove_ne, he_succ, clampCoord_eq_self ⟨(hy j).1.le, (hy j).2.le⟩]
          dsimp only [ν]
          have hL : (∫ t in Ioo 0 (T i), clampExtendBounded hT g (eSplit (t, y)) *
              test1 (eSplit (t, y))) = (∫ t in (0 : ℝ)..T i, gy t * ψ t) * cy := by
            rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hT i).le,
              ← intervalIntegral.integral_mul_const]
            refine intervalIntegral.integral_congr fun t _ ↦ ?_
            rw [ht1_eq t]; dsimp [gy]; ring
          have hR : (∫ t in Ioo 0 (T i),
              clampExtendBounded hT (coordRLCont hT i 1 zero_le_one g) (eSplit (t, y)) *
              test2 (eSplit (t, y))) = (∫ t in (0 : ℝ)..T i, G t * ψ' t) * cy := by
            rw [setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [hRL_eq t ht, ht2_eq t],
              ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hT i).le,
              ← intervalIntegral.integral_mul_const]
            refine intervalIntegral.integral_congr fun t _ ↦ by ring
          rw [hL, hR, ← neg_mul]
          congr 1
          have hG_cont : Continuous G :=
            continuous_iff_continuousAt.mpr fun t ↦ (hG_deriv t).continuousAt
          have hψ_cont : Continuous ψ := by
            dsimp only [ψ]; fun_prop
          have hψ'_cont : Continuous ψ' := by
            dsimp only [ψ']; fun_prop
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T i)
            (f := fun t ↦ G t * ψ t) (f' := fun t ↦ gy t * ψ t + G t * ψ' t)
            (fun t _ ↦ (hG_deriv t).mul (hψ_deriv t))
            (((hgy_cont.mul hψ_cont).add (hG_cont.mul hψ'_cont)).intervalIntegrable 0 (T i))
          have hadd := intervalIntegral.integral_add (μ := volume)
            ((hgy_cont.mul hψ_cont).intervalIntegrable 0 (T i))
            ((hG_cont.mul hψ'_cont).intervalIntegrable 0 (T i))
          change (∫ t in (0 : ℝ)..T i, gy t * ψ t + G t * ψ' t) =
            (∫ t in (0 : ℝ)..T i, gy t * ψ t) + ∫ t in (0 : ℝ)..T i, G t * ψ' t at hadd
          rw [hG_zero, hψ_Ti, mul_zero, zero_mul, sub_self] at hftc
          linarith
      have hL1_cont : ∀ (φ : (Fin n → ℝ) → ℝ), Continuous φ →
          Continuous (fun h : Lp ℝ p (volume.restrict (openBox 0 T)) ↦
            ∫ x in openBox 0 T, (h : (Fin n → ℝ) → ℝ) x * φ x) := by
        intro φ hφ
        obtain ⟨M, hM⟩ := isCompact_closedBox 0 T |>.exists_bound_of_continuousOn hφ.continuousOn
        have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBox_iff.mpr fun j ↦
          ⟨le_rfl, (hT j).le⟩))
        have hL_lin : ∀ h₁ h₂ : Lp ℝ p (volume.restrict (openBox 0 T)),
            ‖(∫ x in openBox 0 T, (h₁ : (Fin n → ℝ) → ℝ) x * φ x) -
              (∫ x in openBox 0 T, (h₂ : (Fin n → ℝ) → ℝ) x * φ x)‖ ≤
              (M * (volume (openBox 0 T)).toReal ^ (1 - p.toReal⁻¹)) * ‖h₁ - h₂‖ := by
          intro h₁ h₂
          have hmem_L1 : ∀ h : Lp ℝ p (volume.restrict (openBox 0 T)),
              Integrable (fun x ↦ (h : (Fin n → ℝ) → ℝ) x * φ x)
                (volume.restrict (openBox 0 T)) := fun h ↦ by
            have h1 : Integrable (fun x ↦ (h : (Fin n → ℝ) → ℝ) x)
                (volume.restrict (openBox 0 T)) :=
              ((Lp.memLp h).mono_exponent (Fact.out : (1 : ℝ≥0∞) ≤ p)).integrable le_rfl
            refine (h1.norm.mul_const M).mono'
              (h1.aestronglyMeasurable.mul hφ.aestronglyMeasurable) ?_
            filter_upwards [ae_restrict_mem (measurableSet_openBox 0 T)] with x hx
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hM x (mem_closedBox_iff.mpr fun j ↦
              ⟨(mem_openBox_iff.mp hx j).1.le, (mem_openBox_iff.mp hx j).2.le⟩)) (norm_nonneg _)
          rw [← integral_sub (hmem_L1 h₁) (hmem_L1 h₂)]
          have hsub_ae := Lp.coeFn_sub h₁ h₂
          have h1_int : Integrable (fun x ↦ ((h₁ - h₂ : Lp ℝ p _) : (Fin n → ℝ) → ℝ) x)
              (volume.restrict (openBox 0 T)) :=
            ((Lp.memLp (h₁ - h₂)).mono_exponent (Fact.out : (1 : ℝ≥0∞) ≤ p)).integrable le_rfl
          have hstep1 : ‖∫ x in openBox 0 T,
              ((h₁ : (Fin n → ℝ) → ℝ) x * φ x - (h₂ : (Fin n → ℝ) → ℝ) x * φ x)‖ ≤
              M * ∫ x in openBox 0 T, ‖((h₁ - h₂ : Lp ℝ p _) : (Fin n → ℝ) → ℝ) x‖ := by
            rw [← integral_const_mul]
            refine norm_integral_le_of_norm_le (h1_int.norm.const_mul M) ?_
            filter_upwards [hsub_ae, ae_restrict_mem (measurableSet_openBox 0 T)] with x hx_sub hx
            rw [← sub_mul, norm_mul, mul_comm M, ← Pi.sub_apply, ← hx_sub]
            exact mul_le_mul_of_nonneg_left (hM x (mem_closedBox_iff.mpr fun j ↦
              ⟨(mem_openBox_iff.mp hx j).1.le, (mem_openBox_iff.mp hx j).2.le⟩)) (norm_nonneg _)
          have hstep2 : ∫ x in openBox 0 T, ‖((h₁ - h₂ : Lp ℝ p _) : (Fin n → ℝ) → ℝ) x‖ ≤
              (volume (openBox 0 T)).toReal ^ (1 - p.toReal⁻¹) * ‖h₁ - h₂‖ := by
            have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
              (μ := volume.restrict (openBox 0 T))
              (f := fun x ↦ ((h₁ - h₂ : Lp ℝ p _) : (Fin n → ℝ) → ℝ) x)
              (Fact.out : (1 : ℝ≥0∞) ≤ p) (Lp.aestronglyMeasurable (h₁ - h₂))
            rw [Measure.restrict_apply_univ, eLpNorm_one_eq_lintegral_eNorm,
              ← ofReal_integral_norm_eq_lintegral_eNorm h1_int] at hle
            · have hne_top : eLpNorm (fun x ↦ ((h₁ - h₂ : Lp ℝ p _) : (Fin n → ℝ) → ℝ) x)
                  p (volume.restrict (openBox 0 T)) ≠ ⊤ := (Lp.memLp (h₁ - h₂)).eLpNorm_ne_top
              have hvol_ne_top : volume (openBox 0 T) ≠ ⊤ := by
                have := isFiniteMeasure_restrict_openBox 0 T
                rw [← Measure.restrict_apply_univ]; exact measure_ne_top _ _
              have htoReal := ENNReal.toReal_mono
                (ENNReal.mul_ne_top hne_top (ENNReal.rpow_ne_top_of_nonneg
                  (by have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
                      have hr1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
                      have : p.toReal⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
                      simp [ENNReal.toReal_one]; linarith) hvol_ne_top)) hle
              rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _),
                ENNReal.toReal_mul, ← Lp.norm_def, ← ENNReal.toReal_rpow,
                ENNReal.toReal_one, one_div_one, one_div, mul_comm] at htoReal
              exact htoReal
            · exact Lp.aestronglyMeasurable (h₁ - h₂)
          calc _ ≤ M * ∫ x in openBox 0 T, ‖((h₁ - h₂ : Lp ℝ p _) : (Fin n → ℝ) → ℝ) x‖ := hstep1
            _ ≤ M * ((volume (openBox 0 T)).toReal ^ (1 - p.toReal⁻¹) * ‖h₁ - h₂‖) :=
                mul_le_mul_of_nonneg_left hstep2 hM_nn
            _ = (M * (volume (openBox 0 T)).toReal ^ (1 - p.toReal⁻¹)) * ‖h₁ - h₂‖ := by ring
        rw [Metric.continuous_iff]
        intro h ε hε
        let C := M * (volume (openBox 0 T)).toReal ^ (1 - p.toReal⁻¹) + 1
        have hC_pos : 0 < C := add_pos_of_nonneg_of_pos (by positivity) one_pos
        refine ⟨ε / C, div_pos hε hC_pos, fun h' hh' ↦ ?_⟩
        rw [Real.dist_eq, ← Real.norm_eq_abs]
        calc ‖(∫ x in openBox 0 T, (h' : (Fin n → ℝ) → ℝ) x * φ x) -
                (∫ x in openBox 0 T, (h : (Fin n → ℝ) → ℝ) x * φ x)‖
            ≤ (M * (volume (openBox 0 T)).toReal ^ (1 - p.toReal⁻¹)) * ‖h' - h‖ := hL_lin h' h
          _ ≤ C * ‖h' - h‖ :=
              mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
          _ < C * (ε / C) := mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hh') hC_pos
          _ = ε := mul_div_cancel₀ ε hC_pos.ne'
      have hcont_t1 : Continuous test1 :=
        (continuous_const.sub (continuous_apply i)).mul
          (continuous_finsetProd _ fun j _ ↦ (continuous_apply j).pow _)
      have hcont_t2 : Continuous test2 :=
        (((continuous_apply i).pow _).neg.add
          ((continuous_const.sub (continuous_apply i)).mul
            (continuous_const.mul ((continuous_apply i).pow _)))).mul
          (continuous_finsetProd _ fun j _ ↦ (continuous_apply j).pow _)
      have hfun_eq : (fun h : Lp ℝ p (volume.restrict (openBox 0 T)) ↦
            ∫ x in openBox 0 T, (h : (Fin n → ℝ) → ℝ) x * test1 x) =
          (fun h : Lp ℝ p (volume.restrict (openBox 0 T)) ↦
            -(∫ x in openBox 0 T,
              ((coordRLLp hT hp i 1 zero_le_one h : Lp ℝ p _) : (Fin n → ℝ) → ℝ) x * test2 x)) := by
        refine (denseRange_contToLp hT hp).equalizer (hL1_cont test1 hcont_t1)
          ((hL1_cont test2 hcont_t2).comp (coordRLLp hT hp i 1 zero_le_one).continuous).neg ?_
        ext g
        simp only [Function.comp_apply, coordRLLp_contToLp]
        have h1 : (∫ x in openBox 0 T, (contToLp hT p g : (Fin n → ℝ) → ℝ) x * test1 x) =
            ∫ x in openBox 0 T, clampExtendBounded hT g x * test1 x :=
          integral_congr_ae (by
            filter_upwards [coeFn_contToLp hT p g] with x hx; rw [hx]; rfl)
        have h2 : (∫ x in openBox 0 T,
              (contToLp hT p (coordRLCont hT i 1 zero_le_one g) : (Fin n → ℝ) → ℝ) x * test2 x) =
            ∫ x in openBox 0 T, clampExtendBounded hT (coordRLCont hT i 1 zero_le_one g) x *
              test2 x :=
          integral_congr_ae (by
            filter_upwards [coeFn_contToLp hT p (coordRLCont hT i 1 zero_le_one g)] with x hx
            rw [hx]; rfl)
        rw [h1, h2, hibp_cont g]
      have hval := congrFun hfun_eq f
      rw [hval, hf]
      have h0 : (∫ x in openBox 0 T,
          ((0 : Lp ℝ p (volume.restrict (openBox 0 T))) : (Fin n → ℝ) → ℝ) x * test2 x) = 0 := by
        have h0_ae := Lp.coeFn_zero ℝ p (volume.restrict (openBox 0 T))
        refine integral_eq_zero_of_ae ?_
        filter_upwards [h0_ae] with x hx
        rw [hx, Pi.zero_apply, zero_mul]
      rw [h0, neg_zero]
    let w : (Fin n → ℝ) → ℝ := fun x ↦ (f : (Fin n → ℝ) → ℝ) x * (T i - x i)
    have hf_L1 : Integrable (fun x ↦ (f : (Fin n → ℝ) → ℝ) x) (volume.restrict (openBox 0 T)) :=
      ((Lp.memLp f).mono_exponent (Fact.out : (1 : ℝ≥0∞) ≤ p)).integrable le_rfl
    have hw_L1 : Integrable w (volume.restrict (openBox 0 T)) := by
      refine (hf_L1.norm.mul_const (T i)).mono'
        (hf_L1.aestronglyMeasurable.mul
          (continuous_const.sub (continuous_apply i)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (measurableSet_openBox 0 T)] with x hx
      have hxi := mem_openBox_iff.mp hx i
      dsimp only [w]
      rw [norm_mul, Real.norm_of_nonneg (sub_pos.mpr hxi.2).le]
      exact mul_le_mul_of_nonneg_left (by dsimp at hxi; linarith [hxi.1]) (norm_nonneg _)
    have hw_ortho_cont : ∀ g : C(closedBox 0 T, ℝ),
        ∫ x in openBox 0 T, w x * clampExtendBounded hT g x = 0 := by
      let S : Submodule ℝ C(closedBox 0 T, ℝ) :=
        { carrier := {g | ∫ x in openBox 0 T, w x * clampExtendBounded hT g x = 0}
          zero_mem' := by simp
          add_mem' := fun {g₁ g₂} h₁ h₂ ↦ by
            have hi : ∀ g : C(closedBox 0 T, ℝ),
                Integrable (fun x ↦ w x * clampExtendBounded hT g x)
                  (volume.restrict (openBox 0 T)) := fun g ↦
              (hw_L1.norm.mul_const ‖g‖).mono'
                (hw_L1.aestronglyMeasurable.mul (map_continuous _).aestronglyMeasurable)
                (Eventually.of_forall fun x ↦ by
                  rw [norm_mul]; exact mul_le_mul_of_nonneg_left
                    (g.norm_coe_le_norm _) (norm_nonneg _))
            change ∫ x in openBox 0 T,
              w x * (clampExtendBounded hT g₁ x + clampExtendBounded hT g₂ x) = 0
            simp_rw [mul_add]
            rw [integral_add (hi g₁) (hi g₂), h₁, h₂, add_zero]
          smul_mem' := fun c {g} hg ↦ by
            change ∫ x in openBox 0 T, w x * (c * clampExtendBounded hT g x) = 0
            simp_rw [← mul_assoc, mul_comm (w _) c, mul_assoc]
            rw [integral_const_mul, hg, mul_zero] }
      have hS_closed : IsClosed (S : Set C(closedBox 0 T, ℝ)) := by
        have hcont_L : Continuous (fun g : C(closedBox 0 T, ℝ) ↦
            ∫ x in openBox 0 T, w x * clampExtendBounded hT g x) := by
          rw [Metric.continuous_iff]
          intro g ε hε
          let Mw : ℝ := ∫ x in openBox 0 T, ‖w x‖
          have hMw_nn : 0 ≤ Mw := integral_nonneg fun _ ↦ norm_nonneg _
          refine ⟨ε / (Mw + 1), div_pos hε (by linarith), fun g' hg' ↦ ?_⟩
          have hi : ∀ h : C(closedBox 0 T, ℝ),
              Integrable (fun x ↦ w x * clampExtendBounded hT h x)
                (volume.restrict (openBox 0 T)) := fun h ↦
            (hw_L1.norm.mul_const ‖h‖).mono'
              (hw_L1.aestronglyMeasurable.mul (map_continuous _).aestronglyMeasurable)
              (Eventually.of_forall fun x ↦ by
                rw [norm_mul]; exact mul_le_mul_of_nonneg_left
                  (h.norm_coe_le_norm _) (norm_nonneg _))
          rw [Real.dist_eq, ← Real.norm_eq_abs, ← integral_sub (hi g') (hi g)]
          have hle : ‖∫ x in openBox 0 T,
              (w x * clampExtendBounded hT g' x - w x * clampExtendBounded hT g x)‖ ≤
              Mw * ‖g' - g‖ := by
            rw [show Mw * ‖g' - g‖ = ∫ x in openBox 0 T, ‖w x‖ * ‖g' - g‖ by
              rw [integral_mul_const]]
            refine norm_integral_le_of_norm_le (hw_L1.norm.mul_const ‖g' - g‖)
              (Eventually.of_forall fun x ↦ ?_)
            rw [← mul_sub, norm_mul]
            exact mul_le_mul_of_nonneg_left ((g' - g).norm_coe_le_norm _) (norm_nonneg _)
          calc _ ≤ Mw * ‖g' - g‖ := hle
            _ ≤ (Mw + 1) * ‖g' - g‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
            _ < (Mw + 1) * (ε / (Mw + 1)) :=
                mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hg') (by linarith)
            _ = ε := mul_div_cancel₀ ε (by linarith)
        exact isClosed_singleton.preimage hcont_L
      have hmon_mem : Set.range (multidimMonomialCont T) ⊆ (S : Set C(closedBox 0 T, ℝ)) := by
        rintro _ ⟨m, rfl⟩
        change ∫ x in openBox 0 T, w x * clampExtendBounded hT (multidimMonomialCont T m) x = 0
        have hcongr :
            (∫ x in openBox 0 T, w x * clampExtendBounded hT (multidimMonomialCont T m) x) =
            (∏ j : Fin n, ((m j).factorial : ℝ)⁻¹) *
              ∫ x in openBox 0 T, (f : (Fin n → ℝ) → ℝ) x *
                ((T i - x i) * ∏ j : Fin n, x j ^ m j) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun (measurableSet_openBox 0 T) fun x hx ↦ ?_
          have hx_cl : x ∈ closedBox 0 T := mem_closedBox_iff.mpr fun j ↦
            ⟨(mem_openBox_iff.mp hx j).1.le, (mem_openBox_iff.mp hx j).2.le⟩
          rw [clampExtendBounded_eq_on_closedBox hT (multidimMonomialCont T m) ⟨x, hx_cl⟩,
            multidimMonomialCont_apply, multidimRLKernel_nat_add_one]
          simp only [div_eq_mul_inv, Finset.prod_mul_distrib, w]
          ring
        rw [hcongr, h_ortho_ibp m, mul_zero]
      have htop : (⊤ : Submodule ℝ C(closedBox 0 T, ℝ)) ≤ S := by
        rw [← multidimMonomialCont_span_topologicalClosure T]
        exact Submodule.topologicalClosure_minimal
          (Submodule.span ℝ (Set.range (multidimMonomialCont T)))
          (Submodule.span_le.mpr hmon_mem) hS_closed
      exact fun g ↦ htop (Submodule.mem_top : g ∈ ⊤)
    let sgn : (Fin n → ℝ) → ℝ := fun x ↦ if 0 ≤ w x then 1 else -1
    have hsgn_meas : AEStronglyMeasurable sgn (volume.restrict (openBox 0 T)) := by
      have hm := (hw_L1.aestronglyMeasurable.stronglyMeasurable_mk).measurable
      refine AEStronglyMeasurable.congr
        (f := fun x ↦ if 0 ≤ hw_L1.aestronglyMeasurable.mk w x then (1 : ℝ) else -1) ?_ ?_
      · exact (Measurable.ite (measurableSet_le measurable_const hm)
          measurable_const measurable_const).aestronglyMeasurable
      · filter_upwards [hw_L1.aestronglyMeasurable.ae_eq_mk] with x hx
        dsimp [sgn]; rw [hx]
    have hsgn_L1 : Integrable sgn (volume.restrict (openBox 0 T)) :=
      (integrable_const (1 : ℝ)).mono' hsgn_meas (Eventually.of_forall fun x ↦ by
        dsimp [sgn]; split_ifs <;> norm_num)
    have hw_abs_zero : ∫ x in openBox 0 T, |w x| = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
        (setIntegral_nonneg (measurableSet_openBox 0 T) fun _ _ ↦ abs_nonneg _)
      rw [zero_add]
      let wM : ℕ → (Fin n → ℝ) → ℝ := fun M x ↦ max (-(M : ℝ)) (min (M : ℝ) (w x))
      have hwM_tendsto : Tendsto (fun M : ℕ ↦ ∫ x in openBox 0 T, |w x - wM M x|) atTop (𝓝 0) := by
        have ht : Tendsto (fun M : ℕ ↦ ∫ x in openBox 0 T, |w x - wM M x|) atTop
            (𝓝 (∫ _ in openBox 0 T, (0 : ℝ))) := by
          refine tendsto_integral_of_dominated_convergence (fun x ↦ |w x|)
            (fun M ↦ (hw_L1.aestronglyMeasurable.sub
              ((aestronglyMeasurable_const (b := -(M : ℝ))).sup
                ((aestronglyMeasurable_const (b := (M : ℝ))).inf
                  hw_L1.aestronglyMeasurable))).norm)
            hw_L1.norm
            (fun M ↦ Eventually.of_forall fun x ↦ ?_)
            (Eventually.of_forall fun x ↦ ?_)
          · rw [Real.norm_eq_abs, abs_abs]
            dsimp only [wM]
            rcases le_total (w x) 0 with hw0 | hw0
            · rw [min_eq_right (hw0.trans (Nat.cast_nonneg M)), abs_of_nonpos hw0]
              rcases le_total (-(M : ℝ)) (w x) with hM | hM
              · rw [max_eq_right hM, sub_self, abs_zero]; linarith
              · rw [max_eq_left hM, abs_of_nonpos (by linarith)]; linarith
            · rw [abs_of_nonneg hw0]
              rcases le_total (M : ℝ) (w x) with hM | hM
              · rw [min_eq_left hM, max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) M]),
                  abs_of_nonneg (by linarith)]; linarith [Nat.cast_nonneg (α := ℝ) M]
              · rw [min_eq_right hM, max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) M]),
                  sub_self, abs_zero]; exact hw0
          · obtain ⟨N, hN⟩ := exists_nat_gt |w x|
            refine tendsto_atTop_of_eventually_const (i₀ := N) fun M hM ↦ ?_
            have hM' : |w x| < (M : ℝ) := hN.trans_le (Nat.cast_le.mpr hM)
            rw [abs_lt] at hM'
            dsimp only [wM]
            rw [min_eq_right hM'.2.le, max_eq_right hM'.1.le, sub_self, abs_zero]
        simpa using ht
      obtain ⟨M, hM_err⟩ := Metric.tendsto_atTop.mp hwM_tendsto (ε / 4) (by linarith)
      have hM_bound : ∫ x in openBox 0 T, |w x - wM M x| < ε / 4 := by
        have h := hM_err M le_rfl
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg
          (measurableSet_openBox 0 T) fun _ _ ↦ abs_nonneg _)] at h
      obtain ⟨bCont, hb_err, _⟩ := hsgn_L1.exists_boundedContinuous_integral_sub_le
        (ε := ε / (2 * ((M : ℝ) + 1))) (div_pos hε (by positivity))
      let g : C(closedBox 0 T, ℝ) :=
        ⟨fun y ↦ max (-1 : ℝ) (min (1 : ℝ) (bCont y.1)),
          continuous_const.max
            (continuous_const.min (bCont.continuous.comp continuous_subtype_val))⟩
      have hg_bdd : ∀ x, |clampExtendBounded hT g x| ≤ 1 := fun x ↦ by
        rw [clampExtendBounded_apply]
        dsimp only [g]
        rw [abs_le]
        exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      have hdiff_le : ∀ x ∈ openBox 0 T,
          |sgn x - clampExtendBounded hT g x| ≤ |sgn x - bCont x| := by
        intro x hx
        have hx_cl : x ∈ closedBox 0 T := mem_closedBox_iff.mpr fun j ↦
          ⟨(mem_openBox_iff.mp hx j).1.le, (mem_openBox_iff.mp hx j).2.le⟩
        rw [clampExtendBounded_eq_on_closedBox hT g ⟨x, hx_cl⟩]
        change |sgn x - max (-1 : ℝ) (min (1 : ℝ) (bCont x))| ≤ |sgn x - bCont x|
        dsimp only [sgn]
        split_ifs
        · rcases le_total (bCont x) 1 with hb1 | hb1
          · rcases le_total (-1 : ℝ) (bCont x) with hbm1 | hbm1
            · rw [min_eq_right hb1, max_eq_right hbm1]
            · rw [min_eq_right hb1, max_eq_left hbm1, abs_of_nonneg (by norm_num),
                abs_of_nonneg (by linarith)]; linarith
          · rw [min_eq_left hb1, max_eq_right (by norm_num), sub_self, abs_zero]
            exact abs_nonneg _
        · rcases le_total (-1 : ℝ) (bCont x) with hbm1 | hbm1
          · rcases le_total (bCont x) 1 with hb1 | hb1
            · rw [min_eq_right hb1, max_eq_right hbm1]
            · rw [min_eq_left hb1, max_eq_right (by norm_num), abs_of_nonpos (by norm_num),
                abs_of_nonpos (by linarith)]; linarith
          · rw [min_eq_right (by linarith), max_eq_left hbm1, sub_self, abs_zero]
            exact abs_nonneg _
      have hw_g_int : Integrable (fun x ↦ w x * clampExtendBounded hT g x)
          (volume.restrict (openBox 0 T)) :=
        (hw_L1.norm.mul_const 1).mono'
          (hw_L1.aestronglyMeasurable.mul (map_continuous _).aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left
              (hg_bdd x) (abs_nonneg _))
      have hw_sgn_eq : ∀ x, |w x| = w x * sgn x := fun x ↦ by
        dsimp only [sgn]; split_ifs with h
        · rw [abs_of_nonneg h, mul_one]
        · push Not at h; rw [abs_of_neg h, mul_neg_one]
      have hwM_bound : ∀ x, |wM M x| ≤ (M : ℝ) := fun x ↦ by
        dsimp only [wM]; rw [abs_le]
        exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (min_le_left _ _)⟩
      have hpt : ∀ x ∈ openBox 0 T,
          w x * sgn x - w x * clampExtendBounded hT g x ≤
            2 * |w x - wM M x| + (M : ℝ) * |sgn x - bCont x| := fun x hx ↦ by
        have h1 : w x * sgn x - w x * clampExtendBounded hT g x =
            (w x - wM M x) * (sgn x - clampExtendBounded hT g x) +
              wM M x * (sgn x - clampExtendBounded hT g x) := by ring
        rw [h1]
        have hsgn_abs : |sgn x| ≤ 1 := by dsimp [sgn]; split_ifs <;> norm_num
        have hdiff_2 : |sgn x - clampExtendBounded hT g x| ≤ 2 :=
          (abs_sub _ _).trans (by linarith [hsgn_abs, hg_bdd x])
        calc (w x - wM M x) * (sgn x - clampExtendBounded hT g x) +
              wM M x * (sgn x - clampExtendBounded hT g x)
            ≤ |(w x - wM M x) * (sgn x - clampExtendBounded hT g x)| +
                |wM M x * (sgn x - clampExtendBounded hT g x)| :=
              add_le_add (le_abs_self _) (le_abs_self _)
          _ = |w x - wM M x| * |sgn x - clampExtendBounded hT g x| +
                |wM M x| * |sgn x - clampExtendBounded hT g x| := by rw [abs_mul, abs_mul]
          _ ≤ |w x - wM M x| * 2 + (M : ℝ) * |sgn x - bCont x| :=
              add_le_add
                (mul_le_mul_of_nonneg_left hdiff_2 (abs_nonneg _))
                (mul_le_mul (hwM_bound x) (hdiff_le x hx) (abs_nonneg _) (Nat.cast_nonneg M))
          _ = 2 * |w x - wM M x| + (M : ℝ) * |sgn x - bCont x| := by ring
      have hdiff_int1 : Integrable (fun x ↦ |w x - wM M x|) (volume.restrict (openBox 0 T)) :=
        (hw_L1.sub ((hw_L1.norm.add (integrable_const (M : ℝ))).mono'
          ((aestronglyMeasurable_const (b := -(M : ℝ))).sup
            ((aestronglyMeasurable_const (b := (M : ℝ))).inf hw_L1.aestronglyMeasurable))
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs]; exact (hwM_bound x).trans
              (le_add_of_nonneg_left (norm_nonneg _))))).norm
      have hdiff_int2 : Integrable (fun x ↦ |sgn x - bCont x|) (volume.restrict (openBox 0 T)) :=
        (hsgn_L1.sub ((integrable_const ‖bCont‖).mono' bCont.continuous.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ bCont.norm_coe_le_norm x))).norm
      have hw_norm_int : Integrable (fun x ↦ w x * sgn x) (volume.restrict (openBox 0 T)) :=
        hw_L1.norm.congr (Eventually.of_forall fun x ↦ by
          change |w x| = w x * sgn x; exact hw_sgn_eq x)
      calc ∫ x in openBox 0 T, |w x|
          = (∫ x in openBox 0 T, w x * sgn x) -
              (∫ x in openBox 0 T, w x * clampExtendBounded hT g x) := by
            rw [hw_ortho_cont g, sub_zero]
            refine setIntegral_congr_fun (measurableSet_openBox 0 T) fun x _ ↦ hw_sgn_eq x
        _ = ∫ x in openBox 0 T, (w x * sgn x - w x * clampExtendBounded hT g x) :=
            (integral_sub hw_norm_int hw_g_int).symm
        _ ≤ ∫ x in openBox 0 T, (2 * |w x - wM M x| + (M : ℝ) * |sgn x - bCont x|) :=
            setIntegral_mono_on (hw_norm_int.sub hw_g_int)
              ((hdiff_int1.const_mul 2).add (hdiff_int2.const_mul (M : ℝ)))
              (measurableSet_openBox 0 T) hpt
        _ = 2 * (∫ x in openBox 0 T, |w x - wM M x|) +
              (M : ℝ) * (∫ x in openBox 0 T, |sgn x - bCont x|) := by
            rw [integral_add (hdiff_int1.const_mul 2) (hdiff_int2.const_mul (M : ℝ)),
              integral_const_mul, integral_const_mul]
        _ ≤ 2 * (ε / 4) + ((M : ℝ) + 1) * (ε / (2 * ((M : ℝ) + 1))) := by
            refine add_le_add (by linarith) ?_
            have hb' : ∫ x in openBox 0 T, |sgn x - bCont x| ≤ ε / (2 * ((M : ℝ) + 1)) := by
              simpa [Real.norm_eq_abs] using hb_err
            calc (M : ℝ) * (∫ x in openBox 0 T, |sgn x - bCont x|)
                ≤ ((M : ℝ) + 1) * (∫ x in openBox 0 T, |sgn x - bCont x|) :=
                  mul_le_mul_of_nonneg_right (by linarith)
                    (setIntegral_nonneg (measurableSet_openBox 0 T) fun _ _ ↦ abs_nonneg _)
              _ ≤ ((M : ℝ) + 1) * (ε / (2 * ((M : ℝ) + 1))) :=
                  mul_le_mul_of_nonneg_left hb' (by positivity)
        _ = ε := by
            have hM1 : (M : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hM1]; ring
    have hw_ae_zero : ∀ᵐ x ∂(volume.restrict (openBox 0 T)), |w x| = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hw_L1.norm).mp hw_abs_zero
    apply Lp.ext
    filter_upwards [hw_ae_zero, ae_restrict_mem (measurableSet_openBox 0 T),
      Lp.coeFn_zero ℝ p (volume.restrict (openBox 0 T))] with x hx_w hx_box hx_zero
    rw [hx_zero, Pi.zero_apply]
    have hmul0 : (f : (Fin n → ℝ) → ℝ) x * (T i - x i) = 0 := abs_eq_zero.mp hx_w
    have hT_pos : T i - x i ≠ 0 := (sub_pos.mpr (mem_openBox_iff.mp hx_box i).2).ne'
    exact (mul_eq_zero.mp hmul0).resolve_right hT_pos
  intro m
  generalize hsum : ∑ i : Fin n, m i = S
  induction S generalizing m with
  | zero =>
    have hm0 : m = 0 := by
      ext i
      exact Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_univ i)
    subst hm0
    have heq : multidimRLLp hT hp (fun i ↦ ((0 : Fin n → ℕ) i : ℝ)) (fun _ ↦ Nat.cast_nonneg _) =
        ContinuousLinearMap.id ℝ _ := by
      refine (multidimRLLp_congr_order hT hp (β := 0) _ (fun _ ↦ le_rfl) (by ext i; simp)).trans
        (multidimRLLp_zero hT hp)
    rw [heq]; exact Function.injective_id
  | succ S ih =>
    have hex : ∃ i : Fin n, 0 < m i := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i : Fin n, m i = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hall i)
      omega
    obtain ⟨i, hi⟩ := hex
    let m' : Fin n → ℕ := Function.update m i (m i - 1)
    have hsum' : ∑ j : Fin n, m' j = S := by
      rw [← Finset.add_sum_erase Finset.univ m' (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ m (Finset.mem_univ i)] at *
      have heq_rest : ∑ j ∈ Finset.univ.erase i, m' j = ∑ j ∈ Finset.univ.erase i, m j :=
        Finset.sum_congr rfl fun j hj ↦ by simp [m', (Finset.mem_erase.mp hj).1]
      have hmi' : m' i = m i - 1 := by simp [m']
      omega
    have hcomp_step : (coordRLLp hT hp i 1 zero_le_one).comp
        (multidimRLLp hT hp (fun j ↦ (m' j : ℝ)) (fun j ↦ Nat.cast_nonneg (m' j))) =
        multidimRLLp hT hp (fun j ↦ (m j : ℝ)) (fun j ↦ Nat.cast_nonneg (m j)) := by
      refine clm_eq_of_eq_on_contToLp hT hp fun g ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, multidimRLLp_contToLp, coordRLLp_contToLp]
      congr 1
      have h1 : coordRLCont hT i 1 zero_le_one =
          multidimRLCont hT ((1 : ℝ) • stdBasisVec i) (fun j ↦ by
            simp only [Pi.smul_apply, stdBasisVec_apply, smul_eq_mul]; split_ifs <;> linarith) :=
        (multidimRLCont_stdBasisVec hT i zero_le_one).symm
      rw [h1, ← ContinuousLinearMap.comp_apply, multidimRLCont_comp]
      congr 1
      have hvec : (1 : ℝ) • stdBasisVec i + (fun j ↦ (m' j : ℝ)) = fun j ↦ (m j : ℝ) := by
        ext j
        by_cases hji : j = i
        · subst hji
          simp only [Pi.add_apply, Pi.smul_apply, stdBasisVec_apply, ↓reduceIte, smul_eq_mul,
            mul_one, m', Function.update_self]
          rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hi.ne'), Nat.cast_one]
          ring
        · simp [stdBasisVec_apply, hji, m']
      have hcongr : ∀ {α β : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j) (hβ : ∀ j, 0 ≤ β j),
          α = β → multidimRLCont hT α hα = multidimRLCont hT β hβ := by
        intro α β hα hβ hab; subst hab; rfl
      exact hcongr _ _ hvec
    rw [← hcomp_step]
    exact (hcoord1_inj i).comp (ih m' hsum')

/-- **Dense range of `multidimRLLp` on $\mathrm{L}^p((0, T))$** ($1 \le p < \infty$,
$\alpha \in [0, \infty)^n$): the image of $I^\alpha$ is dense in
$\mathrm{L}^p(\text{openBox } 0\ T)$. -/
theorem multidimRLLp_denseRange {n : ℕ} {T : Fin n → ℝ} (hT : ∀ j, 0 < T j)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {α : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j) :
    DenseRange (multidimRLLp hT hp α hα) := by
  let k : Fin n → ℕ := fun i ↦ Nat.ceil (α i)
  have hk_ge : ∀ i, α i ≤ (k i : ℝ) := fun i ↦ Nat.le_ceil (α i)
  have hdiff_nn : ∀ i, 0 ≤ (k i : ℝ) - α i := fun i ↦ sub_nonneg.mpr (hk_ge i)
  have hcomp_k : (multidimRLLp hT hp α hα).comp
      (multidimRLLp hT hp (fun i ↦ (k i : ℝ) - α i) hdiff_nn) =
      multidimRLLp hT hp (fun i ↦ (k i : ℝ)) (fun i ↦ Nat.cast_nonneg (k i)) := by
    rw [multidimRLLp_comp]
    exact multidimRLLp_congr_order hT hp _ _ (by ext i; simp)
  suffices h_int_dense : ∀ m : Fin n → ℕ,
      DenseRange (multidimRLLp hT hp (fun i ↦ (m i : ℝ)) (fun i ↦ Nat.cast_nonneg (m i))) by
    refine (h_int_dense k).mono ?_
    rintro _ ⟨g, rfl⟩
    rw [← hcomp_k, ContinuousLinearMap.comp_apply]
    exact ⟨_, rfl⟩
  have hcoord1_dense : ∀ i : Fin n, DenseRange (coordRLLp hT hp i 1 zero_le_one) := by
    intro i
    let clRng : Submodule ℝ (Lp ℝ p (volume.restrict (openBox 0 T))) :=
      (LinearMap.range (coordRLLp hT hp i 1 zero_le_one).toLinearMap).topologicalClosure
    suffices htop : clRng = ⊤ by
      intro x
      have hx : x ∈ (clRng : Set _) := by rw [htop]; trivial
      change x ∈ closure
        (LinearMap.range (coordRLLp hT hp i 1 zero_le_one).toLinearMap : Set _) at hx
      rwa [LinearMap.coe_range] at hx
    have hmon_in : ∀ m : Fin n → ℕ, contToLp hT p (multidimMonomialCont T m) ∈ clRng := by
      intro m
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
      let εSeq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
      have hε_pos : ∀ k : ℕ, 0 < εSeq k := fun k ↦ inv_pos.mpr (by positivity)
      let ψ : ℕ → ℝ → ℝ := fun k t ↦ (t / (t + εSeq k)) * (t ^ m i / ((m i).factorial : ℝ))
      let ψ' : ℕ → ℝ → ℝ := fun k t ↦
        (εSeq k / (t + εSeq k) ^ 2) * (t ^ m i / ((m i).factorial : ℝ)) +
        (t / (t + εSeq k)) * (((m i : ℝ) * t ^ (m i - 1)) / ((m i).factorial : ℝ))
      have hψ_deriv : ∀ (k : ℕ) (t : ℝ), 0 ≤ t → HasDerivAt (ψ k) (ψ' k t) t := by
        intro k t ht
        have hden : t + εSeq k ≠ 0 := (add_pos_of_nonneg_of_pos ht (hε_pos k)).ne'
        have h1 : HasDerivAt (fun s : ℝ ↦ s / (s + εSeq k)) (εSeq k / (t + εSeq k) ^ 2) t := by
          have hd := (hasDerivAt_id t).div ((hasDerivAt_id t).add_const (εSeq k)) hden
          have hval : (1 * (t + εSeq k) - t * 1) / (t + εSeq k) ^ 2 =
              εSeq k / (t + εSeq k) ^ 2 := by
            ring
          change HasDerivAt (fun s : ℝ ↦ s / (s + εSeq k)) _ t at hd
          simpa [hval] using hd
        have h2 : HasDerivAt (fun s : ℝ ↦ s ^ m i / ((m i).factorial : ℝ))
            (((m i : ℝ) * t ^ (m i - 1)) / ((m i).factorial : ℝ)) t :=
          (hasDerivAt_pow (m i) t).div_const _
        exact h1.mul h2
      have hψ_zero : ∀ k : ℕ, ψ k 0 = 0 := fun k ↦ by simp [ψ]
      let hCont : ℕ → C(closedBox 0 T, ℝ) := fun k ↦
        ⟨fun y ↦ ψ k (y.1 i) * ∏ j ∈ Finset.univ.erase i,
            y.1 j ^ m j / ((m j).factorial : ℝ),
          (((continuous_apply i |>.comp continuous_subtype_val).div
            ((continuous_apply i |>.comp continuous_subtype_val).add continuous_const)
            fun y ↦ (add_pos_of_nonneg_of_pos
              (mem_closedBox_iff.mp y.2 i).1 (hε_pos k)).ne').mul
            (((continuous_apply i |>.comp continuous_subtype_val).pow _).div_const _)).mul
            (continuous_finsetProd _ fun j _ ↦
              (((continuous_apply j).comp continuous_subtype_val).pow _).div_const _)⟩
      let dhCont : ℕ → C(closedBox 0 T, ℝ) := fun k ↦
        ⟨fun y ↦ ψ' k (y.1 i) * ∏ j ∈ Finset.univ.erase i,
            y.1 j ^ m j / ((m j).factorial : ℝ),
          ((((continuous_const.div
              (((continuous_apply i |>.comp continuous_subtype_val).add continuous_const).pow 2)
              fun y ↦ pow_ne_zero 2 (add_pos_of_nonneg_of_pos
                (mem_closedBox_iff.mp y.2 i).1 (hε_pos k)).ne').mul
              (((continuous_apply i |>.comp continuous_subtype_val).pow _).div_const _)).add
            (((continuous_apply i |>.comp continuous_subtype_val).div
              ((continuous_apply i |>.comp continuous_subtype_val).add continuous_const)
              fun y ↦ (add_pos_of_nonneg_of_pos
                (mem_closedBox_iff.mp y.2 i).1 (hε_pos k)).ne').mul
              ((continuous_const.mul
                ((continuous_apply i |>.comp continuous_subtype_val).pow _)).div_const _))).mul
            (continuous_finsetProd _ fun j _ ↦
              (((continuous_apply j).comp continuous_subtype_val).pow _).div_const _))⟩
      have hRL_dh : ∀ k : ℕ, coordRLCont hT i 1 zero_le_one (dhCont k) = hCont k := by
        intro k
        ext y
        rw [coordRLCont_apply_of_pos hT i zero_lt_one]
        have hy := mem_closedBox_iff.mp y.2 i
        have hprod_eq : ∀ u : ℝ,
            (∏ j ∈ Finset.univ.erase i,
              Function.update y.1 i u j ^ m j /
                ((m j).factorial : ℝ)) =
              ∏ j ∈ Finset.univ.erase i, y.1 j ^ m j / ((m j).factorial : ℝ) := fun u ↦
          Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
        have hint_eq : (∫ u in Ioo (0 : ℝ) (y.1 i),
            ((y.1 i - u) ^ ((1 : ℝ) - 1) / Real.Gamma 1) *
              dhCont k ⟨Function.update y.1 i (clampCoord (a := 0) (b := T i) u),
                clampBox_mem_closedBox (fun j ↦ (hT j).le) y i u⟩) =
            (∫ u in (0 : ℝ)..y.1 i, ψ' k u) *
              ∏ j ∈ Finset.univ.erase i, y.1 j ^ m j / ((m j).factorial : ℝ) := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy.1,
            ← intervalIntegral.integral_mul_const]
          rw [intervalIntegral.integral_of_le hy.1, intervalIntegral.integral_of_le hy.1,
            integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
          refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
          have hu_cl : u ∈ Icc (0 : ℝ) (T i) := ⟨hu.1.le, (hu.2.trans_le hy.2).le⟩
          simp only [sub_self, Real.rpow_zero, Real.Gamma_one, div_one, one_mul, dhCont,
            ContinuousMap.coe_mk, Function.update_self, clampCoord_eq_self hu_cl]
          rw [hprod_eq u]
        rw [hint_eq]
        have hψ'_cont : ContinuousOn (ψ' k) (Icc 0 (y.1 i)) := by
          refine ((continuousOn_const.div
            ((continuousOn_id.add continuousOn_const).pow 2)
            fun t (ht : t ∈ Icc 0 (y.1 i)) ↦
              pow_ne_zero 2 (add_pos_of_nonneg_of_pos ht.1 (hε_pos k)).ne').mul
            ((continuousOn_id.pow _).div_const _)).add ?_
          exact ((continuousOn_id.div (continuousOn_id.add continuousOn_const)
            fun t (ht : t ∈ Icc 0 (y.1 i)) ↦ (add_pos_of_nonneg_of_pos ht.1 (hε_pos k)).ne').mul
            ((continuousOn_const.mul (continuousOn_id.pow _)).div_const _))
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := y.1 i)
          (f := ψ k) (f' := ψ' k)
          (fun t ht ↦ hψ_deriv k t (by rw [Set.uIcc_of_le hy.1] at ht; exact ht.1))
          (hψ'_cont.intervalIntegrable_of_Icc hy.1)
        rw [hftc, hψ_zero k, sub_zero]
        rfl
      have htend_Lp : Tendsto (fun k : ℕ ↦ contToLp hT p (hCont k)) atTop
          (𝓝 (contToLp hT p (multidimMonomialCont T m))) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
        have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
        let r : ℝ := p.toReal
        have hr : 1 ≤ r := by simpa [r] using ENNReal.toReal_mono hp hp1
        have hr_pos : 0 < r := zero_lt_one.trans_le hr
        have hpow_eq : ∀ k : ℕ,
            ‖contToLp hT p (hCont k) - contToLp hT p (multidimMonomialCont T m)‖ ^ r =
              ∫ x in openBox 0 T,
                |(εSeq k / (x i + εSeq k)) * multidimRLKernel (fun j ↦ (m j : ℝ) + 1) x| ^ r := by
          intro k
          rw [← map_sub, Lp.norm_def]
          let d := hCont k - multidimMonomialCont T m
          let μ0 := volume.restrict (openBox 0 T)
          have hsm : AEStronglyMeasurable
              (fun x ↦ d (clampToClosedBox (fun j ↦ (hT j).le) x)) μ0 :=
            (d.continuous.comp (continuous_clampToClosedBox _)).aestronglyMeasurable
          rw [eLpNorm_congr_ae (coeFn_contToLp hT p d)]
          change (eLpNorm (fun x ↦ d (clampToClosedBox (fun j ↦ (hT j).le) x)) p μ0).toReal ^ r = _
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hsm]
          have hint_d : IntegrableOn
              (fun x ↦ |d (clampToClosedBox (fun j ↦ (hT j).le) x)| ^ r)
              (openBox 0 T) volume := by
            have hc : Continuous (fun x ↦ |d (clampToClosedBox (fun j ↦ (hT j).le) x)| ^ r) :=
              (continuous_abs.comp (d.continuous.comp (continuous_clampToClosedBox _))).rpow_const
                fun _ ↦ Or.inr hr_pos.le
            exact hc.continuousOn.integrableOn_compact (isCompact_closedBox 0 T) |>.mono_set
              fun x hx ↦ mem_closedBox_iff.mpr fun j ↦
                ⟨(mem_openBox_iff.mp hx j).1.le, (mem_openBox_iff.mp hx j).2.le⟩
          have hlin_eq : (∫⁻ x, ‖d (clampToClosedBox (fun j ↦ (hT j).le) x)‖ₑ ^ r ∂μ0) =
              ENNReal.ofReal (∫ x in openBox 0 T,
                |d (clampToClosedBox (fun j ↦ (hT j).le) x)| ^ r) := by
            dsimp only [μ0]
            rw [ofReal_integral_eq_lintegral_ofReal hint_d
              (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
            refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            dsimp only
            rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr_pos.le]
          rw [show p.toReal = r from rfl, hlin_eq, ← ENNReal.toReal_rpow,
            ENNReal.toReal_ofReal (setIntegral_nonneg (measurableSet_openBox 0 T)
              fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
            ← Real.rpow_mul (setIntegral_nonneg (measurableSet_openBox 0 T)
              fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
            one_div_mul_cancel hr_pos.ne', Real.rpow_one]
          refine setIntegral_congr_fun (measurableSet_openBox 0 T) fun x hx ↦ ?_
          have hx_cl : x ∈ closedBox 0 T := mem_closedBox_iff.mpr fun j ↦
            ⟨(mem_openBox_iff.mp hx j).1.le, (mem_openBox_iff.mp hx j).2.le⟩
          have hcl_eq : clampToClosedBox (fun j ↦ (hT j).le) x = ⟨x, hx_cl⟩ :=
            Subtype.ext (clampToClosedBox_eq_self (fun j ↦ (hT j).le) hx_cl)
          rw [hcl_eq]
          dsimp only [d, ContinuousMap.sub_apply, hCont, ContinuousMap.coe_mk, ψ]
          rw [multidimMonomialCont_apply, multidimRLKernel_nat_add_one,
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          have hxi_pos : 0 < x i := (mem_openBox_iff.mp hx i).1
          have hden : x i + εSeq k ≠ 0 := (add_pos hxi_pos (hε_pos k)).ne'
          have hsub_eq : (x i / (x i + εSeq k)) * (x i ^ m i / ((m i).factorial : ℝ)) *
                (∏ j ∈ Finset.univ.erase i, x j ^ m j / ((m j).factorial : ℝ)) -
              (x i ^ m i / ((m i).factorial : ℝ)) *
                (∏ j ∈ Finset.univ.erase i, x j ^ m j / ((m j).factorial : ℝ)) =
              -(εSeq k / (x i + εSeq k) *
                ((x i ^ m i / ((m i).factorial : ℝ)) *
                  ∏ j ∈ Finset.univ.erase i, x j ^ m j / ((m j).factorial : ℝ))) := by
            field_simp [hden]; ring
          rw [hsub_eq, abs_neg]
        have hint_tend : Tendsto (fun k : ℕ ↦ ∫ x in openBox 0 T,
            |(εSeq k / (x i + εSeq k)) * multidimRLKernel (fun j ↦ (m j : ℝ) + 1) x| ^ r)
            atTop (𝓝 0) := by
          have ht : Tendsto (fun k : ℕ ↦ ∫ x in openBox 0 T,
              |(εSeq k / (x i + εSeq k)) * multidimRLKernel (fun j ↦ (m j : ℝ) + 1) x| ^ r)
              atTop (𝓝 (∫ _ in openBox 0 T, (0 : ℝ))) := by
            let Mker : ℝ := ‖multidimMonomialCont T m‖ ^ r
            refine tendsto_integral_of_dominated_convergence (fun _ ↦ Mker)
              (fun k ↦ ?_) (integrable_const Mker) (fun k ↦ ?_) ?_
            · have hc : ContinuousOn (fun x : Fin n → ℝ ↦
                  |(εSeq k / (x i + εSeq k)) * multidimRLKernel (fun j ↦ (m j : ℝ) + 1) x| ^ r)
                  (openBox 0 T) := by
                have h1 : ContinuousOn (fun x : Fin n → ℝ ↦ εSeq k / (x i + εSeq k))
                    (openBox 0 T) :=
                  continuousOn_const.div ((continuous_apply i).continuousOn.add continuousOn_const)
                    fun x hx ↦ (add_pos (mem_openBox_iff.mp hx i).1 (hε_pos k)).ne'
                have h2 : ContinuousOn (fun x : Fin n → ℝ ↦
                    multidimRLKernel (fun j ↦ (m j : ℝ) + 1) x) (openBox 0 T) := by
                  simp_rw [multidimRLKernel_nat_add_one]
                  exact (continuous_finsetProd _ fun j _ ↦
                    ((continuous_apply j).pow _).div_const _).continuousOn
                exact (continuous_abs.comp_continuousOn (h1.mul h2)).rpow_const
                  fun _ _ ↦ Or.inr hr_pos.le
              exact hc.aestronglyMeasurable (measurableSet_openBox 0 T)
            · filter_upwards [ae_restrict_mem (measurableSet_openBox 0 T)] with x hx
              have hx_cl : x ∈ closedBox 0 T := mem_closedBox_iff.mpr fun j ↦
                ⟨(mem_openBox_iff.mp hx j).1.le, (mem_openBox_iff.mp hx j).2.le⟩
              rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
              have hxi : 0 < x i := (mem_openBox_iff.mp hx i).1
              have hfrac : |εSeq k / (x i + εSeq k)| ≤ 1 := by
                rw [abs_of_pos (div_pos (hε_pos k) (add_pos hxi (hε_pos k))),
                  div_le_one (add_pos hxi (hε_pos k))]
                linarith
              have hker_le : |multidimRLKernel (fun j ↦ (m j : ℝ) + 1) x| ≤
                  ‖multidimMonomialCont T m‖ := by
                have hle := (multidimMonomialCont T m).norm_coe_le_norm ⟨x, hx_cl⟩
                rwa [Real.norm_eq_abs, multidimMonomialCont_apply] at hle
              refine Real.rpow_le_rpow (abs_nonneg _) ?_ hr_pos.le
              rw [abs_mul]
              exact (mul_le_mul hfrac hker_le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
            · filter_upwards [ae_restrict_mem (measurableSet_openBox 0 T)] with x hx
              have hxi : 0 < x i := (mem_openBox_iff.mp hx i).1
              have hε_lim : Tendsto εSeq atTop (𝓝 0) :=
                tendsto_inv_atTop_zero.comp
                  (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
              have hfrac_lim : Tendsto (fun k ↦ εSeq k / (x i + εSeq k)) atTop (𝓝 0) := by
                have h := hε_lim.div (tendsto_const_nhds.add hε_lim) (by linarith)
                change Tendsto (fun k ↦ εSeq k / (x i + εSeq k)) atTop (𝓝 (0 / (x i + 0))) at h
                rwa [zero_div] at h
              have hprod_lim := ((hfrac_lim.mul_const
                (multidimRLKernel (fun j ↦ (m j : ℝ) + 1) x)).abs).rpow_const
                (Or.inr hr_pos.le)
              simpa [Real.zero_rpow hr_pos.ne'] using hprod_lim
          simpa using ht
        have hnorm_lim := hint_tend.rpow_const (p := r⁻¹) (Or.inr (inv_nonneg.mpr hr_pos.le))
        rw [Real.zero_rpow (inv_ne_zero hr_pos.ne')] at hnorm_lim
        refine hnorm_lim.congr fun k ↦ ?_
        rw [← hpow_eq k, ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hr_pos.ne', Real.rpow_one]
      exact mem_closure_of_tendsto htend_Lp (Eventually.of_forall fun k ↦ by
        refine ⟨contToLp hT p (dhCont k), ?_⟩
        change coordRLLp hT hp i 1 zero_le_one (contToLp hT p (dhCont k)) = contToLp hT p (hCont k)
        rw [coordRLLp_contToLp, hRL_dh k])
    rw [eq_top_iff, ← multidimMonomialLp_span_topologicalClosure hT hp]
    exact Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr hmon_in))
      (Submodule.isClosed_topologicalClosure _)
  intro m
  generalize hsum : ∑ i : Fin n, m i = S
  induction S generalizing m with
  | zero =>
    have hm0 : m = 0 := by
      ext i; exact Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_univ i)
    subst hm0
    have heq : multidimRLLp hT hp (fun i ↦ ((0 : Fin n → ℕ) i : ℝ)) (fun _ ↦ Nat.cast_nonneg _) =
        ContinuousLinearMap.id ℝ _ := by
      refine (multidimRLLp_congr_order hT hp (β := 0) _ (fun _ ↦ le_rfl) (by ext i; simp)).trans
        (multidimRLLp_zero hT hp)
    rw [heq]; exact Function.Surjective.denseRange Function.surjective_id
  | succ S ih =>
    have hex : ∃ i : Fin n, 0 < m i := by
      by_contra hall; push Not at hall
      have h0 : ∑ i : Fin n, m i = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hall i)
      omega
    obtain ⟨i, hi⟩ := hex
    let m' : Fin n → ℕ := Function.update m i (m i - 1)
    have hsum' : ∑ j : Fin n, m' j = S := by
      rw [← Finset.add_sum_erase Finset.univ m' (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ m (Finset.mem_univ i)] at *
      have heq_rest : ∑ j ∈ Finset.univ.erase i, m' j = ∑ j ∈ Finset.univ.erase i, m j :=
        Finset.sum_congr rfl fun j hj ↦ by simp [m', (Finset.mem_erase.mp hj).1]
      have hmi' : m' i = m i - 1 := by simp [m']
      omega
    have hcomp_step : (coordRLLp hT hp i 1 zero_le_one).comp
        (multidimRLLp hT hp (fun j ↦ (m' j : ℝ)) (fun j ↦ Nat.cast_nonneg (m' j))) =
        multidimRLLp hT hp (fun j ↦ (m j : ℝ)) (fun j ↦ Nat.cast_nonneg (m j)) := by
      refine clm_eq_of_eq_on_contToLp hT hp fun g ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, multidimRLLp_contToLp, coordRLLp_contToLp]
      congr 1
      have h1 : coordRLCont hT i 1 zero_le_one =
          multidimRLCont hT ((1 : ℝ) • stdBasisVec i) (fun j ↦ by
            simp only [Pi.smul_apply, stdBasisVec_apply, smul_eq_mul]; split_ifs <;> linarith) :=
        (multidimRLCont_stdBasisVec hT i zero_le_one).symm
      rw [h1, ← ContinuousLinearMap.comp_apply, multidimRLCont_comp]
      congr 1
      have hvec : (1 : ℝ) • stdBasisVec i + (fun j ↦ (m' j : ℝ)) = fun j ↦ (m j : ℝ) := by
        ext j
        by_cases hji : j = i
        · subst hji
          simp only [Pi.add_apply, Pi.smul_apply, stdBasisVec_apply, ↓reduceIte, smul_eq_mul,
            mul_one, m', Function.update_self]
          rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hi.ne'), Nat.cast_one]; ring
        · simp [stdBasisVec_apply, hji, m']
      have hcongr : ∀ {α β : Fin n → ℝ} (hα : ∀ j, 0 ≤ α j) (hβ : ∀ j, 0 ≤ β j),
          α = β → multidimRLCont hT α hα = multidimRLCont hT β hβ := by
        intro α β hα hβ hab; subst hab; rfl
      exact hcongr _ _ hvec
    rw [← hcomp_step]
    exact (hcoord1_dense i).comp (ih m' hsum') (coordRLLp hT hp i 1 zero_le_one).continuous

end Papers.arxiv_2604_00714
