module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingen Pan, "Strict Optimality of Frequency
   and Distribution Estimation Under Local Differential Privacy", arXiv:2603.11523 (v2),
   https://arxiv.org/abs/2603.11523v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_11523.CommunicationCost
public import Papers.arxiv_2603_11523.StrictLowerBound

import Papers.arxiv_2603_11523.AsymptoticRisk
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# OSC Asymptotic $L_1$ Risk and Strict Optimality Achievability (`arXiv:2603.11523v2`)

Formalizes OSC asymptotic worst-case $L_1$ convergence and strict achievability across
Sections 1 and 3.3 of Mingen Pan, *"Strict Optimality of Frequency and Distribution Estimation
Under Local Differential Privacy"* (`arXiv:2603.11523v2`):

- `OSCMechanism.tendsto_sqrt_mul_worstFreqL1Loss` and
  `OSCMechanism.tendsto_sqrt_mul_worstDistL1Loss`: direct asymptotic $L_1$ convergence for any
  `OSCMechanism`.
- `OSCMechanism.strictlyOptimal_of_k_eq_kStar` and `strict_optimality_kStar_achievable`:
  sufficient condition (`Corollary 3.1`, `usenix.tex:622-624`) and sparse OSC achievability
  (`thm:optimized_l1_l2`, `1 ≤ m ≤ d(d-1)/2 + 1`).
- `deviation_near_optimal_achievable` (`cor:l1_l2_deviation`, repaired $\alpha_-$ bound).
- `strict_optimality_kOne_achievable` (`cor:l1_l2_k=1` via Subset Selection $k = 1$).
- `proposition1_strict_l2_optimality` (piecewise summary of Proposition 1).

## Source correspondence
- `usenix.tex` lines 87–100, 612–649, and 1195–1231
  (`arXiv:2603.11523v2`).

## Source notes
- `Proposition 1` (`usenix.tex:96, 99`) omits a factor of $d$ inside the radical of the
  $L_1$-to-$L_2$ approximation, and strict `=` equality when $d \ge e^\varepsilon + 1$ holds when
  $k^* = d / (e^\varepsilon + 1) \in \mathbb{N}$ (disproved for non-integral $k^*$ via
  `erratum_prop1_nonintegral_kStar_counterexample`).
- `thm:optimized_l1_l2` (`usenix.tex:615`) and `cor:l1_l2_k=1` (`usenix.tex:643`) print $\pi$
  instead of $\sqrt{\pi}$ in the denominator of $\mathcal{L}_1^*(n)$.
- `cor:l1_l2_deviation` (`usenix.tex:628-633`, `1222-1226`) prints $\alpha_+$
  (`oscDeviationAlphaPlus`) instead of the conservative bound $\alpha_-$ (`oscDeviationAlphaMinus`).
- `proposition1_strict_l2_optimality` establishes the asymptotic $L_1$ lower bounds
  unconditionally for all arbitrary estimator sequences without local regularity or URP
  restrictions.
-/

public section

open scoped BigOperators ENNReal NNReal Matrix Topology
open MeasureTheory ProbabilityTheory InformationTheory Filter Convexity

namespace Papers.arxiv_2603_11523

section OSCAsymptoticL1AndAchievability

variable {d m n k : ℕ}

private lemma sum_sqrt_two_mul_div_pi_le_osc {w : Fin d → ℝ} (hw : ∀ x, 0 ≤ w x) {C : ℝ}
    (hC : ∑ x : Fin d, w x ≤ C) :
    ∑ x : Fin d, √(2 * w x / Real.pi) ≤ √(2 * (d : ℝ) * C / Real.pi) := by
  have hcs := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset (Fin d))
    (f := fun _ ↦ (1 : ℝ)) (g := fun x ↦ 2 * w x / Real.pi) (fun _ ↦ zero_le_one)
    (fun x ↦ div_nonneg (mul_nonneg zero_le_two (hw x)) Real.pi_pos.le)
  simp only [Real.sqrt_one, one_mul, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_one] at hcs
  rw [show ∑ x : Fin d, 2 * w x / Real.pi = 2 * (∑ x : Fin d, w x) / Real.pi by
    simp_rw [← Finset.sum_div, ← Finset.mul_sum], ← Real.sqrt_mul (Nat.cast_nonneg d)] at hcs
  refine hcs.trans (Real.sqrt_le_sqrt ?_)
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [show (d : ℝ) * (2 * (∑ x : Fin d, w x) / Real.pi) =
    2 * (d : ℝ) * (∑ x : Fin d, w x) / Real.pi by ring]
  gcongr

private lemma tendsto_of_eventually_lt_sub_add_osc {f : ℕ → ℝ} {L : ℝ}
    (h : ∀ ε > 0, (∀ᶠ n in atTop, L - ε < f n) ∧ (∀ᶠ n in atTop, f n < L + ε)) :
    Tendsto f atTop (𝓝 L) :=
  Metric.tendsto_atTop.mpr fun ε hε ↦
    let ⟨N, hN⟩ := Filter.eventually_atTop.mp ((h ε hε).1.and (h ε hε).2)
    ⟨N, fun n hn ↦ by
      rw [Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [(hN n hn).2], by linarith [(hN n hn).1]⟩⟩

private lemma tendsto_empiricalFreq_balanced_osc (hd : 1 ≤ d) (x : Fin d) :
    Tendsto (fun n : ℕ ↦ empiricalFreq
        (fun i : Fin n ↦ (⟨i.1 % d, Nat.mod_lt _ (by omega)⟩ : Fin d)) x)
      atTop (𝓝 (1 / (d : ℝ))) := by
  let Xbal : (n : ℕ) → Fin n → Fin d := fun _ i ↦ ⟨i.1 % d, Nat.mod_lt _ (by omega)⟩
  change Tendsto (fun n : ℕ ↦ empiricalFreq (Xbal n) x) atTop (𝓝 (1 / (d : ℝ)))
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    (.of_forall fun _ ↦ dist_nonneg) ?_
  filter_upwards [Ici_mem_atTop 1] with n (hn : 1 ≤ n)
  let c : ℕ := (Finset.univ.filter fun i : Fin n ↦ Xbal n i = x).card
  have hlb : n / d ≤ c := by
    let f : Fin (n / d) → {i : Fin n // Xbal n i = x} := fun j ↦
      ⟨⟨j.1 * d + x.1, by
        have := (Nat.mul_le_mul_right d j.2).trans (Nat.div_mul_le_self n d)
        linarith [x.2, show (j.1 + 1) * d = j.1 * d + d by ring]⟩,
        Fin.ext (by dsimp only [Xbal]; rw [Nat.add_comm, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt x.2])⟩
    simpa [c, Fintype.card_fin, Fintype.card_subtype] using Fintype.card_le_of_injective f
      fun j₁ j₂ h ↦ Fin.ext (Nat.mul_right_cancel (by omega) (Nat.add_right_cancel
        (congrArg (fun z : {i : Fin n // Xbal n i = x} ↦ z.1.1) h)))
  have hub : c ≤ n / d + 1 := by
    let g : {i : Fin n // Xbal n i = x} → Fin (n / d + 1) := fun i ↦
      ⟨i.1.1 / d, Nat.lt_succ_of_le (Nat.div_le_div_right i.1.2.le)⟩
    simpa [c, Fintype.card_fin, Fintype.card_subtype] using Fintype.card_le_of_injective g
      fun i₁ i₂ h ↦ Subtype.ext (Fin.ext (by
        have hq : i₁.1.1 / d = i₂.1.1 / d := congrArg Fin.val h
        have hr₁ : i₁.1.1 % d = x.1 := congrArg Fin.val i₁.2
        have hr₂ : i₂.1.1 % d = x.1 := congrArg Fin.val i₂.2
        have h1 := Nat.div_add_mod i₁.1.1 d; have h2 := Nat.div_add_mod i₂.1.1 d
        rw [hq, hr₁, ← hr₂] at h1; exact h1.symm.trans h2))
  have hd_pos : (0 : ℝ) < d := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hnd : ((n / d : ℕ) : ℝ) * d ≤ n := by exact_mod_cast Nat.div_mul_le_self n d
  have hlt : (n : ℝ) ≤ ((n / d : ℕ) + 1) * d := by
    exact_mod_cast (by linarith [Nat.mod_lt n (show 0 < d by omega), Nat.div_add_mod n d,
      show (n / d + 1) * d = d * (n / d) + d by ring] : n ≤ (n / d + 1) * d)
  have hcd : |(c : ℝ) * d - n| ≤ d := abs_le.mpr ⟨by
    nlinarith [show ((n / d : ℕ) : ℝ) ≤ c from Nat.cast_le.mpr hlb], by
    nlinarith [show (c : ℝ) ≤ (n / d : ℕ) + 1 from by exact_mod_cast hub]⟩
  rw [Real.dist_eq, empiricalFreq_apply]
  change |(c : ℝ) / (n : ℝ) - 1 / (d : ℝ)| ≤ 1 / (n : ℝ)
  rw [div_sub_div _ _ hn_pos.ne' hd_pos.ne', mul_one, abs_div,
    abs_of_pos (mul_pos hn_pos hd_pos), div_le_div_iff₀ (mul_pos hn_pos hd_pos) hn_pos]
  nlinarith

/-- Direct asymptotic worst-case frequency $L_1$ convergence for any `OSCMechanism`. -/
theorem OSCMechanism.tendsto_sqrt_mul_worstFreqL1Loss {P : Matrix (Fin m) (Fin d) ℝ} {ε : ℝ}
    {k : ℕ} {pStar qStar : ℝ} (osc : OSCMechanism P ε k pStar qStar) (hd : 2 ≤ d)
    (hε : 0 < ε) (hk1 : 1 ≤ k) (hkd : k < d) (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) :
    let Q := symReconMatrix osc.toSymmetric.supportMat pStar qStar
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * worstFreqL1Loss (n := n) hP (linearEstimator Q)) atTop
      (𝓝 √(2 * (d : ℝ) * oscFreqL2Loss d 1 ε k / Real.pi)) := by
  intro Q
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_lt : (k : ℝ) < (d : ℝ) := by exact_mod_cast hkd
  obtain ⟨hp_eq, hq_eq⟩ := osc.pStar_eq_and_qStar_eq hd hε hP
  have hpq : pStar ≠ qStar := by
    rw [hp_eq, hq_eq]; exact oscSelfProb_ne_oscCrossProb hd hε hk_pos hk_lt
  have hQ : IsUnbiasedRecon (perturbMatrix (kernelOfMatrix P)) Q := by
    rw [perturbMatrix_kernelOfMatrix]; exact osc.toSymmetric.isUnbiasedRecon_symReconMatrix hP hpq
  let L : ℝ := √(2 * (d : ℝ) * oscFreqL2Loss d 1 ε k / Real.pi)
  let Xbal : (n : ℕ) → Fin n → Fin d := fun _ i ↦ ⟨i.1 % d, Nat.mod_lt _ (by omega)⟩
  have hbal_rad : ∀ x : Fin d,
      Matrix.mulVec (hadamardSq Q * perturbMatrix (kernelOfMatrix P)) (fun _ ↦ 1 / (d : ℝ)) x -
        1 / (d : ℝ) = oscFreqL2Loss d 1 ε k / (d : ℝ) := fun x ↦ by
    let θu := uniformSimplex hd1
    have h1 := (osc.expectation_and_var_dist hd (le_refl 1) hε hk1 hkd hP θu x).2
    have h2 := (expectation_and_var_linearEstimator_dist hP hQ θu (le_refl 1) x).2
    have hθ_unif := h1.symm.trans h2
    simp only [Nat.cast_one, div_one, θu, uniformSimplex_weights] at hθ_unif
    rw [oscFreqL2Loss_def, show ((d : ℝ) * oscVarConst d 1 ε k - oscVarSlope d 1 ε k) / (d : ℝ) =
      oscVarConst d 1 ε k - (1 / (d : ℝ)) * oscVarSlope d 1 ε k by field_simp [hd_pos.ne']]
    linarith [hθ_unif]
  have hbal_lim : Tendsto (fun n : ℕ ↦
      √(n : ℝ) * freqL1Loss (n := n) hP (linearEstimator Q) (Xbal n)) atTop (𝓝 L) := by
    have hclt := tendsto_sqrt_mul_freqL1Loss_linearEstimator hP hQ Xbal (fun _ ↦ 1 / (d : ℝ))
      (fun x ↦ tendsto_empiricalFreq_balanced_osc hd1 x)
    rwa [show (∑ x : Fin d, √(2 * (Matrix.mulVec (hadamardSq Q * perturbMatrix (kernelOfMatrix P))
        (fun _ ↦ 1 / (d : ℝ)) x - 1 / (d : ℝ)) / Real.pi)) = L by
      simp_rw [hbal_rad, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      dsimp only [L]
      nth_rw 1 [← Real.sqrt_sq hd_pos.le]; rw [← Real.sqrt_mul (sq_nonneg _)]
      congr 1; field_simp [hd_pos.ne']] at hclt
  have hmax : ∀ n : ℕ, ∃ X : Fin n → Fin d,
      freqL1Loss (n := n) hP (linearEstimator Q) X =
        worstFreqL1Loss (n := n) hP (linearEstimator Q) := fun n ↦ by
    obtain ⟨X₀, _, hmax_X⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n → Fin d))
      (fun X ↦ freqL1Loss (n := n) hP (linearEstimator Q) X)
      ⟨fun _ ↦ ⟨0, by omega⟩, Finset.mem_univ _⟩
    rw [worstFreqL1Loss_def]
    exact ⟨X₀, le_antisymm
      (le_csSup (bddAbove_range_freqL1Loss hP (linearEstimator Q)) ⟨X₀, rfl⟩)
      (csSup_le ⟨_, ⟨X₀, rfl⟩⟩ fun _ ⟨X, hy⟩ ↦ hy ▸ hmax_X X (Finset.mem_univ X))⟩
  choose Xmax hXmax using hmax
  have hdiff := tendsto_freqL1Loss_sub_sqrt_var hP hQ Xmax
  refine tendsto_of_eventually_lt_sub_add_osc fun δ hδ ↦ ⟨?_, ?_⟩
  · filter_upwards [hbal_lim (Ioi_mem_nhds (sub_lt_self L hδ))] with n hn
    exact hn.trans_le (mul_le_mul_of_nonneg_left (by
      rw [worstFreqL1Loss_def]
      exact le_csSup (bddAbove_range_freqL1Loss hP (linearEstimator Q)) ⟨Xbal n, rfl⟩)
      (Real.sqrt_nonneg _))
  · filter_upwards [Ici_mem_atTop 1, hdiff (Metric.ball_mem_nhds 0 hδ)] with n (hn : 1 ≤ n) hdn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hl2 : freqL2Loss (n := n) hP (linearEstimator Q) (Xmax n) = oscFreqL2Loss d n ε k :=
      (osc.worstFreqL2Loss_eq hd hn hε hk1 hkd hP).1 (Xmax n)
    rw [freqL2Loss_eq_sum_var hP (fun X' x ↦
      (osc.var_freq_eq hd hn hε hk1 hkd hP X' x).1) (Xmax n)] at hl2
    have hsum_le : ∑ x : Fin d, (n : ℝ) *
        Var[fun O ↦ linearEstimator Q O x; clientResponseMeasure hP (Xmax n)] ≤
        oscFreqL2Loss d 1 ε k := by
      have hscale : (n : ℝ) * oscFreqL2Loss d n ε k = oscFreqL2Loss d 1 ε k := by
        simp only [oscFreqL2Loss_def, oscVarConst_def, oscVarSlope_def, Nat.cast_one, one_mul]
        field_simp [hn_pos.ne']
      rw [← Finset.mul_sum, hl2, hscale]
    have hvar_sum_ub : ∑ x : Fin d, √(2 * (n : ℝ) *
        Var[fun O ↦ linearEstimator Q O x; clientResponseMeasure hP (Xmax n)] / Real.pi) ≤ L := by
      dsimp only [L]; simpa only [mul_assoc] using sum_sqrt_two_mul_div_pi_le_osc
        (fun x ↦ mul_nonneg hn_pos.le (variance_nonneg _ _)) hsum_le
    have hlt_eps : √(n : ℝ) * freqL1Loss (n := n) hP (linearEstimator Q) (Xmax n) -
        ∑ x : Fin d, √(2 * (n : ℝ) * Var[fun O ↦ linearEstimator Q O x;
          clientResponseMeasure hP (Xmax n)] / Real.pi) < δ :=
      (le_abs_self _).trans_lt (by simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using hdn)
    rw [← hXmax n]; linarith

/-- Direct asymptotic worst-case distribution $L_1$ convergence for any `OSCMechanism`. -/
theorem OSCMechanism.tendsto_sqrt_mul_worstDistL1Loss {P : Matrix (Fin m) (Fin d) ℝ} {ε : ℝ}
    {k : ℕ} {pStar qStar : ℝ} (osc : OSCMechanism P ε k pStar qStar) (hd : 2 ≤ d)
    (hε : 0 < ε) (hk1 : 1 ≤ k) (hkd : k < d) (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) :
    let Q := symReconMatrix osc.toSymmetric.supportMat pStar qStar
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * worstDistL1Loss (n := n) hP (linearEstimator Q)) atTop
      (𝓝 √(2 * (d : ℝ) * (oscFreqL2Loss d 1 ε k + (1 - 1 / (d : ℝ))) / Real.pi)) := by
  intro Q
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_lt : (k : ℝ) < (d : ℝ) := by exact_mod_cast hkd
  obtain ⟨hp_eq, hq_eq⟩ := osc.pStar_eq_and_qStar_eq hd hε hP
  have hpq : pStar ≠ qStar := by
    rw [hp_eq, hq_eq]; exact oscSelfProb_ne_oscCrossProb hd hε hk_pos hk_lt
  have hQ : IsUnbiasedRecon (perturbMatrix (kernelOfMatrix P)) Q := by
    rw [perturbMatrix_kernelOfMatrix]; exact osc.toSymmetric.isUnbiasedRecon_symReconMatrix hP hpq
  let L : ℝ := √(2 * (d : ℝ) * (oscFreqL2Loss d 1 ε k + (1 - 1 / (d : ℝ))) / Real.pi)
  have hvar_eq : ∀ (θ : StdSimplex NNReal (Fin d)) (x : Fin d),
      Matrix.mulVec (hadamardSq Q * perturbMatrix (kernelOfMatrix P))
          (fun x' ↦ (θ.weights x' : ℝ)) x - ((θ.weights x : ℝ)) ^ 2 =
        oscVarConst d 1 ε k - (θ.weights x : ℝ) * oscVarSlope d 1 ε k +
          ((θ.weights x : ℝ) - ((θ.weights x : ℝ)) ^ 2) := fun θ x ↦ by
    have h1 := (expectation_and_var_linearEstimator_dist hP hQ θ (le_refl 1) x).2
    have h2 := (osc.expectation_and_var_dist hd (le_refl 1) hε hk1 hkd hP θ x).2
    simp only [Nat.cast_one, div_one] at h1 h2; exact h1.symm.trans h2
  let θu := uniformSimplex hd1
  have hunif_lim :
      (∑ x : Fin d, √(2 * (Matrix.mulVec (hadamardSq Q * perturbMatrix (kernelOfMatrix P))
        (fun x' ↦ (θu.weights x' : ℝ)) x - ((θu.weights x : ℝ)) ^ 2) / Real.pi)) = L := by
    have hpt : ∀ x : Fin d, Matrix.mulVec (hadamardSq Q * perturbMatrix (kernelOfMatrix P))
        (fun x' ↦ (θu.weights x' : ℝ)) x - ((θu.weights x : ℝ)) ^ 2 =
        (oscFreqL2Loss d 1 ε k + (1 - 1 / (d : ℝ))) / (d : ℝ) := fun x ↦ by
      rw [hvar_eq θu x, uniformSimplex_weights, oscFreqL2Loss_def]
      field_simp [hd_pos.ne']
    simp_rw [hpt, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    dsimp only [L]
    nth_rw 1 [← Real.sqrt_sq hd_pos.le]; rw [← Real.sqrt_mul (sq_nonneg _)]
    congr 1; field_simp [hd_pos.ne']
  have hlower := tendsto_sqrt_mul_distL1Loss_linearEstimator hP hQ θu
  rw [hunif_lim] at hlower
  refine tendsto_of_eventually_lt_sub_add_osc fun δ hδ ↦ ⟨?_, ?_⟩
  · filter_upwards [hlower (Ioi_mem_nhds (sub_lt_self L hδ))] with n hn
    exact hn.trans_le (mul_le_mul_of_nonneg_left (by
      rw [worstDistL1Loss_def]
      exact le_csSup (bddAbove_range_distL1Loss_est hP (linearEstimator Q)) ⟨θu, rfl⟩)
      (Real.sqrt_nonneg _))
  · by_contra hnot
    obtain ⟨φ, hφ_mono, hφ_ge⟩ := Filter.extraction_of_frequently_atTop (by
      rw [Filter.not_eventually] at hnot; exact hnot.mono fun n hn ↦ le_of_not_gt hn)
    have hφ_ge1 : ∀ j, 1 ≤ φ (j + 1) := fun j ↦
      Nat.succ_le_of_lt ((Nat.zero_le (φ 0)).trans_lt (hφ_mono (Nat.zero_lt_succ j)))
    have hex : ∀ j, ∃ θ : StdSimplex NNReal (Fin d),
        L + δ / 2 < √((φ (j + 1) : ℕ) : ℝ) *
          distL1Loss (n := φ (j + 1)) hP (linearEstimator Q) θ := fun j ↦ by
      have hpos : 0 < √((φ (j + 1) : ℕ) : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hφ_ge1 j))
      have hlt : (L + δ / 2) / √((φ (j + 1) : ℕ) : ℝ) <
          worstDistL1Loss (n := φ (j + 1)) hP (linearEstimator Q) := by
        rw [div_lt_iff₀' hpos]; linarith [hφ_ge (j + 1)]
      rw [worstDistL1Loss_def] at hlt
      obtain ⟨_, ⟨θ, rfl⟩, hy⟩ :=
        (lt_csSup_iff (bddAbove_range_distL1Loss_est hP (linearEstimator Q))
          ⟨_, ⟨θu, rfl⟩⟩).mp hlt
      exact ⟨θ, (div_lt_iff₀' hpos).mp hy⟩
    choose θ_seq hθ_gt using hex
    have hu : ∀ j x, x ∈ Set.univ → ((θ_seq j).weights x : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      fun j x _ ↦ ⟨(θ_seq j).weights x |>.coe_nonneg,
        (Finset.single_le_sum (fun x' _ ↦ ((θ_seq j).weights x').coe_nonneg)
          (Finset.mem_univ x)).trans_eq (by exact_mod_cast (θ_seq j).total_of_fintype)⟩
    obtain ⟨θ_lim, _, ψ, hψ_mono, hθ_lim⟩ :=
      (isCompact_univ_pi fun _ : Fin d ↦ isCompact_Icc).tendsto_subseq hu
    let nseq : ℕ → ℕ := fun j ↦ φ (ψ j + 1)
    have hθ_coord : ∀ x : Fin d,
        Tendsto (fun j ↦ ((θ_seq (ψ j)).weights x : ℝ)) atTop (𝓝 (θ_lim x)) :=
      fun x ↦ (tendsto_pi_nhds.mp hθ_lim) x
    have hclt := tendsto_sqrt_mul_distL1Loss_linearEstimator_subseq hP hQ nseq
      ((hφ_mono.comp (hψ_mono.add_const 1)).tendsto_atTop) (fun j ↦ θ_seq (ψ j)) θ_lim hθ_coord
    have hsum_θ : ∑ x : Fin d, θ_lim x = 1 := by
      have hs := tendsto_finsetSum Finset.univ fun x _ ↦ hθ_coord x
      rw [show (fun j ↦ ∑ x : Fin d, ((θ_seq (ψ j)).weights x : ℝ)) = fun _ ↦ 1 from
        funext fun j ↦ by exact_mod_cast (θ_seq (ψ j)).total_of_fintype] at hs
      exact tendsto_nhds_unique hs tendsto_const_nhds
    let w : Fin d → ℝ := fun x ↦ Matrix.mulVec
      (hadamardSq Q * perturbMatrix (kernelOfMatrix P)) θ_lim x - (θ_lim x) ^ 2
    have hw_lim : ∀ x : Fin d, Tendsto (fun j ↦ Matrix.mulVec
        (hadamardSq Q * perturbMatrix (kernelOfMatrix P))
        (fun x' ↦ ((θ_seq (ψ j)).weights x' : ℝ)) x - ((θ_seq (ψ j)).weights x : ℝ) ^ 2)
        atTop (𝓝 (w x)) := fun x ↦ by
      dsimp only [w]; simp_rw [Matrix.mulVec_apply_eq_sum]
      exact (tendsto_finsetSum Finset.univ fun x' _ ↦
        (hθ_coord x').const_mul _).sub ((hθ_coord x).pow 2)
    have hw_eq : ∀ x : Fin d, w x = oscVarConst d 1 ε k - θ_lim x * oscVarSlope d 1 ε k +
        (θ_lim x - (θ_lim x) ^ 2) := fun x ↦
      tendsto_nhds_unique ((funext fun j ↦ hvar_eq (θ_seq (ψ j)) x) ▸ hw_lim x)
        ((tendsto_const_nhds.sub ((hθ_coord x).mul tendsto_const_nhds)).add
          ((hθ_coord x).sub ((hθ_coord x).pow 2)))
    have hw_nonneg : ∀ x : Fin d, 0 ≤ w x := fun x ↦
      ge_of_tendsto (hw_lim x) (Eventually.of_forall fun j ↦ by
        have h1 := (expectation_and_var_linearEstimator_dist hP hQ
          (θ_seq (ψ j)) (le_refl 1) x).2
        simp only [Nat.cast_one, div_one] at h1; rw [← h1]; exact variance_nonneg _ _)
    have hsum_w : ∑ x : Fin d, w x ≤ oscFreqL2Loss d 1 ε k + (1 - 1 / (d : ℝ)) := by
      have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d))) (f := θ_lim)
      rw [hsum_θ, Finset.card_fin, one_pow] at hcs
      have hsq_sum : 1 / (d : ℝ) ≤ ∑ x : Fin d, (θ_lim x) ^ 2 := (div_le_iff₀' hd_pos).mpr hcs
      simp_rw [hw_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, ← Finset.sum_mul, hsum_θ, one_mul, oscFreqL2Loss_def]
      linarith
    have hev : ∀ᶠ j in atTop,
        √(nseq j : ℝ) * distL1Loss (n := nseq j) hP (linearEstimator Q) (θ_seq (ψ j)) < L + δ / 2 :=
      hclt (Iio_mem_nhds (lt_of_le_of_lt (sum_sqrt_two_mul_div_pi_le_osc hw_nonneg hsum_w)
        (by linarith)))
    obtain ⟨j, hj⟩ := hev.exists
    exact (not_lt_of_ge (hθ_gt (ψ j)).le) hj

/-- Sufficient condition (`Corollary 3.1`, `usenix.tex:622-624`) and `thm:optimized_l1_l2`: any
`OSCMechanism` with $k = \frac{d}{e^\varepsilon + 1} \ge 1$ achieves the exact finite-$n$ strict
$L_2$ lower bounds and exact asymptotic $L_1$ lower bounds for both frequency and distribution
estimation. -/
theorem OSCMechanism.strictlyOptimal_of_k_eq_kStar {P : Matrix (Fin m) (Fin d) ℝ} {ε : ℝ} {k : ℕ}
    {pStar qStar : ℝ} (osc : OSCMechanism P ε k pStar qStar) (hd : 2 ≤ d) (hε : 0 < ε)
    (hk1 : 1 ≤ k) (hkd : k < d) (hP : IsDiscreteMarkovKernel (kernelOfMatrix P))
    (hk_star : (k : ℝ) = (d : ℝ) / (Real.exp ε + 1)) :
    let Q := symReconMatrix osc.toSymmetric.supportMat pStar qStar
    (∀ (n : ℕ), 1 ≤ n →
      worstFreqL2Loss (n := n) hP (linearEstimator Q) = optimalFreqL2Star d n ε ∧
      worstDistL2Loss (n := n) hP (linearEstimator Q) = optimalDistL2Star d n ε) ∧
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * worstFreqL1Loss (n := n) hP (linearEstimator Q)) atTop
      (𝓝 (√(2 * ((d : ℝ) - 1) * (4 * (d : ℝ) * Real.exp ε - (Real.exp ε + 1) ^ 2)) /
        (√Real.pi * (Real.exp ε - 1)))) ∧
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * worstDistL1Loss (n := n) hP (linearEstimator Q)) atTop
      (𝓝 ((2 * √(2 * Real.exp ε) * ((d : ℝ) - 1)) / (√Real.pi * (Real.exp ε - 1)))) := by
  intro Q
  have hexp_gt : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  have hd_le_dom : Real.exp ε + 1 ≤ (d : ℝ) := by
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    rw [hk_star] at hk_ge1
    have hmul := (le_div_iff₀ (by positivity : 0 < Real.exp ε + 1)).mp hk_ge1
    linarith
  have hdisc : (Real.exp ε + 1) ^ 2 ≤ 4 * (d : ℝ) * Real.exp ε := by
    nlinarith [show 4 * (d : ℝ) * Real.exp ε - (Real.exp ε + 1) ^ 2 =
      4 * Real.exp ε * ((d : ℝ) - (Real.exp ε + 1)) +
        (Real.exp ε + 1) * (3 * Real.exp ε - 1) by ring]
  have hfreq_id : oscFreqL2Loss d 1 ε k = optimalFreqL2Star d 1 ε := by
    rw [hk_star]; exact oscFreqL2Loss_at_kStar hd (le_refl 1) hε
  refine ⟨fun n hn ↦ ?_, ?_, ?_⟩
  · rw [(osc.worstFreqL2Loss_eq hd hn hε hk1 hkd hP).2,
      (osc.worstDistL2Loss_eq hd hn hε hk1 hkd hP).2, hk_star,
      oscFreqL2Loss_at_kStar hd hn hε, ← optimalDistL2Star_def]
    exact ⟨rfl, rfl⟩
  · have hlim := osc.tendsto_sqrt_mul_worstFreqL1Loss hd hε hk1 hkd hP
    rw [hfreq_id] at hlim
    rw [← (sqrt_optimalFreqL2Star_eq hd (le_refl 1) hε hdisc).1, Nat.cast_one, one_mul]
    exact hlim
  · have hlim := osc.tendsto_sqrt_mul_worstDistL1Loss hd hε hk1 hkd hP
    have hopt_dist1 : optimalFreqL2Star d 1 ε + (1 - 1 / (d : ℝ)) = optimalDistL2Star d 1 ε := by
      rw [optimalDistL2Star_def, Nat.cast_one, div_one]
    rw [hfreq_id, hopt_dist1] at hlim
    rw [← (sqrt_optimalDistL2_eq hd (le_refl 1) hε).1, Nat.cast_one, one_mul]
    exact hlim

/-- Exact achievability (`thm:optimized_l1_l2`, `Corollary 3.1`, `usenix.tex:612-624`) via sparse
OSC (`communication_cost_ub_l2`): whenever $k = \frac{d}{e^\varepsilon + 1} \in \mathbb{N}$ with
$1 \le k < d$, there exists an $\varepsilon$-LDP mechanism with $1 \le m \le \frac{d(d-1)}{2}+1$
outputs achieving the universal strict lower bounds in both $L_2$ and asymptotic $L_1$. -/
theorem strict_optimality_kStar_achievable (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) (hk1 : 1 ≤ k)
    (hkd : k < d) (hk_star : (k : ℝ) = (d : ℝ) / (Real.exp ε + 1)) :
    ∃ (m : ℕ) (M : Fin d → Fin m → ℝ) (hM : IsLDPMechanism M ε)
      (est : (n : ℕ) → (Fin n → Fin m) → Fin d → ℝ),
      1 ≤ m ∧ m ≤ d * (d - 1) / 2 + 1 ∧
      let hP := (isLDPMechanism_iff.mp hM).1
      (∀ n, 1 ≤ n → IsUnbiasedFreqEst hP (est n) ∧
        IsUnbiasedDistEst hP n (est n) ∧
        worstFreqL2Loss (n := n) hP (est n) = optimalFreqL2Star d n ε ∧
        worstDistL2Loss (n := n) hP (est n) = optimalDistL2Star d n ε) ∧
      Tendsto (fun n : ℕ ↦ √(n : ℝ) * worstFreqL1Loss (n := n) hP (est n)) atTop
        (𝓝 (√(2 * ((d : ℝ) - 1) * (4 * (d : ℝ) * Real.exp ε - (Real.exp ε + 1) ^ 2)) /
          (√Real.pi * (Real.exp ε - 1)))) ∧
      Tendsto (fun n : ℕ ↦ √(n : ℝ) * worstDistL1Loss (n := n) hP (est n)) atTop
        (𝓝 ((2 * √(2 * Real.exp ε) * ((d : ℝ) - 1)) / (√Real.pi * (Real.exp ε - 1)))) := by
  obtain ⟨m, P, hm1, hm_le, hldp, ⟨osc⟩, _⟩ := communication_cost_ub hd hk1 hkd hε
  have hP := (isLDPMechanism_iff.mp hldp).1
  let Q := symReconMatrix osc.toSymmetric.supportMat (oscSelfProb d ε k) (oscCrossProb d ε k)
  have hopt := osc.strictlyOptimal_of_k_eq_kStar hd hε hk1 hkd hP hk_star
  have hpq := oscSelfProb_ne_oscCrossProb (k := (k : ℝ)) hd hε
    (by positivity) (by exact_mod_cast hkd)
  have hQ_id : IsUnbiasedRecon (perturbMatrix (kernelOfMatrix P)) Q := by
    rw [perturbMatrix_kernelOfMatrix]; exact osc.toSymmetric.isUnbiasedRecon_symReconMatrix hP hpq
  refine ⟨m, kernelOfMatrix P, hldp, fun _ ↦ linearEstimator Q, hm1, hm_le,
    fun n hn ↦ ?_, hopt.2.1, hopt.2.2⟩
  exact ⟨linearEstimator_isUnbiasedFreqEst hP hQ_id hn,
    linearEstimator_isUnbiasedDistEst hP hQ_id hn, hopt.1 n hn⟩

/-- Near-optimal integer rounding achievability (`cor:l1_l2_deviation`, repaired $\alpha_-$ bound):
whenever $e^\varepsilon + 1 \le d$, there exists an integer $1 \le k < d$ within $1/2$ of
$k^* = \frac{d}{e^\varepsilon + 1}$, and any such $k$ yields a sparse $\varepsilon$-LDP OSC
achieving $\mathcal{L}_2 \le \mathcal{L}_2^*(n)(1 + \alpha_-)$ and
$\lim_{n\to\infty}\sqrt{n}\mathcal{L}_1 \le \sqrt{n}\mathcal{L}_1^*(n)\sqrt{1 + \alpha_-}$. -/
theorem deviation_near_optimal_achievable (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    (hd_ge : Real.exp ε + 1 ≤ (d : ℝ)) :
    (∃ k : ℕ, 1 ≤ k ∧ k < d ∧ |(k : ℝ) - (d : ℝ) / (Real.exp ε + 1)| ≤ 1 / 2) ∧
    (∀ k : ℕ, 1 ≤ k → k < d → |(k : ℝ) - (d : ℝ) / (Real.exp ε + 1)| ≤ 1 / 2 →
      ∃ (m : ℕ) (M : Fin d → Fin m → ℝ) (hM : IsLDPMechanism M ε)
        (est : (n : ℕ) → (Fin n → Fin m) → Fin d → ℝ),
        1 ≤ m ∧ m ≤ d * (d - 1) / 2 + 1 ∧
        let hP := (isLDPMechanism_iff.mp hM).1
        (∀ n, 1 ≤ n → IsUnbiasedFreqEst hP (est n) ∧
          worstFreqL2Loss (n := n) hP (est n) ≤
            optimalFreqL2Star d n ε * (1 + oscDeviationAlphaMinus d ε)) ∧
        Tendsto (fun n : ℕ ↦ √(n : ℝ) * worstFreqL1Loss (n := n) hP (est n)) atTop
          (𝓝 √(2 * (d : ℝ) * oscFreqL2Loss d 1 ε k / Real.pi)) ∧
        √(2 * (d : ℝ) * oscFreqL2Loss d 1 ε k / Real.pi) ≤
          (√(2 * ((d : ℝ) - 1) * (4 * (d : ℝ) * Real.exp ε - (Real.exp ε + 1) ^ 2)) /
            (√Real.pi * (Real.exp ε - 1))) * √(1 + oscDeviationAlphaMinus d ε)) := by
  have hexp_gt : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  have hexp1_pos : 0 < Real.exp ε + 1 := by positivity
  have hkstar_ge1 : 1 ≤ (d : ℝ) / (Real.exp ε + 1) := (one_le_div hexp1_pos).mpr hd_ge
  have hkstar_lt_half : (d : ℝ) / (Real.exp ε + 1) < (d : ℝ) / 2 :=
    div_lt_div_of_pos_left (by positivity) (by norm_num) (by linarith)
  have hd3 : 3 ≤ d := by
    by_contra hd_lt
    have hd2 : d = 2 := by omega
    rw [hd2] at hd_ge; norm_num at hd_ge; linarith
  have hdom : (Real.exp ε + 1) / 2 < (d : ℝ) := by linarith
  have hdisc : (Real.exp ε + 1) ^ 2 ≤ 4 * (d : ℝ) * Real.exp ε := by
    nlinarith [show 4 * (d : ℝ) * Real.exp ε - (Real.exp ε + 1) ^ 2 =
      4 * Real.exp ε * ((d : ℝ) - (Real.exp ε + 1)) +
        (Real.exp ε + 1) * (3 * Real.exp ε - 1) by ring]
  refine ⟨?_, fun k hk1 hkd hnear ↦ ?_⟩
  · let k₀ : ℤ := ⌊(d : ℝ) / (Real.exp ε + 1) + 1 / 2⌋
    have hk0_ge1 : 1 ≤ k₀ := by
      have : (1 : ℝ) ≤ (d : ℝ) / (Real.exp ε + 1) + 1 / 2 := by linarith
      exact Int.le_floor.mpr (by exact_mod_cast this)
    have hk0_lt : k₀ < (d : ℤ) := by
      have hlt1 : ((k₀ : ℤ) : ℝ) ≤ (d : ℝ) / (Real.exp ε + 1) + 1 / 2 := Int.floor_le _
      have hd_cast : (3 : ℝ) ≤ d := by exact_mod_cast hd3
      exact_mod_cast (by linarith : (k₀ : ℝ) < (d : ℝ))
    refine ⟨k₀.toNat, by omega, by omega, ?_⟩
    rw [show (k₀.toNat : ℝ) = (k₀ : ℝ) by exact_mod_cast Int.toNat_of_nonneg (by omega)]
    exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one ((d : ℝ) / (Real.exp ε + 1) + 1 / 2)],
      by linarith [Int.floor_le ((d : ℝ) / (Real.exp ε + 1) + 1 / 2)]⟩
  · obtain ⟨m, P, hm1, hm_le, hldp, ⟨osc⟩, _⟩ := communication_cost_ub hd hk1 hkd hε
    have hP := (isLDPMechanism_iff.mp hldp).1
    let Q := symReconMatrix osc.toSymmetric.supportMat (oscSelfProb d ε k) (oscCrossProb d ε k)
    have hloss_le : ∀ n, 1 ≤ n → oscFreqL2Loss d n ε k ≤
        optimalFreqL2Star d n ε * (1 + oscDeviationAlphaMinus d ε) := fun n hn ↦
      oscFreqL2Loss_le_optimal_mul_one_add_alphaMinus hd hn hε hdom (by positivity)
        (by exact_mod_cast hkd) hnear
    have hopt_pos : 0 < optimalFreqL2Star d 1 ε := by
      rw [optimalFreqL2Star_def]
      have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
      have hd1 : 0 < (d : ℝ) - 1 := by linarith
      have h4 : 0 < 4 * (d : ℝ) * Real.exp ε - (Real.exp ε + 1) ^ 2 := by
        nlinarith [show 4 * (d : ℝ) * Real.exp ε - (Real.exp ε + 1) ^ 2 =
          4 * Real.exp ε * ((d : ℝ) - (Real.exp ε + 1)) +
            (Real.exp ε + 1) * (3 * Real.exp ε - 1) by ring]
      have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr hexp_gt
      positivity
    have h1a_nn : 0 ≤ 1 + oscDeviationAlphaMinus d ε := by
      have hk1_pos : 0 < oscFreqL2Loss d 1 ε k :=
        hopt_pos.trans_le (optimalFreqL2Star_le_oscFreqL2Loss hd (le_refl 1) hε (by positivity)
          (by exact_mod_cast hkd))
      by_contra hneg
      nlinarith [hloss_le 1 (le_refl 1)]
    have hpq := oscSelfProb_ne_oscCrossProb (k := (k : ℝ)) hd hε
      (by positivity) (by exact_mod_cast hkd)
    have hQ_id : IsUnbiasedRecon (perturbMatrix (kernelOfMatrix P)) Q := by
      rw [perturbMatrix_kernelOfMatrix]
      exact osc.toSymmetric.isUnbiasedRecon_symReconMatrix hP hpq
    refine ⟨m, kernelOfMatrix P, hldp, fun _ ↦ linearEstimator Q, hm1, hm_le, fun n hn ↦ ?_,
      osc.tendsto_sqrt_mul_worstFreqL1Loss hd hε hk1 hkd hP, ?_⟩
    · refine ⟨linearEstimator_isUnbiasedFreqEst hP hQ_id hn, ?_⟩
      rw [(osc.worstFreqL2Loss_eq hd hn hε hk1 hkd hP).2]; exact hloss_le n hn
    · have hpi := Real.pi_pos
      have hsq : 2 * (d : ℝ) * oscFreqL2Loss d 1 ε k / Real.pi ≤
          (2 * (d : ℝ) * ((1 : ℕ) * optimalFreqL2Star d 1 ε) / Real.pi) *
            (1 + oscDeviationAlphaMinus d ε) := by
        have h1 := hloss_le 1 (le_refl 1)
        rw [Nat.cast_one, one_mul]
        calc 2 * (d : ℝ) * oscFreqL2Loss d 1 ε k / Real.pi
            ≤ 2 * (d : ℝ) * (optimalFreqL2Star d 1 ε * (1 + oscDeviationAlphaMinus d ε)) /
                Real.pi := by gcongr
          _ = (2 * (d : ℝ) * optimalFreqL2Star d 1 ε / Real.pi) *
                (1 + oscDeviationAlphaMinus d ε) := by ring
      refine (Real.sqrt_le_sqrt hsq).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), (sqrt_optimalFreqL2Star_eq hd (le_refl 1) hε hdisc).1]

/-- High-privacy exact achievability and optimality (`cor:l1_l2_k=1`, `usenix.tex:640-647`):
when $d \le e^\varepsilon + 1$, Subset Selection with $k = 1$ ($m = d$ outputs) achieves the
universal strict lower bounds in both $L_2$ and asymptotic $L_1$ for frequency and distribution
estimation. -/
theorem strict_optimality_kOne_achievable (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    (hd_le : (d : ℝ) ≤ Real.exp ε + 1) :
    let P := subsetSelectionMatrix d ε 1
    let osc := subsetSelectionOSCMechanism hd (le_refl 1) (by omega) hε
    let Q := symReconMatrix osc.toSymmetric.supportMat (oscSelfProb d ε 1) (oscCrossProb d ε 1)
    let hP := subsetSelectionMatrix_isDiscreteMarkovKernel (d := d) (k := 1) (le_refl 1)
      (by omega) hε.le
    IsLDPMechanism (kernelOfMatrix P) ε ∧
      (∀ n, 1 ≤ n →
        IsUnbiasedFreqEst hP (linearEstimator (n := n) Q) ∧
        IsUnbiasedDistEst hP n (linearEstimator (n := n) Q) ∧
        worstFreqL2Loss (n := n) hP (linearEstimator Q) = optimalFreqL2KOne d n ε ∧
        worstDistL2Loss (n := n) hP (linearEstimator Q) = optimalDistL2KOne d n ε) ∧
      (∀ (m' : ℕ) (M' : Fin d → Fin m' → ℝ) (hM' : IsLDPMechanism M' ε) (n : ℕ), 1 ≤ n →
        (∀ est : (Fin n → Fin m') → Fin d → ℝ,
          IsUnbiasedFreqEst (isLDPMechanism_iff.mp hM').1 est →
            optimalFreqL2KOne d n ε ≤ worstFreqL2Loss (isLDPMechanism_iff.mp hM').1 est) ∧
        (∀ est : (Fin n → Fin m') → Fin d → ℝ,
          IsUnbiasedDistEst (isLDPMechanism_iff.mp hM').1 n est →
            optimalDistL2KOne d n ε ≤ worstDistL2Loss (isLDPMechanism_iff.mp hM').1 est)) ∧
      Tendsto (fun n : ℕ ↦ √(n : ℝ) * worstFreqL1Loss (n := n) hP (linearEstimator Q)) atTop
        (𝓝 (√(2 * (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) + 2 * Real.exp ε - 2)) /
          (√Real.pi * (Real.exp ε - 1)))) ∧
      Tendsto (fun n : ℕ ↦ √(n : ℝ) * worstDistL1Loss (n := n) hP (linearEstimator Q)) atTop
        (𝓝 ((√(2 * ((d : ℝ) - 1)) * (Real.exp ε + (d : ℝ) - 1)) /
          (√Real.pi * (Real.exp ε - 1)))) := by
  intro P osc Q hP
  have hk1_lt : ((1 : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hpq := oscSelfProb_ne_oscCrossProb (k := ((1 : ℕ) : ℝ)) hd hε (by norm_num) hk1_lt
  have hQ_cast : Q = symReconMatrix osc.toSymmetric.supportMat
      (oscSelfProb d ε ((1 : ℕ) : ℝ)) (oscCrossProb d ε ((1 : ℕ) : ℝ)) := by
    dsimp only [Q]; simp only [Nat.cast_one]
  have hQ_id : IsUnbiasedRecon (perturbMatrix (kernelOfMatrix P)) Q := by
    rw [perturbMatrix_kernelOfMatrix, hQ_cast]
    exact osc.toSymmetric.isUnbiasedRecon_symReconMatrix hP hpq
  refine ⟨subsetSelection_isLDPMechanism (d := d) (k := 1) (le_refl 1) (by omega) hε.le,
    fun n hn ↦ ?_,
    fun _ _ hM' _ hn ↦ ⟨fun _ hunb ↦ optimalFreqL2KOne_le_worstFreqL2Loss hd hn hε hd_le hM' hunb,
      fun _ hunb ↦ optimalDistL2KOne_le_worstDistL2Loss hd hn hε hd_le hM' hunb⟩, ?_, ?_⟩
  · refine ⟨linearEstimator_isUnbiasedFreqEst hP hQ_id hn,
      linearEstimator_isUnbiasedDistEst hP hQ_id hn, ?_, ?_⟩
    · rw [hQ_cast, (osc.worstFreqL2Loss_eq hd hn hε (le_refl 1) (by omega) hP).2,
        Nat.cast_one, oscFreqL2Loss_one_eq hd hn hε]
    · rw [hQ_cast, (osc.worstDistL2Loss_eq hd hn hε (le_refl 1) (by omega) hP).2,
        Nat.cast_one, oscFreqL2Loss_one_eq hd hn hε, ← optimalDistL2KOne_def]
  · have hlim := osc.tendsto_sqrt_mul_worstFreqL1Loss hd hε (le_refl 1) (by omega) hP
    dsimp only at hlim
    rw [← hQ_cast, Nat.cast_one, oscFreqL2Loss_one_eq hd (le_refl 1) hε] at hlim
    simpa [← (sqrt_optimalFreqL2KOne_eq hd (le_refl 1) hε).1] using hlim
  · have hlim := osc.tendsto_sqrt_mul_worstDistL1Loss hd hε (le_refl 1) (by omega) hP
    dsimp only at hlim
    have hdist1 : oscFreqL2Loss d 1 ε 1 + (1 - 1 / (d : ℝ)) = optimalDistL2KOne d 1 ε := by
      rw [oscFreqL2Loss_one_eq hd (le_refl 1) hε, optimalDistL2KOne_def, Nat.cast_one, div_one]
    rw [← hQ_cast, Nat.cast_one, hdist1] at hlim
    rw [← (sqrt_optimalDistL2_eq hd (le_refl 1) hε).2, Nat.cast_one, one_mul]
    exact hlim

/-- Unified Proposition 1 (`usenix.tex:87-99`): piecewise universal finite-$n$ $L_2$ lower bounds
for unbiased estimators and unconditional asymptotic $L_1$ lower bounds across all
$\varepsilon$-LDP mechanisms and all arbitrary estimator sequences (with the repaired factor of $d$
inside the radical; $d \ge 2, n \ge 1, \varepsilon > 0$), together with exact `=` achievability
whenever $d \le e^\varepsilon + 1$ or $k^* = \frac{d}{e^\varepsilon + 1} \in \mathbb{N}$. -/
theorem proposition1_strict_l2_optimality (hd : 2 ≤ d) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    let optFreq := if Real.exp ε + 1 ≤ (d : ℝ) then optimalFreqL2Star d n ε
      else optimalFreqL2KOne d n ε
    let optDist := optFreq + (1 - 1 / (d : ℝ)) / (n : ℝ)
    (∀ (m : ℕ) (M : Fin d → Fin m → ℝ) (hM : IsLDPMechanism M ε)
      (est : (Fin n → Fin m) → Fin d → ℝ),
        IsUnbiasedFreqEst (isLDPMechanism_iff.mp hM).1 est →
          optFreq ≤ worstFreqL2Loss (isLDPMechanism_iff.mp hM).1 est) ∧
    (∀ (m : ℕ) (M : Fin d → Fin m → ℝ) (hM : IsLDPMechanism M ε)
      (est : (Fin n → Fin m) → Fin d → ℝ),
        IsUnbiasedDistEst (isLDPMechanism_iff.mp hM).1 n est →
          optDist ≤ worstDistL2Loss (isLDPMechanism_iff.mp hM).1 est) ∧
    (∀ (m : ℕ) (M : Fin d → Fin m → ℝ) (hM : IsLDPMechanism M ε)
      (est : (n' : ℕ) → (Fin n' → Fin m) → Fin d → ℝ),
        ENNReal.ofReal √(2 * (d : ℝ) * ((n : ℝ) * optDist) / Real.pi) ≤
          Filter.atTop.liminf fun n' : ℕ ↦
            ENNReal.ofReal (√(n' : ℝ) * worstDistL1Loss (isLDPMechanism_iff.mp hM).1 (est n'))) ∧
    (∀ (m : ℕ) (M : Fin d → Fin m → ℝ) (hM : IsLDPMechanism M ε)
      (est : (n' : ℕ) → (Fin n' → Fin m) → Fin d → ℝ),
        ENNReal.ofReal √(2 * (d : ℝ) * ((n : ℝ) * optFreq) / Real.pi) ≤
          Filter.atTop.liminf fun n' : ℕ ↦
            ENNReal.ofReal (√(n' : ℝ) * worstFreqL1Loss (isLDPMechanism_iff.mp hM).1 (est n'))) ∧
    (((d : ℝ) ≤ Real.exp ε + 1 ∨ ∃ k : ℕ, (k : ℝ) = (d : ℝ) / (Real.exp ε + 1)) →
      ∃ (m : ℕ) (M : Fin d → Fin m → ℝ) (hM : IsLDPMechanism M ε)
        (est : (n' : ℕ) → (Fin n' → Fin m) → Fin d → ℝ),
        let hP := (isLDPMechanism_iff.mp hM).1
        (∀ n', 1 ≤ n' → IsUnbiasedFreqEst hP (est n') ∧ IsUnbiasedDistEst hP n' (est n')) ∧
        worstFreqL2Loss (n := n) hP (est n) = optFreq ∧
        worstDistL2Loss (n := n) hP (est n) = optDist ∧
        Tendsto (fun n' : ℕ ↦ √(n' : ℝ) * worstFreqL1Loss (n := n') hP (est n')) atTop
          (𝓝 √(2 * (d : ℝ) * ((n : ℝ) * optFreq) / Real.pi)) ∧
        Tendsto (fun n' : ℕ ↦ √(n' : ℝ) * worstDistL1Loss (n := n') hP (est n')) atTop
          (𝓝 √(2 * (d : ℝ) * ((n : ℝ) * optDist) / Real.pi))) := by
  intro optFreq optDist
  have hexp_gt : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  by_cases hdom : Real.exp ε + 1 ≤ (d : ℝ)
  · have hoptF : optFreq = optimalFreqL2Star d n ε := by simp [optFreq, hdom]
    have hoptD : optDist = optimalDistL2Star d n ε := by
      simp [optDist, hoptF, optimalDistL2Star_def]
    rw [hoptF, hoptD]
    have hdisc : (Real.exp ε + 1) ^ 2 ≤ 4 * (d : ℝ) * Real.exp ε := by
      nlinarith [show 4 * (d : ℝ) * Real.exp ε - (Real.exp ε + 1) ^ 2 =
        4 * Real.exp ε * ((d : ℝ) - (Real.exp ε + 1)) +
          (Real.exp ε + 1) * (3 * Real.exp ε - 1) by ring]
    refine ⟨fun _ _ hM _ hunb ↦ optimalFreqL2Star_le_worstFreqL2Loss hd hn hε hM hunb,
      fun _ _ hM _ hunb ↦ optimalDistL2Star_le_worstDistL2Loss hd hn hε hM hunb,
      fun _ _ hM est ↦ universal_distL1Loss_asymptotic_lower_bound hd hn hε hM est,
      fun _ _ hM est ↦ universal_freqL1Loss_asymptotic_lower_bound hd hn hε hM est,
      fun hach ↦ ?_⟩
    obtain ⟨k, hk_star⟩ : ∃ k : ℕ, (k : ℝ) = (d : ℝ) / (Real.exp ε + 1) := by
      rcases hach with hd_le | hk
      · refine ⟨1, ?_⟩
        have hEq : (d : ℝ) = Real.exp ε + 1 := le_antisymm hd_le hdom
        rw [Nat.cast_one, hEq, div_self (by positivity)]
      · exact hk
    have hk1 : 1 ≤ k := by
      have : (1 : ℝ) ≤ (k : ℝ) := by
        rw [hk_star]; exact (one_le_div (by positivity : 0 < Real.exp ε + 1)).mpr hdom
      exact_mod_cast this
    have hkd : k < d := by
      have hlt : (k : ℝ) < (d : ℝ) := by
        rw [hk_star, div_lt_iff₀ (by positivity : 0 < Real.exp ε + 1)]
        have : (0 : ℝ) < d := by positivity
        nlinarith
      exact_mod_cast hlt
    obtain ⟨m, M, hM, est, _, _, hL2, hL1f, hL1d⟩ :=
      strict_optimality_kStar_achievable hd hε hk1 hkd hk_star
    refine ⟨m, M, hM, est, fun n' hn' ↦ ⟨(hL2 n' hn').1, (hL2 n' hn').2.1⟩,
      (hL2 n hn).2.2.1, (hL2 n hn).2.2.2, ?_, ?_⟩
    · rwa [(sqrt_optimalFreqL2Star_eq hd hn hε hdisc).1]
    · rwa [(sqrt_optimalDistL2_eq hd hn hε).1]
  · have hd_le : (d : ℝ) ≤ Real.exp ε + 1 := (not_le.mp hdom).le
    have hoptF : optFreq = optimalFreqL2KOne d n ε := by simp [optFreq, hdom]
    have hoptD : optDist = optimalDistL2KOne d n ε := by
      simp [optDist, hoptF, optimalDistL2KOne_def]
    rw [hoptF, hoptD]
    refine ⟨fun _ _ hM _ hunb ↦ optimalFreqL2KOne_le_worstFreqL2Loss hd hn hε hd_le hM hunb,
      fun _ _ hM _ hunb ↦ optimalDistL2KOne_le_worstDistL2Loss hd hn hε hd_le hM hunb,
      fun _ _ hM est ↦
        universal_distL1Loss_asymptotic_lower_bound_kOne hd hn hε hd_le hM est,
      fun _ _ hM est ↦
        universal_freqL1Loss_asymptotic_lower_bound_kOne hd hn hε hd_le hM est,
      fun _ ↦ ?_⟩
    have hach := strict_optimality_kOne_achievable (d := d) hd hε hd_le
    refine ⟨Nat.choose d 1, kernelOfMatrix (subsetSelectionMatrix d ε 1), hach.1,
      fun _ ↦ linearEstimator _, fun n' hn' ↦ ⟨(hach.2.1 n' hn').1, (hach.2.1 n' hn').2.1⟩,
      (hach.2.1 n hn).2.2.1, (hach.2.1 n hn).2.2.2, ?_, ?_⟩
    · rw [(sqrt_optimalFreqL2KOne_eq hd hn hε).1]; exact hach.2.2.2.1
    · rw [(sqrt_optimalDistL2_eq hd hn hε).2]; exact hach.2.2.2.2

end OSCAsymptoticL1AndAchievability

end Papers.arxiv_2603_11523
