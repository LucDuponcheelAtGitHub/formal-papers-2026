module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zak Sattar, "Geometric desingularisation of
the sharp-to-smooth travelling wave transition", arXiv:2608.23489 (v2),
https://arxiv.org/abs/2608.23489. Original paper copyright (c) 2026 Zak Sattar, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2608_23489.Defs
public import Papers.arxiv_2608_23489.PerturbedODE

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall

/-!
# Planar Phase-Space Region $\mathcal{R}$ and Forward Convergence to $Q^+$

Definition and forward invariance of the open trapping region
$$\mathcal{R} = \{(U, W) : 0 < U < 1,\ c_{\min} U^n < W < c_{\min}\}$$
under the perturbed desingularised flow `pertPhaseField2D n ε` for $\varepsilon > 0$, together with
componentwise derivative lemmas and the proof that every forward trajectory starting in
$\mathcal{R}$ converges to $Q^+ = (0, c_{\min})$ as $\xi \to +\infty$
(`arXiv:2608.23489v2`, Section 2.5, Proposition 12).

## Main declarations

- `Papers.arxiv_2608_23489.inRegionR`
- `Papers.arxiv_2608_23489.isOpen_inRegionR`
- `Papers.arxiv_2608_23489.inRegionR_forward_invariant`
- `Papers.arxiv_2608_23489.exists_forward_sol_inRegionR`
- `Papers.arxiv_2608_23489.tendsto_equilQPlus_of_forward_inRegionR`

## Source correspondence

- Section 2.5 (Proposition 12, proof of $\mathcal{R}$ invariance and $Q^+$ attractivity):
  `inRegionR`, `inRegionR_forward_invariant`, `exists_forward_sol_inRegionR`,
  `tendsto_equilQPlus_of_forward_inRegionR`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_23489

open Filter Metric Set
open scoped NNReal Topology

/-- The open trapping region $\mathcal{R} = \{(U, W) : 0 < U < 1,\ c_{\min} U^n < W < c_{\min}\}$
in $(U, W)$ phase space. -/
def inRegionR (n : ℕ) (p : ℝ × ℝ) : Prop :=
  0 < p.1 ∧ p.1 < 1 ∧ minWaveSpeed n * p.1 ^ n < p.2 ∧ p.2 < minWaveSpeed n

/-- Definitional unfolding of `inRegionR`. -/
theorem inRegionR_def (n : ℕ) (p : ℝ × ℝ) :
    inRegionR n p ↔ 0 < p.1 ∧ p.1 < 1 ∧ minWaveSpeed n * p.1 ^ n < p.2 ∧ p.2 < minWaveSpeed n :=
  Iff.rfl

/-- Simp expansion of `inRegionR`. -/
@[simp, grind =] theorem inRegionR_iff {n : ℕ} {p : ℝ × ℝ} :
    inRegionR n p ↔ 0 < p.1 ∧ p.1 < 1 ∧ minWaveSpeed n * p.1 ^ n < p.2 ∧ p.2 < minWaveSpeed n :=
  Iff.rfl

/-- The trapping region `{p | inRegionR n p}` is open in `ℝ × ℝ`. -/
theorem isOpen_inRegionR (n : ℕ) : IsOpen {p : ℝ × ℝ | inRegionR n p} := by
  have h1 : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {p : ℝ × ℝ | p.1 < 1} := isOpen_lt continuous_fst continuous_const
  have h3 : IsOpen {p : ℝ × ℝ | minWaveSpeed n * p.1 ^ n < p.2} :=
    isOpen_lt (continuous_const.mul (continuous_fst.pow n)) continuous_snd
  have h4 : IsOpen {p : ℝ × ℝ | p.2 < minWaveSpeed n} :=
    isOpen_lt continuous_snd continuous_const
  rw [show {p : ℝ × ℝ | inRegionR n p} =
      {p | 0 < p.1} ∩ ({p | p.1 < 1} ∩
        ({p | minWaveSpeed n * p.1 ^ n < p.2} ∩ {p | p.2 < minWaveSpeed n})) from by
    ext p; simp [inRegionR]]
  exact h1.inter (h2.inter (h3.inter h4))

/-- Every point of `inRegionR n` lies inside the closed ball of radius
`(4 + 2 * minWaveSpeed n) / 2` around the origin. -/
theorem inRegionR_subset_closedBall (n : ℕ) {p : ℝ × ℝ} (hp : inRegionR n p) :
    p ∈ closedBall (0 : ℝ × ℝ) ((4 + 2 * minWaveSpeed n) / 2) := by
  rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  have hc : 0 < minWaveSpeed n := minWaveSpeed_pos n
  have hw0 : 0 ≤ p.2 :=
    le_trans (mul_nonneg hc.le (pow_nonneg hp.1.le n)) hp.2.2.1.le
  rw [Real.norm_of_nonneg hp.1.le, Real.norm_of_nonneg hw0]
  exact ⟨by linarith [hp.2.1], by linarith [hp.2.2.2]⟩

private lemma pertPhaseField2D_lower_boundary_formula {n : ℕ} (hn : 1 ≤ n) (ε U W : ℝ) :
    (pertPhaseField2D n ε (U, W)).2 -
      (n : ℝ) * minWaveSpeed n * U ^ (n - 1) * (pertPhaseField2D n ε (U, W)).1 =
    ε * minWaveSpeed n * (1 - U ^ n) -
      (W - minWaveSpeed n * U ^ n) *
        ((2 + (n : ℝ)) * minWaveSpeed n * U ^ n - minWaveSpeed n + ε +
          (W - minWaveSpeed n * U ^ n)) := by
  have hpow : U ^ (n - 1) * U = U ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
  have hsq := one_add_mul_minWaveSpeed_sq n
  rw [pertPhaseField2D_def]
  calc
    minWaveSpeed n * ε + (minWaveSpeed n - ε) * W - W ^ 2 - U ^ n * (1 - U ^ n) -
        (n : ℝ) * minWaveSpeed n * U ^ (n - 1) * (U * (W - minWaveSpeed n))
        = minWaveSpeed n * ε + (minWaveSpeed n - ε) * W - W ^ 2 - U ^ n * (1 - U ^ n) -
            (n : ℝ) * minWaveSpeed n * (U ^ (n - 1) * U) * (W - minWaveSpeed n) := by ring
    _ = minWaveSpeed n * ε + (minWaveSpeed n - ε) * W - W ^ 2 - U ^ n * (1 - U ^ n) -
          (n : ℝ) * minWaveSpeed n * U ^ n * (W - minWaveSpeed n) := by rw [hpow]
    _ = ε * minWaveSpeed n * (1 - U ^ n) -
          (W - minWaveSpeed n * U ^ n) *
            ((2 + (n : ℝ)) * minWaveSpeed n * U ^ n - minWaveSpeed n + ε +
              (W - minWaveSpeed n * U ^ n)) +
          U ^ n * (1 - U ^ n) * ((1 + (n : ℝ)) * minWaveSpeed n ^ 2 - 1) := by ring
    _ = ε * minWaveSpeed n * (1 - U ^ n) -
          (W - minWaveSpeed n * U ^ n) *
            ((2 + (n : ℝ)) * minWaveSpeed n * U ^ n - minWaveSpeed n + ε +
              (W - minWaveSpeed n * U ^ n)) := by rw [hsq]; ring

/-- First-component derivative along an integral curve of `pertPhaseField2D n ε`. -/
theorem hasDerivAt_fst_pertPhaseField2D {n : ℕ} {ε : ℝ} {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (hγ : HasDerivAt γ (pertPhaseField2D n ε (γ t)) t) :
    HasDerivAt (fun s ↦ (γ s).1) ((γ t).1 * ((γ t).2 - minWaveSpeed n)) t := by
  simpa [pertPhaseField2D_def] using hγ.hasFDerivAt.fst.hasDerivAt

/-- Second-component derivative along an integral curve of `pertPhaseField2D n ε`. -/
theorem hasDerivAt_snd_pertPhaseField2D {n : ℕ} {ε : ℝ} {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (hγ : HasDerivAt γ (pertPhaseField2D n ε (γ t)) t) :
    HasDerivAt (fun s ↦ (γ s).2)
      ((minWaveSpeed n - (γ t).2) * ((γ t).2 + ε) - (γ t).1 ^ n * (1 - (γ t).1 ^ n)) t := by
  convert hγ.hasFDerivAt.snd.hasDerivAt using 1
  simp; ring

/-- Derivative of `1 - U(t)` along an integral curve of `pertPhaseField2D n ε`. -/
theorem hasDerivAt_one_sub_fst_pertPhaseField2D {n : ℕ} {ε : ℝ} {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (hγ : HasDerivAt γ (pertPhaseField2D n ε (γ t)) t) :
    HasDerivAt (fun s ↦ 1 - (γ s).1)
      ((γ t).1 * (minWaveSpeed n - (γ t).2)) t := by
  refine ((hasDerivAt_fst_pertPhaseField2D hγ).const_sub 1).congr_deriv ?_
  ring

/-- Derivative of `c_min - W(t)` along an integral curve of `pertPhaseField2D n ε`. -/
theorem hasDerivAt_minWaveSpeed_sub_snd_pertPhaseField2D {n : ℕ} {ε : ℝ} {γ : ℝ → ℝ × ℝ}
    {t : ℝ} (hγ : HasDerivAt γ (pertPhaseField2D n ε (γ t)) t) :
    HasDerivAt (fun s ↦ minWaveSpeed n - (γ s).2)
      (-(minWaveSpeed n - (γ t).2) * ((γ t).2 + ε) +
        (γ t).1 ^ n * (1 - (γ t).1 ^ n)) t := by
  refine ((hasDerivAt_snd_pertPhaseField2D hγ).const_sub (minWaveSpeed n)).congr_deriv ?_
  ring

/-- First-component `HasDerivWithinAt` along a trajectory of `pertPhaseField2D n ε`. -/
theorem hasDerivWithinAt_fst_pertPhaseField2D {n : ℕ} {ε : ℝ} {γ : ℝ → ℝ × ℝ}
    {s : Set ℝ} {t : ℝ} (hγ : HasDerivWithinAt γ (pertPhaseField2D n ε (γ t)) s t) :
    HasDerivWithinAt (fun τ ↦ (γ τ).1) ((γ t).1 * ((γ t).2 - minWaveSpeed n)) s t := by
  simpa [pertPhaseField2D_def] using hγ.hasFDerivWithinAt.fst.hasDerivWithinAt

/-- Second-component `HasDerivWithinAt` along a trajectory of `pertPhaseField2D n ε`. -/
theorem hasDerivWithinAt_snd_pertPhaseField2D {n : ℕ} {ε : ℝ} {γ : ℝ → ℝ × ℝ}
    {s : Set ℝ} {t : ℝ} (hγ : HasDerivWithinAt γ (pertPhaseField2D n ε (γ t)) s t) :
    HasDerivWithinAt (fun τ ↦ (γ τ).2)
      ((minWaveSpeed n - (γ t).2) * ((γ t).2 + ε) - (γ t).1 ^ n * (1 - (γ t).1 ^ n)) s t := by
  convert hγ.hasFDerivWithinAt.snd.hasDerivWithinAt using 1
  simp; ring

/-- Positivity of `U(t)` on `[t₀, t₁]` for any trajectory of `pertPhaseField2D n ε` with
`0 < U(t₀)`. -/
theorem fst_pos_of_integralCurve_Icc {n : ℕ} {ε t₀ t₁ : ℝ}
    {γ : ℝ → ℝ × ℝ} (h0 : 0 < (γ t₀).1)
    (hd : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt γ (pertPhaseField2D n ε (γ t)) (Icc t₀ t₁) t) :
    ∀ t ∈ Icc t₀ t₁, 0 < (γ t).1 := by
  have hcont : ContinuousOn (fun t ↦ (γ t).1) (Icc t₀ t₁) := fun t ht' ↦
    (hasDerivWithinAt_fst_pertPhaseField2D (hd t ht')).continuousWithinAt
  have hW_cont : ContinuousOn (fun t ↦ (γ t).2 - minWaveSpeed n) (Icc t₀ t₁) :=
    ContinuousOn.sub
      (fun t ht' ↦ (hasDerivWithinAt_snd_pertPhaseField2D (hd t ht')).continuousWithinAt)
      continuousOn_const
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hW_cont
  let K : ℝ := max B 0
  have hzero_imp : ∀ t ∈ Icc t₀ t₁, (γ t).1 = 0 → (γ t₀).1 = 0 := by
    intro t ht hUt
    let g : ℝ → ℝ := fun s ↦ (γ (t - s)).1
    have hmap : MapsTo (fun s : ℝ ↦ t - s) (Icc 0 (t - t₀)) (Icc t₀ t₁) := fun s hs ↦
      ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
    have hg_deriv : ∀ s ∈ Icc 0 (t - t₀),
        HasDerivWithinAt g (-((γ (t - s)).1 * ((γ (t - s)).2 - minWaveSpeed n)))
          (Icc 0 (t - t₀)) s := by
      intro s hs
      have h1 := (hasDerivWithinAt_fst_pertPhaseField2D (hd (t - s) (hmap hs))).scomp s
        ((hasDerivAt_id s).const_sub t).hasDerivWithinAt hmap
      simpa [g, Function.comp_def] using h1
    have hg_zero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := K)
      (fun s hs ↦ (hg_deriv s hs).continuousWithinAt)
      (fun s hs ↦ hasDerivWithinAt_Ici_of_Icc hs (hg_deriv s (Ico_subset_Icc_self hs)))
      (by simp [g, hUt])
      (fun s hs ↦ by
        rw [norm_neg, norm_mul]
        calc
          ‖(γ (t - s)).1‖ * ‖(γ (t - s)).2 - minWaveSpeed n‖
              ≤ ‖g s‖ * K := mul_le_mul_of_nonneg_left
                ((hB (t - s) (hmap (Ico_subset_Icc_self hs))).trans (le_max_left B 0))
                (norm_nonneg _)
          _ = K * ‖g s‖ := mul_comm _ _)
      (t - t₀) ⟨sub_nonneg.mpr ht.1, le_rfl⟩
    simpa [g] using hg_zero
  intro t ht
  by_contra hle
  push Not at hle
  obtain ⟨tStar, htStar_mem, htStar_eq⟩ := intermediate_value_Icc' ht.1
    (hcont.mono (Icc_subset_Icc_right ht.2)) ⟨hle, h0.le⟩
  exact h0.ne' (hzero_imp tStar ⟨htStar_mem.1, htStar_mem.2.trans ht.2⟩ htStar_eq)

/-- Forward invariance of `inRegionR n` for `pertPhaseField2D n ε` when `ε > 0` and `n ≥ 1`. -/
theorem inRegionR_forward_invariant {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {t₁ : ℝ} {γ : ℝ → ℝ × ℝ} (h0 : inRegionR n (γ 0))
    (hd : ∀ t ∈ Icc 0 t₁, HasDerivWithinAt γ (pertPhaseField2D n ε (γ t)) (Icc 0 t₁) t) :
    ∀ t ∈ Icc 0 t₁, inRegionR n (γ t) := by
  have hc : 0 < minWaveSpeed n := minWaveSpeed_pos n
  have hγ_cont : ContinuousOn γ (Icc 0 t₁) := fun t ht ↦ (hd t ht).continuousWithinAt
  have hU_pos : ∀ t ∈ Icc 0 t₁, 0 < (γ t).1 :=
    fst_pos_of_integralCurve_Icc h0.1 hd
  by_contra hnot
  push Not at hnot
  let A : Set ℝ := Icc 0 t₁ ∩ γ ⁻¹' {p : ℝ × ℝ | ¬ inRegionR n p}
  have hA_closed : IsClosed A :=
    hγ_cont.preimage_isClosed_of_isClosed isClosed_Icc (isOpen_inRegionR n).isClosed_compl
  obtain ⟨t₂, ht₂_mem, ht₂_not⟩ := hnot
  let tStar : ℝ := sInf A
  have htStar_mem : tStar ∈ A :=
    hA_closed.csInf_mem ⟨t₂, ht₂_mem, ht₂_not⟩ (bddBelow_Icc.mono inter_subset_left)
  have htStar_pos : 0 < tStar := lt_of_le_of_ne htStar_mem.1.1 fun heq ↦ by
    rw [← heq] at htStar_mem; exact htStar_mem.2 h0
  have hbefore : ∀ t ∈ Ico 0 tStar, inRegionR n (γ t) := by
    intro t ht
    by_contra hbad
    exact notMem_of_lt_csInf ht.2 (bddBelow_Icc.mono inter_subset_left)
      ⟨⟨ht.1, ht.2.le.trans htStar_mem.1.2⟩, hbad⟩
  let seq : ℕ → ℝ := fun k ↦ tStar - tStar / ((k : ℝ) + 2)
  have hseq_mem : ∀ k : ℕ, seq k ∈ Ioo 0 tStar := fun k ↦ by
    have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hdiv_pos : 0 < tStar / ((k : ℝ) + 2) := div_pos htStar_pos (by positivity)
    have hdiv_lt : tStar / ((k : ℝ) + 2) < tStar := div_lt_self htStar_pos hk
    exact ⟨by dsimp only [seq]; linarith, by dsimp only [seq]; linarith⟩
  have hseq_lim : Tendsto seq atTop (𝓝 tStar) := by
    have hdiv_lim : Tendsto (fun k : ℕ ↦ tStar / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    simpa [seq] using tendsto_const_nhds.sub hdiv_lim
  have hγ_seq_lim : Tendsto (fun k ↦ γ (seq k)) atTop (𝓝 (γ tStar)) := by
    refine (hγ_cont tStar htStar_mem.1).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hseq_lim, ?_⟩)
    exact Filter.Eventually.of_forall fun k ↦
      ⟨(hseq_mem k).1.le, (hseq_mem k).2.le.trans htStar_mem.1.2⟩
  have hU_le_one : (γ tStar).1 ≤ 1 := le_of_tendsto'
    ((continuous_fst.tendsto (γ tStar)).comp hγ_seq_lim)
    fun k ↦ (hbefore (seq k) (Ioo_subset_Ico_self (hseq_mem k))).2.1.le
  have hW_ge_low : minWaveSpeed n * (γ tStar).1 ^ n ≤ (γ tStar).2 := by
    have h1 : Tendsto (fun k ↦ minWaveSpeed n * (γ (seq k)).1 ^ n) atTop
        (𝓝 (minWaveSpeed n * (γ tStar).1 ^ n)) :=
      tendsto_const_nhds.mul (((continuous_fst.tendsto (γ tStar)).comp hγ_seq_lim).pow n)
    have h2 : Tendsto (fun k ↦ (γ (seq k)).2) atTop (𝓝 (γ tStar).2) :=
      (continuous_snd.tendsto (γ tStar)).comp hγ_seq_lim
    exact le_of_tendsto_of_tendsto' h1 h2 fun k ↦
      (hbefore (seq k) (Ioo_subset_Ico_self (hseq_mem k))).2.2.1.le
  have hW_le_top : (γ tStar).2 ≤ minWaveSpeed n := le_of_tendsto'
    ((continuous_snd.tendsto (γ tStar)).comp hγ_seq_lim)
    fun k ↦ (hbefore (seq k) (Ioo_subset_Ico_self (hseq_mem k))).2.2.2.le
  have hU_tStar_pos : 0 < (γ tStar).1 := hU_pos tStar htStar_mem.1
  have hU_lt_one : (γ tStar).1 < 1 := by
    refine lt_of_le_of_ne hU_le_one fun hU1 ↦ ?_
    have hU_anti_all : ∀ k : ℕ, (γ (seq k)).1 ≤ (γ 0).1 := fun k ↦ by
      have hsub_k : Icc 0 (seq k) ⊆ Icc 0 t₁ :=
        Icc_subset_Icc_right ((hseq_mem k).2.le.trans htStar_mem.1.2)
      have hU_anti_k : AntitoneOn (fun t ↦ (γ t).1) (Icc 0 (seq k)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (seq k))
          (hγ_cont.fst.mono hsub_k) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
        · rw [interior_Icc] at ht
          exact ((hasDerivWithinAt_fst_pertPhaseField2D
            (hd t (hsub_k (Ioo_subset_Icc_self ht)))).mono
            (interior_subset.trans hsub_k)).differentiableWithinAt
        · rw [interior_Icc] at ht
          have ht_mem : t ∈ Icc 0 t₁ := hsub_k (Ioo_subset_Icc_self ht)
          have hnhds : Icc 0 t₁ ∈ 𝓝 t := Icc_mem_nhds ht.1
            (lt_of_lt_of_le (lt_trans ht.2 (hseq_mem k).2) htStar_mem.1.2)
          rw [((hasDerivWithinAt_fst_pertPhaseField2D (hd t ht_mem)).hasDerivAt hnhds).deriv]
          have hR_t := hbefore t ⟨ht.1.le, lt_trans ht.2 (hseq_mem k).2⟩
          exact mul_nonpos_of_nonneg_of_nonpos hR_t.1.le (sub_nonpos.mpr hR_t.2.2.2.le)
      exact hU_anti_k ⟨le_rfl, (hseq_mem k).1.le⟩ ⟨(hseq_mem k).1.le, le_rfl⟩ (hseq_mem k).1.le
    have hlim_le : (γ tStar).1 ≤ (γ 0).1 :=
      le_of_tendsto' ((continuous_fst.tendsto (γ tStar)).comp hγ_seq_lim) hU_anti_all
    linarith [h0.2.1]
  have hUn_pos : 0 < (γ tStar).1 ^ n := pow_pos hU_tStar_pos n
  have hUn_lt_one : (γ tStar).1 ^ n < 1 := pow_lt_one₀ hU_tStar_pos.le hU_lt_one (by omega)
  have hW_lt_top : (γ tStar).2 < minWaveSpeed n := by
    refine lt_of_le_of_ne hW_le_top fun hW_eq ↦ ?_
    have hdW := hasDerivWithinAt_snd_pertPhaseField2D (hd tStar htStar_mem.1)
    rw [hW_eq, sub_self, zero_mul, zero_sub] at hdW
    have hsl : Tendsto (slope (fun t ↦ (γ t).2) tStar) (𝓝[Icc 0 t₁ \ {tStar}] tStar)
        (𝓝 (-((γ tStar).1 ^ n * (1 - (γ tStar).1 ^ n)))) :=
      hasDerivWithinAt_iff_tendsto_slope.mp hdW
    have hev_neg := hsl.eventually (gt_mem_nhds
      (neg_lt_zero.mpr (mul_pos hUn_pos (sub_pos.mpr hUn_lt_one))))
    have hseq_nhds : Tendsto seq atTop (𝓝[Icc 0 t₁ \ {tStar}] tStar) :=
      tendsto_nhdsWithin_iff.mpr ⟨hseq_lim, Filter.Eventually.of_forall fun k ↦
        ⟨⟨(hseq_mem k).1.le, (hseq_mem k).2.le.trans htStar_mem.1.2⟩, (hseq_mem k).2.ne⟩⟩
    obtain ⟨k, hk⟩ := (hseq_nhds.eventually hev_neg).exists
    rw [slope_def_field, hW_eq, div_neg_iff] at hk
    have hsub_neg : seq k - tStar < 0 := sub_neg.mpr (hseq_mem k).2
    have hW_gt : minWaveSpeed n < (γ (seq k)).2 := by
      rcases hk with ⟨hnum, hden⟩ | ⟨_, hden⟩
      · linarith
      · linarith
    linarith [(hbefore (seq k) (Ioo_subset_Ico_self (hseq_mem k))).2.2.2]
  have hW_gt_low : minWaveSpeed n * (γ tStar).1 ^ n < (γ tStar).2 := by
    refine lt_of_le_of_ne hW_ge_low fun hW_eq ↦ ?_
    let Ψ : ℝ → ℝ := fun t ↦ (γ t).2 - minWaveSpeed n * (γ t).1 ^ n
    have hΨ_deriv : ∀ t ∈ Icc 0 t₁, HasDerivWithinAt Ψ
        ((pertPhaseField2D n ε (γ t)).2 -
          (n : ℝ) * minWaveSpeed n * (γ t).1 ^ (n - 1) * (pertPhaseField2D n ε (γ t)).1)
        (Icc 0 t₁) t := by
      intro t ht
      have h1 := hasDerivWithinAt_snd_pertPhaseField2D (hd t ht)
      have h2 := hasDerivWithinAt_fst_pertPhaseField2D (hd t ht)
      rw [pertPhaseField2D_def, pertPhaseField2D_drift_factor]
      exact (h1.sub ((h2.fun_pow n).const_mul (minWaveSpeed n))).congr_deriv (by ring)
    have hdΨ := hΨ_deriv tStar htStar_mem.1
    rw [pertPhaseField2D_lower_boundary_formula hn, ← hW_eq, sub_self, zero_mul, sub_zero] at hdΨ
    have hsl : Tendsto (slope Ψ tStar) (𝓝[Icc 0 t₁ \ {tStar}] tStar)
        (𝓝 (ε * minWaveSpeed n * (1 - (γ tStar).1 ^ n))) :=
      hasDerivWithinAt_iff_tendsto_slope.mp hdΨ
    have hev_pos := hsl.eventually (lt_mem_nhds
      (mul_pos (mul_pos hε hc) (sub_pos.mpr hUn_lt_one)))
    have hseq_nhds : Tendsto seq atTop (𝓝[Icc 0 t₁ \ {tStar}] tStar) :=
      tendsto_nhdsWithin_iff.mpr ⟨hseq_lim, Filter.Eventually.of_forall fun k ↦
        ⟨⟨(hseq_mem k).1.le, (hseq_mem k).2.le.trans htStar_mem.1.2⟩, (hseq_mem k).2.ne⟩⟩
    obtain ⟨k, hk⟩ := (hseq_nhds.eventually hev_pos).exists
    rw [slope_def_field, show Ψ tStar = 0 by dsimp only [Ψ]; linarith, sub_zero, div_pos_iff] at hk
    have hsub_neg : seq k - tStar < 0 := sub_neg.mpr (hseq_mem k).2
    have hΨ_neg : Ψ (seq k) < 0 := by
      rcases hk with ⟨_, hden⟩ | ⟨hnum, _⟩
      · linarith
      · exact hnum
    dsimp only [Ψ] at hΨ_neg
    linarith [(hbefore (seq k) (Ioo_subset_Ico_self (hseq_mem k))).2.2.1]
  exact htStar_mem.2 ⟨hU_tStar_pos, hU_lt_one, hW_gt_low, hW_lt_top⟩

/-- Global forward existence on `[0, ∞)` for any initial point `p` in `inRegionR n`. -/
theorem exists_forward_sol_inRegionR {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {p : ℝ × ℝ} (hp : inRegionR n p) :
    ∃ γ : ℝ → ℝ × ℝ, γ 0 = p ∧ (∀ ξ : ℝ, 0 ≤ ξ → inRegionR n (γ ξ)) ∧
      (∀ ξ : ℝ, 0 ≤ ξ → HasDerivWithinAt γ (pertPhaseField2D n ε (γ ξ)) (Ici 0) ξ) ∧
      IsIntegralCurveOn γ (fun _ ↦ pertPhaseField2D n ε) (Ioi 0) := by
  let R : ℝ := 4 + 2 * minWaveSpeed n
  have hR : 0 < R := by dsimp only [R]; linarith [minWaveSpeed_pos n]
  obtain ⟨L, K, hb, hl⟩ := exists_bound_lipschitz_pertPhaseField2D n ε R
  exact exists_forward_sol_of_invariant (S := {q : ℝ × ℝ | inRegionR n q}) hR
    (contDiff_pertPhaseField2D n ε).continuous.continuousOn
    hb hl (fun _ hq ↦ inRegionR_subset_closedBall n hq)
    (fun _ _ _ h0 _ _ hd t ht ↦ inRegionR_forward_invariant hn hε h0 hd t ht) hp

private lemma eventually_neg_of_drift {g g' : ℝ → ℝ} {a B m : ℝ} (ha : 1 ≤ a) (hm : 0 < m)
    (hg_deriv : ∀ t : ℝ, 0 < t → HasDerivAt g (g' t) t)
    (hg_bdd : ∀ t : ℝ, a ≤ t → B ≤ g t)
    (hg_drift : ∀ t : ℝ, a ≤ t → 0 ≤ g t → g' t ≤ -m) :
    ∃ t₀ : ℝ, a ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t → g t < 0 := by
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hmvt_le : ∀ {x y : ℝ}, a ≤ x → x ≤ y →
      (∀ t ∈ Icc x y, 0 ≤ g t) → g y - g x ≤ -m * (y - x) := by
    intro x y hx hxy hnonneg
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope g hlt
        (fun t ht ↦ (hg_deriv t (lt_of_lt_of_le ha_pos
          (hx.trans ht.1))).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hg_deriv t (lt_of_lt_of_le ha_pos
          (hx.trans ht.1.le))).differentiableAt.differentiableWithinAt)
      have hc_eq' := hc_eq.symm
      rw [(hg_deriv c (lt_of_lt_of_le ha_pos (hx.trans hc_mem.1.le))).deriv,
        div_eq_iff (sub_ne_zero.mpr hlt.ne')] at hc_eq'
      have h1 : g' c ≤ -m := hg_drift c (hx.trans hc_mem.1.le)
        (hnonneg c (Ioo_subset_Icc_self hc_mem))
      nlinarith [sub_pos.mpr hlt]
  have hex_neg : ∃ t₀ : ℝ, a ≤ t₀ ∧ g t₀ < 0 := by
    by_contra hall
    push Not at hall
    let T : ℝ := a + (g a - B + 1) / m
    have ha_le_T : a ≤ T := by
      dsimp only [T]
      have hga : 0 ≤ g a := hall a le_rfl
      linarith [show 0 < (g a - B + 1) / m from div_pos (by linarith [hg_bdd a le_rfl]) hm]
    have hdrop := hmvt_le le_rfl ha_le_T (fun t ht ↦ hall t ht.1)
    have hcalc : -m * (T - a) = -(g a - B + 1) := by dsimp only [T]; field_simp; ring
    linarith [hg_bdd T ha_le_T]
  obtain ⟨t₀, ht₀_ge, ht₀_neg⟩ := hex_neg
  refine ⟨t₀, ht₀_ge, fun t ht ↦ ?_⟩
  by_contra hge
  push Not at hge
  have hex_pos : ∃ t₁ : ℝ, t₀ ≤ t₁ ∧ 0 < g t₁ := by
    rcases lt_or_eq_of_le hge with hgt | hgt_eq
    · exact ⟨t, ht, hgt⟩
    · have ht_ne : t₀ ≠ t := fun h ↦ by linarith [h ▸ ht₀_neg]
      have ht₀_lt_t : t₀ < t := lt_of_le_of_ne ht ht_ne
      have ht_pos : 0 < t := lt_of_lt_of_le ha_pos (ht₀_ge.trans ht)
      have hgt_deriv : g' t ≤ -m := hg_drift t (ht₀_ge.trans ht) hge
      have hsl := (hasDerivAt_iff_tendsto_slope.mp (hg_deriv t ht_pos)).eventually
        (gt_mem_nhds (by linarith : g' t < 0))
      obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhdsWithin_iff.mp hsl
      let t₁ : ℝ := t - min (r / 2) ((t - t₀) / 2)
      have hd_pos : 0 < min (r / 2) ((t - t₀) / 2) :=
        lt_min (half_pos hr_pos) (half_pos (sub_pos.mpr ht₀_lt_t))
      have ht₁_mem : t₁ ∈ Metric.ball t r ∩ {t}ᶜ := by
        refine ⟨?_, ne_of_lt (by dsimp only [t₁]; linarith)⟩
        rw [Metric.mem_ball, Real.dist_eq]
        have : min (r / 2) ((t - t₀) / 2) ≤ r / 2 := min_le_left _ _
        rw [abs_of_neg (by dsimp only [t₁]; linarith)]
        dsimp only [t₁]; linarith
      have hsl_neg : slope g t t₁ < 0 := hr ht₁_mem
      rw [slope_def_field, div_neg_iff] at hsl_neg
      rcases hsl_neg with ⟨hnum, _⟩ | ⟨_, hden⟩
      · refine ⟨t₁, ?_, by linarith⟩
        have : min (r / 2) ((t - t₀) / 2) ≤ (t - t₀) / 2 := min_le_right _ _
        dsimp only [t₁]; linarith
      · exfalso; dsimp only [t₁] at hden; linarith
  obtain ⟨t₁, ht₁_ge, ht₁_pos⟩ := hex_pos
  let S : Set ℝ := Icc t₀ t₁ ∩ g ⁻¹' Iic 0
  have hg_cont : ContinuousOn g (Icc t₀ t₁) := fun s hs ↦
    (hg_deriv s (lt_of_lt_of_le ha_pos (ht₀_ge.trans hs.1))).continuousAt.continuousWithinAt
  have hS_closed : IsClosed S := hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let tStar : ℝ := sSup S
  have htStar_mem : tStar ∈ S :=
    hS_closed.csSup_mem ⟨t₀, ⟨le_rfl, ht₁_ge⟩, ht₀_neg.le⟩ (bddAbove_Icc.mono inter_subset_left)
  have htStar_lt : tStar < t₁ := lt_of_le_of_ne htStar_mem.1.2 fun heq ↦ by
    rw [heq] at htStar_mem
    have hgt_le : g t₁ ≤ 0 := htStar_mem.2
    linarith
  have hnonneg_right : ∀ s ∈ Icc tStar t₁, 0 ≤ g s := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · by_contra hlt_0
      push Not at hlt_0
      have htStar_pos : 0 < tStar := lt_of_lt_of_le ha_pos (ht₀_ge.trans htStar_mem.1.1)
      obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp
        ((hg_deriv tStar htStar_pos).continuousAt.eventually (gt_mem_nhds hlt_0))
      let s' : ℝ := tStar + min (r / 2) ((t₁ - tStar) / 2)
      have hs'_pos : 0 < min (r / 2) ((t₁ - tStar) / 2) :=
        lt_min (half_pos hr_pos) (half_pos (sub_pos.mpr htStar_lt))
      have hs'_mem : s' ∈ S := ⟨⟨htStar_mem.1.1.trans (by dsimp only [s']; linarith),
        by dsimp only [s']; linarith [min_le_right (r / 2) ((t₁ - tStar) / 2),
          half_lt_self (sub_pos.mpr htStar_lt)]⟩,
        by
          have hball : s' ∈ Metric.ball tStar r := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by dsimp only [s']; linarith)]
            dsimp only [s']
            linarith [min_le_left (r / 2) ((t₁ - tStar) / 2), half_lt_self hr_pos]
          exact le_of_lt (hr hball)⟩
      have : s' ≤ tStar := le_csSup (bddAbove_Icc.mono inter_subset_left) hs'_mem
      dsimp only [s'] at this; linarith
    · by_contra hlt_0
      push Not at hlt_0
      have : s ≤ tStar := le_csSup (bddAbove_Icc.mono inter_subset_left)
        ⟨⟨htStar_mem.1.1.trans hs.1, hs.2⟩, hlt_0.le⟩
      linarith
  have hdrop := hmvt_le (ht₀_ge.trans htStar_mem.1.1) htStar_lt.le hnonneg_right
  have : -m * (t₁ - tStar) < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr hm) (sub_pos.mpr htStar_lt)
  have htStar_le : g tStar ≤ 0 := htStar_mem.2
  linarith

/-- Every forward integral curve of `pertPhaseField2D n ε` (`ε > 0`, `n ≥ 1`) remaining inside
`inRegionR n` converges to `equilQPlus n = (0, minWaveSpeed n)` as `ξ → +∞`. -/
theorem tendsto_equilQPlus_of_forward_inRegionR {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {γ : ℝ → ℝ × ℝ} (hR : ∀ ξ : ℝ, 0 ≤ ξ → inRegionR n (γ ξ))
    (hic : IsIntegralCurveOn γ (fun _ ↦ pertPhaseField2D n ε) (Ioi 0)) :
    Tendsto γ atTop (𝓝 (equilQPlus n)) := by
  have hc : 0 < minWaveSpeed n := minWaveSpeed_pos n
  have hU_deriv : ∀ ξ : ℝ, 0 < ξ →
      HasDerivAt (fun s ↦ (γ s).1) ((γ ξ).1 * ((γ ξ).2 - minWaveSpeed n)) ξ := fun ξ hξ ↦
    hasDerivAt_fst_pertPhaseField2D ((hic ξ hξ).hasDerivAt (Ioi_mem_nhds hξ))
  have hW_deriv : ∀ ξ : ℝ, 0 < ξ → HasDerivAt (fun s ↦ (γ s).2)
      ((minWaveSpeed n - (γ ξ).2) * ((γ ξ).2 + ε) - (γ ξ).1 ^ n * (1 - (γ ξ).1 ^ n)) ξ :=
    fun ξ hξ ↦ hasDerivAt_snd_pertPhaseField2D ((hic ξ hξ).hasDerivAt (Ioi_mem_nhds hξ))
  have hU_anti : StrictAntiOn (fun ξ ↦ (γ ξ).1) (Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun ξ (hξ : 0 < ξ) ↦ (hU_deriv ξ hξ).continuousAt.continuousWithinAt) (fun ξ hξ ↦ ?_)
    rw [interior_Ioi] at hξ
    rw [(hU_deriv ξ hξ).deriv]
    exact mul_neg_of_pos_of_neg (hR ξ hξ.le).1 (sub_neg.mpr (hR ξ hξ.le).2.2.2)
  let S_U : Set ℝ := (fun ξ ↦ (γ ξ).1) '' Ioi 0
  have hS_U_ne : S_U.Nonempty := ⟨(γ 1).1, 1, zero_lt_one, rfl⟩
  have hS_U_bdd : BddBelow S_U := ⟨0, by rintro _ ⟨ξ, hξ, rfl⟩; exact (hR ξ hξ.le).1.le⟩
  let U_inf : ℝ := sInf S_U
  have hU_inf_nonneg : 0 ≤ U_inf :=
    le_csInf hS_U_ne (by rintro _ ⟨ξ, hξ, rfl⟩; exact (hR ξ hξ.le).1.le)
  have hU_ge_inf : ∀ ξ : ℝ, 0 < ξ → U_inf ≤ (γ ξ).1 := fun ξ hξ ↦
    csInf_le hS_U_bdd ⟨ξ, hξ, rfl⟩
  have hU_tendsto_inf : Tendsto (fun ξ ↦ (γ ξ).1) atTop (𝓝 U_inf) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨_, ⟨ξ₀, hξ₀_pos, rfl⟩, hξ₀_lt⟩ :=
      exists_lt_of_csInf_lt hS_U_ne (by linarith : U_inf < U_inf + δ)
    refine ⟨ξ₀, fun ξ hξ ↦ ?_⟩
    have hξ_pos : 0 < ξ := lt_of_lt_of_le hξ₀_pos hξ
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hU_ge_inf ξ hξ_pos))]
    linarith [hU_anti.antitoneOn hξ₀_pos hξ_pos hξ]
  have hU_inf_zero : U_inf = 0 := by
    by_contra hne
    have hpos : 0 < U_inf := lt_of_le_of_ne hU_inf_nonneg (Ne.symm hne)
    have h1_sub_pos : 0 < 1 - (γ 1).1 ^ n :=
      sub_pos.mpr (pow_lt_one₀ (hR 1 zero_le_one).1.le (hR 1 zero_le_one).2.1 (by omega))
    let δ_W : ℝ := (U_inf ^ n * (1 - (γ 1).1 ^ n)) / (2 * (minWaveSpeed n + ε))
    have hδ_W_pos : 0 < δ_W := div_pos (mul_pos (pow_pos hpos n) h1_sub_pos) (by positivity)
    obtain ⟨ξ₀, hξ₀_ge1, hW_far⟩ := eventually_neg_of_drift
      (g := fun ξ ↦ (γ ξ).2 - (minWaveSpeed n - δ_W))
      (g' := fun ξ ↦ (minWaveSpeed n - (γ ξ).2) * ((γ ξ).2 + ε) - (γ ξ).1 ^ n * (1 - (γ ξ).1 ^ n))
      (B := -(minWaveSpeed n - δ_W)) le_rfl
      (mul_pos hδ_W_pos (by positivity : 0 < minWaveSpeed n + ε))
      (fun t ht ↦ (hW_deriv t ht).sub_const _)
      (fun t ht ↦ by
        have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
        linarith [(hR t ht_pos.le).2.2.1, mul_nonneg hc.le (pow_nonneg (hR t ht_pos.le).1.le n)])
      (fun t ht hge ↦ by
        have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
        have hU_le_1 : (γ t).1 ≤ (γ 1).1 := hU_anti.antitoneOn zero_lt_one ht_pos ht
        have hUn_ge : U_inf ^ n ≤ (γ t).1 ^ n := pow_le_pow_left₀ hpos.le (hU_ge_inf t ht_pos) n
        have h1Un_ge : 1 - (γ 1).1 ^ n ≤ 1 - (γ t).1 ^ n :=
          sub_le_sub_left (pow_le_pow_left₀ (hR t ht_pos.le).1.le hU_le_1 n) 1
        have hprod_ge : 2 * δ_W * (minWaveSpeed n + ε) ≤ (γ t).1 ^ n * (1 - (γ t).1 ^ n) := by
          have h2d : 2 * δ_W * (minWaveSpeed n + ε) = U_inf ^ n * (1 - (γ 1).1 ^ n) := by
            dsimp only [δ_W]; field_simp
          rw [h2d]
          exact mul_le_mul hUn_ge h1Un_ge h1_sub_pos.le (pow_nonneg (hR t ht_pos.le).1.le n)
        have hW_plus_pos : 0 < (γ t).2 + ε := by
          linarith [(hR t ht_pos.le).2.2.1, mul_nonneg hc.le (pow_nonneg (hR t ht_pos.le).1.le n)]
        have hW_plus_le : (γ t).2 + ε ≤ minWaveSpeed n + ε := by linarith [(hR t ht_pos.le).2.2.2]
        have hfirst : (minWaveSpeed n - (γ t).2) * ((γ t).2 + ε) ≤ δ_W * (minWaveSpeed n + ε) :=
          mul_le_mul (by linarith) hW_plus_le hW_plus_pos.le hδ_W_pos.le
        linarith)
    obtain ⟨ξ₁, hξ₁_ge, hU_neg⟩ := eventually_neg_of_drift
      (g := fun ξ ↦ (γ ξ).1)
      (g' := fun ξ ↦ (γ ξ).1 * ((γ ξ).2 - minWaveSpeed n))
      (B := U_inf) hξ₀_ge1 (mul_pos hpos hδ_W_pos) hU_deriv
      (fun t ht ↦ hU_ge_inf t (lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hξ₀_ge1) ht))
      (fun t ht _ ↦ by
        have ht_pos : 0 < t := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hξ₀_ge1) ht
        have hW_t := hW_far t ht
        nlinarith [hU_ge_inf t ht_pos, hδ_W_pos])
    linarith [hU_neg ξ₁ le_rfl, (hR ξ₁ (zero_le_one.trans (hξ₀_ge1.trans hξ₁_ge))).1]
  rw [hU_inf_zero] at hU_tendsto_inf
  have hW_tendsto : Tendsto (fun ξ ↦ (γ ξ).2) atTop (𝓝 (minWaveSpeed n)) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    let μ : ℝ := min (η / 2) (minWaveSpeed n)
    have hμ_pos : 0 < μ := lt_min (half_pos hη) hc
    have hUn_lim : Tendsto (fun ξ ↦ (γ ξ).1 ^ n) atTop (𝓝 0) := by
      simpa [zero_pow (by omega : n ≠ 0)] using hU_tendsto_inf.pow n
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
      (hUn_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < μ * ε / 2)))
    obtain ⟨ξ₀, hξ₀_ge, hW_close⟩ := eventually_neg_of_drift
      (g := fun ξ ↦ (minWaveSpeed n - μ) - (γ ξ).2)
      (g' := fun ξ ↦
        -((minWaveSpeed n - (γ ξ).2) * ((γ ξ).2 + ε) - (γ ξ).1 ^ n * (1 - (γ ξ).1 ^ n)))
      (B := -μ) (le_max_right M₀ 1) (by positivity : 0 < μ * ε / 2)
      (fun t ht ↦ (hW_deriv t ht).const_sub _)
      (fun t ht ↦ by
        have ht_pos : 0 < t := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)) ht
        linarith [(hR t ht_pos.le).2.2.2])
      (fun t ht hge ↦ by
        have ht_pos : 0 < t := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)) ht
        have hW_pos : 0 < (γ t).2 := by
          linarith [(hR t ht_pos.le).2.2.1, mul_nonneg hc.le (pow_nonneg (hR t ht_pos.le).1.le n)]
        have hUn_lt : (γ t).1 ^ n < μ * ε / 2 := hM₀ t ((le_max_left M₀ 1).trans ht)
        have hUn_prod : (γ t).1 ^ n * (1 - (γ t).1 ^ n) ≤ (γ t).1 ^ n := by
          nlinarith [pow_nonneg (hR t ht_pos.le).1.le n]
        have hprod_ge : μ * ε ≤ (minWaveSpeed n - (γ t).2) * ((γ t).2 + ε) := by nlinarith
        linarith)
    refine ⟨ξ₀, fun ξ hξ ↦ ?_⟩
    have hξ_pos : 0 < ξ :=
      lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)) (hξ₀_ge.trans hξ)
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hR ξ hξ_pos.le).2.2.2), neg_sub]
    have h1 := hW_close ξ hξ
    have h2 : μ ≤ η / 2 := min_le_left _ _
    linarith
  rw [equilQPlus_def]
  exact hU_tendsto_inf.prodMk_nhds hW_tendsto

end Papers.arxiv_2608_23489
