module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Wenqiang Xu, "Escaping Chaos in Random
   Multiplicative Functions", arXiv:2605.21737v2, https://arxiv.org/abs/2605.21737v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2605_21737.Defs

import PaperLib.NumberTheory.SteinhausMultiplicative.AsymptoticPillars
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Papers.arxiv_2605_21737.Theorem1
import Papers.arxiv_2605_21737.Theorem2

/-!
# Remark 3(1)–(2): Density Thresholds and Complement $L^1$ Sharpness

This module formalizes **Remark 3(1)** and **Remark 3(2)** from Max Wenqiang Xu's paper
*Escaping Chaos in Random Multiplicative Functions* (`arXiv:2605.21737v2`):

1. **Remark 3(1) (`main.tex:183`)**:
   - `remark_one_threshold_exists` & `remark_one_threshold_most_sets`: whenever $\rho_N = o(1)$ and
     $\rho_N N \to \infty$, Theorem 2 applies with $\sqrt{1 - \rho_N} \to 1$, yielding subsets
     $A_N \subseteq \{1, \dots, N\}$ (and almost-all Bernoulli($\rho_N$) subsets) satisfying the
     standard-normalized CLT $|A_N|^{-1/2} \sum_{n \in A_N} f(n) \xrightarrow{d}
     \mathcal{CN}(0, 1)$.
   - `remark_one_density_threshold`: combining `theorem_main` and `remark_one_threshold_exists`,
     $\rho_N = o(1)$ is necessary and sufficient for achievable density sequences with
     $\rho_N N \to \infty$ to satisfy the standard-normalized CLT.
2. **Remark 3(2) (`main.tex:184, 245-246`)**:
   - `remark_two_l1_complement_bound`: exact $L^1$ complement bound
     $\mathbb{E}\bigl\|\sum_{n \in A} f(n) - \sum_{n=1}^N f(n)\bigr\| \le
     \sqrt{|[1, N] \setminus A|}$.
   - `remark_two_same_limit_of_complement_isLittleO` & `remark_two_same_limit_iff`: when
     $(1 - \rho_N)(\log\log N)^{1/2} \to 0$ and $|A_N| \ge \rho_N N$, normalized sums over $A_N$ at
     any scale $s_N \gg \sqrt{N}/(\log\log N)^{1/4}$ differ from the full sum in $L^1$ by $o(1)$
     and therefore have identical weak limits.
   - `remark_two_l1_blowup` & `remark_two_sqrtN_not_stdComplexGaussian`: in that complementary
     super-dense regime, Theorem 2's normalization
     $((1 - \rho_N)|A_N|)^{-1/2}\sum_{n \in A_N} f(n)$ diverges in $L^1$ to $+\infty$ while the
     standard and $\sqrt{N}$-normalized sums fail $\mathcal{CN}(0, 1)$.
   - `remark_two_shift_l1_tendsto_zero_iff`: $(1 - \rho_N)^{-1} = o((\log\log N)^{1/2})$ is
     necessary and sufficient for $L^1$ convergence to $0$ of the Section 2 recentering remainder
     (`main.tex:245-246`).
   *(Note: Remark 3(3) at `main.tex:185` is a purely literary remark referencing `[HSX]` on short
   intervals `[x, x + y]` with no formal statement or proof in `main.tex`.)*

## Main declarations

- `Papers.arxiv_2605_21737.remark_one_threshold_exists`
- `Papers.arxiv_2605_21737.remark_one_threshold_most_sets`
- `Papers.arxiv_2605_21737.remark_one_density_threshold`
- `Papers.arxiv_2605_21737.remark_two_l1_complement_bound`
- `Papers.arxiv_2605_21737.remark_two_same_limit_of_complement_isLittleO`
- `Papers.arxiv_2605_21737.remark_two_same_limit_iff`
- `Papers.arxiv_2605_21737.remark_two_l1_blowup`
- `Papers.arxiv_2605_21737.remark_two_sqrtN_not_stdComplexGaussian`
- `Papers.arxiv_2605_21737.remark_two_shift_l1_tendsto_zero_iff`

## Source correspondence

Corresponds to Remark 3(1) (`main.tex:183`) and Remark 3(2) (`main.tex:184, 245-246`) of
`arXiv:2605.21737v2`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics BoundedContinuousFunction Filter MeasureTheory ProbabilityTheory Set
  SteinhausMultiplicative
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2605_21737

/-! ### 1. Remark 3(1): Sharpness of the $\rho = o(1)$ Density Threshold (`main.tex:183`) -/

private lemma isLittleO_inv_one_sub_of_tendsto_zero {ρ : ℕ → I}
    (hρ_zero : Tendsto (fun N ↦ (ρ N : ℝ)) atTop (𝓝 0)) :
    (fun N ↦ (1 - (ρ N : ℝ))⁻¹) =o[atTop] fun N ↦ (Real.log (Real.log N)) ^ (1 / 2 : ℝ) := by
  have h1p : Tendsto (fun N ↦ 1 - (ρ N : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hρ_zero
  have hinv : Tendsto (fun N ↦ (1 - (ρ N : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa using h1p.inv₀ one_ne_zero
  have hlog_top : Tendsto (fun N : ℕ ↦ Real.log (Real.log N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hrpow_top : Tendsto (fun N : ℕ ↦ (Real.log (Real.log N)) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hlog_top
  refine isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [hrpow_top.eventually_gt_atTop 0] with N hpos h0
    exact absurd h0 hpos.ne'
  · simpa using hinv.div_atTop hrpow_top

private lemma slutsky_std_norm_of_one_sub_norm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P)
    {r : ℕ → ℝ} (hr_lt : ∀ᶠ N in atTop, r N < 1) (hr_zero : Tendsto r atTop (𝓝 0))
    {A : ℕ → Finset ℕ} (hA : ∀ N, ∀ n ∈ A N, 1 ≤ n)
    (hA_pos : ∀ᶠ N in atTop, 0 < (A N).card)
    (hconv : TendstoInDistribution
      (fun N ω ↦ (((1 - r N) * ((A N).card : ℝ)).sqrt)⁻¹ • ∑ n ∈ A N, f n ω)
      atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure) :
    TendstoInDistribution
      (fun N ω ↦ (((A N).card : ℝ).sqrt)⁻¹ • ∑ n ∈ A N, f n ω)
      atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure := by
  let s : ℕ → Ω → ℝ := fun N _ ↦ √(1 - r N)
  have h1r_lim : Tendsto (fun N ↦ 1 - r N) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hr_zero
  have hs_lim : Tendsto (fun N ↦ √(1 - r N)) atTop (𝓝 1) := by
    simpa using h1r_lim.sqrt
  have h_slutsky := hconv.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (g := fun p : ℂ × ℝ ↦ p.2 • p.1) (continuous_snd.smul continuous_fst)
    (fun _ ↦ aemeasurable_const) (c := (1 : ℝ)) fun ε hε ↦ by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hs_lim.eventually (Metric.ball_mem_nhds 1 hε)] with N hN
      have h_empty : {ω : Ω | ε ≤ dist (s N ω) (1 : ℝ)} = ∅ := by
        ext ω
        simp only [s, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact hN
      rw [h_empty, measureReal_empty]
  have h_id_lim : (fun ω' : ℂ ↦ (1 : ℝ) • (id : ℂ → ℂ) ω') = id := by
    ext z; simp
  rw [h_id_lim] at h_slutsky
  have h_eq_ev : ∀ᶠ N in atTop,
      (fun ω ↦ s N ω • ((((1 - r N) * ((A N).card : ℝ)).sqrt)⁻¹ • ∑ n ∈ A N, f n ω)) =
        fun ω ↦ (((A N).card : ℝ).sqrt)⁻¹ • ∑ n ∈ A N, f n ω := by
    filter_upwards [hr_lt, hA_pos] with N hlt hpos
    have h1r_pos : 0 < 1 - r N := sub_pos.mpr hlt
    have hcard_pos : (0 : ℝ) < ((A N).card : ℝ) := Nat.cast_pos.mpr hpos
    ext ω
    dsimp only [s]
    rw [smul_smul, Real.sqrt_mul h1r_pos.le]
    have hs1r : √(1 - r N) ≠ 0 := (Real.sqrt_pos.mpr h1r_pos).ne'
    have hsc : √((A N).card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hcard_pos).ne'
    congr 1
    field_simp [hs1r, hsc]
  refine ⟨fun N ↦ hf.aemeasurable_smul_sum (hA N) _, h_slutsky.aemeasurable_limit, ?_⟩
  refine h_slutsky.tendsto.congr' ?_
  filter_upwards [h_eq_ev] with N hN
  exact ProbabilityMeasure.toMeasure_injective (by simp only [ProbabilityMeasure.coe_mk]; rw [hN])

/-- **Remark 3(1) (`main.tex:183`, existence)**: for any vanishing density sequence `ρ : ℕ → I`
with `ρ N → 0` and `ρ N * N → ∞`, there exists a sequence of subsets $A_N \subseteq \{1, \dots, N\}$
with $|A_N| / (\rho_N N) \to 1$, $|A_N| / N \to 0$, and the standard-normalized central limit
theorem $\frac{1}{\sqrt{|A_N|}} \sum_{n \in A_N} f(n) \xrightarrow{d} \mathcal{CN}(0, 1)$. -/
theorem remark_one_threshold_exists
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) {ρ : ℕ → I}
    (hρ_zero : Tendsto (fun N ↦ (ρ N : ℝ)) atTop (𝓝 0))
    (hρN : Tendsto (fun N ↦ (ρ N : ℝ) * N) atTop atTop) :
    ∃ A : ℕ → Finset ℕ,
      (∀ N, A N ⊆ Finset.Icc 1 N) ∧
      Tendsto (fun N ↦ ((A N).card : ℝ) / ((ρ N : ℝ) * N)) atTop (𝓝 1) ∧
      Tendsto (fun N ↦ ((A N).card : ℝ) / (N : ℝ)) atTop (𝓝 0) ∧
      TendstoInDistribution
        (fun N ω ↦ (((A N).card : ℝ).sqrt)⁻¹ • ∑ n ∈ A N, f n ω)
        atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure := by
  have hρ_lt : ∀ᶠ N in atTop, (ρ N : ℝ) < 1 :=
    hρ_zero.eventually (eventually_lt_nhds zero_lt_one)
  have hρ_gap := isLittleO_inv_one_sub_of_tendsto_zero hρ_zero
  obtain ⟨A, hA, hcard, hconv⟩ := theorem_two_exists hf hρ_lt hρN hρ_gap
  have hdens : Tendsto (fun N ↦ ((A N).card : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun N ↦ (((A N).card : ℝ) / ((ρ N : ℝ) * N)) * (ρ N : ℝ))
        atTop (𝓝 (1 * 0)) := hcard.mul hρ_zero
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [hρN.eventually_gt_atTop 0] with N hN
    have hN0 : (N : ℝ) ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hN; exact lt_irrefl 0 hN
    have hρ0 : (ρ N : ℝ) ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hN; exact lt_irrefl 0 hN
    field_simp [hN0, hρ0]
  have hA_pos : ∀ᶠ N in atTop, 0 < (A N).card := by
    filter_upwards [hρN.eventually_gt_atTop 0,
      hcard.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with N hρN_pos hrat
    have hcard_r : (0 : ℝ) < ((A N).card : ℝ) := by
      have hmul : 0 < (((A N).card : ℝ) / ((ρ N : ℝ) * N)) * ((ρ N : ℝ) * N) :=
        mul_pos (by linarith) hρN_pos
      simpa [div_mul_cancel₀ _ hρN_pos.ne'] using hmul
    exact Nat.cast_pos.mp hcard_r
  exact ⟨A, hA, hcard, hdens,
    slutsky_std_norm_of_one_sub_norm hf hρ_lt hρ_zero
      (fun N _ hn ↦ (Finset.mem_Icc.mp (hA N hn)).1) hA_pos hconv⟩

/-- **Remark 3(1) (`main.tex:183`, most sets)**: under $\rho_N \to 0$ and $\rho_N N \to \infty$, for
almost all Bernoulli($\rho_N$) subsets $A_b \subseteq \{1, \dots, N\}$, the standard-normalized sum
$|A_b|^{-1/2} \sum_{n \in A_b} f(n)$ lies in any given weak neighborhood `U` of $\mathcal{CN}(0, 1)$
and satisfies $||A_b| / (\rho_N N) - 1| < \delta$. -/
theorem remark_one_threshold_most_sets
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) {ρ : ℕ → I}
    (hρ_zero : Tendsto (fun N ↦ (ρ N : ℝ)) atTop (𝓝 0))
    (hρN : Tendsto (fun N ↦ (ρ N : ℝ) * N) atTop atTop)
    {U : Set (ProbabilityMeasure ℂ)}
    (hU : U ∈ 𝓝 stdComplexGaussianMeasure.toProbabilityMeasure)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N ↦ (bernoulliSubsetMeasure N (ρ N)).real
      {b : Finset.Icc 1 N → Bool |
        (P.map (fun ω ↦ (((subsetOfIndicators N b).card : ℝ).sqrt)⁻¹ •
            ∑ n ∈ subsetOfIndicators N b, f n ω)).toProbabilityMeasure ∈ U ∧
        |((subsetOfIndicators N b).card : ℝ) / ((ρ N : ℝ) * N) - 1| < δ})
      atTop (𝓝 1) := by
  classical
  let stdProb : ProbabilityMeasure ℂ := stdComplexGaussianMeasure.toProbabilityMeasure
  let μ : (N : ℕ) → Measure (Finset.Icc 1 N → Bool) := fun N ↦ bernoulliSubsetMeasure N (ρ N)
  let S : (N : ℕ) → Set (Finset.Icc 1 N → Bool) := fun N ↦
    {b | (P.map (fun ω ↦ (((subsetOfIndicators N b).card : ℝ).sqrt)⁻¹ •
        ∑ n ∈ subsetOfIndicators N b, f n ω)).toProbabilityMeasure ∈ U ∧
      |((subsetOfIndicators N b).card : ℝ) / ((ρ N : ℝ) * N) - 1| < δ}
  have hρ_lt : ∀ᶠ N in atTop, (ρ N : ℝ) < 1 :=
    hρ_zero.eventually (eventually_lt_nhds zero_lt_one)
  have hρ_gap := isLittleO_inv_one_sub_of_tendsto_zero hρ_zero
  obtain ⟨V, hV⟩ := Filter.exists_antitone_basis (𝓝 stdProb)
  let δ' : ℝ := min δ (1 / 2)
  have hδ' : 0 < δ' := lt_min hδ (by norm_num)
  let T : ℕ → (N : ℕ) → Set (Finset.Icc 1 N → Bool) := fun m N ↦
    {b | (P.map (fun ω ↦ (((1 - (ρ N : ℝ)) * ((subsetOfIndicators N b).card : ℝ)).sqrt)⁻¹ •
        ∑ n ∈ subsetOfIndicators N b, f n ω)).toProbabilityMeasure ∈ V m ∧
      |((subsetOfIndicators N b).card : ℝ) / ((ρ N : ℝ) * N) - 1| < δ'}
  by_contra hnot
  have hnot_eps : ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ N in atTop, (μ N).real (S N) ≤ 1 - ε := by
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    refine ⟨ε, hε, Filter.frequently_atTop.mpr fun M ↦ ?_⟩
    obtain ⟨N, hNM, hdist⟩ := hfreq M
    have hle1 : (μ N).real (S N) ≤ 1 := measureReal_le_one
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub] at hdist
    exact ⟨N, hNM, by linarith⟩
  obtain ⟨ε, hε_pos, hS_freq⟩ := hnot_eps
  have hT_one : ∀ m : ℕ, Tendsto (fun N ↦ (μ N).real (T m N)) atTop (𝓝 1) := fun m ↦
    theorem_two_most_sets hf hρ_lt hρN hρ_gap (hV.mem m) hδ'
  have hstep : ∀ (m M : ℕ), ∃ N : ℕ, M ≤ N ∧ (ρ N : ℝ) < 1 ∧ 0 < (ρ N : ℝ) * N ∧
      ∃ b ∈ T m N, b ∉ S N := by
    intro m M
    have hev : ∀ᶠ N in atTop,
        ((ρ N : ℝ) < 1 ∧ 0 < (ρ N : ℝ) * N) ∧ 1 - ε / 2 < (μ N).real (T m N) :=
      (hρ_lt.and (hρN.eventually_gt_atTop 0)).and
        ((hT_one m).eventually (eventually_gt_nhds (by linarith : 1 - ε / 2 < 1)))
    obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp hev
    obtain ⟨N, hN_le, hS_le⟩ := Filter.frequently_atTop.mp hS_freq (max M M₁)
    obtain ⟨⟨hlt, hρN_pos⟩, hT_gt⟩ := hM₁ N (le_trans (le_max_right M M₁) hN_le)
    have hnot_sub : ¬ (T m N ⊆ S N) := fun hsub ↦ by
      have hle := measureReal_mono (μ := μ N) hsub
      linarith
    rw [Set.not_subset] at hnot_sub
    obtain ⟨b, hbT, hbS⟩ := hnot_sub
    exact ⟨N, le_trans (le_max_left M M₁) hN_le, hlt, hρN_pos, b, hbT, hbS⟩
  let φ : ℕ → ℕ := Nat.rec (hstep 0 0).choose (fun k p ↦ (hstep (k + 1) (p + 1)).choose)
  have hφ_prop : ∀ k : ℕ,
      (ρ (φ k) : ℝ) < 1 ∧ 0 < (ρ (φ k) : ℝ) * (Nat.cast (φ k) : ℝ) ∧
        ∃ b ∈ T k (φ k), b ∉ S (φ k) := by
    intro k
    cases k with
    | zero => exact (hstep 0 0).choose_spec.2
    | succ k => exact (hstep (k + 1) (φ k + 1)).choose_spec.2
  have hφ_gt : ∀ k : ℕ, φ k < φ (k + 1) := fun k ↦
    Nat.lt_of_succ_le (hstep (k + 1) (φ k + 1)).choose_spec.1
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ hφ_gt
  have hφ_top : Tendsto φ atTop atTop := hφ_mono.tendsto_atTop
  let b : (k : ℕ) → Finset.Icc 1 (φ k) → Bool := fun k ↦ (hφ_prop k).2.2.choose
  have hb_T : ∀ k : ℕ, b k ∈ T k (φ k) := fun k ↦ (hφ_prop k).2.2.choose_spec.1
  have hb_notS : ∀ k : ℕ, b k ∉ S (φ k) := fun k ↦ (hφ_prop k).2.2.choose_spec.2
  have h_one_sub_conv : TendstoInDistribution
      (fun k ω ↦ (((1 - (ρ (φ k) : ℝ)) * ((subsetOfIndicators (φ k) (b k)).card : ℝ)).sqrt)⁻¹ •
        ∑ n ∈ subsetOfIndicators (φ k) (b k), f n ω)
      atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure := by
    refine ⟨fun k ↦ hf.aemeasurable_smul_sum
      (fun _ hn ↦ (Finset.mem_Icc.mp (subsetOfIndicators_subset (φ k) (b k) hn)).1) _,
      aemeasurable_id, ?_⟩
    have hgoal : Tendsto (fun k ↦ (P.map (fun ω ↦
        (((1 - (ρ (φ k) : ℝ)) * ((subsetOfIndicators (φ k) (b k)).card : ℝ)).sqrt)⁻¹ •
          ∑ n ∈ subsetOfIndicators (φ k) (b k), f n ω)).toProbabilityMeasure)
        atTop (𝓝 stdProb) := by
      rw [Filter.tendsto_iff_forall_eventually_mem]
      intro W hW
      obtain ⟨m, hm⟩ := hV.mem_iff.mp hW
      rw [eventually_atTop]
      exact ⟨m, fun k hk ↦ hm (hV.antitone hk (hb_T k).1)⟩
    simp only [Measure.map_id]
    have hgoal' : Tendsto (fun k ↦ (P.map (fun ω ↦
        (((1 - (ρ (φ k) : ℝ)) * ((subsetOfIndicators (φ k) (b k)).card : ℝ)).sqrt)⁻¹ •
          ∑ n ∈ subsetOfIndicators (φ k) (b k), f n ω)).toProbabilityMeasure)
        atTop (𝓝 (⟨stdComplexGaussianMeasure, inferInstance⟩ : ProbabilityMeasure ℂ)) := by
      rwa [show (⟨stdComplexGaussianMeasure, inferInstance⟩ : ProbabilityMeasure ℂ) = stdProb
        from ProbabilityMeasure.toMeasure_injective (by simp [stdProb])]
    exact hgoal'.congr fun k ↦ ProbabilityMeasure.toMeasure_injective (by simp)
  have h_card_pos : ∀ᶠ k in atTop, 0 < (subsetOfIndicators (φ k) (b k)).card :=
    Eventually.of_forall fun k ↦ by
      have hrat := (hb_T k).2
      have hhalf : 1 / 2 < ((subsetOfIndicators (φ k) (b k)).card : ℝ) / ((ρ (φ k) : ℝ) * φ k) := by
        have hle : |((subsetOfIndicators (φ k) (b k)).card : ℝ) / ((ρ (φ k) : ℝ) * φ k) - 1| <
            1 / 2 := lt_of_lt_of_le hrat (min_le_right _ _)
        linarith [(abs_lt.mp hle).1]
      have hρN_pos : 0 < (ρ (φ k) : ℝ) * φ k := (hφ_prop k).2.1
      have hmul : 0 <
          (((subsetOfIndicators (φ k) (b k)).card : ℝ) / ((ρ (φ k) : ℝ) * φ k)) *
            ((ρ (φ k) : ℝ) * φ k) :=
        mul_pos (by linarith) hρN_pos
      have hcard_r : (0 : ℝ) < ((subsetOfIndicators (φ k) (b k)).card : ℝ) := by
        simpa [div_mul_cancel₀ _ hρN_pos.ne'] using hmul
      exact Nat.cast_pos.mp hcard_r
  have h_std_conv := slutsky_std_norm_of_one_sub_norm hf
    (Eventually.of_forall fun k ↦ (hφ_prop k).1) (hρ_zero.comp hφ_top)
    (fun k _ hn ↦ (Finset.mem_Icc.mp (subsetOfIndicators_subset (φ k) (b k) hn)).1)
    h_card_pos h_one_sub_conv
  have hU' : U ∈ 𝓝 (stdComplexGaussianMeasure.map id).toProbabilityMeasure := by
    simpa only [Measure.map_id] using hU
  obtain ⟨k, hk⟩ := (h_std_conv.tendsto.eventually hU').exists
  have h_in_S : b k ∈ S (φ k) := ⟨hk, lt_of_lt_of_le (hb_T k).2 (min_le_left _ _)⟩
  exact hb_notS k h_in_S

/-- **Remark 3(1) (`main.tex:183`, necessity + sufficiency equivalence)**: for any achievable
density sequence `ρ : ℕ → I` with `ρ N * N → ∞`, there exists a sequence of subsets
$A_N \subseteq \{1, \dots, N\}$ with $|A_N| / (\rho_N N) \to 1$ satisfying the standard-normalized
central limit theorem $\frac{1}{\sqrt{|A_N|}} \sum_{n \in A_N} f(n) \xrightarrow{d}
\mathcal{CN}(0, 1)$ **if and only if** $\rho_N \to 0$. -/
theorem remark_one_density_threshold
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) {ρ : ℕ → I}
    (hρN : Tendsto (fun N ↦ (ρ N : ℝ) * N) atTop atTop) :
    (∃ A : ℕ → Finset ℕ,
      (∀ N, A N ⊆ Finset.Icc 1 N) ∧
      Tendsto (fun N ↦ ((A N).card : ℝ) / ((ρ N : ℝ) * N)) atTop (𝓝 1) ∧
      TendstoInDistribution
        (fun N ω ↦ (((A N).card : ℝ).sqrt)⁻¹ • ∑ n ∈ A N, f n ω)
        atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure) ↔
    Tendsto (fun N ↦ (ρ N : ℝ)) atTop (𝓝 0) := by
  constructor
  · rintro ⟨A, hA, hcard, hconv⟩
    have hdens : Tendsto (fun N ↦ ((A N).card : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      theorem_main hf hA hconv
    have hquot : Tendsto (fun N ↦
        (((A N).card : ℝ) / (N : ℝ)) / (((A N).card : ℝ) / ((ρ N : ℝ) * N))) atTop (𝓝 (0 / 1)) :=
      hdens.div hcard one_ne_zero
    rw [zero_div] at hquot
    refine hquot.congr' ?_
    filter_upwards [hρN.eventually_gt_atTop 0,
      hcard.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with N hρN_pos hrat
    have hN0 : (N : ℝ) ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hρN_pos; exact lt_irrefl 0 hρN_pos
    have hρ0 : (ρ N : ℝ) ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hρN_pos; exact lt_irrefl 0 hρN_pos
    have hc0 : ((A N).card : ℝ) ≠ 0 := fun hc ↦ by rw [hc, zero_div] at hrat; linarith
    field_simp [hN0, hρ0, hc0]
  · intro hρ_zero
    obtain ⟨A, hA, hcard, _, hconv⟩ := remark_one_threshold_exists hf hρ_zero hρN
    exact ⟨A, hA, hcard, hconv⟩

/-! ### 2. Remark 3(2): Sharpness of `(1 - ρ_N)⁻¹ = o((log log N)^{1/2})` (`main.tex:184`) -/

private lemma sq_integral_le_integral_sq_self {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → ℝ} (hh : Integrable h P)
    (hh2 : Integrable (fun ω ↦ h ω ^ 2) P) :
    (∫ ω, h ω ∂P) ^ 2 ≤ ∫ ω, h ω ^ 2 ∂P := by
  set t : ℝ := ∫ ω, h ω ∂P
  have hsq_eq : (fun ω ↦ (h ω - t) ^ 2) = fun ω ↦ h ω ^ 2 - 2 * t * h ω + t ^ 2 := by
    ext ω; ring
  have h_nn : 0 ≤ ∫ ω, (h ω - t) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have h_int : Integrable (fun ω ↦ h ω ^ 2 - 2 * t * h ω) P := hh2.sub (hh.const_mul (2 * t))
  rw [hsq_eq, integral_add h_int (integrable_const (t ^ 2)), integral_sub hh2 (hh.const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at h_nn
  change 0 ≤ ∫ ω, h ω ^ 2 ∂P - 2 * t * t + t ^ 2 at h_nn
  linarith

private lemma integrable_norm_sum_steinhaus {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P)
    {J : Finset ℕ} (hJ : ∀ n ∈ J, 1 ≤ n) :
    Integrable (fun ω ↦ ‖∑ n ∈ J, f n ω‖) P := by
  have hid := hf.identDistrib_sum (A := J) hJ (fun _ ↦ (1 : ℂ))
  have hid_norm : IdentDistrib (fun ω ↦ ‖∑ n ∈ J, f n ω‖)
      (fun z : ℕ → Circle ↦ ‖∑ n ∈ J, (steinhausChar n z : ℂ)‖)
      P (TauCeti.haarProb (ℕ → Circle)) := by
    simpa only [Function.comp_def, one_mul] using hid.comp continuous_norm.measurable
  exact hid_norm.integrable_iff.mpr
    ((Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.of_compactSpace _)))

private lemma integral_norm_sum_Icc_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) (N : ℕ) :
    ∫ ω, ‖∑ n ∈ Finset.Icc 1 N, f n ω‖ ∂P = steinhausIntervalMoment (N : ℝ) := by
  have hid := hf.identDistrib_sum (A := Finset.Icc 1 N)
    (fun _ hn ↦ (Finset.mem_Icc.mp hn).1) (fun _ ↦ (1 : ℂ))
  have hid_norm : IdentDistrib (fun ω ↦ ‖∑ n ∈ Finset.Icc 1 N, f n ω‖)
      (fun z : ℕ → Circle ↦ ‖∑ n ∈ Finset.Icc 1 N, (steinhausChar n z : ℂ)‖)
      P (TauCeti.haarProb (ℕ → Circle)) := by
    simpa only [Function.comp_def, one_mul] using hid.comp continuous_norm.measurable
  rw [hid_norm.integral_eq, steinhausIntervalMoment_def, Nat.floor_natCast,
    steinhausFirstMoment_def]

/-- **$L^1$ complement bound (`main.tex:184, 245`)**: for any $A \subseteq \{1, \dots, N\}$, the
difference between the subset sum and the full sum has $L^1(P)$-norm at most
$\sqrt{|[1, N] \setminus A|}$. -/
theorem remark_two_l1_complement_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) (N : ℕ) {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) :
    ∫ ω, ‖(∑ n ∈ A, f n ω) - ∑ n ∈ Finset.Icc 1 N, f n ω‖ ∂P ≤
      √(((Finset.Icc 1 N \ A).card : ℝ)) := by
  let D : Finset ℕ := Finset.Icc 1 N \ A
  have hD_pos : ∀ n ∈ D, 1 ≤ n := fun n hn ↦
    (Finset.mem_Icc.mp (Finset.sdiff_subset hn)).1
  have h_eq : (fun ω ↦ ‖(∑ n ∈ A, f n ω) - ∑ n ∈ Finset.Icc 1 N, f n ω‖) =
      fun ω ↦ ‖∑ n ∈ D, f n ω‖ := by
    ext ω
    have hsplit : ∑ n ∈ Finset.Icc 1 N, f n ω = (∑ n ∈ D, f n ω) + ∑ n ∈ A, f n ω :=
      (Finset.sum_sdiff hA).symm
    rw [hsplit, sub_add_cancel_right, norm_neg]
  rw [h_eq]
  have hid := hf.identDistrib_sum (A := D) hD_pos (fun _ ↦ (1 : ℂ))
  have hid_norm : IdentDistrib (fun ω ↦ ‖∑ n ∈ D, f n ω‖)
      (fun z : ℕ → Circle ↦ ‖∑ n ∈ D, (steinhausChar n z : ℂ)‖)
      P (TauCeti.haarProb (ℕ → Circle)) := by
    simpa only [Function.comp_def, one_mul] using hid.comp continuous_norm.measurable
  rw [hid_norm.integral_eq]
  let g : (ℕ → Circle) → ℝ := fun z ↦ ‖∑ n ∈ D, (steinhausChar n z : ℂ)‖
  have hg_cont : Continuous g := by fun_prop
  have hg_int : Integrable g (TauCeti.haarProb (ℕ → Circle)) :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg2_int : Integrable (fun z ↦ g z ^ 2) (TauCeti.haarProb (ℕ → Circle)) :=
    (hg_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsq : (∫ z, g z ∂TauCeti.haarProb (ℕ → Circle)) ^ 2 ≤ (D.card : ℝ) := by
    calc (∫ z, g z ∂TauCeti.haarProb (ℕ → Circle)) ^ 2
        ≤ ∫ z, g z ^ 2 ∂TauCeti.haarProb (ℕ → Circle) :=
          sq_integral_le_integral_sq_self hg_int hg2_int
      _ = ∑ n ∈ D, ‖(1 : ℂ)‖ ^ 2 := by
          simpa [g] using integral_norm_sq_weighted_steinhaus_sum hD_pos (fun _ ↦ (1 : ℂ))
      _ = (D.card : ℝ) := by simp
  calc ∫ z, g z ∂TauCeti.haarProb (ℕ → Circle)
      = √((∫ z, g z ∂TauCeti.haarProb (ℕ → Circle)) ^ 2) :=
        (Real.sqrt_sq (integral_nonneg fun _ ↦ norm_nonneg _)).symm
    _ ≤ √(D.card : ℝ) := Real.sqrt_le_sqrt hsq

/-- **Weak-limit equivalence from complement $L^1$ smallness**: whenever
$\sqrt{|[1, N] \setminus A_N|} / |s_N| \to 0$, the scaled sums $s_N^{-1} \sum_{n \in A_N} f(n)$ and
$s_N^{-1} \sum_{n=1}^N f(n)$ converge in distribution to a target law `ν` simultaneously. -/
theorem remark_two_same_limit_of_complement_isLittleO
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) {A : ℕ → Finset ℕ}
    (hA : ∀ N, A N ⊆ Finset.Icc 1 N) {s : ℕ → ℝ}
    (hs_dom : Tendsto (fun N ↦ √(((Finset.Icc 1 N \ A N).card : ℝ)) / |s N|) atTop (𝓝 0))
    {ν : Measure ℂ} [IsProbabilityMeasure ν] :
    TendstoInDistribution
      (fun N ω ↦ (s N)⁻¹ • ∑ n ∈ A N, f n ω)
      atTop (id : ℂ → ℂ) (fun _ ↦ P) ν ↔
    TendstoInDistribution
      (fun N ω ↦ (s N)⁻¹ • ∑ n ∈ Finset.Icc 1 N, f n ω)
      atTop (id : ℂ → ℂ) (fun _ ↦ P) ν := by
  let X : ℕ → Ω → ℂ := fun N ω ↦ (s N)⁻¹ • ∑ n ∈ A N, f n ω
  let Y : ℕ → Ω → ℂ := fun N ω ↦ (s N)⁻¹ • ∑ n ∈ Finset.Icc 1 N, f n ω
  have hX_aem : ∀ N, AEMeasurable (X N) P := fun N ↦
    hf.aemeasurable_smul_sum (fun _ hn ↦ (Finset.mem_Icc.mp (hA N hn)).1) _
  have hY_aem : ∀ N, AEMeasurable (Y N) P := fun N ↦
    hf.aemeasurable_smul_sum (fun _ hn ↦ (Finset.mem_Icc.mp hn).1) _
  have h_dist_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N ↦ P.real {ω | ε ≤ dist (X N ω) (Y N ω)}) atTop (𝓝 0) := by
    intro ε hε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ ?_)
      (by simpa using hs_dom.div_const ε)
    let D : Finset ℕ := Finset.Icc 1 N \ A N
    have hD_pos : ∀ n ∈ D, 1 ≤ n := fun n hn ↦ (Finset.mem_Icc.mp (Finset.sdiff_subset hn)).1
    have h_int_D := integrable_norm_sum_steinhaus hf hD_pos
    have h_dist_eq : (fun ω ↦ dist (X N ω) (Y N ω)) =
        fun ω ↦ |s N|⁻¹ * ‖∑ n ∈ D, f n ω‖ := by
      ext ω
      rw [dist_eq_norm]
      dsimp only [X, Y]
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv]
      have hsplit : ∑ n ∈ Finset.Icc 1 N, f n ω = (∑ n ∈ D, f n ω) + ∑ n ∈ A N, f n ω :=
        (Finset.sum_sdiff (hA N)).symm
      rw [hsplit, sub_add_cancel_right, norm_neg]
    have h_int_dist : Integrable (fun ω ↦ dist (X N ω) (Y N ω)) P := by
      rw [h_dist_eq]; exact h_int_D.const_mul _
    have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun _ ↦ dist_nonneg) h_int_dist ε
    have hmeas_le : P.real {ω | ε ≤ dist (X N ω) (Y N ω)} ≤
        (∫ ω, dist (X N ω) (Y N ω) ∂P) / ε := by
      rwa [le_div_iff₀' hε]
    have h_int_le : ∫ ω, dist (X N ω) (Y N ω) ∂P ≤ √((D.card : ℝ)) / |s N| := by
      rw [h_dist_eq, integral_const_mul, ← div_eq_inv_mul]
      have hbd := remark_two_l1_complement_bound hf N (hA N)
      have h_eq : (fun ω ↦ ‖(∑ n ∈ A N, f n ω) - ∑ n ∈ Finset.Icc 1 N, f n ω‖) =
          fun ω ↦ ‖∑ n ∈ D, f n ω‖ := by
        ext ω
        have hsplit : ∑ n ∈ Finset.Icc 1 N, f n ω = (∑ n ∈ D, f n ω) + ∑ n ∈ A N, f n ω :=
          (Finset.sum_sdiff (hA N)).symm
        rw [hsplit, sub_add_cancel_right, norm_neg]
      rw [h_eq] at hbd
      exact div_le_div_of_nonneg_right hbd (abs_nonneg _)
    exact hmeas_le.trans (div_le_div_of_nonneg_right h_int_le hε.le)
  have h_dist_prob_symm : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N ↦ P.real {ω | ε ≤ dist (Y N ω) (X N ω)}) atTop (𝓝 0) := by
    intro ε hε
    refine (h_dist_prob ε hε).congr fun N ↦ ?_
    congr 1; ext ω; simp only [Set.mem_ofPred_eq, dist_comm]
  exact ⟨fun hX ↦ tendstoInDistribution_of_tendsto_measure_dist_ge hX hY_aem h_dist_prob_symm,
    fun hY ↦ tendstoInDistribution_of_tendsto_measure_dist_ge hY hX_aem h_dist_prob⟩

/-- **Remark 3(2) (`main.tex:184`, identical limit law for overly dense subsets)**: if
$(1 - \rho_N)(\log\log N)^{1/2} \to 0$, $|A_N| \ge \rho_N N$ eventually, and a scaling sequence
$s_N$ satisfies $|s_N| \ge c \sqrt{N} / (\log\log N)^{1/4}$ for some $c > 0$, then
$s_N^{-1} \sum_{n \in A_N} f(n)$ and $s_N^{-1} \sum_{n=1}^N f(n)$ converge in distribution to any
target law `ν` simultaneously. -/
theorem remark_two_same_limit_iff
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) {ρ : ℕ → I} {A : ℕ → Finset ℕ}
    (hA : ∀ N, A N ⊆ Finset.Icc 1 N)
    (hcard_ge : ∀ᶠ N in atTop, (ρ N : ℝ) * N ≤ (A N).card)
    (h_dense : Tendsto (fun N ↦ (1 - (ρ N : ℝ)) * (Real.log (Real.log N)) ^ (1 / 2 : ℝ))
      atTop (𝓝 0))
    {s : ℕ → ℝ} (hs_scale : ∃ c : ℝ, 0 < c ∧
      ∀ᶠ N : ℕ in atTop, c * (√(N : ℝ) / (Real.log (Real.log N)) ^ (1 / 4 : ℝ)) ≤ |s N|)
    {ν : Measure ℂ} [IsProbabilityMeasure ν] :
    TendstoInDistribution
      (fun N ω ↦ (s N)⁻¹ • ∑ n ∈ A N, f n ω)
      atTop (id : ℂ → ℂ) (fun _ ↦ P) ν ↔
    TendstoInDistribution
      (fun N ω ↦ (s N)⁻¹ • ∑ n ∈ Finset.Icc 1 N, f n ω)
      atTop (id : ℂ → ℂ) (fun _ ↦ P) ν := by
  obtain ⟨c, hc, hs_lb⟩ := hs_scale
  have hlog_top : Tendsto (fun N : ℕ ↦ Real.log (Real.log N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h_upper : Tendsto
      (fun N ↦ c⁻¹ * √((1 - (ρ N : ℝ)) * (Real.log (Real.log N)) ^ (1 / 2 : ℝ)))
      atTop (𝓝 0) := by
    simpa using h_dense.sqrt.const_mul c⁻¹
  refine remark_two_same_limit_of_complement_isLittleO hf hA ?_
  refine squeeze_zero'
    (Eventually.of_forall fun N ↦ div_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) ?_ h_upper
  filter_upwards [hcard_ge, hs_lb, hlog_top.eventually_ge_atTop 1, eventually_ge_atTop 3]
    with N hge hsb hll hN3
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  have hN_pos : (0 : ℝ) < N := by positivity
  have h1p_nn : 0 ≤ 1 - (ρ N : ℝ) := sub_nonneg.mpr (ρ N).2.2
  have hcard_le_sdiff : ((Finset.Icc 1 N \ A N).card : ℝ) ≤ (1 - (ρ N : ℝ)) * N := by
    have h_eq : (Finset.Icc 1 N \ A N).card = N - (A N).card := by
      rw [Finset.card_sdiff_of_subset (hA N), Nat.card_Icc, Nat.add_sub_cancel]
    have hleN : (A N).card ≤ N := by
      have hle := Finset.card_le_card (hA N)
      rwa [Nat.card_Icc, Nat.add_sub_cancel] at hle
    rw [h_eq, Nat.cast_sub hleN]
    linarith
  have hs_pos : 0 < c * (√(N : ℝ) / (Real.log (Real.log N)) ^ (1 / 4 : ℝ)) := by positivity
  have h_num_le : √(((Finset.Icc 1 N \ A N).card : ℝ)) ≤ √((1 - (ρ N : ℝ)) * N) :=
    Real.sqrt_le_sqrt hcard_le_sdiff
  have h_div_le : √(((Finset.Icc 1 N \ A N).card : ℝ)) / |s N| ≤
      √((1 - (ρ N : ℝ)) * N) / (c * (√(N : ℝ) / (Real.log (Real.log N)) ^ (1 / 4 : ℝ))) :=
    div_le_div₀ (Real.sqrt_nonneg _) h_num_le hs_pos hsb
  refine h_div_le.trans_eq ?_
  rw [Real.sqrt_mul h1p_nn, Real.sqrt_mul h1p_nn]
  have hsqrt_ll : (Real.log (Real.log N)) ^ (1 / 4 : ℝ) =
      √((Real.log (Real.log N)) ^ (1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hll_pos.le]
    congr 1; norm_num
  have hsN : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
  rw [hsqrt_ll]
  field_simp [hc.ne', hsN]

/-- **Remark 3(2) (`main.tex:184`, $L^1$ blow-up of Theorem 2's normalization)**: if $\rho_N < 1$
eventually, $|A_N| \ge \rho_N N$ eventually, and $(1 - \rho_N)(\log\log N)^{1/2} \to 0$, then
the $L^1(P)$-norm of $((1 - \rho_N)|A_N|)^{-1/2} \sum_{n \in A_N} f(n)$ diverges to $+\infty$. -/
theorem remark_two_l1_blowup
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) {ρ : ℕ → I} {A : ℕ → Finset ℕ}
    (hA : ∀ N, A N ⊆ Finset.Icc 1 N)
    (hρ_lt : ∀ᶠ N in atTop, (ρ N : ℝ) < 1)
    (hcard_ge : ∀ᶠ N in atTop, (ρ N : ℝ) * N ≤ (A N).card)
    (h_dense : Tendsto (fun N ↦ (1 - (ρ N : ℝ)) * (Real.log (Real.log N)) ^ (1 / 2 : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∫ ω, ‖(((1 - (ρ N : ℝ)) * ((A N).card : ℝ)).sqrt)⁻¹ •
        ∑ n ∈ A N, f n ω‖ ∂P) atTop atTop := by
  obtain ⟨c, _, hc, _, hharper⟩ := steinhausIntervalMoment_bounds_from_three
  have hlog_top : Tendsto (fun N : ℕ ↦ Real.log (Real.log N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hrpow_top : Tendsto (fun N : ℕ ↦ (Real.log (Real.log N)) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hlog_top
  have h1p_zero : Tendsto (fun N ↦ 1 - (ρ N : ℝ)) atTop (𝓝 0) := by
    have hq : Tendsto (fun N ↦
        ((1 - (ρ N : ℝ)) * (Real.log (Real.log N)) ^ (1 / 2 : ℝ)) /
          (Real.log (Real.log N)) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      simpa using h_dense.div_atTop hrpow_top
    refine hq.congr' ?_
    filter_upwards [hrpow_top.eventually_gt_atTop 0] with N hr_pos
    exact mul_div_cancel_right₀ _ hr_pos.ne'
  have hρ_one : Tendsto (fun N ↦ (ρ N : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1p_zero
  have hρN_top : Tendsto (fun N ↦ (ρ N : ℝ) * N) atTop atTop :=
    Filter.Tendsto.pos_mul_atTop one_pos hρ_one tendsto_natCast_atTop_atTop
  have h_prod_pos : ∀ᶠ N in atTop,
      0 < (1 - (ρ N : ℝ)) * (Real.log (Real.log N)) ^ (1 / 2 : ℝ) := by
    filter_upwards [hρ_lt, hlog_top.eventually_ge_atTop 1] with N hlt hll
    exact mul_pos (sub_pos.mpr hlt) (Real.rpow_pos_of_pos (by linarith) _)
  have hsqrt_dense : Tendsto
      (fun N ↦ √((1 - (ρ N : ℝ)) * (Real.log (Real.log N)) ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using h_dense.sqrt
  have h_lower_top : Tendsto (fun N ↦
      c / √((1 - (ρ N : ℝ)) * (Real.log (Real.log N)) ^ (1 / 2 : ℝ)) - 1) atTop atTop := by
    have h_inv_top : Tendsto (fun N ↦
        (√((1 - (ρ N : ℝ)) * (Real.log (Real.log N)) ^ (1 / 2 : ℝ)))⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hsqrt_dense, by
        filter_upwards [h_prod_pos] with N hpos
        exact Real.sqrt_pos.mpr hpos⟩)
    simpa only [div_eq_mul_inv, sub_eq_add_neg] using
      (h_inv_top.const_mul_atTop hc).atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
  refine tendsto_atTop_mono' atTop ?_ h_lower_top
  filter_upwards [hρ_lt, hcard_ge, hρN_top.eventually_gt_atTop 0,
    hlog_top.eventually_ge_atTop 1, eventually_ge_atTop 3]
    with N hlt hge hρN_pos hll hN3
  have h1p_pos : 0 < 1 - (ρ N : ℝ) := sub_pos.mpr hlt
  have hN_pos : (0 : ℝ) < N := by positivity
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  have hcard_pos : (0 : ℝ) < ((A N).card : ℝ) := lt_of_lt_of_le hρN_pos hge
  have hcard_le_N : ((A N).card : ℝ) ≤ (N : ℝ) := by
    have hle := Finset.card_le_card (hA N)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hle
    exact_mod_cast hle
  have h_int_full :=
    integrable_norm_sum_steinhaus hf (J := Finset.Icc 1 N) (fun _ hn ↦ (Finset.mem_Icc.mp hn).1)
  have h_int_A := integrable_norm_sum_steinhaus hf (fun _ hn ↦ (Finset.mem_Icc.mp (hA N hn)).1)
  have h_int_diff :
      Integrable (fun ω ↦ ‖(∑ n ∈ A N, f n ω) - ∑ n ∈ Finset.Icc 1 N, f n ω‖) P := by
    let D : Finset ℕ := Finset.Icc 1 N \ A N
    have hD_pos : ∀ n ∈ D, 1 ≤ n := fun n hn ↦ (Finset.mem_Icc.mp (Finset.sdiff_subset hn)).1
    refine (integrable_norm_sum_steinhaus hf hD_pos).congr (ae_of_all P fun ω ↦ ?_)
    dsimp only
    have hsplit : ∑ n ∈ Finset.Icc 1 N, f n ω = (∑ n ∈ D, f n ω) + ∑ n ∈ A N, f n ω :=
      (Finset.sum_sdiff (hA N)).symm
    rw [hsplit, sub_add_cancel_right, norm_neg]
  have h_tri : ∀ ω,
      ‖∑ n ∈ Finset.Icc 1 N, f n ω‖ -
          ‖(∑ n ∈ A N, f n ω) - ∑ n ∈ Finset.Icc 1 N, f n ω‖ ≤
        ‖∑ n ∈ A N, f n ω‖ := fun ω ↦ by
    have h := norm_add_le (∑ n ∈ A N, f n ω)
      ((∑ n ∈ Finset.Icc 1 N, f n ω) - ∑ n ∈ A N, f n ω)
    rw [add_sub_cancel, norm_sub_rev (∑ n ∈ Finset.Icc 1 N, f n ω)] at h
    linarith
  have h_int_tri : (∫ ω, ‖∑ n ∈ Finset.Icc 1 N, f n ω‖ ∂P) -
      (∫ ω, ‖(∑ n ∈ A N, f n ω) - ∑ n ∈ Finset.Icc 1 N, f n ω‖ ∂P) ≤
      ∫ ω, ‖∑ n ∈ A N, f n ω‖ ∂P := by
    rw [← integral_sub h_int_full h_int_diff]
    exact integral_mono (h_int_full.sub h_int_diff) h_int_A h_tri
  have h_mom_eq := integral_norm_sum_Icc_eq hf N
  have hcard_le_sdiff : ((Finset.Icc 1 N \ A N).card : ℝ) ≤ (1 - (ρ N : ℝ)) * N := by
    have h_eq : (Finset.Icc 1 N \ A N).card = N - (A N).card := by
      rw [Finset.card_sdiff_of_subset (hA N), Nat.card_Icc, Nat.add_sub_cancel]
    have hleN : (A N).card ≤ N := by
      have hle := Finset.card_le_card (hA N)
      rwa [Nat.card_Icc, Nat.add_sub_cancel] at hle
    rw [h_eq, Nat.cast_sub hleN]
    linarith
  have h_diff_bd : ∫ ω, ‖(∑ n ∈ A N, f n ω) - ∑ n ∈ Finset.Icc 1 N, f n ω‖ ∂P ≤
      √((1 - (ρ N : ℝ)) * N) :=
    (remark_two_l1_complement_bound hf N (hA N)).trans (Real.sqrt_le_sqrt hcard_le_sdiff)
  have h_harper_lb := (hharper (N : ℝ) (by exact_mod_cast hN3)).1
  have h_unnorm_lb :
      c * √(N : ℝ) / (Real.log (Real.log N)) ^ (1 / 4 : ℝ) - √((1 - (ρ N : ℝ)) * N) ≤
        ∫ ω, ‖∑ n ∈ A N, f n ω‖ ∂P := by
    linarith [h_int_tri, h_mom_eq, h_diff_bd, h_harper_lb]
  have h_scale_ge : (√((1 - (ρ N : ℝ)) * N))⁻¹ ≤
      (√((1 - (ρ N : ℝ)) * ((A N).card : ℝ)))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr (mul_pos h1p_pos hcard_pos))
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hcard_le_N h1p_pos.le))
  have h_norm_eq : (fun ω ↦ ‖(((1 - (ρ N : ℝ)) * ((A N).card : ℝ)).sqrt)⁻¹ •
        ∑ n ∈ A N, f n ω‖) =
      fun ω ↦ (√((1 - (ρ N : ℝ)) * ((A N).card : ℝ)))⁻¹ * ‖∑ n ∈ A N, f n ω‖ := by
    ext ω
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  rw [h_norm_eq, integral_const_mul]
  have h_int_nn : 0 ≤ ∫ ω, ‖∑ n ∈ A N, f n ω‖ ∂P := integral_nonneg fun _ ↦ norm_nonneg _
  have h_inv_nn : 0 ≤ (√((1 - (ρ N : ℝ)) * N))⁻¹ := by positivity
  calc c / √((1 - (ρ N : ℝ)) * (Real.log (Real.log N)) ^ (1 / 2 : ℝ)) - 1
      = (√((1 - (ρ N : ℝ)) * N))⁻¹ *
          (c * √(N : ℝ) / (Real.log (Real.log N)) ^ (1 / 4 : ℝ) - √((1 - (ρ N : ℝ)) * N)) := by
        have hsqrt_ll : (Real.log (Real.log N)) ^ (1 / 4 : ℝ) =
            √((Real.log (Real.log N)) ^ (1 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hll_pos.le]
          congr 1; norm_num
        rw [hsqrt_ll, Real.sqrt_mul h1p_pos.le, Real.sqrt_mul h1p_pos.le]
        have hs1p : √(1 - (ρ N : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr h1p_pos).ne'
        have hsN : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
        have hsll : √((Real.log (Real.log N)) ^ (1 / 2 : ℝ)) ≠ 0 :=
          (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hll_pos _)).ne'
        field_simp [hs1p, hsN, hsll]
    _ ≤ (√((1 - (ρ N : ℝ)) * N))⁻¹ * ∫ ω, ‖∑ n ∈ A N, f n ω‖ ∂P :=
        mul_le_mul_of_nonneg_left h_unnorm_lb h_inv_nn
    _ ≤ (√((1 - (ρ N : ℝ)) * ((A N).card : ℝ)))⁻¹ * ∫ ω, ‖∑ n ∈ A N, f n ω‖ ∂P :=
        mul_le_mul_of_nonneg_right h_scale_ge h_int_nn

/-- **Remark 3(2) (`main.tex:184`, failure of $\mathcal{CN}(0, 1)$ at standard / $\sqrt{N}$
scaling)**: for any sequence $A_N \subseteq \{1, \dots, N\}$ with non-vanishing lower density
$|A_N| \ge c N$ ($c > 0$), neither $|A_N|^{-1/2} \sum_{n \in A_N} f(n)$ nor
$N^{-1/2} \sum_{n \in A_N} f(n)$ converges in distribution to $\mathcal{CN}(0, 1)$. -/
theorem remark_two_sqrtN_not_stdComplexGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) {A : ℕ → Finset ℕ}
    (hA : ∀ N, A N ⊆ Finset.Icc 1 N)
    (h_dense : ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c * N ≤ (A N).card) :
    ¬ TendstoInDistribution
        (fun N ω ↦ (((A N).card : ℝ).sqrt)⁻¹ • ∑ n ∈ A N, f n ω)
        atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure ∧
    (Tendsto (fun N : ℕ ↦ ((A N).card : ℝ) / (N : ℝ)) atTop (𝓝 1) →
      ¬ TendstoInDistribution
          (fun (N : ℕ) ω ↦ ((N : ℝ).sqrt)⁻¹ • ∑ n ∈ A N, f n ω)
          atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure) := by
  obtain ⟨c, hc, hcard_ge⟩ := h_dense
  have hnotA : ¬ TendstoInDistribution
      (fun N ω ↦ (((A N).card : ℝ).sqrt)⁻¹ • ∑ n ∈ A N, f n ω)
      atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure := by
    intro hconv
    have hzero := theorem_main hf hA hconv
    obtain ⟨N, hge, hlt⟩ := (hcard_ge.and (eventually_ge_atTop 1) |>.and
      (hzero.eventually (eventually_lt_nhds hc))).exists
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hge.2
    have hc_le : c ≤ ((A N).card : ℝ) / N := (le_div_iff₀ hN_pos).mpr hge.1
    exact not_lt_of_ge hc_le hlt
  refine ⟨hnotA, fun hratio hconvN ↦ ?_⟩
  let s : ℕ → Ω → ℝ := fun N _ ↦ √((N : ℝ) / ((A N).card : ℝ))
  have hs_lim : Tendsto (fun N : ℕ ↦ √((N : ℝ) / ((A N).card : ℝ))) atTop (𝓝 1) := by
    have hinv := hratio.inv₀ one_ne_zero
    simp only [inv_one, inv_div] at hinv
    simpa using hinv.sqrt
  have h_slutsky := hconvN.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (g := fun p : ℂ × ℝ ↦ p.2 • p.1) (continuous_snd.smul continuous_fst)
    (fun _ ↦ aemeasurable_const) (c := (1 : ℝ)) fun ε hε ↦ by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hs_lim.eventually (Metric.ball_mem_nhds 1 hε)] with N hN
      have h_empty : {ω : Ω | ε ≤ dist (s N ω) (1 : ℝ)} = ∅ := by
        ext ω
        simp only [s, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact hN
      rw [h_empty, measureReal_empty]
  have h_id_lim : (fun ω' : ℂ ↦ (1 : ℝ) • (id : ℂ → ℂ) ω') = id := by ext z; simp
  rw [h_id_lim] at h_slutsky
  have h_eq_ev : ∀ᶠ N : ℕ in atTop,
      (fun ω ↦ s N ω • (((N : ℝ).sqrt)⁻¹ • ∑ n ∈ A N, f n ω)) =
        fun ω ↦ (((A N).card : ℝ).sqrt)⁻¹ • ∑ n ∈ A N, f n ω := by
    filter_upwards [hcard_ge, eventually_ge_atTop 1] with N hge hN1
    have hN_pos : (0 : ℝ) < N := by positivity
    have hcard_pos : (0 : ℝ) < ((A N).card : ℝ) := lt_of_lt_of_le (mul_pos hc hN_pos) hge
    ext ω
    dsimp only [s]
    rw [smul_smul, Real.sqrt_div (Nat.cast_nonneg N)]
    have hsN : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
    have hsc : √((A N).card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hcard_pos).ne'
    congr 1
    field_simp [hsN, hsc]
  apply hnotA
  refine ⟨fun N ↦ hf.aemeasurable_smul_sum (fun _ hn ↦ (Finset.mem_Icc.mp (hA N hn)).1) _,
    h_slutsky.aemeasurable_limit, ?_⟩
  refine h_slutsky.tendsto.congr' ?_
  filter_upwards [h_eq_ev] with N hN
  exact ProbabilityMeasure.toMeasure_injective (by simp only [ProbabilityMeasure.coe_mk]; rw [hN])

/-- **Remark 3(2) (`main.tex:245-246`, sharpness of `(1 - ρ_N)⁻¹ = o((log log N)^{1/2})` for the
recentering shift)**: whenever `0 < c₀ ≤ ρ N < 1` eventually and `|A N| / (ρ N * N) → 1`, the
Section 2 recentering remainder $R_N = \frac{\rho_N}{\sqrt{(1 - \rho_N)|A_N|}} \sum_{n=1}^N f(n)$
vanishes in $L^1(P)$ **if and only if** $(1 - \rho_N)^{-1} = o((\log\log N)^{1/2})$. -/
theorem remark_two_shift_l1_tendsto_zero_iff
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) {ρ : ℕ → I} {A : ℕ → Finset ℕ}
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hρ_lb : ∀ᶠ N in atTop, c₀ ≤ (ρ N : ℝ))
    (hρ_lt : ∀ᶠ N in atTop, (ρ N : ℝ) < 1)
    (hcard : Tendsto (fun N ↦ ((A N).card : ℝ) / ((ρ N : ℝ) * N)) atTop (𝓝 1)) :
    Tendsto (fun N ↦ ∫ ω, ‖((ρ N : ℝ) / √((1 - (ρ N : ℝ)) * ((A N).card : ℝ))) •
        ∑ n ∈ Finset.Icc 1 N, f n ω‖ ∂P) atTop (𝓝 0) ↔
      (fun N ↦ (1 - (ρ N : ℝ))⁻¹) =o[atTop] fun N ↦ (Real.log (Real.log N)) ^ (1 / 2 : ℝ) := by
  obtain ⟨c, C, hc, _, hharper⟩ := steinhausIntervalMoment_bounds_from_three
  have hlog_top : Tendsto (fun N : ℕ ↦ Real.log (Real.log N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  let Rnorm : ℕ → ℝ := fun N ↦
    ∫ ω, ‖((ρ N : ℝ) / √((1 - (ρ N : ℝ)) * ((A N).card : ℝ))) •
      ∑ n ∈ Finset.Icc 1 N, f n ω‖ ∂P
  have h_bounds : ∀ᶠ N in atTop,
      (c * √(c₀ / 2)) * √((1 - (ρ N : ℝ))⁻¹ / (Real.log (Real.log N)) ^ (1 / 2 : ℝ)) ≤ Rnorm N ∧
      Rnorm N ≤
        (C * √(2 / c₀)) * √((1 - (ρ N : ℝ))⁻¹ / (Real.log (Real.log N)) ^ (1 / 2 : ℝ)) := by
    filter_upwards [hρ_lb, hρ_lt,
      hcard.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)),
      hlog_top.eventually_ge_atTop 1, eventually_ge_atTop 3] with N hlb hlt hrat hll hN3
    have h1p_pos : 0 < 1 - (ρ N : ℝ) := sub_pos.mpr hlt
    have hρ_pos : 0 < (ρ N : ℝ) := lt_of_lt_of_le hc₀ hlb
    have hN_pos : (0 : ℝ) < N := by positivity
    have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
    have h_mom_eq := integral_norm_sum_Icc_eq hf N
    have hR_eq : Rnorm N =
        ((ρ N : ℝ) / √((1 - (ρ N : ℝ)) * ((A N).card : ℝ))) * steinhausIntervalMoment (N : ℝ) := by
      dsimp only [Rnorm]
      have h_fn : (fun ω ↦ ‖((ρ N : ℝ) / √((1 - (ρ N : ℝ)) * ((A N).card : ℝ))) •
            ∑ n ∈ Finset.Icc 1 N, f n ω‖) =
          fun ω ↦ ((ρ N : ℝ) / √((1 - (ρ N : ℝ)) * ((A N).card : ℝ))) *
            ‖∑ n ∈ Finset.Icc 1 N, f n ω‖ := by
        ext ω
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρ_pos.le (Real.sqrt_nonneg _))]
      rw [h_fn, integral_const_mul, h_mom_eq]
    have h_fac_eq : ((ρ N : ℝ) / √((1 - (ρ N : ℝ)) * ((A N).card : ℝ))) *
          (√(N : ℝ) / (Real.log (Real.log N)) ^ (1 / 4 : ℝ)) =
        √((ρ N : ℝ) / (((A N).card : ℝ) / ((ρ N : ℝ) * N))) *
          √((1 - (ρ N : ℝ))⁻¹ / (Real.log (Real.log N)) ^ (1 / 2 : ℝ)) := by
      have h_card_eq : ((A N).card : ℝ) = (((A N).card : ℝ) / ((ρ N : ℝ) * N)) * ((ρ N : ℝ) * N) :=
        (div_mul_cancel₀ _ (mul_pos hρ_pos hN_pos).ne').symm
      have hsqrt_ll : (Real.log (Real.log N)) ^ (1 / 4 : ℝ) =
          √((Real.log (Real.log N)) ^ (1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hll_pos.le]
        congr 1; norm_num
      have hrat_pos : 0 < ((A N).card : ℝ) / ((ρ N : ℝ) * N) := by linarith [hrat.1]
      conv_lhs =>
        rw [hsqrt_ll, h_card_eq, Real.sqrt_mul h1p_pos.le, Real.sqrt_mul hrat_pos.le,
          Real.sqrt_mul hρ_pos.le]
      conv_rhs =>
        rw [Real.sqrt_div hρ_pos.le, Real.sqrt_div (inv_nonneg.mpr h1p_pos.le), Real.sqrt_inv]
      have hs1p : √(1 - (ρ N : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr h1p_pos).ne'
      have hsρ : √(ρ N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hρ_pos).ne'
      have hsrat : √(((A N).card : ℝ) / ((ρ N : ℝ) * N)) ≠ 0 :=
        (Real.sqrt_pos.mpr hrat_pos).ne'
      have hsN : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
      have hsll : √((Real.log (Real.log N)) ^ (1 / 2 : ℝ)) ≠ 0 :=
        (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hll_pos _)).ne'
      calc ((ρ N : ℝ) / (√(1 - (ρ N : ℝ)) * (√(((A N).card : ℝ) / ((ρ N : ℝ) * N)) *
            (√(ρ N : ℝ) * √(N : ℝ))))) *
            (√(N : ℝ) / √((Real.log (Real.log N)) ^ (1 / 2 : ℝ)))
          = ((√(ρ N : ℝ) * √(ρ N : ℝ)) /
              (√(1 - (ρ N : ℝ)) * √(((A N).card : ℝ) / ((ρ N : ℝ) * N)) * √(ρ N : ℝ) *
                √(N : ℝ))) *
              (√(N : ℝ) / √((Real.log (Real.log N)) ^ (1 / 2 : ℝ))) := by
            rw [Real.mul_self_sqrt hρ_pos.le]; ring
        _ = (√(ρ N : ℝ) / √(((A N).card : ℝ) / ((ρ N : ℝ) * N))) *
              ((√(1 - (ρ N : ℝ)))⁻¹ / √((Real.log (Real.log N)) ^ (1 / 2 : ℝ))) := by
            field_simp [hs1p, hsρ, hsrat, hsN, hsll]
    have h_pre_lo : √(c₀ / 2) ≤ √((ρ N : ℝ) / (((A N).card : ℝ) / ((ρ N : ℝ) * N))) := by
      refine Real.sqrt_le_sqrt ?_
      rw [div_eq_mul_inv (c₀ : ℝ), div_eq_mul_inv (ρ N : ℝ)]
      exact mul_le_mul hlb (inv_anti₀ (by linarith [hrat.1]) hrat.2.le) (by positivity)
        (by positivity)
    have h_pre_hi : √((ρ N : ℝ) / (((A N).card : ℝ) / ((ρ N : ℝ) * N))) ≤ √(2 / c₀) := by
      refine Real.sqrt_le_sqrt ?_
      rw [div_eq_mul_inv (ρ N : ℝ), div_eq_mul_inv (2 : ℝ)]
      have h_inv_le : (((A N).card : ℝ) / ((ρ N : ℝ) * N))⁻¹ ≤ 2 := by
        rw [inv_le_iff_one_le_mul₀' (by linarith [hrat.1])]
        linarith [hrat.1]
      have h_le2 : (ρ N : ℝ) * (((A N).card : ℝ) / ((ρ N : ℝ) * N))⁻¹ ≤ 1 * 2 :=
        mul_le_mul (ρ N).2.2 h_inv_le (by positivity) zero_le_one
      have h_le_c0 : (2 : ℝ) ≤ 2 * c₀⁻¹ :=
        le_mul_of_one_le_right zero_le_two ((one_le_inv₀ hc₀).mpr (hlb.trans hlt.le))
      linarith
    have hharper_N := hharper (N : ℝ) (by exact_mod_cast hN3)
    have h_coef_nn : 0 ≤ (ρ N : ℝ) / √((1 - (ρ N : ℝ)) * ((A N).card : ℝ)) := by positivity
    have h_rad_nn : 0 ≤ √((1 - (ρ N : ℝ))⁻¹ / (Real.log (Real.log N)) ^ (1 / 2 : ℝ)) :=
      Real.sqrt_nonneg _
    rw [hR_eq]
    refine ⟨?_, ?_⟩
    · calc (c * √(c₀ / 2)) * √((1 - (ρ N : ℝ))⁻¹ / (Real.log (Real.log N)) ^ (1 / 2 : ℝ))
          ≤ (c * √((ρ N : ℝ) / (((A N).card : ℝ) / ((ρ N : ℝ) * N)))) *
              √((1 - (ρ N : ℝ))⁻¹ / (Real.log (Real.log N)) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_pre_lo hc.le) h_rad_nn
        _ = c * (√((ρ N : ℝ) / (((A N).card : ℝ) / ((ρ N : ℝ) * N))) *
              √((1 - (ρ N : ℝ))⁻¹ / (Real.log (Real.log N)) ^ (1 / 2 : ℝ))) := mul_assoc _ _ _
        _ = ((ρ N : ℝ) / √((1 - (ρ N : ℝ)) * ((A N).card : ℝ))) *
              (c * √(N : ℝ) / (Real.log (Real.log N)) ^ (1 / 4 : ℝ)) := by
            rw [← h_fac_eq]; ring
        _ ≤ ((ρ N : ℝ) / √((1 - (ρ N : ℝ)) * ((A N).card : ℝ))) *
              steinhausIntervalMoment (N : ℝ) :=
            mul_le_mul_of_nonneg_left hharper_N.1 h_coef_nn
    · calc ((ρ N : ℝ) / √((1 - (ρ N : ℝ)) * ((A N).card : ℝ))) *
              steinhausIntervalMoment (N : ℝ)
          ≤ ((ρ N : ℝ) / √((1 - (ρ N : ℝ)) * ((A N).card : ℝ))) *
              (C * √(N : ℝ) / (Real.log (Real.log N)) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hharper_N.2 h_coef_nn
        _ = C * (((ρ N : ℝ) / √((1 - (ρ N : ℝ)) * ((A N).card : ℝ))) *
              (√(N : ℝ) / (Real.log (Real.log N)) ^ (1 / 4 : ℝ))) := by ring
        _ = (C * √((ρ N : ℝ) / (((A N).card : ℝ) / ((ρ N : ℝ) * N)))) *
              √((1 - (ρ N : ℝ))⁻¹ / (Real.log (Real.log N)) ^ (1 / 2 : ℝ)) := by
            rw [h_fac_eq, mul_assoc]
        _ ≤ (C * √(2 / c₀)) * √((1 - (ρ N : ℝ))⁻¹ / (Real.log (Real.log N)) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h_pre_hi
                (hc.le.trans (by linarith [hharper_N.1, hharper_N.2])))
              h_rad_nn
  constructor
  · intro hR_zero
    have hR_zero' : Tendsto Rnorm atTop (𝓝 0) := hR_zero
    have hc_mul_pos : 0 < c * √(c₀ / 2) := mul_pos hc (Real.sqrt_pos.mpr (by positivity))
    have h_scaled_zero : Tendsto (fun N ↦ (c * √(c₀ / 2))⁻¹ * Rnorm N) atTop (𝓝 0) := by
      simpa only [mul_zero] using hR_zero'.const_mul (c * √(c₀ / 2))⁻¹
    have hsqrt_zero : Tendsto
        (fun N ↦ √((1 - (ρ N : ℝ))⁻¹ / (Real.log (Real.log N)) ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _) ?_ h_scaled_zero
      filter_upwards [h_bounds] with N hN
      calc √((1 - (ρ N : ℝ))⁻¹ / (Real.log (Real.log N)) ^ (1 / 2 : ℝ))
          = (c * √(c₀ / 2))⁻¹ * ((c * √(c₀ / 2)) *
              √((1 - (ρ N : ℝ))⁻¹ / (Real.log (Real.log N)) ^ (1 / 2 : ℝ))) := by
            field_simp [hc_mul_pos.ne']
        _ ≤ (c * √(c₀ / 2))⁻¹ * Rnorm N := mul_le_mul_of_nonneg_left hN.1 (by positivity)
    have hquot_zero : Tendsto
        (fun N ↦ (1 - (ρ N : ℝ))⁻¹ / (Real.log (Real.log N)) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun N ↦
          (√((1 - (ρ N : ℝ))⁻¹ / (Real.log (Real.log N)) ^ (1 / 2 : ℝ))) ^ 2) atTop (𝓝 0) := by
        simpa using hsqrt_zero.pow 2
      refine hsq.congr' ?_
      filter_upwards [hρ_lt, hlog_top.eventually_ge_atTop 1] with N hlt hll
      have h1p_pos : 0 < 1 - (ρ N : ℝ) := sub_pos.mpr hlt
      have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
      exact Real.sq_sqrt (div_nonneg (inv_nonneg.mpr h1p_pos.le)
        (Real.rpow_nonneg hll_pos.le _))
    refine isLittleO_of_tendsto' ?_ hquot_zero
    filter_upwards [hlog_top.eventually_ge_atTop 1] with N hll h0
    have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
    exact absurd h0 (Real.rpow_pos_of_pos hll_pos _).ne'
  · intro ho
    have h_upper : Tendsto (fun N ↦
        (C * √(2 / c₀)) * √((1 - (ρ N : ℝ))⁻¹ / (Real.log (Real.log N)) ^ (1 / 2 : ℝ)))
        atTop (𝓝 0) := by
      simpa using ho.tendsto_div_nhds_zero.sqrt.const_mul (C * √(2 / c₀))
    change Tendsto Rnorm atTop (𝓝 0)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      ?_ h_upper
    filter_upwards [h_bounds] with N hN
    exact hN.2

end Papers.arxiv_2605_21737

end
