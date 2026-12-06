module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanhe Zhang, Jason D. Lee, Fanghui Liu,
   "AI4SLT: Empirical Processes in Lean 4 for Formal Statistical Learning Theory",
   arXiv:2602.02285 (v2), https://arxiv.org/abs/2602.02285. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2602_02285.Dudley

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Non-Vacuity Witness and Stage-1 Counterexample Disproofs for Dudley's Theorem

This module provides a joint non-vacuity witness for `Papers.arxiv_2602_02285.dudley` on the
centered 1D Gaussian process $X_t(\omega) = t \omega$ over $s = [0, 1]$, together with
standard-Lean-axioms counterexample disproofs for the off-by-one Stage-1 index $R_{K+1}(s, D)$ in
`app/techniques.tex:26, 40`.

## Main declarations

- `Papers.arxiv_2602_02285.dudley_nonvacuous`: joint non-vacuity witness showing all hypotheses
  of `dudley` hold simultaneously with strictly positive integrable expected supremum.
- `Papers.arxiv_2602_02285.dudley_stage1_R_K_plus_one_false`: counterexample disproving the
  Stage-1 finite-net bound with upper index $R_{K+1}(s, D)$ under all standing hypotheses of
  `dudley`.
- `Papers.arxiv_2602_02285.dudley_stage1_reindexing_R_K_plus_one_false`: counterexample disproving
  the Stage-1 re-indexing inequality with upper index $R_{K+1}(s, D)$.

## Source correspondence

Corresponds to Appendix B (`app/techniques.tex:26, 40`, `arXiv:2602.02285v2`).

## Formalization notes

- `app/techniques.tex:26, 40` (`arXiv:2602.02285v2`): Stage 1
  states the finite-net chaining bound with $R_{K+1}(s, D)$ (line 26) and the re-indexing step
  $\sum_{k=0}^{K-1} \varepsilon_k \sqrt{2 \log N(\varepsilon_{k+2}, s, d)} \le
  4\sqrt{2}\, R_{K+1}(s, D)$ (line 40). Both fail at $K = 1$ on
  $s = \{0, 3/4\} \subseteq \mathbb{R}$, $D = 1$, $t_0 = 0$, $\sigma = 1$,
  $X_t(\omega) = t \omega$ under $\mathcal{N}(0, 1)$, as proved in
  `dudley_stage1_R_K_plus_one_false` and `dudley_stage1_reindexing_R_K_plus_one_false`. The sharp
  repair (`dudley_stage1_dyadicNets`) replaces $R_{K+1}$ with $R_{K+2}$; all downstream results
  (`dudley_stage1_finset`, `dudley`) hold verbatim.
-/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2602_02285

private lemma log_natCast_mono {m n : ℕ} (hmn : m ≤ n) :
    Real.log (m : ℝ) ≤ Real.log (n : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simpa using Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)
  · exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast hmn)

private lemma iSup_prop_of_true {p : Prop} (hp : p) (a : ℝ) :
    (⨆ (_ : p), a) = a := by
  change sSup (Set.range (fun _ : p ↦ a)) = a
  have hr : Set.range (fun _ : p ↦ a) = {a} := by ext x; simp [hp]
  rw [hr, csSup_singleton]

private lemma iSup_prop_of_false {p : Prop} (hp : ¬ p) (a : ℝ) :
    (⨆ (_ : p), a) = 0 := by
  change sSup (Set.range (fun _ : p ↦ a)) = 0
  have hr : Set.range (fun _ : p ↦ a) = ∅ := by ext x; simp [hp]
  rw [hr, Real.sSup_empty]

private lemma iSup_biSup_eq_iSup_subtype {A : Type*} {s : Set A} {t₀ : A} (ht₀ : t₀ ∈ s)
    {g : A → ℝ} (hg₀ : g t₀ = 0) :
    (⨆ t ∈ s, g t) = ⨆ x : ↥s, g x.1 := by
  change sSup (Set.range (fun t : A ↦ ⨆ (_ : t ∈ s), g t)) = sSup (Set.range (fun x : ↥s ↦ g x.1))
  congr 1
  ext y
  simp only [Set.mem_range]
  constructor
  · rintro ⟨t, rfl⟩
    by_cases ht : t ∈ s
    · exact ⟨⟨t, ht⟩, (iSup_prop_of_true ht (g t)).symm⟩
    · exact ⟨⟨t₀, ht₀⟩, hg₀.trans (iSup_prop_of_false ht (g t)).symm⟩
  · rintro ⟨⟨t, ht⟩, rfl⟩
    exact ⟨t, iSup_prop_of_true ht (g t)⟩


/-! ### 5. Non-Vacuity Witness and Stage-1 Off-by-One Counterexample Disproofs -/

private lemma stdGaussian_int_exp (t s l : ℝ) :
    Integrable (fun ω : ℝ ↦ Real.exp (l * (t * ω - s * ω)))
      (ProbabilityTheory.gaussianReal 0 1) := by
  have heq : (fun ω : ℝ ↦ Real.exp (l * (t * ω - s * ω))) =
      fun ω : ℝ ↦ Real.exp ((l * (t - s)) * ω) := funext fun ω ↦ by ring_nf
  rw [heq]
  exact ProbabilityTheory.integrable_exp_mul_gaussianReal (l * (t - s))

private lemma stdGaussian_isSubGaussianProcess :
    IsSubGaussianProcess (ProbabilityTheory.gaussianReal 0 1) (fun t ω : ℝ ↦ t * ω) 1 := by
  intro s t l
  have heq : (fun ω : ℝ ↦ Real.exp (l * (s * ω - t * ω))) =
      fun ω : ℝ ↦ Real.exp ((l * (s - t)) * id ω) := funext fun ω ↦ by simp; ring_nf
  rw [heq]
  have hmgf : ∫ ω : ℝ, Real.exp ((l * (s - t)) * id ω) ∂(ProbabilityTheory.gaussianReal 0 1) =
      ProbabilityTheory.mgf id (ProbabilityTheory.gaussianReal 0 1) (l * (s - t)) := rfl
  rw [hmgf, ProbabilityTheory.mgf_id_gaussianReal]
  refine le_of_eq (congrArg Real.exp ?_)
  rw [Real.dist_eq, sq_abs]
  norm_num
  ring

private lemma integral_max_zero_gaussianReal_pos :
    0 < ∫ ω : ℝ, max 0 ω ∂(ProbabilityTheory.gaussianReal 0 1) := by
  let μ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  have hint : Integrable (fun ω : ℝ ↦ max 0 ω) μ := by
    refine (ProbabilityTheory.integrable_exp_mul_gaussianReal 1).mono'
      (measurable_const.max measurable_id).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (le_max_left 0 ω), one_mul]
    exact max_le (Real.exp_nonneg ω) (by linarith [Real.add_one_le_exp ω])
  have hint_ind : Integrable ((Set.Ioi (1 : ℝ)).indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
  have hle : ∫ ω : ℝ, (Set.Ioi (1 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ ≤
      ∫ ω : ℝ, max 0 ω ∂μ := by
    refine integral_mono hint_ind hint fun ω ↦ ?_
    by_cases hω : ω ∈ Set.Ioi (1 : ℝ)
    · rw [Set.indicator_of_mem hω]
      exact le_trans (Set.mem_Ioi.mp hω).le (le_max_right 0 ω)
    · rw [Set.indicator_of_notMem hω]
      exact le_max_left 0 ω
  have hmeas_pos : 0 < μ (Set.Ioi (1 : ℝ)) := by
    rw [ProbabilityTheory.gaussianReal_apply 0 one_ne_zero,
      lintegral_pos_iff_support (ProbabilityTheory.measurable_gaussianPDF 0 1)]
    have hsupp : Function.support (ProbabilityTheory.gaussianPDF 0 1) = Set.univ := by
      ext x
      simp
    rw [hsupp, Measure.restrict_apply_univ, Real.volume_Ioi]
    exact WithTop.top_pos
  have hind_pos : 0 < ∫ ω : ℝ, (Set.Ioi (1 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
    rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_one, Measure.real_def]
    exact ENNReal.toReal_pos hmeas_pos.ne' (measure_ne_top μ _)
  exact hind_pos.trans_le hle

private lemma entropyIntegralENNReal_Icc_zero_one_ne_top :
    entropyIntegralENNReal (Set.Icc (0 : ℝ) 1) 1 ≠ ⊤ := by
  have hrpow : IntegrableOn (fun x : ℝ ↦ Real.sqrt 3 * x ^ (-(1 / 2 : ℝ)))
      (Set.Ioc 0 1) volume :=
    (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
      (by norm_num : (-1 : ℝ) < -(1 / 2))).1.const_mul (Real.sqrt 3)
  have hdom : ∀ eps ∈ Set.Ioc (0 : ℝ) 1,
      ENNReal.ofReal (sqrtEntropy eps (Set.Icc (0 : ℝ) 1)) ≤
        ‖Real.sqrt 3 * eps ^ (-(1 / 2 : ℝ))‖ₑ := by
    intro eps heps
    let m : ℕ := ⌈1 / eps⌉₊
    let t : Finset ℝ := (Finset.range (m + 1)).image (fun i : ℕ ↦ (i : ℝ) * eps)
    have ht : IsENet t eps (Set.Icc (0 : ℝ) 1) := by
      rw [isENet_iff]
      intro y hy
      let i : ℕ := ⌊y / eps⌋₊
      have hi_le : i ≤ m := by
        refine Nat.floor_le_of_le ?_
        exact (div_le_div_of_nonneg_right hy.2 heps.1.le).trans (Nat.le_ceil (1 / eps))
      refine ⟨(i : ℝ) * eps,
        Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi_le)), ?_⟩
      have hlo : (i : ℝ) * eps ≤ y :=
        (le_div_iff₀ heps.1).mp (Nat.floor_le (div_nonneg hy.1 heps.1.le))
      have hhi : y < ((i : ℝ) + 1) * eps :=
        (div_lt_iff₀ heps.1).mp (Nat.lt_floor_add_one (y / eps))
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]
      linarith
    have hcov_le : coveringNumber eps (Set.Icc (0 : ℝ) 1) ≤ ((m + 1 : ℕ) : WithTop ℕ) :=
      (coveringNumber_le_card ht).trans
        (WithTop.coe_le_coe.mpr (Finset.card_image_le.trans (by simp)))
    have hcov_fin : coveringNumber eps (Set.Icc (0 : ℝ) 1) < ⊤ :=
      hcov_le.trans_lt (WithTop.coe_lt_top (m + 1))
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hcov_fin.ne
    have hn_le : n ≤ m + 1 := WithTop.coe_le_coe.mp (hn.trans_le hcov_le)
    have hlog_le : metricEntropy eps (Set.Icc (0 : ℝ) 1) ≤ 3 / eps := by
      rw [metricEntropy_eq_log_of_coe hn.symm]
      have h1 : Real.log (n : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) := log_natCast_mono hn_le
      have h2 : Real.log ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))]
      have hm_lt : (m : ℝ) < 1 / eps + 1 :=
        Nat.ceil_lt_add_one (div_nonneg zero_le_one heps.1.le)
      have hone_le : (1 : ℝ) ≤ 1 / eps := (one_le_div heps.1).mpr heps.2
      have h3 : ((m + 1 : ℕ) : ℝ) ≤ 3 / eps := by
        push_cast
        linarith [show (3 : ℝ) / eps = 1 / eps + 2 * (1 / eps) by ring]
      exact (h1.trans h2).trans h3
    have hsqrt_le : sqrtEntropy eps (Set.Icc (0 : ℝ) 1) ≤
        Real.sqrt 3 * eps ^ (-(1 / 2 : ℝ)) := by
      calc sqrtEntropy eps (Set.Icc (0 : ℝ) 1)
        _ ≤ Real.sqrt (3 / eps) := Real.sqrt_le_sqrt hlog_le
        _ = Real.sqrt 3 * eps ^ (-(1 / 2 : ℝ)) := by
          rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_eq_rpow eps,
            Real.rpow_neg heps.1.le, div_eq_mul_inv]
    have hnonneg : 0 ≤ Real.sqrt 3 * eps ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg heps.1.le _)
    rw [Real.eNorm_eq_ofReal hnonneg]
    exact ENNReal.ofReal_le_ofReal hsqrt_le
  have hlt : entropyIntegralENNReal (Set.Icc (0 : ℝ) 1) 1 < ⊤ := by
    rw [entropyIntegralENNReal_def]
    calc ∫⁻ eps in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (sqrtEntropy eps (Set.Icc (0 : ℝ) 1))
      _ ≤ ∫⁻ eps in Set.Ioc (0 : ℝ) 1, ‖Real.sqrt 3 * eps ^ (-(1 / 2 : ℝ))‖ₑ :=
        setLIntegral_mono' measurableSet_Ioc hdom
      _ < ⊤ := hrpow.2
  exact hlt.ne

/-- Non-vacuity witness for `dudley`: the centered 1D Gaussian process $X_t(\omega) = t \omega$ on
$s = [0, 1] \subseteq \mathbb{R}$ under $\mu = \mathcal{N}(0, 1)$ jointly satisfies all hypotheses
of `dudley`, has integrable and strictly positive expected supremum, and obeys the Dudley entropy
integral bound. -/
theorem dudley_nonvacuous :
    let μ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
    let X : ℝ → ℝ → ℝ := fun t ω ↦ t * ω
    let s : Set ℝ := Set.Icc 0 1
    (0 < (1 : ℝ)) ∧
    IsSubGaussianProcess μ X 1 ∧
    TotallyBounded s ∧
    Metric.diam s ≤ 1 ∧
    (0 : ℝ) ∈ s ∧
    (∀ ω, X 0 ω = 0) ∧
    (∀ t, Measurable (X t)) ∧
    (∀ t u l : ℝ, Integrable (fun ω ↦ Real.exp (l * (X t ω - X u ω))) μ) ∧
    entropyIntegralENNReal s 1 ≠ ⊤ ∧
    (∀ ω, Continuous (fun t : ↥s ↦ X t.1 ω)) ∧
    Integrable (fun ω ↦ ⨆ t ∈ s, X t ω) μ ∧
    0 < ∫ ω, ⨆ t ∈ s, X t ω ∂μ ∧
    ∫ ω, ⨆ t ∈ s, X t ω ∂μ ≤ (12 * Real.sqrt 2) * 1 * entropyIntegral s 1 := by
  let μ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let X : ℝ → ℝ → ℝ := fun t ω ↦ t * ω
  let s : Set ℝ := Set.Icc 0 1
  have hσ : (0 : ℝ) < 1 := zero_lt_one
  have hX : IsSubGaussianProcess μ X 1 := stdGaussian_isSubGaussianProcess
  have hs : TotallyBounded s := isCompact_Icc.totallyBounded
  have hdiam : Metric.diam s ≤ 1 := by
    refine Metric.diam_le_of_forall_dist_le zero_le_one fun x hx y hy ↦ ?_
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have ht₀ : (0 : ℝ) ∈ s := ⟨le_rfl, zero_le_one⟩
  have hcenter : ∀ ω : ℝ, X 0 ω = 0 := fun ω ↦ zero_mul ω
  have hX_meas : ∀ t : ℝ, Measurable (X t) := fun t ↦ measurable_const.mul measurable_id
  have hX_int_exp : ∀ t u l : ℝ, Integrable (fun ω ↦ Real.exp (l * (X t ω - X u ω))) μ :=
    stdGaussian_int_exp
  have hfinite : entropyIntegralENNReal s 1 ≠ ⊤ := entropyIntegralENNReal_Icc_zero_one_ne_top
  have hcont : ∀ ω : ℝ, Continuous (fun t : ↥s ↦ X t.1 ω) := fun ω ↦
    continuous_subtype_val.mul continuous_const
  have hint : Integrable (fun ω ↦ ⨆ t ∈ s, X t ω) μ :=
    integrable_iSup_of_dudley hσ hX hs hσ hdiam 0 ht₀ hcenter hX_meas hX_int_exp hfinite hcont
  have hsup_eq : ∀ ω : ℝ, (⨆ t ∈ s, X t ω) = max 0 ω := fun ω ↦ by
    rw [iSup_biSup_eq_iSup_subtype ht₀ (hcenter ω)]
    refine le_antisymm (ciSup_le fun x ↦ ?_) ?_
    · rcases le_total 0 ω with hω | hω
      · exact (mul_le_of_le_one_left hω x.2.2).trans (le_max_right 0 ω)
      · exact (mul_nonpos_of_nonneg_of_nonpos x.2.1 hω).trans (le_max_left 0 ω)
    · have hbdd : BddAbove (Set.range fun x : ↥s ↦ X x.1 ω) := ⟨max 0 ω, by
        rintro _ ⟨x, rfl⟩
        rcases le_total 0 ω with hω | hω
        · exact (mul_le_of_le_one_left hω x.2.2).trans (le_max_right 0 ω)
        · exact (mul_nonpos_of_nonneg_of_nonpos x.2.1 hω).trans (le_max_left 0 ω)⟩
      refine max_le ?_ ?_
      · simpa [X] using le_ciSup hbdd ⟨0, ht₀⟩
      · simpa [X] using le_ciSup hbdd ⟨1, ⟨zero_le_one, le_rfl⟩⟩
  have hpos : 0 < ∫ ω, ⨆ t ∈ s, X t ω ∂μ := by
    simp_rw [hsup_eq]
    exact integral_max_zero_gaussianReal_pos
  have hdud := dudley hσ hX hs hσ hdiam 0 ht₀ hcenter hX_meas hX_int_exp hfinite hcont
  exact ⟨hσ, hX, hs, hdiam, ht₀, hcenter, hX_meas, hX_int_exp, hfinite, hcont, hint, hpos, hdud⟩

private lemma twoPoint_covering_facts :
    let s : Set ℝ := {0, (3 / 4 : ℝ)}
    coveringNumber 1 s = 1 ∧
    coveringNumber (1 / 2) s = 1 ∧
    coveringNumber (1 / 4) s = 2 ∧
    dyadicSum s 1 2 = 0 ∧
    entropyIntegralENNReal s 1 ≠ ⊤ := by
  let s : Set ℝ := {0, (3 / 4 : ℝ)}
  have hs_ne : s.Nonempty := ⟨0, by simp [s]⟩
  have hcov_half : coveringNumber (1 / 2) s = 1 := by
    refine le_antisymm ?_ (one_le_coveringNumber_of_nonempty hs_ne (1 / 2))
    have hnet : IsENet ({(3 / 8 : ℝ)} : Finset ℝ) (1 / 2) s := by
      rw [isENet_iff]
      intro y hy
      refine ⟨3 / 8, Finset.mem_singleton_self _, ?_⟩
      rcases Set.mem_insert_iff.mp hy with rfl | hy'
      · rw [Real.dist_eq]; norm_num
      · rw [Set.mem_singleton_iff.mp hy', Real.dist_eq]; norm_num
    simpa using coveringNumber_le_card hnet
  have hcov_one : coveringNumber 1 s = 1 :=
    le_antisymm ((coveringNumber_anti (by norm_num : (1 / 2 : ℝ) ≤ 1) s).trans_eq hcov_half)
      (one_le_coveringNumber_of_nonempty hs_ne 1)
  have hcov_quarter : coveringNumber (1 / 4) s = 2 := by
    refine le_antisymm ?_ ?_
    · have hnet : IsENet ({0, (3 / 4 : ℝ)} : Finset ℝ) (1 / 4) s := by
        rw [isENet_iff]
        intro y hy
        rcases Set.mem_insert_iff.mp hy with rfl | hy'
        · exact ⟨0, by simp, by norm_num⟩
        · rw [Set.mem_singleton_iff.mp hy']
          exact ⟨3 / 4, by simp, by norm_num⟩
      have hcard : ({0, (3 / 4 : ℝ)} : Finset ℝ).card = 2 := by
        rw [Finset.card_pair (by norm_num)]
      simpa [hcard] using coveringNumber_le_card hnet
    · rw [coveringNumber_def]
      refine le_sInf fun n hn ↦ ?_
      rcases hn with ⟨t, ht, rfl⟩
      obtain ⟨x₀, hx₀, hd₀⟩ := isENet_iff.mp ht 0 (by simp [s])
      obtain ⟨x₁, hx₁, hd₁⟩ := isENet_iff.mp ht (3 / 4) (by simp [s])
      have hne : x₀ ≠ x₁ := by
        rintro rfl
        have htri : dist (0 : ℝ) (3 / 4) ≤ dist 0 x₀ + dist (3 / 4) x₀ :=
          dist_triangle_right 0 (3 / 4) x₀
        have h0 : dist (0 : ℝ) (3 / 4) = 3 / 4 := by rw [Real.dist_eq]; norm_num
        linarith
      have hsub : ({x₀, x₁} : Finset ℝ) ⊆ t := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hx₀
        · exact (Finset.mem_singleton.mp hz') ▸ hx₁
      have h2 : 2 ≤ t.card := by
        rw [← Finset.card_pair hne]
        exact Finset.card_le_card hsub
      exact WithTop.coe_le_coe.mpr h2
  have hdyadic : dyadicSum s 1 2 = 0 := by
    rw [dyadicSum_def, Finset.sum_range_succ, Finset.sum_range_one]
    have hs0 : dyadicScale 1 0 = 1 := dyadicScale_zero 1
    have hs1 : dyadicScale 1 1 = 1 / 2 := by rw [dyadicScale_succ, dyadicScale_zero]
    have hcov_one' : coveringNumber 1 s = ((1 : ℕ) : WithTop ℕ) := hcov_one
    have hcov_half' : coveringNumber (1 / 2) s = ((1 : ℕ) : WithTop ℕ) := hcov_half
    rw [hs0, hs1, sqrtEntropy_def, sqrtEntropy_def,
      metricEntropy_eq_log_of_coe hcov_one', metricEntropy_eq_log_of_coe hcov_half']
    simp
  have hfin : entropyIntegralENNReal s 1 ≠ ⊤ := by
    have hbound : ∀ eps ∈ Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (sqrtEntropy eps s) ≤ ENNReal.ofReal (Real.sqrt (Real.log 2)) := by
      intro eps heps
      have hnet : IsENet ({0, (3 / 4 : ℝ)} : Finset ℝ) eps s := by
        rw [isENet_iff]
        intro y hy
        rcases Set.mem_insert_iff.mp hy with rfl | hy'
        · exact ⟨0, by simp, by simpa using heps.1.le⟩
        · rw [Set.mem_singleton_iff.mp hy']
          exact ⟨3 / 4, by simp, by simpa using heps.1.le⟩
      have hle : coveringNumber eps s ≤ (2 : WithTop ℕ) := by
        have hcard : ({0, (3 / 4 : ℝ)} : Finset ℝ).card = 2 :=
          Finset.card_pair (by norm_num)
        simpa [hcard] using coveringNumber_le_card hnet
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (hle.trans_lt (WithTop.coe_lt_top 2)).ne
      have hn_le : n ≤ 2 := WithTop.coe_le_coe.mp (hn.trans_le hle)
      refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
      rw [metricEntropy_eq_log_of_coe hn.symm]
      exact_mod_cast log_natCast_mono hn_le
    have hlt : entropyIntegralENNReal s 1 < ⊤ := by
      rw [entropyIntegralENNReal_def]
      calc ∫⁻ eps in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (sqrtEntropy eps s)
        _ ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt (Real.log 2)) :=
          setLIntegral_mono' measurableSet_Ioc hbound
        _ = ENNReal.ofReal (Real.sqrt (Real.log 2)) * volume (Set.Ioc (0 : ℝ) 1) :=
          setLIntegral_const _ _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by rw [Real.volume_Ioc]; simp)
    exact hlt.ne
  exact ⟨hcov_one, hcov_half, hcov_quarter, hdyadic, hfin⟩

/-- Counterexample to the Stage-1 finite-net chaining bound with upper index $K + 1$
(`app/techniques.tex:26`, `arXiv:2602.02285v2`): the bound fails in general if the upper index
$K + 2$ in `dudley_stage1_dyadicNets` is replaced by $K + 1$, even under all standing hypotheses
of `dudley`. Counterexample: $s = \{0, 3/4\} \subseteq \mathbb{R}$, $D = 1$, $t_0 = 0$,
$\sigma = 1$, $X_t(\omega) = t \omega$ under $\mathcal{N}(0, 1)$, $K = 1$. -/
theorem dudley_stage1_R_K_plus_one_false :
    ¬ (∀ {Ω A : Type} [MeasurableSpace Ω] [PseudoMetricSpace A]
        {μ : Measure Ω} [IsProbabilityMeasure μ] {X : A → Ω → ℝ} {σ : ℝ},
        0 < σ → IsSubGaussianProcess μ X σ →
        ∀ {s : Set A}, TotallyBounded s →
        ∀ {D : ℝ}, 0 < D → Metric.diam s ≤ D →
        ∀ (t₀ : A) (ht₀ : t₀ ∈ s),
        (∀ ω, X t₀ ω = 0) →
        (∀ t, Measurable (X t)) →
        (∀ t u : A, ∀ l : ℝ,
          Integrable (fun ω ↦ Real.exp (l * (X t ω - X u ω))) μ) →
        entropyIntegralENNReal s D ≠ ⊤ →
        (∀ ω, Continuous (fun t : ↥s ↦ X t.1 ω)) →
        ∀ (N : DyadicNets s D) (K : ℕ),
          ∫ ω, (N.net K).sup' (N.nonempty ⟨t₀, ht₀⟩ K) (fun u ↦ X u ω - X t₀ ω) ∂μ ≤
            (6 * Real.sqrt 2) * σ * dyadicSum s D (K + 1)) := by
  intro hfalse
  let s : Set ℝ := {0, (3 / 4 : ℝ)}
  let μ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let X : ℝ → ℝ → ℝ := fun t ω ↦ t * ω
  obtain ⟨_, _, hcov_quarter, hdyadic, hfin⟩ := twoPoint_covering_facts
  have hs_ne : s.Nonempty := ⟨0, by simp [s]⟩
  have hs_tb : TotallyBounded s := (Set.toFinite s).totallyBounded
  have hdiam : Metric.diam s ≤ 1 := by
    refine Metric.diam_le_of_forall_dist_le zero_le_one fun x hx y hy ↦ ?_
    rcases Set.mem_insert_iff.mp hx with rfl | hx' <;>
      rcases Set.mem_insert_iff.mp hy with rfl | hy'
    · simp
    · rw [Set.mem_singleton_iff.mp hy', Real.dist_eq]; norm_num
    · rw [Set.mem_singleton_iff.mp hx', Real.dist_eq]; norm_num
    · rw [Set.mem_singleton_iff.mp hx', Set.mem_singleton_iff.mp hy']; simp
  let N : DyadicNets s 1 := {
    net := fun k ↦ match k with
      | 0 => {0}
      | _ + 1 => {0, (3 / 4 : ℝ)}
    net_subset := fun k x hx ↦ by
      cases k with
      | zero => simp [s, Finset.mem_singleton.mp (Finset.mem_coe.mp hx)]
      | succ k =>
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx'
        · simp [s]
        · simp [s, Finset.mem_singleton.mp hx']
    isENet := fun k ↦ by
      rw [isENet_iff]
      intro y hy
      cases k with
      | zero =>
        refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
        rw [dyadicScale_zero]
        rcases Set.mem_insert_iff.mp hy with rfl | hy'
        · simp
        · rw [Set.mem_singleton_iff.mp hy', Real.dist_eq]; norm_num
      | succ k =>
        rcases Set.mem_insert_iff.mp hy with rfl | hy'
        · exact ⟨0, by simp, by simpa using dyadicScale_nonneg zero_le_one (k + 1)⟩
        · rw [Set.mem_singleton_iff.mp hy']
          exact ⟨3 / 4, by simp, by simpa using dyadicScale_nonneg zero_le_one (k + 1)⟩
    card_le := fun k ↦ by
      cases k with
      | zero =>
        simpa using one_le_coveringNumber_of_nonempty hs_ne (dyadicScale 1 1)
      | succ k =>
        have hscale : dyadicScale 1 (k + 2) ≤ 1 / 4 := by
          rw [dyadicScale_def, one_mul]
          calc ((2 : ℝ)⁻¹) ^ (k + 2)
            _ ≤ ((2 : ℝ)⁻¹) ^ 2 :=
              pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
            _ = 1 / 4 := by norm_num
        have h2_le : (2 : WithTop ℕ) ≤ coveringNumber (dyadicScale 1 (k + 2)) s :=
          hcov_quarter ▸ coveringNumber_anti hscale s
        have hcard : ({0, (3 / 4 : ℝ)} : Finset ℝ).card = 2 := Finset.card_pair (by norm_num)
        simpa [hcard] using h2_le
  }
  have hbound := hfalse (Ω := ℝ) (A := ℝ) (μ := μ) (X := X) (σ := 1) zero_lt_one
    stdGaussian_isSubGaussianProcess hs_tb zero_lt_one hdiam 0 (by simp [s])
    (fun ω ↦ zero_mul ω) (fun t ↦ measurable_const.mul measurable_id)
    stdGaussian_int_exp hfin (fun ω ↦ continuous_subtype_val.mul continuous_const) N 1
  rw [hdyadic, mul_zero] at hbound
  have hsup_eq : ∀ ω : ℝ,
      (N.net 1).sup' (N.nonempty hs_ne 1) (fun u ↦ X u ω - X 0 ω) =
        (3 / 4 : ℝ) * max 0 ω := fun ω ↦ by
    change ({0, (3 / 4 : ℝ)} : Finset ℝ).sup' _ (fun u ↦ u * ω - 0 * ω) = (3 / 4 : ℝ) * max 0 ω
    rw [Finset.sup'_insert (Finset.singleton_nonempty _), Finset.sup'_singleton]
    simp only [zero_mul, sub_zero]
    change max (0 : ℝ) ((3 / 4 : ℝ) * ω) = (3 / 4 : ℝ) * max 0 ω
    rw [mul_max_of_nonneg 0 ω (by norm_num : (0 : ℝ) ≤ 3 / 4), mul_zero]
  simp_rw [hsup_eq] at hbound
  rw [integral_const_mul] at hbound
  have hpos : 0 < (3 / 4 : ℝ) * ∫ ω : ℝ, max 0 ω ∂μ :=
    mul_pos (by norm_num) integral_max_zero_gaussianReal_pos
  linarith

/-- Counterexample to the Stage-1 re-indexing inequality with upper index $K + 1$
(`app/techniques.tex:40`, `arXiv:2602.02285v2`): the inequality
$\sum_{k=0}^{K-1} \varepsilon_k \sqrt{2 \log N(\varepsilon_{k+2}, s, d)} \le
4\sqrt{2}\, R_{K+1}(s, D)$ fails at $K = 1$ on $s = \{0, 3/4\} \subseteq \mathbb{R}$, $D = 1$,
where the left-hand side is $\sqrt{2 \log 2} > 0$ and $R_2(s, 1) = 0$. -/
theorem dudley_stage1_reindexing_R_K_plus_one_false :
    ¬ (∀ {A : Type} [PseudoMetricSpace A] {s : Set A},
        TotallyBounded s → s.Nonempty →
        ∀ {D : ℝ}, 0 < D → Metric.diam s ≤ D →
        entropyIntegralENNReal s D ≠ ⊤ →
        ∀ K : ℕ,
          ∑ k ∈ Finset.range K,
            dyadicScale D k * Real.sqrt (2 * metricEntropy (dyadicScale D (k + 2)) s) ≤
            (4 * Real.sqrt 2) * dyadicSum s D (K + 1)) := by
  intro hfalse
  let s : Set ℝ := {0, (3 / 4 : ℝ)}
  obtain ⟨_, _, hcov_quarter, hdyadic, hfin⟩ := twoPoint_covering_facts
  have hdiam : Metric.diam s ≤ 1 := by
    refine Metric.diam_le_of_forall_dist_le zero_le_one fun x hx y hy ↦ ?_
    rcases Set.mem_insert_iff.mp hx with rfl | hx' <;>
      rcases Set.mem_insert_iff.mp hy with rfl | hy'
    · simp
    · rw [Set.mem_singleton_iff.mp hy', Real.dist_eq]; norm_num
    · rw [Set.mem_singleton_iff.mp hx', Real.dist_eq]; norm_num
    · rw [Set.mem_singleton_iff.mp hx', Set.mem_singleton_iff.mp hy']; simp
  have hbound := hfalse (A := ℝ) (s := s) (Set.toFinite s).totallyBounded ⟨0, by simp [s]⟩
    zero_lt_one hdiam hfin 1
  rw [Finset.sum_range_one, dyadicScale_zero, one_mul, hdyadic, mul_zero] at hbound
  have hs2 : dyadicScale 1 2 = 1 / 4 := by rw [dyadicScale_def]; norm_num
  rw [hs2, metricEntropy_eq_log_of_coe hcov_quarter] at hbound
  have hpos : 0 < Real.sqrt (2 * Real.log (2 : ℕ)) :=
    Real.sqrt_pos.mpr (mul_pos zero_lt_two (Real.log_pos (by norm_num)))
  linarith

end Papers.arxiv_2602_02285
