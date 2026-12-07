module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanhe Zhang, Jason D. Lee, Fanghui Liu,
   "AI4SLT: Empirical Processes in Lean 4 for Formal Statistical Learning Theory",
   arXiv:2602.02285 (v1), https://arxiv.org/abs/2602.02285. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import PaperLib.Statistics.HighDimensional.SubgaussianProcess
public import Papers.arxiv_2602_02285.MetricEntropy

/-!
# Dudley's Entropy Integral Bound for Sub-Gaussian Processes

Formalization of sub-Gaussian increment processes, Pisier's finite maximum bound, dyadic net
hierarchies with recursive projections, and the three-stage chaining proof of Dudley's metric
entropy integral bound from `arXiv:2602.02285v2` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_02285.IsSubGaussianProcess`,
  `Papers.arxiv_2602_02285.isSubgaussianIncrementProcess_of_isSubGaussianProcess`,
  `Papers.arxiv_2602_02285.subGaussian_finite_max_bound_pairs`,
  `Papers.arxiv_2602_02285.subGaussian_finite_max_bound`: sub-Gaussian processes via moment
  generating functions, bridge to `ProbabilityTheory.IsSubgaussianIncrementProcess`, and finite
  maximum bounds.
- `Papers.arxiv_2602_02285.DyadicNets`, `Papers.arxiv_2602_02285.dyadicScale`,
  `Papers.arxiv_2602_02285.dyadicSum`, `Papers.arxiv_2602_02285.exists_dyadicNets`,
  `Papers.arxiv_2602_02285.dudley_stage1_dyadicNets`,
  `Papers.arxiv_2602_02285.dudley_stage1_finset`,
  `Papers.arxiv_2602_02285.integrable_iSup_of_dudley`,
  `Papers.arxiv_2602_02285.dudley`: dyadic net hierarchies, recursive-projection finite-net
  chaining, supremum integrability, and Dudley's entropy integral theorem.

## Source correspondence

Corresponds to `main/pathway.tex`, `app/techniques.tex`, and `app/docs.tex`:
- `\label{sec:dudley}` & `\label{thm:dudley}`: `IsSubGaussianProcess`, `dudley`.
- `\label{app:dudley-3stage}`: `DyadicNets`, `dyadicScale`, `dyadicSum`,
  `dudley_stage1_dyadicNets`, `dudley_stage1_finset`, `dyadicSum_le_two_mul_entropyIntegral`,
  `dudley`.
- `\label{tab:list}`: `subGaussian_finite_max_bound`, `dudley`.

## Formalization Notes

- `app/techniques.tex:26, 40` (`arXiv:2602.02285v2`): Stage 1
  states the finite-net chaining bound with $R_{K+1}(s, D)$ (line 26) and the re-indexing step
  $\sum_{k=0}^{K-1} \varepsilon_k \sqrt{2 \log N(\varepsilon_{k+2}, s, d)} \le
  4\sqrt{2}\, R_{K+1}(s, D)$ (line 40). Because the increment sum evaluates metric entropy at
  $\varepsilon_{k+2}$ up to index $k + 2 = K + 1$, the off-by-one upper index $K + 1$ fails in
  general (disproved in `Papers.arxiv_2602_02285.DudleyWitnesses`). The repaired Stage-1 bound
  `dudley_stage1_dyadicNets` uses $R_{K+2}(s, D)$, and all downstream results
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

/-! ### 2. Sub-Gaussian Processes and Finite Maximum Bounds -/

/-- A stochastic process $(X_t)_{t \in A}$ indexed by a pseudometric space $A$ is a sub-Gaussian
process with parameter $\sigma$ under $\mu$ if every increment $X_s - X_t$ satisfies the moment
generating function bound $\mathbb{E}[\exp(\lambda (X_s - X_t))] \le
\exp(\lambda^2 \sigma^2 d(s, t)^2 / 2)$. -/
@[expose] def IsSubGaussianProcess {Ω A : Type*} [MeasurableSpace Ω] [PseudoMetricSpace A]
    (μ : Measure Ω) (X : A → Ω → ℝ) (σ : ℝ) : Prop :=
  ∀ s t : A, ∀ l : ℝ,
    ∫ ω, Real.exp (l * (X s ω - X t ω)) ∂μ ≤
      Real.exp (l ^ 2 * σ ^ 2 * (dist s t) ^ 2 / 2)

/-- Definitional expansion of `IsSubGaussianProcess`. -/
@[simp, grind =] theorem isSubGaussianProcess_def {Ω A : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace A] (μ : Measure Ω) (X : A → Ω → ℝ) (σ : ℝ) :
    IsSubGaussianProcess μ X σ ↔
      ∀ s t : A, ∀ l : ℝ,
        ∫ ω, Real.exp (l * (X s ω - X t ω)) ∂μ ≤
          Real.exp (l ^ 2 * σ ^ 2 * (dist s t) ^ 2 / 2) := Iff.rfl

/-- Bridge from `IsSubGaussianProcess` to `ProbabilityTheory.IsSubgaussianIncrementProcess`. -/
theorem isSubgaussianIncrementProcess_of_isSubGaussianProcess {Ω A : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace A] {μ : Measure Ω} {X : A → Ω → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hX : IsSubGaussianProcess μ X σ) (hX_meas : ∀ t, Measurable (X t))
    (hX_int_exp : ∀ t s : A, ∀ l : ℝ,
      Integrable (fun ω ↦ Real.exp (l * (X t ω - X s ω))) μ) :
    ProbabilityTheory.IsSubgaussianIncrementProcess X (Real.toNNReal σ) μ := by
  rw [ProbabilityTheory.isSubgaussianIncrementProcess_iff_mgf]
  refine ⟨hX_meas, fun t s l ↦ ⟨hX_int_exp t s l, ?_⟩⟩
  rw [Real.coe_toNNReal σ hσ]
  exact hX t s l

private lemma hasSubgaussianMGF_sub_of_dist_le {Ω A : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace A] {μ : Measure Ω} {X : A → Ω → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hX : IsSubGaussianProcess μ X σ)
    (hX_int_exp : ∀ t s : A, ∀ l : ℝ,
      Integrable (fun ω ↦ Real.exp (l * (X t ω - X s ω))) μ)
    {s t : A} {R : ℝ} (hR : 0 ≤ R) (hdist : dist s t ≤ R) :
    ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ X s ω - X t ω)
      ((Real.toNNReal (σ * R)) ^ 2) μ where
  integrable_exp_mul l := hX_int_exp s t l
  mgf_le l := by
    refine (hX s t l).trans (Real.exp_le_exp.mpr ?_)
    have h1 : (dist s t) ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ dist_nonneg hdist 2
    have h2 : l ^ 2 * σ ^ 2 * (dist s t) ^ 2 / 2 ≤ l ^ 2 * σ ^ 2 * R ^ 2 / 2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg l) (sq_nonneg σ))) zero_le_two
    refine h2.trans_eq ?_
    push_cast
    rw [Real.coe_toNNReal (σ * R) (mul_nonneg hσ hR)]
    ring

/-- Finite maximum bound for sub-Gaussian increment pairs: for any nonempty finite set $P$ of pairs
$(u, v) \in A \times A$ with $d(u, v) \le R$,
$\mathbb{E}[\max_{(u, v) \in P} (X_u - X_v)] \le \sigma R \sqrt{2 \log |P|}$. -/
theorem subGaussian_finite_max_bound_pairs {Ω A : Type*} [MeasurableSpace Ω] [PseudoMetricSpace A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : A → Ω → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hX : IsSubGaussianProcess μ X σ)
    (hX_int_exp : ∀ t s : A, ∀ l : ℝ,
      Integrable (fun ω ↦ Real.exp (l * (X t ω - X s ω))) μ)
    {P : Finset (A × A)} (hP : P.Nonempty) {R : ℝ} (hR : 0 ≤ R)
    (hdist : ∀ p ∈ P, dist p.1 p.2 ≤ R) :
    ∫ ω, P.sup' hP (fun p ↦ X p.1 ω - X p.2 ω) ∂μ ≤
      σ * R * Real.sqrt (2 * Real.log P.card) := by
  have hsubg : ∀ p ∈ P, ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ X p.1 ω - X p.2 ω)
      ((Real.toNNReal (σ * R)) ^ 2) μ :=
    fun p hp ↦ hasSubgaussianMGF_sub_of_dist_le hσ hX hX_int_exp hR (hdist p hp)
  refine (ProbabilityTheory.integral_sup'_le_sqrt_of_hasSubgaussianMGF hP hsubg).trans_eq ?_
  have hσR : 0 ≤ σ * R := mul_nonneg hσ hR
  rw [show 2 * (((Real.toNNReal (σ * R)) ^ 2 : ℝ≥0) : ℝ) * Real.log P.card =
      (σ * R) ^ 2 * (2 * Real.log P.card) by
    push_cast; rw [Real.coe_toNNReal (σ * R) hσR]; ring]
  rw [Real.sqrt_mul (sq_nonneg (σ * R)), Real.sqrt_sq hσR]

/-- Finite maximum bound for sub-Gaussian processes over a finite subset $T$ within radius $R$ of
$t_0$: $\mathbb{E}[\max_{t \in T} (X_t - X_{t_0})] \le \sigma R \sqrt{2 \log |T|}$. -/
theorem subGaussian_finite_max_bound {Ω A : Type*} [MeasurableSpace Ω] [PseudoMetricSpace A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : A → Ω → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hX : IsSubGaussianProcess μ X σ)
    (hX_int_exp : ∀ t s : A, ∀ l : ℝ,
      Integrable (fun ω ↦ Real.exp (l * (X t ω - X s ω))) μ)
    {T : Finset A} (hT : T.Nonempty) (t₀ : A) {R : ℝ} (hR : 0 ≤ R)
    (hdist : ∀ t ∈ T, dist t t₀ ≤ R) :
    ∫ ω, T.sup' hT (fun t ↦ X t ω - X t₀ ω) ∂μ ≤
      σ * R * Real.sqrt (2 * Real.log T.card) := by
  have hsubg : ∀ t ∈ T, ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ X t ω - X t₀ ω)
      ((Real.toNNReal (σ * R)) ^ 2) μ :=
    fun t ht ↦ hasSubgaussianMGF_sub_of_dist_le hσ hX hX_int_exp hR (hdist t ht)
  refine (ProbabilityTheory.integral_sup'_le_sqrt_of_hasSubgaussianMGF hT hsubg).trans_eq ?_
  have hσR : 0 ≤ σ * R := mul_nonneg hσ hR
  rw [show 2 * (((Real.toNNReal (σ * R)) ^ 2 : ℝ≥0) : ℝ) * Real.log T.card =
      (σ * R) ^ 2 * (2 * Real.log T.card) by
    push_cast; rw [Real.coe_toNNReal (σ * R) hσR]; ring]
  rw [Real.sqrt_mul (sq_nonneg (σ * R)), Real.sqrt_sq hσR]

/-! ### 3. Dyadic Net Hierarchies, Recursive Projections, and Stage 1 Chaining -/

/-- Dyadic scale $\varepsilon_k = D \cdot 2^{-k}$ at level $k \in \mathbb{N}$. -/
@[expose] noncomputable def dyadicScale (D : ℝ) (k : ℕ) : ℝ :=
  D * (2 : ℝ)⁻¹ ^ k

/-- Definitional expansion of `dyadicScale`. -/
@[grind =] theorem dyadicScale_def (D : ℝ) (k : ℕ) :
    dyadicScale D k = D * (2 : ℝ)⁻¹ ^ k := rfl

/-- At level $0$, `dyadicScale D 0 = D`. -/
@[simp] theorem dyadicScale_zero (D : ℝ) : dyadicScale D 0 = D := by
  simp [dyadicScale]

/-- Recurrence `dyadicScale D (k + 1) = dyadicScale D k / 2`. -/
theorem dyadicScale_succ (D : ℝ) (k : ℕ) :
    dyadicScale D (k + 1) = dyadicScale D k / 2 := by
  simp only [dyadicScale, pow_succ]
  ring

/-- Positivity of `dyadicScale D k` for $D > 0$. -/
theorem dyadicScale_pos {D : ℝ} (hD : 0 < D) (k : ℕ) : 0 < dyadicScale D k := by
  rw [dyadicScale_def]
  positivity

/-- Nonnegativity of `dyadicScale D k` for $D \ge 0$. -/
theorem dyadicScale_nonneg {D : ℝ} (hD : 0 ≤ D) (k : ℕ) : 0 ≤ dyadicScale D k := by
  rw [dyadicScale_def]
  positivity

/-- Hierarchy of internal dyadic $\varepsilon_k$-nets $T_k \subseteq s$ at scales
$\varepsilon_k = D \cdot 2^{-k}$ satisfying the cardinality bound
$|T_k| \le N(\varepsilon_{k+1}, s, d)$. -/
structure DyadicNets {A : Type*} [PseudoMetricSpace A] (s : Set A) (D : ℝ) where
  /-- Finite net $T_k$ at dyadic level $k$. -/
  net : ℕ → Finset A
  /-- Each net $T_k$ is contained in $s$. -/
  net_subset : ∀ k, (net k : Set A) ⊆ s
  /-- Each net $T_k$ is an $\varepsilon_k$-net of $s$ at scale $\varepsilon_k = D \cdot 2^{-k}$. -/
  isENet : ∀ k, IsENet (net k) (dyadicScale D k) s
  /-- Good cardinality bound: $|T_k| \le N(\varepsilon_{k+1}, s, d)$. -/
  card_le : ∀ k, ((net k).card : WithTop ℕ) ≤ coveringNumber (dyadicScale D (k + 1)) s

/-- If $s$ is nonempty, every net `N.net k` in a `DyadicNets s D` hierarchy is nonempty. -/
theorem DyadicNets.nonempty {A : Type*} [PseudoMetricSpace A] {s : Set A} {D : ℝ}
    (N : DyadicNets s D) (hs : s.Nonempty) (k : ℕ) : (N.net k).Nonempty :=
  (N.isENet k).nonempty hs

/-- Existence of a `DyadicNets s D` hierarchy for any totally bounded set $s$ and $D > 0$. -/
theorem exists_dyadicNets {A : Type*} [PseudoMetricSpace A] {s : Set A} (hs : TotallyBounded s)
    {D : ℝ} (hD : 0 < D) : Nonempty (DyadicNets s D) := by
  classical
  have hex : ∀ k : ℕ, ∃ T : Finset A, (T : Set A) ⊆ s ∧ IsENet T (dyadicScale D k) s ∧
      (T.card : WithTop ℕ) ≤ coveringNumber (dyadicScale D (k + 1)) s := fun k ↦ by
    let eps' : ℝ := dyadicScale D (k + 1)
    have heps' : 0 < eps' := dyadicScale_pos hD (k + 1)
    obtain ⟨U, hU_net, hU_card⟩ :=
      exists_isENet_card_eq (coveringNumber_lt_top_of_totallyBounded heps' hs)
    let U' : Finset A := U.filter fun u ↦ (Metric.closedBall u eps' ∩ s).Nonempty
    have hrep : ∀ u : A, ∃ x : A, u ∈ U' → x ∈ Metric.closedBall u eps' ∩ s := fun u ↦ by
      by_cases hu : u ∈ U'
      · obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hu).2
        exact ⟨x, fun _ ↦ hx⟩
      · exact ⟨u, fun h ↦ False.elim (hu h)⟩
    choose f hf using hrep
    let T : Finset A := U'.image f
    refine ⟨T, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact (hf u hu).2
    · rw [isENet_iff]
      intro y hy
      obtain ⟨u, hu, hyu⟩ := isENet_iff.mp hU_net y hy
      have hu' : u ∈ U' := Finset.mem_filter.mpr
        ⟨hu, ⟨y, Metric.mem_closedBall.mpr hyu, hy⟩⟩
      refine ⟨f u, Finset.mem_image_of_mem f hu', ?_⟩
      have hfu : dist (f u) u ≤ eps' := Metric.mem_closedBall.mp (hf u hu').1
      have hsum : eps' + eps' = dyadicScale D k := by
        simp only [eps', dyadicScale_succ]
        ring
      linarith [dist_triangle_right y (f u) u]
    · have hcard : T.card ≤ U.card :=
        Finset.card_image_le.trans (Finset.card_filter_le _ _)
      exact (WithTop.coe_le_coe.mpr hcard).trans_eq hU_card
  choose net hsub hnet hcard using hex
  exact ⟨⟨net, hsub, hnet, hcard⟩⟩

/-- Dyadic approximation sum
$R_K(s, D) := \sum_{k=0}^{K-1} \varepsilon_k \sqrt{\log N(\varepsilon_k, s, d)}$ to the Dudley
entropy integral. -/
@[expose] noncomputable def dyadicSum {A : Type*} [PseudoMetricSpace A] (s : Set A) (D : ℝ)
    (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K, dyadicScale D k * sqrtEntropy (dyadicScale D k) s

/-- Definitional expansion of `dyadicSum`. -/
@[simp, grind =] theorem dyadicSum_def {A : Type*} [PseudoMetricSpace A] (s : Set A) (D : ℝ)
    (K : ℕ) :
    dyadicSum s D K =
      ∑ k ∈ Finset.range K, dyadicScale D k * sqrtEntropy (dyadicScale D k) s := rfl

/-- Nonnegativity of `dyadicSum s D K` for $D \ge 0$. -/
theorem dyadicSum_nonneg {A : Type*} [PseudoMetricSpace A] (s : Set A) {D : ℝ} (hD : 0 ≤ D)
    (K : ℕ) : 0 ≤ dyadicSum s D K :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (dyadicScale_nonneg hD k) (sqrtEntropy_nonneg _ _)

private lemma lintegral_finset_sum_range {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f : ℕ → α → ℝ≥0∞} (hf : ∀ k, Measurable (f k)) (K : ℕ) :
    ∫⁻ x, (∑ k ∈ Finset.range K, f k x) ∂μ = ∑ k ∈ Finset.range K, ∫⁻ x, f k x ∂μ := by
  have hmeas : ∀ n, Measurable (fun x ↦ ∑ k ∈ Finset.range n, f k x) := fun n ↦ by
    induction n with
    | zero => simp [measurable_const]
    | succ n ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (hf n)
  induction K with
  | zero => simp
  | succ K ih =>
    simp_rw [Finset.sum_range_succ]
    rw [lintegral_add_left (hmeas K), ih]

/-- Extended nonnegative real bound comparing the dyadic sum $R_K(s, D)$ with twice the Dudley
entropy integral: $\mathrm{ofReal}(R_K(s, D)) \le 2 \cdot \mathrm{entropyIntegralENNReal}\ s\ D$. -/
theorem ofReal_dyadicSum_le_two_mul_entropyIntegralENNReal {A : Type*} [PseudoMetricSpace A]
    {s : Set A} (hs : TotallyBounded s) {D : ℝ} (hD : 0 < D) (K : ℕ) :
    ENNReal.ofReal (dyadicSum s D K) ≤ 2 * entropyIntegralENNReal s D := by
  let J : ℕ → Set ℝ := fun k ↦ Set.Ioc (dyadicScale D (k + 1)) (dyadicScale D k)
  let c : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (sqrtEntropy (dyadicScale D k) s)
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioc 0 D)
  have hJ_sub : ∀ k : ℕ, J k ⊆ Set.Ioc 0 D := fun k eps heps ↦ by
    refine ⟨(dyadicScale_pos hD (k + 1)).trans heps.1, heps.2.trans ?_⟩
    rw [dyadicScale_def]
    exact mul_le_of_le_one_right hD.le (pow_le_one₀ (by positivity) (by norm_num))
  have hJ_disj : ∀ j k : ℕ, j < k → Disjoint (J j) (J k) := fun j k hjk ↦ by
    refine Set.disjoint_left.mpr fun x hxj hxk ↦ ?_
    have hpow : ((2 : ℝ)⁻¹) ^ k ≤ ((2 : ℝ)⁻¹) ^ (j + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_le_of_lt hjk)
    have hscale : dyadicScale D k ≤ dyadicScale D (j + 1) :=
      mul_le_mul_of_nonneg_left hpow hD.le
    linarith [hxj.1, hxk.2]
  have hterm : ∀ k : ℕ,
      ENNReal.ofReal (dyadicScale D k * sqrtEntropy (dyadicScale D k) s) =
        2 * ∫⁻ eps, (J k).indicator (fun _ ↦ c k) eps ∂μ₀ := fun k ↦ by
    rw [lintegral_indicator_const measurableSet_Ioc,
      Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.mpr (hJ_sub k),
      Real.volume_Ioc]
    have hdiff : dyadicScale D k - dyadicScale D (k + 1) = dyadicScale D k / 2 := by
      rw [dyadicScale_succ]; ring
    rw [hdiff, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (sqrtEntropy_nonneg _ _),
      ← ENNReal.ofReal_mul zero_le_two]
    congr 1
    ring
  rw [dyadicSum_def, ENNReal.ofReal_sum_of_nonneg
    (fun k _ ↦ mul_nonneg (dyadicScale_nonneg hD.le k) (sqrtEntropy_nonneg _ _))]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [← lintegral_finset_sum_range μ₀
    (fun k ↦ measurable_const.indicator measurableSet_Ioc) K]
  refine mul_le_mul_of_nonneg_left (lintegral_mono fun eps ↦ ?_) zero_le
  by_cases hex : ∃ k ∈ Finset.range K, eps ∈ J k
  · rcases hex with ⟨k₀, hk₀, heps₀⟩
    rw [Finset.sum_eq_single k₀]
    · rw [Set.indicator_of_mem heps₀]
      exact ENNReal.ofReal_le_ofReal (sqrtEntropy_anti hs
        ((dyadicScale_pos hD (k₀ + 1)).trans heps₀.1) heps₀.2)
    · intro k _ hne
      refine Set.indicator_of_notMem (fun heps ↦ ?_) _
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Set.disjoint_left.mp (hJ_disj k k₀ hlt) heps heps₀
      · exact Set.disjoint_left.mp (hJ_disj k₀ k hgt) heps₀ heps
    · intro hk₀'
      exact False.elim (hk₀' hk₀)
  · push Not at hex
    rw [Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem (hex k hk) _]
    exact zero_le

/-- Real-valued bound comparing the dyadic sum $R_K(s, D)$ with twice the Dudley entropy integral:
$R_K(s, D) \le 2 \cdot \mathrm{entropyIntegral}\ s\ D$. -/
theorem dyadicSum_le_two_mul_entropyIntegral {A : Type*} [PseudoMetricSpace A] {s : Set A}
    (hs : TotallyBounded s) {D : ℝ} (hD : 0 < D) (hfinite : entropyIntegralENNReal s D ≠ ⊤)
    (K : ℕ) : dyadicSum s D K ≤ 2 * entropyIntegral s D := by
  have hle := ofReal_dyadicSum_le_two_mul_entropyIntegralENNReal hs hD K
  have h2fin : 2 * entropyIntegralENNReal s D ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfinite
  have htoReal := ENNReal.toReal_mono h2fin hle
  rw [ENNReal.toReal_ofReal (dyadicSum_nonneg s hD.le K), ENNReal.toReal_mul,
    ENNReal.toReal_ofNat] at htoReal
  exact htoReal

private noncomputable def netProj {A : Type*} [PseudoMetricSpace A] {s : Set A} {D : ℝ}
    (N : DyadicNets s D) (t₀ : A) (k : ℕ) (y : A) : A := by
  classical
  exact if hy : y ∈ s then (isENet_iff.mp (N.isENet k) y hy).choose else t₀

private lemma netProj_mem_and_dist {A : Type*} [PseudoMetricSpace A] {s : Set A} {D : ℝ}
    (N : DyadicNets s D) (t₀ : A) (k : ℕ) {y : A} (hy : y ∈ s) :
    netProj N t₀ k y ∈ N.net k ∧ netProj N t₀ k y ∈ s ∧
      dist y (netProj N t₀ k y) ≤ dyadicScale D k := by
  classical
  have hspec := (isENet_iff.mp (N.isENet k) y hy).choose_spec
  have heq : netProj N t₀ k y = (isENet_iff.mp (N.isENet k) y hy).choose := by
    simp only [netProj, hy, ↓reduceDIte]
  rw [heq]
  exact ⟨hspec.1, N.net_subset k hspec.1, hspec.2⟩

private noncomputable def recProjAux {A : Type*} [PseudoMetricSpace A] {s : Set A} {D : ℝ}
    (N : DyadicNets s D) (t₀ : A) (K : ℕ) : ℕ → A → A
  | 0, u => u
  | d + 1, u => netProj N t₀ (K - (d + 1)) (recProjAux N t₀ K d u)

private noncomputable def recProj {A : Type*} [PseudoMetricSpace A] {s : Set A} {D : ℝ}
    (N : DyadicNets s D) (t₀ : A) (K k : ℕ) (u : A) : A :=
  recProjAux N t₀ K (K - k) u

private lemma recProj_self {A : Type*} [PseudoMetricSpace A] {s : Set A} {D : ℝ}
    (N : DyadicNets s D) (t₀ : A) (K : ℕ) (u : A) :
    recProj N t₀ K K u = u := by
  simp [recProj, recProjAux]

private lemma recProj_step {A : Type*} [PseudoMetricSpace A] {s : Set A} {D : ℝ}
    (N : DyadicNets s D) (t₀ : A) {K k : ℕ} (hk : k < K) (u : A) :
    recProj N t₀ K k u = netProj N t₀ k (recProj N t₀ K (k + 1) u) := by
  unfold recProj
  have hsub : K - k = (K - (k + 1)) + 1 := by omega
  have hidx : K - ((K - (k + 1)) + 1) = k := by omega
  rw [hsub, recProjAux, hidx]

private lemma recProjAux_mem {A : Type*} [PseudoMetricSpace A] {s : Set A} {D : ℝ}
    (N : DyadicNets s D) (t₀ : A) (K : ℕ) {u : A} (hu : u ∈ N.net K) :
    ∀ d ≤ K, recProjAux N t₀ K d u ∈ N.net (K - d) ∧ recProjAux N t₀ K d u ∈ s := by
  intro d
  induction d with
  | zero =>
    intro _
    simpa [recProjAux] using ⟨hu, N.net_subset K hu⟩
  | succ d ih =>
    intro hd
    have hprev := ih (Nat.le_of_succ_le hd)
    have hstep := netProj_mem_and_dist N t₀ (K - (d + 1)) hprev.2
    exact ⟨hstep.1, hstep.2.1⟩

private lemma recProj_mem {A : Type*} [PseudoMetricSpace A] {s : Set A} {D : ℝ}
    (N : DyadicNets s D) (t₀ : A) {K k : ℕ} (hk : k ≤ K) {u : A}
    (hu : u ∈ N.net K) :
    recProj N t₀ K k u ∈ N.net k ∧ recProj N t₀ K k u ∈ s := by
  have h := recProjAux_mem N t₀ K hu (K - k) (Nat.sub_le K k)
  rwa [show K - (K - k) = k by omega] at h

private lemma sum_shift_two_le_sum_range {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) (K : ℕ) :
    (∑ k ∈ Finset.range K, f (k + 2)) ≤ ∑ m ∈ Finset.range (K + 2), f m := by
  induction K with
  | zero =>
    exact Finset.sum_nonneg fun m _ ↦ hf m
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ _ (K + 2)]
    exact add_le_add_left ih (f (K + 2))

/-- Stage 1 of Dudley's theorem on a `DyadicNets s D` hierarchy: for any level $K \in \mathbb{N}$,
the expected supremum over $T_K$ is at most $6\sqrt{2} \sigma \cdot R_{K+2}(s, D)$. -/
theorem dudley_stage1_dyadicNets {Ω A : Type*} [MeasurableSpace Ω] [PseudoMetricSpace A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : A → Ω → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hX : IsSubGaussianProcess μ X σ) {s : Set A} (hs : TotallyBounded s)
    {D : ℝ} (hD : 0 < D) (hdiam : Metric.diam s ≤ D) (t₀ : A) (ht₀ : t₀ ∈ s)
    (hX_int_exp : ∀ t s : A, ∀ l : ℝ,
      Integrable (fun ω ↦ Real.exp (l * (X t ω - X s ω))) μ)
    (N : DyadicNets s D) (K : ℕ) :
    ∫ ω, (N.net K).sup' (N.nonempty ⟨t₀, ht₀⟩ K) (fun u ↦ X u ω - X t₀ ω) ∂μ ≤
      (6 * Real.sqrt 2) * σ * dyadicSum s D (K + 2) := by
  classical
  have hs_ne : s.Nonempty := ⟨t₀, ht₀⟩
  have hTK_ne : (N.net K).Nonempty := N.nonempty hs_ne K
  have hT0_ne : (N.net 0).Nonempty := N.nonempty hs_ne 0
  let π : ℕ → A → A := recProj N t₀ K
  let P : ℕ → Finset (A × A) := fun k ↦
    (N.net (k + 1)).image (fun v ↦ (v, netProj N t₀ k v))
  have hP_ne : ∀ k, (P k).Nonempty := fun k ↦ (N.nonempty hs_ne (k + 1)).image _
  have hP_dist : ∀ k, ∀ p ∈ P k, dist p.1 p.2 ≤ dyadicScale D k := fun k p hp ↦ by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
    exact (netProj_mem_and_dist N t₀ k (N.net_subset (k + 1) hv)).2.2
  have hT0_dist : ∀ v ∈ N.net 0, dist v t₀ ≤ D := fun v hv ↦
    (Metric.dist_le_diam_of_mem hs.isBounded (N.net_subset 0 hv) ht₀).trans hdiam
  have hpt : ∀ ω, ∀ u ∈ N.net K, X u ω - X t₀ ω ≤
      (N.net 0).sup' hT0_ne (fun v ↦ X v ω - X t₀ ω) +
        ∑ k ∈ Finset.range K, (P k).sup' (hP_ne k) (fun p ↦ X p.1 ω - X p.2 ω) := by
    intro ω u hu
    have htele : X u ω - X t₀ ω =
        (X (π 0 u) ω - X t₀ ω) +
          ∑ k ∈ Finset.range K, (X (π (k + 1) u) ω - X (π k u) ω) := by
      rw [Finset.sum_range_sub (fun k ↦ X (π k u) ω) K,
        show π K u = u from recProj_self N t₀ K u]
      ring
    rw [htele]
    refine add_le_add ?_ (Finset.sum_le_sum fun k hk ↦ ?_)
    · exact Finset.le_sup' (fun v ↦ X v ω - X t₀ ω) (recProj_mem N t₀ (Nat.zero_le K) hu).1
    · have hk_lt : k < K := Finset.mem_range.mp hk
      have hmem_succ : π (k + 1) u ∈ N.net (k + 1) :=
        (recProj_mem N t₀ (Nat.succ_le_of_lt hk_lt) hu).1
      have hpair_mem : (π (k + 1) u, π k u) ∈ P k := by
        rw [show π k u = netProj N t₀ k (π (k + 1) u) from recProj_step N t₀ hk_lt u]
        exact Finset.mem_image_of_mem _ hmem_succ
      exact Finset.le_sup' (fun p : A × A ↦ X p.1 ω - X p.2 ω) hpair_mem
  have hint_TK : Integrable
      (fun ω ↦ (N.net K).sup' hTK_ne (fun u ↦ X u ω - X t₀ ω)) μ :=
    ProbabilityTheory.integrable_sup'_of_hasSubgaussianMGF hTK_ne fun u hu ↦
      hasSubgaussianMGF_sub_of_dist_le hσ hX hX_int_exp hD.le
        ((Metric.dist_le_diam_of_mem hs.isBounded (N.net_subset K hu) ht₀).trans hdiam)
  have hint_T0 : Integrable
      (fun ω ↦ (N.net 0).sup' hT0_ne (fun v ↦ X v ω - X t₀ ω)) μ :=
    ProbabilityTheory.integrable_sup'_of_hasSubgaussianMGF hT0_ne fun v hv ↦
      hasSubgaussianMGF_sub_of_dist_le hσ hX hX_int_exp hD.le (hT0_dist v hv)
  have hint_Pk : ∀ k ∈ Finset.range K, Integrable
      (fun ω ↦ (P k).sup' (hP_ne k) (fun p ↦ X p.1 ω - X p.2 ω)) μ := fun k _ ↦
    ProbabilityTheory.integrable_sup'_of_hasSubgaussianMGF (hP_ne k) fun p hp ↦
      hasSubgaussianMGF_sub_of_dist_le hσ hX hX_int_exp (dyadicScale_nonneg hD.le k)
        (hP_dist k p hp)
  have hint_sum : Integrable
      (fun ω ↦ ∑ k ∈ Finset.range K, (P k).sup' (hP_ne k) (fun p ↦ X p.1 ω - X p.2 ω)) μ :=
    integrable_finsetSum (Finset.range K) hint_Pk
  have hint_le : ∫ ω, (N.net K).sup' hTK_ne (fun u ↦ X u ω - X t₀ ω) ∂μ ≤
      ∫ ω, (N.net 0).sup' hT0_ne (fun v ↦ X v ω - X t₀ ω) ∂μ +
        ∑ k ∈ Finset.range K, ∫ ω, (P k).sup' (hP_ne k) (fun p ↦ X p.1 ω - X p.2 ω) ∂μ := by
    calc ∫ ω, (N.net K).sup' hTK_ne (fun u ↦ X u ω - X t₀ ω) ∂μ
      _ ≤ ∫ ω, ((N.net 0).sup' hT0_ne (fun v ↦ X v ω - X t₀ ω) +
            ∑ k ∈ Finset.range K, (P k).sup' (hP_ne k) (fun p ↦ X p.1 ω - X p.2 ω)) ∂μ :=
        integral_mono hint_TK (Integrable.add hint_T0 hint_sum)
          (fun ω ↦ Finset.sup'_le hTK_ne _ (hpt ω))
      _ = ∫ ω, (N.net 0).sup' hT0_ne (fun v ↦ X v ω - X t₀ ω) ∂μ +
            ∫ ω, (∑ k ∈ Finset.range K, (P k).sup' (hP_ne k) (fun p ↦ X p.1 ω - X p.2 ω)) ∂μ :=
        integral_add hint_T0 hint_sum
      _ = _ := by rw [integral_finsetSum (Finset.range K) hint_Pk]
  have hbase_le : ∫ ω, (N.net 0).sup' hT0_ne (fun v ↦ X v ω - X t₀ ω) ∂μ ≤
      (2 * Real.sqrt 2) * σ * dyadicSum s D (K + 2) := by
    have hmax0 := subGaussian_finite_max_bound hσ hX hX_int_exp hT0_ne t₀ hD.le hT0_dist
    have hsqrt0 : Real.sqrt (Real.log (N.net 0).card) ≤ sqrtEntropy (dyadicScale D 1) s :=
      sqrt_log_le_sqrtEntropy_of_le_coveringNumber (N.card_le 0)
        (coveringNumber_lt_top_of_totallyBounded (dyadicScale_pos hD 1) hs)
    have h1_mem : 1 ∈ Finset.range (K + 2) := Finset.mem_range.mpr (by omega)
    have hterm1 : dyadicScale D 1 * sqrtEntropy (dyadicScale D 1) s ≤ dyadicSum s D (K + 2) :=
      Finset.single_le_sum
        (fun k _ ↦ mul_nonneg (dyadicScale_nonneg hD.le k) (sqrtEntropy_nonneg _ _)) h1_mem
    calc ∫ ω, (N.net 0).sup' hT0_ne (fun v ↦ X v ω - X t₀ ω) ∂μ
      _ ≤ σ * D * Real.sqrt (2 * Real.log (N.net 0).card) := hmax0
      _ = (2 * Real.sqrt 2) * σ * (dyadicScale D 1 * Real.sqrt (Real.log (N.net 0).card)) := by
        rw [Real.sqrt_mul zero_le_two, dyadicScale_succ, dyadicScale_zero]
        ring
      _ ≤ (2 * Real.sqrt 2) * σ * (dyadicScale D 1 * sqrtEntropy (dyadicScale D 1) s) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsqrt0 (dyadicScale_nonneg hD.le 1)) (by positivity)
      _ ≤ (2 * Real.sqrt 2) * σ * dyadicSum s D (K + 2) :=
        mul_le_mul_of_nonneg_left hterm1 (by positivity)
  have hsteps_le :
      (∑ k ∈ Finset.range K, ∫ ω, (P k).sup' (hP_ne k) (fun p ↦ X p.1 ω - X p.2 ω) ∂μ) ≤
        (4 * Real.sqrt 2) * σ * dyadicSum s D (K + 2) := by
    have hstep_each : ∀ k ∈ Finset.range K,
        ∫ ω, (P k).sup' (hP_ne k) (fun p ↦ X p.1 ω - X p.2 ω) ∂μ ≤
          (4 * Real.sqrt 2) * σ *
            (dyadicScale D (k + 2) * sqrtEntropy (dyadicScale D (k + 2)) s) := by
      intro k _
      have hmaxk := subGaussian_finite_max_bound_pairs hσ hX hX_int_exp (hP_ne k)
        (dyadicScale_nonneg hD.le k) (hP_dist k)
      have hcard_Pk : ((P k).card : WithTop ℕ) ≤ coveringNumber (dyadicScale D (k + 2)) s :=
        (WithTop.coe_le_coe.mpr Finset.card_image_le).trans (N.card_le (k + 1))
      have hsqrtk : Real.sqrt (Real.log (P k).card) ≤ sqrtEntropy (dyadicScale D (k + 2)) s :=
        sqrt_log_le_sqrtEntropy_of_le_coveringNumber hcard_Pk
          (coveringNumber_lt_top_of_totallyBounded (dyadicScale_pos hD (k + 2)) hs)
      calc ∫ ω, (P k).sup' (hP_ne k) (fun p ↦ X p.1 ω - X p.2 ω) ∂μ
        _ ≤ σ * dyadicScale D k * Real.sqrt (2 * Real.log (P k).card) := hmaxk
        _ = (4 * Real.sqrt 2) * σ *
              (dyadicScale D (k + 2) * Real.sqrt (Real.log (P k).card)) := by
          rw [Real.sqrt_mul zero_le_two, dyadicScale_succ D (k + 1), dyadicScale_succ D k]
          ring
        _ ≤ (4 * Real.sqrt 2) * σ *
              (dyadicScale D (k + 2) * sqrtEntropy (dyadicScale D (k + 2)) s) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsqrtk (dyadicScale_nonneg hD.le (k + 2))) (by positivity)
    calc (∑ k ∈ Finset.range K, ∫ ω, (P k).sup' (hP_ne k) (fun p ↦ X p.1 ω - X p.2 ω) ∂μ)
      _ ≤ ∑ k ∈ Finset.range K, (4 * Real.sqrt 2) * σ *
            (dyadicScale D (k + 2) * sqrtEntropy (dyadicScale D (k + 2)) s) :=
        Finset.sum_le_sum hstep_each
      _ = (4 * Real.sqrt 2) * σ *
            ∑ k ∈ Finset.range K,
              dyadicScale D (k + 2) * sqrtEntropy (dyadicScale D (k + 2)) s := by
        rw [← Finset.mul_sum]
      _ ≤ (4 * Real.sqrt 2) * σ * dyadicSum s D (K + 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [dyadicSum_def]
        exact sum_shift_two_le_sum_range
          (fun m ↦ mul_nonneg (dyadicScale_nonneg hD.le m) (sqrtEntropy_nonneg _ _)) K
  linarith

/-- Stage 1 finite-subset Dudley bound: for any nonempty finite subset $S \subseteq s$,
$\mathbb{E}[\max_{u \in S} (X_u - X_{t_0})] \le 12\sqrt{2} \sigma \cdot
\mathrm{entropyIntegral}\ s\ D$. -/
theorem dudley_stage1_finset {Ω A : Type*} [MeasurableSpace Ω] [PseudoMetricSpace A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : A → Ω → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hX : IsSubGaussianProcess μ X σ) {s : Set A} (hs : TotallyBounded s)
    {D : ℝ} (hD : 0 < D) (hdiam : Metric.diam s ≤ D) (t₀ : A) (ht₀ : t₀ ∈ s)
    (hX_int_exp : ∀ t s : A, ∀ l : ℝ,
      Integrable (fun ω ↦ Real.exp (l * (X t ω - X s ω))) μ)
    (hfinite : entropyIntegralENNReal s D ≠ ⊤)
    {S : Finset A} (hS : S.Nonempty) (hS_sub : (S : Set A) ⊆ s) :
    ∫ ω, S.sup' hS (fun u ↦ X u ω - X t₀ ω) ∂μ ≤
      (12 * Real.sqrt 2) * σ * entropyIntegral s D := by
  classical
  obtain ⟨N⟩ := exists_dyadicNets hs hD
  have hS_int : Integrable (fun ω ↦ S.sup' hS (fun u ↦ X u ω - X t₀ ω)) μ :=
    ProbabilityTheory.integrable_sup'_of_hasSubgaussianMGF hS fun u hu ↦
      hasSubgaussianMGF_sub_of_dist_le hσ hX hX_int_exp hD.le
        ((Metric.dist_le_diam_of_mem hs.isBounded (hS_sub hu) ht₀).trans hdiam)
  have hfor_K : ∀ K : ℕ,
      ∫ ω, S.sup' hS (fun u ↦ X u ω - X t₀ ω) ∂μ ≤
        (12 * Real.sqrt 2) * σ * entropyIntegral s D +
          (σ * D * Real.sqrt (2 * Real.log S.card)) * ((2 : ℝ)⁻¹ ^ K) := fun K ↦ by
    have hTK_ne : (N.net K).Nonempty := N.nonempty ⟨t₀, ht₀⟩ K
    let pairFn : A → A × A := fun u ↦ (u, netProj N t₀ K u)
    let Q : Finset (A × A) := S.image pairFn
    have hQ_ne : Q.Nonempty := hS.image pairFn
    have hQ_dist : ∀ p ∈ Q, dist p.1 p.2 ≤ dyadicScale D K := fun p hp ↦ by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      exact (netProj_mem_and_dist N t₀ K (hS_sub hu)).2.2
    have hpt : ∀ ω, ∀ u ∈ S, X u ω - X t₀ ω ≤
        (N.net K).sup' hTK_ne (fun v ↦ X v ω - X t₀ ω) +
          Q.sup' hQ_ne (fun p ↦ X p.1 ω - X p.2 ω) := fun ω u hu ↦ by
      have hmem := netProj_mem_and_dist N t₀ K (hS_sub hu)
      have heq : X u ω - X t₀ ω =
          (X (netProj N t₀ K u) ω - X t₀ ω) +
            (X (pairFn u).1 ω - X (pairFn u).2 ω) := by
        dsimp [pairFn]; ring
      rw [heq]
      exact add_le_add (Finset.le_sup' (fun v ↦ X v ω - X t₀ ω) hmem.1)
        (Finset.le_sup' (fun p : A × A ↦ X p.1 ω - X p.2 ω)
          (Finset.mem_image_of_mem pairFn hu))
    have hint_TK : Integrable
        (fun ω ↦ (N.net K).sup' hTK_ne (fun v ↦ X v ω - X t₀ ω)) μ :=
      ProbabilityTheory.integrable_sup'_of_hasSubgaussianMGF hTK_ne fun v hv ↦
        hasSubgaussianMGF_sub_of_dist_le hσ hX hX_int_exp hD.le
          ((Metric.dist_le_diam_of_mem hs.isBounded (N.net_subset K hv) ht₀).trans hdiam)
    have hint_Q : Integrable
        (fun ω ↦ Q.sup' hQ_ne (fun p ↦ X p.1 ω - X p.2 ω)) μ :=
      ProbabilityTheory.integrable_sup'_of_hasSubgaussianMGF hQ_ne fun p hp ↦
        hasSubgaussianMGF_sub_of_dist_le hσ hX hX_int_exp (dyadicScale_nonneg hD.le K)
          (hQ_dist p hp)
    have hsum_le : ∫ ω, S.sup' hS (fun u ↦ X u ω - X t₀ ω) ∂μ ≤
        ∫ ω, (N.net K).sup' hTK_ne (fun v ↦ X v ω - X t₀ ω) ∂μ +
          ∫ ω, Q.sup' hQ_ne (fun p ↦ X p.1 ω - X p.2 ω) ∂μ :=
      (integral_mono hS_int (Integrable.add hint_TK hint_Q)
        (fun ω ↦ Finset.sup'_le hS _ (hpt ω))).trans_eq (integral_add hint_TK hint_Q)
    have hTK_bd : ∫ ω, (N.net K).sup' hTK_ne (fun v ↦ X v ω - X t₀ ω) ∂μ ≤
        (12 * Real.sqrt 2) * σ * entropyIntegral s D := by
      have h1 := dudley_stage1_dyadicNets hσ hX hs hD hdiam t₀ ht₀ hX_int_exp N K
      have h2 := dyadicSum_le_two_mul_entropyIntegral hs hD hfinite (K + 2)
      calc ∫ ω, (N.net K).sup' hTK_ne (fun v ↦ X v ω - X t₀ ω) ∂μ
        _ ≤ (6 * Real.sqrt 2) * σ * dyadicSum s D (K + 2) := h1
        _ ≤ (6 * Real.sqrt 2) * σ * (2 * entropyIntegral s D) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (12 * Real.sqrt 2) * σ * entropyIntegral s D := by ring
    have hQ_bd : ∫ ω, Q.sup' hQ_ne (fun p ↦ X p.1 ω - X p.2 ω) ∂μ ≤
        (σ * D * Real.sqrt (2 * Real.log S.card)) * ((2 : ℝ)⁻¹ ^ K) := by
      have hmaxQ := subGaussian_finite_max_bound_pairs hσ hX hX_int_exp hQ_ne
        (dyadicScale_nonneg hD.le K) hQ_dist
      have hlogQ : Real.sqrt (2 * Real.log Q.card) ≤ Real.sqrt (2 * Real.log S.card) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
          (log_natCast_mono Finset.card_image_le) zero_le_two)
      calc ∫ ω, Q.sup' hQ_ne (fun p ↦ X p.1 ω - X p.2 ω) ∂μ
        _ ≤ σ * dyadicScale D K * Real.sqrt (2 * Real.log Q.card) := hmaxQ
        _ ≤ σ * dyadicScale D K * Real.sqrt (2 * Real.log S.card) :=
          mul_le_mul_of_nonneg_left hlogQ (mul_nonneg hσ (dyadicScale_nonneg hD.le K))
        _ = (σ * D * Real.sqrt (2 * Real.log S.card)) * ((2 : ℝ)⁻¹ ^ K) := by
          rw [dyadicScale_def]; ring
    linarith
  have hpow_zero : Filter.Tendsto (fun K : ℕ ↦ ((2 : ℝ)⁻¹) ^ K) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have htend : Filter.Tendsto
      (fun K : ℕ ↦ (12 * Real.sqrt 2) * σ * entropyIntegral s D +
        (σ * D * Real.sqrt (2 * Real.log S.card)) * ((2 : ℝ)⁻¹ ^ K))
      Filter.atTop (nhds ((12 * Real.sqrt 2) * σ * entropyIntegral s D)) := by
    simpa using tendsto_const_nhds.add
      (hpow_zero.const_mul (σ * D * Real.sqrt (2 * Real.log S.card)))
  exact ge_of_tendsto htend (Filter.Eventually.of_forall hfor_K)

/-! ### 4. Stages 2 and 3: Monotone Limit over Cumulative Dyadic Nets and Path Continuity -/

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

private lemma measurable_finset_sup' {Ω ι : Type*} [MeasurableSpace Ω] {S : Finset ι}
    (hS : S.Nonempty) {f : ι → Ω → ℝ} (hf : ∀ i ∈ S, Measurable (f i)) :
    Measurable (fun ω ↦ S.sup' hS (fun i ↦ f i ω)) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    have heq : (fun ω ↦ (Finset.cons a t hat).sup' (Finset.cons_nonempty hat) (fun i ↦ f i ω)) =
        fun ω ↦ f a ω ⊔ t.sup' hne (fun i ↦ f i ω) := funext fun _ ↦ Finset.sup'_cons hne _
    rw [heq]
    exact (hf a (Finset.mem_cons_self a t)).sup
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma iSup_eq_toReal_iSup_ofReal_of_nonneg {m : ℕ → ℝ} (hm_nonneg : ∀ K, 0 ≤ m K) :
    (⨆ K : ℕ, m K) = (⨆ K : ℕ, ENNReal.ofReal (m K)).toReal := by
  by_cases hbdd : BddAbove (Set.range m)
  · have hm_le_iSup : ∀ K, m K ≤ ⨆ n : ℕ, m n := fun K ↦ le_ciSup hbdd K
    have hiSup_nonneg : 0 ≤ ⨆ n : ℕ, m n := (hm_nonneg 0).trans (hm_le_iSup 0)
    have hENN : (⨆ K : ℕ, ENNReal.ofReal (m K)) = ENNReal.ofReal (⨆ n : ℕ, m n) := by
      refine le_antisymm (iSup_le fun K ↦ ENNReal.ofReal_le_ofReal (hm_le_iSup K)) ?_
      have hlt_top : (⨆ K : ℕ, ENNReal.ofReal (m K)) < ⊤ :=
        (iSup_le fun K ↦ ENNReal.ofReal_le_ofReal (hm_le_iSup K)).trans_lt
          ENNReal.ofReal_lt_top
      have hm_le : ∀ n : ℕ, m n ≤ (⨆ K : ℕ, ENNReal.ofReal (m K)).toReal := fun n ↦ by
        have hle_sup : ENNReal.ofReal (m n) ≤ ⨆ K : ℕ, ENNReal.ofReal (m K) :=
          le_iSup (fun K ↦ ENNReal.ofReal (m K)) n
        have htr := ENNReal.toReal_mono hlt_top.ne hle_sup
        rwa [ENNReal.toReal_ofReal (hm_nonneg n)] at htr
      exact (ENNReal.ofReal_le_ofReal (ciSup_le hm_le)).trans_eq
        (ENNReal.ofReal_toReal hlt_top.ne)
    rw [hENN, ENNReal.toReal_ofReal hiSup_nonneg]
  · have htop : (⨆ K : ℕ, ENNReal.ofReal (m K)) = ⊤ := by
      by_contra hne_top
      refine hbdd ⟨(⨆ K : ℕ, ENNReal.ofReal (m K)).toReal, ?_⟩
      rintro _ ⟨n, rfl⟩
      have hle_sup : ENNReal.ofReal (m n) ≤ ⨆ K : ℕ, ENNReal.ofReal (m K) :=
        le_iSup (fun K ↦ ENNReal.ofReal (m K)) n
      have htr := ENNReal.toReal_mono hne_top hle_sup
      rwa [ENNReal.toReal_ofReal (hm_nonneg n)] at htr
    change sSup (Set.range m) = (⨆ K : ℕ, ENNReal.ofReal (m K)).toReal
    rw [Real.sSup_of_not_bddAbove hbdd, htop, ENNReal.toReal_top]

private lemma dudley_lintegral_bound {Ω A : Type*} [MeasurableSpace Ω] [PseudoMetricSpace A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : A → Ω → ℝ}
    {σ : ℝ} (hσ : 0 < σ) (hX : IsSubGaussianProcess μ X σ)
    {s : Set A} (hs : TotallyBounded s) {D : ℝ} (hD : 0 < D) (hdiam : Metric.diam s ≤ D)
    (t₀ : A) (ht₀ : t₀ ∈ s) (hcenter : ∀ ω, X t₀ ω = 0) (hX_meas : ∀ t, Measurable (X t))
    (hX_int_exp : ∀ t s : A, ∀ l : ℝ,
      Integrable (fun ω ↦ Real.exp (l * (X t ω - X s ω))) μ)
    (hfinite : entropyIntegralENNReal s D ≠ ⊤)
    (hcont : ∀ ω, Continuous (fun (t : ↥s) ↦ X t.1 ω)) :
    ∃ F : Ω → ℝ≥0∞, Measurable F ∧
      (∀ ω, (⨆ t ∈ s, X t ω) = (F ω).toReal) ∧
      ∫⁻ ω, F ω ∂μ ≤ ENNReal.ofReal ((12 * Real.sqrt 2) * σ * entropyIntegral s D) := by
  classical
  obtain ⟨N⟩ := exists_dyadicNets hs hD
  let U : ℕ → Finset A := fun K ↦ insert t₀ ((Finset.range (K + 1)).biUnion N.net)
  have hU_ne : ∀ K, (U K).Nonempty := fun K ↦ Finset.insert_nonempty t₀ _
  have hU_sub : ∀ K, (U K : Set A) ⊆ s := fun K x hx ↦ by
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with hx₀ | hmem
    · exact hx₀.symm ▸ ht₀
    · rcases Finset.mem_biUnion.mp hmem with ⟨k, _, hk⟩
      exact N.net_subset k hk
  have hU_mono : Monotone U := fun K₁ K₂ hle x hx ↦ by
    rcases Finset.mem_insert.mp hx with hx₀ | hmem
    · exact hx₀.symm ▸ Finset.mem_insert_self t₀ _
    · rcases Finset.mem_biUnion.mp hmem with ⟨k, hk_range, hk_net⟩
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨k, Finset.range_mono (Nat.add_le_add_right hle 1) hk_range, hk_net⟩)
  have hnet_sub_U : ∀ K, N.net K ⊆ U K := fun K x hx ↦
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨K, Finset.mem_range.mpr (Nat.lt_succ_self K), hx⟩)
  let M : ℕ → Ω → ℝ := fun K ω ↦ (U K).sup' (hU_ne K) (fun u ↦ X u ω)
  let B : ℝ := (12 * Real.sqrt 2) * σ * entropyIntegral s D
  have hM_nonneg : ∀ K ω, 0 ≤ M K ω := fun K ω ↦
    (hcenter ω) ▸ Finset.le_sup' (fun u ↦ X u ω) (Finset.mem_insert_self t₀ _)
  have hM_mono : Monotone (fun K ω ↦ ENNReal.ofReal (M K ω)) :=
    fun K₁ K₂ hle ω ↦ ENNReal.ofReal_le_ofReal
      (Finset.sup'_mono (fun u ↦ X u ω) (hU_mono hle) (hU_ne K₁))
  have hM_meas : ∀ K, Measurable (fun ω ↦ ENNReal.ofReal (M K ω)) := fun K ↦
    ENNReal.measurable_ofReal.comp
      (measurable_finset_sup' (hU_ne K) fun u _ ↦ hX_meas u)
  have hM_int_bound : ∀ K, ∫⁻ ω, ENNReal.ofReal (M K ω) ∂μ ≤ ENNReal.ofReal B := fun K ↦ by
    have hM_eq : ∀ ω, M K ω = (U K).sup' (hU_ne K) (fun u ↦ X u ω - X t₀ ω) := fun ω ↦ by
      simp only [M, hcenter ω, sub_zero]
    have hU_int : Integrable (fun ω ↦ (U K).sup' (hU_ne K) (fun u ↦ X u ω - X t₀ ω)) μ :=
      ProbabilityTheory.integrable_sup'_of_hasSubgaussianMGF (hU_ne K) fun u hu ↦
        hasSubgaussianMGF_sub_of_dist_le hσ.le hX hX_int_exp hD.le
          ((Metric.dist_le_diam_of_mem hs.isBounded (hU_sub K hu) ht₀).trans hdiam)
    have hM_int : Integrable (M K) μ := hU_int.congr (ae_of_all _ fun ω ↦ (hM_eq ω).symm)
    rw [← ofReal_integral_eq_lintegral_ofReal hM_int (ae_of_all _ (hM_nonneg K))]
    refine ENNReal.ofReal_le_ofReal ?_
    simp_rw [hM_eq]
    exact dudley_stage1_finset hσ.le hX hs hD hdiam t₀ ht₀ hX_int_exp hfinite
      (hU_ne K) (hU_sub K)
  have hlintegral_sup :
      ∫⁻ ω, (⨆ K : ℕ, ENNReal.ofReal (M K ω)) ∂μ ≤ ENNReal.ofReal B := by
    rw [lintegral_iSup hM_meas hM_mono]
    exact iSup_le hM_int_bound
  have hpt_iSup : ∀ ω, (⨆ x : ↥s, X x.1 ω) = ⨆ K : ℕ, M K ω := fun ω ↦ by
    change sSup (Set.range (fun x : ↥s ↦ X x.1 ω)) = sSup (Set.range (fun K : ℕ ↦ M K ω))
    have hub : upperBounds (Set.range (fun x : ↥s ↦ X x.1 ω)) =
        upperBounds (Set.range (fun K : ℕ ↦ M K ω)) := by
      ext L
      constructor
      · rintro hL _ ⟨K, rfl⟩
        exact Finset.sup'_le (hU_ne K) (fun u ↦ X u ω) fun u hu ↦
          hL ⟨⟨u, hU_sub K hu⟩, rfl⟩
      · rintro hL _ ⟨⟨y, hy⟩, rfl⟩
        let p : ℕ → ↥s := fun K ↦
          ⟨netProj N t₀ K y, (netProj_mem_and_dist N t₀ K hy).2.1⟩
        have hp_dist : ∀ K, dist (p K) ⟨y, hy⟩ ≤ dyadicScale D K := fun K ↦ by
          rw [Subtype.dist_eq, dist_comm]
          exact (netProj_mem_and_dist N t₀ K hy).2.2
        have hscale_zero : Filter.Tendsto (dyadicScale D) Filter.atTop (nhds 0) := by
          unfold dyadicScale
          have hpow : Filter.Tendsto (fun K : ℕ ↦ ((2 : ℝ)⁻¹) ^ K) Filter.atTop (nhds 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
          simpa using hpow.const_mul D
        have hp_tendsto : Filter.Tendsto p Filter.atTop (nhds ⟨y, hy⟩) :=
          tendsto_iff_dist_tendsto_zero.mpr
            (squeeze_zero (fun _ ↦ dist_nonneg) hp_dist hscale_zero)
        have hX_tendsto : Filter.Tendsto (fun K ↦ X (p K).1 ω) Filter.atTop (nhds (X y ω)) :=
          ((hcont ω).tendsto ⟨y, hy⟩).comp hp_tendsto
        have hX_le_L : ∀ K : ℕ, X (p K).1 ω ≤ L := fun K ↦
          (Finset.le_sup' (fun u ↦ X u ω)
            (hnet_sub_U K (netProj_mem_and_dist N t₀ K hy).1)).trans (hL ⟨K, rfl⟩)
        exact le_of_tendsto hX_tendsto (Filter.Eventually.of_forall hX_le_L)
    have hbdd_iff : BddAbove (Set.range (fun x : ↥s ↦ X x.1 ω)) ↔
        BddAbove (Set.range (fun K : ℕ ↦ M K ω)) := by simp only [BddAbove, hub]
    by_cases hbdd : BddAbove (Set.range (fun x : ↥s ↦ X x.1 ω))
    · have hbdd₂ : BddAbove (Set.range (fun K : ℕ ↦ M K ω)) := hbdd_iff.mp hbdd
      refine le_antisymm (csSup_le ⟨X t₀ ω, ⟨⟨t₀, ht₀⟩, rfl⟩⟩ ?_)
        (csSup_le ⟨M 0 ω, ⟨0, rfl⟩⟩ ?_)
      · change sSup (Set.range (fun K : ℕ ↦ M K ω)) ∈
            upperBounds (Set.range (fun x : ↥s ↦ X x.1 ω))
        rw [hub]; exact fun _ hz ↦ le_csSup hbdd₂ hz
      · change sSup (Set.range (fun x : ↥s ↦ X x.1 ω)) ∈
            upperBounds (Set.range (fun K : ℕ ↦ M K ω))
        rw [← hub]; exact fun _ hz ↦ le_csSup hbdd hz
    · rw [Real.sSup_of_not_bddAbove hbdd,
        Real.sSup_of_not_bddAbove (fun h ↦ hbdd (hbdd_iff.mpr h))]
  refine ⟨fun ω ↦ ⨆ K : ℕ, ENNReal.ofReal (M K ω), Measurable.iSup hM_meas, fun ω ↦ ?_,
    hlintegral_sup⟩
  rw [iSup_biSup_eq_iSup_subtype ht₀ (hcenter ω), hpt_iSup ω,
    iSup_eq_toReal_iSup_ofReal_of_nonneg (hM_nonneg · ω)]

/-- Under the hypotheses of `dudley`, the supremum $\sup_{t \in s} X_t$ is integrable, so the
Bochner integral in `dudley` is non-degenerate. -/
theorem integrable_iSup_of_dudley {Ω A : Type*} [MeasurableSpace Ω] [PseudoMetricSpace A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : A → Ω → ℝ}
    {σ : ℝ} (hσ : 0 < σ)
    (hX : IsSubGaussianProcess μ X σ)
    {s : Set A} (hs : TotallyBounded s)
    {D : ℝ} (hD : 0 < D) (hdiam : Metric.diam s ≤ D)
    (t₀ : A) (ht₀ : t₀ ∈ s)
    (hcenter : ∀ ω, X t₀ ω = 0)
    (hX_meas : ∀ t, Measurable (X t))
    (hX_int_exp : ∀ t s : A, ∀ l : ℝ,
      Integrable (fun ω ↦ Real.exp (l * (X t ω - X s ω))) μ)
    (hfinite : entropyIntegralENNReal s D ≠ ⊤)
    (hcont : ∀ ω, Continuous (fun (t : ↥s) ↦ X t.1 ω)) :
    Integrable (fun ω ↦ ⨆ t ∈ s, X t ω) μ := by
  obtain ⟨F, hF_meas, hpt_eq, hlint⟩ :=
    dudley_lintegral_bound hσ hX hs hD hdiam t₀ ht₀ hcenter hX_meas hX_int_exp hfinite hcont
  have hF_fin : ∫⁻ ω, F ω ∂μ ≠ ⊤ := (hlint.trans_lt ENNReal.ofReal_lt_top).ne
  exact (integrable_toReal_of_lintegral_ne_top hF_meas.aemeasurable hF_fin).congr
    (ae_of_all _ fun ω ↦ (hpt_eq ω).symm)

/-- Dudley's entropy integral theorem: for a centered sub-Gaussian process
$(X_t)_{t \in A}$ with parameter $\sigma > 0$, exponential-moment integrability of increments,
and continuous sample paths on a totally bounded set $s \subseteq A$ of diameter at most $D > 0$
with finite entropy integral,
$\mathbb{E}[\sup_{t \in s} X_t] \le 12\sqrt{2} \sigma \int_0^D
\sqrt{\log N(\varepsilon, s, d)}\,d\varepsilon$. -/
theorem dudley {Ω A : Type*} [MeasurableSpace Ω] [PseudoMetricSpace A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : A → Ω → ℝ}
    {σ : ℝ} (hσ : 0 < σ)
    (hX : IsSubGaussianProcess μ X σ)
    {s : Set A} (hs : TotallyBounded s)
    {D : ℝ} (hD : 0 < D) (hdiam : Metric.diam s ≤ D)
    (t₀ : A) (ht₀ : t₀ ∈ s)
    (hcenter : ∀ ω, X t₀ ω = 0)
    (hX_meas : ∀ t, Measurable (X t))
    (hX_int_exp : ∀ t s : A, ∀ l : ℝ,
      Integrable (fun ω ↦ Real.exp (l * (X t ω - X s ω))) μ)
    (hfinite : entropyIntegralENNReal s D ≠ ⊤)
    (hcont : ∀ ω, Continuous (fun (t : ↥s) ↦ X t.1 ω)) :
    ∫ ω, ⨆ t ∈ s, X t ω ∂μ ≤ (12 * Real.sqrt 2) * σ * entropyIntegral s D := by
  obtain ⟨F, hF_meas, hpt_eq, hlint⟩ :=
    dudley_lintegral_bound hσ hX hs hD hdiam t₀ ht₀ hcenter hX_meas hX_int_exp hfinite hcont
  have hB_nonneg : 0 ≤ (12 * Real.sqrt 2) * σ * entropyIntegral s D :=
    mul_nonneg (mul_nonneg (by positivity) hσ.le) (entropyIntegral_nonneg s D)
  simp_rw [hpt_eq]
  rw [integral_toReal hF_meas.aemeasurable
    (ae_lt_top hF_meas (hlint.trans_lt ENNReal.ofReal_lt_top).ne)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans_eq
    (ENNReal.toReal_ofReal hB_nonneg)

end Papers.arxiv_2602_02285
