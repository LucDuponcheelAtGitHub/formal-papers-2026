module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Hachem, "The SK model with a sparse
   variance profile: free energy and AMP-based magnetization estimation at high temperature",
   arXiv:2604.25535 (v2), https://arxiv.org/abs/2604.25535. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25535.PathRowLaws
public import Papers.arxiv_2604_25535.PreTapBounds

/-!
# Cavity and Path-of-Indices $L^2$ Bounds for `yIter` and `txIter` (Lemmas 11 and 12)

Locality, continuity, and measurability APIs for `txIter`, `cavityMag`, `skMagnetization`, and
`yIter`, together with complete proofs of **Lemma 11** (`lemma_v_m`) bounding
$\mathbb{E}[(\mathrm{Tanh}(y^k_i) - m_i)^2] \le C / K_n$ and **Lemma 12** (`lemma_u_v`) bounding
$\mathbb{E}[(\tilde{x}^k_i - y^k_i)^2] \le 4 (\log 2)^k$.

## Main declarations

- `Papers.arxiv_2604_25535.txIter_congr_notMem`, `txIter_congr_ne_of_mem`,
  `measurable_txIter`: off-cavity locality and measurability of `txIter`.
- `Papers.arxiv_2604_25535.cavityMag_congr_notMem`, `cavityMag_congr_ne_of_mem`,
  `continuous_cavityMag`, `measurable_cavityMag`, `continuous_skMagnetization`,
  `measurable_skMagnetization`: off-cavity locality, continuity, and measurability of
  `cavityMag` and `skMagnetization`.
- `Papers.arxiv_2604_25535.yIter_congr_notMem_succ`, `yIter_congr_ne_of_mem_succ`,
  `measurable_yIter_succ`: off-cavity locality and measurability of `yIter` for positive step
  index $l + 1$.
- `lemma_v_m_cavity`, `lemma_v_m`, `lemma_v_m_normN`: **Lemma 11**, $O(K_n^{-1})$ mean-square
  closeness between $\mathrm{Tanh}(y^k)$ and $m$.
- `lemma_u_v_cavity`, `lemma_u_v`, `lemma_u_v_normN`: **Lemma 12**, geometric contraction
  $\mathbb{E}[(\tilde{x}^k_i - y^k_i)^2] \le 4 (\log 2)^k$.

## Source correspondence

- Walid Hachem, *The SK model with a sparse variance profile: free energy and AMP-based
  magnetization estimation at high temperature*, `arXiv:2604.25535v2`, Section 2.3:
  - Lemma 11 (`arxiv.tex`, lines 1264--1299): `lemma_v_m`.
  - Lemma 12 (`arxiv.tex`, lines 1301--1319): `lemma_u_v`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2604_25535

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology ENNReal NNReal BigOperators

/-! ### Off-cavity locality, continuity, and measurability for `txIter`, `cavityMag`, `yIter` -/

/-- `txIter h W l B r` depends only on matrix entries outside rows and columns in `B`. -/
theorem txIter_congr_notMem {n : ℕ} (h : ℝ)
    {W₁ W₂ : Matrix (Fin n) (Fin n) ℝ} {B : Finset (Fin n)}
    (hW : ∀ a b : Fin n, a ∉ B → b ∉ B → W₁ a b = W₂ a b) (l : ℕ) (r : Fin n) :
    txIter h W₁ l B r = txIter h W₂ l B r := by
  induction l generalizing B r with
  | zero =>
      by_cases hr : r ∈ B
      · simp [hr]
      · simp [hr]
  | succ l ih =>
      by_cases hr : r ∈ B
      · simp [hr]
      · simp only [txIter_succ_of_notMem h _ l hr]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsB : s ∉ B := fun h' ↦ (Finset.mem_filter.mp hs).2 (Finset.mem_insert_of_mem h')
        rw [hW r s hr hsB, ih (B := insert r B)
          (fun a b ha hb ↦ hW a b (fun h' ↦ ha (Finset.mem_insert_of_mem h'))
            (fun h' ↦ hb (Finset.mem_insert_of_mem h'))) s]

/-- If `i ∈ B`, then `txIter h W l B r` is invariant under changing row and column `i` of `W`. -/
theorem txIter_congr_ne_of_mem {n : ℕ} (h : ℝ) {W₁ W₂ : Matrix (Fin n) (Fin n) ℝ}
    {i : Fin n} (hW : ∀ a b : Fin n, a ≠ i → b ≠ i → W₁ a b = W₂ a b)
    {B : Finset (Fin n)} (hi : i ∈ B) (l : ℕ) (r : Fin n) :
    txIter h W₁ l B r = txIter h W₂ l B r :=
  txIter_congr_notMem h (fun a b ha hb ↦ hW a b (fun h' ↦ ha (h' ▸ hi))
    (fun h' ↦ hb (h' ▸ hi))) l r

private lemma measurable_matrix_apply_priv {n : ℕ} (i j : Fin n) :
    Measurable (fun W : Matrix (Fin n) (Fin n) ℝ ↦ W i j) :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

/-- Matrix-level measurability of `txIter h W l B i`. -/
theorem measurable_txIter {n : ℕ} (h : ℝ) (l : ℕ)
    (B : Finset (Fin n)) (i : Fin n) :
    Measurable (fun W : Matrix (Fin n) (Fin n) ℝ ↦ txIter h W l B i) := by
  induction l generalizing B i with
  | zero =>
      by_cases hi : i ∈ B
      · simp only [txIter_of_mem h _ 0 hi]; exact measurable_const
      · simp only [txIter_zero_of_notMem h _ hi]; exact measurable_const
  | succ l ih =>
      by_cases hi : i ∈ B
      · simp only [txIter_of_mem h _ (l + 1) hi]; exact measurable_const
      · simp only [txIter_succ_of_notMem h _ l hi]
        exact measurable_finset_sum_fun _ fun r _ ↦
          (measurable_matrix_apply_priv i r).mul ((measurable_skTanh h).comp (ih (insert i B) r))

/-- `zeroRowsCols A W` depends only on matrix entries outside rows and columns in `A`. -/
theorem zeroRowsCols_congr_notMem {n : ℕ} (A : Finset (Fin n))
    {W₁ W₂ : Matrix (Fin n) (Fin n) ℝ}
    (hW : ∀ a b : Fin n, a ∉ A → b ∉ A → W₁ a b = W₂ a b) :
    zeroRowsCols A W₁ = zeroRowsCols A W₂ := by
  ext a b
  by_cases hmem : a ∈ A ∨ b ∈ A
  · simp [zeroRowsCols_apply, hmem]
  · push Not at hmem
    simp [hmem.1, hmem.2, hW a b hmem.1 hmem.2]

/-- `cavityMag A W h r` depends only on matrix entries outside rows and columns in `A`. -/
theorem cavityMag_congr_notMem {n : ℕ} (A : Finset (Fin n))
    {W₁ W₂ : Matrix (Fin n) (Fin n) ℝ}
    (hW : ∀ a b : Fin n, a ∉ A → b ∉ A → W₁ a b = W₂ a b) (h : ℝ) (r : Fin n) :
    cavityMag A W₁ h r = cavityMag A W₂ h r := by
  by_cases hr : r ∈ A
  · simp [cavityMag_of_mem, hr]
  · simp only [cavityMag_of_notMem _ h hr]
    rw [zeroRowsCols_congr_notMem A hW]

/-- If `i ∈ A`, then `cavityMag A W h r` is invariant under changing row and column `i` of `W`. -/
theorem cavityMag_congr_ne_of_mem {n : ℕ} {A : Finset (Fin n)} {i : Fin n} (hi : i ∈ A)
    {W₁ W₂ : Matrix (Fin n) (Fin n) ℝ}
    (hW : ∀ a b : Fin n, a ≠ i → b ≠ i → W₁ a b = W₂ a b) (h : ℝ) (r : Fin n) :
    cavityMag A W₁ h r = cavityMag A W₂ h r :=
  cavityMag_congr_notMem A (fun a b ha hb ↦ hW a b (fun h' ↦ ha (h' ▸ hi))
    (fun h' ↦ hb (h' ▸ hi))) h r

/-- Continuity of `cavityMag A W h i` as a function of `W`. -/
theorem continuous_cavityMag {n : ℕ} (A : Finset (Fin n)) (h : ℝ) (i : Fin n) :
    Continuous (fun W : Matrix (Fin n) (Fin n) ℝ ↦ cavityMag A W h i) := by
  have hcomp : (fun W : Matrix (Fin n) (Fin n) ℝ ↦ cavityMag A W h i) =
      fun W ↦ interpCavityMag 1 A W h 0 i := by
    ext W; simp [interpCavityMag_one]
  rw [hcomp]
  exact (continuous_interpCavityMag_pair 1 A h i).comp (continuous_id.prodMk continuous_const)

/-- Matrix-level measurability of `cavityMag A W h i`. -/
theorem measurable_cavityMag {n : ℕ} (A : Finset (Fin n)) (h : ℝ) (i : Fin n) :
    Measurable (fun W : Matrix (Fin n) (Fin n) ℝ ↦ cavityMag A W h i) :=
  (continuous_cavityMag A h i).measurable

/-- Continuity of `skMagnetization W h i` as a function of `W`. -/
theorem continuous_skMagnetization {n : ℕ} (h : ℝ) (i : Fin n) :
    Continuous (fun W : Matrix (Fin n) (Fin n) ℝ ↦ skMagnetization W h i) := by
  simpa only [cavityMag_empty] using continuous_cavityMag ∅ h i

/-- Matrix-level measurability of `skMagnetization W h i`. -/
theorem measurable_skMagnetization {n : ℕ} (h : ℝ) (i : Fin n) :
    Measurable (fun W : Matrix (Fin n) (Fin n) ℝ ↦ skMagnetization W h i) :=
  (continuous_skMagnetization h i).measurable

/-- `yIter h W (l + 1) A r` depends only on matrix entries outside rows and columns in `A`. -/
theorem yIter_congr_notMem_succ {n : ℕ} (h : ℝ)
    {W₁ W₂ : Matrix (Fin n) (Fin n) ℝ} {A : Finset (Fin n)}
    (hW : ∀ a b : Fin n, a ∉ A → b ∉ A → W₁ a b = W₂ a b) (l : ℕ) (r : Fin n) :
    yIter h W₁ (l + 1) A r = yIter h W₂ (l + 1) A r := by
  induction l generalizing A r with
  | zero =>
      by_cases hr : r ∈ A
      · simp [hr]
      · simp only [zero_add, yIter_one_of_notMem h _ hr]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsA : s ∉ A := fun h' ↦ (Finset.mem_filter.mp hs).2 (Finset.mem_insert_of_mem h')
        rw [hW r s hr hsA, cavityMag_congr_notMem (insert r A)
          (fun a b ha hb ↦ hW a b (fun h' ↦ ha (Finset.mem_insert_of_mem h'))
            (fun h' ↦ hb (Finset.mem_insert_of_mem h'))) h s]
  | succ l ih =>
      by_cases hr : r ∈ A
      · simp [hr]
      · simp only [yIter_succ_succ_of_notMem h _ l hr]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsA : s ∉ A := fun h' ↦ (Finset.mem_filter.mp hs).2 (Finset.mem_insert_of_mem h')
        rw [hW r s hr hsA, ih (A := insert r A)
          (fun a b ha hb ↦ hW a b (fun h' ↦ ha (Finset.mem_insert_of_mem h'))
            (fun h' ↦ hb (Finset.mem_insert_of_mem h'))) s]

/-- If `i ∈ A`, `yIter h W (l + 1) A r` is invariant under changing row and column `i` of `W`. -/
theorem yIter_congr_ne_of_mem_succ {n : ℕ} (h : ℝ) {W₁ W₂ : Matrix (Fin n) (Fin n) ℝ}
    {i : Fin n} (hW : ∀ a b : Fin n, a ≠ i → b ≠ i → W₁ a b = W₂ a b)
    {A : Finset (Fin n)} (hi : i ∈ A) (l : ℕ) (r : Fin n) :
    yIter h W₁ (l + 1) A r = yIter h W₂ (l + 1) A r :=
  yIter_congr_notMem_succ h (fun a b ha hb ↦ hW a b (fun h' ↦ ha (h' ▸ hi))
    (fun h' ↦ hb (h' ▸ hi))) l r

/-- Matrix-level measurability of `yIter h W (l + 1) A i`. -/
theorem measurable_yIter_succ {n : ℕ} (h : ℝ) (l : ℕ)
    (A : Finset (Fin n)) (i : Fin n) :
    Measurable (fun W : Matrix (Fin n) (Fin n) ℝ ↦ yIter h W (l + 1) A i) := by
  induction l generalizing A i with
  | zero =>
      by_cases hi : i ∈ A
      · simp only [zero_add, yIter_of_mem h _ 1 hi]; exact measurable_const
      · simp only [zero_add, yIter_one_of_notMem h _ hi]
        exact measurable_finset_sum_fun _ fun r _ ↦
          (measurable_matrix_apply_priv i r).mul (measurable_cavityMag (insert i A) h r)
  | succ l ih =>
      by_cases hi : i ∈ A
      · simp only [yIter_of_mem h _ (l + 2) hi]; exact measurable_const
      · simp only [yIter_succ_succ_of_notMem h _ l hi]
        exact measurable_finset_sum_fun _ fun r _ ↦
          (measurable_matrix_apply_priv i r).mul ((measurable_skTanh h).comp (ih (insert i A) r))

/-! ### Lemma 11: $O(K_n^{-1})$ closeness of $\mathrm{Tanh}(y^k)$ to $m$ -/

private lemma yIter_one_eq_sum_univ {n : ℕ} (h : ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (A : Finset (Fin n)) {i : Fin n} (hi : i ∉ A) :
    yIter h W 1 A i = ∑ k : Fin n, W i k * cavityMag (insert i A) W h k := by
  rw [yIter_one_of_notMem h W hi]
  have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
    (· ∉ insert i A) (fun k ↦ W i k * cavityMag (insert i A) W h k)).symm
  have hzero : ∑ k ∈ Finset.univ.filter (fun k ↦ ¬ k ∉ insert i A),
      W i k * cavityMag (insert i A) W h k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hk_mem : k ∈ insert i A := Decidable.not_not.mp (Finset.mem_filter.mp hk).2
      rw [cavityMag_of_mem W h hk_mem, mul_zero]
  linarith

private lemma integrable_skTanh_yIter_sub_cavityMag_sq
    {t : ℝ} {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → Matrix (Fin n) (Fin n) ℝ} (hW : IsSKMatrix t S P W)
    (h : ℝ) (m : ℕ) (A : Finset (Fin n)) (i : Fin n) :
    Integrable (fun ω ↦ (skTanh h (yIter h (W ω) (m + 1) A i) -
      cavityMag A (W ω) h i) ^ 2) P := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  refine Integrable.of_bound
    (((((measurable_skTanh h).comp (measurable_yIter_succ h m A i)).sub
      (measurable_cavityMag A h i)).pow_const 2).comp_aemeasurable
      hW.aemeasurable).aestronglyMeasurable 4
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  have hsub : |skTanh h (yIter h (W ω) (m + 1) A i) - cavityMag A (W ω) h i| ≤ 2 :=
    (abs_sub _ _).trans (by
      linarith [abs_skTanh_le_one h (yIter h (W ω) (m + 1) A i),
        abs_cavityMag_le_one A (W ω) h i])
  exact (pow_le_pow_left₀ (abs_nonneg _) hsub 2).trans (by norm_num)

/-- Cavity-inductive form of **Lemma 11** (`arxiv.tex`, lines 1264--1299):
for every $l \in \mathbb{N}$ (corresponding to iterate index $l + 1 \ge 1$), there exists $C > 0$
depending only on $l$, $\boldsymbol{C}_s$, $\boldsymbol{C}_{\mathrm{row}}$, and $t$ such that for
all $n > 0$, `IsSKMatrix t (S n) P W`, $A \subseteq [n]$, and $i \notin A$,
$\mathbb{E}[(\mathrm{Tanh}(y^{l+1}_{(A), i}) - m_{(A), i})^2] \le C / K_n$. -/
theorem lemma_v_m_cavity
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs t : ℝ}
    (hK : SatisfiesAssK S K Cs) (ht : SatisfiesAssHTNonneg t S) (h : ℝ) (l : ℕ) :
    ∃ C > 0, ∀ {n : ℕ}, 0 < n →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : Ω → Matrix (Fin n) (Fin n) ℝ}, IsSKMatrix t (S n) P W →
      ∀ (A : Finset (Fin n)) {i : Fin n}, i ∉ A →
      Integrable (fun ω ↦ (skTanh h (yIter h (W ω) (l + 1) A i) -
        cavityMag A (W ω) h i) ^ 2) P ∧
      ∫ ω, (skTanh h (yIter h (W ω) (l + 1) A i) -
        cavityMag A (W ω) h i) ^ 2 ∂P ≤ C / K n := by
  obtain ⟨C₀, hC₀, hpre⟩ := lemma_preTAP_reduced hK ht h
  induction l with
  | zero =>
      refine ⟨C₀, hC₀, fun {n} hn {Ω} _ {P} {W} hW A {i} hi ↦
        ⟨integrable_skTanh_yIter_sub_cavityMag_sq hW h 0 A i, ?_⟩⟩
      have heq : (fun ω ↦ (skTanh h (yIter h (W ω) (0 + 1) A i) -
            cavityMag A (W ω) h i) ^ 2) =
          fun ω ↦ (cavityMag A (W ω) h i -
            skTanh h (∑ k : Fin n, W ω i k * cavityMag (insert i A) (W ω) h k)) ^ 2 := by
        ext ω; rw [zero_add, yIter_one_eq_sum_univ h (W ω) A hi, sub_sq_comm]
      rw [heq]
      exact hpre hn hW A hi
  | succ l ih =>
      obtain ⟨C₁, hC₁, hih⟩ := ih
      refine ⟨2 * C₁ + 2 * C₀, by positivity, fun {n} hn {Ω} _ {P} {W} hW A {i} hi ↦ ?_⟩
      have : IsProbabilityMeasure P := hW.isProbabilityMeasure
      have hVP := hK.isVarianceProfile hn
      have hK_pos : 0 < K n := hK.isSparsityScale.pos hn
      have ht_cRow : t * cRow S ≤ 1 := (ht.mul_cRow_lt.trans log_two_lt_one).le
      let B : Finset (Fin n) := insert i A
      let R : Finset (Fin n) := Finset.univ.filter (· ∉ B)
      have hiR : i ∉ R := by simp [R, B]
      let c : Fin n → Matrix (Fin n) (Fin n) ℝ → ℝ := fun r M ↦
        skTanh h (yIter h M (l + 1) B r) - cavityMag B M h r
      have hc_m : ∀ r ∈ R, Measurable (c r) := fun r _ ↦
        ((measurable_skTanh h).comp (measurable_yIter_succ h l B r)).sub
          (measurable_cavityMag B h r)
      have hc_off : ∀ r ∈ R, ∀ W₁ W₂ : Matrix (Fin n) (Fin n) ℝ,
          (∀ a b, a ≠ i → b ≠ i → W₁ a b = W₂ a b) → c r W₁ = c r W₂ := fun r _ _ _ hM ↦ by
        dsimp [c]
        rw [yIter_congr_ne_of_mem_succ h hM (Finset.mem_insert_self i A) l r,
          cavityMag_congr_ne_of_mem (Finset.mem_insert_self i A) hM h r]
      have hc_sq : ∀ r ∈ R, Integrable (fun ω ↦ (c r (W ω)) ^ 2) P := fun r _ ↦
        integrable_skTanh_yIter_sub_cavityMag_sq hW h l B r
      obtain ⟨hdiff_int, hdiff_eq⟩ := integral_skMatrix_row_sum_sq ht.nonneg hVP hW hiR
        hc_m hc_off hc_sq
      have hdiff_rw : (fun ω ↦ (∑ r ∈ R, W ω i r * c r (W ω)) ^ 2) =
          fun ω ↦ (yIter h (W ω) (l + 2) A i - yIter h (W ω) 1 A i) ^ 2 := by
        ext ω
        rw [yIter_succ_succ_of_notMem h (W ω) l hi, yIter_one_of_notMem h (W ω) hi,
          ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun r _ ↦ by dsimp [c, B]; ring
      rw [hdiff_rw] at hdiff_int hdiff_eq
      have hdiff_le : ∫ ω, (yIter h (W ω) (l + 2) A i - yIter h (W ω) 1 A i) ^ 2 ∂P ≤
          C₁ / K n := by
        rw [hdiff_eq]
        have hrow : ∑ r ∈ R, S n i r ≤ cRow S :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R)
            (fun _ _ _ ↦ hVP.nonneg i _)).trans
            ((sum_row_le_rowSumNorm_of_nonneg hVP.nonneg i).trans (hK.rowSumNorm_le_cRow hn))
        calc t * ∑ r ∈ R, S n i r * ∫ ω, (c r (W ω)) ^ 2 ∂P
            ≤ t * ∑ r ∈ R, S n i r * (C₁ / K n) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr ↦ by
                have hrB : r ∉ B := (Finset.mem_filter.mp hr).2
                exact mul_le_mul_of_nonneg_left (hih hn hW B hrB).2 (hVP.nonneg i r))
                ht.nonneg
          _ = t * (∑ r ∈ R, S n i r) * (C₁ / K n) := by rw [← Finset.sum_mul]; ring
          _ ≤ t * cRow S * (C₁ / K n) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hrow ht.nonneg) (by positivity)
          _ ≤ 1 * (C₁ / K n) := mul_le_mul_of_nonneg_right ht_cRow (by positivity)
          _ = C₁ / K n := one_mul _
      have hpre_int : Integrable (fun ω ↦ (cavityMag A (W ω) h i -
          skTanh h (yIter h (W ω) 1 A i)) ^ 2) P := by
        simpa only [zero_add, sub_sq_comm] using
          integrable_skTanh_yIter_sub_cavityMag_sq hW h 0 A i
      have hpre_le : ∫ ω, (cavityMag A (W ω) h i - skTanh h (yIter h (W ω) 1 A i)) ^ 2 ∂P ≤
          C₀ / K n := by
        have heq : (fun ω ↦ (cavityMag A (W ω) h i - skTanh h (yIter h (W ω) 1 A i)) ^ 2) =
            fun ω ↦ (cavityMag A (W ω) h i -
              skTanh h (∑ k : Fin n, W ω i k * cavityMag B (W ω) h k)) ^ 2 := by
          ext ω; rw [yIter_one_eq_sum_univ h (W ω) A hi]
        rw [heq]; exact hpre hn hW A hi
      have hint_main := integrable_skTanh_yIter_sub_cavityMag_sq hW h (l + 1) A i
      have hpt : ∀ ω, (skTanh h (yIter h (W ω) (l + 2) A i) - cavityMag A (W ω) h i) ^ 2 ≤
          2 * (yIter h (W ω) (l + 2) A i - yIter h (W ω) 1 A i) ^ 2 +
          2 * (cavityMag A (W ω) h i - skTanh h (yIter h (W ω) 1 A i)) ^ 2 := fun ω ↦ by
        have htri : (skTanh h (yIter h (W ω) (l + 2) A i) - cavityMag A (W ω) h i) ^ 2 ≤
            2 * (skTanh h (yIter h (W ω) (l + 2) A i) - skTanh h (yIter h (W ω) 1 A i)) ^ 2 +
            2 * (cavityMag A (W ω) h i - skTanh h (yIter h (W ω) 1 A i)) ^ 2 := by
          nlinarith [sq_nonneg ((skTanh h (yIter h (W ω) (l + 2) A i) -
            skTanh h (yIter h (W ω) 1 A i)) +
            (cavityMag A (W ω) h i - skTanh h (yIter h (W ω) 1 A i)))]
        have hlip : (skTanh h (yIter h (W ω) (l + 2) A i) -
              skTanh h (yIter h (W ω) 1 A i)) ^ 2 ≤
            (yIter h (W ω) (l + 2) A i - yIter h (W ω) 1 A i) ^ 2 := by
          rw [← sq_abs (skTanh h _ - skTanh h _), ← sq_abs (yIter _ _ _ _ _ - yIter _ _ _ _ _)]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_skTanh_sub_le h _ _) 2
        linarith
      have hint_sum : Integrable (fun ω ↦
          2 * (yIter h (W ω) (l + 2) A i - yIter h (W ω) 1 A i) ^ 2 +
          2 * (cavityMag A (W ω) h i - skTanh h (yIter h (W ω) 1 A i)) ^ 2) P :=
        (hdiff_int.const_mul 2).add (hpre_int.const_mul 2)
      refine ⟨hint_main, (integral_mono hint_main hint_sum hpt).trans ?_⟩
      rw [integral_add (hdiff_int.const_mul 2) (hpre_int.const_mul 2),
        integral_const_mul, integral_const_mul]
      calc 2 * ∫ ω, (yIter h (W ω) (l + 2) A i - yIter h (W ω) 1 A i) ^ 2 ∂P +
            2 * ∫ ω, (cavityMag A (W ω) h i - skTanh h (yIter h (W ω) 1 A i)) ^ 2 ∂P
          ≤ 2 * (C₁ / K n) + 2 * (C₀ / K n) := by gcongr
        _ = (2 * C₁ + 2 * C₀) / K n := by ring

/-- **Lemma 11** (`arxiv.tex`, lines 1264--1299): for every integer $k > 0$,
there exists $C > 0$ depending only on $k$, $\boldsymbol{C}_s$, $\boldsymbol{C}_{\mathrm{row}}$,
and $t$ such that for all $n > 0$, `IsSKMatrix t (S n) P W`, and $i \in [n]$,
$\mathbb{E}[(\mathrm{Tanh}(y^k_i) - m_i)^2] \le C / K_n$. -/
theorem lemma_v_m
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs t : ℝ}
    (hK : SatisfiesAssK S K Cs) (ht : SatisfiesAssHTNonneg t S) (h : ℝ)
    {k : ℕ} (hk : 0 < k) :
    ∃ C > 0, ∀ {n : ℕ}, 0 < n →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : Ω → Matrix (Fin n) (Fin n) ℝ}, IsSKMatrix t (S n) P W → ∀ (i : Fin n),
      Integrable (fun ω ↦ (skTanh h (yIter h (W ω) k ∅ i) -
        skMagnetization (W ω) h i) ^ 2) P ∧
      ∫ ω, (skTanh h (yIter h (W ω) k ∅ i) -
        skMagnetization (W ω) h i) ^ 2 ∂P ≤ C / K n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨C, hC, hbd⟩ := lemma_v_m_cavity hK ht h m
  refine ⟨C, hC, fun {n} hn {Ω} _ {P} {W} hW i ↦ ?_⟩
  simpa only [cavityMag_empty] using hbd hn hW ∅ (Finset.notMem_empty i)

/-- Normalized Euclidean norm bound $\mathbb{E}\|\mathrm{Tanh}(y^k) - m\|_n^2 \le C / K_n$
deduced from **Lemma 11**. -/
theorem lemma_v_m_normN
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs t : ℝ}
    (hK : SatisfiesAssK S K Cs) (ht : SatisfiesAssHTNonneg t S) (h : ℝ)
    {k : ℕ} (hk : 0 < k) :
    ∃ C > 0, ∀ {n : ℕ}, 0 < n →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : Ω → Matrix (Fin n) (Fin n) ℝ}, IsSKMatrix t (S n) P W →
      Integrable (fun ω ↦ normN ((skTanh h ∘ yIter h (W ω) k ∅) -
        skMagnetization (W ω) h) ^ 2) P ∧
      ∫ ω, normN ((skTanh h ∘ yIter h (W ω) k ∅) -
        skMagnetization (W ω) h) ^ 2 ∂P ≤ C / K n := by
  obtain ⟨C, hC, hbd⟩ := lemma_v_m hK ht h hk
  refine ⟨C, hC, fun {n} hn {Ω} _ {P} {W} hW ↦ ?_⟩
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨hsum_int, hsum_eq⟩ := integrable_sum_and_integral (Finset.univ : Finset (Fin n))
    (f := fun i ω ↦ (skTanh h (yIter h (W ω) k ∅ i) - skMagnetization (W ω) h i) ^ 2)
    fun i _ ↦ (hbd hn hW i).1
  have heq : (fun ω ↦ normN ((skTanh h ∘ yIter h (W ω) k ∅) -
        skMagnetization (W ω) h) ^ 2) =
      fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        (skTanh h (yIter h (W ω) k ∅ i) - skMagnetization (W ω) h i) ^ 2 := by
    ext ω; rw [normN_sq hn, div_eq_inv_mul]; rfl
  rw [heq]
  refine ⟨hsum_int.const_mul _, ?_⟩
  rw [integral_const_mul, hsum_eq]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc (n : ℝ)⁻¹ * ∑ i : Fin n,
          ∫ ω, (skTanh h (yIter h (W ω) k ∅ i) - skMagnetization (W ω) h i) ^ 2 ∂P
      ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, C / K n :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hbd hn hW i).2)
          (inv_nonneg.mpr hn_pos.le)
    _ = (n : ℝ)⁻¹ * ((n : ℝ) * (C / K n)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = C / K n := by field_simp [hn_pos.ne']

/-! ### Lemma 12: geometric decay $\mathbb{E}[(\tilde{x}^k_i - y^k_i)^2]
\le 4 (\log 2)^k$ -/

/-- Cavity-inductive form of **Lemma 12** (`arxiv.tex`, lines 1301--1319):
for every $l \in \mathbb{N}$ (corresponding to iterate index $l + 1 \ge 1$), every $n > 0$,
`IsSKMatrix t (S n) P W`, $A \subseteq [n]$, and $i \notin A$,
$\mathbb{E}[(\tilde{x}^{l+1}_{(A), i} - y^{l+1}_{(A), i})^2] \le 4 (\log 2)^{l+1}$. -/
theorem lemma_u_v_cavity
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs t : ℝ}
    (hK : SatisfiesAssK S K Cs) (ht : SatisfiesAssHTNonneg t S) (h : ℝ) (l : ℕ)
    {n : ℕ} (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → Matrix (Fin n) (Fin n) ℝ} (hW : IsSKMatrix t (S n) P W)
    (A : Finset (Fin n)) {i : Fin n} (hi : i ∉ A) :
    Integrable (fun ω ↦ (txIter h (W ω) (l + 1) A i - yIter h (W ω) (l + 1) A i) ^ 2) P ∧
      ∫ ω, (txIter h (W ω) (l + 1) A i - yIter h (W ω) (l + 1) A i) ^ 2 ∂P ≤
        4 * (Real.log 2) ^ (l + 1) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hVP := hK.isVarianceProfile hn
  have hlog2_nn : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  have ht_cRow_le : t * cRow S ≤ Real.log 2 := ht.mul_cRow_lt.le
  induction l generalizing A i with
  | zero =>
      let B : Finset (Fin n) := insert i A
      let R : Finset (Fin n) := Finset.univ.filter (· ∉ B)
      have hiR : i ∉ R := by simp [R, B]
      let c : Fin n → Matrix (Fin n) (Fin n) ℝ → ℝ := fun r M ↦
        skTanh h 0 - cavityMag B M h r
      have hc_m : ∀ r ∈ R, Measurable (c r) := fun r _ ↦
        measurable_const.sub (measurable_cavityMag B h r)
      have hc_off : ∀ r ∈ R, ∀ W₁ W₂ : Matrix (Fin n) (Fin n) ℝ,
          (∀ a b, a ≠ i → b ≠ i → W₁ a b = W₂ a b) → c r W₁ = c r W₂ := fun r _ _ _ hM ↦ by
        dsimp [c]; rw [cavityMag_congr_ne_of_mem (Finset.mem_insert_self i A) hM h r]
      have hc_bdd : ∀ r ∈ R, ∀ M : Matrix (Fin n) (Fin n) ℝ, |c r M| ≤ 2 := fun r _ M ↦
        (abs_sub _ _).trans (by linarith [abs_skTanh_le_one h 0, abs_cavityMag_le_one B M h r])
      have hc_sq : ∀ r ∈ R, Integrable (fun ω ↦ (c r (W ω)) ^ 2) P := fun r hr ↦
        Integrable.of_bound
          ((((hc_m r hr).pow_const 2).comp_aemeasurable hW.aemeasurable).aestronglyMeasurable)
          4 (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_pow]
            exact (pow_le_pow_left₀ (abs_nonneg _) (hc_bdd r hr (W ω)) 2).trans (by norm_num))
      obtain ⟨hint, hint_eq⟩ := integral_skMatrix_row_sum_sq ht.nonneg hVP hW hiR
        hc_m hc_off hc_sq
      have heq : (fun ω ↦ (∑ r ∈ R, W ω i r * c r (W ω)) ^ 2) =
          fun ω ↦ (txIter h (W ω) (0 + 1) A i - yIter h (W ω) (0 + 1) A i) ^ 2 := by
        ext ω
        rw [zero_add, txIter_succ_of_notMem h (W ω) 0 hi, yIter_one_of_notMem h (W ω) hi,
          ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrB : r ∉ B := (Finset.mem_filter.mp hr).2
        rw [txIter_zero_of_notMem h (W ω) hrB]; dsimp [c, B]; ring
      rw [heq] at hint hint_eq
      refine ⟨hint, hint_eq.symm ▸ ?_⟩
      have hrow : ∑ r ∈ R, S n i r ≤ cRow S :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R)
          (fun _ _ _ ↦ hVP.nonneg i _)).trans
          ((sum_row_le_rowSumNorm_of_nonneg hVP.nonneg i).trans (hK.rowSumNorm_le_cRow hn))
      have hc_int_le : ∀ r ∈ R, ∫ ω, (c r (W ω)) ^ 2 ∂P ≤ 4 := fun r hr ↦
        (integral_mono (hc_sq r hr) (integrable_const 4) fun ω ↦ by
          rw [← sq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _) (hc_bdd r hr (W ω)) 2).trans (by norm_num)).trans
          (by simp)
      calc t * ∑ r ∈ R, S n i r * ∫ ω, (c r (W ω)) ^ 2 ∂P
          ≤ t * ∑ r ∈ R, S n i r * 4 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr ↦
              mul_le_mul_of_nonneg_left (hc_int_le r hr) (hVP.nonneg i r)) ht.nonneg
        _ = t * (∑ r ∈ R, S n i r) * 4 := by rw [← Finset.sum_mul]; ring
        _ ≤ t * cRow S * 4 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrow ht.nonneg) (by positivity)
        _ ≤ Real.log 2 * 4 := mul_le_mul_of_nonneg_right ht_cRow_le (by positivity)
        _ = 4 * (Real.log 2) ^ (0 + 1) := by ring
  | succ l ih =>
      let B : Finset (Fin n) := insert i A
      let R : Finset (Fin n) := Finset.univ.filter (· ∉ B)
      have hiR : i ∉ R := by simp [R, B]
      let c : Fin n → Matrix (Fin n) (Fin n) ℝ → ℝ := fun r M ↦
        skTanh h (txIter h M (l + 1) B r) - skTanh h (yIter h M (l + 1) B r)
      have hc_m : ∀ r ∈ R, Measurable (c r) := fun r _ ↦
        ((measurable_skTanh h).comp (measurable_txIter h (l + 1) B r)).sub
          ((measurable_skTanh h).comp (measurable_yIter_succ h l B r))
      have hc_off : ∀ r ∈ R, ∀ W₁ W₂ : Matrix (Fin n) (Fin n) ℝ,
          (∀ a b, a ≠ i → b ≠ i → W₁ a b = W₂ a b) → c r W₁ = c r W₂ := fun r _ _ _ hM ↦ by
        dsimp [c]
        rw [txIter_congr_ne_of_mem h hM (Finset.mem_insert_self i A) (l + 1) r,
          yIter_congr_ne_of_mem_succ h hM (Finset.mem_insert_self i A) l r]
      have hc_sq : ∀ r ∈ R, Integrable (fun ω ↦ (c r (W ω)) ^ 2) P := fun r hr ↦
        Integrable.of_bound
          ((((hc_m r hr).pow_const 2).comp_aemeasurable hW.aemeasurable).aestronglyMeasurable)
          4 (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_pow]
            have hb : |c r (W ω)| ≤ 2 := (abs_sub _ _).trans (by
              linarith [abs_skTanh_le_one h (txIter h (W ω) (l + 1) B r),
                abs_skTanh_le_one h (yIter h (W ω) (l + 1) B r)])
            exact (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans (by norm_num))
      obtain ⟨hint, hint_eq⟩ := integral_skMatrix_row_sum_sq ht.nonneg hVP hW hiR
        hc_m hc_off hc_sq
      have heq : (fun ω ↦ (∑ r ∈ R, W ω i r * c r (W ω)) ^ 2) =
          fun ω ↦ (txIter h (W ω) (l + 2) A i - yIter h (W ω) (l + 2) A i) ^ 2 := by
        ext ω
        rw [txIter_succ_of_notMem h (W ω) (l + 1) hi, yIter_succ_succ_of_notMem h (W ω) l hi,
          ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun r _ ↦ by dsimp [c, B]; ring
      rw [heq] at hint hint_eq
      refine ⟨hint, hint_eq.symm ▸ ?_⟩
      have hrow : ∑ r ∈ R, S n i r ≤ cRow S :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R)
          (fun _ _ _ ↦ hVP.nonneg i _)).trans
          ((sum_row_le_rowSumNorm_of_nonneg hVP.nonneg i).trans (hK.rowSumNorm_le_cRow hn))
      have hc_int_le : ∀ r ∈ R, ∫ ω, (c r (W ω)) ^ 2 ∂P ≤ 4 * (Real.log 2) ^ (l + 1) := by
        intro r hr
        have hrB : r ∉ B := (Finset.mem_filter.mp hr).2
        obtain ⟨hih_int, hih_le⟩ := ih B hrB
        refine (integral_mono (hc_sq r hr) hih_int fun ω ↦ ?_).trans hih_le
        dsimp only [c]
        rw [← sq_abs (skTanh h _ - skTanh h _), ← sq_abs (txIter _ _ _ _ _ - yIter _ _ _ _ _)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_skTanh_sub_le h _ _) 2
      calc t * ∑ r ∈ R, S n i r * ∫ ω, (c r (W ω)) ^ 2 ∂P
          ≤ t * ∑ r ∈ R, S n i r * (4 * (Real.log 2) ^ (l + 1)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr ↦
              mul_le_mul_of_nonneg_left (hc_int_le r hr) (hVP.nonneg i r)) ht.nonneg
        _ = t * (∑ r ∈ R, S n i r) * (4 * (Real.log 2) ^ (l + 1)) := by
            rw [← Finset.sum_mul]; ring
        _ ≤ t * cRow S * (4 * (Real.log 2) ^ (l + 1)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrow ht.nonneg) (by positivity)
        _ ≤ Real.log 2 * (4 * (Real.log 2) ^ (l + 1)) :=
            mul_le_mul_of_nonneg_right ht_cRow_le (by positivity)
        _ = 4 * (Real.log 2) ^ (l + 2) := by rw [pow_succ]; ring

/-- **Lemma 12** (`arxiv.tex`, lines 1301--1319): for every integer $k > 0$,
$n > 0$, `IsSKMatrix t (S n) P W`, and $i \in [n]$,
$\mathbb{E}[(\tilde{x}^k_i - y^k_i)^2] \le 4 (\log 2)^k$. -/
theorem lemma_u_v
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs t : ℝ}
    (hK : SatisfiesAssK S K Cs) (ht : SatisfiesAssHTNonneg t S) (h : ℝ)
    {k : ℕ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → Matrix (Fin n) (Fin n) ℝ} (hW : IsSKMatrix t (S n) P W) (i : Fin n) :
    Integrable (fun ω ↦ (txIter h (W ω) k ∅ i - yIter h (W ω) k ∅ i) ^ 2) P ∧
      ∫ ω, (txIter h (W ω) k ∅ i - yIter h (W ω) k ∅ i) ^ 2 ∂P ≤ 4 * (Real.log 2) ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact lemma_u_v_cavity hK ht h m hn hW ∅ (Finset.notMem_empty i)

/-- Normalized Euclidean norm bound $\mathbb{E}\|\tilde{x}^k - y^k\|_n^2 \le 4 (\log 2)^k$ deduced
from **Lemma 12**. -/
theorem lemma_u_v_normN
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs t : ℝ}
    (hK : SatisfiesAssK S K Cs) (ht : SatisfiesAssHTNonneg t S) (h : ℝ)
    {k : ℕ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → Matrix (Fin n) (Fin n) ℝ} (hW : IsSKMatrix t (S n) P W) :
    Integrable (fun ω ↦ normN (txIter h (W ω) k ∅ - yIter h (W ω) k ∅) ^ 2) P ∧
      ∫ ω, normN (txIter h (W ω) k ∅ - yIter h (W ω) k ∅) ^ 2 ∂P ≤ 4 * (Real.log 2) ^ k := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨hsum_int, hsum_eq⟩ := integrable_sum_and_integral (Finset.univ : Finset (Fin n))
    (f := fun i ω ↦ (txIter h (W ω) k ∅ i - yIter h (W ω) k ∅ i) ^ 2)
    fun i _ ↦ (lemma_u_v hK ht h hk hn hW i).1
  have heq : (fun ω ↦ normN (txIter h (W ω) k ∅ - yIter h (W ω) k ∅) ^ 2) =
      fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        (txIter h (W ω) k ∅ i - yIter h (W ω) k ∅ i) ^ 2 := by
    ext ω; rw [normN_sq hn, div_eq_inv_mul]; rfl
  rw [heq]
  refine ⟨hsum_int.const_mul _, ?_⟩
  rw [integral_const_mul, hsum_eq]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc (n : ℝ)⁻¹ * ∑ i : Fin n,
          ∫ ω, (txIter h (W ω) k ∅ i - yIter h (W ω) k ∅ i) ^ 2 ∂P
      ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, 4 * (Real.log 2) ^ k :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          (lemma_u_v hK ht h hk hn hW i).2) (inv_nonneg.mpr hn_pos.le)
    _ = (n : ℝ)⁻¹ * ((n : ℝ) * (4 * (Real.log 2) ^ k)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = 4 * (Real.log 2) ^ k := by field_simp [hn_pos.ne']

end Papers.arxiv_2604_25535
