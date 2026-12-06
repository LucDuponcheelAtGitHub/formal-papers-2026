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

public import Papers.arxiv_2604_25535.PathStateEvolution

/-!
# Polynomial Approximation of Path-of-Indices `skTanh` Iterates (Lemma 14)

Comparison between the polynomial path-of-indices iterates $\check{x}^l_{(B), i}$ (`cxIter`)
and the $\mathrm{Tanh}$ path-of-indices iterates $\tilde{x}^l_{(B), i}$ (`txIter`) under uniform
Gaussian $L^2$ polynomial approximation on $[0, \sqrt{2}]$, proving both a parameterized theorem
`lemma_tx_cx_of_approx` (allowing reuse of a shared approximating polynomial across lemmas) and
**Lemma 14** (`lemma_tx_cx`).

## Main declarations

- `Papers.arxiv_2604_25535.integrable_cxIter_sub_txIter_sq`: square-integrability of
  $\check{x}^l_{(B), i} - \tilde{x}^l_{(B), i}$ for arbitrary `Polynomial ℝ`, depth `l`, cavity
  set `B`, and spin index `i`.
- `Papers.arxiv_2604_25535.lemma_tx_cx_of_approx_cavity`, `lemma_tx_cx_of_approx`,
  `lemma_tx_cx_of_approx_limsup`, `lemma_tx_cx_of_approx_normN`: uniform $L^2$ error bound
  $C e$ for any polynomial $p$ approximating `skTanh h` to $L^2$-accuracy $e$ on $[0, \sqrt{2}]$,
  with $C > 0$ independent of $e$, $p$, and $n$.
- `Papers.arxiv_2604_25535.lemma_tx_cx`: **Lemma 14**, existence of an
  approximating polynomial $f_\varepsilon$ with $f_\varepsilon(0) = \mathrm{Tanh}(0)$ achieving
  $\limsup_n \max_{i \in [n]} \mathbb{E}[(\check{x}^k_i - \tilde{x}^k_i)^2] \le \varepsilon$.

## Source correspondence

- Walid Hachem, *The SK model with a sparse variance profile: free energy and AMP-based
  magnetization estimation at high temperature*, `arXiv:2604.25535v2`, Section 2.3,
  Lemma 14 (`arxiv.tex`, lines 1549--1669).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2604_25535

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology ENNReal NNReal BigOperators

/-! ### Private `txIter` measurability and off-cavity locality helpers -/

private lemma txIter_congr_notMem_priv {n : ℕ} (h : ℝ)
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

private lemma txIter_congr_ne_of_mem_priv {n : ℕ} (h : ℝ) {W₁ W₂ : Matrix (Fin n) (Fin n) ℝ}
    {i : Fin n} (hW : ∀ a b : Fin n, a ≠ i → b ≠ i → W₁ a b = W₂ a b)
    {B : Finset (Fin n)} (hi : i ∈ B) (l : ℕ) (r : Fin n) :
    txIter h W₁ l B r = txIter h W₂ l B r :=
  txIter_congr_notMem_priv h (fun a b ha hb ↦ hW a b (fun h' ↦ ha (h' ▸ hi))
    (fun h' ↦ hb (h' ▸ hi))) l r

private lemma measurable_matrix_apply_priv {n : ℕ} (i j : Fin n) :
    Measurable (fun W : Matrix (Fin n) (Fin n) ℝ ↦ W i j) :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

private lemma measurable_txIter_priv {n : ℕ} (h : ℝ) (l : ℕ)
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

/-! ### Integrability and conditional-variance recursion for `cxIter - txIter` -/

private lemma integrable_poly_sub_skTanh_txIter_sq
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs t : ℝ}
    (hK : SatisfiesAssK S K Cs) (ht : 0 ≤ t) {n : ℕ} (hn : 0 < n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → Matrix (Fin n) (Fin n) ℝ} (hW : IsSKMatrix t (S n) P W)
    (h : ℝ) (p : Polynomial ℝ) (l : ℕ) (B : Finset (Fin n)) (r : Fin n) :
    Integrable (fun ω ↦ (p.eval (cxIter p (W ω) l B r) -
      skTanh h (txIter h (W ω) l B r)) ^ 2) P := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨hint_p, _⟩ := (exists_integral_pl_cxIter_le hK ht p
    ((Polynomial.isPseudoLipschitz p).sq) l).choose_spec.2 n hn P W hW B r
  have hdom : Integrable (fun ω ↦ 2 * (p.eval (cxIter p (W ω) l B r)) ^ 2 + 2) P :=
    (hint_p.const_mul 2).add (integrable_const 2)
  have hm : AEStronglyMeasurable (fun ω ↦
      (p.eval (cxIter p (W ω) l B r) - skTanh h (txIter h (W ω) l B r)) ^ 2) P :=
    ((((p.continuous.measurable.comp (measurable_cxIter p l B r)).sub
      ((measurable_skTanh h).comp (measurable_txIter_priv h l B r))).pow_const
      2).comp_aemeasurable hW.aemeasurable).aestronglyMeasurable
  refine hdom.mono' hm (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hsq : skTanh h (txIter h (W ω) l B r) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (abs_skTanh_le_one h _) 2).trans_eq (one_pow 2)
  nlinarith [sq_nonneg (p.eval (cxIter p (W ω) l B r) + skTanh h (txIter h (W ω) l B r))]

private lemma integral_cxIter_sub_txIter_sq_succ
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs t : ℝ}
    (hK : SatisfiesAssK S K Cs) (ht : 0 ≤ t) {n : ℕ} (hn : 0 < n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → Matrix (Fin n) (Fin n) ℝ} (hW : IsSKMatrix t (S n) P W)
    (h : ℝ) (p : Polynomial ℝ) (l : ℕ) {B : Finset (Fin n)} {i : Fin n} (hi : i ∉ B) :
    Integrable (fun ω ↦ (cxIter p (W ω) (l + 1) B i -
        txIter h (W ω) (l + 1) B i) ^ 2) P ∧
      ∫ ω, (cxIter p (W ω) (l + 1) B i - txIter h (W ω) (l + 1) B i) ^ 2 ∂P =
        t * ∑ r ∈ Finset.univ.filter (· ∉ insert i B), S n i r *
          ∫ ω, (p.eval (cxIter p (W ω) l (insert i B) r) -
            skTanh h (txIter h (W ω) l (insert i B) r)) ^ 2 ∂P := by
  have hVP := hK.isVarianceProfile hn
  let R : Finset (Fin n) := Finset.univ.filter (· ∉ insert i B)
  have hiR : i ∉ R := by simp [R]
  let c : Fin n → Matrix (Fin n) (Fin n) ℝ → ℝ := fun r M ↦
    p.eval (cxIter p M l (insert i B) r) - skTanh h (txIter h M l (insert i B) r)
  have hc_m : ∀ r ∈ R, Measurable (c r) := fun r _ ↦
    (p.continuous.measurable.comp (measurable_cxIter p l (insert i B) r)).sub
      ((measurable_skTanh h).comp (measurable_txIter_priv h l (insert i B) r))
  have hc_off : ∀ r ∈ R, ∀ W₁ W₂ : Matrix (Fin n) (Fin n) ℝ,
      (∀ a b, a ≠ i → b ≠ i → W₁ a b = W₂ a b) → c r W₁ = c r W₂ := fun r _ _ _ hM ↦ by
    dsimp [c]
    rw [cxIter_congr_ne_of_mem p hM (Finset.mem_insert_self i B) l r,
      txIter_congr_ne_of_mem_priv h hM (Finset.mem_insert_self i B) l r]
  have hc_sq : ∀ r ∈ R, Integrable (fun ω ↦ (c r (W ω)) ^ 2) P := fun r _ ↦
    integrable_poly_sub_skTanh_txIter_sq hK ht hn hW h p l (insert i B) r
  have heq : (fun ω ↦ (∑ r ∈ R, W ω i r * c r (W ω)) ^ 2) =
      fun ω ↦ (cxIter p (W ω) (l + 1) B i - txIter h (W ω) (l + 1) B i) ^ 2 := by
    ext ω
    rw [cxIter_succ_of_notMem p (W ω) l hi, txIter_succ_of_notMem h (W ω) l hi,
      ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun r _ ↦ by dsimp [c]; ring
  obtain ⟨hint, hint_eq⟩ := integral_skMatrix_row_sum_sq ht hVP hW hiR hc_m hc_off hc_sq
  rw [heq] at hint hint_eq
  exact ⟨hint, hint_eq⟩

/-- Square-integrability of $\check{x}^l_{(B), i} - \tilde{x}^l_{(B), i}$ for any polynomial $p$,
step $l$, cavity set $B \subseteq [n]$, and index $i \in [n]$. -/
theorem integrable_cxIter_sub_txIter_sq
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs t : ℝ}
    (hK : SatisfiesAssK S K Cs) (ht : 0 ≤ t) {n : ℕ} (hn : 0 < n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → Matrix (Fin n) (Fin n) ℝ} (hW : IsSKMatrix t (S n) P W)
    (h : ℝ) (p : Polynomial ℝ) (l : ℕ) (B : Finset (Fin n)) (i : Fin n) :
    Integrable (fun ω ↦ (cxIter p (W ω) l B i - txIter h (W ω) l B i) ^ 2) P := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  cases l with
  | zero =>
      by_cases hi : i ∈ B
      · simp only [cxIter_zero, txIter_of_mem h _ 0 hi]; exact integrable_const _
      · simp only [cxIter_zero, txIter_zero_of_notMem h _ hi]; exact integrable_const _
  | succ l =>
      by_cases hi : i ∈ B
      · simp only [cxIter_of_mem p _ (l + 1) hi, txIter_of_mem h _ (l + 1) hi]
        exact integrable_const _
      · exact (integral_cxIter_sub_txIter_sq_succ hK ht hn hW h p l hi).1

/-! ### Parameterized polynomial approximation comparison and Lemma 14 -/

private lemma cxCondVar_sub_cqIter_sq_integrable
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs t : ℝ}
    (hK : SatisfiesAssK S K Cs) (ht : 0 ≤ t) {n : ℕ} (hn : 0 < n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → Matrix (Fin n) (Fin n) ℝ} (hW : IsSKMatrix t (S n) P W)
    (p : Polynomial ℝ) (l : ℕ) (B : Finset (Fin n)) (i : Fin n) :
    Integrable (fun ω ↦ (cxCondVar t (S n) p (W ω) l B i -
      cqIter t (S n) p (l + 1) i) ^ 2) P := by
  obtain ⟨hV1, _⟩ := (exists_integral_cxCondVar_pow_le hK ht p l 1).choose_spec.2 n hn P W hW B i
  obtain ⟨hV2, _⟩ := (exists_integral_cxCondVar_pow_le hK ht p l 2).choose_spec.2 n hn P W hW B i
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let q : ℝ := cqIter t (S n) p (l + 1) i
  have heq : (fun ω ↦ (cxCondVar t (S n) p (W ω) l B i - q) ^ 2) =
      fun ω ↦ ((cxCondVar t (S n) p (W ω) l B i) ^ 2 -
        2 * q * cxCondVar t (S n) p (W ω) l B i) + q ^ 2 :=
    funext fun ω ↦ by ring
  rw [heq]
  have hV1' : Integrable (fun ω ↦ 2 * q * cxCondVar t (S n) p (W ω) l B i) P := by
    simpa only [pow_one, mul_assoc] using hV1.const_mul (2 * q)
  have hV2' : Integrable (fun ω ↦ (cxCondVar t (S n) p (W ω) l B i) ^ 2) P := hV2
  exact (hV2'.sub hV1').add (integrable_const _)

private lemma integral_gauss_poly_sub_skTanh_sq_le
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs t : ℝ}
    (hK : SatisfiesAssK S K Cs) (ht : SatisfiesAssHTNonneg t S)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSKMatrixSeq t S P W) (h : ℝ) (k l : ℕ)
    {e : ℝ} (he : 0 < e) (he_small : Real.sqrt e ≤ (1 - Real.log 2) / 10)
    {p : Polynomial ℝ}
    (hp : ∀ α ∈ Set.Icc (0 : ℝ) (Real.sqrt 2),
      ∫ ξ, (p.eval (α * ξ) - skTanh h (α * ξ)) ^ 2 ∂gaussianReal 0 1 ≤ e) :
    ∀ᶠ n in atTop, ∀ (B : Finset (Fin n)), B.card ≤ k → ∀ i : Fin n, i ∉ B →
      ∫ ω, (p.eval (cxIter p (W n ω) (l + 1) B i) -
        skTanh h (cxIter p (W n ω) (l + 1) B i)) ^ 2 ∂(P n) ≤ 2 * e := by
  have hW' := (isSKMatrixSeq_def t S P W).mp hW
  let φ : ℝ → ℝ := fun x ↦ (p.eval x - skTanh h x) ^ 2
  have hφ : IsPseudoLipschitz φ := isPseudoLipschitz_poly_sub_skTanh_sq p h
  let Φ : ℝ → ℝ := fun v ↦ ∫ ξ, φ (Real.sqrt v * ξ) ∂gaussianReal 0 1
  have hΦ_m : Measurable Φ :=
    (StronglyMeasurable.integral_prod_right'
      (hφ.measurable.comp ((Real.continuous_sqrt.measurable.comp measurable_fst).mul
        measurable_snd)).stronglyMeasurable).measurable
  obtain ⟨Cg, hCg, dg, _, hg_bd⟩ := exists_gauss_pl_bound hφ
  obtain ⟨MV, hMV0, hV_bd⟩ := exists_integral_cxCondVar_pow_le hK ht.nonneg p l (2 * dg)
  let MΦ : ℝ := 2 * Cg ^ 2 * (1 + MV) + 1
  have hMΦ : 0 < MΦ := by positivity
  have hcond := tendsto_sup_condVar_sub_cqIter_sq hK ht.nonneg hW p k l
  have hη : 0 < e ^ 2 / MΦ := by positivity
  have hhp1 : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      ∫ ξ, (p.eval (α * ξ) - skTanh h (α * ξ)) ^ 2 ∂gaussianReal 0 1 ≤ e := fun α hα ↦
    hp α ⟨hα.1, hα.2.trans (Real.one_le_sqrt.mpr one_le_two)⟩
  filter_upwards [eventually_gt_atTop 0, hcond.eventually (Iio_mem_nhds hη)] with n hn hcond_n
  have hPn : IsProbabilityMeasure (P n) := (hW' n hn).isProbabilityMeasure
  have hVP := hK.isVarianceProfile hn
  have hS_norm := (mul_rowSumNorm_lt_log_two hK ht hn).le
  have hq_norm := (norm_cqIter_le_one_and_sub_qIter_le ht.nonneg hVP.nonneg hS_norm
    he he_small hhp1 (l + 1)).2.1
  intro B hBk i hi
  let V : Ω n → ℝ := fun ω ↦ cxCondVar t (S n) p (W n ω) l B i
  let q : ℝ := cqIter t (S n) p (l + 1) i
  have hq_le_one : q ≤ 1 := by
    have hqi : |q| ≤ ‖cqIter t (S n) p (l + 1)‖ := by
      simpa [Real.norm_eq_abs, q] using norm_le_pi_norm (cqIter t (S n) p (l + 1)) i
    exact (le_abs_self q).trans (hqi.trans hq_norm)
  obtain ⟨_, _, h1d⟩ := integral_skMatrix_mul_pl_cxIter_succ hK ht.nonneg hn (hW' n hn) p hφ l hi
    (ψ := fun _ ↦ (1 : ℝ)) measurable_const (fun _ _ _ ↦ rfl) (integrable_const _)
  simp only [one_mul] at h1d
  change ∫ ω, φ (cxIter p (W n ω) (l + 1) B i) ∂(P n) = ∫ ω, Φ (V ω) ∂(P n) at h1d
  have hΦV_m : AEStronglyMeasurable (fun ω ↦ Φ (V ω)) (P n) :=
    ((hΦ_m.comp (measurable_cxCondVar t (S n) p l B i)).comp_aemeasurable
      (hW' n hn).aemeasurable).aestronglyMeasurable
  have hVq_m : AEStronglyMeasurable (fun ω ↦ |V ω - q|) (P n) :=
    (continuous_abs.measurable.comp ((measurable_cxCondVar t (S n) p l B i).sub
      measurable_const)).comp_aemeasurable (hW' n hn).aemeasurable |>.aestronglyMeasurable
  obtain ⟨hV2d_int, hV2d_le⟩ := hV_bd n hn (P n) (W n) (hW' n hn) B i
  have hΦ_dom : ∀ ω, Φ (V ω) ^ 2 ≤ 2 * Cg ^ 2 * (1 + V ω ^ (2 * dg)) := fun ω ↦ by
    have hV0 := cxCondVar_nonneg ht.nonneg hVP.nonneg p (W n ω) l B i
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hg_bd hV0).2.2 2
    rw [sq_abs, mul_pow] at h1
    have h2 : (1 + V ω ^ dg) ^ 2 ≤ 2 * (1 + V ω ^ (2 * dg)) := by
      have hp2 : V ω ^ (2 * dg) = (V ω ^ dg) ^ 2 := by rw [← pow_mul, mul_comm]
      rw [hp2]; nlinarith [sq_nonneg (1 - V ω ^ dg)]
    exact h1.trans (by nlinarith [sq_nonneg Cg])
  have hdom_int : Integrable (fun ω ↦ 2 * Cg ^ 2 * (1 + V ω ^ (2 * dg))) (P n) :=
    ((integrable_const 1).add hV2d_int).const_mul _
  have hΦ2_int : Integrable (fun ω ↦ Φ (V ω) ^ 2) (P n) :=
    hdom_int.mono' (hΦV_m.pow 2) (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hΦ_dom ω)
  have hVq_sq_int : Integrable (fun ω ↦ |V ω - q| ^ 2) (P n) := by
    simpa only [sq_abs] using
      cxCondVar_sub_cqIter_sq_integrable hK ht.nonneg hn (hW' n hn) p l B i
  obtain ⟨hprod_int, hcs⟩ := integrable_and_abs_integral_mul_le hΦV_m hVq_m hΦ2_int hVq_sq_int
  have hΦ_pt : ∀ ω, Φ (V ω) ≤ e + Φ (V ω) * |V ω - q| := fun ω ↦ by
    have hΦ0 : 0 ≤ Φ (V ω) := integral_nonneg fun _ ↦ sq_nonneg _
    have hV0 := cxCondVar_nonneg ht.nonneg hVP.nonneg p (W n ω) l B i
    by_cases hle2 : V ω ≤ 2
    · have hα : Real.sqrt (V ω) ∈ Set.Icc (0 : ℝ) (Real.sqrt 2) :=
        ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt hle2⟩
      have hΦ_le : Φ (V ω) ≤ e := hp (Real.sqrt (V ω)) hα
      linarith [mul_nonneg hΦ0 (abs_nonneg (V ω - q))]
    · push Not at hle2
      have hge1 : 1 ≤ |V ω - q| := (by linarith : (1 : ℝ) ≤ V ω - q).trans (le_abs_self _)
      have hmul : Φ (V ω) ≤ Φ (V ω) * |V ω - q| := le_mul_of_one_le_right hΦ0 hge1
      linarith
  have hΦ_int : Integrable (fun ω ↦ Φ (V ω)) (P n) :=
    ((integrable_const e).fun_add hprod_int).mono' hΦV_m (Filter.Eventually.of_forall fun ω ↦ by
      have hΦ0 : 0 ≤ Φ (V ω) := integral_nonneg fun _ ↦ sq_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg hΦ0]; exact hΦ_pt ω)
  have hΦ2_le : ∫ ω, Φ (V ω) ^ 2 ∂(P n) ≤ MΦ := by
    refine (integral_mono hΦ2_int hdom_int hΦ_dom).trans ?_
    rw [integral_const_mul, integral_add (integrable_const 1) hV2d_int, integral_const,
      probReal_univ, one_smul]
    dsimp [MΦ]; nlinarith [sq_nonneg Cg]
  have hVq2_le : ∫ ω, |V ω - q| ^ 2 ∂(P n) ≤ e ^ 2 / MΦ := by
    have heq_sq : ∫ ω, |V ω - q| ^ 2 ∂(P n) = ∫ ω, (V ω - q) ^ 2 ∂(P n) :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ sq_abs _)
    rw [heq_sq]
    exact ((le_ciSup (f := fun i' : Fin n ↦
        ∫ ω, (cxCondVar t (S n) p (W n ω) l B i' - cqIter t (S n) p (l + 1) i') ^ 2 ∂(P n))
      (Set.toFinite _).bddAbove i).trans
      (le_ciSup (f := fun B' : {B' : Finset (Fin n) // B'.card ≤ k} ↦ ⨆ i' : Fin n,
        ∫ ω, (cxCondVar t (S n) p (W n ω) l B'.1 i' - cqIter t (S n) p (l + 1) i') ^ 2 ∂(P n))
        (Set.toFinite _).bddAbove (⟨B, hBk⟩ : {B' : Finset (Fin n) // B'.card ≤ k}))).trans
      hcond_n.le
  have hcs_le : ∫ ω, Φ (V ω) * |V ω - q| ∂(P n) ≤ e := by
    refine (le_abs_self _).trans (hcs.trans ?_)
    calc Real.sqrt (∫ ω, Φ (V ω) ^ 2 ∂(P n)) * Real.sqrt (∫ ω, |V ω - q| ^ 2 ∂(P n))
        ≤ Real.sqrt MΦ * Real.sqrt (e ^ 2 / MΦ) :=
          mul_le_mul (Real.sqrt_le_sqrt hΦ2_le) (Real.sqrt_le_sqrt hVq2_le)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt MΦ * (e / Real.sqrt MΦ) := by
          rw [Real.sqrt_div (sq_nonneg e), Real.sqrt_sq he.le]
      _ = e := mul_div_cancel₀ e (Real.sqrt_pos.mpr hMΦ).ne'
  rw [h1d]
  refine (integral_mono hΦ_int ((integrable_const e).fun_add hprod_int) hΦ_pt).trans ?_
  rw [integral_add (f := fun _ ↦ e) (g := fun ω ↦ Φ (V ω) * |V ω - q|)
      (integrable_const e) hprod_int,
    integral_const, probReal_univ, one_smul]
  linarith

/-- Cavity-inductive parameterized version of Lemma 14: for every $l \le k$, there exist
constants $C, D > 0$ independent of $e$, $p$, and $n$ such that any polynomial $p$ satisfying
$p(0) = \mathrm{Tanh}(0)$ and $\sup_{\alpha \in [0, \sqrt{2}]} \mathbb{E}[(p(\alpha\xi) -
\mathrm{Tanh}(\alpha\xi))^2] \le e$ with $\sqrt{e} \le (1 - \log 2)/10$ yields uniform
$L^2$ closeness $\le C e$ between $\check{x}^l_{(B), i}$ and $\tilde{x}^l_{(B), i}$ and
$\le D e$ between $p(\check{x}^l_{(B), i})$ and $\mathrm{Tanh}(\tilde{x}^l_{(B), i})$ for all
sufficiently large $n$, all $|B| \le k - l$, and all $i \notin B$. -/
theorem lemma_tx_cx_of_approx_cavity
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs t : ℝ}
    (hK : SatisfiesAssK S K Cs) (ht : SatisfiesAssHTNonneg t S)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSKMatrixSeq t S P W) (h : ℝ) (k l : ℕ) :
    l ≤ k → ∃ C > 0, ∃ D > 0,
      ∀ {e : ℝ}, 0 < e → Real.sqrt e ≤ (1 - Real.log 2) / 10 →
        ∀ {p : Polynomial ℝ}, p.eval 0 = skTanh h 0 →
          (∀ α ∈ Set.Icc (0 : ℝ) (Real.sqrt 2),
            ∫ ξ, (p.eval (α * ξ) - skTanh h (α * ξ)) ^ 2 ∂gaussianReal 0 1 ≤ e) →
          ∀ᶠ n in atTop, ∀ (B : Finset (Fin n)), B.card ≤ k - l → ∀ i : Fin n, i ∉ B →
            ∫ ω, (cxIter p (W n ω) l B i - txIter h (W n ω) l B i) ^ 2 ∂(P n) ≤ C * e ∧
            ∫ ω, (p.eval (cxIter p (W n ω) l B i) -
              skTanh h (txIter h (W n ω) l B i)) ^ 2 ∂(P n) ≤ D * e := by
  have hW' := (isSKMatrixSeq_def t S P W).mp hW
  induction l with
  | zero =>
      intro _
      refine ⟨1, zero_lt_one, 1, zero_lt_one, fun {e} he _ {p} hp0 _ ↦ ?_⟩
      filter_upwards [eventually_gt_atTop 0] with n hn B _ i hi
      have hPn : IsProbabilityMeasure (P n) := (hW' n hn).isProbabilityMeasure
      simp only [cxIter_zero, txIter_zero_of_notMem h _ hi, sub_self, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, integral_zero, hp0, one_mul]
      exact ⟨he.le, he.le⟩
  | succ l ih =>
      intro hlk
      obtain ⟨_, _, D, hD, hih⟩ := ih (Nat.le_of_succ_le hlk)
      refine ⟨D, hD, 4 + 2 * D, by positivity, fun {e} he he_small {p} hp0 hp ↦ ?_⟩
      have hev₁ := hih he he_small hp0 hp
      have hev₂ := integral_gauss_poly_sub_skTanh_sq_le hK ht hW h k l he he_small hp
      filter_upwards [eventually_gt_atTop 0, hev₁, hev₂] with n hn hih_n hgauss_n
      have hPn : IsProbabilityMeasure (P n) := (hW' n hn).isProbabilityMeasure
      have hVP := hK.isVarianceProfile hn
      have hcRow : 0 ≤ cRow S := hK.cRow_nonneg
      have ht_cRow_le : t * cRow S ≤ 1 := (ht.mul_cRow_lt.trans log_two_lt_one).le
      intro B hB i hi
      let A : Finset (Fin n) := insert i B
      have hA_card : A.card ≤ k - l := (Finset.card_insert_le i B).trans (by omega)
      have hBk : B.card ≤ k := hB.trans (Nat.sub_le k (l + 1))
      obtain ⟨hint_cx, hvar_eq⟩ :=
        integral_cxIter_sub_txIter_sq_succ hK ht.nonneg hn (hW' n hn) h p l hi
      have hbound₁ : ∫ ω, (cxIter p (W n ω) (l + 1) B i -
          txIter h (W n ω) (l + 1) B i) ^ 2 ∂(P n) ≤ D * e := by
        rw [hvar_eq]
        have hrow : ∑ r ∈ Finset.univ.filter (· ∉ A), S n i r ≤ cRow S :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ ↦ hVP.nonneg i _)).trans
            ((sum_row_le_rowSumNorm_of_nonneg hVP.nonneg i).trans (hK.rowSumNorm_le_cRow hn))
        calc t * ∑ r ∈ Finset.univ.filter (· ∉ A), S n i r *
                ∫ ω, (p.eval (cxIter p (W n ω) l A r) -
                  skTanh h (txIter h (W n ω) l A r)) ^ 2 ∂(P n)
            ≤ t * ∑ r ∈ Finset.univ.filter (· ∉ A), S n i r * (D * e) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr ↦ by
                have hrA : r ∉ A := (Finset.mem_filter.mp hr).2
                exact mul_le_mul_of_nonneg_left (hih_n A hA_card r hrA).2 (hVP.nonneg i r))
                ht.nonneg
          _ = t * (∑ r ∈ Finset.univ.filter (· ∉ A), S n i r) * (D * e) := by
              rw [← Finset.sum_mul]; ring
          _ ≤ t * cRow S * (D * e) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hrow ht.nonneg) (by positivity)
          _ ≤ 1 * (D * e) := mul_le_mul_of_nonneg_right ht_cRow_le (by positivity)
          _ = D * e := one_mul _
      have hint_g : Integrable (fun ω ↦ (p.eval (cxIter p (W n ω) (l + 1) B i) -
          skTanh h (cxIter p (W n ω) (l + 1) B i)) ^ 2) (P n) :=
        ((exists_integral_pl_cxIter_le hK ht.nonneg p (isPseudoLipschitz_poly_sub_skTanh_sq p h)
          (l + 1)).choose_spec.2 n hn (P n) (W n) (hW' n hn) B i).1
      have hint_main : Integrable (fun ω ↦ (p.eval (cxIter p (W n ω) (l + 1) B i) -
          skTanh h (txIter h (W n ω) (l + 1) B i)) ^ 2) (P n) :=
        integrable_poly_sub_skTanh_txIter_sq hK ht.nonneg hn (hW' n hn) h p (l + 1) B i
      have hpt : ∀ ω, (p.eval (cxIter p (W n ω) (l + 1) B i) -
            skTanh h (txIter h (W n ω) (l + 1) B i)) ^ 2 ≤
          2 * (p.eval (cxIter p (W n ω) (l + 1) B i) -
            skTanh h (cxIter p (W n ω) (l + 1) B i)) ^ 2 +
          2 * (cxIter p (W n ω) (l + 1) B i - txIter h (W n ω) (l + 1) B i) ^ 2 := fun ω ↦ by
        have htri : (p.eval (cxIter p (W n ω) (l + 1) B i) -
              skTanh h (txIter h (W n ω) (l + 1) B i)) ^ 2 ≤
            2 * (p.eval (cxIter p (W n ω) (l + 1) B i) -
              skTanh h (cxIter p (W n ω) (l + 1) B i)) ^ 2 +
            2 * (skTanh h (cxIter p (W n ω) (l + 1) B i) -
              skTanh h (txIter h (W n ω) (l + 1) B i)) ^ 2 := by
          nlinarith [sq_nonneg ((p.eval (cxIter p (W n ω) (l + 1) B i) -
            skTanh h (cxIter p (W n ω) (l + 1) B i)) -
            (skTanh h (cxIter p (W n ω) (l + 1) B i) -
              skTanh h (txIter h (W n ω) (l + 1) B i)))]
        have hlip : (skTanh h (cxIter p (W n ω) (l + 1) B i) -
              skTanh h (txIter h (W n ω) (l + 1) B i)) ^ 2 ≤
            (cxIter p (W n ω) (l + 1) B i - txIter h (W n ω) (l + 1) B i) ^ 2 := by
          rw [← sq_abs (skTanh h _ - skTanh h _), ← sq_abs (cxIter _ _ _ _ _ - txIter _ _ _ _ _)]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_skTanh_sub_le h _ _) 2
        linarith
      have hbound₂ : ∫ ω, (p.eval (cxIter p (W n ω) (l + 1) B i) -
          skTanh h (txIter h (W n ω) (l + 1) B i)) ^ 2 ∂(P n) ≤ (4 + 2 * D) * e := by
        calc ∫ ω, (p.eval (cxIter p (W n ω) (l + 1) B i) -
                skTanh h (txIter h (W n ω) (l + 1) B i)) ^ 2 ∂(P n)
            ≤ ∫ ω, (2 * (p.eval (cxIter p (W n ω) (l + 1) B i) -
                  skTanh h (cxIter p (W n ω) (l + 1) B i)) ^ 2 +
                2 * (cxIter p (W n ω) (l + 1) B i -
                  txIter h (W n ω) (l + 1) B i) ^ 2) ∂(P n) :=
              integral_mono hint_main ((hint_g.const_mul 2).add (hint_cx.const_mul 2)) hpt
          _ = 2 * (∫ ω, (p.eval (cxIter p (W n ω) (l + 1) B i) -
                  skTanh h (cxIter p (W n ω) (l + 1) B i)) ^ 2 ∂(P n)) +
                2 * (∫ ω, (cxIter p (W n ω) (l + 1) B i -
                  txIter h (W n ω) (l + 1) B i) ^ 2 ∂(P n)) := by
              rw [integral_add (hint_g.const_mul 2) (hint_cx.const_mul 2),
                integral_const_mul, integral_const_mul]
          _ ≤ 2 * (2 * e) + 2 * (D * e) :=
              add_le_add (mul_le_mul_of_nonneg_left (hgauss_n B hBk i hi) zero_le_two)
                (mul_le_mul_of_nonneg_left hbound₁ zero_le_two)
          _ = (4 + 2 * D) * e := by ring
      exact ⟨hbound₁, hbound₂⟩

/-- Parameterized **Lemma 14**: there exists $C > 0$ depending only on $k$
(independent of $e$, $p$, and $n$) such that for every $e > 0$ with
$\sqrt{e} \le (1 - \log 2) / 10$ and every polynomial $p$ with $p(0) = \mathrm{Tanh}(0)$ and
$\sup_{\alpha \in [0, \sqrt{2}]} \mathbb{E}[(p(\alpha\xi) - \mathrm{Tanh}(\alpha\xi))^2] \le e$,
eventually in $n$ every coordinate satisfies
$\mathbb{E}[(\check{x}^{(n), k}_i - \tilde{x}^{(n), k}_i)^2] \le C e$. -/
theorem lemma_tx_cx_of_approx
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs t : ℝ}
    (hK : SatisfiesAssK S K Cs) (ht : SatisfiesAssHTNonneg t S)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSKMatrixSeq t S P W) (h : ℝ) (k : ℕ) :
    ∃ C > 0, ∀ {e : ℝ}, 0 < e → Real.sqrt e ≤ (1 - Real.log 2) / 10 →
      ∀ {p : Polynomial ℝ}, p.eval 0 = skTanh h 0 →
        (∀ α ∈ Set.Icc (0 : ℝ) (Real.sqrt 2),
          ∫ ξ, (p.eval (α * ξ) - skTanh h (α * ξ)) ^ 2 ∂gaussianReal 0 1 ≤ e) →
        ∀ᶠ n in atTop, ∀ i : Fin n,
          ∫ ω, (cxIter p (W n ω) k ∅ i - txIter h (W n ω) k ∅ i) ^ 2 ∂(P n) ≤ C * e := by
  obtain ⟨C, hC, _, _, hbd⟩ := lemma_tx_cx_of_approx_cavity hK ht hW h k k le_rfl
  refine ⟨C, hC, fun {e} he he_small {p} hp0 hp ↦ ?_⟩
  filter_upwards [hbd he he_small hp0 hp] with n hn i
  exact (hn ∅ (by simp) i (Finset.notMem_empty i)).1

/-- $\limsup_n \max_{i \in [n]}$ formulation of `lemma_tx_cx_of_approx`. -/
theorem lemma_tx_cx_of_approx_limsup
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs t : ℝ}
    (hK : SatisfiesAssK S K Cs) (ht : SatisfiesAssHTNonneg t S)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSKMatrixSeq t S P W) (h : ℝ) (k : ℕ) :
    ∃ C > 0, ∀ {e : ℝ}, 0 < e → Real.sqrt e ≤ (1 - Real.log 2) / 10 →
      ∀ {p : Polynomial ℝ}, p.eval 0 = skTanh h 0 →
        (∀ α ∈ Set.Icc (0 : ℝ) (Real.sqrt 2),
          ∫ ξ, (p.eval (α * ξ) - skTanh h (α * ξ)) ^ 2 ∂gaussianReal 0 1 ≤ e) →
        atTop.limsup (fun n : ℕ ↦ ⨆ i : Fin n,
          ∫ ω, (cxIter p (W n ω) k ∅ i - txIter h (W n ω) k ∅ i) ^ 2 ∂(P n)) ≤ C * e := by
  obtain ⟨C, hC, hbd⟩ := lemma_tx_cx_of_approx hK ht hW h k
  refine ⟨C, hC, fun {e} he he_small {p} hp0 hp ↦ ?_⟩
  have hcob : Filter.IsCoboundedUnder (fun x1 x2 : ℝ ↦ x1 ≤ x2) atTop
      (fun n : ℕ ↦ ⨆ i : Fin n,
        ∫ ω, (cxIter p (W n ω) k ∅ i - txIter h (W n ω) k ∅ i) ^ 2 ∂(P n)) :=
    Filter.isCoboundedUnder_le_of_eventually_le atTop (x := (0 : ℝ))
      (Eventually.of_forall fun _ ↦ iSup_nonneg_of_finite fun _ ↦
        integral_nonneg fun _ ↦ sq_nonneg _)
  refine Filter.limsup_le_of_le hcob ?_
  filter_upwards [hbd he he_small hp0 hp] with n hn
  exact Real.iSup_le hn (by positivity)

/-- Normalized Euclidean $L^2$ norm bound
$\mathbb{E}\|\check{x}^{(n), k} - \tilde{x}^{(n), k}\|_n^2 \le C e$ deduced from
`lemma_tx_cx_of_approx`. -/
theorem lemma_tx_cx_of_approx_normN
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs t : ℝ}
    (hK : SatisfiesAssK S K Cs) (ht : SatisfiesAssHTNonneg t S)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSKMatrixSeq t S P W) (h : ℝ) (k : ℕ) :
    ∃ C > 0, ∀ {e : ℝ}, 0 < e → Real.sqrt e ≤ (1 - Real.log 2) / 10 →
      ∀ {p : Polynomial ℝ}, p.eval 0 = skTanh h 0 →
        (∀ α ∈ Set.Icc (0 : ℝ) (Real.sqrt 2),
          ∫ ξ, (p.eval (α * ξ) - skTanh h (α * ξ)) ^ 2 ∂gaussianReal 0 1 ≤ e) →
        ∀ᶠ n in atTop,
          Integrable (fun ω ↦ normN (cxIter p (W n ω) k ∅ - txIter h (W n ω) k ∅) ^ 2) (P n) ∧
          ∫ ω, normN (cxIter p (W n ω) k ∅ - txIter h (W n ω) k ∅) ^ 2 ∂(P n) ≤ C * e := by
  have hW' := (isSKMatrixSeq_def t S P W).mp hW
  obtain ⟨C, hC, hbd⟩ := lemma_tx_cx_of_approx hK ht hW h k
  refine ⟨C, hC, fun {e} he he_small {p} hp0 hp ↦ ?_⟩
  filter_upwards [eventually_gt_atTop 0, hbd he he_small hp0 hp] with n hn hbd_n
  have hPn : IsProbabilityMeasure (P n) := (hW' n hn).isProbabilityMeasure
  have hint_i : ∀ i : Fin n, Integrable (fun ω ↦
      (cxIter p (W n ω) k ∅ i - txIter h (W n ω) k ∅ i) ^ 2) (P n) := fun i ↦
    integrable_cxIter_sub_txIter_sq hK ht.nonneg hn (hW' n hn) h p k ∅ i
  obtain ⟨hsum_int, hsum_eq⟩ := integrable_sum_and_integral (Finset.univ : Finset (Fin n))
    (f := fun i ω ↦ (cxIter p (W n ω) k ∅ i - txIter h (W n ω) k ∅ i) ^ 2) fun i _ ↦ hint_i i
  have heq : (fun ω ↦ normN (cxIter p (W n ω) k ∅ - txIter h (W n ω) k ∅) ^ 2) =
      fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        (cxIter p (W n ω) k ∅ i - txIter h (W n ω) k ∅ i) ^ 2 := by
    ext ω; rw [normN_sq hn, div_eq_inv_mul]; rfl
  rw [heq]
  refine ⟨hsum_int.const_mul _, ?_⟩
  rw [integral_const_mul, hsum_eq]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc (n : ℝ)⁻¹ * ∑ i : Fin n,
          ∫ ω, (cxIter p (W n ω) k ∅ i - txIter h (W n ω) k ∅ i) ^ 2 ∂(P n)
      ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, C * e :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hbd_n i) (inv_nonneg.mpr hn_pos.le)
    _ = (n : ℝ)⁻¹ * ((n : ℝ) * (C * e)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = C * e := by field_simp [hn_pos.ne']

/-- **Lemma 14** (`arxiv.tex`, lines 1549--1669): for every $\varepsilon > 0$
and $k \in \mathbb{N}$, there exist $e > 0$ and a polynomial $f_\varepsilon$ with
$f_\varepsilon(0) = \mathrm{Tanh}(0)$ and
$\sup_{\alpha \in [0, \sqrt{2}]} \mathbb{E}[(f_\varepsilon(\alpha\xi) -
\mathrm{Tanh}(\alpha\xi))^2] \le e$ such that
$\limsup_n \max_{i \in [n]} \mathbb{E}[(\check{x}^{(n), k}_i - \tilde{x}^{(n), k}_i)^2]
\le \varepsilon$. -/
theorem lemma_tx_cx
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs t : ℝ}
    (hK : SatisfiesAssK S K Cs) (ht : SatisfiesAssHT t S)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSKMatrixSeq t S P W) (h : ℝ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ e > 0, ∃ f : Polynomial ℝ,
      f.eval 0 = skTanh h 0 ∧
      (∀ α ∈ Set.Icc (0 : ℝ) (Real.sqrt 2),
        ∫ ξ, (f.eval (α * ξ) - skTanh h (α * ξ)) ^ 2 ∂gaussianReal 0 1 ≤ e) ∧
      (∀ᶠ n in atTop, ∀ i : Fin n,
        ∫ ω, (cxIter f (W n ω) k ∅ i - txIter h (W n ω) k ∅ i) ^ 2 ∂(P n) ≤ ε) ∧
      atTop.limsup (fun n : ℕ ↦ ⨆ i : Fin n,
        ∫ ω, (cxIter f (W n ω) k ∅ i - txIter h (W n ω) k ∅ i) ^ 2 ∂(P n)) ≤ ε := by
  obtain ⟨C, hC, hbd⟩ := lemma_tx_cx_of_approx hK ht.toNonneg hW h k
  have h1m : 0 < (1 - Real.log 2) / 10 := by linarith [log_two_lt_one]
  let e : ℝ := min (((1 - Real.log 2) / 10) ^ 2) (ε / C)
  have he : 0 < e := lt_min (sq_pos_of_pos h1m) (div_pos hε hC)
  have he_small : Real.sqrt e ≤ (1 - Real.log 2) / 10 :=
    (Real.sqrt_le_sqrt (min_le_left _ _)).trans_eq (Real.sqrt_sq h1m.le)
  have hCe_le : C * e ≤ ε :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans_eq (mul_div_cancel₀ ε hC.ne')
  obtain ⟨f, hf0, hf_approx, _⟩ := lemma_approx h (C := Real.sqrt 2) (by positivity) he
  have hev : ∀ᶠ n in atTop, ∀ i : Fin n,
      ∫ ω, (cxIter f (W n ω) k ∅ i - txIter h (W n ω) k ∅ i) ^ 2 ∂(P n) ≤ ε := by
    filter_upwards [hbd he he_small hf0 hf_approx] with n hn i
    exact (hn i).trans hCe_le
  have hcob : Filter.IsCoboundedUnder (fun x1 x2 : ℝ ↦ x1 ≤ x2) atTop
      (fun n : ℕ ↦ ⨆ i : Fin n,
        ∫ ω, (cxIter f (W n ω) k ∅ i - txIter h (W n ω) k ∅ i) ^ 2 ∂(P n)) :=
    Filter.isCoboundedUnder_le_of_eventually_le atTop (x := (0 : ℝ))
      (Eventually.of_forall fun _ ↦ iSup_nonneg_of_finite fun _ ↦
        integral_nonneg fun _ ↦ sq_nonneg _)
  have hlim : atTop.limsup (fun n : ℕ ↦ ⨆ i : Fin n,
      ∫ ω, (cxIter f (W n ω) k ∅ i - txIter h (W n ω) k ∅ i) ^ 2 ∂(P n)) ≤ ε := by
    refine Filter.limsup_le_of_le hcob ?_
    filter_upwards [hev] with n hn
    exact Real.iSup_le hn hε.le
  exact ⟨e, he, f, hf0, hf_approx, hev, hlim⟩

end Papers.arxiv_2604_25535
