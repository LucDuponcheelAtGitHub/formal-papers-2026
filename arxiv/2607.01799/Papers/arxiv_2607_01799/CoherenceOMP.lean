module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Mendoza-Smith, "Expander Sparse
   Autoencoders: Parameter-Efficient Dictionaries for Mechanistic Interpretability",
   arXiv:2607.01799 (v1), https://arxiv.org/abs/2607.01799. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2607_01799.CollisionBounds
public import Papers.arxiv_2607_01799.DecoderGeometry
public import Papers.arxiv_2607_01799.OMPTheory

/-!
# Cumulative Coherence and OMP Support Recovery for Expander Sparse Autoencoders

This module formalizes the cumulative-coherence bounds and Orthogonal Matching Pursuit (OMP) exact
support recovery guarantees for Expander Sparse Autoencoders from `arXiv:2607.01799v1`:

1. **Pairwise column coherence and prefix-collision inner-product bounds**:
   the pairwise column inner-product bound
   $|\langle w_j, w_\ell \rangle| \le (\beta(W)^2 / d)\,|\Gamma(\{j\}) \cap \Gamma(\{\ell\})|$
   (`abs_dotProduct_col_le_sq_decoderFlatness_div_degree_mul_card_inter`), nonnegativity of the
   expander deficit $\varepsilon \ge 0$ (`IsExpanderMask.eps_nonneg`), the prefix-collision bound on
   support-overlap sums
   $\sum_{\ell \in T} |\Gamma(\{j\}) \cap \Gamma(\{\ell\})| \le \varepsilon d (|T| + 1)$
   (`sum_card_inter_colNeighbors_le_of_isExpanderMask`), and the inner-product sum bound
   $\sum_{\ell \in T} |\langle w_j, w_\ell \rangle| \le \beta(W)^2 \varepsilon (s + 1)$
   (`sum_abs_dotProduct_col_le_of_isExpanderMask`).
2. **Cumulative coherence bounds for Expander SAEs**:
   $\mu_1(s; W) \le \beta(W)^2 \varepsilon (s + 1)$ for $s \le k$ when $M$ is a
   $(k + 1, \varepsilon, d)$-expander (`cumulativeCoherence_le_of_isExpanderMask`), the combined
   consecutive bound $\mu_1(k; W) + \mu_1(k - 1; W) \le \beta(W)^2 \varepsilon (2k + 1)$
   (`cumulativeCoherence_add_le_of_isExpanderMask`), and Tropp's exact-recovery criterion
   $\mu_1(k; W) + \mu_1(k - 1; W) < 1$ under $\beta(W)^2 \varepsilon (2k + 1) < 1$
   (`cumulativeCoherence_add_lt_one_of_isExpanderMask`).
3. **Exact OMP support recovery on Expander SAEs**:
   stepwise greedy support selection (`expander_sae_isOMPSelection_mem_sparseSupport`), exact
   support recovery in $|\mathrm{supp}(x_\star)|$ steps for every $k$-sparse code $x_\star$
   (`expander_sae_omp_recovery`, `expanderSAE_omp_recovery`), and exact $k$-step support recovery
   when $|\mathrm{supp}(x_\star)| = k$
   (`expander_sae_omp_recovery_in_k_steps`, `expanderSAE_omp_recovery_in_k_steps`).

## Main declarations

- `Papers.arxiv_2607_01799.abs_dotProduct_col_le_sq_decoderFlatness_div_degree_mul_card_inter`
- `Papers.arxiv_2607_01799.IsExpanderMask.eps_nonneg`
- `Papers.arxiv_2607_01799.sum_card_inter_colNeighbors_le_of_isExpanderMask`
- `Papers.arxiv_2607_01799.sum_abs_dotProduct_col_le_of_isExpanderMask`
- `Papers.arxiv_2607_01799.cumulativeCoherence_le_of_isExpanderMask`
- `Papers.arxiv_2607_01799.cumulativeCoherence_add_le_of_isExpanderMask`
- `Papers.arxiv_2607_01799.cumulativeCoherence_add_lt_one_of_isExpanderMask`
- `Papers.arxiv_2607_01799.expander_sae_isOMPSelection_mem_sparseSupport`
- `Papers.arxiv_2607_01799.expander_sae_omp_recovery`
- `Papers.arxiv_2607_01799.expander_sae_omp_recovery_in_k_steps`
- `Papers.arxiv_2607_01799.expanderSAE_omp_recovery`
- `Papers.arxiv_2607_01799.expanderSAE_omp_recovery_in_k_steps`

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2607.01799v1`):
- Section 3 (Corollary 3.2):
  `expander_sae_isOMPSelection_mem_sparseSupport`, `expander_sae_omp_recovery`,
  `expander_sae_omp_recovery_in_k_steps`, `expanderSAE_omp_recovery`,
  `expanderSAE_omp_recovery_in_k_steps`.
- Appendix M.4 (Corollary M.4):
  `abs_dotProduct_col_le_sq_decoderFlatness_div_degree_mul_card_inter`,
  `IsExpanderMask.eps_nonneg`, `sum_card_inter_colNeighbors_le_of_isExpanderMask`,
  `sum_abs_dotProduct_col_le_of_isExpanderMask`, `cumulativeCoherence_le_of_isExpanderMask`,
  `cumulativeCoherence_add_le_of_isExpanderMask`,
  `cumulativeCoherence_add_lt_one_of_isExpanderMask`.
-/

public section

namespace Papers.arxiv_2607_01799

open scoped Matrix NNReal

/-! ### 1. Pairwise column coherence and prefix-collision bound on inner-product sums -/

/-- For any two columns $j, \ell$ of an Expander SAE decoder $W$ supported on a left $d$-regular
mask $M$, the absolute inner product $|\langle w_j, w_\ell \rangle|$ is bounded above by
$(\beta(W)^2 / d)\,|\Gamma(\{j\}) \cap \Gamma(\{\ell\})|$. -/
theorem abs_dotProduct_col_le_sq_decoderFlatness_div_degree_mul_card_inter {m n : Type*}
    [Fintype m] [Fintype n] {d : ℕ} {M W : Matrix m n ℝ} (hW : IsExpanderDecoder d M W)
    (j ℓ : n) :
    |dotProduct (W.col j) (W.col ℓ)| ≤
      (decoderFlatness d M W) ^ 2 / (d : ℝ) *
        ((by classical exact (colNeighbors M j ∩ colNeighbors M ℓ).card : ℕ) : ℝ) := by
  classical
  have : Nonempty n := ⟨j⟩
  have hd : 0 < d := hW.degree_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  set I : Finset m := colNeighbors M j ∩ colNeighbors M ℓ
  have hdot : dotProduct (W.col j) (W.col ℓ) = ∑ i ∈ I, W i j * W i ℓ := by
    rw [dotProduct]
    refine (Finset.sum_subset (Finset.subset_univ I) ?_).symm
    intro i _ hi
    rw [Finset.mem_inter, not_and_or] at hi
    rcases hi with hj0 | hℓ0
    · simp [hW.zero_of_notMem_colNeighbors hj0]
    · simp [hW.zero_of_notMem_colNeighbors hℓ0]
  have hterm : ∀ i ∈ I, |W i j * W i ℓ| ≤ (decoderFlatness d M W) ^ 2 / (d : ℝ) := by
    intro i _
    rw [abs_mul]
    have h1 := hW.abs_entry_le i j
    have h2 := hW.abs_entry_le i ℓ
    calc |W i j| * |W i ℓ|
      _ ≤ (decoderFlatness d M W / Real.sqrt (d : ℝ)) *
            (decoderFlatness d M W / Real.sqrt (d : ℝ)) :=
          mul_le_mul h1 h2 (abs_nonneg _)
            (div_nonneg (decoderFlatness_nonneg d M W) (Real.sqrt_nonneg _))
      _ = (decoderFlatness d M W) ^ 2 / (d : ℝ) := by
          rw [← sq, div_pow, Real.sq_sqrt hd_pos.le]
  calc |dotProduct (W.col j) (W.col ℓ)|
    _ = |∑ i ∈ I, W i j * W i ℓ| := by rw [hdot]
    _ ≤ ∑ i ∈ I, |W i j * W i ℓ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ I, (decoderFlatness d M W) ^ 2 / (d : ℝ) := Finset.sum_le_sum hterm
    _ = (decoderFlatness d M W) ^ 2 / (d : ℝ) * (I.card : ℝ) := by
        simp [mul_comm]

/-- In any $(s, \varepsilon, d)$-expander mask over a nonempty column index set $n$ with $s \ge 1$
and $d > 0$, the expansion deficit $\varepsilon$ is nonnegative. -/
theorem IsExpanderMask.eps_nonneg {m n : Type*} [Fintype m] [Nonempty n] {s d : ℕ} {ε : ℝ}
    {M : Matrix m n ℝ} (hM : IsExpanderMask s ε d M) (hs : 1 ≤ s) (hd : 0 < d) : 0 ≤ ε := by
  obtain ⟨j₀⟩ := ‹Nonempty n›
  have hexp := hM.expansion_bound (S := {j₀}) (by simpa using hs)
  rw [neighborhood_singleton, hM.isLeftRegularMask.card_colNeighbors j₀, Finset.card_singleton,
    Nat.cast_one, mul_one] at hexp
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1 : 1 - ε ≤ 1 := by nlinarith
  linarith

/-- For any column $j$ and subset $T \subseteq n \setminus \{j\}$ with $|T| + 1 \le s_0$ in an
$(s_0, \varepsilon, d)$-expander mask $M$, the total neighborhood overlap satisfies
$\sum_{\ell \in T} |\Gamma(\{j\}) \cap \Gamma(\{\ell\})| \le \varepsilon d (|T| + 1)$. -/
theorem sum_card_inter_colNeighbors_le_of_isExpanderMask {m n : Type*} [Fintype m] {s₀ d : ℕ}
    {ε : ℝ} {M : Matrix m n ℝ} (hM : IsExpanderMask s₀ ε d M) (j : n) {T : Finset n}
    (hj : j ∉ T) (hT : T.card + 1 ≤ s₀) :
    (∑ ℓ ∈ T, ((by classical exact (colNeighbors M j ∩ colNeighbors M ℓ).card : ℕ) : ℝ)) ≤
      ε * (d : ℝ) * ((T.card : ℝ) + 1) := by
  classical
  let e : Fin T.card ≃ T := T.equivFin.symm
  let seq : Fin (T.card + 1) → n := Fin.cons j fun p ↦ (e p : n)
  have hinj : Function.Injective seq := by
    intro q₁ q₂ hq
    induction q₁ using Fin.cases with
    | zero =>
        induction q₂ using Fin.cases with
        | zero => rfl
        | succ p₂ =>
            simp only [seq, Fin.cons_zero, Fin.cons_succ] at hq
            exact (hj (hq ▸ (e p₂).2)).elim
    | succ p₁ =>
        induction q₂ using Fin.cases with
        | zero =>
            simp only [seq, Fin.cons_zero, Fin.cons_succ] at hq
            exact (hj (hq.symm ▸ (e p₁).2)).elim
        | succ p₂ =>
            simp only [seq, Fin.cons_succ] at hq
            exact congrArg Fin.succ (e.injective (Subtype.ext hq))
  have hsub : ∀ p : Fin T.card,
      colNeighbors M j ∩ colNeighbors M (e p : n) ⊆ collisionSet M seq p.succ := by
    intro p i hi
    rcases Finset.mem_inter.mp hi with ⟨hij, hiℓ⟩
    rw [mem_collisionSet_iff]
    refine ⟨mem_colNeighbors_iff.mp hiℓ, j, ?_, mem_colNeighbors_iff.mp hij⟩
    rw [mem_prefixSet_iff]
    exact ⟨0, Nat.succ_pos p.1, rfl⟩
  have hle_p : ∀ p : Fin T.card,
      ((colNeighbors M j ∩ colNeighbors M (e p : n)).card : ℝ) ≤
        (collisionCount M seq p.succ : ℝ) := by
    intro p
    rw [collisionCount_def]
    exact Nat.cast_le.mpr (Finset.card_le_card (hsub p))
  have hsum_eq : (∑ ℓ ∈ T, ((colNeighbors M j ∩ colNeighbors M ℓ).card : ℝ)) =
      ∑ p : Fin T.card, ((colNeighbors M j ∩ colNeighbors M (e p : n)).card : ℝ) := by
    rw [← Finset.sum_coe_sort T]
    exact (Equiv.sum_comp e fun x : T ↦
      ((colNeighbors M j ∩ colNeighbors M (x : n)).card : ℝ)).symm
  calc (∑ ℓ ∈ T, ((colNeighbors M j ∩ colNeighbors M ℓ).card : ℝ))
    _ = ∑ p : Fin T.card, ((colNeighbors M j ∩ colNeighbors M (e p : n)).card : ℝ) := hsum_eq
    _ ≤ ∑ p : Fin T.card, (collisionCount M seq p.succ : ℝ) :=
        Finset.sum_le_sum fun p _ ↦ hle_p p
    _ ≤ (collisionCount M seq 0 : ℝ) +
          ∑ p : Fin T.card, (collisionCount M seq p.succ : ℝ) :=
        le_add_of_nonneg_left (Nat.cast_nonneg _)
    _ = ∑ q : Fin (T.card + 1), (collisionCount M seq q : ℝ) :=
        (Fin.sum_univ_succ fun q ↦ (collisionCount M seq q : ℝ)).symm
    _ ≤ ε * (d : ℝ) * ((T.card + 1 : ℕ) : ℝ) := sum_collisionCount_le hM hinj hT
    _ = ε * (d : ℝ) * ((T.card : ℝ) + 1) := by push_cast; ring

/-- For an Expander SAE decoder $W$ supported on a $(k + 1, \varepsilon, d)$-expander mask $M$,
any column $j$, and any subset $T \subseteq n \setminus \{j\}$ of cardinality $|T| \le s \le k$,
the sum of absolute column inner products satisfies
$\sum_{\ell \in T} |\langle w_j, w_\ell \rangle| \le \beta(W)^2 \varepsilon (s + 1)$. -/
theorem sum_abs_dotProduct_col_le_of_isExpanderMask {m n : Type*} [Fintype m] [Fintype n]
    {k s d : ℕ} {ε : ℝ} {M W : Matrix m n ℝ} (hW : IsExpanderDecoder d M W)
    (hM : IsExpanderMask (k + 1) ε d M) (hs : s ≤ k) (j : n) {T : Finset n} (hj : j ∉ T)
    (hT : T.card ≤ s) :
    ∑ ℓ ∈ T, |dotProduct (W.col j) (W.col ℓ)| ≤
      (decoderFlatness d M W) ^ 2 * ε * ((s : ℝ) + 1) := by
  classical
  have : Nonempty n := ⟨j⟩
  have hd : 0 < d := hW.degree_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hε : 0 ≤ ε := hM.eps_nonneg (Nat.le_add_left 1 k) hd
  have hT_le : T.card + 1 ≤ k + 1 := Nat.add_le_add_right (hT.trans hs) 1
  have hcard_le : (T.card : ℝ) + 1 ≤ (s : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hT 1
  calc ∑ ℓ ∈ T, |dotProduct (W.col j) (W.col ℓ)|
    _ ≤ ∑ ℓ ∈ T, (decoderFlatness d M W) ^ 2 / (d : ℝ) *
          (((colNeighbors M j ∩ colNeighbors M ℓ).card : ℕ) : ℝ) :=
        Finset.sum_le_sum fun ℓ _ ↦
          abs_dotProduct_col_le_sq_decoderFlatness_div_degree_mul_card_inter hW j ℓ
    _ = (decoderFlatness d M W) ^ 2 / (d : ℝ) *
          ∑ ℓ ∈ T, (((colNeighbors M j ∩ colNeighbors M ℓ).card : ℕ) : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ (decoderFlatness d M W) ^ 2 / (d : ℝ) * (ε * (d : ℝ) * ((T.card : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left
          (sum_card_inter_colNeighbors_le_of_isExpanderMask hM j hj hT_le)
          (div_nonneg (sq_nonneg _) hd_pos.le)
    _ ≤ (decoderFlatness d M W) ^ 2 / (d : ℝ) * (ε * (d : ℝ) * ((s : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hcard_le (mul_nonneg hε hd_pos.le))
          (div_nonneg (sq_nonneg _) hd_pos.le)
    _ = (decoderFlatness d M W) ^ 2 * ε * ((s : ℝ) + 1) := by
        field_simp [hd_pos.ne']

/-! ### 2. Cumulative coherence bound for Expander SAEs -/

/-- Cumulative coherence bound for Expander SAEs: if $W$ is an Expander SAE decoder supported on a
$(k + 1, \varepsilon, d)$-expander mask $M$, then for every order $s \le k$,
$\mu_1(s; W) \le \beta(W)^2 \varepsilon (s + 1)$. -/
theorem cumulativeCoherence_le_of_isExpanderMask {m n : Type*} [Fintype m] [Fintype n]
    {k s d : ℕ} {ε : ℝ} {M W : Matrix m n ℝ} (hW : IsExpanderDecoder d M W)
    (hM : IsExpanderMask (k + 1) ε d M) (hs : s ≤ k) :
    cumulativeCoherence s W ≤ (decoderFlatness d M W) ^ 2 * ε * ((s : ℝ) + 1) := by
  rcases isEmpty_or_nonempty n with hEmpty | hNonempty
  · have hB0 : (decoderFlatness d M W) ^ 2 * ε * ((s : ℝ) + 1) = 0 := by
      have hflat0 : decoderFlatness d M W = 0 := by
        classical
        refine le_antisymm ?_ (decoderFlatness_nonneg d M W)
        rw [decoderFlatness_def]
        have hsup : (((Finset.univ.filter fun p : m × n ↦ M p.1 p.2 = 1).sup
            fun p ↦ (⟨|W p.1 p.2|, abs_nonneg _⟩ : NNReal) : NNReal) : ℝ) ≤ 0 := by
          exact_mod_cast Finset.sup_le fun (p : m × n) _ ↦ (hEmpty.false p.2).elim
        exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hsup
      simp [hflat0]
    rw [hB0]
    exact cumulativeCoherence_le_of_forall le_rfl fun j ↦ (hEmpty.false j).elim
  · have hε : 0 ≤ ε := hM.eps_nonneg (Nat.le_add_left 1 k) hW.degree_pos
    have hB : 0 ≤ (decoderFlatness d M W) ^ 2 * ε * ((s : ℝ) + 1) := by positivity
    exact cumulativeCoherence_le_of_forall hB fun j T hj hT ↦
      sum_abs_dotProduct_col_le_of_isExpanderMask hW hM hs j hj hT

/-- Consecutive cumulative-coherence sum bound for Expander SAEs: if $W$ is an Expander SAE
decoder supported on a $(k + 1, \varepsilon, d)$-expander mask $M$, then
$\mu_1(k; W) + \mu_1(k - 1; W) \le \beta(W)^2 \varepsilon (2k + 1)$. -/
theorem cumulativeCoherence_add_le_of_isExpanderMask {m n : Type*} [Fintype m] [Fintype n]
    {k d : ℕ} {ε : ℝ} {M W : Matrix m n ℝ} (hW : IsExpanderDecoder d M W)
    (hM : IsExpanderMask (k + 1) ε d M) :
    cumulativeCoherence k W + cumulativeCoherence (k - 1) W ≤
      (decoderFlatness d M W) ^ 2 * ε * (2 * (k : ℝ) + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.zero_sub, cumulativeCoherence_zero, add_zero, Nat.cast_zero, mul_zero,
      zero_add, mul_one]
    rcases isEmpty_or_nonempty n with hEmpty | hNonempty
    · have hflat0 : decoderFlatness d M W = 0 := by
        classical
        refine le_antisymm ?_ (decoderFlatness_nonneg d M W)
        rw [decoderFlatness_def]
        have hsup : (((Finset.univ.filter fun p : m × n ↦ M p.1 p.2 = 1).sup
            fun p ↦ (⟨|W p.1 p.2|, abs_nonneg _⟩ : NNReal) : NNReal) : ℝ) ≤ 0 := by
          exact_mod_cast Finset.sup_le fun (p : m × n) _ ↦ (hEmpty.false p.2).elim
        exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hsup
      simp [hflat0]
    · have hε : 0 ≤ ε := hM.eps_nonneg (Nat.le_add_left 1 0) hW.degree_pos
      positivity
  · have h1 := cumulativeCoherence_le_of_isExpanderMask hW hM le_rfl
    have h2 := cumulativeCoherence_le_of_isExpanderMask hW hM (Nat.sub_le k 1)
    have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      rw [Nat.cast_sub hk, Nat.cast_one, sub_add_cancel]
    rw [hcast] at h2
    linarith

/-- Tropp's cumulative-coherence condition $\mu_1(k; W) + \mu_1(k - 1; W) < 1$ holds for an
Expander SAE decoder $W$ supported on a $(k + 1, \varepsilon, d)$-expander mask $M$ whenever
$\beta(W)^2 \varepsilon (2k + 1) < 1$. -/
theorem cumulativeCoherence_add_lt_one_of_isExpanderMask {m n : Type*} [Fintype m] [Fintype n]
    {k d : ℕ} {ε : ℝ} {M W : Matrix m n ℝ} (hW : IsExpanderDecoder d M W)
    (hM : IsExpanderMask (k + 1) ε d M)
    (hcond : (decoderFlatness d M W) ^ 2 * ε * (2 * (k : ℝ) + 1) < 1) :
    cumulativeCoherence k W + cumulativeCoherence (k - 1) W < 1 :=
  (cumulativeCoherence_add_le_of_isExpanderMask hW hM).trans_lt hcond

/-! ### 3. Exact OMP support recovery on Expander SAEs -/

/-- Single-step greedy OMP support selection for Expander SAEs: if $W$ is an Expander SAE decoder
supported on a $(k + 1, \varepsilon, d)$-expander mask $M$ with
$\beta(W)^2 \varepsilon (2k + 1) < 1$, then for any $k$-sparse code `x_star` and any strict subset
$S \subsetneq \mathrm{supp}(x_\star)$, every greedy OMP selection `j_star` against the residual
`ompResidual W (b_dec + W *ᵥ x_star) b_dec S` belongs to $\mathrm{supp}(x_\star)$. -/
theorem expander_sae_isOMPSelection_mem_sparseSupport {m n : Type*} [Fintype m] [Fintype n]
    {k d : ℕ} {ε : ℝ} {M W : Matrix m n ℝ} (hW : IsExpanderDecoder d M W)
    (hM : IsExpanderMask (k + 1) ε d M)
    (hcond : (decoderFlatness d M W) ^ 2 * ε * (2 * (k : ℝ) + 1) < 1)
    (b_dec : m → ℝ) {x_star : n → ℝ} (hx : Matrix.IsSparseVec k x_star)
    {S : Finset n} (hsub : S ⊆ Matrix.sparseSupport x_star)
    (hne : S ≠ Matrix.sparseSupport x_star)
    {j_star : n} (hsel : IsOMPSelection W (ompResidual W (b_dec + W *ᵥ x_star) b_dec S) S j_star) :
    j_star ∈ Matrix.sparseSupport x_star :=
  isOMPSelection_mem_sparseSupport hW.vecL2Norm_col
    (cumulativeCoherence_add_lt_one_of_isExpanderMask hW hM hcond) b_dec hx hsub hne hsel

/-- Exact OMP support recovery on Expander SAEs: if $W$ is an Expander SAE decoder supported on a
$(k + 1, \varepsilon, d)$-expander mask $M$ with $\beta(W)^2 \varepsilon (2k + 1) < 1$, then in the
noiseless model $h = b_{\mathrm{dec}} + W x_\star$, Orthogonal Matching Pursuit recovers the exact
support of every $k$-sparse vector $x_\star$ with zero residual in $|\mathrm{supp}(x_\star)|$ steps.
-/
theorem expander_sae_omp_recovery {m n : Type*} [Fintype m] [Fintype n]
    {k d : ℕ} {ε : ℝ} {M W : Matrix m n ℝ} (hW : IsExpanderDecoder d M W)
    (hM : IsExpanderMask (k + 1) ε d M)
    (hcond : (decoderFlatness d M W) ^ 2 * ε * (2 * (k : ℝ) + 1) < 1)
    (b_dec : m → ℝ) {x_star : n → ℝ} (hx : Matrix.IsSparseVec k x_star)
    {S : ℕ → Finset n}
    (htrace : IsOMPTrace W (b_dec + W *ᵥ x_star) b_dec (Matrix.sparseSupport x_star).card S) :
    S (Matrix.sparseSupport x_star).card = Matrix.sparseSupport x_star ∧
      ompResidual W (b_dec + W *ᵥ x_star) b_dec (S (Matrix.sparseSupport x_star).card) = 0 :=
  omp_exact_support_recovery_of_cumulativeCoherence hW.vecL2Norm_col
    (cumulativeCoherence_add_lt_one_of_isExpanderMask hW hM hcond) b_dec hx htrace

/-- Exact $k$-step OMP support recovery on Expander SAEs: if $W$ is an Expander SAE decoder
supported on a $(k + 1, \varepsilon, d)$-expander mask $M$ and
$\beta(W)^2 \varepsilon (2k + 1) < 1$, then for every code $x_\star$ of exact support size
$|\mathrm{supp}(x_\star)| = k$ in the noiseless model $h = b_{\mathrm{dec}} + W x_\star$, any
$k$-step OMP execution trace recovers $S_k = \mathrm{supp}(x_\star)$ with zero residual. -/
theorem expander_sae_omp_recovery_in_k_steps {m n : Type*} [Fintype m] [Fintype n]
    {k d : ℕ} {ε : ℝ} {M W : Matrix m n ℝ} (hW : IsExpanderDecoder d M W)
    (hM : IsExpanderMask (k + 1) ε d M)
    (hcond : (decoderFlatness d M W) ^ 2 * ε * (2 * (k : ℝ) + 1) < 1)
    (b_dec : m → ℝ) {x_star : n → ℝ} (hx : (Matrix.sparseSupport x_star).card = k)
    {S : ℕ → Finset n} (htrace : IsOMPTrace W (b_dec + W *ᵥ x_star) b_dec k S) :
    S k = Matrix.sparseSupport x_star ∧
      ompResidual W (b_dec + W *ᵥ x_star) b_dec (S k) = 0 :=
  omp_exact_support_recovery_card_eq hW.vecL2Norm_col
    (cumulativeCoherence_add_lt_one_of_isExpanderMask hW hM hcond) b_dec hx htrace

/-- Exact OMP support recovery phrased directly on `expanderSAE V M b_enc b_dec` in
$|\mathrm{supp}(x_\star)|$ steps. -/
theorem expanderSAE_omp_recovery {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {k d : ℕ} {ε : ℝ} {V M : Matrix m n ℝ} (hM : IsExpanderMask (k + 1) ε d M)
    (hcol : ∀ j : n, colNorms V M j ≠ 0)
    (hcond : (decoderFlatness d M (expanderDecoder V M)) ^ 2 * ε * (2 * (k : ℝ) + 1) < 1)
    (b_enc : n → ℝ) (b_dec : m → ℝ) {x_star : n → ℝ} (hx : Matrix.IsSparseVec k x_star)
    {S : ℕ → Finset n}
    (htrace : IsOMPTrace (expanderSAE V M b_enc b_dec).decWeight
      ((expanderSAE V M b_enc b_dec).decode x_star)
      (expanderSAE V M b_enc b_dec).decBias (Matrix.sparseSupport x_star).card S) :
    S (Matrix.sparseSupport x_star).card = Matrix.sparseSupport x_star ∧
      ompResidual (expanderSAE V M b_enc b_dec).decWeight
        ((expanderSAE V M b_enc b_dec).decode x_star)
        (expanderSAE V M b_enc b_dec).decBias (S (Matrix.sparseSupport x_star).card) = 0 := by
  have hW : IsExpanderDecoder d M (expanderDecoder V M) :=
    isExpanderDecoder_expanderDecoder hM.isLeftRegularMask hcol
  simp only [SparseAutoencoder.decode_def, expanderSAE_decWeight,
    expanderSAE_decBias] at htrace ⊢
  rw [add_comm _ b_dec] at htrace ⊢
  exact expander_sae_omp_recovery hW hM hcond b_dec hx htrace

/-- Exact $k$-step OMP support recovery phrased directly on `expanderSAE V M b_enc b_dec`. -/
theorem expanderSAE_omp_recovery_in_k_steps {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {k d : ℕ} {ε : ℝ} {V M : Matrix m n ℝ} (hM : IsExpanderMask (k + 1) ε d M)
    (hcol : ∀ j : n, colNorms V M j ≠ 0)
    (hcond : (decoderFlatness d M (expanderDecoder V M)) ^ 2 * ε * (2 * (k : ℝ) + 1) < 1)
    (b_enc : n → ℝ) (b_dec : m → ℝ) {x_star : n → ℝ}
    (hx : (Matrix.sparseSupport x_star).card = k) {S : ℕ → Finset n}
    (htrace : IsOMPTrace (expanderSAE V M b_enc b_dec).decWeight
      ((expanderSAE V M b_enc b_dec).decode x_star)
      (expanderSAE V M b_enc b_dec).decBias k S) :
    S k = Matrix.sparseSupport x_star ∧
      ompResidual (expanderSAE V M b_enc b_dec).decWeight
        ((expanderSAE V M b_enc b_dec).decode x_star)
        (expanderSAE V M b_enc b_dec).decBias (S k) = 0 := by
  have hW : IsExpanderDecoder d M (expanderDecoder V M) :=
    isExpanderDecoder_expanderDecoder hM.isLeftRegularMask hcol
  simp only [SparseAutoencoder.decode_def, expanderSAE_decWeight,
    expanderSAE_decBias] at htrace ⊢
  rw [add_comm _ b_dec] at htrace ⊢
  exact expander_sae_omp_recovery_in_k_steps hW hM hcond b_dec hx htrace

end Papers.arxiv_2607_01799
