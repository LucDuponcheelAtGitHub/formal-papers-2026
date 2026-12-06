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
public import PaperLib.LinearAlgebra.Matrix.Spark
public import PaperLib.Analysis.EquiangularTightFrame.Spark

/-!
# Identifiability, Weighted Expander $\ell_1$ Bounds, Spark, and Stability for Expander SAEs

This module formalizes the sparse-recovery and identifiability guarantees for binary expander
measurement matrices and learned Expander Sparse Autoencoder (SAE) decoders from
`arXiv:2607.01799v1`:

1. **Row-wise collision decomposition and non-increasing support enumeration**: decomposing the
   $\ell_1$ norm $\|W u\|_1$ of a masked dictionary applied to a sparse vector into its total
   column $\ell_1$ mass minus twice the colliding-edge mass
   (`collision_decomposition_l1_lower_bound`), and sorting any finite support in non-increasing
   order of coordinate magnitudes.
2. **Classical RIP-1 for binary $(k, \varepsilon, d)$-expander masks**: upper bound
   $\|M x\|_1 \le d \|x\|_1$ (`expanderMask_l1_upper_bound`), lower bound
   $(1 - 2\varepsilon) d \|x\|_1 \le \|M x\|_1$ for $k$-sparse vectors
   (`expanderMask_l1_lower_bound`), their two-sided RIP-1 conjunction (`expanderMask_rip1`), and
   positivity of $(1 - 2\varepsilon) d$ (`rip1_constant_pos`).
3. **Weighted expander $\ell_1$ lower bound and noiseless $k$-sparse identifiability**: the
   weighted $\ell_1$ expansion inequality
   $\|W u\|_1 \ge \sqrt{d}\,(1 / \beta(W) - 2 \beta(W) \varepsilon)\,\|u\|_1$ for learned
   Expander SAE decoders (`weighted_expander_l1_lower_bound`,
   `weighted_expander_l1_lower_bound_two_mul`), positivity of the weighted expansion constant under
   $2 \beta(W)^2 \varepsilon < 1$ (`weighted_expander_constant_pos`), triviality of the $2k$-sparse
   nullspace (`expander_sae_nullspace_trivial`), noiseless $k$-sparse code identifiability
   (`expander_sae_identifiability`, `expanderSAE_identifiability`), and exact recovery by the ideal
   $\ell_0$-constrained sparse decoder (`expander_sae_unique_sparse_decoder`,
   `expanderSAE_unique_sparse_decoder`).
4. **Canonical spark, unique sparsest explanation, and $\ell_1$-residual stability**: the canonical
   spark lower bounds $\mathrm{spark}(W) > 2k$ (`two_mul_lt_spark`, `two_mul_lt_sparkNat`,
   `two_mul_lt_card_sparseSupport_of_mulVec_eq_zero`), uniqueness of the sparsest explanation
   (`unique_sparsest_explanation`), and quantitative $\ell_1$ stability under bounded
   $\ell_1$-residual mismatch on nonempty feature sets (`l1_sub_le_of_l1_mulVec_sub_le`).

## Main declarations

- `Papers.arxiv_2607_01799.collision_decomposition_l1_lower_bound`
- `Papers.arxiv_2607_01799.expanderMask_l1_upper_bound`,
  `Papers.arxiv_2607_01799.expanderMask_l1_lower_bound`,
  `Papers.arxiv_2607_01799.expanderMask_rip1`, `Papers.arxiv_2607_01799.rip1_constant_pos`
- `Papers.arxiv_2607_01799.weighted_expander_l1_lower_bound`,
  `Papers.arxiv_2607_01799.weighted_expander_l1_lower_bound_two_mul`,
  `Papers.arxiv_2607_01799.weighted_expander_constant_pos`
- `Papers.arxiv_2607_01799.expander_sae_nullspace_trivial`,
  `Papers.arxiv_2607_01799.expander_sae_identifiability`,
  `Papers.arxiv_2607_01799.expander_sae_unique_sparse_decoder`,
  `Papers.arxiv_2607_01799.expanderSAE_identifiability`,
  `Papers.arxiv_2607_01799.expanderSAE_unique_sparse_decoder`
- `Papers.arxiv_2607_01799.two_mul_lt_card_sparseSupport_of_mulVec_eq_zero`,
  `Papers.arxiv_2607_01799.two_mul_lt_spark`, `Papers.arxiv_2607_01799.two_mul_lt_sparkNat`,
  `Papers.arxiv_2607_01799.unique_sparsest_explanation`,
  `Papers.arxiv_2607_01799.l1_sub_le_of_l1_mulVec_sub_le`

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2607.01799v1`):
- Section 2.1:
  `expanderMask_l1_upper_bound`, `expanderMask_l1_lower_bound`, `expanderMask_rip1`,
  `rip1_constant_pos`.
- Section 3:
  `weighted_expander_l1_lower_bound`, `weighted_expander_l1_lower_bound_two_mul`,
  `weighted_expander_constant_pos`, `expander_sae_nullspace_trivial`,
  `expander_sae_identifiability`, `expander_sae_unique_sparse_decoder`,
  `expanderSAE_identifiability`, `expanderSAE_unique_sparse_decoder`.
- Appendix I.3:
  `collision_decomposition_l1_lower_bound`.
- Appendix I.4:
  `two_mul_lt_card_sparseSupport_of_mulVec_eq_zero`, `two_mul_lt_spark`, `two_mul_lt_sparkNat`,
  `unique_sparsest_explanation`, `l1_sub_le_of_l1_mulVec_sub_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_01799

open scoped Matrix NNReal

/-! ### 1. Row-wise collision decomposition and non-increasing support enumeration -/

section CollisionDecomposition

variable {m n : Type*}

private lemma sum_sub_two_mul_filter_lt_le_abs_sum {s : ℕ} (Q : Finset (Fin s)) (t : Fin s → ℝ) :
    (∑ q ∈ Q, |t q|) - 2 * (∑ q ∈ Q.filter (fun q ↦ ∃ p ∈ Q, p < q), |t q|) ≤
      |∑ q ∈ Q, t q| := by
  classical
  set C : Finset (Fin s) := Q.filter fun q ↦ ∃ p ∈ Q, p < q
  by_cases hQ : Q.Nonempty
  · let q₀ : Fin s := Q.min' hQ
    have hq₀_mem : q₀ ∈ Q := Q.min'_mem hQ
    have hC_eq : C = Q.erase q₀ := by
      ext q
      simp only [C, Finset.mem_filter, Finset.mem_erase]
      refine ⟨fun ⟨hqQ, p, hpQ, hpq⟩ ↦ ⟨?_, hqQ⟩, fun ⟨hq_ne, hqQ⟩ ↦ ⟨hqQ, q₀, hq₀_mem, ?_⟩⟩
      · rintro rfl
        exact not_lt_of_ge (Q.min'_le p hpQ) hpq
      · exact lt_of_le_of_ne (Q.min'_le q hqQ) hq_ne.symm
    have hsum_t : ∑ q ∈ Q, t q = t q₀ + ∑ q ∈ C, t q := by
      rw [hC_eq, Finset.add_sum_erase Q t hq₀_mem]
    have hsum_abs : ∑ q ∈ Q, |t q| = |t q₀| + ∑ q ∈ C, |t q| := by
      rw [hC_eq, Finset.add_sum_erase Q (fun q ↦ |t q|) hq₀_mem]
    have htri : |t q₀| ≤ |∑ q ∈ Q, t q| + ∑ q ∈ C, |t q| := by
      have h1 : t q₀ = (∑ q ∈ Q, t q) - ∑ q ∈ C, t q := by linarith
      calc |t q₀|
        _ = |(∑ q ∈ Q, t q) - ∑ q ∈ C, t q| := by rw [h1]
        _ ≤ |∑ q ∈ Q, t q| + |∑ q ∈ C, t q| := abs_sub _ _
        _ ≤ |∑ q ∈ Q, t q| + ∑ q ∈ C, |t q| :=
            add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hQ
    simp [C, hQ]

private lemma sum_seq_eq_sum_of_support_subset [Fintype n] {s : ℕ} {seq : Fin s → n}
    (hinj : Function.Injective seq) (f : n → ℝ) (hf : ∀ j ∉ prefixSet seq s, f j = 0) :
    (∑ q : Fin s, f (seq q)) = ∑ j : n, f j := by
  classical
  have hmap : (Finset.univ.map ⟨seq, hinj⟩ : Finset n) = prefixSet seq s :=
    (prefixSet_full_of_injective hinj).symm
  have h1 : (∑ j ∈ Finset.univ.map ⟨seq, hinj⟩, f j) = ∑ q : Fin s, f (seq q) :=
    Finset.sum_map Finset.univ ⟨seq, hinj⟩ f
  calc (∑ q : Fin s, f (seq q))
    _ = ∑ j ∈ Finset.univ.map ⟨seq, hinj⟩, f j := h1.symm
    _ = ∑ j ∈ prefixSet seq s, f j := by rw [hmap]
    _ = ∑ j : n, f j :=
        Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ hf j hj

private lemma exists_antitone_enumeration (w : n → ℝ) :
    ∀ (s : ℕ) (S : Finset n), S.card = s →
      ∃ seq : Fin s → n,
        Function.Injective seq ∧ prefixSet seq s = S ∧ Antitone (fun q : Fin s ↦ w (seq q))
  | 0, S, hS => by
      have hS_emp : S = ∅ := Finset.card_eq_zero.mp hS
      refine ⟨Fin.elim0, fun q ↦ Fin.elim0 q, ?_, fun q ↦ Fin.elim0 q⟩
      rw [prefixSet_zero, hS_emp]
  | s + 1, S, hS => by
      classical
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨j₀, hj₀S, hj₀_max⟩ := Finset.exists_max_image S w hne
      let S' : Finset n := S.erase j₀
      have hS'_card : S'.card = s := by
        rw [Finset.card_erase_of_mem hj₀S, hS, Nat.add_sub_cancel]
      obtain ⟨seq', hinj', hpref', hanti'⟩ := exists_antitone_enumeration w s S' hS'_card
      have hseq'_mem : ∀ p : Fin s, seq' p ∈ S' := by
        intro p
        rw [← hpref', mem_prefixSet_iff]
        exact ⟨p, p.2, rfl⟩
      have hseq'_ne : ∀ p : Fin s, seq' p ≠ j₀ := fun p ↦
        (Finset.mem_erase.mp (hseq'_mem p)).1
      let seq : Fin (s + 1) → n := Fin.cons j₀ seq'
      have hinj : Function.Injective seq := by
        intro q₁ q₂ hq
        induction q₁ using Fin.cases with
        | zero =>
            induction q₂ using Fin.cases with
            | zero => rfl
            | succ p₂ => exact (hseq'_ne p₂ hq.symm).elim
        | succ p₁ =>
            induction q₂ using Fin.cases with
            | zero => exact (hseq'_ne p₁ hq).elim
            | succ p₂ => exact congrArg Fin.succ (hinj' hq)
      have hpref : prefixSet seq (s + 1) = S := by
        ext j
        rw [mem_prefixSet_iff]
        have hex : (∃ q : Fin (s + 1), q.1 < s + 1 ∧ seq q = j) ↔
            (∃ q : Fin (s + 1), seq q = j) :=
          exists_congr fun q ↦ and_iff_right q.2
        rw [hex, Fin.exists_fin_succ]
        simp only [seq, Fin.cons_zero, Fin.cons_succ]
        have hpref'_iff : (∃ p : Fin s, seq' p = j) ↔ j ∈ S' := by
          rw [← hpref', mem_prefixSet_iff]
          exact exists_congr fun p ↦ (and_iff_right p.2).symm
        rw [hpref'_iff, eq_comm, ← Finset.mem_insert, Finset.insert_erase hj₀S]
      have hanti : Antitone (fun q : Fin (s + 1) ↦ w (seq q)) := by
        intro q₁ q₂ hle
        induction q₁ using Fin.cases with
        | zero =>
            induction q₂ using Fin.cases with
            | zero => exact le_rfl
            | succ p₂ =>
                exact hj₀_max (seq' p₂) (Finset.mem_of_mem_erase (hseq'_mem p₂))
        | succ p₁ =>
            induction q₂ using Fin.cases with
            | zero => exact (Nat.not_succ_le_zero p₁.1 hle).elim
            | succ p₂ => exact hanti' (Fin.succ_le_succ_iff.mp hle)
      exact ⟨seq, hinj, hpref, hanti⟩

variable [Fintype m] [Fintype n]

omit [Fintype n] in
private lemma mem_collisionSet_iff_exists_lt {s : ℕ} {M : Matrix m n ℝ} {seq : Fin s → n}
    {q : Fin s} {i : m} :
    i ∈ collisionSet M seq q ↔
      i ∈ colNeighbors M (seq q) ∧ ∃ p : Fin s, p < q ∧ i ∈ colNeighbors M (seq p) := by
  rw [mem_collisionSet_iff, mem_colNeighbors_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨j, hj, hMij⟩
    rcases mem_prefixSet_iff.mp hj with ⟨p, hp, rfl⟩
    exact ⟨p, hp, mem_colNeighbors_iff.mpr hMij⟩
  · rintro ⟨p, hp, hMp⟩
    exact ⟨seq p, mem_prefixSet_iff.mpr ⟨p, hp, rfl⟩, mem_colNeighbors_iff.mp hMp⟩

/-- Row-wise collision decomposition for the $\ell_1$ norm $\|W u\|_1$ of a matrix $W$ supported on
a binary mask $M$: for any injective enumeration `seq : Fin s → n` containing the support of
`u : n → ℝ`,
$\|W u\|_1 \ge \sum_{q < s} |u_{\mathrm{seq}(q)}|\,\|w_{\mathrm{seq}(q)}\|_1 -
2 \sum_{q < s} \sum_{i \in B_q} |W_{i,\mathrm{seq}(q)} u_{\mathrm{seq}(q)}|$. -/
theorem collision_decomposition_l1_lower_bound {s : ℕ} {M W : Matrix m n ℝ}
    (hM : IsBinaryMask M) (hWM : ∀ i j, M i j = 0 → W i j = 0)
    {seq : Fin s → n} (hinj : Function.Injective seq)
    {u : n → ℝ} (hu : ∀ j ∉ prefixSet seq s, u j = 0) :
    (∑ q : Fin s, |u (seq q)| * Matrix.vecL1Norm (W.col (seq q))) -
      2 * ∑ q : Fin s, ∑ i ∈ collisionSet M seq q, |W i (seq q) * u (seq q)| ≤
      Matrix.vecL1Norm (W *ᵥ u) := by
  classical
  have hzero_not_col : ∀ (i : m) (j : n), i ∉ colNeighbors M j → W i j = 0 := by
    intro i j hi
    rcases isBinaryMask_iff.mp hM i j with h0 | h1
    · exact hWM i j h0
    · exact (hi (mem_colNeighbors_iff.mpr h1)).elim
  have hrow_ineq : ∀ i : m,
      (∑ q : Fin s, |W i (seq q) * u (seq q)|) -
        2 * (∑ q ∈ Finset.univ.filter (fun q : Fin s ↦ i ∈ collisionSet M seq q),
          |W i (seq q) * u (seq q)|) ≤ |(W *ᵥ u) i| := by
    intro i
    let Q : Finset (Fin s) := Finset.univ.filter fun q : Fin s ↦ i ∈ colNeighbors M (seq q)
    let t : Fin s → ℝ := fun q ↦ W i (seq q) * u (seq q)
    have ht_zero : ∀ q ∉ Q, t q = 0 := by
      intro q hq
      have hi : i ∉ colNeighbors M (seq q) := by simpa [Q] using hq
      simp [t, hzero_not_col i (seq q) hi]
    have hsum_Q : (∑ q ∈ Q, t q) = (W *ᵥ u) i := by
      have h1 : (∑ q ∈ Q, t q) = ∑ q : Fin s, t q :=
        Finset.sum_subset (Finset.subset_univ Q) fun q _ hq ↦ ht_zero q hq
      have h2 : (∑ q : Fin s, t q) = ∑ j : n, W i j * u j :=
        sum_seq_eq_sum_of_support_subset hinj (fun j ↦ W i j * u j) fun j hj ↦ by
          rw [hu j hj, mul_zero]
      rw [h1, h2]
      rfl
    have hsum_abs_Q : (∑ q ∈ Q, |t q|) = ∑ q : Fin s, |t q| :=
      Finset.sum_subset (Finset.subset_univ Q) fun q _ hq ↦ by simp [ht_zero q hq]
    have hfilter_Q : Q.filter (fun q ↦ ∃ p ∈ Q, p < q) =
        Finset.univ.filter (fun q : Fin s ↦ i ∈ collisionSet M seq q) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q,
        mem_collisionSet_iff_exists_lt]
      tauto
    have hbase := sum_sub_two_mul_filter_lt_le_abs_sum Q t
    rwa [hsum_Q, hsum_abs_Q, hfilter_Q] at hbase
  have hsum_rows := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hrow_ineq i
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Matrix.vecL1Norm_def] at hsum_rows
  have hA : (∑ i : m, ∑ q : Fin s, |W i (seq q) * u (seq q)|) =
      ∑ q : Fin s, |u (seq q)| * Matrix.vecL1Norm (W.col (seq q)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    calc (∑ i : m, |W i (seq q) * u (seq q)|)
      _ = ∑ i : m, |u (seq q)| * |W i (seq q)| :=
          Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, mul_comm]
      _ = |u (seq q)| * Matrix.vecL1Norm (W.col (seq q)) := by
          rw [← Finset.mul_sum, Matrix.vecL1Norm_def]
          rfl
  have hB : (∑ i : m, ∑ q ∈ Finset.univ.filter (fun q : Fin s ↦ i ∈ collisionSet M seq q),
      |W i (seq q) * u (seq q)|) =
      ∑ q : Fin s, ∑ i ∈ collisionSet M seq q, |W i (seq q) * u (seq q)| := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp
  rwa [hA, hB] at hsum_rows

end CollisionDecomposition

/-! ### 2. Classical RIP-1 for binary $(k, \varepsilon, d)$-expander masks -/

section BinaryExpanderRIP1

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Upper $\ell_1$ bound $\|M x\|_1 \le d \|x\|_1$ for any left $d$-regular binary mask $M$ and any
vector $x \in \mathbb{R}^n$. -/
theorem expanderMask_l1_upper_bound {d : ℕ} {M : Matrix m n ℝ}
    (hM : IsLeftRegularMask d M) (x : n → ℝ) :
    Matrix.vecL1Norm (M *ᵥ x) ≤ (d : ℝ) * Matrix.vecL1Norm x := by
  calc Matrix.vecL1Norm (M *ᵥ x)
    _ = ∑ i : m, |∑ j : n, M i j * x j| := by rw [Matrix.vecL1Norm_def]; rfl
    _ ≤ ∑ i : m, ∑ j : n, |M i j * x j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : n, ∑ i : m, |M i j| * |x j| := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ = ∑ j : n, Matrix.vecL1Norm (M.col j) * |x j| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_mul, Matrix.vecL1Norm_def]
        rfl
    _ = ∑ j : n, (d : ℝ) * |x j| :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hM.vecL1Norm_col j]
    _ = (d : ℝ) * Matrix.vecL1Norm x := by
        rw [← Finset.mul_sum, Matrix.vecL1Norm_def]

/-- Lower $\ell_1$ bound $(1 - 2\varepsilon) d \|x\|_1 \le \|M x\|_1$ for any $(k, \varepsilon, d)$
binary expander mask $M$ and any $k$-sparse vector $x \in \mathbb{R}^n$. -/
theorem expanderMask_l1_lower_bound {k d : ℕ} {ε : ℝ} {M : Matrix m n ℝ}
    (hM : IsExpanderMask k ε d M) {x : n → ℝ} (hx : Matrix.IsSparseVec k x) :
    (1 - 2 * ε) * (d : ℝ) * Matrix.vecL1Norm x ≤ Matrix.vecL1Norm (M *ᵥ x) := by
  set S : Finset n := Matrix.sparseSupport x
  set s : ℕ := S.card
  have hs : s ≤ k := Matrix.isSparseVec_iff_card_sparseSupport_le.mp hx
  obtain ⟨seq, hinj, hpref, hanti⟩ :=
    exists_antitone_enumeration (fun j : n ↦ |x j|) s S rfl
  have hx_zero : ∀ j ∉ prefixSet seq s, x j = 0 := by
    intro j hj
    rw [hpref, Matrix.mem_sparseSupport_iff, not_not] at hj
    exact hj
  have hsum_x : (∑ q : Fin s, |x (seq q)|) = Matrix.vecL1Norm x := by
    rw [Matrix.vecL1Norm_def]
    exact sum_seq_eq_sum_of_support_subset hinj (fun j ↦ |x j|) fun j hj ↦ by
      rw [hx_zero j hj, abs_zero]
  have hdecomp := collision_decomposition_l1_lower_bound hM.isLeftRegularMask.isBinaryMask
    (fun _ _ h ↦ h) hinj hx_zero
  have hA : (∑ q : Fin s, |x (seq q)| * Matrix.vecL1Norm (M.col (seq q))) =
      (d : ℝ) * Matrix.vecL1Norm x := by
    calc (∑ q : Fin s, |x (seq q)| * Matrix.vecL1Norm (M.col (seq q)))
      _ = ∑ q : Fin s, |x (seq q)| * (d : ℝ) :=
          Finset.sum_congr rfl fun q _ ↦ by rw [hM.isLeftRegularMask.vecL1Norm_col]
      _ = (d : ℝ) * Matrix.vecL1Norm x := by
          rw [← Finset.sum_mul, hsum_x, mul_comm]
  have hB_eq : (∑ q : Fin s, ∑ i ∈ collisionSet M seq q, |M i (seq q) * x (seq q)|) =
      ∑ q : Fin s, (collisionCount M seq q : ℝ) * |x (seq q)| := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    calc (∑ i ∈ collisionSet M seq q, |M i (seq q) * x (seq q)|)
      _ = ∑ _i ∈ collisionSet M seq q, |x (seq q)| :=
          Finset.sum_congr rfl fun i hi ↦ by
            rw [(mem_collisionSet_iff.mp hi).1, one_mul]
      _ = (collisionCount M seq q : ℝ) * |x (seq q)| := by
          simp [collisionCount_def]
  have hB_le : (∑ q : Fin s, (collisionCount M seq q : ℝ) * |x (seq q)|) ≤
      ε * (d : ℝ) * Matrix.vecL1Norm x := by
    rw [← hsum_x]
    exact weighted_collision_bound hM hinj hs hanti fun _ ↦ abs_nonneg _
  rw [hA, hB_eq] at hdecomp
  linarith

/-- Two-sided $\ell_1$ Restricted Isometry Property (RIP-1) for a $(k, \varepsilon, d)$ binary
expander mask $M$: for every $k$-sparse vector $x \in \mathbb{R}^n$,
$(1 - 2\varepsilon) d \|x\|_1 \le \|M x\|_1 \le d \|x\|_1$. -/
theorem expanderMask_rip1 {k d : ℕ} {ε : ℝ} {M : Matrix m n ℝ}
    (hM : IsExpanderMask k ε d M) {x : n → ℝ} (hx : Matrix.IsSparseVec k x) :
    (1 - 2 * ε) * (d : ℝ) * Matrix.vecL1Norm x ≤ Matrix.vecL1Norm (M *ᵥ x) ∧
      Matrix.vecL1Norm (M *ᵥ x) ≤ (d : ℝ) * Matrix.vecL1Norm x :=
  ⟨expanderMask_l1_lower_bound hM hx, expanderMask_l1_upper_bound hM.isLeftRegularMask x⟩

/-- Strict positivity of the RIP-1 lower constant $(1 - 2\varepsilon) d$ when $d > 0$ and
$\varepsilon < 1/2$. -/
theorem rip1_constant_pos {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : ε < 1 / 2) :
    0 < (1 - 2 * ε) * (d : ℝ) :=
  mul_pos (by linarith) (Nat.cast_pos.mpr hd)

end BinaryExpanderRIP1

/-! ### 3. Weighted expander $\ell_1$ lower bound and noiseless $k$-sparse identifiability -/

section WeightedExpanderIdentifiability

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Weighted expander $\ell_1$ lower bound: if $W$ is an Expander SAE decoder supported on an
$(s, \varepsilon, d)$-expander mask $M$, then every $s$-sparse vector $u \in \mathbb{R}^n$
satisfies
$\|W u\|_1 \ge \sqrt{d}\,(1 / \beta(W) - 2 \beta(W) \varepsilon)\,\|u\|_1$. -/
theorem weighted_expander_l1_lower_bound {s d : ℕ} {ε : ℝ} {M W : Matrix m n ℝ}
    (hW : IsExpanderDecoder d M W) (hM : IsExpanderMask s ε d M)
    {u : n → ℝ} (hu : Matrix.IsSparseVec s u) :
    Real.sqrt (d : ℝ) * (1 / decoderFlatness d M W - 2 * decoderFlatness d M W * ε) *
      Matrix.vecL1Norm u ≤ Matrix.vecL1Norm (W *ᵥ u) := by
  by_cases hn : Nonempty n
  · have hd : 0 < d := hW.degree_pos
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
    set S : Finset n := Matrix.sparseSupport u
    set r : ℕ := S.card
    have hr : r ≤ s := Matrix.isSparseVec_iff_card_sparseSupport_le.mp hu
    obtain ⟨seq, hinj, hpref, hanti⟩ :=
      exists_antitone_enumeration (fun j : n ↦ |u j|) r S rfl
    have hu_zero : ∀ j ∉ prefixSet seq r, u j = 0 := by
      intro j hj
      rw [hpref, Matrix.mem_sparseSupport_iff, not_not] at hj
      exact hj
    have hsum_u : (∑ q : Fin r, |u (seq q)|) = Matrix.vecL1Norm u := by
      rw [Matrix.vecL1Norm_def]
      exact sum_seq_eq_sum_of_support_subset hinj (fun j ↦ |u j|) fun j hj ↦ by
        rw [hu_zero j hj, abs_zero]
    have hdecomp := collision_decomposition_l1_lower_bound hW.isLeftRegularMask.isBinaryMask
      (fun _ _ h0 ↦ hW.zero_of_mask_zero h0) hinj hu_zero
    have hA_lower : (Real.sqrt (d : ℝ) / decoderFlatness d M W) * Matrix.vecL1Norm u ≤
        ∑ q : Fin r, |u (seq q)| * Matrix.vecL1Norm (W.col (seq q)) := by
      calc (Real.sqrt (d : ℝ) / decoderFlatness d M W) * Matrix.vecL1Norm u
        _ = ∑ q : Fin r, |u (seq q)| * (Real.sqrt (d : ℝ) / decoderFlatness d M W) := by
            rw [← Finset.sum_mul, hsum_u, mul_comm]
        _ ≤ ∑ q : Fin r, |u (seq q)| * Matrix.vecL1Norm (W.col (seq q)) :=
            Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left
              (hW.sqrt_div_decoderFlatness_le_vecL1Norm_col (seq q)) (abs_nonneg _)
    have hB_upper : (∑ q : Fin r, ∑ i ∈ collisionSet M seq q, |W i (seq q) * u (seq q)|) ≤
        Real.sqrt (d : ℝ) * decoderFlatness d M W * ε * Matrix.vecL1Norm u := by
      have hstep1 : (∑ q : Fin r, ∑ i ∈ collisionSet M seq q, |W i (seq q) * u (seq q)|) ≤
          (decoderFlatness d M W / Real.sqrt (d : ℝ)) *
            ∑ q : Fin r, (collisionCount M seq q : ℝ) * |u (seq q)| := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun q _ ↦ ?_
        calc (∑ i ∈ collisionSet M seq q, |W i (seq q) * u (seq q)|)
          _ ≤ ∑ _i ∈ collisionSet M seq q,
                (decoderFlatness d M W / Real.sqrt (d : ℝ)) * |u (seq q)| :=
              Finset.sum_le_sum fun i _ ↦ by
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_right (hW.abs_entry_le i (seq q)) (abs_nonneg _)
          _ = (decoderFlatness d M W / Real.sqrt (d : ℝ)) *
                ((collisionCount M seq q : ℝ) * |u (seq q)|) := by
              simp [collisionCount_def, mul_left_comm]
      have hstep2 : (∑ q : Fin r, (collisionCount M seq q : ℝ) * |u (seq q)|) ≤
          ε * (d : ℝ) * Matrix.vecL1Norm u := by
        rw [← hsum_u]
        exact weighted_collision_bound hM hinj hr hanti fun _ ↦ abs_nonneg _
      have hfac_nonneg : 0 ≤ decoderFlatness d M W / Real.sqrt (d : ℝ) :=
        div_nonneg (decoderFlatness_nonneg d M W) hsqrt_pos.le
      calc (∑ q : Fin r, ∑ i ∈ collisionSet M seq q, |W i (seq q) * u (seq q)|)
        _ ≤ (decoderFlatness d M W / Real.sqrt (d : ℝ)) *
              ∑ q : Fin r, (collisionCount M seq q : ℝ) * |u (seq q)| := hstep1
        _ ≤ (decoderFlatness d M W / Real.sqrt (d : ℝ)) * (ε * (d : ℝ) * Matrix.vecL1Norm u) :=
            mul_le_mul_of_nonneg_left hstep2 hfac_nonneg
        _ = (decoderFlatness d M W / Real.sqrt (d : ℝ)) *
              (ε * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) * Matrix.vecL1Norm u) := by
            rw [Real.mul_self_sqrt hd_pos.le]
        _ = Real.sqrt (d : ℝ) * decoderFlatness d M W * ε * Matrix.vecL1Norm u := by
            field_simp [hsqrt_pos.ne']
    have hcomb : (Real.sqrt (d : ℝ) / decoderFlatness d M W) * Matrix.vecL1Norm u -
        2 * (Real.sqrt (d : ℝ) * decoderFlatness d M W * ε * Matrix.vecL1Norm u) =
        Real.sqrt (d : ℝ) * (1 / decoderFlatness d M W - 2 * decoderFlatness d M W * ε) *
          Matrix.vecL1Norm u := by ring
    linarith
  · have : IsEmpty n := not_nonempty_iff.mp hn
    have hu0 : u = 0 := Subsingleton.elim u 0
    simp [hu0]

/-- Specialization of `weighted_expander_l1_lower_bound` to sparsity order $2k$: if $W$
is an Expander SAE decoder supported on a $(2k, \varepsilon, d)$-expander mask $M$, then every
$2k$-sparse vector $u \in \mathbb{R}^n$ satisfies
$\|W u\|_1 \ge \sqrt{d}\,(1 / \beta(W) - 2 \beta(W) \varepsilon)\,\|u\|_1$. -/
theorem weighted_expander_l1_lower_bound_two_mul {k d : ℕ} {ε : ℝ} {M W : Matrix m n ℝ}
    (hW : IsExpanderDecoder d M W) (hM : IsExpanderMask (2 * k) ε d M)
    {u : n → ℝ} (hu : Matrix.IsSparseVec (2 * k) u) :
    Real.sqrt (d : ℝ) * (1 / decoderFlatness d M W - 2 * decoderFlatness d M W * ε) *
      Matrix.vecL1Norm u ≤ Matrix.vecL1Norm (W *ᵥ u) :=
  weighted_expander_l1_lower_bound hW hM hu

/-- Under the weighted expander condition $2 \beta(W)^2 \varepsilon < 1$, the lower-bound factor
$\sqrt{d}\,(1 / \beta(W) - 2 \beta(W) \varepsilon)$ is strictly positive. -/
theorem weighted_expander_constant_pos [Nonempty n] {d : ℕ} {ε : ℝ} {M W : Matrix m n ℝ}
    (hW : IsExpanderDecoder d M W) (hβ : 2 * (decoderFlatness d M W) ^ 2 * ε < 1) :
    0 < Real.sqrt (d : ℝ) * (1 / decoderFlatness d M W - 2 * decoderFlatness d M W * ε) := by
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr hW.degree_pos)
  have hβ_pos : 0 < decoderFlatness d M W := hW.decoderFlatness_pos
  have hsub_pos : 0 < 1 / decoderFlatness d M W - 2 * decoderFlatness d M W * ε := by
    have hdiv : 1 / decoderFlatness d M W - 2 * decoderFlatness d M W * ε =
        (1 - 2 * (decoderFlatness d M W) ^ 2 * ε) / decoderFlatness d M W := by
      field_simp [hβ_pos.ne']
    rw [hdiv]
    exact div_pos (sub_pos.mpr hβ) hβ_pos
  exact mul_pos hsqrt_pos hsub_pos

/-- Triviality of the $2k$-sparse nullspace of an Expander SAE decoder: if $M$ is a
$(2k, \varepsilon, d)$-expander and $2 \beta(W)^2 \varepsilon < 1$, then every $2k$-sparse vector
$u \in \mathbb{R}^n$ with $W u = 0$ vanishes identically. -/
theorem expander_sae_nullspace_trivial {k d : ℕ} {ε : ℝ} {M W : Matrix m n ℝ}
    (hW : IsExpanderDecoder d M W) (hM : IsExpanderMask (2 * k) ε d M)
    (hβ : 2 * (decoderFlatness d M W) ^ 2 * ε < 1)
    {u : n → ℝ} (hu : Matrix.IsSparseVec (2 * k) u) (hWu : W *ᵥ u = 0) :
    u = 0 := by
  by_cases hn : Nonempty n
  · have hc_pos :
        0 < Real.sqrt (d : ℝ) * (1 / decoderFlatness d M W - 2 * decoderFlatness d M W * ε) :=
      weighted_expander_constant_pos hW hβ
    have hlow := weighted_expander_l1_lower_bound_two_mul hW hM hu
    rw [hWu, Matrix.vecL1Norm_zero] at hlow
    have hnorm0 : Matrix.vecL1Norm u = 0 :=
      le_antisymm (by nlinarith [Matrix.vecL1Norm_nonneg u]) (Matrix.vecL1Norm_nonneg u)
    exact Matrix.vecL1Norm_eq_zero_iff.mp hnorm0
  · have : IsEmpty n := not_nonempty_iff.mp hn
    exact Subsingleton.elim u 0

omit [Fintype m] [Fintype n] in
private lemma isSparseVec_two_mul_sub {k : ℕ} {u v : n → ℝ}
    (hu : Matrix.IsSparseVec k u) (hv : Matrix.IsSparseVec k v) :
    Matrix.IsSparseVec (2 * k) (u - v) := by
  classical
  rcases hu with ⟨Su, hSu, hu0⟩
  rcases hv with ⟨Sv, hSv, hv0⟩
  refine ⟨Su ∪ Sv, (Finset.card_union_le Su Sv).trans (by omega), fun j hj ↦ ?_⟩
  rw [Finset.mem_union, not_or] at hj
  simp [hu0 j hj.1, hv0 j hj.2]

/-- Noiseless $k$-sparse code identifiability for learned Expander SAE decoders: if $M$ is a
$(2k, \varepsilon, d)$-expander and $2 \beta(W)^2 \varepsilon < 1$, then any two $k$-sparse codes
$x_\star, z \in \mathbb{R}^n$ producing the same reconstruction
$b_{\mathrm{dec}} + W z = b_{\mathrm{dec}} + W x_\star$ are equal. -/
theorem expander_sae_identifiability {k d : ℕ} {ε : ℝ} {M W : Matrix m n ℝ}
    (hW : IsExpanderDecoder d M W) (hM : IsExpanderMask (2 * k) ε d M)
    (hβ : 2 * (decoderFlatness d M W) ^ 2 * ε < 1) (b_dec : m → ℝ)
    {x_star z : n → ℝ} (hx : Matrix.IsSparseVec k x_star) (hz : Matrix.IsSparseVec k z)
    (hrec : b_dec + W *ᵥ z = b_dec + W *ᵥ x_star) :
    z = x_star := by
  have hWz : W *ᵥ (z - x_star) = 0 := by
    rw [Matrix.mulVec_sub, add_left_cancel hrec, sub_self]
  have hzero := expander_sae_nullspace_trivial hW hM hβ (isSparseVec_two_mul_sub hz hx) hWz
  exact sub_eq_zero.mp hzero

/-- Exact noiseless sparse-decoder recovery for learned Expander SAE decoders: if $M$ is a
$(2k, \varepsilon, d)$-expander and $2 \beta(W)^2 \varepsilon < 1$, then for every $k$-sparse code
$x_\star \in \mathbb{R}^n$, $x_\star$ is the unique global minimizer of the $\ell_0$-constrained
sparse decoding problem for $h = b_{\mathrm{dec}} + W x_\star$. -/
theorem expander_sae_unique_sparse_decoder {k d : ℕ} {ε : ℝ} {M W : Matrix m n ℝ}
    (hW : IsExpanderDecoder d M W) (hM : IsExpanderMask (2 * k) ε d M)
    (hβ : 2 * (decoderFlatness d M W) ^ 2 * ε < 1) (b_dec : m → ℝ)
    {x_star z : n → ℝ} (hx : Matrix.IsSparseVec k x_star) :
    IsSparseDecoderMinimizer W b_dec (b_dec + W *ᵥ x_star) k z ↔ z = x_star := by
  rw [isSparseDecoderMinimizer_noiseless_iff hx]
  refine ⟨fun ⟨hz, hWz⟩ ↦
    expander_sae_identifiability hW hM hβ b_dec hx hz (by rw [hWz]), ?_⟩
  rintro rfl
  exact ⟨hx, rfl⟩

/-- Noiseless $k$-sparse code identifiability phrased directly on `expanderSAE V M b_enc b_dec`.
-/
theorem expanderSAE_identifiability [DecidableEq n] {k d : ℕ} {ε : ℝ} {V M : Matrix m n ℝ}
    (hM : IsExpanderMask (2 * k) ε d M) (hcol : ∀ j : n, colNorms V M j ≠ 0)
    (hβ : 2 * (decoderFlatness d M (expanderDecoder V M)) ^ 2 * ε < 1)
    (b_enc : n → ℝ) (b_dec : m → ℝ) {x_star z : n → ℝ}
    (hx : Matrix.IsSparseVec k x_star) (hz : Matrix.IsSparseVec k z)
    (hrec : (expanderSAE V M b_enc b_dec).decode z =
      (expanderSAE V M b_enc b_dec).decode x_star) :
    z = x_star := by
  have hW : IsExpanderDecoder d M (expanderDecoder V M) :=
    isExpanderDecoder_expanderDecoder hM.isLeftRegularMask hcol
  simp only [SparseAutoencoder.decode_def, expanderSAE_decWeight, expanderSAE_decBias] at hrec
  rw [add_comm _ b_dec, add_comm _ b_dec] at hrec
  exact expander_sae_identifiability hW hM hβ b_dec hx hz hrec

/-- Ideal $\ell_0$ sparse-decoder uniqueness phrased directly on `expanderSAE V M b_enc b_dec`.
-/
theorem expanderSAE_unique_sparse_decoder [DecidableEq n] {k d : ℕ} {ε : ℝ} {V M : Matrix m n ℝ}
    (hM : IsExpanderMask (2 * k) ε d M) (hcol : ∀ j : n, colNorms V M j ≠ 0)
    (hβ : 2 * (decoderFlatness d M (expanderDecoder V M)) ^ 2 * ε < 1)
    (b_enc : n → ℝ) (b_dec : m → ℝ) {x_star z : n → ℝ} (hx : Matrix.IsSparseVec k x_star) :
    IsSparseDecoderMinimizer (expanderSAE V M b_enc b_dec).decWeight
      (expanderSAE V M b_enc b_dec).decBias ((expanderSAE V M b_enc b_dec).decode x_star) k z ↔
      z = x_star := by
  have hW : IsExpanderDecoder d M (expanderDecoder V M) :=
    isExpanderDecoder_expanderDecoder hM.isLeftRegularMask hcol
  rw [SparseAutoencoder.decode_def, expanderSAE_decWeight, expanderSAE_decBias, add_comm]
  exact expander_sae_unique_sparse_decoder hW hM hβ b_dec hx

end WeightedExpanderIdentifiability

/-! ### 4. Canonical spark bounds, unique sparsest explanation, and $\ell_1$ stability -/

section SparkAndStability

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Support-size lower bound on $\ker(W)$: under the hypotheses of Expander SAE identifiability,
every nonzero vector $u \in \ker(W)$ has support cardinality strictly greater than $2k$. -/
theorem two_mul_lt_card_sparseSupport_of_mulVec_eq_zero {k d : ℕ} {ε : ℝ} {M W : Matrix m n ℝ}
    (hW : IsExpanderDecoder d M W) (hM : IsExpanderMask (2 * k) ε d M)
    (hβ : 2 * (decoderFlatness d M W) ^ 2 * ε < 1)
    {u : n → ℝ} (hu_ne : u ≠ 0) (hWu : W *ᵥ u = 0) :
    2 * k < (Matrix.sparseSupport u).card := by
  by_contra hle
  have hu_sp : Matrix.IsSparseVec (2 * k) u :=
    Matrix.isSparseVec_iff_card_sparseSupport_le.mpr (not_lt.mp hle)
  exact hu_ne (expander_sae_nullspace_trivial hW hM hβ hu_sp hWu)

/-- Canonical `Matrix.spark` lower bound $\mathrm{spark}(W) > 2k$
(`PaperLib.LinearAlgebra.Matrix.Spark`). -/
theorem two_mul_lt_spark {k d : ℕ} {ε : ℝ} {M W : Matrix m n ℝ}
    (hW : IsExpanderDecoder d M W) (hM : IsExpanderMask (2 * k) ε d M)
    (hβ : 2 * (decoderFlatness d M W) ^ 2 * ε < 1) :
    ((2 * k : ℕ) : ℕ∞) < W.spark := by
  rw [Matrix.lt_spark_iff_linearIndependent]
  intro s hs
  classical
  refine Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_
  let u : n → ℝ := fun ℓ ↦ if hℓ : ℓ ∈ s then g ⟨ℓ, hℓ⟩ else 0
  have hu_sp : Matrix.IsSparseVec (2 * k) u := by
    refine Matrix.isSparseVec_iff_card_sparseSupport_le.mpr ?_
    have hsub : Matrix.sparseSupport u ⊆ s := fun ℓ hℓ ↦ by
      by_contra hns
      exact (Matrix.mem_sparseSupport_iff.mp hℓ) (by simp [u, hns])
    exact (Finset.card_le_card hsub).trans hs
  have hWu : W *ᵥ u = 0 := by
    ext i
    have hgi := congr_fun hg i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
      Pi.zero_apply] at hgi ⊢
    rw [Matrix.mulVec, dotProduct,
      ← Finset.sum_subset (Finset.subset_univ s) fun ℓ _ hℓ ↦ by simp [u, hℓ],
      ← Finset.sum_coe_sort s fun ℓ ↦ W i ℓ * u ℓ]
    simpa [u, mul_comm] using hgi
  have hu0 : u = 0 := expander_sae_nullspace_trivial hW hM hβ hu_sp hWu
  have hju := congr_fun hu0 j.1
  simpa [u, j.2] using hju

/-- Canonical `Matrix.sparkNat` lower bound $\mathrm{spark}(W) > 2k$ for overcomplete dictionaries
(`Fintype.card m < Fintype.card n`). -/
theorem two_mul_lt_sparkNat {k d : ℕ} {ε : ℝ} {M W : Matrix m n ℝ}
    (hW : IsExpanderDecoder d M W) (hM : IsExpanderMask (2 * k) ε d M)
    (hβ : 2 * (decoderFlatness d M W) ^ 2 * ε < 1)
    (hmn : Fintype.card m < Fintype.card n) :
    2 * k < W.sparkNat := by
  have hne_top : W.spark ≠ ⊤ := Matrix.spark_ne_top_of_card_lt W hmn
  have hlt := two_mul_lt_spark hW hM hβ
  rw [← Matrix.natCast_sparkNat_eq_spark hne_top] at hlt
  exact_mod_cast hlt

/-- Unique sparsest explanation: under the hypotheses of Expander SAE identifiability, every
$k$-sparse code $x_\star \in \mathbb{R}^n$ is the unique vector of support cardinality at most
$|\mathrm{supp}(x_\star)|$ satisfying $W z = W x_\star$. -/
theorem unique_sparsest_explanation {k d : ℕ} {ε : ℝ} {M W : Matrix m n ℝ}
    (hW : IsExpanderDecoder d M W) (hM : IsExpanderMask (2 * k) ε d M)
    (hβ : 2 * (decoderFlatness d M W) ^ 2 * ε < 1)
    {x_star z : n → ℝ} (hx : Matrix.IsSparseVec k x_star) (hWz : W *ᵥ z = W *ᵥ x_star)
    (hcard : (Matrix.sparseSupport z).card ≤ (Matrix.sparseSupport x_star).card) :
    z = x_star := by
  have hz : Matrix.IsSparseVec k z :=
    Matrix.isSparseVec_iff_card_sparseSupport_le.mpr
      (hcard.trans (Matrix.isSparseVec_iff_card_sparseSupport_le.mp hx))
  exact expander_sae_identifiability hW hM hβ 0 hx hz (by simpa using hWz)

/-- Quantitative stability under bounded $\ell_1$-residual mismatch (Corollary I.5): on any
nonempty feature index set $n$, if $M$ is a $(2k, \varepsilon, d)$-expander,
$2 \beta(W)^2 \varepsilon < 1$, and two $k$-sparse codes $x_\star, z \in \mathbb{R}^n$ satisfy
$\|W z - W x_\star\|_1 \le \eta$, then
$\|z - x_\star\|_1 \le \eta / \bigl(\sqrt{d}\,(1 / \beta(W) - 2 \beta(W) \varepsilon)\bigr)$. -/
theorem l1_sub_le_of_l1_mulVec_sub_le [Nonempty n] {k d : ℕ} {ε η : ℝ} {M W : Matrix m n ℝ}
    (hW : IsExpanderDecoder d M W) (hM : IsExpanderMask (2 * k) ε d M)
    (hβ : 2 * (decoderFlatness d M W) ^ 2 * ε < 1)
    {x_star z : n → ℝ} (hx : Matrix.IsSparseVec k x_star) (hz : Matrix.IsSparseVec k z)
    (hres : Matrix.vecL1Norm (W *ᵥ z - W *ᵥ x_star) ≤ η) :
    Matrix.vecL1Norm (z - x_star) ≤
      η / (Real.sqrt (d : ℝ) * (1 / decoderFlatness d M W - 2 * decoderFlatness d M W * ε)) := by
  have hc_pos :
      0 < Real.sqrt (d : ℝ) * (1 / decoderFlatness d M W - 2 * decoderFlatness d M W * ε) :=
    weighted_expander_constant_pos hW hβ
  have hlow := weighted_expander_l1_lower_bound_two_mul hW hM (isSparseVec_two_mul_sub hz hx)
  rw [Matrix.mulVec_sub] at hlow
  exact (le_div_iff₀ hc_pos).mpr (by linarith)

end SparkAndStability

end Papers.arxiv_2607_01799
