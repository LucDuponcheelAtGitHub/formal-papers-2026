module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trajan Murphy, "Karhunen Loève Expansions
   of Hilbert Space-Valued Random Elements", arXiv:2604.12042 (v1),
   https://arxiv.org/abs/2604.12042. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Failure of the Categorical Universal Property for Completed Hilbert Tensor Products

Formalizes Appendix A (*The Failure of the Categorical Tensor Product*) of Trajan Murphy's
*Karhunen Loève Expansions of Hilbert Space-Valued Random Elements* (`arXiv:2604.12042v1`) under
standard Lean axioms, together with the continuity analysis of the bilinear tensor map $\otimes$.

## Main declarations

- `Papers.arxiv_2604_12042.innerTensorLift`: algebraic linear map
  $\varphi : \mathcal{H} \otimes_{\mathbb{R}} \mathcal{H} \to \mathbb{R}$ factoring the inner
  product $u \otimes v \mapsto \langle u, v \rangle_{\mathcal{H}}$.
- `Papers.arxiv_2604_12042.continuous_tmul_alg`,
  `Papers.arxiv_2604_12042.continuous_tmul_hilbertTensor`,
  `Papers.arxiv_2604_12042.T_partial`, `Papers.arxiv_2604_12042.tendsto_T_partial`,
  `Papers.arxiv_2604_12042.T_partial_l2_converges`: joint continuity of the bilinear tensor map
  $\otimes$ and convergence of the sequence $T_N = \sum_{n=1}^N \frac{1}{n}(e_n, e_n)$ and its
  tensor image.
- `Papers.arxiv_2604_12042.S_alg`, `Papers.arxiv_2604_12042.S_compl`,
  `Papers.arxiv_2604_12042.not_continuous_innerTensorLift`,
  `Papers.arxiv_2604_12042.no_continuousLinearMap_factoring_inner`: Garrett's diagonal tensor
  series $S_N = \sum_{n=1}^N \frac{1}{n} e_n \otimes e_n$, discontinuity of $\varphi$ on every
  infinite-dimensional real inner product space, and nonexistence of a continuous linear
  factorization of the inner product through the completed Hilbert tensor product.

## Source correspondence

- `Appendix.tex`:
  - Equation (5) (Tensor Product Commutative Diagram, lines 9–17): `innerTensorLift`,
    `innerTensorLift_tmul`, `innerTensorLift_comp_tmul`
  - Lines 19–22 ($\otimes$ and $T_N$): `continuous_tmul_alg`, `continuous_tmul_hilbertTensor`,
    `T_partial`, `tendsto_T_partial`, `T_partial_l2_converges`
  - Line 24 ($S_N$ and failure of universal property in $\mathbf{Hilb}$): `S_alg`, `S_compl`,
    `tendsto_S_compl`, `tendsto_innerTensorLift_S_alg_atTop`, `not_continuous_innerTensorLift`,
    `no_continuousLinearMap_factoring_inner`

## Formalization notes

In `Appendix.tex` (lines 19–22), the text states that $\otimes : \mathcal{H} \times \mathcal{H} \to
\mathcal{H} \otimes \mathcal{H}$ fails to be continuous and writes that for $T_N = \sum_{n=1}^N
\frac{1}{n}(e_n, e_n)$, $\|\varphi(T_N)\|_{\mathcal{H} \otimes \mathcal{H}} \to \infty$. Because
$\|u \otimes v\| = \|u\|\,\|v\|$, the bilinear map $(u, v) \mapsto u \otimes v$ is jointly
continuous (`continuous_tmul_alg`, `continuous_tmul_hilbertTensor`), and for $T_N = (t_N, t_N)$
with $t_N = \sum_{n=1}^N \frac{1}{n} e_n$, $t_N \otimes t_N$ converges in $\mathcal{H}
\widehat{\otimes} \mathcal{H}$ with bounded norm $\|t_N\|^2 = \sum_{n=1}^N \frac{1}{n^2}$
(`tendsto_T_partial`, `T_partial_l2_converges`). By contrast, Garrett's series $S_N =
\sum_{n=1}^N \frac{1}{n} e_n \otimes e_n$ in `Appendix.tex` line 24 converges in $\mathcal{H}
\widehat{\otimes} \mathcal{H}$ while $\varphi(S_N) = \sum_{n=1}^N \frac{1}{n} \to \infty$, proving
discontinuity of $\varphi$ (`not_continuous_innerTensorLift`) and failure of the categorical
universal property (`no_continuousLinearMap_factoring_inner`); see
`README.md#formalization-notes`.
-/

public section

open Filter TopologicalSpace
open scoped InnerProductSpace TensorProduct Topology

namespace Papers.arxiv_2604_12042

section CategoricalTensorProduct

/-- Algebraic linear map $\varphi : \mathcal{H} \otimes_{\mathbb{R}} \mathcal{H} \to \mathbb{R}$
factoring the real inner product $(u, v) \mapsto \langle u, v \rangle_{\mathcal{H}}$ via the
module tensor product universal property. -/
noncomputable def innerTensorLift (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    (H ⊗[ℝ] H) →ₗ[ℝ] ℝ :=
  TensorProduct.lift (innerₗ H)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Definitional formula for `innerTensorLift`. -/
theorem innerTensorLift_def :
    innerTensorLift H = TensorProduct.lift (innerₗ H) := by
  rfl

/-- Commutativity of Diagram (5) (`Appendix.tex`, lines 9–17) on elementary tensors:
$\varphi(u \otimes v) = \langle u, v \rangle_{\mathcal{H}}$. -/
@[simp, grind =]
theorem innerTensorLift_tmul (u v : H) :
    innerTensorLift H (u ⊗ₜ[ℝ] v) = ⟪u, v⟫_ℝ := by
  simp [innerTensorLift_def]

/-- Commutativity of Diagram (5) (`Appendix.tex`, lines 9–17) as maps on
$\mathcal{H} \times \mathcal{H}$. -/
theorem innerTensorLift_comp_tmul :
    (fun p : H × H ↦ innerTensorLift H (p.1 ⊗ₜ[ℝ] p.2)) = fun p : H × H ↦ ⟪p.1, p.2⟫_ℝ := by
  ext ⟨u, v⟩
  exact innerTensorLift_tmul u v

/-- The bilinear tensor map $\otimes : \mathcal{H} \times \mathcal{H} \to
\mathcal{H} \otimes_{\mathbb{R}} \mathcal{H}$ is jointly continuous with respect to the pre-Hilbert
tensor product norm. -/
theorem continuous_tmul_alg :
    Continuous (fun p : H × H ↦ (p.1 ⊗ₜ[ℝ] p.2 : H ⊗[ℝ] H)) :=
  (TensorProduct.mkL ℝ H H).continuous₂

/-- The bilinear tensor map $\otimes : \mathcal{H} \times \mathcal{H} \to
\mathcal{H} \widehat{\otimes} \mathcal{H}$ into the completed Hilbert tensor product is jointly
continuous. -/
theorem continuous_tmul_hilbertTensor :
    Continuous (fun p : H × H ↦ HilbertTensor.tmul ℝ p.1 p.2) := by
  have heq : (fun p : H × H ↦ HilbertTensor.tmul ℝ p.1 p.2) =
      (fun z : H ⊗[ℝ] H ↦ (z : HilbertTensor ℝ H H)) ∘
        fun p : H × H ↦ (p.1 ⊗ₜ[ℝ] p.2 : H ⊗[ℝ] H) := by
    ext p
    exact HilbertTensor.tmul_def p.1 p.2
  rw [heq]
  exact (UniformSpace.Completion.continuous_coe _).comp continuous_tmul_alg

/-- Partial sums $T_N = \sum_{n=1}^N \frac{1}{n}(e_n, e_n) \in \mathcal{H} \times \mathcal{H}$ from
`Appendix.tex` lines 21–22. -/
@[nolint defsWithUnderscore]
noncomputable def T_partial (e : ℕ → H) (N : ℕ) : H × H :=
  ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) • (e n, e n)

/-- Definitional formula for `T_partial`. -/
theorem T_partial_def (e : ℕ → H) (N : ℕ) :
    T_partial e N = ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) • (e n, e n) := by
  rfl

/-- Algebraic diagonal tensor partial sums $S_N = \sum_{n=1}^N \frac{1}{n} e_n \otimes e_n \in
\mathcal{H} \otimes_{\mathbb{R}} \mathcal{H}$ from `Appendix.tex` line 24. -/
@[nolint defsWithUnderscore]
noncomputable def S_alg (e : ℕ → H) (N : ℕ) : H ⊗[ℝ] H :=
  ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) • (e n ⊗ₜ[ℝ] e n)

/-- Definitional formula for `S_alg`. -/
theorem S_alg_def (e : ℕ → H) (N : ℕ) :
    S_alg e N = ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) • (e n ⊗ₜ[ℝ] e n) := by
  rfl

/-- Completed Hilbert-tensor partial sums $S_N = \sum_{n=1}^N \frac{1}{n} e_n \otimes e_n \in
\mathcal{H} \widehat{\otimes} \mathcal{H}$ from `Appendix.tex` line 24. -/
@[nolint defsWithUnderscore]
noncomputable def S_compl (e : ℕ → H) (N : ℕ) : HilbertTensor ℝ H H :=
  ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) • HilbertTensor.tmul ℝ (e n) (e n)

/-- Definitional formula for `S_compl`. -/
theorem S_compl_def (e : ℕ → H) (N : ℕ) :
    S_compl e N = ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) • HilbertTensor.tmul ℝ (e n) (e n) := by
  rfl

private theorem norm_sum_sq_pairwise_orth {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : ι → E}
    (horth : Pairwise fun i j ↦ ⟪f i, f j⟫_ℝ = 0) (s : Finset ι) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    have hinner : ⟪f a, ∑ i ∈ s, f i⟫_ℝ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun i hi ↦ horth (ne_of_mem_of_not_mem hi ha).symm
    rw [norm_add_sq_real, hinner]
    ring

private theorem summable_of_pairwise_orth_norm_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {u : ℕ → E} (horth : Pairwise fun m n ↦ ⟪u m, u n⟫_ℝ = 0)
    (hsq : Summable fun n ↦ ‖u n‖ ^ 2) :
    Summable u := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  obtain ⟨s, hs⟩ := (summable_iff_vanishing_norm.mp hsq) (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨s, fun t hts ↦ ?_⟩
  have hlt := hs t hts
  have hsum_nonneg : 0 ≤ ∑ n ∈ t, ‖u n‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Real.norm_of_nonneg hsum_nonneg, ← norm_sum_sq_pairwise_orth horth t] at hlt
  nlinarith [norm_nonneg (∑ n ∈ t, u n)]

private theorem sum_Icc_one_eq_sum_range_succ {E : Type*} [AddCommMonoid E] (f : ℕ → E) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ k ∈ Finset.range N, f (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 N), ih, Finset.sum_range_succ]

private theorem sum_Icc_one_eq_sum_range_zero {E : Type*} [AddCommMonoid E] (f : ℕ → E) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n =
      ∑ n ∈ Finset.range (N + 1), if n = 0 then 0 else f n := by
  rw [sum_Icc_one_eq_sum_range_succ, Finset.sum_range_succ']
  simp

private theorem summable_inv_nat_succ_sq :
    Summable fun k : ℕ ↦ 1 / ((k + 1 : ℝ) ^ 2) := by
  have hp : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2 :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  exact ((summable_nat_add_iff 1).mpr hp).congr fun k ↦ by push_cast; rfl

private theorem sum_Icc_inv_sq_le (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) ^ 2) ≤ ∑' k : ℕ, 1 / ((k + 1 : ℝ) ^ 2) := by
  rw [sum_Icc_one_eq_sum_range_succ]
  have hcongr : ∑ k ∈ Finset.range N, (1 / ((k + 1 : ℕ) : ℝ)) ^ 2 =
      ∑ k ∈ Finset.range N, 1 / ((k + 1 : ℝ) ^ 2) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_div_pow]
    push_cast
    rfl
  rw [hcongr]
  exact summable_inv_nat_succ_sq.sum_le_tsum (Finset.range N) fun k _ ↦ by positivity

private theorem tendsto_harmonic_Icc {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {g : ℕ → E} (hg : Orthonormal ℝ g) :
    ∃ lim : E,
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) • g n) atTop (𝓝 lim) := by
  let u : ℕ → E := fun n ↦ if n = 0 then 0 else (1 / (n : ℝ)) • g n
  have horth : Pairwise fun m n ↦ ⟪u m, u n⟫_ℝ = 0 := by
    intro m n hmn
    simp only [u]
    split_ifs
    · simp
    · simp
    · simp
    · simp [inner_smul_left, inner_smul_right, hg.2 hmn]
  have hsq : Summable fun n ↦ ‖u n‖ ^ 2 := by
    have hp : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2 :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hp
    by_cases hn : n = 0
    · subst hn; simp [u]
    · simp only [u, hn, ↓reduceIte, norm_smul, Real.norm_eq_abs, hg.1 n, mul_one, sq_abs,
        one_div_pow]
      exact le_rfl
  have hu_summ : Summable u := summable_of_pairwise_orth_norm_sq horth hsq
  refine ⟨∑' n, u n, ?_⟩
  have ht := hu_summ.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  refine ht.congr fun N ↦ ?_
  symm
  exact sum_Icc_one_eq_sum_range_zero (fun n ↦ (1 / (n : ℝ)) • g n) N

/-- **Convergence of `T_partial` and its Tensor Image (`Appendix.tex` lines 21–22)**: for every
orthonormal sequence $\{e_n\}$ in a complete real Hilbert space $\mathcal{H}$, the sequence
$T_N = \sum_{n=1}^N \frac{1}{n}(e_n, e_n)$ converges in $\mathcal{H} \times \mathcal{H}$, its
tensor image $\otimes(T_N)$ converges in $\mathcal{H} \widehat{\otimes} \mathcal{H}$, and
$\|\otimes(T_N)\|_{\mathcal{H} \widehat{\otimes} \mathcal{H}} \le \sum_{k=0}^\infty
\frac{1}{(k + 1)^2}$ for all $N$. -/
theorem tendsto_T_partial [CompleteSpace H] {e : ℕ → H} (he : Orthonormal ℝ e) :
    (∃ T_lim : H × H, Tendsto (T_partial e) atTop (𝓝 T_lim) ∧
      Tendsto (fun N ↦ HilbertTensor.tmul ℝ (T_partial e N).1 (T_partial e N).2)
        atTop (𝓝 (HilbertTensor.tmul ℝ T_lim.1 T_lim.2))) ∧
    ∀ N : ℕ,
      ‖HilbertTensor.tmul ℝ (T_partial e N).1 (T_partial e N).2‖ ≤
        ∑' k : ℕ, 1 / ((k + 1 : ℝ) ^ 2) := by
  have hT_eq : ∀ N, T_partial e N =
      (∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) • e n,
       ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) • e n) := fun N ↦ by
    rw [T_partial_def]
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  obtain ⟨t_lim, ht_lim⟩ := tendsto_harmonic_Icc he
  refine ⟨⟨(t_lim, t_lim), ?_, ?_⟩, fun N ↦ ?_⟩
  · refine (ht_lim.prodMk_nhds ht_lim).congr fun N ↦ (hT_eq N).symm
  · have ht_prod : Tendsto (T_partial e) atTop (𝓝 (t_lim, t_lim)) :=
      (ht_lim.prodMk_nhds ht_lim).congr fun N ↦ (hT_eq N).symm
    exact (continuous_tmul_hilbertTensor.tendsto (t_lim, t_lim)).comp ht_prod
  · rw [hT_eq N, HilbertTensor.norm_tmul, ← sq]
    have horth_term : Pairwise fun m n : ℕ ↦
        ⟪(1 / (m : ℝ)) • e m, (1 / (n : ℝ)) • e n⟫_ℝ = 0 := fun m n hmn ↦ by
      simp [inner_smul_left, inner_smul_right, he.2 hmn]
    rw [norm_sum_sq_pairwise_orth horth_term (Finset.Icc 1 N)]
    have hcongr : ∑ n ∈ Finset.Icc 1 N, ‖(1 / (n : ℝ)) • e n‖ ^ 2 =
        ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) ^ 2 := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, he.1 n, mul_one, sq_abs]
    rw [hcongr]
    exact sum_Icc_inv_sq_le N

/-- Concrete $\ell^2(\mathbb{N})$ instantiation of `tendsto_T_partial` at the standard basis
$e_n = \delta_n \in \ell^2(\mathbb{N})$. -/
theorem T_partial_l2_converges :
    let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n 1
    Orthonormal ℝ e ∧
      (∃ T_lim : lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2,
        Tendsto (T_partial e) atTop (𝓝 T_lim) ∧
        Tendsto (fun N ↦ HilbertTensor.tmul ℝ (T_partial e N).1 (T_partial e N).2)
          atTop (𝓝 (HilbertTensor.tmul ℝ T_lim.1 T_lim.2))) ∧
      ∀ N : ℕ,
        ‖HilbertTensor.tmul ℝ (T_partial e N).1 (T_partial e N).2‖ ≤
          ∑' k : ℕ, 1 / ((k + 1 : ℝ) ^ 2) := by
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n 1
  have he : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro m n
    by_cases hmn : m = n
    · subst hmn
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), real_inner_self_eq_norm_sq]
      simp [e, lp.norm_single zero_lt_two]
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hmn h), lp.inner_eq_tsum]
      have hzero : ∀ k : ℕ, ⟪e m k, e n k⟫_ℝ = 0 := fun k ↦ by
        simp only [e, lp.single_apply, RCLike.inner_apply, conj_trivial]
        by_cases hkm : k = m
        · subst hkm
          have hkn : k ≠ n := hmn
          simp [Pi.single_eq_of_ne hkn]
        · simp [Pi.single_eq_of_ne hkm]
      simp_rw [hzero]
      exact tsum_zero
  exact ⟨he, tendsto_T_partial he⟩

/-- Convergence in $\mathcal{H} \widehat{\otimes} \mathcal{H}$ of Garrett's diagonal tensor series
$S_N = \sum_{n=1}^N \frac{1}{n} e_n \otimes e_n$ (`Appendix.tex` line 24). -/
theorem tendsto_S_compl {e : ℕ → H} (he : Orthonormal ℝ e) :
    ∃ S_lim : HilbertTensor ℝ H H, Tendsto (S_compl e) atTop (𝓝 S_lim) := by
  have he_tmul : Orthonormal ℝ (fun n ↦ HilbertTensor.tmul ℝ (e n) (e n)) := by
    rw [orthonormal_iff_ite]
    intro m n
    rw [HilbertTensor.inner_tmul, (orthonormal_iff_ite.mp he) m n]
    split_ifs <;> simp
  exact tendsto_harmonic_Icc he_tmul

/-- Uniform pre-Hilbert norm bound $\|S_N\|_{\mathcal{H} \otimes \mathcal{H}}^2 \le
\sum_{k=0}^\infty \frac{1}{(k + 1)^2}$ on the algebraic diagonal tensor sums `S_alg`. -/
theorem norm_S_alg_sq_le {e : ℕ → H} (he : Orthonormal ℝ e) (N : ℕ) :
    ‖S_alg e N‖ ^ 2 ≤ ∑' k : ℕ, 1 / ((k + 1 : ℝ) ^ 2) := by
  rw [S_alg_def]
  have horth_term : Pairwise fun m n : ℕ ↦
      ⟪(1 / (m : ℝ)) • (e m ⊗ₜ[ℝ] e m), (1 / (n : ℝ)) • (e n ⊗ₜ[ℝ] e n)⟫_ℝ = 0 :=
    fun m n hmn ↦ by
      simp [inner_smul_left, inner_smul_right, TensorProduct.inner_tmul, he.2 hmn]
  rw [norm_sum_sq_pairwise_orth horth_term (Finset.Icc 1 N)]
  have hcongr : ∑ n ∈ Finset.Icc 1 N, ‖(1 / (n : ℝ)) • (e n ⊗ₜ[ℝ] e n)‖ ^ 2 =
      ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) ^ 2 := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have htmul_norm : ‖(e n ⊗ₜ[ℝ] e n : H ⊗[ℝ] H)‖ = 1 := by
      have hsq : ‖(e n ⊗ₜ[ℝ] e n : H ⊗[ℝ] H)‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, TensorProduct.inner_tmul,
          real_inner_self_eq_norm_sq, he.1 n]
        norm_num
      nlinarith [norm_nonneg (e n ⊗ₜ[ℝ] e n : H ⊗[ℝ] H)]
    rw [norm_smul, Real.norm_eq_abs, htmul_norm, mul_one, sq_abs]
  rw [hcongr]
  exact sum_Icc_inv_sq_le N

/-- Evaluation of $\varphi(S_N) = \sum_{n=1}^N \frac{1}{n}$ on any orthonormal sequence. -/
theorem innerTensorLift_S_alg {e : ℕ → H} (he : Orthonormal ℝ e) (N : ℕ) :
    innerTensorLift H (S_alg e N) = ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) := by
  rw [S_alg_def, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_smul, innerTensorLift_tmul, real_inner_self_eq_norm_sq, he.1 n, one_pow, smul_eq_mul,
    mul_one]

/-- Divergence $\lim_{N \to \infty} \varphi(S_N) = \sum_{n=1}^\infty \frac{1}{n} = +\infty$. -/
theorem tendsto_innerTensorLift_S_alg_atTop {e : ℕ → H} (he : Orthonormal ℝ e) :
    Tendsto (fun N ↦ innerTensorLift H (S_alg e N)) atTop atTop := by
  refine Real.tendsto_sum_range_one_div_nat_succ_atTop.congr fun N ↦ ?_
  rw [innerTensorLift_S_alg he N, sum_Icc_one_eq_sum_range_succ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  push_cast
  rfl

private theorem exists_orthonormal_nat_of_not_finiteDimensional
    (hinf : ¬ FiniteDimensional ℝ H) :
    ∃ e : ℕ → H, Orthonormal ℝ e := by
  let b := Module.Basis.ofVectorSpace ℝ H
  have hnot_fin : ¬ Finite (Module.Basis.ofVectorSpaceIndex ℝ H) := fun hfin ↦
    hinf (Module.Finite.of_basis b)
  have : Infinite (Module.Basis.ofVectorSpaceIndex ℝ H) := not_finite_iff_infinite.mp hnot_fin
  let ι := Infinite.natEmbedding (Module.Basis.ofVectorSpaceIndex ℝ H)
  have hli : LinearIndependent ℝ (fun n : ℕ ↦ b (ι n)) :=
    b.linearIndependent.comp ι ι.injective
  exact ⟨InnerProductSpace.gramSchmidtNormed ℝ (fun n : ℕ ↦ b (ι n)),
    InnerProductSpace.gramSchmidtNormed_orthonormal hli⟩

/-- **Discontinuity of `innerTensorLift` (`Appendix.tex` lines 19–20 & 24)**: on every
infinite-dimensional real inner product space $\mathcal{H}$, the algebraic inner-product lift
$\varphi : \mathcal{H} \otimes_{\mathbb{R}} \mathcal{H} \to \mathbb{R}$ is discontinuous. -/
theorem not_continuous_innerTensorLift (hinf : ¬ FiniteDimensional ℝ H) :
    ¬ Continuous (innerTensorLift H) := by
  intro hc
  obtain ⟨e, he⟩ := exists_orthonormal_nat_of_not_finiteDimensional hinf
  have hc0 : Tendsto (innerTensorLift H) (𝓝 0) (𝓝 0) := by
    simpa using hc.tendsto 0
  obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.tendsto_nhds_nhds.mp hc0) 1 zero_lt_one
  let B : ℝ := Real.sqrt (∑' k : ℕ, 1 / ((k + 1 : ℝ) ^ 2))
  have hB_nonneg : 0 ≤ B := Real.sqrt_nonneg _
  have hnorm_le : ∀ N, ‖S_alg e N‖ ≤ B := fun N ↦ by
    rw [← Real.sqrt_sq (norm_nonneg (S_alg e N))]
    exact Real.sqrt_le_sqrt (norm_S_alg_sq_le he N)
  let c : ℝ := δ / (2 * (B + 1))
  have hc_pos : 0 < c := div_pos hδ_pos (by linarith)
  have hsmall : ∀ N, ‖c • S_alg e N‖ < δ := fun N ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
    have hle : c * ‖S_alg e N‖ ≤ c * B := mul_le_mul_of_nonneg_left (hnorm_le N) hc_pos.le
    have hlt : c * B < δ := by
      dsimp [c]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    exact hle.trans_lt hlt
  have hbdd : ∀ N, innerTensorLift H (S_alg e N) < 1 / c := fun N ↦ by
    have hdist : dist (innerTensorLift H (c • S_alg e N)) 0 < 1 := by
      apply hδ
      simpa using hsmall N
    rw [Real.dist_eq, sub_zero, map_smul, smul_eq_mul, abs_mul, abs_of_pos hc_pos] at hdist
    have hmul_lt : c * innerTensorLift H (S_alg e N) < 1 :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) hc_pos.le).trans_lt hdist
    rwa [lt_div_iff₀' hc_pos]
  have ht := tendsto_innerTensorLift_S_alg_atTop he
  obtain ⟨N, hN⟩ := ((tendsto_atTop.mp ht) (1 / c)).exists
  exact (not_le_of_gt (hbdd N)) hN

/-- **Failure of the Categorical Universal Property for Completed Hilbert Tensor Products
(`Appendix.tex` lines 6–24)**: on every infinite-dimensional real inner product space
$\mathcal{H}$, although the inner product $(u, v) \mapsto \langle u, v \rangle_{\mathcal{H}}$ is
continuous on $\mathcal{H} \times \mathcal{H}$, there is no continuous linear map
$\varphi : \mathcal{H} \widehat{\otimes} \mathcal{H} \to_L \mathbb{R}$ satisfying
$\varphi(u \otimes v) = \langle u, v \rangle_{\mathcal{H}}$ for all $u, v \in \mathcal{H}$. -/
theorem no_continuousLinearMap_factoring_inner (hinf : ¬ FiniteDimensional ℝ H) :
    Continuous (fun p : H × H ↦ ⟪p.1, p.2⟫_ℝ) ∧
      ¬ ∃ φ : HilbertTensor ℝ H H →L[ℝ] ℝ,
        ∀ u v : H, φ (HilbertTensor.tmul ℝ u v) = ⟪u, v⟫_ℝ := by
  refine ⟨continuous_inner, ?_⟩
  rintro ⟨φ, hφ⟩
  obtain ⟨e, he⟩ := exists_orthonormal_nat_of_not_finiteDimensional hinf
  obtain ⟨S_lim, hS_lim⟩ := tendsto_S_compl he
  have hconv : Tendsto (fun N ↦ φ (S_compl e N)) atTop (𝓝 (φ S_lim)) :=
    (φ.continuous.tendsto S_lim).comp hS_lim
  have heq : (fun N ↦ φ (S_compl e N)) = fun N ↦ innerTensorLift H (S_alg e N) := by
    ext N
    rw [S_compl_def, map_sum, innerTensorLift_S_alg he N]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_smul, hφ (e n) (e n), real_inner_self_eq_norm_sq, he.1 n, one_pow, smul_eq_mul,
      mul_one]
  rw [heq] at hconv
  exact not_tendsto_nhds_of_tendsto_atTop (tendsto_innerTensorLift_S_alg_atTop he) (φ S_lim) hconv

end CategoricalTensorProduct

end Papers.arxiv_2604_12042
