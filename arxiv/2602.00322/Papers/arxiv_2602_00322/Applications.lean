module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Alejandro Villegas Acuña,
   "Bourgain-Morrey sequence spaces: structural properties, relations to classical $\ell^{p}$
   spaces and duality", arXiv:2602.00322, https://arxiv.org/abs/2602.00322. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00322.Conv
public import Papers.arxiv_2602_00322.Duality
public import TauCeti.Analysis.Normed.Operator.Compact.Adjoint

import Mathlib.Analysis.Normed.Lp.lpSpace
import TauCeti.Analysis.Normed.Module.Dual.Functoriality

/-!
# Discrete Bourgain–Morrey Spaces: Operator Theory, Adjoints, and Compactness

This module formalizes Subsections 7.1, 7.2, and 7.3 of Villegas Acuña (`arXiv:2602.00322v2`)
under standard Lean axioms:

* **Subsection 7.1 (Basic operator structure — Proposition: Canonical basis)**:
  - Bounded coordinate multipliers `mulBoundedSeq` for bounded sequences on $\mathbb{Z}$
    (`norm_mulBoundedSeq_le`), $1$-unconditionality (`norm_mulBoundedSeq_le_one`,
    `norm_mulBoundedSeq_apply_le_one`), and isometric sign invariance
    (`norm_mulBoundedSeq_apply_of_abs_eq_one`).
  - Symmetric partial sum projections `partialSumProj` (`partialSumProj_apply`,
    `norm_partialSumProj_le_one`, `norm_partialSumProj_eq_one`,
    `partialSumProj_eq_sum_unitVec`), norm convergence `tendsto_partialSumProj`,
    unconditional Schauder expansion `hasSum_smul_unitVec`, and coefficient uniqueness
    `eq_of_hasSum_smul_unitVec`.
* **Subsection 7.2 (Convolution and multiplication operators)**:
  - Bounded convolution operators `convOp` on `BourgainMorreySeq p q r` (`convOp_lpOneConv`,
    `convOp_single_zero`, `norm_convOp_le`, `centeredNorm_convOp_le`, `norm_convOp_le_self`).
  - Concrete smoothing kernels `twoPointAvgKernel` ($\frac{1}{2}(e_{-1} + e_1)$, norm $1$) and
    `threePointBoxKernel` ($\mathbf{1}_{\{-1, 0, 1\}}$, norm $3$) and their smoothing operators.
  - Diagonal multiplication operators `mulOp` for $a \in \ell^\infty(\mathbb{Z})$
    (`mulOp_apply`, `norm_mulOp_le`, `norm_mulOp_eq`, `mulOp_mul`, `mulOp_one`).
* **Subsection 7.3 (Duality and adjoints)**:
  - Block-space adjoint `blockAdjoint` induced by `dualEquivBlockSpace` and
    `ContinuousLinearMap.precomp` (`pairing_blockAdjoint`, `norm_blockAdjoint_eq`), and
    Schauder's compactness equivalence `isCompactOperator_blockAdjoint_iff`.
  - Finite-support kernel truncation `truncKernel` (`tendsto_truncKernel`,
    `norm_convOp_sub_truncKernel_le`, `tendsto_convOp_truncKernel`) and non-compactness of every
    nonzero convolution operator (`not_isCompactOperator_convOp_of_ne_zero`).

## Main declarations

* `Papers.arxiv_2602_00322.mulBoundedSeq`, `Papers.arxiv_2602_00322.norm_mulBoundedSeq_le`,
  `Papers.arxiv_2602_00322.norm_mulBoundedSeq_le_one`,
  `Papers.arxiv_2602_00322.partialSumProj`,
  `Papers.arxiv_2602_00322.norm_partialSumProj_le_one`,
  `Papers.arxiv_2602_00322.norm_partialSumProj_eq_one`,
  `Papers.arxiv_2602_00322.tendsto_partialSumProj`,
  `Papers.arxiv_2602_00322.hasSum_smul_unitVec`,
  `Papers.arxiv_2602_00322.eq_of_hasSum_smul_unitVec`.
* `Papers.arxiv_2602_00322.convOp`, `Papers.arxiv_2602_00322.convOp_lpOneConv`,
  `Papers.arxiv_2602_00322.convOp_single_zero`, `Papers.arxiv_2602_00322.norm_convOp_le`,
  `Papers.arxiv_2602_00322.centeredNorm_convOp_le`,
  `Papers.arxiv_2602_00322.norm_convOp_le_self`,
  `Papers.arxiv_2602_00322.twoPointAvgKernel`, `Papers.arxiv_2602_00322.threePointBoxKernel`,
  `Papers.arxiv_2602_00322.mulOp`, `Papers.arxiv_2602_00322.norm_mulOp_le`,
  `Papers.arxiv_2602_00322.norm_mulOp_eq`.
* `Papers.arxiv_2602_00322.blockAdjoint`, `Papers.arxiv_2602_00322.pairing_blockAdjoint`,
  `Papers.arxiv_2602_00322.norm_blockAdjoint_eq`,
  `Papers.arxiv_2602_00322.isCompactOperator_blockAdjoint_iff`,
  `Papers.arxiv_2602_00322.truncKernel`, `Papers.arxiv_2602_00322.tendsto_truncKernel`,
  `Papers.arxiv_2602_00322.tendsto_convOp_truncKernel`,
  `Papers.arxiv_2602_00322.not_isCompactOperator_convOp_of_ne_zero`.

## Source correspondence

* Section 7.1 (Proposition 7.1): `mulBoundedSeq`, `norm_mulBoundedSeq_le_one`,
  `partialSumProj`, `norm_partialSumProj_le_one`, `hasSum_smul_unitVec`,
  `eq_of_hasSum_smul_unitVec`, `canonicalBasis_unconditional_schauder`.
* Section 7.2 (Proposition 7.3, Remark 7.4, Proposition 7.5): `convOp`, `convOp_lpOneConv`,
  `norm_convOp_le`, `centeredNorm_convOp_le`, `norm_convOp_le_self`, `twoPointAvgKernel`,
  `threePointBoxKernel`, `mulOp`, `norm_mulOp_le`, `norm_mulOp_eq`.
* Section 7.3 (Duality and adjoints): `blockAdjoint`, `pairing_blockAdjoint`,
  `norm_blockAdjoint_eq`, `isCompactOperator_blockAdjoint_iff`, `truncKernel`,
  `tendsto_truncKernel`, `norm_convOp_sub_truncKernel_le`, `tendsto_convOp_truncKernel`,
  `not_isCompactOperator_convOp_of_ne_zero`.
-/

public noncomputable section

open Filter Function Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2602_00322

/-! ### Section 7.1: Basic operator structure — Canonical unconditional Schauder basis -/

section CanonicalBasis

variable {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]

omit [Fact (1 ≤ r)] in
private theorem memBourgainMorrey_mul_of_bounded {M : ℝ} (a : ℤ → ℝ)
    (ha : ∀ n : ℤ, |a n| ≤ M) (x : BourgainMorreySeq p q r) :
    MemBourgainMorrey p q r (fun n : ℤ ↦ a n * x n) := by
  refine (x.mem.smul M).of_abs_le fun n ↦ ?_
  have hM : 0 ≤ M := (abs_nonneg (a 0)).trans (ha 0)
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hM]
  exact mul_le_mul_of_nonneg_right (ha n) (abs_nonneg (x n))

private theorem norm_mul_le_of_bounded {M : ℝ} (a : ℤ → ℝ)
    (ha : ∀ n : ℤ, |a n| ≤ M) (x : BourgainMorreySeq p q r) :
    ‖(⟨fun n : ℤ ↦ a n * x n, memBourgainMorrey_mul_of_bounded a ha x⟩ :
        BourgainMorreySeq p q r)‖ ≤ M * ‖x‖ := by
  have hM : 0 ≤ M := (abs_nonneg (a 0)).trans (ha 0)
  have hle :
      ‖(⟨fun n : ℤ ↦ a n * x n, memBourgainMorrey_mul_of_bounded a ha x⟩ :
          BourgainMorreySeq p q r)‖ ≤ ‖M • x‖ := by
    refine BourgainMorreySeq.norm_le_of_abs_le fun n ↦ ?_
    simp only [BourgainMorreySeq.mk_apply, BourgainMorreySeq.smul_apply, abs_mul,
      abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right (ha n) (abs_nonneg (x n))
  refine hle.trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hM]

/-- Bounded coordinatewise multiplier operator $x \mapsto (a_n x_n)_{n \in \mathbb{Z}}$ on
`BourgainMorreySeq p q r` for any bounded sequence $a : \mathbb{Z} \to \mathbb{R}$ with
$|a_n| \le M$. -/
def mulBoundedSeq {M : ℝ} (a : ℤ → ℝ) (ha : ∀ n : ℤ, |a n| ≤ M) :
    BourgainMorreySeq p q r →L[ℝ] BourgainMorreySeq p q r :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n : ℤ ↦ a n * x n, memBourgainMorrey_mul_of_bounded a ha x⟩
      map_add' := fun x y ↦ by ext n; simp [mul_add]
      map_smul' := fun c x ↦ by ext n; simp; ring }
    M
    (norm_mul_le_of_bounded a ha)

/-- Coordinate evaluation of `mulBoundedSeq`. -/
@[simp, grind =]
theorem mulBoundedSeq_apply {M : ℝ} (a : ℤ → ℝ) (ha : ∀ n : ℤ, |a n| ≤ M)
    (x : BourgainMorreySeq p q r) (n : ℤ) :
    mulBoundedSeq a ha x n = a n * x n := by
  simp only [mulBoundedSeq, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    BourgainMorreySeq.mk_apply]

/-- Operator norm bound `‖mulBoundedSeq a ha‖ ≤ M`. -/
theorem norm_mulBoundedSeq_le {M : ℝ} (a : ℤ → ℝ) (ha : ∀ n : ℤ, |a n| ≤ M) :
    ‖mulBoundedSeq (p := p) (q := q) (r := r) a ha‖ ≤ M :=
  LinearMap.mkContinuous_norm_le _ ((abs_nonneg (a 0)).trans (ha 0)) _

/-- Pointwise norm bound `‖mulBoundedSeq a ha x‖ ≤ M * ‖x‖`. -/
theorem norm_mulBoundedSeq_apply_le {M : ℝ} (a : ℤ → ℝ) (ha : ∀ n : ℤ, |a n| ≤ M)
    (x : BourgainMorreySeq p q r) :
    ‖mulBoundedSeq a ha x‖ ≤ M * ‖x‖ :=
  norm_mul_le_of_bounded a ha x

/-- **$1$-Unconditionality (operator norm)**: any coordinatewise multiplier $a : \mathbb{Z} \to
\mathbb{R}$ with $|a_n| \le 1$ defines a contraction on $\ell^p_{q, r}(\mathbb{Z})$. -/
theorem norm_mulBoundedSeq_le_one (a : ℤ → ℝ) (ha : ∀ n : ℤ, |a n| ≤ 1) :
    ‖mulBoundedSeq (p := p) (q := q) (r := r) a ha‖ ≤ 1 :=
  norm_mulBoundedSeq_le a ha

/-- **$1$-Unconditionality (vector norm)**: `‖(a_n x_n)‖ ≤ ‖x‖` whenever $|a_n| \le 1$. -/
theorem norm_mulBoundedSeq_apply_le_one (a : ℤ → ℝ) (ha : ∀ n : ℤ, |a n| ≤ 1)
    (x : BourgainMorreySeq p q r) :
    ‖mulBoundedSeq a ha x‖ ≤ ‖x‖ := by
  simpa only [one_mul] using norm_mulBoundedSeq_apply_le a ha x

/-- **Isometric sign invariance**: multiplying coordinates by $\varepsilon_n \in \{\pm 1\}$
preserves the $\ell^p_{q, r}$-norm identically. -/
theorem norm_mulBoundedSeq_apply_of_abs_eq_one (a : ℤ → ℝ) (ha : ∀ n : ℤ, |a n| = 1)
    (x : BourgainMorreySeq p q r) :
    ‖mulBoundedSeq a (fun n ↦ (ha n).le) x‖ = ‖x‖ := by
  refine le_antisymm (norm_mulBoundedSeq_apply_le_one a (fun n ↦ (ha n).le) x) ?_
  refine BourgainMorreySeq.norm_le_of_abs_le fun n ↦ ?_
  rw [mulBoundedSeq_apply, abs_mul, ha n, one_mul]

/-- $1$-Unconditionality on finite linear combinations of canonical unit vectors:
$\|\sum_{n \in s} \varepsilon_n c_n e^n\| \le \|\sum_{n \in s} c_n e^n\|$ whenever
$|\varepsilon_n| \le 1$ for all $n \in s$. -/
theorem norm_sum_smul_unitVec_le (hpq : p < q) (s : Finset ℤ) (ε c : ℤ → ℝ)
    (hε : ∀ n ∈ s, |ε n| ≤ 1) :
    ‖∑ n ∈ s, (ε n * c n) • BourgainMorreySeq.unitVec (p := p) (q := q) (r := r) hpq n‖ ≤
      ‖∑ n ∈ s, c n • BourgainMorreySeq.unitVec (p := p) (q := q) (r := r) hpq n‖ := by
  classical
  let a : ℤ → ℝ := fun n ↦ if n ∈ s then ε n else 0
  have ha : ∀ n : ℤ, |a n| ≤ 1 := fun n ↦ by
    dsimp [a]; split_ifs with hn
    · exact hε n hn
    · simp
  let x : BourgainMorreySeq p q r :=
    ∑ n ∈ s, c n • BourgainMorreySeq.unitVec (p := p) (q := q) (r := r) hpq n
  have heq :
      (∑ n ∈ s, (ε n * c n) • BourgainMorreySeq.unitVec (p := p) (q := q) (r := r) hpq n) =
        mulBoundedSeq a ha x := by
    ext k
    change (∑ n ∈ s, (ε n * c n) • BourgainMorreySeq.unitVec (p := p) (q := q) (r := r) hpq n) k =
      mulBoundedSeq a ha x k
    rw [BourgainMorreySeq.sum_apply, mulBoundedSeq_apply, BourgainMorreySeq.sum_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [BourgainMorreySeq.smul_apply, BourgainMorreySeq.smul_apply,
      BourgainMorreySeq.unitVec_apply]
    dsimp [a]
    split_ifs with hkn hks
    · subst hkn; ring
    · subst hkn; exact absurd hn hks
    · simp
    · simp
  rw [heq]
  exact norm_mulBoundedSeq_apply_le_one a ha x

/-- Symmetric partial sum projection $P_N(x) = \sum_{|n| \le N} x_n e_n$ on
`BourgainMorreySeq p q r` (Subsection 7.1). -/
def partialSumProj (N : ℕ) : BourgainMorreySeq p q r →L[ℝ] BourgainMorreySeq p q r :=
  BourgainMorreySeq.finsetProj (centeredInterval 0 N)

/-- Definitional unfolding of `partialSumProj`. -/
theorem partialSumProj_def (N : ℕ) :
    partialSumProj (p := p) (q := q) (r := r) N =
      BourgainMorreySeq.finsetProj (centeredInterval 0 N) := by
  simp only [partialSumProj]

/-- Coordinate formula for `partialSumProj N x`: keeps coordinates with $|l| \le N$ and zeroes
all others. -/
@[simp, grind =]
theorem partialSumProj_apply (N : ℕ) (x : BourgainMorreySeq p q r) (l : ℤ) :
    partialSumProj N x l = if |l| ≤ (N : ℤ) then x l else 0 := by
  simp only [partialSumProj_def, BourgainMorreySeq.finsetProj_apply, mem_centeredInterval,
    zero_sub, zero_add, ← abs_le]

/-- Operator norm bound `‖partialSumProj N‖ ≤ 1` for every $N \in \mathbb{N}$ (Subsection 7.1). -/
theorem norm_partialSumProj_le_one (N : ℕ) :
    ‖partialSumProj (p := p) (q := q) (r := r) N‖ ≤ 1 := by
  rw [partialSumProj_def]
  exact BourgainMorreySeq.norm_finsetProj_le (centeredInterval 0 N)

/-- Exact operator norm `‖partialSumProj N‖ = 1` for every $N \in \mathbb{N}$ when $p < q$. -/
theorem norm_partialSumProj_eq_one (hpq : p < q) (N : ℕ) :
    ‖partialSumProj (p := p) (q := q) (r := r) N‖ = 1 := by
  refine le_antisymm (norm_partialSumProj_le_one N) ?_
  let u : BourgainMorreySeq p q r := BourgainMorreySeq.unitVec hpq 0
  have hu_pos : 0 < ‖u‖ := BourgainMorreySeq.norm_unitVec_pos hpq 0
  have hfix : partialSumProj N u = u := by
    ext l
    change partialSumProj N u l = u l
    rw [partialSumProj_apply]
    simp only [u, BourgainMorreySeq.unitVec_apply]
    split_ifs with hl h0 h0'
    · rfl
    · rfl
    · subst h0'; exfalso; exact hl (by simp)
    · rfl
  have hle : ‖u‖ ≤ ‖partialSumProj (p := p) (q := q) (r := r) N‖ * ‖u‖ := by
    simpa only [hfix] using (partialSumProj (p := p) (q := q) (r := r) N).le_opNorm u
  nlinarith

/-- Expansion $P_N(x) = \sum_{|n| \le N} x_n e_n$ in terms of the canonical unit vectors. -/
theorem partialSumProj_eq_sum_unitVec (hpq : p < q) (N : ℕ) (x : BourgainMorreySeq p q r) :
    partialSumProj N x =
      ∑ n ∈ centeredInterval 0 N, x n • BourgainMorreySeq.unitVec hpq n := by
  rw [partialSumProj_def]
  exact BourgainMorreySeq.finsetProj_eq_sum_unitVec hpq (centeredInterval 0 N) x

/-- Convergence of symmetric partial sum projections $P_N(x) \to x$ as $N \to \infty$ for
$1 \le p \le \infty$ and $1 \le r < \infty$. -/
theorem tendsto_partialSumProj (hr : r ≠ ∞) (x : BourgainMorreySeq p q r) :
    Tendsto (fun N : ℕ ↦ partialSumProj N x) atTop (𝓝 x) :=
  (BourgainMorreySeq.tendsto_symmInterval_finsetProj hr x).congr fun N ↦ by
    simp [partialSumProj_def, centeredInterval_def]

/-- Unconditional Schauder basis expansion $x = \sum_{n \in \mathbb{Z}} x_n e_n$ in
$\ell^p_{q, r}(\mathbb{Z})$ for all $1 \le p < q \le \infty$ and $1 \le r < \infty$
(Subsection 7.1, Proposition: Canonical basis). -/
theorem hasSum_smul_unitVec (hpq : p < q) (hr : r ≠ ∞) (x : BourgainMorreySeq p q r) :
    HasSum (fun n : ℤ ↦ x n • BourgainMorreySeq.unitVec hpq n) x := by
  rw [HasSum]
  have h := BourgainMorreySeq.tendsto_finsetProj hr x
  refine h.congr fun A ↦ ?_
  exact BourgainMorreySeq.finsetProj_eq_sum_unitVec hpq A x

/-- Uniqueness of coordinates in an unconditional expansion along $\{e_n\}_{n \in \mathbb{Z}}$ in
$\ell^p_{q, r}(\mathbb{Z})$ for all $1 \le p < q \le \infty$ and $1 \le r \le \infty$. -/
theorem eq_of_hasSum_smul_unitVec (hpq : p < q) {c : ℤ → ℝ} {x : BourgainMorreySeq p q r}
    (hc : HasSum (fun n : ℤ ↦ c n • BourgainMorreySeq.unitVec hpq n) x) (n : ℤ) :
    c n = x n := by
  have heval := hc.map (BourgainMorreySeq.evalCLM (p := p) (q := q) (r := r) n)
    (BourgainMorreySeq.evalCLM (p := p) (q := q) (r := r) n).continuous
  have hterm :
      (fun m : ℤ ↦
        BourgainMorreySeq.evalCLM (p := p) (q := q) (r := r) n
          (c m • BourgainMorreySeq.unitVec hpq m)) =
      fun m : ℤ ↦ if m = n then c n else 0 := by
    ext m
    rw [BourgainMorreySeq.evalCLM_apply, BourgainMorreySeq.smul_apply,
      BourgainMorreySeq.unitVec_apply, mul_ite, mul_one, mul_zero]
    by_cases hmn : m = n
    · simp [hmn]
    · simp [hmn, Ne.symm hmn]
  change HasSum
    (fun m : ℤ ↦
      BourgainMorreySeq.evalCLM (p := p) (q := q) (r := r) n
        (c m • BourgainMorreySeq.unitVec hpq m)) (x n)
    at heval
  rw [hterm] at heval
  exact (hasSum_ite_eq n (c n)).unique heval

/-- **Proposition (Canonical basis, Subsection 7.1)**: for $1 \le p < q \le \infty$ and
$1 \le r < \infty$, $\{e_n\}_{n \in \mathbb{Z}}$ is a $1$-unconditional Schauder basis of
$\ell^p_{q, r}(\mathbb{Z})$ with $\|P_N\|_{\mathcal{L}(\ell^p_{q, r})} \le 1$ for all $N$. -/
theorem canonicalBasis_unconditional_schauder (hpq : p < q) (hr : r ≠ ∞) :
    (∀ (a : ℤ → ℝ) (ha : ∀ n : ℤ, |a n| ≤ 1),
        ‖mulBoundedSeq (p := p) (q := q) (r := r) a ha‖ ≤ 1) ∧
      (∀ N : ℕ, ‖partialSumProj (p := p) (q := q) (r := r) N‖ ≤ 1) ∧
      (∀ x : BourgainMorreySeq p q r,
        HasSum (fun n : ℤ ↦ x n • BourgainMorreySeq.unitVec hpq n) x) ∧
      (∀ {c : ℤ → ℝ} {x : BourgainMorreySeq p q r},
        HasSum (fun n : ℤ ↦ c n • BourgainMorreySeq.unitVec hpq n) x → ∀ n : ℤ, c n = x n) :=
  ⟨fun a ha ↦ norm_mulBoundedSeq_le_one a ha,
    fun N ↦ norm_partialSumProj_le_one N,
    fun x ↦ hasSum_smul_unitVec hpq hr x,
    fun hc n ↦ eq_of_hasSum_smul_unitVec hpq hc n⟩

end CanonicalBasis

/-! ### Section 7.2: Convolution and multiplication operators -/

section ConvolutionAndMultiplication

variable {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]

/-- Bounded convolution operator $T_k(x) = k * x = x * k$ on `BourgainMorreySeq p q r` for an
$\ell^1(\mathbb{Z})$ kernel $k$ (Subsections 7.2–7.4). -/
def convOp (hpq : p ≤ q) (hp : p ≠ ∞) (k : lp (fun _ : ℤ ↦ ℝ) 1) :
    BourgainMorreySeq p q r →L[ℝ] BourgainMorreySeq p q r :=
  BourgainMorreySeq.convCLM hpq hp k

/-- Definitional unfolding of `convOp` as `BourgainMorreySeq.convCLM`. -/
theorem convOp_def (hpq : p ≤ q) (hp : p ≠ ∞) (k : lp (fun _ : ℤ ↦ ℝ) 1) :
    convOp (p := p) (q := q) (r := r) hpq hp k = BourgainMorreySeq.convCLM hpq hp k := by
  simp only [convOp]

/-- Coordinate evaluation formula `(convOp hpq hp k x) n = ∑' m : ℤ, x (n - m) * k m`. -/
@[simp, grind =]
theorem convOp_apply (hpq : p ≤ q) (hp : p ≠ ∞) (k : lp (fun _ : ℤ ↦ ℝ) 1)
    (x : BourgainMorreySeq p q r) (n : ℤ) :
    convOp hpq hp k x n = ∑' m : ℤ, x (n - m) * k m := by
  rw [convOp_def, BourgainMorreySeq.convCLM_apply, BourgainMorreySeq.conv_apply]

/-- Symmetric coordinate formula `(convOp hpq hp k x) n = ∑' m : ℤ, k (n - m) * x m`. -/
theorem convOp_apply_comm (hpq : p ≤ q) (hp : p ≠ ∞) (k : lp (fun _ : ℤ ↦ ℝ) 1)
    (x : BourgainMorreySeq p q r) (n : ℤ) :
    convOp hpq hp k x n = ∑' m : ℤ, k (n - m) * x m := by
  rw [convOp_apply]
  exact congr_fun (seqConv_comm ⇑x ⇑k) n

/-- Multiplicativity of $k \mapsto T_k$: $T_{k_1 * k_2} = T_{k_1} \circ T_{k_2}$. -/
theorem convOp_lpOneConv (hpq : p ≤ q) (hp : p ≠ ∞) (k₁ k₂ : lp (fun _ : ℤ ↦ ℝ) 1) :
    convOp (p := p) (q := q) (r := r) hpq hp (lpOneConv k₁ k₂) =
      (convOp hpq hp k₁).comp (convOp hpq hp k₂) := by
  simp only [convOp_def]
  exact BourgainMorreySeq.convCLM_lpOneConv hpq hp k₁ k₂

/-- Convolution with the unit point mass $\delta_0$ is the identity operator. -/
@[simp]
theorem convOp_single_zero (hpq : p ≤ q) (hp : p ≠ ∞) :
    convOp (p := p) (q := q) (r := r) hpq hp (lp.single 1 0 1) =
      ContinuousLinearMap.id ℝ (BourgainMorreySeq p q r) := by
  rw [convOp_def]
  exact BourgainMorreySeq.convCLM_single_zero hpq hp

/-- Convolution with $\delta_n$ equals the shift operator $T_n$. -/
theorem convOp_single (hpq : p ≤ q) (hp : p ≠ ∞) (n : ℤ) :
    convOp (p := p) (q := q) (r := r) hpq hp (lp.single 1 n 1) =
      BourgainMorreySeq.shift hpq hp n := by
  rw [convOp_def]
  exact BourgainMorreySeq.convCLM_single hpq hp n

/-- Additivity of $k \mapsto T_k$. -/
theorem convOp_add (hpq : p ≤ q) (hp : p ≠ ∞) (k₁ k₂ : lp (fun _ : ℤ ↦ ℝ) 1) :
    convOp (p := p) (q := q) (r := r) hpq hp (k₁ + k₂) =
      convOp hpq hp k₁ + convOp hpq hp k₂ := by
  simp only [convOp_def]
  exact BourgainMorreySeq.convCLM_add hpq hp k₁ k₂

/-- Subtractivity of $k \mapsto T_k$. -/
theorem convOp_sub (hpq : p ≤ q) (hp : p ≠ ∞) (k₁ k₂ : lp (fun _ : ℤ ↦ ℝ) 1) :
    convOp (p := p) (q := q) (r := r) hpq hp (k₁ - k₂) =
      convOp hpq hp k₁ - convOp hpq hp k₂ := by
  simp only [convOp_def]
  exact BourgainMorreySeq.convCLM_sub hpq hp k₁ k₂

/-- Scalar homogeneity of $k \mapsto T_k$. -/
theorem convOp_smul (hpq : p ≤ q) (hp : p ≠ ∞) (c : ℝ) (k : lp (fun _ : ℤ ↦ ℝ) 1) :
    convOp (p := p) (q := q) (r := r) hpq hp (c • k) = c • convOp hpq hp k := by
  simp only [convOp_def]
  exact BourgainMorreySeq.convCLM_smul hpq hp c k

/-- Zero kernel induces the zero convolution operator. -/
@[simp]
theorem convOp_zero (hpq : p ≤ q) (hp : p ≠ ∞) :
    convOp (p := p) (q := q) (r := r) hpq hp 0 = 0 := by
  rw [convOp_def]
  exact BourgainMorreySeq.convCLM_zero hpq hp

/-- Operator norm bound for `convOp` under the dyadic norm. -/
theorem norm_convOp_le (hpq : p ≤ q) (hp : p ≠ ∞) (k : lp (fun _ : ℤ ↦ ℝ) 1) :
    ‖convOp (p := p) (q := q) (r := r) hpq hp k‖ ≤
      25 * (4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal)) *
        (2 : ℝ) ^ (4 + 2 * (p⁻¹.toReal - q⁻¹.toReal)) * ‖k‖ := by
  rw [convOp_def]
  exact BourgainMorreySeq.norm_convCLM_le hpq hp k

/-- Constant-$1$ bound for `convOp` under `centeredNorm`. -/
theorem centeredNorm_convOp_le (hpq : p ≤ q) (hp : p ≠ ∞)
    (k : lp (fun _ : ℤ ↦ ℝ) 1) (x : BourgainMorreySeq p q r) :
    centeredNorm p q r (convOp hpq hp k x) ≤ ‖k‖ * centeredNorm p q r x := by
  rw [convOp_def]
  exact centeredNorm_convCLM_apply_le hpq hp k x

/-- Exact constant-$1$ operator norm bound `‖convOp hpq hp k‖ ≤ ‖k‖` when $r = p$. -/
theorem norm_convOp_le_self (hpq : p ≤ q) (hp : p ≠ ∞) (k : lp (fun _ : ℤ ↦ ℝ) 1) :
    ‖convOp (p := p) (q := q) (r := p) hpq hp k‖ ≤ ‖k‖ := by
  rw [convOp_def]
  exact BourgainMorreySeq.norm_convCLM_le_self hpq hp k

/-- Two-point symmetric averaging kernel $y = \frac{1}{2}(e_{-1} + e_1) \in \ell^1(\mathbb{Z})$
(Remark, Subsection 7.2). -/
def twoPointAvgKernel : lp (fun _ : ℤ ↦ ℝ) 1 :=
  (1 / 2 : ℝ) • (lp.single 1 (-1 : ℤ) 1 + lp.single 1 (1 : ℤ) 1)

/-- Coordinate evaluation of `twoPointAvgKernel`. -/
@[simp, grind =]
theorem twoPointAvgKernel_apply (n : ℤ) :
    twoPointAvgKernel n = if n = -1 ∨ n = 1 then 1 / 2 else 0 := by
  simp only [twoPointAvgKernel, lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, lp.single_apply, Pi.single_apply]
  split_ifs <;> norm_num <;> omega

/-- Exact $\ell^1(\mathbb{Z})$-norm `‖twoPointAvgKernel‖ = 1`. -/
theorem norm_twoPointAvgKernel : ‖twoPointAvgKernel‖ = 1 := by
  rw [lp.norm_eq_tsum_rpow (by norm_num)]
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, one_div, inv_one,
    twoPointAvgKernel_apply]
  have hsupp : ∀ n : ℤ, n ∉ ({(-1 : ℤ), 1} : Finset ℤ) →
      |(if n = -1 ∨ n = 1 then (2 : ℝ)⁻¹ else 0)| = 0 := fun n hn ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton] at hn
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn, abs_zero]
  rw [tsum_eq_sum hsupp, Finset.sum_pair (by norm_num)]
  norm_num

/-- Action of the two-point averaging operator: $(T_y x)_n = \frac{1}{2}(x_{n + 1} + x_{n - 1})$. -/
theorem convOp_twoPointAvgKernel_apply (hpq : p ≤ q) (hp : p ≠ ∞)
    (x : BourgainMorreySeq p q r) (n : ℤ) :
    convOp hpq hp twoPointAvgKernel x n = (x (n + 1) + x (n - 1)) / 2 := by
  rw [convOp_apply]
  have hsupp : ∀ m : ℤ, m ∉ ({(-1 : ℤ), 1} : Finset ℤ) →
      x (n - m) * twoPointAvgKernel m = 0 := fun m hm ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton] at hm
    rw [twoPointAvgKernel_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hm, mul_zero]
  rw [tsum_eq_sum hsupp, Finset.sum_pair (by norm_num), twoPointAvgKernel_apply,
    twoPointAvgKernel_apply]
  simp only [true_or, or_true, ↓reduceIte, sub_neg_eq_add]
  ring

/-- Three-point box averaging kernel $y = \mathbf{1}_{\{-1, 0, 1\}} \in \ell^1(\mathbb{Z})$
(Remark, Subsection 7.2). -/
def threePointBoxKernel : lp (fun _ : ℤ ↦ ℝ) 1 :=
  lp.single 1 (-1 : ℤ) 1 + lp.single 1 (0 : ℤ) 1 + lp.single 1 (1 : ℤ) 1

/-- Coordinate evaluation of `threePointBoxKernel`. -/
@[simp, grind =]
theorem threePointBoxKernel_apply (n : ℤ) :
    threePointBoxKernel n = if n ∈ ({-1, 0, 1} : Finset ℤ) then 1 else 0 := by
  simp only [threePointBoxKernel, lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_apply,
    Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> norm_num <;> omega

/-- Exact $\ell^1(\mathbb{Z})$-norm `‖threePointBoxKernel‖ = 3`. -/
theorem norm_threePointBoxKernel : ‖threePointBoxKernel‖ = 3 := by
  rw [lp.norm_eq_tsum_rpow (by norm_num)]
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, one_div, inv_one,
    threePointBoxKernel_apply]
  have hsupp : ∀ n : ℤ, n ∉ ({(-1 : ℤ), 0, 1} : Finset ℤ) →
      |(if n ∈ ({(-1 : ℤ), 0, 1} : Finset ℤ) then (1 : ℝ) else 0)| = 0 := fun n hn ↦ by
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn, abs_zero]
  rw [tsum_eq_sum hsupp, Finset.sum_insert (by decide), Finset.sum_pair (by norm_num)]
  norm_num

/-- Action of the three-point box operator: $(T_y x)_n = x_{n + 1} + x_n + x_{n - 1}$. -/
theorem convOp_threePointBoxKernel_apply (hpq : p ≤ q) (hp : p ≠ ∞)
    (x : BourgainMorreySeq p q r) (n : ℤ) :
    convOp hpq hp threePointBoxKernel x n = x (n + 1) + x n + x (n - 1) := by
  rw [convOp_apply]
  have hsupp : ∀ m : ℤ, m ∉ ({(-1 : ℤ), 0, 1} : Finset ℤ) →
      x (n - m) * threePointBoxKernel m = 0 := fun m hm ↦ by
    rw [threePointBoxKernel_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hm, mul_zero]
  rw [tsum_eq_sum hsupp, Finset.sum_insert (by decide), Finset.sum_pair (by norm_num),
    threePointBoxKernel_apply, threePointBoxKernel_apply, threePointBoxKernel_apply]
  simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceIte,
    sub_neg_eq_add, sub_zero, mul_one]
  ring

private theorem abs_apply_le_norm_lpInfty (a : lp (fun _ : ℤ ↦ ℝ) ∞) (n : ℤ) :
    |a n| ≤ ‖a‖ := by
  simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero a n

/-- Diagonal multiplication operator $M_a(x)_n = a_n x_n$ on `BourgainMorreySeq p q r` for
$a \in \ell^\infty(\mathbb{Z})$ (Proposition: Multiplication operators, Subsection 7.2). -/
def mulOp (a : lp (fun _ : ℤ ↦ ℝ) ∞) :
    BourgainMorreySeq p q r →L[ℝ] BourgainMorreySeq p q r :=
  mulBoundedSeq ⇑a (abs_apply_le_norm_lpInfty a)

/-- Coordinate evaluation formula `mulOp a x n = a n * x n`. -/
@[simp, grind =]
theorem mulOp_apply (a : lp (fun _ : ℤ ↦ ℝ) ∞) (x : BourgainMorreySeq p q r) (n : ℤ) :
    mulOp a x n = a n * x n := by
  simp only [mulOp, mulBoundedSeq_apply]

/-- Operator norm upper bound `‖mulOp a‖ ≤ ‖a‖` (Subsection 7.2). -/
theorem norm_mulOp_le (a : lp (fun _ : ℤ ↦ ℝ) ∞) :
    ‖mulOp (p := p) (q := q) (r := r) a‖ ≤ ‖a‖ := by
  simp only [mulOp]
  exact norm_mulBoundedSeq_le ⇑a (abs_apply_le_norm_lpInfty a)

/-- Exact operator norm `‖mulOp a‖ = ‖a‖` when $1 \le p < q \le \infty$. -/
theorem norm_mulOp_eq (hpq : p < q) (a : lp (fun _ : ℤ ↦ ℝ) ∞) :
    ‖mulOp (p := p) (q := q) (r := r) a‖ = ‖a‖ := by
  refine le_antisymm (norm_mulOp_le a) ?_
  refine lp.norm_le_of_forall_le (norm_nonneg _) fun n ↦ ?_
  let u : BourgainMorreySeq p q r := BourgainMorreySeq.unitVec hpq n
  have hu_pos : 0 < ‖u‖ := BourgainMorreySeq.norm_unitVec_pos hpq n
  have hact : mulOp a u = a n • u := by
    ext k
    change mulOp a u k = (a n • u) k
    rw [mulOp_apply, BourgainMorreySeq.smul_apply]
    simp only [u, BourgainMorreySeq.unitVec_apply]
    split_ifs with hkn
    · subst hkn; simp
    · simp
  have hle : ‖mulOp a u‖ ≤ ‖mulOp (p := p) (q := q) (r := r) a‖ * ‖u‖ :=
    (mulOp (p := p) (q := q) (r := r) a).le_opNorm u
  rw [hact, norm_smul] at hle
  nlinarith

/-- Multiplicativity of `mulOp`: `mulOp (a * b) = (mulOp a).comp (mulOp b)`. -/
theorem mulOp_mul (a b : lp (fun _ : ℤ ↦ ℝ) ∞) :
    mulOp (p := p) (q := q) (r := r) (a * b) =
      (mulOp a).comp (mulOp b) := by
  ext x n
  simp [mul_assoc]

/-- Identity law `mulOp 1 = id`. -/
@[simp]
theorem mulOp_one :
    mulOp (p := p) (q := q) (r := r) (1 : lp (fun _ : ℤ ↦ ℝ) ∞) =
      ContinuousLinearMap.id ℝ (BourgainMorreySeq p q r) := by
  ext x n
  simp

end ConvolutionAndMultiplication

/-! ### Section 7.3: Duality, block-space adjoints, and non-compactness of convolutions -/

section DualityAndAdjoints

variable {p q r p' q' r' : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ r)] [Fact (1 ≤ p')] [Fact (1 ≤ q')] [Fact (q' < p')] [Fact (1 ≤ r')]
  [p.HolderConjugate p'] [q.HolderConjugate q'] [r.HolderConjugate r']

/-- Adjoint operator $T^* : \mathrm{h}^{p'}_{q', r'}(\mathbb{Z}) \to
\mathrm{h}^{p'}_{q', r'}(\mathbb{Z})$ of a bounded operator $T$ on
$\ell^p_{q, r}(\mathbb{Z})$, induced via the isometric duality identification
`dualEquivBlockSpace` and `ContinuousLinearMap.precomp` (Subsection 7.3). -/
def blockAdjoint (hpq : p < q) (hp₁ : 1 < p) (hq : q ≠ ∞) (hr₁ : 1 < r) (hr : r ≠ ∞)
    (T : BourgainMorreySeq p q r →L[ℝ] BourgainMorreySeq p q r) :
    BlockSpace p' q' r' →L[ℝ] BlockSpace p' q' r' :=
  let D := dualEquivBlockSpace (p := p) (q := q) (r := r) (p' := p') (q' := q') (r' := r')
    hpq hp₁ hq hr₁ hr
  D.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.precomp ℝ T).comp D.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Pairing identity $\langle x, T^* y \rangle = \langle T x, y \rangle$ for $x \in \ell^p_{q, r}$
and $y \in \mathrm{h}^{p'}_{q', r'}$ (Subsection 7.3). -/
theorem pairing_blockAdjoint (hpq : p < q) (hp₁ : 1 < p) (hq : q ≠ ∞) (hr₁ : 1 < r) (hr : r ≠ ∞)
    (T : BourgainMorreySeq p q r →L[ℝ] BourgainMorreySeq p q r)
    (x : BourgainMorreySeq p q r) (y : BlockSpace p' q' r') :
    (∑' n : ℤ, x n * blockAdjoint (p := p) (q := q) (r := r) (p' := p') (q' := q') (r' := r')
      hpq hp₁ hq hr₁ hr T y n) = ∑' n : ℤ, T x n * y n := by
  let D := dualEquivBlockSpace (p := p) (q := q) (r := r) (p' := p') (q' := q') (r' := r')
    hpq hp₁ hq hr₁ hr
  rw [← dualEquivBlockSpace_apply (p := p) (q := q) (r := r) (p' := p') (q' := q') (r' := r')
    hpq hp₁ hq hr₁ hr]
  have hact :
      blockAdjoint (p := p) (q := q) (r := r) (p' := p') (q' := q') (r' := r')
        hpq hp₁ hq hr₁ hr T y =
      D.symm (ContinuousLinearMap.precomp ℝ T (D y)) := by
    simp only [blockAdjoint, D, ContinuousLinearMap.comp_apply]
    rfl
  rw [hact, D.apply_symm_apply, ContinuousLinearMap.precomp_apply]
  exact dualEquivBlockSpace_apply (p := p) (q := q) (r := r) (p' := p') (q' := q') (r' := r')
    hpq hp₁ hq hr₁ hr y (T x)

/-- Exact operator norm preservation `‖blockAdjoint ... T‖ = ‖T‖` (Subsection 7.3). -/
theorem norm_blockAdjoint_eq (hpq : p < q) (hp₁ : 1 < p) (hq : q ≠ ∞) (hr₁ : 1 < r) (hr : r ≠ ∞)
    (T : BourgainMorreySeq p q r →L[ℝ] BourgainMorreySeq p q r) :
    ‖blockAdjoint (p := p) (q := q) (r := r) (p' := p') (q' := q') (r' := r')
      hpq hp₁ hq hr₁ hr T‖ = ‖T‖ := by
  let D := dualEquivBlockSpace (p := p) (q := q) (r := r) (p' := p') (q' := q') (r' := r')
    hpq hp₁ hq hr₁ hr
  let B := blockAdjoint (p := p) (q := q) (r := r) (p' := p') (q' := q') (r' := r')
    hpq hp₁ hq hr₁ hr T
  let P : StrongDual ℝ (BourgainMorreySeq p q r) →L[ℝ]
      StrongDual ℝ (BourgainMorreySeq p q r) := ContinuousLinearMap.precomp ℝ T
  have hBP : ‖B‖ = ‖P‖ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P) fun y ↦ ?_
      have hy : B y = D.symm (P (D y)) := by
        simp only [B, blockAdjoint, D, P, ContinuousLinearMap.comp_apply]
        rfl
      rw [hy, D.symm.norm_map]
      exact (P.le_opNorm (D y)).trans_eq (by rw [D.norm_map])
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun f ↦ ?_
      have hf : P f = D (B (D.symm f)) := by
        have h1 : B (D.symm f) = D.symm (P (D (D.symm f))) := by
          simp only [B, blockAdjoint, D, P, ContinuousLinearMap.comp_apply]
          rfl
        rw [h1, D.apply_symm_apply, D.apply_symm_apply]
      rw [hf, D.norm_map]
      exact (B.le_opNorm (D.symm f)).trans_eq (by rw [D.symm.norm_map])
  rw [hBP, ContinuousLinearMap.norm_precomp]

/-- **Schauder compactness equivalence (Subsection 7.3)**: a bounded operator $T$ on
$\ell^p_{q, r}(\mathbb{Z})$ ($1 < p < q < \infty$, $1 < r < \infty$) is compact if and only if
its block-space adjoint $T^*$ is compact. -/
theorem isCompactOperator_blockAdjoint_iff
    (hpq : p < q) (hp₁ : 1 < p) (hq : q ≠ ∞) (hr₁ : 1 < r) (hr : r ≠ ∞)
    (T : BourgainMorreySeq p q r →L[ℝ] BourgainMorreySeq p q r) :
    IsCompactOperator
        (blockAdjoint (p := p) (q := q) (r := r) (p' := p') (q' := q') (r' := r')
          hpq hp₁ hq hr₁ hr T) ↔
      IsCompactOperator T := by
  let D := dualEquivBlockSpace (p := p) (q := q) (r := r) (p' := p') (q' := q') (r' := r')
    hpq hp₁ hq hr₁ hr
  let P : StrongDual ℝ (BourgainMorreySeq p q r) →L[ℝ]
      StrongDual ℝ (BourgainMorreySeq p q r) := ContinuousLinearMap.precomp ℝ T
  rw [← ContinuousLinearMap.isCompactOperator_precomp_iff (𝕜 := ℝ) (T := T)]
  have hB :
      blockAdjoint (p := p) (q := q) (r := r) (p' := p') (q' := q') (r' := r')
        hpq hp₁ hq hr₁ hr T =
      D.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (P.comp D.toContinuousLinearEquiv.toContinuousLinearMap) := by
    simp only [blockAdjoint, D, P]
  rw [hB]
  constructor
  · intro hcomp
    have h1 := (hcomp.clm_comp D.toContinuousLinearEquiv.toContinuousLinearMap).comp_clm
      D.symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hid :
        D.toContinuousLinearEquiv.toContinuousLinearMap.comp
            ((D.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
                (P.comp D.toContinuousLinearEquiv.toContinuousLinearMap)).comp
              D.symm.toContinuousLinearEquiv.toContinuousLinearMap) = P := by
      ext f x
      simp [P]
    convert h1 using 1
    exact (congrArg DFunLike.coe hid).symm
  · intro hP
    exact (hP.comp_clm D.toContinuousLinearEquiv.toContinuousLinearMap).clm_comp
      D.symm.toContinuousLinearEquiv.toContinuousLinearMap

end DualityAndAdjoints

section TruncationAndNonCompactness

variable {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]

/-- Symmetric finite-support truncation $k^{(N)} = k \mathbf{1}_{\{|n| \le N\}}$ of an
$\ell^1(\mathbb{Z})$ kernel $k$ (Subsection 7.3). -/
def truncKernel (k : lp (fun _ : ℤ ↦ ℝ) 1) (N : ℕ) : lp (fun _ : ℤ ↦ ℝ) 1 :=
  ⟨fun n : ℤ ↦ if |n| ≤ (N : ℤ) then k n else 0,
    (lp.memℓp k).mono' fun n ↦ by split_ifs <;> simp⟩

/-- Coordinate evaluation of `truncKernel`. -/
@[simp, grind =]
theorem truncKernel_apply (k : lp (fun _ : ℤ ↦ ℝ) 1) (N : ℕ) (n : ℤ) :
    truncKernel k N n = if |n| ≤ (N : ℤ) then k n else 0 := by
  simp only [truncKernel]

/-- Convergence $k^{(N)} \to k$ in $\ell^1(\mathbb{Z})$ as $N \to \infty$ (Subsection 7.3). -/
theorem tendsto_truncKernel (k : lp (fun _ : ℤ ↦ ℝ) 1) :
    Tendsto (fun N : ℕ ↦ truncKernel k N) atTop (𝓝 k) := by
  have hsum : Summable fun n : ℤ ↦ |k n| := by
    simpa [Real.norm_eq_abs] using (lp.memℓp k).summable (by simp)
  have htail :
      Tendsto (fun F : Finset ℤ ↦ ∑' n : {n : ℤ // n ∉ F}, |k n|) atTop (𝓝 0) := by
    have ht := ENNReal.tendsto_tsum_compl_atTop_zero
      (f := fun n : ℤ ↦ ENNReal.ofReal |k n|) hsum.tsum_ofReal_ne_top
    have ht_real := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    simp only [ENNReal.toReal_zero] at ht_real
    refine ht_real.congr' ?_
    filter_upwards with F
    have hsub : Summable fun n : {n : ℤ // n ∉ F} ↦ |k n| :=
      hsum.comp_injective Subtype.coe_injective
    have hof : (∑' n : {n : ℤ // n ∉ F}, ENNReal.ofReal |k n|) =
        ENNReal.ofReal (∑' n : {n : ℤ // n ∉ F}, |k n|) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hsub).symm
    dsimp only [Function.comp_def]
    rw [hof, ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ abs_nonneg _)]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨F, hF⟩ := (htail.eventually (gt_mem_nhds hε)).exists
  rw [eventually_atTop]
  refine ⟨F.sup Int.natAbs, fun N hN ↦ ?_⟩
  rw [dist_comm, dist_eq_norm, lp.norm_eq_tsum_rpow (by norm_num)]
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, one_div, inv_one]
  have hd_sum : Summable fun n : ℤ ↦ |(k - truncKernel k N) n| := by
    simpa [Real.norm_eq_abs] using (lp.memℓp (k - truncKernel k N)).summable (by simp)
  have hsubF : ∀ n ∈ F, |n| ≤ (N : ℤ) := fun n hn ↦ by
    have habs : n.natAbs ≤ N := (Finset.le_sup hn).trans hN
    rw [← Int.natCast_natAbs]
    exact Nat.cast_le.mpr habs
  rw [← hd_sum.sum_add_tsum_subtype_compl F]
  have hzero : (∑ n ∈ F, |(k - truncKernel k N) n|) = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    simp [truncKernel_apply, hsubF n hn]
  rw [hzero, zero_add]
  have hle : (∑' n : {n : ℤ // n ∉ F}, |(k - truncKernel k N) n|) ≤
      ∑' n : {n : ℤ // n ∉ F}, |k n| := by
    refine Summable.tsum_le_tsum (fun n ↦ ?_) (hd_sum.comp_injective Subtype.coe_injective)
      (hsum.comp_injective Subtype.coe_injective)
    simp only [lp.coeFn_sub, Pi.sub_apply, truncKernel_apply]
    split_ifs <;> simp
  exact hle.trans_lt hF

/-- Operator norm bound for finite-support kernel truncation:
`‖T_k - T_{k^{(N)}}‖ ≤ C_{p, q} ‖k - k^{(N)}‖_{\ell^1}` (Subsection 7.3). -/
theorem norm_convOp_sub_truncKernel_le (hpq : p ≤ q) (hp : p ≠ ∞)
    (k : lp (fun _ : ℤ ↦ ℝ) 1) (N : ℕ) :
    ‖convOp (p := p) (q := q) (r := r) hpq hp k -
        convOp hpq hp (truncKernel k N)‖ ≤
      25 * (4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal)) *
        (2 : ℝ) ^ (4 + 2 * (p⁻¹.toReal - q⁻¹.toReal)) * ‖k - truncKernel k N‖ := by
  rw [← convOp_sub]
  exact norm_convOp_le hpq hp (k - truncKernel k N)

/-- Operator norm approximation $T_{k^{(N)}} \to T_k$ as $N \to \infty$ (Subsection 7.3). -/
theorem tendsto_convOp_truncKernel (hpq : p ≤ q) (hp : p ≠ ∞) (k : lp (fun _ : ℤ ↦ ℝ) 1) :
    Tendsto (fun N : ℕ ↦ convOp (p := p) (q := q) (r := r) hpq hp (truncKernel k N))
      atTop (𝓝 (convOp hpq hp k)) := by
  let C : ℝ := 25 * (4 : ℝ) ^ (1 + (p⁻¹.toReal - q⁻¹.toReal)) *
    (2 : ℝ) ^ (4 + 2 * (p⁻¹.toReal - q⁻¹.toReal))
  have hC : 0 < C := by positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp (tendsto_truncKernel k) (ε / C) (div_pos hε hC)))
  rw [eventually_atTop]
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [dist_comm, dist_eq_norm]
  have h1 := norm_convOp_sub_truncKernel_le (p := p) (q := q) (r := r) hpq hp k N
  have h2 : ‖k - truncKernel k N‖ < ε / C := by
    simpa [dist_comm, dist_eq_norm] using hN₀ N hN
  have hmul : C * ‖k - truncKernel k N‖ < C * (ε / C) := mul_lt_mul_of_pos_left h2 hC
  rw [mul_div_cancel₀ _ hC.ne'] at hmul
  exact h1.trans_lt hmul

/-- **Non-compactness of nonzero convolution operators (Subsection 7.3)**: for every nonzero
kernel $k \in \ell^1(\mathbb{Z})$ (in particular, any nonzero finite linear combination of
shifts), $T_k$ is not a compact operator on $\ell^p_{q, r}(\mathbb{Z})$ whenever
$1 \le p < q \le \infty$, $p < \infty$, and $1 \le r \le \infty$. -/
theorem not_isCompactOperator_convOp_of_ne_zero (hpq : p < q) (hp : p ≠ ∞)
    {k : lp (fun _ : ℤ ↦ ℝ) 1} (hk : k ≠ 0) :
    ¬ IsCompactOperator (convOp (p := p) (q := q) (r := r) hpq.le hp k) := by
  classical
  intro hcomp
  have hex : ∃ m₀ : ℤ, k m₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hk (lp.ext (funext hall))
  obtain ⟨m₀, hm₀⟩ := hex
  have hε : 0 < |k m₀| / 2 := half_pos (abs_pos.mpr hm₀)
  have hsum : Summable fun l : ℤ ↦ |k l| := by
    simpa [Real.norm_eq_abs] using (lp.memℓp k).summable (by simp)
  have hS_fin : {l : ℤ | ¬ (|k l| < |k m₀| / 2)}.Finite := by
    simpa [Real.dist_eq] using
      (Filter.eventually_cofinite.mp (hsum.tendsto_cofinite_zero (Metric.ball_mem_nhds 0 hε)))
  let S : Finset ℤ := hS_fin.toFinset
  let M : ℕ := S.sup (fun l ↦ (l - m₀).natAbs) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  let u : ℕ → BourgainMorreySeq p q r := fun a ↦
    BourgainMorreySeq.unitVec hpq ((M : ℤ) * (a : ℤ))
  have hu_bd : ∀ a : ℕ, ‖u a‖ ≤ ‖BourgainMorreySeq.unitVec (p := p) (q := q) (r := r) hpq 0‖ :=
    fun a ↦ (BourgainMorreySeq.norm_unitVec_eq hpq ((M : ℤ) * (a : ℤ))).le
  obtain ⟨a, b, hab, hdist⟩ := hcomp.exists_dist_lt_of_norm_le hu_bd hε
  have hfar : m₀ + ((M : ℤ) * (a : ℤ) - (M : ℤ) * (b : ℤ)) ∉ S := by
    intro hmem
    have hle : (m₀ + ((M : ℤ) * (a : ℤ) - (M : ℤ) * (b : ℤ)) - m₀).natAbs ≤
        S.sup (fun l ↦ (l - m₀).natAbs) :=
      Finset.le_sup (f := fun l ↦ (l - m₀).natAbs) hmem
    have hsub_eq : m₀ + ((M : ℤ) * (a : ℤ) - (M : ℤ) * (b : ℤ)) - m₀ =
        (M : ℤ) * ((a : ℤ) - (b : ℤ)) := by ring
    rw [hsub_eq, Int.natAbs_mul, Int.natAbs_natCast] at hle
    have hab_ne : (a : ℤ) - (b : ℤ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hab.ne)
    have hpos : 1 ≤ ((a : ℤ) - (b : ℤ)).natAbs := Int.natAbs_pos.mpr hab_ne
    have hge : M ≤ M * ((a : ℤ) - (b : ℤ)).natAbs := Nat.le_mul_of_pos_right M hpos
    omega
  have hk_small : |k (m₀ + ((M : ℤ) * (a : ℤ) - (M : ℤ) * (b : ℤ)))| < |k m₀| / 2 := by
    by_contra hnot
    exact hfar (hS_fin.mem_toFinset.mpr hnot)
  have heval_u : ∀ (c : ℕ) (n : ℤ),
      convOp hpq.le hp k (u c) n = k (n - (M : ℤ) * (c : ℤ)) := fun c n ↦ by
    rw [convOp_apply]
    refine (tsum_eq_single (n - (M : ℤ) * (c : ℤ)) fun m hm ↦ ?_).trans ?_
    · simp only [u, BourgainMorreySeq.unitVec_apply]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd (by omega) hm), zero_mul]
    · simp only [u, BourgainMorreySeq.unitVec_apply, sub_sub_cancel, ↓reduceIte, one_mul]
  let idx : ℤ := (M : ℤ) * (a : ℤ) + m₀
  have hcoord :
      |(convOp hpq.le hp k (u a) - convOp hpq.le hp k (u b)) idx| ≤
        dist (convOp hpq.le hp k (u a)) (convOp hpq.le hp k (u b)) := by
    rw [dist_eq_norm]
    exact BourgainMorreySeq.norm_apply_le_norm _ idx
  rw [BourgainMorreySeq.sub_apply, heval_u a idx, heval_u b idx] at hcoord
  have hidx_a : idx - (M : ℤ) * (a : ℤ) = m₀ := by dsimp [idx]; ring
  have hidx_b : idx - (M : ℤ) * (b : ℤ) =
      m₀ + ((M : ℤ) * (a : ℤ) - (M : ℤ) * (b : ℤ)) := by dsimp [idx]; ring
  rw [hidx_a, hidx_b] at hcoord
  have htri : |k m₀| - |k (m₀ + ((M : ℤ) * (a : ℤ) - (M : ℤ) * (b : ℤ)))| ≤
      |k m₀ - k (m₀ + ((M : ℤ) * (a : ℤ) - (M : ℤ) * (b : ℤ)))| :=
    abs_sub_abs_le_abs_sub _ _
  have hdist' : dist (convOp hpq.le hp k (u a)) (convOp hpq.le hp k (u b)) < |k m₀| / 2 :=
    hdist
  linarith

end TruncationAndNonCompactness

end Papers.arxiv_2602_00322
