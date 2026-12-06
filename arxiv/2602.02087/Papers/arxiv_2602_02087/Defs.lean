module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Kontogiannis, Vasilis Pollatos,
   Panayotis Mertikopoulos, Ioannis Panageas, "Efficient Swap Regret Minimization in
   Combinatorial Bandits", arXiv:2602.02087 (v1), https://arxiv.org/abs/2602.02087. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.OnlineRegret.SwapRegret
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Convex.Hull
public import TauCeti.Analysis.Matrix.CovariancePseudoInverse

import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Core Definitions for Swap Regret Minimization in Combinatorial Bandits

This module formalizes the combinatorial bandit action spaces, scaled convex polytopes, causal
bandit protocol, external and swap regret notions, convex `PMF` mixtures, action co-occurrence
matrices, and Moore–Penrose pseudo-inverse reward estimators of Kontogiannis, Pollatos,
Mertikopoulos, and Panageas, *Efficient Swap Regret Minimization in Combinatorial Bandits*
(`arXiv:2602.02087v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_02087.IsBinaryVector`, `Papers.arxiv_2602_02087.IsCombActionSet`,
  `Papers.arxiv_2602_02087.IsUniformCombActionSet`: binary hypercube vectors, combinatorial
  action sets ($\|M\|_1 \le m$), and uniform combinatorial action sets ($\|M\|_1 = m$).
- `Papers.arxiv_2602_02087.actionConvexHull`,
  `Papers.arxiv_2602_02087.scaledActionPolytope`,
  `Papers.arxiv_2602_02087.IsValidRewardSeq`: convex hull $\mathcal{M} = \mathrm{conv}(A)$,
  $1/m$-scaled polytope $\mathcal{P} \subseteq \Delta_d$, and $[0, 1]$-bounded oblivious rewards.
- `Papers.arxiv_2602_02087.BanditLearner`, `Papers.arxiv_2602_02087.banditStepKernel`,
  `Papers.arxiv_2602_02087.banditTrajectoryPMF`,
  `Papers.arxiv_2602_02087.causalTrajectoryPMF_toReal_cons`,
  `Papers.arxiv_2602_02087.expect_bandit_cond_step`,
  `Papers.arxiv_2602_02087.banditToFullInfoLearner`: causal bandit learners, sequential
  trajectory distributions built on `ProbabilityTheory.causalTrajectoryPMF`, conditional
  expectation / tower identities, and full-information learner embedding.
- `Papers.arxiv_2602_02087.combExternalRegret`,
  `Papers.arxiv_2602_02087.combSwapRegretFor`,
  `Papers.arxiv_2602_02087.combSwapRegret`: expected external regret and swap regret in
  combinatorial bandits, with nonnegativity, dominance, and horizon bounds.
- `Papers.arxiv_2602_02087.mixPMF`, `Papers.arxiv_2602_02087.outerProdMatrix`,
  `Papers.arxiv_2602_02087.coOccurrenceMatrix`,
  `Papers.arxiv_2602_02087.rewardEstimate`: convex `PMF` exploration mixtures, rank-one action
  outer products, co-occurrence matrices $\Sigma(p)$, and Moore–Penrose reward estimates
  $\widetilde{R} = r \Sigma(p)^+ M$.

## Source correspondence

- `2-Preliminaries.tex:3–20`:
  `IsBinaryVector`, `IsCombActionSet`, `IsValidRewardSeq`, `BanditLearner`, `banditTrajectoryPMF`,
  `combExternalRegret`, `combSwapRegretFor`, `combSwapRegret`.
- `3-multi-scale-algorithm.tex:42–44`:
  `outerProdMatrix`, `coOccurrenceMatrix`, `rewardEstimate`, `sum_pmf_smul_rewardEstimate`.
- `5-combcp.tex:41–56`:
  `IsUniformCombActionSet`, `actionConvexHull`, `scaledActionPolytope`, `mixPMF`.
- `appendix.tex:32–42`:
  `banditToFullInfoLearner`, `fullInfoSwapRegret_banditToFullInfoLearner`.

## Formalization Notes

None in this module.
-/

public section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2602_02087

/-! ### 1. Combinatorial Bandit Action Sets, Polytopes, and Valid Rewards -/

/-- A vector in $\mathbb{R}^d$ is binary if every coordinate is either $0$ or $1$. -/
@[nolint defsWithUnderscore]
def IsBinaryVector {d : ℕ} (M : Fin d → ℝ) : Prop :=
  ∀ i : Fin d, M i = 0 ∨ M i = 1

theorem isBinaryVector_def {d : ℕ} (M : Fin d → ℝ) :
    IsBinaryVector M = (∀ i : Fin d, M i = 0 ∨ M i = 1) := by rfl

@[simp]
theorem isBinaryVector_iff {d : ℕ} {M : Fin d → ℝ} :
    IsBinaryVector M ↔ ∀ i : Fin d, M i = 0 ∨ M i = 1 := by rfl

/-- Every coordinate of a binary vector is nonnegative. -/
theorem IsBinaryVector.nonneg {d : ℕ} {M : Fin d → ℝ} (hM : IsBinaryVector M) (i : Fin d) :
    0 ≤ M i := by
  rcases hM i with h | h <;> simp [h]

/-- Every coordinate of a binary vector is at most $1$. -/
theorem IsBinaryVector.le_one {d : ℕ} {M : Fin d → ℝ} (hM : IsBinaryVector M) (i : Fin d) :
    M i ≤ 1 := by
  rcases hM i with h | h <;> simp [h]

/-- Every coordinate of a binary vector is idempotent under squaring. -/
theorem IsBinaryVector.sq_eq_self {d : ℕ} {M : Fin d → ℝ} (hM : IsBinaryVector M) (i : Fin d) :
    M i ^ 2 = M i := by
  rcases hM i with h | h <;> simp [h]

/-- Coordinatewise self-multiplication of a binary vector equals the coordinate itself. -/
theorem IsBinaryVector.mul_self_apply {d : ℕ} {M : Fin d → ℝ} (hM : IsBinaryVector M)
    (i : Fin d) : M i * M i = M i := by
  simpa [sq] using hM.sq_eq_self i

/-- Pointwise product of a binary vector with itself equals the vector itself. -/
theorem IsBinaryVector.mul_self_eq_self {d : ℕ} {M : Fin d → ℝ} (hM : IsBinaryVector M) :
    M * M = M := by
  ext i
  exact hM.mul_self_apply i

/-- Euclidean squared norm $M \cdot M$ of a binary vector equals the sum of its coordinates. -/
theorem IsBinaryVector.dotProduct_self_eq_sum {d : ℕ} {M : Fin d → ℝ} (hM : IsBinaryVector M) :
    dotProduct M M = ∑ i : Fin d, M i := by
  simp [dotProduct, hM.mul_self_apply]

/-- A finite subset $A \subseteq \{0, 1\}^d$ is a combinatorial action set of size parameter
$m \le d$ if $A$ is nonempty and every action $M \in A$ is binary with $\sum_i M_i \le m$. -/
@[nolint defsWithUnderscore]
def IsCombActionSet {d : ℕ} (m : ℕ) (A : Finset (Fin d → ℝ)) : Prop :=
  A.Nonempty ∧ m ≤ d ∧ ∀ M ∈ A, IsBinaryVector M ∧ ∑ i : Fin d, M i ≤ (m : ℝ)

theorem isCombActionSet_def {d : ℕ} (m : ℕ) (A : Finset (Fin d → ℝ)) :
    IsCombActionSet m A =
      (A.Nonempty ∧ m ≤ d ∧ ∀ M ∈ A, IsBinaryVector M ∧ ∑ i : Fin d, M i ≤ (m : ℝ)) := by rfl

@[simp]
theorem isCombActionSet_iff {d : ℕ} {m : ℕ} {A : Finset (Fin d → ℝ)} :
    IsCombActionSet m A ↔
      A.Nonempty ∧ m ≤ d ∧ ∀ M ∈ A, IsBinaryVector M ∧ ∑ i : Fin d, M i ≤ (m : ℝ) := by rfl

/-- A combinatorial action set is nonempty. -/
theorem IsCombActionSet.nonempty {d m : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsCombActionSet m A) : A.Nonempty :=
  hA.1

/-- Size parameter $m$ of a combinatorial action set does not exceed the ambient dimension $d$. -/
theorem IsCombActionSet.le_dim {d m : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsCombActionSet m A) : m ≤ d :=
  hA.2.1

/-- Every element of a combinatorial action set is a binary vector. -/
theorem IsCombActionSet.isBinary {d m : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsCombActionSet m A) {M : Fin d → ℝ} (hM : M ∈ A) : IsBinaryVector M :=
  (hA.2.2 M hM).1

/-- Every element of a combinatorial action set has coordinate sum at most $m$. -/
theorem IsCombActionSet.sum_le {d m : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsCombActionSet m A) {M : Fin d → ℝ} (hM : M ∈ A) :
    ∑ i : Fin d, M i ≤ (m : ℝ) :=
  (hA.2.2 M hM).2

/-- Every element of a combinatorial action set satisfies $M \cdot M \le m$. -/
theorem IsCombActionSet.dotProduct_self_le {d m : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsCombActionSet m A) {M : Fin d → ℝ} (hM : M ∈ A) :
    dotProduct M M ≤ (m : ℝ) := by
  rw [(hA.isBinary hM).dotProduct_self_eq_sum]
  exact hA.sum_le hM

/-- A finite subset $A \subseteq \{0, 1\}^d$ is a uniform combinatorial action set of size
$1 \le m \le d$ if $A$ is nonempty and every action $M \in A$ is binary with $\sum_i M_i = m$. -/
@[nolint defsWithUnderscore]
def IsUniformCombActionSet {d : ℕ} (m : ℕ) (A : Finset (Fin d → ℝ)) : Prop :=
  A.Nonempty ∧ 1 ≤ m ∧ m ≤ d ∧ ∀ M ∈ A, IsBinaryVector M ∧ ∑ i : Fin d, M i = (m : ℝ)

theorem isUniformCombActionSet_def {d : ℕ} (m : ℕ) (A : Finset (Fin d → ℝ)) :
    IsUniformCombActionSet m A =
      (A.Nonempty ∧ 1 ≤ m ∧ m ≤ d ∧
        ∀ M ∈ A, IsBinaryVector M ∧ ∑ i : Fin d, M i = (m : ℝ)) := by rfl

@[simp]
theorem isUniformCombActionSet_iff {d : ℕ} {m : ℕ} {A : Finset (Fin d → ℝ)} :
    IsUniformCombActionSet m A ↔
      A.Nonempty ∧ 1 ≤ m ∧ m ≤ d ∧
        ∀ M ∈ A, IsBinaryVector M ∧ ∑ i : Fin d, M i = (m : ℝ) := by rfl

/-- A uniform combinatorial action set is nonempty. -/
theorem IsUniformCombActionSet.nonempty {d m : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsUniformCombActionSet m A) : A.Nonempty :=
  hA.1

/-- Size parameter $m$ of a uniform combinatorial action set satisfies $1 \le m$. -/
theorem IsUniformCombActionSet.one_le {d m : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsUniformCombActionSet m A) : 1 ≤ m :=
  hA.2.1

/-- Size parameter $m$ of a uniform combinatorial action set satisfies $m \le d$. -/
theorem IsUniformCombActionSet.le_dim {d m : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsUniformCombActionSet m A) : m ≤ d :=
  hA.2.2.1

/-- Every element of a uniform combinatorial action set is binary. -/
theorem IsUniformCombActionSet.isBinary {d m : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsUniformCombActionSet m A) {M : Fin d → ℝ} (hM : M ∈ A) : IsBinaryVector M :=
  (hA.2.2.2 M hM).1

/-- Every element of a uniform combinatorial action set has coordinate sum equal to $m$. -/
theorem IsUniformCombActionSet.sum_eq {d m : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsUniformCombActionSet m A) {M : Fin d → ℝ} (hM : M ∈ A) :
    ∑ i : Fin d, M i = (m : ℝ) :=
  (hA.2.2.2 M hM).2

/-- Every element of a uniform combinatorial action set satisfies $M \cdot M = m$. -/
theorem IsUniformCombActionSet.dotProduct_self_eq {d m : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsUniformCombActionSet m A) {M : Fin d → ℝ} (hM : M ∈ A) :
    dotProduct M M = (m : ℝ) := by
  rw [(hA.isBinary hM).dotProduct_self_eq_sum, hA.sum_eq hM]

/-- Every uniform combinatorial action set is a combinatorial action set. -/
theorem IsUniformCombActionSet.toIsCombActionSet {d m : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsUniformCombActionSet m A) : IsCombActionSet m A :=
  ⟨hA.nonempty, hA.le_dim, fun _ hM ↦ ⟨hA.isBinary hM, (hA.sum_eq hM).le⟩⟩

/-- The convex hull $\mathcal{M} = \mathrm{conv}(A) \subseteq \mathbb{R}^d$ of a finite
combinatorial action set. -/
@[nolint defsWithUnderscore]
def actionConvexHull {d : ℕ} (A : Finset (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  convexHull ℝ (A : Set (Fin d → ℝ))

theorem actionConvexHull_def {d : ℕ} (A : Finset (Fin d → ℝ)) :
    actionConvexHull A = convexHull ℝ (A : Set (Fin d → ℝ)) := by rfl

@[simp]
theorem mem_actionConvexHull_iff {d : ℕ} {A : Finset (Fin d → ℝ)} {x : Fin d → ℝ} :
    x ∈ actionConvexHull A ↔ x ∈ convexHull ℝ (A : Set (Fin d → ℝ)) := by rfl

/-- The action set $A$ is contained in its convex hull `actionConvexHull A`. -/
theorem subset_actionConvexHull {d : ℕ} (A : Finset (Fin d → ℝ)) :
    (A : Set (Fin d → ℝ)) ⊆ actionConvexHull A :=
  subset_convexHull ℝ (A : Set (Fin d → ℝ))

/-- Every action $M \in A$ belongs to `actionConvexHull A`. -/
theorem mem_actionConvexHull_of_mem {d : ℕ} {A : Finset (Fin d → ℝ)} {M : Fin d → ℝ}
    (hM : M ∈ A) : M ∈ actionConvexHull A :=
  subset_actionConvexHull A hM

/-- `actionConvexHull A` is convex over $\mathbb{R}$. -/
theorem convex_actionConvexHull {d : ℕ} (A : Finset (Fin d → ℝ)) :
    Convex ℝ (actionConvexHull A) :=
  convex_convexHull ℝ (A : Set (Fin d → ℝ))

/-- `actionConvexHull A` is compact in $\mathbb{R}^d$. -/
theorem isCompact_actionConvexHull {d : ℕ} (A : Finset (Fin d → ℝ)) :
    IsCompact (actionConvexHull A) :=
  A.finite_toSet.isCompact_convexHull (𝕜 := ℝ)

/-- Points in the convex hull of a combinatorial action set have nonnegative coordinates. -/
theorem nonneg_of_mem_actionConvexHull {d m : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsCombActionSet m A) {x : Fin d → ℝ} (hx : x ∈ actionConvexHull A) (i : Fin d) :
    0 ≤ x i := by
  have hconv : Convex ℝ {y : Fin d → ℝ | 0 ≤ y i} := fun _ hu _ hv _ _ ha hb _ ↦
    add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)
  exact convexHull_min (fun _ hM ↦ (hA.isBinary hM).nonneg i) hconv hx

/-- Points in the convex hull of a combinatorial action set have coordinates at most $1$. -/
theorem le_one_of_mem_actionConvexHull {d m : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsCombActionSet m A) {x : Fin d → ℝ} (hx : x ∈ actionConvexHull A) (i : Fin d) :
    x i ≤ 1 := by
  have hconv : Convex ℝ {y : Fin d → ℝ | y i ≤ 1} := by
    intro u hu v hv a b ha hb hab
    calc
      a * u i + b * v i ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
      _ = 1 := by linarith
  exact convexHull_min (fun _ hM ↦ (hA.isBinary hM).le_one i) hconv hx

/-- Points in the convex hull of a uniform combinatorial action set have coordinate sum $m$. -/
theorem sum_eq_of_mem_actionConvexHull {d m : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsUniformCombActionSet m A) {x : Fin d → ℝ} (hx : x ∈ actionConvexHull A) :
    ∑ i : Fin d, x i = (m : ℝ) := by
  have hconv : Convex ℝ {y : Fin d → ℝ | ∑ i : Fin d, y i = (m : ℝ)} := by
    intro u hu v hv a b _ _ hab
    change ∑ i : Fin d, (a * u i + b * v i) = (m : ℝ)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    change a * ∑ i : Fin d, u i + b * ∑ i : Fin d, v i = (m : ℝ)
    have hu' : ∑ i : Fin d, u i = (m : ℝ) := hu
    have hv' : ∑ i : Fin d, v i = (m : ℝ) := hv
    rw [hu', hv', ← add_mul, hab, one_mul]
  exact convexHull_min (fun _ hM ↦ hA.sum_eq hM) hconv hx

/-- The $1/m$-scaled action polytope $\mathcal{P} = \{ m^{-1} x \mid x \in \mathcal{M} \}$. -/
@[nolint defsWithUnderscore]
noncomputable def scaledActionPolytope {d : ℕ} (m : ℕ) (A : Finset (Fin d → ℝ)) :
    Set (Fin d → ℝ) :=
  (fun x ↦ (m : ℝ)⁻¹ • x) '' actionConvexHull A

theorem scaledActionPolytope_def {d : ℕ} (m : ℕ) (A : Finset (Fin d → ℝ)) :
    scaledActionPolytope m A = (fun x ↦ (m : ℝ)⁻¹ • x) '' actionConvexHull A := by rfl

@[simp]
theorem mem_scaledActionPolytope_iff {d m : ℕ} {A : Finset (Fin d → ℝ)} {q : Fin d → ℝ} :
    q ∈ scaledActionPolytope m A ↔ ∃ x ∈ actionConvexHull A, (m : ℝ)⁻¹ • x = q := by rfl

/-- `scaledActionPolytope m A` is convex over $\mathbb{R}$. -/
theorem convex_scaledActionPolytope {d m : ℕ} (A : Finset (Fin d → ℝ)) :
    Convex ℝ (scaledActionPolytope m A) :=
  (convex_actionConvexHull A).smul (m : ℝ)⁻¹

/-- `scaledActionPolytope m A` is compact in $\mathbb{R}^d$. -/
theorem isCompact_scaledActionPolytope {d m : ℕ} (A : Finset (Fin d → ℝ)) :
    IsCompact (scaledActionPolytope m A) :=
  (isCompact_actionConvexHull A).image (continuous_const_smul (m : ℝ)⁻¹)

/-- For every action $M \in A$, its $1/m$-rescaling belongs to `scaledActionPolytope m A`. -/
theorem mem_scaledActionPolytope_of_mem {d m : ℕ} {A : Finset (Fin d → ℝ)} {M : Fin d → ℝ}
    (hM : M ∈ A) : (m : ℝ)⁻¹ • M ∈ scaledActionPolytope m A :=
  ⟨M, mem_actionConvexHull_of_mem hM, rfl⟩

/-- `scaledActionPolytope m A` is nonempty whenever $A$ is nonempty. -/
theorem scaledActionPolytope_nonempty {d m : ℕ} {A : Finset (Fin d → ℝ)} (hA : A.Nonempty) :
    (scaledActionPolytope m A).Nonempty := by
  rcases hA with ⟨M, hM⟩
  exact ⟨(m : ℝ)⁻¹ • M, mem_scaledActionPolytope_of_mem hM⟩

/-- Rescaling any $q \in \mathrm{scaledActionPolytope}\,m\,A$ by $m$ recovers a point of
`actionConvexHull A`. -/
theorem smul_mem_actionConvexHull_of_mem_scaledActionPolytope {d m : ℕ}
    {A : Finset (Fin d → ℝ)} (hA : IsUniformCombActionSet m A) {q : Fin d → ℝ}
    (hq : q ∈ scaledActionPolytope m A) : (m : ℝ) • q ∈ actionConvexHull A := by
  rcases hq with ⟨x, hx, rfl⟩
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hA.one_le)
  simpa [smul_smul, hm] using hx

/-- Membership in `scaledActionPolytope m A` is equivalent to $m \cdot q \in \mathcal{M}$. -/
theorem mem_scaledActionPolytope_iff_smul_mem {d m : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsUniformCombActionSet m A) {q : Fin d → ℝ} :
    q ∈ scaledActionPolytope m A ↔ (m : ℝ) • q ∈ actionConvexHull A := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hA.one_le)
  constructor
  · exact smul_mem_actionConvexHull_of_mem_scaledActionPolytope hA
  · intro hmq
    exact ⟨(m : ℝ) • q, hmq, by simp [smul_smul, hm]⟩

/-- Every $q \in \mathrm{scaledActionPolytope}\,m\,A$ has nonnegative coordinates. -/
theorem nonneg_of_mem_scaledActionPolytope {d m : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsUniformCombActionSet m A) {q : Fin d → ℝ}
    (hq : q ∈ scaledActionPolytope m A) (i : Fin d) : 0 ≤ q i := by
  rcases hq with ⟨x, hx, rfl⟩
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
    (nonneg_of_mem_actionConvexHull hA.toIsCombActionSet hx i)

/-- Every $q \in \mathrm{scaledActionPolytope}\,m\,A$ sums to $1$ across coordinates. -/
theorem sum_eq_one_of_mem_scaledActionPolytope {d m : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsUniformCombActionSet m A) {q : Fin d → ℝ}
    (hq : q ∈ scaledActionPolytope m A) : ∑ i : Fin d, q i = 1 := by
  rcases hq with ⟨x, hx, rfl⟩
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hA.one_le)
  simp [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_eq_of_mem_actionConvexHull hA hx, hm]

/-- Every $q \in \mathrm{scaledActionPolytope}\,m\,A$ is a coordinate probability distribution. -/
theorem isProbDist_of_mem_scaledActionPolytope {d m : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsUniformCombActionSet m A) {q : Fin d → ℝ}
    (hq : q ∈ scaledActionPolytope m A) : ProbabilityTheory.IsProbDist q := by
  rw [ProbabilityTheory.isProbDist_iff]
  exact ⟨nonneg_of_mem_scaledActionPolytope hA hq, sum_eq_one_of_mem_scaledActionPolytope hA hq⟩

/-- An oblivious reward sequence $(R_t)_{t < T}$ is valid for action set $A$ if every realized
action reward $R_t \cdot M$ lies in $[0, 1]$. -/
@[nolint defsWithUnderscore]
def IsValidRewardSeq {d T : ℕ} (A : Finset (Fin d → ℝ)) (R : Fin T → Fin d → ℝ) : Prop :=
  ∀ t : Fin T, ∀ M ∈ A, dotProduct (R t) M ∈ Set.Icc (0 : ℝ) 1

theorem isValidRewardSeq_def {d T : ℕ} (A : Finset (Fin d → ℝ)) (R : Fin T → Fin d → ℝ) :
    IsValidRewardSeq A R = (∀ t : Fin T, ∀ M ∈ A, dotProduct (R t) M ∈ Set.Icc (0 : ℝ) 1) := by
  rfl

@[simp]
theorem isValidRewardSeq_iff {d T : ℕ} {A : Finset (Fin d → ℝ)} {R : Fin T → Fin d → ℝ} :
    IsValidRewardSeq A R ↔ ∀ t : Fin T, ∀ M ∈ A, dotProduct (R t) M ∈ Set.Icc (0 : ℝ) 1 := by
  rfl

/-- Realized bandit rewards of a valid reward sequence are nonnegative. -/
theorem IsValidRewardSeq.nonneg {d T : ℕ} {A : Finset (Fin d → ℝ)} {R : Fin T → Fin d → ℝ}
    (hR : IsValidRewardSeq A R) (t : Fin T) {M : Fin d → ℝ} (hM : M ∈ A) :
    0 ≤ dotProduct (R t) M :=
  (hR t M hM).1

/-- Realized bandit rewards of a valid reward sequence are at most $1$. -/
theorem IsValidRewardSeq.le_one {d T : ℕ} {A : Finset (Fin d → ℝ)} {R : Fin T → Fin d → ℝ}
    (hR : IsValidRewardSeq A R) (t : Fin T) {M : Fin d → ℝ} (hM : M ∈ A) :
    dotProduct (R t) M ≤ 1 :=
  (hR t M hM).2

/-- Realized bandit rewards of a valid reward sequence have absolute value at most $1$. -/
theorem IsValidRewardSeq.abs_le_one {d T : ℕ} {A : Finset (Fin d → ℝ)} {R : Fin T → Fin d → ℝ}
    (hR : IsValidRewardSeq A R) (t : Fin T) {M : Fin d → ℝ} (hM : M ∈ A) :
    |dotProduct (R t) M| ≤ 1 :=
  abs_le.mpr ⟨by linarith [hR.nonneg t hM], hR.le_one t hM⟩

/-! ### 2. Causal Bandit Learner Protocol, Trajectory `PMF`, and Tower Property -/

/-- The strict prefix $(\omega_0, \dots, \omega_{t-1})$ of a length-$T$ trajectory prior to
round $t$. -/
@[nolint defsWithUnderscore]
def takePrefix {T : ℕ} {α : Type*} (t : Fin T) (ω : Fin T → α) : Fin t → α :=
  fun s ↦ ω ⟨s.1, lt_trans s.2 t.2⟩

theorem takePrefix_def {T : ℕ} {α : Type*} (t : Fin T) (ω : Fin T → α) :
    takePrefix t ω = fun s ↦ ω ⟨s.1, lt_trans s.2 t.2⟩ := by rfl

@[simp]
theorem takePrefix_apply {T : ℕ} {α : Type*} (t : Fin T) (ω : Fin T → α) (s : Fin t) :
    takePrefix t ω s = ω ⟨s.1, lt_trans s.2 t.2⟩ := by rfl

@[simp]
theorem takePrefix_zero {T : ℕ} {α : Type*} (ω : Fin (T + 1) → α) :
    takePrefix (0 : Fin (T + 1)) ω = Fin.elim0 := by
  ext s
  exact Fin.elim0 s

@[simp]
theorem takePrefix_succ_cons {T : ℕ} {α : Type*} (t : Fin T) (a₀ : α) (ω : Fin T → α) :
    takePrefix t.succ (Fin.cons a₀ ω) = Fin.cons a₀ (takePrefix t ω) := by
  ext s
  refine Fin.cases ?_ ?_ s
  · rfl
  · intro _
    rfl

/-- A causal bandit learner over horizon $T$ on action set $A$: at each round $t$, it maps the
observed past actions and scalar bandit rewards prior to $t$ to a distribution `PMF A`. -/
@[nolint defsWithUnderscore]
abbrev BanditLearner {d : ℕ} (A : Finset (Fin d → ℝ)) (T : ℕ) :=
  (t : Fin T) → (Fin t → A) → (Fin t → ℝ) → PMF A

/-- Evaluating `ProbabilityTheory.causalTrajectoryPMF` at `Fin.cons a₀ ω` factors off the round-`0`
transition probability. -/
theorem causalTrajectoryPMF_cons {T : ℕ} {α : Type*}
    (kernel : (t : Fin (T + 1)) → (Fin t → α) → PMF α) (a₀ : α) (ω : Fin T → α) :
    ProbabilityTheory.causalTrajectoryPMF kernel (Fin.cons (α := fun _ ↦ α) a₀ ω) =
      kernel 0 Fin.elim0 a₀ *
        ProbabilityTheory.causalTrajectoryPMF
          (fun t hist ↦ kernel t.succ (Fin.cons a₀ hist)) ω := by
  rw [ProbabilityTheory.causalTrajectoryPMF_apply, ProbabilityTheory.causalTrajectoryPMF_apply,
    Fin.prod_univ_succ]
  congr 1
  · congr 2
    ext s
    exact Fin.elim0 s
  · refine Finset.prod_congr rfl fun t _ ↦ ?_
    simp only [Fin.cons_succ]
    congr 2
    ext s
    refine Fin.cases ?_ ?_ s
    · rfl
    · intro _
      rfl

/-- Real-valued recursive factorization of `ProbabilityTheory.causalTrajectoryPMF` on `Fin.cons`. -/
theorem causalTrajectoryPMF_toReal_cons {T : ℕ} {α : Type*}
    (kernel : (t : Fin (T + 1)) → (Fin t → α) → PMF α) (a₀ : α) (ω : Fin T → α) :
    (ProbabilityTheory.causalTrajectoryPMF kernel (Fin.cons (α := fun _ ↦ α) a₀ ω)).toReal =
      (kernel 0 Fin.elim0 a₀).toReal *
        (ProbabilityTheory.causalTrajectoryPMF
          (fun t hist ↦ kernel t.succ (Fin.cons a₀ hist)) ω).toReal := by
  rw [causalTrajectoryPMF_cons, ENNReal.toReal_mul]

/-- Real-valued chain-rule product formula for `ProbabilityTheory.causalTrajectoryPMF`. -/
theorem causalTrajectoryPMF_toReal_apply {T : ℕ} {α : Type*}
    (kernel : (t : Fin T) → (Fin t → α) → PMF α) (ω : Fin T → α) :
    (ProbabilityTheory.causalTrajectoryPMF kernel ω).toReal =
      ∏ t : Fin T, (kernel t (takePrefix t ω) (ω t)).toReal := by
  rw [ProbabilityTheory.causalTrajectoryPMF_apply, ENNReal.toReal_prod]
  rfl

private def finConsEquiv (T : ℕ) (α : Type*) : (α × (Fin T → α)) ≃ (Fin (T + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun ω := (ω 0, Fin.tail ω)
  left_inv p := by ext <;> simp
  right_inv ω := Fin.cons_self_tail ω

private theorem sum_fin_succ_traj {T : ℕ} {α : Type*} [Fintype α] (F : (Fin (T + 1) → α) → ℝ) :
    ∑ ω : Fin (T + 1) → α, F ω =
      ∑ a₀ : α, ∑ ω' : Fin T → α, F (Fin.cons (α := fun _ ↦ α) a₀ ω') := by
  rw [← Equiv.sum_comp (finConsEquiv T α), Fintype.sum_prod_type]
  rfl

/-- Tower / conditional-expectation identity for causal trajectory distributions: the expected
value of any function of the strict prefix before round $t$ and the round-$t$ outcome equals the
expected conditional expectation under the round-$t$ transition kernel. -/
theorem sum_causalTrajectoryPMF_mul_step {T : ℕ} {α : Type*} [Fintype α]
    (kernel : (t : Fin T) → (Fin t → α) → PMF α) (t : Fin T)
    (g : (Fin t → α) → α → ℝ) :
    ∑ ω : Fin T → α,
        (ProbabilityTheory.causalTrajectoryPMF kernel ω).toReal * g (takePrefix t ω) (ω t) =
      ∑ ω : Fin T → α, (ProbabilityTheory.causalTrajectoryPMF kernel ω).toReal *
        ∑ a : α, (kernel t (takePrefix t ω) a).toReal * g (takePrefix t ω) a := by
  induction T with
  | zero => exact Fin.elim0 t
  | succ T ih =>
    revert g
    refine Fin.cases ?_ ?_ t
    · intro g
      simp_rw [takePrefix_zero, ← Finset.sum_mul]
      rw [PMF.sum_toReal_eq_one, one_mul, sum_fin_succ_traj]
      simp_rw [causalTrajectoryPMF_toReal_cons, Fin.cons_zero]
      have hinner : ∀ a₀ : α,
          ∑ ω' : Fin T → α,
            (kernel 0 Fin.elim0 a₀).toReal *
              (ProbabilityTheory.causalTrajectoryPMF
                (fun s hist ↦ kernel s.succ (Fin.cons a₀ hist)) ω').toReal *
              g Fin.elim0 a₀ =
            (kernel 0 Fin.elim0 a₀).toReal * g Fin.elim0 a₀ := by
        intro a₀
        calc
          ∑ ω' : Fin T → α,
              (kernel 0 Fin.elim0 a₀).toReal *
                (ProbabilityTheory.causalTrajectoryPMF
                  (fun s hist ↦ kernel s.succ (Fin.cons a₀ hist)) ω').toReal *
                g Fin.elim0 a₀
            = ((kernel 0 Fin.elim0 a₀).toReal * g Fin.elim0 a₀) *
                ∑ ω' : Fin T → α,
                  (ProbabilityTheory.causalTrajectoryPMF
                    (fun s hist ↦ kernel s.succ (Fin.cons a₀ hist)) ω').toReal := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun _ _ ↦ ?_
              ring
          _ = (kernel 0 Fin.elim0 a₀).toReal * g Fin.elim0 a₀ := by
              rw [PMF.sum_toReal_eq_one, mul_one]
      simp_rw [hinner]
    · intro t' g
      rw [sum_fin_succ_traj, sum_fin_succ_traj]
      refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
      simp_rw [causalTrajectoryPMF_toReal_cons, takePrefix_succ_cons, Fin.cons_succ, mul_assoc,
        ← Finset.mul_sum]
      congr 1
      exact ih (fun s hist ↦ kernel s.succ (Fin.cons a₀ hist)) t'
        (fun hist a ↦ g (Fin.cons a₀ hist) a)

/-- Multiplicative prefix form of the causal tower identity. -/
theorem sum_causalTrajectoryPMF_mul_prefix_mul_step {T : ℕ} {α : Type*} [Fintype α]
    (kernel : (t : Fin T) → (Fin t → α) → PMF α) (t : Fin T)
    (f : (Fin t → α) → ℝ) (g : (Fin t → α) → α → ℝ) :
    ∑ ω : Fin T → α,
        (ProbabilityTheory.causalTrajectoryPMF kernel ω).toReal *
          (f (takePrefix t ω) * g (takePrefix t ω) (ω t)) =
      ∑ ω : Fin T → α, (ProbabilityTheory.causalTrajectoryPMF kernel ω).toReal *
        (f (takePrefix t ω) *
          ∑ a : α, (kernel t (takePrefix t ω) a).toReal * g (takePrefix t ω) a) := by
  have h := sum_causalTrajectoryPMF_mul_step kernel t (fun hist a ↦ f hist * g hist a)
  simpa only [Finset.mul_sum, mul_left_comm (f _)] using h

/-- The one-step action transition kernel induced by a causal bandit learner `alg` under an
oblivious reward sequence `R`. -/
@[nolint defsWithUnderscore]
noncomputable def banditStepKernel {d T : ℕ} {A : Finset (Fin d → ℝ)}
    (alg : BanditLearner A T) (R : Fin T → Fin d → ℝ) (t : Fin T) (hist : Fin t → A) : PMF A :=
  alg t hist (fun s : Fin t ↦ dotProduct (R ⟨s.1, lt_trans s.2 t.2⟩) (hist s).1)

theorem banditStepKernel_def {d T : ℕ} {A : Finset (Fin d → ℝ)}
    (alg : BanditLearner A T) (R : Fin T → Fin d → ℝ) :
    banditStepKernel alg R =
      fun t hist ↦
        alg t hist (fun s : Fin t ↦ dotProduct (R ⟨s.1, lt_trans s.2 t.2⟩) (hist s).1) := by rfl

@[simp]
theorem banditStepKernel_apply {d T : ℕ} {A : Finset (Fin d → ℝ)}
    (alg : BanditLearner A T) (R : Fin T → Fin d → ℝ) (t : Fin T) (hist : Fin t → A) :
    banditStepKernel alg R t hist =
      alg t hist (fun s : Fin t ↦ dotProduct (R ⟨s.1, lt_trans s.2 t.2⟩) (hist s).1) := by rfl

/-- The trajectory probability mass function over action sequences `Fin T → A` induced by a
causal bandit learner `alg` interacting with oblivious rewards `R`. -/
@[nolint defsWithUnderscore]
noncomputable def banditTrajectoryPMF {d T : ℕ} {A : Finset (Fin d → ℝ)}
    (alg : BanditLearner A T) (R : Fin T → Fin d → ℝ) : PMF (Fin T → A) :=
  ProbabilityTheory.causalTrajectoryPMF (banditStepKernel alg R)

theorem banditTrajectoryPMF_def {d T : ℕ} {A : Finset (Fin d → ℝ)}
    (alg : BanditLearner A T) (R : Fin T → Fin d → ℝ) :
    banditTrajectoryPMF alg R =
      ProbabilityTheory.causalTrajectoryPMF (banditStepKernel alg R) := by rfl

/-- Product formula for the trajectory probabilities of a causal bandit learner. -/
theorem banditTrajectoryPMF_toReal_apply {d T : ℕ} {A : Finset (Fin d → ℝ)}
    (alg : BanditLearner A T) (R : Fin T → Fin d → ℝ) (ω : Fin T → A) :
    (banditTrajectoryPMF alg R ω).toReal =
      ∏ t : Fin T, (banditStepKernel alg R t (takePrefix t ω) (ω t)).toReal :=
  causalTrajectoryPMF_toReal_apply (banditStepKernel alg R) ω

/-- Specialization of the causal tower lemma to combinatorial bandit trajectories. -/
theorem expect_bandit_cond_step {d T : ℕ} {A : Finset (Fin d → ℝ)}
    (alg : BanditLearner A T) (R : Fin T → Fin d → ℝ) (t : Fin T)
    (g : (Fin t → A) → A → ℝ) :
    ∑ ω : Fin T → A, (banditTrajectoryPMF alg R ω).toReal * g (takePrefix t ω) (ω t) =
      ∑ ω : Fin T → A, (banditTrajectoryPMF alg R ω).toReal *
        ∑ M : A, (banditStepKernel alg R t (takePrefix t ω) M).toReal *
          g (takePrefix t ω) M :=
  sum_causalTrajectoryPMF_mul_step (banditStepKernel alg R) t g

/-- Prefix-factored conditional expectation identity for combinatorial bandit trajectories. -/
theorem expect_bandit_cond_prefix_mul_step {d T : ℕ} {A : Finset (Fin d → ℝ)}
    (alg : BanditLearner A T) (R : Fin T → Fin d → ℝ) (t : Fin T)
    (f : (Fin t → A) → ℝ) (g : (Fin t → A) → A → ℝ) :
    ∑ ω : Fin T → A,
        (banditTrajectoryPMF alg R ω).toReal * (f (takePrefix t ω) * g (takePrefix t ω) (ω t)) =
      ∑ ω : Fin T → A, (banditTrajectoryPMF alg R ω).toReal *
        (f (takePrefix t ω) *
          ∑ M : A, (banditStepKernel alg R t (takePrefix t ω) M).toReal *
            g (takePrefix t ω) M) :=
  sum_causalTrajectoryPMF_mul_prefix_mul_step (banditStepKernel alg R) t f g

/-- Embeds a causal bandit learner `alg` into a causal full-information learner that evaluates
only the realized bandit scalar payoffs $R_s \cdot M_s$. -/
@[nolint defsWithUnderscore]
def banditToFullInfoLearner {d T : ℕ} {A : Finset (Fin d → ℝ)} (alg : BanditLearner A T) :
    (t : Fin T) → (Fin t → A) → (Fin t → Fin d → ℝ) → PMF A :=
  fun t histA histR ↦ alg t histA (fun s ↦ dotProduct (histR s) (histA s).1)

theorem banditToFullInfoLearner_def {d T : ℕ} {A : Finset (Fin d → ℝ)}
    (alg : BanditLearner A T) :
    banditToFullInfoLearner alg =
      fun t histA histR ↦ alg t histA (fun s ↦ dotProduct (histR s) (histA s).1) := by rfl

@[simp]
theorem fullInfoTrajectoryPMF_banditToFullInfoLearner {d T : ℕ} {A : Finset (Fin d → ℝ)}
    (alg : BanditLearner A T) (R : Fin T → Fin d → ℝ) :
    ProbabilityTheory.fullInfoTrajectoryPMF (banditToFullInfoLearner alg) R =
      banditTrajectoryPMF alg R := by
  rw [ProbabilityTheory.fullInfoTrajectoryPMF_def, banditTrajectoryPMF_def]
  rfl

/-! ### 3. External Regret and Swap Regret in Combinatorial Bandits -/

/-- Expected external regret of a combinatorial bandit learner against the best fixed action in
hindsight over horizon $T$. -/
@[nolint defsWithUnderscore]
noncomputable def combExternalRegret {d T : ℕ} {A : Finset (Fin d → ℝ)} (hA : A.Nonempty)
    (alg : BanditLearner A T) (R : Fin T → Fin d → ℝ) : ℝ :=
  A.sup' hA (fun Mstar ↦ ∑ t : Fin T, dotProduct (R t) Mstar) -
    ∑ ω : Fin T → A, (banditTrajectoryPMF alg R ω).toReal * ∑ t : Fin T, dotProduct (R t) (ω t).1

theorem combExternalRegret_def {d T : ℕ} {A : Finset (Fin d → ℝ)} (hA : A.Nonempty)
    (alg : BanditLearner A T) (R : Fin T → Fin d → ℝ) :
    combExternalRegret hA alg R =
      A.sup' hA (fun Mstar ↦ ∑ t : Fin T, dotProduct (R t) Mstar) -
        ∑ ω : Fin T → A, (banditTrajectoryPMF alg R ω).toReal *
          ∑ t : Fin T, dotProduct (R t) (ω t).1 := by rfl

/-- Expected swap regret of a combinatorial bandit learner with respect to a specific swap map
$\varphi : A \to A$. -/
@[nolint defsWithUnderscore]
noncomputable def combSwapRegretFor {d T : ℕ} {A : Finset (Fin d → ℝ)}
    (alg : BanditLearner A T) (R : Fin T → Fin d → ℝ) (φ : A → A) : ℝ :=
  ∑ ω : Fin T → A, (banditTrajectoryPMF alg R ω).toReal *
    ∑ t : Fin T, (dotProduct (R t) (φ (ω t)).1 - dotProduct (R t) (ω t).1)

theorem combSwapRegretFor_def {d T : ℕ} {A : Finset (Fin d → ℝ)}
    (alg : BanditLearner A T) (R : Fin T → Fin d → ℝ) (φ : A → A) :
    combSwapRegretFor alg R φ =
      ∑ ω : Fin T → A, (banditTrajectoryPMF alg R ω).toReal *
        ∑ t : Fin T, (dotProduct (R t) (φ (ω t)).1 - dotProduct (R t) (ω t).1) := by rfl

/-- Worst-case expected swap regret of a combinatorial bandit learner over all swap functions
$\varphi : A \to A$. -/
@[nolint defsWithUnderscore]
noncomputable def combSwapRegret {d T : ℕ} {A : Finset (Fin d → ℝ)} (hA : A.Nonempty)
    (alg : BanditLearner A T) (R : Fin T → Fin d → ℝ) : ℝ := by
  classical
  have : Nonempty A := hA.to_subtype
  exact Finset.univ.sup' Finset.univ_nonempty (combSwapRegretFor alg R)

/-- `combSwapRegret` dominates `combSwapRegretFor alg R φ` for every transformation $\varphi$. -/
theorem le_combSwapRegret {d T : ℕ} {A : Finset (Fin d → ℝ)} (hA : A.Nonempty)
    (alg : BanditLearner A T) (R : Fin T → Fin d → ℝ) (φ : A → A) :
    combSwapRegretFor alg R φ ≤ combSwapRegret hA alg R := by
  classical
  have : Nonempty A := hA.to_subtype
  change combSwapRegretFor alg R φ ≤
    Finset.univ.sup' Finset.univ_nonempty (combSwapRegretFor alg R)
  exact Finset.le_sup' (combSwapRegretFor alg R) (Finset.mem_univ φ)

/-- Universal upper-bound characterization of `combSwapRegret`. -/
theorem combSwapRegret_le_iff {d T : ℕ} {A : Finset (Fin d → ℝ)} (hA : A.Nonempty)
    (alg : BanditLearner A T) (R : Fin T → Fin d → ℝ) {B : ℝ} :
    combSwapRegret hA alg R ≤ B ↔ ∀ φ : A → A, combSwapRegretFor alg R φ ≤ B := by
  classical
  have : Nonempty A := hA.to_subtype
  refine ⟨fun h φ ↦ (le_combSwapRegret hA alg R φ).trans h, fun h ↦ ?_⟩
  obtain ⟨φ, _, hφ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (combSwapRegretFor alg R)
  change Finset.univ.sup' Finset.univ_nonempty (combSwapRegretFor alg R) ≤ B
  exact hφ ▸ h φ

@[simp]
theorem combSwapRegretFor_id {d T : ℕ} {A : Finset (Fin d → ℝ)}
    (alg : BanditLearner A T) (R : Fin T → Fin d → ℝ) :
    combSwapRegretFor alg R id = 0 := by
  simp [combSwapRegretFor_def]

/-- Combinatorial swap regret is always nonnegative. -/
theorem combSwapRegret_nonneg {d T : ℕ} {A : Finset (Fin d → ℝ)} (hA : A.Nonempty)
    (alg : BanditLearner A T) (R : Fin T → Fin d → ℝ) :
    0 ≤ combSwapRegret hA alg R := by
  simpa using le_combSwapRegret hA alg R id

/-- Combinatorial swap regret dominates combinatorial external regret. -/
theorem combExternalRegret_le_combSwapRegret {d T : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : A.Nonempty) (alg : BanditLearner A T) (R : Fin T → Fin d → ℝ) :
    combExternalRegret hA alg R ≤ combSwapRegret hA alg R := by
  have : Nonempty A := hA.to_subtype
  rw [combExternalRegret_def, sub_le_iff_le_add]
  refine Finset.sup'_le hA _ fun Mstar hM ↦ ?_
  calc
    (∑ t : Fin T, dotProduct (R t) Mstar)
      = (∑ ω : Fin T → A, (banditTrajectoryPMF alg R ω).toReal *
          ∑ t : Fin T, (dotProduct (R t) Mstar - dotProduct (R t) (ω t).1)) +
        ∑ ω : Fin T → A, (banditTrajectoryPMF alg R ω).toReal *
          ∑ t : Fin T, dotProduct (R t) (ω t).1 := by
        rw [← Finset.sum_add_distrib]
        have hcongr : ∀ ω : Fin T → A,
            (banditTrajectoryPMF alg R ω).toReal *
                (∑ t : Fin T, (dotProduct (R t) Mstar - dotProduct (R t) (ω t).1)) +
              (banditTrajectoryPMF alg R ω).toReal *
                (∑ t : Fin T, dotProduct (R t) (ω t).1) =
              (banditTrajectoryPMF alg R ω).toReal * ∑ t : Fin T, dotProduct (R t) Mstar := by
          intro ω
          rw [← mul_add, Finset.sum_sub_distrib, sub_add_cancel]
        simp_rw [hcongr, ← Finset.sum_mul]
        rw [PMF.sum_toReal_eq_one, one_mul]
    _ = combSwapRegretFor alg R (fun _ ↦ ⟨Mstar, hM⟩) +
        ∑ ω : Fin T → A, (banditTrajectoryPMF alg R ω).toReal *
          ∑ t : Fin T, dotProduct (R t) (ω t).1 := by
        rw [combSwapRegretFor_def]
    _ ≤ combSwapRegret hA alg R +
        ∑ ω : Fin T → A, (banditTrajectoryPMF alg R ω).toReal *
          ∑ t : Fin T, dotProduct (R t) (ω t).1 := by
        gcongr
        exact le_combSwapRegret hA alg R (fun _ ↦ ⟨Mstar, hM⟩)

/-- Swap regret against any fixed transformation under $[0, 1]$-bounded rewards is at most $T$. -/
theorem combSwapRegretFor_le_horizon {d T : ℕ} {A : Finset (Fin d → ℝ)}
    (alg : BanditLearner A T) {R : Fin T → Fin d → ℝ} (hR : IsValidRewardSeq A R)
    (φ : A → A) : combSwapRegretFor alg R φ ≤ (T : ℝ) := by
  by_cases hA : A.Nonempty
  · have : Nonempty A := hA.to_subtype
    rw [combSwapRegretFor_def]
    calc
      ∑ ω : Fin T → A, (banditTrajectoryPMF alg R ω).toReal *
          ∑ t : Fin T, (dotProduct (R t) (φ (ω t)).1 - dotProduct (R t) (ω t).1)
        ≤ ∑ ω : Fin T → A, (banditTrajectoryPMF alg R ω).toReal * (T : ℝ) := by
          refine Finset.sum_le_sum fun ω _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          calc
            ∑ t : Fin T, (dotProduct (R t) (φ (ω t)).1 - dotProduct (R t) (ω t).1)
              ≤ ∑ _t : Fin T, (1 : ℝ) := by
                refine Finset.sum_le_sum fun t _ ↦ ?_
                linarith [hR.le_one t (φ (ω t)).2, hR.nonneg t (ω t).2]
            _ = (T : ℝ) := by simp
      _ = (T : ℝ) := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  · cases T with
    | zero => simp [combSwapRegretFor_def]
    | succ T' =>
      have : IsEmpty (Fin (T' + 1) → A) := ⟨fun ω ↦ hA ⟨(ω 0).1, (ω 0).2⟩⟩
      simp only [combSwapRegretFor_def, Finset.univ_eq_empty, Finset.sum_empty]
      positivity

/-- Worst-case swap regret under $[0, 1]$-bounded rewards never exceeds the horizon $T$. -/
theorem combSwapRegret_le_horizon {d T : ℕ} {A : Finset (Fin d → ℝ)} (hA : A.Nonempty)
    (alg : BanditLearner A T) {R : Fin T → Fin d → ℝ} (hR : IsValidRewardSeq A R) :
    combSwapRegret hA alg R ≤ (T : ℝ) :=
  (combSwapRegret_le_iff hA alg R).mpr (combSwapRegretFor_le_horizon alg hR)

/-- Full-information swap regret of `banditToFullInfoLearner alg` equals `combSwapRegret` of `alg`.
-/
@[simp]
theorem fullInfoSwapRegretFor_banditToFullInfoLearner {d T : ℕ} {A : Finset (Fin d → ℝ)}
    (alg : BanditLearner A T) (R : Fin T → Fin d → ℝ) (φ : A → A) :
    ProbabilityTheory.fullInfoSwapRegretFor (banditToFullInfoLearner alg) R φ =
      combSwapRegretFor alg R φ := by
  rw [ProbabilityTheory.fullInfoSwapRegretFor_def, combSwapRegretFor_def,
    fullInfoTrajectoryPMF_banditToFullInfoLearner]

/-- Worst-case full-information swap regret of `banditToFullInfoLearner alg` coincides with
`combSwapRegret hA alg R`. -/
@[simp]
theorem fullInfoSwapRegret_banditToFullInfoLearner {d T : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : A.Nonempty) (alg : BanditLearner A T) (R : Fin T → Fin d → ℝ) :
    ProbabilityTheory.fullInfoSwapRegret hA (banditToFullInfoLearner alg) R =
      combSwapRegret hA alg R := by
  apply le_antisymm
  · rw [ProbabilityTheory.fullInfoSwapRegret_le_iff hA]
    intro φ
    rw [fullInfoSwapRegretFor_banditToFullInfoLearner]
    exact le_combSwapRegret hA alg R φ
  · rw [combSwapRegret_le_iff hA]
    intro φ
    rw [← fullInfoSwapRegretFor_banditToFullInfoLearner]
    exact ProbabilityTheory.fullInfoSwapRegretFor_le_fullInfoSwapRegret hA _ R φ

/-! ### 4. Convex `PMF` Mixtures, Co-Occurrence Matrix, and Pseudo-Inverse Estimator -/

private theorem isProbDist_mix {α : Type*} [Fintype α] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (p μ : PMF α) :
    ProbabilityTheory.IsProbDist (fun a ↦ (1 - γ) * (p a).toReal + γ * (μ a).toReal) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun a ↦ add_nonneg (mul_nonneg (by linarith) ENNReal.toReal_nonneg)
    (mul_nonneg hγ0 ENNReal.toReal_nonneg), ?_⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, p.sum_toReal_eq_one,
    μ.sum_toReal_eq_one]
  ring

/-- Convex exploration mixture $(1 - \gamma) p + \gamma \mu$ of two probability mass functions on a
finite type for $\gamma \in [0, 1]$. -/
@[nolint defsWithUnderscore]
noncomputable def mixPMF {α : Type*} [Fintype α] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (p μ : PMF α) : PMF α :=
  (isProbDist_mix hγ0 hγ1 p μ).toPMF

@[simp]
theorem toReal_mixPMF_apply {α : Type*} [Fintype α] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (p μ : PMF α) (a : α) :
    (mixPMF hγ0 hγ1 p μ a).toReal = (1 - γ) * (p a).toReal + γ * (μ a).toReal :=
  ProbabilityTheory.IsProbDist.toReal_toPMF_apply (isProbDist_mix hγ0 hγ1 p μ) a

/-- Pointwise exploration lower bound $\gamma \mu(a) \le ((1 - \gamma) p + \gamma \mu)(a)$. -/
theorem mul_le_toReal_mixPMF_apply {α : Type*} [Fintype α] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (p μ : PMF α) (a : α) :
    γ * (μ a).toReal ≤ (mixPMF hγ0 hγ1 p μ a).toReal := by
  rw [toReal_mixPMF_apply]
  have hnonneg : 0 ≤ (1 - γ) * (p a).toReal :=
    mul_nonneg (by linarith) ENNReal.toReal_nonneg
  linarith

/-- Rank-one outer-product matrix $M M^\top$ of a vector $M \in \mathbb{R}^d$. -/
@[nolint defsWithUnderscore]
def outerProdMatrix {d : ℕ} (M : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ M i * M j

theorem outerProdMatrix_def {d : ℕ} (M : Fin d → ℝ) :
    outerProdMatrix M = Matrix.of fun i j ↦ M i * M j := by rfl

@[simp]
theorem outerProdMatrix_apply {d : ℕ} (M : Fin d → ℝ) (i j : Fin d) :
    outerProdMatrix M i j = M i * M j := by rfl

/-- `outerProdMatrix M` is symmetric. -/
theorem isSymm_outerProdMatrix {d : ℕ} (M : Fin d → ℝ) :
    (outerProdMatrix M).IsSymm := by
  ext i j
  simp [mul_comm]

/-- `outerProdMatrix M` is Hermitian over $\mathbb{R}$. -/
theorem isHermitian_outerProdMatrix {d : ℕ} (M : Fin d → ℝ) :
    (outerProdMatrix M).IsHermitian := by
  ext i j
  simp [mul_comm]

/-- Matrix-vector action $(M M^\top) x = (M \cdot x) M$. -/
theorem mulVec_outerProdMatrix {d : ℕ} (M x : Fin d → ℝ) :
    outerProdMatrix M *ᵥ x = (dotProduct M x) • M := by
  ext i
  simp only [Matrix.mulVec, dotProduct, outerProdMatrix_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Quadratic form $x^\top (M M^\top) x = (M \cdot x)^2$. -/
theorem dotProduct_outerProdMatrix_mulVec {d : ℕ} (M x : Fin d → ℝ) :
    dotProduct x (outerProdMatrix M *ᵥ x) = (dotProduct M x) ^ 2 := by
  rw [mulVec_outerProdMatrix, dotProduct_smul, smul_eq_mul, dotProduct_comm x M, sq]

/-- `outerProdMatrix M` is positive semidefinite. -/
theorem posSemidef_outerProdMatrix {d : ℕ} (M : Fin d → ℝ) :
    (outerProdMatrix M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_outerProdMatrix M, fun x ↦ ?_⟩
  simpa [dotProduct_outerProdMatrix_mulVec] using sq_nonneg (dotProduct M x)

/-- Action co-occurrence matrix $\Sigma(p) = \sum_{M \in A} p(M) M M^\top$. -/
@[nolint defsWithUnderscore]
noncomputable def coOccurrenceMatrix {d : ℕ} {A : Finset (Fin d → ℝ)} (p : PMF A) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ M : A, (p M).toReal • outerProdMatrix M.1

theorem coOccurrenceMatrix_def {d : ℕ} {A : Finset (Fin d → ℝ)} (p : PMF A) :
    coOccurrenceMatrix p = ∑ M : A, (p M).toReal • outerProdMatrix M.1 := by rfl

@[simp]
theorem coOccurrenceMatrix_apply {d : ℕ} {A : Finset (Fin d → ℝ)} (p : PMF A) (i j : Fin d) :
    coOccurrenceMatrix p i j = ∑ M : A, (p M).toReal * (M.1 i * M.1 j) := by
  simp [coOccurrenceMatrix_def, Matrix.sum_apply]

/-- Matrix-vector action of `coOccurrenceMatrix p`. -/
theorem mulVec_coOccurrenceMatrix {d : ℕ} {A : Finset (Fin d → ℝ)} (p : PMF A) (x : Fin d → ℝ) :
    coOccurrenceMatrix p *ᵥ x = ∑ M : A, ((p M).toReal * dotProduct M.1 x) • M.1 := by
  rw [coOccurrenceMatrix_def, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [Matrix.smul_mulVec, mulVec_outerProdMatrix, smul_smul]

/-- Quadratic form $x^\top \Sigma(p) x = \sum_{M \in A} p(M) (M \cdot x)^2$. -/
theorem dotProduct_coOccurrenceMatrix_mulVec {d : ℕ} {A : Finset (Fin d → ℝ)}
    (p : PMF A) (x : Fin d → ℝ) :
    dotProduct x (coOccurrenceMatrix p *ᵥ x) =
      ∑ M : A, (p M).toReal * (dotProduct M.1 x) ^ 2 := by
  rw [mulVec_coOccurrenceMatrix, dotProduct_sum]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [dotProduct_smul, smul_eq_mul, dotProduct_comm x M.1, mul_assoc, sq]

/-- `coOccurrenceMatrix p` is symmetric. -/
theorem isSymm_coOccurrenceMatrix {d : ℕ} {A : Finset (Fin d → ℝ)} (p : PMF A) :
    (coOccurrenceMatrix p).IsSymm := by
  ext i j
  simp [mul_comm (_ : ℝ)]

/-- `coOccurrenceMatrix p` is Hermitian over $\mathbb{R}$. -/
theorem isHermitian_coOccurrenceMatrix {d : ℕ} {A : Finset (Fin d → ℝ)} (p : PMF A) :
    (coOccurrenceMatrix p).IsHermitian := by
  ext i j
  simp [coOccurrenceMatrix_apply, mul_comm]

/-- `coOccurrenceMatrix p` is positive semidefinite. -/
theorem posSemidef_coOccurrenceMatrix {d : ℕ} {A : Finset (Fin d → ℝ)} (p : PMF A) :
    (coOccurrenceMatrix p).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_coOccurrenceMatrix p, fun x ↦ ?_⟩
  simpa [dotProduct_coOccurrenceMatrix_mulVec] using
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- Linearity of `coOccurrenceMatrix` under `mixPMF`. -/
theorem coOccurrenceMatrix_mixPMF {d : ℕ} {A : Finset (Fin d → ℝ)} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (p μ : PMF A) :
    coOccurrenceMatrix (mixPMF hγ0 hγ1 p μ) =
      (1 - γ) • coOccurrenceMatrix p + γ • coOccurrenceMatrix μ := by
  ext i j
  simp only [coOccurrenceMatrix_apply, toReal_mixPMF_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  ring

/-- Whenever a policy `p` dominates $\gamma \mu$ pointwise across actions, the difference
$\Sigma(p) - \gamma \Sigma(\mu)$ is positive semidefinite. -/
theorem posSemidef_coOccurrenceMatrix_sub_smul {d : ℕ} {A : Finset (Fin d → ℝ)}
    {p μ : PMF A} {γ : ℝ} (hle : ∀ M : A, γ * (μ M).toReal ≤ (p M).toReal) :
    (coOccurrenceMatrix p - γ • coOccurrenceMatrix μ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp [coOccurrenceMatrix_apply, mul_comm]
  · rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, sub_nonneg, dotProduct_coOccurrenceMatrix_mulVec,
      dotProduct_coOccurrenceMatrix_mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun M _ ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hle M) (sq_nonneg _)

/-- Pseudo-inverse reward vector estimator $\widetilde{R} = r \Sigma(p)^+ M$ for observed scalar
bandit reward $r \in \mathbb{R}$ and sampled action $M \in \mathbb{R}^d$. -/
@[nolint defsWithUnderscore]
noncomputable def rewardEstimate {d : ℕ} {A : Finset (Fin d → ℝ)}
    (p : PMF A) (r : ℝ) (M : Fin d → ℝ) : Fin d → ℝ :=
  r • ((coOccurrenceMatrix p).covariancePseudoInverse *ᵥ M)

theorem rewardEstimate_def {d : ℕ} {A : Finset (Fin d → ℝ)}
    (p : PMF A) (r : ℝ) (M : Fin d → ℝ) :
    rewardEstimate p r M = r • ((coOccurrenceMatrix p).covariancePseudoInverse *ᵥ M) := by rfl

@[simp]
theorem rewardEstimate_apply {d : ℕ} {A : Finset (Fin d → ℝ)}
    (p : PMF A) (r : ℝ) (M : Fin d → ℝ) (i : Fin d) :
    rewardEstimate p r M i = r * ((coOccurrenceMatrix p).covariancePseudoInverse *ᵥ M) i := by
  rfl

/-- One-step expectation of the Moore–Penrose reward estimator under sampling $M \sim p$:
$\mathbb{E}_{M \sim p}[(R \cdot M) \Sigma(p)^+ M] = (\Sigma(p)^+ \Sigma(p)) R$. -/
theorem sum_pmf_smul_rewardEstimate {d : ℕ} {A : Finset (Fin d → ℝ)}
    (p : PMF A) (R : Fin d → ℝ) :
    ∑ M : A, (p M).toReal • rewardEstimate p (dotProduct R M.1) M.1 =
      ((coOccurrenceMatrix p).covariancePseudoInverse * coOccurrenceMatrix p) *ᵥ R := by
  calc
    ∑ M : A, (p M).toReal • rewardEstimate p (dotProduct R M.1) M.1
      = ∑ M : A, ((p M).toReal * dotProduct M.1 R) •
          ((coOccurrenceMatrix p).covariancePseudoInverse *ᵥ M.1) := by
        refine Finset.sum_congr rfl fun M _ ↦ ?_
        rw [rewardEstimate_def, smul_smul, dotProduct_comm R M.1]
    _ = (coOccurrenceMatrix p).covariancePseudoInverse *ᵥ
          ∑ M : A, ((p M).toReal * dotProduct M.1 R) • M.1 := by
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun M _ ↦ ?_
        rw [Matrix.mulVec_smul]
    _ = ((coOccurrenceMatrix p).covariancePseudoInverse * coOccurrenceMatrix p) *ᵥ R := by
        rw [← mulVec_coOccurrenceMatrix, Matrix.mulVec_mulVec]

end Papers.arxiv_2602_02087
