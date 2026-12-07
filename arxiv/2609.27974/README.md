# Splitting Algorithms Using Pairs Monotonicity to Solve the Sum of Two Non-monotone Operators Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Ba Khiet Le, Zakaria Mazgouri, and Michel Théra**,
*Splitting Algorithms Using Pairs Monotonicity to Solve the Sum of Two Non-monotone Operators
Problem* (`arXiv:2609.27974`, compiled source `Sum_LMT_2026.tex`,
lines 1–1621; version metadata file absent in source archive).

## Formalization Notes

The items below record statement and proof-step discrepancies observed when formalizing the
compiled portion of `Sum_LMT_2026.tex` (lines 1–1621; version
metadata not present in source directory). Each item includes an exact source reference, a
factual explanation, a compiling Lean counterexample on genuine Hilbert-space carriers satisfying
all standing and local assumptions of the paper, and the amended formulation used in the
formalization.

---

### 1. Theorem 4(ii), first assertion (`Sum_LMT_2026.tex`, , line 771)

**Source statement:**
> *"If $y^*$ is a weak cluster point of $(y_k)$ and the graph of $A+B$ is sequentially weak-to-strong closed, then $y^*\in S$."*

**Discrepancy:**
Unlike Opial's lemma (`lem:Opial`, line 476), which explicitly assumes *sequential* weak cluster
points, the statement of Theorem 4(ii) omits *"sequential"*. In an infinite-dimensional Hilbert
space, the weak topology is not first-countable, and under Assumption 3 a non-injective map `v`
permits `(y_k)` to be unbounded in `ker v`. An unbounded sequence can have a topological weak
cluster point (`MapClusterPt`) that is not the limit of any weakly convergent subsequence, so
sequential weak-to-strong closedness of `gra(A + B)` does not preclude a topological weak cluster
point outside `S`.

**Lean counterexample (`erratum_thm4_topological_weakClusterPt_not_mem_zeroSet` in
[`Errata.lean`](Papers/arxiv_2609_27974/Errata.lean)):**
On the real Hilbert space `H = lp (fun _ : ℕ ↦ ℝ) 2` with orthonormal basis `e_n`, set
`v x = x₀ e₀`, `A = v`, `γ = 1/2`, `L = 1`, `t_k = (1/2)(3/4)^k`,
`y_k = t_k e₀ + √(k + 1) e_{k+2}`, `x_0 = e₀`, `x_{k+1} = (3/4)^{k+1} e₀ + √(k + 1) e_{k+2}`,
and `B x = {0}` if `x ∈ {t e₀ + e₁ | t ∈ ℝ} ∪ {y_k | k ∈ ℕ}` and `∅` otherwise. Then `S = {e₁}`,
every standing and local hypothesis of Theorem 4 holds (including `IsSeqWeakToStrongClosed (A + B)`),
`(x_k, y_k)` satisfies Algorithm 2, and divergence of `∑ 1/(k + 1)` implies that `0 ∉ S` is a
topological weak cluster point of `(y_k)`.

**Amended statement:**
Restrict to *sequential* weak cluster points (`∃ φ, StrictMono φ ∧ y (φ k) ⇀ y*`), formalized in
`MonotoneOperator.algTwo_mem_zeroSet_of_tendsto_subseq_toWeakSpace` in
[`AlgorithmTwo.lean`](Papers/arxiv_2609_27974/AlgorithmTwo.lean).

---

### 2. Theorem 4(ii), proof step (`Sum_LMT_2026.tex`, lines 923–926)

**Source proof step:**
> *"Since the sequence $(\|v(x_{k+1})-v(x^*)\|)$ converges and $\|v(x_k)-v(y_k)\|\to 0$, the Lipschitz continuity of $v^{-1}$ implies that $(\|x_{k+1}-x^*\|)$ also converges..."*

**Discrepancy:**
Convergence of `(‖v(x_{k+1}) - v(x^*)‖)` together with Lipschitz continuity of `v⁻¹ : ran v → H`
yields boundedness of `(‖x_{k+1} - x^*‖)` and `‖x_k - y_k‖ → 0`, but does not imply that the scalar
sequence `(‖x_{k+1} - x^*‖)` converges.

**Lean counterexample (`erratum_thm4_proof_norm_step_counterexample` in
[`Errata.lean`](Papers/arxiv_2609_27974/Errata.lean)):**
On `EuclideanSpace ℝ (Fin 2)` with `v(a, b) = (a, 2 b)` (`1`-Lipschitz inverse), `x^* = 0`,
`x_{2k} = (1, 0)`, and `x_{2k+1} = (0, 1/2)`, `‖v(x_{k+1}) - v 0‖ = 1` is constant while
`‖x_{k+1} - 0‖` alternates between `1` and `1/2`.

**Repaired proof:**
The conclusion of Theorem 4(ii) (weak convergence of `(x_k)` to a point of `S`) remains true even
without assuming `v` is continuous. Formalized in `MonotoneOperator.algTwo_tendsto_toWeakSpace`
([`AlgorithmTwo.lean`](Papers/arxiv_2609_27974/AlgorithmTwo.lean)) by establishing Fejér-like monotonicity of `(v(x_k))`
toward every sequential weak cluster point of `(v(x_k))`, applying Opial's lemma to `(v(x_k))`,
and transferring weak convergence to `(x_k)` via a continuous linear extension of `v⁻¹` to
`closure (ran v)` precomposed with the orthogonal projection.

---

### 3. Remark 3.5(a) (`Sum_LMT_2026.tex`, , lines 965–966)

**Source remark:**
> *"At the end of (ii) in Theorem 4, if $v^{-1}:\mathrm{ran}\,v\to\mathcal{H}$ is not single-valued and Lipschitz continuous, but there exists a single-valued Lipschitz continuous selection $\widetilde v^{-1}$, then $v^{-1}$ can be replaced by $\widetilde v^{-1}$ and the same conclusion follows."*

**Discrepancy:**
Even when `v⁻¹` admits a single-valued Lipschitz selection `ṽ⁻¹ : ran v → H` and the second update
uses `ṽ⁻¹`, the first inclusion `y_k ∈ (γ B + v)⁻¹(v(x_k) - γ A(x_k))` leaves components in
`ker v` unconstrained, allowing `(y_k)` and `(x_k)` to diverge in norm.

**Lean counterexample (`erratum_remark35a_selection_unbounded` in [`Errata.lean`](Papers/arxiv_2609_27974/Errata.lean)):**
On `EuclideanSpace ℝ (Fin 2)` with `v(a, b) = (a, 0)`, Lipschitz selection `ṽ⁻¹(a, b) = (a, 0)`,
`A = v`, `B = {0}` (`S = {0} × ℝ`), and `γ = 1/2`, all hypotheses of Theorem 4 hold, yet
`y_k = ((1/2)(3/4)^k, k)` and `x_{k+1} = ((3/4)^{k+1}, k)` satisfy Algorithm 2 with `ṽ⁻¹` and
satisfy `‖x_{k+1}‖ ≥ k → ∞`, precluding weak convergence.

---

### 4. Theorem 3(b), proof inequality (`Sum_LMT_2026.tex`, , line 720)

**Source proof step:**
> *"where $\kappa := \gamma(2\alpha - \gamma L^2) > 0$. Since $\gamma < 2\alpha/L^2$, we also have $0 < \kappa < 1$."*

**Discrepancy:**
When `(A, v)` is nonconstant with `α = L` and `γ = 1 / L` (which satisfies `0 < γ < 2 α / L^2 = 2 / L`),
one obtains `κ = 1` rather than `κ < 1` (and when `v` is constant, `α` is unconstrained and `κ` may
exceed `1`).

**Lean witness (`erratum_thm3b_kappa_eq_one_witness` in [`Errata.lean`](Papers/arxiv_2609_27974/Errata.lean)):**
On `EuclideanSpace ℝ (Fin 2)` with `A = v = id` (`α = L = 1`), `B = {0}`, `S = {0}`, and
`γ = 1 < 2`, all hypotheses of Theorem 3(b) hold while `γ(2α - γ L^2) = 1`.

**Repaired proof:**
Theorem 3(b) holds as stated without `κ < 1`: when `1 - κ ≤ 0`, Algorithm 1 reaches `v(x*)` in a
single step (`v(x_{k+1}) = v(x*)`), yielding Q-linear convergence at any factor `q ∈ (0, 1)`.
Formalized in `MonotoneOperator.algOne_v_convergesQLinearly_of_isPairCocoercive_symm`
([`AlgorithmOne.lean`](Papers/arxiv_2609_27974/AlgorithmOne.lean)).

## Source & Attribution

- **Title**: *Splitting Algorithms Using Pairs Monotonicity to Solve the Sum of Two Non-monotone Operators Problem*
- **Author(s)**: Ba Khiet Le, Zakaria Mazgouri, Michel Théra
- **Copyright**: Copyright © 2026 Ba Khiet Le, Zakaria Mazgouri, Michel Théra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.27974 (`arXiv:2609.27974v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized theorems, proofs, numerical examples, and counterexamples are proved in Lean 4
using only the standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
additional axiomatic assumptions or open-conjecture hypotheses. Post-`\end{document}` draft text
(lines 1622–1726) and `%`-commented draft blocks in `Sum_LMT_2026.tex` are excluded.

The first assertion of Theorem 4(ii) (requiring weak cluster points of `(y_k)` to lie in `S`)
requires *sequential* weak cluster points in infinite-dimensional Hilbert spaces; see
`## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2609_27974/Errata.lean) for the corresponding counterexamples and
discrepancy notes. Numerical convergence plots (Figures 1–3) are not generated inside Lean; all
underlying analytical claims and admissibility bounds in Examples 1 and 2 are verified formally.

## Module Overview

- **Umbrella export**: [`Papers/arxiv_2609_27974.lean`](Papers/arxiv_2609_27974/)
- **General Hilbert-space foundations (`PaperLib.Optimization.PairMonotonicity`)**:
  pair monotonicity, pair strong monotonicity, pair Lipschitz continuity, pair cocoercivity,
  transformed and warped resolvents (single-valuedness, firm nonexpansiveness, contraction under
  strong monotonicity), $R$-continuity and the local compactness criterion for $R$-continuity at
  $0$, and the generalized Opial principle and bounded-below linear left-inverse weak transfer.
- **Algorithm 1 ([`AlgorithmOne.lean`](Papers/arxiv_2609_27974/AlgorithmOne.lean))**:
  generalized forward–backward iteration (`IsAlgOneSeq`), existence under `ran(γ B + v) = H`
  (`exists_isAlgOneSeq`), Theorem 1 (`algOne_tendsto_of_isPairStronglyMonotone`,
  `algOne_v_convergesQLinearly_of_isPairStronglyMonotone`,
  `algOne_convergesRLinearly_of_isPairStronglyMonotone`), Theorem 2
  (`algOne_v_convergesQLinearly_of_isSetPairStronglyMonotone`), and Theorem 3(a)–(b)
  (`algOne_apply_tendsto_of_isPairCocoercive`, `algOne_tendsto_of_isPairCocoercive`,
  `algOne_v_convergesQLinearly_of_isPairCocoercive_symm`,
  `algOne_convergesRLinearly_of_isPairCocoercive_symm`).
- **Algorithm 2 ([`AlgorithmTwo.lean`](Papers/arxiv_2609_27974/AlgorithmTwo.lean))**:
  generalized Tseng forward–backward–forward iteration (`IsAlgTwoSeq`), existence under
  Assumption 3 (`exists_isAlgTwoSeq`), Theorem 4(i) (`algTwo_tendsto_sub_v_zero`), sequential
  weak cluster-point form of Theorem 4(ii) (`algTwo_mem_zeroSet_of_tendsto_subseq_toWeakSpace`),
  weak convergence of `(x_k)` under Lipschitz `v⁻¹` (`algTwo_tendsto_toWeakSpace`), Theorem 4(iii)
  (`algTwo_tendsto_infDist_zero`), and Remark 3.5(b) (`zeroSet_opAdd_eq_of_opAdd_eq`).
- **Numerical Examples and Witnesses ([`Examples.lean`](Papers/arxiv_2609_27974/Examples.lean))**:
  formalization of Section 4 Examples 1 and 2 on `EuclideanSpace ℝ (Fin 3)` alongside joint
  non-monotone operator witnesses instantiating Theorems 2, 3(a), 3(b), and 4(ii).
- **Statement and Proof Notes ([`Errata.lean`](Papers/arxiv_2609_27974/Errata.lean))**:
  compiling Hilbert-space counterexamples for the items recorded in `## Formalization Notes`.
