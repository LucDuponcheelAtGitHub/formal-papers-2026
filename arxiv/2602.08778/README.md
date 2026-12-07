# Partition Theorems for Ketonen–Solovay Largeness (`arXiv:2602.08778v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of Quentin Le Houérou and Ludovic Patey, *"Partition theorems for Ketonen-Solovay
largeness: Hardy-like version"* (`arXiv:2602.08778v2`).

## Formalization Notes

Three boundary-condition discrepancies at index `0` in `arXiv:2602.08778v2` (`main.tex`) are
documented with counterexamples and sharp statements below. (The `0`-exclusion
conditions for `lem:psn-nb-step`, `thm:epsilon0-pigeonhole`, `thm:splitting-property`,
`thm:pigeonhole-v1`, and `thm:pigeonhole-v2` are explicitly stated in `arXiv:2602.08778v2`, and
compiling sharpness witnesses at `0` are retained in [HardyLike.lean](Papers/arxiv_2602_08778/HardyLike.lean) and
[PartitionTheorem.lean](Papers/arxiv_2602_08778/PartitionTheorem.lean).)

### 1. One-step pseudo-norm lower bound at `n = 0` (`lem:one-step-psn`, `main.tex:148-150`)

- **Source statement**: Lemma `lem:one-step-psn` (`main.tex:148-150`, `arXiv:2602.08778v2`) states
  that for every $\alpha < \varepsilon_0$ and $n \in \mathbb{N}$,
  $\mathrm{psn}(\alpha) - 1 \le \mathrm{psn}(\{\alpha\}(n)) \le \max\{\mathrm{psn}(\alpha), n\}$.
- **Note**: While the upper bound holds for all $n \in \mathbb{N}$ (`one_step_psn_upper`), the
  lower bound fails at $n = 0$: for $\alpha = \omega^2 < \varepsilon_0$, the Ketonen–Solovay
  fundamental sequence gives $\{\omega^2\}(0) = \omega \cdot 0 = 0$, so
  $\mathrm{psn}(\{\omega^2\}(0)) = 0 < 1 = \mathrm{psn}(\omega^2) - 1$. Restricting to
  $n \ge 1$ makes the lower bound hold for all $\alpha < \varepsilon_0$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2602_08778.one_step_psn_zero_counterexample` in
    [HardyLike.lean](Papers/arxiv_2602_08778/HardyLike.lean) (recalling `Ordinal.ksPsn_ksFundSeq_omega0_sq_zero`).
  - Sharp statements: `Papers.arxiv_2602_08778.one_step_psn_lower` (with `1 ≤ n`) and
    `Papers.arxiv_2602_08778.one_step_psn_upper` (for all `n : ℕ`) in
    [HardyLike.lean](Papers/arxiv_2602_08778/HardyLike.lean).

### 2. Successor-step monotonicity of $\Rightarrow_x$ at `x = 0` (`lem:basic-arrow` (3), `main.tex:248-257`)

- **Source statement**: Lemma `lem:basic-arrow` (3) (`main.tex:248-257`, `arXiv:2602.08778v2`)
  states under the standing header $x \ge 0$ that if $\alpha \Rightarrow_x \beta$ and
  $\alpha > \beta + 1$, then $\alpha \Rightarrow_{x+1} \beta + 1$ (omitting the $x \ge 1$
  condition present in parts (4) and (5)).
- **Note**: At $x = 0$, take $\alpha = \omega^\omega$ and $\beta = 1$. Then
  $\{\omega^\omega\}(0) = \omega^{\{\omega\}(0)} = \omega^0 = 1$, so
  $\omega^\omega \Rightarrow_0 1$ and $1 + 1 < \omega^\omega$. However,
  $\{\omega^\omega\}(1) = \omega$, $\{\omega\}(1) = 1$, and $\{1\}(1) = 0$, so
  $\omega^\omega \not\Rightarrow_1 2$. Restricting to $x \ge 1$ makes part (3) valid for all
  $\alpha, \beta < \varepsilon_0$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2602_08778.basic_arrow_three_zero_counterexample` in
    [HardyLike.lean](Papers/arxiv_2602_08778/HardyLike.lean) (using `Ordinal.not_ksStep_omega0_opow_omega0_one_two`).
  - Sharp statement: `Papers.arxiv_2602_08778.basic_arrow_succ_step` (with `1 ≤ x`) in
    [HardyLike.lean](Papers/arxiv_2602_08778/HardyLike.lean).

### 3. Domination of primitive recursive functions at `F = {0}` (`thm:large-dominates-pr`, `main.tex:573-576`)

- **Source statement**: Theorem `thm:large-dominates-pr` (`main.tex:573-576`, `arXiv:2602.08778v2`)
  states that for every primitive recursive function $g : \mathbb{N} \to \mathbb{N}$, there is
  some $n \in \mathbb{N}$ such that for every $\omega^n$-large set $F$, $\max F > g(\min F)$.
- **Note**: The singleton $F = \{0\}$ is $\omega^n$-large for every $n \in \mathbb{N}$ (for
  $n = 0$ since $\{0\} \neq \emptyset$, and for $n \ge 1$ since $\{0\} \setminus \{0\} = \emptyset$
  is $(\omega^{n-1} \cdot 0)$-large). However, $\max \{0\} = 0$ and $\min \{0\} = 0$, so
  $\max \{0\} \not> g(\min \{0\})$ for every $g : \mathbb{N} \to \mathbb{N}$ (for instance,
  $g = \mathrm{id}$). Adding the boundary condition $1 \le \min F$ (`1 ≤ F.min' hF`) makes the
  theorem hold for all primitive recursive $g : \mathbb{N} \to \mathbb{N}$.
- **Counterexample and formalization**:
  - Counterexample at `F = {0}`: `isKSLarge_omega0_opow_succ_singleton_zero` in
    [RegularAndSparsity.lean](Papers/arxiv_2602_08778/RegularAndSparsity.lean) (together with `F = {0}` being
    $\omega^0$-large).
  - Sharp statement: `Papers.arxiv_2602_08778.large_dominates_primrec` (with `1 ≤ F.min' hF`) in
    [RegularAndSparsity.lean](Papers/arxiv_2602_08778/RegularAndSparsity.lean).

## Source & Attribution

- **Title**: Partition theorems for Ketonen-Solovay largeness: Hardy-like version
- **Authors**: Quentin Le Houérou, Ludovic Patey
- **Copyright**: Copyright © 2026 Quentin Le Houérou and Ludovic Patey (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2602.08778 (`arXiv:2602.08778v2`, `arXiv math.LO`, 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties of any kind, as set forth in
  Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv-2602.08778.lean`,
  `Papers/arxiv-2602.08778/*.lean`, `Papers/arxiv-2602.08778/README.md`, and
  `## Formalization Notes`) is an AI-generated translation and formalization of the
  mathematical definitions, theorems, and proofs of the preprint into Lean 4. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Carriers**: All definitions and theorems are stated on canonical `Ordinal.{u}` and `Finset ℕ`
  Ketonen–Solovay largeness carriers (`PaperLib.SetTheory.Ordinal.KetonenSolovay`,
  `PaperLib.SetTheory.Ordinal.KetonenSolovayStep`, and
  `PaperLib.SetTheory.Ordinal.KetonenSolovayLargeness`) and canonical multicolor Ramsey bounds
  (`PaperLib.Combinatorics.Ramsey.DiagonalBounds`).
- **Scope**: Formalizes all definitions, lemmas, propositions, corollaries, and main theorems from
  Sections 2 and 3 of `arXiv:2602.08778v2` (`main.tex:92-980`), including:
  - **Main Theorem 1 (`thm:epsilon0-pigeonhole`)**: Iterated Hessenberg-sum partition theorem for
    at-most-$\alpha$-large sets in $\mathbb{N} \setminus \{0\}$ below $\varepsilon_0$
    (`epsilon0_pigeonhole`), together with the splitting property (`splitting_property`) and
    pigeonhole principles (`pigeonhole_v1`, `pigeonhole_v2`).
  - **Main Theorem 2 (`thm:rt22-tight-bound`)**: Tight upper bound showing that for all
    $n, k \ge 1$, every $\omega^{kn + 3}$-large finite set $X \subseteq \mathbb{N}$ with
    $\min X \ge 17$ is $\mathsf{RT}^2_k$-$\omega^n$-large (`rt22_tight_bound`), proved via
    regular deconstruction (`regular_deconstruction`, `regular_deconstruction_improved`),
    enhanced pigeonhole and block stabilization (`pigeonhole_principle_enhanced_one`,
    `pigeonhole_principle_enhanced_two`, `new_stabilize_bounds_optimal`), fallow Erdős–Moser
    largeness (`em_k_large_one`, `em_k_large_two`, `em_k_large_three`, `em_n_add_three_large`),
    and transitive Ramsey bounds (`ketonen_solovay_revisited`, `trRT_nk_large`, `trRT_explicit`,
    `ads_2n_add_three_large`).

## Module Map

| Source section (`main.tex`) | Lean module | Key declarations (`Papers.arxiv_2602_08778`) |
|:--- |:--- |:--- |
| §2–2.1 Fundamental sequences & Hardy-like hierarchy (`92-300`) | [HardyLike.lean](Papers/arxiv_2602_08778/HardyLike.lean) | `mesh_evaluation`, `standard_sequence_vs_psn`, `one_step_psn_upper`, `one_step_psn_lower`, `standard_sequence_vs_psn_two`, `basic_arrow_*`, `hardyLike`, `ksPsn_add_le_of_hardyLike`, `ksPsn_add_lt_of_hardyLike`, `hardyLike_strictMono`, `hardyLike_isSome_of_apply`, `hardyLike_le_of_ksStep`, `le_of_hardyLike`, `hardyLike_add_of_cnfSeparated` |
| §2.1 One-step pigeonhole & optimal growth (`302-460`) | [HardyLikeStep.lean](Papers/arxiv_2602_08778/HardyLikeStep.lean) | `hardyLike_add_one_step_of_cnfSeparated`, `split_cantor_normal_form`, `hardyLike_nadd_one_step` |
| §2.2 Partition theorem below $\varepsilon_0$ (`462-533`) | [PartitionTheorem.lean](Papers/arxiv_2602_08778/PartitionTheorem.lean) | `setSucc`, `isKSAtMostLarge_iff_hardyLike_eq_none`, `epsilon0_pigeonhole`, `splitting_property`, `pigeonhole_v1`, `pigeonhole_v2` |
| §3–3.2 Regular largeness & sparsity (`567-693`) | [RegularAndSparsity.lean](Papers/arxiv_2602_08778/RegularAndSparsity.lean) | `largeness_below_omegaomega`, `regular_construction`, `IsKSSparse`, `large_dominates_primrec`, `omega2_mul_three_sparsity` |
| §3.2–3.3 Combinatorial definitions (`669-771`) | [CombinatorialDefs.lean](Papers/arxiv_2602_08778/CombinatorialDefs.lean), [CombinatorialLargeness.lean](Papers/arxiv_2602_08778/CombinatorialLargeness.lean) | `IsFunSparse`, `IsOmegaGLarge`, `ramseyNumber`, `IsHomogeneous`, `IsFallowOn`, `IsTransitiveOn`, `IsRTLarge`, `IsRT2Large`, `IsFEMLarge`, `IsTrRT2Large`, `IsADSLarge` |
| §3.1–3.2 Deconstruction (`610-719`) | [Deconstruction.lean](Papers/arxiv_2602_08778/Deconstruction.lean) | `regular_deconstruction`, `regular_deconstruction_improved`, `sparsity_simplified` |
| §3.4–3.5 Enhanced pigeonhole & grouping (`772-822`) | [GroupingPrinciple.lean](Papers/arxiv_2602_08778/GroupingPrinciple.lean) | `pigeonhole_principle_enhanced_one`, `pigeonhole_principle_enhanced_two`, `new_stabilize_bounds_optimal` |
| §3.6 Fallow Erdős–Moser (`825-868`) | [FallowEM.lean](Papers/arxiv_2602_08778/FallowEM.lean) | `em_k_large_one`, `em_k_large_two`, `em_k_large_three`, `em_n_add_three_large` |
| §3.7–3.8 Transitive colorings & $\mathsf{RT}^2_k$ (`887-980`) | [RamseyBounds.lean](Papers/arxiv_2602_08778/RamseyBounds.lean) | `ketonen_solovay_revisited`, `trRT_nk_large`, `trRT_explicit`, `ads_2n_add_three_large`, `rt22_largeness_revisited`, `rt22_tight_bound` |
