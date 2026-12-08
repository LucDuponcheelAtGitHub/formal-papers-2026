# Formalization of Two Fixed-Point Algorithms in Hilbert Spaces (`arXiv:2602.17064v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Yifan Bai,
Yantao Li, Jian Yu, and Jingwei Liang, *"Formalization of Two Fixed-Point Algorithms in Hilbert
Spaces"* (`arXiv:2602.17064v1`, source: `main.tex`).

### 1. Identity vs. Reflection Counterexample for Picard Iteration (`main.tex`, line 120)

- **Source location**: `main.tex` (`arXiv:2602.17064v1`),
  Section 1.1 (*Iterative schemes*), line 120:
  > *"However, as mentioned in [bauschke2011convex], when $T$ is simply nonexpansive
  > (Definition 3.1), e.g. $T = \mathrm{Id}$ being the identity operator of $\mathcal{H}$,
  > Picard iteration fails to converge."*
- **Note**: For the identity map $T = \mathrm{Id}$ on any normed space $E$, every Picard
  iterate satisfies $\mathrm{Id}^n(x_0) = x_0$ and therefore converges to $x_0$ for every initial
  point $x_0 \in E$.
- **Lean counterexample**: `Papers.arxiv_2602_17064.tendsto_iterate_id`
  (`Papers/arxiv_2602_17064/Iterations.lean`) proves
  `Filter.Tendsto (fun n ↦ (id : E → E)^[n] x₀) Filter.atTop (nhds x₀)` for every $x_0 \in E$
  in any `NormedAddCommGroup E`.
- **Standard mathematical correction**: The canonical nonexpansive operator (cited in
  Bauschke–Combettes [bauschke2011convex]) for which Picard iteration fails to converge is the
  reflection $T(x) = -x$ ($-\mathrm{Id}$), which is `1`-Lipschitz (`lipschitzWith_one_neg_id`),
  has fixed point $0$, and produces the oscillating orbit $x_n = (-1)^n v$ whenever $v \ne 0$.
  `Papers.arxiv_2602_17064.not_exists_tendsto_iterate_neg`
  (`Papers/arxiv_2602_17064/Iterations.lean`) proves that no limit $p \in E$ exists for
  `fun n ↦ ((fun x : E ↦ -x)^[n] v)` whenever `v ≠ 0` in any real normed space `E`.

## Source & Attribution

- **Title**: *Formalization of Two Fixed-Point Algorithms in Hilbert Spaces*
- **Author(s)**: Yifan Bai, Yantao Li, Jian Yu, Jingwei Liang
- **Copyright**: Copyright © 2026 Yifan Bai, Yantao Li, Jian Yu, and Jingwei Liang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.17064 (`arXiv:2602.17064v1`, submitted 2026-02-19); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, lemmas, theorems, corollaries, and
proof arguments in `main.tex` (`arXiv:2602.17064v1`), placed
strictly inside `namespace Papers.arxiv_2602_17064` and built on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers.

- **Generalizations over the preprint**:
  - Weak compactness extraction (`exists_mem_weakSeqClusterSet_of_isBounded_norm`,
    `exists_mem_weakSeqClusterSet_of_exists_norm_le`), cluster-point weak convergence
    (`exists_tendstoWeakly_of_exists_norm_le_of_subsingleton_weakSeqClusterSet`), Opial weak
    convergence for Fejér monotone sequences (`existsUnique_mem_tendstoWeakly_of_isFejerMonotone`),
    Groetsch's KM theorem (`groetsch_theorem`, `groetsch_convergence`), and Halpern's strong
    convergence theorem (`halpern_convergence`, `halpern_convergence_iterate`) are proved for
    **arbitrary real Hilbert spaces** without `[SeparableSpace H]`, using weak compactness in
    reflexive Banach spaces rather than a separable diagonal argument.
  - The one-step KM descent inequality (`KM.norm_succ_sub_sq_le`, `krasnoselskiiMann_succ_sub_sq_le`)
    omits the unused divergence hypothesis `hα2`.
  - Halpern's convergence theorems (`halpern_convergence`, `halpern_convergence_iterate`) omit
    the redundant `D.Nonempty` and `∀ n, alg.x n ∈ D` hypotheses (which follow from convexity and
    invariance) and generalize weights from `Set.Ioo 0 1` to `Set.Icc 0 1`.
- **Note**: One statement typo in Section 1.1 (`T = Id` vs. `T = -Id` for Picard
  non-convergence) is documented with a compiling Lean counterexample and corrected statement in
  `## Formalization Notes`.

## Module Map

| Module | Paper Section | Core Contents |
|:--- |:--- |:--- |
| [WeakTopology.lean](Papers/arxiv_2602_17064/WeakTopology.lean) | Section 2 | `TendstoWeakly`, `IsWeaklyClosed`, `IsWeaklySeqClosed`, `IsWeaklyCompact`, inner-product characterization, norm boundedness and weak lower semicontinuity, mixed inner-product convergence, finite-dim & Radon–Riesz characterizations, convex weak-closedness TFAE, `weakDualHomeomorph`, Banach–Alaoglu for closed balls, weak cluster points without separability, and `lp (fun _ : ℕ ↦ ℝ) 2` weak-vs-strong separation. |
| [Nonexpansive.lean](Papers/arxiv_2602_17064/Nonexpansive.lean) | Section 3.1 | `Optimization.IsQuasiNonexpansiveOn` bridges, `LipschitzOnWith 1` → quasi-nonexpansiveness, half-space intersection formula and closedness/convexity of `Fix T ∩ D`, `IsDemiclosedAt`/`IsDemiclosedOn`, Browder's demiclosedness principle (`browder_demiclosed_principle`), weak-limit fixed-point lemmas, and separation witnesses on `[-1, 1]` and `lp (fun _ : ℕ ↦ ℝ) 2`. |
| [Iterations.lean](Papers/arxiv_2602_17064/Iterations.lean) | Sections 1.1, 3.2, 4.2 (Case 2) | Metric nonexpansiveness equivalences, `tendsto_iterate_id` & `not_exists_tendsto_iterate_neg`, bundled `KM` and `Halpern` structures, convex-domain invariance, `halpernIterate`, and Case 2 trajectory synchronization (`halpern_norm_diff_bound`, `halpern_prod_norm_diff_tendsto_zero`, `tendsto_sub_halpernIterate_zero`). |
| [KrasnoselskiiMann.lean](Papers/arxiv_2602_17064/KrasnoselskiiMann.lean) | Section 4.1 | `IsFejerMonotone` with boundedness, distance-limit convergence, and Opial weak convergence (`existsUnique_mem_tendstoWeakly_of_isFejerMonotone`); one-step KM squared-norm descent (`KM.norm_succ_sub_sq_le`), residual antitonicity and asymptotic regularity, Groetsch's theorem (`groetsch_theorem`, `groetsch_convergence`), and the `lp (fun _ : ℕ ↦ ℝ) 2` joint-satisfiability example `groetsch_neg_lp_closedBall`. |
| [Halpern.lean](Papers/arxiv_2602_17064/Halpern.lean) | Section 4.2 | Xu's scalar recurrence lemmas, Hilbert projection onto `Fix T ∩ D` (`exists_proj_fixedPoints_inter`), Steps 1–4 for the anchor trajectory `x₀ = u` (including the Step 3 `limsup` bound without separability and the Step 4 `3ε + ‖x_m - p‖^2 exp(-∑ α_k)` bound), Case 2 synthesis (`halpern_convergence`, `halpern_convergence_iterate`), and the non-anchor `lp (fun _ : ℕ ↦ ℝ) 2` example `halpern_neg_lp_closedBall`. |
| [../arxiv-2602.17064.lean](Papers/arxiv_2602_17064/) | Root umbrella | Re-exports all five formalization modules. |

## Related formalizations

- **Companion Lean/Rocq/Coq formalization (Yifan Bai, Yantao Li, Jian Yu et al.)** ([https://github.com/TTony2019/fixed-point-iterations-in-lean](https://github.com/TTony2019/fixed-point-iterations-in-lean)) — Original Lean/Rocq/Coq formalization referenced in arXiv:2602.17064; this Lean 4 package is an independent AI-generated formalization from the paper.
