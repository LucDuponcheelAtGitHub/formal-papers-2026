# Beyond Archimedean Intelligence: Toward an Intrinsic $p$-Adic Theory of Learning

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Bourama Toni (Department of Mathematics, Howard University)
- **Source**: `arXiv:2607.14562v1` (`main.tex`, staged snapshot dated 2026-07-16)
- **Umbrella module**: `Papers.arxiv_2607_14562` (`Papers/arxiv_2607_14562.lean`)
- **Axioms**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`s and zero external axiom pillars.

## Formalization Notes

Target source: `main.tex` (`arXiv:2607.14562`, source snapshot dated 2026-07-16).

### 1. Constant-Center Ball Subdivision on $\mathbb{Q}_p$ (Section 1, line 132)

- **Source location**: `main.tex`, Section 1, lines 130–133 (`arXiv:2607.14562`).
- **Note**: Line 132 displays the subdivision identity
  $$B_{p^n}[a] = \bigsqcup_{i=0}^{p-1} B_{p^{n-1}}[a], \qquad \forall B_{p^n}[a] \subset \mathbb{Q}_p,$$
  with the identical center $a$ across all $p$ terms on the right-hand side instead of shifting the child centers by $i \cdot p^{-n}$. For every prime $p$ (so $p \ge 2$), every center $a \in \mathbb{Q}_p$, and every $n \in \mathbb{Z}$, the $p$ balls on the right-hand side coincide and all contain $a$, so the family is not pairwise disjoint; furthermore, $a + p^{-n}$ belongs to $B_{p^n}[a]$ (since $|p^{-n}|_p = p^n$) but not to $\bigcup_{i=0}^{p-1} B_{p^{n-1}}[a]$ (since $p^n > p^{n-1}$). (Compare line 346 of the same text, where the corresponding subdivision on $\mathbb{Z}_p$ correctly includes the shift $+ j p^k$.)
- **Lean counterexample**: `PadicLearning.padic_closedBall_subdivision_unshifted_counterexample` in `Papers/arxiv_2607_14562/BallGeometry.lean` proves for every `[Fact p.Prime]`, `a : ℚ_[p]`, and `n : ℤ` both that `a + (p : ℚ_[p]) ^ (-n) ∈ Metric.closedBall a ((p : ℝ) ^ n)` while `a + (p : ℚ_[p]) ^ (-n) ∉ ⋃ _ : Fin p, Metric.closedBall a ((p : ℝ) ^ (n - 1))` (hence the two sets are unequal) and that the constant-center family fails `Pairwise Disjoint`.
- **Formalized statement**: `PadicLearning.padic_closedBall_subdivision_repaired` and `PadicLearning.padic_closedBall_subdivision_pairwiseDisjoint` in `Papers/arxiv_2607_14562/BallGeometry.lean` prove the exact disjoint partition
  $$B_{p^n}[a] = \bigsqcup_{i=0}^{p-1} B_{p^{n-1}}[a + i p^{-n}]$$
  for all primes $p$, all $a \in \mathbb{Q}_p$, and all $n \in \mathbb{Z}$.

## Source & Attribution

- **Title**: *Beyond Archimedean Intelligence: Toward an Intrinsic p-Adic Theory of Learning*
- **Author(s)**: Bourama Toni
- **Copyright**: Copyright © 2026 Bourama Toni (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.14562 (`arXiv:2607.14562`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Coverage

This formalization covers all formal mathematical definitions, ultrametric ball properties, axioms, propositions, tree-transition dynamics, and finite-truncation results of Sections 1, 4, 5, 6, and 8 on canonical $p$-adic and measure-theoretic types (`Padic p`, `PadicInt p`, `ZMod (p ^ N)`, `IsUltrametricDist`, and `MeasureTheory.ProbabilityMeasure`).

Sections 2, 3 (*Principle 3.1*), 7, 9 (*Open Mathematical Problems*), and 10 consist of conceptual motivation, programmatic exposition, open research directions, and hardware commentary rather than formal theorems, and are accordingly omitted from formalization.

## Section-to-Module Mapping

| Source Section | Content | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1, Section 4 (Def. 4.1, Axioms 4.1–4.3, 4.5) | Ultrametric ball dichotomies, clopenness, $\mathbb{Z}_p \cap \mathbb{Q}$, mod-$p$ partition, repaired $\mathbb{Q}_p$ subdivision, `padicBall`, intrinsic `padicBallDepth`, smallest common ball | `Papers.arxiv_2607_14562.BallGeometry` | `PadicLearning.padicInt_iUnion_closedBall_mod_p`, `PadicLearning.padic_closedBall_subdivision_repaired`, `PadicLearning.padic_closedBall_subdivision_unshifted_counterexample`, `PadicLearning.padicBall`, `PadicLearning.padicBallDepth`, `PadicLearning.smallestCommonPadicBall` |
| Section 4.2, Section 8 | Finite quotient space $\mathbb{X}_N = \mathbb{Z}/p^N\mathbb{Z}$ with quotient ultrametric $d_N$, truncation $\pi_N$, coset balls, cardinalities | `Papers.arxiv_2607_14562.TruncatedSpace` | `PadicLearning.TruncSpace`, `PadicLearning.truncDist`, `PadicLearning.truncProj`, `PadicLearning.truncProj_eq_sum_digits`, `PadicLearning.truncBall`, `PadicLearning.card_truncBall` |
| Section 4 (Axioms 4.1–4.6), Section 6 (Def. 6.1) | Abstract ultrametric information balls, `IntrinsicLearningSystem`, trajectories, `LearnsRelativeTo`, `IsIntrinsicFunctional`, observation pushforwards | `Papers.arxiv_2607_14562.IntrinsicSystem` | `PadicLearning.InformationBall`, `PadicLearning.IsSmallestCommonBall`, `PadicLearning.IntrinsicLearningSystem`, `PadicLearning.learningTrajectory`, `PadicLearning.LearnsRelativeTo`, `PadicLearning.IsIntrinsicFunctional`, `PadicLearning.isIntrinsicFunctional_of_ballPartition`, `PadicLearning.observationPushforward` |
| Section 4.2 | Congruence / prefix / ball `TFAE`, `commonPrefixDepth` = $p$-adic valuation = smallest common ball depth, $\pi_N$ preservation and hierarchy order isomorphism | `Papers.arxiv_2607_14562.PrefixCorrespondence` | `PadicLearning.prefix_ball_tfae`, `PadicLearning.prefix_ball_tfae_of_digits`, `PadicLearning.commonPrefixDepth`, `PadicLearning.commonPrefixDepth_eq_enatVal`, `PadicLearning.commonPrefixDepth_toNat_eq_padicBallDepth`, `PadicLearning.truncBallOrderIso` |
| Section 5, Section 6 | Rooted $p$-ary ball tree $\mathcal{T}_p$, stochastic transition rules $T_\Theta$, Haar probability measure, redistribution $\mathcal{L}_{T,k}$, $\mathbb{Z}_p$ learning system and witnesses | `Papers.arxiv_2607_14562.BallTreeDynamics` | `PadicLearning.PadicBallNode`, `PadicLearning.TreeTransitionRule`, `PadicLearning.padicIntHaarProb`, `PadicLearning.treeRedistribute`, `PadicLearning.treeRedistribute_uniform_haar`, `PadicLearning.padicLearningSystem`, `PadicLearning.ballCollisionIndex`, `PadicLearning.isIntrinsicFunctional_ballCollisionIndex`, `PadicLearning.learnsRelativeTo_padicLearningSystem_focused`, `PadicLearning.not_isIntrinsicFunctional_coordDiff` |
| Section 8 | Finite learning system $\mathfrak{L}_p^{(N)}$, finite Haar and ball measures, finite collision functional, exact projection commutation $\mathfrak{L}_p \to \mathfrak{L}_p^{(N)}$ | `Papers.arxiv_2607_14562.FiniteLearning` | `PadicLearning.truncNodeBall`, `PadicLearning.truncUniformProb`, `PadicLearning.map_truncProj_padicIntHaarProb`, `PadicLearning.truncTreeRedistribute`, `PadicLearning.map_truncProj_treeRedistribute`, `PadicLearning.truncLearningSystem`, `PadicLearning.truncBallCollisionIndex`, `PadicLearning.isIntrinsicFunctional_truncBallCollisionIndex`, `PadicLearning.learningTrajectory_map_truncProj`, `PadicLearning.learnsRelativeTo_trunc_iff` |
