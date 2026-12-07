# Uncovering Latent Consensus in Heterogeneous Populations: The Mixture Linear Ordering Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2605.14596` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

Formalization notes for *Uncovering latent consensus in heterogeneous populations: The Mixture
Linear Ordering Problem* by Juan A. Aledo, Concepción Domínguez, Juan de Dios Jaime-Alcántara, and
Mercedes Landete (`arXiv:2605.14596`).

### 1. Arithmetic Slip in Section 2.1 (Example 2, `main.tex` lines 284–325)

- **Compiled source location (`arXiv:2605.14596`)**: Section 2.1 (*Motivation for heterogeneous
  groups*), unlabelled second `example` environment (`main.tex`, lines 311–325, specifically the
  displayed equation on line 322).
- **Note**: For the two-component latent decomposition of the 4-item running
  preference matrix from Example 1 with weights $\omega^1 = 0.9$ and
  $\omega^2 = 0.1$, the first latent ranking $1 \succ 2 \succ 3 \succ 4$ has LOP objective value
  $\tfrac{50}{9}$ and the second latent ranking $4 \succ 3 \succ 2 \succ 1$ has LOP objective value
  $6$. On line 322, the weighted objective value is written as
  $$0.9 \cdot \frac{50}{9} + 0.1 \cdot 6 = 5.4,$$
  whereas $0.9 \cdot \tfrac{50}{9} = 5$ and $0.1 \cdot 6 = 0.6$, so the exact value is $5.6$
  ($\tfrac{28}{5}$ rather than $\tfrac{27}{5}$). The qualitative conclusion of the example — that
  the two-group mixture strictly improves upon the single-ranking LOP optimum of $5$ — holds
  unchanged ($5 < 5.6$).
- **Verified Lean disproof and sharp evaluation (`Papers/arxiv_2605_14596/Defs.lean`)**:
  - `isMLOPFeasible_example2MLOPSolution`: verifies that `example2MLOPSolution` satisfies all
    standing and feasibility hypotheses of $\mathrm{MLOP}_2$ on the normalized 4-item preference
    matrix `exampleLOPMatrix` (`isNormalizedPrefMatrix_exampleLOPMatrix`).
  - `mlopObj_example2MLOPSolution_ne`: proves `mlopObj example2MLOPSolution ≠ 27 / 5`.
  - `mlopObj_example2MLOPSolution`: proves the exact value `mlopObj example2MLOPSolution = 28 / 5`.
  - `lopOptVal_lt_mlopOptVal_two_exampleLOPMatrix`: proves
    `lopOptVal exampleLOPMatrix < mlopOptVal 2 exampleLOPMatrix`.

## Source & Attribution

- **Title**: *Uncovering latent consensus in heterogeneous populations: The Mixture Linear Ordering Problem*
- **Author(s)**: Juan A. Aledo, Concepción Domínguez, Juan de Dios Jaime-Alcántara, Mercedes Landete
- **Copyright**: Copyright © 2026 Juan A. Aledo, Concepción Domínguez, Juan de Dios Jaime-Alcántara, Mercedes Landete (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.14596 (`arXiv:2605.14596v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, optimization models, structural lemmas,
propositions, corollaries, worked examples, algorithmic convergence and optimality guarantees, fit
and dispersion metrics, and empirical aggregation properties in Sections 2–6 of `arXiv:2605.14596`
inside `namespace Papers.arxiv_2605_14596`:

- **Standing conventions**: Preference matrices are modeled on `Matrix (Fin n) (Fin n) ℝ` with
  off-diagonal normalization `C r s + C s r = 1` and `0 ≤ C r s` (`IsNormalizedPrefMatrix C`),
  linear orders on `Fin n` are modeled via `Equiv.Perm (Fin n)` (with `σ r` denoting the item at
  rank `r`), and group counts satisfy `1 ≤ g` where nonemptiness of the feasible set is invoked.
  Results that divide by $\binom{n}{2}$ or eliminate the simplex constraint $\sum_{i=1}^g \omega^i = 1$
  via an off-diagonal pair $(r, s)$ with $r < s$ state the standing nontrivial-instance condition
  `2 ≤ n` explicitly (`IsExtendedMLOPFeasible.sum_ω_eq_one`,
  `IsExtendedMLOPFeasible.isMLOPFeasible_toMLOPSolution`, and properties of `mlopFit`).
- **Computational benchmarks**: Sections 5 and 6 also report numerical Gurobi/Python runtime tables,
  optimality gaps on synthetic Kendall-distance-bounded mixture instances, and empirical cluster
  interpretations on the Sushi Preference Dataset; those empirical solver experiments are outside
  the scope of deductive formalization, while every mathematical model, metric (`kendallDist`,
  `dispersionParam`, `mlopFit`), and empirical aggregation identity (`pairwiseCountMatrix`,
  `empiricalPrefMatrix`, exact latent realizability) used in Sections 5–6 is formalized and proved
  under standard Lean axioms.

## Section-to-Module Mapping

| Paper section | Lean module | Formalized content |
|:--- |:--- |:--- |
| Section 2 | `Papers/arxiv_2605_14596/Defs.lean` | Normalized preference matrices (`IsNormalizedPrefMatrix`), classical LOP over permutations and binary precedence variables (`lopOptVal`, `IsLOPBinaryOrder`, `IsUpperLOPBinaryOrder`, `sSup_lopBinaryObj_eq_lopOptVal`), $\mathrm{MLOP}_g$ (`MLOPSolution`, `IsMLOPFeasible`, `mlopObj`, `mlopOptVal`), Lemma 1 group-monotonicity (`mlopOptVal_le_succ`, `mlopOptVal_mono`), and Examples 1–3 (`exampleLOPMatrix`, `example2MLOPSolution`, `example3MLOPSolution`). |
| Sections 3.1–3.2 | `Papers/arxiv_2605_14596/Formulations.lean` | Extended MIP `\eqref{model:MLOP}` (`ExtendedMLOPVars`, `IsExtendedMLOPFeasible`), Proposition 1 (`IsExtendedMLOPFeasible.isMLOPFeasible_toMLOPSolution`, `extendedMLOPOptVal_eq_mlopOptVal`), Remark 1 symmetry breaking `\eqref{eq:sim}` (`sSup_mlopObj_antitone_eq_mlopOptVal`), Lemma 2 latent-variable elimination (`IsExtendedMLOPOptimal.sum_x_mul_y_eq_min`), compact formulations `\eqref{model:MLOP2}` (`mlop2OptVal_eq_mlopOptVal`), `\eqref{model:MLOP3}` (`mlop3OptVal_eq_mlopOptVal`), and `\eqref{model:MLOP_L1}` (`mlopOptVal_eq_choose_two_sub_mlopL1OptVal`), existence of optimal solutions (`exists_isMLOPOptimal`), and McCormick-linearized MILP `\eqref{model:MLOP4}` (`mccormick_iff_eq_mul`, `milp4OptVal_eq_mlopL1OptVal`, `mlopOptVal_eq_choose_two_sub_milp4OptVal`). |
| Section 3.3 | `Papers/arxiv_2605_14596/Polytope.lean` | Strictly upper-triangular $\ell_1$ space `UpperL1Space n` (`PiLp 1`), linear ordering vertices $\mathcal{L}$ (`linearOrderingVertices`), linear ordering polytope $\mathcal{P}$ (`linearOrderingPolytope`, `extremePoints_linearOrderingPolytope_eq`, `affineSpan_linearOrderingPolytope_eq_top`), $g$-group polytope union $\mathcal{P}_g$ (`restrictedLinearOrderingPolytope`), Proposition 2 (`upperMixtureL1Opt_eq_sInf_restrictedLinearOrderingPolytope`, `mlopL1OptVal_eq_sInf_restrictedLinearOrderingPolytope`), Corollary 1 (`restrictedLinearOrderingPolytope_eq_of_choose_add_one_le`, `mlopOptVal_eq_of_choose_add_one_le`), and Corollary 2 (`mlopL1OptVal_eq_sInf_linearOrderingPolytope_of_notMem_interior`, `mlopOptVal_eq_of_notMem_interior`). |
| Section 3.3 | `Papers/arxiv_2605_14596/PolytopeExamples.lean` | Three-item vertex characterization (`mem_linearOrderingVertices_three_iff`), explicit $H$-representation $[0,1]^3 \cap \{x_{12} + x_{23} - 1 \le x_{13} \le x_{12} + x_{23}\}$ (`mem_linearOrderingPolytope_three_iff`), interior Example 4 (`geomExample1Matrix` with optimal $\ell_1$ values $9/10, 1/5, 1/10, 0$ for $g = 1, 2, 3, \ge 4$), and exterior Example 5 (`geomExample2Matrix` with optimal $\ell_1$ values $1, 3/5, 2/5$ for $g = 1, 2, \ge 3$). |
| Sections 4–6 | `Papers/arxiv_2605_14596/Heuristic.lean` | Step 1 MILP `\eqref{model:Step1}` (`Step1Vars`, `exists_isStep1Optimal`, `step1_monotone_descent`), Step 2 LP `\eqref{model:Step2}` (`Step2Vars`, `exists_isStep2Optimal`, `step2_monotone_descent`), Algorithm 1 alternating-direction and multi-start heuristic (`altDirectionStep`, `altDirectionIter_cost_tendsto`, `altDirectionIter_terminates_tol`, `altDirectionStep_zero_improvement_iff_blockOptimal`, `multiStartHeuristic`, `mlopL1OptVal_le_multiStartHeuristic_cost`), Kendall-$\tau$ distance (`kendallDist`), dispersion parameter (`dispersionParam`), normalized fit (`mlopFit`, `mlopFit_eq_one_iff`), and empirical pairwise-count matrix aggregation (`pairwiseCountMatrix`, `empiricalPrefMatrix`, `isNormalizedPrefMatrix_empiricalPrefMatrix`, `empirical_exact_realizability`). |
| Umbrella | `Papers/arxiv_2605_14596.lean` | Re-exports all five modules above. |
