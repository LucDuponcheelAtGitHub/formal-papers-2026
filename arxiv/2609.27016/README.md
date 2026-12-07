# Stochastic Appointment Scheduling with Patient-and-Time-Dependent Probability Distributions (`arXiv:2609.27016`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following minor index and arithmetic discrepancies were identified in `arXiv:2609.27016` (`POMS_Template_V1.tex`), along with compiling counterexamples in [`Examples.lean`](Papers/arxiv_2609_27016/Examples.lean):

1. **Terminal index and strict closing-time bound in Section 3.1 (lines 279 and 307–314)**:
   - The prose defining $z_{if_it_{i+1}}$ writes $f_i < O + L$ (line 279) and $i = |I| + 1$ for the terminal dummy slot condition, whereas the set definitions ($T$, $F_i$), constraints (4)–(5), and objective (1) use $f_i \le L + O$ (i.e., $f_i \in T$ with $\Pr(\max(t_i, f_{i-1}) + \tilde{d}_i > L + O) = 0$) and $i = |I|$ (since $I_0 = \{0, \dots, |I|\}$ and $T_{|I|+1} = \{\cdot\}$). Additionally, the terminal index $i = |I|$ in objective (1) has $t_{i+1} = \cdot$, for which the cost coefficients $c^p, c^d, c^o$ vanish.
   - `counterexample_strict_lt_closing_time` in [`Examples.lean`](Papers/arxiv_2609_27016/Examples.lean) constructs a horizon-feasible two-patient session with closing bound $M = 7$ ($L + O = 70$ minutes) where `exampleSched` ($x = (0, 3)$) yields a feasible Model (M1) solution with $z_{2,70,\cdot} = 1/4$ (so the strict-inequality sum over $f < 70$ is $3/4 \ne 1$) and every feasible Model (M1) solution satisfies $z_{2,70,\cdot} \ge 1/4 > 0$ (hence cannot vanish at $f_i = L + O$), confirming that $f_i \le L + O$ is required. The formalization uses $f_i \le L + O$, terminal stage $i = |I|$, and zero terminal dummy-slot cost.

2. **Waiting-cost no-show subscript in Section 3.2 (line 343)**:
   - Line 343 redefines the waiting-cost coefficient $c^p_{if_it_{i+1}}$ as $(1 - \pi_{it})\alpha^p [f_i - t_{i+1}]^+$ with subscript $it$ instead of $(1 - \pi_{(i+1)t_{i+1}})\alpha^p [f_i - t_{i+1}]^+$, even though $c^p_{if_it_{i+1}}$ represents the waiting cost of patient $i + 1$ scheduled at slot $t_{i+1}$.
   - `counterexample_noshow_wait_index` in [`Examples.lean`](Papers/arxiv_2609_27016/Examples.lean) exhibits a two-patient session where Patient 1 always attends ($\pi_{1,t} = 0$) and finishes at $20$, while Patient 2 is scheduled at $10$ with no-show probability $\pi_{2,10} = 1/2$. The true expected waiting cost is $5 = (1 - \pi_{2,10}) \cdot c^p_{1,20,10}$, whereas $(1 - \pi_{1,t}) \cdot c^p_{1,20,10} = 10 \ne 5$ for every $t$. The formalization weights `enhWaitCost` by $1 - \pi_{(i+1)t_{i+1}}$.

3. **Final transition arithmetic in Appendix Section 2 (lines 1548–1562, Eq. (S.14)–(S.15))**:
   - In the worked two-patient example ($\theta = 10$, $w_{1,0} = w_{2,30} = 1$, $\tilde{d}_1 \in \{20, 40\}$ w.p. $1/2$ each, $\tilde{d}_2 \in \{20, 30\}$ w.p. $1/2$ each), Equation (S.14) for $f = 70$ writes $z_{2,50,\cdot}$ on the right-hand side and includes a $\sum_{t_i \in T_i} z_{1(f \neq 40)(t_i)} \Pr(\dots)$ term, the subsequent prose states that $z_{1,40,30}\Pr(\max(30,40)+\tilde{d}_2 = 70)$ is zero and writes $0.5 = z_{1,20,40}$ while concluding $0.5 = z_{2,50,\cdot}$ in Equation (S.15), whereas Table 14 correctly lists $z_{2,50,\cdot} = 0.25$ and $z_{2,70,\cdot} = 0.25$.
   - `example_finishTime_probs` and `counterexample_appendix_final_transition` in [`Examples.lean`](Papers/arxiv_2609_27016/Examples.lean) verify all six probabilities in Table 14 and confirm that $z_{1,40,30} \Pr(\max(30,40) + \tilde{d}_2 = 70) = 1/4$ and $z_{2,70,\cdot} = z_{2,50,\cdot} = 1/4$.

## Source & Attribution

- **Title**: *Stochastic Appointment Scheduling with Patient-and-Time-Dependent Probability Distributions*
- **Author(s)**: Soheyl Khalilpourazari, Hossein Hashemi Doulabi
- **Copyright**: Copyright © 2026 Soheyl Khalilpourazari, Hossein Hashemi Doulabi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.27016 (`arXiv:2609.27016v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

This directory formalizes the mathematical formulation, Theorem 1 (model validity and optimization equivalence), the polynomial-size versus exponential-scenario bounds, the Sections 3.2–3.3 extensions (unpunctuality, no-shows, and reminder notifications), the SA0–SA4 / NS0–NS4 parameter hierarchies and show-up scaling (Sections 4.1.2–4.1.3 and 4.2.7), the Bailey and Modified Bailey baseline dominance results (Section 4.2.2), and the worked two-patient numerical example (Appendix Section 2, Table 14) from `arXiv:2609.27016` (`POMS_Template_V1.tex`).

All theorems in `Papers.arxiv_2609_27016` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical CPLEX runtime/gap benchmarks and simulation tables from Section 4.2 (`tab:CPLEXTABLE`, `tab:HSsimulations`, `tab:SAsimulations`, `tab:NSsimulations`, `tab:reminder`, `tab:Show-up`, and sensitivity tables) are computational experiments rather than mathematical theorems and are outside the formalization scope.

## Module Map

- [`Papers/arxiv_2609_27016.lean`](Papers/arxiv_2609_27016/): Top-level umbrella module exporting all six submodules.
- [`DiscreteProb.lean`](Papers/arxiv_2609_27016/DiscreteProb.lean): Time-grid embedding (`gridTime`), finite-sum integrability, probability conservation, and law of total probability/expectation lemmas under `ProbabilityTheory.IndepFun`.
- [`Basic.lean`](Papers/arxiv_2609_27016/Basic.lean): Discrete time sets (`timeGrid`, `apptSlots`, `nextApptSlots`, `finishSlots`), recursive stochastic finish times (`finishTime`) bridged to `PaperLib.Optimization.Scheduling.SequentialSlot`, cost coefficients, objective `m1Objective`, and feasibility `IsFeasibleM1` for Model (M1).
- [`ModelValidity.lean`](Papers/arxiv_2609_27016/ModelValidity.lean): Proof of Theorem 1 (`model_m1_validity`), unique schedule extraction (`extractedSchedule`), inductive state-variable identification (`z_eq_scheduleToZ_of_isFeasibleM1`), objective equivalence (`m1Objective_eq_expectedTotalCost`), optimal-value equivalence (`sInf_m1Objective_eq_sInf_expectedTotalCost`, `exists_optimal_m1_solution`), and polynomial size bounds vs. exponential joint scenarios (`card_wVarIndex_le`, `card_zVarIndex_le`, `card_m1ConstraintIndex_le`, `le_card_jointScenarios`).
- [`EnhancedModel.lean`](Papers/arxiv_2609_27016/EnhancedModel.lean): Sections 3.2–3.3 stochastic dynamics with unpunctuality, no-shows, and reminder disclosures (`enhStepFinishTime`, `enhFinishTime`, `sec32TransProb`, `enhTransProb`, `enhOverflowProb`), enhanced MILP validity (`enhanced_model_validity`), objective-image equivalence, and reductions to Model (M1).
- [`Baselines.lean`](Papers/arxiv_2609_27016/Baselines.lean): Enhanced optimal-value equivalence (`sInf_enhObjective_eq_sInf_enhExpectedTotalCost`, `exists_optimal_enhanced_solution`), SA0–SA4 and NS0–NS4 parameter hierarchies (`sa4Mean`, `ns4Prob`), show-up scaling (`scaledNoShowProb`), optimality dominance over `baileySchedule` and `modifiedBaileySchedule`, and joint non-vacuity witness (`enhanced_model_joint_nonvacuity`).
- [`Examples.lean`](Papers/arxiv_2609_27016/Examples.lean): Worked two-patient example (`example_finishTime_probs`, `example_expectedTotalCost`, `example_m1Objective`) on `Bool × Bool` and compiling counterexamples for all notes in `## Formalization Notes`.
- `## Formalization Notes`: Formalization notes and compiling counterexamples for minor statement/index discrepancies in the source preprint.
