# Pessimal Elections for Approximately Dominating Sets (`arXiv:2608.06872v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Moses Charikar, Prasanna Ramakrishnan, and Kangning Wang**, *Pessimal Elections for Approximately Dominating Sets* (`arXiv:2608.06872v1`).

## Source & Attribution

- **Title**: *Pessimal Elections for Approximately Dominating Sets*
- **Author(s)**: Moses Charikar, Prasanna Ramakrishnan, Kangning Wang
- **Copyright**: Copyright © 2026 Moses Charikar, Prasanna Ramakrishnan, Kangning Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.06872 (`arXiv:2608.06872v1`); arXiv cs.GT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalizable definitions, constructions, lemmas, theorems, and corollaries of `arXiv:2608.06872v1` — together with the cited Charikar–Ramakrishnan–Wang (SODA 2026) upper bounds of Theorem 1.1 and Theorem 5.1 — are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Elections, Approximately Dominating Sets, and Paired-Set Reduction (Sections 1–2)**:
   - Formalization of finite elections `Election C V`, strict voter preferences `Election.Prefers`, pairwise vote counts `Election.prefCount`, and vote fractions `Election.voteFraction` ($\frac{1}{n}|a \succ b| = \Pr_{v \in V}[a \succ_v b]$).
   - Definition 1 (`Election.IsApproxDominatingSet`): $(\frac{1}{2} - \varepsilon)$-dominating sets $S \subseteq C$, where for every $a \notin S$ there exists $b \in S$ with $\frac{1}{n}|b \succ a| \ge \frac{1}{2} - \varepsilon$.
   - Lemma 2.2 (`\label{lem:paired-sets}`, `pairedSetElection`, `pairedSetElection_voteFraction`, `lem_paired_sets`): the household reduction from systems of disjoint paired sets $(P_a, Q_a)$ over a finite universe $(\Omega, \mu)$ to an election with $2|\Omega|$ voters satisfying
     $$\frac{1}{n}|a \succ b| = \frac{1}{2} + \frac{\mu(P_a \cap Q_b) - \mu(P_b \cap Q_a)}{2}$$
     for all distinct candidates $a \ne b$.
2. **First Proof via Balanced Boolean $k$-Juntas (Section 3)**:
   - The odd-set Boolean majority function `majOn L` on $\Omega = \{\pm 1\}^N$ (`Fin N → Bool`), its balanced $L$-junta properties (`isBoolValued_majOn`, `dependsOnlyOn_majOn`, `cubeExpect_majOn_of_odd`), and its exact correlation with coordinate characters (`cubeExpect_majOn_mul_boolSign_of_notMem`, `cubeExpect_majOn_mul_boolSign_of_mem`):
     $$\mathbb{E}[\mathrm{Maj}_L(x)\,x_\ell] = \frac{1}{2^{2m}} \binom{2m}{m} = \mathrm{Real.centralBinomHalf}\;m \quad (\ell \in L,\ |L| = 2m + 1).$$
   - Construction of the candidate space `FirstProofCandidate N k` of pairs $(j, f)$ where $f$ is a balanced Boolean $k$-junta with $j \notin \mathrm{supp}(f)$, the disjoint subsets $P_{(j,f)} = \{x : x_j = -1 \land f(x) = 1\}$ and $Q_{(j,f)} = \{x : x_j = 1\}$, the exact intersection measure identity $\mu(P_{(j,f)} \cap Q_{(\ell,g)}) = \frac{1 + \mathbb{E}[f(x)x_\ell]}{8}$ for $j \ne \ell$ (`uniformMeasure_firstProofSetP_inter_firstProofSetQ_of_ne`), the pairwise vote-fraction formula (`firstProofElection_voteFraction`), and the first-proof committee lower bound (`first_proof_committee_lower_bound`) achieving margin $\frac{1}{2} + \frac{1}{2^{k+3}}\binom{k-1}{(k-1)/2} \sim \frac{1}{2} + \frac{1}{8\sqrt{2\pi k}}$ (`firstProofMargin_isEquivalent`).
3. **Second Proof via Four-Block Decision-Tree Preferences (Section 4, `\label{sec:sp}` & Figure 1)**:
   - Streamlined candidate space `SecondProofCandidate N k` ($C = \{(A, j) : A \subseteq [N], |A| = k + 1, j \in A\}$) and household voters $v_x, u_x$ sorting candidates through the two-level decision tree of Figure 1 into four ordered blocks $(-1, +1) \prec (-1, -1) \prec (+1, -1) \prec (+1, +1)$ encoded by `secondProofBlockScore`.
   - Algebraic decision-tree trace `treeTrace`, its $+1 / -1 / 0$ block-comparison evaluations (`treeTrace_eq_one_of_blockScore_lt`, `treeTrace_eq_neg_one_of_blockScore_gt`, `treeTrace_eq_zero_of_blockScore_eq`), the expectation formula (`secondProofElection_voteFraction_eq_cubeExpect_treeTrace`), the correlation simplification (`secondProofElection_voteFraction_eq_corr`), the indicator formula
     $$\frac{1}{n}|(A, j) \succ (B, \ell)| = \frac{1}{2} + \frac{\rho_k}{8}\bigl(\mathbf{1}[\ell \in A] - \mathbf{1}[j \in B]\bigr)$$
     (`secondProofElection_voteFraction`), and the second-proof committee lower bound (`second_proof_committee_lower_bound`) achieving margin $\frac{1}{2} + \frac{\rho_k}{8}$.
4. **Main Lower-Bound Theorems (Section 1 Theorem 1.2 & Section 2 Theorem 2.1)**:
   - Sharp two-sided Wallis bounds on $\rho_{2m}$ and $\delta_k$ (`rho_two_mul_lower`, `rho_two_mul_upper`, `delta_lower`, `delta_upper_of_pos`) and asymptotic equivalences $\rho_{2m} \sim \sqrt{\frac{2}{\pi(2m)}}$ (`rho_two_mul_isEquivalent`) and $\delta_k \sim \frac{1}{4\sqrt{2\pi k}}$ (`tendsto_delta_div_asymptotic`, `delta_isEquivalent`).
   - Theorem 2.1 (`pessimalCommitteeElection_exists_beater`, `thm_committee_lower_bound`) for all $k \ge 1$.
   - Theorem 1.2 (`\label{thm:main}`, `card_gt_of_isApproxDominatingSet_pessimalElection`, `thm_main`, `thm_main_eventually`): in `pessimalElection ε`, every $(\frac{1}{2} - \varepsilon)$-dominating set $S$ satisfies $|S| > \frac{1}{32\pi\varepsilon^2} - 2 = (1 + \mathrm{mainError}(\varepsilon))\frac{1}{32\pi\varepsilon^2}$ with $\lim_{\varepsilon \to 0^+} \mathrm{mainError}(\varepsilon) = 0$.
5. **Maximal Lotteries and Approximate Upper Bounds (Section 5, Theorem 5.1 & Theorem 1.1)**:
   - Maximal and $\varepsilon$-approximate maximal lotteries over the canonical finite simplex `Convexity.StdSimplex ℝ C` (`Election.expectedVoteFraction`, `Election.IsApproxMaximalLottery`, `Election.IsMaximalLottery`), minimax existence of maximal lotteries (`Election.exists_isMaximalLottery`) via von Neumann's minimax theorem (`GameTheory.exists_isSaddlePointOn_matrixBilinearPayoff`), proof that the support of any $\varepsilon$-approximate maximal lottery is a $(\frac{1}{2} - \varepsilon)$-dominating set (`Election.IsApproxMaximalLottery.isApproxDominatingSet_support`), constant-factor optimality against Theorem 1.2 (`thm_apx_ml_optimality`), and the 3-candidate cyclic Condorcet full-support witness (`condorcetThreeElection`, `exists_finThree_condorcet_maximalLottery_witness`).
   - Direct proofs of Theorem 5.1 (`\label{thm:apx-ml}`, `thm_apx_ml`, `thm_apx_ml_eventually`) and Theorem 1.1 (`\label{thm:ub}`, `thm_ub`, `thm_ub_eventually`) via voter-order quantile coupling (`empiricalSimplex`, `voterMaxDeviation_bound`), the Komlós–Major–Tusnády empirical-bridge $L^1$ strong coupling, and the exact expected one-sided Brownian bridge supremum $\sqrt{\pi / 8}$, yielding support size and dominating-set size at most $(1 + \mathrm{apxMlError}(\varepsilon))\frac{\pi}{8\varepsilon^2}$ with $\lim_{\varepsilon \to 0^+} \mathrm{apxMlError}(\varepsilon) = 0$.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1, Definition 1 (Approximately dominating sets) | `Papers/arxiv_2608_06872/Defs.lean` | `Election`, `Election.Prefers`, `Election.prefCount`, `Election.voteFraction`, `Election.IsApproxDominatingSet`, `Election.IsDominatingSet` |
| Section 2, Lemma 2.2 | `Papers/arxiv_2608_06872/Defs.lean` | `uniformMeasure`, `pairedSetBlockP`, `pairedSetBlockQ`, `pairedSetBlockR`, `pairedSetElection`, `pairedSetElection_household_votes`, `pairedSetElection_voteFraction`, `lem_paired_sets` |
| Section 3 (`\label{sec:fp}`, First proof) | `Papers/arxiv_2608_06872/FirstProof.lean` | `majOn`, `isBoolValued_majOn`, `dependsOnlyOn_majOn`, `cubeExpect_majOn_of_odd`, `cubeExpect_majOn_mul_boolSign_of_notMem`, `cubeExpect_majOn_mul_boolSign_of_mem`, `IsFirstProofJunta`, `FirstProofCandidate`, `firstProofSetP`, `firstProofSetQ`, `uniformMeasure_firstProofSetP_inter_firstProofSetQ_of_ne`, `firstProofElection`, `firstProofElection_voteFraction`, `first_proof_committee_lower_bound` |
| Section 4 (`\label{sec:sp}`, Second proof) & Figure 1 | `Papers/arxiv_2608_06872/SecondProof.lean` | `SecondProofCandidate`, `secondProofBlockScore`, `secondProofBlockScore_values`, `secondProofBlockScore_eq_iff`, `secondProofElection`, `treeTrace`, `treeTrace_eq_one_of_blockScore_lt`, `treeTrace_eq_neg_one_of_blockScore_gt`, `treeTrace_eq_zero_of_blockScore_eq`, `secondProofElection_voteFraction_eq_cubeExpect_treeTrace`, `rho`, `secondProofElection_voteFraction_eq_corr`, `secondProofElection_voteFraction`, `second_proof_committee_lower_bound` |
| Section 1 Theorem 1.2 & Section 2 Theorem 2.1 | `Papers/arxiv_2608_06872/MainResults.lean` | `delta`, `delta_lower`, `delta_upper_of_pos`, `tendsto_delta_div_asymptotic`, `delta_isEquivalent`, `rho_two_mul_isEquivalent`, `firstProofMargin_isEquivalent`, `pessimalCommitteeElection`, `pessimalCommitteeElection_exists_beater`, `thm_committee_lower_bound`, `pessimalElection`, `card_gt_of_isApproxDominatingSet_pessimalElection`, `thm_main`, `thm_main_eventually`, `card_pessimalCommitteeCandidate_gt`, `card_pessimalCandidate_ge` |
| Section 5 (Maximal lotteries & optimality) | `Papers/arxiv_2608_06872/MaximalLottery.lean` | `Election.expectedVoteFraction`, `Election.IsApproxMaximalLottery`, `Election.IsMaximalLottery`, `Election.exists_isMaximalLottery`, `Election.IsApproxMaximalLottery.isApproxDominatingSet_support`, `Election.IsMaximalLottery.isDominatingSet_support`, `exists_isApproxDominatingSet_of_exists_isApproxMaximalLottery`, `thm_apx_ml_optimality`, `condorcetThreeElection`, `exists_finThree_condorcet_maximalLottery_witness` |
| Voter-order quantile coupling & KMT empirical simplex deviation | `Papers/arxiv_2608_06872/QuantileCoupling.lean` | `empiricalSimplex`, `empiricalSimplex_support_card_le`, `expectedVoteFraction_empiricalSimplex`, `voterMaxDeviation_bound` |
| Section 5 Theorem 5.1 & Section 1 Theorem 1.1 | `Papers/arxiv_2608_06872/UpperBound.lean` | `apxMlError`, `tendsto_apxMlError_nhds_zero`, `tendsto_apxMlError_nhdsGT_zero`, `thm_apx_ml`, `thm_apx_ml_eventually`, `thm_ub`, `thm_ub_eventually` |
