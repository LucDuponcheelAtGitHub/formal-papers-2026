# Formalization of `arXiv:2602.03738v1`: Emergent Structures in Coupled Opinion and Network Dynamics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records mathematical discrepancies identified during the formalization of Andrew Nugent, Carmen Calatayud Fernández, and Susana N. Gomes, *"Emergent structures in coupled opinion and network dynamics"* (`arXiv:2602.03738v1`, the source archive). Every item below compiles under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) while respecting all standing assumptions (`StandardAssumptions` and `WeightDynamicsAssumptions`) stated in the preprint.

---

### 1. Theorem 3.1 (`Thm: Exp, logistic weight dynamics`, `main.tex:255-257, 293, 299`): Missing weight-symmetry hypothesis

- **Compiled statement**: Theorem 3.1 asserts that under Assumption 3 ($\phi(r) > c_\phi > 0$ on $[-2, 2]$) and arbitrary weight dynamics satisfying Assumption 2 (`Assumption group: weight dynamics`), every trajectory satisfies $x_j(t) - x_i(t) \to 0$ or $w_{ij}(t) \to 0$ as $t \to \infty$ for all pairs $(i, j)$.
- **Location of discrepancy**: At `main.tex:293`, the proof deduces $w_{ij} \to 0$ for $i \in (G1)$ and $j \in (G2)$, and then at `main.tex:299` substitutes $w_{\tilde{m}, j} \to 0$ for $\tilde{m} \in (G2)$ and $j \in (G1)$, implicitly reversing indices ($w_{\tilde{m}, j} = w_{j, \tilde{m}}$) as if the weight matrix were symmetric.
- **Counterexample**: `counterexample_thm_3_1_asymmetric` in `Papers/arxiv_2602_03738/ErrataCounterexamples.lean` constructs an explicit $N = 3$ trajectory with $\phi \equiv 1/4 > 1/8$, symmetric strongly connected $w(0)$, and admissible `WeightDynamicsAssumptions` ($f^+ \equiv 0$, $f^-$ linear on edges incoming to agent $1$), for which $w_{10}(t) \equiv 1/2 \not\to 0$ while $x_0(t) \le -1 + \ln 2 < 0 = x_1(t)$ for all $t \ge 0$.
- **Formalized statement**: `cluster_separation_of_fullSupport` in `Papers/arxiv_2602_03738/FullSupportLogistic.lean` proves Theorem 3.1 under the added hypothesis of edge-weight symmetry `hw_symm : ∀ t ≥ 0, ∀ i j, w t i j = w t j i` (and without any global integrability assumption beyond the coupled ODE system, using the backward adjoint Markov Harnack argument in `AdjointEvolution.lean`, `DiscreteHarnack.lean`, and `OrderOscillation.lean`).

---

### 2. Corollary 3.3 (`Corollary: limit of w_ij (exp,logistic)`, `main.tex:315-326`): Omitted boundary equilibria $w_{ij}(0) = 1$ and $2\phi(0) = 1$

- **Compiled statement**: Corollary 3.3 asserts that under Assumption 3 and logistic weight dynamics, $w_{ij}(t) \to 1$ if $x_j - x_i \to 0$, $w_{ij}(0) > 0$, and $2\phi(0) > 1$, and otherwise $w_{ij}(t) \to 0$.
- **Boundary discrepancies**:
  1. When $w_{ij}(0) = 1$, $w_{ij} = 1$ is an equilibrium of $\dot{w}_{ij} = w_{ij}(1 - w_{ij})(2\phi(x_j - x_i) - 1)$, so $w_{ij}(t) \equiv 1 \not\to 0$ even when $2\phi(0) \le 1$ (contradicting `main.tex:322`).
  2. When $2\phi(0) = 1$, $w_{ij}(0) \in (0, 1)$, and $x_j - x_i \to 0$, we need not have $w_{ij}(t) \to 0$: if $x_j(t) - x_i(t) \equiv 0$ and $\phi(0) = 1/2$, then $\dot{w}_{ij}(t) \equiv 0$ and $w_{ij}(t) \equiv w_{ij}(0) \notin \{0, 1\}$.
  3. Moreover, the implication $x_j - x_i \not\to 0 \implies w_{ij} \to 0$ invokes Theorem 3.1 (`main.tex:325`) and therefore shares its weight-symmetry requirement.
- **Counterexamples**: `counterexample_cor_3_3_unit_weight` ($N = 2$, $\phi \equiv 1/4$, $w_{ij}(0) = 1$) and `counterexample_cor_3_3_half_phi` ($N = 2$, $\phi \equiv 1/2$, $w_{01}(0) = 1/2$, symmetric $w(0)$) in `Papers/arxiv_2602_03738/ErrataCounterexamples.lean`.
- **Formalized statement**: `logistic_weight_limit_of_cases` in `Papers/arxiv_2602_03738/FullSupportCorollaries.lean` separates the equilibrium regimes $w_{ij}(0) = 0$, $w_{ij}(0) = 1$, and $w_{ij}(0) \in (0, 1)$ with $2\phi(0) \ne 1$ under weight symmetry.

---

### 3. Corollary 3.4 (`main.tex:328-333`): Missing weight-symmetry hypothesis

- **Compiled statement**: Corollary 3.4 states that under Assumption 3 and logistic weight dynamics, $w_{ij}(0) = 1$ forces $i$ and $j$ into the same opinion cluster ($x_j(t) - x_i(t) \to 0$) regardless of the rest of the population.
- **Location of discrepancy**: The proof (`main.tex:332`) applies Theorem 3.1 directly without assuming symmetric weights $w_{ij}(t) = w_{ji}(t)$. Without symmetry, $w_{ij}(t) \equiv 1$ can coexist with a decaying reciprocal weight $w_{ji}(t) \to 0$ and separated cluster limits.
- **Counterexample**: `counterexample_cor_3_4_asymmetric` in `Papers/arxiv_2602_03738/ErrataCounterexamples.lean` constructs an explicit $N = 3$ strongly connected logistic trajectory with $\phi \equiv 1/4 > 1/8$, $w_{12}(t) \equiv 1$, and $x_2(t) - x_1(t) > 1/2$ for all $t \ge 0$.
- **Formalized statement**: `same_cluster_of_unit_weight` in `Papers/arxiv_2602_03738/FullSupportCorollaries.lean` recovers Corollary 3.4 under weight symmetry `hw_symm`.

---

### 4. Friend-Of-A-Friend (FOAF) dynamics and `fig:diagram 2` (`main.tex:346`, `tikz2.tex:51`): Immediate positivity of all weights and upper bound $\phi(x_j^* - x_i^*) \le 1/2$

- **Compiled claims**:
  1. At `main.tex:346`, when $x_j - x_i \to 0$ under FOAF dynamics, the preprint writes that $w_{ij} \to 1$ whenever $w_{ij} > 0$ at any time since $\phi(x_j - x_i) \to 1$, and hence "$w_{ij} \to 0$ if and only if $w_{ij}(t) = 0$ for all $t \ge 0$".
  2. At `main.tex:346` and `tikz2.tex:51` (`fig:diagram 2`), the preprint argues that placing two connected individuals at $x_M$ between two nearby clusters $\mathcal{C}_1, \mathcal{C}_2$ prevents triadic closure across $\mathcal{C}_1, \mathcal{C}_2$ so that their connections to $x_M$ decay, the network becomes disconnected, and $\mathcal{C}_1, \mathcal{C}_2$ persist at arbitrary positions away from $x_M$.
- **Discrepancies**:
  1. The limit $\phi(x_j - x_i) \to 1$ relies on the extra normalization $\phi(0) = 1$ (`main.tex:75`), whereas `Assumption group: standard` (`main.tex:58`) assumes only $\phi(0) > 0$.
  2. Even when $\phi(0) = 1$, under Assumption 1 (strongly connected $w(0)$) and Assumption 3 ($\phi > c > 0$), triadic closure propagates strictly positive weights along directed paths immediately: `foaf_all_weights_pos` in `Papers/arxiv_2602_03738/FoafDynamics.lean` proves that $w_{ij}(t) > 0$ for **all** $t > 0$ and **all** pairs $(i, j)$, so $w_{ij}(t) = 0$ for all $t \ge 0$ never occurs.
  3. Consequently, for any symmetric FOAF trajectory under Assumption 3, `foaf_cluster_separation_le_half` in `Papers/arxiv_2602_03738/FoafDynamics.lean` proves that every pair of distinct limiting clusters $x_i^* \ne x_j^*$ must satisfy $\phi(x_j^* - x_i^*) \le 1/2$. In particular, two nearby clusters with $\phi(x_j^* - x_i^*) > 1/2$ (as in `fig:diagram`) cannot persist separated as described in `main.tex:346` and `tikz2.tex:51`.
- **Amended theorems**: `foaf_all_weights_pos`, `foaf_weight_limit_of_phi_zero_one`, and `foaf_cluster_separation_le_half` in `Papers/arxiv_2602_03738/FoafDynamics.lean`.

---

### 5. Proposition 4.1 (`Prop: BC, memory weight dynamics`, `main.tex:375-377`): Omitted normalization $\phi(0) = 1$

- **Compiled statement**: Proposition 4.1 states that under smooth bounded confidence $\phi$ of radius $R \in (0, 2)$ and memory weight dynamics, for any $i, j$ either $x_j - x_i \to 0$ with $w_{ij} \to 1$, or $\phi(x_j - x_i) \to 0$ with $w_{ij} \to 0$.
- **Note**: `Assumption group: standard` (`main.tex:58`) assumes only $\phi(0) > 0$, not $\phi(0) = 1$. Under memory weight dynamics $\dot{w}_{ij} = \phi(x_j - x_i) - w_{ij}$, $x_j - x_i \to 0$ implies $w_{ij}(t) \to \phi(0)$ for $i \ne j$ (with $w_{ii}(t) \equiv 1$).
- **Counterexample**: `counterexample_prop_4_1_unnormalized` in `Papers/arxiv_2602_03738/ErrataCounterexamples.lean` gives an $N = 2$ memory trajectory with smooth bounded confidence interaction $\phi(r) = \max(0, 1 - |r|) / 2$ ($R = 1$, $\phi(0) = 1/2$), where $x_1(t) - x_0(t) \equiv 0$ and $w_{01}(t) \equiv 1/2 \to 1/2 \ne 1$.
- **Amended theorems**: `cluster_or_decouple_of_bc_memory` (establishing $w_{ij}(t) \to \phi(0)$ for $i \ne j$) and `cluster_or_decouple_of_bc_memory_normalized` (recovering $w_{ij}(t) \to 1$ under `hφ0 : φ 0 = 1`) in `Papers/arxiv_2602_03738/CompactSupportMemory.lean`.

---

### 6. Appendix A proof of Proposition 5.1 (`main.tex:697, 707, 758, 766` vs. `main.tex:530`): Double-counted $(\phi_{ij} d_{ij})^2 \mathrm{Var}[\omega]$ terms in Cases 3–4

- **Compiled text**: Proposition 5.1 (`main.tex:530`) states $g(d_{ij}, x) = 2(\phi_{ij} d_{ij})^2 + (N - 2)(J(x + d_{ij}) + J(x))$, whereas Appendix A writes `(\phi_{ij} d_{ij})^2 \mathrm{Var}[w]` in Case 3 (`main.tex:697`) and Case 4 (`main.tex:707`), summing to $g(d_{ij}, x) = 4(\phi_{ij} d_{ij})^2 + (N - 2)(J(x + d_{ij}) + J(x))$ (`main.tex:758, 766`).
- **Note**: In Cases 1 and 2 ($n = i$ or $n = j$, $m = 1, \dots, N$), the quadratic expectation $(\phi_{ij} d_{ij})^2 \mathrm{Var}[\omega]$ arises solely from the diagonal terms $(n, m) = (i, i)$ and $(j, j)$. Cases 3 and 4 restrict to $n \notin \{i, j\}$ with $m \in \{i, j\}$, where the factors $\omega_{jn}, \omega_{in}$ are independent of $\omega_{ji}, \omega_{ij}$ under the independence model of Appendix A, so Cases 3 and 4 contribute zero $\mathrm{Var}[\omega]$ terms. The statement in Proposition 5.1 (`main.tex:530`, factor $2$) is the exact result of the six-case decomposition, and Appendix A (`main.tex:697, 707, 758, 766`, factor $4$) overcounts by $2(\phi_{ij} d_{ij})^2$. (In addition, `main.tex:505` writes $\mathrm{Var}[(w_{ij}/k_i)^2]$ where $\mathrm{Var}[w_{ij}/k_i]$ is meant, as used at `main.tex:776`.)
- **Formal verification**: `conditional_moments_of_initialDistanceDeriv` and `earlyVarianceG_appendixA_discrepancy` in `Papers/arxiv_2602_03738/EarlyDynamics.lean`.

---

### 7. Ordered pairwise initial distance density (`main.tex:568-571` vs. `main.tex:562`): Missing factor of $2$

- **Compiled text**: At `main.tex:562`, pairs of opinions $x_i, x_j \sim \mathrm{Uniform}[-1, 1]$ are swapped if necessary so that $d_{ij} = x_j - x_i \ge 0$. At `main.tex:568-571`, the preprint gives the resulting density for $d \in [0, 2]$ as $\mathbb{P}[d_{ij} = d] = \frac{1}{2}(1 - \frac{d}{2})$.
- **Note**: The expression $\frac{1}{2}(1 - d/2)$ is the density of the *unswapped* difference $x_j - x_i \in [-2, 2]$ restricted to $[0, 2]$, whose integral over $[0, 2]$ is $1/2$ rather than $1$. Because $(x_i, x_j)$ is ordered by swapping when $x_j < x_i$, the probability density of $|x_j - x_i|$ on $[0, 2]$ is $2 \cdot \frac{1}{2}(1 - d/2) = 1 - d/2$.
- **Formal verification**: `integral_uniformDistanceDensity` ($= 1/2$), `integral_orderedDistanceDensity` ($= 1$), `uniformDiff_tail_prob`, `orderedDistance_tail_prob`, and `uniformDistance_nonvacuous` in `Papers/arxiv_2602_03738/EarlyShortTime.lean`.

---

### 8. Order parameter consensus characterization (`eqn: order parameter`, `main.tex:71-75`): Missing strict-maximum assumption at $0$

- **Compiled statement**: Section 2 (`main.tex:71-75`) defines $Q = \frac{1}{N^2 M_\phi} \sum_{i,j=1}^N \phi(x_j - x_i)$ with $M_\phi = \max_{r \in [-2, 2]} \phi(r)$ and states that, assuming $\phi$ takes its maximum at $\phi(0) = 1$, "$Q = 1$ gives a third equivalent description of consensus."
- **Note**: Assuming only $\phi(r) \le \phi(0) = 1$ on $[-2, 2]$ allows flat-top interaction functions that attain $1$ on a nontrivial neighborhood $[-\delta, \delta]$ ($\delta > 0$). In that case, distinct opinions with $0 < |x_j - x_i| \le \delta$ still satisfy $Q(x) = 1$, and symmetric coupled trajectories satisfying `StandardAssumptions`, `WeightDynamicsAssumptions`, and $\phi(0) = 1 = \max_{[-2,2]} \phi$ can satisfy $Q(x(t)) \to 1$ while remaining bounded away from consensus.
- **Counterexamples**: `counterexample_orderParameter_eq_one_flatTop` (static $N = 2$ state $x = (-1/8, 1/8)$ with $\phi(r) = \max(1/4, \min(1, 3/2 - |r|))$) and `counterexample_orderParameter_tendsto_one_flatTop` (symmetric $N = 2$ coupled trajectory with $Q(x(t)) \to 1$ and $x_1(t) - x_0(t) \to 1/2 \ne 0$) in `Papers/arxiv_2602_03738/ErrataCounterexamples.lean`.
- **Amended theorems**: `orderParameter_eq_one_iff` and `reachesConsensus_iff_orderParameter_tendsto_one` in `Papers/arxiv_2602_03738/Model.lean` establish the static and dynamic consensus equivalences under the added strict-maximum hypothesis `hφ_uniq : ∀ r ∈ Set.Icc (-2 : ℝ) 2, φ r = φ 0 → r = 0`.

## Source & Attribution

- **Title**: *Emergent structures in coupled opinion and network dynamics*
- **Author(s)**: Andrew Nugent, Carmen Calatayud Fernandez, Susana N. Gomes
- **Copyright**: Copyright © 2026 Andrew Nugent, Carmen Calatayud Fernandez, Susana N. Gomes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.03738 (`arXiv:2602.03738v1`); arXiv physics.soc-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization proves all analytical definitions, lemmas, propositions, theorems, corollaries, explicit bridge constructions (`fig:diagram`), short-time moment formulas, and Appendix A derivations from `arXiv:2602.03738v1` (`main.tex` and `tikz.tex`) **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.

Scope notes:
- Numerical simulation figures and Monte Carlo plots (`Figures/*.png`, `Figures/heatmaps_other_ICs.pdf`, Section 4.3 simulation heatmaps, Section 5 simulation comparisons, and Appendix B example trajectories) are empirical/computational and lie outside the formal theorem scope.
- Several theorems in `arXiv:2602.03738v1` omit hypotheses, strictness, or boundary/normalization cases (the strict-maximum condition at $0$ for the $Q = 1$ / $Q \to 1$ consensus equivalence in Section 2, weight symmetry $w_{ij}(t) = w_{ji}(t)$ in Theorem 3.1, Corollary 3.4, and FOAF cluster separation, boundary cases $w_{ij}(0) = 1$ and $2\phi(0) = 1$ in Corollary 3.3, the $\phi(x_j^* - x_i^*) \le 1/2$ separation constraint for FOAF weights in `fig:diagram 2`, the $\phi(0) = 1$ normalization in Proposition 4.1, the $2$ vs. $4$ variance coefficient discrepancy in Appendix A, and the factor of $2$ in the ordered initial distance density). Each discrepancy is documented with a compiling Lean verification or counterexample and a amended theorem; see `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2602_03738.lean`: root umbrella importing all submodules.
- `Papers/arxiv_2602_03738/Model.lean`: Section 2 model setup (`IsCoupledTrajectory`, `StandardAssumptions`, `WeightDynamicsAssumptions`, `IsMemoryWeightDynamics`, `IsLogisticWeightDynamics`, `IsFoafWeightDynamics`, Definition 2.1 `interactionRadius`, consensus characterizations `reachesConsensus_iff_diameter_tendsto_zero` and `reachesConsensus_iff_orderParameter_tendsto_one`, monotonicity of extreme opinions, and Duhamel identity `memory_weight_duhamel`).
- `Papers/arxiv_2602_03738/FullSupportMemory.lean`: Section 3 and 3.1 boundary $\phi(2) = 0$ analysis (`boundary_opinions_stationary`, `interior_entry_of_stronglyConnected`), Assumption 3 (`FullSupportInteraction`), Proposition 3.1 (`consensus_of_edgeCreatingDynamics`), Corollary 3.1 (`consensus_and_full_network_of_memory`), Remark 3.1 (`interaction_tendsto_phi_zero_of_edgeCreating`, `exists_edgeCreating_weight_not_tendsto_phi_zero`), and Proposition 3.2 (`diameter_bound_of_memory`).
- `Papers/arxiv_2602_03738/LogisticBarbalat.lean`: downward-jump Barbalat criterion (`tendsto_zero_of_piecewise_lipschitz_downward_jumps`) and uniform Lipschitz estimates for weights and opinion drifts.
- `Papers/arxiv_2602_03738/OrderStatistics.lean`: order-statistic API on `Fintype.orderStatistic` (`orderStatistic_zero_eq_inf'`, `orderStatistic_last_eq_sup'`, `abs_orderStatistic_sub_le`, `continuousOn_orderStatistic`, `exists_subset_card_le_orderStatistic`, `orderStatistic_eq_sdiff_inf'`).
- `Papers/arxiv_2602_03738/AdjointEvolution.lean`: backward-in-time adjoint Markov evolution (`adjoint_global_exists`) used to track cluster boundaries without extra weight-integrability assumptions.
- `Papers/arxiv_2602_03738/DiscreteHarnack.lean`: discrete Harnack lower bound and cross-boundary opinion balance identity (`exists_adjointWeights_and_balance`).
- `Papers/arxiv_2602_03738/OrderOscillation.lean`: subset minimum convergence and anti-oscillation estimates (`orderStat_no_oscillation`).
- `Papers/arxiv_2602_03738/FullSupportLogistic.lean`: Theorem 3.1 (`cluster_separation_of_fullSupport`) under symmetric weights.
- `Papers/arxiv_2602_03738/FullSupportCorollaries.lean`: edge-weight persistence bounds, directed strongly connected consensus (`consensus_of_edge_lower_bound`), Corollary 3.2 (`consensus_of_logistic_ge_half`), amended Corollary 3.3 (`logistic_weight_limit_of_cases`), amended Corollary 3.4 (`same_cluster_of_unit_weight`), Remark 3.2 edge invariance (`logistic_bridge_zero_weight`), and memory re-derivation (`consensus_of_memory_via_theorem_3_1`).
- `Papers/arxiv_2602_03738/FullSupportBridge.lean`: explicit 3-agent construction (`figDiagram_non_merging`) instantiating Remark 3.2 and `fig:diagram` (`tikz.tex`).
- `Papers/arxiv_2602_03738/FoafDynamics.lean`: FOAF cluster separation (`cluster_separation_of_foaf`), immediate edge-weight positivity (`foaf_all_weights_pos`), $\phi(0) = 1$ limit dichotomy (`foaf_weight_limit_of_phi_zero_one`), and the separation bound $\phi(x_j^* - x_i^*) \le 1/2$ (`foaf_cluster_separation_le_half`).
- `Papers/arxiv_2602_03738/CompactSupport.lean`: Definition 4.1 (`IsSmoothBoundedConfidence`), Definition 4.2 (`IsRChain`, `IsRChainOn`), and gap persistence (`gap_persistence_within`, `gap_persistence_of_boundedConfidence`).
- `Papers/arxiv_2602_03738/CompactSupportMemory.lean`: Remark 4.1 finite-time $R$-chain decomposition (`exists_rChain_decomposition_of_bc_memory`) and Proposition 4.1 under memory weight dynamics (`cluster_or_decouple_of_bc_memory` and normalized specialization `cluster_or_decouple_of_bc_memory_normalized`).
- `Papers/arxiv_2602_03738/EarlyShortTime.lean`: Section 5 short-time approximations (`memory_constantPhi_approx_bound`, `memory_shortTime_weight_bounds`, `memoryShortTimeEstimate_eq_integral`, `hasDerivAt_logisticShortTimeEstimate`), Erdős–Rényi probability-space moments (`erEdgeWeightMeasure`, `erEdgeWeight_first_moment`, `erEdgeWeight_variance`, `erEdgeWeight_hasLaw_nonvacuous`), and distance densities with i.i.d. uniform tail laws (`uniformDistanceDensity`, `orderedDistanceDensity`, `uniformDiff_tail_prob`, `orderedDistance_tail_prob`, `integral_uniformDistanceDensity`, `integral_orderedDistanceDensity`, `uniformDistance_nonvacuous`).
- `Papers/arxiv_2602_03738/EarlyDynamics.lean`: Section 5 initial opinion-difference derivative (`initialDistanceDeriv`, `hasDerivAt_opinionDiff_zero`), Proposition 5.1 (`conditional_moments_of_initialDistanceDeriv`), Appendix A variance comparison (`earlyVarianceG_appendixA_discrepancy`), large-$N$ vanishing of network variance (`network_variance_term_tendsto_zero`), and a concrete probability-space non-vacuity witness (`conditional_moments_nonvacuous`).
- `Papers/arxiv_2602_03738/ErrataCounterexamples.lean`: explicit compiling counterexamples for the order-parameter consensus equivalence ($Q = 1$ and $Q \to 1$), Theorem 3.1, Corollary 3.3, Corollary 3.4, and Proposition 4.1, together with the joint non-vacuity witness `standing_assumptions_nonvacuous`.
