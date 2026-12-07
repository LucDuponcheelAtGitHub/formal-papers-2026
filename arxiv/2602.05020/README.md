# Decaying Sensitivity of the Zero Solution for a Class of Nonlinear Optimal Control Problems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory and proofs in **Lars Grüne and Mario Sperl**, *Decaying Sensitivity of the Zero Solution for a Class of Nonlinear Optimal Control Problems* (`arXiv:2602.05020v2`).

## Formalization Notes

All formalization notes below refer to the compiled LaTeX source `main.tex` (`arXiv:2602.05020v2`). None of these notes alter the mathematical validity of the main theorem or its proof.

1. **Euclidean norm identification in quadratic cross-term bounds (Eq. (3), Lemma 2)**:
   In Subsection 2.1 (`main.tex`, lines 101–105), each subsystem state space $\mathbb{R}^{n_i}$ is initially equipped with a fixed norm $|\cdot|$, and in Subsection 4.2 (`main.tex`, line 275) the bilinear form $x^T Q \hat{x}$ is bounded via $|x^T Q \hat{x}| \le \|Q \hat{x}\| \|x\| \le M_Q \|x\| \|\hat{x}\|$. Because the standard Cauchy–Schwarz inequality $|x^T y| \le \|x\|_2 \|y\|_2$ holds specifically for the Euclidean $\ell_2$ inner product, Lemma 1 is proved in `Papers/arxiv_2602_05020/ReducedOCP.lean` for arbitrary separated seminorm families (`l2AggNorm_le_of_single_perturbation`), while Lemma 2 (`l2SubvecNorm_le_of_isReducedOptimalProcess`), Lemma 3 (`isReducedOptimalProcess_of_isOptimalProcess`), and Theorem 1 (`decaying_sensitivity_zero_solution`) are stated with the canonical Euclidean subsystem norm `euclideanSubsysNorm` (matching the explicit $\|u\|_2$ convention used in Section 5, line 396).

2. **Empty and disconnected target subsets in graph distance (Section 2, Theorem 1)**:
   Subsection 2.2 (`main.tex`, line 144) defines $\mathrm{d}_{\mathcal{G}}(i, \mathcal{W}) = \min_{j \in \mathcal{W}} \mathrm{d}_{\mathcal{G}}(i, j)$ for a nonempty subset $\mathcal{W} \subseteq \mathcal{V}$ and implicitly assumes $\mathcal{G}$ is connected so that $\mathrm{d}_{\mathcal{G}}(i^*, \mathcal{W}) \in \mathbb{N}$, whereas Theorem 1 (`main.tex`, line 166) quantifies over any subset $\mathcal{W} \subseteq \mathcal{V}$. In `Papers/arxiv_2602_05020/Setting.lean` and `Papers/arxiv_2602_05020/MainTheorem.lean`, `graphDistToSet` takes values in $\mathbb{N}_\infty$ (`SimpleGraph.edist` infimum) and `enatPow ρ ⊤ = 0`, which extends Theorem 1 (`decaying_sensitivity_zero_solution`) unconditionally to both $\mathcal{W} = \emptyset$ and subsets $\mathcal{W}$ in connected components disconnected from $i^*$.

3. **Typographical slip in the final line of the proof of Theorem 1 (`main.tex`, line 375)**:
   In the proof of Theorem 1 (`main.tex`, line 375), the text writes *"defining $k \coloneqq \rho^{\operatorname{d}_{\mathcal{G}}(i^*, \mathcal{W})}$ yields $\mathcal{W} \subseteq V_k$"*, which is a typographical slip for $k \coloneqq \operatorname{d}_{\mathcal{G}}(i^*, \mathcal{W})$. The statement of Theorem 1 (Eq. (6), line 168) and the proof in `Papers/arxiv_2602_05020/MainTheorem.lean` (`decaying_sensitivity_zero_solution`) use $k = \operatorname{d}_{\mathcal{G}}(i^*, \mathcal{W})$.

4. **Explicit finite-cost, $L_2$-finiteness, and integrability hypotheses in the reduced OCP (Subsection 4.2, Lemma 2, Lemma 3 / Eq. (11))**:
   In Subsection 4.2, the argument implicitly assumes that the prescribed external trajectories $\hat{x}_{\mathcal{J}}$ in Lemma 2 are measurable and $L_2$-integrable on $\mathcal{J}$, and that the globally optimal process $(x^\star, u^\star)$ in Lemma 3 has finite cost $J(x_0, u^\star) < \infty$ and finite global $L_2$-norm $\|x^\star\|_{L_2} < \infty$ so that splitting $\ell$ into $\ell_{\mathcal{I}}$ and the remainder on $\mathcal{I}^c$ avoids $\infty - \infty$ indeterminacy. In `Papers/arxiv_2602_05020/ReducedOCP.lean`, `reducedTrajCost` is valued in `EReal` (`⊤` when the reduced stage cost is not Bochner integrable, preserving negative cross-terms), Lemma 2 (`l2SubvecNorm_le_of_isReducedOptimalProcess`) makes measurability and $L_2$-finiteness of $\hat{x}_{\mathcal{J}}$ explicit, and Lemma 3 (`isReducedOptimalProcess_of_isOptimalProcess` and its Footnote 1 converse `isOptimalProcess_spliceSubvec_of_isReducedOptimalProcess`) makes `trajCost Q R x_star u_star ≠ ⊤` and `l2AggENNormSq (fun i ↦ euclideanSubsysNorm (n i)) x_star ≠ ⊤` explicit. In the proof of Theorem 1 (`Papers/arxiv_2602_05020/MainTheorem.lean`), both ambient finiteness hypotheses are discharged by Lemma 1 (`l2AggNorm_le_of_single_perturbation_euclidean`).

## Source & Attribution

- **Title**: *Decaying Sensitivity of the Zero Solution for a Class of Nonlinear Optimal Control Problems*
- **Author(s)**: Lars Grüne, Mario Sperl
- **Copyright**: Copyright © 2026 Lars Grüne, Mario Sperl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.05020 (`arXiv:2602.05020`, version `v2`); arXiv `math.OC` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every formalizable mathematical definition, assumption, lemma, theorem, dimension-independence remark, and vehicle-convoy theoretical verification in `main.tex` (`arXiv:2602.05020v2`) is formalized in Lean 4 inside `namespace Papers.arxiv_2602_05020`.
- All declarations are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.
- The empirical `do-mpc` numerical simulation run (`s = 25` vehicles, `317` iterations, Figure 2) in Section 5 is a numerical solver illustration rather than a theorem statement and is out of scope; all analytical claims in Section 5 (nonlinear drag dynamics, tridiagonal-block cost matrices, path coupling graph and graph distances, closed-loop feedback linearization, exponential stability for every $\beta > 0$, and dimension-independent constants) are formalized in `Papers/arxiv_2602_05020/ConvoyExample.lean`.

## Module Structure

| Module | Source Correspondence | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2602_05020/Setting.lean`](Papers/arxiv_2602_05020/Setting.lean) | Section 2 (Setting), Assumption 1 | `flatEquiv`, `extendSubvec`, `spliceSubvec`, `subblock`, `subvecNorm`, `aggNorm`, `l2SubvecNorm`, `l2AggNorm`, `IsSubsysSol`, `IsSystemSol`, `IsAdmissibleControl`, `IsForwardComplete`, `stageCost`, `trajCost`, `IsOptimalProcess`, `isOptimalProcess_zero`, `couplingGraph`, `graphDist`, `graphDistToSet`, `enatPow`, `IsAsymptoticallyControllable` |
| [`Papers/arxiv_2602_05020/ReducedOCP.lean`](Papers/arxiv_2602_05020/ReducedOCP.lean) | Subsections 4.1–4.2 (Lemma 1, Eq. (7), Lemma 2, Lemma 3) | `l2AggNorm_le_of_isAsymptoticallyControllable`, `l2AggNorm_le_of_single_perturbation`, `reducedCrossCost`, `reducedStateCost`, `reducedControlCost`, `reducedStageCost`, `reducedTrajCost`, `IsReducedOptimalProcess`, `stageCost_eq_reducedStageCost_add_compl`, `l2SubvecNorm_le_of_isReducedOptimalProcess`, `isReducedOptimalProcess_of_isOptimalProcess`, `isOptimalProcess_spliceSubvec_of_isReducedOptimalProcess` |
| [`Papers/arxiv_2602_05020/MainTheorem.lean`](Papers/arxiv_2602_05020/MainTheorem.lean) | Section 3 (Theorem 1, Remark 1), Subsection 4.3 | `initDecayConst`, `propDecayConst`, `sensitivityScale`, `sensitivityBlockStep`, `sensitivityRate`, `distGeSet`, `distEqSet`, `l2SubvecNorm_distGeSet_block_le`, `decaying_sensitivity_zero_solution`, `decaying_sensitivity_singleton` |
| [`Papers/arxiv_2602_05020/ConvoyExample.lean`](Papers/arxiv_2602_05020/ConvoyExample.lean) | Section 5 (Vehicle Convoy Model, Figure 1), Remark 1 | `convoyVectorField`, `convoyFeedback`, `convoyControlMatrix`, `convoyStateMatrix`, `stateCost_convoyStateMatrix_eq`, `convoyStateMatrix_posDef`, `convoyStateMatrix_opNorm_le`, `couplingGraph_convoyStateMatrix_adj`, `graphDist_convoyStateMatrix`, `convoy_closedLoop_exp_decay`, `convoy_isAsymptoticallyControllable`, `convoy_decaying_sensitivity`, `convoy_nonvacuity_witness` |
| [`Papers/arxiv_2602_05020.lean`](Papers/arxiv_2602_05020/) | Root module export | Re-exports `Setting`, `ReducedOCP`, `MainTheorem`, and `ConvoyExample` |

## Building

```bash
lake build
```
