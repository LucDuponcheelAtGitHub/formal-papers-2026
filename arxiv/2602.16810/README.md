# Separations above TFNP from Sherali-Adams Lower Bounds

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Separations above TFNP from Sherali-Adams Lower Bounds* by Noah Fleming,
Anna Gál, Deniz Imrek, and Christophe Marciot (`arXiv:2602.16810v1`). Every theorem, lemma,
proposition, and corollary in the paper—including the cited query-complexity characterizations and
Herbrandization reduction—is proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Separations above TFNP from Sherali-Adams Lower Bounds*
- **Author(s)**: Noah Fleming, Anna Gál, Deniz Imrek, Christophe Marciot
- **Copyright**: Copyright © 2026 Noah Fleming, Anna Gál, Deniz Imrek, Christophe Marciot (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.16810 (`arXiv:2602.16810v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper establishes the first black-box (decision-tree) separations above $\mathsf{TFNP}$ inside
$\mathsf{TF}\Sigma_2^{dt}$ by proving an $\Omega(n)$ degree lower bound in $\Sigma_2$-unary
Sherali-Adams ($\Sigma_2$-$\mathsf{uSA}$) for the Linear Ordering Principle ($\mathsf{LOP}$).
Specifically:

1. **Unary Sherali-Adams & $\Sigma_2$-pseudo-expectation duality**: Degree-$d$ $\Sigma_2$-$\mathsf{uSA}$
   refutations are dual (via Farkas' lemma over $\mathbb{Q}$ and multilinear arithmetic) to degree-$d$
   $\Sigma_2$-pseudo-expectations, and any $\Sigma_2$-pseudo-expectation can be upgraded to a single
   uniform pseudo-expectation valid simultaneously for all $\Sigma_2$-weakenings.
2. **Characterization of $\mathsf{StrongAvoid}^{dt}$**: A $\Sigma_2$ search problem admits a
   $\mathrm{polylog}(n)$-complexity $\Sigma_2$-$\mathsf{uSA}$ refutation if and only if it reduces
   via decision trees to $\mathsf{StrongAvoid}$.
3. **Uniform total-order pseudo-expectation for $\mathsf{LOP}_n$**: Averaging over all $n!$ total
   orders on $[n]$ defines a uniform degree-$\lfloor n / 300 \rfloor$ $\Sigma_2$-pseudo-expectation
   for $\mathsf{LOP}_n$. The core combinatorial engine normalizes arbitrary weakenings and conical
   juntas to canonical order terms, counts hitting pairs and hitting triples, and bounds fiber sizes
   under prepending permutations.
4. **Factorization of reductions & non-reducibility criterion**: Every decision-tree reduction
   between $\mathsf{TF}\Sigma_2^{dt}$ problems factors into a $\Sigma_2$-weakening followed by a
   counter-example reduction (which lifts to Herbrandizations $\mathsf{Checkable}(Q) \le_{dt}
   \mathsf{Checkable}(R)$), and any degree-$d'$ $\mathsf{uSA}$ refutation of the target lifts to a
   degree-$d(d' + 2)$ $\Sigma_2$-$\mathsf{uSA}$ refutation of the source.
5. **Headline separations**: Combining the $\Omega(n)$ $\Sigma_2$-$\mathsf{uSA}$ degree lower bound
   for $\mathsf{LOP}_n$ with explicit $\mathsf{uSA}$ refutations of $\mathsf{StrongAvoid}$ (degree
   $\lceil \log_2(m+2) \rceil$, polynomial size) and $\mathsf{LeastNumber}$ (degree $1$) proves
   $\mathsf{LOP} \notin \mathsf{StrongAvoid}^{dt}$ and $\mathsf{LOP} \notin \mathsf{LeastNumber}^{dt}$.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2602_16810.lean](Papers/arxiv_2602_16810/) | Top-level export of all submodules |
| [Papers/arxiv_2602_16810/QuerySearch.lean](Papers/arxiv_2602_16810/QuerySearch.lean) | `QuerySearchProblem`, `Sigma2SearchProblem`, `InTFSigma2`, `Formulation`, `DtReducible`, `lem_FFequiv`, `LOP`, `StrongAvoid`, `LeastNumber` |
| [Papers/arxiv_2602_16810/SheraliAdams.lean](Papers/arxiv_2602_16810/SheraliAdams.lean) | `ConicalJunta`, `IsSigma2Weakening`, `USARefutation`, `Sigma2USARefutation`, `PseudoExpectation`, `UniformSigma2PseudoExpectation`, `lem_PESigma2` |
| [Papers/arxiv_2602_16810/LOPOrder.lean](Papers/arxiv_2602_16810/LOPOrder.lean) | `orderToAssign`, `lopPE`, `NormTerm`, `restrictOrder`, `lem_normalization`, `lem_count`, `lem_everythingForPE` |
| [Papers/arxiv_2602_16810/LOPPairs.lean](Papers/arxiv_2602_16810/LOPPairs.lean) | `lem_accept`, `prependOrder`, `obs_hittingCount`, `lem_pairs` |
| [Papers/arxiv_2602_16810/LOPPseudoExp.lean](Papers/arxiv_2602_16810/LOPPseudoExp.lean) | `lem_JuntaNormalization1`, `lem_JuntaNormalization2`, `obs_tripleCount`, `thm_PEwJunta`, `thm_PE_uniform`, `thm_PE`, `lop_not_hasDegreeSigma2USA` |
| [Papers/arxiv_2602_16810/Factorization.lean](Papers/arxiv_2602_16810/Factorization.lean) | `CounterExampleFormulation`, `prop_weakeningEquiv`, `ReducedProblem`, `lem_factorization`, `prop_SA_proof_reduced_problem`, `Checkable`, `lem_c_reduc_and_tfnp`, `lem_herbrand_non_reduc` |
| [Papers/arxiv_2602_16810/StrongAvoidUSA.lean](Papers/arxiv_2602_16810/StrongAvoidUSA.lean) | Explicit `uSA` refutations `strongAvoid_usaRefutation` (`strongAvoid_hasUSA`) and `leastNumber_usaRefutation` (`leastNumber_hasDegreeUSA`) |
| [Papers/arxiv_2602_16810/StrongAvoidCharact.lean](Papers/arxiv_2602_16810/StrongAvoidCharact.lean) | Monomial-matching reduction and `thm_wRACharact` (Theorem 3.2) |
| [Papers/arxiv_2602_16810/Separations.lean](Papers/arxiv_2602_16810/Separations.lean) | `cor_LOP_non_reduc`, `thm_LOPnotsRA`, `thm_LOPvsLN`, and concrete non-vacuity witnesses |

## Main Results

| Paper Result (`Main.tex`) | Lean Declaration (`Papers.arxiv_2602_16810`) |
| :--- | :--- |
| Theorem 1.1 (`thm:LOPnotsRA`) | `thm_LOPnotsRA` |
| Theorem 1.2 (`thm:LOPvsLN`) | `thm_LOPvsLN` |
| Lemma 2.4 (`lem:FFequiv`) | `lem_FFequiv` |
| Theorem 3.2 (`thm:wRACharact`) | `thm_wRACharact` |
| Lemma 3.4 (`lem:PESigma2`) | `lem_PESigma2`, `lem_PESigma2_uniform` |
| Theorem 4.1 (`thm:PE`) | `thm_PE`, `thm_PE_uniform`, `lop_not_hasDegreeSigma2USA` |
| Lemma 4.4 (`lem:normalization`) | `lem_normalization` |
| Lemma 4.5 (`count`) | `lem_count`, `card_accepts_mul_factorial` |
| Lemma 4.6 (`prop:everythingForPE`) | `lem_everythingForPE` |
| Lemma 4.7 (`lem:accept`) | `lem_accept` |
| Lemma 4.9 (`lem:pairs`) | `lem_pairs`, `obs_hittingCount` |
| Lemma 4.11 (`lem:JuntaNormalization1`) | `lem_JuntaNormalization1` |
| Lemma 4.12 (`lem:JuntaNormalization2`) | `lem_JuntaNormalization2` |
| Theorem 4.13 (`thm:PEwJunta`) | `thm_PEwJunta`, `thm_PEwJunta_sharp`, `obs_tripleCount` |
| Corollary 5.1 (`lem:LOP_non_reduc`) | `cor_LOP_non_reduc` |
| Proposition 5.5 (`prop:weaknening_equiv`) | `prop_weakeningEquiv`, `prop_weakeningEquiv_inst` |
| Lemma 5.6 (`lem:factorization`) | `lem_factorization` |
| Proposition 5.8 (`prop:SA_proof_reduced_problem`) | `prop_SA_proof_reduced_problem`, `prop_SA_proof_reduced_problem_active` |
| Lemma 6.1 (`lem:c_reduc_and_tfnp`) | `lem_c_reduc_and_tfnp` |
| Lemma 6.2 (`Main.tex:1196`) | `lem_herbrand_non_reduc` |

## Upstream Dependencies

This formalization builds directly on Mathlib and `CslibFrontier` carriers:
- `CslibFrontier.Computability.DecisionTree.{Basic,Composition,NormalForm,Leaves}` for decision trees, substitution, grafting, and DNF conversion (`DecisionTree`, `DecisionTree.toDNF`, `DecisionTree.graft`, `DecisionTree.substitute`).
- `CslibFrontier.Logics.Propositional.DNF` (`Term`, `DNF`, `Literal`).
- `CslibFrontier.Foundations.BooleanAnalysis.{LowDegree,MultilinearExtension}` (`bitVal`, `bitPoint`).
- `CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas` for rational Farkas duality underlying `lem_PESigma2`.
