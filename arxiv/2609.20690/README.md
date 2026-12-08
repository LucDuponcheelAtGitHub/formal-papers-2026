# A Counterexample to the Quantum Hedetniemi Conjecture (`arXiv:2609.20690v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

* **Author:** Julius A. Zeiss
* **Title:** *A counterexample to the quantum Hedetniemi conjecture*
* **Version formalized:** [`arXiv:2609.20690v1`](https://arxiv.org/abs/2609.20690) (17 September 2026)
* **Lean root module:** `Papers.arxiv_2609_20690` (`Papers/arxiv_2609_20690.lean`)
* **Namespace:** `Papers.arxiv_2609_20690`

## Overview and Scope

This Lean 4 formalization covers the definitions, constructions, intermediate lemmas, main
counterexample theorems, remarks, low-chromatic characterizations, and appendix smaller
constructions of `arXiv:2609.20690v1`. All theorems compile with zero `sorry`s under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Scope Notes

1. **Projective coloring formulation:** Following the paper's formal verification framework, the
   C⋆-chromatic number $\chi_{C^*}$ (`cstarChromaticNumber`) and quantum chromatic number
   $\chi_q$ (`quantumChromaticNumber`) are defined directly via projective $k$-colorings (Equation
   `(2)` / `\eqref{eq:relations}` of `main.tex` and `projective_formulation.tex`). Equivalence with
   the nonlocal quantum coloring game (Equation `(1)`, `quantum_coloring_game_figure.tex`) and the
   correlation-model inequalities
   $\chi_{C^*} \le \chi_{qc} \le \chi_{qa} \le \chi_{qs} = \chi_q \le \chi$ (Equation `(3)`) are
   treated as background, while the counterexample theorems prove strict failure of
   multiplicativity simultaneously for every graph parameter $\pi$ satisfying
   $\chi_{C^*}(X) \le \pi(X) \le \chi(X)$.
2. **Independent certificate for the smaller 788-vertex examples (Appendix `sec:smaller`):** The
   preprint's auxiliary JSON certificate files (`matrix_certificate.json`, `gram_certificate.json.gz`)
   are not included in the arXiv LaTeX source bundle. Rather than leaving Appendix `sec:smaller`
   conditional, this formalization constructs and verifies an independent exact integer PSD matrix
   $M_0$ (`smallM0` / `smallKernel`) supported on $F_0$ (`smallBaseGraph`) via
   $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ Walsh–Hadamard block-diagonalization and
   four verified sparse integer Cholesky / diagonal-dominance certificates
   (`khatBlockReal_0_posSemidef`–`khatBlockReal_3_posSemidef`). It achieves the exact target values
   $\mathrm{tr}(M_0) = 400{,}025{,}192$, $\mathrm{sum}(M_0) = 1{,}202{,}501{,}792$, and gap
   $394\,\mathrm{sum}(M_0) - 1184\,\mathrm{tr}(M_0) = 155{,}878{,}720 > 0$. Applying the exact
   Table 1 diagonal congruence weights $w_v$ (`smallDiagWeight`) to `smallKernel` produces
   $\widetilde{M}$ (`smallPrimeMatrix`) supported on $G'_0$ (`smallG0Prime`) with
   $\mathrm{tr}(\widetilde{M}) = 861{,}856{,}613{,}478{,}706$,
   $\mathrm{sum}(\widetilde{M}) = 1{,}020{,}438{,}248{,}076{,}309{,}916$, and a strictly positive
   gap $\mathrm{sum}(\widetilde{M}) - 1184\,\mathrm{tr}(\widetilde{M}) = 17{,}717{,}522{,}012 > 0$
   (improving on the preprint's reported values `861856598314848`, `1020438226912198088`, and
   `14507418056`), proving `cor_smaller` (`cor_smaller_G0`, `cor_smaller_G0Prime`, and
   `hedetniemi_fails_1184`) under standard Lean axioms.

## Main Theorems

* **`thm_general` & `thm_general_of_no_walk_five`** (`MainTheorems.lean`): General counterexample
  scheme: for $t \ge 1$, $c = 3t + 2$, a graph $F$ on $2t$ vertices with no closed walks of length
  $3$ or $5$ (equivalently, no closed walk of length $5$), and a real PSD matrix $M \succeq 0$
  supported on $F$ with $c\,\mathrm{tr}(M) < t\,\mathrm{sum}(M)$, we have
  $\chi(F[K_t] \times H_t) \le c$ while $\pi(F[K_t] \times H_t) \le c < c + 1 = \min(\pi(F[K_t]), \pi(H_t))$
  for every $\chi_{C^*} \le \pi \le \chi$.
* **`thm_main`, `hedetniemi_fails_cstarChromaticNumber`, `hedetniemi_fails_quantumChromaticNumber`**
  (`MainTheorems.lean`): Explicit counterexample with $t = 512$, $c = 1538$, $|V(G)| = 524{,}288$
  (`card_mainG`), $|V(H)| = 1{,}576{,}451$ (`card_mainH`), $1639 \le \chi_{C^*}(G)$ (`cor_Gbound`),
  $\chi_{C^*}(H) = \chi_q(H) = \chi(H) = 1539$ (`prop_H`), and $\chi(G \times H) \le 1538$.
* **`cor_smaller`, `cor_smaller_G0`, `cor_smaller_G0Prime`, `hedetniemi_fails_1184`**
  (`SmallerExamples.lean`): Smaller counterexamples with $t_0 = 394$, $c_0 = 1184$,
  $|V(G_0)| = 310{,}472$, $|V(G'_0)| = 310{,}317$, and $|V(H_0)| = 934{,}177$.
* **`lovaszTheta_compl_tensorProd_eq_min`** (`MainTheorems.lean`): Proof of Godsil–Roberson–Šámal–Severini
  Theorem 4.6, $\bar\vartheta(G \times H) = \min(\bar\vartheta(G), \bar\vartheta(H))$, yielding
  `rem_theta_one_factor` ($\bar\vartheta(H) \le 1538 < 1539 = \chi_{C^*}(H) = \chi_q(H)$).
* **`cstarChromaticNumber_tensorProd_le_one_iff`, `quantumChromaticNumber_tensorProd_le_one_iff`,
  `cstarChromaticNumber_tensorProd_le_two_iff`, `quantumChromaticNumber_tensorProd_le_two_iff`**
  (`MainTheorems.lean`): Multiplicativity of $\chi_{C^*}$ and $\chi_q$ up to threshold $c \le 2$.

## Section-to-Module Mapping

| Paper Section / Source | Lean Module(s) | Key Formalized Declarations |
| --- | --- | --- |
| Sec. 1 (`main.tex`, `projective_formulation.tex`) | `Defs.lean`, `CStarPositivity.lean`, `MainTheorems.lean` | `IsCStarColoring`, `cstarChromaticNumber`, `quantumChromaticNumber`, `IsSupportedOn`, `matrixSum`, `thm_general`, `thm_main`, `rem_hypotheses_i`, `rem_hypotheses_ii`, `rem_hypotheses_iii_*` |
| Sec. 2 (`main.tex`) | `CStarPositivity.lean` | `(C1)–(C7)` lemmas, `lem_psd`, `cor_blowup`, `not_isCStarColoring_lexProd_top_of_lt`, `rem_hoffman` |
| Sec. 3 (`sec:base`, `main.tex`) | `BaseGraph.lean`, `MainTheorems.lean` | `baseSteps`, `baseGraph`, `baseGraph_regular`, `baseGraph_no_closed_walk_three_or_five`, `baseAdjMatrix_mulVec_walshChar`, `baseAdjMatrix_cubic`, `base_eq_pointwise`, `base_rem_sos`, `baseMatrix_*`, `baseAdjMatrix_least_eigenvalue`, `cor_Gbound`, `eq_thetaG`, `baseGraph_hoffman_bound` |
| Sec. 4 (`main.tex`, `construction_schematic.tex`) | `GadgetGraph.lean` | `GadgetVertex`, `gadgetList`, `gadgetGraph`, `card_gadgetVertex`, `lem_effects`, `exGraph`, `exEffect_zero_not_isIdempotentElem`, `exEffect_sum_ne_one`, `not_isCStarColoring_gadgetGraph`, `gadgetColoring`, `prop_H` |
| Sec. 5 (`sec:product`, `main.tex`, `construction_schematic.tex`) | `ProductColoring.lean` | `lexProd_top_fiber_isClique`, `regionE`, `regionO`, `regionT`, `lem_regions`, `productColorFun`, `productColorFun_mem_gadgetList`, `productColoring`, `prop_product`, `cycleGraph_eight_regions_and_product` |
| Sec. 6 (`main.tex`) | `MainTheorems.lean` | `lovaszTheta_compl_tensorProd_eq_min`, `rem_theta_one_factor` |
| Sec. 7 (`main.tex`) | `CStarPositivity.lean`, `MainTheorems.lean` | `isCStarColorable_one_iff_eq_bot`, `isCStarColorable_two_iff_isBipartite`, `isQuantumColorable_two_iff_isBipartite`, `tensorProd_eq_bot_iff`, `*_tensorProd_le_{one,two}_iff` |
| Appendix (`sec:smaller`, `main.tex`) | `SmallOrbitsBase.lean`, `SmallOrbits.lean`, `SmallCholesky0.lean`–`3.lean`, `SmallerExamples.lean` | `smallBaseGraph`, `smallG0`, `smallH0`, `smallG0Prime`, `kiBlock`, `khatBlockReal`, `smallM0`, `smallKernel`, `posSemidef_smallM0_of_blocks`, `khatBlockReal_{0..3}_posSemidef`, `lem_small_certificate`, `smallPrimeMatrix`, `cor_smaller`, `hedetniemi_fails_1184` |

## Canonical Shared Carriers

This formalization states its theorems on upstream canonical graph, projection, and semidefinite
carriers:
* `SimpleGraph.tensorProd`, `SimpleGraph.lexProd`, `SimpleGraph.tensorProd_isBipartite_iff`,
  `SimpleGraph.eoddGirth`, `SimpleGraph.oddGirth`, `SimpleGraph.lovaszTheta`,
  `SimpleGraph.fractionalChromaticNumber` (`PaperLib.Combinatorics.*`)
* `TauCeti.IsCompleteOrthogonalProjectionFamily` (`TauCeti.Algebra.Star.Projection.Family`)
* `Matrix.PosSemidef` helper infrastructure (`TauCeti.LinearAlgebra.Matrix.PosSemidef`,
  `TauCeti.Analysis.Matrix.PosSemidef.Basic`)

## Formalization Notes

**Paper:** Julius A. Zeiss, *"A counterexample to the quantum Hedetniemi conjecture"*, `arXiv:2609.20690v1` (17 September 2026).

None.

## Source & Attribution

* **Source paper:** Julius A. Zeiss, *"A counterexample to the quantum Hedetniemi conjecture"*,
  [`arXiv:2609.20690v1`](https://arxiv.org/abs/2609.20690) (17 September 2026).
* **License:** Original paper copyright © 2026 the author(s), distributed under
  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). This Lean 4 formalization is an
  adapted work (AI-generated translation of mathematical statements and proofs into Lean 4)
  provided without warranties ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode));
  no endorsement by the original author is implied.
* **Errata:** See `## Formalization Notes` (`None.`).

## Related formalizations

- **Companion Lean formalization (Julius A. Zeiss)** ([https://github.com/JuliusAZeiss/Lean-Verification-and-More-Quantum-Hedetniemi-conjecture](https://github.com/JuliusAZeiss/Lean-Verification-and-More-Quantum-Hedetniemi-conjecture)) — Original Lean formalization referenced in arXiv:2609.20690; this Lean 4 package is an independent AI-generated formalization from the paper.
