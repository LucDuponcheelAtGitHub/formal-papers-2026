# Optimal Inequalities for Completely Bounded Polynomials and the Limitations of Quantum Query Algorithms

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2609.05201v1` by Francisco Escudero Gutiérrez, Miquel Saucedo, and Carlos Palazuelos.

## Source & Attribution

- **Title**: *Optimal inequalities for completely bounded polynomials and the limitations of quantum query algorithms*
- **Author(s)**: Francisco Escudero Gutiérrez, Miquel Saucedo, Carlos Palazuelos
- **Copyright**: Copyright © 2026 Francisco Escudero Gutiérrez, Miquel Saucedo, Carlos Palazuelos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.05201 (`arXiv:2609.05201v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, claims, facts, and mathematical remarks in `arXiv:2609.05201v1` (together with the four quantum circuit architectures specified in Figures 1–4) are formalized in `namespace Papers.arxiv_2609_05201` and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems.

The two open conjectures discussed in Section 1.1 — the Simulation Conjecture (Conjecture 1.1) and the Aaronson–Ambainis Conjecture (Conjecture 1.2) — are formalized strictly as `Prop` predicates (`QuantumQuery.SimulationConjecture` and `BooleanFunction.AaronsonAmbainisConjecture` in `PaperLib.Analysis.BooleanFunction.AaronsonAmbainis`), and the implication from `BooleanFunction.AaronsonAmbainisConjecture` to classical decision-tree simulation (`BooleanFunction.AaronsonAmbainisConjecture.imp_simulationConjecture` and `Papers.arxiv_2609_05201.StandardQQA.exists_dtree_of_aaronsonAmbainisConjecture`) is proved under standard Lean axioms.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2609_05201/Defs.lean` | Spectral norms (`fourierL1Norm`, `fourierLevelL1`, `fourierDeg`), phase-oracle encoding (`oracleVec`, `tensorDiagPow`, `oddQuerySet`), multilinear and block-multilinear completely bounded norms (`multilinearCBNorm`, `IsBlockMultilinear`, `blockCoeff`, `blockCBNorm`), the four quantum query models (`StandardQQA`, `BlockDisjointQQA`, `BoundedAdaptivityQQA`, `NonAdaptiveQQA`), and classical query models (`NonAdaptiveDetQueryAlg`, `NonAdaptiveRandQueryAlg`, `approxFraction`). |
| `Papers/arxiv_2609_05201/PolynomialMethod.lean` | Completely bounded refinements of the polynomial method for standard, block-disjoint, bounded-adaptivity, and non-adaptive quantum query algorithms (Theorem 2.1, Propositions 2.2–2.4, Remark 2.5) and $\ell_\infty = \mathrm{cb} = \ell_1$ norm equality for linear forms (Fact 5.1). |
| `Papers/arxiv_2609_05201/BlockMultilinear.lean` | Slice matrix Schatten-1 bound (Remark 3.2), directional $(\ell_1, \ell_2)$ lower bound on $\|p\|_{\mathrm{cb}}$ (Theorem 3.1), optimal root-influence inequality with tightness and total-influence / variance consequences (Theorem 1.3, Equations (6)–(7)), and completely bounded Bohnenblust–Hille inequality with optimal constant $1$ (Corollary 3.3). |
| `Papers/arxiv_2609_05201/Simulation.lean` | Conditional simulation of `StandardQQA` under `BooleanFunction.AaronsonAmbainisConjecture` (Conjectures 1.1–1.2), Aaronson–Ambainis adaptive simulation (Theorem 3.4), reciprocal-telescoping decay lemma (Claim 3.6), greedy max-influence adaptive simulation under total-influence bounds (Theorem 3.5), and junta / deterministic non-adaptive simulation from root-influence sums (Theorem 1.4). |
| `Papers/arxiv_2609_05201/FourierGrowth.lean` | Walsh–Fourier coefficient formulas over active odd-multiplicity query sets (Lemmas 4.1 and 4.4), sharp degree-$2t$ and degree-$(2t-1)$ Fourier growth for `StandardQQA` (Theorem 1.6, Remark 4.2), and sharp degree-$2t$ Fourier growth for `BoundedAdaptivityQQA` (Theorem 4.3). |
| `Papers/arxiv_2609_05201/NonAdaptiveSimulation.lean` | Spectral $\ell_1$ bound $\|\widehat{a}\|_{\ell_1} \le 1$ for non-adaptive quantum query amplitudes (Proposition 1.7), Hoeffding spectral-sampling classical simulation (Claim 5.2), and randomized non-adaptive simulation of $r$-outcome `NonAdaptiveQQA` circuits (Corollary 1.8). |
| `Papers/arxiv_2609_05201/BlockSimulation.lean` | Deterministic non-adaptive simulation of `BlockDisjointQQA` amplitudes (Corollary 1.5), side-by-side comparison of the three adaptive and non-adaptive simulation regimes (Remark 3.7), and concrete circuit witnesses across all four quantum query models. |
| `Papers/arxiv_2609_05201.lean` | Top-level umbrella module re-exporting all seven paper modules. |

Reusable paper-independent background developed for this formalization is placed in:
- `PaperLib/Analysis/Normed/BleiFractional.lean`: Blei's fractional Cartesian-product Hölder inequality and $t$-fold $(\ell_1, \ell_2)$ mixed-norm inequality with constant $1$.
- `PaperLib/Analysis/BooleanFunction/AaronsonAmbainis.lean`: coordinate restrictions on the Boolean hypercube, the Aaronson–Ambainis adaptive decision-tree simulation theorem, and canonical `Prop` definitions of `BooleanFunction.AaronsonAmbainisConjecture` and `QuantumQuery.SimulationConjecture`.

## Formalization Notes

- In Section 1.2.1 of `arXiv:2609.05201v1`, theorems, propositions, and corollaries share the section-level `theorem` counter, so the non-adaptive simulation corollary for block-disjoint quantum query algorithms following Theorems 1.3 and 1.4 is numbered **Corollary 1.5** in the compiled paper.
- In Proposition 2.4 (`NonAdaptiveQQA.exists_cb_linear`), the dimension of the workspace-coupled state space is $(2n)^t d$ (matching the tensor-power oracle $O_x^{\otimes t} \otimes \mathrm{Id}_d$).

## Source-to-Lean Correspondence (`arXiv:2609.05201v1`)

| Source item (`paper.tex`) | Lean declaration(s) |
|:--- |:--- |
| Conjectures 1.1 & 1.2 (Simulation Conjecture, Aaronson–Ambainis Conjecture) | `QuantumQuery.SimulationConjecture`, `BooleanFunction.AaronsonAmbainisConjecture`, `BooleanFunction.AaronsonAmbainisConjecture.imp_simulationConjecture`, `Papers.arxiv_2609_05201.StandardQQA.exists_dtree_of_aaronsonAmbainisConjecture` |
| Theorem 1.3 and Equations (6)–(7) | `Papers.arxiv_2609_05201.IsBlockMultilinear.sum_sqrt_coordInf_div_le_blockCBNorm`, `Papers.arxiv_2609_05201.optimalAA_blockMultilinear_tight`, `Papers.arxiv_2609_05201.IsBlockMultilinear.totalInf_sq_div_le_maxCoordInf`, `Papers.arxiv_2609_05201.IsBlockMultilinear.cubeVar_sq_div_le_maxCoordInf` |
| Theorem 1.4 | `Papers.arxiv_2609_05201.exists_junta_l2_of_sqrt_coordInf`, `Papers.arxiv_2609_05201.exists_nonAdaptiveDet_of_sqrt_coordInf` |
| Corollary 1.5 (and Figure 1) | `Papers.arxiv_2609_05201.BlockDisjointQQA.sum_sqrt_coordInf_amplitude_le`, `Papers.arxiv_2609_05201.BlockDisjointQQA.exists_junta_l2_amplitude`, `Papers.arxiv_2609_05201.BlockDisjointQQA.exists_nonAdaptiveDet_sim` |
| Theorem 1.6 (and Figure 2) | `Papers.arxiv_2609_05201.fourierLevelL1_le_sqrt_choose_mul_multilinearCBNorm`, `Papers.arxiv_2609_05201.StandardQQA.fourierLevelL1_two_mul_le_sqrt_choose`, `Papers.arxiv_2609_05201.StandardQQA.fourierLevelL1_two_mul_le_exp_div` |
| Proposition 1.7 (and Figure 4) | `Papers.arxiv_2609_05201.NonAdaptiveQQA.fourierL1Norm_amplitude_le_one`, `Papers.arxiv_2609_05201.NonAdaptiveQQA.hasFourierDegreeLE_amplitude` |
| Corollary 1.8 | `Papers.arxiv_2609_05201.NonAdaptiveQQA.exists_nonAdaptiveRand_sim`, `Papers.arxiv_2609_05201.NonAdaptiveQQA.exists_nonAdaptiveRand_sim_log` |
| Theorem 2.1 | `Papers.arxiv_2609_05201.StandardQQA.acceptProb_eq_opChainForm`, `Papers.arxiv_2609_05201.StandardQQA.exists_cb_multilinear` |
| Proposition 2.2 | `Papers.arxiv_2609_05201.BlockDisjointQQA.exists_cb_multilinear`, `Papers.arxiv_2609_05201.BlockDisjointQQA.isBlockMultilinear_amplitude`, `Papers.arxiv_2609_05201.BlockDisjointQQA.blockCBNorm_amplitude_le_one` |
| Proposition 2.3 (and Figure 3) | `Papers.arxiv_2609_05201.BoundedAdaptivityQQA.acceptProb_eq_opChainForm`, `Papers.arxiv_2609_05201.BoundedAdaptivityQQA.exists_cb_multilinear` |
| Proposition 2.4 & Remark 2.5 | `Papers.arxiv_2609_05201.NonAdaptiveQQA.exists_cb_linear`, `Papers.arxiv_2609_05201.multilinearCBNorm_fin_one_eq_sum_abs` |
| Theorem 3.1 & Remark 3.2 | `Papers.arxiv_2609_05201.sum_traceNorm_blockSliceMatrix_le_blockCBNorm`, `Papers.arxiv_2609_05201.sqrt_sum_sq_le_traceNorm`, `Papers.arxiv_2609_05201.sum_sqrt_blockCoeff_sq_le_blockCBNorm` |
| Corollary 3.3 | `Papers.arxiv_2609_05201.bh_blockCoeff_le_blockCBNorm`, `Papers.arxiv_2609_05201.bh_blockCoeff_blockFirstProd_eq`, `Papers.arxiv_2609_05201.bh_blockCoeff_fin_one_tight` |
| Theorem 3.4 | `Papers.arxiv_2609_05201.exists_dtree_simAA` |
| Theorem 3.5 & Claim 3.6 | `Papers.arxiv_2609_05201.rec_le_of_step_ceil`, `Papers.arxiv_2609_05201.rec_le_of_step_floor`, `Papers.arxiv_2609_05201.simInfTree`, `Papers.arxiv_2609_05201.cubeExpect_remTotalInf_le`, `Papers.arxiv_2609_05201.exists_dtree_simInf` |
| Remark 3.7 | `Papers.arxiv_2609_05201.BlockDisjointQQA.exists_dtree_simAA_amplitude`, `Papers.arxiv_2609_05201.BlockDisjointQQA.exists_dtree_simInf_amplitude`, `Papers.arxiv_2609_05201.BlockDisjointQQA.simulation_comparison` |
| Lemma 4.1 | `Papers.arxiv_2609_05201.fourierCoeff_eq_sum_oddQuerySet_of_oracleVec` |
| Remark 4.2 | `Papers.arxiv_2609_05201.fourierLevelL1_sub_one_le_sqrt_choose_mul_multilinearCBNorm`, `Papers.arxiv_2609_05201.StandardQQA.fourierLevelL1_two_mul_sub_one_le_sqrt_choose` |
| Theorem 4.3 & Lemma 4.4 | `Papers.arxiv_2609_05201.fourierCoeff_eq_sum_oddQuerySet_of_tensorDiagPow`, `Papers.arxiv_2609_05201.fourierLevelL1_le_sqrt_choose_mul_choose_mul_multilinearCBNorm`, `Papers.arxiv_2609_05201.BoundedAdaptivityQQA.fourierLevelL1_two_mul_le_sqrt_choose_mul_choose`, `Papers.arxiv_2609_05201.BoundedAdaptivityQQA.fourierLevelL1_two_mul_le` |
| Fact 5.1 | `Papers.arxiv_2609_05201.csSup_abs_boolSign_eq_multilinearCBNorm`, `Papers.arxiv_2609_05201.csSup_abs_boolSign_eq_sum_abs`, `Papers.arxiv_2609_05201.linearForm_sup_eq_cb_eq_l1` |
| Claim 5.2 | `Papers.arxiv_2609_05201.exists_nonAdaptiveRand_fourierL1`, `Papers.arxiv_2609_05201.exists_nonAdaptiveRand_fourierL1_log` |
