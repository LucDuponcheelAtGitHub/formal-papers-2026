# Online Frank--Wolfe Cannot Beat $T^{3/4}$: Lower Bounds for Linear-Oracle Online Learning

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mohit Sinha, *Online Frank--Wolfe Cannot Beat $T^{3/4}$: Lower Bounds for Linear-Oracle Online Learning* (`arXiv:2609.38375v1`; recorded in arXiv metadata as *Lower Bounds for Linear-Oracle Online Learning*). All formalized mathematical results are exported from `Papers.arxiv_2609_38375` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry` placeholders or external axioms.

## Source & Attribution

- **Title**: *Lower Bounds for Linear-Oracle Online Learning* (compiled manuscript title: *Online Frank--Wolfe Cannot Beat $T^{3/4}$: Lower Bounds for Linear-Oracle Online Learning*)
- **Author(s)**: Mohit Sinha
- **Copyright**: Copyright © 2026 Mohit Sinha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.38375 (`arXiv:2609.38375v1`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Computational Experiments

- Every compiled mathematical definition, construction, equation, lemma, proposition, theorem, and corollary in `main.tex`, `appendix_chain.tex`, `appendix_strict.tex`, and `appendix_proofs.tex` is formalized in `Papers/arxiv-2609.38375/`.
- Table 1 (`main.tex`) summarizes the hypotheses, dimensions, oracle quantifiers, and constants of Theorem 3 (`deterministic_oracle_lower_bound`) and Corollary 4 (`strict_minimizer_lower_bound`).
- Section 5.1 (Table 2, `generated/experiments_text.tex`, `generated/certified_examples_table.tex`) and Appendix G (Figure 1, `generated/experiments_appendix.tex`) describe finite-horizon Clarabel numerical SDP searches and external integer/outward-interval certificate checks at $T = 10, 20, 30, 40, 50, 60$ for the tuned schedule with $L = D = 1$; the raw rounded rational Gram matrices and polynomial certificates are external computational artifacts not present in the TeX source. Inside Lean, `Papers.arxiv_2609_38375.tunedSchedule_nonvacuous_example` formally certifies joint non-vacuity, strict positivity ($\sqrt{3} \le \text{temporalBound } R \le V$), and fixed-oracle regret lower bounds ($\sqrt{3}/2 \le R_T$) for `tunedSchedule 3 1 1`.

## Modules & Source Correspondence

| Module | Source Section / Labels | Key Declarations (`Papers.arxiv_2609_38375.*`) |
|:--- |:--- |:--- |
| `Papers/arxiv-2609.38375.lean` | Umbrella re-export | Imports all 9 submodules below |
| `Papers/arxiv-2609.38375/Model.lean` | `main.tex` Section 2, Equation (1), Lemma 1, Equation (7), tuned schedule | `IsAdmissibleDomain`, `IsAdmissibleGradientSeq`, `IsExactLMO`, `regret`, `regretAgainst`, `DeterministicLearner`, `IsUniformlyFeasible`, `DeterministicLearner.played_mem_observedHull`, `FixedSchedule`, `tunedSchedule` |
| `Papers/arxiv-2609.38375/PathConstruction.lean` | `main.tex` Section 3, Equations (2)–(5), Proposition 2; `appendix_chain.tex` Appendix A | `pathLaplacian`, `pathGramMatrix`, `pathGramMatrix_posDef`, `pathIncrement`, `pathVertex`, `pathDomain`, `pathDualIncrement`, `norm_sub_pathVertex_sq`, `diam_pathDomain`, `inner_pathVertex_of_lt`, `norm_sq_pathDualIncrement_le`, `leastIndexVertexLMO`, `pathGap`, `pathGradient`, `spanQuery_regret_eq` |
| `Papers/arxiv-2609.38375/DeterministicLowerBound.lean` | `main.tex` Theorem 3, Equation (6); `appendix_chain.tex` Appendix B | `deterministic_oracle_lower_bound` |
| `Papers/arxiv-2609.38375/StrictMinimizers.lean` | `main.tex` Section 4, Corollary 4, tuned schedule; `appendix_strict.tex` Appendix C | `strict_minimizer_lower_bound`, `tunedSchedule_recurrence`, `tunedSchedule_strict_lower_bound` |
| `Papers/arxiv-2609.38375/Canonicalization.lean` | `main.tex` Section 5; `appendix_proofs.tex` Appendix D, Lemma 5, Equation (10) | `IsPosScalingInvariant`, `ReducedScheme`, `canonicalize`, `canonicalizeAlias`, `canonicalize_outputs_eq`, `canonicalize_decisions_eq`, `lemma_canonicalization`, `rowNorm`, `totalRowNorm`, `staleMass`, `staleMassSqSum`, `temporalBound` |
| `Papers/arxiv-2609.38375/PepDuality.lean` | `appendix_proofs.tex` Appendix D.2, Equations (11)–(12), Lemma 6 | `PepConstraintIdx`, `pepPrimalObj`, `IsPepPrimalFeasible`, `pepPrimalValue`, `pepDualMatrix`, `pepDualObj`, `IsPepDualFeasible`, `pepDualValue`, `pepSymmSDP`, `pepWeakDuality`, `pepPrimalValue_eq_pepDualValue`, `exists_pepPrimalOptimal`, `pepPrimalFeasible_realization`, `pepGramMatrix_isPepPrimalFeasible`, `lemma_pep_duality` |
| `Papers/arxiv-2609.38375/ConcentratedWeights.lean` | `appendix_proofs.tex` Proposition 7 | `concVertex`, `concDomain`, `concOracle`, `isExactLMO_concOracle`, `totalRowNorm_div_sqrt_two_le_pepPrimalValue`, `proposition_concentration` |
| `Papers/arxiv-2609.38375/HarmonicPotential.lean` | `appendix_proofs.tex` Appendix E, Lemma 8, Proposition 9, Equations (13)–(14) | `lemma_harmonic_potential_existence`, `pepDualLambda_pos`, `harmonic_cut_inequality`, `temporalBound_le_pepDualObj`, `temporalBound_le_pepPrimalValue`, `proposition_harmonic` |
| `Papers/arxiv-2609.38375/FixedOracleRealization.lean` | `main.tex` Equation (8); `appendix_proofs.tex` Appendix F, Lemma 10, Lemma 11 | `schedule_sdp_lower_bound`, `sqrt_le_temporalBound`, `lemma_pd_witness`, `lemma_fixed_oracle_realization`, `tunedSchedule_nonvacuous_example` |

## Verification

Build the full formalization from the repository root with:

```bash
lake build
```
