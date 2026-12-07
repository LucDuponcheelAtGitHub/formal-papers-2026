# Multi-copy and Catalytic Superactivation of Genuine Multipartite Nonlocality

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Bora Ulu, Mirjam Weilenmann, and Nicolas Brunner**, *"Multi-copy and Catalytic Superactivation of Genuine Multipartite Nonlocality"* (`arXiv:2609.07380v1`, quant-ph, 2026), exported under `Papers.arxiv_2609_07380`.

## Source & Attribution

- **Title**: *Multi-copy and Catalytic Superactivation of Genuine Multipartite Nonlocality*
- **Author(s)**: Bora Ulu, Mirjam Weilenmann, Nicolas Brunner
- **Copyright**: Copyright © 2026 Bora Ulu, Mirjam Weilenmann, Nicolas Brunner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.07380 (`arXiv:2609.07380v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None. (Minor notational variations in `paper__.tex`—such as writing $I^*(P) = I_3(P)$ in the prose immediately preceding general Eq. (825) (`I_K`) and omitting output-bit primes in lines 895–896—leave all compiled statements mathematically sound and are formalized in full $K$-party generality.)

## Scope & Architecture

This package formalizes 100% of the compiled mathematical definitions, constructions, lemmas, propositions, and appendices of `paper__.tex` (Sections 1–6 and Appendices A–E) strictly inside `namespace Papers.arxiv_2609_07380` on canonical `TauCeti.Analysis.CStarAlgebra` (`CStarMatrix`) and `PaperLib.InformationTheory` (`QuantumObservable`, `Matrix.piKronecker`) carriers.

### Modules

- `Papers/arxiv_2609_07380.lean`: Root re-export module for `Papers.arxiv_2609_07380`.
- `Papers/arxiv_2609_07380/Basic.lean`: Multipartite conditional probability tables (`Behaviour`), normalization (`IsBehaviour`), local polytope $\mathcal{L}_K$ (`IsLocal`), non-signalling correlations $\mathcal{NS}_K$ (`IsNonSignalling`), bipartition products (`bipartitionProd`), biseparable no-signalling polytope $\mathcal{N}_K^2$ (`IsBiseparableNS`), $(K-1)$-separable polytope $\mathcal{N}_K^{K-1}$ (`IsKMinusOneSeparableNS`), inclusion $\mathcal{L}_K \subset \mathcal{N}_K^{K-1} \subset \mathcal{N}_K^2 \subset \mathcal{NS}_K$, and GMNL (`IsGMNL`).
- `Papers/arxiv_2609_07380/QuantumRealization.lean`: Multipartite Born rule (`quantumBehaviour`) via `QuantumInformation.QuantumObservable` and `Matrix.piKronecker`, quantum-realizable behaviours $\mathcal{Q}_K$ (`IsQuantumBehaviour`), convexity, $\mathcal{Q}_K \subseteq \mathcal{NS}_K$, $\mathcal{L}_K \subseteq \mathcal{Q}_K$, and bipartition products.
- `Papers/arxiv_2609_07380/Wirings.lean`: Two-box classical deterministic ordered wirings (`PartyWiring`, `OrderedWiring`), bilinearity (`OrderedWiring.apply_linear_left`, `OrderedWiring.apply_linear_right`), and preservation of $\mathcal{NS}_K$ (`OrderedWiring.isNonSignalling`) and $\mathcal{L}_K$ (`OrderedWiring.isLocal`).
- `Papers/arxiv_2609_07380/MultiCopyWirings.lean`: Parallel quantum-preserving two-box wirings (`parallelOrderedWiring`), tripartite XOR wiring (`tripartiteXorWiring`), `m`-copy AND wiring (`multiCopyAndWiring`), multilinearity, and `m`-fold tensor power $P^{\otimes m}$ (`tensorPower`).
- `Papers/arxiv_2609_07380/HardyBoxes.lean`: Two-qubit Hardy state $|\psi\rangle$ (`hardyState`), Pauli projective measurements (`hardyObs`), Born distribution $P_H$ (`hardyBox`), zeros `P_H(01|01) = P_H(10|10) = P_H(00|11) = 0`, `P_H(00|00) = p(t) > 0`, and violation of the Clauser–Horne inequality (`hardyFunctional_le_zero_of_isLocal`, `hardyFunctional_hardyBox`).
- `Papers/arxiv_2609_07380/TripartiteExample.lean`: Section 3 tripartite PR-box mixture $P$ (`prExample`), XOR wiring `tripartiteXorWiring P P = prExampleWired`, and Appendix A class-169 GMNL witness $I_{\mathrm{GMNL}}^{169}$ (`i169GMNL`) proving `i169GMNL_le_zero_of_isBiseparableNS`, `i169GMNL_prExampleWired = 6`, and `isGMNL_prExampleWired`.
- `Papers/arxiv_2609_07380/LiftedInequality.lean`: Appendix B lifted bipartite marginals $Q_k^P$ (`liftedBipartite`), lifted witness $I_K$ (`liftedWitness`), and proof that $I_K(P) \le 0$ for every $P \in \mathcal{N}_K^2$ (`liftedWitness_le_zero_of_isBiseparableNS`).
- `Papers/arxiv_2609_07380/CausalMultiWirings.lean`: Appendix D general $n$-box adaptive causal local wirings (`PartyCausalWiring`, `CausalMultiWiring`), multilinearity, preservation of $\mathcal{NS}_K$ and $\mathcal{L}_K$, and single-copy preservation of biseparability (`isBiseparableNS_of_singleCopyCausalWiring`).
- `Papers/arxiv_2609_07380/CatalyticActivation.lean`: Section 5 and Appendix D biseparable catalyst (`catalystBox`), flag-conditioned catalytic protocol (`catalyticTotal`), marginals (`catalyticCatalystMarginal`, `catalyticTargetMarginal`), and `proposition2_catalytic_superactivation`.
- `Papers/arxiv_2609_07380/CatalyticAppendixE.lean`: Appendix E explicit 2-box Boolean-register `OrderedWiring` (`appECatalyticWiring`, `appECatalystBox`), catalyst marginal recovery (`appECatalyticWiring_catalystMarginal_eq`), and target marginal activation (`appECatalyticWiring_targetMarginal_eq`).
- `Papers/arxiv_2609_07380/HardyFamily.lean`: Section 4 and Appendix C $(K-1)$-separable quantum Hardy family (`hardyFamilyComponent`, `hardyFamilyBox`) and biseparability of intermediate tensor powers $P^{\otimes i}$ for $i < K - 1$ (`isBiseparableNS_tensorPower_hardyFamilyBox`).
- `Papers/arxiv_2609_07380/QuantumSuperactivation.lean`: Appendix C Lemmas B.1–B.2, `proposition1_quantum_superactivation` (`K ≥ 3`), and concrete Hardy-family catalytic superactivation theorems (`catalytic_hardyFamilyBox_general` for Eq. (825) and `catalytic_hardyFamilyBox_appendixE` for Appendix E).

### Paper-to-Lean Correspondence Table

| Paper Item | Source Location | Lean Declaration(s) |
| --- | --- | --- |
| Local polytope $\mathcal{L}_K$ | `paper__.tex:142-148` | `IsLocal`, `detBehaviour`, `isLocal_iff_exists_prod` |
| Non-signalling set $\mathcal{NS}_K$ | `paper__.tex:149-157` | `IsNonSignalling`, `isNonSignalling_iff_bipartitions` |
| Biseparable $\mathcal{N}_K^2$, $\mathcal{N}_K^{K-1}$, GMNL | `paper__.tex:160-174` | `IsBiseparableNS`, `IsKMinusOneSeparableNS`, `isBiseparableNS_of_isKMinusOneSeparableNS`, `IsGMNL` |
| Ordered two-box wirings | `paper__.tex:185-188` | `PartyWiring`, `OrderedWiring`, `OrderedWiring.isNonSignalling`, `OrderedWiring.isLocal` |
| Section 3 PR-box mixture & XOR wiring | `paper__.tex:199-248`, `Fig. 5` (`illus5_alt2.png`) | `prBox`, `prExample`, `isBiseparableNS_prExample`, `not_isLocal_prExample`, `prExampleWired`, `isGMNL_prExampleWired` |
| Appendix A inequality $I_{\mathrm{GMNL}}^{169}$ | `paper__.tex:456-465` | `i169GMNL`, `i169GMNL_le_zero_of_isBiseparableNS`, `i169GMNL_pGMNL`, `i169GMNL_prExampleWired` |
| Two-qubit Hardy correlations $P_H$ & CH witness | `paper__.tex:267-290` | `hardyState`, `hardyObs`, `hardyBox`, `isQuantumBehaviour_hardyBox`, `hardyFunctional_le_zero_of_isLocal`, `hardyFunctional_hardyBox` |
| Lifted bipartite marginals $Q_k^P$ & witness $I_K$ | `paper__.tex:291-318`, App. B (`467-601`) | `LiftedAlphabet`, `liftedBipartite`, `liftedWitness`, `liftedWitness_le_zero_of_isBiseparableNS`, `isGMNL_of_liftedWitness_pos` |
| Hardy family $P$ and AND wiring (`Eq. (hardy_fam)`, `Eq. (and_wiring)`) | `paper__.tex:322-341`, `Fig. 2, 4` | `hardyFamilyBox`, `isQuantumBehaviour_hardyFamilyBox`, `isKMinusOneSeparableNS_hardyFamilyBox`, `multiCopyAndWiring`, `hardyWiredBox` |
| Proposition 1 | `paper__.tex:329-341`, App. C (`603-712`) | `proposition1_quantum_superactivation`, `liftedWitness_hardyWiredBox`, `isGMNL_hardyWiredBox` |
| Lemma B.1 | `paper__.tex:608-620` | `liftedWitness_eq_zero_of_support_one`, `liftedWitness_eq_zero_of_marginal_one` |
| Lemma B.2 (`\label{lem_B2}`, `Eq. (this_dist)`) | `paper__.tex:624-670` | `liftedWitness_eq_zero_zero_of_proportional`, `hardyProdBox`, `liftedWitness_hardyProdBox` |
| Proposition 2 (`\label{prop2}`, `Eq. (catalyst)`) | `paper__.tex:384-427`, App. D (`716-826`) | `catalystBox`, `isBiseparableNS_catalystBox_of_not_isGMNL`, `catalyticTotal`, `proposition2_catalytic_superactivation` |
| Appendix D catalytic instantiation (`Eq. (825)`) | `paper__.tex:822-826` | `isBiseparableNS_tensorPower_hardyFamilyBox`, `catalytic_hardyFamilyBox_general` |
| Appendix E 2-box Boolean-register wiring | `paper__.tex:828-903` | `appECatalystBox`, `appECatalyticWiring`, `appECatalyticWiring_catalystMarginal_eq`, `catalytic_hardyFamilyBox_appendixE` |
