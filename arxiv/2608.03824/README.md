# Impossibility of Perfectly Complete Many-Round Key Agreement in the QROM

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Longcheng Li, Qian Li, Xingjian Li, and Qipeng Liu,
*Impossibility of Perfectly Complete Many-Round Key Agreement in the QROM* (`arXiv:2608.03824`),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Impossibility of Perfectly Complete Many-Round Key Agreement in the QROM*
- **Author(s)**: Longcheng Li, Qian Li, Xingjian Li, Qipeng Liu
- **Copyright**: Copyright © 2026 Longcheng Li, Qian Li, Xingjian Li, Qipeng Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.03824 (`arXiv:2608.03824v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

For any finite-round, perfectly complete QCCC (quantum computation with classical communication)
key-agreement protocol in the Boolean-output quantum random oracle model (QROM) in which Alice and
Bob start with independent (possibly mixed) private states and make at most $q_{\mathsf{A}}$ and
$q_{\mathsf{B}}$ quantum queries to the bit-XOR oracle
$O_{H_z}\lvert x, u\rangle = \lvert x, u \oplus H_z(x)\rangle$, setting
$d = \min\{2(q_{\mathsf{A}} + q_{\mathsf{B}}), N\}$ (with $N = 2^\lambda$ for oracle domain
$\{0, 1\}^\lambda$), there exists a passive deterministic classical-query eavesdropper
(`Eavesdropper`, realized as a transcript-indexed `Cslib.DecisionTree`) that:

1. makes at most $16 d^5 \le 512(q_{\mathsf{A}} + q_{\mathsf{B}})^5$ classical oracle queries on
   every transcript (independent of round count, transcript length, key length, and oracle-domain
   size);
2. for every oracle $z$ and every transcript $t$ with $\Pr[T = t \mid z] > 0$, outputs the unique
   key $k$ satisfying $\Pr[K_{\mathsf{A}} = K_{\mathsf{B}} = k \mid T = t, z] = 1$;
3. achieves global recovery probability $\Pr[K_{\mathsf{A}} = K_{\mathsf{B}} = K_{\mathsf{E}}] = 1$.

The formalization reuses `CslibFrontier` carriers directly: Boolean low-degree spaces and Fourier
analysis (`Cslib.BitString.lowDegree`, `Cslib.BitString.totalDegree`,
`Cslib.BitString.fourierCoeff`, `Cslib.BitString.exists_ne_zero_on_face_of_fourierCoeff_maximal`),
Minsky–Papert symmetrization (`Cslib.BitString.exists_natDegree_le_eval_eq_layerAverage`),
Markov brothers' inequality (`Polynomial.abs_eval_derivative_le_sq_mul`), deterministic decision
trees (`Cslib.DecisionTree`, `graft`, `bind`), quantum states, density matrices, and POVMs
(`Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.POVM`, `Cslib.Quantum.measureProb_run_mem_lowDegree`).

## Module Structure

- `Papers/arxiv_2608_03824.lean`: root umbrella importing all submodules.
- `Papers/arxiv_2608_03824/BooleanAnalysis.lean`: finite support `boolSupport`, Nisan–Szegedy
  support lower bound (`lem:support`), maximal pairwise-disjoint families of maximum-degree Fourier
  supports, and strict degree drop under hitting-set restriction.
- `Papers/arxiv_2608_03824/DiscreteMarkov.lean`: sharp discrete Markov inequality on the Boolean
  cube (`lem:discrete-markov`, $\deg(r) \ge \sqrt{b / 2}$).
- `Papers/arxiv_2608_03824/Separator.lean`: deterministic decision tree separator of depth at most
  $16 d^4$ for disjoint polynomial supports (`lem:separator`).
- `Papers/arxiv_2608_03824/QuantumModel.lean`: bit-XOR oracle `bitOracle` / `bitOracleMatrix`,
  polynomial method (`prop:polynomial-method`), finite-round QCCC protocol model (`QCCCInteraction`,
  `QCCCProtocol`) with genuine bipartite joint density-matrix execution, and low-degree transcript
  rectangularity (`lem:rectangularity`).
- `Papers/arxiv_2608_03824/KeyAgreement.lean`: disjoint key supports (`lem:disjoint-keys`),
  candidate-key bound (`cor:few-keys`), balanced binary-search eavesdropper, main impossibility
  theorem (`thm:main`, `thm:informal`), and a concrete non-degenerate perfectly complete `1`-query
  protocol witness (`exists_perfectlyComplete_qccc_protocol`).

## Source-to-Lean Correspondence (`arXiv:2608.03824`, `main.tex`)

| Source item | Location | Lean declaration(s) |
| :--- | :--- | :--- |
| Lemma 2.1 (`lem:support`) | `main.tex:233-236` | `Papers.arxiv_2608_03824.card_boolSupport_ge_two_pow_sub_degree` |
| Lemma 2.2 (`prop:polynomial-method`) | `main.tex:238-240` | `Papers.arxiv_2608_03824.bbcmw_acceptance_prob_totalDegree`, `Papers.arxiv_2608_03824.postselected_norm_sq_totalDegree` |
| Lemma 2.3 (`lem:discrete-markov`) | `main.tex:300-308` | `Papers.arxiv_2608_03824.discrete_markov_sq_bound`, `Papers.arxiv_2608_03824.discrete_markov_sqrt_bound` |
| Lemma 3.2 (`lem:rectangularity`) | `main.tex:345-360` | `Papers.arxiv_2608_03824.QCCCProtocol.transcript_rectangularity`, `Papers.arxiv_2608_03824.QCCCProtocol.jointProb_eq_mul` |
| Lemma 3.3 (`lem:disjoint-keys`) | `main.tex:409-418` | `Papers.arxiv_2608_03824.QCCCProtocol.disjoint_key_supports`, `Papers.arxiv_2608_03824.QCCCProtocol.existsUnique_keyPoly_ne_zero` |
| Lemma 3.4 (`cor:few-keys`) | `main.tex:475-481` | `Papers.arxiv_2608_03824.QCCCProtocol.card_candidateKeys_le_two_pow` |
| Lemma 3.5 (`lem:separator`) | `main.tex:496-505` | `Papers.arxiv_2608_03824.exists_disjoint_support_separator` |
| Theorem 3.1 / Theorem 1.1 (`thm:main`, `thm:informal`) | `main.tex:316-337`, `main.tex:110-116` | `Papers.arxiv_2608_03824.impossibility_perfect_qccc_key_agreement`, `Papers.arxiv_2608_03824.impossibility_perfect_qccc_key_agreement_qrom` |
| Non-vacuity witness | — | `Papers.arxiv_2608_03824.exists_perfectlyComplete_qccc_protocol` |
