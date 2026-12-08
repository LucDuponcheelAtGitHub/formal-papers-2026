# Verification with Transfer: Exact Information Frontiers and Their Price in Calls

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Hazar Yueksel, *"Verification with Transfer: Exact Information Frontiers and Their Price in Calls"* (`arXiv:2610.12211v1`), built inside `namespace Papers.arxiv_2610_12211` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Verification with Transfer: Exact Information Frontiers and Their Price in Calls*
- **Author(s)**: Hazar Yueksel
- **Copyright**: Copyright © 2026 Hazar Yueksel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.12211 (`arXiv:2610.12211v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Assumptions

- **Axioms**: Every mathematical definition, lemma, proposition, theorem, and corollary in this formalization is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Both cited external results used for Proposition 5—the Cardinal et al. (2008/2010) chromatic-vs-graph entropy gap on interval orders and the Li–El Gamal (2018) finite-alphabet Strong Functional Representation Lemma—are proved directly in Lean rather than postulated.
- **Formalized scope**: All mathematical results in Sections 2–4 and Appendices A–O of `arXiv:2610.12211v1` are formalized, together with the certificate lower bounds of Appendix U (`app:compute`) and the analytical ordering/Jensen bounds for Tables 2–3 in Appendix T (`app:controls27`). These cover Propositions 1, 5, 6, 8, and 14; Lemma 3; Theorems 2, 4, 7, 9, 10, and 13; Corollaries 11 and 12; eqs. (1)–(33); the algorithmic closure enumeration, $\mathcal{N}_h \le (h+1)2^{h^2/4+2}$ subspace bound, and checkable QSP certificate soundness of Theorem 10; and the sample-complexity, exact-product, and basis-invariant semantic-transfer clauses of Proposition 14.
- **Outside formal scope**: Empirical neural-network training curves, PyTorch/SageMath/`GHWs` solver timings, and numerical simulation experiments in Section 4, Appendix F (`app:illustrations`), and Appendices P–T are computational illustrations/benchmarks and are not formalized; however, the underlying mathematical bounds of Section 4 and Appendix T (eq. (15) delivered-vs-used bits, sampling waiting-time lower bound, ordered posterior verification rank, and per-bit autoregressive Jensen inequality) are formally proved in `LinearCoding.lean`.

## Module Map

All modules export definitions and theorems inside `namespace Papers.arxiv_2610_12211` under [`Papers/arxiv_2610_12211/`](Papers/arxiv_2610_12211/):

| Module | Paper Coverage | Main Contents |
|:--- |:--- |:--- |
| [`Model.lean`](Papers/arxiv_2610_12211/Model.lean) | §2 (`sec:model`) | Base-2 information primitives (`binEntropyBase2` via `Real.binEntropy`, `klb` via `InformationTheory.binaryKLDiv`, `klp`, `klPMF`), `ListCand`, `Rn` on `DiscreteChannel`, `Proto`, `baux`, `ecalls`, `acc`, `succ`, `Proto.prune` |
| [`Benchmark.lean`](Papers/arxiv_2610_12211/Benchmark.lean) | §2, App. A (`prop:coverage`, eqs. (1)–(3)) | Local benchmark `coverageVal` ($V_n$), `Vg` ($V_n^G \le V_n$), blind/target-only bounds `prop1_upper`, `prop1_attain`, `prop1_best`, unique-answer top-$(n+1)$ |
| [`Converse.lean`](Papers/arxiv_2610_12211/Converse.lean) | §2.1, App. B (`lem:selective`, eqs. (6)–(7), (16)) | Selective-channel reference law `Proto.refProto`, path-KL identity (`klPath_eq`), `selective_converse_general`, `selective_converse`, tail bound |
| [`Duality.lean`](Papers/arxiv_2610_12211/Duality.lean) | App. C, App. U (`eq:dual`, eqs. (4)–(5), (17)–(18), (23)) | `Rn_attained`, convexity/monotonicity of `Rn`, Gibbs dual formulas, `app:compute` finite certificates, reference-prior strong duality |
| [`Frontier.lean`](Papers/arxiv_2610_12211/Frontier.lean) | §2.1–2.2, App. B, D–E (`thm:exact`, `cor:zero`, eqs. (26)–(28)) | `thm2_isLeast`, `thm2_isLeast_as`, `thm2_attained_single_call`, `thm2_hardcap`, `thm2_tail_decomposition`, water-filling `cor12_clip`, $(0.8,0.1,0.1)$ & $M=4$ examples, `transitive_attains`, list-Fano, random-budget separation, Erokhin $\epsilon$-entropy |
| [`FixedSources.lean`](Papers/arxiv_2610_12211/FixedSources.lean) | §2.2, App. G (`thm:fixed`, eq. (8)) | History-dependent `FixedBank` & `FixedProto`, source-first reordering preserving hard rectangular/total caps, eq. (8), App. G boundaries |
| [`Calls.lean`](Papers/arxiv_2610_12211/Calls.lean) | §2.2, App. I (`thm:calls`) | Per-call reply-alphabet converses (`baux_le_pElgcalls`, `thm4i_*`), Kraft list-coding & zero-error achievability (`thm4ii_zero_error`, sharpness) |
| [`CallsEveryS.lean`](Papers/arxiv_2610_12211/CallsEveryS.lean) | §2.2, App. I (`thm:calls`(ii), `prop:interleave`) | Coverage conditioning (`grouping_Rn_le`), $1 + \log_2 5$ bound at every $s$ (`thm4ii_every_s`), Proposition 6 interleaving vs source-first gaps |
| [`NoisySep.lean`](Papers/arxiv_2610_12211/NoisySep.lean) | §2.2, App. I, J–K (`prop:noisy`(i), `thm:noise`, eqs. (29)–(30)) | Both noisy-verifier converses, `infoCapacity_exactVerifier`, exact interleaved vs upfront optimum on noisy binary verification, asymptotic gaps |
| [`NoisyExamples.lean`](Papers/arxiv_2610_12211/NoisyExamples.lean) | §2.2, App. I, L (`prop:noisy`(ii), eq. (31), Table 1) | Two-source Z-channel `1 / (2 * η)` error separation, exact single-source value eq. (31), balanced-partition vs reveal–erasure separations |
| [`GraphEntropy.lean`](Papers/arxiv_2610_12211/GraphEntropy.lean) | §2.2, App. I (`prop:general`) | Independent-set acceptance, `coloringEntropy`, `chromaticEntropy`, `kornerEntropy` on `PaperLib.SimpleGraph.stableSetPolytope`, `Rn_zero_eq_kornerEntropy`, `dyadicIntervalGraph` |
| [`GraphProtocolGap.lean`](Papers/arxiv_2610_12211/GraphProtocolGap.lean) | §2.2, App. I (`prop:general`) | Mixture derandomization (`proto_derand`), `prop5_ecalls_ge_chromaticEntropy`, `kornerEntropy_le_chromaticEntropy`, index-pairing gap for all $n$ |
| [`IntervalOrderGap.lean`](Papers/arxiv_2610_12211/IntervalOrderGap.lean) | §2.2, App. I (`prop:general`) | Direct proof of unbounded $H_\chi - H_{\mathrm{K}}$ gap on dyadic interval orders $I_k$ for $n = 0$ and all $n$, attaining $\Omega(\log \log M)$ & $\Omega(\log H_{\mathrm{K}})$ |
| [`SFRLCore.lean`](Papers/arxiv_2610_12211/SFRLCore.lean) | App. I (`prop:general`) | Direct proof of finite-alphabet Strong Functional Representation Lemma (`sfrl_finite` and `sfrl_finite_condMI`) via `expMeasure 1` + Carathéodory |
| [`SFRL.lean`](Papers/arxiv_2610_12211/SFRL.lean) | §2.2, App. I (`prop:general`) | 2-point LP reduction, bounded prefix-free codes, `prop5_upper` ($\mathbb{E}[Q] \le \mathcal{R}_n + \log_2(\mathcal{R}_n + 1) + 5$), `prop5_Hchi_le_HK` |
| [`LinearRank.lean`](Papers/arxiv_2610_12211/LinearRank.lean) | §3, App. H–I (`thm:rank`, `cor:waste`, eqs. (9)–(11)) | Linear source banks over `ZMod 2`, affine fibers, eq. (9) $I(A;Z_S) = \rho(S)$, `thm9_rect`, `thm9_total`, `minHardCap`, source-first & interleaved call excess |
| [`LinearQSP.lean`](Papers/arxiv_2610_12211/LinearQSP.lean) | §3, App. M, I (`thm:qsp`, `cor:waste`, eqs. (12)–(13)) | Quotient space & `targetGain`, `thm10_qsp`, `closureEnum`, `qBinom` bound $\mathcal{N}_h \le (h+1)2^{h^2/4+2}$, checkable `QSPCertificate`, `nuisanceCost` |
| [`LinearCoding.lean`](Papers/arxiv_2610_12211/LinearCoding.lean) | §3–4, App. N–O, T (`thm:learnlinear`, eqs. (14)–(15), (32)–(33)) | RGHW eq. (14) on `TauCeti.LinearCode`, Forney `euclideanDual` bijection, syndrome decoding, eq. (15) ruler, sampling/ordered guesses/per-bit Jensen, Proposition 14 & semantic transfer |

## Related formalizations

- **Companion Lean 4 formalization (Hazar Yueksel, arXiv ancillary files)** ([https://arxiv.org/src/2610.12211v1/anc](https://arxiv.org/src/2610.12211v1/anc)) — Authors' original Lean 4 formalization bundled as arXiv ancillary files with arXiv:2610.12211v1; this Lean 4 package is an independent AI-generated formalization from the paper.
