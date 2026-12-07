# How far is Kolmogorov-Loveland randomness from Martin-Löf randomness?

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tomislav Petrović, *"How far is Kolmogorov-Loveland randomness from
Martin-Löf randomness?"*, `arXiv:2610.13585v1` (`KLR=_EMLR.tex`).

## Source & Attribution

- **Title**: *How far is Kolmogorov-Loveland randomness from Martin-Löf randomness?*
- **Author(s)**: Tomislav Petrović
- **Copyright**: Copyright © 2026 Tomislav Petrović (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.13585 (`arXiv:2610.13585v1`); arXiv cs.CC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live strictly in `namespace Papers.arxiv_2610_13585` and build directly on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`fairCoinMeasure`,
`PiNat.wordCylinder`, `Computability.IsMartinLofRandom`, `Computability.IsCESupermartingale`,
`Computability.optimalCESupermartingale`, `Computability.KLBettingStrategy`,
`Computability.IsKolmogorovLovelandRandom`).

| Module | Contents |
|---|---|
| `Papers/arxiv_2610_13585/Defs.lean` | Lower semicomputability, finite assignments, encodings, scan rules, total nonmonotonic betting strategies, and the bridge to `Computability.KLBettingStrategy` / `IsKolmogorovLovelandRandom` (Section 2). |
| `Papers/arxiv_2610_13585/PartialMeasures.lean` | Partial measures, semimeasures, partial computable martingales, PCR, and computable dominating enumeration `enumRatMeasure` (Sections 2–3). |
| `Papers/arxiv_2610_13585/PaperEncoding.lean` | The Section 4 encoding `paperEncoding` (`encVal`, `encPos`, `encAssign`, `claim_E_is_encoding`), `univApprox`, stage anchor `stageAnchor`, and disjoint enumeration `stageMStr` with Ville measure bound. |
| `Papers/arxiv_2610_13585/PcrErrata.lean` | Literal Section 3 recursion `litFQ`, weighted capital `litWeightedCap`, and computable counterexamples (`nonvacuity_ceLitSetup`, `not_claim_cl_v_literal`, `not_claim_cl_indstep_literal`) to the literal Claims 2 and 3. |
| `Papers/arxiv_2610_13585/PcrRepair.lean` | Sharp stopped-martingale repair (`stoppedCap`, `repairedWeightedCap`, `repairedFQ`, `partrec_repairedFQ`, `repaired_cl_v`, `repaired_cl_indstep`, `repaired_cl_H`). |
| `Papers/arxiv_2610_13585/PcrEncoding.lean` | Good sequence/pair `(goodAlpha, goodBeta)`, PCR proof, lower semicomputable semimeasure `gamma`, non-MLR proof, and Theorem 3.1 (`thm_no_E_for_PCR`). |
| `Papers/arxiv_2610_13585/KlrStage.lean` | Section 4 stage state, Phases F, R, and C definitions, and single-iteration structural invariants. |
| `Papers/arxiv_2610_13585/KlrStageProofs.lean` | Leaf-expansion invariants, Phase F/R/C martingale preservation, and proportional `Z`-weighting lemmas. |
| `Papers/arxiv_2610_13585/KlrStageClaims.lean` | Claims `claim_cl_F`, `claim_cl_R`, `claim_cl_R_minus`, Lemma `lemma_Z_cond_f_plus`, and full computability of stage transitions. |
| `Papers/arxiv_2610_13585/KlrStageExits.lean` | Lemma `lemma_FR_exit_seqs`, Proposition `prop_stage`, and stage-level leaf-pool expansion invariants. |
| `Papers/arxiv_2610_13585/KlrGlobalState.lean` | Computable global stage-tree scheduler (`globalState`) and state monotonicity/consistency invariants. |
| `Papers/arxiv_2610_13585/KlrGlobalTree.lean` | Global strategy tree invariants, prefix compatibility, and capital propagation across spawned child stages. |
| `Papers/arxiv_2610_13585/KlrEncoding.lean` | Totality (`exists_emit_globalState_A`/`B`), `strategyA`, `strategyB`, computability, Theorem 4.1 (`thm_KLR_eq_EMLR`), `thm_KLR_eq_EMLR_KLBettingStrategy`, and `cor_nonMLR_imp_nonKLR_in_paperEncoding`. |
| `Papers/arxiv_2610_13585.lean` | Root umbrella re-exporting all submodules. |

## Paper-to-Lean Correspondence

| Paper Item (`KLR=_EMLR.tex`) | Lean Declaration (`Papers.arxiv_2610_13585.*`) |
|---|---|
| Defs. 2.1–2.8 (`L109–186`) | `IsLowerSemicomputable`, `PartialMeasure`, `Semimeasure`, `IsScanRule`, `TotalBettingStrategy`, `IsPartiallyComputablyRandom`, `IsKolmogorovLovelandRandom`, `IsMartinLofRandom`, `Encoding` |
| Theorem 3.1 (`L193–195`) | `thm_no_E_for_PCR` |
| Claim 1 (`L253–259`) | `repaired_cl_H` (repaired; see Formalization Notes) |
| Claim 2 (`L261–265`) | `not_claim_cl_v_literal` (refutation of literal form), `repaired_cl_v` (repaired) |
| Claim 3 (`L281–285`) | `not_claim_cl_indstep_literal` (refutation of literal form), `repaired_cl_indstep` (repaired) |
| Claim 4 (`L311–313`) | `goodBeta_mem_encoding`, `goodBeta_isPartiallyComputablyRandom` |
| Claim 5 (`L328–330`) | `gamma_isLowerSemicomputableSemimeasure` |
| Claim 6 (`L357–359`) | `goodAlpha_not_isMartinLofRandom` |
| Theorem 4.1 (`L371–373`) | `thm_KLR_eq_EMLR`, `thm_KLR_eq_EMLR_KLBettingStrategy`, `cor_nonMLR_imp_nonKLR_in_paperEncoding` |
| Def. 4.1 & Claim 7 (`L376–393`) | `paperEncoding`, `isComputableEncoding_paperEncoding`, `claim_E_is_encoding` |
| Claim 8 (`L522–547`) | `claim_cl_F` |
| Claim 9 (`L591–614`) | `claim_cl_R` |
| Claim 10 (`L636–640`) | `claim_cl_R_minus` |
| Lemma 1 (`L663–665`) | `lemma_Z_cond_f_plus` |
| Lemma 2 (`L702–709`) | `lemma_FR_exit_seqs` |
| Proposition 1 (`L762–769`) | `prop_stage` |

## Formalization Notes

1. **Section 3 running supremum vs. stopped martingale (`KLR=_EMLR.tex:224,261-285`, `arXiv:2610.13585v1`):**
   In the proof of Theorem 3.1, the paper defines the weighted capital sum
   $C_n(b) = \sum_{i \le n} q_i \hat\mu_i(b)$ using the running maximum
   $\hat\mu_i(s) = \sup_{\ell \le |s|} \dot\mu_i(s[1:\ell])$ (`L200`, `L224`), and asserts in the
   proof of Claim 2 (`L273`) that
   $(C_{i_1}(b'0) + C_{i_1}(b'1))/2 = C_{i_1}(b')$. Because the running maximum $\hat\mu_i$ is
   strictly a submartingale rather than a martingale when capital dips below its previous peak, the
   literal Claims 2 (`L261–265`) and 3 (`L281–285`) fail under all
   standing hypotheses. We commit an explicit computable counterexample under standard Lean axioms
   (`Papers.arxiv_2610_13585.nonvacuity_ceLitSetup`,
   `Papers.arxiv_2610_13585.not_claim_cl_v_literal`,
   `Papers.arxiv_2610_13585.not_claim_cl_indstep_literal`) with `idEncoding` and computable
   measures `ceMu0`, `ceMu1`, `ceMu2` where $C_2(0^6) = 7/4 < 2$ while both extensions satisfy
   $C_2(0^7) = 2$ and $C_2(0^6 1) = 9/4$, causing the literal search `litFQ` to diverge.
   Replacing $\hat\mu_i$ in $C_n$ with the stopped martingale `stoppedCap (μ i) (2 / q_i)` frozen
   at threshold $2 / q_i$ (and requiring strict growth $|b''| > |b|$ in the search) preserves the
   exact martingale averaging identity wherever $C_n^*(b') < 2$, restores Claim 2
   (`repaired_cl_v`), Claim 3 (`repaired_cl_indstep`), and Claim 1
   (`repaired_cl_H`), still bounds every active martingale by $2 / q_i$ along $\beta$, and
   completes the proof of Theorem 3.1 (`thm_no_E_for_PCR`) unchanged.

2. **Root case of `G(ε)` in Section 3 (`KLR=_EMLR.tex:324-326`, `arXiv:2610.13585v1`):**
   The definition of $G(a)$ requires $a' \prec a \preceq a''$, which is empty for $a = \epsilon$.
   Including the empty sequence `[]` in $G(\epsilon)$ yields $\gamma(\epsilon) = 1$ with
   $\gamma(0) + \gamma(1) \le \sum_s w([s]) = 1 = \gamma(\epsilon)$, making $\gamma$ a valid
   lower semicomputable semimeasure as claimed in Claim 5 (`L328–330`).

3. **Typographical slips in Section 4 proofs (statements unaffected):**
   In `KLR=_EMLR.tex`, the prose in Phase R (`L473`) writes $\nu_R(r'0) = \nu_R(b'1) = \frac{1}{2}\mu_R(r')$
   for $\nu_R(r'0) = \nu_R(r'1) = \frac{1}{2}\nu_R(r')$, the stage set-difference (`L448`) writes
   $\tilde M \setminus \tilde v$ for $\tilde v \setminus \tilde M$, and `L741` in the proof of
   Lemma 2 writes $\dot\nu_R(r^\circ) = 2\dot\nu_R(r) = T$ where the
   exact bound is $\dot\mu_R(r^\circ) = \dot\eta_R(r^\circ) + \dot\nu_R(r^\circ) = \frac{1}{2}\dot\mu_R(r) + \dot\mu_R(r) = \frac{3}{2}\dot\mu_R(r) = T$.
   All formal statements in Section 4 hold verbatim as written.
