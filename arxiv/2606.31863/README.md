# Formalization of *Most Properties are Undecidable for Transitive Tense Logics* (`arXiv:2606.31863v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **First-order definability (`cor_undec_properties_3` and `cor_undec_properties_3_strong`)**: In Section 2.1 of the paper, a tense logic $L$ is defined to be first-order definable if $L = \mathrm{Log}(\mathcal{K})$ for a class $\mathcal{K}$ of Kripke frames defined by a set of first-order sentences. `cor_undec_properties_3` and `remark_undec_nextKt_3` formalize this exact criterion (over `FirstOrder.Language.graph.Theory`), while `cor_undec_properties_3_strong` and `remark_undec_nextKt_3_strong` record undecidability for `MultiModal.IsFirstOrderDefinable` (which additionally requires $\mathrm{Fr}(L) = \mathrm{Mod}(T)$).
- **Coincidence with a fixed tabular logic (`cor_undec_properties_8` and `remark_undec_nextKt_8`)**: In accordance with Section 3's ambient lattice $\mathrm{NExt}(\mathbf{K4}_t)$ (and its proof via finite axiomatizability over $\mathbf{K4}_t$), the fixed tabular logic $L$ is assumed to satisfy $\mathbf{K4}_t \subseteq L$.
- **Expository and outlook remarks**: Historical literature entries in Table 1, the Section 3 bibliographic note recalling $2^{\aleph_0}$ coatoms in $\mathrm{NExt}(\mathbf{K4}_t)$, and the Section 4 open problems are expository remarks outside the paper's proved claims.

## Source & Attribution

- **Title**: *Most Properties are Undecidable for Transitive Tense Logics*
- **Author(s)**: Qian Chen, Tenyo Takahashi
- **Copyright**: Copyright © 2026 Qian Chen, Tenyo Takahashi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.31863 (`arXiv:2606.31863v1`); DOI: https://doi.org/10.4204/EPTCS.447.11; EPTCS 447, 2026, pp. 189-202
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of every mathematical definition, construction, lemma, proposition, theorem, and corollary in `main.tex` (`arXiv:2606.31863v1`).

All paper declarations live inside `namespace Papers.arxiv_2606_31863` on top of the canonical shared carriers in `PaperLib`:
- `PaperLib.Computability.Halting.{MinskyMachine, MinskyReachability, MinskyUndecidability}`: deterministic two-register Minsky machines, prime-exponent compilation from `Nat.Primrec`, and undecidability of the single-source configuration reachability problem (Theorem 2.4).
- `Papers.arxiv_2606_31863.Prerequisites.Logic.NeighborhoodModal.Tense`: normal bimodal tense logics $\mathbf{K}_t$ and $\mathbf{K4}_t$, bounded-radius neighborhood operators $\Delta^{\le n}$ and $\nabla^{\le n}$, tense Kripke frames, tense general frames, and canonical tense frames.
- `Papers.arxiv_2606_31863.Prerequisites.Logic.Modal.TabularTense`: metatheoretic logic properties (`IsConsistentLogic`, `IsKripkeComplete`, `HasFMP`, `IsTabular`, `IsCanonical`, `IsFirstOrderDefinable`, `IsLocallyTabular`, `IsDecidableLogic`, `IsDecidableProperty`), decidability of tabular tense logics, finite-extension undecidability transfer, characterization of the one-point irreflexive frame, Kripke completeness of locally tabular extensions of $\mathbf{K}_t$, finite axiomatizability of tabular extensions of $\mathbf{K}_t$, and tabularity of consistent extensions of tabular logics.

## Module Map

| Module | Source correspondence (`main.tex`) | Key declarations |
|:--- |:--- |:--- |
| [`GeneralFrame.lean`](Papers/arxiv_2606_31863/GeneralFrame.lean) | Section 2.2 Example 2.3; Section 3 Definition 3.1 ($\mathfrak{F}(\mathcal{M}, s, n, m)$), Proposition 3.3 ($\Delta^{\le k}$), Lemma 3.4 | `exampleOneMachine_reachable_iff`, `kripkeSatisfies_deltaIter_tense`, `generalFrame_satisfies_deltaIter`, `ChagrovWorld`, `chagrovFrame`, `chagrovFrame_relPow_tenseSharp_five`, `lem_FMsnm_basic` |
| [`EncodingFormulas.lean`](Papers/arxiv_2606_31863/EncodingFormulas.lean) | Section 3 point/register formulas and Lemma 3.6 (1)–(10) | `phiC`, `phiA`, `phiB`, `psiA`, `psiAPlus`, `psiB`, `psiBPlus`, `sigma`, `lem_FMsnm_ch_1`–`lem_FMsnm_ch_10` |
| [`MinskySimulation.lean`](Papers/arxiv_2606_31863/MinskySimulation.lean) | Section 3 instruction axioms $AxI$, $AxM$, Lemmas 3.7 and 3.8 | `pA`, `pB`, `p0`, `q0`, `cfgFormula`, `axInstr`, `axM`, `lem_AxM_works`, `lem_FMsnm_validates_AxM` |
| [`IncompletenessReduction.lean`](Papers/arxiv_2606_31863/IncompletenessReduction.lean) | Section 3 $\phi_0$, $L(t, k, l)$, Lemmas 3.9, 3.10, 3.11 (1)–(3), and Lemma 3.12 | `phi0`, `reductionAxiom`, `reductionLogic`, `primrec_reductionAxiom`, `lem_no_frame_for_phi0`, `lem_at0_validates_phi0`, `lem_tkl_notin_T_implies_FMsnm_validates_Ltkl_1`–`3`, `lem_reduction_K4t` |
| [`MainTheorems.lean`](Papers/arxiv_2606_31863/MainTheorems.lean) | Section 2.2 Proposition 2.2 and Theorem 2.4; Section 3 Theorem 3.5, Corollary 3.13 (1)–(9), and Remark on $\mathrm{NExt}(\mathbf{K}_t)$ | `prop_finite_extension`, `undecMachine`, `chagrovUndecFrame`, `KC`, `DEC`, `thm_reduction_K4t_P`, `not_isTabular_chagrovFrame`, `cor_undec_properties_1`–`9`, `cor_undec_properties_3_strong`, `remark_undec_nextKt_1`–`9`, `remark_undec_nextKt_3_strong` |
| [`../arxiv_2606_31863.lean`](Papers/arxiv_2606_31863/) | Top-level re-export umbrella | Re-exports all five modules |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2606_31863
```
