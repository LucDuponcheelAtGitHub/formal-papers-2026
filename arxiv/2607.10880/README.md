# First-Order Modal Logic in HOL: Deep and Shallow Embeddings with Automated Faithfulness (`arXiv:2607.10880v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the preprint:

- **Authors**: Christoph Benzmüller, Daniel Kirchner
- **Title**: *First-Order Modal Logic in HOL: Deep and Shallow Embeddings with Automated Faithfulness (Extended Preprint)*
- **Source**: [arXiv:2607.10880v2](https://arxiv.org/abs/2607.10880) (cs.AI, math.LO; companion Isabelle/HOL theories `MinFMLinHOL_*.thy` in `anc/`)
- **Verification scope**: Complete formalization of all definitions, intermediate lemmas, theorems, countermodel refutations, and frame correspondences in the paper and ancillary Isabelle/HOL theories, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorems.

## Overview & Module Map

The Lean 4 module tree lives under `Papers.arxiv_2607_10880` and uses canonical Mathlib carriers (`SetRel`, `Set`, `Finset ℕ`, `Function.update`, `Countable`, `Set.Countable`):

- [`Deep.lean`](Papers/arxiv_2607_10880/Deep.lean) (`§§3–4`, `MinFMLinHOL_deep.thy`):
  - `Formula R`: deep FML syntax over an abstract binary relation-symbol signature `R`, with negation, conjunction, existential quantification, possibility diamond, and derived `or`, `imp`, `all`, `box`, `size`, and `modalDepth`;
  - `RelativeTruthD`, `ValD`, `ValD'`, `valD_imp_valD'`, `valD_iff_nonemptyW`, `valD_iff_nonemptyD`, and `Formula.instCountable` (under `[Countable R]`);
  - `ImpBotFormula R` and pointwise interderivability (`relativeTruthD_toImpBot_iff`, `relativeTruthIB_ofImpBot_iff` under `[Nonempty R]`) between `{¬, ∧}` and `{⊃, ⊥}`.
- [`Shallow.lean`](Papers/arxiv_2607_10880/Shallow.lean) (`§§5–6`, `MinFMLinHOL_shallow.thy`, `MinFMLinHOL_shallow_minimal_locale.thy`, `MinFMLinHOL_shallow_minimal.thy`):
  - `MaxShallow`: maximal shallow embedding `atmS`, `negS`, `andS`, `exS`, `diaS`, derived `orS`, `impS`, `allS`, `boxS`, `relTruthS`, `valS` parameterized by signature `Sig`;
  - `MinS`: minimal shallow embedding parameterized by `(WW, RR, II, gg)` with `atmM`, `negM`, `andM`, `exM`, `diaM`, derived `orM`, `impM`, `allM` (plus duality `allM_eq_negM_exM`), `boxM`, `relTruthM`, and `valM`.
- [`Substitution.lean`](Papers/arxiv_2607_10880/Substitution.lean) (`§7`, `MinFMLinHOL_deep_subst_lemma.thy`):
  - `isFree`, `freeVars`, `isBound`, `notIn`, `fresh` with bounds `lt_fresh_of_isBound` (`L5`), `lt_fresh_of_isFree` (`L6`), `notIn_fresh` (`L7`), `not_isFree_max_fresh` (`L8`), `not_isBound_max_fresh` (`L9`);
  - coincidence `relativeTruthD_eq_of_eqOn_freeVars` (`L1`) and irrelevance `relativeTruthD_update_of_not_isFree` (`L12`);
  - variable substitution `subst`, size/freshness lemmas (`size_subst`, `subst_self`, `not_isFree_subst`, `isBound_subst`), strong induction principles `sInduct` and `qInduct`;
  - `isSubstFor`, `substitutionLemma`, alphabetic renaming `renForSubst` (`size_renForSubst`, `isSubstFor_of_notIn`, `isFree_subst_of_ne`, `isFree_renForSubst`, `relativeTruthD_renForSubst`, `isSubstFor_renForSubst`), and capture-avoiding safe substitution `renSubst` (`relativeTruthD_renSubst` [`L27`], `size_renSubst` [`L28`]).
- [`LowenheimSkolem.lean`](Papers/arxiv_2607_10880/LowenheimSkolem.lean) (`§8`, `MinFMLinHOL_ElementarySubstructure.thy`):
  - modal-depth locality (`relPow`, `accEquivN`, `accEquivNI`, `relativeTruthD_eq_of_accEquivN` [`L4`]);
  - countable partial assignments `restrictedAssigns`, `restrictAssign`, `unrestrict`, `countable_restrictedAssigns`;
  - Hilbert-choice witness selectors `witness`, `existentialWitness`, `modalWitness`, and countable witness collections `existentialWitnesses`, `modalWitnesses`;
  - simultaneous saturation stages `stagePair`/`nStage`/`wStage` and limits `nLimit`, `wLimit`;
  - `tarskiVaught`, `ElementarySubstructure`, `ex_witness_in_limit`, `modal_witness_in_limit`, `nLimit_valid`, `elementarySubstructure_wLimit_nLimit`, and `downwardLowenheimSkolem` (for `[Countable Sig]`).
- [`SubstructureTransfer.lean`](Papers/arxiv_2607_10880/SubstructureTransfer.lean) (`§8`, `MinFMLinHOL_ElementarySubstructure.thy` lines 269–335):
  - `MinS_ES`, `nValid_ES`, `MinS_ES_Univ`, `exists_surj_nLimit` (`gg_ex`), `relativeTruthD_restrict_R` (`restrict_R`);
  - the bounded finite-depth elementary substructure `specificSeed`, `specificRel`, `specificWorldSeed`, `specificWorlds`, `specificDomain`, `specificAssign`, `specific_es`, `specific_es'`, and `valid_specific`.
- [`Faithfulness.lean`](Papers/arxiv_2607_10880/Faithfulness.lean) (`§9`, `MinFMLinHOL_faithfulness_locale.thy`, `MinFMLinHOL_faithfulness.thy`):
  - translations `dpToShS` and `dpToShM`;
  - pointwise and global deep ↔ maximal-shallow (`faithfulSDlem`, `faithfulSD`) and deep ↔ minimal-shallow (`faithfulMDlem`, `faithfulMD`, `faithfulMSlem`, `faithfulMS`) correspondences;
  - elementary-substructure lifted faithfulness (`faithfulMDlem_ES`, `faithfulMD_ES`, `faithfulMSlem_ES`, `faithfulMS_ES`);
  - global faithfulness across all minimal-shallow interpretations (`faithfulMS_all`, `faithfulMS_all_ES`, `faithfulMS_all'`, under `[Countable Sig]`);
  - universal-domain fixed-parameter witness triple (`exists_univ_elementarySubstructure_surj`, nonempty countable seeds `dd0Witness`/`ww0Witness`, `ddWitness`/`wwWitness`/`ggWitness` with `ddWitness_nonempty`/`wwWitness_nonempty`) and constants-level faithfulness theorems (`faithfulMD_univ_witness`, `faithfulMSlem_univ_witness`, `faithfulMS_univ_witness`).
- [`Experiments.lean`](Papers/arxiv_2607_10880/Experiments.lean) (`§§1, 3, 10`, `MinFMLinHOL_experiments.thy`, `MinFMLinHOL_experiments_locale.thy`):
  - positive validities across `d`/`s`/`m` (`propId_*`, `dne_*`, `k_*`, `k_schema_d`, `nec_*`, `ex_of_all_*`, `bf_*`, `bf_schema_d`, `cbf_*`, `cbf_schema_d`, `barcanDia_*`, `barcanDiaConv_*`);
  - explicit finite-model countermodel refutations (`not_symm_atom_*`, `not_modalCollapse_*`, `not_axiomT_*`);
  - minimal-to-deep transfer (`minS_to_deep`, `dpToShM_or`, `dpToShM_imp`, `dpToShM_box`, `k_minS`, `k_deep_via_minS`);
  - modal frame correspondence equivalences for T (`isRefl_iff_axiomT`), 4 (`isTrans_iff_axiomFour`), and B (`isSymm_iff_axiomB`) over any nonempty signature `[Nonempty Sig]`.

## Source & Attribution

- **Title**: *First-Order Modal Logic in HOL: Deep and Shallow Embeddings with Automated Faithfulness (Extended Preprint)*
- **Author(s)**: Christoph Benzmüller, Daniel Kirchner
- **Copyright**: Copyright © 2026 by the authors (`\copyrightyear{2026}`)
- **Source**: https://arxiv.org/abs/2607.10880 (`arXiv:2607.10880v2`); arXiv cs.AI (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
