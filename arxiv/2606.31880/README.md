# On Modal Logics of Connectedness in Metric Spaces (`arXiv:2606.31880`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of John Harding and Ilya Shapirovsky, *On Modal Logics of Connectedness in
Metric Spaces*, proved completely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) and zero `sorry`s.

## Source & Attribution

- **Title**: On Modal Logics of Connectedness in Metric Spaces
- **Authors**: John Harding, Ilya Shapirovsky
- **Copyright**: Copyright © 2026 John Harding and Ilya Shapirovsky (retained under the Creative
  Commons license below)
- **Source**: [https://arxiv.org/abs/2606.31880](https://arxiv.org/abs/2606.31880)
  (`arXiv:2606.31880v1`; published in *Advances in Modal Logic 2026 (AiML 2026)*, EPTCS 447, 2026,
  pp. 484–499, DOI: [10.4204/EPTCS.447.27](https://doi.org/10.4204/EPTCS.447.27))
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is provided under CC BY 4.0 without warranties or
  conditions of any kind (see Section 5 of the
  [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2606_31880/` and
  `Papers/arxiv_2606_31880.lean`, together with this `README.md`, are an
  AI-generated formalization adapted from the source paper by translating its definitions,
  statements, and proofs into Lean 4. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Scope

All compiled definitions, propositions, lemmas, corollaries, and main theorems of
`arXiv:2606.31880` (Sections 1–5 and the Appendix, including the cited external results from
Segerberg 1968, Shehtman 1999 Lemmas 13 and 16, and Kutz et al. 2003/2007) are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without
`sorry` or additional axioms.

## Section-to-Module Map

All declarations live in `namespace MetricModalLogic` and are re-exported by
`Papers.arxiv_2606_31880`.

| Paper section | Source labels / results | Lean module(s) |
|:--- |:--- |:--- |
| Section 1–2 (Language, axioms, semantics, connectedness) | `eq:intro-conn`, `sec:syn-mod-conn`, `def:metr-axioms`, `def:MetricFrame`, `eq:conn-general`, `eq:conn-top` | `Syntax.lean`, `MetricLogics.lean` |
| Section 3 (Filtrations, metric closures, FMP) | `def:epi`, `defn: filtration`, `Lemma:Filtration`, `lemma:poly:transFiltr`, `lem:poly:bcclosure`, `defn: A-closure`, `lem:poly:Pclosure`, `lem:poly-twoclosures`, `lemma:poly:connFiltr`, `thm:poly:fmp-top-manyD` | `CanonicalModel.lean`, `FMP.lean` |
| Section 4 & Appendix ($a$-connected metric completeness) | `lem:space-from-frame`, `thm:r-conn-compl` | `MetricRealization.lean`, `Completeness.lean` |
| Section 5.1–5.2 (Quasiparks & suitable frames) | `prop:prop-of-suit`, `prop:quasipark-basic`, `cor:suitable`, Shehtman (1999) Lemma 13 | `Quasiparks.lean`, `Completeness.lean` |
| Section 5.3 ($cp$-morphisms onto finite quasitrees) | `lem:ShehtmanLem16` (Shehtman 1999 Lemma 16) | `CpMorphism.lean` |
| Section 5.4 (Jumps and topological invariance) | `def:jumps`, `lem:JumpsTop` | `MetricRealization.lean` |
| Section 5.5–5.6 (Disk-and-handle space in $\mathbb{R}^3$, jump metric, main completeness theorem) | `prop:cpmorphBasic`, `prop:neighbours`, `prop:jump-p-morph`, completeness of $\mathrm{S4UC}_{<1}$ for connected and connected compact metric spaces | `TopConnectedSpace.lean`, `Completeness.lean` |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2606_31880'
```
