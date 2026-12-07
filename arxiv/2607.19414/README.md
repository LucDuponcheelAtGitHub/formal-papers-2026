# Two questions of Kowalski–Słomczyńska (`arXiv:2607.19414v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Zalán Gyenis, *"Two questions of Kowalski–Słomczyńska"* (`arXiv:2607.19414v1`, `to-share.tex`), answering both open questions posed by Kowalski and Słomczyńska (*Studia Logica*, 2025) on quasivarieties of distributive $p$-algebras.

## Source & Attribution

- **Title**: *Two questions of Kowalski–Słomczyńska*
- **Author(s)**: Zalán Gyenis
- **Copyright**: Copyright © 2026 Zalán Gyenis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.19414 (`arXiv:2607.19414v1`); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, and theorem in `to-share.tex` (the eight-element poset $P$, its dual algebra $\mathbf{A} = \varepsilon(P)$, Lemmas 1–3, and the Main Theorem) together with the underlying Priestley duality, Lee subvariety classification, finite-generator free-algebra representation, and quasivariety closure machinery is formalized and verified with no `sorry`s.

## Module Map

| Module | Mathematical Content | Source Item |
| :--- | :--- | :--- |
| `Papers.arxiv_2607_19414.CounterexamplePoset` | Height-`2` eight-element poset `GyenisPoset`, maximal majorants, and dual $p$-algebra `GyenisAlgebra` | Section 1 (poset $P$ and algebra $\mathbf{A} = \varepsilon(P)$) |
| `Papers.arxiv_2607_19414.VarietyMembership` | Explicit surjective $\mathrm{pp}$-morphism from four copies of $\mathbf{L}_3$ onto $P$ and embedding $\mathbf{A} \hookrightarrow \overline{\mathbf{B}}_3^4$ | Lemma 1 ($\mathbf{A} \in \mathsf{Pa}_3$) |
| `Papers.arxiv_2607_19414.FreeExclusion` | Exclusion of $\mathbf{A}$ from $Q(\mathcal{F})$, $Q(\mathbf{F}_3(X))$, and $Q(\mathbf{F}(X))$ via $\mathbf{ISP}_{\mathrm{fin}}$, duality, and $\mathbf{P}_{m,k}$ bounds | Lemma 2 ($\mathbf{A} \notin Q(\mathcal{F})$, $\mathbf{A} \notin Q(\mathbf{F}_3(X))$) |
| `Papers.arxiv_2607_19414.SplittingModel` | Nonexistence of surjective $\mathrm{pp}$-morphism $P \twoheadrightarrow_{\mathrm{pp}} \mathbf{L}_3$, giving $\mathbf{A} \models \mathbf{qb}_3$ and $\mathbf{A} \in \mathsf{Pa}_3^-$ | Lemma 3 ($\mathbf{A} \in \mathrm{Mod}(\mathbf{qb}_3)$) and $\mathbf{A} \in \mathsf{Pa}_3^-$ |
| `Papers.arxiv_2607_19414.MainTheorem` | Properness of $Q(\mathbf{F}_3(X)) \subsetneq \mathsf{Pa}_3^-$ and non-generation of $\mathrm{Mod}(\mathbf{qb}_3)$ by free $p$-algebras | Main Theorem |

All definitions and theorems are exported from [`Papers/arxiv-2607.19414.lean`](Papers/arxiv_2607_19414/) inside `namespace Papers.arxiv_2607_19414`, built over canonical `Mathlib` and `PaperLib` carriers (`FirstOrder.Language`, `ComplPseudocomplementedLattice`, `UpperSet`, `ComplPseudocomplementedLattice.PPMorphism`, `ComplPseudocomplementedLattice.LeeAlgebra`, `ComplPseudocomplementedLattice.LeePoset`, `ComplPseudocomplementedLattice.FreePAlgebraPoset`, `FirstOrder.Language.quasivarietyOf`, `FirstOrder.Language.leeVariety`, `FirstOrder.Language.qbQuasivariety`, `FirstOrder.Language.paMinus`, and `FirstOrder.Language.relFreePAlgebraClass`).

## Formalization Notes

None.
