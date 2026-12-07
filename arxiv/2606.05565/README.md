# On the Revolving Structure of the Lévy Dragon and Its Linear Transforms (`arXiv:2606.05565`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Miguel Gonzalez-Carriedo, Kiko Kawamura, Jonathan Leung, and R. Dániel Prokaj,
*On the revolving structure of the Lévy dragon and its linear transforms*, `arXiv:2606.05565v1`
(submitted `2026-06-04`, updated `2026-06-05`; source `LevyDragonTransforms.tex`).

## Formalization Notes

The notes below record mathematical statement discrepancies observed during formalization of
`LevyDragonTransforms.tex` (`arXiv:2606.05565v1`, submitted `2026-06-04`).

### 1. Converse of the $d = 4$ Characterization in Theorem 3.4(a) (and Case (c))

- **Source location**: `LevyDragonTransforms.tex`, Theorem 3.4
  (lines 471–479) and proof (lines 519–525).
- **Note**: Part (a) of Theorem 3.4 states:
  > "$d = 4$ if and only if the axis of symmetry of $S(\Lambda)$ crosses the origin;"

  and part (c) defines $d = 8$ as "otherwise." In the proof (lines 519–520), only the forward
  implication is established: by Remark 3.3, $d = 4$ gives
  $i^k(\lambda + \tau) = \tau$ for some $k \in \{1, 2, 3\}$, so $|\lambda + \tau| = |\tau|$, placing
  $\tau$ and $\lambda + \tau$ on a circle centered at $0$ and forcing their perpendicular bisector
  (the unique reflection symmetry axis of $S(\Lambda)$) to pass through $0$.

  The converse fails in general under all standing assumptions ($\lambda \neq 0$, non-singular
  $S(z) = \lambda z + \tau$). The reflection symmetry axis of $S(\Lambda)$ passes through $0$ if and
  only if $\|\tau\| = \|\lambda + \tau\|$, which only constrains the fixed points $\tau$ and
  $\lambda + \tau$ to lie on a common circle around $0$; it does not restrict the angle between
  them to $\pm \pi / 2$ or $\pi$ (i.e., $\tau = i^k(\lambda + \tau)$ for $k \in \{1, 2, 3\}$). For
  arbitrary angles with $|\tau| = |\lambda + \tau|$ (in particular, $\tau \neq 0, -\lambda$ and
  $\tau / (\lambda + \tau) \notin \{i, -1, -i\}$), the symmetry axis crosses $0$ while $d = 8$.
- **Compiling Lean counterexamples** (in `Papers/arxiv_2606_05565/GeometricCharacterization.lean`,
  namespace `Papers.arxiv_2606_05565`):
  - Take the pure translation $S(z) = z - \frac{1}{2} + i$ ($\lambda = 1 \neq 0$,
    $\tau = -\frac{1}{2} + i$). Then the fixed points of $\widehat{f}_0$ and $\widehat{f}_1$ are
    $\tau = -\frac{1}{2} + i$ and $\lambda + \tau = \frac{1}{2} + i$, whose perpendicular bisector is
    the imaginary axis $\{z \in \mathbb{C} \mid \mathrm{Re}(z) = 0\}$, which passes through $0$. Yet
    $\tau \notin \{i(\lambda + \tau), -(\lambda + \tau), -i(\lambda + \tau)\}$ and
    $\tau \notin \{0, -\lambda\}$, so $d = 8 \neq 4$:
    - `transformedSymmetryAxis_translation_counterexample_eq`
    - `not_digitCount_eq_four_translation_counterexample`
    - `not_forall_digitCount_eq_four_of_zero_mem_axis`
    - `not_forall_digitCount_eq_four_of_exists_axis`
- **Sharp repaired formalization**:
  - The forward direction of Theorem 3.4(a) holds unconditionally and is formalized as
    `zero_mem_transformedSymmetryAxis_of_digitCount_eq_four`,
    `zero_mem_of_isReflectionAxis_of_digitCount_eq_four`, and
    `exists_isReflectionAxis_zero_mem_of_digitCount_eq_four`.
  - Adding the angular alignment condition $\tau + (\lambda + \tau) = 0 \lor
    \mathrm{Re}(\overline{\tau}(\lambda + \tau)) = 0$ (equivalently `IsQuarterTurnPair tau (lam + tau)`,
    meaning $\tau$ and $\lambda + \tau$ are distinct, equidistant from $0$, and separated by an angle
    of $\pm \pi / 2$ or $\pi$) makes part (a) an exact biconditional, which in turn makes part (c) an
    exact biconditional for $d = 8$:
    - `digitCount_eq_four_iff_isQuarterTurnPair`
    - `digitCount_eq_four_iff_geometric`
    - `digitCount_eq_four_iff_quarterTurn`
    - `digitCount_eq_eight_iff_geometric`
    - `revolving_geometric_classification`
  - Part (b) of Theorem 3.4 ($d = 5 \iff \widehat{f}_0(0) = 0 \lor \widehat{f}_1(0) = 0$)
    holds as stated without modification (`digitCount_eq_five_iff_zero_fixedPt`).

## Source & Attribution

- **Title**: *On the revolving structure of the Lévy dragon and its linear transforms*
- **Author(s)**: Miguel Gonzalez-Carriedo, Kiko Kawamura, Jonathan Leung, R. Dániel Prokaj
- **Copyright**: Copyright © 2026 Miguel Gonzalez-Carriedo, Kiko Kawamura, Jonathan Leung, R. Dániel Prokaj (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.05565 (`arXiv:2606.05565v1`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`; see `LICENSE`).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, iterated function system constructions, examples, lemmas, and theorems from
Sections 1–3 of `LevyDragonTransforms.tex` are formalized under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2606_05565`, using the Hutchinson attractor and symbolic coding framework of
`PaperLib.Dynamics.IteratedFunctionSystem`:

- **Section 1 & Section 2** (`RevolvingDefs`): `LabeledDigraph`, `IsRevolvingNumberWith`,
  `IsRevolvingNumber`, `HasUniformRevolvingStructure`, `HasRevolvingStructure`,
  `SameRevolvingPattern`, the Lévy dragon IFS `levyIFS`, its attractor `levyDragon` ($\Lambda$), the
  symbolic projection `levyProj` ($\Pi$) with its functional equation (2.1), one-line
  form (2.2), $k$-step iteration (2.3), power series expansion (2.4), the
  $8$-node labeled digraph $\mathcal{G}_{\mathrm{L}}$ (`levyDigraph`, `levyLabel`), and the
  $10$-digit walk example (`levyLabel_walk_example`).
- **Section 3 (Symmetry Axis)** (`SymmetryAxis`): planar perpendicular bisectors `bisectorLine`,
  anti-conformal reflections `IsLineReflection`, symmetry axes `IsReflectionAxis`, the bounding
  octagon `levyOctagon` containing `levyDragon`, explicit extreme points of $\Lambda$, and proof
  that `bisectorLine 0 1` (and hence `bisectorLine tau (lam + tau)` for $S(\Lambda) = \lambda \Lambda + \tau$,
  $\lambda \neq 0$) is the unique reflection symmetry axis.
- **Section 3 (Linear Transforms & Digit Count)** (`LinearTransforms`): non-singular affine maps
  `affineMap` and homeomorphisms `affineMapHomeomorph`, conjugated IFS `transformedIFS`
  ($\widehat{\mathcal{F}} = \{\widehat{f}_0, \widehat{f}_1\}$), coding map `transformedProj` and its
  series expansion, Main Theorem 1.3 (`hasUniformRevolvingStructure_transformed`,
  `hasRevolvingStructure_transformed`, `sameRevolvingPattern_levyDragon_transformed`), the
  translated IFS Example 3.1 (`translatedS`, `translatedF0`, `translatedF1`,
  `hasSum_translatedProj`, `sameRevolvingPattern_levyDragon_translated`), Lemma 3.2
  (`digitCount_cases`, `digitCount_eq_four_iff`, `digitCount_eq_five_iff`,
  `digitCount_eq_eight_iff`), and Remark 3.3
  (`exists_k_mem_one_two_three_of_digitCount_eq_four`,
  `norm_lam_add_tau_eq_norm_tau_of_digitCount_eq_four`).
- **Section 3 (Geometric Characterization & Counterexamples)** (`GeometricCharacterization`):
  forward direction of Theorem 3.4(a)
  (`zero_mem_transformedSymmetryAxis_of_digitCount_eq_four`,
  `zero_mem_of_isReflectionAxis_of_digitCount_eq_four`,
  `exists_isReflectionAxis_zero_mem_of_digitCount_eq_four`), exact equivalence for part (b)
  (`digitCount_eq_five_iff_zero_fixedPt`), explicit pure-translation counterexample and disproof of
  the unguarded converse of part (a) (`not_digitCount_eq_four_translation_counterexample`,
  `not_forall_digitCount_eq_four_of_zero_mem_axis`, `not_forall_digitCount_eq_four_of_exists_axis`),
  repaired sharp equivalences for parts (a) and (c) (`IsQuarterTurnPair`,
  `digitCount_eq_four_iff_geometric`, `digitCount_eq_eight_iff_geometric`,
  `revolving_geometric_classification`), and non-degenerate witnesses across all three regimes
  (`witness_four_digits`, `witness_four_digits_translated`, `witness_five_digits`,
  `witness_eight_digits_axis_zero`, `witness_eight_digits_general`).

Note on asset availability and prose sections:
- The external image/PDF figure assets referenced by `\includegraphics` (`LevyDragon_base.png`,
  `HeighwayDragon.png`, `fig_emptyGraph.pdf`, `fig_translatedGraph.pdf`, `fig_generalGraph.pdf`,
  `LevyDragon_4digits.png`, `LevyDragon_5digits.png`, `LevyDragon_8digits.png`) are not present
  in the source archive. The $8$-node graph topology and labelings are uniquely
  determined by equation (2.4), Example 3.1, Theorem 1.3, and the surrounding text,
  and are formalized explicitly on `ZMod 4 × Fin 2`.
- Section 4 (*Future directions*) consists entirely of prose discussion and is not formalized.
- One statement discrepancy in Theorem 3.4(a) (and consequently Theorem 3.4(c)) is
  documented with a compiling Lean counterexample and adjusted formulation in `## Formalization Notes`.

## Module Architecture

| Module | Source correspondence | Key declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2606_05565.lean` | Umbrella re-export | Imports all 4 paper modules |
| `Papers/arxiv_2606_05565/RevolvingDefs.lean` | Sections 1–2, equations (1.1)–(2.4) | `LabeledDigraph`, `IsRevolvingNumber`, `HasRevolvingStructure`, `SameRevolvingPattern`, `levyDragon`, `levyProj`, `levyDigraph`, `levyLabeledDigraph`, `hasUniformRevolvingStructure_levyDragon`, `levyLabel_walk_example` |
| `Papers/arxiv_2606_05565/SymmetryAxis.lean` | Section 3 (symmetry axis uniqueness) | `bisectorLine`, `IsLineReflection`, `IsReflectionAxis`, `levyRefl`, `levyOctagon`, `eq_levyRefl_of_isLineReflection_levyDragon`, `isReflectionAxis_levyDragon_iff`, `isReflectionAxis_image_mul_add_levyDragon_iff` |
| `Papers/arxiv_2606_05565/LinearTransforms.lean` | Section 3 (Theorem 1.3, Example 3.1, Lemma 3.2, Remark 3.3) | `affineMap`, `transformedIFS`, `transformedProj`, `hasSum_transformedProj`, `transformedLabeledDigraph`, `sameRevolvingPattern_levyDragon_transformed`, `translatedS`, `sameRevolvingPattern_levyDragon_translated`, `digitCount`, `digitCount_cases`, `digitCount_eq_four_iff`, `digitCount_eq_five_iff`, `digitCount_eq_eight_iff` |
| `Papers/arxiv_2606_05565/GeometricCharacterization.lean` | Section 3 (Theorem 3.4, formalization note counterexample & repair, witnesses) | `transformedSymmetryAxis`, `IsQuarterTurnPair`, `digitCount_eq_four_iff_geometric`, `not_digitCount_eq_four_translation_counterexample`, `digitCount_eq_five_iff_zero_fixedPt`, `digitCount_eq_eight_iff_geometric`, `revolving_geometric_classification` |
