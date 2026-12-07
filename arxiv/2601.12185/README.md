# Rational-Valued Characters and Artin's Theorem (`arXiv:2601.12185v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mark L. Lewis, *"On a theorem of Artin and the dimension of the space spanned by the rational valued characters of a group"* (`arXiv:2601.12185v3`).

## Formalization Notes

All statements checked here come from `artinandncc_2026_Oct_2026.tex` (`arXiv:2601.12185v3`).

### Theorem 5 (`artinandncc_2026_Oct_2026.tex:129-131`, proof `168-170`)

- **Compiled statement** (`artinandncc_2026_Oct_2026.tex:129-131`):
  > Let $G$ be a (finite) group. Then every cyclic subgroup of $G$ is conjugate to one of $C_1, \dots, C_n$ if and only if every rational-valued character of $G$ is a $\mathbb{Q}$-linear combination of the induced characters from the principal characters of the $C_i$'s.
- **Implicit convention**:
  - **Cyclicity of the subgroups $C_i$**: Unlike Theorem 3 (`artinandncc_2026_Oct_2026.tex:113-119`), Theorem 5 (`artinandncc_2026_Oct_2026.tex:129-131`) omits an explicit binder stating that $C_1, \dots, C_n$ are cyclic subgroups of $G$, carrying this convention over implicitly from Theorem 3 and applying Theorem 3 in its proof (`artinandncc_2026_Oct_2026.tex:169`). Without cyclicity of the $C_i$, requiring every rational-valued character to lie in the $\mathbb{Q}$-span of $(1_{C_1})^G, \dots, (1_{C_n})^G$ does not force every cyclic subgroup of $G$ to be conjugate to one of the $C_i$.
- **Compiling Lean witness**:
  - `Papers.arxiv_2601_12185.restatement_noncyclic_counterexample` (`Papers/arxiv_2601_12185/DimensionAndBasis.lean`): takes $G = \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ (`Multiplicative (ZMod 2 × ZMod 2)`) with $C_1, C_2, C_3$ the three subgroups of order $2$ and $C_4 = G$ (not cyclic). Every rational-valued character of $G$ is a $\mathbb{Q}$-linear combination of $(1_{C_1})^G, \dots, (1_{C_4})^G$, yet the cyclic subgroup $\{1\} \le G$ is not conjugate to any $C_i$.
- **Formalized statement**:
  - `Papers.arxiv_2601_12185.isaacs_artin_restatement` (`Papers/arxiv_2601_12185/DimensionAndBasis.lean`): makes the cyclic-subgroup assumption explicit (`∀ i, IsCyclic (C i)`) and characterizes conjugacy coverage of all cyclic subgroups by every rational-valued character (`IsCharacter χ` and `IsRationalValued χ.1`) being a $\mathbb{Q}$-linear combination of $(1_{C_1})^G, \dots, (1_{C_n})^G$.
- **Illustrative mathematical remark**:
  - `Papers.arxiv_2601_12185.restatement_irreducible_counterexample` (`Papers/arxiv_2601_12185/DimensionAndBasis.lean`) records on $G = \mathbb{Z}/3\mathbb{Z}$ (`Multiplicative (ZMod 3)`) with $C_1 = G$ that quantifying over all rational-valued characters (as Theorem 5 does) rather than only rational-valued *irreducible* characters is essential.

## Source & Attribution

- **Title**: *On a theorem of Artin and the dimension of the space spanned by the rational valued characters of a group*
- **Author(s)**: Mark L. Lewis
- **Copyright**: Copyright © 2026 Mark L. Lewis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.12185 (`arXiv:2601.12185v3`); arXiv math.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source text**: `artinandncc_2026_Oct_2026.tex` (`arXiv:2601.12185v3`), compiled content up to `\end{document}`.
- **Implicit convention**: Theorem 5 is formalized with the implicit cyclic-subgroup hypothesis on $C_1, \dots, C_n$ made explicit (`isaacs_artin_restatement`), alongside the compiling witness `restatement_noncyclic_counterexample`; see `## Formalization Notes`.

## Section-to-Module Mapping

| Source location | Topic | Lean module | Main declarations |
|:--- |:--- |:--- |:--- |
| Sec. 1, Sec. 2 | Characters, rational-valued class functions, induced trivial characters, cyclic orbit types `C_o`, indicators `Φ_o` | `Papers/arxiv_2601_12185/Basic.lean` | `IsCharacter`, `isCharacter_iff_exists_fdRep`, `IsRationalValued`, `rationalCharacterSpan`, `indTrivial`, `indTrivial_eq_iff_isConjugate_of_isCyclic`, `CyclicOrbitType`, `conjZPowersClass`, `conjZPowersIndicator`, `card_conjZPowersClass_eq`, `exists_int_comb_conjZPowersIndicator` |
| Sec. 1 Thm. 1, Thm. 4, Sec. 2 | Isaacs' version of Artin's theorem via Möbius inversion; Serre's version of Artin's theorem | `Papers/arxiv_2601_12185/ArtinTheorem.lean` | `normalizer_le_normalizer_of_le_of_isCyclic`, `natCard_normalizer_nsmul_conjZPowersIndicator`, `conjZPowersIndicator_mem_rationalCharacterSpan`, `isaacs_artin_theorem_virtual`, `isaacs_artin_theorem`, `serre_artin_theorem` |
| Sec. 1 Thm. 2, Thm. 3, Thm. 5, Sec. 2 | Dimension and basis of the rational-character span; restatement, witnesses, and `D_3` example | `Papers/arxiv_2601_12185/DimensionAndBasis.lean` | `linearIndependent_conjZPowersIndicator`, `basisConjZPowersIndicator`, `finrank_rationalCharacterSpan`, `indTrivial_span_eq_iff`, `indTrivial_isBasis_iff`, `isaacs_artin_restatement`, `restatement_noncyclic_counterexample`, `restatement_irreducible_counterexample`, `dihedral3_rationalCharacterSpan_witness` |
| Sec. 3, Prop. 3.1 | Splitting field `ℚ(e^{2πi/exp(G)})`, Brauer's theorem, Galois action on `Irr(G)` and conjugacy classes, Isaacs Lemma 9.17, rationalizations, orbit count | `Papers/arxiv_2601_12185/GaloisViewpoint.lean` | `splittingField`, `exists_simple_fdRep_splittingField_iso_baseChange`, `galIrrAction`, `characterValuesField`, `galOrbit_eq_galFieldOfValues_orbit`, `rationalization`, `rationalCharacter_eq_sum_rationalization`, `basisRationalization`, `card_cyclicOrbitType_eq_card_galOrbits_irreducibleCharacters`, `galConjAction`, `union_galConjAction_orbit_eq`, `galOrbitConjClassesEquivCyclicOrbitType` |
