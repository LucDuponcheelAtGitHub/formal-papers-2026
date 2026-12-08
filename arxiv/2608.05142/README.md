# A Bijective Proof of a Partition Theorem of Berkovich and Uncu (`arXiv:2608.05142`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A bijective proof of a partition theorem of Berkovich and Uncu*
- **Author(s)**: Michal Mogielnicki, Ken Ono, Niels Voss, Jujian Zhang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2608.05142 (`arXiv:2608.05142v1`); arXiv math.CO (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This formalization covers all definitions, lemmas, theorems, remarks, worked examples, and the
exhaustive 15-row verification table in `main-5.tex`
(`arXiv:2608.05142`), verified in Lean 4 under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

All four factor maps in the composition $F = G \circ \psi^{-1} \circ \Phi \circ \varphi$:

1. $\varphi : \mathcal{D}(n) \simeq \mathcal{A}_1(n)$ (`phiEquiv`, 2-modular conjugation),
2. $\Phi : \mathcal{A}_1(n) \simeq \mathcal{A}_2(n)$ (`PhiEquiv`, $N = 2$ Chen–Gao–Ji–Li insertion
   and its explicit inverse),
3. $\psi^{-1} : \mathcal{A}_2(n) \simeq \mathcal{O}(n)$ (`psiInvEquiv`, odd-part dissolution),
4. $G : \mathcal{O}(n) \simeq \mathcal{D}(n)$ (`glaisherMapEquiv`, Glaisher's bijection from
   `PaperLib.Combinatorics.Enumerative.GlaisherBijection`)

are constructed and proved bijective directly on `Nat.Partition` (`Mathlib` / `TauCeti` /
`PaperLib`), rather than assuming external bijectivity results.

## Module Inventory

| Module | Contents | Source labels |
|:--- |:--- |:--- |
| `Papers/arxiv_2608_05142.lean` | Package root re-exporting all leaf modules | — |
| `Papers/arxiv_2608_05142/Defs.lean` | Statistics `e1`, `e3`, `r1`, `r3`; classes `A1`, `A2`; fibers `strictFiberE`, `strictFiberR`; `classes_examples` | `sec:intro`, `sec:classes`, `ex:classes`, `sec:proof` |
| `Papers/arxiv_2608_05142/TwoModular.lean` | 2-modular rows/diagrams/transpose, `phiEquiv`, `r1_phi`, `r3_phi`, `phi_example` | `sec:map1`, `def:phi`, `ex:phi`, `lem:phi` |
| `Papers/arxiv_2608_05142/InsertionPreExtract.lean` | Pre-extraction phase (i), `IsA1List` gap lemmas, `preExtract_spec`, `noRemovable_spec` | `def:Phi`, `rem:wd`(a)–(b) |
| `Papers/arxiv_2608_05142/InsertionExtract.lean` | Iterative extraction phase (ii), `extractPhi`, `iterExtract_spec`, `extractPhi_spec` | `def:Phi`, `rem:wd`(b)–(c) |
| `Papers/arxiv_2608_05142/InsertionCGJL.lean` | Insertion stage, `PhiFun`, `r1_PhiFun`, `r3_PhiFun`, `phiCGJL_example_1`, `phiCGJL_example_2`, `phases_essential_remarks` | `def:Phi`, `rem:wd`(c), `ex:Phi1`, `ex:Phi2`, `lem:Phi`, `rem:phases` |
| `Papers/arxiv_2608_05142/InsertionUninsert.lean` | Un-insertion (`uninsert`) and delta splitting (`splitExtractDelta`) | `def:Phi` (inverse) |
| `Papers/arxiv_2608_05142/InsertionRevExtract.lean` | Reverse iterative extraction and reverse pre-extraction | `def:Phi` (inverse) |
| `Papers/arxiv_2608_05142/InsertionInverse.lean` | `PhiInvFun`, `PhiEquiv`, `card_A1_eq_card_A2`, `PhiEquiv_fiber`, `phiCGJL_inv_examples` | `def:Phi`, `rem:wd`, `lem:Phi`, `ex:Phi1`, `ex:Phi2` |
| `Papers/arxiv_2608_05142/OddDissolution.lean` | `psiInvEquiv`, `psiEquiv`, `odd_count_psiInv_iff`, `r1_eq_card_odd_count_psiInv`, `r3_eq_card_odd_count_psiInv`, `psiInv_example` | `sec:map3`, `def:psiinv`, `ex:psiinv`, `lem:psiinv` |
| `Papers/arxiv_2608_05142/GlaisherMap.lean` | `glaisherMapEquiv`, binary multiplicity formulas, `r1_glaisherMap`, `r3_glaisherMap`, `glaisherMap_example` | `sec:map4`, `def:G`, `ex:G`, `lem:G` |
| `Papers/arxiv_2608_05142/Main.lean` | `F_equiv`, `F`, `F_equiv_symm_apply`, `F_fiber_equiv`, `berkovich_uncu_bijection`, `berkovich_uncu`, `euler_classes_equinumerous`, `worked_example_7_6_2_1`, `verification_table_16`, `card_strictFiberE_16_1_1` | `thm:BU`, `rem:euler`, `sec:proof`, `thm:main`, `sec:example`, `sec:table` |

## Key Theorems

- `Papers.arxiv_2608_05142.berkovich_uncu_bijection` (`thm:main`): for all $n, i, j : \mathbb{N}$,
  `F` restricts to a bijection (`Set.BijOn`, alongside bundled `F_fiber_equiv`) from
  `strictFiberE n i j` ($\mathcal{D}_{i,j}(n)$) to `strictFiberR n i j` ($\mathcal{D}'_{i,j}(n)$).
- `Papers.arxiv_2608_05142.berkovich_uncu_card` & `Papers.arxiv_2608_05142.berkovich_uncu`
  (`thm:BU`): $\#\{\lambda \in \mathcal{D}(n) : e_1(\lambda) = i \land e_3(\lambda) = j\} = \#\{\sigma \in \mathcal{D}(n) : r_1(\sigma) = i \land r_3(\sigma) = j\}$.
- `Papers.arxiv_2608_05142.euler_classes_equinumerous` (`rem:euler`): equinumerosity of
  `Nat.Partition.distincts n`, `A1 n`, `A2 n`, and `Nat.Partition.odds n`.
- `Papers.arxiv_2608_05142.worked_example_7_6_2_1` (`sec:example`): end-to-end trace of
  $(7, 6, 2, 1)$ through its 2-modular diagram and all four maps.
- `Papers.arxiv_2608_05142.verification_table_16` &
  `Papers.arxiv_2608_05142.card_strictFiberE_16_1_1` (`sec:table`): verification of all 15 rows
  and exhaustiveness of $\mathcal{D}_{1,1}(16)$.

## Related formalizations

- **AxiomMath/BerkovichUncu (Lean 4 formalization by Michal Mogielnicki, Ken Ono, Niels Voss, and Jujian Zhang)** ([https://github.com/AxiomMath/BerkovichUncu](https://github.com/AxiomMath/BerkovichUncu)) — Authors' original Lean 4/Mathlib formalization (produced with AxiomProver) accompanying arXiv:2608.05142 (2026); this Lean 4 package is an independent AI-generated formalization from the paper.
