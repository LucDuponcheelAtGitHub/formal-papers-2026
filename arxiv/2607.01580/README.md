# Fully Persistent Dynamic LCE via AVL Trees and AVL Grammars (`arXiv:2607.01580`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of all definitions, lemmas, propositions, theorems, and
corollaries in Taiki Kaneda, Hiroki Arimura, and Shunsuke Inenaga, *"Fully Persistent Dynamic LCE
via AVL Trees and AVL Grammars"* (`arXiv:2607.01580`), under `namespace Papers.arxiv_2607_01580`.

## Source & Attribution

- **Title**: *Fully Persistent Dynamic LCE via AVL Trees and AVL Grammars*
- **Author(s)**: Taiki Kaneda, Hiroki Arimura, Shunsuke Inenaga
- **Copyright**: Copyright © 2026 Taiki Kaneda, Hiroki Arimura, Shunsuke Inenaga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.01580 (`arXiv:2607.01580v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2607_01580` | Umbrella re-export module |
| `Papers.arxiv_2607_01580.Preliminaries` | Substrings, LCE, Karp–Rabin fingerprints & collision bounds, Definition 1 (`def:logpath`) |
| `Papers.arxiv_2607_01580.LCE` | Shared `FPSeqFamily` interface, range fingerprints, equality, and `O(log n + log² ℓ)` LCE w.h.p. |
| `Papers.arxiv_2607_01580.FeAVLTree` | Ephemeral enhanced AVL trees (`lem:splitconcat`, `lem:rangefp`, `cor:equal`, `lem:lce`, `thm:dynamic`) |
| `Papers.arxiv_2607_01580.PersistentFeAVL.Pool` | Append-only immutable node pool and path-copied AVL primitives |
| `Papers.arxiv_2607_01580.PersistentFeAVL` | Persistent updates, version DAG, `O(n_0 + I + U log n_max)` space accounting (`lem:pathcopy`, `thm:persistent`) |
| `Papers.arxiv_2607_01580.SplayBad` | `Ω(n)` single-access and `Ω(qn)` persistent lower bound for path-copied splay trees (`prop:splaybad`) |
| `Papers.arxiv_2607_01580.AVLGrammar.Core` | Definition 2 AVL grammar pool, Fibonacci height bound, balanced build (`lem:grammarconcat`, `lem:grammarsplit`) |
| `Papers.arxiv_2607_01580.AVLGrammar.Rytter` | Unconditional proof of Rytter's `O(z log n)` LZ77-to-AVL-grammar construction (`thm:rytter`) |
| `Papers.arxiv_2607_01580.AVLGrammar` | Persistent grammar updates, non-destructive LCE, space bounds (`thm:grammarpersistent`, `cor:mininitial`) |
| `Papers.arxiv_2607_01580.Witnesses` | Unconditional non-degenerate joint-hypothesis witnesses for all headline theorems |

## Statement Correspondence

All 15 compiled definitions and claims in `main.tex` (plus the
Section 4.2 space-accounting bound) are formalized 1:1:

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2607_01580.*`) |
| :--- | :--- |
| Definition 1 (`def:logpath`, L210–212) | `SequenceTreeFamily`, `HasLogUpdatePath`, `feAVL_hasLogUpdatePath` |
| Definition 2 (AVL grammar, L223–225) | `GrammarRule`, `GrammarEntry`, `GrammarPool`, `GrammarPool.WellFormed` |
| Theorem 1 (`thm:rytter`, L231–233) | `theorem_rytter`, `theorem_rytter_parse` |
| Lemma 1 (`lem:splitconcat`, L303–305) | `lemma_splitconcat` |
| Lemma 2 (`lem:rangefp`, L320–322) | `lemma_rangefp` |
| Corollary 1 (`cor:equal`, L330–332) | `corollary_equal` |
| Lemma 3 (`lem:lce`, L355–358) | `lemma_lce` |
| Theorem 2 (`thm:dynamic`, L368–370) | `theorem_dynamic` |
| Lemma 4 (`lem:pathcopy`, L381–383) | `lemma_pathcopy` |
| Theorem 3 (`thm:persistent`, L396–400) | `theorem_persistent` |
| Space accounting (Sec. 4.2, L408–416) | `persistent_space_accounting` |
| Proposition 1 (`prop:splaybad`, L422–425) | `proposition_splaybad` |
| Lemma 5 (`lem:grammarconcat`, L486–490) | `lemma_grammarconcat` |
| Lemma 6 (`lem:grammarsplit`, L508–512) | `lemma_grammarsplit` |
| Theorem 4 (`thm:grammarpersistent`, L543–547) | `theorem_grammarpersistent` |
| Corollary 2 (`cor:mininitial`, L558–561) | `corollary_mininitial`, `corollary_mininitial_parse` |

## Upstream Carrier Reuse

The formalization builds directly on canonical `Mathlib`, `Cslib`, and `CslibFrontier` carriers:

- `List.lcpLen` (`CslibFrontier.Foundations.Data.List.CommonPrefix`) for longest common prefix / LCE.
- `Cslib.Probability.coeffPolyHash`, `Cslib.Probability.isUniversalHash_coeffPolyHash_of_embedding`,
  and `Cslib.Probability.PMF.uniformOfFintype` (`CslibFrontier.Probability.HashFamily.Polynomial`,
  `Cslib.Probability.PMF`) for Karp–Rabin collision probabilities.
- `Cslib.DataStructure.AVLTree`, `HeightConsistent`, `Balanced`, and
  `fib_height_le_numNodes_add_one` (`CslibFrontier.DataStructure.AVLTree.Basic`) for AVL tree
  logarithmic height bounds.
- `Cslib.DataStructure.SplayTree` (`splay`, `splayUp`, `focusSearch`,
  `rotations_splay_add_one_eq_searchVisits`, `ordered_splay`, `elements_splay`) and
  `Cslib.DataStructure.SearchTree` (`Ordered`, `elements`, `searchVisits`) for the splay-tree
  path-copying lower bound.
- `Cslib.Algorithms.Lean.LempelZiv.LZ77` (`IsHistory`, `parse`, `complexity`, `encodeAux`,
  `decode`, `decodeStep`, `copyStep`, `decode_encodeAux`, `flatten_parse`, `isHistory_parse`) for
  Rytter's `O(z log n)` AVL-grammar construction and Corollary 2.
