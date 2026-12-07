# Generic Real Jordan Canonical Forms (`arXiv:2601.15033v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, and main theorem of:

> Fernando De Terán and Froilán M. Dopico,
> *Generic real Jordan canonical forms*,
> `arXiv:2601.15033v1` (2026-01-21).

## Source & Attribution

- **Title**: *Generic real Jordan canonical forms*
- **Author(s)**: Fernando De Terán, Froilán M. Dopico
- **Copyright**: Copyright © 2026 Fernando De Terán, Froilán M. Dopico (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.15033 (`arXiv:2601.15033v1`); arXiv math.SP (2026-01-21)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, lemma, definition, and codimension/topological property in Sections 2 and 3 of `generic-real-JCF.tex` is formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external `megatheorem` axioms.

- **Section 2**: Real Jordan blocks `C_k(a, b)` and `J_k(\mu)` (`\eqref{jordanblocks}`), real similarity orbits `\eqref{orbit}`, orbit tangent spaces and centralizer codimension `\eqref{eq.codimorb}`, grouped real Jordan canonical forms `\eqref{rjcf}`, real similarity bundles `\eqref{bundle}`, and bundle codimension `\eqref{eq.codimbund}`. A literal sign typo in `\eqref{rjcf}`/`\eqref{bundle}` (`a_i > 0` instead of `a_i \in \mathbb{R}`) is refuted by compiling standard-Lean-axioms counterexamples in `Papers/arxiv_2601_15033/Errata.lean` and sharply repaired to `a_i \in \mathbb{R}, b_i > 0` (see `## Formalization Notes`).
- **Section 3**: Lemma `\ref{nrealevals.lemma}` (parts `(a)` and `(b)`) on real eigenvalue counts and multiplicity in bundle closures, Theorem `\ref{main.th}` (`\eqref{mainid}` and parts `(i)`, `(ii)`, `(iii)`), openness and density of the union of generic real similarity bundles in `Matrix (Fin n) (Fin n) ℝ`, and intended-domain non-vacuity witnesses for `2 × 2` and `3 × 3` matrices.
- **Section 4**: Numerical experiments in MATLAB (`realevals`) comparing simulated Gaussian real eigenvalue counts (`n = 8, 9, 10, 15`) with theoretical values from Edelman (1997) and Edelman–Kostlan–Shub (1994). As empirical computations/tables rather than mathematical theorems, Section 4 carries no formal proof claims.

## Formalization Notes

Source checked: `generic-real-JCF.tex` (`arXiv:2601.15033v1`, 2026-01-21).

### 1. Real-part positivity typo in `\eqref{rjcf}` and `\eqref{bundle}` (`generic-real-JCF.tex:172,174`, `arXiv:2601.15033v1`)

In Section 2, equations `\eqref{rjcf}` (`generic-real-JCF.tex:170-172`, `arXiv:2601.15033v1`) and `\eqref{bundle}` (`generic-real-JCF.tex:174-176`, `arXiv:2601.15033v1`) write the parameter ranges as
$$\tilde a_i, \tilde b_i > 0, \qquad a_i, b_i > 0,$$
requiring the real parts $\tilde a_i, a_i$ of non-real conjugate eigenvalue pairs $a_i \pm b_i \mathfrak{i}$ to be strictly positive. Elsewhere in the manuscript (`generic-real-JCF.tex:143`, Lemma `\ref{nrealevals.lemma}` at `generic-real-JCF.tex:192`, Theorem `\ref{main.th}` at `generic-real-JCF.tex:220`, and its proof at `generic-real-JCF.tex:245`), the condition is $a_i, b_i \in \mathbb{R}$ with $b_i > 0$.

Under the literal condition $\tilde a_i > 0$ and $a_i > 0$, any matrix whose non-real eigenvalues have non-positive real part has an empty literal bundle, and `\eqref{mainid}` fails already for $n = 2$.

- **Machine-Checked Counterexamples (`Papers/arxiv_2601_15033/Errata.lean`)**, proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):
  - `Papers.arxiv_2601_15033.literalRealBundle`: literal formalization of `\eqref{rjcf}` and `\eqref{bundle}` imposing `0 < a_tilde i ∧ 0 < b_tilde i` and `0 < a i ∧ 0 < b i`.
  - `Papers.arxiv_2601_15033.errata_literal_bundle_empty_counterexample`: proves `literalRealBundle (Matrix.realModalBlock (-1 : ℝ) 1) = ∅`.
  - `Papers.arxiv_2601_15033.errata_literal_mainid_false_fin_two`: proves that for `n = 2` and every seed family `(a, b, c)` satisfying the Theorem `\ref{main.th}` condition `0 < b t i`, `Matrix.realModalBlock (-1 : ℝ) 1` lies outside `⋃ t ≤ 2 / 2, closure (literalRealBundle ...)`.
  - `Papers.arxiv_2601_15033.errata_literal_hypotheses_inhabited`: verifies joint non-vacuity of all Theorem `\ref{main.th}` seed parameter hypotheses (`0 < b t i` and pairwise distinctness) at `n = 2`.
  - `Papers.arxiv_2601_15033.errata_literal_mainid_not_univ_fin_two`: refutes the universal `n = 2` identity `\eqref{mainid}` under the literal `\eqref{rjcf}`/`\eqref{bundle}` positivity condition and all Theorem `\ref{main.th}` parameter hypotheses.
- **Sharp Repair Used in Main Development**: In `Papers.arxiv_2601_15033.realBundle` (`Papers/arxiv_2601_15033/Defs.lean`), the parameter conditions are relaxed to `a_tilde, a : Fin r → ℝ` with `∀ i, 0 < b_tilde i` and `∀ i, 0 < b i`, matching `generic-real-JCF.tex:143,192,220,245`. With this repair, all claims of Lemma `\ref{nrealevals.lemma}` and Theorem `\ref{main.th}` hold without exception.

### 2. Proof index bound in `\ref{main.th}`(ii) (`generic-real-JCF.tex:247`, `arXiv:2601.15033v1`)

In the proof of Theorem `\ref{main.th}` part `(ii)`, line 247 writes "for some $1 \le t, t' \le \lfloor n/2 \rfloor$", whereas the theorem statement (`generic-real-JCF.tex:224-226`, `arXiv:2601.15033v1`) covers $0 \le t, t' \le \lfloor n/2 \rfloor$ (and $t = 0$ or $t' = 0$ is used in the proof of part `(iii)` at line 253). The argument at lines 249–250 works identically for $0 \le t, t' \le \lfloor n/2 \rfloor$, and `Papers.arxiv_2601_15033.disjoint_realBundle_closure_genericRJCF_of_ne` proves part `(ii)` for all $0 \le t, t' \le \lfloor n/2 \rfloor$.

## Module Map

### Paper Modules (`Papers.arxiv_2601_15033`)

- `Papers/arxiv_2601_15033.lean`: Umbrella entry point re-exporting all paper modules.
- `Papers/arxiv_2601_15033/Defs.lean`: Real Jordan blocks (`realJordanBlock`), similarity orbits (`realOrbit`), tangent spaces (`orbitTangentSpace`), centralizers (`centralizerSubspace`), orbit codimension identity (`orbitCodim_eq_finrank_centralizer`), grouped RJCF matrices (`groupedRJCFMatrix`), real similarity bundles (`realBundle`), bundle codimension (`bundleCodim`), and generic RJCF matrices (`genericRJCFMatrix`).
- `Papers/arxiv_2601_15033/Bundles.lean`: Existence and uniqueness of grouped RJCF representations (`exists_groupedRJCFMatrix`, `mem_realBundle_iff_fixed`), characterization of generic bundles and their spectral counts (`mem_realBundle_genericRJCFMatrix_iff`, `exists_genericRJCFMatrix_of_nodup`), and centralizer dimension splitting (`centralizerSubspace_genericRJCFMatrix_equiv`, `bundleCodim_genericRJCFMatrix`).
- `Papers/arxiv_2601_15033/RealEigenvaluesLemma.lean`: Lemma `\ref{nrealevals.lemma}` (`card_roots_charpoly_ge_of_mem_closure_generic`, `exists_rootMultiplicity_ge_two_of_lt_mem_closure_generic`, `not_nodup_roots_charpoly_map_complex_of_lt_mem_closure_generic`, `lemma_nrealevals`) via orthogonal real Schur limits.
- `Papers/arxiv_2601_15033/Perturbation.lean`: Perturbation sequence `pertGroupedRJCF` and closure decomposition `\eqref{mainid}` (`real_matrix_eq_iUnion_closure_genericRJCF`).
- `Papers/arxiv_2601_15033/MainTheorem.lean`: Theorem `\ref{main.th}` (`disjoint_realBundle_closure_genericRJCF_of_ne`, `isOpen_realBundle_genericRJCF`, `exists_l2OpNorm_ball_subset_realBundle_genericRJCF`, `isOpen_iUnion_genericRJCF`, `dense_iUnion_genericRJCF`, `theorem_main`, `theorem_main_nonvacuity`).
- `Papers/arxiv_2601_15033/Errata.lean`: Standard-Lean-axioms counterexamples refuting the literal `0 < a_i` condition in `\eqref{rjcf}` and `\eqref{bundle}` (`literalRealBundle`, `errata_literal_bundle_empty_counterexample`, `errata_literal_mainid_false_fin_two`, `errata_literal_hypotheses_inhabited`, `errata_literal_mainid_not_univ_fin_two`).

### Supporting Reusable Library Modules (`PaperLib/`)

- `PaperLib/LinearAlgebra/JordanNormalForm/RealUniqueness.lean`: Complexification and characteristic polynomial of `Matrix.realJordanNormalMatrix`, complex-to-real similarity descent (`Matrix.isSimilar_of_isSimilar_map_ofReal`), and RJCF uniqueness (`Matrix.isSimilar_realJordanNormalMatrix_iff_exists_equiv`).
- `PaperLib/Analysis/Matrix/BlockRealSchur.lean`: Block real Schur orthogonal reduction (`Matrix.exists_mem_orthogonalGroup_realSchur`, `Matrix.exists_mem_orthogonalGroup_realSchur_of_matrix`) and `2 × 2` modal block similarity (`Matrix.isSimilar_realModalBlock_of_charpoly_fin_two`).
- `PaperLib/Analysis/Matrix/EigenvalueContinuity.lean`: Eigenvalue continuity, openness of simple spectrum (`Matrix.isOpen_setOf_nodup_roots_charpoly_real`), local constancy of real root counts (`Matrix.eventually_card_real_roots_eq_of_nodup`), and `Matrix.l2OpNorm` stability balls (`Matrix.exists_pos_l2_opNorm_ball_nodup_roots_charpoly_real`).
