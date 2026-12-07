# Spectral Extremal Hypergraphs Without Long Berge Cycles

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lihua Feng, Lu Lu, and Tingzeng Wu, *Spectral extremal hypergraphs without long Berge cycles* (`arXiv:2609.25030v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Spectral extremal hypergraphs without long Berge cycles*
- **Author(s)**: Lihua Feng, Lu Lu, Tingzeng Wu
- **Version Formalized**: `arXiv:2609.25030v1`
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2609.25030 (`arXiv:2609.25030`); arXiv math.CO (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

Every definition, lemma, theorem, and corollary in the compiled manuscript `SpectraForbiddenLong0819.tex` (`arXiv:2609.25030v1`) is formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiom assumptions:

- **Carriers**: Uniform hypergraphs are modeled on `TauCeti.UniformHypergraph r V`, Berge subhypergraphs on `TauCeti.UniformHypergraph.ContainsBerge` / `IsBergeFree` over `SimpleGraph.cycleGraph ℓ`, 2-shadows on `TauCeti.UniformHypergraph.primalGraph`, and adjacency-tensor spectral radii on `Hypergraph.spectralRadius r H.toHypergraph` (`Hypermatrix.spectralRadius` over `Hypermatrix.unitSphereNonneg r V`).
- **Extremal constructions**: For $r \ge 3$, $k \ge 2r + 1$, $q = r - 1$, and $s = \lfloor (k - 1)/2 \rfloor$, the odd-case hypergraph $\mathcal{S}_{n,s}^{(r)}$ (`oddCandidate r n s`, coordinate-free `oddCandidateOn r S`) consists of all $r$-subsets of $V$ with at most one vertex outside an $s$-set $S$, and the even-case hypergraph $\mathcal{S}_{n,s}^{(r),+}$ (`evenCandidate r n s`, coordinate-free `evenCandidateOn`) adjoins all $r$-sets $\{u, v\} \cup R$ ($R \in \binom{S}{r-2}$) for a distinguished outside pair $u \ne v$. Isomorphism invariance across choices of $S$ and $\{u, v\}$ is established via `oddCandidateOnIso` and `evenCandidateOnIso`.
- **Main results**:
  1. **Asymptotics** (`tendsto_spex_div_rpow`, `spex_sub_asympConst_isLittleO`): For $r \ge 3$ and $k \ge 2r + 1$, $\mathrm{spex}_r(n, k) = (L_{r,s} + o(1)) n^{(r-1)/r}$, where $L_{r,s} = \binom{s}{r-1} \left(\frac{r-1}{s}\right)^{(r-1)/r}$.
  2. **Quantitative Perron-vector stability** (`perron_vector_stability_fin`, `exists_core_perron_stability`): Near-extremal $n$-vertex Berge-$C_{\ge k}$-free $r$-uniform hypergraphs concentrate $\frac{r-1}{r} + o(1)$ of their $\ell^r$ Perron mass uniformly on an $s$-vertex core $S$, have maximum outside coordinate $o(1)$, tail $\ell^1$ mass $(r^{-1/r} + o(1)) n^{(r-1)/r}$, and $o(n)$ outside vertices with incomplete $(r - 1)$-link to $S$.
  3. **Exact extremal structure** (`exists_threshold_main_extremal`, `exists_threshold_main_extremal_odd`, `exists_threshold_main_extremal_even`, `spex_asymptotic_intro`): For sufficiently large $n$, every $n$-vertex Berge-$C_{\ge k}$-free $r$-uniform hypergraph $\mathcal{H}$ satisfies $\rho(\mathcal{H}) \le \rho(\mathcal{S}_{n,s}^{(r)})$ when $k = 2s + 1$ (with equality iff $\mathcal{H} \cong \mathcal{S}_{n,s}^{(r)}$) and $\rho(\mathcal{H}) \le \rho(\mathcal{S}_{n,s}^{(r),+})$ when $k = 2s + 2$ (with equality iff $\mathcal{H} \cong \mathcal{S}_{n,s}^{(r),+}$).

## Section-to-Module Mapping

| Manuscript Section & Results | Lean Module | Key Declarations (`namespace Papers.arxiv_2609_25030`) |
|:--- |:--- |:--- |
| Section 1 (Eqs. (2)–(4)), Section 2 (Eq. (5)), Section 4 setup | `Papers/arxiv_2609_25030/Defs.lean` | `IsBergeLongCycleFree`, `polyEval`, `adjSpectralRadius`, `spex`, `asympConst`, `restrictedLink`, `vertProd`, `elemSymm`, `elemSymmFin`, `edgeSupport`, `vertexCone`, `oddCandidateOn`, `oddCandidate`, `evenCandidateOn`, `evenCandidate`, `oddCandidateOnIso`, `evenCandidateOnIso`, `goodVerts`, `badVerts` |
| Section 2 (Lemma 2.1, Theorem 2.2, Lemma 2.3, Lemma 2.4, Lemma 2.5, Lemma 2.6, Lemma 2.7, Corollary 2.8) | `Papers/arxiv_2609_25030/SparsityAndLinks.lean` | `adjSpectralRadius_eq_sup_components`, `exists_connected_component_adjSpectralRadius_eq`, `exists_perronVector_polyEval`, `card_edges_le_furedi_kostochka_luo`, `card_edges_induce_le_mul_card`, `exists_bounded_assignment`, `exists_bounded_orientation`, `elemSymmFin_le_choose_mul_rpow`, `elemSymmFin_eq_choose_mul_rpow_iff`, `containsBerge_cycleGraph_biUnion_vertexCone`, `card_filter_restrictedLink_eq_lt` |
| Section 3 (Lemma 3.1, Lemma 3.2, Lemma 3.3, Theorem 3.4) | `Papers/arxiv_2609_25030/Asymptotics.lean` | `isBergeLongCycleFree_oddCandidate`, `isBergeLongCycleFree_evenCandidate`, `oddCandidate_spectralRadius_ge_asymp`, `evenCandidate_spectralRadius_ge_asymp`, `adjSpectralRadius_oddCandidate_strictMono`, `adjSpectralRadius_evenCandidate_strictMono`, `rayleigh_fixed_cutoff_bound`, `tendsto_spex_div_rpow`, `spex_sub_asympConst_isLittleO` |
| Section 3 (Theorem 3.5) | `Papers/arxiv_2609_25030/Stability.lean` | `polyEval_le_core_link_sum`, `perron_vector_stability_fin`, `exists_core_perron_stability` |
| Section 4 (Lemma 4.1, Eqs. (29)–(32)) | `Papers/arxiv_2609_25030/CycleForcing.lean` | `exists_core_link_edge`, `exists_distinct_core_link_edges`, `cycle_forcing_odd_good_le_one`, `cycle_forcing_bipartite_degree_le`, `cycle_forcing_even_all_good_pair`, `bad_exceptional_weight_bound`, `missing_base_weight_bound`, `good_exceptional_weight_comparison`, `rayleigh_difference_odd`, `rayleigh_difference_even` |
| Section 1 & Section 4 (Theorem 1.1, Corollary 1.2) | `Papers/arxiv_2609_25030/ExactExtremal.lean` | `exists_threshold_main_extremal_odd`, `exists_threshold_main_extremal_even`, `exists_threshold_main_extremal`, `spex_eq_oddCandidate_eventually`, `spex_eq_evenCandidate_eventually`, `spex_asymptotic_intro`, `spex_asymptotic_intro_isLittleO`, `nonvacuous_exact_extremal_odd_three_seven`, `nonvacuous_exact_extremal_even_three_eight` |

## Reusable Prerequisite Modules in `PaperLib`

- `PaperLib/Combinatorics/Hypergraph/BergeCycleBound.lean`: Berge-cycle vertex/hyperedge characterizations, Hall bounded-load assignment, hereditary linear edge sparsity, and bounded-load hyperedge orientations.
- `PaperLib/Combinatorics/Hypergraph/SpectralSubhypergraph.lean`: connected-component decomposition and strict subhypergraph monotonicity for uniform-hypergraph adjacency-tensor spectral radii.
- `PaperLib/Combinatorics/ExtremalGraphTheory/LongCycleCliques.lean`: Kopylov 2-connected disintegration and Luo clique / mixed clique-plus-residual-edge bounds for `SimpleGraph.IsLongCycleFree`.
- `PaperLib/Combinatorics/Hypergraph/BergeCycleExtremal.lean`: König–Hall matching reduction and the Füredi–Kostochka–Luo edge bound for Berge-$C_{\ge k}$-free uniform hypergraphs.
