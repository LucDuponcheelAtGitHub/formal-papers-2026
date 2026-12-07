# On Spectra of $\mathbb{T}$-Gain Digraphs (`arXiv:2608.23655`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On Spectra of $\mathbb{T}$-Gain Digraphs* by Shivani Tushar Parab, Tarkeshwar Singh, and Mukesh Kumar Nagar (`arXiv:2608.23655`, `main-5.tex`).

## Source & Attribution

- **Title**: *On Spectra of $\mathbb{T}$-Gain Digraphs*
- **Author(s)**: Shivani Tushar Parab, Tarkeshwar Singh, Mukesh Kumar Nagar
- **Copyright**: Copyright © 2026 Shivani Tushar Parab, Tarkeshwar Singh, Mukesh Kumar Nagar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.23655 (`arXiv:2608.23655v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

- **Scope**: Formalizes all mathematical definitions, examples (including TikZ diagrams in `fig:running`, `Fig 2`, and `fig:weak`), lemmas, propositions, theorems, and corollaries of Sections 1–5 of `main-5.tex`. Section 6 (*Conclusion and Future Scope*) and Section 7 (*Acknowledgment*) contain prose remarks and acknowledgments with no formal claims.
- **Errata**: Four minor source discrepancies discovered during formalization (potential-switching sign/inverse, a spurious `(-1)^k` factor in Corollary 2.5, missing `n ≥ 2` in Theorem 3.2, and the inward-tree orientation remark in Definition 4.3) are documented with verified counterexample witnesses and sharp repairs in [Formalization Notes](#formalization-notes).
- **Carriers**: Reuses canonical upstream types `Circle` (`Mathlib`), `Digraph V`, `Digraph.adjMatrix`, `Digraph.IsStronglyConnected`, `Digraph.IsDirectedCycle`, `Digraph.SCC`, `Digraph.exists_scc_equiv_fin_anti_fintype`, `SimpleGraph.IsUnicyclic`, `TauCeti.ArrowWalk`, `Matrix.charpoly`, `spectrum ℂ`, `Matrix.IsIrreducible`, `Matrix.perronRoot`, and `Matrix.gershgorinDisc`.

## Module Map

| Module | Contents |
| --- | --- |
| [`Papers.arxiv_2608_23655`](Papers/arxiv_2608_23655/) | Root export umbrella re-exporting all five modules |
| [`Papers.arxiv_2608_23655.Basic`](Papers/arxiv_2608_23655/Basic.lean) | Core definitions (`TGainDigraph`, `gainAdjMatrix`, `specRadius`, `cycleGain`, `switch`, `IsPotential`, `IsCycleBalanced`, `IsCycleAntibalanced`, `IsMuBalanced`, `AreCospectral`, `AreCospectralHet`), Example 2.2, switching conjugation |
| [`Papers.arxiv_2608_23655.Determinant`](Papers/arxiv_2608_23655/Determinant.lean) | Elementary subdigraphs, Sachs determinant and charpoly expansions (Theorem 2.4, Corollary 2.5), spectral balance characterizations (Theorems 2.6–2.7), diamond DAG (Example 2.8) |
| [`Papers.arxiv_2608_23655.SpectralRadius`](Papers/arxiv_2608_23655/SpectralRadius.lean) | Perron–Frobenius & irreducibility (Theorems 3.1–3.2), $\mu$-balance switching (Lemma 3.4), Horn–Johnson & Wielandt (Theorems 3.5–3.6), spectral radius comparison & bounds (Theorems 3.7–3.8, Corollary 3.9, Theorem 3.10) |
| [`Papers.arxiv_2608_23655.Unicyclic`](Papers/arxiv_2608_23655/Unicyclic.lean) | Directed cycle spectra & cospectrality (Theorem 4.1, Corollary 4.2), unicyclic digraph structure (Definition 4.3), unicyclic spectra & cospectrality (Theorem 4.4, Corollary 4.5) |
| [`Papers.arxiv_2608_23655.Laplacian`](Papers/arxiv_2608_23655/Laplacian.lean) | $L(\Phi)$ & $Q(\Phi)$, Coates determinant & charpoly formulas (Theorem 5.1, Corollary 5.2), zero-eigenvalue balance/antibalance (Theorem 5.3, Example 5.4, Corollary 5.5), Geršgorin localization & positive stability (Theorems 5.6–5.7) |

## Claim-to-Lean Correspondence

All Lean declarations below live in `namespace Papers.arxiv_2608_23655`.

| Paper Reference (`main-5.tex`) | Lean Declaration(s) | Module |
| --- | --- | --- |
| Def 2.1 (`def:gainmatrix`, l. 83) | `TGainDigraph`, `gainAdjMatrix`, `IsSymmetricGain`, `isSymmetricGain_iff_isHermitian` | `Basic.lean` |
| Ex 2.2 (`ex:running`, `fig:running`, l. 100) | `exRunningDigraph`, `exRunning`, `exRunning_not_isHermitian`, `exRunning_entry_checks` | `Basic.lean` |
| Walk/cycle gain & balance (l. 137–153) | `listGain`, `arrowWalkGain`, `cycleGain`, `IsCycleBalanced`, `IsCycleAntibalanced`, `isCycleAntibalanced_iff_neg_isCycleBalanced` | `Basic.lean` |
| Def 2.3 (`def:switching`, l. 155–160) | `switch`, `IsSwitchingEquiv`, `switchMatrix`, `gainAdjMatrix_switch`, `charpoly_gainAdjMatrix_switch`, `IsPotential`, `isPotential_iff_switch_eq_trivial`, `switch_inv_potential_counterexample` | `Basic.lean` |
| Thm 2.4 (`thm:sachs-det`, l. 164) | `spanningElemSubdigraphs`, `elemCycleCount`, `elemSubdigraphGain`, `det_gainAdjMatrix_eq_sum_elemSubdigraph` | `Determinant.lean` |
| Cor 2.5 (`cor:sachs-charpoly`, l. 195) | `elemSubdigraphs`, `sachsCoeff`, `charpoly_gainAdjMatrix_coeff`, `charpoly_gainAdjMatrix_eq_sum`, `cor25_sign_counterexample` | `Determinant.lean` |
| Thm 2.6 (`thm:main1`, l. 209) | `gainAdjMatrix_pow_apply_eq_sum_walkGain`, `trace_gainAdjMatrix_pow_eq_sum_closedWalks`, `isCycleBalanced_iff_cospectral` | `Determinant.lean` |
| Thm 2.7 (`thm:main2`, l. 239) | `isCycleBalanced_tfae_of_isStronglyConnected` | `Determinant.lean` |
| Ex 2.8 (`ex:diamond`, `Fig 2`, l. 282) | `zetaSix`, `exDiamond`, `exDiamond_isAcyclic`, `exDiamond_not_isStronglyConnected`, `exDiamond_isCycleBalanced`, `exDiamond_cospectral`, `exDiamond_no_potential` | `Determinant.lean` |
| Thm 3.1 (`a`, l. 315) | `perron_frobenius_irreducible` | `SpectralRadius.lean` |
| Thm 3.2 (`b`, l. 328) | `isIrreducible_adjMatrix_iff_isStronglyConnected`, `adjMatrix_fin_one_stronglyConnected_not_isIrreducible` | `SpectralRadius.lean` |
| Def 3.3 & Lem 3.4 (`lem:mubalance`, l. 334–356) | `IsMuBalanced`, `isMuBalanced_iff_isSwitchingEquiv_const` | `Basic.lean`, `SpectralRadius.lean` |
| Thm 3.5 (`thm:horn`, l. 360) | `specRadius_le_of_norm_le` | `SpectralRadius.lean` |
| Thm 3.6 (`thm:wielandt`, l. 372) | `wielandt_diagonal_unitary` | `SpectralRadius.lean` |
| Thm 3.7 (`thm:rho-comparison`, l. 389) & digon remark (l. 477) | `specRadius_gainAdjMatrix_le_and_eq_iff`, `mu_eq_one_or_neg_one_of_digon` | `SpectralRadius.lean` |
| Thm 3.8 (`them:upp`, l. 481) | `maxOutDegree`, `specRadius_gainAdjMatrix_le_maxOutDegree` | `SpectralRadius.lean` |
| Cor 3.9 (`cor:geom-bound-equality`, l. 502) | `specRadius_gainAdjMatrix_eq_maxOutDegree_iff` | `SpectralRadius.lean` |
| Thm 3.10 (`thm:lower-digon`, l. 513) | `digonCount`, `trace_sq_gainAdjMatrix_eq_two_mul_digonCount`, `sqrt_two_mul_digonCount_div_card_le_specRadius` | `SpectralRadius.lean` |
| Thm 4.1 (`thm:cycle-spectrum`, l. 548) | `directedCycle_charpoly`, `directedCycle_spectrum`, `directedCycle_specRadius`, `directedCycle_charpoly_roots_count`, `directedCycle_fin_*` | `Unicyclic.lean` |
| Cor 4.2 (`cor:cycle-cospectral`, l. 570) | `directedCycle_cospectral_iff`, `directedCycle_fin_cospectral_iff` | `Unicyclic.lean` |
| Def 4.3 (l. 580) | `IsUnicyclicDirected`, `isUnicyclicDirected_of_isOrientationOf`, `unicyclic_outward_tree_counterexample` | `Unicyclic.lean` |
| Thm 4.4 (l. 588) | `unicyclic_charpoly`, `unicyclic_spectrum`, `unicyclic_charpoly_roots_count_zero`, `unicyclic_charpoly_roots_count_of_pow_eq`, `unicyclic_specRadius` | `Unicyclic.lean` |
| Cor 4.5 (`cor:unicyclic-cospectral`, l. 642) | `unicyclic_cospectral_iff` | `Unicyclic.lean` |
| Sec 5 definitions (l. 658–665) | `outDegMatrix`, `gainLaplacianMatrix`, `gainSignlessLaplacianMatrix`, `gainSignlessLaplacianMatrix_eq_gainLaplacianMatrix_neg`, `allElemSubdigraphs` | `Laplacian.lean` |
| Thm 5.1 (`thm:coates`, l. 669) | `det_gainLaplacianMatrix`, `det_gainSignlessLaplacianMatrix` | `Laplacian.lean` |
| Cor 5.2 (`cor:coates`, l. 699) | `charpoly_gainLaplacianMatrix`, `charpoly_gainSignlessLaplacianMatrix` | `Laplacian.lean` |
| Thm 5.3 (`thm:sc-balance`, l. 728) | `gainLaplacian_balance_tfae` | `Laplacian.lean` |
| Ex 5.4 (`ex:weak-zero`, `fig:weak`, l. 777) | `exWeakZeroDigraph`, `exWeakZero`, `exWeakZero_connected`, `exWeakZero_not_isStronglyConnected`, `exWeakZero_not_isCycleBalanced`, `exWeakZero_zero_mem_spectrum_laplacian` | `Laplacian.lean` |
| Cor 5.5 (`cor:signless-balance`, l. 848) | `zero_mem_spectrum_signlessLaplacian_iff`, `areCospectral_signlessLaplacian_of_isCycleAntibalanced` | `Laplacian.lean` |
| Thm 5.6 (`thm:gersgorin`, l. 868) | `gersgorin_circle` | `Laplacian.lean` |
| Thm 5.7 (`thm:LQ-rhp`, l. 878) & stability (l. 896) | `eigenvalue_re_nonneg_laplacian`, `eigenvalue_re_nonneg_signlessLaplacian`, `eq_zero_of_mem_spectrum_*`, `positive_stable_laplacian_of_not_isCycleBalanced`, `positive_stable_signlessLaplacian_of_not_isCycleAntibalanced` | `Laplacian.lean` |

## Formalization Notes

All references below cite `main-5.tex` (`arXiv:2608.23655`). Each item is a minor typographical or missing-hypothesis discrepancy repaired cleanly in the formalization alongside an explicit counterexample theorem under standard Lean axioms.

1. **Switching sign for potential functions (`main-5.tex:160`, Section 2)**:
   - *Source text*: Defines a potential function $\psi : V \to \mathbb{T}$ by $\varphi(v_i, v_j) = \overline{\psi(v_i)}\,\psi(v_j)$ and writes *"taking $\sigma = \overline{\psi}$ then the function yields $\varphi^{\sigma} \equiv 1$"*.
   - *Issue*: With switching defined as $\varphi^{\sigma}(u, v) = \sigma(u)\,\varphi(u, v)\,\overline{\sigma(v)}$ (Definition 2.3, `main-5.tex:157`), substituting $\sigma = \psi$ gives $\psi(u)\overline{\psi(u)}\psi(v)\overline{\psi(v)} = 1$, whereas $\sigma = \overline{\psi}$ gives $\overline{\psi(u)}^2\,\psi(v)^2 \neq 1$ in general.
   - *Formalization*: `Papers.arxiv_2608_23655.switch_inv_potential_counterexample` (`Papers/arxiv_2608_23655/Basic.lean`) exhibits a 2-vertex counterexample against $\sigma = \overline{\psi}$, and `Papers.arxiv_2608_23655.isPotential_iff_switch_eq_trivial` proves the exact equivalence with $\sigma = \psi$.

2. **Spurious $(-1)^k$ factor in Corollary 2.5 (`main-5.tex:199`, `cor:sachs-charpoly`)**:
   - *Source text*: States $\det(\lambda I - A(\Phi)) = \sum_{k=0}^n (-1)^k a_k(\Phi)\,\lambda^{n-k}$ with $a_k(\Phi) = \sum_{\mathsf{E} \in \mathcal{E}_k(D)} (-1)^{c(\mathsf{E})}\,\varphi(\mathsf{E})$ for $k \ge 1$.
   - *Issue*: Each $k \times k$ principal minor contributes $(-1)^k \sum_{\mathsf{E} \in \mathcal{E}_k(D)} (-1)^{k - c(\mathsf{E})}\,\varphi(\mathsf{E}) = \sum_{\mathsf{E} \in \mathcal{E}_k(D)} (-1)^{c(\mathsf{E})}\,\varphi(\mathsf{E}) = a_k(\Phi)$, so the outer $(-1)^k$ is spurious and produces the wrong sign whenever $k$ is odd. (Note that the paper's proof of Theorem 2.6 at `main-5.tex:217-223` uses $a_k(\Phi)$ directly without $(-1)^k$.)
   - *Formalization*: `Papers.arxiv_2608_23655.cor25_sign_counterexample` (`Papers/arxiv_2608_23655/Determinant.lean`) refutes the $(-1)^k$ sign at $k = 3$ on the directed $3$-cycle $C_3$, while `charpoly_gainAdjMatrix_coeff` and `charpoly_gainAdjMatrix_eq_sum` establish the exact formula $\sum_{k=0}^n a_k(\Phi)\,\lambda^{n-k}$.

3. **Omitted $n \ge 2$ hypothesis in Theorem 3.2 (`main-5.tex:328-330`)**:
   - *Source text*: States that for a digraph $D$, $A(D)$ is irreducible if and only if $D$ is strongly connected, omitting the $n \ge 2$ hypothesis explicitly included in Theorem 3.1 (`main-5.tex:316`).
   - *Issue*: Under the standing assumption that digraphs are loopless (`main-5.tex:61`), a $1$-vertex digraph is vacuously strongly connected, yet its $1 \times 1$ zero adjacency matrix is not irreducible (`Matrix.IsIrreducible` requires positive-length walks between all pairs).
   - *Formalization*: `Papers.arxiv_2608_23655.adjMatrix_fin_one_stronglyConnected_not_isIrreducible` (`Papers/arxiv_2608_23655/SpectralRadius.lean`) witnesses the $n = 1$ failure, and `isIrreducible_adjMatrix_iff_isStronglyConnected` establishes the equivalence under `[Nontrivial V]` ($n \ge 2$). Downstream results in Section 3 (`specRadius_gainAdjMatrix_le_and_eq_iff` and `specRadius_gainAdjMatrix_eq_maxOutDegree_iff`) are proved for all finite loopless digraphs by handling `Subsingleton V` explicitly.

4. **Orientation remark for tree arcs in unicyclic digraphs (`main-5.tex:583`, Definition 4.3)**:
   - *Source text*: After specifying weakly connected unicyclic digraphs whose unique cycle is directed, writes *"Thus every remaining arc belongs to a directed tree whose arcs are oriented toward the cycle."*
   - *Issue*: Weak connectivity and a unique directed cycle do not force non-cycle arcs to point toward the cycle (for instance, an arc may point outward from the cycle to a leaf).
   - *Formalization*: `Papers.arxiv_2608_23655.unicyclic_outward_tree_counterexample` (`Papers/arxiv_2608_23655/Unicyclic.lean`) exhibits a $4$-vertex unicyclic digraph with outward arc $0 \to 3$. Theorem 4.4 (`unicyclic_charpoly`, `unicyclic_spectrum`, `unicyclic_specRadius`) and Corollary 4.5 (`unicyclic_cospectral_iff`) are nevertheless valid and proved in full generality for arbitrary orientations of the tree arcs (and for both $\ell \ge 3$ and $\ell = 2$) via SCC condensation and block triangularization.
