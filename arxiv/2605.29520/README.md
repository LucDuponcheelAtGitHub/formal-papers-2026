# Lean 4 Formalization of `arXiv:2605.29520v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lorenzo Vito Dal Zovo, *On certain combinatorial expressions of TASEP
transition probabilities* (`arXiv:2605.29520v1`), in `namespace Papers.arxiv_2605_29520`.

## Formalization Notes

This section records mathematical statement and formula adjustments relative to the source
preprint *On certain combinatorial expressions of TASEP transition probabilities* by Lorenzo Vito
Dal Zovo (`main.tex`, `arXiv:2605.29520v1`), together with the compiled Lean 4 counterexamples
and adjusted formulations formalized in `Papers.arxiv_2605_29520`.

1. **Theorem 2 (Section 3.2, Eqs. (15) and (17)): omitted active-site restriction, translation
   canonicalization, boundary transitions, and $\kappa(y, z)$**:
   - *Active-site restriction*: The theorem statement sums $(-1)^{|D|+\kappa(y,z)}
     \mathcal{F}^D(-t)$ over all $z \in \mathcal{N}^+(y)$ and all $D \in D^{N+1}_{\xi,\eta}$,
     omitting the constraint $z \in \mathcal{N}^+(y, I_D)$ established in Lemma 2. Without this
     guard, the empty diagram at $N = 1, t = 0$ evaluates the RHS to
     $-1 \ne 0 = P(0)_{\mathrm{idx}(y),\mathrm{idx}(x)}$ for $x = (0), y = (1)$
     (`Papers.arxiv_2605_29520.errata_thm2_empty_diagram_tzero_counterexample`), and on
     $N = 2$ with $x = (0, 0), y = (0, 1)$, the unrestricted sum differs from
     $P(t)_{\mathrm{idx}(y),\mathrm{idx}(x)}$ by $-e^{-t} \ne 0$ for every $t \in \mathbb{R}$
     (`Papers.arxiv_2605_29520.errata_thm2_unrestricted_minimal_counterexample`).
   - *Translation canonicalization*: While Section 2.2 mentions viewing diagrams up to rigid
     translation, $D^M_{\eta,\xi}$ is defined literally as a set of sub-diagrams
     $A \setminus B \subset Z_M$. For $N = 1$, every diagonal translate
     $(m, m) + \{(1, 1)\}$ ($m \in \mathbb{N}$) lies in this raw set with identical cardinality
     and EGF, making the literal series diverge for all $t \ne 0$
     (`Papers.arxiv_2605_29520.errata_rawSkewDiagrams_infinite`). The formalization passes to
     canonical translation-irredundant representatives `skewDiagrams` ($A \setminus B_\xi$ with
     minimal base diagram $B_\xi$, `existsUnique_skewDiagrams_translate_of_nonempty`).
   - *Boundary transitions in $\mathcal{N}^\pm(x)$*: The prose definition of $\mathcal{N}^\pm(x)$
     in Section 3.2 refers only to bulk hops ($x_i = 1, x_{i+1} = 0$), whereas boundary
     injection/ejection generators $h_1, h_{N+1}$ belong to $\Sigma$; omitting boundary moves from
     the outer sum violates Theorem 2 at $N = 1, t = \frac{1}{4}$
     (`Papers.arxiv_2605_29520.errata_thm2_bulk_only_counterexample`).
   - *Reversed-move count $\kappa(z, y)$*: Identifying $\kappa(z, y)$ with $\frac{1}{2}\|y - z\|_1$
     fails at a boundary transition: on $N = 1$ from $y = (1)$ to $z = (0)$,
     $\frac{1}{2}\|y - z\|_1 = \frac{1}{2}$ whereas the number of reversed transitions is $1$
     (`Papers.arxiv_2605_29520.errata_l1_half_distance_counterexample`). The amended statement
     (`Papers.arxiv_2605_29520.transitionProbMatrix_eq_tsum_skewDiagrams`) includes boundary
     transitions in `forwardNeighborhood` / `reverseNeighborhood`, uses `revMoveCount`, sums over
     canonical `skewDiagrams`, and enforces $z \in \mathcal{N}^+(y, I_D)$.

2. **Active index set $I_D$ (Section 3.2, Eq. (13))**:
   - Eq. (13) states $\forall i \in \{2, \dots, N\},\, i \in I_D \iff \exists d \in D,\,
     \ell_D(d) \in \{h_{i-1}, h_i\}$, which omits site $1$ and shifts the generator indices by $1$
     relative to $\{h_i, h_{i+1}\}$ (since site $i \in \{1, \dots, N\}$ is coupled to entry/left-hop
     $h_i$ and exit/right-hop $h_{i+1}$). On $N = 1$ with $D = \{(0, 0)\}$ labeled $h_1$
     (`0` in 0-based indexing), the unique site belongs to $I_D$
     (`Papers.arxiv_2605_29520.errata_index_set_boundary_counterexample`). Amended in
     `activeSiteSet` and Lemma 2 (`Papers.arxiv_2605_29520.evalGenWord_minimal_skew`).

3. **Proof of Lemma 1, Kronecker decompositions (Section 3.2, Eqs. (11)–(12))**:
   - In the proof of Lemma 1, the boundary decomposition writes
     $h_1^{(2)} = E_{12} \otimes I^{\otimes(N-1)}$, contradicting $a = E_{21} - E_{11}$
     (Section 2.1); the off-diagonal boundary entry part is $E_{21} \otimes I^{\otimes(N-1)}$
     (`Papers.arxiv_2605_29520.homSiteGenOffDiag_zero_ne_single_01`).
   - Similarly, in Eq. (12) of the proof of Lemma 1 (and correspondingly for $c_r$ in Eq. (11)),
     the off-diagonal factors $E_{12}$ ($x_r = 0, y_r = 1$) and $E_{21}$ ($x_r = 1, y_r = 0$) in
     $E_{\mathrm{idx}(y), \mathrm{idx}(x)}$ are transposed relative to row index $\mathrm{idx}(y)$
     and column index $\mathrm{idx}(x)$, and Section 2.1 writes $h^{(r)}$ in place of $b$. Lemma
     1's statement holds with `revMoveCount` in place of $\frac{1}{2}\|y - z\|_1$
     (`Papers.arxiv_2605_29520.evalGenWord_nonminimal_skew`).

4. **Multiset tableau vanishing condition and Cauchy–Hadamard bound on $f^D(n)$
   (Section 2.2, Eqs. (5)–(6))**:
   - Immediately after Eq. (5), the characterization $f^D(n) = 0 \iff n < |D|$ requires
     $D \ne \emptyset$ (`Papers.arxiv_2605_29520.multisetTableauCount_eq_zero_iff`): on
     $D = \emptyset$, $f^\emptyset(1) = 0$ even though $1 \not< |\emptyset| = 0$
     (`Papers.arxiv_2605_29520.errata_empty_multisetTableauCount_one`).
   - In the proof of entireness of $\mathcal{F}^D(z)$ following Eq. (6), $f^D(n)$ is bounded by
     $n^k$ ($k = |D|$) rather than $k^n = |D|^n$ for unrestricted length-$n$ words in a $k$-letter
     alphabet. On the two-cell antichain $D = \{(0, 2), (1, 1)\}$ ($k = 2$) at $n = 5$,
     $f^D(5) = 30 > 25 = 5^2$ (`Papers.arxiv_2605_29520.errata_antichain_gt_n_pow_card`). Repaired
     with $f^D(n) \le |D|^n$ (`Papers.arxiv_2605_29520.multisetTableauCount_le_card_pow`), which
     yields the claimed zero root limit and entireness
     (`tendsto_root_multisetTableauCount_div_factorial`, `analyticOnNhd_diagramComplexEGF`).

5. **Shifted-strip step $\Delta$, outline length, and base-row condition
   (Section 2.2, Eq. (3))**:
   - Under the coordinate partial order $(i, j) \preceq (i', j') \iff i \le i' \land j \le j'$
     (Eq. (2)) and row/column justification, translating successive diagonals by $\Delta = (1, -1)$
     leaves $Z_N$ and gives $f^{S_{2,2}} = 5 \ne 1$
     (`Papers.arxiv_2605_29520.errata_shiftedStrip_delta_counterexample`); the shifted-strip
     direction matching Figure 1 and Section 3 is $\Delta = (1, 1)$ (`shiftedStrip`,
     `shiftedShape`).
   - Section 2.2 states that the outline of $D \in D_{N+1}$ has $N - 1$ steps
     ($\{\uparrow, \to\}^{N-1}$), conflicting with Section 3.1 ($N$ steps in
     $\{\uparrow, \to\}^N$ for $D_{N+1}$); and the definition of $D_N$ requires only
     $(0, 0) \in D$ rather than `baseRow (N + 1) ⊆ D`, allowing $D_0 = \{(0, 0)\} \subset Z_3$ to
     satisfy row/column justification and line-convexity while having greedy outline length
     $0 \ne 2$ (`Papers.arxiv_2605_29520.singleton_zero_counterexample`). Amended in
     `IsStripDiagram`.

6. **Figure 2 labels and endpoints (Section 3.1, Figure 2)**:
   - In Panel a) of Figure 2, in zero-based `(row, col)` coordinates for `fig2D2 \ fig2D1`,
     cell $(2, 4)$ (diagonal $2$, corresponding to generator $h_3$) carries label `4` and cell
     $(3, 3)$ (diagonal $0$, corresponding to $h_1$) carries label `5`, swapping labels `4` and
     `5` relative to the 7-step walk in Panel b) (and the TikZ source contains a stray `4` before
     `(8.5,-4.75)`). Furthermore, although Section 3.1 cites Figure 2 while discussing closed
     walks, the walk depicted in Panel b) goes from $(0, 1)$ to $(0, 0)$ (and no 7-step closed walk
     exists at $(0, 1)$). Verified in `Papers.arxiv_2605_29520.fig2_walkCount_eq_sytCount`.

## Source & Attribution

- **Title**: *On certain combinatorial expressions of TASEP transition probabilities*
- **Author(s)**: Lorenzo Vito Dal Zovo
- **Copyright**: Copyright © 2026 Lorenzo Vito Dal Zovo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.29520 (`arXiv:2605.29520v1`); arXiv cond-mat.stat-mech (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every compiled definition, construction, lemma, theorem, and worked
combinatorial figure (Figures 1–3) of `main.tex` (`arXiv:2605.29520v1`),
with sharp mathematical repairs for the statement discrepancies documented in
[Formalization Notes](#formalization-notes) alongside compiled counterexamples. (Section 4 of the preprint notes two
open problems—finding closed-form formulas for general $\mathcal{F}^D$ beyond elementary cases
such as singleton diagrams, and extending SYT recurrences/asymptotics from $f^D$ to $f^D(n)$—which
are left open in the source text.) All declarations rely solely on **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [Papers/arxiv_2605_29520.lean](Papers/arxiv_2605_29520/) — root export module importing all seven
  leaves.
- [TASEPGenerator.lean](Papers/arxiv_2605_29520/TASEPGenerator.lean) — open-TASEP state space `Config N`, big-endian index
  bijection `idxEquiv`, Kronecker local generators `siteGen` / `homSiteGen`, algebraic relations
  (`siteGen_pow`, `siteGen_mul_succ_mul_self_eq_zero`, `siteGen_mul_pred_mul_self_eq_zero`,
  `commute_siteGen_of_dist_gt_one`), directed graph `tasepDigraph`, Laplacian decomposition, walk
  counts `walkCount`, and matrix exponential `transitionProbMatrix`.
- [ShiftedStripDiagrams.lean](Papers/arxiv_2605_29520/ShiftedStripDiagrams.lean) — diagrams `Diagram` in $\mathbb{Z}^2$,
  standard Young tableaux `SYT`, shifted strips `shiftedStrip`, strip subdiagrams
  `IsStripDiagram`, Young digraph `youngDigraph`, greedy outlines `diagramOutline`, canonical
  skew strip families `skewDiagrams`, and shifted shapes `shiftedShape`.
- [MultisetTableauxEGF.lean](Papers/arxiv_2605_29520/MultisetTableauxEGF.lean) — order-compatible surjective multiset
  labelings `MultisetTableau`, counts `multisetTableauCount`, linear-extension specialization,
  exponential bound $f^D(n) \le |D|^n$, and entireness of `diagramComplexEGF` via Cauchy–Hadamard.
- [StateWalksAndTableaux.lean](Papers/arxiv_2605_29520/StateWalksAndTableaux.lean) — covering graph homomorphism
  `stripConfigHom`, Theorem 1 (`walkCount_eq_sytCount`), shifted-shape closed-walk enumeration
  (`closedWalkCount_eq_sytCount_shiftedShape`, `closedWalkCount_zero_eq_sytCount_shiftedStrip`),
  Figure 2 witness `fig2_walkCount_eq_sytCount`, and particle-hole duality.
- [WordPosetAndMatrixEntries.lean](Papers/arxiv_2605_29520/WordPosetAndMatrixEntries.lean) — generator words `GenWord`,
  commutation equivalence `WordEquiv`, tableau-induced words `wordOfMultisetTableau` / `wordOfSYT`,
  open-boundary neighborhoods `forwardNeighborhood` / `reverseNeighborhood` /
  `reverseNeighborhoodOn`, active site sets `activeSiteSet`, reversed-move count `revMoveCount`,
  corner-peeling entry formula, Lemma 1 (`evalGenWord_nonminimal_skew`), and Lemma 2
  (`evalGenWord_minimal_skew`).
- [TransitionProbabilityMatrix.lean](Papers/arxiv_2605_29520/TransitionProbabilityMatrix.lean) — restricted forward
  neighborhood `forwardNeighborhoodOn`, column word-diagram bijection (`decodeColumnWord`,
  `homTasepGen_pow_idxEquiv_eq_sum_boxDiagrams`), exponential absolute summability bound
  (`tsum_norm_probMatrixTerm_le_exp`), and Theorem 2 (`transitionProbMatrix_eq_tsum_skewDiagrams`).
- [TransitionMatrixWitnesses.lean](Papers/arxiv_2605_29520/TransitionMatrixWitnesses.lean) — Figure 3 four-site
  word-diagram realization (`fig3_word_reduction_and_poset`), singleton EGF
  `diagramEGF_singleton`, and formal counterexamples for the discrepancies recorded in `## Formalization Notes`.
