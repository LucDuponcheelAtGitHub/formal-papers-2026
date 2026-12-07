# Rotating-Memory Fibonacci Numbers and Periodic Tilings (`arXiv:2609.12569`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Walid Abdelaidoum, El-Mehdi Mehiri, and Hacène Belbachir,
*Rotating-Memory Fibonacci Numbers and Periodic Tilings* (`arXiv:2609.12569`; dated `2026-09-11` in
`SOURCE_LICENSE.txt`, which does not bundle a separate `vN` version
file), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two minor statement discrepancies identified while formalizing
`main.tex` (`arXiv:2609.12569`, dated `2026-09-11` in
`SOURCE_LICENSE.txt`). Both are accompanied by compiling Lean 4
counterexamples on the paper's actual objects and sharp amended theorems.

---

### 1. Section 5.4: Index Shift and Lower Bound in Proposition 4

- **Source location**: `main.tex` (`arXiv:2609.12569`),
  Section 5.4 ("The ternary transition across a reset"), lines 1258–1278 (Proposition 4).
- **Note**:
  1. Line 1258 writes *"Suppose $m + 1 \equiv 0 \pmod{k}$. Then the endpoint $m$ is the last
     position before the memory resets, while endpoint $m + 1$ allows only tile lengths $1$ and
     $2$,"* and then derives $T_{m+1}^{(k)} = T_m^{(k)} + T_{m-1}^{(k)}$ and
     $T_m^{(k)} = 2 T_{m-1}^{(k)}$, leading to Proposition 4:
     $$\mathcal{T}_{m+1}^{(k)} \longleftrightarrow \mathcal{T}_{m-1}^{(k)} \times \{0, 1, 2\}.$$
     Since $L_k(s) = 2 + ((s + 1) \bmod k)$, an endpoint $s$ resets to $L_k(s) = 2$ when
     $s + 1 \equiv 0 \pmod{k}$. Thus, for $m + 1$ to be the reset endpoint allowing only lengths
     $1$ and $2$, one needs $m + 2 \equiv 0 \pmod{k}$. Under the literally stated congruence
     $m + 1 \equiv 0 \pmod{k}$, it is endpoint $m$ that resets, whereas for $k \ge 2$ endpoint
     $m + 1$ satisfies $L_k(m + 1) = 3$.
  2. Even under the intended reset congruence $m + 2 \equiv 0 \pmod{k}$, the proof applies
     Theorem 6 at length $m$, which requires $m \ge 2$. At the first reset of
     $k = 3$ ($m = 1$, where $m + 2 = 3 \equiv 0 \pmod{3}$ and $L_3(2) = 2$), the board of length
     $m - 1 = 0$ is valid, yet $|\mathcal{T}_2^{(3)}| = 2 \ne 3 = |\mathcal{T}_0^{(3)} \times
     \{0, 1, 2\}|$. (Similarly, for $k = 2$, the reset $m = 0$ has $m - 1 < 0$.)
- **Compiling Lean counterexamples** (`Papers/arxiv_2609_12569/PeriodCode.lean`):
  - `Papers.arxiv_2609_12569.RotatingMemoryFib.ternary_reset_counterexample_two_one`: for $k = 2, m = 1$, verifies
    `(1 + 1) % 2 = 0`, `endpointMaxLen 2 2 = 3`, `Fintype.card (RMTiling 2 2) = 2`, and
    `Fintype.card (RMTiling 2 0 × Fin 3) = 3`.
  - `Papers.arxiv_2609_12569.RotatingMemoryFib.ternary_reset_counterexample_four_three`: for $k = 4, m = 3$, verifies
    `(3 + 1) % 4 = 0`, `endpointMaxLen 4 4 = 3`, `Fintype.card (RMTiling 4 4) = 6`, and
    `Fintype.card (RMTiling 4 3) + Fintype.card (RMTiling 4 2) = 5`.
  - `Papers.arxiv_2609_12569.RotatingMemoryFib.ternary_reset_counterexample_three_one`: for $k = 3, m = 1$, verifies
    `(1 + 2) % 3 = 0` and `endpointMaxLen 3 2 = 2`, yet `Fintype.card (RMTiling 3 2) = 2` and
    `Fintype.card (RMTiling 3 0 × Fin 3) = 3`.
- **Formalized statement**: Assuming $k \ge 2$, $m \ge 2$, and $(m + 2) \bmod k = 0$, the explicit
  equivalence `Papers.arxiv_2609_12569.RotatingMemoryFib.rmTilingTernaryEquiv` establishes
  $$\mathcal{T}_{m+1}^{(k)} \simeq \mathcal{T}_{m-1}^{(k)} \times \mathrm{Fin}\,3,$$
  with cardinality `Papers.arxiv_2609_12569.RotatingMemoryFib.card_rmTiling_ternary_of_mod_add_two` (and, at the shifted
  index $(m + 1) \bmod k = 0$ with $m \ge 3$, the arithmetic identity
  `Papers.arxiv_2609_12569.RotatingMemoryFib.card_rmTiling_ternary_of_mod_add_one` holds via $2 T_m = 3 T_{m-1}$ and
  $T_{m-1} = 2 T_{m-2}$ (equivalently $T_m = T_{m-1} + T_{m-2}$ and $T_{m-1} = 2 T_{m-2}$)). Note also that Theorem 7 ($k \ge 2$,
  $n \ge k - 1$) holds without modification because every reset visited by its proof satisfies
  $m \ge 2$.

---

### 2. Section 6: Left-Endpoint Proof Sketch in the Remark on Unconstrained Tilings

- **Source location**: `main.tex` (`arXiv:2609.12569`),
  Section 6 ("The Period 2 Case and Monomer-dimer Tilings"), Remark on lines 1610–1617.
- **Note**: The numerical equality asserted by the remark — that the total number of
  unconstrained monomer–dimer tilings of the triangular chain $G_n$ equals $2 R_n^{(2)}$ for all
  $n \ge 2$ — is **true** and formalized in `Papers.arxiv_2609_12569.RotatingMemoryFib.hosoyaIndex_triangularChainGraph`.
  However, the remark's brief left-endpoint justification — *"Indeed, the vertex $v_1$ may be
  either a monomer or part of the dimer $\{v_1, v_2\}$, and these two possibilities reduce
  respectively to a tiling of $G_n$ with $v_1$ forced to be a monomer and to such a tiling of
  $G_{n-1}$"* — contains two slips:
  1. For $n \ge 3$, the triangle-base edge $\{v_1, v_3\}$ belongs to $E(G_n)$, so $v_1$ can also
     belong to the dimer $\{v_1, v_3\}$ (forcing $v_2$ to be a monomer).
  2. When $v_1$ is paired with $v_2$, deleting $\{v_1, v_2\}$ leaves an unconstrained copy of
     $G_{n-2}$ (with $v_3$ free rather than forced to be a monomer), contributing $Z(G_{n-2})$
     matchings rather than $a_{n-1}$.
- **Compiling Lean counterexamples** (`Papers/arxiv_2609_12569/TriangularChain.lean`):
  - `Papers.arxiv_2609_12569.RotatingMemoryFib.exists_matching_triangularChainGraph_five_not_zero_one`: exhibits the
    matching $\{\{v_1, v_3\}\}$ (`{s(0, 2)}`) in `(triangularChainGraph 5).matchingFinsets`,
    where $v_1$ is neither a monomer nor matched to $v_2$.
  - `Papers.arxiv_2609_12569.RotatingMemoryFib.card_filter_zero_one_triangularChainGraph_five_ne`: proves that
    `#((triangularChainGraph 5).matchingFinsets.filter fun M ↦ s(0, 1) ∈ M) = 4`, whereas
    `anchoredTriangularCount 4 = 3`.
- **Formalized statement**: Partitioning matchings of $G_n$ ($n \ge 4$) at the left endpoint $v_1$
  gives the exact recurrence `Papers.arxiv_2609_12569.RotatingMemoryFib.hosoyaIndex_triangularChainGraph_left_decomp`:
  $$Z(G_n) = a_n + Z(G_{n-2}) + a_{n-2},$$
  while right-endpoint deletion at $v_n$ proves the remark's equality $Z(G_n) = 2 R_n^{(2)}$ for all
  $n \ge 2$ (`Papers.arxiv_2609_12569.RotatingMemoryFib.hosoyaIndex_triangularChainGraph`).

## Source & Attribution

- **Title**: *Rotating-Memory Fibonacci Numbers and Periodic Tilings*
- **Author(s)**: Walid Abdelaidoum, El-Mehdi Mehiri, Hacène Belbachir
- **Copyright**: Copyright © 2026 Walid Abdelaidoum, El-Mehdi Mehiri, Hacène Belbachir (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.12569 (`arXiv:2609.12569v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, lemma, proposition, theorem, corollary, numerical table, and remark
across Sections 2–7 of `main.tex` is formalized in Lean 4 on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`LinearRecurrence`, `Nat.smoothNumbers`,
`padicValNat`, `PowerSeries`, `LaurentSeries`, `Polynomial`, `Composition`, `CompositionAsSet`,
`SimpleGraph.matchingFinsets`, and `SimpleGraph.hosoyaIndex`). Section 8 consists solely of
concluding prose and three open problems (Section 8), which lie outside the scope
of proved results.

Two minor statement discrepancies discovered in Sections 5.4 and 6 during formalization are
documented with compiling Lean counterexamples and amended statements in
`## Formalization Notes`.

## Section-to-Module Mapping

| Source Section | Module | Main Formalized Content |
|:--- |:--- |:--- |
| Sections 2–3 | [Basic.lean](Papers/arxiv_2609_12569/Basic.lean) | Defining recurrence $R_n^{(k)}$, memory length $\ell_k(n) = 2 + (n \bmod k)$, small-period specializations ($k = 1, 2, 3$), Table 1 initial values ($k = 1, \dots, 5$), initial transient (Lemma 1), doubling away from resets (Lemma 2), reset ratio $3/2$ (Lemma 3), period collapse (Theorem 1), C-finite recurrence reduction, geometric residue-class subsequences (Corollary 1), $3$-smoothness (Corollary 2), and consecutive term ratios (Corollary 3). |
| Section 4.1 | [ClosedForms.lean](Papers/arxiv_2609_12569/ClosedForms.lean) | Explicit closed forms for $k = 2, 3$ (Proposition 1), exact $3$-adic and $2$-adic valuations and prime factorizations for $k \ge 4$ (Corollary 4), and complete-block sums (Proposition 2). |
| Section 4.2 | [GeneratingFunctions.lean](Papers/arxiv_2609_12569/GeneratingFunctions.lean) | Ordinary generating series $G_k(X)$, rational generating functions in `PowerSeries`, `LaurentSeries`, and analytically on $|z| < \rho_k^{-1}$ (Theorem 2, Corollary 5, Theorem 3), and linear factorization of $\chi_k(z) = z^k - c_k$ over $\mathbb{C}$. |
| Sections 4.2–4.3 | [Growth.lean](Papers/arxiv_2609_12569/Growth.lean) | Exponential growth rate $\rho_k = c_k^{1/k} = 2(3/4)^{1/k}$, root moduli $|\rho_k \zeta_k^j| = \rho_k$, eventual periodicity of $R_n^{(k)} / \rho_k^n$, exponential growth limit (Theorem 4), strict monotonicity and limit $\rho_k \to 2$ (Proposition 3), and cycle product of local ratios. |
| Sections 5.1–5.2 | [PeriodicTilings.lean](Papers/arxiv_2609_12569/PeriodicTilings.lean) | Shifted sequence $A_n^{(k)} = R_{n+1}^{(k)}$, endpoint-periodic RM-tilings $\mathcal{T}_n^{(k)}$ on `{1, ..., n}` (Definition 3), bijection with $k$-rotating compositions, enumeration $T_n^{(k)} = R_{n+1}^{(k)}$ (Theorem 5, Corollary 6), and $k = 1$ monomino–domino specialization. |
| Sections 5.3–5.5 | [PeriodCode.lean](Papers/arxiv_2609_12569/PeriodCode.lean) | Binary doubling bijection (Theorem 6), counterexamples and adjusted formulation for the ternary reset bijection (Proposition 4), and complete-period bijection $\mathcal{T}_{n+k}^{(k)} \simeq \mathcal{T}_n^{(k)} \times \mathrm{Fin}\,3 \times (\mathrm{Fin}\,(k-2) \to \mathrm{Fin}\,2)$ (Theorem 7). |
| Section 6 | [TriangularChain.lean](Papers/arxiv_2609_12569/TriangularChain.lean) | Triangular chain graph $G_n$, anchored monomer–dimer tilings $a_n = R_n^{(2)}$ (Theorem 8, Corollary 7), unconstrained Hosoya index $Z(G_n) = 2 R_n^{(2)}$ for $n \ge 2$, true left-endpoint decomposition, and $n = 5$ counterexamples to the left-endpoint sketch. |
| Section 7 | [DoubleHexagonStrip.lean](Papers/arxiv_2609_12569/DoubleHexagonStrip.lean) | Dual honeycomb lattice embedding of the double-hexagon strip graph, single/double-hexagon tilings $\mathcal{H}_n$, periodic recurrence for $H_n$ (Theorem 9), and identification $H_n = R_{n+1}^{(3)}$ (Corollary 8). |
| Section 7 | [PeriodThreeBijection.lean](Papers/arxiv_2609_12569/PeriodThreeBijection.lean) | Shifted bridge $H_n = A_n^{(3)}$ and explicit constructive bijection $\Phi_n : \mathcal{T}_n^{(3)} \simeq \mathcal{H}_n$ verified against the four-case tile replacement table (Theorem 10). |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2609_12569
```
