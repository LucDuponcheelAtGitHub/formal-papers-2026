# Local Antimagic (Total) Chromatic Numbers of Firecracker Graphs and Edge-Corona Product Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *The local antimagic (total) chromatic numbers of firecracker graphs and edge-corona product graphs* (`arXiv:2602.01562v1`). All results are proved completely without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All notes below refer strictly to the compiled source `Antimagic.tex` (`arXiv:2602.01562v1`). The formalization establishes every theorem, corollary, and example of the preprint intact; the items below record (1) verified boundary collisions in unadjusted or unswapped constructive labeling matrices together with compiling Lean counterexample witnesses, (2) minor domain qualifiers on introductory remarks, and (3) minor typographical slips in proof formulas and auxiliary tables repaired inside the constructive proofs.

---

### 1. Boundary Collisions in Labeling Matrix Constructions (with Compiling Counterexamples)

#### 1.1 Star edge-corona $S_k \diamond \overline{K_r}$ at $(k, r) = (1, 2)$ (Theorem 3.6, lines 903–908)
- **Note**: In Case 1 ($r$ even, $r/2$ odd) of Theorem 3.6, the labeling matrix $\boldsymbol{\mathcal{M}}_{2'}$ at $(k, r) = (1, 2)$ maps the five edges onto $[1, 5]$ via `paperStarEdgeCoronaBotLabeling 1 2`, assigning label $1$ to $c v_1$, labels $(2, 4)$ to the $c$-cross-edges, and labels $(5, 3)$ to the $v_1$-cross-edges. On adjacent vertices $c$ and $u_1^1$, the induced weights coincide: $\omega(c) = 1 + 2 + 4 = 7$ and $\omega(u_1^1) = 2 + 5 = 7$.
- **Compiling witness**: `Papers.arxiv_2602_01562.not_isLocalAntimagicLabeling_paperStarEdgeCoronaBot_one_two` (`Papers/arxiv_2602_01562/EdgeCoronaEmpty.lean`) certifies that `paperStarEdgeCoronaBotLabeling 1 2` is a bijective $[1, 5]$ edge labeling of $S_1 \diamond \overline{K_2}$ that fails `IsLocalAntimagicLabeling` at edge $c u_1^1$.
- **Resolution**: At $(k, r) = (1, 2)$, swapping the two cross-edge labels at $j = 2$ (setting $\boldsymbol{b}'_2 = (3)$, $\boldsymbol{A}'_1 = (4)$) keeps the $[1, 5]$ bijection and realizes distinct weights $\omega(c) = 6$, $\omega(v_1) = 10$, $\omega(u_1^1) = \omega(u_1^2) = 7$. Hence $\chi_{\mathrm{la}}(S_k \diamond \overline{K_r}) = 3$ holds unconditionally for all $1 \le k$ and $1 \le r$.

#### 1.2 Double-star edge-corona $S_{k_1, k_2} \diamond \overline{K_r}$ at $r = 1$ under $k_1 \le k_2$ (Theorem 3.7, lines 838 and 990–1006)
- **Note**: Section 3.1.1 introduces the double star $S_{k_1, k_2}$ with $k_1 \le k_2$. Under that ordering at $r = 1$, the odd-$r$ matrix $\boldsymbol{\mathcal{M}}_1$ (`paperDoubleStarEdgeCoronaBotLabeling k₁ k₂ 1`) can suffer adjacent weight collisions involving center $c_1$:
  - At $(k_1, k_2, r) = (1, 3, 1)$, $\omega(c_1) = 16 = \omega(v_1)$ across the adjacent edge $c_1 v_1$.
  - At $(k_1, k_2, r) = (2, 8, 1)$, $\omega(c_1) = 45 = \omega(u_1^1)$ across the adjacent edge $c_1 u_1^1$.
- **Compiling witnesses**:
  - `Papers.arxiv_2602_01562.not_isLocalAntimagicLabeling_paperDoubleStarEdgeCoronaBot_one_three_one` (`Papers/arxiv_2602_01562/EdgeCoronaEmpty.lean`)
  - `Papers.arxiv_2602_01562.not_isLocalAntimagicLabeling_paperDoubleStarEdgeCoronaBot_two_eight_one` (`Papers/arxiv_2602_01562/EdgeCoronaEmpty.lean`)
- **Resolution**: Reorienting via `doubleStarCommIso` so that $k_2 \le k_1$ when $r = 1$ (and $k_1 \le k_2$ when $2 \le r$) eliminates all adjacent weight collisions, establishing $3 \le \chi_{\mathrm{la}}(S_{k_1, k_2} \diamond \overline{K_r}) \le 4$ for all $1 \le k_1, k_2, r$ (proved for $r = 1$ using the quadratic identity $(2k_2 - d + 2)^2 - 5d^2 = 2$ modulo $5$, where $d = k_1 - k_2$).

#### 1.3 Double-star edge-corona $S_{k_1, k_2} \diamond r K_2$ at even $r$ under $k_1 \le k_2$ (Theorem 3.9, lines 838 and 1280–1333)
- **Note**: Under $k_1 \le k_2$ for even $r$, the unswapped matrix $\boldsymbol{\mathcal{M}}_2^{Dsrk}$ (`paperDoubleStarEdgeCoronaMatchingLabeling`) can experience a weight collision between $c_1$ and the leaf weight $w_v$. Specifically, at $(k_1, k_2, r) = (1, 19, 4)$ ($m = 21$), both $c_1$ and every leaf $v_i$ receive weight $1998$.
- **Compiling witness**: `Papers.arxiv_2602_01562.not_isLocalAntimagicLabeling_paperDoubleStarEdgeCoronaMatching_one_nineteen_four` (`Papers/arxiv_2602_01562/EdgeCoronaMatching.lean`) proves that `paperDoubleStarEdgeCoronaMatchingLabeling 1 19 4` is a bijective $[1, 441]$ edge labeling of $S_{1, 19} \diamond 4 K_2$ with $\omega(c_1) = 1998 = \omega(v_1)$, giving a counterexample to `IsLocalAntimagicLabeling`.
- **Resolution**: Reorienting via `doubleStarCommIso` so that $k_2 = 1$ when $\min(k_1, k_2) = 1$ (and $k_1 \le k_2$ when $2 \le k_1, k_2$) ensures all five weight classes are pairwise distinct for every $1 \le k_1, k_2, r$, preserving $4 \le \chi_{\mathrm{la}}(S_{k_1, k_2} \diamond r K_2) \le 5$.

---

### 2. Domain Qualifiers on Introductory and Baseline Remarks

- **Corona $P_n \circ \overline{K_1}$ (line 139)**: The introductory remark quotes $\chi_{\mathrm{la}}(P_n \circ \overline{K_1}) = n + 2$ from [Arumugam et al., 2022] without noting $n \ge 3$. For $n = 1$, $F_{1, 1} \cong K_2$ has no local antimagic labeling ($\chi_{\mathrm{la}}(K_2) = \infty$, see `localAntimagicChromaticNumber_pathGraph_two` in `PaperLib.Combinatorics.SimpleGraph.LocalAntimagic`), and for $n = 2$, $F_{2, 1} \cong P_4$ satisfies $\chi_{\mathrm{la}}(P_4) = 3 \ne 4$.
- **Star baseline $S_k$ (line 851)**: The baseline identity $\chi_{\mathrm{la}}(S_k) = k + 1$ holds for $k \ge 2$ (for $k = 1$, $S_1 \cong K_2$ has $\chi_{\mathrm{la}}(S_1) = \infty$); formalized with `(hk : 2 ≤ k)` in `localAntimagicChromaticNumber_starGraph_eq`.

---

### 3. Typographical Slips Amended in Proof Formulas and Appendices

None of the typographical slips below affect any theorem statement; each was corrected inside the constructive proofs while checking consistency with the figures and weight computations in the preprint.

- **Theorem 3.1 ($F_{n, k}$, `FirecrackerLa.lean`)**:
  - Line 262 ($n = 2$, $k \ge 3$ odd): $f(u_2 v_{2, 1}) = 6$ should read $f(u_2 v_{2, 3}) = 6$ (consistent with `Figure4.eps`).
  - Line 304 ($n = 4$, $k \ge 3$ odd): the exceptional spine label $(3n - 2)/2 = 5$ gives $\omega(v_{2, 1}) = 11$ rather than $4n - 7 = 9$, which still lies in $[2n, 4n - 1] = [8, 15]$ and differs from adjacent spine weights $\omega(v_{1, 1}) = 8$ and $\omega(v_{3, 1}) = 9$.
  - Line 359 ($n = 3$, $k \ge 4$ even): $f(u_3 v_{3, 2}) = 12$ should read $f(u_3 v_{3, 4}) = 12$.
  - Line 457 ($n \ge 6$ even, $k \ge 2$ even, $3 \le j \le k$ even): $jn + n + 1 - i$ should read $(j + 1)n + 1 - 2i$ (matching line 390 so odd labels complement the even labels $jn - 2 + 2i$).
- **Theorem 3.3 ($F_{n, 1}$, `FirecrackerLat.lean`)**:
  - Lines 500, 502, 506, 515 ($n \ge 5$ odd): line 500 prints $(i + 1)/2$ instead of $i/2$ for even spine edges $1 \le i < n - 1$; line 502 prints $g(v_{i, 1} v_{i+1, 1})$ instead of $g(u_i v_{i, 1})$; line 506 prints $(5n - 2 - i)/2$ instead of $(5n - 1 - i)/2$ for $i = n - 3, n - 1$; line 515 prints $g(u_1) = n + 1$ (colliding with $g(u_1 v_{1, 1}) = n + 1$) instead of $g(u_1) = 4n - 2$.
  - Lines 538–564 ($n \ge 6$ even): at $n = 6$, the case $i = n - 5$ coincides with $i = 1$; this base case is proved via an explicit bijective total labeling onto $[1, 23]$ realizing weights $\{29, 30\}$. For $n \ge 8$ even, line 545 has left-hand side $g(u_i v_{i, 1})$ with odd branch $1 \le i \le n - 3$ ($i \ne n - 5$) and even branch $2 < i \le n$; line 554 excludes $i = n - 5$ from the odd branch of $g(v_{i, 1})$; and line 560 includes $i = 1$ (`3n + 1`) in the odd branch of $g(u_i)$.
- **Theorem 3.5 ($F_{n, k}$, `FirecrackerLat.lean`)**:
  - Lines 642–643 ($n = 3$, $k$ even): the labels $3k$ and $6k + 3$ belong to vertices $g(v_{3, 1})$ and $g(v_{3, 2})$ rather than edges $g(u_3 v_{3, 1})$ and $g(u_3 v_{3, 2})$.
  - Line 718 ($n \ge 4$ even, $k$ even, $1 < i \le n - 2$ odd): $nk - 1 + (3n - i)/2$ is non-integer for odd $i$ and should read $nk - 1 + (3n + 1 - i)/2$, yielding $\omega_t(v_{i, 1}) = 2nk + 3n - 1$ as stated on line 731.
  - Line 735 ($n \ge 4$ even, $k$ even): prints $\omega_t(u_i) = \frac{nk^2 + 4nk + 5n - k}{2} + 2nk + 2n$ with a spurious trailing $+ 2nk + 2n$; summing lines 621–627 and 700–714 gives $\omega_t(u_i) = \frac{nk^2 + 4nk + 5n - k}{2}$.
- **Theorems 3.6–3.9 & Examples 3.1, 3.4 / Appendix C (`EdgeCoronaEmpty.lean`, `EdgeCoronaMatching.lean`)**:
  - Theorem 3.6 (line 894): the odd-$r$ center weight of $\boldsymbol{\mathcal{M}}_1$ is $((2r^2 + r + 1)k^2 + (r + 1)k)/2$ (printed as $k^2 r^2 + (k^2 + 1)(r + 1)/2$).
  - Example 3.1 (line 956): after establishing $\chi_{\mathrm{la}}(S_3 \diamond \overline{K_6}) \ge 3$ (line 937) and exhibiting a 3-color labeling, line 956 prints $\chi_{\mathrm{la}}(S_3 \diamond \overline{K_6}) \ge 3$ rather than $\chi_{\mathrm{la}}(S_3 \diamond \overline{K_6}) \le 3$.
  - Theorem 3.7 (line 1001): the second $k$ inside the bracket of $\omega(c_1)$ is $k_1$.
  - Theorem 3.8 (line 1113): the odd-$r$ leaf weight of $\boldsymbol{\mathcal{M}}_1^{srk}$ is $(r(11rk + 4k + 1) + k + 1)/2$ (agreeing with line 1272 and Example 3.3's $\omega(v_i) = 1039$ on line 1190).
  - Theorem 3.9 (lines 1270–1271, 1294, 1304): for odd $r$, the true center weights are $(k_1 + 1) T$ and $W_v + k_2 T$ where $T = ((5r^2 + 4r + 1)t + 3r + 1)/2$ and $W_v = (r(11rt + 4t + 1) + t + 1)/2$ (still pairwise distinct across all $1 \le k_1, k_2$ and odd $r \ge 1$); for even $r$, lines 1294 and 1304 omit the prime accents on $\boldsymbol{B}_{r+1}'$ and $\boldsymbol{a}_r'^3$ (present in Appendix C line 1577).
  - Example 3.4 & Appendix C (lines 1354–1356, 1563, 1583–1586): Appendix C swaps the labels of the diagonal blocks $\boldsymbol{A}_6$ and $\boldsymbol{A}_5'$, and lines 1354–1356 print $\omega(u_i^{j1}) = 345$ (instead of $7 \cdot 6 \cdot 8 + 3 \cdot 8 + 1 = 361$) and index range $1 \le i \le 7$ (instead of $1 \le i \le k_1 + k_2 + 1 = 8$).

## Source & Attribution

- **Title**: *The local antimagic (total) chromatic numbers of firecracker graphs and edge-corona product graphs*
- **Author(s)**: Xue Yang, Hong Bian, Xueliang Li, Zhixia Yang, Haizheng Yu
- **Copyright**: Copyright © 2026 Xue Yang, Hong Bian, Xueliang Li, Zhixia Yang, Haizheng Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.01562 (`arXiv:2602.01562v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Canonical Mathematical Carriers

- **Axiom profile**: Every theorem across the paper modules and supporting shared graph-theory modules depends strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Canonical carriers reused**:
  - `SimpleGraph`, `SimpleGraph.chromaticNumber`, `SimpleGraph.starGraph`, `SimpleGraph.pathGraph`, and `SimpleGraph.IsTree` from `Mathlib`.
  - `SimpleGraph.IsLeaf`, `SimpleGraph.leafSet`, `SimpleGraph.doubleStar`, `doubleStarCommIso`, and `SimpleGraph.corona` from `PaperLib.Combinatorics.Caterpillar.Basic`.
  - `SimpleGraph.sigmaGraph` (for $r K_2$) from `PaperLib.Combinatorics.Domination.Product`.
  - `SimpleGraph.join` (for $G \vee K_1$) from `PaperLib.Combinatorics.StructuralDecomposition.Modular`.
  - `SimpleGraph.IsBijectiveEdgeLabeling`, `SimpleGraph.inducedWeight`, `SimpleGraph.IsLocalAntimagicLabeling`, and `SimpleGraph.localAntimagicChromaticNumber` from `PaperLib.Combinatorics.SimpleGraph.LocalAntimagic`.
  - `SimpleGraph.edgeCorona` and lower-bound lemmas ($3 \le \chi_{\mathrm{la}}$ and $4 \le \chi_{\mathrm{la}}$) from `PaperLib.Combinatorics.SimpleGraph.EdgeCorona`.
  - `SimpleGraph.inducedTotalWeight`, `SimpleGraph.IsLocalAntimagicTotalLabeling`, `SimpleGraph.localAntimagicTotalChromaticNumber`, and the $G \vee K_1$ bridge from `PaperLib.Combinatorics.SimpleGraph.LocalAntimagicTotal`.
- **Standing parameter conventions**: Positive graph/product parameters ($1 \le n, k, k_1, k_2, r$) and nonempty edge sets ($E(G) \ne \emptyset$) are stated explicitly where required mathematically. See `## Formalization Notes` for boundary collision witnesses in unadjusted labeling matrices and minor typographical repairs in proof displays.

## Module & Theorem Map

All paper declarations live inside `namespace Papers.arxiv_2602_01562`.

| Paper reference (`Antimagic.tex`) | Lean module | Main declaration(s) | Summary |
|:--- |:--- |:--- |:--- |
| §2 (`L100`, `L138–139`, `L466`) | `FirecrackerDefs` | `firecrackerGraph`, `isTree_firecrackerGraph`, `chromaticNumber_firecrackerGraph`, `ncard_leafSet_firecrackerGraph`, `ncard_edgeSet_firecrackerGraph`, `firecrackerGraphOneIsoStarGraph`, `firecrackerGraphOneRightIsoCorona` | Definition and structural API for $F_{n, k}$ |
| Lemma 2.1 (`L125–126`) | `FirecrackerLa` | `tree_leafSet_ncard_add_one_le_localAntimagicChromaticNumber`, `tree_leaf_add_one_le_localAntimagicChromaticNumber` | $\ell(T) + 1 \le \chi_{\mathrm{la}}(T)$ for finite trees |
| §3.1 star remark (`L138`) | `FirecrackerLa` | `localAntimagicChromaticNumber_firecrackerGraph_one_left` | $\chi_{\mathrm{la}}(F_{1, k}) = k + 1$ ($2 \le k$) |
| Theorem 3.1 (`L141–464`) | `FirecrackerLa` | `isLocalAntimagic_firecrackerGraph`, `localAntimagicChromaticNumber_firecrackerGraph` | $\chi_{\mathrm{la}}(F_{n, k}) = nk - n + 1$ ($2 \le n, 2 \le k$) |
| Theorem 3.2 (`L468–475`, `L576`) | `FirecrackerLat` | `two_le_localAntimagicTotalChromaticNumber_firecrackerGraph`, `two_le_localAntimagicTotalChromaticNumber_firecrackerGraph'`, `localAntimagicTotalChromaticNumber_firecrackerGraph_one_left` | $\chi(F_{n, k}) = 2 \le \chi_{\mathrm{lat}}(F_{n, k})$ ($1 \le n, 1 \le k$) and $\chi_{\mathrm{lat}}(F_{1, k}) = 2$ |
| Theorem 3.3 (`L476–568`) | `FirecrackerLat` | `localAntimagicTotalChromaticNumber_firecrackerGraph_one_right` | $\chi_{\mathrm{lat}}(F_{n, 1}) = 2$ ($3 \le n$) |
| Corollary 3.1 (`L572–574`) | `FirecrackerLat` | `localAntimagicChromaticNumber_join_firecrackerGraph_one_right` | $\chi_{\mathrm{la}}(F_{n, 1} \vee K_1) = 3$ ($3 \le n$) |
| Theorem 3.4 (`L578–602`) | `FirecrackerLat` | `localAntimagicTotalChromaticNumber_firecrackerGraph_two_left_bounds` | $2 \le \chi_{\mathrm{lat}}(F_{2, k}) \le 3$ ($3 \le k$) |
| Theorem 3.5 (`L604–826`) | `FirecrackerLat` | `localAntimagicTotalChromaticNumber_firecrackerGraph_bounds` | $2 \le \chi_{\mathrm{lat}}(F_{n, k}) \le 3$ ($3 \le n, 2 \le k$) |
| §3.1.1 baseline (`L836–852`) | `EdgeCoronaEmpty` | `natCard_vertex_starGraph_edgeCorona_bot`, `ncard_edgeSet_starGraph_edgeCorona_bot`, `localAntimagicChromaticNumber_starGraph_eq`, `natCard_vertex_doubleStar_edgeCorona_bot`, `ncard_edgeSet_doubleStar_edgeCorona_bot` | Order, size, and $\chi_{\mathrm{la}}(S_k) = k + 1$ ($2 \le k$) |
| Theorem 3.6 (`L866–931`) | `EdgeCoronaEmpty` | `paperStarEdgeCoronaBotLabeling`, `localAntimagicChromaticNumber_starGraph_edgeCorona_bot` | $\chi_{\mathrm{la}}(S_k \diamond \overline{K_r}) = 3$ ($1 \le k, 1 \le r$) |
| Example 3.1 (`L933–956`) | `EdgeCoronaEmpty` | `localAntimagicChromaticNumber_starGraph_three_edgeCorona_bot_six` | $\chi_{\mathrm{la}}(S_3 \diamond \overline{K_6}) = 3$ (weights $\{363, 141, 43\}$) |
| Theorem 3.7 (`L971–1021`) | `EdgeCoronaEmpty` | `paperDoubleStarEdgeCoronaBotLabeling`, `localAntimagicChromaticNumber_doubleStar_edgeCorona_bot_bounds` | $3 \le \chi_{\mathrm{la}}(S_{k_1, k_2} \diamond \overline{K_r}) \le 4$ ($1 \le k_1, k_2, r$) |
| Example 3.2 & App. A (`L1023–1043`, `L1375–1439`) | `EdgeCoronaEmpty` | `localAntimagicChromaticNumber_doubleStar_four_five_edgeCorona_bot_four` | $3 \le \chi_{\mathrm{la}}(S_{4, 5} \diamond \overline{K_4}) \le 4$ (weights $\{890, 1172, 232, 101\}$) |
| §3.1.2 lower bound (`L1047–1048`) | `EdgeCoronaMatching` | `four_le_chromaticNumber_edgeCorona_matching`, `four_le_localAntimagicChromaticNumber_edgeCorona_matching` | $4 \le \chi(G \diamond r K_2) \le \chi_{\mathrm{la}}(G \diamond r K_2)$ |
| Theorem 3.8 (`L1058–1171`) | `EdgeCoronaMatching` | `paperStarEdgeCoronaMatchingLabeling`, `localAntimagicChromaticNumber_starGraph_edgeCorona_matching`, `localAntimagicChromaticNumber_starGraph_edgeCorona_top_fin_two` | $\chi_{\mathrm{la}}(S_k \diamond r K_2) = 4$ ($1 \le k, 1 \le r$) and $S_k \diamond K_2$ |
| Example 3.3 & App. B (`L1173–1195`, `L1440–1511`) | `EdgeCoronaMatching` | `isLocalAntimagicLabeling_paperStar_seven_five`, `localAntimagicChromaticNumber_starGraph_seven_edgeCorona_matching_five` | $\chi_{\mathrm{la}}(S_7 \diamond 5 K_2) = 4$ (weights $\{3633, 1039, 267, 373\}$) |
| Theorem 3.9 (`L1200–1334`) | `EdgeCoronaMatching` | `paperDoubleStarEdgeCoronaMatchingLabeling`, `localAntimagicChromaticNumber_doubleStar_edgeCorona_matching_bounds`, `localAntimagicChromaticNumber_doubleStar_edgeCorona_top_fin_two_bounds` | $4 \le \chi_{\mathrm{la}}(S_{k_1, k_2} \diamond r K_2) \le 5$ ($1 \le k_1, k_2, r$) and $S_{k_1, k_2} \diamond K_2$ |
| Example 3.4 & App. C (`L1336–1360`, `L1513–1676`) | `EdgeCoronaMatching` | `isLocalAntimagicLabeling_paperDoubleStar_three_four_six`, `localAntimagicChromaticNumber_doubleStar_three_four_edgeCorona_matching_six` | $4 \le \chi_{\mathrm{la}}(S_{3, 4} \diamond 6 K_2) \le 5$ (weights $\{3316, 5088, 1676, 361, 506\}$) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2602_01562
lake exe axioms --module Papers.arxiv_2602_01562
```
