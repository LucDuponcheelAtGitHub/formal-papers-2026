# Data Protection in Function-Correcting Symbol-Pair Codes: Redundancy Bounds and Protection Profiles

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Anamika Singh and Abhay Kumar Singh, *"Data Protection in Function-Correcting Symbol-Pair Codes: Redundancy Bounds and Protection Profiles"* (`arXiv:2609.10989v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2609_10989`.

## Scope

Every formalizable compiled definition, construction, example, lemma, proposition, theorem, and corollary in Sections 2–7 of `arXiv:2609.10989v1` is formalized and proved under standard Lean axioms with no external megatheorems, open-conjecture assumptions, or `sorry`s. Five compiled statements in `arXiv:2609.10989v1` require additional hypotheses or adjusted bounds; each is documented in `## Formalization Notes` together with a compiling Lean counterexample on genuine coding-theoretic carriers and a proved amended theorem.

## Module Structure

| Paper Section | Lean Module | Contents |
|:--- |:--- |:--- |
| §2 Preliminaries | `Papers/arxiv-2609.10989/Preliminaries.lean` | Symbol-pair metric bridged to `TauCeti.bSymbolDist 2`, `TauCeti.bSymbolWeight 2`, and `TauCeti.bSymbolMinDist 2`; error detection and unique decoding; concatenation inequalities and junction lemma; systematic encodings, FCSPC, FCC, PDRMs, $D_p$-codes, minimal lengths $N_p(D)$, $N_p(M, D)$, $N_H(M, D)$; Cayley graph connectivity, coset components, and Hamming $\alpha$-distance graphs. |
| §3 FCSPC-DP & Redundancy Bounds | `Papers/arxiv-2609.10989/RedundancyBounds.lean` | Data and function minimum distances ($d_p, d_H, d_p^f, d_H^f$); Cassuto–Blaum distance bounds; FCSPC-DP and FCC-DP optimal redundancies ($r_p^f, r_H^f$); binary OR and least-frequent-bit examples; Hamming–pair redundancy transfers (including repaired `prop:hamming_symbol_red_up` and counterexample); J-PDMs and sandwich theorem (`thm:jpdm-sandwich`) with the $d_f - 3$ lower bound. |
| §4 Two-Step Construction & Pair-Separation | `Papers/arxiv-2609.10989/TwoStepAndSeparation.lean` | Two-step encoding construction (`construction-2-step`); CPDRMs and coded function pair-distance matrices; repaired two-step redundancy bound (`cor:two-step-redundancy` and counterexample); pair-separation constant $\delta_p(f)$, binary Hamming weight example, redundancy collapse (`prop:dd-sep-equality`), and matrix collapse (`prop:pair-jdrm-equals-pdrm`); coded DRM bounds (`thm:pair-matrix-two-step`, `thm:coded-drm-bound`, `cor:coded-drm-hamming`) and repaired Hamming-assisted two-step bound (`cor:two-step-hamming` and counterexample). |
| §5.1–§5.2 $\alpha$-Pair-Distance Graphs & Profiles | `Papers/arxiv-2609.10989/AlphaDistanceGraph.lean` | $\alpha$-pair-distance graph $G_p^\alpha(C)$, strictness nonexistence and component-partition existence theorems (`thm:alpha-connected-nonexistence`, `thm:alpha-components-nonexistence`, `thm:pair-existence`); Cayley graph isomorphism (`lem:cayley-pair`), coset decomposition (`cor:cosets-pair`), pair and Hamming generation profiles $\gamma_C^p$, $\gamma_C^H$ and disconnection thresholds $\alpha_p^*(C)$, $\alpha_H^*(C)$; ternary $[4, 2, 3]_3$ and binary $[10, 3, 3]_2$ examples. |
| §5.3–§5.4 Tradeoff, Strictness Transfer & Quotient Bounds | `Papers/arxiv-2609.10989/StrictnessAndQuotient.lean` | Complete strictness tradeoff theorem (`thm:pair-tradeoff`); Hamming–pair profile comparisons (`prop:gamma-ham-pair`), threshold sandwich with lower and upper sharpness witnesses (`cor:threshold-sandwich`), strictness transfer (`cor:strictness-transfer`); nested subcode equivalence and repaired upper bound (`prop:nested` and counterexample); repaired quotient lower bounds (`thm:quotient-bound` and counterexample). |
| §6 Specific Function Classes | `Papers/arxiv-2609.10989/SpecialClasses.lean` | Function pair-balls, $(\lambda, \rho)$-pair-bounded and $\rho$-pair-locally binary functions, pair-separating colourings (`lem:contig-block-cond`, `lem:binary-colouring`); redundancy bounds (`the:locally-red-boun`, `cor:binary-generic`, `lem:junction`, `lem:pair-locally-binary-fcspcdp`); asymptotic Gilbert-type bound (`lem:nh-asymptotic`, `cor:locally-asymptotic`); symbol-pair weight image and redundancy bound (`lem:pair-weight-fcc`). |
| §7 Classical Bounds | `Papers/arxiv-2609.10989/ClassicalBounds.lean` | Irregular $b$-symbol and symbol-pair Plotkin bounds (`lem:plotkin-b`, `lem:plotkin-qary`, `cor:plotkin-jpdm`); preimage-profile Plotkin bounds for FCSPC-DP and plain FCSPC (`thm:plotkin`, `cor:plotkin-fcspc`); sphere-packing bounds for plain FCSPC, FCSPC-DP, and explicit ball volumes (`thm:sphere-pack-fcspc`, `thm:sphere-pack-dp`, `cor:sphere-pack-explicit`). |
| Top-level export | `Papers/arxiv-2609.10989.lean` | Umbrella module importing all seven leaf modules. |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2609_10989'
lake exe axioms --module 'Papers.arxiv_2609_10989'
```

## Formalization Notes

The following discrepancies were identified in the compiled text of `arXiv:2609.10989v1` (*Data Protection in Function-Correcting Symbol-Pair Codes: Redundancy Bounds and Protection Profiles*, Anamika Singh and Abhay Kumar Singh). Each entry cites the exact compiled location, states a compiling Lean counterexample on genuine coding-theoretic objects satisfying the paper's standing assumptions, and records the amended theorem proved in the formalization.

### 1. Proposition 3 (Section 3, `main.tex:985-991`, `arXiv:2609.10989v1`)

- **Compiled statement**: Sentence 1 assumes an $(f : d_d, d_f)_H$-FCC of length $n = k + r$ with $d_f < n$ and proves that it is an $(f : d_d + 1, d_f + 1)_p$-FCSPC. Sentence 2 then concludes unconditionally that
  $$r_p^f(k, d_d + 1, d_f + 1) \le r_H^f(k, d_d, d_f),$$
  while the proof (`main.tex:1014`) implicitly assumes $d_f < k + r_H^f(k, d_d, d_f)$ for an optimal Hamming code $C_f^*$.
- **Note**: When an optimal $(f : d_d, d_f)_H$-FCC has length $k + r_H^f(k, d_d, d_f) = d_f$, the strict length condition $d_f < n^*$ fails and the symbol-pair distance cannot exceed the block length $n^* = d_f < d_f + 1$.
- **Counterexample**: `Papers.arxiv_2609_10989.counterexample_prop_hamming_symbol_red_up` (`Papers/arxiv-2609.10989/RedundancyBounds.lean`). Taking $q = 2$, $k = 1$, $f = \mathrm{id}$, and $d_d = d_f = 2$, the repetition code $x \mapsto (x, x)$ gives $r_H^f(1, 2, 2) = 1$ (block length $2 = d_f$), whereas any $(f : 3, 3)_p$-FCSPC requires block length at least $3$, giving $r_p^f(1, 3, 3) = 2 > 1$.
- **Formalized statement**: `Papers.arxiv_2609_10989.optRedundancyPair_succ_le_optRedundancyHamming` proves $r_p^f(k, d_d + 1, d_f + 1) \le r_H^f(k, d_d, d_f)$ under $d_d \le d_f$ and $d_f < k + r_H^f(k, d_d, d_f)$.

### 2. Proposition 5 (Section 4, `main.tex:1512-1518`, `arXiv:2609.10989v1`)

- **Compiled statement**: For an arbitrary linear $[n, k, d_d]_q$ symbol-pair code $C$ with generator matrix $G$ and $c_x = x G$,
  $$r_p^f(k, d_d, d_f) \le (n - k) + N_p\bigl(\boldsymbol{D}_{C,f}^{(2)}(d_f; x_1, \dots, x_{q^k})\bigr).$$
- **Note**: The statement omits the requirement that $C$ be systematic (which is assumed in the caption of Figure 1 and in Theorem 2). Without systematicity of $c_x = x G$, the two-step codeword $C_f(x) = (c_x, p_x)$ is not a systematic encoding of $x$ under Definition 13 (FCSPC-DP), and the non-systematic code can separate distinct function values more cheaply than any systematic code.
- **Counterexample**: `Papers.arxiv_2609_10989.counterexample_cor_two_step_redundancy` (`Papers/arxiv-2609.10989/TwoStepAndSeparation.lean`). Taking $q = 2$, $k = 4$, $n = 6$, $d_d = 2$, $d_f = 6$, $f(x) = x_0$, and the non-systematic linear code $c(x) = (x_0, x_1, x_0, x_2, x_0, x_3)$ (which is linear, injective, and has $d_p(C) = 2$), every cross-class pair already has $d_p(c(x), c(y)) = 6$, so $(n - k) + N_p(\boldsymbol{D}_{C,f}^{(2)}(6; u)) \le 2 + 1 = 3$, whereas any systematic $(f : 2, 6)_p$-FCSPC-DP satisfies $r_p^f(4, 2, 6) \ge 4$ (comparing $x = (0,0,0,0)$ and $y = (1,0,0,0)$, whose systematic prefix shares two identical adjacent pairs).
- **Amended statements**: `Papers.arxiv_2609_10989.twoStep_redundancy_bound` and `Papers.arxiv_2609_10989.twoStep_redundancy_bound_linear` establish the bound when the Step 1 encoding is systematic.

### 3. Corollary 4 (Section 4, `main.tex:1784-1790`, `arXiv:2609.10989v1`)

- **Compiled statement**: Under the hypotheses of Corollary 3 ($C$ an $[n, k, d_d]_p$ code, $d_f > d_d$, $M > q$), the two-step construction is stated to give
  $$r_p^f(k, 2 t_d + 1, 2 t_f + 1) \le (n - k) + N_H\bigl(M, 2(t_f - t_d) - 1\bigr).$$
- **Note**: In addition to inheriting the omitted systematicity and domain-covering assumptions from Proposition 5 (allowing $M < q^k$), the Hamming distance parameter is written as $2(t_f - t_d) - 1$ rather than $d_f - d_d = (2 t_f + 1) - (2 t_d + 1) = 2(t_f - t_d)$ from Corollary 3.
- **Counterexample**: `Papers.arxiv_2609_10989.counterexample_cor_two_step_hamming` (`Papers/arxiv-2609.10989/TwoStepAndSeparation.lean`). Taking $q = 2$, $k = 5$, $n = 6$, $t_d = 1$ ($d_d = 3$), $t_f = 2$ ($d_f = 5$), $M = 3 > 2$, $f = \mathrm{id}$, and the systematic linear $[6, 5, 3]_p$ single-parity-check code $c(x) = (x_0, \dots, x_4, x_0 + \dots + x_4)$, we have $(6 - 5) + N_H(3, 1) = 1 + 2 = 3$, whereas the sphere-packing bound for radius-$2$ symbol-pair balls implies $r_p^{\mathrm{id}}(5, 3, 5) \ge 4$.
- **Amended statements**: `Papers.arxiv_2609_10989.twoStep_hamming_redundancy_bound` (for a systematic Step 1 code and a surjective domain enumeration of size $M > q$) and `Papers.arxiv_2609_10989.twoStep_hamming_redundancy_bound_pow` (for $M = q^k$ with $k \ge 2$) prove the bound with Hamming distance parameter $2(t_f - t_d)$.

### 4. Proposition 9 (Section 5, `main.tex:2229-2240`, `arXiv:2609.10989v1`)

- **Compiled statement**: After establishing the equivalence between a linear $[n, k]_q$ code $C$ serving as a strict $(f : d_d, d_f)_p$-FCSPC for *some* non-constant $f$ and the existence of a proper subcode $H \subsetneq C$ with $d_p(C) \ge d_d$ and $w_p(c) \ge d_f$ for all $c \in C \setminus H$, the displayed inequality at `main.tex:2238` asserts for a given function $f$ that
  $$r_p^f(k, d_d, d_f) \le \min\{\, n - k : \exists\, H \subseteq C \subseteq \mathbb{F}_q^n \text{ as above with } \dim C = k \,\}.$$
- **Note**: The existence of a nested pair $H \subsetneq C$ guarantees only that $C$ serves for *some* admissible function constant on cosets of $H$ (via a bijection $\mathbb{F}_q^k \to C$), not for an arbitrary prescribed function $f$ under a systematic encoding. Even when $C$ itself serves as a non-systematic strict $(f : d_d, d_f)_p$-FCSPC for $f$ (with every fibre size divisible by $|H|$), if $f$'s fibres are incompatible with any systematic encoding of $C$, $r_p^f(k, d_d, d_f)$ can strictly exceed $n - k$.
- **Counterexample**: `Papers.arxiv_2609_10989.counterexample_prop_nested` (`Papers/arxiv-2609.10989/StrictnessAndQuotient.lean`). Taking $q = 2$, $k = 3$, $n = 6$, $d_d = 2$, $d_f = 6$, the systematic linear $[6, 3, 2]_p$ code $C$ encoded by $c(x) = (x_0, x_1, x_2, x_1, 0, x_1)$, the proper subcode $H = \{c(x) : x_1 = 0\} \subsetneq C$ (satisfying $w_p(v) = 6$ for every $v \in C \setminus H$), and $f(x) = x_0$, we have that $C$ serves as a non-systematic strict $(f : 2, 6)_p$-FCSPC (via swapping $x_0$ and $x_1$) with $n - k = 3$, whereas $r_p^f(3, 2, 6) \ge 4$ (comparing $x_1 = (0, 0, 0)$ and $x_2 = (1, 0, 0)$, whose systematic prefix shares the adjacent pair $(x_1, x_2) = (0, 0)$).
- **Formalized statement**: `Papers.arxiv_2609_10989.optRedundancyPair_le_sub_of_systematic_subcode` proves $r_p^f(k, d_d, d_f) \le n - k$ when $C$ admits a systematic encoding $c$ such that $f$ is constant on $\{x : c(x) \in H\}$-cosets (while `pairGenSpan_subcode_of_servesAsPairFCSPC` and `servesAsPairFCSPC_iff_exists_subcode` prove the full equivalence and explicit witness $H = \langle S_{d_f - 1}^p \rangle$ of Sentences 1–2 unchanged).

### 5. Theorem 8 (Section 5, `main.tex:2247-2253`, `arXiv:2609.10989v1`)

- **Compiled statement**: For a linear $[n, k]_p$ code $C$ serving as a strict $(f : d_d, d_f)_p$-FCSPC with $\gamma = \gamma_C^p(d_f - 1)$,
  $$r_p^f(k, d_d, d_f) \ge \max\bigl\{N_p(q^k, d_d),\ N_p(q^{k - \gamma}, d_f)\bigr\} - k.$$
- **Note**: The proof (`main.tex:2255-2257`) extracts a code of size $q^{k - \gamma}$ and minimum pair-distance at least $d_f$ inside the given linear code $C$, which shows $n \ge \max\{N_p(q^k, d_d), N_p(q^{k - \gamma}, d_f)\}$ and therefore bounds the redundancy $n - k$ of $C$. When $|\mathrm{Im}(f)| < q^{k - \gamma}$, an optimal (possibly nonlinear) $(f : d_d, d_f)_p$-FCSPC-DP need not separate $q^{k - \gamma}$ cosets, so $r_p^f(k, d_d, d_f)$ can be strictly smaller than $N_p(q^{k - \gamma}, d_f) - k$, even when $d_p(C) = d_d \le d_f - 1 \le n$ and $\gamma \ge 1$.
- **Counterexample**: `Papers.arxiv_2609_10989.counterexample_thm_quotient_bound` (`Papers/arxiv-2609.10989/StrictnessAndQuotient.lean`). Taking $q = 2$, $k = 4$, $n = 25$, $d_d = 2$, $d_f = 13$, $f(x) = x_0$, and the systematic linear $[25, 4, 2]_p$ code $c(x) = (x_0, x_1, x_2, x_3, (x_0, x_2, x_3)^7)$, we have $d_p(C) = 2 = d_d < 13 = d_f$ (attained by $c(e_1)$) and $w_p(c(x)) \ge 14 > 13$ whenever $(x_0, x_2, x_3) \ne 0$. Hence $C$ serves as a strict $(f : 2, 13)_p$-FCSPC with in-domain threshold $\alpha = d_f - 1 = 12 \in [d_p(C), n]$, $\gamma = \gamma_C^p(12) = 1$, and $q^{k - \gamma} = 8$. By the symbol-pair Plotkin bound, $56 \cdot 13 = 728 \le 48 \, N_p(8, 13)$ implies $N_p(8, 13) \ge 16$, so $N_p(q^{k - \gamma}, 13) - 4 \ge 12$; meanwhile, the systematic encoding $x \mapsto (x_0, x_1, x_2, x_3, x_0^{11})$ realizes $(f : 2, 13)_p$ with redundancy $11$, giving $r_p^f(4, 2, 13) \le 11 < 12$.
- **Amended statements**: `Papers.arxiv_2609_10989.linearCode_redundancy_quotient_bound` proves $\max\{N_p(q^k, d_d), N_p(q^{k - \gamma}, d_f)\} - k \le n - k$ for every linear $[n, k]_p$ code $C$ serving as an $(f : d_d, d_f)_p$-FCSPC, and `Papers.arxiv_2609_10989.optRedundancyPair_ge_max_minLengthPairConst` proves the unconditional lower bound $\max\{N_p(q^k, d_d), N_p(|\mathrm{Im}(f)|, d_f)\} - k \le r_p^f(k, d_d, d_f)$.

## Source & Attribution

- **Title**: *Data Protection in Function-Correcting Symbol-Pair Codes: Redundancy Bounds and Protection Profiles*
- **Author(s)**: Anamika Singh, Abhay Kumar Singh
- **Copyright**: Copyright © 2026 Anamika Singh, Abhay Kumar Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.10989 (`arXiv:2609.10989v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
