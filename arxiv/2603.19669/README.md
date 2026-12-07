# Prime Order Element Graphs of Finite Abelian Groups (`arXiv:2603.19669v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Structural and Spectral Properties of Prime Order Element Graph of Finite Abelian Groups* (`arXiv:2603.19669v1`, 2026-03-20), by Tapa Manna, Supriyo Dutta, and Baby Bhattacharya.

## Source & Attribution

- **Title**: *Structural and Spectral Properties of Prime Order Element Graph of Finite Abelian Groups*
- **Author(s)**: Tapa Manna, Supriyo Dutta, Baby Bhattacharya
- **Copyright**: Copyright © 2026 Tapa Manna, Supriyo Dutta, Baby Bhattacharya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.19669 (`arXiv:2603.19669v1`, `arXiv:2603.19669v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, structural lemmas, propositions, theorems, corollaries, and concrete figure checks in the compiled source `POE_GROUP_WISE.tex` (`arXiv:2603.19669v1`, up to `\end{document}` at line 2431) are formalized inside `namespace Papers.arxiv_2603_19669` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms and no imported megatheorems.

Where a source statement has a mathematical discrepancy under its stated hypotheses, the sharp repaired theorem is proved in the corresponding section module and an explicit compiling counterexample is proved on canonical finite abelian groups in `ErrataCounterexamples.lean` (see `## Formalization Notes` below). In addition:

- **Section 4 (`structure_theorem_poeAddGraph_zmod_prime_pow`)** is proved for all `2 ≤ n`, generalizing the source statement's `n > 2` (consistent with Figure 2 on `ZMod 25`), with higher components bridged to `SimpleGraph.crownGraph p`. In `\label{distance-lemma}` (`POE_GROUP_WISE.tex:813-822`), the tacit `x ≠ 0` guard (used in the source proof at line 826) is explicit and `y₁ ≠ y₂` is dropped so the lemma also covers `p = 3`; in `\label{adjacency-lemma}` (`POE_GROUP_WISE.tex:886`), the tacit `y₁ ≠ y₂` guard (used at line 889) is explicit.
- **Section 5 (`CyclicTwoPower.lean`)** proves both the `2 ≤ n` structure and spectral theorems and the `n = 1` (`\Gamma(\mathbb{Z}_2) ≃g K_2`, spectrum `{1, -1}`) boundary case (see Note 6 under `## Formalization Notes`).
- **Section 6 (`ProdTwoPower.lean`)** requires `2 ≤ k` in `\label{Third 2-group}`, and the Section 6 structure theorem (matching the multi-factor product `\mathbb{Z}_{2^{n_1}} × \mathbb{Z}_{2^{n_2}} × ⋯ × \mathbb{Z}_{2^{n_k}}`; `k = 1` is Section 5), and proves an exhaustive component partition across `{connectedComponentMk 0}`, order-`4`, and order-`2^t` (`t ≥ 3`) components.
- **Section 7 (`MixedEvenSpectrum.lean`)** proves the full characteristic polynomial, real `spectrumMultiset`, and integer/irrational eigenvalue multiplicities of `poeAddGraph (ZMod (2 * p₂))` in addition to the four irrational quadratic roots from the 4-cell equitable partition.
- **Boundary cases (`n = 1` in Section 5; `n₁ = 1` in Section 7; `n₁ = 1 ∧ n₂ = 1` and `∀ i, n i = 1` in Section 8)** are proved alongside the disconnected higher-exponent theorems.
- **Minor typesetting slips** in the source prose and diagrams (such as `2p_12p_2` vs `2p_1p_2` in `\label{break_lemma_p_1p_2(a)}`, `2^2` vs `-2^{n-2}` in Section 5's proof, `(2, 4)` vs `(1, 4)` in Figure 4's TikZ coordinates, four inverted edges in Figure 6's bottom TikZ subfigure at lines 1963–1975, and two `≁` entries in Table 1 at lines 2205/2207) are resolved directly in the Lean statements and figure checks.

## Formalization Notes

Six statement discrepancies were identified in `POE_GROUP_WISE.tex` (`arXiv:2603.19669v1`, 2026-03-20). In each case, a sharp repaired theorem covering the full intended domain is proved in the corresponding section module, and an explicit compiling counterexample on canonical finite abelian group carriers is proved under standard Lean axioms in [`ErrataCounterexamples.lean`](Papers/arxiv_2603_19669/ErrataCounterexamples.lean).

### 1. Non-coprime element-order product lemma (`\label{lcm_lemma}`, `POE_GROUP_WISE.tex:114-116`, `arXiv:2603.19669v1`)

- **Source statement**: Lemma `\label{lcm_lemma}` states that for any two elements `x` and `y` in an Abelian group `G`, `o(xy) = lcm{o(x), o(y)}`.
- **Discrepancy**: The equality fails whenever `gcd(o(x), o(y)) > 1` (in particular when `o(x)` and `o(y)` share a prime factor). In `ZMod 4` (and `Multiplicative (ZMod 4)`), `addOrderOf 1 = 4` and `addOrderOf 3 = 4`, yet `addOrderOf (1 + 1) = 2 ≠ 4 = Nat.lcm 4 4` and `addOrderOf (1 + 3) = 1 ≠ 4 = Nat.lcm 4 4`.
- **Counterexample**: `Papers.arxiv_2603_19669.erratum_lcm_lemma_counterexample` ([`ErrataCounterexamples.lean`](Papers/arxiv_2603_19669/ErrataCounterexamples.lean#L91)) on `ZMod 4` and `Multiplicative (ZMod 4)`.
- **Repaired theorems**: `Papers.arxiv_2603_19669.orderOf_mul_eq_lcm_of_coprime` ([`Defs.lean`](Papers/arxiv_2603_19669/Defs.lean#L377)), `Papers.arxiv_2603_19669.addOrderOf_add_eq_lcm_of_coprime` ([`Defs.lean`](Papers/arxiv_2603_19669/Defs.lean#L383)) (coprime orders), and `Papers.arxiv_2603_19669.orderOf_mul_eq_lcm_of_prime_pow_ne` ([`Defs.lean`](Papers/arxiv_2603_19669/Defs.lean#L404)), `Papers.arxiv_2603_19669.addOrderOf_add_eq_lcm_of_prime_pow_ne` ([`Defs.lean`](Papers/arxiv_2603_19669/Defs.lean#L415)) (distinct prime-power orders `p ^ a` and `p ^ b` with `a ≠ b`).

### 2. Exponents in order-`2^t` element count (`\label{First 2-group}`, `POE_GROUP_WISE.tex:1174-1176`, `arXiv:2603.19669v1`)

- **Source statement**: Lemma `\label{First 2-group}` states that the number of elements of order `2^t` (`t ≥ 2`) in `\mathbb{Z}_{2^{n_1}} × ⋯ × \mathbb{Z}_{2^{n_k}}` is `2^c - 2^d` with `c = ∑_{i=1}^k min{n_i, 2^t}` and `d = ∑_{i=1}^k min{n_i, 2^{t-1}}`.
- **Discrepancy**: The proof (`POE_GROUP_WISE.tex:1197`) derives the exact exponents `∑_{i=1}^k min(n_i, t)` and `∑_{i=1}^k min(n_i, t - 1)`. Writing `2^t` and `2^{t-1}` inside the `min` overcounts whenever `n_i > t`. For `k = 2`, `n = ![3, 3]`, `t = 2` (`ZMod 8 × ZMod 8`), there are `12` elements of order `4`, whereas the stated formula gives `2^6 - 2^4 = 48`; for `k = 1`, `n = ![3]`, `t = 2` (`ZMod 8`), there are `2` elements of order `4`, whereas the stated formula gives `2^3 - 2^2 = 4`.
- **Counterexample**: `Papers.arxiv_2603_19669.erratum_first_two_group_counterexample` ([`ErrataCounterexamples.lean`](Papers/arxiv_2603_19669/ErrataCounterexamples.lean#L128)).
- **Repaired theorem**: `Papers.arxiv_2603_19669.card_addOrderOf_eq_two_pow_pi_zmod` ([`ProdTwoPower.lean`](Papers/arxiv_2603_19669/ProdTwoPower.lean#L338)).

### 3. Exponents in order-`2^t` component count (`\label{Forth 2-group}` and Section 6 Theorem item 3, `POE_GROUP_WISE.tex:1214-1228`, `arXiv:2603.19669v1`)

- **Source statement**: Lemma `\label{Forth 2-group}` and item 3 of the Section 6 Theorem state that the number of connected components containing elements of order `2^t` (`t ≥ 3`) is `(2^{∑ min{n_i, 2^t}} - 2^{∑ min{n_i, 2^{t-1}}}) / 2^{k+1}`.
- **Discrepancy**: As in Note 2, `2^t` and `2^{t-1}` appear in place of `t` and `t - 1`. For `k = 2`, `n = ![3, 3]`, `t = 3` (`ZMod 8 × ZMod 8`), there are `6` connected components of order-`8` elements, whereas `(2^{3+3} - 2^{3+3}) / 2^3 = 0`.
- **Counterexample**: `Papers.arxiv_2603_19669.erratum_fourth_two_group_counterexample` ([`ErrataCounterexamples.lean`](Papers/arxiv_2603_19669/ErrataCounterexamples.lean#L165)).
- **Repaired theorems**: `Papers.arxiv_2603_19669.poeAddGraph_pi_zmod_two_pow_card_components_order_two_pow` ([`ProdTwoPower.lean`](Papers/arxiv_2603_19669/ProdTwoPower.lean#L776)) and `Papers.arxiv_2603_19669.poeAddGraph_pi_zmod_two_pow_structure` ([`ProdTwoPower.lean`](Papers/arxiv_2603_19669/ProdTwoPower.lean#L804)).

### 4. Section 7 `k = 2` and general-`k` structure theorems (`POE_GROUP_WISE.tex:1582-1592, 1697-1704`, `arXiv:2603.19669v1`)

- **Source statement**:
  1. The general-`k` theorem (`POE_GROUP_WISE.tex:1702`) states that the regular higher components of `\Gamma(\mathbb{Z}_{2^{n_1} p_2^{n_2} ⋯ p_k^{n_k}})` have regularity `p_2 + p_3 + ⋯ + p_k`.
  2. `POE_GROUP_WISE.tex:1701` lists the vertex orders of the component `C^{(1)}` as `4, 4p_2, 4p_3, …, 4p_k`.
  3. Both the `k = 2` theorem (`POE_GROUP_WISE.tex:1582-1592`) and general-`k` theorem (`POE_GROUP_WISE.tex:1697-1704`) omit the hypothesis `2 ≤ n_1`.
- **Discrepancy**:
  1. Each vertex in a higher component has `(p_i - 1)` `p_i`-neighbors for each odd prime factor (`2 ≤ i ≤ k`, i.e., `m = k - 1` odd primes) together with one `2`-neighbor, so the exact regularity is `(∑_{i=2}^k p_i) - k + 2 = (∑_{i=1}^m p_i) + 1 - m` (matching Introduction item 3(c), `POE_GROUP_WISE.tex:92`). In `ZMod 8 × ZMod 3 × ZMod 5` and `ZMod 120` (`m = 2`, `p = ![3, 5]`), the order-`120` element `(1, 1, 1)` lies in the higher component and has degree `7 ≠ 3 + 5`.
  2. When `m ≥ 2`, `C^{(1)}` contains elements of order `4 ∏_{i ∈ s} p_i` for every subset `s` of the odd prime indices (as stated in Introduction item 3(b), `POE_GROUP_WISE.tex:90`), not only singleton primes. In `ZMod 4 × ZMod 3 × ZMod 5` and `ZMod 60`, `(1, 0, 0)` (order `4`) and `(1, 1, 1)` (order `60`) are connected via `(3, 2, 0)`.
  3. When `n_1 = 1` (e.g., `ZMod 2 × ZMod 9` and `ZMod 18`), there are no elements of order `4` or `4p_2`, so `C^{(1)}` is absent, the expression `2^{n_1 - 2} ∏ p_i^{e_i - 1} - 1` is non-integral (`3/2 - 1 = 1/2`), and there is `((∏ p_i^{e_i - 1}) - 1) / 2` higher component (`1` in `ZMod 18`).
- **Counterexamples**: `Papers.arxiv_2603_19669.erratum_mixed_even_general_degree_counterexample` ([`ErrataCounterexamples.lean`](Papers/arxiv_2603_19669/ErrataCounterexamples.lean#L269)), `Papers.arxiv_2603_19669.erratum_mixed_even_order_four_comp_counterexample` ([`ErrataCounterexamples.lean`](Papers/arxiv_2603_19669/ErrataCounterexamples.lean#L324)), and `Papers.arxiv_2603_19669.erratum_mixed_even_n1_eq_one_counterexample` ([`ErrataCounterexamples.lean`](Papers/arxiv_2603_19669/ErrataCounterexamples.lean#L365)).
- **Repaired theorems**: `Papers.arxiv_2603_19669.poeAddGraph_two_pow_prod_prime_pow_structure` ([`MixedEvenK2.lean`](Papers/arxiv_2603_19669/MixedEvenK2.lean#L269)), `Papers.arxiv_2603_19669.poeAddGraph_two_pow_mul_prime_pow_structure` ([`MixedEvenK2.lean`](Papers/arxiv_2603_19669/MixedEvenK2.lean#L398)), `Papers.arxiv_2603_19669.poeAddGraph_two_mul_prime_pow_structure` ([`MixedEvenK2.lean`](Papers/arxiv_2603_19669/MixedEvenK2.lean#L544)), `Papers.arxiv_2603_19669.poeAddGraph_two_mul_prime_pow_structure_zmod` ([`MixedEvenK2.lean`](Papers/arxiv_2603_19669/MixedEvenK2.lean#L640)), `Papers.arxiv_2603_19669.poeAddGraph_mixedEven_structure` ([`MixedEvenGeneral.lean`](Papers/arxiv_2603_19669/MixedEvenGeneral.lean#L226)), `Papers.arxiv_2603_19669.poeAddGraph_mixedEven_zmod_structure` ([`MixedEvenGeneral.lean`](Papers/arxiv_2603_19669/MixedEvenGeneral.lean#L352)), `Papers.arxiv_2603_19669.poeAddGraph_mixedEven_n1_one_structure` ([`MixedEvenGeneral.lean`](Papers/arxiv_2603_19669/MixedEvenGeneral.lean#L618)), and `Papers.arxiv_2603_19669.poeAddGraph_mixedEven_n1_one_zmod_structure` ([`MixedEvenGeneral.lean`](Papers/arxiv_2603_19669/MixedEvenGeneral.lean#L646)).

### 5. Missing `- 1` in Section 8 general-`k` component count (`POE_GROUP_WISE.tex:101, 2222-2224`, `arXiv:2603.19669v1`)

- **Source statement**: Introduction item 6 (`POE_GROUP_WISE.tex:101`) and the Section 8 general-`k` theorem (`POE_GROUP_WISE.tex:2223`) state that `\Gamma(\mathbb{Z}_{p_1^{n_1} ⋯ p_k^{n_k}})` is the union of `\Gamma(\mathbb{Z}_{p_1 ⋯ p_k})` and `\frac{p_1^{n_1 - 1} p_2^{n_2 - 1} ⋯ p_k^{n_k - 1}}{2}` regular connected components.
- **Discrepancy**: Because every `p_i` is an odd prime, `∏_{i=1}^k p_i^{n_i - 1}` is odd and never divisible by `2`; the exact number of higher regular components is `(∏_{i=1}^k p_i^{n_i - 1} - 1) / 2` (consistent with the `k = 2` theorem at `POE_GROUP_WISE.tex:2216`). On `ZMod 9 × ZMod 5` and `ZMod 45`, `(3^{2-1} · 5^{1-1}) / 2 = 3 / 2 ∉ ℤ`, whereas `poeAddGraph (ZMod 45)` has `1` higher regular component of cardinality `30` and degree `6`.
- **Counterexample**: `Papers.arxiv_2603_19669.erratum_odd_composite_general_count_counterexample` ([`ErrataCounterexamples.lean`](Papers/arxiv_2603_19669/ErrataCounterexamples.lean#L529)).
- **Repaired theorems**: `Papers.arxiv_2603_19669.poeAddGraph_pi_odd_prime_pow_structure` ([`OddCompositeGeneral.lean`](Papers/arxiv_2603_19669/OddCompositeGeneral.lean#L665)) and `Papers.arxiv_2603_19669.poeAddGraph_prod_odd_prime_pow_structure` ([`OddCompositeGeneral.lean`](Papers/arxiv_2603_19669/OddCompositeGeneral.lean#L751)).

### 6. Omitted `2 ≤ n` hypothesis in Section 5 (`\label{order 2^n}` and Theorem, `POE_GROUP_WISE.tex:1036-1061`, `arXiv:2603.19669v1`)

- **Source statement**: Lemma `\label{order 2^n}` (`POE_GROUP_WISE.tex:1036-1038`) states that `\Gamma(\mathbb{Z}_{2^n})` is the union of `(2^n - 2)/2` copies of `K_2` and two isolated vertices of order `4`; the Section 5 Theorem (`POE_GROUP_WISE.tex:1059-1061`) states that for `G ≅ \mathbb{Z}_{2^n}`, the adjacency spectrum of `\Gamma(G)` is `{[0]^2, [1]^{2^{n-1}-1}, [-1]^{2^{n-1}-1}}`.
- **Discrepancy**: Neither statement imposes `2 ≤ n`, and both fail at `n = 1` (`\mathbb{Z}_2`), which has no elements of order `4`. For `n = 1`, `\Gamma(\mathbb{Z}_2) ≃g K_2` is connected with `1` copy of `K_2` (not `(2^1 - 2)/2 = 0`), `0` isolated vertices (not `2`), and spectrum `{1, -1}` (not `{[0]^2}`).
- **Counterexample**: `Papers.arxiv_2603_19669.erratum_cyclic_two_pow_n_eq_one_counterexample` ([`ErrataCounterexamples.lean`](Papers/arxiv_2603_19669/ErrataCounterexamples.lean#L615)) on `ZMod 2` and `Multiplicative (ZMod 2)`.
- **Repaired theorems**: For `2 ≤ n`, `Papers.arxiv_2603_19669.poeAddGraphZModTwoPowIso` ([`CyclicTwoPower.lean`](Papers/arxiv_2603_19669/CyclicTwoPower.lean#L455)), `Papers.arxiv_2603_19669.poeAddGraph_zmod_two_pow_card_components` ([`CyclicTwoPower.lean`](Papers/arxiv_2603_19669/CyclicTwoPower.lean#L502)), `Papers.arxiv_2603_19669.poeAddGraph_zmod_two_pow_spectrumMultiset` ([`CyclicTwoPower.lean`](Papers/arxiv_2603_19669/CyclicTwoPower.lean#L598)), and `Papers.arxiv_2603_19669.poeGraph_spectrumMultiset_of_mulEquiv_zmod_two_pow` ([`CyclicTwoPower.lean`](Papers/arxiv_2603_19669/CyclicTwoPower.lean#L617)); for `n = 1`, `Papers.arxiv_2603_19669.poeAddGraphZModTwoIsoTop` ([`CyclicTwoPower.lean`](Papers/arxiv_2603_19669/CyclicTwoPower.lean#L722)), `Papers.arxiv_2603_19669.poeAddGraph_zmod_two_spectrumMultiset` ([`CyclicTwoPower.lean`](Papers/arxiv_2603_19669/CyclicTwoPower.lean#L748)), and `Papers.arxiv_2603_19669.poeGraph_spectrumMultiset_of_mulEquiv_zmod_two` ([`CyclicTwoPower.lean`](Papers/arxiv_2603_19669/CyclicTwoPower.lean#L760)).

## Section-to-Module Map

| Paper section | Content | Module(s) |
| :--- | :--- | :--- |
| Root export | Transitive re-export of all paper submodules | [`Papers/arxiv_2603_19669.lean`](Papers/arxiv_2603_19669/Umbrella.lean) |
| Sections 1–2 | POE graphs (`poeGraph`, `poeAddGraph`), `IsPEdge`/`IsAddPEdge`, CRT & isomorphism bridges, FTFGAG, repaired coprime/prime-power `lcm` lemmas, commuting diagonalizable eigenvalue sum, block spectrum & component counting | [`Defs.lean`](Papers/arxiv_2603_19669/Defs.lean) |
| Section 3, Fig. 1 | Elementary abelian $p$-groups `(Fin n → ZMod p)` and `ZMod p`: degrees, cocktail-party join isomorphism, characteristic polynomial, real spectrum, arbitrary-group isomorphism transport (Intro item 4), `ZMod 3`/`ZMod 5` checks | [`ElemAbelianPGroup.lean`](Papers/arxiv_2603_19669/ElemAbelianPGroup.lean) |
| Section 4, Fig. 2 | Cyclic odd $p$-power groups `ZMod (p ^ n)`: distance lemma, same-order lemma, bipartite `kppMinusMatching` / `SimpleGraph.crownGraph` structure theorem (`2 ≤ n`), characteristic polynomial & spectrum, `ZMod 25` check | [`CyclicPrimePower.lean`](Papers/arxiv_2603_19669/CyclicPrimePower.lean), [`CyclicPrimePowerSpectrum.lean`](Papers/arxiv_2603_19669/CyclicPrimePowerSpectrum.lean) |
| Section 5, Fig. 3 | Cyclic `2`-power groups `ZMod (2 ^ n)`: isolated order-`4` vertices, `(2^{n-1} - 1)K_2 ⊔ 2K_1` decomposition and spectrum (`2 ≤ n`), `n = 1` (`\Gamma(\mathbb{Z}_2) ≃g K_2`) boundary case, `ZMod 4` & `ZMod 8` checks | [`CyclicTwoPower.lean`](Papers/arxiv_2603_19669/CyclicTwoPower.lean) |
| Section 6, Fig. 4 | Products of cyclic `2`-power groups `∀ i : Fin k, ZMod (2 ^ n i)`: $K_{2^k}$ zero component, repaired order-`2^t` counts, component decompositions and exhaustive component partition (`2 ≤ k`), `ZMod 2 × ZMod 8` check | [`ProdTwoPower.lean`](Papers/arxiv_2603_19669/ProdTwoPower.lean) |
| Section 7 (`k = 2`), Fig. 5 | `ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)` and `ZMod (2 ^ n₁ * p₂ ^ n₂)`: $C^{(0)} \dots C^{(4)}$, structure theorems (`2 ≤ n₁` and `n₁ = 1`), Figure 5 (`ZMod 36`) | [`MixedEven.lean`](Papers/arxiv_2603_19669/MixedEven.lean), [`MixedEvenStructure.lean`](Papers/arxiv_2603_19669/MixedEvenStructure.lean), [`MixedEvenK2.lean`](Papers/arxiv_2603_19669/MixedEvenK2.lean) |
| Section 7 (`\Gamma(\mathbb{Z}_{2p_2})` spectrum) | Graph equitable partitions, quotient divisibility, 4-cell quotient polynomial & irrational roots, invariant eigenspaces, complete spectrum and multiplicities, `ZMod 6` check | [`MixedEvenQuotient.lean`](Papers/arxiv_2603_19669/MixedEvenQuotient.lean), [`MixedEvenSubspaces.lean`](Papers/arxiv_2603_19669/MixedEvenSubspaces.lean), [`MixedEvenSpectrum.lean`](Papers/arxiv_2603_19669/MixedEvenSpectrum.lean) |
| Section 7 (general `k`) | `ZMod (2 ^ n₁) × ∀ i : Fin m, ZMod (p i ^ e i)` and CRT form: repaired order-`4` component orders & `(∑ i, p i) + 1 - m` regularity (`2 ≤ n₁` and `n₁ = 1`), `ZMod 120` check | [`MixedEvenGeneralComponents.lean`](Papers/arxiv_2603_19669/MixedEvenGeneralComponents.lean), [`MixedEvenGeneralHigher.lean`](Papers/arxiv_2603_19669/MixedEvenGeneralHigher.lean), [`MixedEvenGeneral.lean`](Papers/arxiv_2603_19669/MixedEvenGeneral.lean) |
| Section 8, Fig. 6 | Odd composite cyclic groups (`k = 2` and general `k`): two-piece coset components, $C^{(0)} \dots C^{(3)}$, repaired higher-component count `((∏ i, p i ^ (n i - 1)) - 1) / 2`, Figure 6 (`ZMod 45`) | [`OddComposite.lean`](Papers/arxiv_2603_19669/OddComposite.lean), [`OddCompositeK2.lean`](Papers/arxiv_2603_19669/OddCompositeK2.lean), [`OddCompositeK2Structure.lean`](Papers/arxiv_2603_19669/OddCompositeK2Structure.lean), [`OddCompositeGeneral.lean`](Papers/arxiv_2603_19669/OddCompositeGeneral.lean) |
| Source discrepancy witnesses | Compiling counterexamples on canonical group carriers for the six source statement discrepancies documented in `## Formalization Notes` | [`ErrataCounterexamples.lean`](Papers/arxiv_2603_19669/ErrataCounterexamples.lean) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2603_19669'
lake exe axioms --module 'Papers.arxiv_2603_19669'
```
