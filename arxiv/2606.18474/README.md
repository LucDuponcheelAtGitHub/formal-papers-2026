# Tuples as Sets (`arXiv:2606.18474v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Adrian Ducourtial, *Tuples as sets* (`arXiv:2606.18474v1`), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Paper**: Adrian Ducourtial, *Tuples as sets*, `arXiv:2606.18474v1` (2026), https://arxiv.org/abs/2606.18474
- **Axiomatic basis**: Formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Source Statement Discrepancies

None.

## Source & Attribution

- **Title**: *Tuples as sets*
- **Author(s)**: Adrian Ducourtial
- **Copyright**: Copyright © 2026 Adrian Ducourtial (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.18474 (`arXiv:2606.18474v1`, `arXiv:2606.18474v1`); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, examples, lemmas, theorems, and concrete problem variations in `arXiv:2606.18474v1`
are formalized inside `namespace Papers.arxiv_2606_18474` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved conjecture
hypotheses:

- **Sections 1–2 (`Defs.lean`, `GoodPairs.lean`)**: the iterated finite nonempty subset hierarchy
  $D_n$ (`IteratedNonemptyFinset`), recursive function classes $\mathcal{F}^{(k)}_n$ (`fnClass`,
  together with finiteness and equivalence between finite-family and set-family formulations),
  Kuratowski's ordered pair $f_K \in \mathcal{F}^{(2)}_2$ and its injectivity (Example 1.1),
  coordinate substitution (Lemma 2.1), singleton embeddings $\iota_n$ (Definition 2.2, Lemma 2.3),
  permutation equivariance $\hat{\sigma}_n$ (Definition 2.4, Lemma 2.5), atom bounds
  $\mathrm{atom}_n$ (Definition 2.6, Lemmas 2.7–2.8), good-pair closure theorems (Theorems
  2.9–2.11), goodness of $(1, 1)$ (Lemma 2.12), existence of good pairs for every $k \ge 1$
  (Theorem 2.13), and the minimum depth function $\mu(k)$ (`minDepth`, Definition 2.14) with
  $(k, n)$ good iff $\mu(k) \le n$.
- **Sections 3 & 5 (`GoodPairs.lean`)**: monotonicity of $\mu$ (Theorem 3.1), the iterated
  exponential tower bound $2^k \le c_{\mu(k)}$ and unboundedness of $\mu$ over infinite domains
  (Theorem 3.2), and the step inequality $\mu(k+1) \le \mu(k) + 1$ (Lemma 5.1).
- **Section 4 (`FiveTuple.lean`, `SmallValues.lean`)**: explicit depth-3 set encoding
  $f \in \mathcal{F}^{(5)}_3$ of 5-tuples and an algebraic proof of its injectivity over arbitrary
  domains (`fiveTupleFn_injective`), kernel-verified non-existence of injections in
  $\mathcal{F}^{(2)}_1$ and $\mathcal{F}^{(3)}_2$ over infinite domains, and the exact values
  $\mu(1) = 1$, $\mu(2) = 2$, and $\mu(3) = \mu(4) = \mu(5) = 3$ (Theorem 4.1).
- **Section 6 (`Variations.lean`)**: the empty-set hierarchy $D^\emptyset_n$ and Wiener's injective
  ordered-pair map $f_W(x_1, x_2) = \{\{\emptyset, \{x_1\}\}, \{\{x_2\}\}\} \in
  \mathcal{F}^{(2),\emptyset}_3$, $c$-bounded cardinality hierarchies (embedding into $D_n$, exact
  $c = 1$ characterization over nontrivial domains, and $(2, 2)$ for $c = 2$), finite-atom
  cardinality bounds $|D_0|^k \le |D_n|$, Kuratowski's chain encoding $(D_0^k)^* \to D_2$ on
  pairwise-distinct $k$-tuples and its injectivity, and the binary-weighted nonempty multiset
  encoding $D_0^k \to \widetilde{D}_1$ in $\widetilde{\mathcal{F}}^{(k)}_1$ and its injectivity.
  (The final paragraph of Section 6 on cumulative hierarchies and heterogeneous equality is an
  informal metamathematical discussion containing no mathematical claims to formalize.)

## Module Structure

- `Papers/arxiv_2606_18474.lean` — Top-level umbrella importing all paper modules.
- `Papers/arxiv_2606_18474/Defs.lean` — Iterated nonempty `Finset` hierarchy, function classes
  $\mathcal{F}^{(k)}_n$, Kuratowski's pair, and foundational lemmas (Lemma 2.1, Definitions 2.2,
  2.4, 2.6, Lemmas 2.3, 2.5, 2.7–2.8).
- `Papers/arxiv_2606_18474/GoodPairs.lean` — Good-pair closure, minimum depth $\mu(k)$,
  monotonicity, unboundedness, and step bound (Theorems 2.9–2.11, Lemma 2.12, Theorem 2.13,
  Definition 2.14, Theorems 3.1–3.2, Lemma 5.1).
- `Papers/arxiv_2606_18474/FiveTuple.lean` — Explicit 5-tuple injection in $\mathcal{F}^{(5)}_3$.
- `Papers/arxiv_2606_18474/SmallValues.lean` — Exact values $\mu(1) = 1$, $\mu(2) = 2$, and
  $\mu(3) = \mu(4) = \mu(5) = 3$ (Theorem 4.1).
- `Papers/arxiv_2606_18474/Variations.lean` — Empty-set, bounded-cardinality, finite-atom,
  distinct-tuple, and multiset variations (Section 6).
- `## Formalization Notes` — Formalization notes record (`None.`).
