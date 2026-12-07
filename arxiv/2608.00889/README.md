# Collinear Interior Lattice Points in Triangles Satisfying $B(T) \in \{4, 5\}$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the discrete geometry preprint by Jonathan Sakunkoo, Annabella Sakunkoo, and Dana Paquin.

## Formalization Notes

The notes below record two minor typographical discrepancies observed in the source preprint (`arXiv:2608.00889`, `main.tex`), together with their Lean 4 verification and amended statements.

### 1. Boundary vs. Interior Count Typo in Theorem 4 (Section 2, `main.tex:197`)

- **Source location**: Section 2, Theorem 4 (canonical-form characterization, `main.tex:195–198`).
- **Note**: The statement in `main.tex` reads:
  > *"An integer $k$ is $B4$-collinear if and only if all canonical lattice triangles with $k$ interior points and $4$ interior points have all of their interior points collinear."*

  Here `"4 interior points"` is a typographical slip for `"4 boundary points"`, as confirmed by the surrounding paragraph (`main.tex:188`), the height calculation (`main.tex:202`), and the validity characterization (`main.tex:218`). Additionally, the definition of `$Bn$-collinear` (`main.tex:111`) restricts $k$ to positive integers ($k > 0$), which is used implicitly in the theorem statement (at $k = 0$, canonical triangles with $0$ interior points and $4$ boundary points exist and have vacuously collinear interior points, whereas $0$ is not $B4$-collinear).
- **Counterexample to the literal wording**: Taking $k = 3$ (a positive integer satisfying all standing assumptions of the paper), no triangle has simultaneously $3$ and $4$ interior lattice points, so the literal right-hand condition holds vacuously for every canonical lattice triangle, whereas $3$ is not $B4$-collinear (witnessed by the triangle $(0, 0), (1, 0), (3, 8)$ in Figure 1). This is formalized in `Papers/arxiv_2608_00889/Basic.lean` as `Papers.arxiv_2608_00889.canonical_theorem_literal_counterexample`.
- **Formalized statement**: Replacing `"4 interior points"` with `"4 boundary points"` and retaining the standing hypothesis `0 < k` gives `Papers.arxiv_2608_00889.isBnCollinear_four_iff_forall_canonical` in `Papers/arxiv_2608_00889/Basic.lean` (and its height-normalized counterpart `Papers.arxiv_2608_00889.isBnCollinear_four_iff_forall_isValidB4`).

### 2. Proof-Prose Congruence Typo in Lemma 11 (`main.tex:314`)

- **Source location**: Section 3.1, proof of Lemma 11 (`main.tex:309–315`).
- **Note**: The theorem statement for $g(p^c)$ is completely accurate, but in the prose proof (`main.tex:314`) the excluded congruence for odd primes $p > 2$ is written as
  > *"the congruence $2r + 1 \equiv 1 \pmod p$ has exactly one solution modulo $p$"*

  whereas the excluded residues are those with $p \mid 2r + 1$, i.e., $2r + 1 \equiv 0 \pmod p$ (which gives $r \equiv -2^{-1} \pmod p$, disjoint from $p \mid r$). The congruence $2r + 1 \equiv 1 \pmod p$ is instead equivalent to $r \equiv 0 \pmod p$, which coincides with the multiples of $p$ already excluded.
- **Verification and proof**: `Papers.arxiv_2608_00889.alderTwoTotient_proof_congruence_note` in `Papers/arxiv_2608_00889/B4Classification.lean` verifies both equivalences in `ZMod p` for any odd prime $p \neq 2$, and `Nat.alderTwoTotient_prime_pow` in `PaperLib/NumberTheory/ArithmeticFunction/AlderTotient.lean` proves the stated formula for $g(p^c)$ cleanly.

## Source & Attribution

- **Title**: Collinear Interior Lattice Points in Triangles Satisfying $B(T) \in \{4, 5\}$
- **Authors**: Jonathan Sakunkoo, Annabella Sakunkoo, Dana Paquin
- **Source**: [https://arxiv.org/abs/2608.00889](https://arxiv.org/abs/2608.00889) (`arXiv:2608.00889v1`, submitted `2026-08-01`, updated `2026-08-04`)
- **Copyright**: Copyright © 2026 Jonathan Sakunkoo, Annabella Sakunkoo, and Dana Paquin (retained under the Creative Commons Attribution 4.0 International license).
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The source work and this adaptation are provided as-is and without warranties, per Section 5 of the CC BY 4.0 license.
- **Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2608_00889/` (and `Papers/arxiv_2608_00889.lean`), and `README.md` are an AI-generated formalization adapted from the source preprint.
- **Non-Endorsement Notice**: Neither the original authors nor any affiliated institutions endorse this formalization.

## Scope

This formalization covers **every** definition, theorem, lemma, corollary, and figure witness in `main.tex`, proved unconditionally in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms or open conjectures:

- **Main Theorem 1 (`Papers.arxiv_2608_00889.isBnCollinear_four_iff`)**: A natural number $k$ is $B4$-collinear if and only if $k \in \{1, 2, 5\}$.
- **Main Theorem 2 (`Papers.arxiv_2608_00889.not_isBnCollinear_five`)**: No integer $k$ is $B5$-collinear.

Two minor typographical discrepancies in the source text (a `"4 interior points"` slip in the statement of Theorem 4 and a congruence typo in the proof prose of Lemma 11) are documented with Lean checks in the [Formalization Notes](#formalization-notes) above. As explicitly stated in the paper's Remark in Section 4, the authors' auxiliary computational search over $2 \le a \le 50{,}000$ ($k = 5$) and $6 \le k \le 10^6$ is not part of the theoretical proof and is superseded here by the complete general proofs.

## Module Structure & Source Correspondence

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sections 1–2 (Definitions, Pick's Theorem, small cases, Fig. 1, canonical form, Thms 4–6) | `Papers/arxiv_2608_00889/Basic.lean` | `Papers.arxiv_2608_00889.IsLatticeTriangle`, `Papers.arxiv_2608_00889.boundaryLatticeCount`, `Papers.arxiv_2608_00889.interiorLatticeCount`, `Papers.arxiv_2608_00889.AreInteriorLatticePointsCollinear`, `Papers.arxiv_2608_00889.IsBnCollinear`, `Papers.arxiv_2608_00889.pick_theorem_latticeTriangle`, `Papers.arxiv_2608_00889.exists_b4_triangle_with_interior`, `Papers.arxiv_2608_00889.isBnCollinear_four_one`, `Papers.arxiv_2608_00889.isBnCollinear_four_two`, `Papers.arxiv_2608_00889.not_isBnCollinear_four_three`, `Papers.arxiv_2608_00889.not_isBnCollinear_four_four`, `Papers.arxiv_2608_00889.exists_canonical_of_boundaryLatticeCount_eq_four`, `Papers.arxiv_2608_00889.isBnCollinear_four_iff_forall_canonical`, `Papers.arxiv_2608_00889.ncard_latticePoints_openSegment_eq_gcd_sub_one`, `Papers.arxiv_2608_00889.IsValidB4`, `Papers.arxiv_2608_00889.isValidB4_iff_boundaryLatticeCount_eq_four` |
| Section 2.1 ($k = 5$ case, Thms 7–8) | `Papers/arxiv_2608_00889/B4CaseFive.lean` | `Papers.arxiv_2608_00889.isValidB4_five_iff`, `Papers.arxiv_2608_00889.areInteriorLatticePointsCollinear_canonical_b4_five`, `Papers.arxiv_2608_00889.isBnCollinear_four_five`, `Papers.arxiv_2608_00889.isBnCollinear_four_iff_of_le_five` |
| Section 3 (Non-collinearity criterion, Alder's $g(k)$, counting bijection, Thms 9, 12, 13) | `Papers/arxiv_2608_00889/B4Classification.lean` | `Papers.arxiv_2608_00889.ncard_interior_canonical_b4_on_vertical_line`, `Papers.arxiv_2608_00889.not_areInteriorLatticePointsCollinear_of_isValidB4`, `Papers.arxiv_2608_00889.alderTwoTotient_isMultiplicative`, `Papers.arxiv_2608_00889.alderTwoTotient_prime_pow_formula`, `Papers.arxiv_2608_00889.card_validB4_Icc_eq_alderTwoTotient_sub_one`, `Papers.arxiv_2608_00889.alderTwoTotient_succ_eq_one_iff`, `Papers.arxiv_2608_00889.not_isBnCollinear_four_of_ge_four_ne_five`, `Papers.arxiv_2608_00889.not_isBnCollinear_four_of_six_le` |
| Section 4 ($B(T) = 4$ Assembly, Thm 1) | `Papers/arxiv_2608_00889/B4Assembly.lean` | `Papers.arxiv_2608_00889.isBnCollinear_four_iff`, `Papers.arxiv_2608_00889.setOf_isBnCollinear_four` |
| Section 5 ($B(T) = 5$ case, Thms 14–19, Cor 16, Lem 17, Thm 2) | `Papers/arxiv_2608_00889/B5Collinear.lean` | `Papers.arxiv_2608_00889.latticeTriangle_b5_two_primitive_edges`, `Papers.arxiv_2608_00889.canonical_b5_edge_gcd_distribution`, `Papers.arxiv_2608_00889.IsValidB5`, `Papers.arxiv_2608_00889.three_dvd_interiorLatticeCount_of_boundaryLatticeCount_eq_five`, `Papers.arxiv_2608_00889.not_isBnCollinear_five_of_not_three_dvd`, `Papers.arxiv_2608_00889.b5WitnessTriangle`, `Papers.arxiv_2608_00889.ncard_interior_b5WitnessTriangle_on_x_eq_one`, `Papers.arxiv_2608_00889.not_areInteriorLatticePointsCollinear_b5WitnessTriangle`, `Papers.arxiv_2608_00889.exists_noncollinear_or_none_b5`, `Papers.arxiv_2608_00889.not_isBnCollinear_five` |
| Reusable Prerequisites | `PaperLib/NumberTheory/ArithmeticFunction/AlderTotient.lean`, `PaperLib/Geometry/Polygon/LatticeTriangle.lean` | `Nat.alderTwoTotient`, `ArithmeticFunction.isMultiplicative_alderTwoTotient`, `Nat.alderTwoTotient_prime_pow`, `Nat.alderTwoTotient_eq_one_iff`, `Polygon.mkLatticeTriangle`, `Polygon.pick_latticeTriangle_interior`, `Polygon.intAffineEquivToEuclidean`, `Polygon.exists_canonical_latticeTriangle_of_frontier_ncard_le_five` |
