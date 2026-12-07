# Existence of Regular Sets in Circulant Quartic Graphs (`arXiv:2609.09414v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the complete characterization of `(a, b)`-regular sets in connected
circulant quartic graphs and related Cayley graphs on cyclic groups, proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Existence of regular sets in circulant quartic graphs: a complete characterization*
- **Author(s)**: A. Abdollahi, J. Bagherian, F. Jafari, M. Khatami, Z. Shokoohi, R. Sobhani
- **Copyright**: Copyright © 2026 A. Abdollahi, J. Bagherian, F. Jafari, M. Khatami, Z. Shokoohi,
  R. Sobhani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.09414 (`arXiv:2609.09414v2`, dated `2026-10-30`;
  `arXiv math.CO (2026)`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers **all** compiled definitions, theorems, propositions, lemmas, remarks,
and examples in Sections 1–6 of `submission_revised_v7.tex`
(`arXiv:2609.09414v2`, dated `2026-10-30`) — including Case 2 `(0, 1)` (and its complement
`(3, 4)`), Case 9 `(1, 1)` parts (i) and (ii) (and its complement `(3, 3)`), the main
characterization theorem (`\label{thm:main}` / Table `\label{tab:main-characterization}`), and
the completeness reduction — completely proved in Lean 4 under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms.

Every parameter pair `(a, b) ∈ {0, 1, 2, 3, 4}²` for connected circulant quartic graphs
`Cay(ℤ_n, {x^k, x^{-k}, x^ℓ, x^{-ℓ}})` (all 15 rows of Table 1 and their 10 complements via
`\label{ComplementaryRelation}`), together with the general regular, cyclic, and Cayley graph
results of Sections 2, 4, and 5, is formalized and proved completely:

| Case(s) | Parameter pair(s) | Existence criterion (after canonical normal form) | Module(s) |
| :--- | :--- | :--- | :--- |
| 1, 5–8 | `(a, 0)` (`0 ≤ a ≤ 4`) and complements `(4, b)` (`1 ≤ b ≤ 4`) | Never exists | `Preliminaries.lean`, `DiagonalAndExtremal.lean`, `MainTheorem.lean` |
| 2 | `(0, 1)` and complement `(3, 4)` | Iff `5 ∣ n`, `k ± ℓ ≢ 0 (mod 5)`, and `k, ℓ ≢ 0 (mod 5)` | `ZeroOneAndOneOne.lean`, `MainTheorem.lean` |
| 3 | `(0, 2)` and complement `(2, 4)` | (i) If `k ≡ ℓ ≡ 1 (mod 3)`: iff `3 ∣ n`; (ii) if `{k, ℓ} ≡ {1, 0} (mod 3)`: never | `TwoOneAndZeroTwo.lean`, `MainTheorem.lean` |
| 4 | `(0, 4)` (and general `(0, d)` / `(0, |S|)`) | (i) If exactly one of `k, ℓ` is even: never; (ii) if `k ≡ ℓ ≡ 1 (mod 2)`: iff `2 ∣ n` | `DiagonalAndExtremal.lean`, `MainTheorem.lean` |
| 9 | `(1, 1)` and complement `(3, 3)` | (i) If `k ≡ 1 (mod 8)` and `ℓ ≡ 1` or `3 (mod 8)`: iff `n = 8m` and either `ℓ ≡ 3 (mod 8)`, or `ℓ ≡ 1 (mod 8)` and `gcd(8m, |k - ℓ|) = gcd(4m, |k - ℓ|)`; (ii) if exactly one of `k, ℓ` is even: never | `ZeroOneAndOneOne.lean`, `MainTheorem.lean` |
| 10 | `(1, 2)` and complement `(2, 3)` | (i) If `{k, ℓ} ≡ {1, 2} (mod 5)`: iff `5 ∣ n`; (ii) if `k ≡ ℓ ≡ 1 (mod 5)`: never; (iii) if `{k, ℓ} ≡ {1, 0} (mod 5)`: never | `OneTwo.lean`, `MainTheorem.lean` |
| 11 | `(1, 3)` | (i) If `{k, ℓ} ≡ {odd, 2} (mod 4)`: iff `4 ∣ n`; (ii) if `{k, ℓ} ≡ {odd, 0} (mod 4)`: never; (iii) if `k ≡ ℓ ≡ 1 (mod 2)`: never | `OneThreeAndThreeOne.lean`, `MainTheorem.lean` |
| 12 | `(1, 4)` and complement `(0, 3)` (and general `(1, |S|)`) | Never exists | `DiagonalAndExtremal.lean`, `MainTheorem.lean` |
| 13 | `(2, 1)` and complement `(3, 2)` | (i) If `{k, ℓ} ≡ {1, 0} (mod 3)`: iff `3 ∣ n`; (ii) if `k ≡ ℓ ≡ 1 (mod 3)`: never | `TwoOneAndZeroTwo.lean`, `MainTheorem.lean` |
| 14 | `(2, 2)` | (i) If exactly one of `k, ℓ` is even: iff `2 ∣ n`; (ii) if `k ≡ ℓ ≡ 1 (mod 2)`: iff `4 ∣ n` | `DiagonalAndExtremal.lean`, `MainTheorem.lean` |
| 15 | `(3, 1)` | (i) If `{k, ℓ} ≡ {odd, 0} (mod 4)`: iff `4 ∣ n`; (ii) if `{k, ℓ} ≡ {odd, 2} (mod 4)`: never; (iii) if `k ≡ ℓ ≡ 1 (mod 2)`: never | `OneThreeAndThreeOne.lean`, `MainTheorem.lean` |

## Module Structure & Source Correspondence

All paper-specific declarations live inside `namespace Papers.arxiv_2609_09414` and are
re-exported through `Papers/arxiv_2609_09414.lean`.

| Module | Source section / labels | Summary |
| :--- | :--- | :--- |
| `Papers/arxiv_2609_09414/CosetLemmas.lean` | Sec. 2, Sec. 6 | Cyclic generator `circulantGen`, subgroup `circulantSubgroup`, modular-unit lifting, coprime shift restoration, and prime-power coset arithmetic on `Multiplicative (ZMod n)` |
| `Papers/arxiv_2609_09414/CyclotomicLemmas.lean` | Sec. 6 (`\label{sec:remaining}`, supporting `\label{lem:zerosum}`) | Prime-power cyclotomic polynomial divisibility, coefficient rigidity, modular index congruences, and root-sum nonvanishing for primes `p = 2, 3, 5` |
| `Papers/arxiv_2609_09414/Preliminaries.lean` | Sec. 1–2 | Circulant quartic graphs, isomorphism to `SimpleGraph.circulantGraph`, moves `(E1)`–`(E3)` and connectivity, double-counting identity, nonexistence of `(a, 0)`-regular sets, group-algebra characterizations, and complement duality |
| `Papers/arxiv_2609_09414/CosetUniformity.lean` | Sec. 6 (`\label{sec:remaining}`, supporting `\label{lem:engine}`) | Coset slices, quotient circulant linear systems, DFT nonsingularity criterion, prime-modulus coset uniformity, and prime-power coset decompositions |
| `Papers/arxiv_2609_09414/DiagonalAndExtremal.lean` | Sec. 3 (Case 14 `(2, 2)` and `ZMod 8` example), Sec. 4 (`\label{lem:bip-regular}`, Case 4 `(0, 4)`), Sec. 5 (`\label{thm:1S}`, Case 12 `(1, 4)` and `(0, 3)`) | Diagonal `(2, 2)`-regular sets, `ZMod 8` witnesses including `K_{4,4}`, bipartiteness and `(0, d)`- / `(0, 4)`-regular sets, cyclic-group characters, and nonexistence of `(1, |S|)`-, `(1, 4)`-, `(0, 3)`-, `(|S|, 0)`-, and `(4, 0)`-regular sets |
| `Papers/arxiv_2609_09414/Tools.lean` | Sec. 6.1–6.3 | Discrete Fourier transform and inversion on quotient cosets, prime-power root-of-unity zero-sum rigidity, spectral obstruction table, residue-class coset-union constructions, and root-sum nonvanishing propositions |
| `Papers/arxiv_2609_09414/OneThreeAndThreeOne.lean` | Sec. 6.2 (`\label{sec:remaining}`, `\label{thm:main}` Cases 11 and 15) | Quotient-eigenvalue bridge, modulo-`4` coset uniformity, odd-odd nonexistence, and complete characterizations of `(1, 3)`- and `(3, 1)`-regular sets |
| `Papers/arxiv_2609_09414/TwoOneAndZeroTwo.lean` | Sec. 6.3 (`\label{sec:remaining}`, `\label{thm:main}` Cases 3 and 13, supporting `\label{prop:completeness}`) | Modulo-`3` normal form and complete characterizations of `(2, 1)`-, `(3, 2)`-, `(0, 2)`-, and `(2, 4)`-regular sets |
| `Papers/arxiv_2609_09414/OneTwo.lean` | Sec. 6.3 (`\label{sec:remaining}`, `\label{thm:main}` Case 10, supporting `\label{prop:completeness}`) | Modulo-`5` normal form and complete characterizations of `(1, 2)`- and `(2, 3)`-regular sets |
| `Papers/arxiv_2609_09414/ZeroOneAndOneOne.lean` | Sec. 2 (`\label{lem:11}` and Case 9(ii)), Sec. 1 (`\label{thm:main}` Cases 2 and 9, with complements via `\label{ComplementaryRelation}`) | Cardinality and divisibility by `8` for `(1, 1)`-regular sets, and complete characterizations of `(0, 1)`-, `(3, 4)`-, `(1, 1)`- (parts (i) and (ii)), and `(3, 3)`-regular sets |
| `Papers/arxiv_2609_09414/MainTheorem.lean` | Sec. 1–2 (`\label{ComplementaryRelation}`, `\label{thm:main}` / Table `\label{tab:main-characterization}`) | Complement-duality packaging across all 25 pairs, complete 15-row Table 1 characterization, and completeness reduction |

## Shared Mathematical Carriers

All statements are expressed on canonical shared graph, group, matrix, and cyclotomic carriers:

- `SimpleGraph.IsRegularSet` (`PaperLib.Combinatorics.Domination.RegularSet`) and
  `SimpleGraph.IsProperRegularSet` / `SimpleGraph.HasProperRegularSet`
  (`PaperLib.Combinatorics.SimpleGraph.ProperRegularSet`),
- `MonoidAlgebra.indicatorSum`, group-algebra Cayley characterizations, abelian character
  separation, and cyclic parity results
  (`PaperLib.Combinatorics.SimpleGraph.RegularSetCayley`),
- `Matrix.circulant`, `SimpleGraph.mulCayley`, `SimpleGraph.circulantGraph`,
  `Multiplicative (ZMod n)`, and `Polynomial.cyclotomic` (`Mathlib`).

## Formalization Notes

None.
