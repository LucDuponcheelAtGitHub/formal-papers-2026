# ECCFROG522PP: An Enhanced 522 bit Weierstrass Elliptic Curve

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Victor Duarte Melo, *"ECCFROG522PP: An Enhanced 522 bit Weierstrass Elliptic Curve"* (`arXiv:2604.21261`), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero `native_decide`, and zero custom axioms.

## Source & Attribution

- **Title**: *ECCFROG522PP: An Enhanced 522 bit Weierstrass Elliptic Curve*
- **Author(s)**: Victor Duarte Melo
- **Copyright**: Copyright © 2026 Victor Duarte Melo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.21261 (`arXiv:2604.21261v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This package formalizes all mathematical definitions, parameter derivations, primality assertions, elliptic-curve group-structure claims, and structural security checks in Sections 2, 4, 5, 6, and Appendices A–B of `arXiv:2604.21261` over canonical Mathlib, TauCeti, and CslibFrontier carriers (`WeierstrassCurve`, `WeierstrassCurve.Affine.Point`, `WeierstrassCurve.frobeniusTrace`, `WeierstrassCurve.hasse_bound`, `WeierstrassCurve.quadraticTwist`, `MontgomeryCurve`, and `Cslib.Crypto.Byte` / `FixedBytes`). Software-engineering integration in the HippoFrog file-encryption tool (Section 8) and empirical throughput benchmarking plots (Section 9, Figure 1) are outside the scope of mathematical formalization.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2604_21261.Params` | Published parameters (`p`, `b`, `N`, `G_x`, `G_y`, `t`, `D`, `N_t`, `q_t`), public seed, search indices, bit-length bounds, and integer identities. |
| `Papers.arxiv_2604_21261.Blake3` | Single-block 64-byte BLAKE3 specification over `Cslib.Crypto.Byte` / `FixedBytes` and kernel-verified proofs reproducing `b` and `G_x` from `ECCFrog522PP\|v1` at `i = 1,294,798` and `j = 0`. |
| `Papers.arxiv_2604_21261.JacobianEC` | Batch-coprimality-checked Jacobian elliptic-curve arithmetic over `ℕ`, algebraic soundness into `WeierstrassCurve.Affine.Point`, and Goldwasser–Kilian ECPP soundness built on `WeierstrassCurve.hasse_bound`. |
| `Papers.arxiv_2604_21261.PrimalityP` | 27-step Goldwasser–Kilian ECPP primality proof for the 522-bit field prime `p = 2^521 + 887`. |
| `Papers.arxiv_2604_21261.PrimalityN` | 34-step Goldwasser–Kilian ECPP primality proof for the 521-bit group order `N`. |
| `Papers.arxiv_2604_21261.PrimalityTwist` | 30-step Goldwasser–Kilian ECPP primality proof for the 505-bit prime factor `q_t` of `N_t = 3 * 26647 * q_t`, plus primality of `26647`. |
| `Papers.arxiv_2604_21261.Curve` | Definition of `eccFrog522ppCurve` over `ZMod fieldPrime`, non-singularity, base-point membership and canonical `(p+1)/4` square-root recovery, `N • G = 0`, `addOrderOf G = N`, `#E(𝔽_p) = N` via Hasse's bound, cofactor `1`, Frobenius trace `t`, and non-isomorphism to any Montgomery curve. |
| `Papers.arxiv_2604_21261.Security` | CM discriminant small square-free core exclusion (`≤ 100,000`), anti-MOV check (`p^k ≢ 1 (mod N)` for `1 ≤ k ≤ 200`), embedding-degree lower bounds (`> 200`, `≥ 14`), quadratic-twist order `N_t` and largest 505-bit prime factor `q_t`, and the bundled specification summary. |
| `Papers.arxiv_2604_21261` | Top-level umbrella exporting all submodules. |

## Paper-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2604_21261.*`) |
| :--- | :--- |
| §2 Background: non-Montgomery contrast (`main.tex:75-86`) | `eccFrog522ppCurve_not_montgomery` |
| §4.1 Field prime `p` (`main.tex:134-140`, App. A) | `fieldPrime`, `fieldPrime_prime`, `fieldPrime_eq_two_pow_add`, `fieldPrime_bitLength` |
| §4.2 Curve equation `y^2 = x^3 - 9x + b` & non-singularity (`main.tex:115, 144-150`, App. B) | `eccFrog522ppCurve`, `eccFrog522ppCurve_isShortNF`, `eccFrog522ppCurve_equation_iff`, `eccFrog522ppCurve_isElliptic`, `coeffB_bounds` |
| §4.3 & §6.1 Prime group order `N` and cofactor `1` (`main.tex:154-162, 212-215`) | `groupOrder`, `groupOrder_prime`, `groupOrder_bitLength`, `card_eccFrog522ppCurve_points`, `cofactor_eq_one`, `zmultiples_basePoint_eq_top` |
| §4.4 Base point `G = (G_x, G_y)` of full order `N` (`main.tex:166-180`) | `basePoint`, `basePoint_equation`, `basePoint_nonsingular`, `basePointY_eq_pow`, `groupOrder_nsmul_basePoint`, `addOrderOf_basePoint` |
| §5.1–5.3 Deterministic 64-byte BLAKE3 derivation (`main.tex:186-206`, eqs. (5)–(6)) | `blake3Compress`, `blake3SingleBlock64`, `deriveCoeffB_bounds`, `deriveCoeffB_eq_coeffB`, `deriveBasePointX_lt`, `deriveBasePointX_eq_basePointX` |
| §6.2 Frobenius trace `t`, CM discriminant `D = t^2 - 4p`, and `≤ 100k` check (`main.tex:216-239`, eq. (7)) | `eccFrog522ppCurve_frobeniusTrace`, `eccFrog522ppCurve_cmDiscriminant`, `cmDiscriminant_no_small_squarefree_core`, `cmDiscriminant_squarefree_core_gt` |
| §6.3 Anti-MOV check (`k ≤ 200`) and embedding-degree lower bound `14` (`main.tex:240-247`) | `antiMov_check`, `embeddingDegree_gt_200`, `embeddingDegree_ge_14` |
| §6.4 Quadratic twist order `N_t` and 505-bit largest prime factor (`main.tex:248-259`) | `eccFrog522ppTwist`, `isElliptic_quadraticTwist_of_not_isSquare`, `card_quadraticTwist_eq`, `card_eccFrog522ppTwist_points`, `twistOrderPublished_factorization`, `twistLargePrime_prime`, `twistLargePrime_bitLength`, `twistLargePrime_is_largest_prime_factor` |
| Appendices A & B Selected Published Facts / Validation Summary (`main.tex:332-367`) | `eccFrog522pp_specification_summary` |

## Formalization Notes

All published mathematical constants and security properties reported in `arXiv:2604.21261` verify cleanly without discrepancy:

- **BLAKE3 input serialization (Section 5)**: Equations (5) and (6) denote the hash inputs schematically as $\texttt{seed}\,\|\,\texttt{b}\,\|\,i$ and $\texttt{seed}\,\|\,\texttt{G}\,\|\,j$ with a 64-byte BLAKE3 digest. The exact pipe-delimited ASCII byte encodings `"ECCFrog522PP|v1|b|1294798"` and `"ECCFrog522PP|v1|G|0"`, interpreted as unsigned big-endian 64-byte integers, reproduce the published values of `b` and `G_x` verbatim (`deriveCoeffB_eq_coeffB`, `deriveBasePointX_eq_basePointX`). Our BLAKE3 compression implementation is also checked against the official empty-input test vector (`blake3_empty_test_vector`).
- **Primality and group cardinality (Sections 4 and 6.1)**: Rather than relying on probabilistic primality tests, primality of the 522-bit field prime `p`, the 521-bit group order `N`, and the 505-bit twist factor `q_t` is certified unconditionally by Atkin–Morain / Goldwasser–Kilian ECPP chains verified in the Lean kernel using `WeierstrassCurve.hasse_bound` from `CslibFrontier`. Given `N.Prime`, `G ≠ 0`, and `N • G = 0`, Lagrange's theorem and Hasse's bound immediately force `#E(𝔽_p) = N` (`2N > p + 1 + 2√p`), proving cofactor `1` without point-counting heuristics.
- **CM discriminant sanity (Section 6.2)**: The published discriminant satisfies `|D| = 3 * 11 * r` where `r` is neither a perfect square nor divisible by any integer in `[2, 3030]`, ruling out any decomposition `|D| = k * m^2` with `1 ≤ k ≤ 100,000` (`cmDiscriminant_no_small_squarefree_core`).
- **Quadratic twist factorization (Section 6.4)**: Since `p ≡ 3 (mod 4)`, `-1` is a canonical non-square in `𝔽_p`, and every quadratic twist `E.quadraticTwist c` by a non-square `c` has order `N_t = 2p + 2 - N = 3 * 26647 * q_t`, where `q_t` is certified prime of exact bit length `505` (`2^504 ≤ q_t < 2^505`).
