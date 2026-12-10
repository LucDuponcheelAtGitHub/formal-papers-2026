# Dominant Zeros of Nekrasov--Okounkov Polynomials (`arXiv:2606.15394`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Dominant Zeros of Nekrasov--Okounkov Polynomials* (`HN_Frobenius_13062026.tex`, `arXiv:2606.15394`).

## Formalization Notes

Bernhard Heim, Markus Neuhauser, with an appendix by Ken Ono, *Dominant Zeros of Nekrasov--Okounkov Polynomials*, `arXiv:2606.15394`.

None.

## Source & Attribution

- **Title**: *Dominant Zeros of Nekrasov--Okounkov Polynomials*
- **Author(s)**: Bernhard Heim, Markus Neuhauser, with an appendix by Ken Ono
- **Copyright**: Copyright © 2026 Bernhard Heim, Markus Neuhauser, with an appendix by Ken Ono (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.15394 (`arXiv:2606.15394v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**:
  - All definitions and results for generalized D'Arcais polynomials $\mathrm{P}_n^h(z)$ and the Hessenberg matrix family $M_n^h$, including **Theorem 2.1** (`genDArcaisPoly_dominantZero`, `genDArcaisPoly_dominantZero_unique` for all $n \ge 2$), **Theorem 2.3** (`HessenbergDet`, `hessenbergM_nonneg`, `hessenbergM_entry_pos_iff`), **Theorem 2.4** (`isPrimitive_hessenbergM`, `hessenbergM_perronFrobenius`), **Theorem 2.5** (`spectralRadiusM_strictMono`), and **Corollary 2.6** (`spectralRadiusM_le_of_forall_le`, `tendsto_spectralRadiusM_of_bddAbove`).
  - **Proposition 3.1** and **Proposition 4.1** (Hessenberg determinant representations and explicit Toeplitz inverse $L_n^{-1}$).
  - **Proposition 4.2** ($c_m > 0$ for all $m \ge 0$) via **both** independent proofs from the paper:
    1. the analytic complex-variable proof of Section 4.2 and Appendix A (`AnalyticEstimates.lean`, `AnalyticPositivity.lean`: tail bounds, derivative estimates, degree-7 Rouché preconditioner on $|t| = 1/2$, simple zero $t_0$, residue bounds, Cauchy estimate for $m \ge 21$, and recurrence check of Table 1 for $0 \le m \le 20$);
    2. Ken Ono's combinatorial solution to Challenge 3 in Appendix B (`CombinatorialPositivity.lean`: signed rectangle counts $q_n = |X_{n+1}^+| - |X_{n+1}^-|$ and explicit injection $\Phi_N : X_N^- \hookrightarrow X_N^+$).
  - The formal D'Arcais Euler-product identity $\sum_{n=0}^{\infty} \mathrm{P}_n^{h_1}(X) q^n = \prod_{m=1}^{\infty} (1 - q^m)^{-X}$ (`dArcais_eulerProdBinomial`), the Section 2 Volterra--Eisenstein $E_2$ formal $q$-series reciprocal identity (`volterra_poly_series_mul_qExpansion_E2`), the analytic `HasSum` identity $\sum_{n=0}^{\infty} \mathrm{P}_n^{h_0}(24) q^n = E_2(\tau)^{-1}$ on $\mathrm{Im}\,\tau \ge 1$ (`hasSum_volterra_poly_mul_E2`), and the Section 9.2 relative spectral gap $\Delta_n^h > 0$ (`spectralGap_pos`).
  - **Corollary 2.2** (`nekrasovOkounkovPoly_dominantZero`, `nekrasovOkounkovPoly_dominantZero_unique`, proved for all $n \ge 1$, with $n = 0$ ruled out explicitly by `not_isUniqueSimpleNegDominantZero_nekrasovOkounkovPoly_zero`) and the shift identity $\mathrm{NO}_n(z) = \mathrm{P}_n^{h_1}(z + 1)$ (`eval_nekrasovOkounkovPoly_eq_eval_genDArcaisPoly`, `nekrasovOkounkovPoly_eq_comp_genDArcaisPoly`), using `Nat.Partition.nekrasov_okounkov_hookLength_formula` in `PaperLib/Combinatorics/Young/NekrasovOkounkovFormula.lean` (proved unconditionally under standard Lean axioms).
- Section 9.1 (Challenge 1 on simplicity of all zeros of $\mathrm{NO}_n$) and Section 9.2 (Challenge 2 on asymptotics of $\Delta_n^h$ as $n \to \infty$) are stated in the paper as open research questions and are not claimed as theorems here.

## Module Map

### Supporting Reusable Modules (`PaperLib/`)

| Module | Contents |
|:--- |:--- |
| [`PaperLib/Combinatorics/Young/HookPolynomial.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Young/HookPolynomial.lean) | Hook polynomials $H_\mu(X)$ and Nekrasov--Okounkov polynomials $\mathrm{NO}_n(X)$ over arbitrary commutative $\mathbb{Q}$-algebras, functoriality, transposition/conjugation invariance, root at $-1$, exact degree, small-$n$ closed forms, and exponent sharpness (standard Lean axioms). |
| [`PaperLib/Combinatorics/Young/NekrasovOkounkovFormula.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Young/NekrasovOkounkovFormula.lean) | Logarithmic-derivative divisor-sum Euler recurrence, base cases $n = 0, 1, 2$, sharpness separations, and unconditional proof of the Nekrasov--Okounkov hook-length formula and its corollaries under standard Lean axioms. |

### Paper Modules (`Papers/arxiv_2606_15394/`)

| Module | Source Coverage |
|:--- |:--- |
| [`Papers/arxiv_2606_15394.lean`](Papers/arxiv_2606_15394/) | Top-level module re-exporting all seven paper modules. |
| [`Papers/arxiv_2606_15394/Defs.lean`](Papers/arxiv_2606_15394/Defs.lean) | Sections 2–4: `IsNormalizedPosSeq`, `powerSeq`, `dArcaisSeq`, `volterraSeq`, `genDArcaisPoly`, `coeffC`, `divisorAltSeriesZ`, `reciprocalDivisorSeriesZ`, `diagWeightMatrix`, `signDiagMatrix`, `lowerDivisorMatrix`, `invLowerDivisorMatrix`, `eigenMatrixA`, `conjugatedMatrixB`, `hessenbergM`, `spectralRadiusM`. |
| [`Papers/arxiv_2606_15394/CombinatorialPositivity.lean`](Papers/arxiv_2606_15394/CombinatorialPositivity.lean) | Appendix B (`app:ono-challenge3`): `thm:ono-q-nonnegative`, `lem:ono-signedcount`, `lem:ono-injection`, and `cor:ono-c-positive` ($c_m > 0$ for all $m \ge 0$). |
| [`Papers/arxiv_2606_15394/HessenbergDet.lean`](Papers/arxiv_2606_15394/HessenbergDet.lean) | Sections 3–4: Proposition 3.1 (`Hessenberg`), Eq. (4.1), Proposition 4.1 ($L_n^{-1}$), Theorem 2.3 determinant identity, and conditional sign pattern of $M_n^h$. |
| [`Papers/arxiv_2606_15394/AnalyticEstimates.lean`](Papers/arxiv_2606_15394/AnalyticEstimates.lean) | Appendix A (`a:positiv`): series analyticity, `lem:tail-estimates`, `lem:derivative-bounds`, rational preconditioner $W_8$, and `lem:boundary` ($\lvert S(t)\rvert > 2/55$ on $\lvert t\rvert = 1/2$). |
| [`Papers/arxiv_2606_15394/AnalyticPositivity.lean`](Papers/arxiv_2606_15394/AnalyticPositivity.lean) | Section 4.2 (`prop:pos`) & Appendix A: `lem:small-zero`, `lem:residue-bound`, `lem:large-coefficients`, Table 1 ($0 \le m \le 20$), and $c_m > 0$ for all $m \ge 0$. |
| [`Papers/arxiv_2606_15394/PerronFrobenius.lean`](Papers/arxiv_2606_15394/PerronFrobenius.lean) | Sections 5, 6, 8: unconditional sign pattern of $M_n^h$, Theorem 5.1 (`th:PF`), Lemma 5.2 (`comparison`), Lemma 6.1 (`lem:primitive-Mnh`), Theorem 2.4 (`th:primitive`), Theorem 2.5 (`th:Mono`), and Corollary 2.6 ($\lim \rho_n^h \le 9.7225 \sup h$). |
| [`Papers/arxiv_2606_15394/DominantZeros.lean`](Papers/arxiv_2606_15394/DominantZeros.lean) | Sections 2, 7, 9.2: Theorem 2.1 (`th:Darcais`), D'Arcais Euler product, Volterra--Eisenstein $E_2$ formal and analytic identities, Corollary 2.2 (`NO` for all $n \ge 1$), and relative spectral gap $\Delta_n^h > 0$. |

## Related formalizations

- [https://github.com/AxiomMath/challenge_3](https://github.com/AxiomMath/challenge_3) — Independent Lean 4 formalization (Challenge_3) of arXiv:2606.15394.

## Verification

Built cleanly against Lean `v4.36.0` (`lake build`).
