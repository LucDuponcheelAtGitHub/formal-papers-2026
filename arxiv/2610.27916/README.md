# Formalization of `arXiv:2610.27916v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the Fluctuations of Associated Primes and Depths of Powers of Monomial Ideals* (`arXiv:2610.27916v1`) by Mircea Cimpoeaș, Mehrdad Nasernejad, and Ayesha Asloob Qureshi.

## Source & Attribution

- **Title**: *On the Fluctuations of Associated Primes and Depths of Powers of Monomial Ideals*
- **Author(s)**: Mircea Cimpoeas, Mehrdad Nasernejad, Ayesha Asloob Qureshi
- **Copyright**: Copyright © 2026 Mircea Cimpoeas, Mehrdad Nasernejad, Ayesha Asloob Qureshi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.27916 (`arXiv:2610.27916v1`); arXiv math.AC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, lemmas, propositions, theorems, corollaries, and open-question resolutions in `MANUSCRIPT-CNQ.tex` (`arXiv:2610.27916v1`) are formalized inside `namespace Papers.arxiv_2610_27916` with zero `sorry`s. In particular, the cited external trivariate results ( and ) and the Appendix A / Section 4 computer-algebra calculations (the 27-element Hilbert basis of the symbolic Rees cone of `Q_{10}` and the embedded prime `𝔪 ∈ Ass(R ⧸ I(Q_{10})^2)`) are proved directly in Lean under standard Lean axioms without external software or additional axioms.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [`Papers.arxiv_2610_27916`](Papers/arxiv_2610_27916/) | Public root module importing all five paper modules |
| [`Defs.lean`](Papers/arxiv_2610_27916/Defs.lean) | Persistence, strong persistence (implies persistence in Noetherian rings), associated-prime & depth fluctuation, nearly normally torsion-free ideals, bivariate-section depth-one criterion, descent criterion, trivariate depth dichotomy |
| [`FirstQuestion.lean`](Papers/arxiv_2610_27916/FirstQuestion.lean) | Section 2 five-generator family `I_{α, β}`, minimal `z`-exponent analysis, Lemmas 2.3–2.4, Theorem 2.5, Corollary 2.7, and resolution of Question 1.3 |
| [`SecondQuestion.lean`](Papers/arxiv_2610_27916/SecondQuestion.lean) | Section 3 family `I = J + L`, power stabilization (`I^t = J^t` for `t ≥ a + 1`), associated primes of `J^t`, Theorem 3.1, Corollary 3.4, and resolution of Question 1.4 |
| [`CuboidCone.lean`](Papers/arxiv_2610_27916/CuboidCone.lean) | Edge ideal `I(Q_{10})`, its 21 minimal primes, 27-element Hilbert basis of its symbolic Rees cone (`Aut(Q_{10})` orbit reduction), and symbolic power formula `I(Q_{10})^{(k)}` |
| [`NearlyNormallyTorsionFree.lean`](Papers/arxiv_2610_27916/NearlyNormallyTorsionFree.lean) | Monomial identities `u I ⊆ I^3` and `u^2 ∈ I^4`, `I^{(k)} = I^k` for `k ≥ 3`, `(I^2 : u) = 𝔪`, `Ass(R ⧸ I(Q_{10})^k)` for all `k ≥ 1` (Theorem 4.1), and negative answer to Question 1.6 |

## Source Correspondence

| Paper item (`MANUSCRIPT-CNQ.tex`) | Lean declaration(s) in `Papers.arxiv_2610_27916` |
| :--- | :--- |
| Sec. 1 Persistence & strong persistence (L130, L207–215) | `HasPersistenceProperty`, `HasStrongPersistenceProperty`, `HasStrongPersistenceProperty.hasPersistenceProperty` |
| Sec. 1 Definition 1.1 (L134–141) | `HasAssFluctuation` |
| Sec. 1 Definition 1.2 (L143–150) | `HasDepthFluctuation` |
| Sec. 1 Question 1.3 (, L163–173) | `exists_monomialIdeal_question_one` |
| Sec. 1 Question 1.4 (, L176–186) | `exists_monomialIdeal_secondQuestion` |
| Sec. 1 Definition 1.5 (, L194–202) | `IsNearlyNormallyTorsionFree` |
| Sec. 1 Question 1.6 (, L207–215) | `exists_squarefreeMonomialIdeal_nntf_not_persistence` |
| Sec. 2 Corollary 2.1 (, L228–239) | `bivariateSectionDepthOne` |
| Sec. 2 Lemma 2.2 (, L250–256) | `descentCriterion` |
| Sec. 2 Criteria `\eqref{eq:Ipq}`, `\eqref{eq:Ctcriterion}`, `\eqref{eq:Fh}` | `idealPQ`, `firstQuestionBlockVal`, `firstQuestionMinZ`, `not_mem_associatedPrimes_idealPQ_pow_iff` |
| Sec. 2 Lemma 2.3 (, L371–490) | `mem_associatedPrimes_firstRangeOne_pow` |
| Sec. 2 Lemma 2.4 (, L494–631) | `mem_associatedPrimes_firstRangeTwo_pow` |
| Sec. 2 Theorem 2.5 (, , L638–687) | `minimalPrimes_firstQuestionIdeal`, `associatedPrimes_firstQuestionIdeal_pow`, `associatedPrimes_firstQuestionIdeal_pow_cases` |
| Sec. 2 Proposition 2.6 (, L697–706) | `depth_pow_dichotomy` |
| Sec. 2 Corollary 2.7 (, L711–746) | `depth_firstQuestionIdeal_pow`, `depth_firstQuestionIdeal_pow_cases`, `hasAssFluctuation_firstQuestionIdeal`, `hasDepthFluctuation_firstQuestionIdeal` |
| Sec. 3 Theorem 3.1 (, L765–772, 912–943) | `minimalPrimes_secondQuestionI`, `associatedPrimes_secondQuestionI_pow`, `associatedPrimes_secondQuestionI_pow_cases` |
| Sec. 3 Lemma 3.2 (, L778–845) | `secondQuestionI_pow_eq_J_pow` |
| Sec. 3 Lemma 3.3 (, L850–905) | `minimalPrimes_secondQuestionJ`, `associatedPrimes_secondQuestionJ_pow` |
| Sec. 3 Corollary 3.4 (, L949–960) | `depth_secondQuestionI_pow`, `hasAssFluctuation_secondQuestionI`, `hasDepthFluctuation_secondQuestionI` |
| Sec. 4 & App. A `Q_{10}`, Hilbert basis | `cuboidQ10`, `minimalPrimes_cuboidQ10`, `cuboidCone_hilbertBasis`, `isCuboidConeIrreducible_iff`, `minimalSymbolicPow_cuboidQ10` |
| Sec. 4 Theorem 4.1 (, L1006–1146) | `cuboidU_mul_cuboidQ10_le_pow_three`, `cuboidU_sq_mem_cuboidQ10_pow_four`, `minimalSymbolicPow_cuboidQ10_eq_pow`, `associatedPrimes_cuboidQ10_sq`, `associatedPrimes_cuboidQ10_pow`, `cuboidQ10_isNearlyNormallyTorsionFree`, `cuboidQ10_not_hasPersistenceProperty`, `cuboidQ10_not_hasStrongPersistenceProperty`, `cuboidQ10_hasAssFluctuation` |

## Upstream Reusable Modules

Two supporting modules were placed in `PaperLib`:

- [`PaperLib.RingTheory.MvPolynomial.MonomialPrime`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/MvPolynomial/MonomialPrime.lean): coordinate-variable power membership, symbolic-power equality for coordinate primes, associated primes of minimal-prime symbolic powers and squarefree monomial ideals, coordinate characterization and monomial annihilators of associated primes, and non-principality of powers of non-principal monomial ideals.
- [`PaperLib.RingTheory.MvPolynomial.TrivariateDepth`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/MvPolynomial/TrivariateDepth.lean): grade-zero characterization over polynomial rings, depth upper bound `depth_𝔪(R ⧸ I) ≤ 1` for non-principal monomial ideals in `K[x, y, z]`, power depth dichotomy, and the bivariate-section depth-one criterion.
