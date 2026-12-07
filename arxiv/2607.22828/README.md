# A Salem--Spencer-Type Construction for Large Subsets of Integer Grids with No Isosceles Right Triangles

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Salem-Spencer-Type Construction for Large Subsets of Integer Grids with No Isosceles Right Triangles*
- **Author(s)**: Gyula Károlyi, József Solymosi
- **Copyright**: Copyright © 2026 Gyula Károlyi, József Solymosi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.22828 (`arXiv:2607.22828v1`, `arXiv:2607.22828v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Let $F(n)$ (`maxIRTFreeCard n`) denote the largest cardinality of a subset of the planar integer grid $\{0, 1, \dots, n - 1\}^2 \subseteq \mathbb{Z}^2$ containing no nondegenerate Euclidean isosceles right triangle. This directory formalizes `arXiv:2607.22828v1` in Lean 4 inside `namespace Papers.arxiv_2607_22828`.

Every definition, observation, example, lemma, finite-certificate proposition, and theorem in the preprint — together with the mathematical claims on squares, the 8-point Figure 1 configuration, and the staircase exponent optimum in Remarks 2.5 and 3.2 — is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero imported megatheorems and zero open-conjecture or conditional hypotheses (the qualitative search discussion in Remark 4.3 and the unconstructed arbitrarily-large minimal non-peelable existence remark at the end of Remark 2.5 are non-theorem commentary; the 8-point minimal non-peelable instance of Figure 1 is proved in full):

1. **Geometric and Gaussian-integer formulation (`Defs.lean`)**:
   - Planar integer grid `gridSquare n`, Euclidean embedding `planePoint` into `EuclideanSpace ℝ (Fin 2)`, geometric predicates `IsRightIsoscelesAt`, `IsNondegenIRT`, `IsIRTFree`, and extremal function `maxIRTFreeCard n`.
   - Lattice equivalence `gridEquivGaussian : (ℤ × ℤ) ≃ GaussianInt` and Observation 2.1 (`isClockwiseIRT_iff_eq`, `isRightIsoscelesAt_planePoint_iff`, `eq_of_irt_eq_of_coincide`, `isIRTFree_image_toGridPoint_iff`) characterizing isosceles right triangles by $a + i c = (1 + i) b$ in $\mathbb{Z}[i]$.
   - Nontrivial Gaussian bases (`IsNontrivialGaussian`), partial residue systems (`IsPartialResidueSystem`), IRT-carry-free alphabets (`IsIRTCarryFree`), and IRT-peeling orders (`IsIRTPeelingOrder`).
2. **General Salem--Spencer peeling construction (`GeneralConstruction.lean`)**:
   - Base-$\beta$ digit expansion `baseExpansion` and injectivity `injOn_baseExpansion_alphabetWords` on partial residue systems.
   - Coordinate digit positions `digitPositions`, compositions `wordComposition`, weak composition count $\binom{m + q - 1}{q - 1}$ (`card_piAntidiag_fin`), multinomial fiber size (`card_compositionFiber_eq_multinomial`), and Stirling lower bound $|W_m| \ge c \cdot q^m / m^{(q - 1) / 2}$ (`exists_balanced_compositionFiber_card_ge`).
   - Digitwise reduction (`digitwise_irt_eq`), strong peeling induction (`peeling_digitPositions_eq`), IRT-freeness of $A_m = \Phi(W_m)$ (`isGaussianIRTFree_image_compositionFiber`), radius bound (`norm_baseExpansion_le`), and Theorem 2.6 (`general_construction_set`, `general_construction_asymptotic`).
3. **Diagonal coordinates and carry-free diamond (`CarryFreeDiamond.lean`)**:
   - Diagonal coordinates $U(z) = x + y$ (`diagU`) and $V(z) = x - y$ (`diagV`), divisibility criterion modulo $\beta = (2k + 1) + (2k + 1)i$ (`diagBase_dvd_iff`), fundamental domain $\Omega$ (`fundamentalDomain`), and Lemma 3.3 (`isIRTCarryFree_carryFreeDiamond`) establishing that the diamond $\mathcal{C} = \{z \in \mathbb{Z}[i] : -k - 1 \le U(z) \le k,\ -k \le V(z) \le k\}$ (`carryFreeDiamond k`) is IRT-carry-free in base $\beta$.
4. **Examples, forbidden configurations, and staircase family (`ExamplesAndScheme.lean`)**:
   - Residue-system cardinality bound $|P| \le N(\beta)$ (`card_le_norm_of_isPartialResidueSystem`) and the non-carry-free counterexamples for $\{0, 1, 2\}$ modulo $2 + i$ and $2 + 2i$.
   - Example 2.4 (`example1Base = 2 + 2i`, `example1Order = [1, 0, i]`), including all four IRT-peeling permutations (`isIRTPeelingOrder_perm_example1_iff`).
   - Remark 2.5 and Figure 1: non-peelability of sets containing a nondegenerate square (`not_isIRTPeelingOrder_of_square`), and verification that the 8-point configuration `squareFreeEight` is square-free (`not_isGaussianSquare_of_mem_squareFreeEight`), admits no IRT-peeling order (`not_isIRTPeelingOrder_of_perm_squareFreeEight`), and becomes peelable upon removing any single vertex (`exists_perm_isIRTPeelingOrder_erase_squareFreeEight`).
   - Example 3.1 and Remark 3.2: general $2k$-point staircase construction `staircaseOrder k` in base $(k + 1) + k i$ (`isIRTCarryFree_staircase`, `isIRTPeelingOrder_staircaseOrder`), specialization to $k = 5$, and proof that $\log(4k^2) / \log(2k^2 + 2k + 1)$ attains its unique maximum over integers $k \ge 1$ at $k = 5$ (`staircase_exponent_le_max`, `staircase_exponent_eq_max_iff`).
5. **281-point AlphaEvolve certificate and canonical SHA-256 digest (`CertificateData.lean`, `Certificate.lean`)**:
   - Exact 281-element Gaussian-integer list `alphaEvolvePoints` from Appendix A and kernel verification of length `281`, membership in `carryFreeDiamond 25`, duplicate-freeness (`alphaEvolvePoints_nodup`), and the IRT-peeling property (`isIRTPeelingOrder_alphaEvolvePoints`).
   - Pure Lean 4 FIPS 180-4 SHA-256 (`sha256Hex`), canonical ASCII serialization (`canonicalPayload`, `canonicalDigest`), kernel check of the SHA-256 digest `"9ebeedde004c4d30a1da52f5f8fae4f148fee3d524f540c7e35369f192e83724"` (`canonicalDigest_alphaEvolvePoints`), and Proposition 4.1 (`alphaEvolveCertificate_valid`).
6. **Main asymptotic bounds (`MainTheorem.lean`)**:
   - Theorem 4.2 (`maxIRTFreeCard_lower_bound`, `isBigO_main_lower_bound`, `eventually_rpow_sub_le_maxIRTFreeCard`): for every integer $n > 1$,
     $$F(n) \ge C \frac{n^\alpha}{(\log n)^{140}}, \qquad \alpha = \frac{2 \log 281}{\log 5202} \in (1.317, 1.318),$$
     together with $F(n) \ge n^{\alpha - \varepsilon}$ eventually for every $\varepsilon > 0$ and the abstract bound $n^{1.3} = O(F(n))$ (`isBigO_n_rpow_one_point_three_maxIRTFreeCard`), as well as the concrete bounds for Examples 2.4 and 3.1 (`example1_maxIRTFreeCard_lower_bound`, `example2_maxIRTFreeCard_lower_bound`).

## Section-to-Module Mapping

| Preprint section (`arXiv:2607.22828v1`) | Lean 4 module |
|:--- |:--- |
| Section 1 (Introduction: $F(n)$, grid IRTs) | `Papers/arxiv_2607_22828/Defs.lean`, `Papers/arxiv_2607_22828/MainTheorem.lean` |
| Section 2 (Observation 2.1, Definitions 2.2–2.3) | `Papers/arxiv_2607_22828/Defs.lean` |
| Section 2 (Residue bound, Example 2.4, Remark 2.5, Figure 1) | `Papers/arxiv_2607_22828/ExamplesAndScheme.lean` |
| Section 2 (Theorem 2.6: general construction) | `Papers/arxiv_2607_22828/GeneralConstruction.lean` |
| Section 3 (Example 3.1, Remark 3.2: staircase scheme) | `Papers/arxiv_2607_22828/ExamplesAndScheme.lean` |
| Section 3 (Diagonal coordinates, Lemma 3.3: carry-free diamond) | `Papers/arxiv_2607_22828/CarryFreeDiamond.lean` |
| Section 4 & Appendices A–B (Proposition 4.1, 281-point list, SHA-256) | `Papers/arxiv_2607_22828/CertificateData.lean`, `Papers/arxiv_2607_22828/Certificate.lean` |
| Section 4 (Theorem 4.2: main lower bound) | `Papers/arxiv_2607_22828/MainTheorem.lean` |
| Umbrella export | `Papers/arxiv_2607_22828.lean` |
