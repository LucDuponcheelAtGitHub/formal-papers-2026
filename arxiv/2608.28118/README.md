# Enumeration of Certain Permutation Group Polynomials (`arXiv:2608.28118`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record verified mathematical statement and proof discrepancies encountered while formalizing Sartaj Ul Hasan, Ramandeep Kaur, and Hridesh Kumar, *Enumeration of certain permutation group polynomials* (`arXiv:2608.28118`, `LPP.tex`).

### 1. Section 4, Lemma `Lemma_HK2` (`LPP.tex`, line 1303)

- **Source statement**: For $q = 4k = 4 \cdot 2^\ell$ ($\ell \ge 2$) and the subgroup $G = \langle a, b \rangle \le \mathfrak{S}_q$ from Lemma `HK2` (with $ab = b^{k+1} a$, $|a| = 2$, $|b| = 2k$), Lemma `Lemma_HK2` states that $\mathcal{N}(i_1, j_1, i_2, j_2) \neq \emptyset$ if and only if
  $$(i_1, j_1, i_2, j_2) \in \{(0, q/4, 1, j_2),\ (1, 0, i, j_2),\ (1, q/4, i, j_2) \mid 0 \le i \le 1,\ 0 \le j_2 \le q/2 - 1,\ \gcd(j_2, q/2) = 1\}.$$
- **Note**: The fiber $\mathcal{N}(0, q/4, 1, j_2)$ is always empty. If $h \in \mathcal{N}(0, q/4, 1, j_2)$, then $\alpha := h a h^{-1} = b^{q/4} = b^k$ and $\beta := h b h^{-1} = b^{j_2} a$ must satisfy $\alpha \beta = \beta^{k+1} \alpha$ (since $a b = b^{k+1} a$). Because $b^k$ commutes with both $b$ and $a$ (indeed $a b^k = b^{k(k+1)} a = b^k a$ as $k = 2^\ell$ is even and $|b| = 2k$), $\alpha$ and $\beta$ commute, forcing $\beta^k = 1$, which contradicts $|\beta| = |b| = 2k$.
- **Lean counterexamples**:
  - `hk2NormalizerPiece_zero_k_eq_empty` in `Papers/arxiv_2608_28118/HK2Enum.lean` proves `hk2NormalizerPiece hl e 0 ⟨2 ^ l, ...⟩ 1 j₂ = ∅` for every $\ell \ge 2$ and every $j_2$.
  - `lemma_hk2_erratum_counterexample_fin16` in `Papers/arxiv_2608_28118/HK2Enum.lean` gives the concrete $q = 16$ ($\ell = 2$) witness `hk2NormalizerPiece (by omega) (Equiv.refl (Fin 16)) 0 4 1 1 = ∅` where $\gcd(1, 8) = 1$.
- **Amended statement in Lean**: `hk2NormalizerPiece_nonempty_iff` and `natCard_hk2NormalizerPiece_eq` in `Papers/arxiv_2608_28118/HK2Enum.lean` prove that $\mathcal{N}(i_1, j_1, i_2, j_2)$ is nonempty if and only if $i_1 = 1$, $j_1 \in \{0, 2^\ell\}$ (i.e. $j_1 \in \{0, q/4\}$), and $j_2$ is odd ($\gcd(j_2, q/2) = 1$), in which case $|\mathcal{N}(i_1, j_1, i_2, j_2)| = 4 \cdot 2^\ell = q$.

### 2. Section 4, Theorem `Enumeration_HK2` (`LPP.tex`, lines 1376–1400)

- **Source statement**: Theorem `Enumeration_HK2` states that the number $\mathcal{P}_{f_2}$ of permutation group polynomials of the same form as an `HK2` permutation group polynomial $f_2$ is
  $$\mathcal{P}_{f_2} = \frac{(q!)^2}{5 q \varphi(q/2)}.$$
- **Note**: In the proof, $|\mathfrak{N}_{\mathfrak{S}_q}(G)|$ is obtained by summing $|\mathcal{N}(i_1, j_1, i_2, j_2)|$ over the tuples listed in Lemma `Lemma_HK2`. Because the `(0, q/4, 1, j_2)` branch is empty, there are $4 \varphi(q/2)$ nonempty fibers of size $q$ rather than $5 \varphi(q/2)$, so $|\mathfrak{N}_{\mathfrak{S}_q}(G)| = 4 q \varphi(q/2)$ and the denominator in $\mathcal{P}_{f_2}$ is $4 q \varphi(q/2)$ rather than $5 q \varphi(q/2)$. (The companion equivalence-class count $q!$ in the subsequent Proposition on line 1401 is unaffected, since the centralizer fiber $\mathcal{N}(1, 0, 0, 1)$ belongs to the four nonempty families.)
- **Lean counterexamples**:
  - `enumeration_hk2_erratum_ne` in `Papers/arxiv_2608_28118/HK2Enum.lean` proves `(4 * 2 ^ l)! ^ 2 / (4 * (4 * 2 ^ l) * Nat.totient (2 * 2 ^ l)) ≠ (4 * 2 ^ l)! ^ 2 / (5 * (4 * 2 ^ l) * Nat.totient (2 * 2 ^ l))` for all $\ell \ge 2$.
  - `enumeration_hk2_erratum_l2` specializes this disproof to $\ell = 2$ ($q = 16$).
- **Amended statements in Lean**: `natCard_normalizer_hk2Group` (`|N_{S_q}(G)| = 4 * (4 * 2 ^ l) * φ(2 * 2 ^ l)`) and `natCard_sameForm_hk2Group` (`(4 * 2 ^ l)! ^ 2 / (4 * (4 * 2 ^ l) * φ(2 * 2 ^ l))`) in `Papers/arxiv_2608_28118/HK2Enum.lean`.

### 3. Section 4, Lemma `G_conjugate`, Proof Equation `(eH3)` (`LPP.tex`, lines 749–752)

- **Source statement (proof step)**: Under the hypotheses of Lemma `G_conjugate` ($q = p^n$, $b = \prod_{i=0}^{p^{n-r_2}-1}(c_{i p^{r_2}}, \dots, c_{i p^{r_2} + p^{r_2} - 1})$, $a b a^{-1} = b^r$, $\gcd(r, |b|) = 1$, and regular $\langle a, b \rangle$), writing $a(c_0) = c_{i_1 p^{r_2} + (j_1 r) \bmod p^{r_2}}$ and inductively $a(c_{i_u p^{r_2} + (j_u r) \bmod p^{r_2}}) = c_{i_{u+1} p^{r_2} + (j_{u+1} r) \bmod p^{r_2}}$, Equation `(eH3)` asserts that for $1 \le u \le p^{n-r_2} - 2$ and $0 \le k \le p^{r_2} - 1$,
  $$a\!\left(c_{i_u p^{r_2} + (j_u + k) r \bmod p^{r_2}}\right) = c_{i_{u+1} p^{r_2} + (j_{u+1} + k) r \bmod p^{r_2}}$$
  (and similarly propagates the missing factor of $r$ into lines 754–804).
- **Note**: Shifting the index by $kr \pmod{p^{r_2}}$ inside block $i_u$ applies $b^{kr}$, and since $a b^{kr} = b^{kr^2} a$, the resulting offset in block $i_{u+1}$ is $(j_{u+1} + kr)r \bmod p^{r_2}$ rather than $(j_{u+1} + k)r \bmod p^{r_2}$.
- **Lean counterexample**: `eH3_erratum_counterexample_fin27` in `Papers/arxiv_2608_28118/Witnesses.lean` constructs explicit permutations `eH3CounterexampleA` and `eH3CounterexampleB` on `Fin (3 ^ 3)` ($p = 3, n = 3, r_1 = 2, r_2 = 2, r = 7$) satisfying every standing and local hypothesis of Lemma `G_conjugate`, with $(i_1, j_1) = (1, 0)$ and $(i_2, j_2) = (2, 0)$, where for $u = 1$ and $k = 1$ Equation `(eH3)` predicts `a 16 = 25` whereas `a 16 = 22` (matching `(j₂ + k * r) * r = 49 ≡ 4 (mod 9)`).
- **Statement status & proof in Lean**: The statement of Lemma `G_conjugate` itself holds without modification; `conjugate_of_same_relations` in `Papers/arxiv_2608_28118/Conjugacy.lean` proves it directly from the normal-form orbit bijection `(k, u) ↦ (b ^ k * a ^ u) x₀` without appealing to `(eH3)`.

## Source & Attribution

- **Title**: *Enumeration of certain permutation group polynomials*
- **Author(s)**: Sartaj Ul Hasan, Ramandeep Kaur, Hridesh Kumar
- **Copyright**: Copyright © 2026 Sartaj Ul Hasan, Ramandeep Kaur, Hridesh Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.28118v1 (`arXiv:2608.28118v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, lemmas, and theorems in Sections 1–4 of the preprint `arXiv:2608.28118` (`LPP.tex`) in Lean 4 with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no custom or additional Lean axioms.

Where verification of Section 4 uncovered mathematical discrepancies in the compiled preprint (Lemma `HK2`, Theorem `Enumeration_HK2`, and proof Equation `(eH3)` inside Lemma `G_conjugate`), formal Lean counterexamples on genuine carriers and sharp amended theorems are documented in `## Formalization Notes` and proved unconditionally in Lean with standard Lean axioms.

## Module Map

- **`Papers/arxiv_2608_28118.lean`**: Top-level umbrella re-exporting all eight submodules below.
- **`Papers/arxiv_2608_28118/Preliminaries.lean`** (Sections 1–2):
  - Reduced multivariate polynomials over finite fields (`TauCeti.reducedMvPolySubmodule`, `TauCeti.reducedMvPolyEvalEquiv`), local permutation polynomials (`evalExcept`, `IsLocalPermutation`), orthogonal systems and orthogonal pairs (`IsOrthogonalSystem`, `IsOrthogonalPair`).
  - Equivalence between reduced bivariate LPPs and Latin squares preserving orthogonality (`ReducedBivariateLPP`, `reducedBivariateLPP_degreeOf_lt`, `reducedBivariateLPPEquivLatinSquare`, `isOrthogonalPair_iff_latinSquare_orthogonal`).
  - Permutation polynomial tuples and Lemma `tpl` (`IsPPTuple`, `bivariateLPPEquivPPTuple`).
  - LPP equivalence, permutation group polynomials, associated regular subgroups, same-form equivalence (`LPPEquiv`, `IsPermutationGroupPoly`, `associatedSubgroup`, `SameForm`).
  - Simple intersection Definitions `D21`–`D22` and Lemma `L21` (`SimpleIntersectUni`, `SimpleIntersectLPP`, `companionPoly`, `companion_of_simpleIntersectLPP`).
  - Conjugacy of associated subgroups (`exists_conj_associatedSubgroup_of_lppEquiv`, `sameForm_of_lppEquiv`) and equivalence-class enumeration Lemma `Equivalent_PGP` (`natCard_equivPGP`, `card_equivPGP`).
- **`Papers/arxiv_2608_28118/Conjugacy.lean`** (Section 4 general conjugacy and normalizer-fiber machinery):
  - Canonical block-cycle permutations (`blockEquiv`, `canonicalBlockPerm`, `orderOf_canonicalBlockPerm`).
  - Lemma `G_conjugate` (`conjugate_of_same_relations`), proved directly from normal-form orbit bijections without proof Equation `(eH3)`.
  - General regular-subgroup conjugacy Remark `R_conjugate` (`exists_conj_eq_of_mulEquiv_of_fixedPointFree`).
  - Normalizer fibers (`normalizerPiece`, `normalizerPieceFinset`), disjoint union decomposition (`normalizer_closure_pair_eq_biUnion`, `centralizer_closure_pair_eq_normalizerPiece`, `card_normalizer_closure_pair`), and conjugate-subgroup counting (`card_conjugates_eq_factorial_div_normalizer`).
- **`Papers/arxiv_2608_28118/OddCharGroup.lean`** (Section 3 group construction):
  - Explicit generators `a`, `b_k`, and `b` on `Fin (p ^ 3)` (`oddCharAFin`, `oddCharBkFin`, `oddCharBFin`), Lemmas `RR1`–`RR2` (`oddCharAFin_mul_bFin`, `oddCharAFin_pow_eq_bFin_pow`), and Theorem `T31` (`oddCharGroupFin`, `card_oddCharGroupFin`, `oddCharGroupFin_fixedPointFree`).
  - Transported field actions (`oddCharA`, `oddCharB`, `oddCharGroup`), non-commutativity (`not_isMulCommutative_oddCharGroup`), and odd-prime-cube vs power-of-two obstruction (`prime_cube_ne_two_pow`).
- **`Papers/arxiv_2608_28118/OddCharEnum.lean`** (Sections 3–4 odd-characteristic companion and enumeration):
  - Explicit tuple indexing and PGP (`oddCharTupleEquiv`, `oddCharPPTuple`, `oddCharPGP`) and inequivalence Proposition (line 516: `oddChar_inequivalence`).
  - Univariate Lagrange-interpolated companion polynomial and orthogonal pair construction Theorem `T34` (`oddCharCompanionUniPoly`, `isPermutation_oddCharCompanionUniPoly`, `simpleIntersectLPP_oddCharCompanionUniPoly`, `isOrthogonalPair_oddCharPGP`).
  - Normalizer fiber bounds and exact characterization Lemmas `Atmost_lemma_T31` and `Atleast_lemma_T31` (`natCard_oddCharNormalizerPiece_le`, `oddCharNormalizerPiece_nonempty_iff`, `natCard_oddCharNormalizerPiece_eq`).
  - Same-form enumeration Theorem `Enumeration_T31` (`natCard_normalizer_oddCharGroup`, `natCard_sameForm_oddCharGroup`) and equivalence-class Proposition (line 1157: `natCard_centralizer_oddCharGroup`, `natCard_equiv_oddCharGroup`).
- **`Papers/arxiv_2608_28118/HK1Enum.lean`** (Sections 2 & 4, `HK1` family):
  - Subgroup construction Lemma `HK1` (`hk1Cycle1`, `hk1Cycle2`, `hk1AFin`, `hk1BFin`, `hk1GroupFin`, `hk1GroupFin_fixedPointFree`, `hk1PGP`, `exists_hk1PGP_of_card_eq`).
  - Lemmas `Atmost_lemma_HK1` and `Atleast_lemma_HK1`, Theorem `Enumeration_HK1` (`card_normalizer_hk1Group`, `natCard_sameForm_hk1Group`), and Proposition `Cor_HK1` (`card_centralizer_hk1Group`, `natCard_equiv_hk1Group`).
- **`Papers/arxiv_2608_28118/HK2Enum.lean`** (Sections 2 & 4, `HK2` family):
  - Subgroup construction Lemma `HK2` (`hk2Cycle1`, `hk2Cycle2`, `hk2AFin`, `hk2BFin`, `hk2GroupFin`, `hk2GroupFin_fixedPointFree`, `hk2PGP`, `exists_field_hk2PGP`).
  - Disproof of the `(0, q/4, 1, j_2)` normalizer branch (`hk2NormalizerPiece_zero_k_eq_empty`, `lemma_hk2_erratum_counterexample_fin16`) and disproof of the `5 q φ(q/2)` denominator (`enumeration_hk2_erratum_ne`, `enumeration_hk2_erratum_l2`).
  - Amended Lemma `Lemma_HK2` (`natCard_hk2NormalizerPiece_le`, `hk2NormalizerPiece_nonempty_iff`, `natCard_hk2NormalizerPiece_eq`), amended Theorem `Enumeration_HK2` (`natCard_normalizer_hk2Group`, `natCard_sameForm_hk2Group`), and equivalence-class Proposition (line 1401: `natCard_centralizer_hk2Group`, `natCard_equiv_hk2Group`).
- **`Papers/arxiv_2608_28118/HK3Enum.lean`** (Sections 2 & 4, `HK3` family):
  - Subgroup construction Lemma `HK3` (`hk3Cycle1`, `hk3Cycle2`, `hk3AFin`, `hk3BFin`, `hk3GroupFin`, `hk3GroupFin_fixedPointFree`, `hk3PGP`, `exists_field_hk3PGP`).
  - Normalizer fiber Lemma (line 1407: `natCard_hk3NormalizerPiece_le`, `nonempty_hk3NormalizerPiece_iff`, `hk3NormalizerPiece_nonempty_and_card`), Theorem `Enumeration_HK3` (`card_normalizer_hk3Group`, `natCard_sameForm_hk3Group`), and equivalence-class Proposition (line 1438: `card_centralizer_hk3Group`, `natCard_equiv_hk3Group`).
- **`Papers/arxiv_2608_28118/Witnesses.lean`** (Joint non-vacuity and formalization notes witnesses):
  - Concrete finite-field joint non-vacuity theorems on `GaloisField 3 3` (`oddChar_witness_gf27`), `GaloisField 2 3` (`hk1_witness_gf8`), and `GaloisField 2 4` (`hk2_witness_gf16`, `hk3_witness_gf16`).
  - Explicit `Fin (3 ^ 3)` counterexample to proof Equation `(eH3)` inside Lemma `G_conjugate` (`eH3_erratum_counterexample_fin27`).
