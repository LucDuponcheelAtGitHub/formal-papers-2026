# EKR Results for Cuspidal Representations of $\mathrm{GL}_2(q)$ (`arXiv:2610.38472v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Jiaqi Liao's paper `arXiv:2610.38472v3` (`EKR06.tex`, compiled manuscript title *"EKR Results for Some Cuspidal Representations"*).

**Scope and axioms**: Every definition, construction, lemma, proposition, remark computation, and theorem in `EKR06.tex` is proved in `namespace Papers.arxiv_2610_38472` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external axiomatized pillars.

## Formalization Notes

All 12 substantive theorems, lemmas, and propositions of `arXiv:2610.38472v3` (`EKR06.tex`) are formalized directly as stated without substantive divergences or omissions.

## Source & Attribution

- **Title**: *EKR Results for Cuspidal Representations of $\mathrm{GL}_2(q)$* (compiled manuscript title: *EKR Results for Some Cuspidal Representations*)
- **Author(s)**: Jiaqi Liao
- **Copyright**: Copyright © 2026 Jiaqi Liao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.38472 (`arXiv:2610.38472v3`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview of Formalized Results

For an odd prime $p$, $f \ge 2$, $q = p^f$, $1 \le t < p$, a quadratic field extension $K/F$ with $|F| = q$, a cuspidal multiplicative character $\chi : K^\times \to \mathbb{C}^\times$ (meaning $\chi|_{K^1} \neq 1$, equivalently $\chi^q \neq \chi$), $\ell = |\chi(F^\times)|$, and $k = \min\{k' \ge t : k' \mid q - 1\}$, any $t$-intersecting subset $S \subseteq \mathrm{GL}_2(q)$ for a cuspidal representation $\rho$ satisfies:

$$\max |S| = \begin{cases}
|\mathrm{GL}_2(q)| / \ell, & \text{if } 2 \nmid \ell \text{ and } t = 1; \\
|\mathrm{GL}_2(q)| / (2\ell), & \text{if } \chi(-1) = 1 \text{ and either } t = 2 \text{ or } (t = 1 \text{ and } 2 \mid \ell); \\
|\mathrm{GL}_2(q)| / (k\ell(q + 1)), & \text{if } \chi(-1) = -1.
\end{cases}$$

The formalization builds on the canonical finite-field, general linear group, character-table, and spectral SDP carriers from `Mathlib`, `TauCeti`, and `PaperLib`:

- **Explicit cuspidal model (Theorem 2.1)**: `cuspidalFuncRep` acts on the $(q-1)$-dimensional space `cuspidalSubspace` ($\mathcal{S}_\chi$), satisfies the four Bruhat generator formulas (`cuspidalFuncRep_diag_inv`, `cuspidalFuncRep_upperRight`, `cuspidalFuncRep_weyl`, `cuspidalFuncRep_diag_norm`), matches `TauCeti.GL2CuspidalVirtualCharacter`, is isomorphic to `TauCeti.GL2Cuspidal`, and is irreducible (`isIrreducible_cuspidalFuncRep`).
- **Character table & spectral tools (Theorems 2.2, 2.3 (Babai), and 2.4 (Hoffman))**: Universe-polymorphic classification of irreducible characters of $\mathrm{GL}_2(q)$, all 16 character-table formulas on concrete representatives $c_1, c_2, c_3, c_4$, Babai's spectrum formula (`spectrum_real_groupDiffMatrix`), and Hoffman's weighted coclique bound (`indepNum_le_div_of_pairWeight`).
- **Fixed-space dimensions & intersecting subgroups (Lemmas 3.1–3.5)**: Evaluation of $\eta(g) = \dim_{\mathbb{C}} V^g$ on all four conjugacy-class families, subgroup constructions $K_1, K_2, B_t$ attaining the three extremal sizes, discrete-log divisibility, and character sums (Remarks 3.6–3.8).
- **Case analysis & main theorem (Sections 4.1–4.4, Lemma 4.1, Proposition 4.2, Theorem 1.1)**: Complete upper bounds in all four regimes (Babai + Hoffman in Cases 1 and 4, coset-difference matrix spectrum in Case 2, and a $2\ell$-clique double count in Case 3), unified in `isGreatest_ncard_isIntersectingFamily`, `sSup_ncard_isIntersectingFamily`, `main_theorem_cuspidalFuncRep`, and `main_theorem_gl2Cuspidal`, together with concrete prime-square non-vacuity witnesses across every regime (`nonVacuity_case1_odd_ell`, `nonVacuity_case2_even_ell_one`, `nonVacuity_case2_two`, `nonVacuity_case3_neg_one`).

## Module Map

| Module | Contents & Source Correspondence (`EKR06.tex`) |
|:--- |:--- |
| `Papers/arxiv_2610_38472.lean` | Root umbrella re-exporting all 12 submodules |
| `Papers/arxiv_2610_38472/FiniteFieldOrder.lean` | Indicator `propInd`, unit-circle subgroup `unitCircleSubgroup` ($\mathbb{K}^1$), relative coset order `cosetOrder`, compatible generators `exists_compatible_gens` |
| `Papers/arxiv_2610_38472/CuspidalCharParams.lean` | Parameters `charImgCard` ($\ell$), `charKerCard` ($m$), `IsCuspidalChar`, parity conditions (Remark 1.2), discrete-log divisibility (Lemma 3.5) |
| `Papers/arxiv_2610_38472/CharacterSums.lean` | Discrete-log character sums (Remarks 3.6–3.7), divisor threshold `minDvdThreshold` ($k$), difference-pair set `diffPairSet` ($U_x$), correlation `sigmaVal` ($\sigma_\alpha$, Remark 3.8) |
| `Papers/arxiv_2610_38472/SpectralGraphBounds.lean` | `groupDiffMatrix`, `charEigenvalue`, Babai's spectrum formula (Theorem 2.3), `pairWeightMatrix`, Hoffman's weighted coclique bound (Theorem 2.4) |
| `Papers/arxiv_2610_38472/CosetCayleyBounds.lean` | Coset-difference weight `cosetDiffWeight` and spectrum (Section 4.2), Cayley clique–coclique bound (Section 4.3) |
| `Papers/arxiv_2610_38472/GL2Conjugacy.lean` | Concrete representatives `gl2C1`–`gl2C4`, class sizes, exhaustion `exists_isConj_gl2ClassRep`, double-counted class sum (Theorem 2.2, Section 4.4) |
| `Papers/arxiv_2610_38472/GL2CharacterTable.lean` | Universe-polymorphic irreducible character classification `irreducibleCharacters_GL2_eq_union_univ` and all 16 character-table evaluations (Theorem 2.2) |
| `Papers/arxiv_2610_38472/FixedSpaceEta.lean` | Fixed-point dimension `eta`, `IsIntersectingFamily`, `derangementCayley`, character average `eta_eq_orderOf_inv_sum_character`, values on $c_1$–$c_4$ (Lemma 3.1) |
| `Papers/arxiv_2610_38472/CuspidalModel.lean` | Function-space model `cuspidalSubspace` ($\mathcal{S}_\chi$), `cuspidalFourier`, `cuspidalFuncRep`, generator actions, character match, equivalence to `TauCeti.GL2Cuspidal`, irreducibility (Theorem 2.1) |
| `Papers/arxiv_2610_38472/IntersectingFamilies.lean` | Attaining subgroups `subgroupK1` (Lemma 3.2), `subgroupK2` (Lemma 3.3), `subgroupBorelInter` (Lemma 3.4), upper bounds `card_le_case1`–`card_le_case3` (Sections 4.1–4.3) |
| `Papers/arxiv_2610_38472/Case4Spectrum.lean` | Torus weight `case4U`, class weight `case4Weight`, adjacency `case4Weight_eq_zero_of_le_eta` (Lemma 4.1), eigenvalues across $L_\alpha, S_\alpha, P_{\alpha,\beta}, W_\lambda$ (Proposition 4.2), spectral bound `-1` (Remark 4.3), `card_le_case4` (Section 4.4) |
| `Papers/arxiv_2610_38472/MainTheorem.lean` | Piecewise bound `mainMaxSize`, `isGreatest_ncard_isIntersectingFamily`, `main_theorem_cuspidalFuncRep`, `main_theorem_gl2Cuspidal` (Theorem 1.1), joint non-vacuity witnesses |
