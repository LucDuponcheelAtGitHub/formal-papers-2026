# Formalization of `arXiv:2601.07776v1`: *On wall-crossing coordinates in Cerf theory*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Four local sign/normalization/typographical discrepancies in `arXiv:2601.07776v1` (E1: `∂₀` sign in
Example 2.1 vs. $P_{w_0}(0)$; E2: $(2,2)$-entry of the middle matrix in `eq:Bruhat2strands1`
(eq. (3.1)), sign of $\beta_2$ in $\mathrm{SL}_2$, and $\mathrm{sgn}_1 = -1$ in §3.1; E3:
$\delta^{-1}$ prefactors and matrix entries in $U_1, R, U_2$ in §3.2; E4: strand count prose and
signs of $\beta_2, \beta_3$ in the product display of §3.3) are documented with machine-checked
counterexamples in `Papers/arxiv_2601_07776/Errata.lean` and detailed in
`## Formalization Notes`.

This note documents minor sign, normalization, and typographical discrepancies identified while
formalizing Roger Casals, *"On wall-crossing coordinates in Cerf theory"* (`arXiv:2601.07776v1`).
Every item below is a local discrepancy in a concrete example or formula that admits a direct
repair preserving the Main Comparison Lemma (`0_introduction.tex`, eq. (1.1)) and all structural
results of the paper. Each discrepancy is accompanied by a machine-checked counterexample over `ℚ`
under standard Lean axioms in `Papers/arxiv_2601_07776/Errata.lean` and a proved repair in
`Papers/arxiv_2601_07776/Pinning.lean` or `Papers/arxiv_2601_07776/Examples.lean`.

### E1. Leftmost Morse Differential Sign (`1_Coordinates.tex:11` vs. `1_Coordinates.tex:97`)

- **Compiled source**: In Example 2.1 (`1_Coordinates.tex:11`, `ex:leftmost_differential`), the
  leftmost Morse differential $\partial$ (at $x_0$ just to the right of the left cusps) is written
  in 1-indexed coordinates as $\partial(p_i) = (-1)^{i+1} q_{w_0(i)}$ for $i \in [1, n]$ (in
  0-indexed coordinates $c = i - 1 \in \{0, \dots, n - 1\}$, $e_c \mapsto (-1)^c e_{w_0(c)}$,
  formalized as `longestDiffEx21`). In `1_Coordinates.tex:97` (`eq:differentials_crossing2`,
  eq. (2.7)), this $\partial_0$ is identified with $P_{w_0}(0)$, the product of elementary pinning
  matrices $s_i = P_i(0)$ (`1_Coordinates.tex:42-43, 81`, with $2 \times 2$ block
  $\begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$) along a reduced word for $w_0$.
- **Note**: Evaluating $P_{w_0}(0)$ on the Garside half-twist word
  (`differentialMatrix_halfTwistWord_zero` in `Pinning.lean` / `BraidDifferential.lean`) yields
  $$P_{w_0}(0)(e_c) = (-1)^{n - 1 - c} e_{w_0(c)},$$
  so $P_{w_0}(0) = (-1)^{n-1} \partial_0^{\mathrm{Ex2.1}}$ (`longestPinningP_eq_smul_longestDiffEx21`).
  They agree when $n$ is odd (`longestPinningP_three_eq_longestDiffEx21`), but differ by $-1$
  whenever $n$ is even (`erratum1_longestPinningP_ne_longestDiffEx21_even` for $n = 2, 4$).
  Using $\partial_0^{\mathrm{Ex2.1}}$ in $\partial_k = P_{\beta_{\le k}}(z)\partial_0^{\mathrm{Ex2.1}}$
  would cancel the factor $(-1)^{i_k^*(n-1)}$ in `eq:mainidentity` (`comparisonLemma_ex21`).
- **Resolution**: Using $\partial_0 = P_{w_0}(0)$ (`longestPinningP`) in `eq:differentials_crossing2`
  (equivalently, $\partial_0(p_i) = (-1)^{n - i} q_{w_0(i)}$ in Example 2.1) makes
  `eq:mainidentity` (eq. (1.1)) hold verbatim with
  $\mathrm{sgn}_k = (-1)^{\lfloor i_k^*/2 \rfloor + i_k^*(n - 1)}$
  (`comparisonLemma` in `ComparisonLemma.lean`).

### E2. $\mathrm{SL}_2$ Open-Bruhat Middle Matrix and 2-Stranded Sign (`2_Examples.tex:28, 38-41, 72`)

- **Compiled source**: In Section 3.1 (`2_Examples.tex:28, 38-41`, `eq:Bruhat2strands1`, eq. (3.1)),
  for $g = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{SL}_2$ with $c \neq 0$, the
  middle monomial factor is printed as
  $$\begin{pmatrix} 0 & b - \frac{ad}{c} \\ c & 1 \end{pmatrix} = \begin{pmatrix} 0 & -\frac{1}{c} \\ c & 1 \end{pmatrix}.$$
  In `2_Examples.tex:72`, the text then states that the Bruhat numbers of $g$ are $c$ and $1/c$
  when $c \neq 0$, and that for $\beta = \sigma_1^l$ the right-hand side of `eq:mainidentity` is
  $\beta_1(f_k) = (\partial_k)_{1,0}$, coinciding with the upper-left entry $A_k(z_1, \dots, z_k)$
  of $B_{\sigma_1^k}(z_1, \dots, z_k)$.
- **Note**:
  1. The $(2,2)$-entry of the middle matrix in `eq:Bruhat2strands1` is printed as $1$ instead of $0$:
     for $g = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Q})$, the
     printed product has $(2,2)$-entry $2 \neq 1$ (`erratum2_sl2_middle_matrix_counterexample`).
  2. Since $\det(w_0 \mathrm{diag}(\beta_1, \beta_2)) = -\beta_1 \beta_2 = 1$ in $\mathrm{SL}_2$,
     the second Bruhat number is $\beta_2 = -1/c$ rather than $1/c$.
  3. For $n = 2$ and $i_k = i_k^* = 1$, the sign in `eq:mainidentity` is
     $\mathrm{sgn}_k = (-1)^{\lfloor 1/2 \rfloor + 1 \cdot (2 - 1)} = -1$, and indeed
     $(\partial_k)_{1,0} = -A_k(z_1, \dots, z_k)$ (`erratum2_twoStrand_bruhatNumber_and_sign`
     at $\beta = [\sigma_1]$, $z = (1)$).
- **Resolution**: Replacing the $(2,2)$-entry $1$ by $0$ in `eq:Bruhat2strands1` yields the exact
  factorization $g = \begin{pmatrix} 1 & a/c \\ 0 & 1 \end{pmatrix} W_0 \mathrm{diag}(c, -c^{-1}) \begin{pmatrix} 1 & d/c \\ 0 & 1 \end{pmatrix}$
  (`sl2_openBruhat_factorization`, `sl2_inOpenBruhatCell_and_bruhatNumbers`), and including
  $\mathrm{sgn}_k = -1$ gives $A_k(z) = -\beta_1(f_k) = -(\partial_k)_{1,0}$
  (`twoStrand_comparisonLemma` in `Examples.lean`).

### E3. 3-Stranded Open-Bruhat Factorization Factors (`2_Examples.tex:90-110`)

- **Compiled source**: In Section 3.2 (`2_Examples.tex:90-110`), for
  $\beta = \sigma_1\sigma_2\sigma_1\sigma_2\sigma_1^2\sigma_2^2\sigma_1$ at $k = 7$, the text
  defines $U_1 := \delta^{-1}(\cdots)$, $R := \delta^{-1}\begin{pmatrix} 0 & 0 & 1 \\ 0 & \Delta_2 & 0 \\ \delta^2 & 0 & 0 \end{pmatrix}$,
  and $U_2 := \delta^{-1}(\cdots)$, and states $\partial_7 = U_1 R U_2$ with lower-left entry
  $\beta_1(f_x) = \delta$.
- **Note**:
  1. Multiplying $U_1$ and $U_2$ by $\delta^{-1}$ makes their diagonal entries $\delta^{-1} \neq 1$
     whenever $\delta \neq 1$ (so they are not upper unitriangular) and introduces an extra
     $\delta^{-2}$ prefactor in $U_1 R U_2$ (`erratum3_literal_U1_not_unitriangular` at
     $z_1 = (0, 2, 0, \dots, 0)$, where $\delta = 2$).
  2. Even without the $\delta^{-1}$ prefactors on $U_1$ and $U_2$, $\det(R) = -\Delta_2/\delta \neq 1$
     in general (e.g., $\det(R) = 2 \neq 1$ at $z_2 = (0, 1, 1, 0, 0, 1, 1, 0, 0)$, where $\delta = 1$
     and $\Delta_2 = -2$; `erratum3_literal_R_det_and_entry_mismatch`), the $(1,2)$-entry of $U_1$
     requires denominator $\Delta_2$ while its $(1,3)$-entry is $(z_2 z_5 - 1)/\delta$ and its
     $(2,3)$-entry has the opposite sign $(z_2 z_4 - z_3)/\delta$ (rather than $z_3 - z_2 z_4$),
     and the $(1,2)$-entry of $U_2$ has the opposite sign $-z_5 z_6 z_1 + z_1 - (1 - z_1 z_4)z_7$
     divided by $\delta$ (with $(1,3)$ divided by $\delta$ and $(2,3)$ divided by $\Delta_2$).
- **Resolution**: `threeStrand_repaired_bruhat_factorization` and `threeStrand_bruhatNumbers7` in
  `Examples.lean` establish the exact $\mathrm{SL}_3$ factorization
  $\partial_7 = U_1 W_0 \mathrm{diag}(\delta, \Delta_2/\delta, -\Delta_2^{-1}) U_2$ with
  $U_1, U_2 \in U$ and $\beta_1 = \delta$, $\beta_2 = \Delta_2/\delta$, $\beta_3 = -\Delta_2^{-1}$,
  confirming $A_7(z) = \delta = \beta_1(f_x)$.

### E4. 4-Stranded Braid Strand Count and Individual Bruhat-Number Signs (`2_Examples.tex:123, 147`)

- **Compiled source**: In Section 3.3 (`2_Examples.tex:123`), the text refers to
  $\beta = \sigma_1\sigma_2\sigma_3\sigma_1\sigma_3\sigma_2\sigma_1\sigma_3\sigma_2^2\sigma_1$ as a
  "3-stranded braid word", and in `2_Examples.tex:147` writes
  $$\beta_1(f_x)\beta_2(f_x)\beta_3(f_x) = \delta_1 \cdot \frac{\delta_2}{\delta_1} \cdot \frac{\delta_3}{\delta_2} = \delta_3.$$
- **Note**:
  1. Since $\sigma_3$ occurs in $\beta$, the braid word requires $n = 4$ strands rather than $3$
     (`erratum4_fourStrand_cannot_embed_3`).
  2. The southwest principal minors of $\partial_7$ are $\Delta_1^{\mathrm{sw}}(\partial_7) = \delta_1$,
     $\Delta_2^{\mathrm{sw}}(\partial_7) = \delta_2$, and $\Delta_3^{\mathrm{sw}}(\partial_7) = -\delta_3$
     (`fourStrand_swMinors7`). By $\beta_{j+1} = (-1)^j \Delta_{j+1}^{\mathrm{sw}} / \Delta_j^{\mathrm{sw}}$,
     the individual Bruhat numbers are $\beta_1 = \delta_1$, $\beta_2 = -\delta_2/\delta_1$,
     $\beta_3 = -\delta_3/\delta_2$, and $\beta_4 = \delta_3^{-1}$. All four anti-diagonal entries
     of the displayed rook matrix $R$ in `2_Examples.tex:138-145` already match these exact signs,
     whereas the factorized product display in `2_Examples.tex:147` omits both minus signs on
     $\beta_2$ and $\beta_3$. At $z_4 = (0, 0, 0, 1, 0, \dots, 0)$, $\beta_2 = -1 \neq 1 = \delta_2/\delta_1$
     and $\beta_3 = 1 \neq -1 = \delta_3/\delta_2$ (`erratum4_bruhatNumbers_sign_mismatch`).
- **Resolution**: The two minus signs cancel in the product
  $\beta_1\beta_2\beta_3 = \delta_1 (-\delta_2/\delta_1)(-\delta_3/\delta_2) = \delta_3$, and
  $\mathrm{sgn}_7 = (-1)^{\lfloor 3/2 \rfloor + 3 \cdot 3} = 1$, so `eq:mainidentity` holds
  (`fourStrand_bruhatNumbers7` in `Examples.lean`).

### Minor Subscript Note (`1_Coordinates.tex:101, 103, 113, 114, 127`)

In `1_Coordinates.tex:101, 103, 113, 114, 127`, the product $P_{i_k}(z_k) \cdots P_{i_1}(z_1)$ from
`1_Coordinates.tex:95` (`eq:differentials_crossing2`, eq. (2.7)) and `1_Coordinates.tex:130` is
typeset with $z_{i_k}$ in place of $z_k$ on the leftmost factor. The formalization uses $z_k$
(`z ⟨k, hk⟩`) throughout, matching `eq:differentials_crossing2` and Section 3.

## Source & Attribution

- **Title**: *On wall-crossing coordinates in Cerf theory*
- **Author(s)**: Roger Casals
- **Copyright**: Copyright © 2026 Roger Casals (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.07776 (`arXiv:2601.07776v1`); arXiv math.GT
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes Roger Casals's paper *"On wall-crossing coordinates in Cerf theory"*
(`arXiv:2601.07776v1`, `math.GT`) in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). All declarations live inside `namespace Papers.arxiv_2601_07776`
and build directly on canonical carriers from `Mathlib` (`Matrix`, `SpecialLinearGroup`,
`GeneralLinearGroup`, `MvPolynomial`, `FractionRing`, `AlgebraicGeometry.Scheme`), `TauCeti`
(`BraidGroup`, `upperUnitriangularGroup`, `permutationGL`, `diagGL`, `Matrix.IsUpperUnitriangular`,
`Matrix.exists_blockLDU_iff`), and `PaperLib` (`PaperLib.AlgebraicGeometry.FlagVariety.BraidVariety`).

The formalization covers 100% of the compiled mathematical content of `main.tex` (where
`0_introduction.tex` is compiled as Section 1, `1_Coordinates.tex` as Section 2, and
`2_Examples.tex` as Section 3, including the two figures `figures/FrontsBeta.pdf` and
`figures/Handleslide_Crossings.pdf`; `3_Questions.tex` is commented out in `main.tex` and marked
ignored in `00README.json`):

1. **Explicit $\mathrm{SL}_n$ Pinning & Braid Representation (`Pinning.lean`)**: positive braid
   words `PositiveBraidWord n` and `toBraidGroup : PositiveBraidWord n → BraidGroup n`, elementary
   pinning matrices `pinningX` ($x_i(z)$), `pinningB` ($B_i(z)$, via
   `BraidVariety.braidGeneratorMatrix`), `pinningP` ($P_i(z)$), and `pinningS` ($s_i = P_i(0)$)
   with `det = 1`, relations $P_i(z)B_i(z) = 1$ and $s_i x_i(-z) = P_i(z)$, the braid-group
   homomorphism `pinningSSLHom : BraidGroup n →* SLₙ(R)`, and the longest-element lifts
   `longestPinningP` ($P_{w_0}(0)$), `longestDiffEx21` (Example 2.1), and `longestUnsigned` ($W_0$).
2. **Braid Products, Differential Transport & Half-Twist (`BraidDifferential.lean`)**: ordered
   products `braidMatrix` ($B_\beta(z)$, via `BraidVariety.braidWordMatrix`) and
   `differentialMatrix` ($P_\beta(z)$) with $P_\beta(z) B_\beta(z) = 1$, iterated Morse
   differentials `iteratedDifferential` ($\partial_k = P_{i_k}(z_k) \cdots P_{i_1}(z_1) P_{w_0}(0)$),
   inductive step $\partial_{k+1} = P_{i_{k+1}}(z_{k+1})\partial_k$, and evaluation of $P_{w_0}(0)$
   on the Garside half-twist word (`differentialMatrix_halfTwistWord_zero`).
3. **Principal Minors, Open Bruhat Cell & Bruhat Numbers (`MinorsAndBruhat.lean`)**: northwest,
   southeast, and southwest principal minors (`nwMinor`, `seMinor`, `swMinor`), Example 2.2 on the
   open Bruhat cell (`swMinor_openBruhat_normalForm`, `swMinor_openBruhat_normalForm_eq_nwMinor`),
   minor transformations across $W_0$, $P_{w_0}(0)$, and $\partial_0^{\mathrm{Ex2.1}}$, Jacobi's
   complementary minor identity `seMinor_eq_det_mul_nwMinor_inv`
   ($\Delta_m^{\mathrm{se}}(M) = (\det M)\Delta_{n-m}^{\mathrm{nw}}(M^{-1})$), the open Bruhat
   cell `InOpenBruhatCell` ($U w_0 T U \subseteq \mathrm{GL}_n(K)$) characterized by non-vanishing
   southwest principal minors (`inOpenBruhatCell_iff_forall_swMinor_ne_zero`), uniqueness of the
   torus factor (`diag_eq_of_openBruhat_eq`), invariance of Bruhat numbers under left
   upper-unitriangular multiplication (`bruhatNumber_mul_left_upperUnitriangular`), and the
   product/ratio formulas `prod_bruhatNumber_eq_swMinor` and `bruhatNumber_eq_swMinor_div`.
4. **Braid Varieties & Initial Cluster Variables (`BraidVariety.lean`)**: canonical `PaperLib`
   braid variety ideal `braidVarietyIdeal`, coordinate ring `BraidVarietyCoordRing`
   ($R[X(w_0\beta)]$), affine scheme `braidVarietyScheme` ($X(w_0\beta) \subseteq \mathrm{Spec}\,R[z_1,\dots,z_l]$),
   pointwise variety `InBraidVariety` and `evalHomOfInBraidVariety`, anti-lower-triangular
   characterization (`inBraidVariety_iff_braidMatrix_antiLower_eq_zero`), Cerf right-cusp
   cancellation characterization (`inBraidVariety_iff_upperTriangular_finalDifferential`,
   `isUnit_diag_finalDifferential_of_inBraidVariety`, Remark 2.5(ii)), universal non-vacuity
   `inBraidVariety_halfTwistWord_zero`, and initial cluster variables `clusterVarEval`,
   `clusterVarPoly`, `clusterVarRegular` depending only on the first $k + 1$ variables
   (`clusterVarPoly_vars_subset`).
5. **The Main Comparison Lemma (`ComparisonLemma.lean`)**: handleslide invariance of Bruhat
   numbers (`bruhatNumber_handleslide_invariant`, Remark 2.3(i)), Lemma 2.4
   (`prod_bruhatNumber_iteratedDifferentialGL`), the Comparison Lemma (`comparisonLemma`,
   `prod_bruhatNumber_eq_sgn_mul_clusterVarEval`, `comparisonLemma_coordRing`, eq. (1.1)) with
   exact sign $\mathrm{sgn}_k = (-1)^{\lfloor i_k^*/2 \rfloor + i_k^*(n - 1)}$, variants for
   Example 2.1 (`comparisonLemma_ex21`) and unsigned $W_0$ (`comparisonLemma_unsigned`),
   integrality/polynomiality over $\mathbb{Z}$ (`prod_bruhatNumber_eq_eval_clusterVarPoly`,
   Remark 2.5(i)), unconditional non-vacuity over arbitrary fields
   (`exists_inOpenBruhatCell_forall_prefix` and `exists_inBraidVariety_and_inOpenBruhatCell_witness`),
   and the generic Comparison Lemma over $\mathbb{Q}(z_1, \dots, z_l)$ (`comparisonLemma_generic`).
6. **Section 3 Worked Examples & Figure 1 (`Examples.lean`)**:
   - §3.1: explicit $\mathrm{SL}_2(K)$ open-Bruhat and Borel factorizations
     (`sl2_openBruhat_factorization`, `sl2_borel_factorization`), 2-stranded Comparison Lemma
     (`twoStrand_comparisonLemma`), and signed Euler continuants (`eulerContinuant`,
     `twoStrand_clusterVar_eq_eulerContinuant`, Remark 3.1).
   - §3.2: 3-stranded braid $\beta = \sigma_1\sigma_2\sigma_1\sigma_2\sigma_1^2\sigma_2^2\sigma_1$
     at $k = 7$ (`threeStrandDifferential7_eq`, `threeStrandBraidMatrix7_eq`,
     `threeStrand_clusterVar7_eq_delta`, `threeStrand_swMinors7`,
     `threeStrand_repaired_bruhat_factorization`, `threeStrand_bruhatNumbers7`,
     `threeStrand_example_openBruhat_witness`).
   - §3.3: 4-stranded braid $\beta = \sigma_1\sigma_2\sigma_3\sigma_1\sigma_3\sigma_2\sigma_1\sigma_3\sigma_2^2\sigma_1$
     at $k = 7$ (`fourStrandDifferential7_eq`, `fourStrandBraidMatrix7_eq`,
     `fourStrand_clusterVar7_eq_delta3`, `fourStrand_swMinors7`, `fourStrand_bruhatNumbers7`,
     `fourStrand_example_openBruhat_witness`).
   - Figure 1 & Remark 2.5(i): 16-crossing braid word `fig1BraidWord` and proof that individual
     Bruhat numbers are not polynomials (`remark2_5_bruhatNumber_not_polynomial`).
7. **Source Discrepancies (`Errata.lean` & `## Formalization Notes`)**: formal counterexamples in `ℚ` and
   repairs for four local formula/sign discrepancies (E1–E4) in `1_Coordinates.tex` and
   `2_Examples.tex`.

## Module Map

| Module | Source Reference | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2601_07776.lean` | Root umbrella | Re-exports all modules in `Papers.arxiv_2601_07776` |
| `Papers/arxiv_2601_07776/Pinning.lean` | §2.1–§2.3, Ex. 2.1, eqs. (2.1)–(2.7) | `PositiveBraidWord`, `toBraidGroup`, `complementaryIndex`, `pinningX`, `pinningB`, `pinningP`, `pinningS`, `pinningSSLHom`, `longestPinningP`, `longestDiffEx21`, `longestUnsigned` |
| `Papers/arxiv_2601_07776/BraidDifferential.lean` | §2.2–§2.3, eqs. (2.3), (2.6)–(2.7) | `braidMatrix`, `differentialMatrix`, `iteratedDifferential`, `iteratedDifferential_succ`, `halfTwistWord`, `differentialMatrix_halfTwistWord_zero` |
| `Papers/arxiv_2601_07776/MinorsAndBruhat.lean` | §2.2–§2.4, Ex. 2.2, Lem. 2.4 | `nwMinor`, `seMinor`, `swMinor`, `swMinor_openBruhat_normalForm_eq_nwMinor`, `swMinor_mul_longestPinningP`, `seMinor_eq_det_mul_nwMinor_inv`, `InOpenBruhatCell`, `bruhatNumber`, `prod_bruhatNumber_eq_swMinor`, `bruhatNumber_eq_swMinor_div` |
| `Papers/arxiv_2601_07776/BraidVariety.lean` | §1.2, §2.4, Rem. 2.5(ii) | `braidVarietyIdeal`, `BraidVarietyCoordRing`, `braidVarietyScheme`, `InBraidVariety`, `evalHomOfInBraidVariety`, `inBraidVariety_iff_braidMatrix_antiLower_eq_zero`, `inBraidVariety_iff_upperTriangular_finalDifferential`, `clusterVarEval`, `clusterVarPoly`, `clusterVarRegular`, `clusterVarPoly_vars_subset` |
| `Papers/arxiv_2601_07776/ComparisonLemma.lean` | §1.2 eq. (1.1), §2.3–§2.4, Rem. 2.3(i), Rem. 2.5(i) | `bruhatNumber_handleslide_invariant`, `comparisonLemma`, `prod_bruhatNumber_eq_sgn_mul_clusterVarEval`, `comparisonLemma_coordRing`, `comparisonLemma_generic`, `prod_bruhatNumber_eq_eval_clusterVarPoly`, `exists_inOpenBruhatCell_forall_prefix` |
| `Papers/arxiv_2601_07776/Examples.lean` | §3.1–§3.3, Fig. 1, Rem. 2.5(i), Rem. 3.1 | `sl2_openBruhat_factorization`, `sl2_borel_factorization`, `twoStrand_comparisonLemma`, `eulerContinuant`, `twoStrand_clusterVar_eq_eulerContinuant`, `threeStrand_repaired_bruhat_factorization`, `threeStrand_bruhatNumbers7`, `fourStrand_bruhatNumbers7`, `fig1BraidWord`, `remark2_5_bruhatNumber_not_polynomial` |
| `Papers/arxiv_2601_07776/Errata.lean` | `1_Coordinates.tex:11,97`, `2_Examples.tex` | `erratum1_longestPinningP_ne_longestDiffEx21_even`, `erratum2_sl2_middle_matrix_counterexample`, `erratum2_twoStrand_bruhatNumber_and_sign`, `erratum3_literal_U1_not_unitriangular`, `erratum3_literal_R_det_and_entry_mismatch`, `erratum4_fourStrand_cannot_embed_3`, `erratum4_bruhatNumbers_sign_mismatch` |
