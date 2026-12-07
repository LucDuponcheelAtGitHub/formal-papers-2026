# Matrices with Integer Eigenvalues for All Permutations of Coefficients (`arXiv:2601.01083v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer strictly to the compiled TeX source `eprint_integer_eigs_and_Pythagoras.tex` (`arXiv:2601.01083v2`, *Matrices with integer eigenvalues for all permutations of coefficients (thanks to Pythagoras!)*, Michael J. W. Hall, *Parabola* 61(3), 2025).

### 1. Rational Scaling Factor in Eq. (22) and Its Eigenvalue Remark

- **Location**: Section *Further properties and examples*, lines 222–226 (Eq. (22)).
- **Source statement**: For a Pythagorean triple $(r, s, t)$, the paper states that substituting $k = p/q$ and $l = qrs/(2p)$ into Eq. (13) and using the "multiplying factor $pq$" yields
  $$\{a, b, c, d\} = \left\{ pqt \pm p^2 \pm \frac{q^2 rs}{2} \right\},$$
  and remarks that the corresponding eigenvalues in Eq. (26) "must also be multiplied by $pq$".
- **Note**: Substituting $k = p/q$ and $l = qrs/(2p)$ into $\{(t \pm k \pm l)/2\}$ produces
  $$\left\{ \frac{t \pm p/q \pm qrs/(2p)}{2} \right\} = \frac{1}{2pq}\left\{ pqt \pm p^2 \pm \frac{q^2 rs}{2} \right\}.$$
  Thus the multiplying factor connecting Eq. (13) to Eq. (22) is $2pq$ rather than $pq$, and likewise all eigenvalues in Eq. (26) are scaled by $2pq$ rather than $pq$.
- **Machine-checked counterexamples and adjusted formulation** ([FamilyEigenvaluesAndErrata.lean](Papers/arxiv_2601_01083/FamilyEigenvaluesAndErrata.lean), [PropertiesAndFamilies.lean](Papers/arxiv_2601_01083/PropertiesAndFamilies.lean)):
  - `erratum1_counterexample_3_4_5_1_1`: for $(r, s, t) = (3, 4, 5)$ and $(p, q) = (1, 1)$, Eq. (22) produces `ratScaledQuad 3 4 5 1 1 = quad 12 0 10 (-2)`, whose initial matrix `mat2 12 0 10 (-2)` has complex eigenvalues $12$ and $-2$. Neither $1 \cdot 1 \cdot (5 + 3 + 4)/2 = 6$ nor $1 \cdot 1 \cdot (5 - (3 + 4))/2 = -1$ is an eigenvalue of `mat2 12 0 10 (-2)`.
  - `erratum1_noninteger_pq_3_4_5_1_2`: for $(r, s, t) = (3, 4, 5)$ and $(p, q) = (1, 2)$, multiplying Eq. (13) by $pq = 2$ produces the non-integer rational coefficient $35/2$, whereas scaling by $2pq = 4$ gives the integer quadruple `ratScaledQuad 3 4 5 1 2 = quad 35 (-13) 33 (-15)`.
  - Adjusted formulation: `ratScaledQuad_cast_rat`, `ratScaledQuad_eigenvalues_eq_two_mul`, `charpoly_ratScaledQuad_permRep`, `hasEigenvalue_ratScaledQuad_permRep`, and `ratScaledQuad_cast_rat_eigenvalues` prove that `ratScaledQuad r s t p q` equals $2pq$ times the rational Eq. (13) quadruple and has eigenvalues equal to $2pq$ times those in Eq. (26) for all Pythagorean triples $(r, s, t)$ and all integers $p, q$.

### 2. Leg-Swapped Canonical Solutions When $4 \mid h$ (Eqs. (16)–(17))

- **Location**: Section *Further properties and examples*, lines 192–200 (Eqs. (16) and (17)).
- **Source statement**: Invoking the Euclid parametrization Eq. (16) ($r = (f^2 - g^2)h$, $s = 2fgh$, $t = (f^2 + g^2)h$ for coprime $f, g$ of opposite parity and common factor $h$) and taking $f = 2m, g = n$ "without loss of generality", the paper states that the canonical solutions Eq. (14) reduce (up to an arbitrary common factor $h$) to Eq. (17), i.e., $h\{4m^2 \pm mn, n^2 \pm mn\}$ with $\gcd(m, n) = 1$ and $n$ odd.
- **Note**: Eq. (14) (`canQuad r s t = solQuad t r (s/2)`) is asymmetric between the legs $r$ and $s$, requiring $r \equiv t \pmod 2$ and $4 \mid s$. When $4 \mid h$ (writing $h = 4h_0$), the leg-swapped Euclid triple
  $$r = 2fgh = 8fgh_0, \qquad s = (f^2 - g^2)h = 4(f^2 - g^2)h_0, \qquad t = (f^2 + g^2)h = 4(f^2 + g^2)h_0$$
  also satisfies $r \equiv t \pmod 2$ and $4 \mid s$ (both $r$ and $t$ are even and $4 \mid s$), producing a second family $h_0\{3f^2 + g^2 \pm 4fg,\; f^2 + 3g^2 \pm 4fg\}$ not covered by scalar multiples or permutations of Eq. (17).
- **Machine-checked counterexample and adjusted formulation** ([FamilyEigenvaluesAndErrata.lean](Papers/arxiv_2601_01083/FamilyEigenvaluesAndErrata.lean)):
  - `erratum2_counterexample_16_12_20`: the positive Pythagorean triple $(16, 12, 20) = 4 \cdot (4, 3, 5)$ satisfies $16 \equiv 20 \pmod 2$ and $4 \mid 12$, giving `canQuad 16 12 20 = quad 21 15 5 (-1)`. For all integers $h, m, n$ and all permutations $\sigma \in S_4$, `quad 21 15 5 (-1) ∘ σ ≠ h • altCanQuad m n` (since entry $-1$ forces $h = \pm 1$, sum $40 = 2h(4m^2 + n^2)$ forces $h = 1$ and $4m^2 + n^2 = 20$, hence $2 \mid n$, making all entries of `altCanQuad m n` even while $21$ is odd).
  - Adjusted formulation: `legSwappedCanQuad`, `smul_legSwappedCanQuad_eq_canQuad`, `legSwappedCanQuad_all_perms_hasIntegerEigenvalues`, and `canQuad_classification` classify every Pythagorean triple $(r, s, t)$ with $4 \mid s$ into either a permutation of $h \bullet \mathrm{altCanQuad}\ m\ n$ ($\gcd(m, n) = 1$, $n$ odd) or $h_0 \bullet \mathrm{legSwappedCanQuad}\ f\ g$ ($\gcd(f, g) = 1$, $f + g$ odd).

### 3. Minor Sign Note in Footnote 1

- **Location**: Section *Solving the equations via Pythagorean triples*, line 176 (Footnote 1).
- **Observation**: For odd $r = 2p + 1$ and $t = 2q + 1$, Footnote 1 prints $s^2 = t^2 - r^2 = 8(T_p - T_q)$ where $T_m = m(m+1)/2$, reversing the subtraction order relative to $t^2 - r^2 = 8(T_q - T_p)$ (for $(3, 4, 5)$, $p = 1, q = 2$ gives $8(T_1 - T_2) = -16 \neq 16$). The divisibility conclusion $8 \mid s^2 \implies 4 \mid s$ is unaffected. (`odd_sq_sub_odd_sq_eq_eight_triangular` in [PythagoreanSolutions.lean](Papers/arxiv_2601_01083/PythagoreanSolutions.lean) formalizes the exact identity $(2q+1)^2 - (2p+1)^2 = 8(T_q - T_p)$.) Footnote 1 also omits the zero triple $(0, 0, 0)$ when dividing even triples repeatedly by $2$; `pythagoreanTriple_parity_dvd_four` handles $(0, 0, 0)$ separately and holds for all integer Pythagorean triples.

## Source & Attribution

- **Title**: *Matrices with integer eigenvalues for all permutations of coefficients (thanks to Pythagoras!)*
- **Author(s)**: Michael J. W. Hall
- **Copyright**: Copyright © 2026 Michael J. W. Hall (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.01083 (`arXiv:2601.01083v2`); Parabola, volume 61 issue 3 (2025), article 6
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, algebraic derivations, general solution families, concrete matrix examples, non-necessity counterexamples, and exact eigenvalue formulas in the compiled TeX source `eprint_integer_eigs_and_Pythagoras.tex` (`arXiv:2601.01083v2`, up to `\end{document}`), formalized inside `namespace Papers.arxiv_2601_01083` on Mathlib's `Matrix`, `Module.End.HasEigenvalue`, `Equiv.Perm`, and `PythagoreanTriple` types.

All results across all five modules are proved with zero `sorry`s and solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without external axioms or extra hypotheses. Two minor source statement discrepancies encountered during formalization are documented with machine-checked counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [BasicEquations.lean](Papers/arxiv_2601_01083/BasicEquations.lean) | *The basic equations* | `mat2`, `HasIntegerEigenvalues`, `charpoly_mat2`, `sqrt_disc_rational_iff_int_sq`, `hasIntegerEigenvalues_mat2_iff_disc_sq`, `hasIntegerEigenvalues_mat2_swap_symm`, `quad`, `permMat`, `SatisfiesSixDiscriminants`, `card_perm_fin_four`, `all_perms_hasIntegerEigenvalues_iff` |
| [PythagoreanSolutions.lean](Papers/arxiv_2601_01083/PythagoreanSolutions.lean) | *Solving the equations via Pythagorean triples* | `SatisfiesSumAnsatz`, `disc_c3_to_c6_of_satisfiesSumAnsatz`, `satisfiesSixDiscriminants_iff_exists_pythagoreanTriple_of_ansatz`, `solQuad`, `IsSolParams`, `solQuad_all_perms_hasIntegerEigenvalues`, `exists_pythagoreanTriple_solQuad_of_ansatz`, `triangular`, `pythagoreanTriple_parity_dvd_four`, `canQuad`, `canQuad_3_4_5`, `canQuad_5_12_13`, `hasIntegerEigenvalues_mat2_6_1_7_12` |
| [PropertiesAndFamilies.lean](Papers/arxiv_2601_01083/PropertiesAndFamilies.lean) | *Further properties and examples* & *Conclusion* | `euclidTriple_classification`, `altCanQuad`, `canQuad_euclid_to_altCanQuad`, `altCanQuad_pos_iff`, `oddHypNoncanQuad`, `oddHypNoncanQuad_3_4_5`, `oddHypNoncanQuad_5_12_13`, `ratScaledQuad`, `ratScaledQuad_eq_solQuad`, `ratScaledQuad_cast_rat`, `nonproportionalSeq`, `nonproportionalSeq_not_proportional`, `satisfiesSixDiscriminants_zero_zero_iff`, `all_perms_hasIntegerEigenvalues_4_1_0_0`, `not_satisfiesSumAnsatz_perm_4_1_0_0`, `constMat3`, `constMat3_charpoly`, `constMat3_perm_hasIntegerEigenvalues` |
| [EigenvalueFormulas.lean](Papers/arxiv_2601_01083/EigenvalueFormulas.lean) | *And the eigenvalues are ...* | `permRep`, `perm_klein4_coset_partition`, `klein4_charpoly_partition`, `charpoly_solQuad_permRep_0`..`5`, `hasEigenvalue_solQuad_permRep_0`..`5`, `hasEigenvalue_solQuad_all_perms`, `charpoly_solQuad_permRep_0_indep`, `hasEigenvalue_complex_mat2_smul`, `hasEigenvalue_canQuad_permRep`, `hasEigenvalue_5_3_2_0_all_perms`, `hasEigenvalue_12_6_7_1_all_perms`, `hasEigenvalue_mat2_6_1_7_12` |
| [FamilyEigenvaluesAndErrata.lean](Papers/arxiv_2601_01083/FamilyEigenvaluesAndErrata.lean) | Family specializations & formalization notes | `hasEigenvalue_altCanQuad_all_perms`, `hasEigenvalue_smul_altCanQuad_all_perms`, `hasEigenvalue_oddHypNoncanQuad_all_perms`, `hasEigenvalue_ratScaledQuad_all_perms`, `ratScaledQuad_cast_rat_eigenvalues`, `erratum1_counterexample_3_4_5_1_1`, `erratum1_noninteger_pq_3_4_5_1_2`, `legSwappedCanQuad`, `erratum2_counterexample_16_12_20`, `canQuad_classification` |

The root module [Papers/arxiv_2601_01083.lean](Papers/arxiv_2601_01083/) re-exports all five modules.

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2601_01083
lake exe axioms --module Papers.arxiv_2601_01083
```
