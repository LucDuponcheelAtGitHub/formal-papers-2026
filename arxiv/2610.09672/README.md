# Rational Points and Inflexions on Hermitian-Relative Curves (`arXiv:2610.09672v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Masaaki Homma and Seon Jeong Kim, *"Rational points and inflexions on
Hermitian-relative curves"* (`arXiv:2610.09672v1`), classifying all Hermitian-relative plane curves
over finite fields `F` of square cardinality `q` by their rational point and rational inflexion
type `(N_q(C), I_q(C))`.

All definitions, intermediate lemmas, propositions, theorems, table enumerations, and counterexample
repairs are formalized in `Papers/arxiv-2610.09672/` strictly inside `namespace Papers.arxiv_2610_09672`
and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Rational points and inflexions on Hermitian-relative curves*
- **Author(s)**: Masaaki Homma, Seon Jeong Kim
- **Copyright**: Copyright © 2026 Masaaki Homma, Seon Jeong Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.09672 (`arXiv:2610.09672v1`); arXiv math.AG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This package formalizes all compiled mathematical definitions, lemmas, propositions, theorems,
corollaries, and table enumerations in `Hom-Kim-arXiv.tex`
(`arXiv:2610.09672v1`) strictly inside `namespace Papers.arxiv_2610_09672`. Every downstream
result is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using the
sharp formulations below.

Three statements in `arXiv:2610.09672v1` are formalized with sharp hypotheses alongside
machine-checked counterexamples to the unguarded statements:

1. **Theorem 47 (Final Theorem, `Hom-Kim-arXiv.tex:1321–1325`, Equation (1) at `Hom-Kim-arXiv.tex:94–96`,
   `arXiv:2610.09672v1`; `Papers/arxiv-2610.09672/TypeEnumeration.lean`)**:
   - *Source statement*: *"For any $q$, there exist curves of exactly eight types,
     $(q\sqrt{q}+1, q\sqrt{q}+1)$, $(\sqrt{q}+1, \sqrt{q}+1)$, $(1,1)$, $(q-\sqrt{q}+1, 0)$,
     $(q+1,1)$, $(q+1,2)$, $(q+\sqrt{q}+1,1)$, and $(q+2\sqrt{q}+1, 0)$."*
   - *Mathematical note*: Realization of all eight curve types requires `q > 4` (`3 ≤ sqrtCard F`).
     When $q = 4$ ($\sqrt{q} = 2$), the type $(q + 1, 2) = (5, 2)$ does not occur for any
     Hermitian-relative curve over $\mathbb{F}_4$, leaving 7 realized types instead of 8:
     - By Table 1 (`Hom-Kim-arXiv.tex:180`), the number of projective equivalence
       classes of type $(q + 1, 2)$ is $\frac{1}{2}(\sqrt{q} + 1)(\sqrt{q} - 2) = 0$ at
       $\sqrt{q} = 2$.
     - By Theorem 14 (`Hom-Kim-arXiv.tex:502`), curves $C_{a,0}$ attain type
       $(q + 1, 2)$ only when $\sqrt{q} \equiv 1 \pmod 3$, whereas $2 \equiv 2 \pmod 3$.
     - By Table 2 (Theorem 46, `Hom-Kim-arXiv.tex:1304`), Case `(III)` has
       $\frac{q - \sqrt{q} - 2}{2} = \frac{4 - 2 - 2}{2} = 0$ characteristic polynomials at $q = 4$.
     - This matches the paper's summary of Hirschfeld's classification at $q = 4$ in Section 1,
       Equation (1) (`Hom-Kim-arXiv.tex:95`), which lists the seven realized types
       $(9,9), (3,3), (1,1), (7,1), (5,1), (9,0), (3,0)$.
     For every square prime power $q > 4$ (equivalently $\sqrt{q} \ge 3$), all eight types are
     realized.
   - *Counterexample theorems*:
     - `not_forall_range_curveType_eq_eightCurveTypes`: universal negation of
       `∀ F [Field F] [Fintype F], IsSquare (Fintype.card F) → Set.range curveType = eightCurveTypes F`.
     - `galoisField_two_two_seven_curveTypes`: concrete verification over `GaloisField 2 2`
       ($\mathbb{F}_4$) proving `¬ ∃ A, curveType A = (5, 2)`,
       `(Set.range (curveType (F := GaloisField 2 2))).ncard = 7`, and exact Table 2 counts
       `(0, 1, 0, 2, 0)`.
     - `not_exists_curveType_eq_card_add_one_two_of_card_eq_four`: for any finite field `F` with
       `Fintype.card F = 4`, no `A : GeneralLinearGroup (Fin 3) F` has
       `curveType A = (Fintype.card F + 1, 2)`.
   - *Sharp repaired theorems & downstream results*:
     `range_curveType_eq_eightCurveTypes_of_four_lt_card` (and `range_curveType_eq_eightCurveTypes`
     under `3 ≤ sqrtCard F`, `exists_curveType_eq_of_mem_eightCurveTypes`) proves
     `Set.range (curveType (F := F)) = eightCurveTypes F` and `ncard = 8` for all $q > 4$;
     `range_curveType_of_card_eq_four` proves that for `Fintype.card F = 4`, `Set.range curveType`
     equals the seven-element set from Equation (1) (`ncard = 7`); and
     `ncard_range_curveType_eq_eight_iff` establishes `(Set.range curveType).ncard = 8 ↔ 4 < q`,
     alongside full exhaustiveness (`curveType_mem_eightCurveTypes`,
     `range_curveType_subset_eightCurveTypes`) and explicit witnesses for $q \in \{9, 16, 25\}$
     (`galoisField_three_two_witness`, `galoisField_two_four_witness`, `galoisField_five_two_witness`).

2. **Lemma 33 (`Hom-Kim-arXiv.tex:941–946`, proof at `Hom-Kim-arXiv.tex:949`,
   `arXiv:2610.09672v1`; `Papers/arxiv-2610.09672/CharacteristicCubicRoots.lean`)**:
   - *Source statement*: *"Let $\alpha \in \mu_{\sqrt{q}+1}$. Let $\beta$ and $\gamma$ be elements in
     $\mathbb{F}_q$ satisfying $\gamma = \beta^{-\sqrt{q}}$. If $\alpha + \beta + \gamma =
     c^{\sqrt{q}} = \alpha\beta + \beta\gamma + \gamma\alpha$ for some $c \in \mathbb{F}_q$, then
     $\alpha\beta\gamma = c^{\sqrt{q}-1}$. In particular, $\alpha, \beta, \gamma$ are the roots of
     $f_c(\lambda) = \lambda^3 - c^{\sqrt{q}}\lambda^2 + c^{\sqrt{q}}\lambda - c^{\sqrt{q}-1}$."*
   - *Mathematical note*: The proof (`Hom-Kim-arXiv.tex:949`) appeals to Lemma 27
     (`Hom-Kim-arXiv.tex:785–796`), which divides by $c = (\alpha + \beta + \gamma)^{\sqrt{q}}$ and
     thus requires $c \neq 0$ ($c \in \mathbb{F}_q^*$). Under $\alpha \in \mu_{\sqrt{q}+1}$ and
     $\gamma = \beta^{-\sqrt{q}}$ (which exclude the degenerate zero case $\beta = \gamma = 0$),
     we have $\alpha, \beta, \gamma \neq 0$ and $\alpha\beta\gamma \neq 0$, whereas setting $c = 0$
     forces $c^{\sqrt{q}-1} = 0$ (since $\sqrt{q} \ge 2$). In particular, when $\alpha = 1$, the
     multiplicative identity $\beta \cdot \gamma = c^{\sqrt{q}-1}$ fails at $c = 0$ (where
     $\beta \cdot \gamma = 1 \neq 0$, contrasting with $c^{\sqrt{q}} = 1$ or $\beta = \gamma = 0$).
     Concretely, over $\mathbb{F}_{16}$ (`GaloisField 2 4`, $\sqrt{q} = 4$), choosing a primitive
     cube root of unity $\zeta \in \mathbb{F}_4 \setminus \mathbb{F}_2 \subset \mathbb{F}_{16}$ and
     setting $(\alpha, \beta, \gamma, c) = (1, \zeta, \zeta^2, 0)$ yields
     $\alpha + \beta + \gamma = 1 + \zeta + \zeta^2 = 0 = 0^4$ and
     $\alpha\beta + \beta\gamma + \gamma\alpha = \zeta + \zeta^3 + \zeta^2 = 0 = 0^4$, while
     $\alpha\beta\gamma = \beta\gamma = \zeta^3 = 1 \neq 0 = 0^3$ (and $f_0(\lambda) = \lambda^3$
     has only the root $0$).
   - *Counterexample theorems*:
     - `exists_counterexample_betgamconj_zero`: constructs explicit witnesses
       `(α, β, γ, c) = (1, ζ, ζ ^ 2, 0)` in `GaloisField 2 4` satisfying every hypothesis of Lemma 33
       with `c = 0`, yet `α * β * γ ≠ c ^ (sqrtCard (GaloisField 2 4) - 1)`
       and `¬ IsCharCubicRootTriple hq c α β γ`.
     - `not_forall_prod_eq_pow_sqrtCard_sub_one_of_conj`: universal negation proving that omitting
       `c ≠ 0` falsifies the statement across finite fields of square cardinality.
   - *Sharp repaired theorems & downstream results*:
     `prod_eq_pow_sqrtCard_sub_one_of_conj` and `isCharCubicRootTriple_of_conj` include the exact
     non-vanishing hypothesis `hc : c ≠ 0` (matching the intended range $c \in \mathbb{F}_q^*$ for
     $C_c$ and $f_c$), establishing `α * β * γ = c ^ (sqrtCard F - 1)` and
     `IsCharCubicRootTriple hq c α β γ` unconditionally and powering all downstream cubic-root and
     Table 2 enumeration results (`isCharCubicRootTriple_of_conj_ne_one`,
     `isCharCubicRootTriple_of_conj_add_eq_one`, `rootTripleSetS1_eq_union`, `charCubic_five_cases`,
     `ccTable_complete_enumeration`).

3. **Lemma 3(ii) (`Hom-Kim-arXiv.tex:128–137`, line `132`,
   `arXiv:2610.09672v1`; `Papers/arxiv-2610.09672/MirrorIntersection.lean`)**:
   - *Source statement*: *"Let $C_A$ be a Hermitian-relative curve that is not a Hermitian curve.
     (ii) If $P$ is an inflexion of $C_A$, then $i(C_A \cdot C_{A^*}; P) \ge \sqrt{q}+1$."*
   - *Mathematical note*: The lower bound $\sqrt{q} + 1 \le i(C_A \cdot C_{A^*}; P)$ holds for
     $\mathbb{F}_q$-rational inflexion points $P \in C_A(\mathbb{F}_q)$, because the proof
     (`Hom-Kim-arXiv.tex:136`) appeals to Proposition 2(ii)
     (`Hom-Kim-arXiv.tex:123`), which applies to $\mathbb{F}_q$-rational points
     $P \in C_A(\mathbb{F}_q)$. At a non-rational geometric inflexion
     $P \in C_A(\overline{\mathbb{F}}_q) \setminus C_A(\mathbb{F}_q)$, $P$ need not lie on the
     mirror curve $C_{A^*}$, so $i(C_A \cdot C_{A^*}; P)$ can drop below $\sqrt{q} + 1$.
     Concretely, over $F = \mathrm{GaloisField}\ 2\ 2$ ($\mathbb{F}_4$, $q = 4$, $\sqrt{q} = 2$),
     choosing $\eta \in \mathbb{F}_4 \setminus \mathbb{F}_2$ ($\eta^2 + \eta + 1 = 0$), the matrix
     `A = !![1, 0, 0; 0, η, 1; 0, 1, 0]` defines a non-Hermitian curve $C_A$, and choosing
     $z_0 \in \overline{\mathbb{F}}_4$ with $z_0^2 + z_0 + \eta^2 = 0$ yields a geometric inflexion
     $P = [1 : 1 : z_0] \in C_A(\overline{\mathbb{F}}_4) \setminus C_A(\mathbb{F}_4)$ not lying on
     $C_{A^*}$, giving $i(C_A \cdot C_{A^*}; P) = 0 < 3 = \sqrt{q} + 1$.
   - *Counterexample theorems*:
     - `exists_counterexample_mirrorInter_geom_inflexion`: constructs `A` and `P` over
       `GaloisField 2 2` with `¬ IsHermitianCurve hq A`,
       `IsInflexion (AlgebraicClosure (GaloisField 2 2)) A P`, `mirrorIntersectionMult hq A P = 0`,
       and `¬ sqrtCard (GaloisField 2 2) + 1 ≤ mirrorIntersectionMult hq A P`.
     - `not_forall_sqrtCard_add_one_le_mirrorIntersectionMult`: universal negation showing that the
       intersection multiplicity bound fails without the $\mathbb{F}_q$-rationality hypothesis.
   - *Sharp repaired theorems & downstream results*:
     `sqrtCard_add_one_le_ratMirrorIntersectionMult_of_isRatInflexion` and
     `sqrtCard_add_one_le_mirrorIntersectionMult_of_isRatInflexion` prove
     $\sqrt{q} + 1 \le i(C_A \cdot C_{A^*}; P)$ (`sqrtCard F + 1 ≤ ratMirrorIntersectionMult hq A P`)
     for every non-Hermitian curve $C_A$ and every $\mathbb{F}_q$-rational inflexion
     $P \in C_A(\mathbb{F}_q)$ (`IsRatInflexion A P`), which yields all downstream bounds and
     classifications
     (`ratPointCount_add_sqrtCard_mul_ratInflexionCount_le`,
     `ratInflexionCount_le_sqrtCard_add_one_of_not_isHermitianCurve`,
     `ratPointCount_le_sq_of_not_isHermitianCurve`, and
     `ratInflexionCount_ccMatrix_eq_zero_of_caseV_via_mirrorIntersection`).

## Module Map

| Module (`Papers.arxiv_2610_09672.*`) | Paper section / labels (`Hom-Kim-arXiv.tex`) | Key declarations |
| :--- | :--- | :--- |
| `HalfSubfield` | Sec. 2 (L76–196), Lemma 5 | `sqrtCard`, `halfFrobenius`, `halfSubfield`, `coe_trace_halfSubfield`, `coe_norm_halfSubfield`, `natCard_rootsOfUnity_sqrtCard_add_one`, `ker_trace_halfSubfield`, `ker_norm_halfSubfield`, `setOf_norm_halfSubfield_eq_one` |
| `FrobeniusLinearEq` | Sec. 2 (L198–216), Prop. 6, Eq. (4) | `exists_root_pow_sqrtCard_add_mul_iff`, `ncard_root_pow_sqrtCard_add_mul_eq_sqrtCard`, `splits_X_pow_sqrtCard_add_C_mul_X_add_C`, `existsUnique_root_pow_sqrtCard_add_mul`, `exists_root_pow_sqrtCard_sub_iff`, `isSquare_card_galoisField_even`, `sqrtCard_galoisField_even` |
| `HermitianRelativeCurve` | Sec. 2 & Sec. 4, Lemma 1, Props. 9, 10, 2 (i)–(ii) | `curvePoly`, `hasNonsingularCone_curvePoly`, `isAbsolutelyIrreducible_curvePoly`, `curveRatPoints`, `ratPointCount`, `AreProjectivelyCongruent`, `AreProjectivelyEquivalentCurve`, `areProjectivelyCongruent_iff_areProjectivelyEquivalentCurve`, `tangentMatrix`, `IsRatInflexion`, `ratInflexionCount`, `curveType`, `isRatInflexion_iff_exists_smul_tangentMatrix` |
| `PlaneIntersectionMult` | Sec. 2, Bézout intersection multiplicity | `localIntersectionMult`, `localIntersectionMult_linearSubst`, `finsum_localIntersectionMult_eq_mul`, `one_le_localIntersectionMult_of_mem` |
| `MirrorIntersection` | Sec. 2 (L128–137), Lemma 3 | `mirrorIntersectionMult`, `ratMirrorIntersectionMult`, `sum_ratMirrorIntersectionMult_le_and_sum_mirrorIntersectionMult_eq`, `sqrtCard_add_one_le_ratMirrorIntersectionMult_of_isRatInflexion`, `sqrtCard_add_one_le_mirrorIntersectionMult_of_isRatInflexion`, `exists_counterexample_mirrorInter_geom_inflexion`, `not_forall_sqrtCard_add_one_le_mirrorIntersectionMult`, `ratPointCount_add_sqrtCard_mul_ratInflexionCount_le`, `ratInflexionCount_le_sqrtCard_add_one_of_not_isHermitianCurve`, `ratPointCount_le_sq_of_not_isHermitianCurve` |
| `PointCountCongruence` | Sec. 1–2 (L83–91, L172, L219), congruence & Hermitian type | `ratPointCount_mod_sqrtCard_eq_one`, `one_le_ratPointCount`, `curveRatPoints_nonempty`, `isHermitianCurve_one`, `isHermitianCurve_iff_areProjectivelyEquivalentCurve_one`, `ratPointCount_of_isHermitianCurve`, `ratInflexionPoints_eq_curveRatPoints_of_isHermitianCurve`, `curveType_of_isHermitianCurve` |
| `OnePointClassification` | Sec. 2 (L221–325), Theorem 7, Claim | `onePointMatrix`, `curveType_onePointMatrix`, `rho_add_pow_sqrtCard_eq_zero`, `ratPointCount_eq_one_iff_curveType_eq_one_one`, `ratPointCount_eq_one_tfae`, `areProjectivelyEquivalentCurve_of_ratPointCount_eq_one` |
| `AllInflexionClassification` | Sec. 2–3 (L124, L141–186, L328–338), Prop. 2 (iii), Theorem 4, Table 1, Theorem 8, Prop. 9 | `localIntersectionMult_curvePoly_tangentLinePoly_geom`, `proposition_mirror_nonInflexion`, `twoInflexionMatrix`, `two_le_ratInflexionCount_iff_areProjectivelyEquivalentCurve_twoInflexionMatrix`, `ncard_quotient_curveType_hermitian`, `ncard_quotient_curveType_sqrtCard_add_one`, `ncard_quotient_curveType_card_add_one_two`, `exists_curveType_all_inflexions`, `curveType_mem_of_ratPointCount_eq_ratInflexionCount` |
| `RestrictedModel` | Sec. 3 (L361–512), Props. 11, 12, 13, Theorem 14 | `cabMatrix`, `exists_not_isRatInflexion_iff_areProjectivelyEquivalentCurve_cabMatrix`, `ca0Matrix`, `ratPointCount_ca0Matrix_eq`, `ratInflexionCount_ca0Matrix`, `curveType_ca0Matrix`, `curveType_ca0Matrix_of_generator` |
| `CharacteristicCubicRoots` | Sec. 4 Part 2 (L785–1131), Lemmas 27–40 | `charCubic`, `IsCharCubicRootTriple`, `exists_counterexample_betgamconj_zero`, `not_forall_prod_eq_pow_sqrtCard_sub_one_of_conj`, `prod_eq_pow_sqrtCard_sub_one_of_conj`, `isCharCubicRootTriple_of_conj`, `isCharCubicRootTriple_of_conj_ne_one`, `isCharCubicRootTriple_of_conj_add_eq_one` |
| `CharacteristicCubicEnumeration` | Sec. 4 (L668–704, L1133–1289), Theorem 22, Lemmas 41–45 | `IsCharCubicCaseI`–`IsCharCubicCaseV`, `charCubic_five_cases`, `charCubic_cases_pairwise_disjoint`, `charCubic_enum_mod_three_eq_zero`, `charCubic_enum_mod_three_eq_one`, `charCubic_enum_mod_three_eq_two`, `ncard_charCubic_cases_summary` |
| `GeneralModelCurve` | Sec. 4 Part 1 (L515–779), Props. 15, 21, Lemmas 16–20 | `ccMatrix`, `areProjectivelyEquivalentCurve_cabMatrix_ccMatrix`, `ccNormOneSet`, `ccNormNeOneSet`, `ccSqrtLineSet`, `ccNormOneSet_sqrtLine_equiv`, `ratPointCount_ccMatrix_eq`, `inv_ccMatrix_mul_sigmaConjTranspose_tangentMatrix_mul`, `curveType_ccMatrix_of_caseI`–`curveType_ccMatrix_of_caseV` |
| `TableTwoEnumeration` | Sec. 4 (L752–759), Theorem 46 (Table 2) | `ratMirrorIntersectionMult_ccMatrix_eq_one_of_caseV`, `ratInflexionCount_ccMatrix_eq_zero_of_caseV_via_mirrorIntersection`, `curveType_ccMatrix_eq_caseI_iff`–`caseV_iff`, `ccParamSetOfType`, `ccCharPolySetOfType`, `ccTable_complete_enumeration`, `sum_ncard_ccParamSetOfType_eq` |
| `TypeEnumeration` | Sec. 1 Eq. (1) (L94–96), Theorem 47 (Final Theorem, L1321–1325) | `eightCurveTypes`, `ncard_eightCurveTypes`, `curveType_mem_eightCurveTypes`, `range_curveType_eq_eightCurveTypes_of_four_lt_card`, `not_exists_curveType_eq_card_add_one_two_of_card_eq_four`, `range_curveType_of_card_eq_four`, `ncard_range_curveType_eq_eight_iff`, `not_forall_range_curveType_eq_eightCurveTypes`, `galoisField_two_two_seven_curveTypes`, `galoisField_three_two_witness`, `galoisField_two_four_witness`, `galoisField_five_two_witness` |

## Verification

All 14 submodule files in `Papers/arxiv-2610.09672/` and the root module `Papers/arxiv-2610.09672.lean`
compile with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero megatheorem axioms. Build and verify the root module from the repository root:

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2610_09672'
```
