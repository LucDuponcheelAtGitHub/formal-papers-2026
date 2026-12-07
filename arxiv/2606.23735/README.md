# *N*-ary Groups of Panmagic Permutations from the Post Coset Theorem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sergiy Koshkin and Jaeho Lee, *$N$-ary groups of panmagic permutations from
the Post coset theorem* (`arXiv:2606.23735`).

## Formalization Notes

Source: Sergiy Koshkin and Jaeho Lee, *$N$-ary groups of panmagic permutations from the Post coset
theorem*, `arXiv:2606.23735` (`CompPanMag.tex`,
DOI: https://doi.org/10.1016/j.disc.2025.114467).

---

### 1. Section 8.2, Lemma 4 (`CompPanMag.tex`, lines 523–534): Odd-order dichotomy for $\{a, -a\}$ over composite moduli

#### Compiled source statement

In Section 8.2 (`CompPanMag.tex`, lines 523–525), Lemma 4 states for units
$a \in (\mathbb{Z}/n\mathbb{Z})^\times$:

> If $\mathrm{ord}_n(a^2)$ is even then $\mathrm{ord}_n(a) = \mathrm{ord}_n(-a) = 2\mathrm{ord}_n(a^2)$.
> If $\mathrm{ord}_n(a^2)$ is odd then one of $\mathrm{ord}_n(-a)$ and $\mathrm{ord}_n(a)$ is equal
> to $\mathrm{ord}_n(a^2)$ and the other to $2\mathrm{ord}_n(a^2)$.

#### Cause of the discrepancy

The even-order half holds for every modulus $n$ (`orderOf_eq_two_mul_and_neg_of_even_orderOf_sq`).
In the odd-order half (`CompPanMag.tex`, line 533), after observing that
$\mathrm{ord}_n(a^2) = \mathrm{ord}_n((-a)^2)$ implies
$\mathrm{ord}_n(\pm a) \in \{\mathrm{ord}_n(a^2), 2\mathrm{ord}_n(a^2)\}$, the proof writes
"For definiteness, suppose $\mathrm{ord}_n(a) = \mathrm{ord}_n(a^2)$." Because
$(a^{\mathrm{ord}_n(a^2)})^2 = (a^2)^{\mathrm{ord}_n(a^2)} = 1$, the power
$\varepsilon_0 := a^{\mathrm{ord}_n(a^2)}$ always lies in the unit square-root subgroup
$\sqrt{1}_n = \{\varepsilon \in (\mathbb{Z}/n\mathbb{Z})^\times \mid \varepsilon^2 = 1\}$. When
$\sqrt{1}_n = \{1, -1\}$ (in particular for every odd prime power $n = p^\alpha$), one has
$\varepsilon_0 \in \{1, -1\}$, so indeed one of $a$ or $-a$ has order $\mathrm{ord}_n(a^2)$ and the
other has order $2\mathrm{ord}_n(a^2)$.

However, when $n$ is a composite odd Pólya dimension with at least two distinct prime factors,
$|\sqrt{1}_n| = 2^\omega(n) \ge 4$, so $\sqrt{1}_n$ contains elements outside $\{1, -1\}$. Whenever
$a^{\mathrm{ord}_n(a^2)} \in \sqrt{1}_n \setminus \{1, -1\}$, neither $a^{\mathrm{ord}_n(a^2)}$ nor
$(-a)^{\mathrm{ord}_n(a^2)} = -a^{\mathrm{ord}_n(a^2)}$ equals $1$, and therefore **both**
$\mathrm{ord}_n(a)$ and $\mathrm{ord}_n(-a)$ equal $2\mathrm{ord}_n(a^2)$.

#### Verified counterexample under standing assumptions (`ModularOrders.lean`)

Take the composite Pólya dimension $n = 77 = 7 \cdot 11$ ($n \ge 5$, $2 \nmid 77$, $3 \nmid 77$) and
the panmagic unit $a = 3 \in (\mathbb{Z}/77\mathbb{Z})^\times$ ($a^2 - 1 = 8$, with $\gcd(8, 77) = 1$,
so $a - 1 = 2$ and $a + 1 = 4$ are both units modulo $77$). Then:

- $a^2 \equiv 9 \pmod{77}$ has odd multiplicative order $\mathrm{ord}_{77}(9) = 15$
  ($9^3 \equiv 36 \not\equiv 1$, $9^5 \equiv 71 \not\equiv 1$, $9^{15} \equiv 1 \pmod{77}$).
- Yet $3^{15} \equiv 34 \pmod{77}$ and $(-3)^{15} \equiv -34 \equiv 43 \pmod{77}$ are non-trivial
  elements of $\sqrt{1}_{77} = \{1, 34, 43, 76\}$, so $\mathrm{ord}_{77}(3) = 30$ and
  $\mathrm{ord}_{77}(-3) = 30$.

In `Papers/arxiv-2606.23735/ModularOrders.lean` (inside `namespace Papers.arxiv_2606_23735`), this
counterexample is formalized on `(ZMod 77)ˣ` via:

- `erratumMod77Unit`, `erratumMod77_polya`, `isUnit_erratumMod77Unit_sub_and_add_one`
- `orderOf_erratumMod77Unit_sq`, `odd_orderOf_erratumMod77Unit_sq`
- `orderOf_erratumMod77Unit`, `orderOf_neg_erratumMod77Unit`
- `not_odd_orderOf_sq_pm_dichotomy_77`

#### Amended formulations and downstream impact

Both sharp formulations are proved in `Papers/arxiv-2606.23735/ModularOrders.lean`:

1. **Subgroup dichotomy over $\sqrt{1}_n$ for arbitrary $n$**:
   - `orderOf_mul_of_mem_unitSqrtOne_of_odd_orderOf_sq`: for any $\varepsilon \in \sqrt{1}_n$ and odd
     $\mathrm{ord}_n(a^2)$, $\mathrm{ord}_n(\varepsilon a) = \mathrm{ord}_n(a^2)$ if
     $\varepsilon = a^{\mathrm{ord}_n(a^2)}$ and
     $\mathrm{ord}_n(\varepsilon a) = 2 \cdot \mathrm{ord}_n(a^2)$ otherwise.
   - `existsUnique_mem_unitSqrtOne_orderOf_mul_eq_of_odd_orderOf_sq` and
     `exists_mem_unitSqrtOne_orderOf_mul_eq_two_mul_of_odd_orderOf_sq` (for $n \ge 3$, using
     `neg_pow_orderOf_sq_mem_and_ne`): there is a unique $\varepsilon \in \sqrt{1}_n$ with
     $\mathrm{ord}_n(\varepsilon a) = \mathrm{ord}_n(a^2)$, and every other
     $\varepsilon \in \sqrt{1}_n$ (in particular $-a^{\mathrm{ord}_n(a^2)}$) satisfies
     $\mathrm{ord}_n(\varepsilon a) = 2 \cdot \mathrm{ord}_n(a^2)$.
2. **Literal $\{a, -a\}$ dichotomy when $\sqrt{1}_n = \{1, -1\}$ (including all odd prime powers)**:
   - `orderOf_or_neg_of_odd_orderOf_sq` (under $\forall \varepsilon \in \sqrt{1}_n,\; \varepsilon = 1 \lor \varepsilon = -1$)
     and `orderOf_or_neg_of_odd_orderOf_sq_prime_pow` (for $n = p^\alpha$ with $p$ an odd prime and
     $\alpha \neq 0$).

All downstream results in Section 8.2 — Corollary 7
(`maxCycleLength_of_mem_multidihedral_coset_of_odd_arity`,
`maxCycleLength_multidihedral_coset_of_strictArity`) and Theorem 7
(`isMonotypic_multidihedral_coset_iff_forall_primeFactors_even`) in
`Papers/arxiv-2606.23735/MonotypicCosets.lean` — quantify over all slopes $\varepsilon a$ with
$\varepsilon \in \sqrt{1}_n$ in the multidihedral coset $\pi_a \overline{D}_n$, so the subgroup
dichotomy (1) establishes them in their exact source generality with no extra hypotheses.

## Source & Attribution

- **Title**: *N-ary groups of panmagic permutations from the Post coset theorem*
- **Author(s)**: Sergiy Koshkin, Jaeho Lee
- **Copyright**: Copyright © 2025 Sergiy Koshkin, Jaeho Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.23735 (`arXiv:2606.23735v1`); DOI: https://doi.org/10.1016/j.disc.2025.114467; Discrete Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, constructions, intermediate lemmas,
propositions, theorems, corollaries, and concrete composite/prime examples of Sections 2–8 of
`CompPanMag.tex` (`arXiv:2606.23735`; Section 1 is introductory
motivation and Section 9 surveys open questions) inside `namespace Papers.arxiv_2606_23735`,
exported through `Papers/arxiv-2606.23735.lean`.

- **Statement discrepancies**: One statement discrepancy in Section 8.2 Lemma 4
  concerning the odd-order $\{a, -a\}$ dichotomy over composite moduli with $|\sqrt{1}_n| > 2$ is
  documented in `## Formalization Notes` together with a verified counterexample at $n = 77, a = 3$
  and both sharp subgroup and prime-power repairs in `ModularOrders.lean`. All downstream theorems in
  Sections 8.2–8.3 hold in their exact source generality.

## Canonical Shared Carriers

All results are stated on shared `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- **Permutations, conjugacy, and cycle partitions**: `Equiv.Perm (ZMod n)`, `IsConj`,
  `Equiv.Perm.cycleType`, and `Equiv.Perm.fullCycleType` (`TauCeti.GroupTheory.Perm.Partition`).
- **Dihedral, affine, and ternary coset structures**: `DihedralGroup n`
  (`TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic`), `TauCeti.AffineGroup (ZMod n)`
  (`TauCeti.GroupTheory.SpecificGroups.Affine.Basic`), and `IsMulCoset` / `IsMulTernaryClosed`
  (`PaperLib.GroupTheory.Coset.Affine`).
- **Matrices, arithmetic functions, and radicals**: `Matrix (ZMod n) (ZMod n) R`, `Nat.totient`,
  `Nat.unitShiftTotient` (`PaperLib.NumberTheory.ArithmeticFunction.UnitShiftTotient`),
  `UniqueFactorizationMonoid.radical` (`Mathlib.RingTheory.Radical.NatInt`), and `Squarefree`.

## Module Map

| Module | Paper section(s) | Key definitions & results |
|:--- |:--- |:--- |
| `Polyadic.lean` | Section 3 | `IsMulNaryClosed`, `IsNarySubgroup`, Dörnte skew elements $a^{2-N}$, ternary inversion closure (`isNarySubgroup_three_iff_inv`), arity step-up, `IsStrictlyNary`, `IsStrictlyNarySubgroup` |
| `PostCoset.lean` | Section 3 | Converse Post coset criteria (Theorem 1), `postCover`, `postAssociate`, Post's coset theorem (Definition 2), strict arity $\mathrm{ord}_{G/H}(gH) + 1$ |
| `DihedralMagic.lean` | Section 2 | `flipPerm`, `shiftPerm`, `dihedralPermSubgroup` ($D_n \simeq \mathrm{DihedralGroup}\ n$), semimagic/magic/panmagic matrices & permutations, Lionnet's panmagic criterion |
| `AffinePerm.lean` | Sections 2–4 | `IsPolyaDim`, Pólya's 1918 existence theorem (`exists_isPanmagicPerm_iff`), `affinePerm`, `linearPerm`, `affinePermSubgroup` ($\simeq \mathrm{AffineGroup}(\mathbb{Z}/n\mathbb{Z})$), `thompsonPerm`, `IsPanmagicUnit` (Corollary 1) |
| `SchemmelTotient.lean` | Section 4 | `schemmelTotient` ($\varphi_k(n)$, eq. (4)), radical & Euler-product formulas, panmagic unit count $\varphi_3(n)$ and affine panmagic permutation count $n \cdot \varphi_3(n)$ |
| `SquareRoots.lean` | Section 5 | `sqHom`, `unitSqrtOne` ($\sqrt{1}_n$), `liftedUnitSqrtOne` ($\sqrt{1}_n^\#$), prime-power structure & cardinalities, maximal stabilizer (Theorem 2), radical lifting (Corollary 2, eq. (8)) |
| `QuadraticResidues.lean` | Sections 6–7 | `quadraticResidues` ($QR_n$), cyclic prime-power decomposition (Lemma 1), $-1 \in QR_n$ iff prime factors are $4k + 1$, achievable orders in $QR_{\mathrm{rad}(n)}$ (Lemma 2) |
| `ModularOrders.lean` | Section 8 | Divisor/CRT/prime-power multiplicative orders, Lemma 4 + $n = 77, a = 3$ counterexample & adjusted formulations, maximal odd-order Hall divisors (Lemma 5), $p^2$ order lifts (Lemma 6) |
| `PanmagicSubgroups.lean` | Sections 3 & 5 | Thompson's coset $\psi D_5$, `multidihedralPermSubgroup` ($\overline{D}_n$), `liftedDihedralPermSubgroup` ($D_n^\#$), coset panmagic dichotomy, cardinalities, maximality of $D_n^\#$ (Section 5) |
| `SlopeQuotients.lean` | Section 6 | `slopeSqHom`, `reducedSlopeSqHom` (Corollary 3 / eq. (5)), $2 \sqrt{1}_{25}^\#$ witness, Post coset classification in $\mathrm{Aff}(\mathbb{Z}/n\mathbb{Z})$ over $D_n^\#$ and $\overline{D}_n$ (Theorem 3) |
| `StrictArities.lean` | Section 7 | Strict arities & Post covers of $\pi_a D_n^\#$ and $\pi_a \overline{D}_n$ (Theorem 4), ternary criterion (Corollary 4), achievable strict arities (Theorem 5, Corollary 5), witnesses $n = 65, 119, 73$ |
| `CycleTypes.lean` | Section 8.1 | Shift-conjugacy of fixed-point affine permutations (Lemma 3), explicit divisor-sum `fullCycleType` (Theorem 6), panmagic cycle-type criterion (Corollary 6), multidihedral cycle lengths $\le 2$ |
| `MonotypicCosets.lean` | Section 8.2 | `maxCycleLength`, `IsMonotypic`, longest-cycle dichotomy (Corollary 7), monotypic $\overline{D}_n$ cosets (Theorem 7), $N = 7$ ambiguity ($n = 35$ vs $n = 13$), $4k + 1$ monotypic & ternary $4$-cycle theorem (Theorem 8) |
| `LiftedCosets.lean` | Section 8.3 | Squarefree collapse $D_n^\# = \overline{D}_n$, `radicalShiftUnit`, non-squarefree cycle separation (Theorem 9), full monotypic $D_n^\#$ characterization, witnesses at $n = 25$ and $n = 1225$ |
