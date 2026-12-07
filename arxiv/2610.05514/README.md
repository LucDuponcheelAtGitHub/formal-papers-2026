# Nests and nest accessories (`arXiv:2610.05514`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Nests and nest accessories*
- **Author(s)**: Jeremy M. Dover
- **Copyright**: Copyright © 2026 Jeremy M. Dover (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.05514 (`arXiv:2610.05514v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Axioms**: Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)

## Overview and Scope

This formalization covers the mathematical definitions, combinatorial invariants, and theorems of
Sections 2–7 of *Nests and nest accessories* (`arXiv:2610.05514`) on canonical projective-space
(`Projectivization.IsSpread`, `Projectivization.IsRegulus`, `Projectivization.oppositeRegulus`,
`Projectivization.IsRegularSpread`) and Miquelian inversive-plane (`CircleGeometry.miquelianPlane`,
`CircleGeometry.MiquelianCircle`) carriers:

- **Section 2 (Bruck correspondence and Orr circles)**: The Desarguesian regular spread
  $\mathcal{S} = \{\mathbf{J}(k) : k \in K \cup \{\infty\}\}$ of $\mathrm{PG}(3, q)$, Bruck's
  bijection $\upsilon : \mathbf{J}(k) \mapsto k$ carrying reguli in $\mathcal{S}$ to circles in
  $M(q)$, the opposite regulus $\mathbf{R}' = \{\mathbf{J}'(k) : k^{q+1} = 1\}$ of the unit
  circle $N_1$, the Bruck kernel map $\Psi(x, y) = (\omega x, \omega y)$ of order $q + 1$, the
  stabilizer homomorphism $\Upsilon : \mathrm{Stab}(\mathcal{S}) \to \mathrm{Aut}(M(q))$, Orr's
  circle parametrization $C(\lambda, a, b)$, and the intersection discriminant trichotomy
  $\Delta(C, D)$ distinguishing disjoint, tangent, and secant circles.
- **Sections 4–5 (Nests, replaceability, invariants, and complexes)**: $t$-nests, connected nests
  (characterized by having no proper non-empty sub-nest), hemi-replaceability and Bruck
  replaceability (with the proof that every Bruck-replaceable nest in $M(q)$, $q$ odd, is
  hemi-replaceable), the DTS type $(d, t, s)$ and nest fingerprint invariant under
  $\mathrm{Aut}(M(q))$, replaceable complexes, and spread replacement theorems.
- **Section 6 ($(q - 1)$-nests revisited — Propositions 6.1–6.2 and Theorems 6.3–6.4)**:
  Characterization of circles purely secant to the $\{0, \infty\}$-bundle $B$ up to
  $\mathrm{Aut}(M(q))_{\{0, \infty\}}$ (**Proposition 6.1**), exact characterization of when the
  $H$-orbit $D^H$ under $H = \langle x \mapsto \beta^{q+1} x \rangle$ forms a $(q - 1)$-nest
  (**Proposition 6.2**), Bruck replaceability of $D^H$ under the sole condition that $b(b + 1)$ is
  a nonzero square in $\mathbb{F}_q$ (**Theorem 6.3**), and existence of a disjoint companion
  replaceable $(q - 1)$-nest $\hat{D}^H$ (**Theorem 6.4**).
- **Section 7 (Stitching)**: Cover-count vectors $\overline{C} = (c_h)_{h \in \mathcal{H}}$ for
  orbits under an index-two subgroup $H_2$, the nest stitching theorem, and explicit formulas for
  $H_2$-invariant and regular orbits.
- **Small-order witnesses**: Verified counts and parameter witnesses for $M(3)$, $M(5)$, and
  $M(7)$ (including the two companion parameters $b_1 = 1$ and $b_2 = 5 \equiv -2 \pmod 7$ over
  $\mathbb{F}_7$ having opposite Baker–Ebert auxiliary quadratic characters).

External computer-assisted database enumerations for $q \le 11$ (Tables 1–3 and external dataset
`doi:10.5281/zenodo.22928770`) are not formalized as exhaustive search computations.

## Module Mapping

| Source Section / Result | Lean Module | Key Declarations |
|---|---|---|
| Section 2 (Bruck correspondence, $\upsilon$, $\Psi$, $\Upsilon$) | `Papers/arxiv_2610_05514/BruckCorrespondence.lean` | `jLine`, `desarguesianSpread`, `isRegularSpread_desarguesianSpread`, `upsilonEquiv`, `regulusCircleEquiv`, `unitOppositeRegulus_eq`, `bruckKernelMap`, `bruckKernelMap_regular_on_oppositeRegulus`, `upsilonHom` |
| Section 2 (Orr circles $C(\lambda, a, b)$ & $\Delta(C, D)$) | `Papers/arxiv_2610_05514/OrrCircles.lean` | `orrCircleSet`, `orrCircle`, `orrMatrix`, `orrDiscriminant`, `orrDiscriminant_trichotomy` |
| Sections 4–5 (Nests, replaceability, invariants, complexes) | `Papers/arxiv_2610_05514/NestsAndComplexes.lean` | `IsNest`, `IsTNest`, `IsConnectedNest`, `isConnectedNest_iff_no_proper_subnest`, `IsHemiReplaceableNest`, `IsBruckReplaceableNest`, `IsBruckReplaceableNest.isHemiReplaceableNest`, `dtsType`, `nestFingerprint_image_aut`, `IsReplaceableComplex`, `IsReplaceableComplex.isSpread_replace` |
| Section 6 (Bundle $B$, group $H$, Proposition 6.1) | `Papers/arxiv_2610_05514/ZeroInftyBundle.lean` | `zeroInftyBundle`, `existsUnique_zeroInftyBundle_mem`, `bundleCyclicGen`, `bundleCyclicGroup`, `IsPurelySecantToBundle`, `isPurelySecantToBundle_iff_conjugate` |
| Section 6 (Orbit $(q - 1)$-nests, Proposition 6.2) | `Papers/arxiv_2610_05514/QMinusOneNests.lean` | `bundleOrbit`, `bundleOrbit_11b_isTNest`, `bundleOrbit_isTNest_iff`, `mem_nestPoints_bundleOrbit_iff` |
| Section 6 (Replaceability of $(q - 1)$-nests, Theorem 6.3) | `Papers/arxiv_2610_05514/QMinusOneReplaceability.lean` | `isBruckReplaceableNest_bundleOrbit_11b`, `isBruckReplaceableNest_bundleOrbit` |
| Section 6 (Disjoint replaceable companions, Theorem 6.4) | `Papers/arxiv_2610_05514/QMinusOneCompanions.lean` | `exists_disjoint_replaceable_companion` |
| Section 7 (Orbit stitching) | `Papers/arxiv_2610_05514/Stitching.lean` | `circleOrbit`, `pointOrbit`, `coverCount`, `isNest_biUnion_circleOrbit_of_sum_mem`, `coverCount_of_invariant`, `coverCount_of_regular_orbit` |
| Sections 3–6 ($2(q - 1)$-nests, complexes, $M(3), M(5), M(7)$) | `Papers/arxiv_2610_05514/SmallOrders.lean` | `two_mul_qMinusOne_spread_remainder_ncard`, `isBruckReplaceableNest_union_of_disjoint`, `isReplaceableComplex_of_pairwiseDisjoint_circles`, `isReplaceableComplex_of_two_disjoint_nests`, `miquelianM3_counts`, `miquelianM5_counts`, `miquelianM7_counts`, `gf7_companion_parameters_opposite_bakerEbert` |
| Root re-export | `Papers/arxiv_2610_05514.lean` | Re-exports all modules in `Papers.arxiv_2610_05514` |
