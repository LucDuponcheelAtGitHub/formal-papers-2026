# Hall Complement Numbers (`arXiv:2607.15010v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yu Zeng and Hangyang Meng's paper *Hall complement numbers* (`arXiv:2607.15010v1`).

## Source & Attribution

- **Title**: *Hall complement numbers*
- **Author(s)**: Yu Zeng, Hangyang Meng
- **Copyright**: Copyright © 2026 Yu Zeng, Hangyang Meng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.15010 (`arXiv:2607.15010v1`, submitted 2026-07-16, updated 2026-07-17); arXiv math.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, and the main classification theorem of *Hall complement numbers* (`arXiv:2607.15010v1`, Sections 1–2) in namespace `Papers.arxiv_2607_15010`:

1. **Definitions (`Papers/arxiv_2607_15010/Defs.lean`)**:
   - `IsHallDivisor m n`: $0 < m$, $0 < n$, $m \mid n$, and $\gcd(m, n / m) = 1$.
   - `IsHallNumber m`: $0 < m$ and every finite group $G$ with $m$ a Hall divisor of $|G|$ admits a Hall subgroup of order $m$.
   - `IsHallComplementNumber m`: $0 < m$ and every finite group $G$ with $m$ a Hall divisor of $|G|$ admits a Hall subgroup of order $|G| / m$, together with universe-lifting invariance (`isHallComplementNumber_iff_forall_universe`) and the base case $m = 1$ (`isHallComplementNumber_one`).
2. **Number-Theoretic Prerequisites (`Papers/arxiv_2607_15010/NumberTheory.lean`)**:
   - `dirichlet_infinite_primes_modEq`: Dirichlet's theorem on primes in arithmetic progressions $p \equiv a \pmod{d}$ for coprime $a, d \in \mathbb{Z}$ with the standard implicit modulus guard $d \neq 0$ made explicit.
   - `infinite_primes_modEq_and_gcd_div_eq_one`: for $m \ge 2$ and $\gcd(\xi, m) = 1$, infinitely many primes $p \equiv \xi \pmod{m}$ satisfy $\gcd(m, (p - \xi) / m) = 1$.
   - `exists_prime_gt_eleven_isHallDivisor`: for $m \ge 2$, existence of an odd prime $p > 11$ such that $m$ is a Hall divisor of $p - 1$, and of $p(p - 1)(p + 1) / 2$ whenever $m$ is odd or $4 \mid m$.
3. **Subgroups of $\mathrm{PSL}_2(\mathbb{F}_p)$ (`Papers/arxiv_2607_15010/PSL2Subgroups.lean`)**:
   - `card_dvd_borel_of_sylow_le_psl2`: direct proof under standard Lean axioms that for every odd prime $p > 2$, any proper subgroup $H < \mathrm{PSL}_2(\mathbb{F}_p)$ containing a Sylow $p$-subgroup is conjugate to a subgroup of the Borel point stabilizer of order $p(p - 1) / 2$, and hence $|H| \mid p(p - 1) / 2$.
4. **Main Classification & Sufficiency (`Papers/arxiv_2607_15010/Main.lean`)**:
   - `isHallComplementNumber_four_mul_add_two`: for every $k \in \mathbb{N}$, $4k + 2$ is a Hall complement number (via Burnside's $2$-nilpotency theorem, the Feit–Thompson Odd Order Theorem, and Philip Hall's existence theorem for finite solvable groups).
   - `isHallComplementNumber_iff`: a natural number $m$ is a Hall complement number if and only if $m = 1$ or $m = 4k + 2$ for some $k \in \mathbb{N}$ (with explicit positive-integer form `isHallComplementNumber_iff_of_pos`).
   - Concrete examples on $D_{30}$ and $A_5$: `exists_isHallSubgroup_dihedralGroup_fifteen_six` ($m = 6$ on `DihedralGroup 15` of order $30$, Hall subgroup of order $5$) and `not_isHallComplementNumber_four` ($m = 4$ on `alternatingGroup (Fin 5)` of order $60$, no subgroup of order $15$).

## Axioms

- **Standard Lean axioms only** (`propext`, `Classical.choice`, `Quot.sound`): all declarations in `Papers/arxiv_2607_15010/Defs.lean`, `Papers/arxiv_2607_15010/NumberTheory.lean`, and `Papers/arxiv_2607_15010/PSL2Subgroups.lean`, as well as `not_isHallComplementNumber_four` and the necessity direction of `isHallComplementNumber_iff`.
- **External `megatheorem` axiom**: `isHallComplementNumber_four_mul_add_two` (and consequently `isHallComplementNumber_iff`, `isHallComplementNumber_iff_of_pos`, `isHallComplementNumber_six`, and `exists_isHallSubgroup_dihedralGroup_fifteen_six`) invokes `Group.isSolvable_of_odd_natCard` (`PaperLib.GroupTheory.FiniteSimpleGroup.OddOrder`, the Feit–Thompson Odd Order Theorem: W. Feit and J. G. Thompson, "Solvability of groups of odd order", *Pacific J. Math.* 13 (1963), 775–1029), which in `PaperLib` is derived as a `@[megatheorem_corollary]` of the order-preserving Classification of Finite Simple Groups megatheorem `PaperLib.GroupTheory.FiniteSimpleGroup.finite_isSimpleGroup_and_natCard_eq_iff`.

## Module Map

| Source Section / Statement | Lean File | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (Introduction) | `Papers/arxiv_2607_15010/Defs.lean` | `IsHallDivisor`, `IsHallNumber`, `IsHallComplementNumber`, `isHallComplementNumber_one` |
| Section 1 (Theorem A) | `Papers/arxiv_2607_15010/Main.lean` | `isHallComplementNumber_iff`, `isHallComplementNumber_iff_of_pos` |
| Section 2 (Lemma 2.1) | `Papers/arxiv_2607_15010/Main.lean` | `isHallComplementNumber_four_mul_add_two` |
| Section 2 (Lemma 2.2) | `Papers/arxiv_2607_15010/NumberTheory.lean` | `dirichlet_infinite_primes_modEq` |
| Section 2 (Lemma 2.3) | `Papers/arxiv_2607_15010/NumberTheory.lean` | `infinite_primes_modEq_and_gcd_div_eq_one` |
| Section 2 (Lemma 2.4) | `Papers/arxiv_2607_15010/NumberTheory.lean` | `exists_prime_gt_eleven_isHallDivisor` |
| Section 2 ($\mathrm{PSL}_2(p)$ step) | `Papers/arxiv_2607_15010/PSL2Subgroups.lean` | `natCard_psl2_zmod_prime_eq`, `natCard_stabilizer_psl2_zmod_prime`, `card_dvd_borel_of_sylow_le_psl2` |
