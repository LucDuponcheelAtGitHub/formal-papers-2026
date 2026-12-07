# On planar functions over $\mathbb{F}_{q^3}$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
all mathematical results in Sections 1–3 of João Paulo Guardieiro, Adler Marques, Luciane Quoos,
and Guilherme Tizziotti, *On planar functions over $\mathbb{F}_{q^3}$* (`arXiv:2605.26263`,
source file `Families_of_planar_functions_over_Fq3_V12.tex`).

## Scope

- **Scope**: Complete formalization of every definition, lemma, proposition, theorem, and corollary
  in Sections 1–3 (`Theorem 1.1`, `Lemma 1.2`, `Proposition 2.1`, `Lemma 2.2`, `Proposition 2.3`,
  `Proposition 2.4`, `Theorem 2.5`, `Corollary 2.6`, `Theorem 3.1`, `Theorem 3.2`,
  `Theorem 3.3`, and `Theorem 3.4`), together with concrete intended-domain witnesses over
  `GaloisField 3 3` and formalization notes in `## Formalization Notes` regarding the indexing in
  Theorem 2.5 / Corollary 2.6 and the cube-root existence step in the proof of Theorem 3.2.

## Formalization Notes

### 1. Indexing of $\beta$ and $\gamma$ in Theorem 2.5 and Corollary 2.6

- **Source location**: `Families_of_planar_functions_over_Fq3_V12.tex` (`arXiv:2605.26263`), Section 2, Theorem 2.5 (Eq. (2), lines 459 and 466–467) and Corollary 2.6 (lines 489 and 494–495).
- **Note**: In the expansion of the trinomial product
  $$P_1(\varepsilon) P_2(\varepsilon) P_3(\varepsilon) = (a_1 \varepsilon^{q^2} + b_1 \varepsilon^q + c_1 \varepsilon)(a_2 \varepsilon^{q^2} + b_2 \varepsilon^q + c_2 \varepsilon)(a_3 \varepsilon^{q^2} + b_3 \varepsilon^q + c_3 \varepsilon),$$
  the symmetric term $\varepsilon^{2 + q} + \varepsilon^{1 + 2 q^2} + \varepsilon^{2 q + q^2}$ (which matches the second equation of Eq. (2), line 466, via Proposition 2.1, line 237) has coefficient $a_1 a_2 c_3 + a_1 c_2 a_3 + c_1 a_2 a_3$ (written $\gamma$ in line 459, or $a^2 c + a b^2 + b c^2$ in line 489), whereas $\varepsilon^{2 + q^2} + \varepsilon^{1 + 2 q} + \varepsilon^{q + 2 q^2}$ (which matches the third equation of Eq. (2), line 467) has coefficient $a_1 a_2 b_3 + a_1 b_2 a_3 + b_1 a_2 a_3$ (written $\beta$ in line 459, or $a^2 b + a c^2 + b^2 c$ in line 489). Thus the definitions of $\beta$ and $\gamma$ in lines 459 and 489 are swapped relative to the right-hand sides $2\beta$ and $2\gamma$ of the second and third equations in lines 466–467 and 494–495. (In all applications in Section 3, $\beta = \gamma$, so those results are unaffected.)
- **Compiling witness (`ZMod 5`)**: Over the odd prime field $\mathbb{F}_5$ (`ZMod 5`) with $(a, b, c) = (1, 2, 0)$, one has `cyclicBeta 1 2 0 = 2` and `cyclicGamma 1 2 0 = 4`, and $(E_0, A, B, C, D) = (2, 0, 2, 0, 3)$ satisfies the system with unswapped $(\alpha, \beta, \gamma, \delta)$ while failing the system with $(\alpha, \gamma, \beta, \delta)$. Formalized in `Papers.arxiv_2605_26263.cyclic_beta_ne_gamma_zmod_five` (`Papers/arxiv_2605_26263/FactorizationCriteria.lean`).
- **Resolution**: In `Papers.arxiv_2605_26263.det_dicksonMatrix_eq_four_mul_trinomial_prod`, `Papers.arxiv_2605_26263.prod_polis`, and `Papers.arxiv_2605_26263.cor1poli`, the second and third equations match $2\gamma$ and $2\beta$ respectively, yielding the exact factorization $\Delta_{F_\varepsilon} = 4 P_1(\varepsilon) P_2(\varepsilon) P_3(\varepsilon)$.

### 2. Cube-Root Existence Step in the Proof of Theorem 3.2

- **Source location**: `Families_of_planar_functions_over_Fq3_V12.tex` (`arXiv:2605.26263`), Section 3, Theorem 3.2 (lines 546–586, specifically line 566).
- **Statement**: Every theorem statement in Section 3 holds as stated. In particular, the quadrinomial
  $$f(X) = -X^2 + 2 X^{q^2 + 1} + X^{2 q} - X^{2 q^2} \in \mathbb{F}_q[X]$$
  is planar over $\mathbb{F}_{q^3}$ for every odd prime power $q$.
- **Note**: The proof in line 566 selects an element $B \in \mathbb{F}_q^*$ satisfying $B^3 = 4$ and rescales a solution over $\mathbb{F}_q$. When $q \equiv 1 \pmod 3$, the cubing map $x \mapsto x^3$ on $\mathbb{F}_q^*$ has index $3$, so $4$ need not be a cube in $\mathbb{F}_q^*$.
- **Compiling counterexample (`ZMod 7`)**: Over the odd prime field $\mathbb{F}_7$ (`ZMod 7`), the cubes in $\mathbb{F}_7^*$ are $\{1, 6\}$, so no $B \in \mathbb{F}_7$ satisfies $B^3 = 4$. Formalized in `Papers.arxiv_2605_26263.no_cube_root_four_zmod_seven` (`Papers/arxiv_2605_26263/PlanarFamilies.lean`).
- **Resolution**: We formalize both the conditional rescaling argument when a cube root $B \in \mathbb{F}_q$ of $4$ exists (`Papers.arxiv_2605_26263.isPlanar_quadrinomial_family_of_cube_root`) and an unconditional proof of Theorem 3.2 valid for every odd prime power $q$ via the direct factorization $\Delta_{F_\varepsilon} = 4 \det(B_\varepsilon) \neq 0$ (`Papers.arxiv_2605_26263.isPlanar_quadrinomial_family`).

## Source & Attribution

- **Title**: *On planar functions over $\mathbb{F}_{q^3}$*
- **Author(s)**: João Paulo Guardieiro, Adler Marques, Luciane Quoos, Guilherme Tizziotti
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2605.26263 (`arXiv:2605.26263v1`); arXiv math.NT (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Organization

| Source Section & Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Thm. 1.1 & Lem. 1.2 | `Papers/arxiv_2605_26263/Preliminaries.lean` | `qLinearizedFin_isPermutation_iff_only_zero_root`, `qLinearizedFin_isPermutation_iff_det_dicksonMatrix_ne_zero` |
| Sec. 2, Eq. (1) & Prop. 2.1 | `Papers/arxiv_2605_26263/Preliminaries.lean` | `familyPoly`, `diffPoly`, `familyDiffCoeffs`, `det_dicksonMatrix_familyDiffCoeffs_eq`, `prop_condition` |
| Sec. 2, Lem. 2.2 | `Papers/arxiv_2605_26263/Preliminaries.lean` | `trinomialPoly`, `trinomialPoly_no_nonzero_roots_iff`, `trinomialPoly_aeval_ne_zero_iff` |
| Sec. 2, Prop. 2.3 & Prop. 2.4 | `Papers/arxiv_2605_26263/FactorizationCriteria.lean` | `matrixA`, `det_matrixA_eq`, `det_matrixA_ne_zero`, `matrixB`, `det_matrixB_eq`, `det_matrixB_ne_zero` |
| Sec. 2, Thm. 2.5 (Eq. (2)) & Cor. 2.6 | `Papers/arxiv_2605_26263/FactorizationCriteria.lean` | `HasSymmetricTrinomialCoeffs`, `SatisfiesFactorSystem`, `det_dicksonMatrix_eq_four_mul_trinomial_prod`, `prod_polis`, `cor1poli` |
| Sec. 3, Thm. 3.1 | `Papers/arxiv_2605_26263/PlanarFamilies.lean` | `isPlanar_trinomial_family` |
| Sec. 3, Thm. 3.2 | `Papers/arxiv_2605_26263/PlanarFamilies.lean` | `isPlanar_quadrinomial_family`, `isPlanar_quadrinomial_family_of_cube_root`, `no_cube_root_four_zmod_seven` |
| Sec. 3, Thm. 3.3 | `Papers/arxiv_2605_26263/PlanarFamilies.lean` | `twoParamOmega`, `isPlanar_two_param_family_iff` |
| Sec. 3, Thm. 3.4 | `Papers/arxiv_2605_26263/PlanarFamilies.lean` | `isPlanar_first_pentanomial`, `isPlanar_second_pentanomial` |
