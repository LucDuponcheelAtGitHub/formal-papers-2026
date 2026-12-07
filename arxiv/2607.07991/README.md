# On the Largest Size of Sum-Free Sets in Symmetric Regions (`arXiv:2607.07991`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Anubhab Ghosal and Dmitry Tsarev, *"On the largest size of sum-free sets in symmetric regions"* (`arXiv:2607.07991`).

## Source & Attribution

- **Title**: *On the largest size of sum-free sets in symmetric regions*
- **Author(s)**: Anubhab Ghosal, Dmitry Tsarev
- **Copyright**: Copyright © 2026 Anubhab Ghosal, Dmitry Tsarev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.07991v1 (`arXiv:2607.07991v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, lemma, proposition, theorem, corollary, extremal construction, and open conjecture/question in `arXiv:2607.07991` is formalized inside `namespace Papers.arxiv_2607_07991` and exported through `Papers/arxiv-2607.07991.lean`.
- All theorems are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms. In particular, the Castro-Silva–de Oliveira Filho–Slot–Vallentin exponential lower bound on spherical Gegenbauer polynomials ($P_{d,i}(1/2) \ge -\exp(-cd)$ for $i > 0$ and $d \ge d_0$), the spherical harmonic bilinear correlation expansion, and the exponential chromatic bound $\chi(\mathbb{R}^d) \le 9^d$ are all proved from first principles under standard Lean axioms.
- Open conjectures and questions stated in the paper (`SymmetricConvexSumFreeConjecture`, `UnitDistRatioExpBoundConjecture`, `SymmetricConvexDeltaFreeQuestion`) are defined as named `Prop` predicates and are never assumed as axioms; conditional implications noted in the paper take them as explicit hypotheses.

## Module Structure

| Module | Contents |
| --- | --- |
| `Papers/arxiv-2607.07991/Defs.lean` | Definition 2.1 ($\Delta$-free sets, maximal sum-free and $\Delta$-free densities $\sigma, \tau$ for probability measures, Euclidean regions, $\mathbb{S}^{d-1}$, and finite sets), open/closed ball coincidence, and spherical-shell reduction $\sigma(\mathbb{B}^d(0,1)) \le \sigma(\mathbb{S}^{d-1})$. |
| `Papers/arxiv-2607.07991/DigraphMantel.lean` | Directed-triangle-free digraphs, Lemma 2.2 (Brown–Harary directed Mantel bound $|E(G)| \le 2\lfloor n^2/4\rfloor$), sharpness via balanced complete bipartite digraphs, and the unit-distance ratio $G(d)$. |
| `Papers/arxiv-2607.07991/GegenbauerBound.lean` | Orthogonal Haar orbit pushforward onto $\mathbb{S}^{d-1}$, point stabilizers, Gamma-sum formula for $P_{d,i}(t)$, and the exponential lower bound $P_{d,i}(1/2) \ge -\exp(-d/100)$ for $d \ge 200$, $i > 0$. |
| `Papers/arxiv-2607.07991/SphericalHarmonicCorrelation.lean` | Spherical harmonic projection norms $\|f^{=i}\|_2^2$, Parseval's identity $\sum_{i=0}^\infty \|f^{=i}\|_2^2 = \|f\|_2^2$, and the orthogonal Haar bilinear correlation expansion $\int_{O(\mathbb{R}^d)} f(\rho u_0) f(\rho v_0)\,d\rho = \sum_{i=0}^\infty P_{d,i}(\langle u_0, v_0\rangle)\|f^{=i}\|_2^2$. |
| `Papers/arxiv-2607.07991/SymmetricCube.lean` | Theorem 1.1 ($\sigma([-1,1]^d) = 1/2$ for $d \ge 1$) via orthant decomposition and the Brunn–Minkowski inequality, $d = 0$ boundary evaluation, and the $3/5$ sum-free construction in $[0,1]^2$. |
| `Papers/arxiv-2607.07991/GaussianSphere.lean` | Proposition 2.3 (isotropic Gaussian $\Delta$-free density equals $1/2$), Proposition 1.5 ($\tau(\mathbb{S}^{d-1}) \le G(d)$), regular unit simplex difference set, Theorem 1.4 ($\tau(\mathbb{S}^{d-1}) \le 1/2 + 1/(2d)$ for odd $d$ and $1/2 + 1/(2(d+1))$ for even $d$), and the hemisphere lower bound $\tau(\mathbb{S}^{d-1}) \ge 1/2$. |
| `Papers/arxiv-2607.07991/UnitDistanceLowerBound.lean` | Exponential $(9^d)$-colorability of the Euclidean unit-distance graph, random balanced bipartition of $\chi$-colored digraphs, and Proposition 1.7 ($G(d) \ge \frac{1}{2}(1 + \exp(-Cd))$). |
| `Papers/arxiv-2607.07991/FourierSphere.lean` | Section 2.5 slice $S(z)$, reflection involution $y \mapsto z - y$, surface measure $\mu_{S(z)}$, exact disintegration identity and correlation upper/lower bounds, $\sigma(\mathbb{S}^{d-1}) \le 1/2 + \exp(-cd)$, and Proposition 1.3 ($\sigma(\mathbb{B}^d(0,1)) \le 1/2 + \exp(-cd)$ for $d \ge d_0$). |
| `Papers/arxiv-2607.07991/Conjectures.lean` | Conjecture 1.2, Conjecture 1.6, Question 3.1, Lemma 3.2 ($\sigma(R) \le \tau(R)$ on centrally symmetric regions and affine-span full-dimensional reduction), conditional implications, rescaled Hamming unit-distance digraphs, and Erdős's middle-thirds bound $\sigma(\mathbb{B}^d(0,1)) \ge 1/3$. |
| `Papers/arxiv-2607.07991.lean` | Root umbrella importing all nine modules. |

## Paper-to-Lean Index

| Paper Item (`arXiv:2607.07991`) | Primary Lean Declarations (`Papers.arxiv_2607_07991.*`) |
| --- | --- |
| Section 1, $[0, 1]^2$ construction ($\ge 3/5$) | `unitSquareConstruction`, `three_fifths_le_regionSumFreeDensity_unitSquare` |
| Theorem 1.1 (`thm: sum-free cube`) | `regionSumFreeDensity_symmUnitCube`, `half_le_regionSumFreeDensity_symmUnitCube`, `regionSumFreeDensity_symmUnitCube_le_half` |
| Conjecture 1.2 (`main conj`) | `SymmetricConvexSumFreeConjecture`, `regionSumFreeDensity_ball_le_half_of_conjecture` |
| Proposition 1.3 (`fourier prop`) | `exists_pos_regionSumFreeDensity_ball_le`, `exists_pos_regionSumFreeDensity_closedBall_le`, `regionSumFreeDensity_ball_le_half_add_exp`, `exists_pos_sphereSumFreeDensity_le` |
| Section 1, Erdős middle-thirds ($\ge 1/3$) | `one_third_le_regionSumFreeDensity_ball`, `one_third_le_regionSumFreeDensity_closedBall` |
| Theorem 1.4 (`thm: trangle-free sphere`) | `sphereDeltaFreeDensity_le`, `sphereDeltaFreeDensity_le_floor_div`, `finsetDeltaFreeDensity_regularUnitSimplexDiff_le`, `half_le_sphereDeltaFreeDensity` |
| Proposition 1.5 (`prop: bound of tau by G`) | `sphereDeltaFreeDensity_le_unitDistTriangleFreeRatio` |
| Conjecture 1.6 (`conj: bound on $G$`) | `UnitDistRatioExpBoundConjecture`, `sphereDeltaFreeDensity_exp_bound_of_unitDistRatioExpBoundConjecture`, `rescaledHammingDigraph`, `unitDistTriangleFreeRatio_le_rescaledHammingDigraph` |
| Proposition 1.7 (`prop: G lower bound`) | `exists_pos_unitDistTriangleFreeRatio_ge`, `half_mul_one_add_exp_neg_log_nine_le_unitDistTriangleFreeRatio`, `chromaticNumber_unitDistGraph_euclidean_le_exp` |
| Definition 2.1 | `IsDeltaFree`, `maxSumFreeDensity`, `maxDeltaFreeDensity`, `regionSumFreeDensity`, `regionDeltaFreeDensity`, `sphereSumFreeDensity`, `sphereDeltaFreeDensity`, `finsetSumFreeDensity`, `finsetDeltaFreeDensity` |
| Lemma 2.2 (`lem:digraph-no-triangle`) | `arcCount_le_two_mul_sq_div_four`, `arcCount_cast_le_two_mul_floor`, `arcCount_cast_le_sq_div_two`, `arcCount_balancedBipartiteDigraph` |
| Proposition 2.3 (`prop: gaussian triangle-free`) | `maxDeltaFreeDensity_stdGaussian`, `maxDeltaFreeDensity_isotropicGaussian` |
| Question 3.1 | `SymmetricConvexDeltaFreeQuestion`, `half_le_regionDeltaFreeDensity`, `symmetricConvexSumFreeConjecture_of_deltaFreeQuestion` |
| Lemma 3.2 | `regionSumFreeDensity_le_regionDeltaFreeDensity_of_neg_eq`, `regionSumFreeDensity_le_regionDeltaFreeDensity`, `regionSumFreeDensity_spanRestriction_le_regionDeltaFreeDensity` |
