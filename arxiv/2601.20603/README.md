# A Canonical Characterization of Normal Functions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peter V. Dovbush and Steven G. Krantz, *A Canonical Characterization of Normal Functions* (`arXiv:2601.20603v2`), proving every sound definition, proposition, lemma, theorem (including both the global and local versions of Alexander's Theorem 3.1), and corollary in Sections 1–4 alongside a formal disproof of the converse of Theorem 3.3(a) for all dimensions $n \ge 2$ (`Papers.arxiv_2601_20603.exists_not_isNormalOnUnitBall_forall_sphere_isNormalMeromorphic`) and sharp repaired characterizations.

## Source & Attribution

- **Title**: *A Canonical Characterization of Normal Functions*
- **Author(s)**: Peter V Dovbush, Steven G Krantz
- **Copyright**: Copyright © 2026 Peter V Dovbush, Steven G Krantz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.20603 (`arXiv:2601.20603v2`); arXiv math.CV
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized source**: `separate-normality.tex` (`arXiv:2601.20603v2`, Sections 1–4).
- **Namespace**: All declarations live inside `namespace Papers.arxiv_2601_20603` and are exported from `Papers/arxiv_2601_20603.lean`.

## Formalization Notes

### Converse of Theorem 3.3(a) in Dimension $n \ge 2$

- **Source location**: `separate-normality.tex:376–384, 386–401` (`arXiv:2601.20603v2`, Section 3, Theorem 3.3 part (a)).
- **Discrepancy**: Part (a) of Theorem 3.3 states that a holomorphic function $f$ on the unit ball $\mathbb{B} \subset \mathbb{C}^n$ is normal if and only if its restriction to every complex line through the origin is normal on $\mathbb{D}$. While the forward implication holds in every dimension and the equivalence holds for $n \le 1$, the converse fails for every $n \ge 2$. In the proof of part (a) (lines 387–401), applying Theorem 3.1 to the one-element family $\mathcal{F} = \{f\}$ conflates Montel normality of the singleton family $\{f\}$—which holds trivially for every holomorphic function—with normality of $f$ in the sense of Definition 2.2, which requires Montel normality of the full automorphism orbit $\{f \circ g \mid g \in \operatorname{Aut}(\mathbb{B})\}$. All remaining results in the paper (including both the global and local assertions of Theorem 3.1, Theorem 3.3(b), Corollary 3.5 which relies on the local version of Theorem 3.1 for families, and Theorem 4.3 which relies on Theorems 1.3 and 2.1) are independent of the converse of Theorem 3.3(a) and are proved in full.
- **Counterexample**: For every integer $n \ge 2$, define $f : \mathbb{B}^n \to \mathbb{C}$ by
  $$f(z) = \frac{z_1}{1 - z_0}$$
  (with zero-indexed coordinates $z_0, z_1$). Then:
  1. $f$ is holomorphic on the open Euclidean unit ball $\mathbb{B}^n$ since $\lvert z_0 \rvert \le \|z\| < 1$.
  2. For every unit vector $c \in \partial \mathbb{B}^n$, the restriction $g_c(\zeta) = f(\zeta c) = \zeta c_1 / (1 - \zeta c_0)$ on $\mathbb{D}$ is bounded—either identically zero if $c_1 = 0$, or bounded by $\lvert c_1 \rvert / (1 - \lvert c_0 \rvert)$ if $c_1 \ne 0$ (since $\lvert c_0 \rvert^2 + \lvert c_1 \rvert^2 \le 1$ forces $\lvert c_0 \rvert < 1$)—and hence normal on $\mathbb{D}$.
  3. However, $f$ is not normal on $\mathbb{B}^n$: at $z = r e_0$ ($0 < r < 1$) in the transverse direction $v = e_1$, one has $f(r e_0) = 0$, $df(r e_0)(e_1) = (1 - r)^{-1}$, and $ds_{\mathbb{B}^n}^2(r e_0, e_1) = (n + 1)/(1 - r^2)$, so
     $$\frac{L_{r e_0}(\log(1 + \lvert f \rvert^2), e_1)}{ds_{\mathbb{B}^n}^2(r e_0, e_1)} = \frac{1 + r}{(n + 1)(1 - r)} \longrightarrow +\infty \quad \text{as } r \to 1^-,$$
     contradicting the Bergman-metric criterion of Theorem 2.5 (and equivalently Definition 4.2 / Theorem 4.3).
  - **Lean disproof declarations** (`Papers/arxiv_2601_20603/RadialNormalFunctions.lean`, proved under standard Lean axioms):
    - `Papers.arxiv_2601_20603.radialNormalCounterexample`
    - `Papers.arxiv_2601_20603.differentiableOn_radialNormalCounterexample` (standing-hypothesis witness)
    - `Papers.arxiv_2601_20603.isNormalOnUnitBall_proj_zero_fin_two` (standing-hypothesis witness)
    - `Papers.arxiv_2601_20603.bounded_restrictOriginLine_radialNormalCounterexample`
    - `Papers.arxiv_2601_20603.isNormalMeromorphic_restrictOriginLine_radialNormalCounterexample`
    - `Papers.arxiv_2601_20603.not_isNormalOnUnitBall_radialNormalCounterexample`
    - `Papers.arxiv_2601_20603.not_isNormalOnDomain_radialNormalCounterexample`
    - `Papers.arxiv_2601_20603.exists_not_isNormalOnUnitBall_forall_sphere_isNormalMeromorphic`
- **Sharp repaired characterizations formalized in Lean**:
  1. **Forward implication in all dimensions** (`Papers/arxiv_2601_20603/RadialNormalFunctions.lean`): `Papers.arxiv_2601_20603.isNormalMeromorphic_restrictOriginLine_of_isNormalOnUnitBall` and `Papers.arxiv_2601_20603.isNormalOnDomain_restrictOriginLine_of_isNormalOnUnitBall`.
  2. **Exact equivalence for $n \le 1$** (`Papers/arxiv_2601_20603/RadialNormalFunctions.lean`): `Papers.arxiv_2601_20603.isNormalOnUnitBall_iff_forall_sphere_isNormalMeromorphic_of_le_one`.
  3. **Radial equivalence in all dimensions via the full $\operatorname{Aut}(\mathbb{B}^n)$-orbit** (`Papers/arxiv_2601_20603/SeparateNormality.lean`): `Papers.arxiv_2601_20603.isNormalOnUnitBall_iff_forall_sphere_isMontelNormalOn_translates`, showing that a holomorphic function $f$ on $\mathbb{B}^n$ is normal if and only if for every unit vector $c \in \partial\mathbb{B}^n$, the restricted orbit $\{ \zeta \mapsto f(\gamma(\zeta c)) \mid \gamma \in \operatorname{Aut}(\mathbb{B}^n) \}$ is Montel normal on $\mathbb{D}$ (combining Definition 2.2 with Theorem 3.1 / Theorem 3.3(b)).
  4. **General analytic-disc characterization** (`Papers/arxiv_2601_20603/KobayashiNormality.lean`): `Papers.arxiv_2601_20603.isNormalOnDomain_iff_isMontelNormalOn_comp_disc` (Theorem 4.3), which characterizes normality on any open domain $\Omega \subset \mathbb{C}^n$ by testing all holomorphic maps $\varphi : \mathbb{D} \to \Omega$.

## Section-to-Module Mapping

| Paper Section & Result | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 1 (`lines 84–86`, support for Thms. 1.1 & 1.3): Spherical metric, convex Lipschitz lemma, Montel vs. spherical normality | `Papers/arxiv_2601_20603/SphericalMetric.lean` | `sphericalChordalDist_coe_coe`, `lipschitzOnWith_iff_convex_limsup_le`, `IsMontelNormalOn`, `IsMontelNormalAt`, `IsSphericalNormalOn`, `isMontelNormalOn_iff_isSphericalNormalOn` |
| Sections 1–2 (`lines 99–155, 177–207`): Meromorphic spherical derivative $\mu(f)$ and compatibility with `Complex.sphericalDeriv` | `Papers/arxiv_2601_20603/SphericalDerivative.lean` | `meromorphicToSphere`, `sphericalMu`, `continuousOn_sphericalMu`, `sphericalMu_eq_two_mul_sphericalDeriv` (with `Complex.re_leviForm_log_one_add_norm_sq_self` and `Complex.sphericalDeriv` imported upstream) |
| Section 1: Yosida's class $(A)$ (Thm. 1.1, ), Marty's criterion for meromorphic families, invariant meromorphic families and Lehto–Virtanen normal functions (Thm. 1.3, , eq. `(1.1)`) | `Papers/arxiv_2601_20603/MeromorphicNormality.lean` | `isSphericalNormalOn_meromorphic_iff_locally_bounded`, `IsYosidaClassA`, `IsInvariantMeromorphicFamily`, `IsNormalMeromorphic`, `isYosidaClassA_iff_exists_bound`, `isSphericalNormalOn_invariant_iff_bound_zero`, `isNormalMeromorphic_iff_bound` |
| Section 2: Multivariable Marty's theorem (Thm. 2.1, ), Bergman metric on $\mathbb{B}^n$, normal functions (Def. 2.2, ), Prop. 2.3, $\operatorname{Aut}(\mathbb{B}^n)$-invariant families (Def. 2.4, ), Thm. 2.5 | `Papers/arxiv_2601_20603/MultivariableMarty.lean` | `isMontelNormalOn_iff_forall_compact_bound_sphericalDeriv`, `IsNormalOnUnitBall`, `IsAutInvariantUnitBallFamily`, `bergmanInner_comp_isBiholomorphicOn`, `isNormalOnUnitBall_of_leviForm_le_mul_bergmanInner`, `exists_leviForm_le_mul_bergmanInner_of_isMontelNormalOn` |
| Section 3 (support): Multivariable Hartogs's lemma on polydiscs and Euclidean domains | `Papers/arxiv_2601_20603/PolydiscHartogs.lean` | `logModulusDeficitPi`, `eventually_forall_norm_le_of_limsup_norm_le_pi`, `eventually_forall_norm_le_of_limsup_norm_le_euclidean` |
| Section 3: Formal & convergent multivariate power series (`lines 415–423`), homogeneous Taylor polynomials, Baire-category cone-to-sphere estimates, Hartogs's convergence theorem (Cor. 3.5, ) | `Papers/arxiv_2601_20603/HartogsPowerSeries.lean` | `IsConvergentPowerSeries`, `IsConvergentMvPowerSeries`, `restrictLine`, `homogPart`, `homogTaylorPoly`, `exists_ball_norm_le_of_sphere_cone_bound`, `exists_ball_ne_zero_inv_norm_le_of_sphere_cone_lower_bound`, `isConvergentMvPowerSeries_of_forall_restrictLine` |
| Section 3: Radial restrictions of normal functions on $\mathbb{B}^n$ (Thm. 3.3(a), : forward direction, $n \le 1$ equivalence, and $n \ge 2$ counterexample) | `Papers/arxiv_2601_20603/RadialNormalFunctions.lean` | `restrictOriginLine`, `isNormalMeromorphic_restrictOriginLine_of_isNormalOnUnitBall`, `isNormalOnUnitBall_iff_forall_sphere_isNormalMeromorphic_of_le_one`, `radialNormalCounterexample`, `exists_not_isNormalOnUnitBall_forall_sphere_isNormalMeromorphic` |
| Section 3: Global Alexander's radial separate-normality theorem for holomorphic families (Thm. 3.1  `lines 357–363` & Thm. 3.3(b)  `line 382`), repaired $\operatorname{Aut}(\mathbb{B}^n)$-orbit radial characterization of normal functions, partial-sum normality bridge for Cor. 3.5 | `Papers/arxiv_2601_20603/SeparateNormality.lean` | `isMontelNormalOn_of_forall_compact_bound`, `isMontelNormalOn_unitBall_of_forall_sphere_restrictOriginLine`, `isMontelNormalOn_unitBall_iff_forall_sphere_restrictOriginLine`, `isNormalOnUnitBall_iff_forall_sphere_isMontelNormalOn_translates`, `isConvergentMvPowerSeries_of_isMontelNormalAt_partialSums` |
| Section 3: Local Alexander's theorem at the origin (Thm. 3.1  `lines 364–365`), local-Alexander proof of Hartogs's theorem (Cor. 3.5  `lines 429–462`), and local-vs-global separation witnesses | `Papers/arxiv_2601_20603/LocalSeparateNormality.lean` | `isMontelNormalOn_ball_of_forall_sphere_isMontelNormalAt`, `isMontelNormalAt_zero_of_forall_sphere_restrictOriginLine`, `isMontelNormalAt_zero_iff_forall_sphere_restrictOriginLine`, `isMontelNormalAt_partialSums_of_forall_sphere_restrictLine`, `isConvergentMvPowerSeries_of_forall_sphere_restrictLine_via_localAlexander` |
| Section 4: Kobayashi metric comparisons and invariant metrics on $\mathbb{B}^n$ (Def. 4.1 via `Complex.kobayashiMetric`), normal holomorphic functions on domains $\Omega \subset \mathbb{C}^n$ (Def. 4.2, ), analytic-disc characterization (Thm. 4.3) | `Papers/arxiv_2601_20603/KobayashiNormality.lean` | `kobayashiMetric_unitBall`, `kobayashiMetric_unitBall_eq_caratheodoryReiffenOn`, `kobayashiMetric_sq_eq_bergmanInner_div`, `exists_eq_mul_kobayashiMetric_of_isBiholomorphicOn_invariant`, `IsNormalOnDomain`, `isNormalOnDomain_unitBall_iff_isNormalOnUnitBall`, `isNormalOnDomain_iff_isMontelNormalOn_comp_disc` |
