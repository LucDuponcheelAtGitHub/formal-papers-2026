# Enumerating Integral Points on Triangles in $\mathbb{R}^3$ (`arXiv:2610.20899`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Enumerating Integral Points on Triangles in $\mathbb{R}^3$* by Max Aldrich, Daniel Gulbrandsen, and Clara Keddy (`arXiv:2610.20899v2`, submitted `2026-10-16`, updated `2026-10-19`).

## Formalization Notes

The notes below record six mathematical statement discrepancies encountered in the compiled LaTeX source `main.tex` (`arXiv:2610.20899v2`, submitted `2026-10-16`, updated `2026-10-19`), together with the corresponding compiling Lean counterexamples and sharp amended formulations.

---

### 1. Reversed Sublattice Inclusion in Cassels' Criteria (Section 2.1, Line 225)

- **Source location**: `main.tex`, Section 2.1 (`L223–226`, item ii).
- **Note**: Given a sublattice $\Lambda' \subseteq \Lambda$, item ii states $\Lambda \subseteq \Lambda' \subseteq [\Lambda' : \Lambda] \Lambda$ instead of $[\Lambda' : \Lambda] \Lambda \subseteq \Lambda' \subseteq \Lambda$ (a transcription reversal of Cassels' index-annihilation inclusion).
- **Compiling counterexample**:
  - `ZLattice.not_stdIntLattice_le_two_smul` (`PaperLib/NumberTheory/GeometryOfNumbers/Parallelepiped.lean`): for $\Lambda = \mathbb{Z}^2_{\mathrm{Eucl}}$ and $\Lambda' = 2\Lambda$, one has $\Lambda' \le \Lambda$, $[\Lambda : \Lambda'] = 4$, and $4\Lambda \le \Lambda'$, yet $\neg (\Lambda \le \Lambda')$ since $(1, 0) \in \Lambda \setminus \Lambda'$.
  - `Papers.arxiv_2610_20899.erratum_cassels_plane_counterexample` (`Papers/arxiv_2610_20899/ErrataCounterexamples.lean`): same counterexample transported onto the rank-$2$ plane integer lattice `ZLattice.planeIntLattice 0 0 1`.
- **Formalized statement**: `ZLattice.relIndex_smul_le` (`PaperLib/NumberTheory/GeometryOfNumbers/Parallelepiped.lean`) proves `((Λ'.toAddSubgroup.relIndex Λ.toAddSubgroup : ℤ) • Λ) ≤ Λ'`.

---

### 2. Special Triangle Open-Edge Hypothesis (Section 2.1, Definition 2.4 & Lemma 2.5)

- **Source location**: `main.tex`, Section 2.1 (Definition 2.4 at `L285` and Lemma 2.5 at `L296–306`).
- **Note**: A *special triangle* in $\Lambda$ is defined via the open-interior condition $\lvert \overset{\circ}{T} \cap \Lambda \rvert = 0$ (which permits additional lattice points along the open edges of $T$), and Lemma 2.5 asserts $\mathrm{Area}(T) = \det(\Lambda) / 2$ under that hypothesis. In dimension $2$, the formula $\mathrm{Area}(T) = \det(\Lambda)/2$ holds precisely for *elementary* triangles satisfying $T \cap \Lambda = \{p_0, p_1, p_2\}$ (no lattice points in the relative interior or on the open edges).
- **Compiling counterexample**:
  - `ZLattice.interior_empty_triangle_area_ne_half` (`PaperLib/NumberTheory/GeometryOfNumbers/PlanePick.lean`) and `Papers.arxiv_2610_20899.erratum_special_triangle_counterexample` (`Papers/arxiv_2610_20899/ErrataCounterexamples.lean`): inside `ZLattice.planeSubmodule 0 0 1` with `Λ = ZLattice.planeIntLattice 0 0 1`, the lattice triangle with vertices $(0,0,0)$, $(2,0,0)$, and $(0,1,0)$ has `interior T ∩ Λ = ∅`, contains $(1, 0, 0) \in \Lambda$ on an open edge, and has Euclidean area $1 \neq 1/2 = \mathrm{covol}(\Lambda)/2$.
- **Formalized statement**: `ZLattice.area_elementary_triangle_eq_half_covolume` (`PaperLib/NumberTheory/GeometryOfNumbers/PlanePick.lean`) proves $\mathcal{H}^2(T) = \mathrm{covol}(\Lambda) / 2$ under the boundary-and-interior hypothesis `convexHull ℝ {p₀, p₁, p₂} ∩ Λ = {p₀, p₁, p₂}`.

---

### 3. Period of a Sum of Quasi-Polynomials (Section 2.3, Line 470)

- **Source location**: `main.tex`, Section 2.3 (`L459–470`).
- **Note**: Line 459 defines the *period* of a periodic function as the *minimum* positive integer $p$ with $q(n + p) = q(n)$. Under that minimal-period convention, line 470 states that if $Q_1, \dots, Q_k$ are quasi-polynomials with periods $P_1, \dots, P_k$, then the period of $Q_1(t) + \cdots + Q_k(t)$ equals $\mathrm{lcm}(P_1, \dots, P_k)$. While this holds for a single quasi-polynomial written in reduced form $\sum_i a_i(t) t^i$ with minimally $p_i$-periodic coefficients $a_i$, oscillating terms across distinct summands $Q_1 + \cdots + Q_k$ can cancel, causing the minimal eventual quasi-period of the sum to strictly divide $\mathrm{lcm}(P_1, \dots, P_k)$.
- **Compiling counterexamples**:
  - `Papers.arxiv_2610_20899.erratum_sum_quasiPolynomial_period` (`Papers/arxiv_2610_20899/ErrataCounterexamples.lean`): $Q_1(n) = n^2 + (-1)^n$ and $Q_2(n) = n^2 - (-1)^n$ both have `minEventualQuasiPeriod = 2`, whereas $Q_1(n) + Q_2(n) = 2n^2$ has `minEventualQuasiPeriod = 1 ≠ Nat.lcm 2 2`.
  - `Papers.arxiv_2610_20899.minEventualQuasiPeriod_sum_quasi_strict_dvd` (`Papers/arxiv_2610_20899/QuasiPeriod.lean`): $Q_0(n) = n \bmod 2$ and $Q_1(n) = (n + 1) \bmod 2$ both have minimal eventual quasi-period `2`, whereas their sum $1$ has minimal eventual quasi-period `1 ≠ 2`.
- **Amended formulations**:
  - Single quasi-polynomial in power-basis form: `Papers.arxiv_2610_20899.minEventualQuasiPeriod_sum_periodic_mul_pow` (`Papers/arxiv_2610_20899/QuasiPeriod.lean`) proves `minEventualQuasiPeriod = Finset.univ.lcm p`.
  - General finite sum of quasi-polynomials: `Papers.arxiv_2610_20899.isQuasiPolynomialOfPeriod_sum_quasi` and `Papers.arxiv_2610_20899.minEventualQuasiPeriod_dvd_lcm_sum_quasi` (`Papers/arxiv_2610_20899/QuasiPeriod.lean`) prove that `Finset.univ.lcm P` is a period of the sum and `minEventualQuasiPeriod` divides `Finset.univ.lcm P`.

---

### 4. Projection Upper Bound Equality Condition (Section 3.2, Line 701)

- **Source location**: `main.tex`, Section 3.2 (`L694–701`).
- **Note**: Line 701 states that equality holds in the projection upper bound (`L698–700`) when "$a = 0$, $b \mid n$, and $c \mid n$". Under the standing assumption $a, b, c \in \mathbb{Z}_{>0}$, $a = 0$ is excluded; moreover, at $a = 0$ with $b \mid n$ and $c \mid n$, the $yz$-projection $(x, y, z) \mapsto (y, z)$ fails to be injective on nonnegative solutions of $0 \cdot x + b y + c z = n$, which form an infinite set rather than having cardinality equal to the finite projected-triangle count. Meanwhile, for $a > 1$ with $b \mid n$ and $c \mid n$, the projection inequality can be strict. The intended condition is $a = 1$, $b \mid n$, and $c \mid n$.
- **Compiling counterexamples**:
  - `Papers.arxiv_2610_20899.erratum_proj_zero_coeff_infinite` (`Papers/arxiv_2610_20899/ErrataCounterexamples.lean`): at $(a, b, c, n) = (0, 1, 1, 1)$, the solution set $\{x \in \mathbb{N}^3 \mid 0 x_0 + x_1 + x_2 = 1\}$ is infinite (containing $(k, 1, 0)$ for all $k \in \mathbb{N}$), and the $yz$-projection is not injective on the solution set ($(0, 1, 0) \neq (1, 1, 0)$ share image $(1, 0)$), whereas the Pick projection formula gives $3$.
  - `Papers.arxiv_2610_20899.erratum_proj_strict_two_three_six` (`Papers/arxiv_2610_20899/ErrataCounterexamples.lean`): for $(a, b, c, n) = (2, 3, 6, 6)$ (where $b \mid n$ and $c \mid n$), `Nat.denumerant ![2, 3, 6] 6 = 3 < 4`.
- **Formalized statement**: `Papers.arxiv_2610_20899.denumerant_eq_proj_pick_of_one_dvd` (`Papers/arxiv_2610_20899/ProjectionBounds.lean`) proves exact equality when $a = 1$, $b \mid n$, and $c \mid n$ for $0 < b, c$.

---

### 5. Omitted Coprimality Hypotheses for $N_{\{a,b,c\}}$ and $U_{\{a,b,c\}}$ (Section 3.2, Remark 3.6)

- **Source location**: `main.tex`, Section 3.2, Remark 3.6 (`L811–813`).
- **Note**: Remark 3.6 states without any coprimality assumption on $(a, b, c)$ that $N_{\{a,b,c\}}(n)$ yields an upper bound on $P_{\{a,b,c\}}(n)$ which is sharp when both $a$ and $b$ divide both $n$ and $c$. Note that $a \mid c$ and $b \mid c$ preclude inheriting Theorem C's standing assumption $\gcd(a, c) = \gcd(b, c) = 1$ whenever $a > 1$ or $b > 1$; however, $\gcd(a, b) = 1$ is still required: when $\gcd(a, b) > 1$, $P_{\{a,b,c\}}(n)$ can strictly exceed $N_{\{a,b,c\}}(n)$ even when $a, b \mid c$ and $a, b \mid n$. (Similarly, the tighter upper bound $U_{\{a,b,c\}}(n)$ in Theorem C requires $\gcd(a, c) = \gcd(b, c) = 1$ in addition to $\gcd(a, b) = 1$.)
- **Compiling counterexamples**:
  - `Papers.arxiv_2610_20899.erratum_boundN_noncoprime_ab` (`Papers/arxiv_2610_20899/ErrataCounterexamples.lean`): for $(a, b, c, n) = (2, 2, 2, 4)$ (where $a, b \mid c$ and $a, b \mid n$), `Nat.denumerant ![2, 2, 2] 4 = 6 > 9 / 2 = denumerantBoundN 2 2 2 4`.
  - `Papers.arxiv_2610_20899.erratum_boundU_noncoprime_ac` (`Papers/arxiv_2610_20899/ErrataCounterexamples.lean`): for $(a, b, c, n) = (2, 1, 2, 2)$ (where $\gcd(a, b) = 1$ holds and $\gcd(a, c) = 2$), `Nat.denumerant ![2, 1, 2] 2 = 3 > 5 / 2 = denumerantUpperBound 2 1 2 2`.
- **Amended formulations**: `Papers.arxiv_2610_20899.denumerant_le_denumerantBoundN` and `Papers.arxiv_2610_20899.denumerant_eq_denumerantBoundN_of_dvd` (`Papers/arxiv_2610_20899/CoinFrobenius.lean`) establish $P_{\{a,b,c\}}(n) \le N_{\{a,b,c\}}(n)$ and equality when $a, b \mid c$ and $a, b \mid n$ under the hypothesis `Nat.Coprime a b`.

---

### 6. Existence of the Exact-$k$ Generalized Frobenius Number (Abstract, Line 46; Introduction, Line 110; Remark 3.7, Lines 815–820)

- **Source location**: `main.tex`, Abstract (`L46`), Introduction (`L110`), and Remark 3.7 (`L814–822`).
- **Note**:
  1. The Abstract (`L46`) and Introduction (`L110`) state that the $k$th Frobenius number exists for *any* triple of positive integers $a, b, c$ and any $k$, omitting the required hypothesis $\gcd(a, b, c) = 1$. When $\gcd(a, b, c) > 1$, every $n$ not divisible by $\gcd(a, b, c)$ has $P_{\{a,b,c\}}(n) = 0$, so $\{n \in \mathbb{N} \mid P_{\{a,b,c\}}(n) = 0\}$ has no maximum.
  2. Remark 3.7 (`L815–820`) defines the $k$th Frobenius number as the *largest integer $n$ such that $P_{\{a,b,c\}}(n) = k$*, and infers from the Frobenius bound inequality in Remark 3.7 that it exists for every $k$ and every pairwise coprime triple $a, b, c > 0$. While that bound implies that $\{n \in \mathbb{N} \mid P_{\{a,b,c\}}(n) = k\}$ is bounded above whenever $\gcd(a, b, c) = 1$, exact fibers $\{n \in \mathbb{N} \mid P_{\{a,b,c\}}(n) = k\}$ can be **empty** even for pairwise coprime weights (for both $1 \in \{a, b, c\}$ and $a, b, c \ge 2$). By contrast, the *at-most-$k$* generalized Frobenius number $\max\{n \in \mathbb{N} \mid P_{\{a,b,c\}}(n) \le k\}$ exists unconditionally for all $k \ge 1$ whenever $\gcd(a, b, c) = 1$.
- **Compiling counterexamples**:
  - `Papers.arxiv_2610_20899.erratum_frobenius_noncoprime_unbounded` (`Papers/arxiv_2610_20899/ErrataCounterexamples.lean`): `¬ BddAbove {n : ℕ | Nat.denumerant ![2, 2, 2] n = 0}` (every odd $n$ has $0$ representations).
  - `Papers.arxiv_2610_20899.erratum_frobenius_one_two_three_six_empty` (`Papers/arxiv_2610_20899/ErrataCounterexamples.lean`): for pairwise coprime $\{1, 2, 3\}$, `{n : ℕ | Nat.denumerant ![1, 2, 3] n = 6} = ∅` (values transition directly from $5$ at $n = 5$ to $\ge 7$ for all $n \ge 6$).
  - `Papers.arxiv_2610_20899.erratum_frobenius_two_three_five_ten_empty` (`Papers/arxiv_2610_20899/ErrataCounterexamples.lean`): for pairwise coprime $\{2, 3, 5\}$ (all weights $\ge 2$), `{n : ℕ | Nat.denumerant ![2, 3, 5] n = 10} = ∅` (values are $< 10$ for $n < 20$ and $\ge 11$ for all $n \ge 20$).
- **Amended formulations** (`Papers/arxiv_2610_20899/CoinFrobenius.lean`):
  - `Papers.arxiv_2610_20899.bddAbove_denumerant_le` and `Papers.arxiv_2610_20899.bddAbove_denumerant_eq`: both $\{n \mid P(n) \le k\}$ and $\{n \mid P(n) = k\}$ are `BddAbove` for all $0 < a, b, c$ with $\gcd(a, b, c) = 1$.
  - `Papers.arxiv_2610_20899.exists_isGreatest_denumerant_le`: for $k \ge 1$ and $\gcd(a, b, c) = 1$, $\max\{n \in \mathbb{N} \mid P_{\{a,b,c\}}(n) \le k\}$ always exists.
  - `Papers.arxiv_2610_20899.exists_isGreatest_denumerant_eq_iff`: for any $k \in \mathbb{N}$ and $\gcd(a, b, c) = 1$, the exact-$k$ Frobenius number exists if and only if $\{n \in \mathbb{N} \mid P_{\{a,b,c\}}(n) = k\}$ is nonempty.
  - `Papers.arxiv_2610_20899.isGreatest_denumerant_zero_iff_frobeniusNumber`: bridges $k = 0$ directly to Mathlib's `FrobeniusNumber`.

## Source & Attribution

- **Title**: *Enumerating Integral Points on Triangles in $\mathbb{R}^3$*
- **Author(s)**: Max Aldrich, Daniel Gulbrandsen, Clara Keddy
- **Copyright**: Copyright © 2026 Max Aldrich, Daniel Gulbrandsen, Clara Keddy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.20899 (`arXiv:2610.20899v2`, submitted `2026-10-16`, updated `2026-10-19`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint; six statement formulations from the compiled source are adjusted where mathematically required (documented in `## Formalization Notes`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes every formalizable mathematical definition, construction, lemma, proposition, theorem, corollary, example, and remark in the compiled body of `main.tex` strictly preceding `\end{document}`, with all paper-specific declarations placed inside `namespace Papers.arxiv_2610_20899`.
- **Statement Discrepancies**: Six compiled-source statement discrepancies are documented, accompanied by compiling Lean counterexamples on genuine mathematical objects and sharp amended theorems, in `## Formalization Notes`.

## Module & Source Correspondence

| Source Section / Results | Module | Main Formalized Results |
|:--- |:--- |:--- |
| Section 2.1 (`L183–283`, Lemma 2.3) | `PaperLib.NumberTheory.GeometryOfNumbers.Parallelepiped` | Coordinate embedding and unit covolume for `EuclideanLattice.stdIntLattice`, Cassels sublattice index annihilation `ZLattice.relIndex_smul_le`, and the Fundamental Parallelepiped Criterion `ZLattice.parallelepiped_inter_subset_parallelepipedVertices_iff` |
| Section 2.1 (`L307–382`, Equation (3)) | `PaperLib.NumberTheory.GeometryOfNumbers.PlaneLattice` | Rank-`2` integer plane lattices `ZLattice.planeIntLattice` in `ZLattice.planeSubmodule`, explicit Bézout `ℤ`-bases, cross-product covolumes `ZLattice.covolume_eq_norm_cross`, and `ZLattice.covolume_planeIntLattice` |
| Section 2.1 (`L284–382`, Definition 2.4, Lemma 2.5, Lemma 2.6, Equation (2)) | `PaperLib.NumberTheory.GeometryOfNumbers.PlanePick` | Elementary lattice triangle area `ZLattice.area_elementary_triangle_eq_half_covolume`, 3D rank-`2` lattice Pick's theorem `ZLattice.pick_theorem_plane` and `ZLattice.pick_theorem_planeIntLattice`, and sharpness witnesses |
| Section 2.2 (`L389–447`, Lemma 2.8, Equations (4)–(5)) | `PaperLib.NumberTheory.Denumerant.Binner` | Cardinality bridges and head/tail recursion for `Nat.denumerant`, fractional-part and compounded-floor identities, and Binner's pairwise-coprime reduction `Nat.denumerant_binner_reduction` |
| Section 2.2 (`L415–438`, Lemma 2.10) | `PaperLib.NumberTheory.Denumerant.Popoviciu` | Popoviciu's two-variable denumerant theorem (`Nat.denumerant_pair_eq_popoviciu_rat`, `Nat.denumerant_pair_eq_popoviciu`), non-divisibility vanishing, and complete/partial coprime modular residue sum identities |
| Sections 1, 2.2 & 3.1 (`L68–100`, `L383–388`, Definition 2.7, Equation (6)) | `Papers.arxiv_2610_20899.AxialTriangleDefs` | `axialTriangle`, `IsAxialTriangle`, `isAxialTriangle_iff_exists_vertices`, `axialTriangleBoundary`, `axialTriangleRelInterior`, octant reflections `exists_octant_isometry_axialTriangle`, plane shifts `axialShiftedPolygon`, and denumerant bridges |
| Sections 1 & 3.1 (Theorem A, Theorem 3.1, Corollary B, Corollary 3.2, Example 1.2) | `Papers.arxiv_2610_20899.AxialTriangleCount` | Both independent proofs of Theorem A / 3.1 (`denumerant_axial_plane` via Popoviciu and `ncard_axialTriangle_inter_stdIntLattice_pick` via 3D Pick), signed integer extension `ncard_axialTriangle_inter_stdIntLattice_int`, Egyptian fraction equivalence, Corollaries B & 3.2, and three-bin partition formula |
| Section 3.2 (`L689–731`, projection upper bound & GCD reduction) | `Papers.arxiv_2610_20899.ProjectionBounds` | Projection upper bound `denumerant_le_proj_pick` via 2D Pick's theorem (`yz`-leastness `proj_pick_yz_le_xz`, `proj_pick_yz_le_xy`, and repaired `a = 1` sharpness `denumerant_eq_proj_pick_of_one_dvd`), general GCD reduction `denumerant_gcd_reduction`, and closed-form bounds `denumerantBoundN`, `denumerantUpperBound`, `denumerantLowerBound`, `denumerantBoundGap` |
| Sections 1 & 3.2 (`L102–109`, `L732–799`, Theorem C & gap bound) | `Papers.arxiv_2610_20899.QuasiPolyBounds` | Theorem C (`denumerantLowerBound_le`, `le_denumerantUpperBound`, `denumerantBoundGap_le`, `isQuasiPolynomialOfPeriod_denumerantUpperBound`, `isQuasiPolynomialOfPeriod_denumerantLowerBound`), exact minimal eventual quasi-period `a * b * c`, and sharpness at `k * (a * b * c)` |
| Section 2.3 (`L458–485`, Example 2.11) | `Papers.arxiv_2610_20899.QuasiPeriod` | Exact period `a` of `gcd(a, b * n)` (`minEventualQuasiPeriod_gcd_mul`), exact LCM minimal period for `∑ c_i(n) n^i`, repaired LCM divisibility for quasi-polynomial sums, and unit square / half-height rectangle Ehrhart counts (`minEventualQuasiPeriod = 2`) |
| Section 3.1 (`L648–687`, Remark 3.3, Example 3.4) | `Papers.arxiv_2610_20899.AxialEhrhart` | Axial-triangle `ehrCount`, `affineDim = 2`, `HasEhrhartRationalSeries`, and `hStarPoly`, Ehrhart–Macdonald reciprocity (`ehrCount_axialTriangleRelIntSet_reciprocity`, `one_sub_X_pow_mul_axialTriangleRelIntSet_series`), unit axial triangle binomial counts, and stars-and-bars formulas (`denumerant_ones`, `ncard_pos_sum_eq_choose`) |
| Section 3.2 (`L59`, `L800–822`, Remark 3.6, Remark 3.7) | `Papers.arxiv_2610_20899.CoinFrobenius` | Coin-change `{5, 10, 25} → {1, 2, 5}` bounds and parity characterization, `{1, 2, c}` rounding (`⌈L⌉ = P = ⌊U⌋`), repaired Remark 3.6 (`denumerant_le_denumerantBoundN`, `denumerant_eq_denumerantBoundN_of_dvd`), and repaired Remark 3.7 (`frobenius_bound_ineq`, `bddAbove_denumerant_le`, `exists_isGreatest_denumerant_le`, `exists_isGreatest_denumerant_eq_iff`, `isGreatest_denumerant_zero_iff_frobeniusNumber`) |
| Formalization notes witnesses (`L46`, `L110`, `L225`, `L285–306`, `L470`, `L701`, `L811–820`) | `Papers.arxiv_2610_20899.ErrataCounterexamples` | Compiling counterexamples on genuine mathematical carriers for all six compiled-source statement discrepancies |
