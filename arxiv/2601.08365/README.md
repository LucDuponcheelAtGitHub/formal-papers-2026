# Impacted Buildings for $\mathrm{GL}(2)$ (`arXiv:2601.08365v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Impacted Buildings for GL(2)*
- **Author(s)**: Malors Espinosa, Zander Karaganis
- **Copyright**: Copyright © 2026 Malors Espinosa, Zander Karaganis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.08365 (`arXiv:2601.08365v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of Malors Espinosa and Zander Karaganis, *Impacted Buildings for $\mathrm{GL}(2)$* (`arXiv:2601.08365v1`, submitted 2026-01-13, single version), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or `megatheorem` declarations.

All definitions, lemmas, propositions, theorems, corollaries, and examples from Sections 1–6 of the compiled preprint are formalized on canonical shared carriers from `Mathlib`, `TauCeti`, and the shared Bruhat–Tits tree module `PaperLib.Geometry.Building.SerreTree` (which proves Serre's tree theorem, $(q + 1)$-regularity, invariant-factor distance, and isometric standard apartments on `BruhatTits.vertexGraph` at $n = 2$). Five minor source discrepancies in the preprint (in Proposition 3, Lemma 3 / Proposition 6, Theorem 5, Proposition 14, and Theorem 9) are documented with compiling counterexamples and repaired statements in [Formalization Notes](#formalization-notes).

## Module Map

Exported through [Papers/arxiv_2601_08365.lean](Papers/arxiv_2601_08365/) inside `namespace Papers.arxiv_2601_08365`:

| Module | Paper Sections & Key Results |
| :--- | :--- |
| [ImpactedBuildingDefs.lean](Papers/arxiv_2601_08365/ImpactedBuildingDefs.lean) | §2.1–2.2: `ImpactedBuilding`, basins $\mathscr{P}$, heights $h(v)$, layers $\mathscr{R}_n$, and `WayOut` (Definitions 1–2, 4). |
| [ImpactedBuildingGenFun.lean](Papers/arxiv_2601_08365/ImpactedBuildingGenFun.lean) | §2.1, §2.3: layer and basin generating functions $\zeta_v(X)$, $\zeta_v^{\mathscr{P}}(X)$, geodesic characterization (Proposition 1), finite-basin rationality (Corollary 1), and the way-out recurrence (Theorem 1). |
| [CoxeterLineExamples.lean](Papers/arxiv_2601_08365/CoxeterLineExamples.lean) | §2: Coxeter complex $\widetilde{A}_1$ unramified and ramified basins and explicit generating functions (Examples 1–2). |
| [TreeBranchCounting.lean](Papers/arxiv_2601_08365/TreeBranchCounting.lean) | §3: homogeneous $(m + 1)$-regular impacted trees $\mathscr{B}_U(m)$, $\mathscr{B}_R(m)$, $\mathscr{B}_S(m)$ and walk-count formulas (Definition 6, Lemmas 1–3, Propositions 2, 4). |
| [ExplicitGeneratingFunctions.lean](Papers/arxiv_2601_08365/ExplicitGeneratingFunctions.lean) | §3: explicit rational generating functions and order polynomials $R_n, U_n, S_n$ (Propositions 3, 5, 6 and geodesic remark), plus counterexamples to printed formulas in Proposition 3, Lemma 3, and Proposition 6. |
| [QuadraticOrders.lean](Papers/arxiv_2601_08365/QuadraticOrders.lean) | §4.1–4.2, §5.2–5.4: reduced 2-dimensional $K$-algebra trichotomy, monogenicity of $\mathcal{O}_L$, generators (Propositions 10, 14, 17, plus dyadic counterexample on $\mathbb{Q}_2(\zeta_3)$), main sequence of orders $\mathcal{O}_n$, rank-2 ideals, and the traveling map (Theorem 3). |
| [IdealTypes.lean](Papers/arxiv_2601_08365/IdealTypes.lean) | §4.1–4.4: principal and full order zeta functions, Theorem 4 recurrence, ideal types and contributions, repaired Theorem 5 with counterexample on $\mathbb{Q}_3(\sqrt{3})$, and Dirichlet series summability for $\mathrm{Re}(s) > 0$. |
| [UnitFiltration.lean](Papers/arxiv_2601_08365/UnitFiltration.lean) | §4.4, §5.1: unit subgroup indices $[\mathcal{O}_0^* : \mathcal{O}_n^*]$ (Proposition 7), slope maps $M_n$ (Proposition 8, Corollary 2, Proposition 9), and multi-index coset representatives (Theorem 6). |
| [OrderZetaPolynomials.lean](Papers/arxiv_2601_08365/OrderZetaPolynomials.lean) | §4.1, §4.4: formal `PowerSeries ℚ` and analytic `ℂ` ($\mathrm{Re}(s) > 0$) order zeta polynomial formulas (Theorem 2). |
| [BuildingDictionary.lean](Papers/arxiv_2601_08365/BuildingDictionary.lean) | §5.1–5.4: lattice homothety dictionary into `BruhatTits.LatticeVertex 𝒪[K] K 2`, Proposition 12 ($\pi\mathcal{O}_n$), left-multiplication action of $L^\times$ in $\mathrm{GL}_2(K)$, and the impacted Bruhat–Tits trees $\mathscr{B}_U, \mathscr{B}_R, \mathscr{B}_S$. |
| [RamifiedLocations.lean](Papers/arxiv_2601_08365/RamifiedLocations.lean) | §5.2: high and low ideal vertices in the ramified Bruhat–Tits tree (Propositions 11, 13, Corollaries 3–4, Theorems 7–9), plus counterexample to the printed $\{\mathcal{O}_0, \pi\mathcal{O}_n\}$ basin in Theorem 9. |
| [UnramifiedSplitLocations.lean](Papers/arxiv_2601_08365/UnramifiedSplitLocations.lean) | §5.3–5.4: high and low ideal vertices in the unramified and split Bruhat–Tits trees (Propositions 15–16, 18–19, Theorems 10–14). |
| [VertexTypes.lean](Papers/arxiv_2601_08365/VertexTypes.lean) | §5.5, §6.1: unified Theorem A / Theorem 15 (`ideals_in_the_building_trichotomy`), translation and inertia vectors, vertex type sets, source types, Lemmas 4–5, Proposition 20, Theorem 16, and injective vertex–type coordinates. |
| [DistanceFormula.lean](Papers/arxiv_2601_08365/DistanceFormula.lean) | §6.2: Lemma 6 equating the Bruhat–Tits tree distance $d(x, [\mathcal{O}_n])$ with the source-type contribution $c(\omega(x))$ in all three cases. |
| [MainTheorem.lean](Papers/arxiv_2601_08365/MainTheorem.lean) | §6.2: Theorem B / Theorem 17 (`principal_zeta_eq_vertex_zeta_trichotomy`), proving both formal and analytic ($\mathrm{Re}(s) > 0$) equality between principal/full order zeta functions of $\mathcal{O}_n$ and layer/basin generating functions of the impacted Bruhat–Tits tree, plus concrete $p$-adic non-vacuity witnesses. |

## Shared Reusable Library Module

- `PaperLib.Geometry.Building.SerreTree` (`PaperLib/Geometry/Building/SerreTree.lean`): proves Serre's tree theorem (`BruhatTits.vertexGraph_isTree`), exact distance via invariant factors (`BruhatTits.dist_vertexGraph_eq_invariantDist`), $(q + 1)$-regularity (`BruhatTits.vertexGraph_isRegularOfDegree`), isometric standard apartments (`BruhatTits.dist_stdApartment`), and $p$-adic witnesses over $(\mathbb{Z}_p, \mathbb{Q}_p)$ under standard Lean axioms.

## Formalization Notes

The following five discrepancies were identified between the compiled preprint of Malors Espinosa and Zander Karaganis, *Impacted Buildings for $\mathrm{GL}(2)$* (`arXiv:2601.08365v1`, 2026-01-13, `Impacted_Buildings_for_GL_2__arXiv.tex`), and the true mathematical statements under the paper's standing assumptions. Each discrepancy is accompanied by a compiling Lean 4 counterexample and a proved repaired statement.

---

### 1. Unramified Basin Numerator Exponent in Proposition 3 (§3.1, lines 748–757)

- **Printed statement**: Proposition 3 (and the final display of its proof at line 771) prints
  $$\zeta_{\mathcal{O}_n}^{\mathscr{P}}(X) = \frac{1 + X + m(X^2 + X^3) + \cdots + m^{n}(X^{2n-2} + X^{2n-1}) + m^n X^{2n}}{1 - X^2},$$
  with coefficient $m^n$ on the penultimate pair $X^{2n-2} + X^{2n-1}$.
- **Mathematical discrepancy**: By contrast with the remark immediately following Proposition 3 (line 778) and Theorem 2 (line 911), the penultimate pair $X^{2n-2} + X^{2n-1}$ has coefficient $m^{n-1}$, not $m^n$. At $m = 2, n = 1$ the printed numerator gives degree-$0$ coefficient $2 \ne 1$, and at $m = 2, n = 2$ it gives degree-$2$ coefficient $4 \ne 2$.
- **Counterexamples**: `Papers.arxiv_2601_08365.discrepancy1_prop3_poly_at_two_one`, `discrepancy1_prop3_poly_at_two_two`, and `discrepancy1_prop3_building` in [ExplicitGeneratingFunctions.lean](Papers/arxiv_2601_08365/ExplicitGeneratingFunctions.lean).
- **Repaired statement**: `Papers.arxiv_2601_08365.unramified_one_sub_X_sq_mul_basinGenFun` proves $(1 - X^2)\zeta_{\mathcal{O}_n}^{\mathscr{P}}(X) = U_n(X) = \sum_{k=0}^{n-1} m^k (X^{2k} + X^{2k+1}) + m^n X^{2n}$ for all $m \ge 2$ and $n \ge 0$.

---

### 2. Split Walk Counts and Numerators in Lemma 3 (§3.3, lines 833–840) and Proposition 6 (§3.3, lines 848–853)

- **Printed statements**:
  1. Lemma 3 prints $r(d, v) = m^{k-1}$ for $d = 2k < 2n$ and $r(d, v) = \ell(m - 1)m^{n-1}$ for $d = 2n + \ell$.
  2. Proposition 6 prints
     $$\zeta_{\mathcal{O}_n}(X) = \frac{1 - 2X + (m - 1)X^2 - 2X^3 + (m - 1)X^4 - \cdots + m^{n-2}(m - 1)X^{2(n-1)} - 2X^{2n-1} + m^n X^{2n}}{(1 - X)^2}$$
     and
     $$\zeta_{\mathcal{O}_n}^{\mathscr{P}}(X) = \frac{1 - X + m(X^2 - X^3) + \cdots + m^n(X^n - X^{n+1})}{(1 - X)^2}.$$
- **Mathematical discrepancy**:
  1. In Lemma 3, for a vertex $v$ of height $n \ge 1$ in $\mathscr{B}_S(m)$, the true walk counts are $r(2k, v) = m^k$ for $2k < 2n$ and $r(2n + \ell, v) = (\ell + 1)(m - 1)m^{n-1}$ for $\ell \ge 0$ (as used in the first line of the proof of Proposition 6 at line 855). For $m = 2, n = 2$, $r(2, v) = 2 \ne 1$ and $r(4, v) = 2 \ne 0$.
  2. Expanding $(1 - X)^2 \zeta_{\mathcal{O}_n}(X)$ from the true coefficients for $n \ge 1$ yields
     $$1 - 2X + \sum_{k=1}^{n-1} m^{k-1}(m + 1) X^{2k} - \sum_{k=1}^{n-1} 2 m^k X^{2k+1} + m^n X^{2n},$$
     rather than the printed signs and $m$-powers (at $m = 2, n = 2$, the $X^2$-coefficient is $3 \ne 1$).
  3. The basin numerator $\zeta_{\mathcal{O}_n}^{\mathscr{P}}(X)(1 - X)^2$ ends with $+ m^n X^{2n}$ (matching $S_n(X)$ in Theorem 2), not $+ m^n(X^n - X^{n+1})$ (at $m = 2, n = 2$, the $X^4$-coefficient is $4 \ne 0$).
- **Counterexamples**: `Papers.arxiv_2601_08365.discrepancy2_lemma3_building`, `discrepancy2_prop6_layer_building`, and `discrepancy2_prop6_basin_building` in [ExplicitGeneratingFunctions.lean](Papers/arxiv_2601_08365/ExplicitGeneratingFunctions.lean).
- **Repaired statements**: `Papers.arxiv_2601_08365.split_layerWalkCoeff` in [TreeBranchCounting.lean](Papers/arxiv_2601_08365/TreeBranchCounting.lean), and `split_one_sub_X_sq_mul_layerGenFun_of_pos` and `split_one_sub_X_sq_mul_basinGenFun` in [ExplicitGeneratingFunctions.lean](Papers/arxiv_2601_08365/ExplicitGeneratingFunctions.lean).

---

### 3. Low-Type Divisibility Criterion in Theorem 5 (§4.4, lines 1052–1068)

- **Printed statement**: In the nonsplit low-ideal clause (line 1059), Theorem 5 states that a possible low type $\omega$ is the type of some principal ideal of $\mathcal{O}_n$ if and only if $n = d e$ for some integer $d$.
- **Mathematical discrepancy**: The condition should be $\omega = d e$ (not $n = d e$). For the totally ramified quadratic extension $L = \mathbb{Q}_3(\sqrt{3})$ of $K = \mathbb{Q}_3$ ($e = 2$):
  1. At $n = 1$, the low type $\omega = 0 < 1 \cdot 2$ is realized by the principal ideal $\mathcal{O}_1$, even though $1 \ne 2 d$ for every integer $d$.
  2. At $n = 2$ ($2 = 1 \cdot 2$), the low type $\omega = 1 < 2 \cdot 2$ is not realized by any principal ideal of $\mathcal{O}_2$.
- **Counterexample**: `Papers.arxiv_2601_08365.thm_type_situation_source_discrepancy` on `(ℚ_[3], TauCeti.TriadicSqrtThree)` in [IdealTypes.lean](Papers/arxiv_2601_08365/IdealTypes.lean).
- **Repaired statements**: `Papers.arxiv_2601_08365.nonsplitTypeFiber_low_nonempty_iff` and `nonsplitTypeFiber_low_eq_empty` in [IdealTypes.lean](Papers/arxiv_2601_08365/IdealTypes.lean), characterizing realizable low types by $\omega = d e$ with $0 \le d < n$.

---

### 4. Square-Root Generator in Dyadic Unramified Extensions in Proposition 14 (§5.3, lines 1537–1540)

- **Printed statement**: Proposition 14 states without residue-characteristic hypothesis that if $L/K$ is an unramified quadratic extension, one can pick a generator $\Delta = \sqrt{\epsilon}$ of $\mathcal{O}_L$ over $\mathcal{O}_K$ with $\epsilon \in \mathcal{O}_K^*$ a nonsquare unit.
- **Mathematical discrepancy**: This requires $2 \in \mathcal{O}_K^*$ (odd residue characteristic). Over $K = \mathbb{Q}_2$, the unramified quadratic extension $L = \mathbb{Q}_2(\zeta_3)$ has $\mathcal{O}_L = \mathbb{Z}_2[\zeta_3]$, where $\mathrm{Tr}_{L/K}(\zeta_3) = -1$ is odd; any element $\Delta \in \mathcal{O}_L$ with $\Delta^2 \in \mathcal{O}_K$ has $\mathrm{Tr}_{L/K}(\Delta) = 0$, so every element of $\mathbb{Z}_2[\Delta]$ has even trace and $\mathbb{Z}_2[\Delta] \ne \mathcal{O}_L$.
- **Counterexample**: `Papers.arxiv_2601_08365.not_exists_sq_mem_integerRing_adjoin_eq_top_unramifiedQuadratic` on `(ℚ_[2], TauCeti.UnramifiedQuadratic)` in [QuadraticOrders.lean](Papers/arxiv_2601_08365/QuadraticOrders.lean).
- **Repaired statement**: `Papers.arxiv_2601_08365.unramified_nonsquare_unit_generator` proves the existence of $\Delta = \sqrt{\epsilon}$ under the hypothesis `IsUnit (2 : 𝒪[K])` in [QuadraticOrders.lean](Papers/arxiv_2601_08365/QuadraticOrders.lean). All downstream unramified theorems in [UnramifiedSplitLocations.lean](Papers/arxiv_2601_08365/UnramifiedSplitLocations.lean), [VertexTypes.lean](Papers/arxiv_2601_08365/VertexTypes.lean), [DistanceFormula.lean](Papers/arxiv_2601_08365/DistanceFormula.lean), and [MainTheorem.lean](Papers/arxiv_2601_08365/MainTheorem.lean) are proved for an arbitrary monogenic generator $\Delta$ of $\mathcal{O}_L$ over $\mathcal{O}_K$ (`exists_integralClosure_adjoin_eq_top`), so Theorems A and B hold unconditionally including in residue characteristic $2$.

---

### 5. Ramified Basin Vertex in Theorem 9 (§5.2, lines 1525–1527)

- **Printed statement**: Theorem 9 states that for $n \ge 0$, the principal rank-$2$ ideals of $\mathcal{O}_n$ are equivalent to the vertices at distance $n$ from the set $\{\mathcal{O}_0, \pi\mathcal{O}_n\}$.
- **Mathematical discrepancy**: The basin should be $\{\mathcal{O}_0, \pi\mathcal{O}_0\}$ (independent of $n$), not $\{\mathcal{O}_0, \pi\mathcal{O}_n\}$. For every ramified quadratic extension $L/K$ and $n \ge 1$:
  1. The vertex $[\pi\mathcal{O}_n] = [\mathcal{O}_{-(n+1)}]$ represents a principal rank-$2$ ideal of $\mathcal{O}_n$ (lying in layer $n$ of $\mathscr{B}_R$), yet its distance to $\{\mathcal{O}_0, \pi\mathcal{O}_n\}$ is $0 \ne n$ (and its distance to $[\mathcal{O}_0]$ is $n + 1 \ne n$).
  2. At $n = 1$, the vertex $[\pi\mathcal{O}_0] = [\mathcal{O}_{-1}]$ has distance $1$ to both $[\mathcal{O}_0]$ and $[\pi\mathcal{O}_1]$, yet lies in the basin $\mathscr{P}_R$ (height $0$) and represents no principal rank-$2$ ideal of $\mathcal{O}_1$.
- **Counterexamples**: `Papers.arxiv_2601_08365.ramified_ideals_source_discrepancy` (general ramified local field, any $n \ge 1$) and `thm_ideals_ram_source_discrepancy` (concrete witness over `(ℚ_[3], TauCeti.TriadicSqrtThree)` at $n = 1$) in [RamifiedLocations.lean](Papers/arxiv_2601_08365/RamifiedLocations.lean).
- **Repaired statement**: `Papers.arxiv_2601_08365.ramified_idealVertex_mem_layer_iff` in [RamifiedLocations.lean](Papers/arxiv_2601_08365/RamifiedLocations.lean), characterizing principal rank-$2$ ideals of $\mathcal{O}_n$ as precisely the layer-$n$ vertices of $\mathscr{B}_R$ (distance $n$ from $\{[\mathcal{O}_0], [\pi\mathcal{O}_0]\}$).
