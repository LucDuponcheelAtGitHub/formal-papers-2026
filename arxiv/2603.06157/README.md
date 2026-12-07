# Design of Hierarchical Excitable Networks

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of *Design of Hierarchical Excitable Networks* by Sören von der Gracht and
Alexander Lohse (`arXiv:2603.06157v2`).

## Source & Attribution

- **Title**: *Design of Hierarchical Excitable Networks*
- **Author(s)**: Sören von der Gracht, Alexander Lohse
- **Copyright**: Copyright © 2026 Sören von der Gracht, Alexander Lohse (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.06157 (`arXiv:2603.06157v2`, formalized from
  `arXiv:2603.06157v2`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope & Status

This formalization is verified in Lean 4 under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s, inside `namespace Papers.arxiv_2603_06157`,
on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ ι`, `Digraph`,
`TauCeti.Geometry.Manifold.IntegralCurve.Maximal` maximal curves via
`exists_maximalSolution_univ`, `existsUnique_globalForward_of_compactTrapping`, and
`expConv_of_hasFDerivAt_negDef_of_solution` paired with
`PaperLib.Analysis.ODE.LyapunovComparison`).

All well-posed definitions, structural invariants, the depth-two cycle-to-equilibrium zero-threshold
example (`hasExcitableConn_of_mem_trajAlphaLimit`, `excitableThreshold_eq_zero_of_mem_trajAlphaLimit`),
Proposition 1 of Ashwin--Postlethwaite as a global heteroclinic realization
(`IsHeteroclinicRealization`, `simplexVF_realizes_heteroclinic_of_isSimplexCoeff`) and 2D-plane
excitable realization (`simplexVF_realizes_twoDim_of_isSimplexCoeff`) under `\eqref{eq:simplex}`
and `\eqref{eq:simplex_coeff}`, the sharp two-plane hierarchical realization theorem
(`IsHierarchicalTwoPlaneRealization`) for both `simplexSimplexAdaptedVF` (`Φ, Ψ, Ω > 0`) and
`simplexSimplexVF` (`Φ = Ψ = Ω = 1`, `0 < ε < 2`, plus the `0 < ε < √2 / 2` specialization
`simplexSimplexVF_realizes_hierarchical_of_lt_sqrt2_div_2`), the zero-threshold and non-properness
properties of Section 3.4, the partial `ℤ₂` reflection-equivariance analysis of Section 3.3, the
concrete Section 4 hierarchical examples (`subsec:cyclic-super` and `subsec:ks-super`, unadapted
and adapted), and the heteroclinic-only modification of Section 5.2 (`extSubNetwork`, copy
disjointness, `[0, 1]`-confinement, invariance, two-level heteroclinic connections, and
`IsHeteroclinicHierarchicalTwoPlaneRealization` with Section 4.1/4.2 witnesses
`ex1_heteroclinicMod_realizes` and `ex2_heteroclinicMod_realizes`) are proved directly on the
paper's exact coefficient convention (`a k i`, `\alpha^j_{ki}`).

Because two literal global excitable and bump-support claims in `arXiv:2603.06157v2`
(`paper1_revision.tex:204-211, 215, 232, 243-250, 282, 302, 321, 351`) admit explicit
counterexamples, those global excitable claims and bump-support disjointness for
`1/2 < ε < √2 / 2` are formally negated under standard Lean axioms in [`Errata.lean`](Papers/arxiv_2603_06157/Errata.lean)
(see `## Formalization Notes` below) and replaced by the sharp 2-plane and `ε ≤ 1 / 2` theorems.

Numerical Python/SciPy RK45 trajectory plots (`sec:numerics`, Figures 6, 7, 9, and 10) are heuristic ODE
simulations rather than mathematical theorems; the underlying hierarchical collections, explicit
matrices, and `ε = 0.2`, `Φ = 0.1`, `Ψ = 200`, `Ω = 0.05` admissibility hypotheses are verified in
[`Examples.lean`](Papers/arxiv_2603_06157/Examples.lean) and [`HeteroclinicModRealization.lean`](Papers/arxiv_2603_06157/HeteroclinicModRealization.lean).

## Formalization Notes

1. **Support disjointness threshold for $b^j_\varepsilon(X) = b_\varepsilon(\|X - \Xi^j\|^2)$
   (`paper1_revision.tex:272-285, 302, 321`, `thm:simplex_simplex`, `arXiv:2603.06157v2`)**:
   Theorem `thm:simplex_simplex` assumes $\varepsilon < \frac{\sqrt{2}}{2}$, and its proof
   (`paper1_revision.tex:321`) states that this choice guarantees pairwise disjoint supports for
   $b^j_\varepsilon(X) = b_\varepsilon(\|X - \Xi^j\|^2)$. Because the squared Euclidean distance from
   the midpoint $X = \frac{1}{2}(e_j + e_k)$ ($j \neq k$) to both $e_j$ and $e_k$ is
   $\|X - e_j\|^2 = \|X - e_k\|^2 = \frac{1}{2} < \frac{\sqrt{2}}{2}$, both $b^j_\varepsilon(X)$
   and $b^k_\varepsilon(X)$ are strictly positive whenever $\frac{1}{2} < \varepsilon$. Disjointness
   of supports under the squared-norm definition holds if and only if $0 < \varepsilon \le \frac{1}{2}$
   (`Papers.arxiv_2603_06157.subBumpFn_disjoint_iff_le_half`), corresponding to Euclidean radius
   $\sqrt{\varepsilon} \le \frac{\sqrt{2}}{2}$ (i.e., if $b_\varepsilon$ had taken unsquared
   distance $\|X - \Xi^j\|$ instead of $\|X - \Xi^j\|^2$, as labeled in the horizontal axis of
   Figure `fig:bump`); `Papers.arxiv_2603_06157.erratum2_bump_supports_overlap` verifies this overlap at $\varepsilon = 0.6$
   (`0 < ε < √2 / 2`) on `EuclideanSpace ℝ (Fin 2)`. Meanwhile, the hierarchical realization theorem
   itself does not need disjoint supports on all of $\mathbb{R}^N$: $b^j_\varepsilon(e_k) = 0$
   ($j \neq k$) holds for $0 < \varepsilon \le 2$, and vanishing on a neighborhood of $e_k$
   suffices and holds for all $0 < \varepsilon < 2$, covering
   $0 < \varepsilon < \frac{\sqrt{2}}{2}$ (`simplexSimplexVF_realizes_hierarchical_of_lt_sqrt2_div_2`).
   In `\eqref{eq:simplex}` (`paper1_revision.tex:223`), the interaction sum uses $a_{ki} x_k^2$,
   matching `\eqref{eq:simplex_coeff}` and Section 4 directly under `IsSimplexCoeff`.
2. **Global phase-space excitable connections vs. coordinate 2-plane obstructions
   (`paper1_revision.tex:204-211, 215, 232, 243-250, 302, 351, 353-358`, `def:realization_standard`,
   `def:realization`, `thm:simplex_simplex`, `arXiv:2603.06157v2`)**:
   In `paper1_revision.tex:215, 232` and `paper1_revision.tex:302`, `thm:simplex_simplex` cites
   Ashwin--Postlethwaite Proposition 1 to conclude global `IsExcitableRealization`
   (`[S_k → S_i]_δ` iff `(v_k, v_i)` is an edge) and `[N_k → N_j]_δ` iff `(V_k, V_j)` is an edge
   in $\mathbf{\Gamma}$. In the proof (`paper1_revision.tex:351`), non-connection for a non-edge
   $\neg \Gamma.\mathrm{Adj}\,k\,j$ is deduced from stability of $\Xi^k$ within the invariant
   coordinate 2-plane $\{X_l = 0 \mid l \neq k, j\}$. Globally in $(0, \infty)^N$ ($N \ge 3$),
   however, perturbations near a directed path $0 \to 1 \to 2$ follow the heteroclinic chain
   $e_0 \to e_1 \to e_2$ in forward time, yielding $[e_0 \to e_2]_\delta$ (and
   $[N_0 \to N_2]_\delta$) for every $\delta > 0$ even though $(0, 2)$ is not an edge. In
   [`Errata.lean`](Papers/arxiv_2603_06157/Errata.lean), `Papers.arxiv_2603_06157.erratum3_simplexVF_global_transitivity`,
   `Papers.arxiv_2603_06157.erratum3_heteroclinic_not_implies_excitable`, `Papers.arxiv_2603_06157.erratum3_hierarchical_global_transitivity`, and
   `Papers.arxiv_2603_06157.erratum3_hierarchical_nonvacuous_witness` verify this on the `Fin 3` path digraph
   `errataPath3Digraph` (`0 → 1 → 2`, `¬ Adj 0 2`) and matrix `errataPath3Mat`
   (`a 0 1 = a 1 2 = 0.5`, `-0.5` on all other off-diagonal pairs) via trajectories initialized at
   `x₀ = (1, η, η)` with `0 < η ≤ 1 / 4`. By contrast, for heteroclinic connections
   (`IsHeteroclinicRealization`), Proposition 1 of Ashwin--Postlethwaite holds globally on
   $\mathbb{R}^n$ ([`SimplexMethodGlobal.lean`](Papers/arxiv_2603_06157/SimplexMethodGlobal.lean)), demonstrating that
   `IsHeteroclinicRealization` does not imply global `IsExcitableRealization` (contrary to the
   literal statement at `paper1_revision.tex:215`). The repaired theorems
   (`IsHierarchicalTwoPlaneRealization`) formalize the exact non-connection obstruction proved in
   `paper1_revision.tex:351`, namely non-connection inside the invariant coordinate 2-planes
   $\{x_l = 0 \mid l \neq i, k\}$ and $\{X_l = 0 \mid l \neq j, k\}$ (matching the 2-plane
   heteroclinic non-connection property `α(γ) = ∅` of `paper1_revision.tex:353-358`).
   Accordingly, the unrestricted global `IsExcitableRealization` (without 2-plane restriction) and
   global `IsExcitableHierarchicalRealization` (without 2-plane restriction) conclusions of
   `paper1_revision.tex:215, 232` and `thm:simplex_simplex` (`paper1_revision.tex:302`) are not
   asserted in those forms; all Section 3.4–3.5, Section 4, and Section 5.2 applications are proved
   cleanly for `IsHierarchicalTwoPlaneRealization` and `IsHeteroclinicHierarchicalTwoPlaneRealization`.
3. **Minor typographical convention (`paper1_revision.tex:870, 874`, `arXiv:2603.06157v2`)**:
   In `paper1_revision.tex:870`, $-x^j_j$ in the prose text stands for the substructure decay term
   $-x^j_i$ shown in the displayed equation (`paper1_revision.tex:874`).

## Module Overview

| Module | Paper Sections | Key Contents |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2603_06157/Defs.lean) | §2.1–2.2, §3.1, §3.4–3.5, §5.2 | Integral curves, `α`/`ω`-limits, `[S₁ → S₂]`, `[S₁ → S₂]_δ`, `excitableThreshold`, realizations, `simplexVF`, `bumpFn`, `subBumpFn`, `HierSpace`, `simplexSimplexAdaptedVF`, `simplexSimplexVF`, `simplexSimplexHeteroclinicVF` |
| [`BumpAndInvariant.lean`](Papers/arxiv_2603_06157/BumpAndInvariant.lean) | §3.1, §3.3 | `bumpFn` smoothness (`1 - smoothTransition`), range/support bounds, `ε ≤ 1/2` disjointness, equilibria, invariant subspaces, $\mathbb{Z}_2$ reflection equivariance |
| [`SimplexMethod.lean`](Papers/arxiv_2603_06157/SimplexMethod.lean) | §2, §2.2, §3.1, §3.5 | `C^∞` smoothness, maximal integral curve uniqueness/time-shift (`TauCeti.Geometry.Manifold.IntegralCurve.Maximal`), compact trapping, scalar barrier comparison, coordinate hyperplane/positivity invariance |
| [`SimplexMethodProp1.lean`](Papers/arxiv_2603_06157/SimplexMethodProp1.lean) | §2.2 | Ashwin--Postlethwaite Proposition 1: explicit 2D heteroclinic & arbitrary-`δ` excitable connections, 2D non-connection obstruction under `IsSimplexCoeff` |
| [`SimplexSimplexBase.lean`](Papers/arxiv_2603_06157/SimplexSimplexBase.lean) | §3.1–3.2, §3.5 | Time-rescaling transfer, affine slices `\mathbb{A}^j`, `subEqSet`, `subNetwork` invariance & disjointness, lower-level realization of `G_j` |
| [`SimplexSimplex.lean`](Papers/arxiv_2603_06157/SimplexSimplex.lean) | §3.1–3.2, §3.5 | Lifting superstructure forward connections `[N_j → N_k]_δ` for arbitrary `δ > 0` (`simplexSimplexAdaptedVF_excitableConn`) |
| [`SimplexSimplexNonConn.lean`](Papers/arxiv_2603_06157/SimplexSimplexNonConn.lean) | §3.1–3.2, §3.5 | 2-plane superstructure non-connection (`simplexSimplexAdaptedVF_no_super_slice_conn`), backward coordinate blowup `α(γ) = ∅`, and 2-plane heteroclinic obstruction |
| [`SimplexSimplexTail.lean`](Papers/arxiv_2603_06157/SimplexSimplexTail.lean) | §2.1, §3.2, §3.4–3.5 | Section 2.1 cycle-to-equilibrium zero-threshold example (`hasExcitableConn_of_mem_trajAlphaLimit`, `excitableThreshold_eq_zero_of_mem_trajAlphaLimit`), lower-level slice heteroclinic non-connection, `excitableThreshold = 0`, non-heteroclinic `α(γ) = ∅` excitable witness (`simplexSimplexAdaptedVF_excitableConn_not_heteroclinic`), full `IsHierarchicalTwoPlaneRealization` theorems |
| [`SimplexMethodGlobal.lean`](Papers/arxiv_2603_06157/SimplexMethodGlobal.lean) | §2.1–2.2, §3.1, §3.3, §3.5, §5.2 | Global `IsHeteroclinicRealization` for `simplexVF`, coordinate-subspace invariance, singleton limit-set characterizations, and adapted `ℤ₂^N` non-equivariance |
| [`Examples.lean`](Papers/arxiv_2603_06157/Examples.lean) | §4.1–4.2, §5.2 | `cycleDigraph`, `kirkSilberDigraph`, Section 4 matrices, unadapted and adapted realization checks (`ex1_realizes_hierarchical`, `ex1_adapted_realizes_hierarchical`, `ex2_realizes_hierarchical`, `ex2_adapted_realizes_hierarchical`), `simplexSimplexHeteroclinicVF` `[0, 1]`-confinement and extended slices |
| [`HeteroclinicMod.lean`](Papers/arxiv_2603_06157/HeteroclinicMod.lean) | §5.2 | Extended subnetworks `extSubNetwork`, `[0, 1]`-confinement, flow invariance, and global heteroclinic connections `[extSubNetwork j → extSubNetwork k]` |
| [`HeteroclinicModCopies.lean`](Papers/arxiv_2603_06157/HeteroclinicModCopies.lean) | §5.2 | Inactive coordinate decay to `0`, `{0, 1}`-copy equilibrium singletons (`extSubEqSet`), copy disjointness (`extSubNetwork_copy_disjoint`), and lower-level copy realizations & obstructions |
| [`HeteroclinicModRealization.lean`](Papers/arxiv_2603_06157/HeteroclinicModRealization.lean) | §5.2, §4.1–4.2 | Superstructure 2-plane non-connection, `IsHeteroclinicHierarchicalTwoPlaneRealization` theorems, and concrete Section 4.1/4.2 witnesses (`ex1_heteroclinicMod_realizes`, `ex2_heteroclinicMod_realizes`) |
| [`Errata.lean`](Papers/arxiv_2603_06157/Errata.lean) | §2.2, §3.1–3.2 | Compiling counterexamples, sharpness proofs, and non-vacuity/transitivity witnesses for `ε ≤ 1/2` bump support overlap and global `0 → 1 → 2` transitivity |
