# Strong Marker Sets for Arbitrary Generating Sets (`arXiv:2606.15627`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Su Gao and Tianhao Wang, *Strong Marker Sets for Arbitrary Generating Sets* (`arXiv:2606.15627v1`), establishing the existence of clopen strong marker sets in $F(2^{\mathbb{Z}^n})$ for arbitrary finite generating sets $S \subseteq \mathbb{Z}^n$ (both in the Euclidean metric $\rho$ and in the supremum-norm metric $\rho_\infty$) and deducing continuous proper edge $(2|S| + 1)$-colorings of the corresponding Schreier graphs.

## Source & Attribution

- **Title:** Strong Marker Sets for Arbitrary Generating Sets
- **Authors:** Su Gao, Tianhao Wang
- **Source:** `arXiv:2606.15627` (<https://arxiv.org/abs/2606.15627>)
- **Copyright:** Original paper copyright (c) 2026 Su Gao and Tianhao Wang.
- **License:** Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>; legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Warranty disclaimer (§5 CC BY 4.0):** The original work and this adaptation are provided on an "as-is" basis, without warranties or conditions of any kind, either express or implied.
- **Adaptation notice:** This directory contains an AI-generated Lean 4 formalization adapting the mathematical definitions, lemmas, theorems, and proofs from `arXiv:2606.15627` into Lean 4. No endorsement by the original authors is implied.

## Module Structure

All declarations live strictly inside `namespace Papers.arxiv_2606_15627` across the following modules under `Papers/arxiv_2606_15627/`:

| Module | Contents |
| :--- | :--- |
| `Prelims.lean` | Orbit Euclidean and $\ell^\infty$ metrics, generalized integer rectangles, convex hulls, and Gao–Jackson basic marker / marker region lemmas (Lemma 1.1, Lemma 2.1, Lemma 2.2). |
| `PolyhedraDefs.lean` | Primitive integer vectors, closed half-spaces, $n$-dimensional $\le m$-hedra, $\delta$-extensions, polyhedral packages $P(B, v, i, h)$, and line-crossing predicates. |
| `PolyhedraLayers.lean` | Face-crossing equivalence, polyhedral slicing (Lemma 3.1), literal set-difference counterexample, and closure-repaired polyhedron division (Lemma 3.6). |
| `Polyhedra.lean` | Finite primitive normal closure (Lemma 3.7) and uniform $\delta$-extension neighborhood factor (Lemma 3.9). |
| `StripMarkers.lean` | Strip markers (Lemma 3.2), polyhedral-base markers (Lemma 3.3), 1D interval packaging (Lemma 3.4), and one-direction multi-package placement (Lemma 3.5). |
| `MainPolyLemma.lean` | Irredundant facet reduction, explicit $\ell^\infty$-scaling counterexamples, and repaired $\ell^2$-scaled main polyhedral package lemma (Lemma 3.8). |
| `ConstructionParams.lean` | Section 4.1 parameter hierarchy (`W_k`, `A`, `λ`, `H`, `t₀`, `l_k`, `b_k`, `c'_k`, `c_k`, `D`, `Δ`) and quantitative separation/drift bounds. |
| `ClopenFramework.lean` | Section 4.2 clopen marker regions, canonical corners, clopen partition `X_1, ..., X_K`, and nearby-corner volume bound $N_0 = (4t + 5)^n$. |
| `PackageGeometry.lean` | Normal-preserving division, oblique face shadows, package normal tracking, and proximity/diameter bounds. |
| `InductionSteps.lean` | Inductive package state `RoundState`, local snapshots, and level-0 round transitions (`initRoundZero`, `advanceLevelZeroSubstep`, `advanceRoundLevelZero`). |
| `InductionPartA.lean` | Higher-level Part-A polyhedral expansion (`PartAState`, `applyPartA`). |
| `InductionPartB.lean` | Higher-level Part-B shadow removal and placement (`PartBState`, `advancePartBSubstep`, `advanceRoundHigherLevel`) and full round induction (`exists_final_roundState`). |
| `MarkerConstruction.lean` | Section 4.4 clopen strong marker construction from a completed `RoundState`, zero-generator counterexample (`not_thm_main_of_zero_mem`), and $\rho_\infty$ reduction (Remark after Theorem 1.2). |
| `EdgeColoringCore.lean` | Section 5 continuous proper edge $(2|S| + 1)$-coloring construction from strong marker sets (`exists_continuous_proper_edgeColoring_of_strongMarker`). |
| `MainTheorem.lean` | Headline theorems `exists_strong_marker_set` (Theorem 1.2), `exists_strong_marker_set_supNorm` (Remark after Theorem 1.2), `exists_continuous_proper_edgeColoring_schreierGraph` (Corollary 1.3), and 2D non-axis witnesses. |

## Paper-to-Lean Correspondence

| Paper statement (`SMLAG.tex`) | Lean declaration (`Papers.arxiv_2606_15627.*`, unless qualified) |
| :--- | :--- |
| Lemma 1.1 (`lem:basicmarker-intro`, `SMLAG.tex:111-121`) | `Descriptive.exists_clopen_marker_bool_intVec` (re-exported via `Prelims.lean`) |
| Theorem 1.2 (`thm:main`, `SMLAG.tex:154-161`) | `exists_strong_marker_set` (counterexample for $0 \in S$: `not_thm_main_of_zero_mem`) |
| Remark after Theorem 1.2 (`rem:infinity`, `SMLAG.tex:163-174`) | `exists_strong_marker_set_supNorm` (counterexample for $0 \in S$: `not_rem_infinity_of_zero_mem`) |
| Corollary 1.3 (`cor:coloring`, `SMLAG.tex:188-192`) | `exists_continuous_proper_edgeColoring_schreierGraph` |
| Lemma 2.1 (`lem:markerregions`, `SMLAG.tex:363-367`) | `exists_clopen_markerRegions_bool_intVec` |
| Lemma 2.2 (`lem:basicmarker`, `SMLAG.tex:369-378`) | `exists_clopen_marker_euclid_bool_intVec` |
| Lemma 3.1 (`lem:layer`, `SMLAG.tex:392-408`) | `exists_polyhedron_layers`, `exists_polyhedron_layers_subset` |
| Lemma 3.2 (`lem:generalH`, `SMLAG.tex:441-456`) | `exists_strip_marker_set` |
| Lemma 3.3 (`lem:H`, `SMLAG.tex:540-546`) | `exists_polyPackage_marker_set_of_const_coord`, `exists_polyhedron_package_marker_set` |
| Lemma 3.4 (`lem:dim1packaging`, `SMLAG.tex:554-567`) | `exists_disjoint_real_subintervals`, `exists_disjoint_int_subintervals` |
| Lemma 3.5 (`lem:1directionmultiple`, `SMLAG.tex:574-596`) | `exists_disjoint_shifted_packages_one_dir_real`, `exists_disjoint_shifted_packages_one_dir` |
| Lemma 3.6 (`lem:division`, `SMLAG.tex:611-617`) | `exists_polyhedron_division`, `exists_polyhedron_division_with_normals` (counterexample: `not_exists_polyhedron_division_sdiff_eq`) |
| Lemma 3.7 (`lem:finite_normals`, `SMLAG.tex:644-653`) | `finite_primitive_normals` |
| Lemma 3.8 (`lem:mainpoly`, `SMLAG.tex:691-720`) | `exists_mainpoly_packages` (Step-1 `‖v‖_∞` displacement counterexamples: `not_mainpoly_supNorm_explicit_displacement`, `not_mainpoly_supNorm_box_hausdorff`) |
| Lemma 3.9 (`lem:extension`, `SMLAG.tex:840-847`) | `exists_extension_radius_factor` |

## Formalization Notes

Three minor adjustments to `SMLAG.tex` (`arXiv:2606.15627`) are made in the formalization so that every statement and intermediate construction holds literally; in each case, we formalize both a sharp obstruction (a counterexample to the literal statement in items 1 and 3, and counterexamples to the proof's Step-1 explicit $\|v\|_\infty$ displacement construction in item 2) and the repaired version, and prove all downstream results on the repaired statements:

1. **Closure in the polyhedron division lemma (Lemma 3.6, `lem:division`, `SMLAG.tex:611-636`, `arXiv:2606.15627`):**
   The literal set difference $R \setminus \bigcup_{\ell=1}^L S_\ell$ need not be closed in $\mathbb{R}^n$, whereas a finite union of closed polyhedra is closed (`Papers.arxiv_2606_15627.not_exists_polyhedron_division_sdiff_eq` exhibits $n = 1$, $L = 1$, $R = [0, 2]$, $S = [0, 1]$). Replacing $R \setminus \bigcup_\ell S_\ell$ by its closure $\overline{R \setminus \bigcup_\ell S_\ell}$ gives the sharp decomposition (`Papers.arxiv_2606_15627.exists_polyhedron_division` and `Papers.arxiv_2606_15627.exists_polyhedron_division_with_normals`), and the resulting dense-complement property in `exists_face_shadow_division` suffices for the Part-B separation argument in Section 4.3.
2. **Euclidean norm $\|v\|_2$ instead of $\|v\|_\infty$ in the main polyhedral package lemma (Lemma 3.8, `lem:mainpoly`, `SMLAG.tex:691-720, 740-753, 813-827`, `arXiv:2606.15627`):**
   In Steps 1–3 of the paper's proof, scaling the facet displacement $s = \frac{(2j-1)d}{8m\|v\|_\infty}$ and the height/spacing bounds by $\|v\|_\infty$ rather than $\|v\|_2$ omits up to a $\sqrt{n}$ factor: specifically, for the proof's Step-1 explicit $\|v\|_\infty$ displacement construction (rather than the existential statement of Lemma 3.8 itself), both the infimum proximity bound (3) (`Papers.arxiv_2606_15627.not_mainpoly_supNorm_explicit_displacement` in dimension $6$) and the Hausdorff proximity bound used in Section 4 (`Papers.arxiv_2606_15627.not_mainpoly_supNorm_box_hausdorff` on $[0, 100]^{50}$) fail under the literal hypotheses. Replacing $\|v\|_\infty$ with the Euclidean norm $\|v\|_2$ (`euclidNorm v`) repairs Steps 1–3 and yields the full Hausdorff bound (`Papers.arxiv_2606_15627.exists_mainpoly_packages`), with matching $\sqrt{n}$ factors incorporated into `bPrimeSeq` and `cSeq` in `ConstructionParams`.
3. **Exclusion of $0 \in S$ in Theorem 1.2 and the Remark after Theorem 1.2 (`thm:main`, `rem:infinity`, `SMLAG.tex:154-174, 921`, `arXiv:2606.15627`):**
   When $0 \in S$ and $d_0 \ge 2$, condition (2) applied to $v = 0$ forces every point of $F(2^{\mathbb{Z}^n})$ to lie in $M$, contradicting the orbit separation condition (1) in both the Euclidean metric (`Papers.arxiv_2606_15627.not_thm_main_of_zero_mem`) and the supremum-norm metric (`Papers.arxiv_2606_15627.not_rem_infinity_of_zero_mem`). (In the degenerate case $d_0 = 1$, $M = F(2^{\mathbb{Z}^n})$ and $\Delta = 1$ trivially satisfy both conditions even when $0 \in S$.) Consequently, the condition $0 \notin S$ assumed in Section 4.1 (`SMLAG.tex:921`) is stated explicitly in `Papers.arxiv_2606_15627.exists_strong_marker_set` and `Papers.arxiv_2606_15627.exists_strong_marker_set_supNorm`. For Corollary 1.3 (`cor:coloring`), the Schreier graph ignores the identity generator $0$, so `Papers.arxiv_2606_15627.exists_continuous_proper_edgeColoring_schreierGraph` holds for every finite generating set $S \subseteq \mathbb{Z}^n$ without excluding $0$.
