# Lean 4 Formalization of `arXiv:2601.19877v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical theory, constructions, and analytical benchmark
solutions of **An Energy-Preserving Domain of Dependence Stabilization for the Linear Wave Equation
on Cut-Cell Meshes** by Gunnar Birke, Christian Engwer, Sandra May, Louis Petri, and Hendrik
Ranocha (`arXiv:2601.19877v1`).

## Formalization Notes

**Paper**: Gunnar Birke, Christian Engwer, Sandra May, Louis Petri, and Hendrik Ranocha,
*"An Energy-Preserving Domain of Dependence Stabilization for the Linear Wave Equation on Cut-Cell Meshes"*,
`arXiv:2601.19877v1` (2026), https://arxiv.org/abs/2601.19877.

The notes below record four mathematical statement discrepancies encountered while formalizing the
compiled source `main.tex` (`arXiv:2601.19877v1`) in Lean 4 under
standard Lean axioms. Each item is accompanied by a compiling counterexample on the concrete
four-cell cut-cell mesh `cutSquare4Mesh` in `Papers/arxiv_2601_19877/DissipationAndErrata.lean`
satisfying the standing mesh and parameter assumptions ($c = 1 > 0$, $\alpha = 1/10 \in (0, 1)$,
and `DoDMeshHypotheses cutSquare4Mesh (1 / 10)`), together with the corresponding amended theorem.

---

### 1. Cellwise Surface-Form Sign and Normal Orientation (Sections 2.2 and 3)

#### 1(a). Leading Minus Sign in the Unnumbered Cellwise Decomposition of $a_h$

- **Source location**: Section 2.2, unnumbered display immediately preceding Lemma 1
  (`main.tex`, lines 324–325).
- **Observation**: The display writes
  $$a_h(u_h, w_h) = - \sum_{E \in \mathcal{M}_h} \left( \int_E f(u_h) \cdot \nabla w_h
    + \sum_{\gamma \in \Gamma_h^{\mathrm{i}}(E)} b_\gamma(u_\gamma^L, u_\gamma^R, w_h|_E)
    + \sum_{\gamma \in \Gamma_h^{\mathrm{b}}(E)} b_\gamma(u_h, \mathfrak{M}_n(u_h), w_h) \right),$$
  distributing the leading minus sign over both surface sums, whereas the defining Eq. (8)
  (`main.tex`, lines 267–269) adds the internal and boundary
  surface integrals with a plus sign and negates only the volume integral.
- **Counterexample and formalization**: `negatedFaceSurfaceDecomp` and
  `exists_counterexample_negatedFaceSurfaceDecomp` (`DissipationAndErrata.lean`) exhibit piecewise
  constant fields $u_h, w_h \in \mathcal{V}_h^0$ on `cutSquare4Mesh` ($c = 1$) for which the
  literal display evaluates to $-1/2$ while `baseBilinearForm` evaluates to $+1/2$. The repaired
  cellwise identity is proved in `baseBilinearForm_eq_sum_cells` (`BaseDiscretization.lean`).

#### 1(b). Face-Oriented $b_\gamma$ vs. Cell-Outward $b_\gamma^E$ on Internal Faces

- **Source location**: Section 2.2 (`main.tex`, lines 324–325) and Section 3, Definition 5
  (Eq. (19b), `main.tex`, line 592) and Example 1
  (Eq. (20), `main.tex`, line 607, and lines 619–622).
- **Observation**: Eq. (12) (`main.tex`, line 319) defines $b_\gamma$
  using the fixed face normal $n_\gamma = n_{E_\gamma^L}|_\gamma$ pointing from $E_\gamma^L$ to
  $E_\gamma^R$, whereas Lemma 1 (Eq. (13), `main.tex`, line 331)
  uses the cell-outward surface form $b_\gamma^E$ with outward normal $n_E|_\gamma$. On any
  internal face $\gamma \in \Gamma_h^{\mathrm{i}}(E)$ for which $E = E_\gamma^R$, one has
  $n_E|_\gamma = -n_\gamma$ and hence $b_\gamma^E = -b_\gamma$. Dropping the superscript $E$ in
  the cellwise decomposition of $a_h$ sums $w_\gamma^L + w_\gamma^R$ instead of the jump
  $\llbracket w_h \rrbracket_\gamma = w_\gamma^L - w_\gamma^R$, and dropping the superscript $E$
  in Definition 5 and Example 1 prevents Eq. (20) from
  satisfying the pairwise surface-volume balance Eq. (19a) (`main.tex`,
  lines 588 and 619–620) when Lemma 1 is invoked.
- **Counterexample and formalization**: `exists_counterexample_faceOriented_surfaceDecomp` and
  `exists_counterexample_faceOriented_centralPropBalance` (`DissipationAndErrata.lean`) show on
  `cutSquare4Mesh` ($c = 1$, small cell $E_3 \in \mathcal{I}_{1/10}$) that both identities fail
  when evaluated with fixed face-oriented `surfaceForm` ($b_\gamma$). Using cell-outward
  `cellSurfaceForm` ($b_\gamma^E$) restores `baseBilinearForm_eq_sum_cells`, `PropagationForms`,
  `centralPropForms` (Example 1), `reflectingCentralPropForms` (Example 2), and
  `dodCellCentralStab_self_eq_zero` (Proposition 2). Note that on boundary faces
  $\gamma \in \Gamma_h^{\mathrm{b}}(E)$, $n_E|_\gamma = n_\gamma$, so $b_\gamma^E$ and $b_\gamma$
  coincide (`cellSurfaceForm_eq_surfaceForm_of_mem_extFaces`).

---

### 2. Hypotheses of Global Dissipation in Lemma 2 and Theorem 1 (Section 4)

#### 2(a). Reflecting-Wall Boundary Dissipativity of $S_n$

- **Source location**: Section 2.1 (`main.tex`, line 287), Section 4, Lemma 2
  (`main.tex`, lines 1073–1095, specifically line 1080), and
  Theorem 1 (`main.tex`, lines 1097–1103).
- **Observation**: Section 2.1 assumes that the linear diffusive operator has the form
  $S_n(u^\mu, u^\nu) = S_n^M (u^\mu - u^\nu)$ with positive semidefinite matrix $S_n^M$, and the
  proof of Lemma 2 at line 1080 states that $s_h(w_h, w_h) \ge 0$ follows from positive
  semidefiniteness of $S_n^M$. On reflecting wall boundary faces $\gamma \in \Gamma_h^{\mathrm{b}}$,
  however, Eq. (9) (`main.tex`, line 277) integrates
  $\langle S_n^M(w_h - \mathfrak{M}_n(w_h)), w_h \rangle$ rather than
  $\langle S_n^M(w_h - \mathfrak{M}_n(w_h)), w_h - \mathfrak{M}_n(w_h) \rangle$. When $S_n^M$
  couples pressure and normal velocity, $\langle S_n^M(u - \mathfrak{M}_n(u)), u \rangle$ can be
  strictly negative even though $S_n^M$ is symmetric positive semidefinite.
- **Counterexample and formalization**: `exists_counterexample_lemma2_nonBoundaryDissipative`
  (`DissipationAndErrata.lean`) constructs a constant symmetric positive semidefinite diffusive
  operator `coupledDiffusiveOp` on `cutSquare4Mesh` ($c = 1$, $\alpha = 1/10$,
  $\Delta t = \text{cutCellCFLBound } 0\ 1\ 1$ with $\eta_{E_3} \in [0, 1]$) and a discrete field
  $w_h \in \mathcal{V}_h^0$ such that $s_h(w_h, w_h) + J_h^s(w_h, w_h) < 0$. Adding the
  reflecting-wall compatibility condition `IsBoundaryDissipative S`
  ($\langle S_n(u, \mathfrak{M}_n(u)), u \rangle \ge 0$ for unit normals $n$) repairs Lemma 2
  (`dodTotalDissipation_self_nonneg`) and Theorem 1 (`stabilizedEnergy_le_initial`), and holds
  automatically for both $S_n = 0$ (`isBoundaryDissipative_zeroDiffusiveOp`) and Lax–Friedrichs
  dissipation (`isBoundaryDissipative_laxFriedrichsOp`).

#### 2(b). Nonnegativity of the Stabilization Parameter $\eta_E(\Delta t) \in [0, 1]$

- **Source location**: Section 3, Definition 6 (`main.tex`, lines 645–651), Section 4, Lemma 2
  (`main.tex`, lines 1073–1095, specifically line 1090), and
  Theorem 1 (`main.tex`, lines 1097–1103).
- **Observation**: In Definition 6, $\eta_E(\Delta t) = 1 - \mathfrak{c}_E(\Delta t)$ with
  $\mathfrak{c}_E(\Delta t) = \frac{1}{2r+1}\frac{|E|}{\Delta t \, c \max_{i \in \mathbb{I}(E)} |\gamma_i|}$.
  The proof of Lemma 2 at line 1090 explicitly uses $\eta_E \in [0, 1]$, without stating this
  condition in Lemma 2 or Theorem 1. For $c > 0$ and $\Delta t > 0$, $\eta_E(\Delta t) < 1$ holds
  automatically, whereas $\eta_E(\Delta t) \ge 0$ requires $\mathfrak{c}_E(\Delta t) \le 1$. On a
  fixed small-cell set $\mathcal{I}_\alpha$, choosing a sufficiently small time step
  $0 < \Delta t \le \frac{1}{4}\frac{1}{2r+1}\frac{h}{c}$ satisfying the cut-cell CFL upper bound
  (Section 5, `main.tex`, line 1138) yields $\mathfrak{c}_E(\Delta t) > 1$
  and $\eta_E(\Delta t) < 0$, which reverses the sign of the nonnegative neighbor-dissipation sum
  $\eta_E \sum_{i < j} J_{ij}^{s,E}(w_h, w_h)$.
- **Counterexample and formalization**: `exists_counterexample_lemma2_negativeStabParam`
  (`DissipationAndErrata.lean`) exhibits $0 < \Delta t \le \text{cutCellCFLBound } 0\ 1\ 1$ and
  $w_h \in \mathcal{V}_h^0$ on `cutSquare4Mesh` ($c = 1$, $\alpha = 1/10$) with Lax–Friedrichs
  dissipation for which $\eta_{E_3}(\Delta t) < 0$ and $s_h(w_h, w_h) + J_h^s(w_h, w_h) < 0$.
  Including the proof's condition $\eta_E(\Delta t) \in [0, 1]$ for $E \in \mathcal{I}_\alpha$ in
  `dodTotalDissipation_self_nonneg` and `stabilizedEnergy_le_initial` repairs the dissipative bound
  (and is verified at $\Delta t = \text{cutCellCFLBound } r\ c\ 1$ on `cutSquare4Mesh` in
  `stabParam_cutSquare4Mesh_at_cutCellCFL`). Exact energy conservation for $S_n = 0$
  (`stabilizedEnergy_eq_initial_of_zeroDiffusiveOp`) holds for all $\Delta t \in \mathbb{R}$
  without any bound on $\eta_E(\Delta t)$.

## Source & Attribution

- **Title**: *An Energy-Preserving Domain of Dependence Stabilization for the Linear Wave Equation on Cut-Cell Meshes*
- **Author(s)**: Gunnar Birke, Christian Engwer, Sandra May, Louis Petri, Hendrik Ranocha
- **Copyright**: Copyright © 2026 Gunnar Birke, Christian Engwer, Sandra May, Louis Petri, Hendrik Ranocha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.19877 (`arXiv:2601.19877v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All formalized definitions, lemmas, propositions, examples, and theorems are proved **under standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external
megatheorems, and zero unproved conjecture hypotheses:

- **Sections 2–4 (Semi-discrete DG and DoD stabilization theory)**: Formalizes the 2D first-order
  acoustic wave flux operators and spectrum $\{0, c, -c\}$, pointwise and polynomial reflecting-wall
  mirroring operators $\mathfrak{M}_n$ and skew-symmetry, polygonal cut-cell meshes (`CutCellMesh`)
  built over `TauCeti.openPolyhedron` with cellwise Gauss–Green integration by parts, the piecewise
  polynomial space $\mathcal{V}_h^r$ (`DGFunction`) and its $L^2(\Omega)$ inner product, the base
  central and diffusive forms $a_h$ and $s_h$ (including Lax–Friedrichs dissipation), Lemma 1
  (cellwise integration by parts for central surface forms $b_\gamma^E$), skew-symmetry
  $a_h(w_h, w_h) = 0$, the DoD extension operators $\mathcal{L}_E$, $\mathcal{L}_E^\gamma$, and
  $\mathcal{L}_{\mathcal{E}}^{ij}$, abstract propagation forms $(p_{ij}^E, p_V^E, p_V^{E,*})$,
  Example 1 (central propagation forms), cell capacity $\mathfrak{c}_E(\Delta t)$ and stabilization
  parameter $\eta_E(\Delta t)$, the DoD stabilization forms $J_h^{0,E}$, $J_h^{1,E}$, $J_h^{s,E}$,
  $J_h^a$, and $J_h^s$, energy-preserving and reflecting propagation forms, Proposition 1,
  Example 2 (reflecting central propagation forms and canonical cellwise choice), Proposition 2
  (cellwise and global central energy conservation $J_h^a(u_h, u_h) = 0$), Lemma 2 (global
  dissipativity $s_h(w_h, w_h) + J_h^s(w_h, w_h) \ge 0$), Theorem 1 (semi-discrete energy stability
  and exact energy conservation when $S_n = 0$), and global ODE existence of semi-discrete
  solutions for arbitrary initial data $u_0 \in \mathcal{V}_h^r$.
- **Section 5 (CFL bounds, error measures, analytical benchmarks, and concrete cut-cell mesh)**:
  Formalizes the standard and cut-cell CFL time-step bounds, the discrete total energy $E_h(t)$,
  the $L^2$, unfiltered $L^\infty$, and volume-fraction-filtered $L^\infty_\rho$ error norms, the
  continuous 2D acoustic wave PDE with reflecting wall boundary conditions and rotational/scaling
  covariance, the exact standing-wave and traveling plane-wave solutions of Test 1 (rotated square)
  and Test 2 (rotated periodic channel), and a concrete four-cell polygonal cut-cell mesh
  `cutSquare4Mesh` on $(0, 2)^2 \cap \{x_0 + x_1 < 9/4\}$ witnessing all mesh, CFL, and
  energy-preservation hypotheses simultaneously. The floating-point SSPRK numerical convergence
  plots and time-series tables reported in Figures 4 and 6 and Tables 1 and 2 of Section 5 are
  empirical computational benchmarks rather than mathematical theorems and are outside formal proof
  scope.
- **Statement repairs**: Four statement discrepancies in the compiled preprint (concerning the sign
  and cell-outward normal orientation of $b_\gamma^E$ in Sections 2.2 and 3, and the boundary
  dissipativity and $\eta_E(\Delta t) \in [0, 1]$ hypotheses used in the proof of Lemma 2) are
  documented with compiling counterexamples on `cutSquare4Mesh` in
  `## Formalization Notes` and `Papers/arxiv_2601_19877/DissipationAndErrata.lean`.

## Module Map

All declarations reside in `namespace Papers.arxiv_2601_19877` and are re-exported by the root
umbrella `Papers/arxiv_2601_19877.lean`:

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2601_19877/Operators.lean` | Polynomial state vectors `PolyVec r`, physical/directional wave flux matrices $A_1, A_2, A_n$ and spectrum $\{0, \pm c\}$, pointwise and polynomial wall mirroring $\mathfrak{M}_n$, and skew-symmetry (Eq. (7)). |
| `Papers/arxiv_2601_19877/CutCellMesh.lean` | Polygonal `CutCellMesh` carrier on `TauCeti.openPolyhedron`, opposite internal normals, face-count lower bound $|\mathbb{I}(E)| \ge 3$, cellwise Gauss–Green theorem, and DG space $\mathcal{V}_h^r$ (`DGFunction`) with $L^2(\Omega)$ inner product and norm. |
| `Papers/arxiv_2601_19877/BaseDiscretization.lean` | Face traces/averages/jumps, `DiffusiveOp` and Lax–Friedrichs dissipation, base bilinear forms $a_h, s_h, a_h^{\mathrm{num}}$, surface forms $b_\gamma, b_\gamma^E$, cellwise decomposition of $a_h$, Lemma 1 (Eq. (13)), and $a_h(w_h, w_h) = 0$. |
| `Papers/arxiv_2601_19877/CutCellGeometryWitness.lean` | Concrete 4-cell, 13-face diagonal cut-cell mesh `cutSquare4Mesh` on $(0, 2)^2 \cap \{x_0 + x_1 < 9/4\}$ with exact cell areas ($1, 23/32, 23/32, 1/32$), face lengths, normals, and small-cell diameter bound. |
| `Papers/arxiv_2601_19877/BenchmarksAndNorms.lean` | Continuous 2D acoustic wave PDE and reflecting wall boundary condition, rotational/scaling covariance, discrete total energy $E_h(t)$, $L^2$, $L^\infty$, and filtered $L^\infty_\rho$ norms (Section 5), and exact analytical solutions for Test 1 and Test 2. |
| `Papers/arxiv_2601_19877/DoDStabilization.lean` | Volume fractions $\alpha_E$, small-cell set $\mathcal{I}_\alpha$, `DoDMeshHypotheses`, extension operators $\mathcal{L}_E, \mathcal{L}_E^\gamma, \mathcal{L}_{\mathcal{E}}^{ij}$, `PropagationForms`, Example 1 (`centralPropForms`), cell capacity $\mathfrak{c}_E(\Delta t)$, stabilization parameter $\eta_E(\Delta t)$, and DoD forms $J_h^{0,E}, J_h^{1,E}, J_h^{s,E}, J_h^a, J_h^s$. |
| `Papers/arxiv_2601_19877/CentralAndReflectingForms.lean` | `IsEnergyPreserving`, Proposition 1 (`isEnergyPreserving_centralPropForms`), `IsReflecting`, Example 2 (`reflectingCentralPropForms` and `canonicalDoDPropForms`), and Proposition 2 (`dodCellCentralStab_self_eq_zero`, `dodCentralStab_self_eq_zero`). |
| `Papers/arxiv_2601_19877/DissipationAndErrata.lean` | `IsBoundaryDissipative`, Lemma 2 (`dodTotalDissipation_self_nonneg`) and Lax–Friedrichs corollary, standard and cut-cell CFL bounds, verification on `cutSquare4Mesh`, and compiling counterexamples for `## Formalization Notes`. |
| `Papers/arxiv_2601_19877/EnergyTheorem.lean` | Main semi-discrete energy stability and conservation theorem (Theorem 1), base-scheme energy theorems, and bilinearity/continuity of the dissipative forms $s_h$ and $J_h^s$. |
| `Papers/arxiv_2601_19877/GlobalExistence.lean` | Bilinearity of $a_h$ and $J_h^a$ (`IsBilinearPropForms`), global existence and uniqueness of stabilized and base semi-discrete solutions on $\mathcal{V}_h^r$ via matrix exponentials, and joint non-vacuity instantiation on `cutSquare4Mesh`. |
