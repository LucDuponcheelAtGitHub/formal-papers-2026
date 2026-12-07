# Generalization Bounds for Physics-Informed Neural Networks for the Incompressible Navier-Stokes Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2603.23072v1`, isolating all declarations inside
`namespace Papers.arxiv_2603_23072` and proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

# Statement Discrepancies and Formalization Repairs (`arXiv:2603.23072v1`)

This note records three statement discrepancies identified while formalizing
Sebastien Andre-Sloan, Dibyakanti Kumar, Alejandro F Frangi, and Anirbit Mukherjee,
*"Generalization Bounds for Physics-Informed Neural Networks for the Incompressible Navier-Stokes
Equations"* (`arXiv:2603.23072v1`). Each item cites the compiled LaTeX source location in
`arXiv:2603.23072v1`, explains the mathematical discrepancy, points to a compiling Lean 4
counterexample on the paper's canonical carriers satisfying all standing assumptions, and records
the amended statement proved under standard Lean axioms.

---

## Source & Attribution

- **Title**: *Generalization Bounds for Physics-Informed Neural Networks for the Incompressible Navier-Stokes Equations*
- **Author(s)**: Sebastien Andre-Sloan, Dibyakanti Kumar, Alejandro F Frangi, Anirbit Mukherjee
- **Copyright**: Copyright © 2026 Sebastien Andre-Sloan, Dibyakanti Kumar, Alejandro F Frangi, Anirbit Mukherjee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.23072 (`arXiv:2603.23072v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical definitions, differential-operator expansions,
empirical-process symmetrization and Rademacher contraction lemmas, $(d+1)$-dimensional
generalization bounds, activation-function regularity constants ($\sigma = \tanh$, including both
Remark 1(i)'s $L_{\sigma'} = 1$ and Section 6's sharper $L_{\sigma'} = 4 / 5$, and
$\sigma = \tanh^3$), sample-complexity corollaries, and analytical Taylor–Green vortex PDE
verification of `arXiv:2603.23072v1` under standard Lean axioms, with zero external axioms or
unproved hypotheses:

- **Canonical carriers**: Spatial points `SpacePoint d := EuclideanSpace ℝ (Fin d)`, space-time
  vectors `SpaceTimeVec d := EuclideanSpace ℝ (Fin (d + 1))`, hidden representations
  `HiddenVec p := EuclideanSpace ℝ (Fin p)`, weight matrices `Matrix (Fin p) (Fin (d + 1)) ℝ` and
  `Matrix (Fin d) (Fin p) ℝ`, Mathlib calculus operators (`deriv`, `fderiv`, `∇`, `Δ`) with
  explicit classical differentiability guards in `SolvesIncompressibleNavierStokes`, Borel
  probability measures (`MeasureTheory.Measure`, `MeasureTheory.IsProbabilityMeasure`), and
  empirical-process / Rademacher complexity functionals (`ProbabilityTheory.empiricalExpectation`,
  `ProbabilityTheory.empiricalSupExcess`, `ProbabilityTheory.empiricalRademacherComplexity`,
  `ProbabilityTheory.populationRademacherComplexity`, `ProbabilityTheory.HasCountablePointwiseDense`).
- **Analytical vs. empirical content in Section 6**: The PyTorch AdamW training runs and empirical
  correlation scatter plots in Section 6 (`Figure 1` and `Figure 2`) are numerical experiments
  rather than mathematical propositions. All mathematical objects in Section 6 — the exact classical
  2D Taylor–Green vortex solution (`solvesIncompressibleNavierStokes_taylorGreen`), the uniform
  Lebesgue collocation measures on $[0, 1]^2$ and $[0, 1]^2 \times [0, 1]$ (`unitSquareMeasure`,
  `unitCubeMeasure`) with verified second-moment bounds ($C_{\bm{z}} = 1$ and sharp
  $C_{\bm{z}_0} = \sqrt{2 / 3}$, alongside the disproof `not_hasInitialMomentBound_unitSquare_two_thirds`
  of $C_{\bm{z}_0} = 2 / 3$), the unconditional specialization of the $\tanh$ and $\tanh^3$
  generalization and sample-complexity bounds on a non-degenerate $d = 2, p = 2$ weight class, and
  an unconditional non-degenerate $d = 1$ instantiation (`dimOne_unitInterval_generalization_tanh`) —
  are formalized in `Activations.lean` and `Examples.lean`.
- **Statement discrepancies and repairs**: Three statement discrepancies in `arXiv:2603.23072v1` are
  documented in `## Formalization Notes` alongside compiling genuine-carrier counterexamples and
  sharp amended theorems:
  1. In Lemma 7, the hypothesis states one-sided upper bounds
     $\phi_1 \le B_{\phi_1}$ and $\phi_2 \le B_{\phi_2}$, whereas two-sided magnitude bounds
     $|\phi_1(x)| \le B_{\phi_1}$ and $|\phi_2(x)| \le B_{\phi_2}$ are needed
     (`counterexample_dcontract2_oneSided`; repaired via symmetric polarization in
     `pinn_convective_contraction_sharp_le` and `pinn_convective_contraction_le`).
  2. In Definition 6 and Theorem 1, collapsing
     coordinate weights into signed sums $\bm{a}_1 = \sum_{k=1}^d \bm{a}_{1k}$ and
     $\bm{w}_{\bm{x}} = \sum_{m=1}^d \bm{w}_{x_m}$ agrees with coordinatewise bounds at $d = 1$
     (`pinn_generalization_bound_dim_one`), but allows opposing coordinates to cancel at $d \ge 2$
     (`counterexample_thm_NSRad_signedSum_dim_two`,
     `counterexample_thm_NSRad_initialSignedSum_dim_two`); coordinatewise constraints
     `coordWeightClass` and $\sum_{k=1}^d \|\bm{a}_{1k}\|_1 \le B_{\bm{a}}$ establish the
     $(d+1)$-dimensional bound for all $d \ge 1$ (`pinn_generalization_bound_repaired`).
  3. In Section 6 (`Sections/Experiments.tex`, line 17), the initial collocation constant on
     $[0, 1]^2$ is stated as $C_{\bm{z}_0} = \frac{2}{3}$, whereas Definition 3 requires
     $\mathbb{E}[\|(\bm{x}_0, 0)\|_2^2] \le C_{\bm{z}_0}^2$ and the exact second moment is
     $\frac{2}{3} > (\frac{2}{3})^2$ (`not_hasInitialMomentBound_unitSquare_two_thirds`; sharp
     value $C_{\bm{z}_0} = \sqrt{2 / 3}$ proved in `hasInitialMomentBound_unitSquare`).

## Section-to-Module Mapping

| Paper section (`arXiv:2603.23072v1`) | Source `.tex` file | Lean module | Key formalized content |
|:--- |:--- |:--- |:--- |
| Section 2 & Appendix A | `Sections/MathBackground.tex`, `Sections/background.tex` | `Papers/arxiv-2603.23072/Defs.lean` | Huber loss (Definition 1), $(d+1)$-Navier–Stokes operators & classical PDE predicate with differentiability guards (Section 2), depth-2 PINN (Definition 2), collocation moments (Definition 3), empirical & population PINN risks (Definitions 4–5), weight classes `weightClass` & `coordWeightClass` (Definition 6) |
| Section 3 Remark 1 & Section 6 PDE target | `Sections/MainResults.tex`, `Sections/Experiments.tex` | `Papers/arxiv-2603.23072/Activations.lean` | Smoothness, uniform bounds, and Lipschitz constants for `Real.tanh` (both $L_{\sigma'} = 1$ and Section 6's $L_{\sigma'} = 4 / 5$) and `tanhCube`; exact classical 2D Taylor–Green Navier–Stokes solution (`solvesIncompressibleNavierStokes_taylorGreen`) |
| Section 4 (Lemma 4) & Section 5 proof | `Sections/NSMainProof.tex`, `Sections/NSSupportingLemmas.tex` | `Papers/arxiv-2603.23072/Operators.lean` | Closed-form spatial/temporal derivatives of `netVel` and `netPress`, coordinatewise and summed expansions of `residualLoss` and `initialLoss`, parameter continuity, countable pointwise separability, measurability, and uniform $L^1$ envelopes |
| Section 4 (Lemmas 3, 5, 6, 7) & Section 5 proofs | `Sections/NSMainProof.tex`, `Sections/NSSupportingLemmas.tex` | `Papers/arxiv-2603.23072/Contraction.lean` | Symmetrization of PINN generalization error (Lemma 3), shifted absolute-value removal (Lemma 5), linear (Lemma 6) and convective (Lemma 7) Rademacher contractions, `counterexample_dcontract2_oneSided`, and Euclidean linear Rademacher bounds |
| Section 3 Theorem 1, Lemma 2, Remark 2 & Section 4.2 | `Sections/MainResults.tex`, `Sections/NSMainProof.tex` | `Papers/arxiv-2603.23072/MainTheorem.lean` | Constants `nsRadConst1` ($C_1$) & `nsRadConst2` ($C_2$), empirical/population Rademacher bounds, repaired $(d+1)$-dimensional bounds (`pinn_generalization_bound_repaired_sharp`, `pinn_generalization_bound_repaired`), $\tanh$ / $\tanh^3$ specializations, verbatim $d = 1$ bound (`pinn_generalization_bound_dim_one`), sample-complexity schedules `minInteriorSamples` & `minInitialSamples`, and $\mathcal{O}(\varepsilon^{-2})$ / ratio bounds |
| Section 6 collocation benchmark & $d = 2$ disproofs | `Sections/Experiments.tex`, `Sections/MainResults.tex` | `Papers/arxiv-2603.23072/Examples.lean` | Uniform Lebesgue probability measures `unitSquareMeasure` & `unitCubeMeasure`, verified moment bounds & $C_{\bm{z}_0} = 2/3$ disproof, unconditional Section 6 Taylor–Green and $d = 1$ generalization & sample-complexity instantiations, and $d = 2$ signed-sum counterexamples |

## Headline Declarations

- `Papers.arxiv_2603_23072.pinn_generalization_bound_repaired` and
  `Papers.arxiv_2603_23072.pinn_generalization_bound_repaired_sharp`: $(d+1)$-dimensional
  Rademacher generalization upper bounds for Huber-loss Navier–Stokes PINNs over `coordWeightClass`.
- `Papers.arxiv_2603_23072.pinn_generalization_bound_tanh` and
  `Papers.arxiv_2603_23072.pinn_generalization_bound_tanhCube`: closed-constant specializations to
  $\sigma = \tanh$ and $\sigma = \tanh^3$.
- `Papers.arxiv_2603_23072.pinn_generalization_bound_dim_one`,
  `Papers.arxiv_2603_23072.pinn_sample_complexity_dim_one`, and
  `Papers.arxiv_2603_23072.dimOne_unitInterval_generalization_tanh`: verbatim $d = 1$
  generalization and sample-complexity bounds over `weightClass` and unconditional non-degenerate
  $d = 1$ instantiation.
- `Papers.arxiv_2603_23072.pinn_sample_complexity_repaired`,
  `Papers.arxiv_2603_23072.pinnExpectedGeneralizationError_minSamples_le`,
  `Papers.arxiv_2603_23072.isBigO_minInteriorSamples`,
  `Papers.arxiv_2603_23072.isBigO_minInitialSamples`, and
  `Papers.arxiv_2603_23072.isBigO_minSampleRatio`: explicit $\varepsilon$-generalization sample
  schedules, $\mathcal{O}(\varepsilon^{-2})$ asymptotics, and $\mathcal{O}(1)$ interior-to-initial
  collocation ratio.
- `Papers.arxiv_2603_23072.solvesIncompressibleNavierStokes_taylorGreen`,
  `Papers.arxiv_2603_23072.taylorGreen_unitCube_generalization_tanh`,
  `Papers.arxiv_2603_23072.taylorGreen_unitCube_generalization_tanhCube`, and
  `Papers.arxiv_2603_23072.taylorGreen_unitCube_sample_complexity_tanhCube`: analytical 2D
  Taylor–Green PDE verification and unconditional unit-cube generalization and sample-complexity
  theorems.

## 1. Two-Sided Magnitude Bounds in the Convective Rademacher Contraction (Lemma 7)

- **Compiled source location (`arXiv:2603.23072v1`)**:
  - Lemma 7, `Sections/NSMainProof.tex`, lines 69–75.
  - Proof of Lemma 7, `Sections/NSSupportingLemmas.tex`,
    lines 182–223.
- **Note**:
  Lemma 7 states one-sided upper bounds $\phi_1 \le B_{\phi_1}$ and $\phi_2 \le B_{\phi_2}$ for the
  $L_{\phi_1}$- and $L_{\phi_2}$-Lipschitz functions $\phi_1, \phi_2 : \mathbb{R} \to \mathbb{R}$,
  whereas its proof in `Sections/NSSupportingLemmas.tex` (lines 184, 193, and 218) explicitly uses
  two-sided magnitude bounds $|\phi_1(\cdot)| \le B_{\phi_1}$ and $|\phi_2(\cdot)| \le B_{\phi_2}$.
  (In addition, lines 196–198 factor $|\phi_1(\langle \bar{\bm{w}}_1, \bm{z}_i \rangle)|$ outside an
  empirical Rademacher sum while $\bar{\bm{w}}_1$ and $\bar{\bm{w}}_2$ remain coupled inside the
  supremum.) Under one-sided upper bounds alone, a negative constant function such as
  $\phi_2(x) = -100$ satisfies $\phi_2 \le B_{\phi_2} := 0$ and $L_{\phi_2} = 0$; when paired with
  $\phi_1 = \tanh$ ($B_{\phi_1} = 1$, $L_{\phi_1} = 1$, $\phi_1(0) = 0$, $k = \phi_1(0)\phi_2(0) = 0$),
  the right-hand side of Lemma 7 evaluates to $0$, while Rademacher sign symmetry makes the
  left-hand side strictly positive on `weightClass`.
- **Compiling Lean counterexample**:
  `Papers.arxiv_2603_23072.counterexample_dcontract2_oneSided` in
  `Papers/arxiv-2603.23072/Contraction.lean` constructs an explicit $d = 1, p = 1, N_r = 1$
  instance on `weightClass` containing $0$ with row norm bounded by $\sqrt{2}$ where every literal
  hypothesis of Lemma 7 holds, the stated upper bound equals $0$, and the
  empirical Rademacher complexity is strictly positive.
- **Amended statement proved in Lean**:
  Replacing $\phi_1 \le B_{\phi_1}, \phi_2 \le B_{\phi_2}$ by two-sided uniform bounds
  $\forall x,\, |\phi_1(x)| \le B_{\phi_1}$ and $\forall x,\, |\phi_2(x)| \le B_{\phi_2}$ (and
  decoupling $\phi_1(\langle \bar{\bm{w}}_1, \bm{z}_i \rangle)\phi_2(\langle \bar{\bm{w}}_2,
  \bm{z}_i \rangle)$ via the symmetric polarization identity $ab = \frac{1}{4}((a + b)^2 - (a - b)^2)$
  followed by Talagrand's contraction on $[-B, B]$) yields both the sharper bound without the
  $2 B_{\phi_2} |\phi_1(0)|$ offset (`Papers.arxiv_2603_23072.pinn_convective_contraction_sharp_le`)
  and the exact right-hand side displayed in Lemma 7
  (`Papers.arxiv_2603_23072.pinn_convective_contraction_le` in
  `Papers/arxiv-2603.23072/Contraction.lean`). Note that when Lemma 7 is invoked in the proof of
  Theorem 1 (`Sections/NSMainProof.tex`, line 171), $\phi_1 = \sigma$ and $\phi_2 = \sigma'$
  already satisfy the two-sided bounds $|\sigma(x)| \le B_\sigma$ and $|\sigma'(x)| \le B_{\sigma'}$
  from Assumption (iii) of Theorem 1.

---

## 2. Coordinatewise vs. Signed-Sum Weight Constraints for $d \ge 2$ (Definition 6, Theorem 1)

- **Compiled source location (`arXiv:2603.23072v1`)**:
  - Definition 6, `Sections/MathBackground.tex`, lines 117–143.
  - Theorem 1, `Sections/MainResults.tex`, lines 19–37 (and Lemma 2, lines 69–76).
  - Proof of Theorem 1, `Sections/NSMainProof.tex`, lines 118–146 (Eq. (13)) and
    lines 231–249 (initial-condition Rademacher bound).
- **Note**:
  In `Sections/NSMainProof.tex` (lines 119–128 and 231–237), the proof applies a single scalar
  $L_\ell$-Lipschitz Talagrand contraction to the coordinate sum $\sum_{k=1}^d \ell(r_k)$ as if it
  equaled $\ell(\sum_{k=1}^d r_k)$. Because $\ell = \ell_{H,\delta} \ge 0$ is applied separately to
  each of the $d$ momentum and initial-velocity components in Definition 5,
  summing inside $\ell$ collapses the output rows $\bm{a}_{1k}$ and spatial weight columns
  $\bm{w}_{x_k}$ into the signed sums $\bm{a}_1 = \sum_{k=1}^d \bm{a}_{1k}$ and
  $\bm{w}_{\bm{x}} = \sum_{m=1}^d \bm{w}_{x_m}$ used in $f_1, f_{2m}, f_3, f_4$ (Definition 6) and
  in $\sum_{q=1}^p |(\bm{a}_1)_q| \le B_{\bm{a}}$ (Theorem 1). For $d = 1$ there is a single
  coordinate, so no cancellation occurs. For $d \ge 2$, however, large opposing rows (such as
  $\bm{a}_{1,1} = (1001)$ and $\bm{a}_{1,2} = (-1000)$ at $p = 1$, where $\bm{a}_1 = (1)$) satisfy
  small bounds on `weightClass` and $\|\bm{a}_1\|_1 \le 1$ while producing arbitrarily large
  positive Huber losses $\ell_{H,\delta}(r_1) + \ell_{H,\delta}(r_2)$ across coordinates.
- **Compiling Lean counterexamples**:
  In `Papers/arxiv-2603.23072/Examples.lean`, two concrete $d = 2, p = 1, N_r = N_0 = 1$
  disproofs on probability measures supported on $[0, 1]^2 \times [0, 1]$ and $[0, 1]^2$ with all
  parameters strictly positive ($\delta = \nu = \lambda_0 = \lambda_1 = 1$, $B_{\bm{w}} = 2$,
  $B_{\bm{a}} = 1$) establish that both repairs are necessary:
  - `Papers.arxiv_2603_23072.counterexample_thm_NSRad_signedSum_dim_two` ($\sigma = \tanh$,
    $B_{f_1} = B_{f_2} = B_{f_3} = B_{f_4} = B_{f_5} = 1$, $C_{\bm{z}} = C_{\bm{z}_0} = 1$): the
    literal Theorem 1 right-hand side on `weightClass` equals $86$, whereas the expected
    generalization error strictly exceeds $86$ (exceeding $124.5$).
  - `Papers.arxiv_2603_23072.counterexample_thm_NSRad_initialSignedSum_dim_two`
    ($\sigma = \tanh^3$ on the repaired `coordWeightClass` with summed interior constants
    $\sum_{k=1}^2 B_{f_s,k}$): bounding only the signed sum $\|\sum_{k=1}^2 \bm{a}_{1k}\|_1 \le 1$
    yields a stated upper bound strictly below $12$, whereas the expected generalization error
    strictly exceeds $12$ (exceeding $24.5$).
- **Amended statements proved in Lean**:
  - For $d = 1$, `coordWeightClass` coincides with `weightClass`
    (`Papers.arxiv_2603_23072.coordWeightClass_eq_weightClass_of_dim_one`), and the verbatim
    statements of Theorem 1 and Lemma 2 hold unconditionally on `weightClass`
    (`Papers.arxiv_2603_23072.pinn_generalization_bound_dim_one` and
    `Papers.arxiv_2603_23072.pinn_sample_complexity_dim_one` in
    `Papers/arxiv-2603.23072/MainTheorem.lean`).
  - For general spatial dimension $d \ge 1$, constraining the coordinatewise weight combinations in
    `Papers.arxiv_2603_23072.coordWeightClass` (`Bf1 Bf2 Bf3 Bf4 : Fin d → ℝ`, with total bounds
    $\sum_{k=1}^d B_{f_s,k}$ entering $C_1$ and $C_2$) together with the coordinatewise output
    $\ell_1$ bound $\sum_{k=1}^d \|\bm{a}_{1k}\|_1 \le B_{\bm{a}}$ enables subadditive splitting
    across $k \in \{1, \dots, d\}$ before applying Talagrand's contraction to each scalar loss term
    $\ell(r_k)$, establishing `Papers.arxiv_2603_23072.pinn_generalization_bound_repaired_sharp`,
    `Papers.arxiv_2603_23072.pinn_generalization_bound_repaired`,
    `Papers.arxiv_2603_23072.pinn_generalization_bound_tanh`,
    `Papers.arxiv_2603_23072.pinn_generalization_bound_tanhCube`, and
    `Papers.arxiv_2603_23072.pinn_sample_complexity_repaired` in
    `Papers/arxiv-2603.23072/MainTheorem.lean`.

---

## 3. Initial Collocation Second-Moment Constant $C_{\bm{z}_0}$ on $[0, 1]^2$ (Section 6)

- **Compiled source location (`arXiv:2603.23072v1`)**:
  - Section 6, `Sections/Experiments.tex`, line 17.
  - Definition 3, `Sections/MathBackground.tex`, line 88.
- **Note**:
  For uniform collocation on the unit cube $(x, y, t) \in [0, 1]^3$ and initial slice
  $(x, y) \in [0, 1]^2$, `Sections/Experiments.tex` (line 17) states $C_{\bm{z}} = 1$ and
  $C_{\bm{z}_0} = \frac{2}{3}$. By Definition 3, however, the
  collocation moment constants are defined via squared norms:
  $\mathbb{E}[\|\bm{z}_i\|_2^2] \le C_{\bm{z}}^2$ and
  $\mathbb{E}[\|\bm{z}_{0j}\|_2^2] \le C_{\bm{z}_0}^2$. While
  $\mathbb{E}[\|(\bm{x}_0, 0)\|_2^2] = \int_{[0, 1]^2} (x^2 + y^2)\,\mathrm{d}x\,\mathrm{d}y =
  \frac{2}{3}$, this equals $C_{\bm{z}_0}^2$ rather than $C_{\bm{z}_0}$, and
  $(\frac{2}{3})^2 = \frac{4}{9} < \frac{2}{3}$.
- **Compiling Lean disproof**:
  `Papers.arxiv_2603_23072.not_hasInitialMomentBound_unitSquare_two_thirds` in
  `Papers/arxiv-2603.23072/Examples.lean` proves
  `¬ HasInitialMomentBound unitSquareMeasure (2 / 3)` directly from
  `integral_norm_sq_toSpaceTime_zero_unitSquareMeasure`.
- **Amended statement proved in Lean**:
  `Papers.arxiv_2603_23072.hasInitialMomentBound_unitSquare` proves the sharp bound
  `HasInitialMomentBound unitSquareMeasure √(2 / 3)` (matching $\mathbb{E}[\|\bm{z}_0\|_2^2] =
  \frac{2}{3}$), and `taylorGreen_unitCube_generalization_tanh`,
  `taylorGreen_unitCube_generalization_tanhCube`, and
  `taylorGreen_unitCube_sample_complexity_tanhCube` instantiate the Section 6 bounds with this
  verified constant.
