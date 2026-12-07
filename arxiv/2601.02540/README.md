# Lean 4 Formalization of `arXiv:2601.02540v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical definitions, continuous conservation laws, split-form
summation-by-parts (SBP) semidiscretizations, mass and energy conservation theorems, solitary-wave
analytical solutions, and concrete finite-difference SBP operators from:

> Collin Wittenstein, Vincent Marks, Mario Ricchiuto, and Hendrik Ranocha,
> *"GPU-Accelerated Energy-Conserving Methods for the Two-Dimensional Hyperbolized
> Serre--Green--Naghdi Equations"*, `arXiv:2601.02540v2` (May 26, 2026).

## Formalization Notes

- **Source**: Collin Wittenstein, Vincent Marks, Mario Ricchiuto, and Hendrik Ranocha, *"GPU-Accelerated Energy-Conserving Methods for the Two-Dimensional Hyperbolized Serre--Green--Naghdi Equations"*, `arXiv:2601.02540v2` (`https://arxiv.org/abs/2601.02540`), dated May 26, 2026.

---

### 1. Diagonal Lifted Boundary Operators in Theorem 4.3 (`Hyp_SGN_2D__arXiv.tex:782-879`)

#### Source Statement and Proof Calculation
In Section 4.2, Theorem 4.3 (`Hyp_SGN_2D__arXiv.tex:782-791`) considers the Simultaneous Approximation Term (SAT) semidiscretization (Eq. (4.5), `Hyp_SGN_2D__arXiv.tex:758-775`),

$$\boldsymbol{h}_t + \boldsymbol{u} D_x \boldsymbol{h} + \boldsymbol{h} D_x \boldsymbol{u} + \boldsymbol{v} D_y \boldsymbol{h} + \boldsymbol{h} D_y \boldsymbol{v} - M^{-1} R^T B N_x R(\boldsymbol{h}\boldsymbol{u}) - M^{-1} R^T B N_y R(\boldsymbol{h}\boldsymbol{v}) = \boldsymbol{0},$$

formulated in terms of the multidimensional summation-by-parts (SBP) operator components $(D_x, D_y, M, R, B, N_x, N_y)$ of Definition 2.3 (`Hyp_SGN_2D__arXiv.tex:428-471`), and states that if $D_x, D_y$ are non-periodic first-derivative SBP operators with diagonal mass/norm matrix $M$, then:
1. the total water mass $\mathbf{1}^T M \boldsymbol{h}$ is conserved, and
2. the total energy $\mathbf{1}^T M \boldsymbol{E}$ is conserved.

In Part 1 of the proof (`Hyp_SGN_2D__arXiv.tex:800-805`), the boundary SAT terms are rewritten using

$$\mathbf{1}^T R^T B N_j R(\boldsymbol{h}\boldsymbol{u}_j) = \boldsymbol{h}^T (R^T B N_j R) \boldsymbol{u}_j \qquad (j \in \{x, y\}),$$

and in Part 2 (`Hyp_SGN_2D__arXiv.tex:833-855, 860-875`), the shallow-water and non-hydrostatic SAT terms are similarly reassociated via

$$(\boldsymbol{a}\boldsymbol{b})^T (R^T B N_j R) \boldsymbol{c} = \boldsymbol{a}^T (R^T B N_j R) (\boldsymbol{b}\boldsymbol{c})$$

(noting also a benign display sign typo on intermediate line `Hyp_SGN_2D__arXiv.tex:818`, which writes $+ M^{-1} R^T B N_x R(\boldsymbol{h}\boldsymbol{u}) + M^{-1} R^T B N_y R(\boldsymbol{h}\boldsymbol{v})$ inside $-\boldsymbol{h}_t$ before immediately applying the intended minus signs from Eq. (4.5) on lines `833-844` and `860-862`).

#### Mathematical Scope of the Boundary Pairing Identities
1. **Unconditional validity for 2D tensor-product boundary-collocated SBP operators**: Whenever $(D_x, D_y, M)$ is constructed via Kronecker tensor products of one-dimensional first-derivative SBP operators from Definition 2.2 (`Hyp_SGN_2D__arXiv.tex:399-408`) with diagonal 1D mass matrices $M_x, M_y$ — as noted in Section 2.2 (`Hyp_SGN_2D__arXiv.tex:375-376, 469-470`) and Remark 4.4 (`Hyp_SGN_2D__arXiv.tex:881-932`) — the lifted boundary operators factor as

   $$R^T B N_x R = (\boldsymbol{e}_R \boldsymbol{e}_R^T - \boldsymbol{e}_L \boldsymbol{e}_L^T) \otimes M_y, \qquad R^T B N_y R = M_x \otimes (\boldsymbol{e}_R \boldsymbol{e}_R^T - \boldsymbol{e}_L \boldsymbol{e}_L^T),$$

   which are automatically diagonal. Consequently, Theorem 4.3 holds **unconditionally** for all such 2D Kronecker SBP operators.
2. **Non-conservation for interior-interpolating multidimensional SBP operators (Definition 2.3)**: Definition 2.3 (`Hyp_SGN_2D__arXiv.tex:428-471`) also admits multidimensional SBP operators whose volume nodes lie strictly inside $\Omega$ (such as Gauss--Legendre tensor-product or general multidimensional element SBP operators in Hicken et al., *SIAM J. Sci. Comput.* 2016, and Ranocha et al., *J. Sci. Comput.* 2017, cited in Section 2.2). For such operators, both the volume mass matrix $M$ and the boundary mass matrix $B$ are diagonal and symmetric positive-definite, yet the boundary interpolation matrix $R$ has multiple nonzero entries per row, making $R^T B N_j R$ non-diagonal; moreover, `Papers.arxiv_2601_02540.one_dotProduct_mulVec_mul_comm_iff_isDiag` proves that the universal boundary-flux pairing identity $\mathbf{1}^T E (\boldsymbol{h}\boldsymbol{u}) = \boldsymbol{u}^T E \boldsymbol{h}$ holds for all $\boldsymbol{h}, \boldsymbol{u}$ if and only if $E$ is diagonal. Without diagonality of $R^T B N_j R$, $\mathbf{1}^T R^T B N_j R(\boldsymbol{h}\boldsymbol{u}_j) \ne \boldsymbol{h}^T (R^T B N_j R)\boldsymbol{u}_j$ in general, and neither discrete mass nor discrete energy is conserved by Eq. (4.5).

#### Formalized Counterexample and Adjusted Formulations
- **Genuine-carrier counterexample** (`Papers/arxiv_2601_02540/ReflectingCounterexample.lean`):
  - `Papers.arxiv_2601_02540.isMultidimSBPOperator_interior2D` constructs a first-order ($p = 1$) 2D multidimensional SBP operator on $\Omega = [-1, 1]^2$ over the $3 \times 3$ interior grid $\{-3/4, 0, 3/4\}^2$ with diagonal positive-definite mass matrix $M = \mathrm{diag}(16/27, 22/27, 16/27)^{\otimes 2}$ and diagonal positive-definite boundary mass matrix $B$, satisfying all conditions of Definition 2.3 (`IsMultidimSBPOperator`).
  - `Papers.arxiv_2601_02540.not_conservation_reflecting_of_interiorInterp` exhibits a positive-depth state $\boldsymbol{h} > 0$ at $g = 981/100$ and $\lambda = 500$ satisfying `SatisfiesReflectingSGNAt` for which the instantaneous discrete mass rate is $\mathbf{1}^T M \boldsymbol{h}_t = -56/27 \ne 0$ and the instantaneous discrete energy rate is $\mathbf{1}^T M \boldsymbol{E}_t = -3052/75 \ne 0$.
- **Formalized conservation theorems** (`Papers/arxiv_2601_02540/ReflectingConservation.lean` and `Papers/arxiv_2601_02540/ConcreteSAT.lean`):
  - `Papers.arxiv_2601_02540.conservation_reflecting_hasDerivAt` and `Papers.arxiv_2601_02540.conservation_reflecting` prove mass and energy conservation for general multidimensional SBP operators (`IsMultidimSBPOperator`) with diagonal $M$ and diagonal lifted boundary matrices $(R^T B N_x R).\mathrm{IsDiag}$ and $(R^T B N_y R).\mathrm{IsDiag}$ (the exact sharp condition for the boundary pairing identity by `one_dotProduct_mulVec_mul_comm_iff_isDiag`).
  - `Papers.arxiv_2601_02540.conservation_reflecting_tensor_hasDerivAt` and `Papers.arxiv_2601_02540.conservation_reflecting_tensor` prove mass and energy conservation **unconditionally** for all 2D Kronecker tensor-product SBP operators built from 1D non-periodic SBP operators (`IsFirstDerivSBPOperator`) with diagonal mass matrices $M_x, M_y$, instantiated concretely on the Mattsson--Nordström second-order FD-SBP operators of Remark 4.4 in `Papers/arxiv_2601_02540/ConcreteSAT.lean`.

## Source & Attribution

- **Title**: *GPU-Accelerated Energy-Conserving Methods for the Two-Dimensional Hyperbolized Serre-Green-Naghdi Equations*
- **Author(s)**: Collin Wittenstein, Vincent Marks, Mario Ricchiuto, Hendrik Ranocha
- **Copyright**: Copyright © 2026 Collin Wittenstein, Vincent Marks, Mario Ricchiuto, Hendrik Ranocha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.02540 (`arXiv:2601.02540v2`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification & Mathematical Scope

All declarations live inside `namespace Papers.arxiv_2601_02540` and are verified **under
standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or
external megatheorems:

- **Section 2 (Split Forms and Summation-by-Parts Operators)**:
  - Section 2.1: equivalence of conservative and split-form 1D shallow-water PDEs
    (Eq. (2.1)) and local and integrated energy conservation (Eq. (2.4)).
  - Section 2.2: monomial and polynomial derivative accuracy (Definition 2.1), non-periodic and
    periodic 1D first-derivative SBP operators (Definition 2.2),
    bridges to `NumericalAnalysis.SummationByParts.IsFSBPOperator` and `sbpBoundaryOp`,
    multidimensional SBP operators and discrete divergence (Definition 2.3),
    and 2D Kronecker tensor-product SBP liftings.
- **Section 3 (Review of the Serre--Green--Naghdi Equations)**:
  - Section 3.1: material derivatives $\dot{f}, \ddot{f}$, classical 2D SGN equations over variable
    bathymetry (Eq. (3.1)), and exact continuous energy conservation for $b_t = 0$.
  - Section 3.2: two-dimensional hyperbolic SGN approximation (Eq. (3.5)),
    exact continuous energy conservation (Eq. (3.7)), and
    the $\lambda \to \infty$ relaxation bound, limit $\eta \to h$, and equilibrium $w$ relation.
- **Section 4 (Energy-Conserving Semidiscretizations in 2D)**:
  - Section 4.1: periodic split-form semidiscretization (Eq. (4.1)),
    shallow-water and non-hydrostatic energy-rate cancellation, mass and energy conservation
    (Theorem 4.1), the $\lambda = 0$ variable-bathymetry
    2D shallow-water specialization (Remark 4.2, Eq. (4.4)), and
    Picard--Lindelöf local existence of smooth positive-depth trajectories.
  - Section 4.2: weakly enforced reflecting-wall SAT semidiscretization (Eq. (4.5)),
    mass and energy conservation for multidimensional SBP operators with diagonal lifted boundary
    matrices and unconditionally for 2D Kronecker tensor-product SBP operators (Theorem 4.3;
    see `## Formalization Notes` for the accompanying interior-interpolating multidimensional SBP
    counterexample), Picard--Lindelöf local existence of conserving trajectories, and the concrete
    second-order Fornberg periodic and Mattsson--Nordström reflecting FD-SBP operators and
    boundary/corner SAT formulas (Remark 4.4).
- **Sections 5--6 (Analytical Solitary-Wave Benchmark & Initialization vs. Empirical Experiments)**:
  - Formalizes the discrete auxiliary initialization (Eq. (6.1)) and proves that
    the Section 5 solitary wave (Eq. (5.1)--Eq. (5.2), referenced in Section 6.1.1) is a smooth,
    positive, non-constant exact solution of the classical 2D SGN equations satisfying continuous
    energy conservation. Empirical convergence plots, experimental wave-gauge comparisons, and Julia
    CPU/GPU runtime benchmarks in Section 6 are numerical experiments rather than theorem
    statements.

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2601_02540/SBPOperators.lean` | Section 2.2: Definitions 2.1, 2.2, 2.3, discrete IBP/divergence, Kronecker 2D SBP operators |
| `Papers/arxiv_2601_02540/Defs.lean` | Sections 3.2 & 4: SGN energies, state derivatives, periodic/SW/reflecting split-form operators and SATs |
| `Papers/arxiv_2601_02540/ContinuousSGN.lean` | Sections 2.1, 3.1, 3.2: continuous 1D SW, classical 2D SGN, hyperbolic 2D SGN conservation & $\lambda \to \infty$ limit |
| `Papers/arxiv_2601_02540/SolitaryWave.lean` | Section 5 & Section 6.1.1: exact solitary-wave solution of the classical 2D SGN equations and energy conservation |
| `Papers/arxiv_2601_02540/PeriodicConservation.lean` | Section 4.1: Theorem 4.1 periodic mass & energy conservation, Remark 4.2 ($\lambda = 0$), local trajectory existence |
| `Papers/arxiv_2601_02540/ReflectingConservation.lean` | Section 4.2: Theorem 4.3 reflecting SAT mass & energy conservation (multidimensional & Kronecker) and local trajectories |
| `Papers/arxiv_2601_02540/ReflectingCounterexample.lean` | Section 4.2 & `## Formalization Notes`: 2D interior-interpolating multidimensional SBP counterexample |
| `Papers/arxiv_2601_02540/ConcreteOperators.lean` | Remark 4.4 & Section 6: Fornberg periodic & Mattsson--Nordström reflecting 2nd-order FD-SBP operators, initialization, periodic non-vacuity |
| `Papers/arxiv_2601_02540/ConcreteSAT.lean` | Remark 4.4: unconditional 2D tensor SAT boundary/corner evaluations, Mattsson--Nordström `IsMultidimSBPOperator` proof, reflecting non-vacuity |
