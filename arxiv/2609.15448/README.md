# Planar Pendulums in Complex Coordinates (`arXiv:2609.15448`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gjerrit Meinsma, *"Planar Pendulums in Complex Coordinates"* (`arXiv:2609.15448`).

## Formalization Notes

### 1. Swapped Angular Velocity Indices in Double-Pendulum Expansion (Section 4, Example 4.1)

- **Source location**: `pendulumsincc.tex` (`arXiv:2609.15448`), Section 4, Example 4.1 (*Double pendulum — from complex to real*), lines 624–626.
- **Note**: Substituting the $2 \times 2$ imaginary mass matrix
  $$\mathcal{M}_{\mathrm{im}}(\theta) = \begin{bmatrix} 0 & -\ell_1\ell_2 m_2 \sin(\theta_1 - \theta_2) \\ \ell_1\ell_2 m_2 \sin(\theta_1 - \theta_2) & 0 \end{bmatrix}$$
  (lines 615–618) into $\mathcal{M}_{\mathrm{re}}(\theta)\ddot{\theta} - \mathcal{M}_{\mathrm{im}}(\theta)[\dot{\theta}^2] + g\ell \odot [S^{\mathsf{T}} m] \odot \sin(\theta) = 0$ (Equation (10), lines 588–589) multiplies $\mathcal{M}_{\mathrm{im}}(\theta)$ by the column vector $[\dot{\theta}_1^2, \dot{\theta}_2^2]^{\mathsf{T}}$, yielding
  $$\mathcal{M}_{\mathrm{im}}(\theta)\begin{bmatrix} \dot{\theta}_1^2 \\ \dot{\theta}_2^2 \end{bmatrix} = \begin{bmatrix} -\ell_1\ell_2 m_2 \sin(\theta_1 - \theta_2)\dot{\theta}_2^2 \\ +\ell_1\ell_2 m_2 \sin(\theta_1 - \theta_2)\dot{\theta}_1^2 \end{bmatrix}.$$
  In lines 624–626 of the source preprint, the factors $\dot{\theta}_1^2$ and $\dot{\theta}_2^2$ are inadvertently swapped, printing $[-\ell_1\ell_2 m_2 \sin(\theta_1 - \theta_2)\dot{\theta}_1^2,\; +\ell_1\ell_2 m_2 \sin(\theta_1 - \theta_2)\dot{\theta}_2^2]^{\mathsf{T}}$ instead.
- **Counterexample & repaired formalization**:
  - Counterexample: `Papers.arxiv_2609_15448.erratum_example41_swapped_velocities` in `Papers/arxiv_2609_15448/EquationsOfMotion.lean` evaluates both expressions for a standard double pendulum with unit lengths $\ell = [1, 1]$, unit masses $m = [1, 1]$, angles $\theta = [\pi/2, 0]$, angular velocities $\dot{\theta} = [0, 1]$, angular accelerations $\ddot{\theta} = [-1/2, 0]$, and $g = 0$: the true equation of motion (Equation (10)) holds identically, whereas the printed expression evaluates to $[-1, 0]^{\mathsf{T}} \neq 0$.
  - Amended statement: `Papers.arxiv_2609_15448.doublePendulum_realEOM_iff` in `Papers/arxiv_2609_15448/EquationsOfMotion.lean` proves the exact componentwise equivalence for all masses, lengths, angles, velocities, accelerations, and gravitational constant $g$.

## Source & Attribution

- **Title**: *Planar Pendulums in Complex Coordinates*
- **Author(s)**: Gjerrit Meinsma
- **Copyright**: Copyright © 2026 Gjerrit Meinsma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.15448 (`arXiv:2609.15448v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, examples, lemmas, and theorems in Sections 1–5 of `arXiv:2609.15448` (`pendulumsincc.tex`) are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no custom axioms. One typographical index swap in Example 4.1 (Section 4) is documented and repaired with a verified counterexample in `## Formalization Notes`.

## Section-to-Module Map

| Paper Section | Content | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1–2 | Elementwise matrix/vector operations, 4-arm pendulum tree, complex mass matrix `ℳ(φ)` | `PendulumTree.lean`, `ComplexMassMatrix.lean` | `PendulumTree.fourArm`, `complexMassMatrix` |
| Section 3 (Example 3.1) | Single-arm pendulum equations of motion and compression force | `EquationsOfMotion.lean` | `singleArm_newton_iff` |
| Section 3 (Lemma 3.2) | Pendulum tree duality `B = S⁻ᵀ`, `{0,1}`/`{-1,0,1}` entries, eigenvalues equal to `1`, inductive leaf extension | `PendulumTree.lean` | `PendulumTree.isTree_toSimpleGraph`, `transpose_connectivityMatrix_mul_forceIncidenceMatrix`, `charpoly_connectivityMatrix`, `eigenvalue_connectivityMatrix_eq_one`, `extendLeaf` |
| Section 3 (Theorem 3.3) | Positive definiteness of `ℳ(φ)` and `ℳ_re(φ)`, complex EOM (8), real EOM (5), compression force (6) | `ComplexMassMatrix.lean`, `EquationsOfMotion.lean` | `posDef_complexMassMatrix`, `posDef_realMassMatrix`, `newtonSecondLaw_iff_complexEOM`, `newtonSecondLaw_iff_realEOM_and_compression` |
| Section 4 (Example 4.1) | Shift invariance `ℳ(φ + c 1) = ℳ(φ)`, standard hanging angle `θ = φ + (π/2) 1`, double-pendulum reduction | `ComplexMassMatrix.lean`, `EquationsOfMotion.lean` | `complexMassMatrix_add_const`, `complexEOM_standardAngle`, `realEOM_standardAngle`, `doublePendulum_realEOM_iff` |
| Section 5 (Lemma 5.1) | Linearization `θ̈ = -A θ`, factorization (13), `n` positive eigenvalues, real eigenbasis, completeness of complex eigenmodes | `LinearizationEigenmodes.lean` | `linearizedMatrix_eq_prod`, `eigVal_pos`, `eigVec_linearIndependent`, `eigenmode_solves_linearized`, `linearized_solution_eq_re_sum_eigenmodes` |
| Section 5 (Lemma 5.2) | Generalized Braun eigenfrequency sum rule `(A⁻¹)_{kk} = ℓ_k / g`, `tr(A⁻¹) = ℓ_tot / g`, `∑_{k=1}^n 1 / ω_k^2 = ℓ_tot / g` | `LinearizationEigenmodes.lean` | `transpose_mul_diagonal_mul_diag_eq`, `inv_linearizedMatrix_diag`, `trace_inv_linearizedMatrix`, `sum_inv_sq_eigFreq` |
| Section 5 (Example 5.3) | Uniform-mass uniform-length specialization and explicit modes for the standard double and non-standard triple pendulums | `Examples.lean` | `linearizedMatrix_uniform`, `doublePendulum_mode1_eigen`, `doublePendulum_mode2_eigen`, `nonstandardTriple_mode1_eigen`, `nonstandardTriple_mode2_eigen`, `nonstandardTriple_mode3_eigen` |
