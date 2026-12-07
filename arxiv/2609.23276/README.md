# A Novel Hyperchaotic System Derived from Asymmetric Bidirectional Coupling of Two Lorenz Oscillators: Synchronization Analysis and Cryptographic Applications (`arXiv:2609.23276`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (with standard axioms: `propext`, `Classical.choice`, `Quot.sound`) of the dynamical analysis, synchronization theory, cited Lyapunov criteria, and Kaplan–Yorke dimension calculations from Mimoun Hamdi, Mohamed Karim Hamdani, and Kamel Abboudi (`arXiv:2609.23276`).

## Formalization Notes

The notes below record verified mathematical discrepancies found while formalizing the compiled manuscript `Revised_manuscript_Unmarked_R2.tex` (`arXiv:2609.23276`, Mimoun Hamdi, Mohamed Karim Hamdani, and Kamel Abboudi). Each entry includes the exact manuscript location, a compiling Lean 4 counterexample satisfying the manuscript's standing assumptions, and a proved repair.

---

### 1. Negative Phase-Space Divergence vs. Bounded Trapping (Section 2.1)

- **Location**: `Revised_manuscript_Unmarked_R2.tex`, Section 2.1 (lines 284–294).
- **Manuscript statement**: For classical Lorenz parameters (`σ = 10`, `ρ = 28`, `β = 8/3`), the manuscript notes that `∇ · F = -2σ - 2 - 2β - 3α₁ - 3α₂ < 0` is equivalent to `α₁ + α₂ > -82/9`, and infers that all trajectories are consequently confined within a bounded invariant set.
- **Note**: Negative divergence (`∇ · F < 0`) implies volume contraction in phase space, not uniform boundedness of individual trajectories when the diffusive coupling coefficients are negative.
- **Compiling Lean counterexample** (`Papers.arxiv_2609_23276.exists_unbounded_solution_of_neg_divergence_classical` in [`System.lean`](Papers/arxiv_2609_23276/System.lean)):
  At classical parameters with `α₁ = α₂ = -4`, we have `α₁ + α₂ = -8 > -82/9` and `∇ · F = -10/3 < 0`. However, the explicit trajectory
  `γ(t) = (0, 0, exp(16t/3), 0, 0, -exp(16t/3))`
  solves the coupled 6D Lorenz ODE for all `t ∈ ℝ` and satisfies `Tendsto (fun t ↦ ‖γ t‖) atTop atTop`.
- **Amended theorem** (`Papers.arxiv_2609_23276.existsUnique_globalForward_coupledLorenz_of_nonneg` in [`System.lean`](Papers/arxiv_2609_23276/System.lean)):
  Under `0 < σ`, `0 < ρ`, `0 < β`, and nonnegative coupling `0 ≤ α₁`, `0 ≤ α₂`, a weighted quadratic Lyapunov function `coupledTrappingLyapunov` traps every forward trajectory inside a compact sublevel set and yields unique global forward existence on `[0, ∞)`.

---

### 2. Non-Synchronous Equilibria (Section 2.2)

- **Location**: `Revised_manuscript_Unmarked_R2.tex`, Section 2.2 (lines 300–303).
- **Manuscript statement**: The manuscript states that although the model has asymmetric couplings (`α₁ ≠ α₂`), its stationary solutions are synchronous and coincide with `{E₀, E₊, E₋}` of the classical Lorenz system.
- **Note**: The coupled system can admit non-synchronous equilibria (`(x₁, y₁, z₁) ≠ (x₂, y₂, z₂)`) distinct from `E₀` and `E_±`, both for asymmetric coupling and for symmetric nonzero coupling.
- **Compiling Lean counterexamples** (in [`System.lean`](Papers/arxiv_2609_23276/System.lean)):
  1. `Papers.arxiv_2609_23276.exists_nonsync_equilibrium_asymmetric`: at classical Lorenz parameters with `α₁ = 0` and `α₂ = 1`, the point `X* = (0, 0, 0, √86, (11/10)√86, 129/5)` satisfies `coupledLorenzField classicalSigma classicalRho classicalBeta 0 1 X* = 0` with `X* 0 ≠ X* 3` and `X* ∉ syncManifold`.
  2. `Papers.arxiv_2609_23276.exists_nonsync_equilibrium_symmetric`: at classical Lorenz parameters with symmetric coupling `α₁ = α₂ = 1`, the anti-symmetric point `X* = (x, (6/5)x, 122/5, -x, -(6/5)x, 122/5)` with `x = √(488/9)` satisfies `coupledLorenzField classicalSigma classicalRho classicalBeta 1 1 X* = 0` with `X* 0 ≠ X* 3` and `X* ∉ syncManifold`.
- **Amended theorem** (`Papers.arxiv_2609_23276.eq_synchronous_equilibrium_iff` in [`System.lean`](Papers/arxiv_2609_23276/System.lean)):
  For `σ ≠ 0`, `0 < β`, and `1 ≤ ρ`, restricting to the synchronization manifold `X ∈ syncManifold` yields the exact classification `coupledLorenzField σ ρ β α₁ α₂ X = 0 ↔ X = eqE0 ∨ X = eqEplus ρ β ∨ X = eqEminus ρ β`.

---

### 3. Identity-Weight `P = I` Formulas and `γ > 15.1` Threshold (Section 3.2)

- **Location**: `Revised_manuscript_Unmarked_R2.tex`, Section 3.2 (lines 589–674).
- **Manuscript statements**:
  1. Line 593 writes `Δ₂ = 4 (σ + γ) / (1 + γ) - [σ + (ρ - z₂)]²` for `P = I`.
  2. Line 663 expands `1444(γ + 8/3) + 784(1 + γ) < 4(10 + γ)(1 + γ)(γ + 8/3)` (line 658) into `4γ³ + 54.67γ² - 2070.67γ - 2114.67 > 0` and extracts the threshold `γ > 15.1` (lines 667, 674) under the attractor bounds `z₂ ∈ [0, 48]` and `y₂ ∈ [-28, 28]`.
- **Discrepancies**:
  1. In line 593, the first term in `Δ₂` for `P = I` is a product `4(σ + γ)(1 + γ)` rather than a quotient (`sylvesterDelta2_one` in [`Synchronization.lean`](Papers/arxiv_2609_23276/Synchronization.lean)).
  2. In line 663, expanding `4(10 + γ)(1 + γ)(γ + 8/3) - 1444(γ + 8/3) - 784(1 + γ)` gives exact rational coefficients `4γ³ + (164/3)γ² - (6212/3)γ - 4528` (`sylvesterDelta3_classical_worstCase_eq`): the constant term is `-4528`, not `-2114.67`, shifting the positive root from `≈ 15.1` to `≈ 18.198`.
  3. Consequently, for `P = I`, the condition `γ > 15.1` does not guarantee `Δ₃ < 0` or negative definiteness of `Qᵀ + Q` over the box `z₂ ∈ [0, 48]`, `y₂ ∈ [-28, 28]`.
- **Compiling Lean counterexample** (`Papers.arxiv_2609_23276.not_posDef_neg_identity_errorMatrix_at_16` in [`Synchronization.lean`](Papers/arxiv_2609_23276/Synchronization.lean)):
  At classical Lorenz parameters with `γ = 16 > 15.1`, `x₁ = 0`, `y₂ = 28 ∈ [-28, 28]`, and `z₂ = 0 ∈ [0, 48]`:
  - `sylvesterDelta3 1 1 1 classicalSigma classicalRho classicalBeta 16 0 28 0 = 14560 > 0` (`sylvesterDelta3_classical_at_16`),
  - `![68, 76, 51] ⬝ᵥ (Qᵀ + Q) *ᵥ ![68, 76, 51] = 53040 > 0`,
  - `![1, 1, 1] ⬝ᵥ (Qᵀ + Q) *ᵥ ![1, 1, 1] = 26 / 3 > 0`, and
  - `¬ (-(Qᵀ + Q)).PosDef`.
- **Amended theorems** (in [`Synchronization.lean`](Papers/arxiv_2609_23276/Synchronization.lean)):
  1. **Strengthened threshold for `P = I`** (`coupledLorenz_sync_identity_of_ge`): keeping `P = I`, Sylvester's criterion holds uniformly with exponential margin whenever `18.2 ≤ α₁ + α₂` (`sylvester_identity_classical_of_ge`), proving exponential synchronization on `z₂ ∈ [0, 48]`, `|y₂| ≤ 28`.
  2. **Diagonal weight preserving `α₁ + α₂ > 15.1`** (`weightedLyapunov_quad_coercive`, `coupledLorenz_complete_sync`): choosing `P = diag(1, 1/4, 1/4)` eliminates the `x₁` cross-term and yields uniform quadratic coercivity with decay rate `exp(-2t)` on `V(e(t))` for all `15.1 < α₁ + α₂` over `z₂ ∈ [0, 48]`, `|y₂| ≤ 28`, restoring the manuscript's `α₁ + α₂ > 15.1` synchronization criterion and instantiated on `(α₁, α₂) = (12, 6)` in `coupledLorenz_sync_witness_section5`.

## Source & Attribution

- **Title**: *A Novel Hyperchaotic System Derived from Asymmetric Bidirectional Coupling of Two Lorenz Oscillators: Synchronization Analysis and Cryptographic Applications*
- **Author(s)**: Mimoun Hamdi, Mohamed Karim Hamdani, Kamel Abboudi
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2609.23276 (`arXiv:2609.23276v1`); arXiv math.DS (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized under standard Lean axioms**:
  - The 6D asymmetrically coupled Lorenz vector field (Eq. (8)), decoupled/symmetric reductions, and invariance of the synchronization manifold.
  - Phase-space divergence, a counterexample showing negative divergence alone does not trap all trajectories, and a repaired global compact-trapping and forward-existence theorem for nonnegative couplings `0 ≤ α₁, α₂`.
  - Equilibrium classification on the synchronization manifold (`E₀`, `E₊`, `E₋`), non-synchronous equilibrium counterexamples for both asymmetric and symmetric couplings, exact coordinate Jacobians, and local exponential stability under the Hurwitz condition (with concrete Hurwitz witnesses).
  - Error dynamical system, diagonal quadratic Lyapunov function, exact leading principal minors and Sylvester equivalence, identity-weight `P = I` analysis (`γ ≥ 18.2`), counterexamples at `γ = 16 > 15.1` for `P = I`, and the weighted complete synchronization theorem for `α₁ + α₂ > 15.1` using `P = diag(1, 1/4, 1/4)`, instantiated on an explicit non-synchronized trajectory at `(α₁, α₂) = (12, 6)`.
  - Cited quadratic Lyapunov synchronization theorems from Section 1 (Khan–Singh and Yu–Zuo–Zhu–Zhang) and exact verification of the Section 4.3 Lyapunov spectrum sum (`-30.8312`), Kaplan–Yorke index (`k = 4`), and Kaplan–Yorke dimension (`4 + 5477/151399 ≈ 4.0362`).
- **Explicit boundary / outside scope**:
  - Following Section 3.2 of the manuscript, the complete-synchronization theorems (`coupledLorenz_complete_sync` and `coupledLorenz_sync_identity_of_ge`) take the empirical attractor box bounds `z₂(t) ∈ [0, 48]` and `|y₂(t)| ≤ 28` as explicit hypotheses.
  - Numerical simulation figures and experiments—Matlab `eig()` sweeps (Section 2.2), fourth-order Runge–Kutta Lyapunov-spectrum region plots (Section 2.3), bifurcation diagrams (Section 2.4), synchronization-time plots (Section 6), and Section 5 image encryption/histogram metrics—are not formalized.

## Section-to-Module Mapping

| Manuscript Section | Topic | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1 (Theorems 1.1–1.2, Khan–Singh & Yu–Zuo–Zhu–Zhang) | Quadratic & generalized synchronization | [`Metrics.lean`](Papers/arxiv_2609_23276/Metrics.lean) | `khanSingh_quadraticLyapunov_sync`, `yzzz2022_generalized_sync`, `yzzz2022_generalized_sync_of_eigenvalues_neg` |
| Section 1 (Eq. (8)) | 6D coupled Lorenz vector field & symmetries | [`System.lean`](Papers/arxiv_2609_23276/System.lean) | `lorenzField`, `coupledLorenzField`, `syncManifold`, `coupledLorenzField_decoupled`, `coupledLorenzField_swapState_symm` |
| Section 2.1 | Divergence, unbounded counterexample & trapping | [`System.lean`](Papers/arxiv_2609_23276/System.lean) | `divergence_coupledLorenzField`, `exists_unbounded_solution_of_neg_divergence_classical`, `existsUnique_globalForward_coupledLorenz_of_nonneg` |
| Section 2.2 | Equilibria, non-sync examples & Jacobians | [`System.lean`](Papers/arxiv_2609_23276/System.lean) | `eqE0`, `eqEplus`, `eqEminus`, `exists_nonsync_equilibrium_asymmetric`, `exists_nonsync_equilibrium_symmetric`, `eq_synchronous_equilibrium_iff`, `jacobianE0`, `jacobianEpm`, `exists_ball_localExpDecay_eqE0_of_isHurwitzStable` |
| Section 3.1 | Error dynamics `ė = Q e` | [`Synchronization.lean`](Papers/arxiv_2609_23276/Synchronization.lean) | `syncError`, `errorMatrix`, `hasDerivWithinAt_syncError` |
| Section 3.2 | Diagonal Lyapunov & Sylvester's criterion | [`Synchronization.lean`](Papers/arxiv_2609_23276/Synchronization.lean) | `diagMatrix3`, `diagLyapunov`, `sylvesterDelta1`, `sylvesterDelta2`, `sylvesterDelta3`, `isPosDef_neg_symmErrorMatrix_iff_sylvester`, `coupledLorenz_sync_of_sylvester_margin` |
| Section 3.2 (`P = I` & `α₁ + α₂ > 15.1`) | Identity-weight counterexample & weighted sync | [`Synchronization.lean`](Papers/arxiv_2609_23276/Synchronization.lean) | `not_posDef_neg_identity_errorMatrix_at_16`, `coupledLorenz_sync_identity_of_ge`, `weightedLyapunov_quad_coercive`, `coupledLorenz_complete_sync` |
| Section 4.3.1–4.3.2 | Lyapunov spectrum sum & Kaplan–Yorke dimension | [`Metrics.lean`](Papers/arxiv_2609_23276/Metrics.lean) | `kaplanYorkeDim`, `section4Spectrum`, `sum_section4Spectrum_eq`, `isKaplanYorkeIndex_section4Spectrum`, `kaplanYorkeDim_section4Spectrum_eq`, `kaplanYorkeDim_section4Spectrum_approx` |
| Section 5 (`(α₁, α₂) = (12, 6)`) | Concrete synchronized trajectory witness | [`Synchronization.lean`](Papers/arxiv_2609_23276/Synchronization.lean) | `section5WitnessTrajectory`, `coupledLorenz_sync_witness_section5` |
