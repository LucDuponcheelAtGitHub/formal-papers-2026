# Trajectory Manifolds for Nonlinear Data-Enabled Predictive Control — Part I

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Title:** *Trajectory Manifolds for Nonlinear Data-Enabled Predictive Control — Part I: Existence, Smoothness, and Intrinsic Dimension*
- **Author:** Arda Bayer
- **Source:** `arXiv:2609.19079` (September 30, 2026), `part1.tex`
- **Modules:** [`Papers/arxiv_2609_19079/`](Papers/arxiv_2609_19079/) (`Papers.arxiv_2609_19079.*`)

## Formalization Notes

Source: Arda Bayer, *Trajectory Manifolds for Nonlinear Data-Enabled Predictive Control — Part I:
Existence, Smoothness, and Intrinsic Dimension* (`arXiv:2609.19079`, September 30, 2026),
`part1.tex`.

### 1. Missing nonemptiness hypothesis in Corollary 4.4

- **Source location:** `part1.tex`, lines 694–729 (`Corollary 4.4`).
- **Source statement:** Under the standing assumptions ($N \in \mathbb Z_{>0}$ from Section 2 and
  Assumption 3.1: $\mathcal O \subseteq \mathbb R^{n + m}$ open, $f : \mathcal O \to \mathbb R^n$ of
  class $C^r$ with $r \ge 1$), let $p \in \mathbb Z_{>0}$ and suppose there exist $C^1$ maps
  $E : \mathfrak B_N^+ \to \mathbb R^p$ and
  $D : \mathcal A \subseteq \mathbb R^p \to \mathbb R^{Nm + (N+1)n}$ with
  $E(\mathfrak B_N^+) \subseteq \mathcal A$ and $D \circ E = \mathrm{id}_{\mathfrak B_N^+}$.
  Then $p \ge n + Nm$.
- **Statement discrepancy:** The proof begins by fixing a point $\mathbf w \in \mathfrak B_N^+$,
  implicitly assuming $\mathfrak B_N^+ \neq \emptyset$. Under the standing assumptions alone,
  however, $\mathfrak B_N^+$ can be empty for any horizon $N \ge 2$ even when $\mathcal O$ is
  nonempty, open, and connected: whenever $f(\mathcal O) \times \mathbb R^m$ is disjoint from
  $\mathcal O$, no $1$-step transition $(x_0, u_0) \in \mathcal O$ can produce an admissible
  second-step pair $(x_1, u_1) = (f(x_0, u_0), u_1) \in \mathcal O$. In that case
  $\mathfrak B_N^+ = \emptyset$, so the identity $D \circ E = \mathrm{id}_{\mathfrak B_N^+}$ holds
  vacuously for $p = 1 > 0$, $\mathcal A = \mathbb R^1$, and constant $C^\infty$ maps
  $E \equiv 0$, $D \equiv 0$, regardless of the value of $n + Nm$.
  Once $\mathfrak B_N^+ \neq \emptyset$, the lower bound $p \ge n + Nm$ holds both by the
  differential chain-rule argument for $C^1$ maps on an arbitrary subset $\mathcal A \subseteq \mathbb R^p$
  and more generally for merely continuous maps $E, D$ on arbitrary $\mathcal A \subseteq \mathbb R^p$
  by topological invariance of domain.
- **Formal counterexample:** `Papers.arxiv_2609_19079.exists_counterexample_latent_lower_bound_empty` in
  [`PredictiveCoordinates.lean`](Papers/arxiv_2609_19079/PredictiveCoordinates.lean) takes $n = 2$, $m = 1$, $N = 2 > 0$,
  $p = 1 > 0$, $\mathcal O = B(0, 1) \subseteq \mathbb R^3$ (open and nonempty), $f(x, u) = (2, 0)$
  (globally $C^\infty$), $\mathcal A = \mathbb R^1$, $E \equiv 0$, and $D \equiv 0$, verifying
  $\mathfrak B_2^+ = \emptyset$ and $n + Nm = 4 > 1 = p$.
- **Amended statements:**
  1. `Papers.arxiv_2609_19079.latent_dim_le_of_continuous_reconstruction` adds
     `(augmentedBehavior f 𝒪 N).Nonempty`, proving `n + N * m ≤ p` for merely continuous $E, D$
     and arbitrary $\mathcal A \subseteq \mathbb R^p$ via invariance of domain.
  2. `Papers.arxiv_2609_19079.latent_dim_le_of_contMDiff_reconstruction` and
     `Papers.arxiv_2609_19079.latent_dim_le_of_contDiffOn_reconstruction` add
     `(augmentedBehavior f 𝒪 N).Nonempty`, formalizing the paper's $C^1$ differential chain-rule
     proof on $T_{\mathbf w}\mathfrak B_N^+$ for an arbitrary latent subset $\mathcal A \subseteq \mathbb R^p$
     (`ContDiffOn ℝ 1 D 𝒜`, without assuming $\mathcal A$ is open).

## Source & Attribution

- **Title**: *Trajectory Manifolds for Nonlinear Data-Enabled Predictive Control — Part I: Existence, Smoothness, and Intrinsic Dimension*
- **Author(s)**: Arda Bayer
- **Copyright**: Copyright © 2026 Arda Bayer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.19079 (`arXiv:2609.19079v2`, September 30, 2026); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, assumptions, lemmas, theorems, corollaries, and
geometric remarks in Sections 2–8 of `part1.tex`, together with a concrete nonlinear inverted
pendulum witness, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

One statement discrepancy is present in the source manuscript: Corollary 4.4
(`part1.tex:694-729`, Section 4.3) omits the hypothesis that the finite-horizon
behavior $\mathfrak B_N^+$ is nonempty. An explicit counterexample when
$\mathfrak B_N^+ = \emptyset$ (with $\mathcal O$ open and nonempty, $C^\infty$ dynamics,
$N = 2 > 0$, $p = 1 > 0$, and $n + Nm = 4$) and sharp amended theorems assuming
`(augmentedBehavior f 𝒪 N).Nonempty` are proved in `PredictiveCoordinates.lean` and documented in
`## Formalization Notes`. In Corollary 4.1 (`part1.tex:636-655`, Section 4.1), the source
hypothesizes nonemptiness of $\mathcal U_N(\bar x)$, which is unnecessary for openness and the
$Nm$-dimensional embedded submanifold conclusion; both are proved unconditionally.

## Section-to-Module Mapping

| Source section / item | Subject | Lean module | Main declarations |
|:--- |:--- |:--- |:--- |
| §2 (Definition 2.1, Eq. (6)) | Stacked signal coordinates and infinite-/finite-horizon behaviors `𝔅`, `𝔅_N^+` | `Behavior.lean` | `blockSeqEquiv`, `stateInputEquiv`, `behaviorSplitEquiv`, `infiniteBehavior`, `augmentedBehavior`, `restrictBehavior_mem_augmentedBehavior` |
| §3.1–3.2 (Assumption 3.1, Lemma 3.2) | Admissible stages `𝒜_k`, open rollout domain `𝒟_N`, `C^r` rollout states `x_k` | `Behavior.lean` | `rolloutState`, `admissibleStage`, `rolloutDomain`, `isOpen_rolloutDomain`, `contDiffOn_rolloutState`, `contDiffOn_rolloutMap`, `freeCoordProj_rolloutMap`, `image_rolloutMap_eq_augmentedBehavior` |
| §3.3 (Theorem 3.3) | `C^r` embedded submanifold of dimension `n + N * m` and global diffeomorphism `𝒟_N ≃ₘ^r 𝔅_N^+` | `TrajectoryManifold.lean` | `isEmbeddedSubmanifold_augmentedBehavior`, `injective_fderiv_rolloutMap`, `isEmbedding_rolloutMap_opens`, `isSmoothEmbedding_rolloutMap`, `exists_inducedManifold_rolloutDiffeo` |
| §3.4 (Eq. (20), Eq. (22)) | Constraint map `Γ_N`, nonsingular future-state Jacobian, regular-level-set derivation | `TrajectoryManifold.lean` | `constraintDomain`, `constraintMap`, `augmentedBehavior_eq_constraintPreimage`, `futureStateJacobian_bijective`, `isRegularValue_constraintMap_zero`, `isEmbeddedSubmanifold_augmentedBehavior_of_regularValue` |
| §3.5 (Corollary 3.6) | Tangent space `T_w 𝔅_N^+ = linearizedBehavior = im DΦ_N(q) = ker DΓ_N(w)` and normal space `im DΓ_N(w)^⊤` | `TangentSpace.lean` | `linStateMat`, `linInputMat`, `linearizedBehavior`, `submanifoldTangentSubspace_augmentedBehavior_eq_linearizedBehavior`, `orthogonal_submanifoldTangentSubspace_augmentedBehavior_eq_range_adjoint`, `finrank_orthogonal_submanifoldTangentSubspace_augmentedBehavior` |
| §4.1 (Corollary 4.1) | Fixed-initial-state slice `𝔅_N^+(x̄)` of dimension `N * m` and `δx₀ = 0` tangent slice | `PredictiveCoordinates.lean` | `fixedStateBehavior`, `fixedStateInputDomain`, `isOpen_fixedStateInputDomain`, `isEmbeddedSubmanifold_fixedStateBehavior`, `exists_inducedManifold_fixedStateDiffeo`, `mem_submanifoldTangentSubspace_fixedStateBehavior_iff` |
| §4.2 (Corollary 4.3) | Canonical exact encoder `E_⋆` and decoder `D_⋆` | `PredictiveCoordinates.lean` | `canonicalEncoder_canonicalDecoder`, `canonicalDecoder_canonicalEncoder` |
| §4.3 (Corollary 4.4) | Latent-dimension lower bound (`p ≥ n + Nm`) + nonemptiness counterexample & repairs | `PredictiveCoordinates.lean` | `exists_counterexample_latent_lower_bound_empty`, `latent_dim_le_of_continuous_reconstruction`, `latent_dim_le_of_contMDiff_reconstruction`, `latent_dim_le_of_contDiffOn_reconstruction` |
| §5 (Eq. (33)) | Linear time-invariant specialization `x_{k+1} = A x_k + B u_k` | `PredictiveCoordinates.lean` | `ltiTransition`, `ltiRolloutStateLinear`, `ltiRolloutLinearMap`, `augmentedBehavior_ltiTransition_eq_range`, `finrank_range_ltiRolloutLinearMap`, `isEmbeddedSubmanifold_augmentedBehavior_lti` |
| §6 (Assumption 6.1, Lemma 6.2, Corollary 6.3, Remark 6.5) | ZOH sampled flow `S_Δ`, sampled manifold, global Lipschitz, RK4 & Euler integrators | `SampledSystems.lean` | `sampledDomain`, `sampledFlow`, `mem_sampledDomain_iff_exists_sol`, `isOpen_sampledDomain`, `contDiffOn_sampledFlow`, `isEmbeddedSubmanifold_augmentedBehavior_sampledFlow`, `rk4Transition`, `contDiffOn_rk4Transition`, `isEmbeddedSubmanifold_augmentedBehavior_rk4Transition` |
| §7 | Extrinsic second fundamental form `II_w`, symmetry, reparametrization invariance vs raw Hessians | `CurvatureAndExtensions.lean` | `behaviorSecondFundamentalForm`, `behaviorSecondFundamentalForm_eq_starProjection`, `behaviorSecondFundamentalForm_symm`, `behaviorSecondFundamentalForm_reparametrization_invariance`, `exists_reparametrization_hessian_ne_zero_of_lti` |
| §8 & Ack. | Input box interior & manifold-with-corners, process noise (`n + N(m + d_ξ)`), inverted pendulum | `CurvatureAndExtensions.lean` | `isEmbeddedSubmanifold_boxInteriorAugmentedBehavior`, `exists_manifoldWithCorners_boxAugmentedBehavior`, `isEmbeddedSubmanifold_noisyAugmentedBehavior`, `pendulumField`, `pendulum_sampled_joint_witness` |

## Verification

Build the package and verify the axiom footprint from the repository root:

```bash
lake build
lake exe runLinter --no-build Papers.arxiv_2609_19079.CurvatureAndExtensions
lake exe axioms --module Papers.arxiv_2609_19079.CurvatureAndExtensions
```
