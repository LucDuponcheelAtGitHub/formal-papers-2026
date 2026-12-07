# Projections for handling uncertainties and enabling domain truncation in diffuse optical tomography

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Aada Hakula, Pauliina Hirvi, Nuutti Hyvönen, Altti Jääskeläinen, and
Ville Kolehmainen, *Projections for handling uncertainties and enabling domain truncation in
diffuse optical tomography* (`arXiv:2604.26548v1`).

## Formalization Notes

All references below are to the compiled manuscript `arXiv:2604.26548v1`
(`projection_manuscript_AH_NH_AJ.tex`).

### 1. Ungrounded Coupling Jacobian Rank (Section 2.3 and Section 3.1, Eq. (3.1))

- **Source statement**: In Section 2.3, the coupling Jacobian
  $J_c \in \mathbb{R}^{2m \times 2l}$ is formed with respect to all $l = |S| + |D|$ source and
  detector coupling coefficients, and Section 3.1 (Eq. (3.1)) forms
  $P = I - J_c (J_c^\top J_c)^{-1} J_c^\top$ assuming $J_c$ has full column rank.
- **Note**: Because every source–detector pair $k$ involves one source $s_k \in S$ and one
  detector $d_k \in D$, each row of the incidence matrix $M_c \in \{0, 1\}^{m \times (|S| + |D|)}$
  has entry $1$ in column $s_k$ and entry $1$ in column $d_k$. Consequently, whenever $S \oplus D$
  is nonempty, the bipartite gauge vector $g = (+1_S, -1_D) \in \mathbb{R}^{|S| + |D|}$ satisfies
  $M_c g = 0$, so both $(g, 0)$ and $(0, g)$ lie in $\ker(J_c)$ and $J_c^\top J_c$ is singular.
- **Lean formalization (`Papers/arxiv_2604_26548/Coupling.lean`)**:
  - Unconditional kernel and singularity of ungrounded $J_c$:
    `optodeIncidence_mulVec_bipartiteGaugeVec`, `couplingJacobian_mulVec_gauge_left`,
    `couplingJacobian_mulVec_gauge_right`, `not_injective_couplingJacobian_mulVec`,
    `not_isUnit_transpose_mul_couplingJacobian`, and the concrete 2-source, 2-detector, 3-pair
    witness `witness_ungrounded_singular`.
  - Adjusted formulation by fixing one reference optode ($2(l - 1)$ free parameters):
    `groundedOptodeIncidence`, `groundedCouplingJacobian`,
    `injective_groundedCouplingJacobian_mulVec_iff`, and `witness_grounded_full_column_rank`.

### 2. Projected Noise Pseudoinverse in the Projected Posterior (Section 4, Eqs. (4.6)–(4.8))

- **Source statement**: For $PY = PJX + PE$ with $X \sim \mathcal{N}(0, \Gamma_x)$,
  $E \sim \mathcal{N}(0, \Gamma_e)$, and an orthogonal projection $P$, Eqs. (4.6)–(4.8) replace
  $(P \Gamma_e P^\top)^\dagger$ in the likelihood exponent by $P^\top \Gamma_e^{-1} P$, obtaining
  posterior mean and covariance $\widehat{x}_{\mathrm{post}, P}$ and $\Gamma_{\mathrm{post}, P}$.
- **Note**: For a symmetric idempotent matrix $P$ and positive-definite $\Gamma_e$, the
  Moore–Penrose pseudoinverse $(P \Gamma_e P^\top)^\dagger$ equals $P^\top \Gamma_e^{-1} P$ when
  $P$ commutes with $\Gamma_e$ (`Commute Proj Γe`), which holds in the paper's numerical setup
  when $\Gamma_e = \mathrm{diag}(\gamma_{\ln A}^2 I, \gamma_\varphi^2 I)$ and $P$ respects the
  amplitude/phase block structure. When $P \Gamma_e \neq \Gamma_e P$, $(P \Gamma_e P^\top)^\dagger$
  and $P^\top \Gamma_e^{-1} P$ disagree even on $\mathcal{R}(P)$, and the exact regular conditional
  distribution of $X \mid PY$ uses $(P (J \Gamma_x J^\top + \Gamma_e) P^\top)^\dagger$.
- **Lean formalization (`Papers/arxiv_2604_26548/Bayesian.lean`)**:
  - Exact conditional distribution of $X \mid PY$: `exactProjPosteriorMean`,
    `exactProjPosteriorCov`, and `condDistrib_projected_linearGaussian`.
  - Sharp commutation equivalence (`Commute Proj Γe`):
    `covariancePseudoInverse_proj_mul_mul_transpose`,
    `projPosteriorCov_eq_exactProjPosteriorCov_of_commute`,
    `projPosteriorMean_eq_exactProjPosteriorMean_of_commute`,
    `condDistrib_projected_linearGaussian_of_commute`, and specializations `commute_smul_one`
    and `commute_fromBlocks_diag_scalar`.
  - Compiling counterexample on $m = \mathrm{Fin}\,1 \oplus \mathrm{Fin}\,1$,
    $\Gamma_e = \mathrm{diag}(1, 100)$, $P = \frac{1}{2}\begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$:
    `exists_noncommuting_projection_counterexample`.

### 3. Loewner Covariance Monotonicity for Approximate Projected Posterior Covariance (Section 4, Remark 1)

- **Source statement**: Remark 1 states that $\Gamma_{\mathrm{post}, P} \ge \Gamma_{\mathrm{post}}$
  in the positive-semidefinite (Loewner) order follows from Eqs. (4.4) and (4.8).
- **Note**: In the Loewner order, $\Gamma_{\mathrm{post}} \le \Gamma_{\mathrm{post}, P}^{\mathrm{exact}}$
  holds unconditionally for the exact conditional covariance `exactProjPosteriorCov`, and
  $\Gamma_{\mathrm{post}} \le \Gamma_{\mathrm{post}, P}$ holds for the paper's `projPosteriorCov`
  whenever $P \Gamma_e = \Gamma_e P$. Without commutation, `projPosteriorCov` can violate
  $\Gamma_{\mathrm{post}} \le \Gamma_{\mathrm{post}, P}$.
- **Lean formalization (`Papers/arxiv_2604_26548/Bayesian.lean`)**:
  - Unconditional Loewner bound for the exact conditional covariance:
    `posteriorCov_le_exactProjPosteriorCov`.
  - Repaired Loewner bound for `projPosteriorCov` under `Commute Proj Γe`:
    `posteriorCov_le_projPosteriorCov_of_commute` (and isotropic / two-block corollaries
    `projPosteriorCov_eq_and_posteriorCov_le_of_isotropic`,
    `projPosteriorCov_eq_and_posteriorCov_le_of_twoBlock`).
  - Compiling counterexample (`100 / 101` vs. `400 / 501`):
    `exists_noncommuting_projection_counterexample`.

## Source & Attribution

- **Title**: *Projections for handling uncertainties and enabling domain truncation in diffuse optical tomography*
- **Author(s)**: Aada Hakula, Pauliina Hirvi, Nuutti Hyvönen, Altti Jääskeläinen, Ville Kolehmainen
- **Copyright**: Copyright © 2026 Aada Hakula, Pauliina Hirvi, Nuutti Hyvönen, Altti Jääskeläinen, Ville Kolehmainen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.26548 (`arXiv:2604.26548v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized mathematical definitions, identities, probabilistic conditioning theorems, spectral
bounds, and counterexamples are proved in Lean 4 under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with every declaration scoped inside
`namespace Papers.arxiv_2604_26548`.

Sections 2–5 and the mathematical structures of Section 6 (tissue optical parameters, optode
separation admissibility, 1% sensitivity field-of-view, squared-exponential Gaussian spatial prior
covariances, sparse truncation, two-block diagonal measurement noise covariance, and $L^2$
reconstruction error) are formalized in full generality, accompanied by concrete finite-dimensional
witnesses and counterexamples. Large-scale GPU Monte Carlo photon transport runs on the voxelized
neonatal head anatomy in Section 6 are represented by their exact mathematical formulas and
finite-dimensional witnesses rather than executing external Monte Carlo simulations.

## Module Structure

| Paper Section | Lean Module | Mathematical Content |
|:--- |:--- |:--- |
| Overview | `Papers/arxiv_2604_26548.lean` | Umbrella module re-exporting all paper sections |
| Sections 2.1–2.2 | `Papers/arxiv_2604_26548/MonteCarlo.lean` | Optical coefficient space $L^\infty_+(\Omega)$, tissue segmentations, microscopic Beer–Lambert weights, frequency-domain intensities, log-amplitude and `atan2` phase, replay sensitivities, and ROI/RONI partitioned linear model |
| Section 2.3 & 3.1 | `Papers/arxiv_2604_26548/Coupling.lean` | Complex optode coupling factors, logarithmic/phase additivity, $\{0, 1\}$ coupling Jacobian $J_c$, bipartite gauge kernel of ungrounded $J_c$, and reference-optode gauge fixing |
| Section 3 | `Papers/arxiv_2604_26548/Projections.lean` | Orthogonal-complement projection matrices (`gramComplProj`, `pinvComplProj`), singular-value vs. Gram-eigenvalue correspondence, principal eigen-subspace projections, Courant–Fischer residual variance bounds, inaccurate forward-operator projections, and combined projections |
| Section 4 | `Papers/arxiv_2604_26548/Bayesian.lean` | Unprojected and projected linear-Gaussian Bayesian inversion, completion of the square, Woodbury equivalences, conditional Gaussian laws, Loewner covariance monotonicity, commutation repairs (`Commute Proj Γe`), and non-commuting counterexamples |
| Sections 5–6 | `Papers/arxiv_2604_26548/Covariance.lean` | Neonatal tissue optical parameter tables, optode pair admissibility and 1% FOV, squared-exponential Gaussian prior covariance (positive definiteness via Bochner's representation), sparse threshold truncation and loss-of-definiteness counterexamples, diagonal noise covariance, and $L^2$ reconstruction error |

## Formalization Context

Three mathematical subtleties in `arXiv:2604.26548v1` are documented with compiling Lean proofs
and concrete counterexamples in `## Formalization Notes`:

1. **Ungrounded coupling Jacobian rank (Section 2.3 / Section 3.1, Eq. (3.1))**: Including all
   $l = |S| + |D|$ optodes without fixing a reference optode gauge produces a nontrivial bipartite
   kernel $(+1_S, -1_D) \in \ker(J_c)$ whenever $S \oplus D \neq \emptyset$, so $J_c^\top J_c$ is
   singular; omitting one reference optode restores full column rank.
2. **Projected noise pseudoinverse (Section 4, Eqs. (4.6)–(4.8))**:
   Replacing $(P \Gamma_e P^\top)^\dagger$ by $P^\top \Gamma_e^{-1} P$ in the projected posterior
   density holds when $P$ commutes with $\Gamma_e$ (such as the two-block diagonal noise covariance
   with block-diagonal projections in Section 5.4), whereas the exact conditional distribution of
   $X \mid PY$ uses $(P (J \Gamma_x J^\top + \Gamma_e) P^\top)^\dagger$.
3. **Loewner covariance inequality (Section 4, Remark 1)**:
   $\Gamma_{\mathrm{post}} \le \Gamma_{\mathrm{post}, P}$ holds unconditionally for the exact
   conditional covariance `exactProjPosteriorCov` and under $P\Gamma_e = \Gamma_e P$ for
   `projPosteriorCov`, but fails for `projPosteriorCov` on non-commuting $(\Gamma_e, P)$.
