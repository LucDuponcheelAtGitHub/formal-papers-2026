module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Flin, "Stationary Distribution of
   Brownian Motion in the Half-Plane with Two-sided Reflections", arXiv:2604.27951,
   https://arxiv.org/abs/2604.27951. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27951.Model
public import Papers.arxiv_2604_27951.Cb2TestFun
public import Papers.arxiv_2604_27951.BoundaryValueProblem
public import Papers.arxiv_2604_27951.IndexCorrection
public import Papers.arxiv_2604_27951.BreveHolder
public import Papers.arxiv_2604_27951.SokhotskiPlemelj
public import Papers.arxiv_2604_27951.LogGTildeHolder
public import Papers.arxiv_2604_27951.BvpUniqueness
public import Papers.arxiv_2604_27951.LaplaceFormula
public import Papers.arxiv_2604_27951.SymmetricCase
public import Papers.arxiv_2604_27951.SymmetricDensityLaplace
public import Papers.arxiv_2604_27951.SymmetricBarWitness
public import Papers.arxiv_2604_27951.OriginAsymptotics
public import Papers.arxiv_2604_27951.AdnBarSystem
public import Papers.arxiv_2604_27951.OriginSpatialAsymptotics
public import Papers.arxiv_2604_27951.TailAsymptotics
public import Papers.arxiv_2604_27951.TailSpatialAsymptotics

/-!
# Stationary Distribution of Brownian Motion in the Half-Plane with Two-Sided Reflections

Top-level entry module exporting the Lean 4 formalization of Jules Flin,
*Stationary Distribution of Brownian Motion in the Half-Plane with Two-sided Reflections*
(`arXiv:2604.27951`), verified unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero custom axioms or megatheorems (building on proved
`Mathlib`, `TauCeti`, and `PaperLib` theorems).

## Module overview

* `Papers.arxiv_2604_27951.Model`: geometric domains $\mathbb{H}_+$ and $\mathbb{R}_\pm$,
  reflection angles $\delta_\pm$, Varadhan--Williams parameter $\alpha$, positive recurrence
  criterion, vertical-coordinate reflection identity, and the unique upper-half-plane-preserving
  whitening transformation (with source erratum repair in `README.md#formalization-notes`).
* `Papers.arxiv_2604_27951.Cb2TestFun`: $C_b^2(\mathbb{H}_+)$ test function class `IsCb2TestFun`
  for the Basic Adjoint Relationship, closure lemmas for bounded exponentials, compactly supported
  $C^2$ bumps, and horizontal reflections, and Clairaut partial-derivative identities.
* `Papers.arxiv_2604_27951.BoundaryValueProblem`: diffusion and boundary polynomials
  $K(x, y)$ and $k_\pm(x, y)$, $C_b^2(\mathbb{H}_+)$ Basic Adjoint Relationship (BAR) functional
  equation, boundary-density relation $\pi_\pm(u) = \frac{1}{2}\pi(u, 0)$ a.e. (`Corollary 2.3`),
  discontinuous Riemann boundary value problem $\varphi_+(t) = G(t)\varphi_-(t)$, and geometric
  properties of $G(\mathbb{R})$.
* `Papers.arxiv_2604_27951.IndexCorrection`: winding index $\mathrm{Ind}(G) = 1 - \alpha$,
  index-reduced coefficient $\widetilde{G}(t)$, continuous branch $\log \widetilde{G}(t)$,
  continuous Riemann boundary value problem $\psi_+(t) = \widetilde{G}(t)\psi_-(t)$, and
  sublinear growth of $\psi_\pm$.
* `Papers.arxiv_2604_27951.BreveHolder`: $\breve{\mathcal{H}}$-Hölder space on $\mathbb{R}$,
  limit existence at infinity, and counterexample to literal disjoint-domain Definition 3.1.
* `Papers.arxiv_2604_27951.SokhotskiPlemelj`: Cauchy transform, Cauchy principal value,
  Sokhotski--Plemelj boundary jump formulas, holomorphicity off $\mathbb{R}$, and growth bounds.
* `Papers.arxiv_2604_27951.LogGTildeHolder`: proof that $\log \widetilde{G}$ belongs to
  $\breve{\mathcal{H}}(\mathbb{R})$.
* `Papers.arxiv_2604_27951.BvpUniqueness`: canonical Cauchy-integral solution $\psi_0$,
  unrestricted half-plane boundary traces, and uniqueness up to a multiplicative constant
  (`Proposition prop:bvp_sol`).
* `Papers.arxiv_2604_27951.LaplaceFormula`: normalization linear system for
  $\boldsymbol{\pi}_\pm(\mathbb{R})$ and explicit integral representations for $\phi_\pm(x)$ and
  $\phi(x, y)$ (`Theorem thm:laplace`).
* `Papers.arxiv_2604_27951.SymmetricCase`: explicit stationary density and closed-form
  Laplace transform in the symmetric case $r_+ = -r_-$.
* `Papers.arxiv_2604_27951.SymmetricDensityLaplace`: direct bivariate and lateral Laplace
  transform evaluation for `symmetricStationaryMeasure` and `symmetricLateralMeasurePos`/`Neg`,
  matching `symmetricClosedFormLaplace` and proving stationary BAR measure uniqueness
  (`Proposition prop:ex`).
* `Papers.arxiv_2604_27951.SymmetricBarWitness`: non-vacuity proof that the explicit symmetric
  stationary triple `(symmetricStationaryMeasure, symmetricLateralMeasurePos,
  symmetricLateralMeasureNeg)` satisfies `IsBasicAdjointMeasureTriple (-1) 1 0 (-1)` for all
  $C_b^2(\mathbb{H}_+)$ test functions.
* `Papers.arxiv_2604_27951.OriginAsymptotics`: small-time/large-frequency Laplace scaling,
  Agmon--Douglis--Nirenberg elliptic boundary-value system definitions, and 1D polar angular ODE
  characterization.
* `Papers.arxiv_2604_27951.AdnBarSystem`: smooth polynomial bump integration-by-parts derivation
  of `SatisfiesAdnEllipticSystem` from `IsBasicAdjointMeasureTriple` and Corollary 2.3
  (`Remark rem:ADN`).
* `Papers.arxiv_2604_27951.OriginSpatialAsymptotics`: spatial radial origin asymptotics
  $\pi(r\cos\theta, r\sin\theta) \asymp \sin(\delta_+ - \alpha\theta) r^{-\alpha}$ (`Theorem 4.1`)
  and explicit symmetric origin check.
* `Papers.arxiv_2604_27951.TailAsymptotics`: critical reflection slopes $r_\pm^\star$,
  holomorphic meromorphic continuation of `lateralLaplacePos πPos` across $\mathrm{Re}(x) = 0$, and
  subcritical ($\kappa = 3/2$), critical ($\kappa = 1/2$), and supercritical ($\kappa = 0$)
  singular expansions.
* `Papers.arxiv_2604_27951.TailSpatialAsymptotics`: sectorial Hankel decay and singular bounds,
  positive-axis spatial tail asymptotics $\pi_+(u) \asymp u^{-\kappa}\exp(-\gamma u)$ as
  $u \to +\infty$, and symmetric negative-axis spatial tail asymptotics $\pi_-(u) \asymp
  (-u)^{-\kappa_-}\exp(\gamma_- u)$ as $u \to -\infty$ (`Theorem 4.4`).
-/

@[expose] public section

namespace Papers.arxiv_2604_27951

end Papers.arxiv_2604_27951
