module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dušan Božić, Anubhav Dwivedi, Mihailo R.
   Jovanović, "From oblique-wave forcing to streak reinforcement: A perturbation-based
   frequency-response framework", arXiv:2602.09137 (v3), https://arxiv.org/abs/2602.09137, DOI:
   https://doi.org/10.1103/sgrw-g148. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09137.ChannelOperators
public import Papers.arxiv_2602_09137.GalerkinModel
public import Papers.arxiv_2602_09137.HelmholtzDerivOps
public import Papers.arxiv_2602_09137.HigherOrderCascadeAndDns
public import Papers.arxiv_2602_09137.MeanFlowForcing
public import Papers.arxiv_2602_09137.ObliqueToStreakForcing
public import Papers.arxiv_2602_09137.ObliqueWaveSymmetry
public import Papers.arxiv_2602_09137.OrrSommerfeldCompleteness
public import Papers.arxiv_2602_09137.OrrSommerfeldSquire
public import Papers.arxiv_2602_09137.ParityOperatorAlgebra
public import Papers.arxiv_2602_09137.ParitySpaces
public import Papers.arxiv_2602_09137.PerturbationHierarchy
public import Papers.arxiv_2602_09137.PoiseuilleFreqResp
public import Papers.arxiv_2602_09137.PoiseuilleOperatorParity
public import Papers.arxiv_2602_09137.RootTestAndMeanForcing
public import Papers.arxiv_2602_09137.SecondaryStability
public import Papers.arxiv_2602_09137.SecondaryStabilityNS
public import Papers.arxiv_2602_09137.SpatialBoxAverage
public import Papers.arxiv_2602_09137.SpectralModes
public import Papers.arxiv_2602_09137.SquireBasisCompactness
public import Papers.arxiv_2602_09137.StreakOptimizationWitness
public import Papers.arxiv_2602_09137.Theorem1StreakScaling

/-!
# From Oblique-Wave Forcing to Streak Reinforcement (`arXiv:2602.09137v3`)

Lean 4 formalization of the analytical mathematical framework in:

> Dušan Božić, Anubhav Dwivedi, and Mihailo R. Jovanović,
> *"From oblique-wave forcing to streak reinforcement: A perturbation-based frequency-response
> framework"*, `arXiv:2602.09137v3` (DOI: `10.1103/sgrw-g148`, `CC BY 4.0`).

All formalizations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero custom axioms. Direct numerical simulations (DNS),
numerical singular-value decompositions, and numerical eigenvalue or growth-rate parameter sweeps
reported in the paper's figures and tables are outside the scope of this formalization.

## Module Structure

* `PerturbationHierarchy`: Poiseuille channel base flow, Navier–Stokes perturbation recursion
  (`eq.NS`–`eq.dnMN`), and Galilean moving-frame lift (`eq.dow`–`eq.NS-c`).
* `ParitySpaces`: Cross-sectional `L²`/`H¹₀`/`H²₀` helpers, wall-normal parity reflection
  `Π : f(y) ↦ f(-y)`, and the Orr–Sommerfeld energy inner product `⟨·, ·⟩_{OS}`.
* `SpectralModes`: Streamwise-constant Squire and Orr–Sommerfeld eigenmodes, root bracketing,
  interleaving, and energy orthonormality (`app.OS-Sq-modes`).
* `OrrSommerfeldSquire`: `(v, η)` state equivalence (`eq.ss-On`, `eq.NSveta`), `k_x = 0` reduction
  (`eq.ss-kx0-epsn`), and Appendix A Eq. `(A1)` errata counterexamples.
* `ChannelOperators`: Bounded inverses `squireInv`, `osInv`, lift-up coupling `poiseuilleLiftUp`,
  norm bounds, symmetry, and parity invariance.
* `ParityOperatorAlgebra`: Abstract parity involution `IsParityInvolution`, even/odd operator
  algebra (`app.ParityOp`), simple eigenmode/SVD parity, and `S⁻¹ C_p L⁻¹` selection.
* `HelmholtzDerivOps`: Isometric Sobolev derivative `h1ZeroDerivL`, weak `Δ_ξ⁻¹ ∂_y` operator
  `helmholtzDerivInvL`, Orr–Sommerfeld derivative `osDeriv1L`, and odd reflection parity.
* `SquireBasisCompactness`: Squire `L²(-1, 1; ℂ)` orthonormal `HilbertBasis`, `squireInv`
  diagonalization, and Rellich compactness of `H₀¹(-1, 1; ℂ) ↪ L²(-1, 1; ℂ)`.
* `HigherOrderCascadeAndDns`: Harmonic wavenumber-multiplier cascade (`app.terms-eval`) and
  Vandermonde DNS series extraction identities (`app.dns-higher-order`).
* `RootTestAndMeanForcing`: `n`-th root test and Shanks sequence acceleration (`app.nth-root-test`).
* `SpatialBoxAverage`: Real Fourier spatial fields and rectangular `(x, z)`-period box averaging
  (`app.mean-higher-order`).
* `MeanFlowForcing`: Combined two-mode `O(ε²)` mean-flow forcing, vanishing `u_{(0,0)}^{(2)}`
  self/cross-convection, and fourth-order `(0, 0)` mean-flow forcing (`app.mean-higher-order`,
  `eq.o4mean`).
* `ObliqueToStreakForcing`: Oblique-wave/streak velocity fields (`tab.ow-ss`, `eq.u-eps2`,
  `eq.psi-u-eps2`) and nonlinear streak forcing (`app.stream-const`).
* `Theorem1StreakScaling`: Theorem 1 streak scaling (`thm1`), Reynolds cascade factorization,
  `L²` bounds, and compact-operator SVD projection (`eq:proj1`).
* `StreakOptimizationWitness`: Appendix C optimization constraints, quartic homogeneity, and a
  divergence-free Poiseuille witness (`app.optim`).
* `ObliqueWaveSymmetry`: Frequency-response Galilean invariance (`eq.Hfr`, `eq.Hinf`), Appendix G
  `3 × 3` block-parity conjugation and universal `d_{ψ,2k_z}^{(2)}` antisymmetry, and Section 4.1
  alignment angle `cos θ` (Eq. `(30)`), `2 cos φ / σ₁` phase-shift scaling (`eq.u3app`,
  `eq.d4app` Eq. `(32)`), and missing-`1/σ₁` counterexample.
* `PoiseuilleOperatorParity`: Poiseuille `(v, η)` state-space operator parity intertwining and
  `WithLp 2 (Fin 3 → H)` block-parity Hilbert adjoints (`App. G`, Eqs. `(G2)`–`(G4)`).
* `PoiseuilleFreqResp`: Bounded `3 × 3` Poiseuille `(k_x = 0, ω = 0)` frequency-response operator,
  simple-eigenmode parity, `(Δ_ξ(H₀²))⊥ = span{cosh, sinh}`, and `H²` Wronskian ODE uniqueness.
* `OrrSommerfeldCompleteness`: Spectral exhaustion of `osResolvH1`, `H₀¹(-1, 1; ℂ)` energy
  `HilbertBasis` completeness of `{osMode m k_z}_{m ≥ 1}`, Parseval's identity, and modal expansion
  (`app.OS-Sq-modes`, `app.Galerkin`).
* `GalerkinModel`: Appendix I Galerkin projection, Eq. `(I5)` closed form, leading coupling
  positivity, and mode-gain crossover/erratum (`app.Galerkin`).
* `SecondaryStability`: Section 5 streaky base flows, Bloch-wave decomposition, derivative
  intertwining, and lifted block-diagonal + asymmetric block-Toeplitz operator (`sec.sec-instab`).
* `SecondaryStabilityNS`: 3D linearized incompressible Navier–Stokes operator around
  `multiHarmonicStreakyFlow`, `w ∂_z U_b` asymmetry, period projection onto
  `secStabModeUncoupledAction` + `liftedCouplingToeplitz` (and `liftedSecStabOp` on vertical
  Fourier modes via `secStabUncoupledBlock`), laminar decoupling, and clamped Poiseuille channel
  Bloch witness (`sec.sec-instab`).

See `Papers/arxiv-2602.09137/README.md` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2602_09137

end Papers.arxiv_2602_09137
