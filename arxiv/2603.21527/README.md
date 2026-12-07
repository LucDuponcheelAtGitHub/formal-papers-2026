# Dimensional Analysis with Constraints (`arXiv:2603.21527v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Umpei Miyamoto, *A linear-algebraic formulation of
dimensional analysis with constraints* (`arXiv:2603.21527v2`), stated on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers inside `namespace Papers.arxiv_2603_21527`.

## Source & Attribution

- **Title**: *A linear-algebraic formulation of dimensional analysis with constraints*
- **Author(s)**: Umpei Miyamoto
- **Copyright**: Copyright © 2026 Umpei Miyamoto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.21527 (`arXiv:2603.21527v2`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Target Source

- **Target source**: `arxiv_v2.tex` (`arXiv:2603.21527v2`, covering Sections 1–6 and Appendix B).
- Every theorem in `Papers/arxiv_2603_21527/` and its prerequisite module
  `PaperLib.LinearAlgebra.Matrix.BuckinghamPi` is proved under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`) with zero `sorry`s, no imported external axiomatized pillars,
  and no unproven conjecture assumptions.
- The empirical S&P 500 EODHD data regression tables and scatter plot in Section 5.3
  (`arxiv_v2.tex:795–844`, Table 1, `fig-02_communication-services.pdf`) report empirical financial
  data rather than mathematical claims and are out of formal scope, while the algebraic
  log-power-law equivalence (Eqs. 72–73) and all mathematical sections (§§1–5.2, §6, Appendix B)
  are formalized.

## Formalization Notes

- **Local rank-constancy domain in Section 3.1 (`arxiv_v2.tex:329`, Eq. 27)**:
  Right after defining $\mathcal{M} := \psi^{-1}(\mathbf{0}_\ell)$ and $J(\bm{y}) = D\psi(\bm{y})$,
  Section 3.1 writes: *"If $J=D\psi$ has locally constant rank on $\mathcal{M}$ near $\bm{y}$,
  then the constant rank theorem implies that $\mathcal{M}$ is a submanifold near $\bm{y}$
  [Lee2013], and $T_{\bm{y}}\mathcal{M} = \ker J(\bm{y})$, $\dim T_{\bm{y}}\mathcal{M} = n - \mathrm{rank}\, J$."*
  Taken literally as constant rank
  restricted solely to points of $\mathcal{M}$ near $\bm{y}$ (rather than on an ambient open
  neighborhood $V \subseteq U \subseteq \mathbb{R}^n$ of $\bm{y}$, as required by the
  constant-rank level set theorem, Lee 2013 Theorem 5.12), the theorem does not apply and both
  $T_{\bm{y}}\mathcal{M} = \ker J(\bm{y})$ and $\dim T_{\bm{y}}\mathcal{M} = n - \mathrm{rank}\, J(\bm{y})$
  can fail. Under standard Lean axioms only, the declarations
  `Papers.arxiv_2603_21527.sqDiffScaleA`, `Papers.arxiv_2603_21527.sqDiffScalePhi`, and
  `Papers.arxiv_2603_21527.sqDiffScalePsi` in [`Line260Counterexample.lean`](Papers/arxiv_2603_21527/Line260Counterexample.lean)
  (`sqDiffScaleA = [1, 1]`, `sqDiffScalePhi (x₀, x₁) = (ln(x₀ / x₁))²`,
  `sqDiffScalePsi (y₀, y₁) = (y₀ - y₁)²`) exhibit a scale-invariant $C^\omega$ counterexample whose
  Jacobian has constant rank `0` everywhere on $\mathcal{M}$, yet $\mathcal{M} = \{y_0 = y_1\}$ is
  $1$-dimensional, proved via `Papers.arxiv_2603_21527.sqDiffScalePsi_tangentSubspace_ne_ker`,
  `Papers.arxiv_2603_21527.sqDiffScalePsi_finrank_tangent_ne`,
  `Papers.arxiv_2603_21527.not_exists_sliceChart_sqDiffScalePsi_two`, and
  `Papers.arxiv_2603_21527.not_isEmbeddedSubmanifold_sqDiffScalePsi_two` (with
  `Papers.arxiv_2603_21527.sqDiffScalePsi_rank_ne_zero_off_manifold` showing rank `1` off
  $\mathcal{M}$, and `Papers.arxiv_2603_21527.sqDiffScalePsi_isEmbeddedSubmanifold_one` /
  `Papers.arxiv_2603_21527.sqDiffScalePsi_finrank_tangent` proving $\mathcal{M}$ is a
  $1$-dimensional $C^\omega$ locally flat submanifold). Clarifying the hypothesis to locally
  constant rank on an ambient open neighborhood $V \subseteq U$ of each $\bm{y} \in \mathcal{M}$
  yields the sharp theorems `Papers.arxiv_2603_21527.constraintManifold_isEmbeddedSubmanifold`,
  `Papers.arxiv_2603_21527.constraintManifold_tangentSubspace`, and
  `Papers.arxiv_2603_21527.constraintManifold_finrank_tangent` in
  [`ConstraintManifold.lean`](Papers/arxiv_2603_21527/ConstraintManifold.lean).

## Section-to-Module Map

| Source section | Lean module | Main formalized content |
| :--- | :--- | :--- |
| Shared defs (§2–§3) | [`Defs.lean`](Papers/arxiv_2603_21527/Defs.lean) | Shared definitions: `IsPosVec`, `monomial`, `logVec`, `expVec`, `scaleFactors`/`scaleQuantities` (via `Matrix.dimScaleFactor`/`Matrix.dimScaleVec`), `dimlessCount`, `IsKernelBasisMatrix`, `piVec`, `piLift`, `constraintManifold`, `jacobianMatrix`, `IsScaleInvariantJacobian`, `effectiveDimlessCount`, `reducedConstraintMatrix` |
| §§2.1–2.2, 2.4 (Eqs. 2–10, 21–23) | [`LogScaling.lean`](Papers/arxiv_2603_21527/LogScaling.lean) | Positive vectors `ℝ_{>0}^n`, monomials `x^v`, log/exp isomorphism `y = ln x`, scaling action `y ↦ y + Aᵀ λ`, `d = n - rank A`, orthogonal decomposition `ℝ^n = im Aᵀ ⊕ ker A`, kernel basis matrix `E`, algebraic and `C^r` Buckingham `π`-theorems |
| §1, §2.3 (Eq. 1, Eqs. 11–20) | [`PendulumAndFallingMotion.lean`](Papers/arxiv_2603_21527/PendulumAndFallingMotion.lean) | Simple pendulum period `T = c √(L / g)` (`c = 2π` witness) and falling motion under linear drag (`(v, t, m, g, k)`, `π₁ = vk/(mg)`, `π₂ = kt/m`, unique ODE solution `v(t) = (mg/k)(1 - e^{-kt/m})`, `π₁ = 1 - e^{-π₂}`, unit covariance, witness) |
| §§3.1–3.2 (Eqs. 24–38) | [`ConstraintManifold.lean`](Papers/arxiv_2603_21527/ConstraintManifold.lean) | Constraint manifold `ℳ = ψ⁻¹(0) ∩ U` as an `(n - k)`-dimensional `C^r` locally flat embedded submanifold (`IsManifold`, `Manifold.IsSmoothEmbedding`, `TauCeti.IsLocallyFlat`) via `TauCeti.Geometry.Manifold.ConstantRank`/`LinearSlice`, `T_y ℳ = ker J(y)`, `im Aᵀ ≤ ker J ↔ J Aᵀ = 0`, `d_eff = dim ker(JE) = dim(ker A ∩ ker J) = n - rank [A; J]`, Grassmann formula, `d_eff = n - rank A - rank J` for scale-invariant constraints, and curved witness |
| §3.1 (`arxiv_v2.tex:329`, Eq. 27) note | [`Line260Counterexample.lean`](Papers/arxiv_2603_21527/Line260Counterexample.lean) | Scale-invariant `C^ω` counterexample `sqDiffScaleA`/`sqDiffScalePhi`/`sqDiffScalePsi` showing rank constancy along `ℳ` alone fails to give `T₀ ℳ = ker J(0)` or `(2 - rank J(0))`-dimensional submanifold structure (while `ℳ` is 1-dimensional) |
| §3.3 (Eqs. 39–45, Steps 1–4) | [`MechanicalElimination.lean`](Papers/arxiv_2603_21527/MechanicalElimination.lean) | Factorization `J = C Eᵀ`, uniqueness `C = J E (Eᵀ E)⁻¹`, linearized/curve forms of `C δ(ln π) = 0`, integrated constant-`C` relation `C ln π = c` (`_const_of_constant` and `_const_on_Icc`), `rank C = rank J`, `d_eff = d - rank C`, Gauss-Jordan row-echelon elimination via `TauCeti.rowReduceMatrix` / `TauCeti.kernelVector`, and invertible `ℓ × ℓ` pivot submatrix |
| §§3.1, 3.3 (nonlinear IFT) | [`LocalElimination.lean`](Papers/arxiv_2603_21527/LocalElimination.lean) | Local `C^r` implicit-function elimination of pivot `π`-variables and reduction onto `F_eff(π_free)` under both full row rank `rank J = ℓ` and general locally constant Jacobian rank `rank J = k ≤ ℓ` |
| §4 (Eqs. 46–57) | [`DragForce.lean`](Papers/arxiv_2603_21527/DragForce.lean) | Viscous drag problem (`F_D, ρ, U, L, μ, ν`) with `ν = μ / ρ`, verifying `rank A = 3`, `d = 3`, `d_eff = 2`, 5-dimensional locally flat constraint manifold, `C = [0, 1, -1]`, elimination `π₂ = π₃`, constancy along curves, global and local `C^r` reduction `C_D = f(Re)`, and non-degenerate smooth Stokes-plus-quadratic drag witness |
| Appendix B.1 (Eqs. 79–83) | [`BasisTransformation.lean`](Papers/arxiv_2603_21527/BasisTransformation.lean) | General kernel basis transformation `Ẽ = E M` (`M ∈ GL_d(ℝ)`): invariance of `IsKernelBasisMatrix`, `ln π̃ = Mᵀ ln π`, `π̃_k = ∏ j, π_j^{M_{jk}}`, `C̃ = C (Mᵀ)⁻¹`, invariance of `rank C`, `d_eff`, and admissible subspace `ker C ≃ₗ[ℝ] ker C̃` |
| §§5.1–5.3 (Eqs. 58–73, Eq. 78) | [`StockMarketIndicators.lean`](Papers/arxiv_2603_21527/StockMarketIndicators.lean) | Stock-market indicators (`n = 10`, `m = 3`, `rank A = 2`, `d = 8`, `ℓ = 6` defining constraints, `4`-dimensional locally flat manifold, `rank C = 6`, `d_eff = 2`, reduced `π`-relations and accounting identities `EY = 1/PER`, `ROE = PBR/PER`, `DY = PR/PER`, global & local `C^r` reduction `PBR = f(PR)`, log-power-law equivalence, and witness) |
| Appendix B.2 (Eqs. 84–85) | [`StockBasisTransformation.lean`](Papers/arxiv_2603_21527/StockBasisTransformation.lean) | Concrete `M ∈ GL_8(ℝ)` basis transformation for stock-market indicators: explicit `M⁻¹`, `Ẽ = E M`, transformed dimensionless quantities `π̃₁..π̃₈`, `C̃ = C (Mᵀ)⁻¹`, `rank C̃ = 6`, `d_eff = 2`, and non-degenerate witness |
| Umbrella exports | [`../arxiv_2603_21527.lean`](Papers/arxiv_2603_21527/) | Re-exports all paper modules inside `Papers.arxiv_2603_21527` |

## Upstream Reusable Prerequisites

- `PaperLib.LinearAlgebra.Matrix.BuckinghamPi`
  ([`BuckinghamPi.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Matrix/BuckinghamPi.lean)):
  provides `Matrix.dimScaleFactor` and `Matrix.dimScaleVec` used for fundamental unit rescalings
  and exponent-matrix scaling identities.
- `TauCeti.Geometry.Manifold.{ConstantRank, LinearSlice, LocallyFlat.Smooth, TangentCone.Basic}`,
  `TauCeti.LinearAlgebra.Matrix.Echelon.KernelBasis`, and
  `TauCeti.Analysis.Calculus.ImplicitFunctionTheorem`: provide constant-rank flattening charts,
  locally flat submanifold embeddings, tangent cones, Gauss-Jordan kernel bases, and `C^r`
  implicit functions.
