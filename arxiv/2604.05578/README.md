# Fully Nonlinear Elliptic PDEs in Thin Domains with Oblique-Dirichlet Mixed Boundary Conditions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Birindelli, Briani, and Ishii, *"Fully nonlinear elliptic PDEs in thin domains with oblique-Dirichlet mixed boundary conditions"*, [`arXiv:2604.05578v1`](https://arxiv.org/abs/2604.05578v1) ([`10.3934/dcds.2026137`](https://doi.org/10.3934/dcds.2026137), *Discrete and Continuous Dynamical Systems*).

All paper declarations live inside `namespace Papers.arxiv_2604_05578` and are verified with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title:** Fully nonlinear elliptic PDEs in thin domains with oblique-Dirichlet mixed boundary conditions
- **Authors:** Isabeau Birindelli, Ariela Briani, Hitoshi Ishii
- **Source Version:** `arXiv:2604.05578v1` (https://arxiv.org/abs/2604.05578v1)
- **DOI:** https://doi.org/10.3934/dcds.2026137
- **Copyright:** Original paper copyright (c) 2026 the author(s).
- **License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, legal code at https://creativecommons.org/licenses/by/4.0/legalcode).
- **Warranty Disclaimer (§5):** The original work and this adaptation are provided as-is, without warranties of any kind (see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modification Notice:** Adapted (AI-generated Lean 4 formalization) from the LaTeX source `Ver20bliqueDirchletJanuary2026DCDS.tex` by translating definitions, lemmas, propositions, theorems, and proofs into Lean 4.
- **Non-Endorsement:** No endorsement of this formalization by the original authors is implied.

## Formalization Notes

Three minor, locally repairable discrepancies in the compiled LaTeX source (`Ver20bliqueDirchletJanuary2026DCDS.tex`, `arXiv:2604.05578v1`) were identified, witnessed with explicit counterexamples, and sharply repaired without altering any standing assumptions:

1. **Regularity of straightened boundary graphs in Lemmas 4 and 5 (`Ver20bliqueDirchletJanuary2026DCDS.tex:1163, 1214`, `arXiv:2604.05578v1`):** The statements of Lemmas 4 and 5 write $g_\varepsilon^\pm \in C^2(\mathbb{R}^N)$, whereas standing hypothesis (17) assumes only $g^\pm \in C^1(\overline{\Omega})$ (as used in the proof on line 1174 and stated in Step 3 on line 1254). For $\Omega = B(0, 1) \subset \mathbb{R}^1$, $\gamma \equiv 0$, $g^-(z) = -2$, and $g^+(z) = z_0 |z_0| \in C^1 \setminus C^2$, `IsHeightRegularity` holds yet `implicitGraph gPlus 0 ε` is not `C²` for any $\varepsilon > 0$ (`Papers.arxiv_2604_05578.not_contDiff_two_implicitGraph_witness`). The formalization proves the sharp $C^1$ regularity (`Papers.arxiv_2604_05578.contDiff_one_implicitGraph`, `Papers.arxiv_2604_05578.exists_implicitBoundaryGraphs_pair`), which suffices for all of Step 3 (`exists_strictBarriers_thinDomain`), `proposition_main`, and `main_thm`.
2. **Periodicity endpoint in Section 3 (`Ver20bliqueDirchletJanuary2026DCDS.tex:554`, `arXiv:2604.05578v1`):** Line 554 writes $s(x(0)) = s(x(\pi))$ before applying the Mean Value Theorem on $(0, 2\pi)$. For $s(x) = x_0$, $s(x(0)) = 1 \neq -1 = s(x(\pi))$ (`Papers.arxiv_2604_05578.counterexample_section3_circle_half_period`); the proof instead uses $2\pi$-periodicity $s(x(0)) = s(x(2\pi))$ (`Papers.arxiv_2604_05578.not_exists_c1_potential_pos_on_domain_containing_unitCircle`).
3. **Origin value of the extended planar rotational matrix in Section 3 (`Ver20bliqueDirchletJanuary2026DCDS.tex:570`, `arXiv:2604.05578v1`):** Line 570 writes $A(x) = \mathrm{diag}(0, 1)$ on $B_{1/2}(0)$, whereas $\chi(r) = 1$ on $r < 1/2$ (line 563) in the formula on line 566 yields $A(x) = I_2$ on $B_{1/2}(0)$ (`Papers.arxiv_2604_05578.planarRotationalMatrix_eq_one_on_ball_half`), and extending $R(\theta)\mathrm{diag}(0,1)R(\theta)^{-1}$ with $\chi = 0$ near $0$ fails continuity at the origin (`Papers.arxiv_2604_05578.not_continuousAt_zero_circleProjMatrix`). Using $\chi(r) = 1$ for $r < 1/2$ yields the $C^\infty$ bounded extension on $\mathbb{R}^2$ (`Papers.arxiv_2604_05578.contDiff_planarRotationalMatrix`, `Papers.arxiv_2604_05578.not_isGlobalElliptic_planarRotationalFactor`).

## Statement Correspondence

| Item | Source Loc | Lean Decl | Exact Binder Map | Substitutions | Carrier Alignment | Notes |
| --- | --- | --- | --- | --- | --- | --- |
| Thin domain `(D_ε)` & `F` | §1–2, `(D_ε)`, `(5)`–`(6)` | `thinDomain`, `topBoundary`, `bottomBoundary`, `lateralBoundary`, `bellmanIsaacsOp`, `IsBellmanIsaacsRegular` | `N k : ℕ`, `L M : Type*`, `Ω`, `gMinus gPlus`, `ε`, `σ b c f`, `C_F`, `ω_F` | None | `EuclideanSpace ℝ (Fin N)`, `WithLp 2 (SpatialVec N × ℝ)`, `Matrix.toEuclideanLin` | `AmbientOperators.lean` |
| Standing hypotheses & §5 equivs | §2, §5, `(15)`, `(14)`, `(25)`, `(26)` | `IsStandingHypotheses`, `isBoundaryElliptic_iff_factor`, `isGlobalElliptic_iff_uniform`, `isGlobalElliptic_iff_limit`, `isLowerBlockBound_implies_globalElliptic`, `IsThinViscositySolution` | `hN : 0 < N`, `Ω`, `gMinus gPlus`, `σ b c f`, `C_F`, `ω_F`, `β γPlus γMinus βPlus βMinus`, `γ₀ β₀ kPlus kMinus lPlus lMinus` | None | `TauCeti.PDE.IsC1Domain`, `c1OutwardNormal`, `uscEnvelope`, `lscEnvelope` | `DomainAndProblem.lean`; 2D ball witness `exists_standingHypotheses_unitBall_two` |
| Remark 1 & §3 example | §1, §3, `(18)` | `exists_linear_potential_pos_nhds_of_posSemidef_ne_zero`, `isPotentialElliptic_of_grad_pos_eigenvector`, `not_exists_c1_potential_pos_on_domain_containing_unitCircle`, `not_isGlobalElliptic_planarRotationalFactor` | `Ω : Set (SpatialVec 2)`, `χ : ℝ → ℝ`, `σ` | None | `SpatialVec 2`, `Matrix (Fin 2) (Fin 2) ℝ` | `EllipticityExample.lean`; incl. §3 notes (`counterexample_section3_circle_half_period`, etc.) |
| Limit problem `(D_0)` & `(19)`–`(21)` | §4.1 | `limitBellmanIsaacsOp`, `limitBellmanIsaacsOp_eq_bellmanIsaacsOp`, `IsLimitBellmanIsaacsRegular`, `exists_isLimitBellmanIsaacsRegular` | `N k : ℕ`, `L M : Type*`, `Ω`, `σ b c f`, `gMinus gPlus`, `γ₀ β₀ kPlus kMinus lPlus lMinus` | None | `SpatialVec N`, `Matrix (Fin k) (Fin N) ℝ`, `obliqueProjMat` | `LimitProblem.lean`, `LimitRegularityBounds.lean`, `LimitRegularity.lean`, `LimitOperatorProperties.lean` |
| Theorem 1 | §4.2, §7.2 | `main_thm` (and `convergence_of_uniform_solvability`) | `hstand : IsStandingHypotheses ...` | None | `thinBoundedSolutionSet`, `IsLimitClassicalViscositySolution`, `Filter.Tendsto` | `ConvergenceTheorem.lean` |
| Proposition 2 | §5 | `proposition_main` (and `perron_existence_and_bounds_of_strictBarriers`) | `hstand : IsStandingHypotheses ...` | None | `IsThinViscositySolution`, `uscEnvelope`, `lscEnvelope` | `PerronBarrierComparison.lean`, `PerronExistence.lean` |
| Lemma 2 | §5, §6 | `exists_strictBarriers_thinDomain` | `hstand : IsStandingHypotheses ...` | None | `IsContDiffOnClosure 2`, `TauCeti.hessianOperator` | `Step3Barriers.lean` |
| Step 1 & Remark 3 | §6 Step 1 | `exists_strictBarriers_graph_step1`, `exists_strictBarriers_of_gammaZero_eq_zero` | `Ω`, `σ b c f`, `γ₀` (`= 0`), `β₀`, `γ±`, `β±`, `gEps±`, `h` | None | `graphThinDomain`, `step1UpperBarrier`, `step1LowerBarrier` | `GraphThinDomains.lean`, `Step1BarrierBounds.lean`, `BarrierStep1.lean` |
| Step 2 Lemmas 3 & 6 | §6 Step 2 | `coordTwistMap_diffeo`, `norm_coordUntwistMap_sub_le` | `γ : SpatialVec N → SpatialVec N`, `r₀ r : ℝ` | None | `coordTwistMap`, `coordUntwistMap` on `ThinVec N` | `CoordinateDiffeomorphism.lean` |
| Step 2 Lemmas 4 & 5 | §6 Step 2 | `exists_implicitBoundaryGraphs_pair`, `contDiff_one_implicitGraph`, `not_contDiff_two_implicitGraph_witness` | `Ω`, `gMinus gPlus`, `γ`, `h` | Sharp `C¹` graph regularity (see Formalization Notes) | `implicitGraph` | `ImplicitBoundaryGraphs.lean` |
| Lemma 7 | §7.1 | `limitPerturbation_exists` | `Ω`, `σ b c f`, `γ₀` | None | `limitBellmanIsaacsOpHom`, `IsContDiffOnClosure 2` | `LimitPerturbation.lean` |
| Lemma 8 (`[BBI2, Lem 5.3 & Rem 5.4]`) | §7.1 | `isLimitWeakViscositySubsolution_implies_classical`, `isLimitWeakViscositySupersolution_implies_classical` | `Ω`, `σ b c f`, `gMinus gPlus`, `β`, `γ₀ β₀ k± l±` | Proved unconditionally from `IsExteriorSphereDomain` | `IsLimitWeakViscositySubsolution`, `IsLimitClassicalViscositySubsolution` | `LimitPointwise.lean` |
| Lemma 9 | §7.1 | `limit_comparison`, `limit_weak_comparison` | `Ω`, `σ b c f`, `gMinus gPlus`, `γ₀ β₀ k± l±`, `v w` | None | `TauCeti.PDE.crandall_ishii_quadratic_of_isLocalMaxOn_usc_lsc` | `LimitComparison.lean`; uses `PaperLib.Analysis.Viscosity.SemicontinuousCrandallIshii` |
| `[BBI2, Thm 4.1]` (Half-relaxed limits) | §7.2 | `barlesUpperHalfLimit_isLimitWeakViscositySubsolution`, `barlesLowerHalfLimit_isLimitWeakViscositySupersolution` | `Ω`, `S`, `ε₁`, `C₀` | Proved unconditionally via perturbed test function | `barlesUpperHalfLimit`, `barlesLowerHalfLimit` | `HalfRelaxedLimits.lean`, `PerturbedTestFunction.lean` |

## Reusable `PaperLib/` Module

- `PaperLib/Analysis/Viscosity/SemicontinuousCrandallIshii.lean`: compact attainment of `supConvOn`/`infConvOn` for semicontinuous functions and the semicontinuous Crandall–Ishii theorem (`TauCeti.PDE.crandall_ishii_quadratic_usc_lsc`, `TauCeti.PDE.crandall_ishii_quadratic_of_isLocalMaxOn_usc_lsc`, Loewner-order corollaries, and discontinuous/non-compact sharpness witnesses).
