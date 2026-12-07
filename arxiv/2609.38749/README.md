# Worst-Case Completion of Tensors with Approximately Few ANOVA Terms (`arXiv:2609.38749`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Simon Foucart and Jingchun Shao, *Worst-Case Completion of Tensors with Approximately Few ANOVA Terms* (`arXiv:2609.38749`, compiled source `OR_ANOVA.tex`).

## Formalization Notes

All references below are to the compiled source `OR_ANOVA.tex` (`arXiv:2609.38749`). Every counterexample and amended theorem below compiles under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Exact-Limit Conjugate-Gradient Extrapolation Sign/Index Misprint (Section 4.3)

- **Location**: `OR_ANOVA.tex:1909-1913` (`SubSecTensorCompInac`).
- **Source statement**: With $f_{y,\tau} = \operatorname{argmin}_f (1 - \tau) \|P_{V^\perp} f\|^2 + \tau \|y - \Lambda f\|^2$ (`OR_ANOVA.tex:1880-1881`), the text writes $f_y = f_{y,0}$ and $f_y = 2 f_{y,1/3} - f_{y,2/3}$.
- **Note**: In the paper's parametrization `f_{y,τ} = (1 - τ) ...` (`OR_ANOVA.tex:1881`), the penalty weight $\tau / (1 - \tau)$ vanishes at $\tau = 0$ (giving $f_{y,0} = v_0 \in V$) and diverges as $\tau \to 1^-$ (giving the accurate minimal-norm interpolant $f_y = f_{y,1} = u_0 + v_0$ along $f_{y,\tau} = \tau u_0 + v_0$). Consequently, the affine combination $2 f_{y,1/3} - f_{y,2/3}$ evaluates to $f_{y,0}$ rather than $f_y$, and in general violates $\Lambda(2 f_{y,1/3} - f_{y,2/3}) = y$.
- **Counterexample and formalization**:
  - Disproof under all standing assumptions: `Papers.arxiv_2609_38749.erratum_exactLimit_counterexample_L1909_1913` (`InaccurateRegularization.lean`), where $2 f_{y,1/3} - f_{y,2/3} = 0 \neq e_1 = f_y$ and $\Lambda(2 f_{y,1/3} - f_{y,2/3}) \neq y$.
  - Amended formula: `Papers.arxiv_2609_38749.exactLimit_affine_extrapolation` and `Papers.arxiv_2609_38749.exactLimit_repaired_formula`, proving $f_{y,1} = 2 f_{y,2/3} - f_{y,1/3}$.

### 2. Implicit Structural & Feasibility Hypotheses in Theorem 7 (Section 4.2)

- **Location**: `OR_ANOVA.tex:1745-1767` (label `ThmNov2`).
- **Source statement**: Assuming $\{f \in F : \|P_{V^\perp} f\| \le \varepsilon\}$, $\{e \in \ell_2^m : \|e\| \le \eta\}$, and $\Lambda \Lambda^* = \mathrm{Id}$ (together with the standing hypothesis $V \cap \ker \Lambda = \{0\}$ from Section 2), Theorem 7 asserts that for $y \in \mathbb{R}^m$, the locally optimal recovery map is $f_{y,\tau^\sharp}$, where $\tau^\sharp$ is the unique root of the sextic equation (Sextic) between $1/2$ and $\varepsilon / (\varepsilon + \eta)$.
- **Note**: Two hypotheses used implicitly in the proof are omitted from the literal statement (in addition to `V ≠ ⊥`, `ker Λ ≠ ⊥`, and finite-dimensional `F` for spectral compactness):
  1. **Non-orthogonality** (`¬ (V ⟂ ker Λ)`, equivalently `c = twoProjConst V (ker Λ) < 1`): when `V ⟂ ker Λ`, we have `c = 1`, where uniqueness of the sextic root in `[1/2, ε/(ε+η)]` can fail and a sextic root need not yield a Chebyshev center.
  2. **Observation feasibility** (`δ ≤ ε + η`, where `δ = min_{Λ f = y} ‖P_{V⊥} f‖`): when `δ > ε + η`, the inaccurate data-consistent fiber `S_y` is empty, so every `g ∈ F` is vacuously a Chebyshev center and uniqueness fails.
- **Lean counterexamples, repair, and non-vacuity**:
  - Orthogonality (`c = 1`) counterexample: `Papers.arxiv_2609_38749.erratum_thmNov2_counterexample_ortho` (`ThmNov2Counterexamples.lean`), exhibiting `F = ℝ^3`, `V = span {e_0}`, `Λ(x_0,x_1,x_2) = (x_0,x_1)`, `ε = 2`, `η = 1`, `y = (0, 5/2)` satisfying `V ≠ ⊥`, `ker Λ ≠ ⊥`, `V ⊓ ker Λ = ⊥`, `Λ Λ* = Id`, and strict feasibility `δ = 5/2 ≤ 3`, yet both `1/2` and `3/5` solve the sextic in `[1/2, 2/3]` and `f_{y,1/2}` is not a Chebyshev center of `S_y`.
  - Infeasibility (`δ > ε + η`) counterexample: `Papers.arxiv_2609_38749.erratum_thmNov2_counterexample_infeasible` (`ThmNov2Counterexamples.lean`), where `δ = 3 > 2 = ε + η` makes `S_y = ∅` with non-unique Chebyshev centers (`0 ≠ v_1`).
  - Adjusted formulation & tensor satisfaction: `Papers.arxiv_2609_38749.thmNov2_sextic` (`InaccurateLocalRecovery.lean`) adds `¬ (V ⟂ ker Λ)` and `δ ≤ ε + η` (along with `V ≠ ⊥`, `ker Λ ≠ ⊥`, `[FiniteDimensional ℝ F]`), `Papers.arxiv_2609_38749.thmNov2_nonvacuity_witness` (`ThmNov2Counterexamples.lean`) confirms all hypotheses jointly on `ℝ^3`, and `Papers.arxiv_2609_38749.tensorCompletion_inaccurate_local_thmNov2_and_zero` (`TensorCompletion.lean`) discharges all structural hypotheses automatically for tensor completion whenever `I_{d,s} ⊆ O ≠ univ`.

### 3. Implicit Domain and Non-Degeneracy Hypotheses (Sections 2.2–2.3 and Theorem 6)

- **Section 2.3 recursive ANOVA cost lower bound (`OR_ANOVA.tex:735-754`)**: At $s = 0$, there are no recursive subtractions and $c_0 = n^d < 2 \cdot 0! \cdot n^d = 2 n^d$, so `naiveAnovaCost_eq_tsum` and `two_mul_factorial_mul_pow_le_naiveAnovaCost` (`AnovaProjection.lean`) make the implicit assumption `1 ≤ s` explicit.
- **Lemma 2 (`LemEstimK`, Section 2.2)**: The equal-mode dimension bounds $(d(n-1)/s)^s \le k_s \le (e d(n-1)/s)^s$ in `le_finrank_tensorAnovaSpace_const` and `finrank_tensorAnovaSpace_const_le` (`TensorSampling.lean`) make explicit the implicit parameter assumptions `1 ≤ s ≤ d` (avoiding division by $s = 0$ and vanishing binomial coefficients for $s > d$) and `2 ≤ n` for the upper bound (since at $n = 1$, `finrank_tensorAnovaSpace_const_one` gives $k_s = 1 > 0$).
- **Theorem 6 (`ThmNov1`, Section 4.2) for $\Gamma = \mathrm{Id}$**: In the proof of Theorem 6 (`OR_ANOVA.tex:1719`), choosing nonzero vectors in $\ker \Lambda$ and $V$ to force $c, d \ge 1$ requires `V ≠ ⊥` and `ker Λ ≠ ⊥`. `thmNov1_id` (`InaccurateRegularization.lean`) makes these non-degeneracy hypotheses explicit alongside Footnote 5 coercivity.

## Source & Attribution

- **Title**: *Worst-Case Completion of Tensors with Approximately Few ANOVA Terms*
- **Author(s)**: Simon Foucart, Jingchun Shao
- **Copyright**: Copyright © 2026 Simon Foucart, Jingchun Shao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.38749 (`arXiv:2609.38749v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All mathematical definitions, lemmas, propositions, theorems, corollaries, SDP/Gramian/eigenvalue characterizations, and end-to-end tensor-completion instantiations in Sections 1–4 of `OR_ANOVA.tex`, plus exact algebraic ANOVA dimension evaluations (`k_s = 577`, `30`, `273`, `151`, `8588`) from Section 5, are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external `megatheorem` or conjecture axioms.
- **Repaired source discrepancies**: Two statement-level discrepancies in the compiled source are documented in `## Formalization Notes` with compiling standard-Lean-axioms counterexamples (`erratum_exactLimit_counterexample_L1909_1913`, `erratum_thmNov2_counterexample_ortho`, `erratum_thmNov2_counterexample_infeasible`), and all amended statements and downstream tensor-completion applications are proved in full.
- **Empirical illustrations & external code (Section 5)**: Runtime plots (`Figure 1`), MATLAB/CVX/SDP solver timings, and numerical dataset experiments (Sobol, Energy Efficiency, Multinary Perovskite Oxides) in Section 5 are empirical/numerical illustrations without additional theorems; the mathematical ANOVA model dimension formulas stated in Section 5 (`k_s = 577`, `30`, `273`, `151`, `8588`) are formalized in `PowerMethodConcentration.lean`.

## Module Map

| Module | Source Sections & Main Contents |
|:--- |:--- |
| `AnovaProjection.lean` | §2.1–2.3: Proposition 1 commuting-projector ANOVA decomposition (`AltSumANOVA`, `AltANOVA`, `TradANOVA`), `TensorSpace`, `tensorAnovaSpace` (`V_s`), recursive cost series & `2 s! n^d` lower bound (`s ≥ 1`). |
| `TensorFourierAnova.lean` | §2.2–2.3: Footnote 1 unboundedness for `ker T ∩ ker Λ ≠ ⊥`, multi-mode unitary `tensorDFT`, Theorem 4 (`ThmCheapANOVAS`), Corollary 5 (`CorCompPi<=s`). |
| `TensorSampling.lean` | §2.2–2.3: Lemma 2 (`LemEstimK`) dimension & bounds (`n ≥ 2, 1 ≤ s ≤ d`), minimal index set `anovaObsIdx`, Proposition 3 (`PropNecCond`, `V_s ∩ ker Λ = ⊥`), inductive DFT uniqueness (`IndHyp`), `Λ Λ* = Id`. |
| `OptimalRecoveryExact.lean` | §1.2 & §3.1: `exactGWCE`/`exactLWCE` via `PaperLib.NumericalAnalysis.OptimalRecovery`, global worst-case SDP (`GWCE^2`), minimal-norm interpolant (`CheCenterViaOpt`), `chebMap`, Chebyshev center optimality. |
| `ExactOptimalRecoveryMatrix.lean` | §3.1–3.2: local worst-case block SDP (`LWCE^2`), Chebyshev radius eigenvalue formula (`CheRadEigMax`, `chebRadOp`), Gramian/representer formulas (`FlaGram`), complex DFT & real Hartley bases for `V_s`. |
| `SProcedureTwoQuad.lean` | §4.1: two-constraint Hilbert-space quadratic S-procedure duality. |
| `InaccurateGlobalRecovery.lean` | §4.1: `inaccurateGWCE`/`inaccurateLWCE`, compound reduction, fixed linear SDP (`GWCE-lin`), regularization program (`RegProg`), minimized global error SDPs (`NoisyMGWCEGamma`, `MinGWCEasSDP`). |
| `InaccurateRegularization.lean` | §4.1–4.3: `σ ↔ τ` parameter correspondence (`CorrespSigTau`), Gramian trajectory (`FlaGramInac`), Theorem 6 (`ThmNov1`), unobserved-entry invariance, repaired exact-limit extrapolation & counterexample. |
| `TwoProjectorSpectrum.lean` | §4.2: spectral theory of `twoProjOp V W τ`, closed form for `e(τ)`, `e(τ)(1 - e(τ)) = c τ (1 - τ)`, eigenvector norm identities. |
| `PowerMethodConcentration.lean` | §4.3 & §5: shifted PSD projector `2I - P - Q`, Proposition 8 (`PropPower`) Gaussian PAC bound, non-vacuity witness, Section 5 dimension formulas. |
| `InaccurateLocalRecovery.lean` | §4.1–4.2: `inaccurateDelta`, feasibility `δ ≤ ε + η`, `e'(τ)` differential identity, amended Theorem 7 (`ThmNov2`), `inaccurateLocalCenter`. |
| `LocalSdpAndZeroBridge.lean` | §3.2 & §4.1–4.3: power-method Rayleigh iteration, Footnote 4, Beck–Eldar/Foucart local SDP bound, `A_τ f_{y,τ} = τ Λ* y`, and `y = 0` global-equals-local error bridge. |
| `ThmNov2Counterexamples.lean` | §4.2: literal Theorem 7 (`ThmNov2`) counterexamples (`V ⟂ ker Λ` and `δ > ε + η`) and joint non-vacuity witness on `ℝ^3`. |
| `TensorCompletion.lean` | §§2–4: end-to-end ANOVA tensor-completion instantiations for accurate completion (§3), Theorem 6 (§4.2), Theorem 7 & `y = 0` (§4.2–4.3), and Proposition 8 PAC bound (§4.3). |

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via:
- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2609_38749'`
- `lake exe axioms --module 'Papers.arxiv_2609_38749'`
