# Formalization of *Compartmental Epidemiological Models: Discussing Fundamental Elements via the SIR Model* (`arXiv:2609.21904`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Ligia Liani Barz, José Rafael Santos
Furlanetto, and Fernando Deeke Sasse, *"Compartmental Epidemiological Models: Discussing Fundamental
Elements via the SIR Model"*, *Letters in Biomathematics* **13**(3), 224–242 (2026),
`arXiv:2609.21904`.

## Source & Attribution

- **Title**: *Compartmental Epidemiological Models: Discussing Fundamental Elements via the SIR
  Model*
- **Authors / Creators**: Ligia Liani Barz, José Rafael Santos Furlanetto, and Fernando Deeke Sasse
- **Copyright**: Copyright © 2026 the authors (retained under the Creative Commons Attribution 4.0
  International license).
- **Source**: <https://arxiv.org/abs/2609.21904> (`arXiv:2609.21904v1`, dated 2026-09-18; journal
  reference: *Letters in Biomathematics* 13(3), 224–242 (2026)).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: The source work is provided "as-is" without warranties of any kind
  (see Section 5 of the CC BY 4.0 legal code at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2609_21904.lean` and
  `Papers/arxiv_2609_21904/*.lean`) together with this `README.md` are an
  AI-generated formalization adapted from the source preprint. Mathematical statements,
  definitions, and proofs have been translated and formalized in Lean 4; no endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Formalizes all mathematical models, ODE and difference-equation
  systems, total-population conservation laws, forward simplex invariance and global well-posedness
  results, exponential and geometric waiting-time derivations, basic reproduction number thresholds,
  cumulative-force renewal identities, asymptotic scaling laws, step-discrepancy bounds, and
  least-squares parameter estimation results across Sections 3–10 of
  `main.tex`.
- **Non-formalized / external elements**:
  - Sections 1–2 and 11 contain introductory motivation, a pedagogical literature survey (`q1`), and
    concluding remarks rather than formal mathematical claims.
  - Section 9 presents Python/SciPy plotting code (relying on external `.ipynb` notebooks) and
    graphical observations; we formalize the underlying mathematical systems, global ODE
    well-posedness, growth threshold (`R₀' = 12.5 > 1`), initial growth, global simplex invariance of
    the exponential scheme, and explicit negative-`S` counterexamples for the Euler scheme, while
    leaving external numerical RK45 plots outside scope.
  - Section 10 references daily bed-confinement observations from the 1978 English boarding-school
    outbreak (`N = 763`) hosted in an external notebook rather than tabulated in `main.tex`; the
    least-squares theorems hold for arbitrary observation sequences `I_obs : ℕ → ℝ` and are
    instantiated at `N = 763` both for arbitrary initial counts and on a concrete synthetic
    zero-residual trajectory.
- **Explicit domain hypotheses**: Routine positivity and non-degeneracy assumptions left implicit
  in the informal exposition (`0 < γ`, `p < 1`, `k < N`, `N ≠ 0` or `0 < N`, `0 < I`, `0 ≤ t`,
  Fubini joint integrability, and `γ ≤ 1` for discrete simplex preservation) are recorded
  explicitly in theorem signatures.

## Formalization Notes

- **Exponential recovery waiting-time domain hypotheses** (`eq-exp1`, `eq-exp2`): The source
  text omits the explicit domain conditions `0 ≤ t` and `0 < γ` (for `t < 0`, the density is `0`
  and survival probability is `1`); the formalized theorems in `Compartmental.lean` state these
  hypotheses explicitly.
- **First-order recovery approximation** (`eq-exp3b`, `eq-exp3c`): The source text writes
  `ΔR = I(t) γ Δt` with an equality sign after substituting the small-step approximation
  `P_rec ≈ γ Δt` into `I(t) P_rec`; `Compartmental.lean` formalizes both the exact derivative at
  `Δt = 0` (`expectedRecoveries_hasDerivAt_zero`) and the explicit quadratic error bound
  (`expectedRecoveries_approx_bound`).
- **Time-varying force of infection in discrete linear equations** (`eq_discreta3a`–`eq_discreta3c`):
  The source equations write `λ` without a step index `n` despite noting that the force of
  infection need not be constant; `linearDiscreteSIRStep` accepts the step's force of infection
  explicitly, and `totalPop_linearDiscreteSIR_rec` allows a step-dependent sequence `lam : ℕ → ℝ`.
- **Logarithm domain boundaries and geometric shift** (`eq-km8`–`eq-km9`, `eq-km19`–`eq-km20`,
  `eq_kmA16b`): `ExponentialSIR.lean` states the strict inequalities `p < 1` and `k < N` (`0 < N`)
  explicitly so that `ln(1 - p)` and `ln(1 - k / N)` remain finite (since `Real.log 0 = 0` in
  Lean). Similarly, `0 < γ ≤ 1` is stated explicitly for the mean infectious duration `1 / γ`,
  and the 0-based Mathlib geometric variable `k : ℕ` (failures before recovery) is shifted to
  total infectious duration `k + 1`.
- **Regularity, non-degeneracy, and estimation hypotheses**: `Transmission.lean` and
  `ReproductionNumber.lean` make routine positivity and non-degeneracy guards explicit (`N ≠ 0` or
  `0 < N`, `0 < I`, `0 < γ`, `γ ≠ 0` for disease-free equilibria, `0 ≤ βbar`, `0 ≤ β'`, and
  `γ ≤ 1` for discrete simplex invariance). `KermackMcKendrick.lean` states explicit regularity
  and joint Fubini integrability hypotheses for the continuous renewal integral swap (`eq-km6`),
  and formalizes the small-`Λ` approximation (`eq-km4`) via both quantitative bounds for `Λ ≥ 0`
  and `O(Λ²)` asymptotics at `0`. `ParameterEstimation.lean` establishes global minimizer
  existence on `[0, ∞) × [0, 1]`, identifiability under explicit positivity hypotheses, and
  non-identifiability when `I_obs 0 = 0`, using a synthetic trajectory at `N = 763`.

## Section-to-Module Mapping

| Source section / labels | Lean module | Main contents |
|:--- |:--- |:--- |
| General compartmental ODE prerequisite | `PaperLib/Analysis/ODE/Compartmental.lean` | Orthant/simplex/box geometry, Lipschitz clamping, Metzler/conservative invariance, global `[a, b]` ODE well-posedness |
| §§3–4 (`sec_compartmental`, `sec_SIR_basic`, `eq-continua1`–`eq_discreta3c`, `eq-exp1`–`eq-exp3c`) | `Papers/arxiv_2609_21904/Compartmental.lean` | General finite mass balance (`massBalanceDrift`, `massBalanceField`), `SIRState` & `sirStateEquivEuclid`, flow-balance/linear ODEs and Euler schemes, exponential recovery waiting times & small-step bounds |
| §§5, 7.1, 8–9 (`sec_transm`, `eq_beta1`–`eq_discreta5c`, `sec_python`) | `Papers/arxiv_2609_21904/Transmission.lean` | Homogeneous mixing, density- & frequency-dependent transmission, `[a, b]` well-posedness & fixed-`N` equivalence, disease-free equilibria (`I = 0`), measles ODE witness, Euler negative-`S` witnesses |
| §§6, 7.1, 8–9 (`sec_R0`, `eq-mbe8`–`eq-mbe10`, `sec_mod_cont_disc`, `sec_python`) | `Papers/arxiv_2609_21904/ReproductionNumber.lean` | `densityR0` and `freqR0`, continuous & discrete threshold equivalences, subthreshold suppression (`R₀ ≤ 1`), quadratic Euler-vs-exponential error bounds, measles growth & subthreshold witnesses |
| §7.1 (`subsec_sir_cum`, `eq-km1`–`eq-km7`) | `Papers/arxiv_2609_21904/KermackMcKendrick.lean` | Cumulative force of infection, survival integration `S(t+1) = e^{-Λ(t)} S(t)`, `O(Λ²)` linearization bounds, continuous Fubini renewal identity, discrete incidence/renewal sum, logistic SI witness |
| §§7.2–7.4, 8–9 (`eq-km8`–`eq-km27`, `subsec:Ak_exponencial`, `eq_kmA3`–`eq_kmA16b`, `sec_python`) | `Papers/arxiv_2609_21904/ExponentialSIR.lean` | Bernoulli product escape probabilities, exponential density/frequency discrete SIR & universal simplex invariance, `O(1/N²)`/`O(1/N)` scaling limits, infectivity kernels `expDensityKernel`/`expFreqKernel`, geometric survival, measles/large-`β'` witnesses |
| §10 (`sec_estimation`, `eq_obj_ls`, `eq_estimacao_min`) | `Papers/arxiv_2609_21904/ParameterEstimation.lean` | `estInitState`, `freqDiscreteSIRPred` continuity, `sirLeastSquaresObj`, coercivity & global minimizer existence on `[0, ∞) × [0, 1]`, 2-step identifiability, `I₀ = 0` non-identifiability, `N = 763` scale & synthetic minimizer witness |
| All mathematical sections (§§3–10) | `Papers/arxiv_2609_21904.lean` | Top-level umbrella re-exporting all six formalization modules |

## Building and Checking

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module Papers.arxiv_2609_21904
```
