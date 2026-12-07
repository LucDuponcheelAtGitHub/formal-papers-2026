# Formalization of `arXiv:2601.08630v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the paper *Optimal Dirac controls for time-periodic
bistable ODEs, application to population replacement* by Grégoire Nadin, David Nahmani, and Nicolas
Vauchelet (`arXiv:2601.08630v1`, `2026-01-13`), verifying every mathematical theorem, proposition,
lemma, definition, and corollary inside `namespace Papers.arxiv_2601_08630` under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms and zero `sorry`s.

## Formalization Notes

This section records discrepancies identified during formalization of *Optimal Dirac controls for
time-periodic bistable ODEs, application to population replacement* (`arXiv:2601.08630v1`,
2026-01-13) by Grégoire Nadin, David Nahmani, and Nicolas Vauchelet, together with formal disproofs
and sharp repairs verified under standard Lean axioms inside `namespace Papers.arxiv_2601_08630`.

### 1. Joint `C²` regularity `(H1)` vs. spatial `C²` regularity `(H1')` (`main_results.tex:324`, `application_wolbachia.tex:161, 249`)

- **Source claim**:
  - In `main_results.tex:324` (`arXiv:2601.08630v1`), the remark (Remark 5)
    following Proposition 7 states that when $f(t,p) = m(t)\tilde{f}(p)$
    with $m \in C^1(\mathbb{R}_+)$ and $\tilde{f} \in C^2([0,1])$, the nonlinearity $f$ satisfies
    hypothesis `(H1)` ($f \in C^2(\mathbb{R}_+ \times [0,1])$).
  - In `application_wolbachia.tex:161, 249` (`arXiv:2601.08630v1`),
    the carrying-capacity assumption `hyp_Kreg` (`application_wolbachia.tex:46`, `(H12)` in the
    compiled sequence; $K \in C^2(\mathbb{R}_+)$) is asserted to make the *Wolbachia* nonlinearity
    `wolbachiaF params K` satisfy `(H1)`, because `wolbachiaF` depends on the logarithmic
    derivative $K'(t)/K(t)$ (which is only $C^1$ when $K \in C^2$).
- **Formal disproofs (standard Lean axioms)**:
  - `Papers.arxiv_2601_08630.exists_separated_C1_not_jointC2` (`SeparatedOCP.lean`) constructs an
    explicit $2$-periodic $m \in C^1(\mathbb{R}_+)$ with $\int_0^2 m > 0$ (`m(t) = 2 + \sin(\pi t)
    |\sin(\pi t)|`) and cubic bistable $\tilde{f}(p) = p(1-p)(p - 1/2)$ satisfying all hypotheses of
    Proposition 7 (`(H8)`–`(H11)`), yet `¬ HasJointC2Regularity (fun t p ↦ m t * ftilde p)`.
  - `Papers.arxiv_2601_08630.counterexampleCarryingCapacity_hasC2` and
    `Papers.arxiv_2601_08630.counterexampleCarryingCapacity_not_jointC2` (with existential witness
    `Papers.arxiv_2601_08630.exists_hasC2CarryingCapacity_not_jointC2` in `WolbachiaModel.lean`)
    construct a strictly positive $2$-periodic $K \in C^2(\mathbb{R}_+)$ satisfying `hyp_Kreg`
    (`HasC2CarryingCapacity counterexampleCarryingCapacity 2`) such that for every valid parameter
    tuple `params : WolbachiaParams`, `¬ HasJointC2Regularity (wolbachiaF params K)`.
- **Adjusted formulation & non-vacuity**:
  - Every ODE, Poincaré-map (`ContDiffOn ℝ 2 (poincareMap f T) (Icc 0 1)`), stability, and
    optimal control theorem in `arXiv:2601.08630v1` requires only the sharp regularity hypothesis
    `(H1')` (`HasSpatialC2Regularity f`: continuity of $f, \partial_p f, \partial_{pp} f$ on
    $\mathbb{R}_+ \times [0,1]$; proved automatically from `(H1)` via
    `HasJointC2Regularity.to_hasSpatialC2Regularity`, and bridged to `HasBistableODEHyps` via
    `hasBistableODEHyps_of_jointC2`).
  - Under `hyp_Kreg` alone (`HasC2CarryingCapacity K T`), `hasSpatialC2Regularity_wolbachiaF` proves
    `(H1')` (`HasSpatialC2Regularity`), and all downstream theorems in
    `SeparatedOCP.lean`, `WolbachiaModel.lean`, `WolbachiaPerturbation.lean`, and
    `WolbachiaApplication.lean` hold unconditionally. Non-vacuity on the smooth seasonal cosine
    carrying capacity `cosineCarryingCapacity 0.06 0.02 12` (which additionally satisfies `(H1)`)
    is witnessed by `defaultWolbachia_cosine_hypotheses` and
    `equalDeathWolbachia_cosine_optimal_releaseTime` (`WolbachiaApplication.lean`).

### 2. Unnormalized release-time boundedness in Theorem 1 (`main_results.tex:256`, `proofs_ocp.tex:231`)

- **Source claim**:
  - In `main_results.tex:256` and `proofs_ocp.tex:231` (`arXiv:2601.08630v1`), Theorem 1 states that
    the sequence of optimal release times $(t_0^{S*})_{S}$ (chosen in $[1/S, +\infty)$ with
    $p_S^*(t) = p_M^T(t)$ for $t \ge t_0^{S*}$ and $p_S^*(t) < p_M^T(t)$ for $t < t_0^{S*}$) is
    bounded and converges along a subsequence to a global minimizer of $K(\cdot) G(p_M^T(\cdot))$
    as $S \to +\infty$.
  - Because the ODE and carrying capacity are $T$-periodic and a single pulse of width $1/S$
    acting on $[t_0^S - 1/S, t_0^S]$ yields the exact same trajectory shifted by $n T$ whenever
    $t_0^S$ is replaced by $t_0^S + n T$ ($n \in \mathbb{N}$), the unnormalized admissibility
    condition $t_0^S \ge 1/S$ alone permits sequences of optimal release times diverging to $+\infty$.
- **Formal disproof (standard Lean axioms)**:
  - `Papers.arxiv_2601_08630.exists_unbounded_ocp_minimizer_seq` (`AsymptoticTheorem.lean`)
    proves under all standing hypotheses `(H1')`–`(H5)` that for any sequence `S_n → +∞`, there
    exists a sequence `t_unbdd : ℕ → ℝ` satisfying `t_unbdd → +∞` and, eventually, every
    unnormalized optimality condition (`1 / S_n n ≤ t_unbdd n`, `p_n (t_unbdd n) = p^T_M (t_unbdd n)`,
    `p_n = p^T_M` on `[t_unbdd n, +∞)`, and `p_n < p^T_M` on `[0, t_unbdd n)`).
- **Adjusted formulation & non-vacuity**:
  - Normalizing optimal release times to a single fundamental period `[1/S, 1/S + T]` restores both
    existence (`exists_optimalReleaseTime_period` in `AsymptoticMinimizer.lean`) and boundedness /
    subsequential convergence to a global minimizer of $K(\cdot) G(p_M^T(\cdot))$ on $[0, T]$
    (`theorem_OCP_asymptotic` and `tendsto_optimalReleaseTime_of_unique_minimizer` in
    `AsymptoticTheorem.lean`).
  - Non-vacuity of the amended theorem on the equal-death *Wolbachia* cosine model is witnessed by
    `equalDeathWolbachia_cosine_optimal_releaseTime` (`WolbachiaApplication.lean`).

## Source & Attribution

- **Title**: *Optimal Dirac controls for time-periodic bistable ODEs, application to population replacement*
- **Author(s)**: Grégoire Nadin, David Nahmani, Nicolas Vauchelet
- **Copyright**: Copyright © 2026 Grégoire Nadin, David Nahmani, Nicolas Vauchelet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.08630 (`arXiv:2601.08630v1`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Carriers

Built on canonical `Mathlib` ODE/calculus/measure/topology carriers and
`PaperLib.Analysis.ODE.Caratheodory` (using `TauCeti` absolutely continuous function and
interval-integral infrastructure).

## Module Inventory

| Module | Contents & Scope |
|:--- |:--- |
| `Papers/arxiv_2601_08630/Defs.lean` | Hypotheses `(H1)`/`(H1')`–`(H6)`, `(H7)` (`HasBistableMean`), `(H12)` (`HasC2CarryingCapacity`), ODE solution predicates, attractivity, principal eigenvalue `λ`, `G(p) = ∫₀ᵖ 1/g`, `G⁻¹`, Carathéodory control & jump problem predicates. |
| `Papers/arxiv_2601_08630/ControlSol.lean` | Uniform bounds, Carathéodory Lipschitz clamping, global well-posedness, `[0,1]`/`(0,1)`-invariance, comparison, cocycle, and single-/two-jump IVP well-posedness. |
| `Papers/arxiv_2601_08630/DiracConvergence.lean` | `L¹`-integrability of finite-width pulses, `jumpProfile`, Proposition 4 (`proposition_convergencep`, Eq. (4)), and two-pulse convergence `twoPulse_convergence` (Eq. (8)). |
| `Papers/arxiv_2601_08630/PoincareODE.lean` | Poincaré map `P`, shifted map `P̄`, displacements `Φ`/`Φ̄`, variational formula `P'(p^T(0)) = exp(-λ T)`, `C²([0,1])` regularity of `P`, and eigenvalue attractivity criteria. |
| `Papers/arxiv_2601_08630/PeriodicSolutions.lean` | Proposition 1 (`exists_isPeriodicOdefSol_Ioo`), Proposition 2 (`maximalPeriodicSol` / `minimalPeriodicSol`), Proposition 3 (`proposition_basins_attraction`), and `tendsto_one_iff_gt_maximalPeriodicSol`. |
| `Papers/arxiv_2601_08630/UniquenessRegimes.lean` | `C¹` derivative of `f_m`, small-period uniqueness (Proposition 5, `proposition_uniqueness`), Grönwall Poincaré stability `poincareMap_sub_le_of_partialP_sub_le`, and persistence (Proposition 6, `proposition_perturbed`). |
| `Papers/arxiv_2601_08630/SeparatedOCP.lean` | Separated nonlinearity `f(t,p) = m(t) f̃(p)`: Proposition 7 (`proposition_separation_var_unicite`), `isMinOn_separated_iff`, Lemma 1 (`lemma_decreasing_prop`), Proposition 8 (`proposition_2releases`), and Note 1 counterexample `exists_separated_C1_not_jointC2`. |
| `Papers/arxiv_2601_08630/AsymptoticOCP.lean` | Equilibrium objective `eqObjective`, infimal asymptotic effort `C^*`, admissible set `ℐ_S`, `optimalEffort` (`C_S^*`), and convergence `tendsto_optimalEffort` (`C_S^* → C^*`). |
| `Papers/arxiv_2601_08630/AsymptoticMinimizer.lean` | Period-shift invariance `controlSol_singlePulse_add_nat_mul_T`, joint continuity of endpoint map, openness of `ℐ_S`, and attainment `exists_optimalReleaseTime_period` on `[1/S, 1/S + T]`. |
| `Papers/arxiv_2601_08630/AsymptoticTheorem.lean` | Full Theorem 1 (`theorem_OCP_asymptotic`), unique-minimizer full convergence `tendsto_optimalReleaseTime_of_unique_minimizer`, and Note 2 disproof `exists_unbounded_ocp_minimizer_seq`. |
| `Papers/arxiv_2601_08630/WolbachiaModel.lean` | `WolbachiaParams`, `wolbachiaF`, `wolbachiaG`, `wolbachiaThetaBar`, verification of `(H1')`–`(H7)` under `HasC2CarryingCapacity`, Note 1 counterexample `counterexampleCarryingCapacity`, and `cosineCarryingCapacity`. |
| `Papers/arxiv_2601_08630/WolbachiaPerturbation.lean` | Equal-death reduction (Proposition 9, `proposition_death_rates_equal`) and small-mortality perturbation (Lemma 2, `lemma_ecart_solper_thetabar`, `|p^T_η(t) - θ̄_d| ≤ C₄ η`). |
| `Papers/arxiv_2601_08630/WolbachiaApplication.lean` | Proposition 10 (`proposition_etatendverszero`, subsequential convergence and `O(√η)` rate), `tendsto_one_of_unique_periodic_of_two_period_gt`, cosine half-period curvature, and concrete non-vacuity theorems. |

## Paper-to-Lean Correspondence & Scope Notes

- **Sections 1–3 (`main.tex`, `main_results.tex`, `proofs_wo_control.tex`, `proofs_ocp.tex`)**:
  - Standing hypotheses `(H1)`–`(H6)`, `HasSpatialC2Regularity` (`(H1')`), `(H7)` (`HasBistableMean`, `main_results.tex:276`), `(H8)`–`(H11)` (`main_results.tex:304-318`), and `(H12)` (`HasC2CarryingCapacity`, `application_wolbachia.tex:46`). Notice `(H5)` (`HasControlWeightHyp`) formalizes *"decreasing"* (`main_results.tex:132`, French *"décroissante"*) as `StrictAntiOn g (Icc 0 1)` so `1/g` is strictly positive and `G` is strictly increasing on `[0, 1)`.
  - Uncontrolled ODE analysis: Proposition 1 (`exists_isPeriodicOdefSol_Ioo`), Proposition 2 (`proposition_solutions_maximale_minimale`), Proposition 3 (`proposition_basins_attraction` + invariant band `odefFlow_mem_periodic_band`), Proposition 5 (`proposition_uniqueness`), Proposition 6 (`proposition_perturbed`), and Proposition 7 (`proposition_separation_var_unicite`).
  - Controlled ODE & asymptotic impulse limits: Proposition 4 (`proposition_convergencep`, `tendsto_controlSol_singlePulse`), two-release limit (`twoPulse_convergence`), Theorem 1 (`theorem_OCP_asymptotic`, `tendsto_optimalReleaseTime_of_unique_minimizer`), Lemma 1 (`lemma_decreasing_prop`), and Proposition 8 (`proposition_2releases`).
- **Section 4 (`application_wolbachia.tex`)**:
  - Formalizes the biological *Wolbachia* replacement parameters (`WolbachiaParams` and the bistability condition), model functions `f` and `g` (`wolbachiaF`, `wolbachiaG`), Proposition 9 (`proposition_death_rates_equal`), Lemma 2 (`lemma_ecart_solper_thetabar`), and Proposition 10 (`proposition_etatendverszero`, parts (i) and (ii)).
  - **Heuristic reduction & numerical simulations**: The informal asymptotic derivation reducing the coupled stage-structured *Wolbachia* population system to the scalar proportion ODE (Section 4) and the Python/Gekko/IPOPT numerical experiments (`application_wolbachia.tex:399-468`, Figures 1–3) are modeling/computational material rather than mathematical theorems; the underlying theoretical criterion used in the numerical optimization (`p(2T) > p(T) → lim p = 1`, `tendsto_one_of_unique_periodic_of_two_period_gt`), the seasonal carrying capacity `K(t) = 0.06 + 0.02 cos(2π t / 12)` (`cosineCarryingCapacity_isMinOn_half_period`, `cosineCarryingCapacity_second_deriv_half_period`), and exact verification of all standing assumptions on the benchmark parameters (`defaultWolbachia_cosine_hypotheses`, `equalDeathWolbachia_cosine_optimal_releaseTime`) are proved rigorously in `WolbachiaApplication.lean`.
- **Formalization notes (`## Formalization Notes`)**:
  - Two mathematical discrepancies in the source preprint are formally disproved and repaired in the formalization (see [Formalization Notes](#formalization-notes)):
    1. `(H1)` joint `C²` vs. `(H1')` spatial `C²` regularity in `main_results.tex:324` and `application_wolbachia.tex:161, 249` (`exists_separated_C1_not_jointC2`, `counterexampleCarryingCapacity_not_jointC2`, `exists_hasC2CarryingCapacity_not_jointC2`).
    2. Boundedness of unnormalized optimal release times `t₀^S ≥ 1/S` in Theorem 1 (`main_results.tex:256`, `proofs_ocp.tex:231`), disproved by `exists_unbounded_ocp_minimizer_seq` and repaired by period-normalization to `[1/S, 1/S + T]`.
