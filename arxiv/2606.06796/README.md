# Dynamics and Structure of Pull-In and Touchdown Behavior in Parallel-Plate Electrostatic MEMS Actuators via Geometric Approaches

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2606.06796v1` (`IchidaKakunoYamane-arxiv.tex`, compiled body lines 1–1870 ending at `\end{document}`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only, with zero `sorry`s and zero external axioms.

## Formalization Notes

All entries below refer to the compiled LaTeX body (lines 1–1870, excluding `%`-commented lines) of `IchidaKakunoYamane-arxiv.tex` (`arXiv:2606.06796v1`, Yu Ichida, Kyoichi Kakuno, Daisuke Yamane; because `\newtheorem{thm}[dfn]{Theorem}` shares the Section 2 counter with `Definition 2.1`, labels `thm:IKYsh-mr1` and `thm:IKYsh-mr2` compile as `Theorem 2.2` and `Theorem 2.3`, formalized under `theorem_2_1_*` and `theorem_2_2_*`). Every discrepancy is established on genuine positive physical parameters satisfying all standing assumptions of the preprint, paired with the repaired Lean formalization proved under standard Lean axioms.

### 1. Small-Damping Counterexamples to Unconditioned Global Convergence

- **Source location**: Section 2, `Theorem 2.2(ii)–(iii)` (`thm:IKYsh-mr1`, lines 304–316) and `Theorem 2.3(ii)–(iii)` (`thm:IKYsh-mr2`, lines 350–365); Subsection 4.5 (`sub:IKYsh-d5`, lines 1421–1433); Subsection 5.3 (`sub:IKYsh-dib3`, lines 1560–1565).
- **Note**: The compiled statements assert that whenever `K = 0` or `K < 0` (for `b = 0`) or `F(φ*) = 0` or `F(φ*) < 0` (for `b ≠ 0`), the initial-value problem `x(0) = 0`, `x'(0) = 0` admits a global solution converging to the equilibrium `x_eq = g/3`, `M`, or `x*` for *every* positive damping `c > 0`. In Subsections 4.5 and 5.3, the connecting-orbit discussion treats the trajectory from `(g, 0)` as automatically trapped in the basin of `(φ_eq, 0)` (remarking *"since g is small"* at line 1432, without a hypothesis on `c` or `g`). In reality, when `c > 0` is sufficiently small, the velocity gained from `0` to `x_eq` exceeds the remaining potential barrier or carries the trajectory past the unstable equilibrium `(φ_1, 0)` / `(φ*, 0)` to finite-time touchdown.
- **Lean counterexamples** (`Papers/arxiv_2606_06796/Counterexamples.lean`):
  - General two-stage potential-barrier theorem: `not_isGlobalMemsSolution_of_small_damping_barrier`.
  - Linear critical (`b = 0, K = 0`): `theorem_2_1_ii_small_damping_counterexample` at `(m, c, k, g, ε₀, S, V) = (1, 1/10000, 1, 1, 8/27, 1, 1)`.
  - Linear sub-critical (`b = 0, K < 0`): `theorem_2_1_iii_small_damping_counterexample` at `(1, 1/10000, 1, 1, 7/25, 1, 1)`.
  - Hard-spring critical (`b > 0, F(φ*) = 0`): `theorem_2_2_ii_hard_small_damping_counterexample` at `(m, c, k, b, g, ε₀, S, V) = (1, 1/10000, 1, 4, 1, 1/2, 1, 1)`.
  - Hard-spring sub-critical (`b > 0, F(φ*) < 0`): `theorem_2_2_iii_hard_small_damping_counterexample` at `(1, 1/10000, 1, 4, 1, 12/25, 1, 1)`.
  - Soft-spring critical (`b < 0, F(φ_*) = 0`): `theorem_2_2_ii_soft_small_damping_counterexample` at `(m, c, k, β, g, ε₀, S, V) = (1, 1/10000, 1, 1, 1, (-2808 + 1488√6)/3125, 1, 1)`.
  - Soft-spring sub-critical (`b < 0, F(φ_*) < 0`): `theorem_2_2_iii_soft_small_damping_counterexample` at `(1, 1/10000, 1, 1, 1, 6/25, 1, 1)`.
- **Amended statements in Lean** (`Papers/arxiv_2606_06796/MainTheorems.lean`):
  - Under the invariant-wedge damping condition `4 m (k + 3 max(0, b) (g - φ*)^2) ≤ c^2`: `theorem_2_1_ii_repaired`, `theorem_2_1_iii_repaired`, `theorem_2_2_ii_repaired`, and `theorem_2_2_iii_repaired`.
  - For arbitrary damping `c > 0` under a sub-dynamic potential-barrier hypothesis (`memsEnergy 0 0 < memsPotential (g - φ*)` or the exact saddle barrier `memsEnergy 0 0 < memsPotential (g - φ₁)`): `theorem_2_1_iii_subdynamic`, `theorem_2_2_iii_subdynamic`, and `theorem_2_2_iii_subdynamic_barrier`.

### 2. Upper Bound `M < 10g/27` in Theorem 2.3(iii) for `b > 0`

- **Source location**: Section 2, `Theorem 2.3(iii)` (`thm:IKYsh-mr2`, line 364).
- **Note**: For `b > 0` and `F(φ*) < 0`, the text prints `0 < M < 10g/27` for the limiting displacement `M = g - φ_2`. However, Proposition 3.1(ii) and Proposition 3.2(iii) establish `10g/27 < φ* < 2g/3`, so `g/3 < x* = g - φ* < 17g/27` and `φ_2 ∈ (φ*, g)` corresponds to `0 < M < x* < 17g/27`. When `F(φ*)` is slightly negative and `φ_2` is close to `φ*`, `M = g - φ_2` exceeds `10g/27`.
- **Lean counterexample** (`Papers/arxiv_2606_06796/Counterexamples.lean`): `theorem_2_2_iii_hard_upper_bound_counterexample` at `(m, c, k, b, g, ε₀, S, V) = (1, 12, 1, 10, 1, 4/5, 1, 1)`, where `F(φ*) < 0`, `4m(k + 3b(x*)^2) ≤ c^2`, the global solution converges to `M = 1 - φ_2`, and `10g/27 < M`.
- **Amended statement in Lean** (`Papers/arxiv_2606_06796/MainTheorems.lean`): `theorem_2_2_iii_repaired`, `theorem_2_2_iii_subdynamic`, and `theorem_2_2_iii_subdynamic_barrier` prove `0 < g - φ_2 < x*` together with `g/3 < x* < 17g/27` for `b > 0` (`hardCriticalX_bounds` and `hardStableX_bounds` in `GlobalConvergence.lean`).

### 3. Root Non-Uniqueness of `(2.3)` / `\tilde{G}(φ) = 0` on `(0, g)` for `b < 0`

- **Source location**: Section 2, `Theorem 2.3` preamble (`eq:IKYsh-mr3`, lines 334–338); Subsection 3.3, `Proposition 3.3(ii)` (`prop:IKYsh-bf1`, lines 751–755) and `Proposition 3.4(ii)` (`prop:IKYsh-bf2`, lines 801 and 831–841).
- **Note**: The preprint claims that for every `b ≠ 0`, `G(φ) = 0` (equivalently `\tilde{G}(φ) = 0` when `b = -β < 0`) has a *unique* real root in `(0, g)`, even while proving `\tilde{G}(0) = 2(kg - β g^3) < 0` and `\tilde{G}(\tilde{φ}_-) > 0` when `0 < k < β g^2` (lines 831–841), where `\tilde{φ}_- ∈ (0, 2g/3)` and `\tilde{G}(g) = -kg < 0`. Because `\tilde{G}(0) < 0`, `\tilde{G}(2g/3) = 4β g^3 / 27 > 0`, and `\tilde{G}(g) < 0`, `\tilde{G}` has *two* distinct roots in `(0, g)` whenever `0 < k < β g^2`: one in `(0, 2g/3)` and one in `(2g/3, g)`. (Note that the equilibrium classification of `F` on `(0, g)` still holds because `F` increases strictly from `0` to the lower root of `\tilde{G}`.)
- **Lean counterexamples** (`Equilibria.lean` and `Counterexamples.lean`): `pullbackPolyGTilde_two_roots_of_lt`, `pullbackPolyGTilde_counterexample` (`β = 1, k = 1/2, g = 1`), and `section_3_soft_critical_root_nonuniqueness_witness`.
- **Amended statements in Lean** (`Equilibria.lean`, `Touchdown.lean`, `MainTheorems.lean`): `existsUnique_root_pullbackPolyGTilde_Ioo_two_thirds` proves uniqueness on `(2g/3, g)` unconditionally for all `β, k, g > 0`; `existsUnique_root_pullbackPolyGTilde_of_le` proves uniqueness on `(0, g)` under `β g^2 ≤ k`; `theorem_2_2_i`, `theorem_2_2_ii_repaired`, and `theorem_2_2_iii_repaired` use the unique root `φ_* ∈ (2g/3, g)`.

### 4. Missing Mass Factor `m` in `F(2g/3) = K`

- **Source location**: Section 2, line 373.
- **Note**: Line 373 states `F(2g/3) = K`, where `K = (2m)^{-1} ε₀ S V^2 - (27m)^{-1} 4 k g^3` (line 292) and `F(φ) = k φ^3 - k g φ^2 + 2^{-1} ε₀ S V^2` for `b = 0` (`(2.4)`, line 341; `(3.3)`, line 412). Evaluating gives `F(2g/3) = m * K`, which equals `K` only when `m = 1` (signs are unaffected since `m > 0`).
- **Lean witness** (`Counterexamples.lean`): `section_2_pullback_two_thirds_mass_witness` at `m = 2, k = 1, g = 1, ε₀ = 1, S = 1, V = 1`.
- **Exact identity in Lean**: `pullback_two_thirds_linear` (`Model.lean`) and `pullbackPolyF_two_thirds_eq_mul_linearPullInConst` (`Equilibria.lean`).

### 5. Diagonalized `b = 0` Quadratic Coefficients in `(3.5)` (`eq:IKYsh-b02`)

- **Source location**: Subsection 3.1, equation `(3.5)` (`eq:IKYsh-b02`, lines 559–565).
- **Note**: In the diagonalized critical `b = 0` vector field for `(\tilde{φ}', \tilde{ψ}')`:
  1. `\tilde{φ}'` prints `-(9c)^{-1} 8 k g^5 \tilde{φ}\tilde{ψ}`; the exact coefficient is `-8 k g^3 / (9c)`.
  2. `\tilde{ψ}'` prints `+(3mc)^{-1}(6 k m g^3 - 4 c^2 g)\tilde{φ}\tilde{ψ}`; the exact coefficient is `(6 k m g - 4 c^2 g)/(3mc)`.
  3. `\tilde{ψ}'` prints `+(27mc)^{-1}(12 g^3 - 16 c^2 g^3)\tilde{ψ}^2`; the `12 g^3` term omits the factor `k m` (it should be `12 k m g^3`).
- **Lean witnesses** (`CenterManifoldNormalForm.lean` and `Counterexamples.lean`): `eq_IKYsh_b02_discrepancy_witness` and `section_3_1_diag_discrepancy_witness` at `(m, c, k, g, ε₀, S, V) = (1, 1, 2, 3, 16, 1, 1)`.
- **Amended identity in Lean** (`CenterManifoldNormalForm.lean`): `linearDiagVecField_eq_b02_repaired`.

### 6. Section 3.4 Normal Form (`f₁`, `(3.25)`–`(3.28)`) and Section 6.2 Factor-2 Discrepancy

- **Source location**: Subsection 3.4, `f₁` definition (line 957), diagonalized system `(3.25)` (`eq:IKYsh-sp2`, lines 1033–1039), center manifold `(3.27)` (`eq:IKYsh-sp4`, lines 1069–1072), reduced ODE `(3.28)` (`eq:IKYsh-sp5`, lines 1074–1077); Subsection 6.2 (`sub:IKYsh-pro2`, lines 1686–1699).
- **Note**:
  1. The printed formula for `f₁` (line 957) omits `+18 b g (φ*)^2 / m` from the quadratic Taylor expansion of `-F(φ* + \tilde{φ})/m`, which actually equals `-H(φ*)/m`.
  2. Under `P = (v₁, v₂)` with `v₁ = (1, 0)^T`, `v₂ = (1, -c/m)^T`, the exact diagonalized linear part is `(0, -m^{-1} c (φ*)^2 \hat{ψ})`. Equation `(3.25)` retains a spurious off-diagonal linear term `m^{-1} c (φ*)^2 \hat{ψ}` in `\hat{φ}'` and prints `-2 m^{-1} c (φ*)^2 \hat{ψ}` in `\hat{ψ}'`.
  3. Propagating this factor of `2` produces a spurious `1/2` in the quadratic center manifold `(3.27)` (`-H(φ*)/(2c(φ*)^2)` instead of `-H(φ*)/(c(φ*)^2)`) and reduced ODE `(3.28)` (`-H(φ*)/(2c)` instead of `-H(φ*)/c`), and propagates a spurious factor of `2` into the `s`-time asymptotic formula `2c / (-H(φ*) s + C₁₃)` in Subsection 6.2 (lines 1686–1699). Note that at `b = 0` (`φ* = 2g/3`, `H(2g/3) = kg`), the exact formulas match Section 3.1 and Subsection 6.1 (`φ(t(s)) - φ* ~ c / (H(φ*) s)`).
- **Lean witnesses** (`CenterManifoldNormalForm.lean` and `Counterexamples.lean`): `sourceCritF1_ne_repaired_witness`, `eq_IKYsh_sp4_sp5_discrepancy_witness`, `section_6_2_spurious_factor_two_discrepancy`, and `section_3_4_and_6_2_discrepancy_witness` at `(m, c, k, b, g, ε₀, S, V) = (1, 6, 9/4, 1, 3, 243/8, 1, 1)` (`φ* = 3/2`, `H(φ*) = 27/4`), where an actual global orbit satisfies `φ(t(s)) - 3/2 ~ 8/(9s)` and not `~ 16/(9s)`.
- **Amended theorems in Lean**: `critF1_eq_expanded`, `critDiagVecField_eq_sp2_repaired`, `critCM_tangency_isBigO`, `critCM_reducedODE_sub_isBigO` (`CenterManifoldNormalForm.lean`); `isEquivalent_desing_crit_of_tendsto` (`CenterManifold.lean`); `theorem_2_2_ii_repaired` (`MainTheorems.lean`).

### 7. Subsection 4.2 (`b = 0`, `\overline{U}_1` Chart Equilibria and Jacobian Stability)

- **Source location**: Subsection 4.2 (`sub:IKYsh-d2`, lines 1260–1280).
- **Note**:
  1. Line 1261 prints `x_± = (2m)^{-1} [c ± √(c^2 - 4km)]` with `+c` instead of `-c` (solving `-m^{-1} c x - m^{-1} k - x^2 = 0` at `λ = 0` requires `(-c ± √(c^2 - 4km))/(2m)`, as reflected in items `(ii)`–`(iii)` at lines 1266–1267).
  2. Lines 1272–1280 interchange the `(2, 2)` entries and stability types of `(0, x_-)` and `(0, x_+)`: at `(0, x_-)` the `(2, 2)` entry is `+√((c^2 - 4km)/m^2) > 0` (making `(0, x_-)` an unstable node since `-x_- > 0`), whereas at `(0, x_+)` the `(2, 2)` entry is `-√((c^2 - 4km)/m^2) < 0` (making `(0, x_+)` a saddle).
- **Lean witness** (`Counterexamples.lean`): `section_4_2_chartU1_discrepancy_witness` at `(m, c, k, g, ε₀, S, V) = (1, 3, 2, 1, 1, 1, 1)`.
- **Amended definitions and theorems in Lean** (`InfinityCharts.lean`): `chartU1EquilMinus`, `chartU1EquilPlus`, `chartU1FieldLinear_zero_eq_zero_iff_of_disc_gt`, `chartU1JacLinear_at_minus_eigs`, `chartU1JacLinear_at_plus_eigs`.

### 8. Subsection 4.4.1 (`b = 0`, `\overline{V}_2` Blow-Up Eigenvalues at `E*`)

- **Source location**: Subsection 4.4.1 (`sub:IKYsh-d4-1`, line 1374).
- **Note**: Line 1374 states that the Jacobian at `E* = (0, -m^{-1} ε₀ S V^2)` has multiple roots `-(2m)^{-1} ε₀ S V^2`. Differentiating `(4.4)` (`eq:IKYsh-d4`) yields distinct negative eigenvalues `-(2m)^{-1} ε₀ S V^2` and `-m^{-1} ε₀ S V^2`.
- **Lean witness** (`Counterexamples.lean`): `section_4_4_1_Estar_distinct_eigs_witness` at `(m, ε₀, S, V) = (1, 1, 1, 1)`, showing eigenvalues `-1/2` and `-1` (`-1/2 ≠ -1`).
- **Amended theorem in Lean** (`InfinityCharts.lean`): `blowupV2Lambda1JacLinear_at_Estar_eigs`.

### 9. Subsection 5.1 (`b ≠ 0`, `\overline{U}_1` Chart Rescaling, Signs, and Jacobians)

- **Source location**: Subsection 5.1 (`sub:IKYsh-dib1`, `eq:IKYsh-dib1`, lines 1445–1463).
- **Note**:
  1. Line 1445 prints the time rescaling `dτ/ds = λ^{-2}`, whereas `φ = 1/λ`, `ψ = x/λ^2` requires `dτ/ds = λ^{-3}` (`ds/dτ = λ^3`) to clear denominators.
  2. Line 1449 (`(5.1)`) prints `-m^{-1} [c λ x - b + 3 g b λ - (3 g^2 b + k) λ^2 + g(k + b g^2) λ^3 - 2^{-1} ε₀ S V^2 λ^5] - 2 x^2`; all terms inside `-m^{-1}[...]` after `c λ x` carry inverted signs relative to the pullback of `(3.2)` (`eq:IKYsh-f2`), which is `-m^{-1}[c λ x + b - 3 g b λ + (3 g^2 b + k) λ^2 - g(k + b g^2) λ^3 + 2^{-1} ε₀ S V^2 λ^5] - 2 x^2`.
  3. Lines 1459–1461 print the `(2, 2)` Jacobian entry at `(0, ±√(-b/(2m)))` as `∓√(-b/(2m))` instead of `∓4√(-b/(2m))` (omitting the factor `4` from `∂/∂x(-2x^2) = -4x`), and print the `(2, 1)` entry as `-m^{-1} c √(-b/(2m)) + 3 m^{-1} g b` for both signs instead of `-(c x - 3 g b)/m`.
- **Lean witness** (`Counterexamples.lean`): `section_5_1_chartU1_nonlinear_discrepancy_witness` at `(m, c, k, b, g, ε₀, S, V) = (1, 1, 1, -2, 1, 1, 1, 1)`.
- **Amended theorems in Lean** (`InfinityCharts.lean`): `hasDerivAt_chartU1_nonlinear`, `chartU1FieldNonlinear`, `chartU1JacNonlinear`, `chartU1JacNonlinear_at_neg_eigs`, `chartU1JacNonlinear_at_pos_eigs`.

## Source & Attribution

- **Title**: *Dynamics and structure of pull-in and touchdown behavior in parallel-plate electrostatic MEMS actuators via geometric approaches*
- **Author(s)**: Yu Ichida, Kyoichi Kakuno, Daisuke Yamane
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2606.06796v1 (`arXiv:2606.06796v1`); arXiv math.DS (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*Source note*: This formalization is based on the LaTeX source `IchidaKakunoYamane-arxiv.tex` of `arXiv:2606.06796v1`. Every mathematical definition, differential equation, chart change of variables, equilibrium, Jacobian, blow-up, and asymptotic argument is stated explicitly in the compiled TeX text.

## Scope & Disclosed Statement Repairs

All definitions, theorems, propositions, local chart pullbacks, blow-ups, normal forms, and asymptotic results in Sections 1–6 of `IchidaKakunoYamane-arxiv.tex` are formalized faithfully on genuine `ℝ`-valued ODE solutions (`HasDerivWithinAt`/`HasDerivAt`), `Matrix (Fin 2) (Fin 2) ℝ` spectra, `EuclideanSpace ℝ (Fin 3)` Poincaré embeddings, and `Filter`/`Asymptotics` predicates under standard Lean axioms.

Where the compiled preprint contains mathematical discrepancies, this formalization both proves Lean counterexamples on positive physical parameters and formalizes the sharp amended theorems (note that in the compiled TeX, `thm:IKYsh-mr1` and `thm:IKYsh-mr2` share the Section 2 counter with `Definition 2.1` and thus compile as `Theorem 2.2` and `Theorem 2.3`; the corresponding Lean declarations retain `theorem_2_1_*` and `theorem_2_2_*` names):

1. **Damping condition for global convergence (`Theorems 2.2(ii)–(iii)`, `2.3(ii)–(iii)`, Subsections 4.5, 5.3)**: the preprint asserts global existence and convergence for every positive damping `c > 0`, which fails for sufficiently small `c > 0` (`Counterexamples.lean`). `MainTheorems.lean` proves global convergence both under the invariant-wedge damping condition `4 m (k + 3 max(0, b) (g - φ*)^2) ≤ c^2` (`theorem_2_1_ii_repaired`, `theorem_2_1_iii_repaired`, `theorem_2_2_ii_repaired`, `theorem_2_2_iii_repaired`) and for arbitrary `c > 0` under the sub-dynamic potential-barrier hypothesis (`theorem_2_1_iii_subdynamic`, `theorem_2_2_iii_subdynamic`, and the exact saddle barrier `theorem_2_2_iii_subdynamic_barrier`).
2. **Upper bound in `Theorem 2.3(iii)` (`b > 0`)**: the source states `0 < M < 10g/27`, which can be exceeded (`theorem_2_2_iii_hard_upper_bound_counterexample`); the sharp bound is `0 < M < x* < 17g/27`.
3. **Soft-spring critical root uniqueness (`b = -β < 0`)**: `\tilde{G}(φ) = 0` has two distinct roots in `(0, g)` whenever `0 < k < β g^2` (`pullbackPolyGTilde_counterexample`), and a unique root in `(2g/3, g)` unconditionally (`existsUnique_root_pullbackPolyGTilde_Ioo_two_thirds`).
4. **Algebraic, spectral, and factor-2 discrepancies**: the missing mass factor in `F(2g/3) = m * K`, quadratic coefficients in `(3.5)` (`eq:IKYsh-b02`), `f_1` and factor-2 discrepancies in Section 3.4 `(3.25)`–`(3.28)` / Section 6.2 (`φ(t(s)) - φ* ~ c / (H(φ*) s)`), `Ū_1` chart equilibria/Jacobians in Section 4.2, distinct eigenvalues at `E*` in Section 4.4.1, and time rescaling/signs/Jacobian entries in Section 5.1 are amended in the main modules and witnessed in `Counterexamples.lean`. Full details appear in `## Formalization Notes`.

## Module Overview & Source Correspondence

| Module | Source sections & labels | Key declarations |
|:--- |:--- |:--- |
| [`Model.lean`](Papers/arxiv_2606_06796/Model.lean) | Sec. 1 `(1.1)`–`(1.8)`, Sec. 2 Def. `2.1`, `(2.2)`, Sec. 3 `(3.1)`–`(3.3)` | `memsAccel`, `memsVecField`, `gapVecField`, `desingVecField`, `linearPullInConst`, `pullInVoltage`, `memsPotential`, `memsEnergy`, `IsMemsPhaseSolution`, `IsMemsSolution`, `IsGlobalMemsSolution`, `IsTouchdownSolution`, `IsGapSolution`, `IsDesingSolution`, `exists_local_memsPhaseSolution`, `exists_global_or_touchdownApproach` |
| [`Equilibria.lean`](Papers/arxiv_2606_06796/Equilibria.lean) | Sec. 3, Subsec. `3.1` (`sub:IKYsh-f0`), Subsec. `3.2` (`prop:IKYsh-f1`, `prop:IKYsh-f2`), Subsec. `3.3` (`prop:IKYsh-bf1`, `prop:IKYsh-bf2`), Subsec. `3.4` (`prop:IKYsh-sp1`, `prop:IKYsh-sp2`) | `pullbackPolyF`, `pullbackPolyG`, `pullbackPolyGTilde`, `pullbackPolyH`, `desingJacobian`, `linearEquil_*`, `hardCriticalPhi`, `hardEquil_*`, `softCriticalPhi`, `existsUnique_root_pullbackPolyGTilde_Ioo_two_thirds`, `pullbackPolyGTilde_two_roots_of_lt`, `softEquil_*`, `pullbackPolyH_hardCriticalPhi_pos`, `pullbackPolyH_softCriticalPhi_pos` |
| [`InfinityCharts.lean`](Papers/arxiv_2606_06796/InfinityCharts.lean) | Sec. 4 (`sub:IKYsh-d1`–`sub:IKYsh-d4`), Sec. 5 (`sub:IKYsh-dib1`–`sub:IKYsh-dib2`) | `poincareMapPos`, `poincareMapNeg`, `chartProjPos`, `chartProjNeg`, `chartU1FieldLinear`, `hasDerivAt_chartU1_linear`, `chartU1JacLinear`, `chartU2FieldLinear`, `chartV2FieldLinear`, `blowupV2Lambda1Linear`, `blowupV2Lambda1JacLinear_at_Estar_eigs`, `blowupV2XNeg1Linear`, `chartU1FieldNonlinear`, `hasDerivAt_chartU1_nonlinear`, `chartU1JacNonlinear`, `chartV2FieldNonlinear`, `blowupV2Lambda1Nonlinear`, `blowupV2XSignNonlinear` |
| [`Touchdown.lean`](Papers/arxiv_2606_06796/Touchdown.lean) | Thm. `2.2(i)`, `(2.1)`, Thm. `2.3(i)`, Subsec. `4.5`, `5.3`, `6.1`, `6.2` | `touchdownLeadingCoeff`, `criticalPhi`, `IsMemsPhaseSolution.vel_pos_of_pullbackPolyF_pos`, `IsMemsSolution.tendsto_deriv_atTop_of_tendsto_gap`, `IsMemsSolution.touchdown_asymptotic_of_tendsto_gap`, `theorem_2_1_i`, `theorem_2_1_i_of_pullInVoltage_lt`, `theorem_2_2_i_hard`, `theorem_2_2_i_soft`, `theorem_2_2_i`, `theorem_touchdown_unified` |
| [`CenterManifoldNormalForm.lean`](Papers/arxiv_2606_06796/CenterManifoldNormalForm.lean) | Sec. 3.1 `(3.4)`–`(3.7)` & Sec. 3.4 `(3.24)`–`(3.28)` | `shiftedDesingVecField`, `linearDiagCoord`, `linearDiagVecField_eq_b02_repaired`, `linearTildeCM_tangency_isBigO`, `linearCM_reducedODE_sub_isBigO`, `critDiagCoord`, `critDiagVecField_eq_sp2_repaired`, `critHatCM_tangency_isBigO`, `critCM_tangency_isBigO`, `critCM_reducedODE_sub_isBigO` |
| [`CenterManifold.lean`](Papers/arxiv_2606_06796/CenterManifold.lean) | Sec. 6.1–6.2 (`Thm. 2.2(ii)`, `2.3(ii)` asymptotics) | `isBigO_sub_inv_of_tendsto_crit`, `isCenterEquationSolution_of_crit_wedge`, `exists_global_desingSolution_of_tendsto_crit`, `isEquivalent_desing_crit_of_tendsto`, `linear_crit_isEquivalent`, `hard_crit_isEquivalent`, `soft_crit_isEquivalent` |
| [`GlobalConvergence.lean`](Papers/arxiv_2606_06796/GlobalConvergence.lean) | Sec. 2 localization, Subsec. `4.5`, `5.3`, Sec. 6 | `exists_global_or_isTouchdown`, `invariant_wedge_phase`, `invariant_wedge`, `global_convergence_of_wedge`, `asymptotic_inv_of_wedge`, `memsSolution_lt_of_energy_barrier`, `global_convergence_of_subdynamic_energy` |
| [`MainTheorems.lean`](Papers/arxiv_2606_06796/MainTheorems.lean) | Repaired Thms. `2.2(ii)`–`(iii)`, `2.3(ii)`–`(iii)` & Sec. 6 | `theorem_2_1_ii_repaired`, `theorem_2_1_iii_repaired`, `theorem_2_1_iii_subdynamic`, `theorem_2_2_ii_repaired`, `theorem_2_2_iii_repaired`, `theorem_2_2_iii_subdynamic`, `theorem_2_2_iii_subdynamic_barrier` |
| [`Counterexamples.lean`](Papers/arxiv_2606_06796/Counterexamples.lean) | Counterexamples, discrepancy witnesses, non-vacuity | `not_isGlobalMemsSolution_of_small_damping_barrier`, `theorem_2_*_small_damping_counterexample`, `theorem_2_2_iii_hard_upper_bound_counterexample`, `section_*_witness`, `joint_nonvacuity_*` |

## Intended-Domain Non-Vacuity

All headline theorems are instantiated on concrete positive physical parameters `(m, c, k, b, g, ε₀, S, V)` across linear (`b = 0`), hard (`b > 0`), and soft (`b < 0`) springs in [`Counterexamples.lean`](Papers/arxiv_2606_06796/Counterexamples.lean):

- `joint_nonvacuity_linear_touchdown`: instantiates `theorem_2_1_i` and `theorem_2_1_i_of_pullInVoltage_lt` at `(1, 1, 1, 0, 1, 1, 1, 1)`.
- `joint_nonvacuity_linear_global`: instantiates `theorem_2_1_ii_repaired`, `theorem_2_1_iii_repaired`, and `theorem_2_1_iii_subdynamic` (with small damping `c = 1/10`).
- `joint_nonvacuity_nonlinear_touchdown`: instantiates `theorem_2_2_i_hard`, `theorem_2_2_i_soft`, `theorem_2_2_i`, and `theorem_touchdown_unified` at `b = 4, -1, 0`.
- `joint_nonvacuity_nonlinear_global` & `joint_nonvacuity_nonlinear_subdynamic_barrier`: instantiate `theorem_2_2_ii_repaired`, `theorem_2_2_iii_repaired`, `theorem_2_2_iii_subdynamic`, and `theorem_2_2_iii_subdynamic_barrier` across both `b = 4 > 0` and `b = -1 < 0` (including `(m, c, k, b, g, ε₀, S, V) = (1, 1/10, 1, 4, 1, 100/243, 1, 1)` where `memsPotential(x*) < memsEnergy(0, 0) < memsPotential(g - φ₁)`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2606_06796
lake exe axioms --module Papers.arxiv_2606_06796
```
