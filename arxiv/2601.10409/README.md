# Formalization of *Tight bounds on recurrence time in closed quantum systems* (`arXiv:2601.10409v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marcin Kotowski and Michał Oszmaniec, *"Tight bounds on recurrence time in
closed quantum systems"* (`arXiv:2601.10409v3`), proved entirely under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2601_10409`.

## Source & Attribution

- **Title**: *Tight bounds on recurrence time in closed quantum systems*
- **Author(s)**: Marcin Kotowski, Michał Oszmaniec
- **Copyright**: Copyright © 2026 Marcin Kotowski, Michał Oszmaniec (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.10409 (`arXiv:2601.10409v3`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes)
  are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by
  or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, propositions, lemmas, theorems, and
constructive sharpness/counterexample results across `PRL_main.tex`, `PRL_appendix.tex`, and
`PRL_supplement.tex` of `arXiv:2601.10409v3`, stated on canonical `Mathlib` and `PaperLib`
carriers (`EuclideanSpace ℂ (Fin d)`, `Matrix.IsHermitian`, `Matrix.unitaryGroup`,
`Matrix.traceNorm` from `PaperLib.LinearAlgebra.TraceNorm.DaySo`, `MeasureTheory.pdf.IsUniform`,
`ProbabilityTheory.iIndepFun`, `ProbabilityTheory.HasSubgaussianMGF`,
`EuclideanSpace.volume_ball`, and `UnitAddTorus.exists_pos_abs_mul_sub_sub_lt` in
`PaperLib.Dynamics.Torus.KroneckerContinuous`):

- General metric-space exit times, recurrence times, subsequent recurrence times, packing/covering
  numbers, covering-packing bounds (`eq:pack-cov` left inequality + half-scale repair + `[0, 1]`
  counterexample), covering monotonicity under distance-nonincreasing maps (`eq:ncov-P`), and
  isometric-flow bounds (`prop:t+N`, `eq:subseq-packing`).
- Finite-dimensional pure quantum states, rank-one projectors, Schatten-1 trace norm equivalence
  `(1 / 2) ‖|ψ⟩⟨ψ| - |φ⟩⟨φ|‖₁ = √(1 - |⟨ψ | φ⟩|²)` via `Matrix.traceNorm`, Bures and projective
  Euclidean distance comparison (`eq:dtr-hs`), state-torus packing bounds
  (`N_pack(𝕋_{ψ₀}, ε) ≤ (2π / ε + 1)^{d - 1}`, `lm:packing-T`), half-packing bound
  `2 · N_pack(𝕋_{ψ₀}, ε) ≤ (2π / ε + 1)^{d - 1}` for `d ≥ 3, 0 < ε < 1 / 4`, Theorem 1 first
  (`t_rec(ε) ≤ t_exit(ε) · (2π / ε + 1)^{d - 1}`) and `k`-th
  (`t_rec^{(k)}(ε) ≤ k · t_exit(2ε) · (4π / ε + 1)^{d - 1}`) recurrence bounds
  (`th:recurrence-main-prl`), effective-support reductions (`+ 2√δ` in `eq:reduceddistances`,
  `(4π / ε + 1)^{d_supp(ε² / 16) - 1}` in `eq:recurrence-states-abstract-reduced`, plus
  `d = 2` sharpness showing why `+ √(2δ)` fails), and the Appendix Remark 1 two-timescale qutrit
  slow-recurrence separation (`rm:torus-slow`).
- Inverse quantum speed limit (`th:exit-time-bound-prl`, including the non-eigenstate variance
  equivalence `0 < Δ(H²)`), double-commutator operator-norm bound (`lm:norm-XH-prl`), concrete
  state recurrence bound (`t_rec(ε) ≤ (ε / √(2 Δ(H²))) · (2π / ε + 1)^{d - 1}`,
  `eq:recurrence-states-concrete`), linear and exact `arcsin` Mandelstam–Tamm lower bounds
  (`PRL_main.tex:309`), and rational-independence exit-time criterion (`PRL_supplement.tex`,
  Section V).
- Unitary channels on canonical `QuantumChannelSpace d` (`QuantumInformation.IsQuantumChannel` linear
  maps equipped with the Kitaev–Watrous diamond norm `channelDiamondNorm` via
  `QuantumInformation.blockLift` and `Matrix.traceNorm`, wrapping unitary conjugation
  `QuantumInformation.krausConjLinearMap`), pure-state and ancilla-stabilized diamond distances and
  projective operator-norm distance (`eq:distancesDEF`, `eq:equivDISTANCE`), general unitary
  spectral diagonalization, general Hermitian Hamiltonian unitary evolution, Lemma S3, Lemma S4
  (`N_pack(𝒰_U, ε) ≤ (4π / ε + 1)^{d - 1}`), Theorem S1 (`th:recurrence-unitary`), and genuine
  tensor-sum multiparticle non-interacting Hamiltonians via `Matrix.multiKroneckerSum`,
  `Matrix.kroneckerPower`, and `Matrix.piKronecker` (`eq:nonInteractingHamiltonian`,
  `eq:free_recurrence`).
- Random Hermitian Hamiltonians with i.i.d. `Uniform([-1, 1])` eigenvalues, Hoeffding moment
  concentration (`prop:texit-bound`, `prop:eff-support-hk`), short-time separation (`prop:200`,
  `prop:200-eta`), Gaussian-integral Euclidean ball volume estimates, torus-density geometric tail
  bounds (`(80ε)^{d - 1}` in Proposition S5 `th:geometric-bound` and `(160ε)^{d - 2}` in
  Proposition S8 `prop:eta-bound`), and exponential lower bounds on recurrence time for uniform
  superpositions (`t_rec(ε) > (1 / (300ε))^{d - 2}`, `t_exit(ε) < 6ε`, and
  `t_rec(ε) > (1 / 6) t_exit(ε) (1 / (300ε))^{d - 1}` in Theorems S2 and 3) and small-effective-dimension
  states (`t_rec(ε) > (1 / (600ε))^{d - 3}` in Theorem S3 `th:lower-bound-random-eta`), together
  with joint non-vacuity theorems on `uniformCubeMeasure 1200` and `uniformCubeMeasure 2000`.

*Note on physical discussion*: The qualitative remarks on quadratic fermionic Hamiltonians on Fock
space (`PRL_main.tex:473`) and open problems (`PRL_main.tex:476-480`) are informal prose
observations without numbered theorem statements in the source. Discrepancies identified between
verbatim `arXiv:2601.10409v3` statements and mathematically valid statements (`\eqref{eq:pack-cov}`,
Propositions S4/S7, and Proposition S9; note that the `v1` effective-support discrepancies were
resolved by the authors in `v3`) are documented with compiling counterexamples and sharp repairs in
[Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents & Source Labels |
| :--- | :--- |
| [`Papers/arxiv_2601_10409.lean`](Papers/arxiv_2601_10409/) | Umbrella module re-exporting all submodules |
| [`MetricRecurrence.lean`](Papers/arxiv_2601_10409/MetricRecurrence.lean) | Exit/recurrence times, packing/covering numbers, `eq:pack-cov` bounds & `[0, 1]` counterexample, covering monotonicity `eq:ncov-P`, isometric flows (`eq:def-exit-time`, `eq:def-rec-time`, `eq:pack-cov`, `prop:t+N`, `eq:subseq-packing`) |
| [`QuantumSetup.lean`](Papers/arxiv_2601_10409/QuantumSetup.lean) | Pure states, fidelity, Schatten-1 `Matrix.traceNorm` vs trace distance, Bures & projective distances, Hamiltonian moments (`eq:dtr-hs`) |
| [`StateRecurrence.lean`](Papers/arxiv_2601_10409/StateRecurrence.lean) | State torus packing `(2π / ε + 1)^{d - 1}`, Theorem 1 first/`k`-th recurrence (`eq:torus-def`, `eq:l2-phases`, `lm:packing-T`, `th:recurrence-main-prl`) |
| [`ConcreteStatePacking.lean`](Papers/arxiv_2601_10409/ConcreteStatePacking.lean) | Half-packing bound `2 · N_pack(𝕋_{ψ₀}, ε) ≤ (2π / ε + 1)^{d - 1}` for `d ≥ 3, 0 < ε < 1 / 4` (`eq:recurrence-states-concrete`) |
| [`EffectiveSupportRecurrence.lean`](Papers/arxiv_2601_10409/EffectiveSupportRecurrence.lean) | Effective support, `+ 2√δ` reduced-distance bound (`eq:reduceddistances`) + `d = 2` sharpness bound, `eq:recurrence-states-abstract-reduced` (`(4π / ε + 1)^{d_supp(ε² / 16) - 1}`) |
| [`EffectiveSupportRemarks.lean`](Papers/arxiv_2601_10409/EffectiveSupportRemarks.lean) | Appendix Remark 1 (`rm:torus-slow`) two-timescale qutrit slow-recurrence separation |
| [`InverseSpeedLimit.lean`](Papers/arxiv_2601_10409/InverseSpeedLimit.lean) | Double commutator, non-eigenstate variance equivalence, second-derivative fidelity integration, inverse quantum speed limit, linear Mandelstam–Tamm (`th:exit-time-bound-prl`, `eq:f2ndt`–`eq:ft-fidelity1`) |
| [`ExitTimeAndConcreteRecurrence.lean`](Papers/arxiv_2601_10409/ExitTimeAndConcreteRecurrence.lean) | `‖X_H‖_∞` operator-norm bound (`lm:norm-XH-prl`), concrete recurrence bound (`eq:recurrence-states-concrete`), exact `arcsin` Mandelstam–Tamm bound, Proposition S9 rational-independence criterion + counterexamples |
| [`UnitaryRecurrence.lean`](Papers/arxiv_2601_10409/UnitaryRecurrence.lean) | Canonical `QuantumChannelSpace d` (`QuantumInformation.IsQuantumChannel`, `channelDiamondNorm` via `QuantumInformation.blockLift` & `Matrix.traceNorm`, `QuantumInformation.krausConjLinearMap`), projective vs diamond distance (`eq:distancesDEF`, `eq:equivDISTANCE`), ancilla-variational equality, diagonal Lemma S3/S4 (`(4π / ε + 1)^{d - 1}`), diagonal Theorem S1 (`th:recurrence-unitary`), diagonal unitary embeddings |
| [`GeneralUnitaryRecurrence.lean`](Papers/arxiv_2601_10409/GeneralUnitaryRecurrence.lean) | General unitary channels on `Matrix.unitaryGroup (Fin d) ℂ` (`unitaryChannelOfMatrix` in `QuantumChannelSpace d`), general projective and canonical `channelDiamondNorm` variational identity (`eq:distancesDEF`, `eq:equivDISTANCE`), unitary spectral diagonalization, general-`H` Lemma S3/S4 and Theorem S1 (`th:recurrence-unitary`) |
| [`FreeRecurrence.lean`](Papers/arxiv_2601_10409/FreeRecurrence.lean) | Tensor-sum `H_n` (`eq:nonInteractingHamiltonian`, bridged to `Matrix.multiKroneckerSum`), `e^{-it H_n} = (e^{-it H})^{⊗ n}` (`Matrix.kroneckerPower`, `Matrix.piKronecker`), canonical `channelDiamondNorm` tensor bounds, `eq:free_recurrence` |
| [`RandomHamiltonianSetup.lean`](Papers/arxiv_2601_10409/RandomHamiltonianSetup.lean) | `IsUniformEigenvalues`, `uniformCubeMeasure`, effective dimension (`eq:deff`), Hoeffding (`eq:Hoeffding`), Props S2, S6, S4, S7 + `d = 800` counterexample |
| [`RandomHamiltonianGeometric.lean`](Papers/arxiv_2601_10409/RandomHamiltonianGeometric.lean) | `vol(B(0, √d)) ≤ (√(2πe))^d < 5^d`, torus-density lattice-packing tail bounds (`(80ε)^{d - 1}` in Prop S5 `th:geometric-bound` and `(160ε)^{d - 2}` in Prop S8 `prop:eta-bound`) |
| [`RandomHamiltonianLowerBound.lean`](Papers/arxiv_2601_10409/RandomHamiltonianLowerBound.lean) | Unitary-eigenbasis `spectralHamiltonian`, exponential lower bounds (Thms S2, 3, S3 for `ε < 1 / 300` and `ε < 1 / 600`), `uniformCubeMeasure 1200` and `uniformCubeMeasure 2000` non-vacuity witnesses |

## Formalization Notes

All items below refer to compiled text of Marcin Kotowski and Michał Oszmaniec, *"Tight bounds on
recurrence time in closed quantum systems"* (`arXiv:2601.10409v3`). Each discrepancy is accompanied
by a compiling counterexample inside `Papers/arxiv_2601_10409/` under standard Lean axioms and a
proved sharp repair. (Earlier `v1` discrepancies in the effective-support triangle inequality and
exponents were resolved by the authors in `v3`, with the `d = 2` reduced-distance sharpness example
retained in `EffectiveSupportRecurrence.lean`.)

1. **Packing–covering inequality (`PRL_appendix.tex:14`, )**
   - *Source claim*: Equation `\eqref{eq:pack-cov}` states `N_cov(X, 2ε) ≤ N_pack(X, ε) ≤ N_cov(X, ε)`
     using the definitions at `PRL_appendix.tex:8-9`, where `ε`-packings satisfy `d(x, y) ≥ ε` for
     distinct points and `ε`-coverings use open balls `B(x, ε)` centered in `X`.
   - *Discrepancy*: The right inequality `N_pack(X, ε) ≤ N_cov(X, ε)` fails under open-ball
     covering and `≥ ε` separation (an open ball `B(z, ε)` can contain two boundary points at
     distance `< 2ε`, or distance `= ε` when `ε` equals the diameter): on `S = [0, 1] ⊆ ℝ` with
     `ε = 1`, `{1 / 2}` is an internal `1`-covering (`N_cov(S, 1) = 1`, since `|x - 1 / 2| ≤ 1 / 2 < 1`
     for every `x ∈ [0, 1]`), whereas `{0, 1}` is a `1`-packing (`N_pack(S, 1) = 2`), so
     `N_pack(S, 1) = 2 > 1 = N_cov(S, 1)`.
   - *Counterexample & repairs (`MetricRecurrence.lean`)*: Formalized in
     `counterexample_packingNumber_le_coveringNumber`. The true relations proved in
     `MetricRecurrence.lean` are `coveringNumber_le_packingNumber` (`N_cov(S, ε) ≤ N_pack(S, ε)`),
     the literal left inequality `coveringNumber_two_mul_le_packingNumber`
     (`N_cov(S, 2ε) ≤ N_pack(S, ε)`), and the sharp right-hand covering comparison
     `packingNumber_le_coveringNumber_half` (`N_pack(S, ε) ≤ N_cov(S, ε / 2)`).

2. **Scale threshold and interval endpoints in Propositions S4 and S7 (`PRL_supplement.tex:229-231, 465-467`, , )**
   - *Source claim*: Propositions S4 and S7 state that for any `ε < A₂ = 1 / 9` and
     `T = √2 / 9`, with probability at least `1 - 5 exp(-d / 400)` (respectively
     `1 - 5 exp(-d_eff / 400)`), both `t_exit(ε) < T` and `D_tr(ψ₀, ψ_t) > ε` for every
     `t ∈ [t_exit(ε), T]`.
   - *Discrepancy*:
     1. At the left endpoint `t = t_exit(ε)`, continuity of the evolution forces
        `D_tr(ψ₀, ψ_{t_exit(ε)}) = ε`, so strict inequality `> ε` holds on `(t_exit(ε), T]` rather
        than `[t_exit(ε), T]`.
     2. Under `ε < 1 / 9` alone (e.g., `ε = 1 / 10`), the exit time satisfies the lower bound
        `t_exit(ε) ≥ ε / √⟨H²⟩`. Since `E⟨H²⟩ = 1 / 3` concentrates tightly around `1 / 3` by
        Hoeffding's inequality, `t_exit(1 / 10) ≥ (1 / 10) / √(81 / 200) = √2 / 9 = T` holds with
        overwhelming probability (exceeding `1 - 5 exp(-4)` at `d = 800`), so `t_exit(1 / 10) < T`
        holds with probability strictly less than `1 - 5 exp(-800 / 400)`.
   - *Counterexample & repairs (`InverseSpeedLimit.lean`, `RandomHamiltonianSetup.lean`)*:
     `counterexample_prop200_exitTime_lt` disproves the `t_exit(ε) < T` bound under `ε < 1 / 9` at
     `d = 800, ε = 1 / 10` on `uniformCubeMeasure 800`. The separation claim itself holds for all
     `0 < ε < 1 / 9` in the form `√2 / 9 < t_exit(1 / 9)` and `D_tr(ψ₀, ψ_t) > ε` on
     `(t_exit(ε), max (t_exit(ε)) (√2 / 9)]` (`prop_200_separation`, `prop_200_eta_separation`), and
     the full assertion `t_exit(ε) < T ∧ ∀ t ∈ (t_exit(ε), T], ε < D_tr(ψ₀, ψ_t)` holds whenever
     `0 < ε ≤ 1 / (9√10)` (since `2√5 · (1 / (9√10)) = √2 / 9`; `prop_200`, `prop_200_eta`), which
     covers the parameter ranges `ε < 1 / 300` and `ε < 1 / 600` used in Theorems S2, 3, and S3.

3. **Unsquared right-hand side and boundary equality in Proposition S9 (`PRL_supplement.tex:519-524, 558`)**
   - *Source claim*: Under `ℚ`-linearly independent eigenvalues of `H`, Proposition S9 states that
     `t_exit(ε)` is finite if and only if `1 - ε² ≥ max{2 max_k |a_k|² - 1, 0}` (`PRL_supplement.tex:522`,
     with the proof mid-way correctly writing `(2 p₁ - 1)²` and dropping the square in the displayed
     formula at `522` and `558`).
   - *Discrepancy*:
     1. In the displayed necessary and sufficient condition (`PRL_supplement.tex:522, 558`), the
        square on `(max (2 |a_k|² - 1) 0)²` is omitted: in `d = 2` with `λ = (1, √2)`,
        `a = (√3 / 2, 1 / 2)`, and `ε = √(5 / 8)`, `t_exit(ε)` is finite (attained at
        `t = π / (√2 - 1)`) even though `1 - ε² = 3 / 8 < 1 / 2 = max(2 |a₀|² - 1, 0)`.
     2. Even with the square restored, non-strict inequality `(max (2 |a_k|² - 1) 0)² ≤ 1 - ε²`
        does not imply finite exit time in general: equality on the torus infimum `M(H, ψ₀)` need
        not be attained at any finite time `t > 0` when the eigenvalues are `ℚ`-linearly
        independent. Specifically, in `d = 3` with `λ = (1, √2, √3)`,
        `a = (√(3 / 5), √(1 / 5), √(1 / 5))`, and `ε = √(24 / 25)`, the boundary condition holds
        with equality `(max (2 |a₀|² - 1) 0)² = 1 / 25 = 1 - ε²`, yet hitting `D_tr ≥ ε` at `t > 0`
        would force `e^{-i(√2 - 1)t} = e^{-i(√3 - 1)t} = -1`, contradicting `ℚ`-linear
        independence of `(1, √2, √3)`.
   - *Counterexamples & sharp repair (`ExitTimeAndConcreteRecurrence.lean`)*:
     `counterexample_propS8_unsquared` (`d = 2`) and `counterexample_propS8_boundary` (`d = 3`)
     formalize both counterexamples. The proved sharp results are necessity
     `(max (2 |a_k|² - 1) 0)² ≤ 1 - ε²` whenever `HasFiniteExitTime` holds
     (`le_one_sub_sq_of_hasFiniteExitTime`, `le_one_sub_sq_of_hasFiniteExitTime_evolvePureState`),
     sufficiency of strict inequality `∀ k, (max (2 |a_k|² - 1) 0)² < 1 - ε²` under
     `LinearIndependent ℚ` (`hasFiniteExitTime_of_linearIndependent`,
     `hasFiniteExitTime_evolvePureState_of_linearIndependent`), and exact equivalence for
     `∃ t > 0, δ < D_tr(ψ₀, ψ_t)` (`exists_pos_lt_pureTraceDist_eigenEvolveVec_iff`,
     `exists_pos_lt_pureTraceDist_evolveVec_iff`).
