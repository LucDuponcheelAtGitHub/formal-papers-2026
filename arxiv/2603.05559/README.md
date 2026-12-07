# Autocorrelation Effects in a Stochastic-Process Model for Two-Armed Bandits (`arXiv:2603.05559v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, coupled Markov process dynamics, Kronecker factorization, stationary distribution, and asymptotic Correct Decision Rate ($\mathrm{CDR}_\infty$) from:

> Tomoki Yamagami, Mikio Hasegawa, Takatomo Mihana, Ryoichi Horisaki, and Atsushi Uchida,
> *Autocorrelation effects in a stochastic-process model for solving two-armed bandit problems*,
> `arXiv:2603.05559v2` (2026).

## Formalization Notes

- **0-indexed step convention**: The source paper indexes decision steps by positive integers $n \in \{1, 2, \dots\}$ with initial distribution $\mu_1$. In this formalization, `stateDist ... k` and `cdrSeq ... k` are 0-indexed (`k : ℕ`), corresponding to $\mu_{k+1}$ and $\mathrm{CDR}_{k+1}$ in the paper; this shift leaves the asymptotic limit $\lim_{k \to \infty} \mathrm{CDR}_{k+1} = \mathrm{CDR}_\infty$ unchanged.
- **State-space encoding**: The integer threshold range $\{-N, \dots, N\}$ is represented by `ThresholdState N := Fin (2 * N + 1)` with coordinate map `thresholdVal N i = (i : ℤ) - N`, and the two-valued signal $\{\pm x\}$ is represented by `Bool` (`true` for $+x$, `false` for $-x$).
- **Explicit modeling hypotheses**: In `tendsto_cdrSeq` (Theorem 3.1), the paper's modeling assumptions $N \ge 1$, $x \in (0, N) \setminus \mathbb{N}$, $p_A \in (1/2, 1]$, $p_A + p_B = 1$, and $\lambda \in [-1, 1)$ are stated explicitly as theorem hypotheses.
- **Finite-step $\lambda$-invariance**: Under $p_A + p_B = 1$, `stateDist_eq_threshold_pow_mulVec` establishes that the joint state distribution factors as $(\mathcal{P}^k \delta_0)(i) \cdot \tfrac{1}{2}$ and is independent of $\lambda$ at every finite step $k \ge 0$, in addition to the asymptotic limit in Theorem 3.1.

## Source & Attribution

- **Title**: *Autocorrelation effects in a stochastic-process model for solving two-armed bandit problems*
- **Author(s)**: Tomoki Yamagami, Mikio Hasegawa, Takatomo Mihana, Ryoichi Horisaki, Atsushi Uchida
- **Copyright**: Copyright © 2026 Tomoki Yamagami, Mikio Hasegawa, Takatomo Mihana, Ryoichi Horisaki, Atsushi Uchida (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.05559 (`arXiv:2603.05559v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, and theorems in `Papers.arxiv_2603_05559` are formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Covered**: All analytical definitions, stochastic-process recurrences, Kronecker product factorization, stationary distribution, main convergence theorem (Theorem 3.1: $\lim_{n \to \infty} \mathrm{CDR}_{n+1} = \mathrm{CDR}_\infty$ independently of $\lambda \in [-1, 1)$ when $p_A + p_B = 1$), boundary limits ($p_A \to 1/2$ and $p_A \to 1$), large-threshold asymptotic scaling ($N \to \infty$ with $m = N - \lfloor x \rfloor$ fixed), strict monotonicity in $p_A \in (1/2, 1)$, and the exact rational evaluation at $(N, x, p_A) = (4, 3.5, 0.7)$.
- **Not formalized**: Empirical finite-horizon simulation plots (`n = 1000` parameter sweeps over $(p_A, p_B, \lambda)$ in Section 3.1) and continuous-time semiconductor laser chaos experiments discussed in Sections 1, 3.1, 4, and 6.1.

## Module Structure & Source Correspondence

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2603_05559/Model.lean`](Papers/arxiv_2603_05559/Model.lean) | Section 2 & Section 6.1 (Methods) | `Arm`, `selectArm`, `updateThreshold`, `updateThresholdAdjuster`, `laser_chaos_reduction`, `ThresholdState`, `thresholdVal`, `JointState`, `signalVal`, `switchingProb`, `autocorrelationOfGamma`, `autocorrelation_eq_one_sub_two_mul_gamma`, `signalMatrix`, `isStochasticMatrix_signalRowMatrix`, `upwardProb`, `selectArm_signalVal_true_iff`, `selectArm_signalVal_false_iff` |
| [`Papers/arxiv_2603_05559/Transition.lean`](Papers/arxiv_2603_05559/Transition.lean) | Section 2, Section 6.2 & Section 6.3 (Methods) | `thresholdStepProb`, `jointTransition`, `jointRowTransition`, `isStochasticMatrix_jointRowTransition`, `initialDist`, `isProbDist_initialDist`, `stateDist`, `stateDist_eq_pow_mulVec`, `isProbDist_stateDist`, `jointMarkovKernel`, `jointMarkovChainLaw`, `cdrSeq`, `cdrSeq_eq_sum_selectArm`, `blockQ`, `blockP`, `sliceVec`, `sliceVec_stateDist_succ_interior`, `sliceVec_stateDist_succ_zero`, `sliceVec_stateDist_succ_last` |
| [`Papers/arxiv_2603_05559/KroneckerStationary.lean`](Papers/arxiv_2603_05559/KroneckerStationary.lean) | Section 6.4 (Methods: Proof of Theorem 3.1) | `upwardProb_eq_one_sub`, `blockQ_eq_smul_one`, `blockP_eq_smul_one`, `thresholdTransition`, `isStochasticMatrix_thresholdRowTransition`, `jointTransition_eq_kronecker`, `stateDist_eq_threshold_pow_mulVec`, `thresholdStationary`, `isProbDist_thresholdStationary`, `isStationaryMeasure_thresholdRowTransition`, `jointStationary`, `isProbDist_jointStationary`, `isStationaryMeasure_jointRowTransition`, `isUnichain_thresholdRowTransition`, `tendsto_stateDist` |
| [`Papers/arxiv_2603_05559/MainTheorem.lean`](Papers/arxiv_2603_05559/MainTheorem.lean) | Section 3.2 (Theorem 3.1, Section 3 Eqs. (2)–(5)) & Section 6.4 (Methods) | `cdrInfty`, `sum_jointStationary_armA_eq_cdrInfty`, `tendsto_cdrSeq`, `cdrInfty_benchmark_four_half_seven_tenths`, `tendsto_cdrInfty_half`, `cdrInfty_one`, `tendsto_cdrInfty_one`, `approxCdrInfty`, `tendsto_cdrInfty_atTop`, `strictMonoOn_approxCdrInfty`, `strictMonoOn_cdrInfty` |
| [`Papers/arxiv_2603_05559.lean`](Papers/arxiv_2603_05559/) | All above | Root module re-exporting all submodules |
