# Splitting schemes for problems with memory

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Petr N. Vabishchevich, *Splitting schemes for problems with memory* (`arXiv:2606.28883v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies identified during the formalization of Petr N. Vabishchevich, *Splitting schemes for problems with memory* (`arXiv:2606.28883v1`, `split-mem.tex`).

### 1. Omitted initial auxiliary energy term in Section 5.1 eq. (5.10) and Section 5.2 Theorems 4 & 5 (eq. (5.12))

- **Location**: `split-mem.tex`, Section 5.1 eq. (5.10) (lines 763–780) and Section 5.2 Theorem 4 (`\label{t-4}`, eq. (5.12), lines 792–807) and Theorem 5 (`\label{t-5}`, lines 824–826).
- **Statement in source**: For the derivative-memory system (5.6) with initial state $\bm{u}^0 = (u^0, 0, \ldots, 0)$, the source derives $(\bm{B}\bm{u}(t), \bm{u}(t)) \le (\bm{B}\bm{u}^0, \bm{u}^0)$ and $(\bm{B}\bm{y}^{n+1}, \bm{y}^{n+1}) \le (\bm{B}\bm{y}^0, \bm{y}^0)$, and concludes
  $$\|u(t)\|^2 \le \|u^0\|^2, \qquad \|y^{n+1}\|^2 \le \|u^0\|^2.$$
- **Note**: For $\bm{B}$ defined in (5.6), the top-left block is $I + \sum_{i=1}^m \frac{a_i}{b_i} B$ rather than $I$, so
  $$(\bm{B}\bm{u}, \bm{u}) = \|u\|^2 + \sum_{i=1}^m \frac{a_i}{b_i}\|u - u_i\|_B^2, \qquad (\bm{B}\bm{u}^0, \bm{u}^0) = \|u^0\|^2 + \sum_{i=1}^m \frac{a_i}{b_i}\|u^0\|_B^2.$$
  When $B$ is large relative to $I$ and $A$ transfers energy between modes, $\|y^1\|^2$ can exceed $\|u^0\|^2$ even at the first Crank–Nicolson step.
- **Counterexample**: Formalized in [`erratum1_theorem4_counterexample`](Papers/arxiv_2606_28883/DerivativeMemory.lean) on $H = \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) with $m = 1$, $a_1 = b_1 = 1$, skew-symmetric $A = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix} \ge 0$, $B = \mathrm{diag}(1, 100) = B^* > 0$, $u^0 = (1, 1)$ ($\|u^0\|^2 = 2$), and $\tau = 1/10$. Solving (5.11) for $n = 0$ yields $\|y^1\|^2 > \|u^0\|^2 = 2$ (specifically $\|y^1\|^2 = 2453416550642 / 1134738388081 > 2$).
- **Formalization**: Replace $\|u^0\|^2$ on the right-hand side of eqs. (5.10) and (5.12) by $(\bm{B}\bm{u}^0, \bm{u}^0) = \|u^0\|^2 + \sum_{i=1}^m \frac{a_i}{b_i}\|u^0\|_B^2$:
  $$\|u(t)\|^2 \le \|u^0\|^2 + \sum_{i=1}^m \frac{a_i}{b_i}\|u^0\|_B^2, \qquad \|y^{n+1}\|^2 \le \|u^0\|^2 + \sum_{i=1}^m \frac{a_i}{b_i}\|u^0\|_B^2.$$
  Formalized in [`derivMem_energy_estimate_accretive`](Papers/arxiv_2606_28883/DerivativeMemory.lean), [`derivMem_crankNicolson_stability`](Papers/arxiv_2606_28883/DerivativeMemory.lean), and [`derivMem_splitting_stability`](Papers/arxiv_2606_28883/DerivativeMemory.lean).

### 2. Omitted second $\sigma\tau$ factor in the Schur-complement elimination (Section 4.1 eq. (4.12) and Section 4.2 step 2)

- **Location**: `split-mem.tex`, Section 4.1 eq. (4.12) (lines 493–501) and Section 4.2 step 2 (lines 588–591).
- **Statement in source**: Substituting $y_i^{n+\sigma} = \sigma\tau r_i y^{n+\sigma} + \chi_i^n$ from (4.11) into (4.9) $\frac{y^{n+\sigma} - y^n}{\sigma\tau} + A y^{n+\sigma} + \sum_{i=1}^m a_i B y_i^{n+\sigma} = 0$ is written as
  $$(1 + \sigma\tau A + \sigma\tau\mu B) y^{n+\sigma} = y^n + \chi^n, \qquad \mu = \sum_{i=1}^m a_i r_i, \qquad \chi^n = y^n - \sum_{i=1}^m a_i B \chi_i^n,$$
  and step 2 on line 590 similarly writes $(1 + \sigma\tau\mu B) y^{n+1/2} = \psi$ instead of solving for $y^{n+1}$.
- **Note**: Multiplying (4.9) by $\sigma\tau$ multiplies $\sum_{i=1}^m a_i B y_i^{n+\sigma}$ by $\sigma\tau$, so the coefficient of $\mu B y^{n+\sigma}$ is $\sigma^2\tau^2$ rather than $\sigma\tau$, and the right-hand side is $y^n - \sigma\tau \sum_{i=1}^m a_i B \chi_i^n$ rather than $y^n + (y^n - \sum_{i=1}^m a_i B \chi_i^n)$.
- **Counterexample**: Formalized in [`erratum2_elimination_counterexample`](Papers/arxiv_2606_28883/DerivativeMemory.lean) with $H = \mathbb{R}^2$, $m = 1$, $a_1 = b_1 = 1$, $A = 0$, $B = I$, $\sigma = \tau = 1$, $y^0 = (1, 0)$, and $y_1^0 = (0, 0)$. The exact step (4.5)–(4.6) gives $y^{0+\sigma} = y^1 = \frac{2}{3} y^0$, whereas eq. (4.12) gives $(1 + \frac{1}{2}) z = 2 y^0$, i.e. $z = \frac{4}{3} y^0 \ne \frac{2}{3} y^0$.
- **Formalization**:
  $$\Big(I + \sigma\tau A + \sigma^2 \tau^2 \mu B\Big) y^{n+\sigma} = y^n - \sigma\tau \sum_{i=1}^m a_i B \chi_i^n.$$
  Formalized in [`schurComplementOp`](Papers/arxiv_2606_28883/SplittingSchemes.lean) and [`weightedMemScheme_schur_eq`](Papers/arxiv_2606_28883/SplittingSchemes.lean).

### 3. Omitted norm-ordering hypothesis $\|v\|_D \le \|u\|_D$ in Section 4.1 Lemma 1

- **Location**: `split-mem.tex`, Section 4.1 Lemma 1 (`\label{l-1}`, lines 434–444).
- **Statement in source**: For $w = \sigma u + (1 - \sigma) v$, $\sigma \ge 0.5$, and $D = D^* > 0$,
  $$(D(u - v), w) \ge (\|u\|_D - \|v\|_D)\|w\|_D.$$
- **Note**: When $\|v\|_D > \|u\|_D$ and $\sigma = 1/2$, $(D(u - v), w) = \frac{1}{2}(\|u\|_D^2 - \|v\|_D^2) = \frac{1}{2}(\|u\|_D - \|v\|_D)(\|u\|_D + \|v\|_D)$, which is strictly smaller than $(\|u\|_D - \|v\|_D)\|w\|_D$ whenever $\|w\|_D < \frac{1}{2}(\|u\|_D + \|v\|_D)$ (i.e., when $u$ and $v$ are not positively collinear).
- **Counterexample**: Formalized in [`erratum3_lemma1_counterexample`](Papers/arxiv_2606_28883/DerivativeMemory.lean) on $H = \mathbb{R}^2$ with $D = I$, $\sigma = 1/2$, $u = (1, 0)$, and $v = (0, 2)$, giving $(D(u - v), w) = -3/2 < -\frac{\sqrt{5}}{2} = (1 - 2)\frac{\sqrt{5}}{2} = (\|u\|_D - \|v\|_D)\|w\|_D$.
- **Formalization**: Lemma 1 holds for all $u, v \in H_D$ satisfying $\|v\|_D \le \|u\|_D$ ([`weighted_energyInner_ge`](Papers/arxiv_2606_28883/Operators.lean)), and its downstream consequence $(D(u - v), \sigma u + (1 - \sigma) v) \le 0 \implies \|u\|_D \le \|v\|_D$ holds unconditionally for all $u, v \in H_D$ ([`energyNorm_le_of_weighted_inner_nonpos`](Papers/arxiv_2606_28883/Operators.lean)).

## Source & Attribution

- **Title**: *Splitting schemes for problems with memory*
- **Author(s)**: Petr N. Vabishchevich
- **Copyright**: Copyright © 2026 Petr N. Vabishchevich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.28883 (`arXiv:2606.28883v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations live in `namespace Papers.arxiv_2606_28883` and are exported through [`Papers/arxiv_2606_28883.lean`](Papers/arxiv_2606_28883/):

- [`Operators.lean`](Papers/arxiv_2606_28883/Operators.lean) (Section 2): Accretive (`A ≥ 0`) and strictly positive self-adjoint (`B = B^* > 0`) continuous linear operators on a real Hilbert space `H`, energy inner products and energy norms, Lemma 1 (`\label{l-1}`, `weighted_energyInner_ge` and `energyNorm_le_of_weighted_inner_nonpos`), a priori stability estimates for memoryless continuous and discrete two-level, component-wise splitting, and additive averaged schemes (eqs. (2.4)–(2.11)), and complete monotonicity and Volterra kernel nonnegativity for exponential-sum kernels $k(t) = \sum_{i=1}^m a_i e^{-b_i t}$ (eqs. (2.13)–(2.15)).
- [`ExtendedSystem.lean`](Papers/arxiv_2606_28883/ExtendedSystem.lean) (Section 3): Auxiliary memory variables $u_i(t) = \int_0^t e^{-b_i(t-s)} u(s)\,ds$ (eq. (3.3)), equivalence between the nonlocal Volterra integro-differential Cauchy problem and the local extended system (eqs. (3.1)–(3.6)), Theorem 1 (`\label{t-1}`, eq. (3.7), `extendedSystem_energy_estimate`), the direct-sum Hilbert space $\bm{H} = H \oplus H^{\oplus m}$ (`ExtHilbert H m`), block operators $\bm{B}$ and $\bm{A}$ (eq. (3.11)), strict positivity and accretivity (eq. (3.12)), and the vector energy estimate (eq. (3.13), `vectorSystem_energy_estimate` and `vectorSystem_recovers_theorem1`).
- [`SplittingSchemes.lean`](Papers/arxiv_2606_28883/SplittingSchemes.lean) (Section 4): Unconditional stability for $\sigma \ge 1/2$ of the weighted two-level vector scheme (Theorem 2 `\label{t-2}`, eqs. (4.1)–(4.8), `weightedVectorScheme_stability` and `weightedScheme_memory_stability`), component-wise scheme equivalence and exact Schur-complement elimination (`schurComplementOp` and `weightedMemScheme_schur_eq`, eqs. (4.9)–(4.12)), unconditional stability of general $d$-component splitting schemes (Theorem 3 `\label{t-3}`, eqs. (4.13)–(4.15), `componentSplittingVectorScheme_stability`), 2-component local/nonlocal splitting (`IsTwoStageMemSplitting` and `twoStageMemSplitting_stability`), $(p+1)$-component splitting (`memMultiSplitOp`), and the $(p+q)$-component splitting for factorized operators $B = C^* C$ with $C = \sum_{\beta=1}^q C_\beta$ (eqs. (4.16)–(4.19), `factorizedComponentSplitting_stability`).
- [`DerivativeMemory.lean`](Papers/arxiv_2606_28883/DerivativeMemory.lean) (Section 5): Integro-differential Cauchy problem with memory of the time derivative (eqs. (5.1)–(5.5)), block operators $\bm{A}$ and $\bm{B}$ in eq. (5.6) (`derivMemMainOp`, `derivMemMassOp`), exact quadratic-form identity $(\bm{B}\bm{u}, \bm{u}) = \|u\|^2 + \sum_{i=1}^m \frac{a_i}{b_i}\|u - u_i\|_B^2$, continuous energy estimates for positive and accretive $A$ (eq. (5.8) and `derivMem_energy_estimate_accretive`), Crank–Nicolson scheme stability (Theorem 4 `\label{t-4}`, eqs. (5.11)–(5.12), `derivMem_crankNicolson_stability`), component-wise splitting scheme stability (Theorem 5 `\label{t-5}`, eqs. (5.13)–(5.14), `derivMem_splitting_stability`), compiling counterexamples on $\mathbb{R}^2$ for the three formalization notes in `## Formalization Notes`, and a joint non-vacuity witness (`nonvacuity_witness_extSystem`).

## Scope & Verification

Every numbered theorem, lemma, equation, and operator decomposition in Sections 2–5 of `arXiv:2606.28883v1` (which contains no figures or numerical tables) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Three minor mathematical inaccuracies in the source preprint (omitted initial auxiliary energy term in eqs. (5.10) and (5.12) / Theorems 4–5, omitted second $\sigma\tau$ factor in eq. (4.12), and the missing hypothesis $\|v\|_D \le \|u\|_D$ in Lemma 1) are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.
