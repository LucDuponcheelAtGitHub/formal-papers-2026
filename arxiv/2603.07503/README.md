# Formalization of *The Integration of Stepanov Remotely Almost Periodic Functions* (`arXiv:2603.07503`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source `Integration_of_Stepanov_Remotely_Almost_Periodic_Functions.tex` of David Cheban, *The Integration of Stepanov Remotely Almost Periodic Functions* (`arXiv:2603.07503v1`, submitted 8 March 2026, updated 10 March 2026).

---

### 1. Two-Sided Time Axis ($T = \mathbb{R}$) in Lemma 3.2 (`lISP1`(iii))

- **Source location**: Section 3.1, Lemma 3.2 (`lISP1`), item (iii) (`Integration_of_Stepanov_Remotely_Almost_Periodic_Functions.tex`, lines 1152–1158 and proof lines 1240–1268).
- **Description**: Lemma 3.2 (`lISP1`(iii)) considers mild solutions $\varphi_n, \varphi \in C(\mathbb{T}, \mathfrak{B})$ ($\mathbb{T} \in \{\mathbb{R}, \mathbb{R}_+\}$) of $x' = Ax + f_n(t)$ and $x' = Ax + f(t)$ with $f_n \to f$ in $L^p_{\mathrm{loc}}(\mathbb{T}, \mathfrak{B})$, $\{\varphi_n(\mathbb{T})\} \subseteq Q$ for a compact $Q \subseteq \mathfrak{B}$, and $\varphi_n(t_0) \to \varphi(t_0)$ at a fixed $t_0 \in \mathbb{T}$, asserting that $\varphi_n \to \varphi$ in $C(\mathbb{T}, \mathfrak{B})$. In the proof (lines 1255–1265), after passing to a convergent subsequence $\varphi_{n_k} \to \widetilde{\varphi}$, the text deduces $\widetilde{\varphi}(t) = \varphi(t)$ for all $t \in \mathbb{T}$ from $\widetilde{\varphi}(t_0) = \varphi(t_0)$.
  - When $\mathbb{T} = \mathbb{R}_+$ (or for $t \ge t_0$), the variation-of-constants formula $\widetilde{\varphi}(t) - \varphi(t) = U(t - t_0)(\widetilde{\varphi}(t_0) - \varphi(t_0)) = 0$ immediately gives uniqueness.
  - When $\mathbb{T} = \mathbb{R}$ and $t < t_0$, one instead has $U(t_0 - t)(\widetilde{\varphi}(t) - \varphi(t)) = \widetilde{\varphi}(t_0) - \varphi(t_0) = 0$, which implies $\widetilde{\varphi}(t) = \varphi(t)$ for $t < t_0$ when the $C_0$-semigroup $\{U(r)\}_{r > 0}$ is injective (in particular whenever $\{U(r)\}$ embeds in a $C_0$-group, or for pure integration $U(r) = \mathrm{Id}$), but can fail when $U(r)$ has a nontrivial kernel for $r > 0$.
- **Formal counterexample**: [`Papers.arxiv_2603_07503.not_mildSolution_seq_tendsto_on_real_of_noninjective`](Papers/arxiv_2603_07503/MildSolutions.lean) constructs a non-injective contraction $C_0$-semigroup $S$ on $C([0, 1], \mathbb{R})$ (induced by the flow $\dot{x} = 1 - x$ clamped at $1$), $Q = \{0\}$, $f_n = f = 0$, $\varphi_n = 0$, and a nonzero mild solution $\varphi_{\mathrm{Lim}} \in C(\mathbb{R}, C([0, 1], \mathbb{R}))$ of $x' = Ax$ with $\varphi_{\mathrm{Lim}}(t) = 0$ for $t \ge 0$ and $\varphi_{\mathrm{Lim}}(-1) \ne 0$, so $\varphi_n(0) \to \varphi_{\mathrm{Lim}}(0)$ holds while $\varphi_n \not\to \varphi_{\mathrm{Lim}}$ in $C(\mathbb{R}, C([0, 1], \mathbb{R}))$.
- **Amended formalization**: [`MildSolutions.lean`](Papers/arxiv_2603_07503/MildSolutions.lean) proves both sharp versions:
  - [`Papers.arxiv_2603_07503.mildSolution_seq_tendsto_of_forall_le`](Papers/arxiv_2603_07503/MildSolutions.lean): holds for arbitrary $C_0$-semigroups whenever $t_0 \le t$ for all $t \in T$ (in particular $T = \mathbb{R}_{\ge 0}$, $t_0 = 0$, as used in Corollary 3.4 (`corISP2`) and Theorem 3.12 (`thIC2`)).
  - [`Papers.arxiv_2603_07503.mildSolution_seq_tendsto_of_injective`](Papers/arxiv_2603_07503/MildSolutions.lean): holds on any continuous time axis $T$ (including $T = \mathbb{R}$) whenever $S(r)$ is injective for all $r > 0$.

---

### 2. Numerical Constant in Example 4.2 (`exIC2`(2))

- **Source location**: Section 4, Example 4.2 (`exIC2`), equation `(eqF9)` and item (2) (`Integration_of_Stepanov_Remotely_Almost_Periodic_Functions.tex`, lines 1945–1957).
- **Description**: Example 4.2 (`exIC2`) defines $\varphi(t) = \frac{2t}{(\pi^3 + t^2)^{2/3}} \cos((\pi^3 + t^2)^{1/3})$ for $t \in \mathbb{R}_+$ and states in item (2) that $F(t) = \int_0^t \varphi(s)\,ds = \sin((\pi^3 + t^2)^{1/3})$. By the chain rule,
  $$\frac{d}{dt}\sin\bigl((\pi^3 + t^2)^{1/3}\bigr) = \frac{2t}{3(\pi^3 + t^2)^{2/3}} \cos\bigl((\pi^3 + t^2)^{1/3}\bigr) = \frac{1}{3}\varphi(t),$$
  so $\sin((\pi^3 + t^2)^{1/3}) = \frac{1}{3}\int_0^t \varphi(s)\,ds$ (with $\sin((\pi^3 + 0^2)^{1/3}) = \sin(\pi) = 0$), differing from $\int_0^t \varphi(s)\,ds$ by the constant factor $1/3$.
- **Formal counterexample**: [`Papers.arxiv_2603_07503.not_example2F_primitive_example2Phi_unscaled`](Papers/arxiv_2603_07503/Examples.lean) proves that $F(t) = F(0) + \int_0^t \varphi(s)\,ds$ fails at $p = 1$, $t = 1$ because $\sin((\pi^3 + 1)^{1/3}) < 0$.
- **Amended formalization**: [`Papers.arxiv_2603_07503.example2F_primitive_example2Phi`](Papers/arxiv_2603_07503/Examples.lean) proves the exact identity $F(t) = F(0) + \frac{1}{3}\int_0^t \varphi(s)\,ds$ for all $t \in \mathbb{R}_{\ge 0}$ and $1 \le p < \infty$, and verifies all qualitative properties (1)–(5) of Example 4.2 (`exIC2`).

## Source & Attribution

- **Title**: *The Integration of Stepanov Remotely Almost Periodic Functions*
- **Author(s)**: David Cheban
- **Copyright**: Copyright © 2026 David Cheban (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.07503 (`arXiv:2603.07503v1`, submitted 8 March 2026, updated 10 March 2026); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This project formalizes the main definitions, lemmas, propositions, theorems, corollaries, and analytical examples of David Cheban's preprint *The Integration of Stepanov Remotely Almost Periodic Functions* (`arXiv:2603.07503v1`) in Lean 4, proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization establishes the Bohl–Bohr–Amerio–Kadets-type integration theory for Stepanov $S^p$ remotely almost periodic functions ($1 \le p < \infty$) valued in a real Banach space $E$ over a continuous time axis $T$ (covering both $T = \mathbb{R}$ and $T = \mathbb{R}_{\ge 0}$):

- If $\varphi \in L^p_{\mathrm{loc}}(T, E)$ is positively Lagrange stable, $S^p$ remotely almost periodic (respectively, $S^p$ remotely $\tau$-periodic or $S^p$ remotely stationary), its $\omega$-limit set $\omega^+(\varphi)$ in the shift dynamical system $(L^p_{\mathrm{loc}}(T, E), T, \sigma)$ is minimal, and its primitive $F(t) = F(0) + \int_0^t \varphi(s)\,ds$ is precompact in $E$, then $F$ is remotely almost periodic (respectively, remotely $\tau$-periodic or remotely stationary).
- Specializing to continuous functions $\varphi \in C(T, E)$ confirms the open conjecture posed by Cheban (2024) on precompact primitives of continuous remotely almost periodic functions with minimal $\omega$-limit set (proved for general continuous time axes $T \in \{\mathbb{R}, \mathbb{R}_{\ge 0}\}$ in `isContinuousRemotely*_primitive_of_continuous` and specialized to $C(\mathbb{R}, E)$ with Mathlib's `intervalIntegral` in `chebanConjecture_*_real`).

Two minor mathematical discrepancies identified in intermediate statements of the preprint are documented in `## Formalization Notes`, accompanied by formal counterexamples and sharp amended theorems.

**Scope of Section 2 preliminaries & examples**: All Section 3 theorems (`lB1`, `lISP1`, `corISP1`, `corISP2`, `thP0`, `corP1`, `corP2`, `thP1`, `corP2.01`, `corP2.1`, `thIC2`, `corIC1`) and Section 4 examples (`exIC1`, `exIC2`) are formalized. Cited Section 2.1 preliminaries in [`DynamicalComparability.lean`](Papers/arxiv_2603_07503/DynamicalComparability.lean) restrict the time axis to continuous `TimeAxis T` ($\mathbb{R}$ and $\mathbb{R}_{\ge 0}$, omitting discrete $\mathbb{Z}, \mathbb{Z}_+$) while generalizing `CompleteSpace` to `MetricSpace` and Lagrange stability to positive Lagrange stability, covering the asymptotically $\tau$-periodic branch of `thRAP4.0` and the remotely $\tau$-periodic/stationary branches of `thRAP4`. In addition, `prodFlow` in [`DynamicalComparability.lean`](Papers/arxiv_2603_07503/DynamicalComparability.lean) defines the binary product flow construction appearing in Lemma 2.17 (`lEAP2`(i)) rather than proving the equi-almost periodicity conclusion of Lemma 2.17 (`lEAP2`(i)), which is unused in Sections 3–4. Cited Section 2.3 preliminaries in [`ShiftSystems.lean`](Papers/arxiv_2603_07503/ShiftSystems.lean) cover the positive $\omega$-limit branch of `th1SRAP` (omitting the parenthetical two-sided $\Delta_\varphi$ branch) and items 1, closedness part of 2, and scalar scaling of 7 of `thRAPS_G` (omitting items 3–6, sum part of 7, and 8), while `lAPF3` and `corS1` are established via `LocLp.tendsto_seminorm_iff_forall_tendsto_seminormUnit` and `isSpRemotelyPeriodic_iff_flow`. In [`Examples.lean`](Papers/arxiv_2603_07503/Examples.lean), `exIC1` verifies all seven properties (1)–(7) (the recalled remark that $\psi$ on $\mathbb{R}$ is not asymptotically almost periodic is not separately formalized).

## Module Structure

All paper-specific declarations live in `namespace Papers.arxiv_2603_07503` and are re-exported by [`Papers/arxiv_2603_07503.lean`](Papers/arxiv_2603_07503/).

| Paper Section | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section 2.1 (`Sec2.1`) | [`DynamicalComparability.lean`](Papers/arxiv_2603_07503/DynamicalComparability.lean) | Remote convergence sequences `remoteConvSeqs` ($\mathfrak{L}_x^{+\infty}$), remote recurrence comparability `IsRemotelyRecurrenceComparable`, preservation of asymptotic/remote periodicity and stationarity (`thRAP4.0`, `thRAP4`), and the binary product flow definition `prodFlow` (the product-flow construction appearing in Lemma 2.17 (`lEAP2`(i)), without proving equi-almost periodicity). |
| Sections 2.2–2.3 (`Sec2.2`, `Sec2.3`) | [`ShiftSystems.lean`](Papers/arxiv_2603_07503/ShiftSystems.lean) | Bebutov shift flow `continuousMapShiftFlow` on $C(T, X)$ (`lAPF1`, `corAPF1`), continuous remote periodicity/stationarity/almost periodicity (`defAPF1`), Stepanov $S^p$ vanishing at $+\infty$ (`defV1`, `lS1`), Stepanov $S^p$ remote periodicity/stationarity/almost periodicity (`defSAPF1`, `lAPF3`, `corS1`, `th1SRAP`), continuous-to-$L^p_{\mathrm{loc}}$ embeddings (`ContinuousMap.isSpRemotely*_toLocLp`, used in `corIC1`), and translation/scaling/limit closure (`thRAPS_G`). |
| Section 3.1 (`Sec3.1`) | [`MildSolutions.lean`](Papers/arxiv_2603_07503/MildSolutions.lean) | Local uniform norm bounds for $C_0$-semigroups (`lB1`), mild solutions `IsMildSolution` of $x' = Ax + f(t)$ (`eqISP1`, `eqISP2`), precompactness (`lISP1`(i)), limit closure (`lISP1`(ii)), initial-value continuity (`lISP1`(iii)) with sharp semigroup-injectivity/one-sided-time hypotheses, and Lagrange/positive Lagrange stability of precompact mild solutions and primitives (`corISP1`, `corISP2`). |
| Section 3.2 (`Sec3.2`) | [`RecurrencePrimitives.lean`](Papers/arxiv_2603_07503/RecurrencePrimitives.lean) | $S^p$ Poisson stability (`defPS1`), Shcherbakov weak comparability for weakly precompact bounded primitives (`thP0`, `corP1`, `corP2`), additive cocycle `cocyclePrimitive` (`eqG2`) and skew-product flow `skewProductFlow`, strong recurrence comparability for recurrent functions (`thP1`, `corP2.01`), and existence of a continuous equivariant cocycle section on $H(f)$ (`corP2.1`). |
| Section 3.3 (`Sec3.3`) & Section 1 Conjecture | [`IntegrationMain.lean`](Papers/arxiv_2603_07503/IntegrationMain.lean) | Main integration theorem for Stepanov $S^p$ remotely almost periodic, remotely $\tau$-periodic, and remotely stationary functions with minimal $\omega$-limit set (`thIC2`), continuous corollary (`corIC1`), and explicit resolution of Cheban's 2024 conjecture on $\mathbb{R}$. |
| Section 4 (`Sec4`) | [`Examples.lean`](Papers/arxiv_2603_07503/Examples.lean) | Analytical example `exIC1` ($\varphi(t) = \cos(t + \ln(1 + t))$, $\psi(t) = \sin(t + \ln(1 + t))$) with minimal $\omega$-limit set $\omega^+(\psi)$, and example `exIC2` ($F(t) = \sin((\pi^3 + t^2)^{1/3})$) with non-minimal $\omega$-limit set $\omega^+(F) = \{c \mid c \in [-1, 1]\}$. |

## Supporting Mathematical Infrastructure

The formalization builds upon the following general modules in `PaperLib/`:

- [`PaperLib/Dynamics/Topological/RemotelyAlmostPeriodic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/Topological/RemotelyAlmostPeriodic.lean): relatively dense sets, asymptotic and remote periodicity/stationarity, equi-almost periodic sets, $\omega$-limit characterizations (Ruess–Summers), and Shcherbakov recurrence comparability for continuous flows.
- [`PaperLib/MeasureTheory/Function/LocLp.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/MeasureTheory/Function/LocLp.lean): locally $p$-integrable Bochner functions $L^p_{\mathrm{loc}}(T, E)$ on continuous time axes $T$, Fréchet seminorm topology, completeness, and Bochner interval integrals.
- [`PaperLib/MeasureTheory/Function/Stepanov.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/MeasureTheory/Function/Stepanov.lean): Stepanov $S^p$ seminorms, the Banach space $S^p_b(T, E)$, and the continuous shift dynamical system $(L^p_{\mathrm{loc}}(T, E), T, \sigma)$.
