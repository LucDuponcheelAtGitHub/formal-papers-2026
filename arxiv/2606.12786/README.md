# arXiv:2606.12786v2 — Thermoelastic Suspension Bridges with Cattaneo Heat Conduction and Viscoelastic Memory

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Well-posedness and Stability of Thermoelastic Suspension Bridges with Cattaneo Heat Conduction: The Role of Viscoelastic Memory* (manuscript header: *Well-posedness and Stability Analysis of Suspension Bridge Models Coupled with Cattaneo Heat Conduction: The Role of Viscoelastic Memory*)
- **Author(s)**: Jun Zhou, Jiamin He
- **Copyright**: Copyright © 2026 Jun Zhou, Jiamin He (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.12786 (`arXiv:2606.12786v2`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the compiled definitions, assumptions, lemmas, and theorems of `Suspension-Bridge-Cattaneo-Heat3.tex` (`arXiv:2606.12786v2`) with zero `sorry`s under standard Lean axioms. Three minor repairable discrepancies in the source preprint are accompanied by compiling counterexamples and sharp repaired theorems, and one false secondary decay-rate formula in Theorem 3.3 (second sentence, `L1133`) is accompanied by a compiling standard-Lean-axioms disproof (documented under `## Formalization Notes` below). In addition, the prose phrase "the sharp decay rate" in Theorem 2.2 (`L221`) is not accompanied by a matching optimality/lower-bound proof in the source preprint and is noted under `## Formalization Notes`.

## Module Map

All declarations live inside `namespace Papers.arxiv_2606_12786` across the standalone modules in `Papers/arxiv_2606_12786/`:

| Module | Contents & Source Correspondence |
| :--- | :--- |
| `Defs.lean` | `BridgeParameters`, `equalWaveSpeeds`, `chi0`, `chi1`, concrete parameter witnesses (`unitEqualSpeeds`, `unequalChi0NeChi1Zero`, `unequalChi0ZeroChi1NeZero`), `H1ZeroGrad` ($H_0^1(0, L)$), `H1ZeroMeanGrad` ($H_*^1(0, L)$), and complex Lax–Milgram. |
| `PhaseSpace.lean` | Memoryless energy Hilbert space `MemorylessPhaseSpace` ($\mathcal{H}_1$) and component norm bounds. |
| `MemorylessOp.lean` | Operator `memorylessOp` ($\mathcal{A}_1$, eq. (14)), domain extractors, imaginary-axis resolvent equations (eq. (47)), dissipativity (Lemma 2.5), and domain density. |
| `MemorylessWellPosedness.lean` | Maximality $0 \in \rho(\mathcal{A}_1)$ (Lemma 2.6), contraction semigroup `memorylessSemigroup`, and mild/classical well-posedness (Theorem 2.1). |
| `MemorylessSpectrum.lean` | Compact resolvent `hasCompactResolvent_memorylessOp` and imaginary-axis regularity $i\mathbb{R} \subset \rho(\mathcal{A}_1)$ (Lemma 2.8). |
| `MemorylessCoreEstimates.lean` | Shared component-equation resolvent estimates for equations (1)–(5) and (7)–(8), reused across Sections 2.2 and 3.2. |
| `MemorylessEstimates.lean` | Resolvent estimates Lemma 2.9, Lemma 2.10, Lemma 2.11, repaired Lemma 2.12, Lemma 2.13, and Lemma 2.14. |
| `PolynomialStability.lean` | Contraction semigroup stability criteria (Theorem 2.7), Lemma 2.15, Lemma 2.16, and polynomial stability at rates $t^{-1/2}$ ($\rho_1/\kappa = \rho_2/b$) and $t^{-1/4}$ ($\rho_1/\kappa \neq \rho_2/b$) (Theorem 2.2). |
| `NonExponentialStability.lean` | Explicit trigonometric resolvent sequence, $3 \times 3$ mode matrix $M$, determinant non-vanishing, high-frequency blowup, and non-exponential stability (Theorem 2.3). |
| `MemorySpace.lean` | Viscoelastic memory kernels `MemoryKernel` (Assumption 3.1), positive and zero kernel witnesses (`expKernel`, `zeroKernel`), `H1ZeroSpace`, `HistorySpace` ($L_g^2(\mathbb{R}^+; H_0^1)$), energy Hilbert space `MemoryPhaseSpace` ($\mathcal{H}_2$), and zero-kernel isometry `zeroKernelEquiv`. |
| `MemoryOp.lean` | Viscoelastic operator `memoryOp` ($\mathcal{A}_2$, Section 3), domain extractors, imaginary-axis resolvent equations (Section 3.2), dissipativity (Lemma 3.4), and domain density. |
| `MemoryWellPosedness.lean` | Maximality $0 \in \rho(\mathcal{A}_2)$ (Lemma 3.5), contraction semigroup `memorySemigroup`, and mild/classical well-posedness (Theorem 3.2). |
| `MemoryImagAxis.lean` | Repaired boundary approximate point spectrum (Lemma 3.6), Weyl-sequence estimates Lemmas 3.7–3.12, and $i\mathbb{R} \subset \rho(\mathcal{A}_2)$. |
| `ExponentialStability.lean` | Resolvent estimates Lemma 3.13, Lemma 3.14, repaired Lemma 3.15 and Lemma 3.16, uniform imaginary-axis resolvent bound, and exponential stability (Theorem 3.3, sentence 1) under $b_0 > 0$. |
| `ErrataCounterexamples.lean` | Compiling counterexamples for the three repairable source discrepancies documented under `## Formalization Notes`. |
| `RateFormulaCounterexample.lean` | Compiling Fourier-mode eigenvalue disproof (`counterexample_exponentialStability_rate_formula` and `counterexample_exponentialStability_rate_formula_unitEqualSpeeds`) of the decay-rate formula $\beta = \min\{\gamma, \sigma, \kappa_1/2\} / C$ in Theorem 3.3 (sentence 2). |

## Shared Prerequisites in `PaperLib`

The paper formalization relies on canonical 1D complex Sobolev, semigroup spectral, and weighted past-history modules in `PaperLib/`:

- `PaperLib.Analysis.Sobolev.ComplexInterval`: 1D complex Sobolev calculus on `MeasureTheory.intervalOpen`, zero-mean subspaces `zeroMeanL2Submodule` / `zeroMeanW12Submodule`, Poincaré and Poincaré–Wirtinger inequalities, sesquilinear integration by parts, Rellich–Kondrachov compactness, $H^2$ boundary density, and weak-to-strong regularity.
- `PaperLib.Analysis.Semigroups.ApproxPointSpectrum`: `LinearPMap.approxPointSpectrum`, boundary spectrum equality for uniformly bounded semigroups, unilateral right-shift counterexample, pure point spectrum under `HasCompactResolvent`, complex Hilbert Lumer–Phillips generation, and large-frequency resolvent bridges to Gearhart–Prüss and Borichev–Tomilov.
- `PaperLib.Analysis.PDE.PastHistory.{Basic,Primitive,Energy,Density}`: exponential memory kernels `IsExponentialMemoryKernel`, Hilbert-valued past-history spaces `PastHistorySpace`, constant and integral operators, weighted primitives, integration-by-parts energy identities, and dense range.

## Formalization Notes

Four compiled statements in `Suspension-Bridge-Cattaneo-Heat3.tex` (`arXiv:2606.12786v2`) exhibit mathematical discrepancies under the paper's standing assumptions. The first three admit sharp repairs proved unconditionally under standard Lean axioms (with all downstream results proved from the repaired statements), while the fourth (the secondary decay-rate formula in Theorem 3.3) fails as stated even after repairing Assumption 3.1:

1. **Omitted uniform boundedness in Lemma 3.6** (`Suspension-Bridge-Cattaneo-Heat3.tex:1237`, Section 3.2):
   - *Note*: The lemma states $\sigma(\mathcal{A}) \cap i\mathbb{R} = \sigma_{\mathrm{ap}}(\mathcal{A}) \cap i\mathbb{R}$ for the generator $\mathcal{A}$ of an arbitrary $C_0$-semigroup on a reflexive Banach space $X$, omitting uniform boundedness (or a growth bound $\omega_0 \le 0$). Without a nonpositive growth bound, $i\mathbb{R}$ need not lie in $\partial\sigma(\mathcal{A})$ and points of $i\mathbb{R}$ can belong to the residual spectrum.
   - *Counterexample*: For $X = \ell^2(\mathbb{N}, \mathbb{C})$ and the unilateral right shift $R$, the $C_0$-semigroup $e^{tR}$ has $0 \in \sigma(R) \cap i\mathbb{R}$ while $0 \notin \sigma_{\mathrm{ap}}(R)$, formalized in `Papers.arxiv_2606_12786.counterexample_spectralApprox_unbounded_semigroup` (`ErrataCounterexamples.lean`).
   - *Sharp repair*: Assuming uniform boundedness (`S.HasGrowthBound 0 M`, which holds with $M = 1$ for every contraction semigroup including $\{e^{t\mathcal{A}_2}\}_{t \ge 0}$) yields $\sigma(\mathcal{A}) \cap i\mathbb{R} = \sigma_{\mathrm{ap}}(\mathcal{A}) \cap i\mathbb{R}$ (`Papers.arxiv_2606_12786.spectralApprox_imag_axis` and `spectralApprox_imag_axis_contraction` in `MemoryImagAxis.lean`).

2. **Signed reciprocal $1/\lambda$ instead of $1/|\lambda|$ in Lemma 2.12, eq. (69)** (`Suspension-Bridge-Cattaneo-Heat3.tex:629`, `631`, Section 2.2):
   - *Note*: Equation (69) writes $1/\lambda$ instead of $1/|\lambda|$ after dividing eq. (73) by $|i m \lambda| = |m||\lambda|$. At $\lambda = -1$, the factor $1 + 1/\lambda$ vanishes and the literal inequality fails for every $C > 0$.
   - *Counterexample*: For every `p : BridgeParameters`, taking $\lambda = -1$ and $U = (0, 0, \cos(\pi x / L), 0, 0, 0, 0, 0) \in \mathcal{D}(\mathcal{A}_1)$ makes the right-hand side vanish while $\|\varphi_x + \psi\|^2 = (\pi/L)^2 (L/2) > 0$, formalized in `Papers.arxiv_2606_12786.counterexample_estimate_varphix_signed_inv` (`ErrataCounterexamples.lean`).
   - *Sharp repair*: Replacing $1/\lambda$ by $1/|\lambda|$ yields eq. (69) for all $\lambda \in \mathbb{R} \setminus \{0\}$ and eq. (70) for all $|\lambda| \ge 1$ (`Papers.arxiv_2606_12786.memoryless_estimate_varphix_1` and `memoryless_estimate_varphix_2` in `MemorylessEstimates.lean`).

3. **Degenerate zero kernel permitted by Assumption 3.1 in Theorem 3.3** (`Suspension-Bridge-Cattaneo-Heat3.tex:1033`, `1128`, `1459`, Section 3):
   - *Note*: Assumption 3.1 allows the identically zero kernel $g \equiv 0$ (which has $b_0 := \int_0^\infty g(s)\,ds = 0$, $\tilde{b} = b > 0$, and $g' \le -\kappa_1 g$). When $g \equiv 0$, the leading term $i\lambda \rho_2 b_0 \|\Psi\|^2$ in Lemma 3.15 vanishes identically and the viscoelastic semigroup is unitarily equivalent to the memoryless semigroup, which is not exponentially stable when $\chi_0 \neq 0$.
   - *Counterexample*: Formalized in `Papers.arxiv_2606_12786.not_isUniformlyExponentiallyStable_memory_zeroKernel` and `Papers.arxiv_2606_12786.counterexample_exponentialStability_zeroKernel` (`ErrataCounterexamples.lean`, on `BridgeParameters.unitEqualSpeeds`).
   - *Sharp repair*: Requiring a non-degenerate memory kernel $b_0 = \int_0^\infty g(s)\,ds > 0$ (equivalently $g(0) > 0$, proved in `MemoryKernel.b₀_pos_iff_g_zero_pos`) restores Lemmas 3.15 and 3.16 and sentence 1 of Theorem 3.3 for all `p : BridgeParameters` (`Papers.arxiv_2606_12786.memory_estimate_Psi`, `memory_estimate_psix`, `exponentialStability_memory`, and `exponentialStability_memory_opNorm` in `ExponentialStability.lean`).

4. **False decay-rate formula $\beta = \min\{\gamma, \sigma, \kappa_1/2\} / C$ in Theorem 3.3 (second sentence)** (`Suspension-Bridge-Cattaneo-Heat3.tex:1133`, proof `L1525`, `arXiv:2606.12786v2`, Section 3):
   - *Claim*: After asserting uniform exponential decay $\|e^{\mathcal{A}_2 t}\|_{\mathcal{L}(\mathcal{H}_2 \to \mathcal{H}_2)} \le \alpha e^{-\beta t}$ (sentence 1), Theorem 3.3 additionally asserts: *"Moreover, the decay rate can be taken as $\beta = \min\{\gamma, \sigma, \kappa_1/2\} / C$ for some constant $C > 0$ depending only on the structural parameters."*
   - *Disproof*: Disproved under standard Lean axioms by `Papers.arxiv_2606_12786.counterexample_exponentialStability_rate_formula` and `Papers.arxiv_2606_12786.counterexample_exponentialStability_rate_formula_unitEqualSpeeds` (`RateFormulaCounterexample.lean`), with non-vacuity of the standing and repaired hypotheses witnessed by `Papers.arxiv_2606_12786.exponentialStability_memory_unitWitness` (`ExponentialStability.lean`). Even under the repaired positive-mass assumption $0 < b_0$ (and in fact fixing `BridgeParameters.unitEqualSpeeds` with $L = \pi$ and all other physical parameters equal to $1$, together with fixed kernel mass $b_0 = 3/4$ and effective stiffness $\tilde{b} = 1/4$), taking the exponential kernels $g_k(s) = \frac{3}{4} k^4 e^{-k^4 s}$ for $k \ge 100$ ($\kappa_1 = k^4 \ge 10^8$, so $\min\{\gamma, \sigma, \kappa_1/2\} = 1$ stays constant) produces exact $k$-th Fourier-mode eigenvalues $z_k \in \sigma(\mathcal{A}_2)$ with $\mathrm{Re}(z_k) > -2/k \to 0^-$ as $k \to \infty$. Any operator-norm decay bound $\|e^{t\mathcal{A}_2}\| \le \alpha e^{-\beta t}$ places the half-plane $\{\mathrm{Re}(z) > -\beta\}$ inside the resolvent set $\rho(\mathcal{A}_2)$, forcing $\beta \le -\mathrm{Re}(z_k) < 2/k$ regardless of $\alpha > 0$, contradicting $\beta = 1/C$ for every $C > 0$.
   - *Downstream dependents*: None (no subsequent lemma or theorem in the paper depends on this decay-rate formula; sentence 1 of Theorem 3.3 is proved under the sharp repaired guard $0 < b_0$ in `Papers.arxiv_2606_12786.exponentialStability_memory` and `Papers.arxiv_2606_12786.exponentialStability_memory_opNorm`).

*Informational remarks*:
- **Unproved sharpness phrase in Theorem 2.2** (`Suspension-Bridge-Cattaneo-Heat3.tex:220–233`, specifically `L221`): Theorem 2.2 states in prose that *"the sharp decay rate depends on the relationship between the structural parameters of the bridge deck"*, followed by the two upper polynomial decay inequalities $t^{-1/2}$ ($\rho_1/\kappa = \rho_2/b$) and $t^{-1/4}$ ($\rho_1/\kappa \neq \rho_2/b$). The paper proves only these upper bounds (together with Theorem 2.3 on failure of exponential stability) and does not state or prove a matching polynomial lower-bound optimality theorem; accordingly, `PolynomialStability.lean` formalizes the proved upper polynomial bounds without asserting unproved sharpness.
- **Empty second disjunct in Theorem 2.3** (`Suspension-Bridge-Cattaneo-Heat3.tex:235–242`, proof `L875–1017`): The hypothesis is stated as "$\chi_0 \neq 0$, or $\chi_0 = 0$ and $\chi_1 = 0$". Under the standing parameter assumptions ($\rho_1, \kappa > 0$, $m \neq 0$), the identity $\chi_0 + \chi_1(\rho_2/b - \rho_1/\kappa) = m^2\rho_1/\kappa > 0$ (`BridgeParameters.chi0_add_chi1_mul` and `not_chi0_eq_zero_and_chi1_eq_zero` in `Defs.lean`) shows the second disjunct is empty; the theorem as stated is valid and is formalized verbatim in `Papers.arxiv_2606_12786.nonExponentialStability_memoryless`.
