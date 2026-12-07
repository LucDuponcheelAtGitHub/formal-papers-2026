# Quantum Fractional Revival and Entanglement Entropy in Unitary Cayley Graphs (`arXiv:2605.13645v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Duaa Abdullah, *Quantum Fractional Revival and Entanglement Entropy in Unitary Cayley Graphs* (`arXiv:2605.13645v1`).

## Formalization Notes

All theorem, lemma, proposition, example, and equation references below correspond to `arXiv:2605.13645v1`.

1. **Exponent sign in the spectral evolution expansion (Eqs. (4)–(5))**
   - *Source text*: Defines $U_H(t) = e^{-iHt}$ in Eq. (1), then writes $U_A(t) = \frac{1}{n}\sum e^{i\lambda_\kappa t} E_\kappa$ and $U_A(t)_{v,u} = \frac{1}{n}\sum_\kappa e^{i\lambda_\kappa t}\omega_n^{(v-u)\kappa}$ in Eqs. (4)–(5) without the minus sign.
   - *Lean repair & counterexample*: `hamiltonianEvolution` and `hamiltonianEvolution_adjMatrix_unitaryCayleyGraph_apply` (`Defs.lean`) adhere consistently to Eq. (1) ($e^{-i\lambda_\kappa t}$), and `erratum_eqq01evolutionadj_counterexample_six` (`LaplacianAndRevival.lean`) witnesses at $n = 6$, $t^* = 2\pi / 3$ that $U_A(t^*)_{3, 0} = i\sqrt{3}/2$ differs from the positive-exponent sum $(1/6)\sum_\kappa e^{i\lambda_\kappa t^*}\omega_6^{3\kappa} = -i\sqrt{3}/2$.

2. **Number of QFR occurrences per full period for $n = 2p$ (Proposition 2.2)**
   - *Source statement*: States that for $n = 2p$ ($p$ odd prime) with minimal period $T = 2\pi$ and revival time $t^* = T / p = 2\pi / p$, QFR occurs $p$ times within each full period (specifically at $t^*, 2t^*, \dots, pt^* = T$ in the proof).
   - *Discrepancy*: At $t = p t^* = 2\pi$, every integer eigenvalue $\lambda_\kappa$ satisfies $e^{-i\lambda_\kappa \cdot 2\pi} = 1$, so $U_A(2\pi) = I$ and the off-diagonal amplitude $\beta(2\pi) = i\sin(2\pi) = 0$ vanishes, violating the QFR requirement $\beta \neq 0$. Consequently, QFR occurs $p - 1$ times within $(0, 2\pi]$ (at $k t^*$ for $1 \le k \le p - 1$).
   - *Lean repair & counterexample*: `not_hasFractionalRevivalAt_two_mul_prime_two_pi`, `revival_times_in_period_two_mul_prime`, `setOf_revival_times_in_period_two_mul_prime`, `ncard_revival_times_in_period_two_mul_prime`, and `erratum_prop002pst_counterexample_six` (`PeriodicityAndPST.lean`, witnessing at $p = 3$, $n = 6$ that QFR fails at $3 \cdot (2\pi / 3) = 2\pi$ and occurs $2 = 3 - 1$ times in $(0, 2\pi]$).

3. **Signs of the adjacency eigenvalues for $n = 2p$ (Lemma 2.4)**
   - *Source statement*: The piecewise display in Lemma 2.4 states $\lambda_p = p - 1$, $\lambda_0 = -(p - 1)$, $\lambda_\kappa = 1$ for $\gcd(\kappa, 2p) = 2$, and $\lambda_\kappa = -1$ for $\gcd(\kappa, 2p) = 1$ (while the immediately following sentence corrects $\lambda_0 = p - 1$, $\lambda_p = -(p - 1)$ yet still swaps $1$ and $-1$ for $\kappa \notin \{0, p\}$).
   - *Discrepancy*: Relative to $r(\kappa, 2p) = \mu(2p/\gcd(\kappa, 2p))\,\varphi(2p)/\varphi(2p/\gcd(\kappa, 2p))$, $\mu(1) = 1$ gives $\lambda_0 = p - 1$, $\mu(2) = -1$ gives $\lambda_p = -(p - 1)$, $\mu(p) = -1$ gives $\lambda_\kappa = -1$ when $2 \mid \kappa$ and $p \nmid \kappa$, and $\mu(2p) = 1$ gives $\lambda_\kappa = 1$ when $\gcd(\kappa, 2p) = 1$.
   - *Lean repair & counterexample*: `eigenvalue_two_mul_prime` and `erratum_lem01eigs2p_counterexample_six` (`LaplacianAndRevival.lean`, verifying $\lambda_0 = 2$, $\lambda_3 = -2$, $\lambda_2 = -1$, $\lambda_1 = 1$ at $p = 3$, $n = 6$).

4. **Sign of the off-diagonal QFR amplitude $\beta$ for $n = 2p$ (Theorem 2.6, Examples 2.1–2.2, Theorem 3.2)**
   - *Source statements*: State $\beta = -i\sin(2\pi / p)$ (and $-i\sqrt{3}/2$, $-i\sqrt{10 + 2\sqrt{5}}/4$ in Examples 2.1–2.2, and $|\psi(t^*)\rangle = \cos(2\pi/p)|0\rangle - i\sin(2\pi/p)|p\rangle$ in Theorem 3.2), whereas Theorem 3.4 items (3) and (5) state $\beta = +i\sqrt{3}/2$ and $\beta = +i\sqrt{10 + 2\sqrt{5}}/4$.
   - *Discrepancy*: Under Eq. (1) ($U_A(t) = e^{-iAt}$) with the true Ramanujan eigenvalues $\lambda_\kappa$, the off-diagonal revival entry is $U_A(2\pi / p)_{p, 0} = +i\sin(2\pi / p)$ rather than $-i\sin(2\pi / p)$. Magnitudes $|\alpha|$, $|\beta|$, unitarity of $P(X)$, entanglement entropy $\mathcal{S}_p$, and fidelity $F$ are unaffected.
   - *Lean repair & counterexample*: `revival_amplitudes_two_mul_prime`, `beamSplitterBlock`, `entanglementEntropy_two_mul_prime`, and `erratum_Thm3revivaltime_counterexample_six` (`LaplacianAndRevival.lean`, proving $U_A(2\pi/3)_{3,0} = i\sqrt{3}/2 \neq -i\sin(2\pi/3)$ at $p = 3$, $n = 6$).

5. **Characterization of strongly cospectral pairs for general even $n$ (Theorem 3.1(1))**
   - *Source statement*: Claims that for every unitary Cayley graph $X_n$, two distinct vertices $u, v$ are strongly cospectral if and only if $n$ is even and $v - u \equiv n/2 \pmod n$.
   - *Discrepancy*: Strong cospectrality implies $n$ is even and $v - u \equiv n/2 \pmod n$ (`areStronglyCospectral_imp_antipodal`), but the converse fails when distinct parity classes of Fourier indices share an eigenvalue $\lambda_{\kappa_1} = \lambda_{\kappa_2}$ (so the orthogonal spectral projection $E_\theta = \sum_{\lambda_\kappa = \theta} v_\kappa v_\kappa^*$ mixes $+1$ and $-1$ parity signs). When $n = 2p$ ($p$ odd prime), even and odd non-special modes have distinct eigenvalues $-1$ and $1$, so items (2) and (3) of Theorem 3.1 hold unmodified.
   - *Lean repair & counterexample*: `areStronglyCospectral_antipodal_iff` and `erratum_Thm4cospectral_counterexample_eight` (`CospectralAndEntropy.lean`, proving at $n = 8$ that $\lambda_1 = 0 = \lambda_2$, $(E_0 e_0)_0 = 3/4$, $(E_0 e_4)_0 = -1/4$, and `¬ AreStronglyCospectral 0 4`).

6. **Off-diagonal amplitude formula for $n = 8$ in the proof of Theorem 3.4**
   - *Source proof*: Writes $\beta = \cos(4t) / 4$ in the proof of Case $n = 8$ (indexing the $0$-eigenspace at $\kappa = 1, 2, 3, 4, 5, 6$ instead of $1, 2, 3, 5, 6, 7$), omitting the constant term $-1/4$, and writes $\beta = -i\sqrt{3}/2$ in the proof of Case $n = 6$ (whereas item (3) of the theorem statement gives $+i\sqrt{3}/2$).
   - *Discrepancy*: For $n = 8$, the six modes with $\lambda_\kappa = 0$ are $\kappa \in \{1, 2, 3, 5, 6, 7\}$, whose signs $(-1)^\kappa$ sum to $-2$, giving $U_A(t)_{4, 0} = (\cos(4t) - 1) / 4$ rather than $\cos(4t) / 4$. The theorem's non-existence conclusion for $n = 8$ remains valid.
   - *Lean repair & counterexample*: `hamiltonianEvolution_eight_entries`, `not_hasFractionalRevivalAt_eight`, and `erratum_Thm6classification_counterexample_eight` (`SmallEvenClassification.lean`, proving $U_A(0)_{4, 0} = 0 \neq 1/4 = \cos(4 \cdot 0) / 4$).

## Source & Attribution

- **Title**: *Quantum Fractional Revival and Entanglement Entropy in Unitary Cayley Graphs*
- **Author(s)**: Duaa Abdullah
- **Copyright**: Copyright © 2026 Duaa Abdullah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.13645 (`arXiv:2605.13645`, version `arXiv:2605.13645v1`); arXiv math.CO (2026), submitted 2026-05-13
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, propositions, lemmas, theorems, corollaries, and concrete examples in `arXiv:2605.13645v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s.

Where statements in `arXiv:2605.13645v1` contained sign, counting, or hypothesis discrepancies relative to the paper's definitions `U_H(t) = exp(-i H t)`, `λ_κ = c_n(κ)`, and orthogonal spectral projections `E_θ`, the Lean theorems prove the mathematically sound statements together with explicit compiling counterexamples documented in `## Formalization Notes`.

## Canonical Carriers & Upstream Reuse

- **Unitary Cayley graphs**: `SimpleGraph.unitaryCayleyGraph n` on `ZMod n` from `PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley`.
- **Adjacency eigenvalues**: Ramanujan sums `ZMod.ramanujanSum` / `ZMod.intRamanujanSum` and Hölder's formula from `PaperLib.NumberTheory.DirichletCharacter.RamanujanSum`.
- **Spectral projections, quantum walks, PST, periodicity, and strong cospectrality**: `SimpleGraph.spectralProj`, `SimpleGraph.quantumWalk`, `SimpleGraph.HasPerfectStateTransfer`, `SimpleGraph.IsPeriodicAt`, and `SimpleGraph.AreStronglyCospectral` from `PaperLib.Combinatorics.SpectralGraph.QuantumStateTransfer`.
- **Laplacian matrix & entropy**: `SimpleGraph.lapMatrix` (`Mathlib.Combinatorics.SimpleGraph.LapMatrix`), `Real.binEntropy` (`Mathlib.Analysis.SpecialFunctions.BinaryEntropy`), and `Matrix.vonNeumannEntropy` (`TauCeti.Analysis.Matrix.Entropy`).

## Module Structure

| Module | Source correspondence | Main results |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2605_13645/Defs.lean) | Section 1.1 & Section 3.1 (Definition 1, Eqs. (1)–(5), Eq. (23), Eq. (25)) | `hamiltonianEvolution`, `HasFractionalRevivalAt`, `HasProperFractionalRevivalAt`, `entanglementEntropy` (bridged to `Real.binEntropy` and `Matrix.vonNeumannEntropy`), `transferFidelity`, Fourier diagonalization and `spectralProj` formulas |
| [`LaplacianAndRevival.lean`](Papers/arxiv_2605_13645/LaplacianAndRevival.lean) | Section 2 (Theorem 2.3, Lemma 2.4, Theorems 2.5–2.6, Examples 2.1–2.2) | `laplacian_hasFractionalRevivalAt_iff`, `laplacian_revival_amplitudes`, `laplacian_eigenvalue_eq`, `eigenvalue_two_mul_prime`, `hasFractionalRevivalAt_two_mul_prime_iff`, `min_revival_time_two_mul_prime`, `revival_amplitudes_two_mul_prime`, `beamSplitterBlock_unitary`, `revival_example_six`, `revival_example_ten` |
| [`PeriodicityAndPST.lean`](Papers/arxiv_2605_13645/PeriodicityAndPST.lean) | Section 2.1 (Propositions 2.1–2.2) | `hasPerfectStateTransfer_antipodal_iff` (`n ∈ {2, 4}` for all even `n ≥ 2`), `isPeriodicAt_two_pi`, `minimal_period_two_mul_prime` (`T = 2π`), `revival_times_in_period_two_mul_prime`, `setOf_revival_times_in_period_two_mul_prime`, `ncard_revival_times_in_period_two_mul_prime` |
| [`CospectralAndEntropy.lean`](Papers/arxiv_2605_13645/CospectralAndEntropy.lean) | Section 3 & Section 3.1 (Definition 2, Theorems 3.1–3.2, Corollary 3.3) | `areStronglyCospectral_antipodal_iff`, `areStronglyCospectral_imp_antipodal`, `areStronglyCospectral_two_mul_prime_iff`, `stronglyCospectralPairs_two_mul_prime_eq`, `not_areStronglyCospectral_of_odd`, `entanglementEntropy_two_mul_prime`, `not_pst_two_mul_prime_entropy`, `not_balanced_two_mul_prime`, `tendsto_entanglementEntropy_two_mul_prime`, `useful_fidelity_two_mul_prime_iff`, `low_fidelity_of_eleven_le` |
| [`SmallEvenClassification.lean`](Papers/arxiv_2605_13645/SmallEvenClassification.lean) | Section 3.2 (Theorem 3.4) | `hamiltonianEvolution_eight_entries`, `not_hasFractionalRevivalAt_eight`, `hamiltonianEvolution_twelve_entries`, `not_hasFractionalRevivalAt_twelve`, `classification_even_le_twelve` |
