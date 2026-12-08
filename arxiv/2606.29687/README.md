# Formalization of Kol, Ben-Shahar, Sulimany, and Englund (`arXiv:2606.29687v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Machine-verified Lean 4 formalization resolving the Farhi–Goldstone–Gutmann (FGG) conjecture for
depth-$p$ QAOA on the Ring of Disagrees.

## Source & Attribution

- **Title**: *A Machine-Verified Proof of a Quantum-Optimization Conjecture*
- **Author(s)**: Uri Kol, Maor Ben-Shahar, Kfir Sulimany, Dirk Englund
- **Copyright**: Copyright © 2026 Uri Kol, Maor Ben-Shahar, Kfir Sulimany, Dirk Englund (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.29687 (`arXiv:2606.29687v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Formalized scope**: Every mathematical definition, construction, intermediate theorem, and
  conjecture resolution in `FGGring.tex` (`arXiv:2606.29687v1`),
  spanning the Ring of Disagrees Hamiltonian and MaxCut spectrum (Section II),
  Jordan–Wigner Majorana flow and Heisenberg trace formula, antiperiodic Fourier
  block-diagonalization and discrete quadrature reduction (Eq. (8)), single-mode
  $\mathrm{SU}(2)$ Bloch lift and keystone identity (Sections IV.A and IV.B),
  QSP polynomial characterization (Sections IV.C and IV.D), forced
  polynomial uniqueness (Section IV.E), direct palindromic Fejér–Riesz spectral
  factorization (Section IV.F), constructive equatorial Haah factorization
  (Section IV.G), and the main optimality theorems `ringResidualEnergy_isLeast` and
  `fgg_conjecture` (Conjecture 1, Eq. (1)).
- **Discrepancies**: Minor sign and product-ordering discrepancies in intermediate equations of
  `FGGring.tex` (Eqs. (8), (10), (12), (25), (27), and (28)) are recorded with compiling
  counterexamples and sharp repairs in [Formalization Notes](#formalization-notes) and
  [Counterexamples.lean](Papers/arxiv_2606_29687/Counterexamples.lean).

## Module Map

All paper declarations reside in `namespace Papers.arxiv_2606_29687`, built atop `Mathlib`,
`TauCeti` (`TauCeti.LinearAlgebra.Matrix.Pauli`, `TauCeti.RepresentationTheory.SU2.Basic`,
`TauCeti.RepresentationTheory.SU2.Adjoint`), and `PaperLib`
(`PaperLib.Analysis.Polynomial.BernsteinLax`,
`PaperLib.Analysis.MvPolynomial.MarkovBernstein.Univariate`,
`PaperLib.GroupTheory.ArithmeticHypergeometric.Defs`,
`PaperLib.NumericalAnalysis.Approximation.TrapezoidalQuadrature`,
`PaperLib.NumericalAnalysis.LinearAlgebra.Householder`,
`PaperLib.LinearAlgebra.QuantumInformation.{Defs,Basic,PauliGroup,QAOA}`):

| Module | Summary | Key Source Labels |
| :--- | :--- | :--- |
| [../arxiv-2606.29687.lean](Papers/arxiv_2606_29687/) | Root export umbrella | `arXiv:2606.29687v1` |
| [BlochQSP.lean](Papers/arxiv_2606_29687/BlochQSP.lean) | Bloch vectors, Rodrigues rotations, `SU(2) -> SO(3)` lift, keystone identity, QSP word, equatorial angle extraction | Sections IV.A, IV.B, IV.C, IV.G |
| [JordanWigner.lean](Papers/arxiv_2606_29687/JordanWigner.lean) | Ring Hamiltonian $H_C$, cut $C$, `plusState`, global $X$-parity sector, Majorana Clifford algebra, $\Omega_0$ | Section II, Eq. (1) |
| [TrigPolyQuadrature.lean](Papers/arxiv_2606_29687/TrigPolyQuadrature.lean) | `Complex.IsTrigPolyDegLE` degree $2p+1$ bound and exact $N \to p$ discrete quadrature via `Complex.sum_exp_two_pi_I_mul_div_eq` | Section II, Eq. (8) |
| [HeisenbergFlow.lean](Papers/arxiv_2606_29687/HeisenbergFlow.lean) | $2N \times 2N$ orthogonal Heisenberg matrices (`Matrix.givensMatrix`) and Majorana trace energy formula | Sections II, IV.A |
| [FourierDiagonalization.lean](Papers/arxiv_2606_29687/FourierDiagonalization.lean) | Antiperiodic Fourier block-diagonalization, exact $p$-mode decomposition, lower bound | Eqs. (8), (10) |
| [ClassLPair.lean](Papers/arxiv_2606_29687/ClassLPair.lean) | Conjugate-reciprocal (`Polynomial.conjReverse`) and sign-reciprocal (`Polynomial.IsSignReciprocal`) polynomials, `IsClassLPair` | Section IV.C, Eq. (21) |
| [SpectralPolynomials.lean](Papers/arxiv_2606_29687/SpectralPolynomials.lean) | Forced node polynomial `targetT`, unit-circle bounds, direct palindromic Fejér–Riesz factorization | Sections IV.E, IV.F |
| [HaahFactorization.lean](Papers/arxiv_2606_29687/HaahFactorization.lean) | Constructive equatorial Haah factorization and angle existence for class-$(2p+1)$ pairs | Section IV.G, Eq. (25) |
| [QSPCharacterization.lean](Papers/arxiv_2606_29687/QSPCharacterization.lean) | Forward QSP-to-class-$L$ realization, steering equivalence, forced uniqueness of `targetT` | Sections IV.C, IV.D, IV.E |
| [MainTheorems.lean](Papers/arxiv_2606_29687/MainTheorems.lean) | Ring spectrum/$C_{\max} = N$, `ringResidualEnergy_isLeast`, `fgg_conjecture`, $(4,1)$ witness, $(2,1)$ benchmark | Section II, Eq. (11), Section III, Conjecture 1 |
| [Counterexamples.lean](Papers/arxiv_2606_29687/Counterexamples.lean) | Compiling counterexamples and sharp repairs for intermediate sign and ordering discrepancies | Eqs. (8), (27), (28) |

## Formalization Notes

All notes below refer strictly to the compiled text of `FGGring.tex`
(`arXiv:2606.29687v1`). The main conjecture (Conjecture 1, Eq. (1),
`fgg_conjecture`) and `ringResidualEnergy_isLeast` (Section III, paper listing
`residualEnergy_isLeast`) hold unconditionally as stated; the three items below document sign
and product-ordering discrepancies in intermediate display formulas, each accompanied by a
compiling counterexample and sharp repair in [Counterexamples.lean](Papers/arxiv_2606_29687/Counterexamples.lean).

### 1. Relative Sign of $\gamma$ in Per-Mode Decomposition (Eqs. (7), (8), (10), and (12))

- **Compiled source location**: `FGGring.tex`, Section II.B (Eqs. (7), (8), (10)) and Section IV.A (Eq. (12)) (`arXiv:2606.29687v1`).
- **Discrepancy**: With the paper's QAOA ansatz
  $|\bm{\gamma}, \bm{\beta}\rangle = e^{-i\beta_p B} e^{-i\gamma_p H_C} \cdots
  e^{-i\beta_1 B} e^{-i\gamma_1 H_C} |+\rangle^{\otimes n}$ (Eq. (2)), $H_C = \sum_j \sigma_j^z \sigma_{j+1}^z$,
  $B = \sum_j \sigma_j^x$ (Eq. (5)), and effective mode Hamiltonians
  $H_C^{(k)} = -2\,\hat{b}_k \cdot \bm{\tau}_k$, $B^{(k)} = 2\,\hat{z} \cdot \bm{\tau}_k$
  (Eq. (7)), exponentiating $e^{-i\gamma_\ell H_C^{(k)}}$ produces
  $e^{+2i\gamma_\ell \hat{b}_k \cdot \bm{\tau}_k}$, which carries the opposite $\gamma$-sign to
  $e^{-2i\gamma_\ell \hat{b}_k \cdot \bm{\tau}_k}$ in Eq. (12) and
  $R_{\hat{b}_k}(4\gamma_\ell)$ in Eq. (10). Consequently, evaluating the
  printed decomposition Eq. (8) without negating $\gamma$ (or $\beta$)
  disagrees with the true QAOA residual energy $\varepsilon^{\mathrm{res}}_p(\bm{\gamma}, \bm{\beta})$.
- **Counterexample (`erratum_decomp_sign_counterexample`)**: At $N = 4, p = 1$ and
  $\gamma_0 = \beta_0 = \pi / 8$, the actual residual energy `ringResidualEnergy 4 γ β` equals
  $3/4$, whereas $\frac{1}{4} + \frac{1}{4}\varepsilon_{\pi/2}(\gamma, \beta)$ computed directly
  from Eq. (10) equals $1/4 \ne 3/4$.
- **Sharp repair**: Negate $\gamma$ (or equivalently $\beta$, using the reflection symmetry
  `modeResidual_neg_left`) in Eqs. (12), (10), and (8), as proved
  in `ringResidualEnergy_eq_decomp` (`FourierDiagonalization.lean`). By angle negation
  $(\gamma \mapsto -\gamma)$, the minimum residual energy and optimal approximation ratio are
  unaffected.

### 2. Sign of Dressing Angle $t_\varphi$ in Eq. (27) vs Eq. (26)

- **Compiled source location**: `FGGring.tex`, Section IV.G (Eqs. (26)–(27)) (`arXiv:2606.29687v1`).
- **Discrepancy**: Taking the printed projector
  $P_\varphi = \frac{1}{2}(I + \cos\varphi\,\tau_k^x + \sin\varphi\,\tau_k^y)$ from
  Eq. (26), $D(t) = e^{it\tau_k^z}$, and
  $W_k = e^{-ik\tau_k^y/2}$ (Eq. (12)), the printed dressing identity
  $z P_\varphi + z^{-1} Q_\varphi = D(t_\varphi) W_k D(-t_\varphi)$ (Eq. (27))
  does not hold for the printed $t_\varphi = \frac{\varphi}{2} + \frac{\pi}{4}$.
- **Counterexample (`erratum_equatorial_letter_counterexample`)**: At $\varphi = 0$ and
  $k = \pi / 2$ ($z = e^{i\pi/4}$), the $(0, 1)$ matrix entry of
  $z P_0 + z^{-1} Q_0$ is $+i\sin(\pi/4)$, whereas the $(0, 1)$ entry of
  $D(\pi/4) W_{\pi/2} D(-\pi/4)$ is $-i\sin(\pi/4) \ne +i\sin(\pi/4)$.
- **Sharp repair**: Set $t_\varphi = -\frac{\varphi}{2} - \frac{\pi}{4}$ (`paperEquatorialLetter_eq_torusExp`),
  or equivalently negate $\varphi$ in the projector definition to
  $P_\varphi = \frac{1}{2}(I + \cos\varphi\,\tau_k^x - \sin\varphi\,\tau_k^y)$ paired with
  $t_\varphi = \frac{\varphi}{2} - \frac{\pi}{4}$ (`equatorialLetter_eq_torusExp_mul_frameRot`).

### 3. Product Ordering Between Eq. (25), Eq. (28), and Eq. (17)

- **Compiled source location**: `FGGring.tex`, Section IV.C (Eq. (17)) and Section IV.G (Eqs. (25)–(28)) (`arXiv:2606.29687v1`).
- **Discrepancy**: In Eq. (17), the QSP word runs from index $2p$ on the left to
  index $1$ on the right ($\prod_{j=2p}^1$), whereas Eq. (25) writes $\prod_{j=1}^L$
  without an explicit right-to-left convention or right outer diagonal phase, and Section IV.G
  defines $\psi_j = t_{\varphi_{j+1}} - t_{\varphi_j} = \frac{1}{2}(\varphi_{j+1} - \varphi_j)$
  using the sign-flipped $t_\varphi$ of Note 2. Reading $\prod_{j=1}^L$ left-to-right and
  substituting Eq. (28) into Eq. (17) produces reversed and
  negated internal phases relative to the true left-to-right Haah product (and omits the outer
  right diagonal matrix $D(-t_{\varphi_L})$).
- **Counterexample (`erratum_angles_matrix_order_counterexample`)**: For $p = 1$,
  $\varphi = (-3\pi/4, -\pi/4, -\pi/2)$ (so $t_{\varphi_3} = 0$ under the sharp repair of Note 2),
  and $k = \pi/2$, plugging Eq. (28) into `liftedPropagator` does not equal
  $E_0 \prod_{j=1}^3 (z P_{\varphi_j} + z^{-1} Q_{\varphi_j})$ for any diagonal $\mathrm{SU}(2)$
  matrix $E_0 = D(\alpha)$: the diagonal-invariant product $M_{00} M_{10}$ has imaginary part $0$
  on the QSP side and $-\sqrt{2}/4 \ne 0$ on the Haah-product side.
- **Sharp repair**: Either interpret $\prod_{j=1}^L$ in Eq. (25) right-to-left with
  $\psi_j = t_{\varphi_j} - t_{\varphi_{j+1}} = \frac{1}{2}(\varphi_{j+1} - \varphi_j)$ under
  $t_\varphi = -\varphi/2 - \pi/4$ (allowing a right outer diagonal factor $D(\theta_0)$ as well),
  or for a left-to-right product `equatorialProd z φ` use the reversed/re-paired extraction
  `anglesOfPhaseList` (`BlochQSP.lean`, `exists_angles_of_equatorial_product`).

## Related formalizations

- **urikol/QuantumOptimization (Lean 4 formalization by Uri Kol, Maor Ben-Shahar, Kfir Sulimany, and Dirk Englund)** ([https://github.com/urikol/QuantumOptimization](https://github.com/urikol/QuantumOptimization)) — Authors' original Lean 4 / Mathlib formalization resolving the Farhi-Goldstone-Gutmann QAOA ring-of-disagrees conjecture accompanying arXiv:2606.29687 (2026); this Lean 4 package is an independent AI-generated formalization from the paper.
