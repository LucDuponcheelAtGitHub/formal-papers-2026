# Formalization of `arXiv:2604.14798v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Integrable, Mixed, and Chaotic Dynamics in a Single All-to-All Ising Spin Model*
- **Author(s)**: David Amaro-Alcalá, Carlos Pineda
- **Copyright**: Copyright © 2026 David Amaro-Alcalá, Carlos Pineda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.14798 (`arXiv:2604.14798v1`); DOI: https://doi.org/10.1088/1751-8121/ae5ff8; 2026 J. Phys. A: Math. Theor. 59 165302
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview and Scope

This directory formalizes the mathematical definitions, algebraic identities, $\mathrm{SU}(2)$ symmetry-sector decomposition, exact quantum kicked-top equivalence, perturbation splitting results, classical kicked-top sphere invariance, and random-matrix spectral statistics bounds from `summary.tex` (`arXiv:2604.14798v1`).

All results are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms. Four algebraic and parameter-mapping discrepancies in Section 3.1 (`summary.tex:438–471`, propagated into `summary.tex:528`) are explicitly refuted by finite-dimensional Lean counterexamples and replaced with the sharp repaired identities; see [Formalization Notes](#formalization-notes).

Section 4 and Figures 1–7 (`conjuntoKT.png`, `fig0_billiards.pdf`, `fig1_billiards.pdf`, `plotGrid.pdf`, `rvaluedifferentblocks.pdf`, `comparison_delta3.pdf`, `realdata_publication.pdf`) report numerical experiments (empirical NNS histograms, spacing ratios across $N \le 802$ sectors, $\Delta_3(L)$ curves, and random-matrix perturbation sweeps) rather than proved mathematical theorems; the analytical ensemble limits and statistic bounds used in Sections 2.3 and 4.2 are formalized rigorously.

---

## Module Map

- [`Papers/arxiv_2604_14798.lean`](Papers/arxiv_2604_14798/): Root umbrella importing all submodules.
- [`Defs.lean`](Papers/arxiv_2604_14798/Defs.lean):
  - Finite-dimensional operator exponential `opExp`.
  - Collective spin operators `collectiveSpinX`, `collectiveSpinY`, `collectiveSpinZ`, total angular momentum squared `totalSpinSq`, all-to-all Ising Hamiltonian `ataHamiltonian`, transverse kick Hamiltonian `kickHamiltonian`, and Floquet evolution `ataUnitary`, `kickUnitary`, `ataFloquetUnitary`.
  - Nearest-neighbour Ising chain `isingChainHamiltonian`, `isingChainUnitary` and disordered Ising chain `randomChainHamiltonian`, `randomChainUnitary`.
  - Classical stroboscopic kicked-top map `classicalKickedTopStep`, spin-$j$ ($j = d/2$) symmetric-power generators `spinGenOfMatrix`, `spinGenX`, `spinGenY`, `spinGenZ`, `spinCasimir`, and quantum kicked-top Floquet operator `kickedTopFloquet`.
  - Spectral statistics `spacingRatio`, `meanSpacingRatio`, `staircaseCount`, `spectralRigidityDeviation`, `spectralRigidity`, and reference values `poissonRatio`, `goeRatio`, `gueRatio`.
- [`SpinAlgebra.lean`](Papers/arxiv_2604_14798/SpinAlgebra.lean):
  - Operator-exponential commutativity and unitarity (`inner_opExp_neg_I_smul`, `norm_opExp_neg_I_smul`, `isNormalizedState_opExp_neg_I_smul`).
  - Collective $\mathfrak{su}(2)$ Lie algebra relations (`commutatorOp_collectiveSpin*`) and Casimir commutativity with $H_{\mathrm{A}}, H_{\mathrm{K}}, U_{\mathrm{A}}, U_{\mathrm{K}}, U_{\mathrm{KA}}$.
  - Exact exponential factorizations (`ataUnitary_eq_phase_mul_exp`, `kickUnitary_eq_exp`, `ataFloquetUnitary_eq_exp_mul_exp`) and unitarity of all Ising Floquet operators.
  - $S_N$ permutation representation `qubitPerm` commuting with collective spins, $\mathbf{J}^2$, and $U_{\mathrm{KA}}$.
  - Commutation and exact splitting of all-to-all and nearest-neighbour/disordered Ising-chain Hamiltonians (`opExp_ataHamiltonian_add_randomChainHamiltonian`).
  - Euclidean norm and sphere preservation for `classicalKickedTopStep` (`norm_classicalKickedTopStep`, `mem_sphere_classicalKickedTopStep`).
  - Spacing-ratio $[0, 1]$ bounds, $\Delta_3(L) \ge 0$, and strict numerical brackets for $r_{\mathrm{Poisson}} < r_{\mathrm{GOE}} < r_{\mathrm{GUE}} < 1$.
  - Section 3.1 counterexamples (`sum_pauliZOp_sq_ne_collectiveSpinZ_sq`, `ataUnitary_ne_neg_phase_mul_exp`, `kickUnitary_ne_single_spinX_exp`).
- [`SymmetrySectors.lean`](Papers/arxiv_2604_14798/SymmetrySectors.lean):
  - $N$-qubit representations `qubitGLRep` of $\mathrm{GL}_2(\mathbb{C})$ and `qubitSU2Rep` of $\mathrm{SU}(2)$ (`continuous_qubitSU2Rep`, `isUnitary_qubitSU2Rep`), with character $\chi_{\gamma^{\otimes N}}(g) = (\mathrm{tr}\,g)^N$ (`character_qubitSU2Rep`).
  - Clebsch–Gordan multiplicity `qubitSectorMult`, parity/vanishing laws (`qubitSectorMult_eq_zero_of_gt`, `qubitSectorMult_eq_zero_of_odd_sub`, `qubitSectorMult_self`, `qubitSectorMult_pos`), and character decomposition (`character_qubitSU2Rep_eq_sum`).
  - Orthogonal irreducible decomposition into spin-$d/2$ `symPowerModel d` sectors (`exists_orthogonal_symPower_decomposition`).
  - One-parameter Pauli rotation subgroups `su2RotX`, `su2RotY`, `su2RotZ` identifying collective spins $J_x, J_y, J_z$ and model generators $J_x^{(d)}, J_y^{(d)}, J_z^{(d)}$ as infinitesimal generators, yielding sector invariance and intertwining (`intertwining_collectiveSpin{X,Y,Z}_of_intertwining`).
- [`KickedTopEquivalence.lean`](Papers/arxiv_2604_14798/KickedTopEquivalence.lean):
  - Intertwining and subspace-restriction laws for `opExp` (`opExp_comp_intertwine`, `opExp_restrict`), and invariance of every $\mathrm{SU}(2)$ sector under $H_{\mathrm{A}}, H_{\mathrm{K}}, \mathbf{J}^2$, and $U_{\mathrm{KA}}$ (`ataFloquetUnitary_mem_of_mem`).
  - Spin-$d/2$ $\mathfrak{su}(2)$ Lie relations and Schur/highest-weight computation of the Casimir eigenvalue $\mathbf{J}^2 = \frac{d}{2}\bigl(\frac{d}{2} + 1\bigr)\mathbb{1}$ (`spinCasimir_eq`, `totalSpinSq_restrict_eq`).
  - Single-sector and full orthogonal direct-sum kicked-top equivalences (`ataFloquetUnitary_intertwine_kickedTop`, `ataFloquetUnitary_restrict_conj_eq_kickedTop`, `ataFloquetUnitary_orthogonal_kickedTop_decomposition`) with corrected parameters $\alpha = 2 b_x$, $\tau_{\mathrm{T}}^{(d)} = 2\tau_{\mathrm{A}}(d + 1)$, and global phase $e^{i \tau_{\mathrm{A}} N / 2}$.
  - Small-$N$ witnesses (`qubitSectorMult_witness_small`, `ataFloquetUnitary_decomposition_witness_two`) and Section 3.1 counterexamples (`kickedTopFloquet_wrong_params_ne`, `ataFloquetUnitary_ne_paper_eq`).
  - Nearest-neighbour Floquet operator `isingChainFloquet`, general perturbed Floquet evolution `perturbedAtaFloquet`, exact disordered-chain factorization `perturbedAtaFloquet_randomChain_eq`, and first-order $O(\delta)$ Trotter splitting asymptotic `isBigO_opExp_perturbation`.

---

## Verification

Verified on the frozen repository commit using:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2604_14798'
lake exe axioms --module 'Papers.arxiv_2604_14798'
```

All declarations depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This document records the statement discrepancies encountered in the compiled LaTeX source (`summary.tex`, `arXiv:2604.14798v1`, David Amaro-Alcalá and Carlos Pineda, *Integrable, Mixed, and Chaotic Dynamics in a Single All-to-All Ising Spin Model*), together with the verified Lean 4 counterexamples and repaired identities proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All discrepancies occur in Section 3.1 and its parameter propagation into Section 3.2, and are repaired cleanly without blocking the main sector-equivalence or perturbation results.

---

### 1. Normalization factor $1/4$ in $J_z^2$ (`summary.tex:438–440`)

- **Source statement**: `summary.tex:438–440` writes
  $$J_z^2 = (\sigma_1^z + \cdots + \sigma_N^z)(\sigma_1^z + \cdots + \sigma_N^z) = \frac{1}{2\tau_{\mathrm{A}}} H_{\mathrm{A}}(\tau_{\mathrm{A}}) + \frac{1}{4} N \mathbb{1}.$$
- **Discrepancy**: By Eq. (`\label{eq:spin-angular-momentum}`, `summary.tex:318`), $J_z \coloneqq \frac{1}{2} \sum_i \sigma_i^z$, so $(\sum_i \sigma_i^z)^2 = 4 J_z^2 = N \mathbb{1} + 2 \sum_{i < k} \sigma_i^z \sigma_k^z$ omits the factor $\frac{1}{4}$ relative to $J_z^2$.
- **Lean counterexample**: `Papers.arxiv_2604_14798.sum_pauliZOp_sq_ne_collectiveSpinZ_sq` (`SpinAlgebra.lean`) proves $(\sum_{i=0}^{N-1} \sigma_i^z)^2 \ne J_z^2$ on `QuantumInformation.QubitSpace N` for every $N > 0$.
- **Repaired identities**:
  - `Papers.arxiv_2604_14798.sum_pauliZOp_sq_eq`: $(\sum_i \sigma_i^z)^2 = N\mathbb{1} + 2 \sum_{i < k} \sigma_i^z \sigma_k^z$.
  - `Papers.arxiv_2604_14798.collectiveSpinZ_sq_eq` and `Papers.arxiv_2604_14798.collectiveSpinZ_sq_eq_ataHamiltonian`: $J_z^2 = \frac{1}{2\tau_{\mathrm{A}}} H_{\mathrm{A}}(\tau_{\mathrm{A}}) + \frac{N}{4}\mathbb{1}$ for $\tau_{\mathrm{A}} \ne 0$, matching $H_{\mathrm{A}}(\tau_{\mathrm{A}}) = 2\tau_{\mathrm{A}}(J_z^2 - \frac{N}{4}\mathbb{1})$ at `summary.tex:442` (`Papers.arxiv_2604_14798.ataHamiltonian_eq`).

---

### 2. Factor of $2$ in the transverse kick coupling $\alpha = 2 b_x$ (`summary.tex:449–453, 469`)

- **Source statement**: Eq. (`\label{eq:equivalence-kt-ata}`, `summary.tex:449–453`) writes
  $$\exp(-i H_{\mathrm{K}}(\alpha)) \exp(-i H_{\mathrm{A}}(\tau_{\mathrm{A}})) = \exp(-i \alpha J_x) \exp\!\left(-i \frac{\tau_{\mathrm{A}} N}{2}\right) \exp(-i 2\tau_{\mathrm{A}} J_z^2),$$
  and Eq. (`\label{eq:transformation-parameter}`, `summary.tex:469`) identifies $\alpha = b_x$.
- **Discrepancy**: Since $H_{\mathrm{K}}(b_x) = b_x \sum_i \sigma_i^x$ (`\label{eq:kick-chain}`, `summary.tex:238`) and $J_x = \frac{1}{2} \sum_i \sigma_i^x$ (`\label{eq:spin-angular-momentum}`, `summary.tex:318`), we have $H_{\mathrm{K}}(b_x) = 2 b_x J_x$ (`Papers.arxiv_2604_14798.kickHamiltonian_eq`), so the exponential is $\exp(-2 i b_x J_x)$ and the effective kicked-top kick angle is $\alpha = 2 b_x$ rather than $\alpha = b_x$. (Eq. `\label{eq:equivalence-kt-ata}` also writes $H_{\mathrm{K}}(\alpha)$ in place of $H_{\mathrm{K}}(b_x)$.)
- **Lean counterexamples**:
  - `Papers.arxiv_2604_14798.kickUnitary_ne_single_spinX_exp` (`SpinAlgebra.lean`) proves $U_{\mathrm{K}}(1) \ne \exp(-i J_x)$ at $N = 1, b_x = 1$.
  - `Papers.arxiv_2604_14798.ataFloquetUnitary_ne_paper_eq` (`KickedTopEquivalence.lean`) refutes the literal right-hand side of Eq. for $U_{\mathrm{KA}}(0, 1)$ at $N = 1, \tau_{\mathrm{A}} = 0, b_x = 1$.
- **Repaired identities**: `Papers.arxiv_2604_14798.kickUnitary_eq_exp` proves $U_{\mathrm{K}}(b_x) = \exp(-2 i b_x J_x)$, and `Papers.arxiv_2604_14798.ataFloquetUnitary_intertwine_kickedTop` establishes sector-by-sector equivalence with $\alpha = 2 b_x$.

---

### 3. Sign of the global phase in $U_{\mathrm{A}}(\tau_{\mathrm{A}})$ (`summary.tex:451`)

- **Source statement**: Eq. (`\label{eq:equivalence-kt-ata}`, `summary.tex:451`) factors out the scalar phase $\exp\!\left(-i \frac{\tau_{\mathrm{A}} N}{2}\right)$.
- **Discrepancy**: Substituting $H_{\mathrm{A}}(\tau_{\mathrm{A}}) = 2\tau_{\mathrm{A}}(J_z^2 - \frac{N}{4}\mathbb{1})$ (`summary.tex:442`) into $\exp(-i H_{\mathrm{A}}(\tau_{\mathrm{A}}))$ gives
  $$-i H_{\mathrm{A}}(\tau_{\mathrm{A}}) = +i \frac{\tau_{\mathrm{A}} N}{2} \mathbb{1} - 2 i \tau_{\mathrm{A}} J_z^2,$$
  so the global phase factor is $\exp\!\left(+i \frac{\tau_{\mathrm{A}} N}{2}\right)$, opposite in sign to `summary.tex:451`.
- **Lean counterexample**: `Papers.arxiv_2604_14798.ataUnitary_ne_neg_phase_mul_exp` (`SpinAlgebra.lean`) proves $U_{\mathrm{A}}(1) \ne e^{-i/2} \exp(-2 i J_z^2)$ on `QuantumInformation.QubitSpace 1` at $N = 1, \tau_{\mathrm{A}} = 1$.
- **Repaired identities**: `Papers.arxiv_2604_14798.ataUnitary_eq_phase_mul_exp` and `Papers.arxiv_2604_14798.ataFloquetUnitary_eq_exp_mul_exp` establish the exact factorization with global phase $e^{+i \tau_{\mathrm{A}} N / 2}$.

---

### 4. Sector twist parameter $\tau_{\mathrm{T}} = 2 \tau_{\mathrm{A}} (2j + 1)$ (`summary.tex:468–471, 528`)

- **Source statement**: Eq. (`\label{eq:transformation-parameter}`, `summary.tex:470`) states
  $$\tau_{\mathrm{T}} = \tau_{\mathrm{A}} \frac{j}{2(2J + 1)},$$
  and Eq. (`\label{eq:goe_perturbation_evolution}`, `summary.tex:528`) writes the unperturbed twist exponential as $\exp\!\left(-i \frac{\tau_{\mathrm{T}}}{2(2J+1)} J_z^2\right)$ rather than $\exp\!\left(-i \frac{\tau_{\mathrm{T}}}{2j+1} J_z^2\right)$ from Eq. (`\label{eq:evolution-kt}`, `summary.tex:329`).
- **Discrepancy**: On an irreducible spin-$j$ sector $\Gamma_j \simeq \mathrm{Sym}^d(\mathbb{C}^2)$ ($j = d/2$, dimension $2j + 1 = d + 1$), equating the quadratic twist exponent $-2 i \tau_{\mathrm{A}} J_z^2$ of $U_{\mathrm{A}}(\tau_{\mathrm{A}})$ with $-i \frac{\tau_{\mathrm{T}}}{2j+1} J_z^2$ in Eq. gives
  $$\frac{\tau_{\mathrm{T}}}{2j + 1} = 2\tau_{\mathrm{A}} \implies \tau_{\mathrm{T}}^{(d)} = 2 \tau_{\mathrm{A}} (d + 1) = 2 \tau_{\mathrm{A}} (2j + 1).$$
  The source formula in Eq. mixes the spin label $j$ with the sector dimension $2j+1$ (`\spinsize` = $J$ is also used inconsistently at `summary.tex:474, 558`) and inverts/halves the scaling factor. The factor $2$ in the denominator of `summary.tex:528` reflects the same typo.
- **Lean counterexample**: `Papers.arxiv_2604_14798.kickedTopFloquet_wrong_params_ne` (`KickedTopEquivalence.lean`) proves on the spin-$1$ ($d = 2$, $2j + 1 = 3$) kicked-top sector at $\tau_{\mathrm{A}} = 1/4, b_x = 0$ that the corrected operator $U_{\mathrm{KT}}^{(2)}(3/2, 0)$ is not equal to $c \cdot U_{\mathrm{KT}}^{(2)}(1/24, 0)$ for **any** scalar $c \in \mathbb{C}$, ruling out agreement even up to an arbitrary global phase.
- **Repaired results**: `Papers.arxiv_2604_14798.ataFloquetUnitary_intertwine_kickedTop`, `Papers.arxiv_2604_14798.ataFloquetUnitary_restrict_conj_eq_kickedTop`, and `Papers.arxiv_2604_14798.ataFloquetUnitary_orthogonal_kickedTop_decomposition` prove the exact sector-by-sector and orthogonal direct-sum equivalence of $U_{\mathrm{KA}}(\tau_{\mathrm{A}}, b_x)$ with $e^{i \tau_{\mathrm{A}} N / 2} U_{\mathrm{KT}}^{(d_i)}(2\tau_{\mathrm{A}}(d_i + 1), 2 b_x)$, and `Papers.arxiv_2604_14798.perturbedAtaFloquet` defines the perturbed evolution directly on $U_{\mathrm{A}}(\tau_{\mathrm{A}})$.
