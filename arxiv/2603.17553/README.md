# Formalization of `arXiv:2603.17553v1`: Damped Driven Jaynes–Cummings Semigroups

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies identified during formalization of A. I. Komech and E. A. Kopylova, *On dynamical semigroup for damped driven Jaynes--Cummings equations* (`arXiv:2603.17553v1`, `Klas-QQ-60-Ex-S-aa.tex`), together with verified Lean 4 counterexamples and amended statements in `Papers/arxiv_2603_17553/` proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Section 2, Lemma 2.2 and Section 3, eq. `(3.4)`: Nonpositivity of $D_1$

- **Source statement**: Lemma 2.2 states that all hypotheses **H1–H3** hold for the unshifted dissipator $D_1 \rho = a \rho a^\dagger - \frac{1}{2} a^\dagger a \rho - \frac{1}{2} \rho a^\dagger a$. In Section 3 (`(3.4)`), the proof rewrites $\mathrm{tr}(\rho a \rho a^\dagger - a^\dagger a \rho^2) = \sum_{i,k} a_{ik} a^\dagger_{ki}(\rho_i \rho_k - \rho_k^2)$ and symmetrizes to $-\frac{1}{2}\sum_{i,k}|a_{ik}|^2(\rho_i - \rho_k)^2 \le 0$.
- **Note**: Because $[a, a^\dagger] = 1$, $a$ is non-normal and $|a_{ik}|^2 \ne |a_{ki}|^2$ in general. Swapping $i \leftrightarrow k$ produces an additional positive commutator contribution $\frac{1}{2}\sum_i \rho_i^2 \sum_k(|a_{ik}|^2 - |a_{ki}|^2) = \frac{1}{2}\|\rho\|_{\mathrm{HS}}^2$. Furthermore, $D_1^\dagger = D_{a^\dagger} + I$ rather than $D_{a^\dagger}$ alone (`formalAdjointComplexDissipator_basicDissipator_eq_adjointSwapDissipator_add_id`). The exact quadratic-form identities proved in `Papers/arxiv_2603_17553/Dissipator.lean` (`inner_basicDissipator_eq_commutator_norm_sq`, `inner_formalAdjointBasicDissipator_eq_commutator_norm_sq`, `exists_spectral_sum_basicDissipator`) are:
  $$\langle \rho, D_1 \rho \rangle_{\mathrm{HS}} = \langle \rho, D_1^\dagger \rho \rangle_{\mathrm{HS}} = -\frac{1}{2}\|[a, \rho]\|_{\mathrm{HS}}^2 + \frac{1}{2}\|\rho\|_{\mathrm{HS}}^2.$$
- **Counterexamples in Lean**:
  - `rampCounterexampleState` ($\rho = 2|0,s_+\rangle\langle 0,s_+| + |1,s_+\rangle\langle 1,s_+|$) in `Papers/arxiv_2603_17553/DissipatorRepair.lean` gives $\|\rho\|_{\mathrm{HS}}^2 = 5$, $\|[a,\rho]\|_{\mathrm{HS}}^2 = 3$, and $\langle \rho, D_1 \rho \rangle_{\mathrm{HS}} = \langle \rho, D_1^\dagger \rho \rangle_{\mathrm{HS}} = 1 > 0$ (`inner_basicDissipator_rampCounterexampleState_eq_one`, `not_isNonposDissipator_basicDissipator`, instantiated concretely on $\ell^2(\mathbb{N};\mathbb{C})$ in `exists_counterexample_canonicalBosonSpace`).
  - `not_contractionSemigroup_jcGeneratorPMap_basicDissipator` in `Papers/arxiv_2603_17553/JaynesCummings.lean` proves that for any $\gamma > 0$ and any polynomial symmetric pumping $A^e$, $\mathbb{A}_1$ is not dissipative and $\overline{\mathbb{A}_1}$ generates no contraction semigroup on $\mathrm{HS}$.
- **Verified repairs**:
  1. *Sharp scalar shift*: `isNonposDissipator_shiftedBasicDissipator_iff` (`DissipatorRepair.lean`) proves that $D_1 - c I$ satisfies **H1–H3** if and only if $c \ge 1/2$ (necessity proved via `rampCoreState`).
  2. *Symmetric Lindblad dissipator*: `isNonposDissipator_symmetricDissipator` (`DissipatorRepair.lean`) proves that $D_{\mathrm{sym}} = D_1 + D_{a^\dagger}$ satisfies $D_{\mathrm{sym}}^\dagger = D_{\mathrm{sym}}$ and $\langle \rho, D_{\mathrm{sym}} \rho \rangle_{\mathrm{HS}} = -\|[a,\rho]\|_{\mathrm{HS}}^2 \le 0$.
  3. *Quasi-contractive semigroup for unshifted $D_1$*: `exists_semigroup_jcGeneratorPMap_basicDissipator` (`JaynesCummings.lean`) uses exponential shifting from $D_1 - \frac{1}{2}I$ to prove that for every physical Jaynes–Cummings pumping and $\gamma \ge 0$, $\overline{\mathbb{A}_1}$ generates a strongly continuous semigroup $S_1(t)$ satisfying $\|S_1(t)\rho_0\|_{\mathrm{HS}} \le e^{(\gamma/2)t}\|\rho_0\|_{\mathrm{HS}}$, with classical solutions on $\mathcal{D}(\overline{\mathbb{A}_1})$ and generalised solutions for all $\rho_0 \in \mathrm{HS}$.

---

### 2. Section 2, Remark 2.1(ii): Sufficiency of $Q_j = R_j^\dagger$ for **H3**

- **Source statement**: Remark 2.1(ii) states that **H3** holds whenever $Q_j = R_j^\dagger$ for all $j$ in $D\rho = \sum_j Q_j \rho R_j$.
- **Note**: Without compensating anticommutator damping terms $-\frac{1}{2}\{R_j^\dagger R_j, \rho\}$, a sandwich term $R_j^\dagger \rho R_j$ is positive-type rather than nonpositive.
- **Counterexamples in Lean**:
  - `not_isNonposDissipator_id` in `Papers/arxiv_2603_17553/DissipatorRepair.lean` takes the single-term dissipator $D\rho = 1 \cdot \rho \cdot 1$ ($Q_1 = R_1^\dagger = 1$), which satisfies **H1–H2** yet yields $\langle \rho, D\rho \rangle_{\mathrm{HS}} = 1 > 0$ on $\rho = |0, s_+\rangle\langle 0, s_+|$.
  - `not_isNonposDissipator_negPauliSigma1Sandwich` gives an additional counterexample $D\rho = -\sigma_1 \rho \sigma_1$, which satisfies **H1–H2** yet yields $\langle \rho, D\rho\rangle_{\mathrm{HS}} = 2 > 0$ on $\rho = |0, s_+\rangle\langle 0, s_+| - |0, s_-\rangle\langle 0, s_-|$.
- **Verified repair**: `DissipatorRepair.lean` proves **H1–H3** for genuine Lindblad structures (`anticommutatorDampingDissipator`, `selfAdjointLindbladDissipator`, general `lindbladDissipator`, `pairedLindbladDissipator`, and finite sums via `isNonposDissipator_lindblad_list_sum`), recovering $D_1 - \frac{1}{2}I$ at $L = a$ and $D_{\mathrm{sym}}$ in paired form (`lindbladDissipator_bpAnnihil_eq`, `pairedLindbladDissipator_bpAnnihil_eq`).

---

### 3. Section 2, Theorem 2.4(i) and Section 4: Missing Full-Domain Adjoint Dissipativity

- **Source statement**: Theorem 2.4(i) asserts that **H1–H3** imply $\overline{\mathbb{A}}$ generates a contraction semigroup on $\mathrm{HS}$. Section 4 appeals to Engel–Nagel Corollary II.3.17 from Lemma 4.1, which establishes nonpositivity of $\mathbb{A}$ and $\mathbb{A}^\dagger$ on the finite-rank core $\mathcal{D}$.
- **Note**: Lemma 4.1 holds on $\mathcal{D}$ (`inner_jcGeneratorPMap_nonpos`, `inner_jcGeneratorPMap_adjoint_on_core_nonpos` in `Semigroup.lean`), but Engel–Nagel Corollary II.3.17 requires dissipativity of the Hilbert-space adjoint $\mathbb{A}^\dagger$ on its **full domain** $\mathcal{D}(\mathbb{A}^\dagger)$. For high-degree symmetric polynomial pumpings $A^e$, $H$ can fail to be essentially self-adjoint on $X_\infty$ (limit-circle case), so $\mathcal{D}$ is not a core for $\mathbb{A}^\dagger$ and $\mathbb{A}^\dagger$ need not remain dissipative on $\mathcal{D}(\mathbb{A}^\dagger) \setminus \mathcal{D}$.
- **Counterexamples in Lean**:
  - `LimitCircle.lean` and `Counterexample.lean` construct the symmetric limit-circle boson polynomial $S_7 = i\bigl(a^\dagger (a a^\dagger)^7 - (a a^\dagger)^7 a\bigr)$ (`limitCirclePoly`) and pumping `limitCirclePumpingPoly M ωc ωa`, satisfying **H1–H2**, together with the rank-one state `limitCircleState` $\sigma \in \mathcal{D}(\mathbb{A}^\dagger) \setminus \mathcal{D}$.
  - Both for $D = 0$ (`not_contractionSemigroup_limitCircle_zero`, any $M > 0$) and for the nonzero dissipator $D = D_{\mathrm{sym}}$ satisfying **H1–H3** (`counterexample_unrepaired_theorem_symmetricDissipator`, concretely instantiated on $\ell^2(\mathbb{N};\mathbb{C})$ with standing parameters $\omega_c = \omega_a = p = \gamma = 1$ in `counterexample_canonicalBosonSpace` and `exists_counterexample_unrepaired_canonicalBosonSpace`), $\langle \sigma, \mathbb{A}^\dagger \sigma \rangle_{\mathrm{HS}} > 0$, so $\overline{\mathbb{A}}$ is neither m-dissipative nor the generator of any contraction semigroup.
- **Verified repairs**:
  1. *General theorem*: `exists_contractionSemigroup_jcGeneratorPMap` (`Semigroup.lean`) proves contraction semigroup generation under **H1–H3**, $\gamma \ge 0$, and full-domain nonpositivity of $\mathbb{A}^\dagger$ on $\mathcal{D}(\mathbb{A}^\dagger)$ (and `not_exists_contractionSemigroup_jcGeneratorPMap_of_exists_adjoint_pos` records necessity).
  2. *Unconditional physical Jaynes–Cummings theorem*: `PhotonCutoff.lean` introduces a piecewise-linear photon-number tent cutoff (`tentCutoffCore`) to prove full-domain dissipativity of $\mathbb{A}^\dagger$ unconditionally for every `IsPhysicalJCPumping` (any Hermitian spin-matrix polynomial in $a^\dagger a$ plus any linear drive $a \otimes B + a^\dagger \otimes B^\dagger$, including $A^e = 0$, $a + a^\dagger$, and $a^\dagger a$). `JaynesCummings.lean` then establishes unconditional contraction semigroup generation, classical solutions on $\mathcal{D}(\overline{\mathbb{A}})$, and generalised solutions for $D = 0$, $D = D_1 - c I$ ($c \ge 1/2$, $\gamma \ge 0$), and $D = D_{\mathrm{sym}}$ ($\gamma \ge 0$), as well as the exponential-shift quasi-contraction semigroup for $D_1$.

---

### 4. Minor Clarifications

- **Section 3, Remark 3.1**: The remark notes that the nonpositivity proof relies essentially on symmetry of $\rho$. `nonHermitianCoreCounterexample` ($T = i |0, s_+\rangle\langle 0, s_+|$) in `DissipatorRepair.lean` verifies concretely that $\mathrm{Re}\,\mathrm{tr}(T \cdot D_{\mathrm{sym}} T) = 1 > 0$ (`re_operatorTrace_nonHermitianCoreCounterexample`), highlighting the distinction between the symmetric bilinear trace $\mathrm{tr}(TS)$ and the Hermitian Hilbert–Schmidt inner product $\mathrm{tr}(T^\dagger S)$.
- **Section 2, Definition 2.3, eq. `(2.17)`**: The integrand writes $[\mathbb{A}(\tau)\rho(\tau)]_{n,s;n',s'}$, although $A^e$ and $\mathbb{A}$ are time-independent throughout the paper. In `Defs.lean`, `IsGeneralisedSolution` uses the time-independent continuous extension `generatorEntryCLM`.

## Source & Attribution

- **Title**: *On dynamical semigroup for damped driven Jaynes-Cummings equations*
- **Author(s)**: A. I. Komech, E. A. Kopylova
- **Copyright**: Copyright © 2026 A. I. Komech, E. A. Kopylova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.17553 (`arXiv:2603.17553v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This directory formalizes A. I. Komech and E. A. Kopylova, *On dynamical semigroup for damped driven Jaynes--Cummings equations* (`arXiv:2603.17553v1`, `Klas-QQ-60-Ex-S-aa.tex`), entirely within `namespace Papers.arxiv_2603_17553`. Every definition, lemma, theorem, and counterexample is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

Where source statements contain mathematical gaps—namely nonpositivity (**H3**) for the unshifted dissipator $D_1$ in Lemma 2.2 / `(3.4)`, the $Q_j = R_j^\dagger$ criterion in Remark 2.1(ii), and omission of full-domain adjoint dissipativity in Theorem 2.4(i)—the formalization provides both compiling Lean counterexamples under all standing hypotheses and amended theorems:

1. **General contraction semigroup generation**: requires full-domain nonpositivity of $\mathbb{A}^\dagger$ on $\mathcal{D}(\mathbb{A}^\dagger)$ in addition to **H1–H3** (`exists_contractionSemigroup_jcGeneratorPMap`).
2. **Unconditional physical Jaynes–Cummings generation**: for all physical pumpings `IsPhysicalJCPumping` (any Hermitian spin-matrix polynomial in $a^\dagger a$ plus a linear bosonic drive $a \otimes B + a^\dagger \otimes B^\dagger$, covering $A^e = 0$, $a + a^\dagger$, and $a^\dagger a$), full-domain adjoint dissipativity holds unconditionally via a photon-number tent cutoff (`PhotonCutoff.lean`), giving contraction semigroups for $D = 0$, $D = D_1 - c I$ ($c \ge 1/2$), and $D_{\mathrm{sym}} = D_1 + D_{a^\dagger}$, and an exponentially shifted quasi-contractive $C_0$-semigroup of growth bound $(\gamma/2, 1)$ for unshifted $D_1$.

Details, exact citations, and Lean counterexamples are documented in `## Formalization Notes`.

---

## Upstream Carriers Reused

- **Spinors and Pauli matrices**: `EuclideanSpace ℂ (Fin 2)`, `TauCeti.pauli` (`TauCeti.LinearAlgebra.Matrix.Pauli`), `Matrix.toEuclideanCLM` (`TauCeti.Analysis.Matrix.EuclideanLin`).
- **Coupled Hilbert space $X = F \mathbin{\widehat{\otimes}} \mathbb{C}^2$**: `HilbertTensor ℂ F (EuclideanSpace ℂ (Fin 2))` (`PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic`) and $\ell^2(\mathbb{N}; \mathbb{C})$ (`lp (fun _ : ℕ ↦ ℂ) 2`).
- **Hilbert–Schmidt operators and operator trace**: `TauCeti.HilbertSchmidtOp ℂ X X` (`PaperLib.Analysis.OperatorIdeal.MultilinearHilbertSchmidt`), `TauCeti.mem_nuclearOperators_iff_mem_traceClass` (`PaperLib.Analysis.OperatorIdeal.NuclearTraceClass`), `ContinuousLinearMap.operatorTrace` (`PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt`), and `TauCeti.Analysis.InnerProductSpace.Parseval`.
- **Noncommutative boson polynomials**: `MonoidAlgebra (Matrix (Fin 2) (Fin 2) ℂ) (FreeMonoid Bool)` (`Mathlib.Algebra.MonoidAlgebra.Basic`).
- **Unbounded operators, accretive/dissipative operators, and $C_0$-semigroups**: `LinearPMap` (`Mathlib.Topology.Algebra.Module.LinearPMap`), `LinearPMap.closure_add_toPMap_top` (`PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint`), and `TauCeti.Semigroups.{ContractionSemigroup,StronglyContinuousSemigroup,IsDissipative,IsMDissipative,IsClassicalSolution,IsMildSolution,HasGrowthBound,expShift}` (`TauCeti.Analysis.Semigroups.*`).

---

## Module Map

- [Papers/arxiv_2603_17553.lean](Papers/arxiv_2603_17553/): Root export umbrella for all paper modules.
- [FockSpace.lean](Papers/arxiv_2603_17553/FockSpace.lean): Spinor basis, Pauli matrices $\sigma_1, \sigma_3$, coupled space `JCStateSpace F`, orthonormal basis $|n, s_\pm\rangle$, finite-ket core $X_\infty$, creation/annihilation/number operators `(1.1)`, and `BosonPoly` evaluation and shift bounds.
- [Defs.lean](Papers/arxiv_2603_17553/Defs.lean): Real Hilbert space `HermitianHS F` (`HS`, Def. 1.1, `(1.5)`), matrix entries and Parseval identity `(2.12)`–`(2.13)`, finite-rank core $\mathcal{D}$ (Def. 1.2, `(1.6)`), hypotheses **H1–H3**, $H_0, V, H, K, \mathbb{A}$ (`(1.2)`–`(1.4)`, `(1.9)`), $D_1$, $D_1 - c I$, $D_{a^\dagger}$, $D_{\mathrm{sym}}$, continuous entry functionals `generatorEntryCLM`, and `IsGeneralisedSolution` (Def. 2.3, `(2.17)`).
- [Dissipator.lean](Papers/arxiv_2603_17553/Dissipator.lean): **H1–H2** verification for $D_1$, $D_1 - c I$, $D_{a^\dagger}$, $D_{\mathrm{sym}}$; Section 3 formal adjoint `(3.1)` ($D_1^\dagger = D_{a^\dagger} + I$, $D_{\mathrm{sym}}^\dagger = D_{\mathrm{sym}}$), trace reduction `(3.2)`, finite spectral resolution `(3.3)`, and exact commutator-norm identities repairing `(3.4)`.
- [DissipatorRepair.lean](Papers/arxiv_2603_17553/DissipatorRepair.lean): Concrete `CanonicalBosonSpace := lp (fun _ : ℕ ↦ ℂ) 2`; counterexample `rampCounterexampleState` refuting **H3** for unshifted $D_1$; sharp equivalence `isNonposDissipator_shiftedBasicDissipator_iff` ($1/2 \le c$); **H3** for $D_{a^\dagger}$ and $D_{\mathrm{sym}}$; Remark 2.1(ii) counterexamples and general Lindblad channel repairs; Remark 3.1 non-Hermitian trace counterexample; pumping checks for $a + a^\dagger$ and $a^\dagger a$; unitary conjugation `unitaryConjHS` for $\gamma = 0$ `(1.7)`.
- [Semigroup.lean](Papers/arxiv_2603_17553/Semigroup.lean): Trace formula, orthogonality `(1.11)`, Pythagorean identity, and skew-symmetry `(1.10)` of $K$ (Remark 1.3, `(4.1)`–`(4.2)`); core adjoint inclusion and Lemma 4.1; banded matrix structure `(2.16)` and closability of $\mathbb{A}$; Hilbert-space Engel–Nagel II.3.17 criterion; amended Theorem 2.4 (`exists_contractionSemigroup_jcGeneratorPMap`) and its converse obstruction.
- [LimitCircle.lean](Papers/arxiv_2603_17553/LimitCircle.lean): Symmetric limit-circle polynomial $S_7$ (`limitCirclePoly`), pumping `limitCirclePumpingPoly`, normalizable deficiency state `limitCircleState`, and exact generator pairings.
- [Counterexample.lean](Papers/arxiv_2603_17553/Counterexample.lean): Refutation of un-amended Theorem 2.4(i) under **H1–H3** (`D = 0` and nonzero `D = symmetricDissipator`), instantiated with $\omega_c = \omega_a = p = \gamma = 1$ on `CanonicalBosonSpace`.
- [PhotonCutoff.lean](Papers/arxiv_2603_17553/PhotonCutoff.lean): Physical pumping class `IsPhysicalJCPumping`, piecewise-linear photon tent cutoff `tentCutoffCore`, convergence and commutator/dissipator tail bounds, and unconditional full-domain $\mathbb{A}^\dagger$ dissipativity for $D = 0$, $D_1 - c I$ ($c \ge 1/2$), and $D_{\mathrm{sym}}$.
- [JaynesCummings.lean](Papers/arxiv_2603_17553/JaynesCummings.lean): Generator of `S.expShift`, unconditional contraction semigroups and classical/generalised solutions for physical Jaynes–Cummings pumpings ($D = 0$, $D_1 - c I$ with $c \ge 1/2$, $D_{\mathrm{sym}}$), exponential-shift quasi-contraction semigroup for $D_1$ (growth bound $(\gamma/2, 1)$) alongside non-contraction for $\gamma > 0$, and joint non-vacuity instantiations on `CanonicalBosonSpace`.
