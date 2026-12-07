# An Algebraically Closed Family of Informational $n$-Qubit Purity Invariants

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2607.24987v1` (*An algebraically closed family of informational n-qubit purity invariants*) by Markus Frembs, Giovanni Natale, Christopher S. P. Wever, and Philipp A. Höhn. All definitions, propositions, lemmas, theorems, and examples from the source manuscript are formalized in `namespace Papers.arxiv_2607_24987` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no unproven assumptions or external hypotheses.

## Formalization Notes

All main results of `arXiv:2607.24987v1` — including Proposition 1, Lemma 3, Lemma 4, Lemma 5, Theorem 1, Lemma 6, Theorem 2, and the Appendix theorems and tables — hold as stated and are proved in full under standard Lean axioms. Three minor local statement or proof-display discrepancies in `arXiv:2607.24987v1` were identified during formalization; none affect Theorem 1, Lemma 6, or Theorem 2. Each is formalized with both a public counterexample theorem for the literal printed expression and the sharp amended statement, together with a boundary clarification on an auxiliary remark in the proof of Lemma 6:

### 1. Identity Exclusion in $[J, L]$ (Lemma 2)

- **Location**: Section 2 (`ExplicitConstruction.tex:95`) and Appendix C (`App-ProofAlgebraicClosure.tex:11`) of `arXiv:2607.24987v1`.
- **Printed statement**: For $n \ge 2$, the normalized commutator set satisfies $[J, L] = J$.
- **Note**: By definition (`ExplicitConstruction.tex:48-49`), $\mathbf{1} \in J$ (`0 ∈ d.setJ`), whereas $[J, L]$ consists of normalized commutators $\frac{1}{2i}[P, Q]$ of anti-commuting pairs $P \in J, Q \in L$ (`sympOmega u v = 1`). Any two anti-commuting Pauli operators satisfy $u \ne v$, so $u + v \ne 0$ in `SympVec n`; thus $\mathbf{1} \notin [J, L]$. Every non-identity element of $J$ ($J^\circ = J \setminus \{\mathbf{1}\}$) does belong to $[J, L]$ for $n \ge 2$.
- **Lean formalization** (all verified under standard Lean axioms; inhabited by `Papers.arxiv_2607_24987.canonicalPurityData`):
  - Counterexample to the literal equality: `Papers.arxiv_2607_24987.GenPurityData.setComm_setJ_setL_ne_setJ` (`setComm d.setJ d.setL ≠ d.setJ` for all $n \ge 1$).
  - Sharp amended identity for $n \ge 2$: `Papers.arxiv_2607_24987.GenPurityData.setComm_setJ_setL` (`setComm d.setJ d.setL = (d.finsetJCircle : Set (SympVec n))`).
  - Single-qubit boundary case $n = 1$: `Papers.arxiv_2607_24987.GenPurityData.setComm_setJ_setL_of_eq_one` (`setComm d.setJ d.setL = ∅`).
- **Downstream impact**: None. Downstream arguments only use the inclusion $[J, L] \subseteq J$ and the exact identity $[J, J] = L$ (`GenPurityData.setComm_setJ_setJ`) for $n \ge 2$.

---

### 2. Self Anti-Commutators in $\{J^\circ, J^\circ\}$ for $n \ge 3$

- **Location**: Appendix C (`App-ProofAlgebraicClosure.tex:93, 106`) of `arXiv:2607.24987v1`.
- **Printed statement**: In the appendix discussion of $J^\circ = J \setminus \{\mathbf{1}\}$, lines 93 and 106 write $\{J^\circ, J^\circ\} = J^\circ$ for $n \ge 3$ while line 103 writes $\{J^\circ, J^\circ\} = \{\mathbf{1}\}$ for $n = 2$.
- **Note**: For any subset $S \subset \widetilde{\mathcal{P}}_n$, $\{S, S\} = \{\frac{1}{2}\{P, Q\} \ne 0 \mid P, Q \in S\}$ includes diagonal pairs $P = Q \in S$, for which $\frac{1}{2}\{P, P\} = P^2 = \mathbf{1}$ (`0 : SympVec n`). At $n = 2$ (where $J^\circ$ is a 5-element pairwise anti-commuting pentagon), line 103 relies on these diagonal pairs to obtain $\{J^\circ, J^\circ\} = \{\mathbf{1}\}$. Under the same definition, $\mathbf{1} \in \{J^\circ, J^\circ\}$ for all $n \ge 2$, so $\{J^\circ, J^\circ\} = J$ (rather than $J^\circ$) for $n \ge 3$; restricting to *distinct* commuting pairs $P \ne Q$ in $J^\circ$ yields $J^\circ$ for $n \ge 3$ (and $\emptyset$ for $n = 2$).
- **Lean formalization** (inhabited by `Papers.arxiv_2607_24987.canonicalPurityData`):
  - Counterexample to the literal equality: `Papers.arxiv_2607_24987.GenPurityData.setAntiComm_jCircle_ne_jCircle` (`setAntiComm ↑d.finsetJCircle ↑d.finsetJCircle ≠ ↑d.finsetJCircle` for $n \ge 2$).
  - Two-qubit identity ($n = 2$): `Papers.arxiv_2607_24987.GenPurityData.setAntiComm_jCircle_of_eq_two` (`= {0}`).
  - Sharp amended identity ($n \ge 3$): `Papers.arxiv_2607_24987.GenPurityData.setAntiComm_jCircle_of_three_le` (`= d.setJ`).
  - Distinct-pair identity ($n \ge 3$): `Papers.arxiv_2607_24987.GenPurityData.setAntiComm_distinct_jCircle_of_three_le` (`= ↑d.finsetJCircle`).
- **Downstream impact**: None.

---

### 3. Sign Convention in the Illustrative Pure-State Witness for Proposition 1

- **Location**: Section 1.3 (`Background.tex:46-49`) of `arXiv:2607.24987v1`.
- **Printed expression**: To exhibit a pure $3$-qubit state on which the $7$-element maximally anti-commuting Pauli set $\mathcal{S}$ (`naiveThreeQubitSet`) fails to match $|000\rangle$, the proof displays
  $$\rho_{\mathrm{draft}} = \frac{1}{8}(\mathbf{1} + XX\mathbf{1} + YY\mathbf{1} + ZZ\mathbf{1} + \mathbf{1}\mathbf{1}Y + XXY + YYY + ZZY).$$
- **Note**: On two qubits, $(X \otimes X)(Z \otimes Z) = (-iY) \otimes (-iY) = -Y \otimes Y$, so the stabilizer group with $+XX$ and $+YY$ has $-ZZ$ (the Bell state $|\Psi^+\rangle = \frac{1}{\sqrt{2}}(|01\rangle + |10\rangle)$ satisfies $\langle\Psi^+|XX|\Psi^+\rangle = +1$, $\langle\Psi^+|YY|\Psi^+\rangle = +1$, $\langle\Psi^+|ZZ|\Psi^+\rangle = -1$). With $+ZZ\mathbf{1}$ and $+ZZY$, $\rho_{\mathrm{draft}}$ has negative expectation value $-1/2$ on $|00\rangle\langle 00| \otimes |+i\rangle\langle +i|$ and satisfies $\rho_{\mathrm{draft}}^2 \ne \rho_{\mathrm{draft}}$. Flipping the signs of $ZZ\mathbf{1}$ and $ZZY$ gives the genuine rank-1 projector $|\Psi^+\rangle\langle\Psi^+|_{12} \otimes |+i\rangle\langle +i|_3$, whose vanishing information $I_\psi(\mathcal{S}) = 0$ (`bzInfo_naiveRepairedState_naiveThreeQubitSet`) matches `Background.tex:50-54`.
- **Lean formalization**:
  - Disproof of the literal displayed operator `naiveDraftRho`: `Papers.arxiv_2607_24987.naiveDraftRho_not_idempotent`, `Papers.arxiv_2607_24987.naiveDraftRho_not_posSemidef`, and `Papers.arxiv_2607_24987.naiveDraftRho_not_isDensityMatrix`.
  - Repaired pure state $|\Psi^+\rangle_{12} \otimes |+i\rangle_3$: `Papers.arxiv_2607_24987.naiveRepairedState`, `Papers.arxiv_2607_24987.norm_naiveRepairedState`, and `Papers.arxiv_2607_24987.pureStateDensity_naiveRepairedState`.
  - Full proof of Proposition 1 for all $n \ge 3$: `Papers.arxiv_2607_24987.prop_naive_generalisation` and `Papers.arxiv_2607_24987.exists_pure_states_bzInfo_ne_of_maxAnticomm`.
- **Downstream impact**: None; Proposition 1 holds unconditionally for every $n \ge 3$.

---

### 4. Minor Boundary Note on Lemma 6 (Appendix F)

- **Formalization note**: Lemma 6 (Section 2, `ExplicitConstruction.tex:180-182`) states that the purity-invariant family forms a single orbit under Clifford conjugation; this holds for all $n \ge 1$ (`Papers.arxiv_2607_24987.purityFamilyFinsets_eq_cliffordOrbit`). In Appendix F (`App-ProofCliffordInvariance.tex:8`), the auxiliary remark that any unitary $U \in U(2^n)$ mapping $J$ into $\mathcal{P}_n$ must belong to $\mathrm{Cl}_n$ invokes Lemma 2 (`[J, J] = L`), which requires $n \ge 2$ (at $n = 1$, $J = \{\mathbf{1}\}$ is fixed by every unitary in $U(2)$). Accordingly, `Papers.arxiv_2607_24987.GenPurityData.mem_cliffordGroup_of_conj_setJ` carries the natural hypothesis `2 ≤ n`.

## Source & Attribution

- **Title**: *An algebraically closed family of informational n-qubit purity invariants*
- **Author(s)**: Markus Frembs, Giovanni Natale, Christopher S. P. Wever, Philipp A. Höhn
- **Copyright**: Copyright © 2026 Markus Frembs, Giovanni Natale, Christopher S. P. Wever, Philipp A. Höhn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.24987 (`arXiv:2607.24987v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

For an $n$-qubit quantum state $\rho$ with Bloch expansion $\rho = 2^{-n}\sum_{P \in \widetilde{\mathcal{P}}_n} \alpha_P P$ over the $4^n$ Hermitian Pauli operators $\widetilde{\mathcal{P}}_n$, the Brukner–Zeilinger information contained in a Pauli subset $S \subset \widetilde{\mathcal{P}}_n$ is
$$I_\rho(S) = \sum_{P \in S} \alpha_P^2.$$
A subset $S$ is an *informational purity invariant* (`IsPurityInvariant`) if $I_\psi(S)$ takes a constant value across all pure $n$-qubit states $|\psi\rangle \in \mathbb{C}^{2^n}$ ($\|\psi\| = 1$).

- **Failure of naive $n \ge 3$ generalization (`Proposition 1`)**: For $n \ge 3$, maximal sets $\mathcal{S} \subset \widetilde{\mathcal{P}}_n$ of mutually anti-commuting Pauli operators (cardinality $2n + 1$) are not purity invariants (`prop_naive_generalisation`, `exists_pure_states_bzInfo_ne_of_maxAnticomm`).
- **Explicit construction and quadratic refinement (`Definition 1`, `Lemmas 1–3`)**: Starting from any pair of maximal Abelian subgroups $A, B \le \widetilde{\mathcal{P}}_n$ with $A \cap B = \{\mathbf{1}\}$, codimension-$1$ subgroups $\tilde{A} < A$, $\tilde{B} < B$, and complementary generators $a \in A \setminus \tilde{A}$, $b \in B \setminus \tilde{B}$ satisfying $[a, \tilde{B}] = 0 = [b, \tilde{A}]$, the four-piece subset
  $$J = \{\tilde{A}, \tilde{B}\} \cup \{a\tilde{A}, b\tilde{B}\} \cup [\tilde{A}, b\tilde{B}] \cup [a\tilde{A}, \tilde{B}]$$
  is the zero locus of a $\mathbb{Z}_2$-quadratic form $\varphi : \mathbb{Z}_2^{2n} \to \mathbb{Z}_2$ satisfying $\varphi(u + v) = \varphi(u) + \varphi(v) + \omega(u, v)$ (`GenPurityData.phiZeroOne_add`). Consequently $J$ and its complement $L = \widetilde{\mathcal{P}}_n \setminus J$ satisfy the algebraic closure laws $\{J, J\} = J$, $\{L, L\} = J$, $[J, L] = J^\circ$ ($n \ge 2$), $\{J, L\} = L$, $[J, J] = L$ ($n \ge 2$), and $[L, L] = L$.
- **Arf / Gauss sum, maximal Abelian intersection, and constant commutants (`Lemmas 3–5`)**: Evaluating $\Delta(\phi) = \sum_w (-1)^{\varphi(w)} = -2^n$ (`GenPurityData.gaussSum_eq`) shows that $J$ has cardinality $2^{n-1}(2^n - 1)$, contains no maximal Abelian subgroup (`GenPurityData.no_maxAbelian_subset`), intersects every maximal Abelian subgroup in dimension $n - 1$ (`GenPurityData.finrank_inter_maxAbelian`), and has constant subset-commutant cardinalities $|C_J(P)| = 2^{n-1}(2^{n-1} - 1)$ for $\mathbf{1} \ne P \in J$ and $|C_J(P)| = 4^{n-1}$ for $P \in L$.
- **Main Purity Invariance, Clifford Orbit, and Counting (`Theorem 1`, `Lemma 6`, `Theorem 2`)**: Combining the general Pauli subset trace identity (`bzInfo_eq_subsetCommutant_formula`) with the constant commutant sizes yields $I_\psi(J) = 2^{n-1}$ for every $n \ge 1$ and every unit pure state $\psi$ (`GenPurityData.bzInfo_finsetJ_pure`, `PurityData.bzInfo_finsetJ_pure`). The family forms a single orbit under the $n$-qubit Clifford group (`purityFamilyFinsets_eq_cliffordOrbit`) of exact cardinality $2^{n-1}(2^n - 1)$ (`card_purityFamilyFinsets`, `ncard_purityFamilyFinsets`, `ncard_cliffordConjugate_finsetJ`), recovering the $1$, $6$, and $28$ invariants for $n = 1, 2, 3$.

## Module Structure

- `Papers/arxiv_2607_24987.lean`: Root umbrella module re-exporting all eight modules below.
- `Papers/arxiv_2607_24987/Defs.lean`: Symplectic phase space `SympVec n`, Hermitian Pauli operators `hermPauli`, normalized (anti-)commutator sets `setAntiComm` / `setComm`, nested commutativity (`nested_commutativity`, `nested_commutativity_prod`), commutants (`pauliCommutant`, `subsetCommutant`), and maximal Abelian subgroups (`IsAbelianSubgroup`, `IsMaxAbelian`, `stdAX`, `stdAZ`).
- `Papers/arxiv_2607_24987/PuritySet.lean`: Defining data (`PurityData`, `GenPurityData`), unique coset decomposition, the four-piece partition of $J$, the $\mathbb{Z}_2$-quadratic form `phiZeroOne` and sign function `phiSign`, and dual-vector parameterization `PurityPair`.
- `Papers/arxiv_2607_24987/PauliBloch.lean`: Bloch expansion (`blochCoeff`, `bloch_expansion`), purity and Bloch norm identities, Brukner–Zeilinger information `bzInfo`, `IsPurityInvariant`, unitary conjugation covariance, and the general Pauli subset identity (`bzInfo_eq_subsetCommutant_formula`).
- `Papers/arxiv_2607_24987/CliffordSymplectic.lean`: $n$-qubit Clifford group `cliffordGroup`, phase-Pauli subgroup `phasePauliSubgroup`, symplectic conjugation action `sympAction` / `conjSympEquiv`, Clifford transvections, and the isomorphism $\mathrm{Cl}_n / (U(1)\mathcal{P}_n) \cong \mathrm{Sp}(2n, \mathbb{Z}_2)$ (`cliffordQuotEquivSymp`).
- `Papers/arxiv_2607_24987/ClosureAndArf.lean`: Quadratic refinement identity, Gauss/Arf sum evaluation and Clifford generator invariance, non-existence of maximal Abelian subgroups in $J$, constant commutant cardinalities, and algebraic closure identities (together with local formalization notes counterexamples and adjusted formulations).
- `Papers/arxiv_2607_24987/ConjugateGenerators.lean`: Concrete Clifford generators (`phaseGate`, `hadamardGate`, `cnotGate`, `swapGate`), symplectic dual bases (`exists_symp_dual_basis`), simultaneous conjugation of disjoint maximal Abelian subgroups (`exists_clifford_conj_maxAbelian`), and conjugation of generalized purity data onto canonical generators (`exists_clifford_conj_genPurityData`, `exists_clifford_conj_genPurityData_exact`).
- `Papers/arxiv_2607_24987/ExamplesAndCounterexamples.lean`: Proposition 1 counterexamples (`prop_naive_generalisation`, `exists_pure_states_bzInfo_ne_of_maxAnticomm`) and the draft operator discrepancy analysis, single-qubit and two-qubit pentagon invariants (`pentagonSet`, `bzInfo_pentagonSet`), and the explicit 28 three-qubit invariants (`appHTable3`, `appHTable3_bijective`).
- `Papers/arxiv_2607_24987/InvarianceAndCounting.lean`: Piece cardinalities and binomial sum identities (`GenPurityData.card_pieces`, `GenPurityData.card_pieces_real`), Theorem 1 (`GenPurityData.bzInfo_finsetJ_pure`, `PurityData.bzInfo_finsetJ_pure`), Lemma 6 (`purityFamilyFinsets_eq_cliffordOrbit`, `GenPurityData.mem_cliffordGroup_of_conj_setJ`), and Theorem 2 (`ncard_codim_one_subgroups`, `card_purityPair`, `ncard_purityFamilyFinsets`, `ncard_cliffordConjugate_finsetJ`).

## Source-to-Lean Correspondence

| Source item (`arXiv:2607.24987v1`) | Section / location | Main Lean declaration(s) in `Papers.arxiv_2607_24987` |
|:--- |:--- |:--- |
| Brukner–Zeilinger information & purity invariants (Eq. (1)) | Section 1.2 (`Background.tex:16-21`) | `bzInfo`, `IsPurityInvariant`, `bzInfo_univ_pure`, `isPurityInvariant_compl_iff` |
| Two-qubit pentagon identities (Eqs. (2)–(3)) | Sections 1.2 & 2 (`Background.tex:21-26`, `ExplicitConstruction.tex:17-28`) | `maxAnticommSet`, `pentagonSet`, `pentagonSet_eq_finsetJCircle`, `bzInfo_pentagonSet`, `isPurityInvariant_pentagonSet` |
| Proposition 1 | Section 1.3 (`Background.tex:34-54`) | `prop_naive_generalisation`, `exists_pure_states_bzInfo_ne_of_maxAnticomm` |
| Definition 1 (Eq. (4)) | Section 2 (`ExplicitConstruction.tex:30-48`) | `PurityData`, `GenPurityData`, `GenPurityData.setJ`, `PurityPair` |
| Lemma 1 | Section 2 & Appendix A (`ExplicitConstruction.tex:67-75`, `App-AbelianPauliGroup.tex:81-93`) | `exists_clifford_conj_genPurityData`, `exists_clifford_conj_genPurityData_exact` |
| Lemma 2 | Section 2 & Appendix C (`ExplicitConstruction.tex:86-100`, `App-ProofAlgebraicClosure.tex:3-106`) | `GenPurityData.setAntiComm_setJ_setJ`, `GenPurityData.setAntiComm_setL_setL`, `GenPurityData.setComm_setJ_setL`, `GenPurityData.setAntiComm_setJ_setL`, `GenPurityData.setComm_setJ_setJ`, `GenPurityData.setComm_setL_setL` |
| Lemma 3 | Section 2 & Appendix D (`ExplicitConstruction.tex:124-126`, `App-ProofNoMaxAbelianSubgroups.tex:3-39`) | `GenPurityData.no_maxAbelian_subset`, `GenPurityData.finrank_le_sub_one_of_isAbelianSubgroup`, `GenPurityData.finrank_inter_maxAbelian` |
| Lemma 4 | Section 2 & Appendix B (`ExplicitConstruction.tex:134-140`, `App-ProofPauliIdentity.tex:3-29`) | `bzInfo_eq_subsetCommutant_formula`, `bzInfo_eq_subsetCommutant_formula_of_idempotent` |
| Lemma 5 | Section 2 & Appendix E (`ExplicitConstruction.tex:148-150`, `App-ProofConstantCommutants.tex:3-40`) | `GenPurityData.card_subsetCommutant_finsetJ_of_mem_setJ`, `GenPurityData.card_subsetCommutant_finsetL_of_mem_setJ`, `GenPurityData.card_subsetCommutant_finsetJ_of_mem_setL`, `GenPurityData.card_subsetCommutant_finsetL_of_mem_setL`, `GenPurityData.commutant_card_independent` |
| Theorem 1 | Section 2 (`ExplicitConstruction.tex:158-172`) | `GenPurityData.bzInfo_finsetJ_pure`, `PurityData.bzInfo_finsetJ_pure`, `GenPurityData.isPurityInvariant_finsetJ`, `GenPurityData.bzInfo_finsetJCircle_pure`, `GenPurityData.bzInfo_finsetL_pure` |
| Lemma 6 | Section 2 & Appendix F (`ExplicitConstruction.tex:180-182`, `App-ProofCliffordInvariance.tex:3-9`) | `purityFamilyFinsets_eq_cliffordOrbit`, `GenPurityData.mem_cliffordGroup_of_conj_setJ`, `GenPurityData.setJ_toPurityPair` |
| Theorem 2 | Section 2 & Appendix G (`ExplicitConstruction.tex:190-192`, `App-ProofCounting.tex:3-27`) | `ncard_codim_one_subgroups`, `ncard_codim_one_subgroups_mem`, `ncard_codim_one_subgroups_notMem`, `card_purityPair`, `card_purityFamilyFinsets`, `ncard_purityFamilyFinsets`, `ncard_cliffordConjugate_finsetJ` |
| Lemma 7 | Appendix A (`App-AbelianPauliGroup.tex:11-17`) | `nested_commutativity`, `nested_commutativity_prod` |
| Theorem 3 | Appendix A (`App-AbelianPauliGroup.tex:59-61`) | `cliffordQuotEquivSymp`, `ker_cliffordToSympHom`, `cliffordToSympHom_surjective` |
| Lemma 8 | Appendix A (`App-AbelianPauliGroup.tex:65-75`) | `exists_clifford_conj_maxAbelian` |
| Lemma 9 | Appendix A (`App-AbelianPauliGroup.tex:97-120`) | `GenPurityData.two_mul_card_pieces`, `GenPurityData.card_pieces`, `GenPurityData.card_pieces_real`, `GenPurityData.card_finsetJ_of_pieces`, `GenPurityData.card_finsetJ_alt` |
| Appendix H ($28$ three-qubit purity invariants) | Appendix H (three-qubit table) | `appHTable3`, `appHTable3_bijective`, `card_purityPair_three`, `appHTable3_finsetJCircle_injective` |
