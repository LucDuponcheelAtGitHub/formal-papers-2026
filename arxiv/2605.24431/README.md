# Formalization of `arXiv:2605.24431v2`: AKLT State as the Observation Process of a Causal HQMM

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This note documents five minor, locally repairable typographical and normalization discrepancies in
`AKLT_as_observation_of_HQMM.tex` (`arXiv:2605.24431v2`)—three in Section 2 and two in Section 3. In
each case, the intended formula is explicitly supplied in the paper's own proof text or standard
Kraus structure, and all downstream theorems hold unconditionally under standard Lean axioms.

1. **Contravariant vs. covariant composition in Lemma 2.2(b)**
   (Section 2, Eq. (8), `AKLT_as_observation_of_HQMM.tex:236-241`, `arXiv:2605.24431v2`):
   - **Printed statement**: For observables $Y \in \mathcal{B}(\mathcal{H}_1)^{\otimes n}$ and
     $Z \in \mathcal{B}(\mathcal{H}_1)^{\otimes m}$ acting on disjoint consecutive blocks,
     $\widehat{Y \otimes Z} = \widehat{Y} \circ \widehat{Z}$.
   - **Discrepancy & counterexample**: Because Eq. (6)
     (`AKLT_as_observation_of_HQMM.tex:210-215`) multiplies on the left by
     $A_{k_n}^\dagger \cdots A_{k_1}^\dagger$ and on the right by $A_{\ell_1} \cdots A_{\ell_n}$,
     the assignment $Y \mapsto \widehat{Y}$ reverses spatial block order. For $n = m = 1$,
     $Y = |+\rangle\langle +|$, $Z = |-\rangle\langle -|$, and $M = |\uparrow\rangle\langle\uparrow|$,
     one has $\widehat{Y \otimes Z}(M) = \tfrac{4}{9}|\uparrow\rangle\langle\uparrow| \neq 0 =
     (\widehat{Y} \circ \widehat{Z})(M)$
     (`Papers.arxiv_2605_24431.akltHatOp_blockTensor_ne_comp`,
     `Papers.arxiv_2605_24431.not_forall_akltHatOp_blockTensor_eq_comp`).
   - **Formalization**: As derived in the authors' proof in Appendix A
     (`AKLT_as_observation_of_HQMM.tex:1009`) and used in Eq. (11)
     (`AKLT_as_observation_of_HQMM.tex:295`), the exact identity is the contravariant composition
     $\widehat{Y \otimes Z} = \widehat{Z} \circ \widehat{Y}$, proved in
     `Papers.arxiv_2605_24431.akltHatOp_blockTensor`.

2. **Transposed matrix element in the FCS transition expectation display (Eq. (12))**
   (Section 2, Eq. (12), `AKLT_as_observation_of_HQMM.tex:422-431`, `arXiv:2605.24431v2`):
   - **Printed equation**: Display Eq. (12) writes
     $\mathbb{E}(X \otimes Y) = \sum_{k,k' \in \{+,0,-\}} \langle k' | Y | k \rangle\, A_k^\dagger X A_{k'}$
     and states at line 431 that complete positivity follows from the Kraus form.
   - **Discrepancy & counterexample**: Because the observable indices $(k', k)$ are transposed
     relative to $(A_k^\dagger, A_{k'})$, the literal map `akltLiteralFCSTransition` is not even
     positive (hence neither completely positive nor a transition expectation): for the rank-1
     positive semidefinite matrix $M = |v\rangle\langle v|$ with
     $v = |\uparrow, -\rangle + |\downarrow, +\rangle$, one obtains
     $\begin{pmatrix} 0 & -2/3 \\ -2/3 & 0 \end{pmatrix}$, which fails positive semidefiniteness
     (`Papers.arxiv_2605_24431.not_isPositiveMap_akltLiteralFCSTransition`,
     `Papers.arxiv_2605_24431.not_isCompletelyPositiveMap_akltLiteralFCSTransition`,
     `Papers.arxiv_2605_24431.not_isTransitionExpectation_akltLiteralFCSTransition`), and differs
     from the untwisted map already on $1_2 \otimes |+\rangle\langle 0|$
     (`Papers.arxiv_2605_24431.akltFCSTransition_ne_literal`).
   - **Formalization**: Replacing $\langle k' | Y | k \rangle$ by the untwisted Kraus order
     $\langle k | Y | k' \rangle$ yields `Papers.arxiv_2605_24431.akltFCSTransition`, which is a
     genuinely completely positive, unital transition expectation
     (`Papers.arxiv_2605_24431.isTransitionExpectation_akltFCSTransition`) and recovers the
     normalized FCS formula `Papers.arxiv_2605_24431.akltLocalState_piKronecker_eq_fcs`. Because
     all AKLT matrices $A_k$ have real entries, iterating the literal slice on factorized
     observables under $\tfrac{1}{2}\mathrm{Tr}$ still equals $\omega_{\mathrm{AKLT}}$
     (`Papers.arxiv_2605_24431.iterated_literal_akltFCSSlice_eq_akltLocalState`).

3. **Normalized vs. unnormalized trace on $\mathbb{M}_2(\mathbb{C})$ in the FCS formula (Eq. (13))**
   (Section 2, Eq. (13), `AKLT_as_observation_of_HQMM.tex:418,450-460`, `arXiv:2605.24431v2`):
   - **Printed statement**: Line 418 and Eq. (13) write $\rho = \mathrm{Tr}$ for the FCS reference
     functional on $\mathcal{B} = \mathbb{M}_2(\mathbb{C})$.
   - **Discrepancy & counterexample**: On $\mathbb{M}_2(\mathbb{C})$, $\mathrm{Tr}(\mathbb{I}_2) = 2
     \neq 1$, so the unnormalized trace is not a state and evaluates on identity observables
     $\mathbb{I}_3^{\otimes m}$ to $2 \neq 1 = \omega_{\mathrm{AKLT}}(\mathbb{I}_3^{\otimes m})$
     (`Papers.arxiv_2605_24431.unnormalized_trace_one_ne_one`,
     `Papers.arxiv_2605_24431.unnormalized_trace_fcs_ne_akltLocalState`).
   - **Formalization**: Consistent with the prefactor $\tfrac{1}{2}$ in Theorem 2.3 (Eq. (10)),
     replacing $\rho = \mathrm{Tr}$ by the normalized trace state $\rho = \tfrac{1}{2}\mathrm{Tr}$
     yields the exact FCS identity in `Papers.arxiv_2605_24431.akltLocalState_piKronecker_eq_fcs`.

4. **Normalized vs. unnormalized initial hidden state in the statement of Theorem 3.2**
   (Section 3, Theorem 3.2, `AKLT_as_observation_of_HQMM.tex:682`, `arXiv:2605.24431v2`):
   - **Printed statement**: Line 682 in the statement of Theorem 3.2 writes $\phi_{H,0} = \mathrm{Tr}$
     for the initial hidden state on $\mathcal{B}_H \cong \mathbb{M}_2(\mathbb{C})$.
   - **Discrepancy & counterexample**: Because $\mathrm{Tr}(\mathbb{I}_2) = 2 \neq 1$, applying the
     unnormalized trace to the $n$-site causal chain map at $\mathbb{I}_3^{\otimes n}$ yields
     $2 \neq 1 = \omega_{\mathrm{AKLT}}(\mathbb{I}_3^{\otimes n})$
     (`Papers.arxiv_2605_24431.unnormalized_trace_hqmm_ne_akltLocalState`).
   - **Formalization**: As explicitly specified in the proof of Theorem 3.2
     (`AKLT_as_observation_of_HQMM.tex:697`, $\phi_{H,1} = \tfrac{1}{2}\mathrm{Tr}$) and consistent
     with the prefactor $\tfrac{1}{2}$ in Eq. (19), using the normalized trace state
     $\tfrac{1}{2}\mathrm{Tr}$ yields Theorem 3.2 both locally and on the full quasi-local
     C*-algebra (`Papers.arxiv_2605_24431.akltCausalHQMM_observableLocalFunctional_eq_akltLocalState`,
     `Papers.arxiv_2605_24431.akltInfiniteState_eq_causalHQMM_observationProcess`).

5. **Transposed matrix element in the single-step block map display (Eq. (18))**
   (Section 3, Eq. (18), `AKLT_as_observation_of_HQMM.tex:670-676`, `arXiv:2605.24431v2`):
   - **Printed equation**: Expanding $\mathcal{G}_{X_t, Y_t}(Z) =
     \mathcal{E}_{H,O}(\mathcal{E}_H(X_t \otimes Z) \otimes Y_t)$ from Eq. (17),
     display Eq. (18) writes $\langle \ell_t | Y_t | k_t \rangle$ in
     place of $\langle k_t | Y_t | \ell_t \rangle$.
   - **Discrepancy & compatibility**: For $X_t = \mathbb{I}_2$, $Y_t = |+\rangle\langle 0|$, and
     $Z = |\downarrow\rangle\langle\downarrow|$, the single-step operators differ on
     $\mathbb{M}_2(\mathbb{C})$ (`Papers.arxiv_2605_24431.akltCausalBlockMap_ne_transposed_kraus`),
     whereas the exact expansion from Eq. (14) has $\langle k_t | Y_t | \ell_t \rangle$
     (`Papers.arxiv_2605_24431.akltCausalHQMM_causalBlockMap_apply`). Because all AKLT matrices
     $A_k$ have real entries, iterating the transposed map $n$ times on $\mathbb{I}_2$ and applying
     $\tfrac{1}{2}\mathrm{Tr}$ produces Eq. (19) and still equals $\omega_{\mathrm{AKLT}}(Y)$
     (`Papers.arxiv_2605_24431.akltCausalHQMM_observableLocalFunctional_kron_transposed`,
     `Papers.arxiv_2605_24431.iterated_transposed_akltBlockMap_eq_akltLocalState`).

## Source & Attribution

- **Title**: *AKLT State is Indeed the Observation Process of a causal Hidden quantum Markov Model*
- **Author(s)**: Abdessatar Souissi, Amenallah Andolsi
- **Copyright**: Copyright © 2026 Abdessatar Souissi, Amenallah Andolsi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.24431 (`arXiv:2605.24431v2`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, lemmas, theorems, and proofs of
`AKLT_as_observation_of_HQMM.tex` (`arXiv:2605.24431v2`) in Lean 4
within `namespace Papers.arxiv_2605_24431` across the modules in `Papers/arxiv_2605_24431/`.

- **Minor repairable source discrepancies**: Five local typographical/normalization discrepancies
  in `arXiv:2605.24431v2`—contravariant vs. covariant ordering in Lemma 2.2(b) (Section 2,
  Eq. (8)), transposed matrix elements in the FCS transition expectation display (Section 2,
  Eq. (12)), unnormalized $\mathrm{Tr}$ vs. $\tfrac{1}{2}\mathrm{Tr}$ on $\mathbb{M}_2(\mathbb{C})$
  in the FCS formula (Section 2, Eq. (13)), the unnormalized initial hidden state
  $\phi_{H,0} = \mathrm{Tr}$ in the statement of Theorem 3.2 (Section 3, line 682), and transposed
  matrix elements in the single-step block map display (Section 3, Eq. (18))—are documented in
  [Formalization Notes](#formalization-notes) with formal counterexamples in
  `ErrataCounterexamples.lean` alongside their sharp amended theorems. All downstream results hold
  unconditionally.
- **Prose discussion**: Section 4 (*Discussion and Future Directions*) is a qualitative summary and
  outlook containing no additional mathematical definitions or theorems.

## Module Map & 1:1 Source Correspondence

| Module | Source Reference (`AKLT_as_observation_of_HQMM.tex`) | Principal Lean Declarations (`Papers.arxiv_2605_24431.*`) |
|:--- |:--- |:--- |
| `AKLTMatrices.lean` | Section 2: spin-1 $\mathfrak{su}(2)$ algebra, Eq. (1), Eq. (3), Lemma 2.1 (Eq. (4)), Appendix A proof | `spinOneX`, `spinOneY`, `spinOneZ`, `spinOneX_mul_sub_mul_spinOneY`, `akltA`, `sum_akltA_mul_conjTranspose`, `sum_akltA_conjTranspose_mul`, `akltChannel`, `akltChannel_eq_dual_sum`, `adjointMap_akltChannel`, `isQuantumChannel_akltChannel`, `akltChannel_pauliX`, `akltChannel_pauliY`, `akltChannel_pauliZ`, `akltChannel_iterate_eq`, `akltLimitChannel`, `norm_akltChannel_iterate_sub_akltLimitChannel`, `tendsto_akltChannel_iterate` |
| `AKLTState.lean` | Section 2 & Appendix A: Eq. (2), Eq. (5), Lemma 2.2 (Eqs. (6)–(8)), Theorem 2.3 (Eqs. (9)–(10)), Eq. (12), Eq. (13) | `akltBondHamiltonian`, `akltProd`, `akltMPS`, `akltFiniteExpectation`, `superopTrace`, `superopTrace_eq_linearMap_trace`, `akltHatOp`, `akltFiniteExpectation_eq_superopTrace_akltHatOp`, `akltHatOp_one`, `akltFiniteExpectation_one_eq_superopTrace_pow`, `akltHatOp_blockTensor`, `akltLocalState`, `tendsto_akltFiniteExpectation_bulkEmbed`, `existsUnique_akltInfiniteState`, `akltInfiniteState_shift_invariant`, `akltFCSTransition`, `isTransitionExpectation_akltFCSTransition`, `akltFCSSlice`, `akltLocalState_piKronecker_eq_fcs` |
| `CausalHQMM.lean` | Appendix B: transition expectations, conventional/causal block maps $\mathcal{F}, \mathcal{G}$, Definition B.1 (causal HQMMs and joint state $\Psi_{H,O}$); Section 3: Eq. (14), Theorem 3.1 (Eq. (15)), valence-bond isometric hidden transition | `IsTransitionExpectation`, `IsTransitionExpectation.isQuantumChannel_adjointMap`, `densityFunctional`, `CausalHQMM`, `CausalHQMM.convBlockMap`, `CausalHQMM.causalBlockMap`, `CausalHQMM.jointLocalFunctional`, `CausalHQMM.hiddenLocalFunctional`, `CausalHQMM.observableLocalFunctional`, `krausEmissionMap`, `isTransitionExpectation_krausEmissionMap`, `causalSuffixOp_eq_kraus_sum`, `causal_state_kraus`, `valenceBondIsometry`, `convBlockMap_isometric_kraus`, `causalBlockMap_isometric_kraus`, `valenceBondCausalHQMM` |
| `AKLTRealization.lean` | Section 3 & Appendix B: infinite-volume HQMM C*-states, Theorem 3.1, Eq. (16), Eq. (17), Theorem 3.2 (Eq. (19)) | `CausalHQMM.existsUnique_jointInfiniteState`, `existsUnique_observableInfiniteEmbed`, `causal_state_kraus_infinite_aklt`, `akltEmissionExpectation`, `akltHiddenExpectation`, `akltInitState`, `akltCausalHQMM`, `akltCausalHQMM_jointLocalFunctional_kron`, `akltCausalHQMM_observableLocalFunctional_kron`, `akltCausalHQMM_observableLocalFunctional_kron_transposed`, `akltCausalHQMM_observableLocalFunctional_eq_akltLocalState`, `akltInfiniteState_eq_causalHQMM_observationProcess`, `exists_aklt_causalHQMM_infinite_realization` |
| `ErrataCounterexamples.lean` | Local discrepancies in Lemma 2.2(b) / Eq. (8) (Section 2), Eq. (12) (Section 2), Eq. (13) (Section 2), Eq. (18) (Section 3), and Theorem 3.2 (Section 3) (see [Formalization Notes](#formalization-notes)) | `akltHatOp_blockTensor_ne_comp`, `not_forall_akltHatOp_blockTensor_eq_comp`, `akltFCSTransition_ne_literal`, `not_isPositiveMap_akltLiteralFCSTransition`, `not_isCompletelyPositiveMap_akltLiteralFCSTransition`, `not_isTransitionExpectation_akltLiteralFCSTransition`, `iterated_literal_akltFCSSlice_eq_akltLocalState`, `unnormalized_trace_fcs_ne_akltLocalState`, `unnormalized_trace_hqmm_ne_akltLocalState`, `akltCausalBlockMap_ne_transposed_kraus`, `iterated_transposed_akltBlockMap_eq_akltLocalState` |

## Shared Library Addition

- `PaperLib/Analysis/CStarAlgebra/InductiveLimitState.lean`: uniqueness and extension of
  compatible states (`CStarAlgebra.existsUnique_state_of_compatible`), compatible unital
  $*$-homomorphisms (`CStarAlgebra.existsUnique_starAlgHom_of_compatible`,
  `CStarAlgebra.starAlgHom_injective_of_compatible`), and endomorphisms
  (`CStarAlgebra.existsUnique_inductiveLimitEndo`) on sequential inductive limits of unital
  C*-algebras.
