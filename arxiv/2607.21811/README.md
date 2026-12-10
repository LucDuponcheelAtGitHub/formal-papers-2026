# Efficient Unclonable Encryption from Pauli Eigenstates (`arXiv:2607.21811`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Efficient Unclonable Encryption from Pauli Eigenstates* by
Seyoon Ragavan (`arXiv:2607.21811`), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Efficient Unclonable Encryption from Pauli Eigenstates*
- **Author(s)**: Seyoon Ragavan
- **Copyright**: Copyright © 2026 Seyoon Ragavan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.21811 (`arXiv:2607.21811`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache-2.0
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Main Formalized Results

All mathematical definitions, constructions, lemmas, corollaries, and theorems of Sections 3–7
and the correctness, exact security, asymptotic $O(2^{-n/2})$ / negligible cloning advantage,
and single-qubit factorization claims of Main Theorem 1 are formalized in
`namespace Papers.arxiv_2607_21811` and exported from `Papers/arxiv_2607_21811.lean`.

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2607_21811.*`) | Module |
| :--- | :--- | :--- |
| Def. 3.1 (Pauli symplectic form) | `pauliSymplecticForm` | `PauliSpace.lean` |
| Lemma 3.2 (`lem:paulibasic`) | `pauliOp_comm`, `trace_pauliOp_mul` | `PauliSpace.lean` |
| Def. 3.3 (Symplectic character matrix) | `symplecticCharMatrix` | `PauliSpace.lean` |
| Lemma 3.4 (`lem:symplectic-matrix`) | `norm_symplecticCharMatrix`, `norm_symplecticCharMatrix_le` | `PauliSpace.lean` |
| Sec. 3.2 (Choi-Jamiołkowski state) | `QuantumChannel`, `choiMatrix`, `isDensityMatrix_choiMatrix` | `QuantumChannel.lean` |
| Lemma 3.5 (`lem:CIprojector`) | `trace_mul_apply_eq_card_mul_trace_conj_choi` | `QuantumChannel.lean` |
| Sec. 3.3 (One-time UE security game) | `SplittingAttack`, `cloningWinProb` | `QuantumChannel.lean` |
| Construction 1 (`con:pauli`) | `ReflectionEnsemble`, `ReflectionEnsemble.encState`, `ReflectionEnsemble.decPOVM`, `pauliReflectionEnsemble` | `QuantumChannel.lean` |
| Lemma 4.1 (`lem:correctness`) | `ReflectionEnsemble.isDensityMatrix_encState`, `ReflectionEnsemble.perfectlyCorrect`, `ReflectionEnsemble.measureDensity_encState` | `QuantumChannel.lean` |
| Sec. 4.1 (Single-qubit factorization) | `pauliEncState_eq_singleQubitMixture`, `pauliDecEffect_eq_singleQubitParitySum` | `QuantumChannel.lean` |
| Lemma 6.1 (`lem:2x2`) | `posSemidef_fromBlocks_iff_schur`, `posSemidef_fromBlocks_same_iff` | `Separator.lean` |
| Theorem 6.2 (`thm:separator`) | `separator_bound` | `Separator.lean` |
| Lemma 5.2 (`lem:winning-operator`) | `winProj`, `winOp`, `winOp_posSemidef`, `winOp_le_one`, `cloningWinProb_projective_eq_trace_winOp_choi` | `WordBounds.lean`, `Security.lean` |
| Def. 5.3 (Sec. 5.2) | `opSB`, `opSC`, `opD` | `WordBounds.lean` |
| Lemma 5.4 (`lem:game-decomposition`) | `winOp_eq_decomposition`, `opD_posSemidef`, `opD_le_one`, `opD_ge_half_sub_BC`, `opD_ge_half_sub_CB` | `WordBounds.lean` |
| Lemma 5.5 (`lem:arbitrary-word`) | `norm_opSB_mul_opSC_le` | `WordBounds.lean` |
| Corollary 5.6 (`cor:Z-moments`) | `norm_opSB_mul_pow_mul_opSC_le` | `WordBounds.lean` |
| Corollary 5.7 (`cor:cross-resolvent`) | `norm_opSB_mul_resolvent_mul_opSC_le` | `WordBounds.lean` |
| Theorem 5.1 (`thm:security`) | `general_unclonable_security` | `Security.lean` |
| Main Theorem 1 (`thm:main-intro`) | `pauli_unclonable_security`, `pauli_cloning_advantage_le`, `pauli_cloning_advantage_isBigO`, `pauli_cloning_advantage_negligible`, `pauli_unclonable_encryption_main` | `Security.lean` |
| Construction 2 (`con:haar`) | `haarEncState`, `haarDecPOVM`, `haarCloningWinProb`, `haarScheme_perfectlyCorrect` | `HaarScheme.lean` |
| Lemma 7.1 (Clifford equivalence) | `cliffordSubgroup`, `exists_clifford_conj_pauliZ0_eq`, `pauli_eq_haar_of_clifford` | `HaarScheme.lean` |
| Theorem 7.2 (`thm:haarmain`) | `haar_unclonable_security`, `full_unitary_haar_unclonable_security` | `HaarScheme.lean` |
| Joint non-vacuity witnesses | `cloningWinProb_forwardToBobAttack`, `pauli_main_witness_n2`, `separator_witness_noncommuting`, `haar_witness_U4` | `Witnesses.lean` |

## Upstream Libraries Reused

- **Mathlib**: `Matrix.PosSemidef`, `Matrix.PosDef`, `Matrix.PosDef.fromBlocks₁₁`/`fromBlocks₂₂`,
  `Matrix.toEuclideanCLM`, `Matrix.unitaryGroup`, `Matrix.kronecker`, `hasSum_geom_series_inverse`,
  `MeasureTheory.Measure.haarMeasure`, `MeasureTheory.integral_mul_right_eq_self`.
- **TauCeti**: `CompactSpace (Matrix.unitaryGroup n ℂ)` (`TauCeti.Topology.Algebra.UnitaryGroup`),
  `MeasureTheory.Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure`
  (`TauCeti.MeasureTheory.Measure.Haar.Unique`).
- **Cslib**: `Cslib.Crypto.Negligible`.
- **CslibFrontier**: `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.POVM`, `POVM.ofObservable`,
  `POVM.densityProb`, `POVM.measureDensity`, `POVM.dilate`, `POVM.compress_dilate` (Naimark
  dilation), `Cslib.Quantum.maxEntangled`, `Cslib.Quantum.pauliString`, `pauliX`, `pauliY`,
  `pauliZ`, `Cslib.Quantum.Gate.hadamardMatrix`, `Cslib.BitString.signVal`,
  `Matrix.PosSemidef.trace_mul_nonneg`, `Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM`.

## Scope Notes

- **Scope of Corollary 1.1 (`cor:bg26`) and asymptotic classical runtime**: As also noted in
  Section 1 ("Lean 4 formalization") of `arXiv:2607.21811`, Corollary 1.1 invokes an external
  computational compiler from Bartusek and Goldin (`arXiv:2605.27647`) whose cryptographic
  primitives (pseudorandom function-like states, QPT adversaries, and many-time polynomial-length
  unclonable encryption) are not formally defined in this paper, and therefore Corollary 1.1 is
  not formalized; the one-time negligible cloning-advantage precondition supplied by the Pauli
  scheme is proved in `pauli_cloning_advantage_negligible`. Likewise, for the efficiency statement
  in Main Theorem 1, `pauliEncState_eq_singleQubitMixture` and
  `pauliDecEffect_eq_singleQubitParitySum` formalize the exact single-qubit eigenstate preparation
  and parity-measurement factorizations of Section 4.1 on support size `|S| ≤ n`, while classical
  `O(n)` Turing/RAM runtime is left as an informal remark matching the paper's scope.
- **Slight generalization in Theorem 6.2 (`separator_bound`)**: The formalized statement holds for
  any real `γ` provided `δ > 0`, subsuming the paper's `δ, γ > 0` hypothesis.

## Related formalizations

- [https://github.com/sragavan99/lean-unclonable-enc-paulis](https://github.com/sragavan99/lean-unclonable-enc-paulis) — Independent Lean 4 formalization referencing arXiv:2607.21811.
