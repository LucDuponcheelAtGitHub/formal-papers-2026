# Classical Verification of Quantum Advantage via Clifford Obfuscation (`arXiv:2608.15963`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Bin Yan, *"Classical Verification of Quantum Advantage via Clifford Obfuscation"* (`arXiv:2608.15963`).

Every analytical claim, structural characterization, T-count lower bound, stabilizer-support benchmarking (SSB) distributional identity, and circuit-variant theorem in `arXiv:2608.15963` is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero `admit`, zero `native_decide`, and zero new axioms.

## Source & Attribution

- **Title**: *Classical Verification of Quantum Advantage via Clifford Obfuscation*
- **Author(s)**: Bin Yan
- **Copyright**: Copyright © 2026 Bin Yan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.15963 (`arXiv:2608.15963v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture and Upstream Carriers

All paper declarations live in `namespace Papers.arxiv_2608_15963` and are re-exported by `Papers/arxiv_2608_15963.lean`. The formalization directly builds on canonical upstream carriers across `Mathlib`, `Cslib`, `CslibFrontier`, and `PaperLib`:

- **`PaperLib.InformationTheory.Coding.StabilizerCode.Defs`**: `QubitHilbert`, `PauliOp` (full `ZMod 4`-phased multi-qubit Pauli group), `StabilizerCode`, `codeSubspace`, `symplecticSubspace`, `finrank_codeSubspace`, `natCard_stabilizer`, and `PauliOp.trace_toMatrix`.
- **`CslibFrontier.Foundations.Quantum.Measurement`**: `Cslib.Quantum.ket`, `Cslib.Quantum.measureProb`, and `Cslib.Quantum.measure`.
- **`Cslib.Probability.PMF` & `CslibFrontier.Probability.{Entropy,IID}`**: `Cslib.Probability.PMF.uniformOfFintype`, `Cslib.Probability.PMF.entropy`, and `Cslib.Probability.PMF.iid`.
- **`Mathlib`**: `Matrix.unitaryGroup`, `AffineSubspace`, `Matrix.rank`, `ProbabilityTheory.binomial`, `ProbabilityTheory.HasLaw`, and `ProbabilityTheory.variance`.

### Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2608_15963/Defs.lean` | `QubitUnitary`, Pauli conjugation, `IsClifford`, `cliffordSubgroup`, `unitaryStabilizerGroup`, `unitaryStabilizerNullity`, `unitaryFidelity`, `hilbertSchmidtLoss`, `normalizedEntropy`, `IsMaximalStabilizerCode`, `IsStabilizerState`, `stateSupport`, `supportIndicator`, `ssbCount`, `ssbStatistic` |
| `Papers/arxiv_2608_15963/Gates.lean` | Single-qubit rotations `rxGate`, `rzGate`, `eulerGate`, `hadamardGate`, `phaseSGate`, `phaseTGate`, `pauliXGate`, `pauliZGate`, two-qubit `czGate` and `cnotGate`, Clifford closure, and conjugation identities |
| `Papers/arxiv_2608_15963/UnitaryNullity.lean` | Nullity subadditivity, Clifford invariance, `ν(T_q) = 1`, unconditional proof of Jiang–Wang's T-count hierarchy `ν(U) ≤ T_opt(U) ≤ T_circ(C)`, brickwork Clifford initialization, fidelity/loss properties, zero-fidelity Clifford obfuscation example, and normalized Shannon entropy bounds |
| `Papers/arxiv_2608_15963/StabilizerSupport.lean` | Uniqueness of pure stabilizer states up to global phase, affine-subspace support `S_C = {z : A z = b}` of cardinality `2^r`, uniform `2^{-r}` probabilities, quarter-turn relative phases, and arbitrary support-dimension Clifford construction |
| `Papers/arxiv_2608_15963/SSBStatistics.lean` | Exact binomial law `N · s ~ Binomial(N, P(S))`, general mean/variance of SSB, ideal completeness `s_ideal = 1`, uninformed random-sampling baseline `2^{r - n}` and `r = n - 1` specialization, and depolarizing-noise interpolation |
| `Papers/arxiv_2608_15963/Variants.lean` | Section 5.2 peaked-circuit parity preservation and peak-probability counterexample, Section 6 monomial and diagonal-phase sandwich theorems, and non-degenerate `n = 2` joint-hypothesis witnesses |

## Paper-to-Lean Correspondence

| Paper Location | Paper Claim / Formula | Lean Declaration (`Papers.arxiv_2608_15963.*`) |
| :--- | :--- | :--- |
| Sec. 2, `main.tex:102` | Exact patch updating (`ℒ = 0`) preserves Cliffordness (`ν = 0`) | `hilbertSchmidtLoss_eq_zero_iff`, `isClifford_of_hilbertSchmidtLoss_eq_zero` |
| Sec. 3, `main.tex:124-127` | Brickwork architecture with `π/2`-multiple Euler angles is Clifford | `brickworkCircuit`, `isClifford_eulerGate_of_cliffordAngles`, `isClifford_brickworkCircuit_of_cliffordAngles` |
| Sec. 3, `main.tex:135` | Normalized Hilbert–Schmidt loss `ℒ(V, U) = 1 - |tr(V† U)|² / dim²` | `hilbertSchmidtLoss`, `hilbertSchmidtLoss_nonneg`, `hilbertSchmidtLoss_le_one`, `hilbertSchmidtLoss_eq_zero_iff` |
| Sec. 4.1, `main.tex:154` | Normalized Shannon entropy `E ∈ [0, 1]` (`0` pure, `1` uniform) | `normalizedEntropy`, `normalizedEntropy_eq_ratio_cslibEntropy`, `normalizedEntropy_nonneg`, `normalizedEntropy_le_one`, `normalizedEntropy_uniform`, `normalizedEntropy_pure` |
| Sec. 4.2, `main.tex:179-181`, Eq. (4) | Unitary fidelity `F(U_C, U_obf) = |tr(U_C† U_obf)|² / 4^n`; `F = 0` does not imply non-Cliffordness | `unitaryFidelity`, `matrixUnitaryFidelity_le_one`, `matrixUnitaryFidelity_eq_one_iff`, `fidelity_zero_clifford_not` |
| Sec. 4.2 & App. B, `main.tex:183-187, 436-459`, Eqs. (43)–(46) | Unitary stabilizer group `𝒫_U`, nullity `ν(U) = 2n - dim(𝒫_U)`, `ν(U) = 0 ↔ Clifford`, `ν(T_q) = 1`, `ν(U V) ≤ ν(U) + ν(V)`, and Jiang–Wang hierarchy `ν(U) ≤ T_opt(U) ≤ T_circ(C)` | `unitaryStabilizerGroup`, `unitaryStabilizerNullity`, `unitaryStabilizerNullity_eq_zero_iff`, `unitaryStabilizerNullity_mul_le`, `unitaryStabilizerNullity_phaseTGate`, `tCount_lower_bound`, `tCount_hierarchy` |
| Sec. 5.1 & App. A.1, `main.tex:207-219, 306-336`, Eqs. (20), (22), (23) | Pure stabilizer state uniqueness, affine support `S_C = {z : A z = b}` of size `2^r` (`rank A = n - r`), quarter-turn phases `ω(z) ∈ {±1, ±i}`, and uniform `2^{-r}` distribution | `ketZero_isStabilizerState`, `isStabilizerState_applyUnitary_of_clifford`, `stabilizerState_unique_upToPhase`, `stabilizerState_affine_support_structure`, `stabilizerState_measure_apply` |
| Sec. 5.1, `main.tex:247` | Clifford circuits attaining any support dimension `0 ≤ r ≤ n` | `hadamardPrefix`, `exists_clifford_support_card` |
| Sec. 5.1 & App. A.2, `main.tex:223-236, 342-358`, Eqs. (10), (27) | SSB statistic `s = (1/N) ∑ χ_C(z_i)` and ideal completeness `s_ideal = 1` (a.s., mean `1`, variance `0`) | `supportIndicator`, `ssbStatistic`, `ssbStatistic_ideal`, `ssbStatistic_ideal_mean_variance` |
| Sec. 5.1 & App. A.3, `main.tex:241-247, 365-390`, Eqs. (13), (31)–(33) | Binomial law `N s ~ Binomial(N, q)`, uninformed random mean `2^{r - n}`, variance `2^{r - n}(1 - 2^{r - n}) / N`, and `r = n - 1` baseline `1 / 2` with std dev `1 / (2 √N)` | `ssbCount_pmf_apply`, `ssbCount_hasLaw_binomial`, `ssbStatistic_uniform_random`, `ssbStatistic_uniform_codim_one` |
| Sec. 5.1 & App. A.4, `main.tex:251-259, 396-428`, Eqs. (15), (36), (39), (41) | Depolarizing mixture `p_η = (1 - η) p_C + η 2^{-n}`, general SSB mean `P(S)` and variance `P(S)(1 - P(S)) / N`, and depolarizing mean `q_η = (1 - η) + η 2^{r - n}` and variance `q_η(1 - q_η) / N` | `depolarizingPMF`, `ssbStatistic_general_mean_variance`, `ssbStatistic_depolarizing` |
| Sec. 5.2, `main.tex:268-274` | Peaked-circuit composite `C_P ∘ C_Cliff ∘ C_shallow` maps `Z^{⊗ n}` to `± Z^{supp}` via a single-qubit Clifford layer `C_P`, preserving `|⟨Z^{⊗ n}⟩|` | `peaked_pauliZ_expectation_preserved` |
| Sec. 6, `main.tex:285` | Sandwich `C_2 ∘ C_Cliff ∘ C_1` with basis-permutation / diagonal-phase `C_1, C_2` yields a known permutation of a stabilizer distribution (identical when `C_1, C_2` are diagonal) | `IsDiagonalPhaseUnitary`, `IsBasisPermUnitary`, `IsMonomialUnitary`, `sandwich_output_distribution`, `diagonal_sandwich_preserves_distribution` |

## Formalization Notes

1. **Section 5.2 Peaked Circuit — Parity Expectation vs. Peak Bitstring Probability (`arXiv:2608.15963`)**:
   - Section 5.2 constructs `C = C_P ∘ C_Cliff ∘ C_shallow`, choosing a single-qubit layer `C_P` that maps every non-identity factor of `P = C_Cliff Z^{⊗ n} C_Cliff†` to `σ_Z`, and writes at `main.tex:274-276` that *"Hence, $C$ preserves the large peak signal of the original peaked circuit $C_{\rm shallow}$ for computational basis measurements ... the verifier can observe the peak bitstring with a high probability."*
   - What holds unconditionally for every Clifford `U_C` is preservation of the Pauli-$Z$ parity expectation magnitude: `Papers.arxiv_2608_15963.peaked_pauliZ_expectation_preserved` proves that a single-qubit Clifford layer `U_P = tensorSingleQubit u` maps `U_C Z^{⊗ n} U_C†` to `± Z^{supp}` and satisfies `|⟨(U_P U_C) ψ | Z^{supp} | (U_P U_C) ψ⟩| = |⟨ψ | Z^{⊗ n} | ψ⟩|` for all `ψ`.
   - However, preserving the parity expectation does not in general preserve a single peaked bitstring probability. `Papers.arxiv_2608_15963.peaked_maxProb_not_preserved` proves unconditionally (under standard Lean axioms) that for every `n ≥ 1`, the Clifford unitary `U_C = (I_0 ⊗ H^{⊗ (n - 1)}) ∘ (∏_{j=1}^{n-1} CNOT_{j → 0})` satisfies `U_C Z^{⊗ n} U_C† = Z_0` (already a pure-$Z$ string, so `U_P = 1`) and preserves `⟨Z^{⊗ n}⟩ = 1 ↦ ⟨Z_0⟩ = 1` on `|0⟩^{⊗ n}` (which has peak probability `1`), yet maps `|0⟩^{⊗ n}` to `|0⟩ ⊗ |+⟩^{⊗ (n - 1)}`, where every bitstring has output probability at most `2^{-(n - 1)}`. Thus observable parity expectation—not individual bitstring peak probability—is what `C_P ∘ C_Cliff` preserves in general.
2. **Numerical Fits and Heuristic Security Remarks (`arXiv:2608.15963`)**:
   - The scaling law `T_lower = n(1 - e^{-λ ε})` (`main.tex:193`, Eq. (6)) is presented in the paper as an empirical curve fit to simulation data (Fig. 3(b)), and the computational-hardness and LPN analogies in Sections 2 and 6 (`main.tex:287`) are explicitly noted as heuristic conjectures; they are not mathematical theorems and are not formalized as such.

## Verification

Verified using `lake`:

```bash
lake build --wfail Papers_arxiv_2608_15963
lake exe module-system Papers.arxiv_2608_15963
lake exe axioms --module Papers.arxiv_2608_15963
lake exe runLinter --no-build
```
