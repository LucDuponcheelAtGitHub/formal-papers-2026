# Formalizing CHSH Rigidity in Lean 4 (`arXiv:2604.03884`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Formalizing CHSH Rigidity in Lean 4*
- **Author(s)**: Tianrun Zhao, Nengkun Yu
- **Copyright**: Copyright © 2026 Tianrun Zhao, Nengkun Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.03884 (`arXiv:2604.03884v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the mathematical results of Tianrun Zhao and Nengkun Yu, *"Formalizing CHSH Rigidity in Lean 4"* (`arXiv:2604.03884`), in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing canonical inner-product tensor-product spaces (`Mathlib.Analysis.InnerProductSpace.TensorProduct`), Bloch/Pauli operators (`TauCeti.LinearAlgebra.Matrix.Pauli`), and vector CHSH sum-of-squares rigidity (`CslibFrontier.Foundations.Analysis.InnerProductSpace.CHSH`).

Every compiled result in `main.tex` is proved without `sorry`:

- **Section 2 (Literature gap counterexample)**: formalization of the spectral kernel-`+1` sign operator `signKernelOne`, the two-dimensional counterexample `B₀ = B₁ = σ_z` showing `{X'_B, Z'_B} = 2 σ_z ≠ 0` (`mckague_gap_counterexample`), and the equal-observable bias bound `β(S) ≤ 2` (`chshBias_le_two_of_B0_eq_B1`).
- **Sections 3.1–3.2 (Bell basis, Tsirelson's bound, canonical model)**: the orthonormal Bell basis `bellBasis` on `Qubit ⊗[ℂ] Qubit`, Tsirelson's operator sum-of-squares identity `2√2 I - CHSH = (1/√2)(P² + Q²)` (`tsirelson_sos_identity`), Tsirelson's bound `β(S) ≤ 2√2` (`tsirelson_bound`), the canonical two-qubit CHSH operator `K = √2 (Z ⊗ Z + X ⊗ X)` (`canonicalK_eq_sqrt_two_smul`), its spectral decomposition `K = 2√2 |Φ⁺⟩⟨Φ⁺| - 2√2 |Ψ⁻⟩⟨Ψ⁻|` (`canonicalK_spectral_decomposition`), uniqueness of its `2√2`-eigenspace (`canonicalK_top_eigenspace_eq_span`), and optimality of the EPR strategy (`chshBias_canonicalCHSHStrategy`).
- **Sections 3.3, 4, and 5 (Local extraction & robust CHSH rigidity)**: Alice and Bob extraction unitaries `unitaryUA`, `unitaryUB`, local isometries `VA`, `VB`, Bob's single-qubit rotation `R = sin(π/8) X + cos(π/8) Z` satisfying `R Z R† = H` and `R X R† = H'`, isometric tensor regrouping `regSwap`, Alice/Bob anticommutator estimates (`alice_anticomm_sq_le`, `bob_anticomm_sq_le`), exact and approximate intertwining bounds, the expectation bridge `chsh_to_K_expectation`, explicit Section 4–5 extraction theorems (`state_extraction_explicit`, `alice_operator_extraction`, `bob_operator_extraction`, `robust_chsh_rigidity_explicit`), and **Theorem 3.1** (`robust_chsh_rigidity`) with uniform `O(√ε)` bounds (`5 √ε` and `9 √ε`) and a normalized junk state `‖|Φ_junk⟩‖ = 1` simultaneously across all five extraction inequalities.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2604_03884.Defs` | `Qubit`, `ket0`/`ket1`, `IsBinaryObservable`, `CHSHStrategy`, `chshOp`, `chshBias`, Pauli/Hadamard/rotation operators via `TauCeti.pauli`, `bellBasis`, `canonicalK`, spectral decomposition, and `canonicalCHSHStrategy`. |
| `Papers.arxiv_2604_03884.TsirelsonAndGap` | `signKernelOne`, `mckague_gap_counterexample`, `chshBias_le_two_of_B0_eq_B1`, `tsirelson_sos_identity`, `tsirelson_bound`, vector SOS bounds (`chsh_sos_alice`, `chsh_sos_bob`), and Alice/Bob anticommutator estimates (`alice_anticomm_sq_le`, `bob_anticomm_sq_le`). |
| `Papers.arxiv_2604_03884.Intertwining` | `embed`, `control`, `unitaryUA`, `VA`, `unitaryUB`, `VB`, `regSwapEquiv`, `regSwap`, exact/approximate intertwining relations, `norm_chshIdeal_sub_chshPhys_le`, and `chsh_to_K_expectation`. |
| `Papers.arxiv_2604_03884.Extraction` | `bellComponent`, Bell-basis Parseval and stabilizer identities, `extractedJunk`, `state_extraction_explicit`, `state_extraction_sharp`, `alice_operator_extraction`, `bob_operator_extraction`, `robust_chsh_rigidity_explicit`, `robust_chsh_rigidity` (Theorem 3.1), and non-vacuity witnesses (`robust_chsh_rigidity_nonvacuous`, `robust_chsh_rigidity_perturbed_nonvacuous`). |
| `Papers.arxiv_2604_03884` | Package root re-exporting all submodules under `namespace Papers.arxiv_2604_03884`. |

## Main Theorem Correspondence (`main.tex`)

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2604_03884.*`) |
| :--- | :--- |
| Section 2 counterexample (`main.tex:156-168`) | `mckague_gap_counterexample` |
| Section 2 bias bound for `B₀ = B₁` (`main.tex:174`) | `chshBias_le_two_of_B0_eq_B1` |
| Section 3.1 Bell basis (`main.tex:182-198`) | `bellBasis`, `orthonormal_bellVec` |
| Section 3.2 Tsirelson SOS & bound (`main.tex:218-236`) | `tsirelson_sos_identity`, `tsirelson_bound` |
| Section 3.2 Canonical operator & spectrum (`main.tex:239-274`) | `canonicalK_eq_sqrt_two_smul`, `canonicalK_spectral_decomposition`, `canonicalK_top_eigenspace_eq_span`, `chshBias_canonicalCHSHStrategy` |
| Section 3.3 Theorem 3.1 (`thm:robust-chsh-rigidity`, `main.tex:291-330`) | `robust_chsh_rigidity`, `robust_chsh_rigidity_explicit` |
| Section 4 Anticommutator bounds (`main.tex:390-395`) | `alice_anticomm_sq_le`, `bob_anticomm_sq_le` |
| Section 4 Intertwining relations (`main.tex:460-465`, `481-486`) | `pauliZ_intertwine_VA`, `norm_pauliX_intertwine_VA_le`, `hadamard_intertwine_VB`, `norm_hadamardPrime_intertwine_VB_le` |
| Section 4–5 Expectation bridge (`main.tex:444`, `665-672`) | `chsh_to_K_expectation` |
| Section 5 Operator extraction (`main.tex:684-719`) | `alice_operator_extraction`, `bob_operator_extraction` |

## Formalization Notes

- **Asymptotic rate (`O(√ε)` vs. `√(δ(ε)/√2)`)**: Theorem 3.1 (`main.tex:291-330`, `arXiv:2604.03884`) states `O(√ε)` bounds for state and operator extraction, whereas the explicit error expression derived via the spectral gap of `K` in Sections 4 and 5 (`main.tex:431-500`, `684-719`) is `√(δ(ε)/√2)` with `δ(ε) = ε + 4√(c ε)` (`c = 128√2`), which is of order `ε^{1/4}` as `ε → 0⁺`. Both results are formalized here: `robust_chsh_rigidity_explicit` (and `alice_operator_extraction`, `bob_operator_extraction`) establish the exact Section 4–5 explicit bounds via `chsh_to_K_expectation`, while `robust_chsh_rigidity` proves the stated `O(√ε)` rate of Theorem 3.1 directly for the same local isometries `VA`, `VB` and normalized junk state `extractedJunk S` (with explicit uniform constants `5 √ε` and `9 √ε`) using the stabilizer norm identities for `Z ⊗ Z` and `X ⊗ X` in the Bell basis.
- **Generality of ambient spaces and `ε`**: While Section 3.2 informally assumes finite-dimensional Hilbert spaces `H_A, H_B` and Theorem 3.1 assumes `ε ≥ 0` sufficiently small, the algebraic tensor-product inner product space construction requires neither finite-dimensionality nor completeness of `H_A, H_B` (matching the `CHSHStrategy` signature in Section 5), `0 ≤ ε` follows automatically from `β(S) ≥ 2√2 - ε` and Tsirelson's bound `β(S) ≤ 2√2`, and defining `extractedJunk S` as the normalized `|Φ⁺⟩`-component when nonzero (and `S.psi` when that component vanishes) yields a unit vector `‖extractedJunk S‖ = 1` and all extraction inequalities unconditionally for every `ε`.

## Related formalizations

- **Original Lean formalization (Tianrun Zhao, Nengkun Yu)** — Original Lean formalization described in arXiv:2604.03884; this Lean 4 package is an independent AI-generated formalization from the paper.
