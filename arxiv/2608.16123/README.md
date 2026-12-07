# A Simple Las Vegas Algorithm for Sparse Nonnegative Convolution

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Trevor Vaughn, *"A Simple Las Vegas Algorithm for Sparse Nonnegative Convolution"* (`arXiv:2608.16123`, 2026), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Source & Attribution

- **Title**: *A Simple Las Vegas Algorithm for Sparse Nonnegative Convolution*
- **Author(s)**: Trevor Vaughn
- **Copyright**: Copyright © 2026 Trevor Vaughn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.16123 (`arXiv:2608.16123v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Computational Model

All declarations live under `namespace Papers.arxiv_2608_16123` and are exported via `Papers/arxiv_2608_16123.lean`. Every lemma, algorithm, and theorem in `main.tex` — including the cited prime-free almost-additive linear hash lemma of Bringmann–Fischer–Nakos (`lem:bfn_hash`, [BFN22, Lemma 13]) and the $O(M)$ Euler linear sieve used to choose primes in `LiftedTrial` — is formalized and proved unconditionally under standard Lean axioms.

- **Sparse input representation**: Nonnegative vectors $A, B \in \mathbb{Z}_{\ge 0}^n$ are modeled as `Fin n → ℕ`, paired with sparse lists `SparseVec := List (ℕ × ℕ)` linked by `Represents L V` (all keys in `[n]`, strictly positive values, distinct keys, and matching `sparseEval`).
- **Time-tracked deterministic operations (`Cslib.Algorithms.Lean.TimeM ℕ`)**:
  - Dense cyclic convolutions (`denseCyclicConvM`) directly invoke `Cslib.Query.fftMul` (`CslibFrontier.Algorithms.Lean.Query.Arith.FFT`) over $\mathbb{C}$, inheriting exact correctness (`Cslib.Query.eval_fftMul`) and the $O(p \log(p + 2))$ query/operation bound (`Cslib.Query.countQueries_fftMul_le`).
  - Sparse sorting and duplicate-key coalescing (`coalesceSortedM`) directly invoke `Cslib.Algorithms.Lean.TimeM.mergeSort` (`Cslib.Algorithms.Lean.MergeSort.MergeSort`) on `ℕ ×ₗ ℕ`, inheriting correctness and the $O(k \log k)$ bound.
  - Prime selection (`linearSieveM`, `nextPrimeTableM`) executes an actual $O(M)$ Euler linear sieve combined with Bertrand's postulate (`Mathlib.NumberTheory.Bertrand`).
  - Word-RAM polynomial magnitude bounds (`word_ram_magnitude_bounds`) explicitly prove that all indices, moduli, coefficients, bucket moments, and variance-test products are bounded by $O((n(\Delta + 1))^6)$, confirming $O(1)$-word representation when $w = \Omega(\log(t + 2) + \log(n(\Delta + 1)))$.
- **Randomized & Las Vegas semantics (`PMF`)**:
  - Randomized trials are genuine `PMF (TimeM ℕ (Option SparseVec))` distributions built over `PMF.uniformOfFintype`.
  - Unbounded Las Vegas execution (`lasVegasConvPMF`, `lasVegasConvScheduledPMF`) uses `repeatUntilSuccess`, proved to satisfy its exact recursive bind fixed-point equation (`repeatUntilSuccess_eq_bind`), together with the geometric doubling schedule capped at $U = 2n$ (`runSchedule`, `doublingScales`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2608_16123/Defs.lean` | `supp`, `l1Norm`, `linfNorm`, `conv`, `cyclicConvNat` (bridged to `Cslib.cyclicConv`), `input_support_bounds` (`lem:input_support`), `SparseVec`, `Represents`, `coalesceSortedM` |
| `Papers/arxiv_2608_16123/CarryFreeLift.lean` | `liftBeta`, `liftDim`, `toDigits`, `digitVal`, `LiftedBox`, `liftedVec`, `liftedConv`, `carry_free_lifting` (`lem:carry_free_support`) |
| `Papers/arxiv_2608_16123/DenseFFT.lean` | `denseCyclicConvM` via `Cslib.Query.fftMul`, `linearHash`, `linearHash_collision_prob`, `singleton_test` (`lem:singleton_test`), `singleton_test_scalar` |
| `Papers/arxiv_2608_16123/IsolatedRecovery.lean` | `moment_convolution_identities` (`lem:moment_convolution`), `recoveryPassM` (`alg:recovery_pass`), `mass_certificate_iff` (`lem:mass_certificate`) |
| `Papers/arxiv_2608_16123/LinearSieve.lean` | `linearSieveM`, `nextPrimeTableM`, `nextPrimeTableM_bertrand` ($O(M)$ Euler sieve) |
| `Papers/arxiv_2608_16123/StageProgress.lean` | `runStagePMF`, `runStageCappedPMF`, `term_survival_prob_le`, `stage_progress_prob_le` (`lem:stage_progress`) |
| `Papers/arxiv_2608_16123/RecoveryTrial.lean` | `liftedTrialPMF` (`alg:lifted_trial`), `liftedTrial_spec` (`lem:lifted_trial`) |
| `Papers/arxiv_2608_16123/BfnHash.lean` | `bfnMod`, `bfnHash`, `bfnHashM`, `bfnPhi`, `bfn_hash_family` (`lem:bfn_hash`, proved unconditionally), `reduced_sparsity` (`lem:reduced_sparsity`) |
| `Papers/arxiv_2608_16123/HashMoments.lean` | `hashBucketWeight`, `hashX`/`hashY`/`hashZ`, `hashSparseM`, `foldModM`, `combine2M`, `combine3M`, `zipSortedAux`, `varianceScanM`, `IsGoodBfnHash`, `bfnHash_bad_prob_le` |
| `Papers/arxiv_2608_16123/LengthReduction.lean` | `runPairTwicePMF`, `runPairsTwicePMF`, `convolutionTrialPMF` (`alg:convolution_trial`), `convolutionTrial_spec` (`lem:convolution_trial`), `word_ram_magnitude_bounds` |
| `Papers/arxiv_2608_16123/LasVegasCombinators.lean` | `expectedTime`, `repeatUntilSuccess` + `repeatUntilSuccess_eq_bind`, `runSchedule`, `doublingScales`, `repeatEach` |
| `Papers/arxiv_2608_16123/MainTheorem.lean` | `lasVegasConvPMF`, `lasVegasConvScheduledPMF`, `sparse_nonnegative_convolution` (`thm:main`), `main_theorem_nondegenerate_witness` |

## Correspondence with Source Paper

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2608_16123.*`) |
| :--- | :--- |
| Preliminaries word-RAM bounds (`main.tex:163-168`) | `word_ram_magnitude_bounds` |
| Lemma 1 / `lem:input_support` (`main.tex:178-181`) | `input_support_bounds` |
| Lemma 2 / `lem:carry_free_support` (`main.tex:213-223`) | `carry_free_lifting` |
| Linear hash collision prob. (`main.tex:282-304`) | `linearHash_collision_prob` |
| Lemma 3 / `lem:singleton_test` (`main.tex:311-320`) | `singleton_test`, `singleton_test_recovery`, `singleton_test_scalar` |
| Lemma 4 / `lem:moment_convolution` (`main.tex:377-394`) | `moment_convolution_identities`, `computeMomentsM_ret`, `computeMomentsM_time_le`, `subtractRecoveredM_ret`, `subtractRecoveredM_time` |
| Algorithm 1 / `alg:recovery_pass` (`main.tex:407-430`) | `recoveryPassM`, `recoveryPassM_time_le`, `recoveryPassM_sound`, `recoveryPassM_recovers_isolated` |
| Lemma 5 / `lem:mass_certificate` (`main.tex:432-440`) | `recoveryPassM_sound`, `mass_certificate_iff` |
| Algorithm 2 / `alg:lifted_trial` (`main.tex:480-531`) | `liftedTrialPMF`, `liftedTrialPMF_sound`, `liftedTrialPMF_time_le_nat` |
| Lemma 6 / `lem:stage_progress` (`main.tex:540-546`) | `stage_progress_prob_le` |
| Lemma 7 / `lem:lifted_trial` (`main.tex:562-569`) | `liftedTrial_spec` |
| Lemma 8 / `lem:bfn_hash` (`main.tex:637-662`) | `bfn_hash_family` (proved unconditionally) |
| Lemma 9 / `lem:reduced_sparsity` (`main.tex:688-698`) | `reduced_sparsity` |
| Algorithm 3 / `alg:convolution_trial` (`main.tex:737-789`) | `convolutionTrialPMF`, `convolutionTrialPMF_sound`, `convolutionTrialPMF_time_le` |
| Lemma 10 / `lem:convolution_trial` (`main.tex:791-797`) | `convolutionTrial_spec` |
| Theorem 1 / `thm:main` (`main.tex:66-76`, `864-955`) | `sparse_nonnegative_convolution`, `sparse_nonnegative_convolution_expected_time`, `sparse_nonnegative_convolution_tail_bound` |

## Upstream Declarations Reused

- `Cslib.Algorithms.Lean.TimeM` (`Cslib.Algorithms.Lean.TimeM`) — time-monadic operation-count tracking.
- `Cslib.Algorithms.Lean.TimeM.mergeSort`, `mergeSort_perm`, `mergeSort_sorted`, `mergeSort_time` (`Cslib.Algorithms.Lean.MergeSort.MergeSort`) — $O(k \log k)$ sparse sorting and coalescing.
- `Cslib.cyclicConv` (`CslibFrontier.Foundations.Algebra.DFT`) — cyclic convolution over commutative rings.
- `Cslib.Query.fftMul`, `eval_fftMul`, `countQueries_fftMul_le` (`CslibFrontier.Algorithms.Lean.Query.Arith.FFT`) — $O(N \log N)$ complex FFT polynomial multiplication.
- `Cslib.Probability.PMF.*` (`CslibFrontier.Probability.PMF.{Bind,Event,EventBind,Expect,Uniform}`) — discrete probability, uniform distributions, Markov's inequality, and event-bind chaining.
- `Nat.exists_prime_lt_and_le_two_mul` (`Mathlib.NumberTheory.Bertrand`) — Bertrand's postulate for prime-modulus selection.
