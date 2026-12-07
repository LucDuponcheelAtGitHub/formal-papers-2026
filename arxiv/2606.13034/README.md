# A Quantum Algorithm for Random Number Generation (`arXiv:2606.13034`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Kataria, Desai, Dalvi, Korde, Pasi, Siddavatam, and Jain,
*"A Quantum Algorithm for Random Number Generation"* (`arXiv:2606.13034v1`), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.

## Source & Attribution

- **Title**: *A Quantum Algorithm for Random Number Generation*
- **Author(s)**: Aastha Kataria, Devansh Desai, Ashwini Dalvi, Sagar Korde, Abhijeet Pasi, Irfan N A Siddavatam, Sudhir Ranjan Jain
- **Copyright**: Copyright © 2026 Aastha Kataria, Devansh Desai, Ashwini Dalvi, Sagar Korde, Abhijeet Pasi, Irfan N A Siddavatam, Sudhir Ranjan Jain (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.13034 (`arXiv:2606.13034v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This package proves all sound mathematical results in `arXiv:2606.13034` — the Aldous--Diaconis
strong-uniform-time and mixing-time bounds for the top-to-random shuffle (**Theorem 1**), the
Diaconis--Shahshahani Upper Bound Lemma on finite groups (**Lemma 1**), the total-variation event
and marginal-bit bounds of **Theorem 5** (under $\|Q - U\|_{\mathrm{TV}} \le \varepsilon$), von
Neumann unbiasing, Section 3.5 rejection sampling, and a sharp joint-TV independence bound — and
commits public, `sorry`-free disproof theorems under standard Lean axioms (paired with
standing-hypothesis non-vacuity witnesses) for the paper's refuted quantum approximation, mixing,
termination, and independence claims (**Theorem 2**, **Theorem 3**, **Theorem 4**, **Proposition 1**,
**Proposition 2**, and the misattributed Fourier identity **Equation (2)**).

## Formalization Notes

1. **Equation (2) (`eq:fourier-decay`, `main.tex:353`, `arXiv:2606.13034`)**: The displayed
   formula $\hat{T}(\rho) = (\frac{1}{n} + \frac{n-1}{n}\frac{\chi_\rho(\tau)}{d_\rho}) I_{d_\rho}$
   is the Fourier transform of the random-transpositions walk (Diaconis--Shahshahani 1981) rather
   than the top-to-random shuffle defined in Section 1.2.1.
   `Papers.arxiv_2606_13034.topToRandom_fourier_eq_refuted` (with irreducibility certification
   `Papers.arxiv_2606_13034.stdRepS3_irreducible_char_sq`) exhibits the discrepancy on $S_3$ at
   the 2-dimensional standard representation (`stdRepS3`), where
   $\mathrm{tr}(\hat{T}(\mathrm{std})) = 1/3 \neq 2/3$. Lemma 1 (`lem:upper-bound`,
   `main.tex:340-348`) holds for every finite group $G$ and probability distribution $T$ and is
   proved in full as `Papers.arxiv_2606_13034.diaconis_shahshahani_upper_bound`.
2. **Grover-diffusion conjugation in Theorems 2, 3, and 4 and Proposition 1 (`main.tex:469-486`,
   `730-751`, `1068-1277`, `1316-1326`, `arXiv:2606.13034`)**: Because $U_F |u\rangle = |0\rangle$,
   conjugating the Grover diffusion operator $D = 2|u\rangle\langle u| - I$ by $U_F$ yields the
   diagonal matrix $\mathrm{diag}(1, -1, \dots, -1)$
   (`qftMatrix_mul_groverDiffusion_mul_conjTranspose`).
   - For Theorem 2 (`thm:qft-approx`, `main.tex:469-486`), for every $n \ge 2$, controlled-phase
     mode $x = 3$ has angle $\phi_3 = \pi/2$ ($e^{i\phi_3} = i$), yielding operator-norm distance
     $\ge \sqrt{2}$ against $\pm 1$ targets
     (`Papers.arxiv_2606_13034.qft_circuit_approx_opNorm_ge_sqrt_two`), $\ge 1$ against arbitrary
     real diagonal targets
     (`Papers.arxiv_2606_13034.qft_circuit_approx_opNorm_ge_one_of_real`), and the full
     $O(1/n)$ refutation `Papers.arxiv_2606_13034.qft_circuit_approx_refuted`
     (standing-hypothesis witness: `Papers.arxiv_2606_13034.qft_circuit_standing_hyps_nonvacuity`).
   - For Theorem 3 (`thm:qubit-mixing`, `main.tex:730-740`), the full mixing layer
     $M_n = D U_F^\dagger \Phi U_F$ is simultaneously diagonalized by $U_F$ as
     $U_F M_n U_F^\dagger = \mathrm{diag}(1, -e^{i\phi_1}, \dots, -e^{i\phi_{2^n-1}})$ with
     eigenvalue $1$ on $|u\rangle$, so $|\langle s | \psi_k \rangle|^2 = 2^{-n}$ is invariant in $k$
     (`Papers.arxiv_2606_13034.qubitState_uniform_overlap_sq`), $M_n^{2^n} = I$ for every $n \ge 1$
     (`Papers.arxiv_2606_13034.qubitMixingLayer_pow_two_pow`,
     `Papers.arxiv_2606_13034.qubitOutputPMF_dist_mul_two_pow`), and at $n = 3$ ($N = 8$) we have
     $\|Q_k - U\|_{\mathrm{TV}} \ge 1/8$ for all $k \in \mathbb{N}$ (so $e^{-c}$ is never reached
     for $c = 3$; `Papers.arxiv_2606_13034.qubitOutputPMF_three_dist_ge_one_eighth`,
     `Papers.arxiv_2606_13034.qubit_mixing_time_refuted`).
   - For Theorem 4 (`thm:qudit-mixing`, `main.tex:1227-1240`) and Algorithm 3 (`main.tex:1068-1175`),
     the same spectral structure yields constant uniform overlap
     (`Papers.arxiv_2606_13034.quditState_uniform_overlap_sq`), deterministic recurrence at
     $\Phi = 0$ (`Papers.arxiv_2606_13034.quditOutputPMF_zero_phase_even`), positive uniform
     lower bounds on expected total variation distance
     (`Papers.arxiv_2606_13034.qudit_expected_tv_ge_quarter_two`,
     `Papers.arxiv_2606_13034.qudit_expected_tv_ge_of_lambda_one`,
     `Papers.arxiv_2606_13034.qudit_mixing_time_expected_refuted`), and uniform non-mixing of
     Algorithm 3 for all $d \ge 4$, $m = 2$
     (`Papers.arxiv_2606_13034.quditAlg3_two_qudit_dist_ge`,
     `Papers.arxiv_2606_13034.quditAlg3_two_qudit_dist_ge_half`; standing-hypothesis witnesses:
     `Papers.arxiv_2606_13034.qudit_standing_hyps_nonvacuity` and
     `Papers.arxiv_2606_13034.quditAlg3_standing_hyps_nonvacuity`). Note also that
     Equation (14) (`eq:mean-amplitude`, `main.tex:1039`) prints $N^{-1/2}$ instead of $N^{-1}$ for
     the mean amplitude $\bar{\mu}$, while Equation (10) (`eq:qudit-diffusion`, `main.tex:1020`)
     uses the standard unitary $D = 2|u\rangle\langle u| - I$ formalized in `groverDiffusionMatrix`;
     and `main.tex:1272-1277` writes $\sqrt{d^m} = O(\sqrt{m})$ when discussing the Grover
     iteration count.
   - For Proposition 1 (`prop:termination`, `main.tex:1316-1326`), the termination loop never
     reaches small $\varepsilon > 0$ in any of the three variants
     (`Papers.arxiv_2606_13034.termination_qubit_refuted`,
     `Papers.arxiv_2606_13034.termination_qudit_expected_refuted`,
     `Papers.arxiv_2606_13034.termination_qudit_alg3_refuted`).
3. **Rejection sampling acceptance probability (`main.tex:1302-1305`, `arXiv:2606.13034`)**:
   Drawing $v \in \{0, \dots, 2^B - 1\}$ uniformly and accepting iff $v < R$ yields exact
   uniformity on $\{0, \dots, R - 1\}$ with acceptance probability $R / 2^B$
   (`rejection_sampling_direct_cutoff`). The formula $\lfloor 2^B / R \rfloor \cdot R / 2^B$
   printed at `main.tex:1304` is the acceptance probability of the modulo-multiple rule accepting
   $v < \lfloor 2^B / R \rfloor R$ and returning $v \bmod R$, which also yields exact uniformity on
   $\{0, \dots, R - 1\}$ (`rejection_sampling_multiple_cutoff`).
4. **Marginal vs. joint closeness in Proposition 2 (`main.tex:1364-1395`, `arXiv:2606.13034`)**:
   Total-variation closeness of each individual marginal $Q_k$ to uniform does not bound the
   covariance $|\Pr(v_i = a, v_j = b) - \Pr(v_i = a)\Pr(v_j = b)|$ of consecutive measurements on
   an evolving quantum state without re-initialization
   (`Papers.arxiv_2606_13034.independence_bound_refuted`,
   `Papers.arxiv_2606_13034.independence_qubit_zero_layers_refuted`,
   `Papers.arxiv_2606_13034.independence_qubit_one_layer_refuted`,
   `Papers.arxiv_2606_13034.independence_vonNeumann_evolving_refuted`). At $n = 2, k = 2$, the
   circuit hits exact uniformity $Q_2 = U$ ($\varepsilon = 0$,
   `qubitOutputPMF_two_k2_eq_uniform`), yet consecutive measurements without re-initialization
   exhibit nonzero covariance $3/16$ (with $s = 0$ layers between draws), $3/32$ (with $s = 1$ layer
   $M_2$ between draws, keeping both marginals exactly uniform), and $1/8$ under literal von Neumann
   extraction on consecutive pairs separated by $s = 1$ layer $M_2$. Under the
   stronger **joint** total-variation hypothesis $\|P - Q_1 \otimes Q_2\|_{\mathrm{TV}} \le \varepsilon$,
   the covariance bound holds sharply with constant $1$:
   $|P(A \times B) - P_1(A) P_2(B)| \le \varepsilon \le 2\varepsilon$ (`cov_le_joint_dist`,
   `cov_le_two_mul_joint_dist`).
5. **Downstream results not formalized**: Instantiating the hypothesis $k \ge k^*(\varepsilon)$ of
   Theorem 5 (`thm:output-correctness`, `main.tex:1339`) from the mixing-time formulas of
   Theorem 3 or Theorem 4 is omitted because no such $k^*(\varepsilon)$ exists in general;
   Theorem 5 itself is proved unconditionally under the direct total-variation premise
   $\|Q - U\|_{\mathrm{TV}} \le \varepsilon$ (`Papers.arxiv_2606_13034.output_event_bound`,
   `Papers.arxiv_2606_13034.output_bit_marginal_bound`).

## Modules and Main Declarations

| Source item (`main.tex`) | Module | Lean declaration(s) | Status |
| :--- | :--- | :--- | :--- |
| §1.2 group walk & TV (`main.tex:199-231`) | `GroupWalk` | `groupConv`, `convPow`, `groupWalk`, `groupWalk_isStationary_uniform`, `dist_eq_iSup_finset` | Proved |
| Theorem 1 (`thm:aldous`, `main.tex:304-321`) | `AldousDiaconis`, `AldousDiaconisMixing` | `aldous_diaconis_tv_le_tail`, `aldous_diaconis_expected_time`, `aldous_diaconis_expected_time_asymp`, `aldous_diaconis_mixing_time_le`, `aldous_diaconis_mixing_time_toReal_le` | Proved |
| Lemma 1 (`lem:upper-bound`, `main.tex:340-348`) | `UpperBoundLemma` | `pmfFourierTransform_groupConv`, `plancherel_finite_group`, `diaconis_shahshahani_upper_bound` | Proved |
| Equation (2) (`eq:fourier-decay`, `main.tex:353`) | `UpperBoundLemma` | `topToRandom_fourier_eq_refuted` | Refuted |
| Theorem 2 (`thm:qft-approx`, `main.tex:469-486`) | `QubitCircuit` | `qft_circuit_approx_opNorm_ge_sqrt_two`, `qft_circuit_approx_opNorm_ge_one_of_real`, `qft_circuit_approx_refuted` | Refuted |
| Theorem 3 (`thm:qubit-mixing`, `main.tex:730-740`) | `QubitCircuit` | `qubitState_uniform_overlap_sq`, `qubitMixingLayer_pow_two_pow`, `qubitOutputPMF_three_dist_ge_one_eighth`, `qubit_mixing_time_refuted` | Refuted |
| Theorem 4 (`thm:qudit-mixing`, `main.tex:1227-1240`) & Alg. 3 (`main.tex:1068-1175`) | `QuditCircuit`, `QuditAlg3` | `quditState_uniform_overlap_sq`, `quditOutputPMF_zero_phase_even`, `qudit_expected_tv_ge_quarter_two`, `qudit_expected_tv_ge_of_lambda_one`, `qudit_mixing_time_expected_refuted`, `quditAlg3_two_qudit_dist_ge`, `quditAlg3_two_qudit_dist_ge_half` | Refuted |
| Proposition 1 (`prop:termination`, `main.tex:1316-1326`) | `QuditAlg3` | `termination_qubit_refuted`, `termination_qudit_expected_refuted`, `termination_qudit_alg3_refuted` | Refuted |
| §3.5 extraction & Theorem 5 (`thm:output-correctness`, `main.tex:1280-1361`) | `OutputAndCorrectness` | `output_event_bound`, `output_bit_marginal_bound`, `vonNeumann_unbiasing_exact`, `vonNeumann_single_pair_symmetric`, `rejection_sampling_dyadic_exact`, `rejection_sampling_direct_cutoff`, `rejection_sampling_multiple_cutoff` | Proved (under $\|Q - U\|_{\mathrm{TV}} \le \varepsilon$) |
| Proposition 2 (`prop:independence`, `main.tex:1364-1378`) | `OutputAndCorrectness` | `independence_bound_refuted`, `independence_qubit_zero_layers_refuted`, `independence_qubit_one_layer_refuted`, `independence_vonNeumann_evolving_refuted`, `cov_le_joint_dist`, `cov_le_two_mul_joint_dist` | Refuted (sharp joint-TV bound proved) |
