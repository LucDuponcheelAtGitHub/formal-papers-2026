# Exponential Separation of Quantum and Classical One-Way Numbers-on-Forehead Communication

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Guangxu Yang and Jiapeng Zhang, *Exponential Separation of Quantum and Classical One-Way Numbers-on-Forehead Communication* (`arXiv:2603.22795`).

## Source & Attribution

- **Title**: *Exponential Separation of Quantum and Classical One-Way Numbers-on-Forehead Communication*
- **Author(s)**: Guangxu Yang, Jiapeng Zhang
- **Copyright**: Copyright © 2026 Guangxu Yang, Jiapeng Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.22795 (`arXiv:2603.22795v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

- **Proof completeness**: Zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms across all modules (standard Lean axioms `propext`, `Classical.choice`, `Quot.sound` only).

## Summary of Formalized Results

All public declarations live in `namespace Papers.arxiv_2603_22795`, exported via `Papers/arxiv_2603_22795.lean`, and build directly on canonical `Mathlib`, `Cslib`, and `CslibFrontier` carriers (`NOF.Protocol`, `NOF.IsCylinderIntersection`, `Cslib.RandomizedCost`, `Cslib.Probability.PMF.{entropy,conditionalEntropy,mutualInfo}`, `Cslib.Probability.tvDistance`, and `Cslib.Quantum.POVM`). Here $k = p + 1 \ge 2$ denotes the total number of players (Player $0$ holds the matching index $x_1 \in \mathrm{Fin}\, m$, and Players $1, \dots, p$ hold $n$-bit strings $x_2, \dots, x_k \in \{0,1\}^n$).

### Module Map

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2603_22795.Preliminaries` | One-way two-party, one-way $k$-party NOF, and generalized Player-1-once NOF communication models (`OneWayTwoPartyProtocol`, `OneWayNOFProtocol`, `PlayerOneOnceNOFProtocol`), Yao's minimax averaging, cylinder intersections, binary and Shannon entropy, entropy subadditivity, and the finite Markov-chain data processing inequality. |
| `Papers.arxiv_2603_22795.Disperser` | $(k-1)$-step complex BNS–Chung cube inequality (`pow_norm_expect_mul_prod_le`), finite-field generalized inner product cylinder-intersection disperser (`gipField_disperser`, `gipField_cylinderIntersection_mass_le`), bit-string extractor gadget (`gadget`, `gadget_extractor`), gadget entropy lower bound (`entropy_gadget_ge`), and compiling witnesses for the two parameter/uniformity notes below. |
| `Papers.arxiv_2603_22795.HiddenMatching` | Structured pairwise edge-disjoint matchings (`matching`, `matching_disjoint`), Lifted Hidden Matching (`LiftedHMRel`), simplified protocols (`SimplifiedProtocol`, `simplifyPlayerOneOnce`, `oneWay_simplified_cost_identity`), bipartite spanning forest rank and parity-fiber cardinality bounds (`exists_bipartiteForest_sq_ge`, `bipartiteForest_parity_fiber_card`), generalized Fano's inequality (`generalized_fano`), and the $0$-error $O(\log n)$-qubit quantum one-way NOF protocol (`hmQuantumState`, `hmMatchingPOVM`, `hmQuantumProtocol_prob_eq`, `hmQuantumProtocol_zero_error`) plus the normalization note witness. |
| `Papers.arxiv_2603_22795.LowerBound` | Information upper bound (`info_upper_bound`), conditional entropy and information-loss lower bounds (`condEntropy_upper_bound`, `entropy_loss`), `information_complexity_lower_bound`, the $\Omega((n/2^k)^{1/3})$ classical randomized lower bounds (`main_theorem_playerOneOnce`, `main_theorem`), the combined exponential separation (`exponential_separation_quantum_vs_classical`), and concrete non-vacuity witnesses (`nonvacuity_three_party_separation`, `nonvacuity_disperser`). |

### Statement-by-Statement Correspondence

| Compiled Source Item (`arXiv:2603.22795`) | Lean Declaration (`Papers.arxiv_2603_22795.*`) |
| :--- | :--- |
| Abstract generalized Player-1-once NOF model (`main.tex:98`) | `PlayerOneOnceNOFProtocol`, `main_theorem_playerOneOnce` |
| Definition 1.1 (Lifted Hidden Matching Problem, `Introduction.tex:47-53`) | `matching`, `matching_disjoint`, `LiftedHMRel` |
| Theorem 1.2 / Theorem 3.1 (`Introduction.tex:57-59`, `QCCvsRCC.tex:5-7`) | `main_theorem`, `main_theorem_playerOneOnce`, `exponential_separation_quantum_vs_classical` |
| Section 2 one-way / NOF communication (`Preliminaries.tex:1-15`) | `OneWayTwoPartyProtocol`, `OneWayNOFProtocol`, `IsCylinder`, `IsCylinderIntersection` |
| Section 2 entropy, mutual info, Hamming & TV distance (`Preliminaries.tex:17-64`) | `shannonEntropy`, `binaryEntropy`, `condEntropy`, `mutualInfo`, `hammingDistance`, `tvDistance` |
| Lemma 2.5 (Subadditivity of Entropy, `Preliminaries.tex:33-38`) | `entropy_subadditivity` |
| Lemma 2.7 (Data Processing Inequality, `Preliminaries.tex:48-53`) | `IsMarkovChain`, `isMarkovChain_of_kernel`, `data_processing_inequality` |
| Lemma 3.3 (GIP cylinder intersection disperser, `QCCvsRCC.tex:19-24`) | `gipField`, `gipField_disperser`, `gipField_cylinderIntersection_mass_le` |
| Lemma 3.4 (Extractor gadget, `QCCvsRCC.tex:28-45`) | `gadget`, `gadget_extractor`, `entropy_gadget_ge` |
| Claim 3.6 (Simplified protocols, `QCCvsRCC.tex:52-71`) | `SimplifiedProtocol`, `simplifyPlayerOneOnce`, `simplifyPlayerOneOnce_correct`, `simplifyPlayerOneOnce_error_le`, `oneWay_simplified_cost_identity` |
| Theorem 3.7 (Information complexity lower bound, `QCCvsRCC.tex:89-108`) | `information_complexity_lower_bound` |
| Lemma 3.8 (Information upper bound, `QCCvsRCC.tex:116-153`) | `info_upper_bound` |
| Lemma 3.9 (Information lower bound, `QCCvsRCC.tex:161-200`) | `condEntropy_upper_bound`, `entropy_loss` |
| Lemma 3.10 (Generalized Fano's inequality, `QCCvsRCC.tex:183-188`) | `generalized_fano` |
| Bipartite forest rank & parity-fiber size (`QCCvsRCC.tex:176,191`) | `exists_bipartiteForest_sq_ge`, `bipartiteForest_parity_fiber_card` |
| Appendix A $0$-error $O(\log n)$-qubit quantum protocol (`appendix.tex:1-26`) | `hmQuantumState`, `norm_hmQuantumState`, `hmMatchingPOVM`, `hmQuantumProtocol_prob_eq`, `hmQuantumProtocol_zero_error` |

## Formalization Notes

During formalization of `arXiv:2603.22795`, we encountered three minor technical slips in the manuscript, each of which is readily repaired without changing the theorem or asymptotic bounds. In each case, we include a standalone compiling witness under standard Lean axioms together with the repaired proof:

1. **Block count in the extractor instantiation (Lemma 3.4, `QCCvsRCC.tex:26,36`, `arXiv:2603.22795`)**:
   In the construction of the $(k-1)$-party extractor gadget $g : (\{0,1\}^n)^{k-1} \to \{0,1\}^{n_0}$, the manuscript writes $r = 2^{k+1}$ with field size $q = 2^{n/2^k}$, which requires $r \log_2 q = 2n$ bits per player instead of $n$ bits per player (witnessed in `Papers.arxiv_2603_22795.witness_block_count_mismatch`). Because `g` acts on $p = k - 1$ players, setting $r = 2^k = 2^{p+1}$ satisfies the $r \ge 2^{p+1}$ hypothesis of Lemma 3.3 (`gipField_disperser`) for $p$ players and uses $r \log_2 q = 2^k \cdot (n/2^k) \le n$ bits per player, matching both the input domain $(\{0,1\}^n)^{k-1}$ and the cylinder-intersection threshold $2^{n(k-1) - n/2^k}$. Moreover, our unnormalized disperser mass bound (`gipField_cylinderIntersection_mass_le`) allows averaging over any trailing $n - r \lfloor n/2^k \rfloor$ bits, so `gadget_extractor` holds for all $n$ without assuming $2^k \mid n$.

2. **Non-uniformity of the `GIP` gadget and Jensen normalization (Lemmas 3.8 and 3.9, `QCCvsRCC.tex:146,150,197`, `arXiv:2603.22795`)**:
   The proofs of Lemmas 3.8 and 3.9 write that $Z = g(x_2, \dots, x_k)$ is uniformly distributed on $\{0,1\}^{n_0}$ (so $H(Z) \ge n_0$). For $k \ge 3$ players, however, the finite-field generalized inner product is slightly biased toward $0$: for $p = 2$, $r = 1$, and $\mathbb{F}_2$, $\Pr[x_1 x_2 = 0] = 3/4 \ne 1/2$ (witnessed in `Papers.arxiv_2603_22795.witness_gip_nonuniform`). This does not affect either lemma:
   - In `info_upper_bound` (Lemma 3.8), only the trivial upper bound $H(Z) \le n_0$ is needed; and instead of applying Jensen's inequality to the sub-probability weights $\{p_\tau\}_{\tau \in \mathrm{Good}}$ without normalizing by $P_{\mathrm{Good}} = \sum_{\tau \in \mathrm{Good}} p_\tau$ (`QCCvsRCC.tex:146`), we apply $\ln u \le u - 1$ directly to $(q_\tau / a) / p_\tau$ where $a = \sum_{\tau \in \mathrm{Good}} q_\tau \le 2^{c_1}$, yielding $\sum_{\tau \in \mathrm{Good}} p_\tau \log_2(q_\tau / p_\tau) \le P_{\mathrm{Good}} c_1 + P_{\mathrm{Bad}} / \ln 2 \le c_1 + 2 P_{\mathrm{Bad}}$ and hence $I(\tau; Z) \le c_1 + 2$.
   - In `entropy_loss` (Lemma 3.9), applying Lemma 3.4 (`gadget_extractor`) to the full cylinder intersection $S = (\{0,1\}^n)^p$ shows $\Pr[Z = z] \le 2^{-n_0} + 2^{-2n_0} \le 2^{-(n_0 - 1)}$ for all $z$, giving $H(Z) \ge n_0 - 1$ (`entropy_gadget_ge`) and hence $I(\tau; Z) \ge \frac{1}{32}\sqrt{n_0} - 1$.

3. **Quantum state normalization (Appendix A, `appendix.tex:8,18,21,23`, `arXiv:2603.22795`)**:
   Appendix A writes the quantum state sent by Player 1 as $|\psi\rangle = \frac{1}{\sqrt{n}} \sum_{i=1}^{n_0} (-1)^{z_i} |i\rangle \in \mathbb{C}^{n_0}$ (using $\sqrt{n}$ rather than $\sqrt{n_0}$), which has squared norm $n_0 / n \ne 1$ whenever $n_0 < n$ (witnessed in `Papers.arxiv_2603_22795.witness_appendix_normalization_typo`). Normalizing by $1 / \sqrt{n_0}$ (`hmQuantumState`) produces a unit vector (`norm_hmQuantumState`) whose measurement in the matching POVM (`hmMatchingPOVM`) yields each valid edge-parity outcome with exact probability $1/m = 2/n_0$ (`hmQuantumProtocol_prob_eq`) and $0$ error (`hmQuantumProtocol_zero_error`) using $\lceil \log_2(2m) \rceil \le \lceil \log_2 n \rceil$ qubits.

4. **Explicit constants and last-player output publication (Theorem 1.2 & Claim 3.6)**:
   The asymptotic bounds $c_0 = o(n/2^k)$ and $\Omega((n/2^k)^{1/3})$ in `main_theorem` are formalized with explicit, effective constants: whenever $1 \le p$, $2^{2(p+1)} \le n$, and $n / 2^{p+1} \ge 2^{24}$ (with $m = \lfloor (n / 2^{p+1})^{2/3} / 2 \rfloor$), every $1/16$-error randomized one-way (or Player-1-once) NOF protocol for $\mathrm{HM} \circ g$ requires at least $\frac{1}{256}(n / 2^{p+1})^{1/3}$ bits of communication, while the $0$-error quantum protocol uses at most $\lceil \log_2(2m) \rceil \le \lceil \log_2 n \rceil$ qubits. In `simplifyPlayerOneOnce`, since the final player's private output is uncharged in the NOF model, publishing each matching's clamped valid prediction takes $\lceil \log_2(2m) \rceil$ extra bits per $j \in \mathrm{Fin}\, m$, adding $m \lceil \log_2(2m) \rceil \le N / 8$ to $c_0$ without affecting the asymptotic lower bound. For concrete parameters $p = 2$ ($k = 3$ players) and $n = 2^{45}$, `nonvacuity_three_party_separation` certifies all hypotheses jointly, giving a $0$-error quantum upper bound of at most $45$ qubits against a randomized classical lower bound of at least $64$ bits.
