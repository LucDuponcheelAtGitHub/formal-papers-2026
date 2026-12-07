# Big Secrets Small Shares: Revisiting Secure Multi-Party Computation (`arXiv:2610.27609v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Wilton Kim, Van Long Phuoc Pham, Stanislav Kruglik, and Han Mao Kiah**, *"Big Secrets Small Shares: Revisiting Secure Multi-Party Computation"*, `arXiv:2610.27609v1`.

## Formalization Notes

**Paper**: Wilton Kim, Van Long Phuoc Pham, Stanislav Kruglik, and Han Mao Kiah, *"Big Secrets Small Shares: Revisiting Secure Multi-Party Computation"*, `arXiv:2610.27609v1` (https://arxiv.org/abs/2610.27609).

None.

## Source & Attribution

* **Title**: *Big Secrets Small Shares: Revisiting Secure Multi-Party Computation*
* **Authors**:
  * Wilton Kim (Nanyang Technological University, Singapore — `wilton.kim@ntu.edu.sg`)
  * Van Long Phuoc Pham (Brown University, USA — `phuoc_pham_van_long@brown.edu`)
  * Stanislav Kruglik (Technical University of Denmark, Denmark — `stakr@dtu.dk`)
  * Han Mao Kiah (Nanyang Technological University, Singapore — `hmkiah@ntu.edu.sg`)
* **Copyright**: Copyright © 2026 Wilton Kim, Van Long Phuoc Pham, Stanislav Kruglik, Han Mao Kiah. Retained under the Creative Commons Attribution 4.0 International license.
* **Source**: https://arxiv.org/abs/2610.27609 (`arXiv:2610.27609v1`, submitted 2026-10-20, updated 2026-10-21)
* **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (full legal text: https://creativecommons.org/licenses/by/4.0/legalcode)
* **Disclaimer of Warranties**: Pursuant to Section 5 of the Creative Commons Attribution 4.0 International Public License (https://creativecommons.org/licenses/by/4.0/legalcode), the original work is provided "as-is" and "as-available", without representations or warranties of any kind, express, implied, statutory, or otherwise.
* **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2610_27609.lean` and `Papers/arxiv_2610_27609/*.lean` together with `Papers/arxiv_2610_27609/README.md` are an AI-generated formalization adapted from `arXiv:2610.27609v1` that translates and mechanically verifies the mathematical definitions, constructions, lemmas, and theorems of the preprint in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, equations, lemmas, and theorems across Sections II–V of `arXiv:2610.27609v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No external axiom extensions (`megatheorem`) or conditional open-conjecture hypotheses are used. All declarations reside strictly in `namespace Papers.arxiv_2610_27609`.

The paper constructs an information-theoretic multi-party computation (MPC) protocol over a finite extension field $\mathbb{F} = \mathbb{B}[X]/(F(X))$ of degree $e \ge 2$ over a base field $\mathbb{B}$ of size $q$ against a static semi-honest adversary corrupting at most $c \ge 1$ of $n$ parties (where $2c + 4e - 3 \le n < q$). By combining atomic ramp secret sharing over $\mathbb{B}$ with Damgård–Nielsen Vandermonde batch preprocessing and a degree-$2d$ masking scheme called **compact sharing**, the protocol transmits base-field elements of size $\log_2 q = \frac{1}{e}\log_2 |\mathbb{F}|$ bits during online gate evaluations while preventing leakage of intermediate polynomial coefficients in gap degrees $e, \dots, 2e - 2$ when the designated king party $P_{\mathsf{king}}$ interpolates masked product polynomials.

## Section-to-Module Mapping

| Paper Section (`arXiv:2610.27609v1`) | Lean Module (`Papers.arxiv_2610_27609.*`) | Key Contents |
|:--- |:--- |:--- |
| **Section II**: Preliminaries, Security Model, and Protocol Types (, Eqs. 1, 2, 7) | `Defs` | Extension field $\mathbb{F} = \mathrm{AdjoinRoot}\; F$, canonical polynomial representative $\tilde{a}(X) \in \mathbb{B}[X]_{< e}$ (`polyRep`, Eq. 1), field-size bound $n < |\mathbb{B}|$ (`card_parties_lt_card_base`), `PMF`-based perfect simulation security (`IsPerfectlySimulatable`, `IsPerfectlySimulatableOwned`, Eq. 2), generalized multiplication gates and straight-line circuits (`GeneralizedMultGate`, `StraightLineCircuit`, Eq. 7), and full two-phase randomness/view records (`PreprocTape`, `OnlineTape`, `FullProtocolTape`, `FullProtocolJointView`). |
| **Section II & III.A**: Atomic Sharing and Atomic-Mask Insufficiency (, Eqs. 3–5) | `AtomicSharing` | Definition 1 ($d$-atomic sharing, `atomicPoly`, `atomicShare`, Eq. 3), vanishing gap coefficients in degrees $e, \dots, 2e-2$, $(d+1)$-correctness (`reconstructAtomic_eq`) via Lagrange interpolation, $(d-2e+2)$-privacy (`atomicSharing_private`, `atomicSharing_private_pmf`) via diagonal-Vandermonde noise matrix invertibility, product polynomial expansion (`atomicPoly_mul`, Eq. 4), and insufficiency of a degree-$2d$ atomic mask at $e = 2$ exposing $a_1 b_1$ (`atomic_mask_insufficient_eq_5`, Eq. 5). |
| **Section III**: Compact Sharing and Basic Multiplication (, , , Eq. 6) | `CompactSharing` | Definition 2 ($D$-compact sharing $g_a(X) = \tilde{a}(X) + F(X)\rho_a(X) + X^{2e-1} Z_a(X)$, `compactPoly`, `compactShare`, Eq. 6), Lemma 1 (`lemma_1_compact_sharing`: $(D-2e+2)$-privacy, $(D+1)$-correctness, and uniformity of $g_r(X)$ on $\mathbb{B}[X]_{\le D}$ when $r \in \mathbb{F}$ is uniform), and the 4-step basic multiplication gate reduction (`basicMult_step2_king_recovers`, `basicMult_step4_correct`, `basicMult_opening_uniform_pmf`). |
| **Section IV**: Small Shares MPC Protocol (, Eqs. 8–9) | `Protocol` | Scalar-multiplication gap-degree expansion (`scalar_mul_populates_gap_degree`), parameter regime $d = c + 2e - 2$, $D = 2d$, $2c + 4e - 3 \le n < q$ (`atomicDeg`, `compactDeg`, Eq. 8), Vandermonde batch preprocessing $M_{ki} = \alpha_i^{k-1}$ for $m = n - c$ across $b = \lceil 3\mathcal{C}/(n-c) \rceil$ batches (`numPreprocBatches`, `extractValidMatchedPairTape_eq_sum`, Eq. 9), online evaluation of input, generalized multiplication (Steps 1–4), and output gates, and full end-to-end two-phase correctness (`protocol_circuit_correct`, `fullProtocol_circuit_correct`). |
| **Section V.A**: Preprocessing Privacy, Canonical Lift, and Matched-Pair Coupling (Eqs. 10–12) | `PreprocessingPrivacy` | Coalition evaluation map `evalOnCoalition`, conditional uniformity of fresh matched pairs (`freshMatchedPair_conditional_uniform_pmf`), preservation under Vandermonde batch extraction on cosets of the joint evaluation kernel (`preprocBatch_preserves_conditional_uniformity`), canonical $\mathbb{B}$-linear lift $L_T : \mathbb{F} \to \mathbb{B}[X]_{\le d}$ (`canonicalLift`, Eq. 10), wire invariant $f_a - f_{a'} = L_T(a - a')$ (`WireInvariant`, Eq. 11), and matched-pair coupling bijection (`matchedSharingPairCoupling`, Eq. 12). |
| **Section V.A**: Full Two-Phase Randomness Coupling | `Coupling` | Honest-dealer preprocessing shift (`couplePreprocTape`), preservation of all corrupted preprocessing messages (`preprocRecvMsgs_couplePreprocTape`), induced shift on extracted matched pairs (`extract_couplePreprocTape`), online randomness coupling (`coupleOnlineTape`), and involutive full-protocol randomness bijection (`fullSimulatorRandomnessEquiv`). |
| **Section V.A**: Full Two-Phase Perfect Simulation Security | `Security` | Real joint protocol view (`realFullProtocolView`, including all preprocessing dealer shares, input shares, king openings, and output broadcasts), simulator (`simulatorFullView`), inductive wire invariant along the coupled tape (`coupled_wireInvariant`), exact view equality (`realFullProtocolView_coupled_eq`), and end-to-end `PMF` perfect simulation security (`fullProtocol_isPerfectlySimulatable`, `fullProtocol_isPerfectlySimulatable_perParty`). |
| **Section V.B**: Communication Complexity, Theorem 1, Linear Scaling, and Concrete Witness (Eqs. 13–14, ) | `Communication` | Exact message-set derivations of $B_{\mathrm{pre}}$ and $B_{\mathrm{eval}}$ (`commPreprocBaseElements_eq_sum_msgs`, `commEvalBaseElements_eq_sum_msgs`, `commEvalExtElements_eq_sum_msgs`, Eq. 13), amortized communication per multiplication gate (`amortizedGateCommBits`, Eq. 14), Theorem 1 (`main_theorem_1`, `main_theorem_1_perParty`), linear scaling regime $e = \lambda n$ ($0 < \lambda < 1/4$) achieving constant amortized overhead (`linearScaling_constant_overhead`), and concrete intended-domain witness over $\mathbb{B} = \mathbb{F}_{11}$ (`intendedDomainWitness_zmod11`). |

## Concrete Intended-Domain Verification

In `Papers.arxiv_2610_27609.Communication`, `intendedDomainWitness_zmod11` instantiates the full hypothesis bundle of Theorem 1 (`main_theorem_1_perParty`) on a concrete finite-field extension:

* Base field $\mathbb{B} = \mathbb{F}_{11}$ (`ZMod 11`, $q = 11$) with monic irreducible quadratic polynomial $F(X) = X^2 + 1 \in \mathbb{F}_{11}[X]$ of degree $e = 2$ (`witnessPolyF_monic`, `witnessPolyF_irreducible`).
* Extension field $\mathbb{F} = \mathbb{F}_{11}[X]/(X^2 + 1) \cong \mathbb{F}_{121}$ (`AdjoinRoot witnessPolyF`).
* $n = 7$ parties, corruption threshold $c = 1$, atomic degree $d = c + 2e - 2 = 3$, compact degree $D = 2d = 6$, satisfying $2c + 4e - 3 = 7 \le n = 7 < q = 11$, with distinct nonzero evaluation points $\alpha_i = i + 1 \in \mathbb{F}_{11} \setminus \{0\}$ for $i \in \{0, \dots, 6\}$, and a 2-gate straight-line circuit (`witnessCircuit`) with $b = \lceil 6/6 \rceil = 1$ full preprocessing batch.
