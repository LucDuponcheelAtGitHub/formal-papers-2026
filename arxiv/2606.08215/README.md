# Structure of Clifford Groups of Composite Finite Quantum Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Miroslav Korbelář and Jiří Tolar, *Structure of Clifford groups of composite finite quantum systems* (`arXiv:2606.08215v1`, `semidirect-composite_12.1.tex`).

## Source & Attribution

- **Title**: *Structure of Clifford groups of composite finite quantum systems*
- **Author(s)**: Miroslav Korbelář, Jiří Tolar
- **Copyright**: Copyright © 2026 Miroslav Korbelář, Jiří Tolar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.08215 (`arXiv:2606.08215v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, and counterexamples in `Papers.arxiv_2606_08215` are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` placeholders and zero external megatheorem axioms.

Every compiled mathematical claim of `arXiv:2606.08215v1` (Sections 1–6) is formalized inside `namespace Papers.arxiv_2606_08215`. Section 7 (*Conclusions*, `semidirect-composite_12.1.tex:1103–1109`) is narrative prose summarizing Theorems 5.2 and 6.2 and introduces no additional mathematical claims. Two minor local sign discrepancies in Section 4 (`semidirect-composite_12.1.tex:532`, `:813`, `:835`, `:974`) are corrected in the formalization and formally refuted in their literal printed form in `ErrataCounterexamples.lean`; see [Formalization Notes](#formalization-notes) for details. Downstream Proposition 4.10, Theorems 5.1–5.2, Proposition 6.1, Theorem 6.2, and the Introduction Conjecture are unaffected and hold in full generality.

## Module Map

- `Papers/arxiv-2606.08215.lean` — Top-level umbrella re-exporting all modules below.
- `Papers/arxiv-2606.08215/PauliOperators.lean` — Primitive roots $\omega_n$, generalized Pauli operators $P_n, Q_n \in \mathrm{U}(n)$, Weyl commutation, trace orthogonality, and single-qudit Schur's lemma.
- `Papers/arxiv-2606.08215/WeylOperators.lean` — Configuration space `MultiIdx`, $k$-fold Kronecker products, composite Weyl operators $W(a, b)$, and normal-form uniqueness.
- `Papers/arxiv-2606.08215/PauliHeisenberg.lean` — Composite Heisenberg and Clifford groups $\mathcal{H}_d, \mathcal{C}_d$, $\mathrm{Ad}_U$, composite Schur's lemma, and projective groups $\overline{\mathcal{H}}_d, \overline{\mathcal{C}}_d$.
- `Papers/arxiv-2606.08215/SymplecticMonoid.lean` — Block-integer monoid $\mathcal{S}_d$, adjoint, symplectic form $\mathbb{J}$, phase-space action, and modular congruence (Definition 2.3).
- `Papers/arxiv-2606.08215/SymplecticGroup.lean` — Quotient monoid $\mathcal{S}_d / {\equiv}$ and finite symplectic group $\mathrm{Sp}_d$ (Definition 2.3).
- `Papers/arxiv-2606.08215/SymplecticMaps.lean` — Block-diagonal embedding $\mathrm{Sp}_{[d_1,\dots,d_\ell]} \to^* \mathrm{Sp}_d$, identification $\mathrm{Sp}_{[2]} \simeq^* \mathrm{SL}(2, \mathbb{Z}_2)$, and odd-tail splitting $\mathrm{Sp}_{[2,m_1,\dots,m_n]} \simeq^* \mathrm{Sp}_{[2]} \times \mathrm{Sp}_m$.
- `Papers/arxiv-2606.08215/ProjNormalizer.lean` — Remark 2.1: $N_{\overline{\mathrm{GL}}(N, \mathbb{C})}(\overline{\mathcal{H}}_d) = \overline{\mathcal{C}}_d$.
- `Papers/arxiv-2606.08215/CliffordAction.lean` — Existence and uniqueness of symplectic representatives and homomorphism $\overline{\pi} : \overline{\mathcal{C}}_d \to^* \mathrm{Sp}_d$ (Theorem 2.2).
- `Papers/arxiv-2606.08215/CliffordKernels.lean` — Kernel identifications $\ker(\overline{\pi}) = \overline{\mathcal{H}}_d$ and $\ker(\pi) = \mathcal{H}_d$ (Theorem 2.2, Section 3).
- `Papers/arxiv-2606.08215/CliffordQuotient.lean` — Surjectivity of $\overline{\pi}$ and $\pi$, quotient isomorphisms, and natural exact sequences `cliffordExtension` and `projCliffordExtension` (Theorem 2.2, Section 3).
- `Papers/arxiv-2606.08215/ExactSequences.lean` — Extension isomorphisms and semidirect product characterization, Propositions 3.1, 3.2, 3.5, and Lemmas 3.3, 3.4.
- `Papers/arxiv-2606.08215/BipartiteGenerators.lean` — Bipartite symplectic generators $\alpha, \beta, \alpha', \beta', \gamma$, Lemma 4.1, Proposition 4.2, Lemma 4.3, and Lemma 4.4.
- `Papers/arxiv-2606.08215/BipartiteObstruction.lean` — Repaired Lemma 4.5, Proposition 4.6, Lemma 4.7, repaired Lemma 4.8, Lemma 4.9, and Proposition 4.10.
- `Papers/arxiv-2606.08215/OddOrderSplitting.lean` — Odd-order Weil splitting via the parity operator and determinant-ratio character (Section 6).
- `Papers/arxiv-2606.08215/DivisibleByFour.lean` — Theorem 5.1 and Theorem 5.2: non-splitting when $4 \mid \prod_i d_i$.
- `Papers/arxiv-2606.08215/QubitSplitting.lean` — Proposition 6.1: explicit splitting of $\mathcal{C}_2$ over $\mathrm{SL}(2, \mathbb{Z}_2) \cong S_3$.
- `Papers/arxiv-2606.08215/TwoModFour.lean` — Theorem 6.2: splitting of $\mathcal{C}_d$ and $\overline{\mathcal{C}}_d$ when $\prod_i d_i \equiv 2 \pmod{4}$.
- `Papers/arxiv-2606.08215/MainConjecture.lean` — Introduction Conjecture (`introduction_conjecture`, `introduction_conjecture_exists`) for arbitrary finite abelian groups of even order, plus joint non-vacuity checks.
- `Papers/arxiv-2606.08215/ErrataCounterexamples.lean` — Counterexample disproofs and sharp sign-agreement thresholds for the literal line 532 $J_2$ matrix (at $(3, 2)$ and $(2, 3)$), Lemma 4.5(i) (at $(3, 2)$), and Lemma 4.8(iii) (at $(3, 3)$), plus joint non-vacuity witnesses.

## Formalization Notes

Two minor local sign discrepancies were identified in Section 4 of `semidirect-composite_12.1.tex` (`arXiv:2606.08215v1`). Neither discrepancy affects any downstream proposition or main theorem.

### 1. Inverse Weyl Commutation Sign in Lemma 4.5(i) and Lemma 4.8(iii)

- **Location**: `semidirect-composite_12.1.tex:813` (Lemma 4.5(i)), `semidirect-composite_12.1.tex:835`, and `semidirect-composite_12.1.tex:974` (Lemma 4.8(iii)).
- **Discrepancy**: Section 2 (`semidirect-composite_12.1.tex:224`) defines $Q_n P_n = \omega_n P_n Q_n$ with $\omega_n = e^{2\pi i / n}$. Taking inverses gives
  $$P_n^{-1} Q_n^{-1} = \omega_n^{-1} Q_n^{-1} P_n^{-1}$$
  (`Papers.arxiv_2606_08215.pauliP_inv_mul_pauliQ_inv`), whereas line 835 writes $P_n^{-1} Q_n^{-1} = \omega_n Q_n^{-1} P_n^{-1}$. Propagating this sign replaces $\omega_n^{-1}$ by $\omega_n$ in Lemma 4.5(i) and $\omega_d^{-1}$ by $\omega_d$ ($d = \gcd(n, m)$) in Lemma 4.8(iii):
  - Printed Lemma 4.5(i) (`line 813`): $\frac{\mu_2}{\mu_1} = \lambda_2^2 \omega_n$.
  - Corrected Lemma 4.5(i): $\mu_2 \mu_1^{-1} = \lambda_2^2 \omega_n^{-1}$.
  - Printed Lemma 4.8(iii) (`line 974`): $\nu_4^2 = \lambda_2^{2a} \omega_d$.
  - Corrected Lemma 4.8(iii): $\nu_4^2 = \lambda_2^{2a} \omega_d^{-1}$.
- **Counterexamples & Sharp Repair**:
  - Corrected versions of both lemmas are proved in `BipartiteObstruction.lean` (`Papers.arxiv_2606_08215.bipartite_phase_relations` and `Papers.arxiv_2606_08215.bipartite_simplified_phase_relations`).
  - In `ErrataCounterexamples.lean` under standard Lean axioms, we verify that all hypotheses of Section 4 and Lemma 4.1 are jointly inhabited at $(n, m) = (3, 2)$ and $(n, m) = (3, 3)$ (`exists_bipartiteParams_3_2`, `exists_bipartiteParams_3_3`), disprove the literal printed Lemma 4.5(i) at $(3, 2)$ (`refute_literal_lemma_4_5_i_at_3_2`, `not_literal_lemma_4_5_i`) and the literal printed Lemma 4.8(iii) at $(3, 3)$ (`refute_literal_lemma_4_8_iii_at_3_3`, `not_literal_lemma_4_8_iii`), and characterize exact agreement (`literal_lemma_4_5_i_iff_le_two` gives $\leftrightarrow n \le 2$; `literal_lemma_4_8_iii_iff_gcd_le_two` gives $\leftrightarrow \gcd(n, m) \le 2$).
- **Downstream Impact**: None. Lemma 4.9 (`bipartite_two_mod_four_phases`) and Proposition 4.10 (`bipartite_two_mod_four_isEmpty_splitting`) hold for $n \equiv m \equiv 2 \pmod{4}$ because $d = 2k$ is even and $(\omega_{2k}^{-1})^k = (-1)^{-1} = -1 \neq 1$.

### 2. Typographical Sign Flip in $J_2$ Matrix Display

- **Location**: `semidirect-composite_12.1.tex:532` (Section 4 generator summary).
- **Discrepancy**: Line 532 displays $J_2 = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$, whereas Definition 2.3 (`semidirect-composite_12.1.tex:315`) defines $J_2 = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$, and Lemma 4.1 (`lines 560–561`, `570–571`) uses Definition 2.3's convention ($\Omega_\beta(P_n \otimes I_m) = \mu_1(Q_n^{-1} \otimes I_m)$, $\Omega_\beta(Q_n \otimes I_m) = \mu_2(P_n \otimes I_m)$).
- **Counterexamples & Resolution**:
  - `SymplecticMonoid.lean`, `BipartiteGenerators.lean`, and `BipartiteObstruction.lean` use Definition 2.3's $J_2$ (`Papers.arxiv_2606_08215.J2`) consistently, under which Lemma 4.1 and Proposition 4.2 hold verbatim.
  - In `ErrataCounterexamples.lean` under standard Lean axioms, we define the literal printed matrix `J2_line532` and its induced symplectic elements `spBeta_line532`, `spBeta'_line532`, prove `J2_line532_ne_J2`, establish the exact equivalence thresholds (`spBeta_line532_eq_spBeta_iff` and `line532_beta_first_form_iff_le_two` give $\leftrightarrow n \le 2$; `spBeta'_line532_eq_spBeta'_iff` and `line532_beta'_first_form_iff_le_two` give $\leftrightarrow m \le 2$), and refute the literal Lemma 4.1 (`first_form`) formulas under all standing hypotheses at $(3, 2)$ and $(2, 3)$ (`refute_line532_beta_first_form_at_3_2`, `not_line532_beta_first_form`, `not_line532_beta'_first_form`).
