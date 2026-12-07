# Formalization of `arXiv:2610.21478v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Yoshiki Fukusumi and Shuma Nakashiba, *"Difference between pair creation and anomaly matching: Nontrivial aspects of invertible symmetries and defects in $SU(N)$ models"*, `arXiv:2610.21478v2` ([https://arxiv.org/abs/2610.21478](https://arxiv.org/abs/2610.21478)).

## Formalization Notes

This document records minor discrepancies observed during formalization of `anomaly_pairing_v5.tex` (`arXiv:2610.21478v2`), together with explicit Lean 4 counterexamples and the corresponding amended statements inside `namespace Papers.arxiv_2610_21478`. All theorems and counterexamples below are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Normalization of Chiral Symmetry Operator vs. Modular $S$-Transform Trace Identity (Sec. 2, Eqs. (13) and (17))

- **Location**: `anomaly_pairing_v5.tex:223--233` (Eqs. (13) and (17), `arXiv:2610.21478v2`).
- **Source statement**: Eq. (13) (line 223) writes $\mathcal{Q}_\alpha = \sum_a \frac{S_{\alpha, a}}{S_{I, \alpha}} e_a \otimes \overline{1}$, while Eq. (17) (line 233) writes $\mathrm{Tr}(\mathcal{Q}_\alpha e^{2\pi i \tau H_{\mathrm{CFT}}}) = \sum_\gamma N^\gamma_{\alpha,\beta} \chi_\gamma(-1/\tau) \overline{\chi_\beta(-1/\tau)}$.
- **Issue**: By the Verlinde character law, $\sum_\gamma N^\gamma_{\alpha,\beta} S_{\gamma,a} = \frac{S_{\alpha,a}}{S_{I,a}} S_{\beta,a}$, which gives the denominator $S_{I,a} = d_a$ rather than $S_{I,\alpha} = d_\alpha$. The two expressions coincide whenever $d_\alpha = d_a$ (in particular for simple currents $\alpha$ acting on simple-current sectors $a$), or when $\mathcal{Q}_\alpha$ is replaced by the Verlinde-normalized operator $\sum_a \frac{S_{\alpha,a}}{S_{I,a}} e_a \otimes \overline{1}$, but differ in general for noninvertible lines ($d_\alpha \ne 1$).
- **Counterexample**: `chiralSymOpLiteral_modularTrace_false_fibonacci` and `not_forall_chiralSymOpLiteral_modularTrace` in `Papers/arxiv-2610.21478/ModularFusion.lean` evaluate literal Eq. (13) against Eq. (17) on `ModularFusionRing.fibonacci` at $\alpha = \tau$ and vacuum character $\chi_0 = 1, \chi_\tau = 0$, obtaining $1 \ne \varphi$ ($\varphi = (1+\sqrt{5})/2$).
- **Formalization**: `verlindeChiralSymOp_modularTrace` and `diagOpTrace_verlindeChiralSymOp_modularTrace` prove the modular $S$-trace identity of Eq. (17) unconditionally for `verlindeChiralSymOp`, and `chiralSymOpLiteral_eq_verlindeChiralSymOp_of_qdim_eq` proves agreement with Eq. (13) whenever `M.qdim α = M.qdim a`.

### 2. Typographical Power in $SU(7)_3 \to \overline{SU(7)_2}$ Mapping (Sec. 3.1, Eq. (36) and Line 349)

- **Location**: `anomaly_pairing_v5.tex:347--349` (Eq. (36) and line 349, `arXiv:2610.21478v2`).
- **Source statement**: After correctly stating $SU(7)_3 \to \overline{SU(7)_2}$ with $R = 3, 4$ in Eq. (36) (line 347), line 349 writes *"where the simple current should be mapped as $J \to \overline{J'^2}$ or $J \to \overline{J'^5}$"*.
- **Issue**: Computing $K = -R^2 K' \pmod 7$ with $K = 3, K' = 2$ gives $R^2 \equiv -3 \cdot 2^{-1} \equiv 2 \pmod 7$, whose solutions are $R \equiv 3, 4 \pmod 7$ (as stated in Eq. (36)), whereas $R = 2, 5$ satisfy $R^2 \equiv 4 \pmod 7$, giving $K \equiv -8 \equiv 6 \not\equiv 3 \pmod 7$ (likely copied from the $K'=1$ entry in Eq. (32)).
- **Counterexample**: `erratum2_seven_three_two_literal_false` in `Papers/arxiv-2610.21478/ExamplesAndErrata.lean` proves `¬ IsAntiChiralPairing 7 3 2 2 ∧ ¬ IsAntiChiralPairing 7 3 2 5`.
- **Sharp classification**: `isAntiChiralPairing_seven_three_two` proves `IsAntiChiralPairing 7 3 2 R ↔ R = 3 ∨ R = 4` (and no chiral pairing exists).

### 3. Dummy Index Superscript in Charge Conservation Equation (Sec. 4, Eq. (42))

- **Location**: `anomaly_pairing_v5.tex:386--393` (Eq. (42) at line 388, `arXiv:2610.21478v2`).
- **Source statement**: Eq. (42) (line 388) prints $Q_J(J^l) = \pm Q_{J'^q}(J'^{lR}) \pmod 1$, introducing a symbol $q$ not equal to $R$ on the right-hand side.
- **Issue**: Line 386 specifies the compatible mapping $\mathcal{Q}_J \to \mathcal{Q}_{J'^R}$ and $\mathcal{D}_J \to \mathcal{D}_{J'^R}$ (and Eq. (43) at line 393 writes $Q_{J'^R}(J'^{(N-1)R})$), so the subscript on $J'$ in Eq. (42) must be $R$, not an arbitrary unit $q$. Allowing an independent unit $q \ne R$ violates the identity whenever $qR \not\equiv R^2 \pmod N$.
- **Counterexample**: `erratum3_chargeConservation_q_ne_R_counterexample` and `not_forall_chargeConservation_with_independent_q` in `Papers/arxiv-2610.21478/ExamplesAndErrata.lean` refute Eq. (42) for independent $q$ at `(N, K, K', R, q, l) = (5, 1, 1, 4, 1, 1)`.
- **Formalization**: `forall_suNCharge_modOneEq_iff_isChiralPairing` and `forall_suNCharge_modOneEq_neg_iff_isAntiChiralPairing` in `Papers/arxiv-2610.21478/PairingAndAnomaly.lean` prove the exact equivalence with $q = R$ for all $N, K, K', R$.

### 4. Non-Uniqueness $R \ne U$ in Reductions to $SU(N)_N$ (Appendix A, Line 529 and Eqs. (77)--(78))

- **Location**: `anomaly_pairing_v5.tex:529--533` (Eqs. (77)--(78), `arXiv:2610.21478v2`).
- **Source statement**: *"In this setting [$SU(N)_N$], both the pairing condition and anomaly matching condition coincide, i.e., $R = U$, and they become trivial..."*
- **Issue**: At $K = K' = N$, both $N \equiv \pm R^2 N \pmod N$ and $N \equiv \pm R U N \pmod N$ hold for **every** pair of units $R, U \in (\mathbb{Z}/N\mathbb{Z})^\times$. Thus the existence of a pairing and anomaly matching coincide (`HasPairing N K N ↔ IsAnomalyMatched N K N`), but the symmetry-defect relation does **not** force $R = U$ whenever $|(\mathbb{Z}/N\mathbb{Z})^\times| \ge 2$ (all $N \ge 3$).
- **Counterexample**: `erratum4_self_level_R_ne_U` in `Papers/arxiv-2610.21478/ExamplesAndErrata.lean` proves that for every $N \ge 3$, $(R, U) = (1, -1)$ satisfies both `IsSymmetryDefectChiral N N N R U` and `IsSymmetryDefectAntiChiral N N N R U` with $R \ne U$.
- **Sharp statement**: `hasPairing_self_level_iff` proves `HasPairing N K N ↔ IsAnomalyMatched N K N` (and `↔ (N : ℤ) ∣ K`), while `isSymmetryDefect_self_level` characterizes exact symmetry-defect pairs for $K = K' = N$ as `IsUnit R ∧ IsUnit U`.

## Source & Attribution

- **Title**: *Difference between pair creation and anomaly matching: Nontrivial aspects of invertible symmetries and defects in $SU(N)$ models*
- **Author(s)**: Yoshiki Fukusumi, Shuma Nakashiba
- **Copyright**: Copyright © 2026 Yoshiki Fukusumi, Shuma Nakashiba (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.21478 (`arXiv:2610.21478v2`); arXiv hep-th (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations are placed strictly inside `namespace Papers.arxiv_2610_21478`.
- **Canonical Upstream Carriers**: Reuses `CategoryTheory.ModularFusionRing`, `ModularFusionRing.IsSimpleCurrent`, `sl2ModularFusionRing`, `ModularFusionRing.chiralZ3`, `ModularFusionRing.fibonacci`, `ZMod`, `Multiset`, `Complex.exp`, `TensorProduct`, and `legendreSym` from `Mathlib`, `TauCeti`, and `PaperLib`.
- **Scope**: Formalizes all mathematical definitions, equations, general characterizations, modular-fusion AGQD identities, classification tables, and exact counterexamples plus adjusted formulations across Sections 2–5 and Appendix A of `anomaly_pairing_v5.tex`. Qualitative field-theoretic remarks on spin-chain/lattice realizations and speculative categorical generalizations explicitly left as open physics problems in the preprint are not assertions of theorems and are outside the formalization.

## Module Map

- `Papers/arxiv-2610.21478.lean` — Top-level umbrella importing all five submodules.
- `Papers/arxiv-2610.21478/Defs.lean` — Core definitions of `suNConformalDim`, `suNTwist`, `suNCharge`, `suNAGQD`, `suNChargeMultiset`, `suNConjChargeMultiset`, `IsChiralPairing`, `IsAntiChiralPairing`, `HasPairing`, `IsMultisetMatchedChiral`, `IsMultisetMatchedAntiChiral`, `IsSymmetryDefectChiral`, `IsSymmetryDefectAntiChiral`, and `IsAnomalyMatched`.
- `Papers/arxiv-2610.21478/ModularFusion.lean` — Bipartite primary space operators (`chiralIdemp`, `chiralSymOpLiteral`, `verlindeChiralSymOp`, `verlindeOp`), modular $S$-transformation trace identity (`verlindeChiralSymOp_modularTrace`), counterexample to literal Eqs. (13) and (17) (`anomaly_pairing_v5.tex:223, 233`) on Fibonacci (`chiralSymOpLiteral_modularTrace_false_fibonacci`), noninvertible AGQD pairing theorems on `ModularFusionRing`, and bridges to `sl2ModularFusionRing` ($SU(2)_K$, including Ising fixed-point/fusion rules) and `ModularFusionRing.chiralZ3` ($SU(3)_1$).
- `Papers/arxiv-2610.21478/PairingAndAnomaly.lean` — Exact modular-arithmetic characterizations (`isChiralPairing_iff_zmod`, `isAntiChiralPairing_iff_zmod`), unit-lifting equivalence (`exists_unit_mul_zmod_eq_iff_gcd_eq`), charge-multiset anomaly matching (`isMultisetMatchedChiral_iff_isAnomalyMatched`, `isMultisetMatchedAntiChiral_iff_isAnomalyMatched`), symmetry-defect matching (`exists_symmetryDefect_iff_isAnomalyMatched`), and proof that compatible symmetry-defect charge preservation characterizes pairing (`forall_suNCharge_modOneEq_iff_isChiralPairing`, `forall_suNCharge_modOneEq_neg_iff_isAntiChiralPairing`, `hasPairing_imp_isAnomalyMatched`).
- `Papers/arxiv-2610.21478/ExamplesAndErrata.lean` — Section 3.1 ($SU(7)$ reductions), Section 4 charge quotient quantization (`suNCharge_mem_quotient_of_isAnomalyMatched`), Section 4.1 ($SU(5)$ separation `su5_two_one_anomaly_matched_not_hasPairing` and `ne_of_isSymmetryDefect_five_two_one`), Appendix A ($SU(N)_N$ and $N = 2, 3, 4$), and adjusted formulations / counterexamples for the remaining source discrepancies.
- `Papers/arxiv-2610.21478/OddLevelTwoClassification.lean` — Section 5 odd-$N$ anomaly matching (`odd_isAnomalyMatched_two_one`), complete pairing classification for odd $3 \le N \le 23$, coexistence witnesses for $N \in \{17, 41, 73, 89, 97\}$, and general odd-prime criteria modulo $8$ (`exists_isChiralPairing_prime_two_one_iff`, `exists_isAntiChiralPairing_prime_two_one_iff`, `hasPairing_prime_two_one_iff`, `coexistence_prime_two_one_iff`).

## Source Notes & Corrections

Four minor typographical / consistency discrepancies identified in `anomaly_pairing_v5.tex` (`arXiv:2610.21478v2`) are resolved with explicit counterexamples on canonical carriers and sharp amended theorems; see `## Formalization Notes` for line-by-line citations and theorem references.
