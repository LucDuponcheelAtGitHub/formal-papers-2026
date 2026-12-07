# Generalized Bell Polynomial Operators Arising from Generalized Normal Ordering

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Generalized Bell polynomial operators arising from generalized normal ordering*
- **Author(s)**: Taekyun Kim, Dae San Kim
- **Copyright**: Copyright © 2026 Taekyun Kim, Dae San Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.16647 (`arXiv:2606.16647`, formalized from `arXiv:2606.16647v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Overview

This Lean 4 formalization covers every sound definition, algebraic identity, Fock-space operator construction, Theorem 3.2, classical Dobiński reduction (Eqs. (47)–(48)), repaired general theorem, and positive linear-shift ($f(x) = x + c$, $c > 0$) Section 3 theorem of `arXiv:2606.16647v1` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), together with formal refutations under standard Lean axioms of the literal non-linear claims in Section 3 (Section 4 is a prose conclusion carrying no additional theorem claims):

- **Standing-hypothesis non-vacuity**: `Papers.arxiv_2606_16647.exists_joint_gha_fock_standing_hypotheses_witness` exhibits the smooth, entire real-analytic, strictly increasing non-linear characteristic permutation `qTwoCharPerm` ($f(x) = 2x + 1$) at $\alpha_0 = 0$, $z = 1$, together with an explicit normalized coherent state in `FockSpace` satisfying every §1/§2 standing and operator-domain hypothesis simultaneously.
- **Section 3 non-linear claims**: Four literal non-linear claims in Section 3 (Theorem 3.1 together with Eqs. (36) and (37), Theorem 3.3 together with Eq. (41), Theorem 3.4 together with Eq. (43), and Theorem 3.5 together with Eq. (46) and its $|z| = 1$ specialization) do not hold under the paper's standing hypotheses and are formally disproved under standard Lean axioms. The general non-linear second equality of Eq. (44) strictly depends on Theorem 3.4 (the sound first equality and full positive linear-shift Eq. (44) are proved). See `## Formalization Notes` below.

---

## Module Map

### Paper Modules (`Papers.arxiv_2606_16647`)
- `Papers/arxiv_2606_16647.lean`: Root export module re-exporting all four paper modules.
- `Papers/arxiv_2606_16647/OperatorFunctions.lean`: Iterated characteristic permutations, $[k]_f(x)$ and $(k)_f(x)$ (Eqs. (9)–(11)), generalized Stirling functions of the second kind and falling factorials (Eqs. (26)–(27), (39)), unconditional Theorem 3.2 (`quantumOpFun_pow_eq_sum_genStirlingSecond_mul_genDescFactorial`), generalized Bell functions (Eq. (42)), `IsGeneralizedHeisenberg` (Eqs. (6)–(8), (12)), generalized normal ordering, and formal `ℕ →₀ R` realization.
- `Papers/arxiv_2606_16647/QuantumExponential.lean`: Quantum operator factorials $[n]_f(\alpha_0)!$ (Eq. (28)), real and complex deformed exponentials (Eq. (29)), convergence criteria and sharpness, generalized Dobiński series expansions (`tsum_pow_div_quantumOpFactorial_mul_pow`, `inv_quantumOpExp_mul_tsum_pow_div_quantumOpFactorial_mul_pow`), positive linear-shift Dobiński identity (`genBellPoly_addRight_eq_quantumOpExp_neg_mul_tsum`), and affine $q$-deformed witnesses (`qTwoCharPerm`, `qThreeCharPerm`, `qHalfCharPerm`).
- `Papers/arxiv_2606_16647/FockRepresentation.lean`: Hilbert space `FockSpace := lp (fun _ : ℕ ↦ ℂ) 2`, orthonormal basis `fockKet`, spectral diagonal calculus (`ghaDiagOp`, `ghaHamiltonianOp`, `ghaNumberOp`, `ghaNumberOpPow`, `ghaStirlingOp`, `ghaShiftedStirlingOp`, `ghaBellPolyOp`, `ghaBellNumberOp`), unbounded ladder operators (`ghaAnnihilOp`, `ghaCreateOp`) with exact adjointness and $a^\dagger a = N_f$, and the dense finite-occupation core `fockCore` (Eqs. (13)–(25), (38), (40), `normal_ordered_sum_fockKet`).
- `Papers/arxiv_2606_16647/CoherentStates.lean`: Coherent eigenstates and adjoint equivalence Eq. (5), repaired coherent state `ghaCoherentState` and uniqueness, repaired normal-ordering expectation identities, exponential generating operator `ghaExpNumberOp` (Eq. (44)), classical Dobiński bridges (Eqs. (47)–(48)), joint standing-hypothesis non-vacuity (`exists_joint_gha_fock_standing_hypotheses_witness`), and formal refutations of Theorems 3.1, 3.3, 3.4, 3.5, and Eq. (36).

### Reusable `PaperLib` Modules
- `PaperLib/Combinatorics/Enumerative/Dobinski.lean`: Universal and evaluated Touchard polynomials `touchardBellPolynomial` / `touchardBellPoly`, differential and binomial convolution recurrences, and real/complex Dobiński formulas (`Real.touchardBellPoly_eq_exp_neg_mul_tsum`, `Real.bell_eq_exp_neg_one_mul_tsum`).
- `PaperLib/RingTheory/WeylAlgebra/NormalOrdering.lean`: Katriel normal-ordering and Stirling expansions for `IsWeylPair` and `WeylAlgebra`.

---

## Formalization Notes

Source paper: `arXiv:2606.16647v1` (Taekyun Kim and Dae San Kim, *Generalized Bell polynomial operators arising from generalized normal ordering*).

Every sound definition, algebraic identity, and repaired analytic theorem is formalized in `Papers.arxiv_2606_16647` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). When Section 3 statements are restricted to positive linear characteristic functions $f(x) = x + c$ ($c > 0$), all identities in the source paper hold verbatim and are proved in Lean (`Papers.arxiv_2606_16647.ghaCoherentState_addRight`, `Papers.arxiv_2606_16647.inner_ghaNumberOpPow_addRight_eq_sum_stirling`, `Papers.arxiv_2606_16647.inner_ghaNumberOpPow_addRight_eq_genBellPoly`, `Papers.arxiv_2606_16647.ghaExpNumberOp_inner_addRight`, and `Papers.arxiv_2606_16647.genBellPoly_addRight_eq_quantumOpExp_neg_mul_tsum`). For general non-linear characteristic functions $f$, however, several literal claims in Section 3 do not hold as stated, as verified by concrete smooth strictly increasing affine $q$-deformed counterexamples satisfying all standing §1/§2 hypotheses (`Papers.arxiv_2606_16647.exists_joint_gha_fock_standing_hypotheses_witness`).

### 1. Theorem 3.1, Eq. (37), and Eq. (36)

#### Statement Discrepancy
Starting from $1 = \langle z | z \rangle = |q_0|^2 e_f^{|z|^2}$ (Eq. (35)), Eq. (36) writes $|q_0| = e_f^{-|z|^2 / 2}$ and Eq. (37) / Theorem 3.1 conclude
$$|z\rangle = e_f^{-\frac{|z|^2}{2}} \sum_{n=0}^{\infty} \frac{z^n}{\sqrt{[n]_f(\alpha_0)!}} |n\rangle.$$
For non-linear $f$, the deformed exponential does not generally satisfy $e_f^{-x} = (e_f^x)^{-1}$ or $(e_f^{-x/2})^2 = (e_f^x)^{-1}$ (nor even positivity for negative arguments), and the series $e_f^{|z|^2}$ need not converge for all $z \in \mathbb{C}$ when $[k]_f(\alpha_0)$ remains bounded.

#### Counterexamples and Formal Disproofs
Under all standing §1/§2 hypotheses (entire real-analyticity, smoothness, strict monotonicity, positive spectrum $[k]_f(\alpha_0) > 0$, global series convergence, self-adjoint Hamiltonian and number operators, Fock `IsGeneralizedHeisenberg` representation, and normalized coherent eigenstate with nonnegative real vacuum amplitude):
- `Papers.arxiv_2606_16647.eq_36_refuted` negates the literal statement of Eq. (36).
- `Papers.arxiv_2606_16647.theorem_3_1_refuted` negates the literal statement of Theorem 3.1 and Eq. (37).
Both disproofs use `qTwoCharPerm` ($f(x) = 2x + 1$, $\alpha_0 = 0$, $z = 1$), where `Papers.arxiv_2606_16647.quantumOpExp_qTwoCharPerm_neg_half_sq_mul_one_lt_one` proves $(e_f^{-1/2})^2 e_f^1 < 1$. In addition:
- `Papers.arxiv_2606_16647.quantumOpExp_qThreeCharPerm_neg_two_lt_zero` shows for $f(x) = 3x + 1$, $\alpha_0 = 0$, and $|z| = 2$ that $e_f^{-2} < 0$, incompatible with $|q_0| \ge 0$.
- `Papers.arxiv_2606_16647.not_exists_normalizedCoherentState_qHalfCharPerm_two` shows for `qHalfCharPerm` ($f(x) = x/2 + 1$, $\alpha_0 = 0$) that $\sum_{n=0}^{\infty} 4^n / [n]_f(0)!$ diverges (`not_summable_qHalfCharPerm_four`), so no normalized coherent state exists at $z = 2$.

#### Sharp Repair Formalized
Whenever $[k]_f(\alpha_0) > 0$ for all $k \ge 1$ and $\sum_{n=0}^{\infty} |z|^{2n} / [n]_f(\alpha_0)!$ converges, the exact normalization from Eq. (35) is $|q_0| = (e_f^{|z|^2})^{-1/2}$ (`Papers.arxiv_2606_16647.norm_zero_sq_mul_quantumOpExp_eq_one`), realized by `Papers.arxiv_2606_16647.ghaCoherentState` (`Papers.arxiv_2606_16647.isNormalizedCoherentState_ghaCoherentState`), unique up to a unit phase (`Papers.arxiv_2606_16647.exists_unit_smul_ghaCoherentState_of_isNormalizedCoherentState`). For every positive linear shift $f(x) = x + c$ ($c > 0$), $e_f^x = \exp(x / c)$ recovers Theorem 3.1 verbatim (`Papers.arxiv_2606_16647.ghaCoherentState_addRight`, `Papers.arxiv_2606_16647.hasSum_ghaCoherentState_addRight_one`).

### 2. Theorem 3.3 and Eq. (41)

#### Statement Discrepancy
Theorem 3.3 (derived via Eq. (41)) states for all $n \ge 0$ and coherent states $|z\rangle$ that
$$\langle z | (a^\dagger a)^n | z \rangle = \sum_{l=0}^{n} {n \brace l}_f(\alpha_0 + |z|^2) |z|^{2l}.$$
In the derivation of Eq. (41), moving $(a^\dagger)^l$ past ${n \brace l}_f(H)$ via Eq. (12) replaces $H$ by $f^l(H)$ rather than $H$, and for non-linear $f$ one does not have $\langle z | g(H) | z \rangle = g(\alpha_0 + |z|^2)$ in general.

#### Counterexample and Formal Disproof
- `Papers.arxiv_2606_16647.theorem_3_3_refuted` proves the negation of Theorem 3.3 and Eq. (41) under all standing §1/§2 and coherent-state domain hypotheses on `qTwoCharPerm` ($f(x) = 2x + 1$, $\alpha_0 = 0$, $z = 1$, $n = 2$), where $\langle \psi, N_f^2 \psi \rangle = 3$ whereas $\sum_{l=0}^{2} {2 \brace l}_f(1) \cdot 1^l = 2$ (`Papers.arxiv_2606_16647.genBellPoly_qTwoCharPerm_two_one_ne_dobinski_rhs`).

#### Sharp Repair Formalized
In the Fock representation, normal ordering and shifted expectation evaluation yield
$$\langle \psi | N_f^n | \psi \rangle = \sum_{l=0}^{n} |z|^{2l} \langle \psi | {n \brace l}_f(f^l(H)) | \psi \rangle$$
whenever $\psi$ lies in the domains of $N_f^n$ and the shifted Stirling operators `ghaShiftedStirlingOp f α₀ n l` (`Papers.arxiv_2606_16647.inner_ghaNumberOpPow_eq_sum_shiftedStirlingOp`). For every positive linear shift $f(x) = x + c$ ($c > 0$), ${n \brace l}_f$ is spatially constant and Theorem 3.3 holds verbatim (`Papers.arxiv_2606_16647.inner_ghaNumberOpPow_addRight_eq_sum_stirling`).

### 3. Theorem 3.4, Eq. (43), and Eq. (44) Nonlinear RHS

#### Statement Discrepancy
Theorem 3.4 (display Eq. (43)) combines Eqs. (41) and (42) to claim
$$\langle z | N_f^n | z \rangle = \phi_{n,f}(|z|^2)(\alpha_0 + |z|^2).$$
Because this RHS is equal to $\sum_{l=0}^{n} {n \brace l}_f(\alpha_0 + |z|^2) |z|^{2l}$, it fails for the same reason as Theorem 3.3 when $f$ is non-linear. Moreover, the second equality in Eq. (44),
$$f(t, z) = \sum_{k=0}^{\infty} \frac{t^k}{k!} \langle z | N_f^k | z \rangle = \sum_{k=0}^{\infty} \frac{t^k}{k!} \phi_{k,f}(|z|^2)(\alpha_0 + |z|^2),$$
is an immediate termwise substitution of Theorem 3.4 and Eq. (43).

#### Counterexample, Dependent Statement Note, and Repaired Results
- `Papers.arxiv_2606_16647.theorem_3_4_refuted` negates the literal statement of Theorem 3.4 and Eq. (43) under all standing §1/§2 and coherent-state domain hypotheses on `qTwoCharPerm` at $\alpha_0 = 0$, $z = 1$, $n = 2$ ($3 \ne 2$).
- **Dependent downstream statement (Eq. (44))**: The general non-linear second equality of Eq. (44) strictly depends on Theorem 3.4 and Eq. (43) (disproved by `Papers.arxiv_2606_16647.theorem_3_4_refuted`), so no conditional wrapper assuming Theorem 3.4 is formalized.
- **Repaired and linear-shift results**: The sound first equality $f(t, z) = \sum_{k=0}^{\infty} \frac{t^k}{k!} \langle \psi | N_f^k | \psi \rangle$ is proved unconditionally under exponential moment domination (`Papers.arxiv_2606_16647.ghaExpNumberOp_inner_hasSum`), and both Theorem 3.4 (`Papers.arxiv_2606_16647.inner_ghaNumberOpPow_addRight_eq_genBellPoly`) and the complete Eq. (44) with closed form $\exp(|z|^2 / c \cdot (e^{ct} - 1))$ (`Papers.arxiv_2606_16647.ghaExpNumberOp_inner_addRight`, `Papers.arxiv_2606_16647.ghaExpNumberOp_inner_addRight_one`) are proved for every positive linear shift $f(x) = x + c$ ($c > 0$).

### 4. Theorem 3.5 and Eq. (46)

#### Statement Discrepancy
Theorem 3.5 (display Eq. (46)) equates $\phi_{k,f}(|z|^2)(\alpha_0 + |z|^2)$ (from Eq. (43)) with the Dobiński-type series prefactored by $e_f^{-|z|^2}$ (replacing $(e_f^{|z|^2})^{-1}$ from Eq. (35) via Eq. (36)):
$$\phi_{k,f}(|z|^2)(\alpha_0 + |z|^2) = e_f^{-|z|^2} \sum_{n=0}^{\infty} \frac{|z|^{2n}}{[n]_f(\alpha_0)!} \big([n]_f(\alpha_0)\big)^k,$$
and specializes at $|z| = 1$ to $\phi_{k,f}(\alpha_0 + 1) = e_f^{-1} \sum_{n=0}^{\infty} \frac{1}{[n]_f(\alpha_0)!} ([n]_f(\alpha_0))^k$. For non-linear $f$, both the missing $(e_f^{|z|^2})^{-1} \ne e_f^{-|z|^2}$ reciprocal identity and the missing shift in Theorem 3.4 prevent the two sides from agreeing.

#### Counterexample and Formal Disproofs
- `Papers.arxiv_2606_16647.theorem_3_5_refuted` negates Theorem 3.5 and Eq. (46), and `Papers.arxiv_2606_16647.theorem_3_5_unit_refuted` negates the $|z| = 1$ specialization, both under all standing §1/§2 hypotheses (including coherent-state existence and global moment convergence) on `qTwoCharPerm` at $\alpha_0 = 0$, $z = 1$, $k = 2$, backed by `Papers.arxiv_2606_16647.genBellPoly_qTwoCharPerm_two_one_ne_dobinski_rhs` ($\phi_{2,f}(1)(1) = 2$, whereas the $e_f^{-1}$-prefactored series is strictly greater than $2$ and the $(e_f^1)^{-1}$-prefactored series equals $3$).

#### Sharp Repair Formalized
- The valid moment identity Eq. (45) on `FockSpace` is proved as `Papers.arxiv_2606_16647.inner_ghaNumberOpPow_eq_inv_quantumOpExp_mul_tsum`, equating $\langle \psi | N_f^n | \psi \rangle$ to $(e_f^{|z|^2})^{-1} \sum_{m=0}^{\infty} \frac{|z|^{2m}}{[m]_f(\alpha_0)!} ([m]_f(\alpha_0))^n$.
- Its general series expansion is proved in `Papers.arxiv_2606_16647.tsum_pow_div_quantumOpFactorial_mul_pow` and `Papers.arxiv_2606_16647.inv_quantumOpExp_mul_tsum_pow_div_quantumOpFactorial_mul_pow`, expanding $(e_f^x)^{-1} \sum_{m=0}^{\infty} \frac{x^m}{[m]_f(\alpha_0)!} ([m]_f(\alpha_0))^k$ in terms of the shifted values ${k \brace l}_f(f^{m+l}(\alpha_0))$.
- For every positive linear shift $f(x) = x + c$ ($c > 0$), `Papers.arxiv_2606_16647.genBellPoly_addRight_eq_quantumOpExp_neg_mul_tsum` proves Theorem 3.5 verbatim, and `Papers.arxiv_2606_16647.classical_coherent_touchard_dobinski` and `Papers.arxiv_2606_16647.classical_coherent_bell_dobinski` recover the classical Touchard and Bell Dobiński formulas (Eqs. (47)–(48)).
