# Theory and Computation of Discrete Sturm--Liouville Problems on Non-Uniform Grids via the Prüfer Transformation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (with standard axioms `propext`, `Classical.choice`, and `Quot.sound`) of the mathematical theory in Bailyn Hall and Kimsear Lor, *Theory and Computation of Discrete Sturm--Liouville Problems on Non-Uniform Grids via the Prüfer Transformation* (`arXiv:2607.15300`, submitted 2026-07-09, updated 2026-07-20).

## Formalization Notes

Source inspected: Bailyn Hall and Kimsear Lor, *Theory and Computation of Discrete Sturm--Liouville Problems on Non-Uniform Grids via the Prüfer Transformation*, compiled LaTeX source `arXiv-Draft.tex` (`arXiv:2607.15300`, submitted 2026-07-09, updated 2026-07-20).

---

### 1. Missing Boundary Conditions in Theorem 1.1

- **Source location**: Section 1, Theorem 1.1 (`arXiv-Draft.tex` lines 114–130), and Section 3 (`arXiv-Draft.tex` lines 408–454).
- **Note**: Theorem 1.1 asserts that, under the Prüfer substitution $x_k = \mu_k \sin \theta_k$ and $r_k \Delta_h x_k = \mu_k \cos \theta_k$ ($\mu_k > 0$, $\theta_k \in [0, 2\pi)$ for $k \in \{0, \dots, n\}$), $x$ is a nontrivial solution of (1.1)—which includes both the difference equation on $k = 0, \dots, n - 1$ and the Dirichlet boundary conditions $x_0 = x_{n+1} = 0$—if and only if $\mu_k$ and $\theta_k$ satisfy the amplitude equation (1.5) and phase equation (1.6).
  However, (1.5) and (1.6) involve no boundary conditions on $\theta_0$ or $\theta_n$. Consequently, the converse direction proved in Section 3 establishes only that $x$ satisfies the interior difference equation $\Delta_h(r_k \Delta_h x_k) + (\lambda w_k - q_k) x_{k+1} = 0$ for $k < n$; it does not force $x_0 = 0$ or $x_{n+1} = 0$.
- **Compiling Lean counterexamples** (`Papers.arxiv_2607_15300` in [`Prufer.lean`](Papers/arxiv_2607_15300/Prufer.lean)):
  - `prufer_counterexample_without_boundary`: takes $n = 1$, $h_k = r_k = w_k = 1$, $q_k = 0$, $\lambda = 0$, $x_k = 1$, $\mu_k = 1$, $\theta_k = \pi / 2$. All standing hypotheses ($h_k > 0$, $r_k \neq 0$, $w_k > 0$), `IsPruferSubstitution`, `IsPruferAmpEq`, `IsPruferPhaseEq`, and nontriviality hold, yet $x_0 = 1 \neq 0$, so `IsSturmLiouvilleSolR` fails.
  - `prufer_counterexample_with_left_boundary`: takes $n = 1$, $h_k = r_k = w_k = 1$, $q_k = 0$, $\lambda = 0$, $x_k = k$, $\mu_0 = 1$, $\mu_1 = \sqrt{2}$, $\theta_0 = 0$, $\theta_1 = \pi / 4$. Even with $x_0 = 0$ ($\sin \theta_0 = 0$) enforced alongside all standing hypotheses, `IsPruferSubstitution`, `IsPruferAmpEq`, and `IsPruferPhaseEq`, the right boundary value is $x_2 = 2 \neq 0$.
- **Amended statements** ([`Prufer.lean`](Papers/arxiv_2607_15300/Prufer.lean)):
  - `prufer_iff_diffEq`: proves the exact equivalence between nontrivial solutions of the interior difference equation (`IsNontrivialOnR n x ∧ SatisfiesSLDiffEqR h r w q n lam x`) and the Prüfer system (`IsPruferAmpEq ∧ IsPruferPhaseEq`).
  - `prufer_iff_sturmLiouvilleSolR`: proves the sharp equivalence with the full Dirichlet boundary value problem (`IsNontrivialOnR n x ∧ IsSturmLiouvilleSolR h r w q n lam x`) by adjoining the two Prüfer boundary equations $\sin \theta_0 = 0$ and $\sin \theta_n + (h_n / r_n) \cos \theta_n = 0$.

---

### 2. Missing Complex Conjugate in the Proof of Lemma 2.7

- **Source location**: Section 2, proof of Lemma 2.7 (`arXiv-Draft.tex` lines 225–235).
- **Note**: Using the inner product (2.2) ($\langle u, v \rangle := \sum_{k=0}^n h_k u_{k+1} \overline{v_{k+1}}$), the proof writes
  $$\langle x, \mathcal{L}_0 y \rangle = \sum_{k=0}^n h_k \Delta_h(r_k \Delta_h y_k) \overline{x_{k+1}},$$
  omitting the complex conjugation on $\Delta_h(r_k \Delta_h y_k)$ and conjugating $x_{k+1}$ instead (which yields $\langle \mathcal{L}_0 y, x \rangle$ rather than $\langle x, \mathcal{L}_0 y \rangle$). After summation by parts (Corollary 2.3), line 235 subtracts $\sum_{k=0}^n h_k \Delta_h(r_k \Delta_h y_k)\overline{x_{k+1}}$ from $\sum_{k=0}^n h_k \Delta_h(r_k \Delta_h x_k)\overline{y_{k+1}}$ and asserts the difference vanishes, which holds only after taking the complex conjugate of the second sum when $x, y$ are complex sequences (as required in Section 2, where scalars belong to $\mathbb{C}$ prior to proving eigenvalues are real in Section 4).
- **Compiling Lean counterexample** (`Papers.arxiv_2607_15300` in [`Preliminaries.lean`](Papers/arxiv_2607_15300/Preliminaries.lean)):
  - `lem_opL0_proof_conj_counterexample`: takes $n = 1$, $h_k = r_k = w_k = 1$, $x = (0, 1, 0, \dots)$, $y = (0, i, 0, \dots)$ (both satisfying `IsDirichletOn 1`), showing that `slInner h 1 x (principalOp h r y) = 2i` and `slInner h 1 (principalOp h r x) y = 2i`, whereas the unconjugated sum $\sum_{k=0}^1 h_k (\mathcal{L}_0 y)_{k+1} \overline{x_{k+1}}$ evaluates to $-2i \neq 2i$.
- **Repaired proof & statement** ([`Preliminaries.lean`](Papers/arxiv_2607_15300/Preliminaries.lean)):
  - Lemma 2.7 itself is true as stated; `principalOp_selfAdjoint` proves `slInner h n (principalOp h r x) y = slInner h n x (principalOp h r y)` unconditionally using `slInner_conj_symm` before comparing the two summation-by-parts expressions.

## Source & Attribution

- **Title**: *Theory and Computation of Discrete Sturm--Liouville Problems on Non-Uniform Grids via the Prüfer Transformation*
- **Author(s)**: Bailyn Hall, Kimsear Lor
- **Project Advisors**: Shalmali Bandyopadhyay, Jacob Blazejewski
- **Copyright**: Copyright © 2026 Bailyn Hall, Kimsear Lor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.15300 (`arXiv:2607.15300v1`, submitted 2026-07-09, updated 2026-07-20); arXiv `math.CA` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. Mathematical statements, proofs, and boundary conditions were translated and formalized in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

- **Formalized mathematics**: Sections 1–4 and the analytical parts of Section 5 (non-uniform divided-difference calculus, weighted inner product, self-adjointness of $\mathcal{L}_0$, $Q$, $\mathcal{A}$, and $W$, existence and equivalence of the discrete quasi-derivative Prüfer system, unique amplitude recovery from phase, reality of eigenvalues, symmetric tridiagonal matrix-pencil characteristic polynomial of exact degree $n$ with $n$ real roots counted with multiplicity, classical shooting recurrence equivalence, the constant-coefficient test problem and its specialized Prüfer equations, the uniform/clustered/graded grid families on $[0, \pi]$, the exact continuous reference spectrum $\lambda_k = k^2$, and exactness of the classical 4-stage Runge--Kutta update on constant phase RHSs).
- **Computational benchmarks outside theorem scope**: The empirical floating-point eigenvalue tables (`Tables 1–4` in Subsections 5.3–5.4) and numerical runtime heuristics are empirical observations outside the formal Lean theorem scope. Section 6 poses direct standalone solvability of the discrete phase equation (1.6) without auxiliary hypotheses as an open problem for future work.
- **Statement/proof notes**: Two discrepancies found during formalization—the omission of the Prüfer boundary conditions in Theorem 1.1 when asserting equivalence with (1.1), and an omitted complex conjugate in the Section 2 proof of Lemma 2.7—are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1 Eqs. (1.1), (1.2) | [`Preliminaries.lean`](Papers/arxiv_2607_15300/Preliminaries.lean) | `deltaH`, `IsDirichletOn`, `IsNontrivialOn`, `SatisfiesSLDiffEq`, `IsSturmLiouvilleSol`, `IsEigenvalue` |
| §2 Propositions 2.1, 2.2, Corollary 2.3 | [`Preliminaries.lean`](Papers/arxiv_2607_15300/Preliminaries.lean) | `deltaH_mul`, `sum_mul_deltaH_mul`, `summation_by_parts` |
| §2 Eq. (2.2), Eq. (2.3), Lemmas 2.7–2.8 | [`Preliminaries.lean`](Papers/arxiv_2607_15300/Preliminaries.lean) | `slInner`, `slInner_conj_symm`, `slInner_linear_left`, `slInner_self_re_nonneg`, `slInner_self_eq_zero_iff`, `principalOp_selfAdjoint`, `potentialOp_selfAdjoint`, `sturmOp_selfAdjoint`, `weightOp_selfAdjoint`, `lem_opL0_proof_conj_counterexample` |
| §1 Definition 1.1, Theorem 1.1 & §3 Proof of Theorem 1.1, Remark 3.1 | [`Prufer.lean`](Papers/arxiv_2607_15300/Prufer.lean) | `IsPruferSubstitution`, `IsPruferRelation`, `exists_isPruferSubstitution`, `IsPruferAmpEq`, `IsPruferPhaseEq`, `sin_mul_deltaH_sin_add_cos_mul_deltaH_cos`, `involutionMatrix_sq`, `prufer_iff_diffEq`, `prufer_iff_sturmLiouvilleSolR`, `prufer_counterexample_without_boundary`, `prufer_counterexample_with_left_boundary`, `existsUnique_amp_of_phase`, `nonuniform_n2_prufer_sol` |
| §1 Theorem 1.2 & §4 Proof of Theorem 1.2 | [`Spectral.lean`](Papers/arxiv_2607_15300/Spectral.lean) | `eigenvalue_isReal`, `exists_real_of_isEigenvalue`, `slMassDiag`, `slStiffMatrix`, `slStiffMatrix_isSymm`, `slPencilMatrix`, `slPencilPoly`, `isSturmLiouvilleSol_iff_mulVec`, `isEigenvalue_iff_det_eq_zero`, `slPencilPoly_natDegree`, `slPencilPoly_leadingCoeff`, `slPencilPoly_splits`, `card_roots_slPencilPoly`, `mem_roots_slPencilPoly_iff_isEigenvalue`, `exists_eigenvalue_of_pos`, `nonuniform_n2_isEigenvalue` |
| §5.1–5.3 Test Problem, Shooting, Grids, Continuous Spectrum, RK4 | [`Numerical.lean`](Papers/arxiv_2607_15300/Numerical.lean) | `SatisfiesClassicalShooting`, `satisfiesSLDiffEqR_iff_classicalShooting`, `classicalShooting_unique`, `SatisfiesTestDiscrete`, `IsTestPruferCoords`, `SatisfiesTestPruferPhase`, `SatisfiesTestPruferAmp`, `satisfiesTestDiscrete_iff_prufer`, `uniformNodes_strictMono`, `clusteredNodes_last`, `clusteredNodes_strictMono`, `gradedNodes_last`, `gradedNodes_strictMono`, `continuousTestEigenfunction_solves`, `continuousTestEigenfunction_nontrivial`, `continuousTestEigenvalue_eq_sq`, `rk4Step_const_rhs`, `rk4Step_sqrt_lam` |
| Paper umbrella | [`../arxiv-2607.15300.lean`](Papers/arxiv_2607_15300/) | Re-exports `Preliminaries`, `Prufer`, `Spectral`, and `Numerical` |
