# Arithmetic Partial Differential Operators on Ramified Extensions of $\mathbf{Z}_p$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Marshall Donn, Lance Edward Miller, and William D. Taylor**, *Arithmetic partial differential operators on ramified extensions of $\mathbf{Z}_p$*, `arXiv:2608.19612v1` (`arXiv:2608.19612v1`, 2026-08-20).

## Formalization Notes

Source: Marshall Donn, Lance Edward Miller, and William D. Taylor, *Arithmetic partial differential operators on ramified extensions of $\mathbf{Z}_p$*, `arXiv:2608.19612v1` (`arXiv:2608.19612v1`, 2026-08-20), compiled file `AnalyticPDE_arXiv.tex`.

All numbered theorems, lemmas, definitions, remarks, and examples in the paper hold as stated. Below we record one minor step-level note in the proof of Theorem 4.4.

### 1. Norm Equality for Rectangular Full-Rank Linear Systems (Section 4, Proof of Theorem 4.4, lines 566 and 571–572)

- **Source location**: `AnalyticPDE_arXiv.tex`, Section 4, proof of Theorem 4.4, lines 566 and 571–572 (with "full rank" defined on line 417).
- **Source statement**: On line 417, a (generally non-square) matrix over $A_\pi$ is called *full rank* if it admits a maximal minor with unit determinant. On line 566, the proof states:
  > *"We use the fact that if $M$ is a matrix over $A_\pi$ of full rank and $\mathbf{x}$, $\mathbf{y}$ are vectors with entries in $A_\pi$, and $M\mathbf{x}=\mathbf{y}$, then $|\mathbf{x}|_\pi = |\mathbf{y}|_\pi$."*
  This identity is then applied on lines 571–572 to $W (s_{\beta,\gamma})_{\beta \in \mathfrak{B}} = (S_{a,\gamma})_{a \in \mathcal{A}}$ and $(L_{a,\ell,\gamma})_{\ell,\gamma} (S_{a,\gamma})_\gamma = (d_{a,\ell} - C_{a,\ell}^{k-1})_\ell$.
- **Mathematical observation**: When $M$ has strictly more columns than rows (for example, $W$ is $p^r \times p^{\#\mathbb{M}_n^{r-1}}$, which has $p^2 < p^3$ columns already for $n = 2, r = 2$), $\ker(M)$ is nontrivial over $A_\pi$. For any nonzero $\mathbf{z} \in \ker(M)$, $M \mathbf{z} = \mathbf{0}$ satisfies $|\mathbf{z}|_\pi > 0 = |M \mathbf{z}|_\pi$, so $|\mathbf{x}|_\pi = |\mathbf{y}|_\pi$ does not hold for *every* solution $\mathbf{x}$ of $M \mathbf{x} = \mathbf{y}$.
- **Compiling counterexamples**:
  - `Papers.arxiv_2608_19612.exists_hasUnitMaximalMinor_mulVec_eq_zero_ne_zero` (`ConstantLiftMatrix.lean`): exhibits a $1 \times 2$ full-rank matrix $M$ over $\mathcal{O}_L$ and a vector $\mathbf{x}$ of norm $1$ with $M \mathbf{x} = \mathbf{0}$.
  - `Papers.arxiv_2608_19612.exists_nonzero_ker_WMatrix_two_two` (`ConstantLiftMatrix.lean`) and `Papers.arxiv_2608_19612.triadic_WMatrix_norm_counterexample` (`MainEquivalence.lean`): for the paper's actual interpolation matrix $W$ at $n = 2, r = 2$ (instantiated concretely on $L = \mathbf{Q}_3(\sqrt{3})$, $\pi = \sqrt{3}$, $A_\pi = \mathbf{Z}_3[\sqrt{3}]$ with a constant-lift ball cover $\mathcal{A}$), $W$ has a unit maximal minor (`HasUnitMaximalMinor`), yet admits a nonzero vector $\mathbf{x} \in \mathcal{O}_L^{\mathfrak{B}}$ with $W \mathbf{x} = \mathbf{0}$ and $\max_\beta |x_\beta|_\pi > 0 = \max_a |(W \mathbf{x})_a|_\pi$.
- **Resolution in Lean**: Selecting $\mathbf{x}$ specifically via the right inverse associated with the unit maximal minor — inverting the invertible maximal square submatrix and setting all remaining coordinates to $0$ (`Papers.arxiv_2608_19612.unitMinorSolve`) — produces a canonical solution of $M \mathbf{x} = \mathbf{y}$ that *does* satisfy exact supremum norm equality $|\mathbf{x}|_\pi = |\mathbf{y}|_\pi$ (`Papers.arxiv_2608_19612.sup_integerNorm_unitMinorSolve_eq`) and upper-bound preservation (`Papers.arxiv_2608_19612.integerNorm_unitMinorSolve_le`). Using `unitMinorSolve` at lines 560–561 and 571–572 establishes the inductive bound $|s_{\beta,\gamma}|_\pi \le t_k$, leaving the statement of Theorem 4.4 (`thm_gutsofproof`) and Theorem 4.1 (`thm_analtopado`) unchanged.

## Source & Attribution

- **Title**: *Arithmetic partial differential operators on ramified extensions of $\mathbf{Z}_p$*
- **Author(s)**: Marshall Donn, Lance Edward Miller, William D. Taylor
- **Copyright**: Copyright © 2026 Marshall Donn, Lance Edward Miller, William D. Taylor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.19612 (`arXiv:2608.19612v1`, version `arXiv:2608.19612v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, remark, example, lemma, and theorem in `AnalyticPDE_arXiv.tex` is formalized in `namespace Papers.arxiv_2608_19612` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms, and zero unproved conjecture hypotheses.

The main theorems are proved over the ring of integers $\mathcal{O}_L$ of any totally ramified nonarchimedean local-field extension $L / \mathbf{Q}_p$ (`TauCeti.IsTotallyRamified ℚ_[p] L`) with uniformizer $\pi \in \mathcal{O}_L$ (`Irreducible π`), and specialized explicitly in `MainEquivalence.lean` (`eisenstein_generator_properties`, `thm_main_iff_of_eisenstein_galois`) to Galois extensions $L = \mathbf{Q}_p(\pi)$ generated by a root $\pi$ of an Eisenstein polynomial $f \in \mathcal{O}_{\mathbf{Q}_p}[X]$ (`f.IsEisensteinAt 𝓂[ℚ_[p]]`), where $\mathcal{O}_L = \mathbf{Z}_p[\pi]$.

## Module Map

All declarations reside in `namespace Papers.arxiv_2608_19612` and are exported via `Papers/arxiv_2608_19612.lean`:

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2608_19612/WordMonoid.lean` | Words `Word n` ($\mathbb{M}_n \simeq \mathrm{FreeMonoid}(\mathrm{Fin}\,n)$), subword relation `IsSubword` ($\nu \le \mu$), bounded-length sets `wordsLe` ($\mathbb{M}_n^r$), `wordsEq` ($\mathbb{M}_n^{=r}$), `wordsLt`, `subwords` ($\mathcal{P}_\mu$), and multi-index families `JSet` ($J_\mu$), `BetaSet` ($\mathfrak{B}$), `BetaAxisSet` ($B$), `GammaBoundSet`, `GammaEqSet`, `extendMultiIndex`. |
| `Papers/arxiv_2608_19612/NormedIntegers.lean` | Normalized ultrametric norm `integerNorm` on $\mathcal{O}_L$, unit-radius Tate subring `RestrictedIntSeries σ L` wrapping `MvPowerSeries.IsRestricted.subring`, evaluation `evalRestrictedIntSeries`, analytic substitution `substRestrictedIntSeries`, ball translation `translateRestrictedIntSeries`, renaming `restrictedIntSeriesRename`, and $\pi^k$-divisibility summability criteria. |
| `Papers/arxiv_2608_19612/PiDerivation.lean` | Section 2 $\pi$-Frobenius lifts `PiFrobeniusLift`, $\pi$-derivations `piDelta` ($\delta(x) = (\phi(x)-x^p)/\pi$), partial $\delta_\pi$-structures `PiDeltaStructure`, word operators `wordPhi` ($\phi_\mu$) and `wordDelta` ($\delta_\mu$), evaluation homomorphisms `deltaEval` ($\Delta_E$), `phiEval` ($\Phi_E$), `phiBallEval` ($\Phi_E^{\oplus \mathcal{A}}$), Definition 2.1 (`IsPartialDiffOp`, `IsAnalyticAt`, `IsAnalyticLevel`), ball-center invariance, Remark 2.2, Legendre and commutator examples, Remark 2.5 (`phi_comp_phi_congr_mod_pi_sq`, `exists_mvPolynomial_wordDelta`), and Section 4 quotient map `cE` ($\mathcal{E}$). |
| `Papers/arxiv_2608_19612/OperatorToAnalytic.lean` | Section 3 constructive Taylor coefficients `cCoeff` ($c_a(j,\mu) \in \mathcal{O}_L$), Theorem 3.4 (`lma1`) expansion, $\pi$-adic norm estimates, and unit characterization, Example 3.1 (`wordDelta_singleton_add_pow_mul`, `wordDelta_pair_add_pow_mul`), algebra endomorphism `tauHom` ($\tau_a$), and Theorem 3.3 (`thm_PADOtoAnal`, `isAnalyticLevel_of_isPartialDiffOp`). |
| `Papers/arxiv_2608_19612/ConstantLiftMatrix.lean` | Section 4 ball-cover cardinality (`IsBallCover.natCard_eq_pow`), Lemma 4.2 (`exists_isBallCover_iterate_piDelta_eq_zero`), iterated residue jet map `nablaIter` ($\overline{\nabla}_i^r$) and surjectivity (`nablaIter_ballCover_surjective`), Lemma 4.3 (`hasUnitMaximalMinor_WMatrix`), unit-minor right-inverse solver `unitMinorSolve` (`sup_integerNorm_unitMinorSolve_eq`), and rectangular kernel counterexamples. |
| `Papers/arxiv_2608_19612/AnalyticToOperator.lean` | Section 4 ballwise map `cN` ($\mathcal{N}$), diagram commutativity (`phiBallEval_cN`), graded vanishing/divisibility (`VanishesLt`, `IsGradedDivisible`), linear-part transition matrix `LMatrix` ($L_a$) and unit maximal minor (`hasUnitMaximalMinor_LMatrix`), Theorem 4.4 (`thm_gutsofproof`, `thm_gutsofproof_of_wordsLe`), and Theorem 4.1 (`thm_analtopado_at`, `thm_analtopado`). |
| `Papers/arxiv_2608_19612/MainEquivalence.lean` | Section 1 Buium–Ralph–Simanca equivalence on $\mathcal{O}_{\mathbf{Q}_p}$ and $\mathbf{Z}_p$ (`thm_BRS11`, `thm_BRS11_padicInt`) and Remark 2.2(1) recovery equivalences, main equivalences (`thm_main_iff_at`, `thm_main_iff`, `thm_intro`), Eisenstein Galois specialization (`eisenstein_generator_properties`, `thm_main_iff_of_eisenstein_galois`), Section 2 operator conclusions (`padicLegendre_isPartialDiffOp`, `padicIntLegendre_isPadicDiffOp`, `commutatorFn_isPartialDiffOp`), and concrete ramified non-commuting witnesses on $\mathbf{Q}_3(\sqrt{3})$ (`triadic_satisfies_main_hypotheses`, `triadic_WMatrix_norm_counterexample`). |

## Source-to-Lean Correspondence

| Paper Item (`AnalyticPDE_arXiv.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 1, Theorem (Buium–Ralph–Simanca, lines 138–140) | `thm_BRS11_padicInt`, `thm_BRS11` |
| Section 1, Main Theorem (lines 167–169) | `thm_intro`, `thm_main_iff`, `thm_main_iff_at`, `thm_main_iff_of_eisenstein_galois` |
| Section 2, Eisenstein Galois setup & $\pi$-derivations (lines 180–194) | `eisenstein_generator_properties`, `PiFrobeniusLift`, `PiFrobeniusLift.ofAlgEquiv`, `piDelta`, `piDelta_one`, `piDelta_add`, `piDelta_mul`, `PiDeltaStructure` |
| Section 2, Definition 2.1 (`\label{dff1}`, lines 214–219) | `IsPartialDiffOp`, `IsAnalyticAt`, `IsAnalyticLevel` |
| Section 2, Ball-center invariance & $\Phi_E^{\oplus \mathcal{A}}$ (lines 221–232) | `IsAnalyticAt.of_mem_ball`, `IsBallCover`, `phiBallEval`, `isAnalyticLevel_iff_mem_range_phiBallEval` |
| Section 2, Remark 2.2 (`\label{rmk:basicob}`, lines 237–243) | `subsingleton_piFrobeniusLift_padic`, `isPadicDiffOp_iff_isPartialDiffOp`, `isPadicAnalyticLevel_iff_isAnalyticLevel`, `IsPartialDiffOp.add`, `IsPartialDiffOp.mul`, `IsAnalyticLevel.mono`, `forall_ge_isAnalyticLevel_iff` |
| Section 2, Example 2.3 (Legendre symbol, lines 246–248) | `padicLegendre`, `padicLegendre_isAnalyticLevel_one`, `padicLegendre_isPartialDiffOp`, `padicIntLegendre_isPadicDiffOp`, `padicIntLegendre_isPadicAnalyticLevel` |
| Section 2, Example 2.4 (Non-commuting series, lines 250–252) | `commutatorSeries`, `commutatorFn`, `commutatorFn_isAnalyticAt_zero`, `commutatorFn_isAnalyticLevel`, `commutatorFn_isPartialDiffOp` |
| Section 2, Remark 2.5 (`\label{rmk:expansion}`, lines 254–257) | `phi_comp_phi_congr_mod_pi_sq`, `wordPhi_pair_congr_mod_pi_sq`, `exists_mvPolynomial_wordDelta` |
| Section 3, Example 3.1 (`\label{xmp:n=2}`, lines 268–280) | `wordDelta_singleton_add_pow_mul`, `wordDelta_pair_add_pow_mul` |
| Section 3, Definition 3.2 (lines 293–301) | `subwords`, `jConst`, `jInd`, `JSet`, `jConst_mem_JSet` |
| Section 3, Theorem 3.3 (`\label{thm:PADOtoAnal}`, lines 308–309) | `tauHom`, `thm_PADOtoAnal`, `isAnalyticLevel_of_isPartialDiffOp` |
| Section 3, Theorem 3.4 (`\label{lma1}`, lines 327–334) | `cCoeff`, `lma1`, `wordDelta_add_pow_mul_eq`, `isUnit_cCoeff_iff` |
| Section 4, Theorem 4.1 (`\label{thm:analtopado}`, lines 376–377) | `thm_analtopado`, `thm_analtopado_at` |
| Section 4, Lemma 4.2 (`\label{lem:ODE}`, lines 408–409) | `exists_isBallCover_iterate_piDelta_eq_zero_of_one_le`, `exists_isBallCover_iterate_piDelta_eq_zero` |
| Section 4, Lemma 4.3 (`\label{lem:W}`, lines 420–421) | `WMatrix`, `HasUnitMaximalMinor`, `hasUnitMaximalMinor_WMatrix` |
| Section 4, Quotient $\mathcal{E}$, map $\mathcal{N}$ & diagram (lines 435–457) | `wordEquiv`, `IsWordRepSet`, `cE`, `phiEval_comp_cE`, `cN`, `phiBallEval_cN`, `isAnalyticLevel_iff_mem_range_phiBallEval_rep` |
| Section 4, Theorem 4.4 (`\label{thm:gutsofproof}`, lines 459–460) | `thm_gutsofproof_of_wordsLe`, `thm_gutsofproof`, `hasUnitMaximalMinor_LMatrix` |

## Non-Vacuity & Formalization Notes

- **Concrete ramified witness**: `triadic_satisfies_main_hypotheses` (`MainEquivalence.lean`) instantiates the entire setup on the ramified Galois extension $\mathbf{Q}_3(\sqrt{3}) / \mathbf{Q}_3$ (`TauCeti.TriadicSqrtThree`, Eisenstein polynomial $X^2 - 3$, $\pi = \sqrt{3}$, $A_\pi = \mathbf{Z}_3[\sqrt{3}]$, $n = 2$, $r = 2$) with $\phi_0 = \mathrm{id}$ and $\phi_1(\sqrt{3}) = -\sqrt{3}$, verifying $\delta_0(\delta_1(\sqrt{3})) = 20\sqrt{3} \neq 2\sqrt{3} = \delta_1(\delta_0(\sqrt{3}))$ (`triadic_wordDelta_noncomm`) alongside joint satisfiability of all hypotheses and conclusions of Theorem 4.4 and Theorem 1.2.
- **Formalization notes**: See `## Formalization Notes` for a note on rectangular full-rank matrices and ultrametric norm equality in the proof of Theorem 4.4 (`AnalyticPDE_arXiv.tex`, lines 566 and 571–572).
