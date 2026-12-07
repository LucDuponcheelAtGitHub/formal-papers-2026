# A Counterexample to Haagerup's Problem on Subadditive Weights (`arXiv:2608.23896v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Ikhan Choi and Sunghyeon Jo**, *"A counterexample to Haagerup's problem on subadditive weights"*, `arXiv:2608.23896v1` (`arXiv:2608.23896v1`, 2026).

## Source & Attribution

- **Title**: *A counterexample to Haagerup's problem on subadditive weights*
- **Author(s)**: Ikhan Choi, Sunghyeon Jo
- **Copyright**: Copyright © 2026 Ikhan Choi, Sunghyeon Jo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.23896 (`arXiv:2608.23896v1`, version `arXiv:2608.23896v1`); arXiv math.OA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, construction, intermediate proof step, and theorem in `hfp.tex` (`arXiv:2608.23896v1`) is formalized and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no unproved conditional hypotheses.

Concrete von Neumann algebras and their ultraweak ($\sigma$-weak) topology are modeled on `VonNeumannAlgebra H` (`Mathlib.Analysis.VonNeumannAlgebra.Basic`), `VonNeumannAlgebra.Ultraweak` (`PaperLib.Analysis.VonNeumannAlgebra.NormalTraceTomita`), and the general theory of subadditive weights, Vigier's monotone net convergence theorem, and unitary conjugation in `PaperLib.Analysis.VonNeumannAlgebra.Weights`.

## Module Map

- `Papers/arxiv_2608_23896.lean`: Top-level umbrella module re-exporting all paper modules.
- `Papers/arxiv_2608_23896/Operators.lean`: Defines the model separable Hilbert space `H₀ = lp (fun _ : ℕ ↦ ℂ) 2`, its standard orthonormal basis `basisVec`, the rank-one operators `qGen n` (with `(1 / 2 : ℂ) • qGen n` a star projection for `n ≥ 1`), the positive bounded linear map `qSeriesCLM : lp (fun _ : ℕ ↦ ℂ) 1 →L[ℂ] (H₀ →L[ℂ] H₀)`, the tail projection `projTail` onto $\ell^2(\mathbb{N}_{\ge 1})$ and diagonal compression formula `inner_projTail_qSeriesCLM_projTail_basisVec`, and the test vectors `etaVec` with tail identity `re_inner_qSeriesCLM_etaVec` and decay `tendsto_re_inner_qSeriesCLM_etaVec` (`hfp.tex`, Section 2, lines 52–63).
- `Papers/arxiv_2608_23896/Counterexample.lean`:
  - `sigmaWeaklyLSC_preservesDirectedSuprema` and `sigmaWeaklyLSC_preservesDirectedSuprema_net`: every $\sigma$-weakly lower semi-continuous subadditive weight on a concrete von Neumann algebra preserves directed suprema (`hfp.tex`, Section 1, lines 36–37).
  - `choiJoWeight` and `isSubadditiveWeight_choiJoWeight`: the subadditive weight $\varphi(x) = \inf\{\|a\|_1 : x \le q_a,\ a \in \ell^1(\mathbb{N})^+\}$ on $\mathcal{B}(H_0) = (\top : \mathrm{VonNeumannAlgebra}\ H_0)$ (`hfp.tex`, Section 2, lines 55–57).
  - `exists_weakStar_c0_subnet_of_norm_le`, `tendsto_ultraweak_projTail_qSeriesCLM`, `tendsto_re_inner_xiSeq`, and `preservesDirectedSuprema_choiJoWeight`: Kelley weak$^*$ ($c_0(\mathbb{N})^*$) subnet extraction on bounded positive $\ell^1(\mathbb{N})$ balls, ultraweak convergence of diagonal compressions $p q_{a_j} p \to p q_a p$, quadratic-form approximation along $\xi_n = \xi - \eta_n$, and preservation of directed suprema (`hfp.tex`, Section 2, lines 64–73).
  - `tendsto_ultraweak_qGen_one_sub_projTail`, `choiJoWeight_qGen_eq_one`, `choiJoWeight_one_sub_projTail`, and `not_isSigmaWeaklyLowerSemicontinuous_choiJoWeight`: $\sigma$-weak convergence $q_{n+1} \to 1 - p$ with $\varphi(q_{n+1}) = 1$ and $\varphi(1 - p) = \infty$, refuting $\sigma$-weak lower semi-continuity (`hfp.tex`, Section 2, lines 75–78).
  - `separableSpace_H₀`, `not_finiteDimensional_H₀`, `choiJoWeight_counterexample`, and `exists_subadditiveWeight_preservesDirectedSuprema_not_sigmaWeaklyLSC`: intended-domain non-vacuity on `H₀` and the main theorem on $\mathcal{B}(H)$ for any separable infinite-dimensional complex Hilbert space `H` (`hfp.tex`, Section 2, lines 48–50).
- `## Formalization Notes`: Formalization formalization notes (`None.`).
