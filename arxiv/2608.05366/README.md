# Subexponential Bohnenblust-Hille Inequalities on Finite Cyclic Groups

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Daniel M. Pellegrino and Anselmo Raposo Junior,
*Subexponential Bohnenblust-Hille Inequalities on Finite Cyclic Groups* (`arXiv:2608.05366v2`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Subexponential Bohnenblust-Hille Inequalities on Finite Cyclic Groups*
- **Author(s)**: Daniel M. Pellegrino, Anselmo Raposo Junior
- **Copyright**: Copyright © 2026 Daniel M. Pellegrino, Anselmo Raposo Junior (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.05366v2 (`arXiv:2608.05366v2`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate propositions and lemmas, Theorem A, Remark 5.1 (second-order refinement),
Corollary 1.1, and all interaction-layer Bohr-radius theorems from
`DOC-20260820-WA0036_final_black_no_ref_thanks.tex` are proved
completely inside `namespace Papers.arxiv_2608_05366` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms. All shared
foundational inequalities (complete-graph logarithmic Sobolev inequality and hypercontractivity,
Blei's block mixed-norm inequality, Bernstein/Chebyshev coefficient estimates, Hoeffding's
inequality, and binomial/Stirling bounds) are proved in `PaperLib` under standard Lean axioms.

Non-theorem expository remarks (Remark 3.10 `rem:normalization-audit` and Remark 6.4
following Corollary 6.3 `cor:bohr-complementary-regimes`) and background references are documented
alongside the corresponding Lean definitions and proofs rather than stated as separate theorems.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2608.05366.lean` | Top-level re-export of all paper modules |
| `Papers/arxiv-2608.05366/Defs.lean` | Cyclic group `C_q`, Fourier analysis on `C_q^N`, degree/interaction filtrations, Potts exponent `γ_q`, `c_q = 2√(2γ_q)`, `BH^{deg}_{d,q}`, `BH^{int}_{d,q}`, homogenization `P_f`, `ζ`, and `L_f` |
| `Papers/arxiv-2608.05366/BohrRadius.lean` | Layer cardinality `N_{N,q}^{(d)}`, Bohr radius `R_{N,q}^{(d)}`, Sidon constant `S_{N,q}^{(d)}`, Kahane-Salem-Zygmund bound, two-sided Bohr bounds, and asymptotics |
| `Papers/arxiv-2608.05366/Orbits.lean` | Ordered indices `Ind(A)`, representatives `Ind_↑(A)`, orbit sizes, coefficient normalization, orbit-ratio bound, mixed evaluation identity, and Blei reduction |
| `Papers/arxiv-2608.05366/PottsAndPolarization.lean` | Potts hypercontractivity (`prop:Potts-body`), low-interaction `L_p`--`L_2` bounds, Bernstein coefficient bound, `q`-ary mixed polarization, and polarization identity |
| `Papers/arxiv-2608.05366/BlockRecurrence.lean` | Conditional one-block estimate (`one_block_estimate_of_bddAbove`) and conditional exact recurrence |
| `Papers/arxiv-2608.05366/CoarseBounds.lean` | `BH^{int}_{1,q} ≤ 1 + 2π(q - 1)`, endpoint `L_1`--`L_2` bound, unconditional `BddAbove`, coarse bound `log BH^{int}_{r,q} = O_q(r)`, unconditional one-block estimate (`lem:one-block-estimate`), and unconditional exact recurrence (`prop:exact-recursion`) |
| `Papers/arxiv-2608.05366/MainResults.lean` | Balanced splitting (`lem:balanced-splitting`), Theorem A (`subexponential_bh_int`), Remark 5.1 (`second_order_refinement`), Corollary 1.1 (`subexponential_bh_deg`), and unconditional Bohr-radius theorems |

## Main Results

| Source Label | Lean Declaration | Summary |
|:--- |:--- |:--- |
| `thm:main` | `subexponential_bh_int` | `BH^{int}_{d,q} ≤ exp (c_q √(d log d) + O_q(√(d / log d) log log d))` |
| `rem:second-order-refinement` | `second_order_refinement` | `BH^{int}_{d,q} ≤ exp (c_q √(d log d) + (c_q / 2) √(d / log d) log log d + O_q(√(d / log d)))` |
| `cor:total-degree` | `subexponential_bh_deg` | Same subexponential bound for `BH^{deg}_{d,q}` and `log BH^{deg}_{d,q} / d → 0` |
| `prop:Potts-body` | `potts_hypercontractivity` | `‖T_ρ^{⊗ N} f‖_2 ≤ ‖f‖_p` for `1 < p ≤ 2` and `0 ≤ ρ ≤ (p - 1)^{γ_q}` |
| `cor:low-support-Lp-L2` | `low_interaction_lp_l2` | `‖f‖_2 ≤ (p - 1)^{-γ_q k} ‖f‖_p` for `f ∈ V_{≤ k}(C_q^N)` |
| `lem:blei-reduction-recurrence` | `blei_reduction_recurrence` | `‖f̂‖_{ℓ^{p_d}} ≤ (∏_{\|S\|=m} Q_S)^{1 / choose d m}` |
| `lem:Bernstein-coefficient-estimate` | `bernstein_coeff_estimate` | Bernstein-basis coefficient bound in terms of supremum on `[0, 1]` |
| `lem:qary-mixed-polarization` | `qary_mixed_polarization` | `‖L_f(ζ(x)^m, ζ(y)^{d-m})‖ ≤ A_{d,m} ‖f‖_∞` |
| `lem:qary-combinatorial-identity` | `qary_combinatorial_identity` | `A_{d,m} = choose (2d) (2m) / choose d m` |
| `lem:symmetric-coeff` | `symmMultilinearForm_eq_sum_orbitConstantCoeff` | Coefficient of `L_f` at `i ∈ Ind([d])` equals `ã_i / \|[i]\|` |
| `lem:mixed-evaluation` | `mixed_evaluation_identity` | Expansion of `L_f(ζ(x)^m, ζ(y)^{d-m})` in two-block coefficients |
| `lem:one-block-estimate` | `one_block_estimate` | Block bound `Q_S ≤ choose d m ((m+1)/(m-1))^{γ_q (d-m)} BH^{int}_{m,q} A_{d,m} ‖f‖_∞` |
| `prop:exact-recursion` | `exact_recursion` | `BH^{int}_{d,q} ≤ BH^{int}_{m,q} ((m+1)/(m-1))^{γ_q (d-m)} choose (2d) (2m)` |
| `lem:interaction-one` | `interaction_one_bound` | `BH^{int}_{1,q} ≤ 1 + 2π(q - 1)` |
| `lem:endpoint-L1-L2` | `endpoint_l1_l2` | `‖g‖_2 ≤ 2^{3 γ_q k} ‖g‖_1` for `g ∈ V_{≤ k}(C_q^N)` |
| `prop:coarse-bound` | `coarse_exponential_bound` | Coarse exponential bound and `log BH^{int}_{r,q} = O_q(r)` |
| `lem:balanced-splitting` | `balanced_splitting` | Asymptotics for `m_d = ⌊√(2γ_q d / log d)⌋` |
| `lem:layer-KSZ` | `layer_kahane_salem_zygmund` | Random-sign bound on `‖∑_{\|\mathrm{supp}(\alpha)\|=d} ε_α x^α‖_∞` |
| `thm:bohr-radius` | `interaction_bohr_radius_bounds_uncond`, `interaction_bohr_radius_asymptotic_uncond` | Two-sided Bohr bounds and `R_{N,q}^{(d)} = (1 + o(1)) N^{1/(2d)} √(d / (e(q-1)N))` |
| `cor:bohr-complementary-regimes`, `eq:bohr-critical-scale` | `bohr_complementary_regimes_uncond`, `bohr_critical_scale_uncond` | Specialized Bohr asymptotics for `log N = o(d)`, `d ~ τ log N`, and `d ~ log N` |

## Verification

Verified on `HEAD` with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2608_05366'
lake exe axioms --module 'Papers.arxiv_2608_05366'
```
