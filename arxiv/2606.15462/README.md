# Formalization of `arXiv:2606.15462`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Alex Shvets, *A full $p^{4r}$ supercongruence tower for a level-three symmetric-cube hypergeometric sequence* (`arXiv:2606.15462`).

## Source & Attribution

- **Title**: *A full $p^{4r}$ supercongruence tower for a level-three symmetric-cube hypergeometric sequence*
- **Author(s)**: Alex Shvets
- **Copyright**: Copyright © 2026 Alex Shvets (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.15462 (`arXiv:2606.15462v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, and main theorems of `arXiv:2606.15462` are formalized in Lean 4.

## Module Structure

- [`Papers/arxiv-2606.15462.lean`](Papers/arxiv_2606_15462/) — Umbrella re-export module.
- [`Defs.lean`](Papers/arxiv_2606_15462/Defs.lean) — Hypergeometric cube coefficients `A_n, B_n`, quadratic character `χ₃`, eta quotients `t, Θ, b, H`, differential/Cartier/Verschiebung operators, `p`-adic congruence relation in `ℤ_{(p)}((q))`, determinant-normalized slash action, Fricke matrix `W₃`, space `M₅^!(Γ₀(3), χ₃)`, and prime-power Hecke operators `T_{p^a}`.
- [`HypergeomGrowth.lean`](Papers/arxiv_2606_15462/HypergeomGrowth.lean) — Initial coefficients `A_0, …, A_5`, two-term recurrence, and growth bound `|B_k| ≤ (k + 1)^2 27^k`.
- [`FrickeIdentities.lean`](Papers/arxiv_2606_15462/FrickeIdentities.lean) — `Γ₀(3)` modularity and Fricke identities (`prop:fricke-C`).
- [`CuspLaurent.lean`](Papers/arxiv_2606_15462/CuspLaurent.lean) — Periodicity, boundedness at `∞`, and convergent Laurent `q`-expansions for `t`, `Θ`, `D t`, `1/t`, `1/Θ`, and `C`.
- [`CuspForms.lean`](Papers/arxiv_2606_15462/CuspForms.lean) — Weakly holomorphic forms `C`, `t C`, and `C / t^j` in `M₅^!(Γ₀(3), χ₃)`, vanishing orders at the cusp `0` (`prop:fricke-C`), and `ℤ`-integrality of `q`-expansions.
- [`ModularParamODE.lean`](Papers/arxiv_2606_15462/ModularParamODE.lean) — Logarithmic derivative `D t / t = u`, Newman eta quotients, Ramanujan `E_2` ODEs, and the hypergeometric ODE for `₂F₁(1/3, 1/3; 1; -27 X)`.
- [`ModularParam.lean`](Papers/arxiv_2606_15462/ModularParam.lean) — Weight-six Sturm-bound Ramanujan relations and the formal and analytic modular parametrization `∑ B_n t^n = Θ` (`prop:modparam`).
- [`EisensteinLagrange.lean`](Papers/arxiv_2606_15462/EisensteinLagrange.lean) — Eisenstein series identification `C = 3 E_{5, χ₀, χ₃}` (`prop:C-eis`), Lagrange–Buermann formula `B_m = CT_q(C(q)/t(q)^m)` (`prop:LB`), integrality `B_m, A_m ∈ ℤ` (`cor:integrality`), and the elementary Eisenstein coefficient tower (`rem:eis-tower`).
- [`CuspExpansion.lean`](Papers/arxiv_2606_15462/CuspExpansion.lean) — Identification `t C = E_{5, χ₃, χ₀}` and basis theorem `M₅(Γ₀(3), χ₃) = Span{C, t C}` (`prop:weight5basis`).
- [`PoleLowering.lean`](Papers/arxiv_2606_15462/PoleLowering.lean) — Cusp-adapted pole-lowering expansion and `ℤ_{(p)}`-integrality (`prop:polelowering`).
- [`HeckeOperators.lean`](Papers/arxiv_2606_15462/HeckeOperators.lean) — Prime-power Hecke `q`-expansion (`prop:hecke-prime-power`), order estimate (`lem:order-estimate`), congruence preservation, and `Γ₀(3)` equivariance.
- [`HeckeModular.lean`](Papers/arxiv_2606_15462/HeckeModular.lean) — Prime-power Hecke operators on `M₅^!(Γ₀(3), χ₃)`, Fricke–Hecke intertwining (`prop:fricke-hecke`), and preservation of holomorphy at cusp `0` (`lem:hecke-cusp0`).
- [`Tower.lean`](Papers/arxiv_2606_15462/Tower.lean) — Sparse Cartier defect `ℱ_{m,s}`, modular Hecke lift `𝒢_{m,s}` (`lem:sparse-pole`, `lem:G-F-comparison`, `lem:G-cusps`), sparse Cartier tower (`thm:sparse-tower`), and full `p^{4r}` supercongruence tower (`thm:main`, `thm:main-intro`).

## Source-to-Lean Correspondence

| Paper Reference | Description | Main Lean Declaration(s) |
| :--- | :--- | :--- |
| Sec. 1, `thm:main-intro` | Full `p^{4r}` supercongruence tower | `hypergeomCubeCoeff_zmodEq_tower`, `hypergeomCubeCoeff_congr_tower` |
| Sec. 2, `prop:modparam` | Modular parametrization `∑ B_n t^n = Θ` | `prop_modparam_powerSeries`, `prop_modparam_analytic` |
| Sec. 2, `prop:C-eis` | Eisenstein identity `C = 3 E_{5, χ₀, χ₃}` | `formC_eq_three_mul_eisenstein5Chi0Chi3`, `cLaurent_eq_cSeries` |
| Sec. 3, `prop:LB` | Lagrange–Buermann `B_m = CT_q(C/t^m)` | `lagrange_buermann_coeff` |
| Sec. 3, `cor:integrality` | Integrality `B_m, A_m ∈ ℤ` | `altHypergeomCubeCoeff_isInt`, `hypergeomCubeCoeff_isInt` |
| Sec. 3, `rem:eis-tower` | Elementary Eisenstein tower | `eisensteinCoeff_congr_tower` |
| Sec. 4, `prop:fricke-C` | Fricke identities & cusp `0` orders | `hauptmodulT_fricke`, `weightThreeTheta_fricke`, `logDeriv_hauptmodulT_fricke`, `formC_fricke`, `t_mul_formC_fricke`, `ordZero_formCMF`, `ordZero_tMulFormCMF`, `ordZero_formCDivTPowMF` |
| Sec. 4, `prop:weight5basis` | Weight-five basis `M₅(Γ₀(3), χ₃) = Span{C, t C}` | `tMulFormCMF_eq_eisenstein5Chi3Chi0`, `holomorphic_mem_span_formC_tMulFormC`, `linearIndependent_formC_tMulFormC` |
| Sec. 4, `prop:polelowering` | Pole-lowering expansion over `ℂ` and `ℤ_{(p)}` | `poleLoweringExpansion`, `poleLoweringExpansion_pAdic` |
| Sec. 5, `prop:hecke-prime-power` | Prime-power Hecke `q`-expansion formula | `heckePrimePowerMF_qExpansionInfty`, `heckePrimePowerLaurent_succ_succ` |
| Sec. 5, `lem:hecke-cusp0` | Holomorphy at cusp `0` under `T_{p^a}` | `heckePrimePowerMF_isHolomorphicAtZero` |
| Sec. 5, `prop:fricke-hecke` | Fricke–Hecke intertwining `T_{p^a} W₃ = χ₃(p)^a W₃ T_{p^a}` | `heckePrimePower_fricke`, `heckePrime_fricke` |
| Sec. 5, `lem:order-estimate` | Order estimate `ord_∞(T_{p^a} g) ≥ ⌈N / p^a⌉` | `heckePrimePowerLaurent_order_estimate`, `heckePrimePowerLaurent_order_estimate_ceil` |
| Sec. 6, `lem:sparse-pole` | Pole order `ℱ_{m,s} = O(q^{-m+1})` | `sparseDefect_pole_order` |
| Sec. 6, `lem:G-F-comparison` | Comparison `𝒢_{m,s} ≡ ℱ_{m,s} (mod p^{4(s+1)})` | `heckeLiftQ_congr_sparseDefect`, `heckeLiftQ_zero_congr_sparseDefect` |
| Sec. 6, `lem:G-cusps` | Modularity and holomorphy at cusp `0` for `𝒢_{m,s}` | `heckeLiftMF`, `heckeLiftMF_isHolomorphicAtZero` |
| Sec. 7, `thm:sparse-tower` | Sparse Cartier tower `ℱ_{m,s} ≡ 0 (mod p^{4(s+1)})` | `sparseDefect_congr_zero` |
| Sec. 7, `thm:main` | Full `p^{4r}` supercongruence tower | `altHypergeomCubeCoeff_zmodEq_tower`, `hypergeomCubeCoeff_zmodEq_tower`, `hypergeomCubeCoeff_congr_tower` |

## Formalization Notes

Source: Alex Shvets, *A full $p^{4r}$ supercongruence tower for a level-three symmetric-cube hypergeometric sequence*, `arXiv:2606.15462` (`a395287_full_p4r_tower_arxiv_v1_3.tex`).
