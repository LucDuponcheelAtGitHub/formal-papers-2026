# Formalization of `arXiv:2605.30197v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Connection of hypocoercivity and hypocontractivity via the $\theta$-methods*
- **Author(s)**: Anton Arnold, Stefan Egger
- **Copyright**: Copyright © 2026 Anton Arnold, Stefan Egger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.30197 (`arXiv:2605.30197v2`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This directory contains a complete Lean 4 formalization of **all** compiled definitions, lemmas,
theorems, mathematical remarks, and examples in Anton Arnold and Stefan Egger's preprint
`arXiv:2605.30197v2` (*Connection of hypocoercivity and hypocontractivity via the
$\theta$-methods*, `main.tex`). All declarations live in
`namespace Papers.arxiv_2605_30197` and are verified under **standard Lean axioms** with zero
`sorry`s.

Every general operator-theoretic theorem is stated on arbitrary complex Hilbert spaces
`H : Type*` (`[NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]`), without
separability or finite-dimensionality restrictions, and the concrete $2 \times 2$ benchmark
examples in Section 4 are formalized on `EuclideanSpace ℂ (Fin 2)`.

**Contextual conventions**:
- Standard contextual assumptions that the prose places outside theorem boxes are recorded
  explicitly in the Lean signatures: `[Nontrivial H]` and the one-sided limit `t → 0⁺` in
  Theorem 1, `[Nontrivial H]` in Theorem 5(i), `θ = 1 / 2` (from `main.tex:179`) and `τ > 0` in
  Theorem 3, and semi-dissipativity of `-B` in Theorem 5(ii) (as required by Definition 1(ii) for
  `m_{HC}` to be defined).
- Conversely, Theorem 4 (`theorem4_implicit_contractive`) is proved for all `θ > 1 / 2`
  (generalizing the paper's `1 / 2 < θ ≤ 1`), and `spectrum_thetaMethodOp` is proved for all
  `θ : ℝ` and `τ > 0` whenever `1 + θ τ B` is invertible.
- Remark 3 (`main.tex:352–354`) is a qualitative commentary comparing Theorems 4–5 with A-stability
  and maximal $L^p$-regularity in the literature and introduces no new formal claim.

## Module Map

- `Papers/arxiv-2605.30197.lean`: Top-level umbrella importing all four submodules.
- `Papers/arxiv-2605.30197/Defs.lean`: Definitions 1–2 and Möbius definition, discrete
  hypocontractivity Gram operator `dhcGram` and index `HasDHCIndex`, Möbius maps
  `mobiusTheta` / `mobiusThetaOp` (including the scalar contractivity criterion
  `mobiusTheta_norm_lt_one_iff` from Remark 2), $\theta$-method operator `thetaMethodOp`,
  invertibility characterizations for $I + \theta\tau B$, one-step recurrence equivalence, and the
  standing-hypothesis non-vacuity witness.
- `Papers/arxiv-2605.30197/SpectralBridge.lean`: Continuous ODE `(ODE)` existence/uniqueness,
  iterated `(theta1)`/`(theta2)` recurrence, trivial kernel, continuous and discrete spectral
  remarks (§2), Theorem 1 (short-time semigroup asymptotics), Theorem 2 (norm-power
  characterization of the dHC-index), general-$\theta$ spectral mapping `spectrum_thetaMethodOp`,
  Theorem 3 (midpoint rule $\theta = 1/2$ bridge and index equality), Remark 2 (small-$\tau$
  hypocontractivity for $0 \le \theta < 1/2$ without semi-contractivity), and concrete `m = 0` and
  `m = 1` non-vacuity witnesses.
- `Papers/arxiv-2605.30197/ThetaMethods.lean`: Section 3 — Lemma 1, Lemma 2, Lemma 3, Theorem 4
  (`1/2 < θ`, generalizing `1/2 < θ ≤ 1`), Theorem 5 (`0 ≤ θ < 1/2`, including the endpoint norm
  equality `‖thetaMethodOp θ tau0 B‖ = 1` in Theorem 5(i)), and Remark 1 (non-preservation of
  positive HC-index for `θ ≠ 1/2`).
- `Papers/arxiv-2605.30197/Examples.lean`: Section 4 — $2 \times 2$ real matrix spectral norm
  formula and Examples 1 (`m_{HC} = 1`) and 2 (`m_{HC} = 0`) under explicit and implicit Euler.

Supporting paper-independent Hilbert-space operator theory is imported from:
- `PaperLib/Analysis/Semigroups/Hypocoercivity.lean` (`IsSemiDissipative`, `IsHypocoercive`,
  `hcGram`, `HasHCIndex`, spectral abscissa equivalence, energy identity, and existence of finite
  HC-index).
- `PaperLib/Analysis/Semigroups/HypocoercivityShortTime.lean` (short-time propagator norm
  expansion `1 - c t^{2m+1} + o(t^{2m+1})` and exponent uniqueness).

## Source-to-Lean Correspondence

| Source item (`main.tex`, `arXiv:2605.30197v2`) | Lean declaration(s) in `Papers.arxiv_2605_30197` |
| :--- | :--- |
| Eq. `(ODE)` (`108–110`) | `ode_solution_hasDerivAt`, `ode_solution_unique`, `hypocoercive_ker_eq_bot` |
| Eqs. `(theta1)`–`(theta2)` (`113–121`) | `thetaMethodOp`, `thetaMethod_recurrence_iff`, `thetaMethod_iterated_recurrence` |
| Definition 1 (`125–141`) | `ContinuousLinearMap.IsHypocoercive`, `ContinuousLinearMap.IsSemiDissipative`, `ContinuousLinearMap.hcGram`, `ContinuousLinearMap.HasHCIndex` |
| Theorem 1 (`144–150`) | `theorem1_isHypocoercive_iff_shortTime`, `theorem1_shortTime_exponent_eq`, `theorem1_hypocoercive_shortTime` |
| Definition 2 (`153–169`) | `IsContractive`, `IsSemiContractive`, `IsHypocontractive`, `dhcGram`, `HasDHCIndex`, `isUnit_one_add_theta_smul_iff`, `isUnit_one_add_theta_smul_iff_neg`, `isUnit_one_add_theta_smul_zero` |
| Theorem 2 (`172–177`) | `exists_hasDHCIndex_of_isHypocontractive`, `theorem2_hasDHCIndex_iff_of_isSemiContractive`, `theorem2_hasDHCIndex_iff` |
| Theorem 3 (`180–187`) | `theorem3_i_hypocoercive_iff_hypocontractive`, `theorem3_ii_semiDissipative_iff_semiContractive`, `hasHCIndex_iff_hasDHCIndex_half`, `theorem3_iii_exists_eq_index`, `theorem3_iii_eq_of_hasHCIndex` |
| Spectral Remarks (`197`) | `spectral_remark_isHypocoercive_iff`, `spectral_remark_isHypocontractive_iff` |
| Möbius Definition (`204–210`) | `mobiusTheta`, `mobiusThetaOp` |
| Lemma 1 (`214–230`) | `lemma1_semiContractive_iff`, `lemma1_contractive_iff` |
| Lemma 2 (`234–255`) | `lemma2_semiContractive_iff`, `lemma2_semiContractive_iff_of_notMem_spectrum`, `lemma2_contractive_iff`, `lemma2_contractive_iff_of_notMem_spectrum` |
| Lemma 3 (`259–271`) | `lemma3_adjoint_comp_self_coercive` |
| Theorem 4 (`275–280`) | `theorem4_implicit_contractive` |
| Theorem 5 (`282–337`) | `theorem5_i_coercive_step_sizes`, `theorem5_ii_not_semiContractive` |
| Remark 1 (`339–342`) | `remark1_not_preserved_of_ne_half` |
| Remark 2 (`344–350`) | `mobiusTheta_norm_lt_one_iff`, `spectrum_thetaMethodOp`, `remark2_small_step_hypocontractive`, `remark2_small_step_hypocontractive_not_semiContractive` |
| Example 1 (`359–472`) | `norm_toEuclideanCLM_mat2_ofReal`, `example1B`, `example1B_hasHCIndex_one`, `example1B_isHypocoercive`, `example1_explicit_*`, `example1_implicit_*` |
| Example 2 (`476–551`) | `example2B`, `example2B_hasHCIndex_zero`, `example2B_isHypocoercive`, `example2_explicit_*`, `example2_implicit_*` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2605_30197'
```
