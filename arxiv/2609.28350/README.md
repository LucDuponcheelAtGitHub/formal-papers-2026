# Formalization of *On the monomials of Poincaré series of negative index*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Divyanshu Kala,
*On the monomials of Poincaré series of negative index* (`arXiv:2609.28350v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope and Verification Summary

Every theorem, lemma, corollary, remark, and supporting analytic ingredient in the compiled source
of `arXiv:2609.28350v1`—including Rankin's unit-arc zero localization via the level-one valence
formula, the Kala–Saha cosine decomposition and explicit $0.359$ tail bound on $[\pi/2, 2\pi/3]$,
Weyl equidistribution and exact $93\%$ asymptotic density of admissible negative indices, the
baseline-zero bounds and construction of $\lambda_{l,m}$, the displacement bounds for
$\tilde\alpha_{k,m}^{(1)}$ and $\tilde\alpha_{k,m}^{(2)}$, all four ordering corollaries, the
distinct-zero separation theorem, the pole-order non-factorizability observation from the Abstract,
and Theorem 1—is formalized without `sorry` and solely under standard Lean axioms.

A minor repairable denominator typo in Lemma 9 is documented with a
machine-checked counterexample and amended theorem in `## Formalization Notes`.

## Module Map

### Supporting `PaperLib` Modules

- `PaperLib/NumberTheory/PoincareSeries/Basic.lean`: Level-one Poincaré series $G_k(z, m)$,
  absolute convergence for $k \ge 3$, holomorphy, $\mathrm{SL}(2, \mathbb{Z})$ slash invariance,
  cusp asymptotics, and the holomorphic product $\Delta^{-m} G_k(\cdot, m)$ for $m \le 0$.
- `PaperLib/NumberTheory/PoincareSeries/BaselineZeros.lean`: Rankin weight parameters $m(k)$,
  $s_k$, $r_k$, phase function $b_{k,m}(\theta)$, arc envelopes $P_{k,m}$ and $Q_{k,m}$, baseline
  zeros $\alpha_{k,m}^{(i)}$, and sign points $\beta_{k,m}^{(j)}$.
- `PaperLib/NumberTheory/PoincareSeries/UnitArcDecomposition.lean`: Unit-circle embedding
  $e^{i\theta} \in \mathbb{H}$, real-valued rescaling $H_{k,m}(\theta)$, and cosine decomposition
  $H_{k,m}(\theta) = 2\cos b_{k,m}(\theta) + T_{k,m}(\theta)$.
- `PaperLib/NumberTheory/PoincareSeries/ArcTailBound.lean`: Explicit Kala–Saha tail bound
  $|e^{2\pi m\sin\theta} R_{k,m}(\theta)| \le 0.359\, e^{1.039 m\pi} / 2^{k/2}$ and uniform
  dominance $|T_{k,m}(\theta)| < 2$ on $[\pi/2, 2\pi/3]$.
- `PaperLib/NumberTheory/PoincareSeries/RankinZeros.lean`: Rankin's valence-formula zero
  localization on the fundamental domain $\mathcal{F}$ and open arc $(\pi/2, 2\pi/3)$, canonical
  zeros $\tilde\alpha_{k,m}^{(i)}$ (`ModularForm.poincareZero`), and the symmetric sign-preservation
  displacement criterion.

### Paper Modules (`namespace Papers.arxiv_2609_28350`)

- `Papers/arxiv_2609_28350/IndexDensity.lean`: Irrationality of $\pm 2\pi$, Weyl equidistribution
  of $(\{-2m\pi\})_{m \le -1}$, admissible index predicate `IsAdmissibleNegIndex`, concrete
  witnesses ($m = -1, -2, -100$), $93\%$ asymptotic density, and infinitude (Abstract & Section 1).
- `Papers/arxiv_2609_28350/LambdaBounds.lean`: Lemmas 1–5 and Remark 1 (Section 3): monotonicity
  and numerical bounds on $\alpha_{k,m}^{(i)}$, refined two-sided bounds on $\alpha_{k,m}^{(1)}$,
  four-integer interval $J_{l,m}$, shift parameters $\lambda'_{l,m}$ and $\lambda_{l,m}$, and
  baseline-zero inequalities at the threshold weights.
- `Papers/arxiv_2609_28350/ZeroOrdering.lean`: Remarks 2–3, Lemmas 8–12 (baseline-zero bounds),
  Lemma 9 denominator-typo counterexample, sharpness witnesses for the standing fractional-part
  bounds $0.06 \le \{-2m\pi\} \le 0.99$, displacement envelopes `dispBoundOne` and `dispBoundTwo`,
  tail-dominance inequalities, and algebraic displacement-sum comparisons (Sections 4.1–4.2).
- `Papers/arxiv_2609_28350/MainTheorem.lean`: Lemmas 6–7,
  Corollaries 1–4,
  Lemma 12, complete zero ordering and distinct-zero separation
  (`exists_poincareSeries_zero_ne_zero_of_lt`), Abstract pole-order remark
  (`poincareSeries_ne_mul_of_neg`), Theorem 1 (`prod_poincareSeries_ne`,
  `exists_prod_poincareSeries_ne`), and a concrete non-vacuity witness (`theorem_main_nonvacuous`).
- `Papers/arxiv_2609_28350.lean`: Umbrella module re-exporting the full formalization.

## Formalization Notes

Source file: `Monomials_of_negative_index_Poincare___series__1__1.48.40_PM_9.18.00_PM__3_.tex`
(Divyanshu Kala, *On the monomials of Poincaré series of negative index*, `arXiv:2609.28350v1`).

The item below is a minor, locally repairable statement discrepancy that does not affect the
validity of Theorem 1. It is accompanied by a machine-checked counterexample and
the amended statement proved under standard Lean axioms.

1. **Lemma 9 (, `Monomials_of_negative_index_Poincare___series__1__1.48.40_PM_9.18.00_PM__3_.tex:699`)**
   - **Printed statement**: For even integers $l > k \ge 50$ with $r_k = r_l$,
     $$\alpha_{k,m}^{(1)} - \alpha_{l,m}^{(1)} > \frac{(l - k)\pi}{2(k - 4m\pi)}.$$
   - **Note**: The denominator omits the factor $(l - 4m\pi)$ (the proof itself derives
     $\alpha_{k,m}^{(1)} - \alpha_{l,m}^{(1)} > \frac{(l - k)\pi}{(l - 4m\pi)(k - 4m\pi)}$ at
     line 715, and Corollary 2 uses that expression at line 725). At $k = 50$, $l = 102$,
     $m = -1$ (which satisfies $r_{50} = r_{102} = 2$ and the standing admissibility condition
     $0.06 \le \{-2m\pi\} \le 0.99$), the printed right-hand side exceeds $\pi/6$, whereas both
     zeros lie in $(\pi/2, 2\pi/3)$ of total length $\pi/6$.
   - **Formalized counterexample**:
     `Papers.arxiv_2609_28350.not_poincareBaselineZero_sub_gt_typo_lequal`
     (`Papers/arxiv_2609_28350/ZeroOrdering.lean`).
   - **Formalized statement**:
     `Papers.arxiv_2609_28350.poincareBaselineZero_sub_gt_of_weightModFour_eq`
     (`Papers/arxiv_2609_28350/ZeroOrdering.lean`), which feeds directly into Corollary 2
     (`Papers.arxiv_2609_28350.poincareZero_one_lt_of_weightModFour_eq`).

## Source & Attribution

- **Title**: *On the monomials of Poincaré series of negative index*
- **Author(s)**: Divyanshu Kala
- **Copyright**: Copyright © 2026 Divyanshu Kala (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.28350 (`arXiv:2609.28350v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
