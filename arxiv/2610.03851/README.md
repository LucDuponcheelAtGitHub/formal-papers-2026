# An Improved Upper Bound for Recovering Pairs (`arXiv:2610.03851v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Simone Costa, *"An improved upper bound for recovering pairs"*,
`arXiv:2610.03851v1` (`recovering_pairs_arxiv_v23.tex`).

## Source & Attribution

- **Title**: *An Improved Upper Bound for Recovering Pairs*
- **Author(s)**: Simone Costa
- **Copyright**: Copyright © 2026 Simone Costa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.03851 (`arXiv:2610.03851v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Mathematical Overview & Scope

A pair $(\mathcal{A}, \mathcal{B})$ of nonempty families of subsets of an $n$-element ground set is **recovering** (`Finset.IsRecoveringPair 𝒜 ℬ`) if for all $A, A' \in \mathcal{A}$ and $B, B' \in \mathcal{B}$,

$$A \setminus B = A' \setminus B' \implies A = A' \qquad\text{and}\qquad B \setminus A = B' \setminus A' \implies B = B'.$$

The Ahlswede–Simonyi sandglass conjecture predicts $|\mathcal{A}||\mathcal{B}| \le 2^n$, whereas cancellative pairs achieve $(9/4 - o(1))^n$ (Tolhuizen, 2000) with matching finite upper bound $|\mathcal{C}||\mathcal{D}| \le (9/4)^n$ (Fang–Huang, 2026; Chang, 2026). Combining two families of coordinate-marginal entropy bounds — a two-parameter recovering-pair bound $W_{\lambda,\tau}$ obtained by integrating total-correlation and conditional-entropy remainders, and a normalized cancellative-reduction bound $Q$ obtained via the Mond–Souza–Versteegen slice construction together with the Fang–Huang bound — Costa proves

$$|\mathcal{A}||\mathcal{B}| \le \left(\frac{223949}{100000}\right)^n = (2.23949)^n$$

for every nonempty recovering pair on an $n$-element set, and exhibits a symmetric finitely supported rational probability measure showing that finite convex combinations of $Q$ and $W_{\lambda,\tau}$ alone cannot reach $2.2394^n$ on the minimal-counterexample marginal domain.

Every numbered theorem, proposition, lemma, remark, and computer-assisted rational verification in `recovering_pairs_arxiv_v23.tex` (`arXiv:2610.03851v1`) is formalized in Lean 4 without `sorry`, and **all** declarations — including the Fang–Huang cancellative-pair bound imported from `PaperLib` — are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Fang–Huang cancellative-pair bound (proved under standard Lean axioms)**: Theorem 3.8 (`fangHuang_cancellative_bound`, `fangHuang_cancellative_bound_fin`, `Finset.IsCancellativePair.card_mul_le_nine_div_four_pow`, `Finset.IsCancellativePair.card_mul_le_nine_div_four_pow_of_subset`), Lemma 3.9 (`three_mul_logb_card_mul_le_sum_fDirect`), the $Q$-inequality (`logb_card_mul_le_sum_qBound`), and Theorem 1.1 (`recovering_card_mul_le_costa_pow`) use the unconditional proof of the Fang–Huang bound $4^n |\mathcal{C}||\mathcal{D}| \le 9^n$ in `PaperLib.Combinatorics.SetFamily.FangHuang`, established via uniform-marginal Sinkhorn diagonal scaling (`TauCeti.Data.Matrix.Scaling.Basic`) and the binary Markov-chain entropy inequality (`PaperLib.InformationTheory.Entropy.BinaryMarkov`), alongside exact small-dimension evaluations $M_{\mathrm{can}}(n) = 1, 2, 4, 9$ for $n \le 3$ and a one-sided left-cancellative witness on `Fin 2` ($4^2 \cdot 6 > 9^2$).
2. **Paper formalization (proved under standard Lean axioms)**:
   - All random-subset coordinate chain-rule and total-correlation identities built directly on `Real.logb 2`, positive part `⁺`, `PaperLib.InformationTheory.Entropy.Polymatroid`, and `PaperLib.InformationTheory.Entropy.BinaryMarkov` (`Preliminaries.lean`, `Potentials.lean`);
   - All recovering-pair entropy estimates in Section 3.1: Lemma 3.1 (`projection_bound`, `weighted_projection_bound`), Lemma 3.2 (`logb_card_mul_le_sum_vHat`), Lemma 3.3 (`projection_remainder_eq`, `weighted_projection_remainder_eq`), Lemma 3.4 (`condEntropyRVTwo_setRestrict_sndSet_diffZ_ge`, `condEntropyRVTwo_setRestrict_fstSet_diffW_ge`), Lemma 3.5 (`integrated_excess_bound`), and Theorem 3.6 (`logb_card_mul_le_sum_wBound`) (`RecoveringEntropy.lean`);
   - Proposition 3.7 (`msvPhi_injOn`, `msvPsi_injOn`, `isCancellativePair_msvFilter`, `msv_reduction`), Theorem 3.8 (`fangHuang_cancellative_bound`), Lemma 4.1 (`one_le_dim_of_pow_lt_card_mul`, `max_margProb_mul_lt_inv_of_minimal_counterexample`, `margProb_mem_marginalDomain_of_minimal_counterexample`), and Proposition 4.2 (`card_mul_le_pow_of_convex_comb_le_fin`, `card_mul_le_pow_of_convex_comb_le`) (`CancellativeReduction.lean`, `MainTheorem.lean`);
   - Proposition 4.3 (`gCombined_le_logb_muConst`), verified in kernel integer arithmetic via truncated `artanh` enclosures of $\log_2$, concave tangent majorants of binary entropy (`binEntropyTwo_le_tangent`), a 9-point Bernstein negativity certificate for bidegree-$(2,2)$ polynomials, and dyadic rectangle subdivision (`PointwiseBound.lean`);
   - Remark 4.4, Lemma A.1 (`exists_mem_paramSupport_isMinOn_integral_wBound`), and Proposition A.2 (`obstructionMeasure`, `integral_qBound_obstructionMeasure_gt`, `integral_wBound_obstructionMeasure_gt`, `exists_obstruction_measure`, `not_forall_convex_comb_le_logb_muMinus`) (`Obstruction.lean`).

## Section-to-Module Mapping

| Paper Section / Statement (`arXiv:2610.03851v1`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| **Section 1** — Theorem 1.1 & growth rates | `Papers/arxiv_2610_03851/MainTheorem.lean` | `recovering_card_mul_le_costa_pow`, `recovering_card_mul_le_costa_pow_fin`, `recovering_pow_mul_card_mul_le_costa_pow`, `recovering_card_mul_lt_nine_div_four_pow`, `maxRecoveringPairProd_le_costa_pow`, `recoveringGrowthRate_le_costa`, `recoveringGrowthRate_lt_nine_div_four` |
| **Section 2** — Ordered coordinate chain rule (`\eqref{eq:projection-chain}`), total correlation (`\eqref{eq:TC}`–`\eqref{eq:TC-split}`) via `BinaryMarkov` & `Real.logb 2` | `Papers/arxiv_2610_03851/Preliminaries.lean` | `eq_add_posPart_sub_posPart`, `posPart_sub_max_eq`, `setCoord`, `setRestrict`, `setEnt`, `coordCondEnt`, `sum_coordCondEnt_eq_setEnt_univ`, `sum_coordCondEnt_le_setEnt`, `setEnt_filter_gt_eq_sum_coordCondEnt`, `totalCorr`, `totalCorr_univ_eq_split` |
| **Sections 2–4 & Appendix A** — Uniform pair law (`\eqref{eq:basic-notation}`), potentials (`\eqref{eq:g}`, `\eqref{eq:Vhat}`, `\eqref{eq:W}`, `\eqref{eq:F}`, `\eqref{eq:mu}`, `\eqref{eq:domain}`, `\eqref{eq:G}`), coefficient decomposition (`\eqref{eq:coeff-appendix}`) | `Papers/arxiv_2610_03851/Potentials.lean` | `margProb`, `uniformFamilyPMF`, `uniformPairMeasure`, `fstSet`, `sndSet`, `diffZ`, `diffW`, `recoverLeft`, `recoverRight`, `gEnt`, `vHat`, `wBound`, `fhLog`, `fDirect`, `muConst`, `muMinus`, `qBound`, `marginalDomain`, `costaWeight0`, `costaLambda`, `costaTau`, `costaWeight`, `gCombined`, `coeffX`, `coeffY`, `coeffP`, `coeffQ`, `gCombined_eq_coeff` |
| **Section 3.1** — Lemmas 3.1–3.5 & Theorem 3.6 | `Papers/arxiv_2610_03851/RecoveringEntropy.lean` | `projection_bound`, `weighted_projection_bound`, `logb_card_mul_le_sum_vHat`, `projection_remainder_eq`, `projection_remainder_terms_nonneg`, `weighted_projection_remainder_eq`, `condEntropyRVTwo_setRestrict_sndSet_diffZ_ge`, `condEntropyRVTwo_setRestrict_fstSet_diffW_ge`, `integrated_excess_bound`, `logb_card_mul_le_sum_wBound` |
| **Section 3.2 & Section 4.1** — Proposition 3.7, Theorem 3.8 ( via `FangHuang`), Lemma 3.9, `\eqref{eq:global}`, Lemma 4.1 | `Papers/arxiv_2610_03851/CancellativeReduction.lean` | `msvPhi`, `msvPsi`, `msvFilterA`, `msvFilterB`, `msvPhi_injOn`, `msvPsi_injOn`, `isCancellativePair_msvFilter`, `msv_reduction`, `fangHuang_cancellative_bound`, `three_mul_logb_card_mul_le_sum_fDirect`, `logb_card_mul_le_sum_qBound`, `max_margProb_mul_lt_inv_of_minimal_counterexample`, `margProb_mem_marginalDomain_of_minimal_counterexample` |
| **Section 4.2** — Proposition 4.2 | `Papers/arxiv_2610_03851/MainTheorem.lean` | `card_mul_le_pow_of_convex_comb_le_fin`, `card_mul_le_pow_of_convex_comb_le` |
| **Section 4.2 & Appendix A** — Proposition 4.3 (, `\eqref{eq:certified}`) | `Papers/arxiv_2610_03851/PointwiseBound.lean` | `artanhPoly`, `abs_log_div_sub_artanhPoly_le`, `certLog2Lower_le`, `le_certLog2Upper`, `bidegree22_nonpos_of_bernstein`, `gCombined_le_logb_muConst` |
| **Section 4.2 & Appendix A** — Remark 4.4, Lemma A.1, Proposition A.2 | `Papers/arxiv_2610_03851/Obstruction.lean` | `paramSupport`, `exists_mem_paramSupport_isMinOn_integral_wBound`, `obstructionMeasure`, `support_obstructionMeasure_subset_interior_marginalDomain`, `integral_qBound_obstructionMeasure_gt`, `integral_wBound_obstructionMeasure_gt`, `exists_obstruction_measure`, `not_forall_convex_comb_le_logb_muMinus` |
| **Reusable Binary Markov Entropy Infrastructure** — Base-2 entropy API, Sinkhorn uniform scaling, Markov entropy inequality | `PaperLib/InformationTheory/Entropy/BinaryMarkov.lean` | `InformationTheory.binEntropyTwo`, `InformationTheory.shannonEntropyRVTwo`, `InformationTheory.condEntropyRVTwo`, `Matrix.sinkhorn_uniform_marginals`, `InformationTheory.entropy_ineq_markov_binary` |
| **Reusable Cancellative-Pair Infrastructure** — Unconditional Fang–Huang bound & small-`n` maxima | `PaperLib/Combinatorics/SetFamily/FangHuang.lean` | `Finset.IsLeftCancellativePair`, `Finset.maxCancellativePairProd_zero`, `Finset.maxCancellativePairProd_one`, `Finset.maxCancellativePairProd_two`, `Finset.maxCancellativePairProd_three`, `Finset.exists_isLeftCancellativePair_four_pow_mul_gt_nine_pow`, `Finset.fangHuang_four_pow_mul_card_mul_le_nine_pow` |

## Main Formalized Statements

In `namespace Papers.arxiv_2610_03851`:

```lean
/-- Theorem 1.1: every recovering pair of nonempty families of subsets of a
finite ground set `α` satisfies `(#𝒜 : ℝ) * (#ℬ : ℝ) ≤ (223949 / 100000 : ℝ) ^ Fintype.card α`. -/
theorem recovering_card_mul_le_costa_pow {α : Type*} [Fintype α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty)
    (hrec : Finset.IsRecoveringPair 𝒜 ℬ) :
    (#𝒜 : ℝ) * (#ℬ : ℝ) ≤ (223949 / 100000 : ℝ) ^ Fintype.card α

/-- Asymptotic growth-rate bound deduced from Theorem 1.1:
`Finset.recoveringGrowthRate ≤ 223949 / 100000`. -/
theorem recoveringGrowthRate_le_costa :
    Finset.recoveringGrowthRate ≤ 223949 / 100000

/-- Proposition A.2: existence of a symmetric rational Borel
probability measure supported strictly inside the interior of `marginalDomain muMinus` on which
both `qBound` and every `wBound lam tau` (`0 ≤ lam ≤ tau ≤ 1`) integrate to more than
`Real.logb 2 muMinus + 10⁻⁵`. -/
theorem exists_obstruction_measure :
    ∃ ν : MeasureTheory.Measure (ℝ × ℝ),
      MeasureTheory.IsProbabilityMeasure ν ∧
      ν.map Prod.swap = ν ∧
      (MeasureTheory.Measure.support ν).Finite ∧
      (∀ p ∈ MeasureTheory.Measure.support ν, ∃ x y : ℚ, p = ((x : ℝ), (y : ℝ))) ∧
      (∀ s : Set (ℝ × ℝ), ∃ w : ℚ, ν.real s = (w : ℝ)) ∧
      MeasureTheory.Measure.support ν ⊆ interior (marginalDomain muMinus) ∧
      Real.logb 2 muMinus + (10 : ℝ) ^ (-5 : ℤ) < ∫ p, qBound p.1 p.2 ∂ν ∧
      ∀ lam tau : ℝ, 0 ≤ lam → lam ≤ tau → tau ≤ 1 →
        Real.logb 2 muMinus + (10 : ℝ) ^ (-5 : ℤ) < ∫ p, wBound lam tau p.1 p.2 ∂ν
```

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2610_03851'
```
