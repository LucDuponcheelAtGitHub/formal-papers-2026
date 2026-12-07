# Extensions of root-based attacks against PLWE via isomorphisms of rings (`arXiv:2607.01340`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the definitions, algorithms, algebraic results, and concrete worked example in:

* Iván Blanco-Chacón, Rodrigo Martín Sánchez-Ledesma, and Raúl Durán Díaz, *Extensions of root-based attacks against PLWE via isomorphisms of rings* (`arXiv:2607.01340`).

## Source & Attribution

- **Title**: *Extensions of root-based attacks against PLWE via isomorphisms of rings*
- **Author(s)**: Iván Blanco-Chacón, Rodrigo Martín Sánchez-Ledesma, Raúl Durán Díaz
- **Copyright**: Copyright © 2026 Iván Blanco-Chacón, Rodrigo Martín Sánchez-Ledesma, Raúl Durán Díaz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.01340 (`arXiv:2607.01340v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Package Structure

All declarations live under `namespace Papers.arxiv_2607_01340` across the eight leaf modules under
`Papers/arxiv_2607_01340/`:

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2607_01340/Defs.lean` | Rings $\mathcal{O}_f$, $\mathcal{O}_f / q\mathcal{O}_f \simeq \mathbb{F}_q[x]/(f \bmod q)$, PLWE distribution $\mathcal{B}_{s,\chi}$, $n$-ideal factors (`d.3`), evaluation maps $\mathrm{ev}_\alpha$, subring $R_{q,0}$, $\Phi_\alpha = \frac{1}{n}\mathrm{Tr} \circ \mathrm{ev}_\alpha$, same factorization structure (`d.1`), symmetric polynomials and Vandermonde notation (`d.2`). |
| `Papers/arxiv_2607_01340/Binomial.lean` | Exact binomial PMF/CDF, Bernoulli PMF, block partitioning (`extractBlocks`), and finite-product PMF binomial count laws on `Cslib.Probability.PMF.pi`. |
| `Papers/arxiv_2607_01340/Attacks.lean` | Restricted PLWE sample distribution, Algorithms 1–5, `[BDM:2025:GARB, Lemma 1]`, and Section 2 propositions (`Extended_SSA_Success`, `Extended_SVA_Success`, `USVA_Success`). |
| `Papers/arxiv_2607_01340/AttackCounterexamples.lean` | Concrete disproofs of the unguarded literal uniform/correlated bounds in Section 2 and joint non-vacuity witnesses for the repaired side conditions and error-tail hypotheses. |
| `Papers/arxiv_2607_01340/ArbitraryFactorization.lean` | Trace-power recurrence (`l.1`), CRT isomorphism from same factorization structure (`p.1`), homomorphism composition (`gen_comp_iso`), evaluation-homomorphism characterization with surjectivity repair and counterexample (`unique_eval_hom`), evaluation transport (`equality_evaluation`), and trace invariance (`c.1`, `eq.5`). |
| `Papers/arxiv_2607_01340/Vandermonde.lean` | Vandermonde inverse row sums (`p.2`), symmetric-polynomial identities (`l.2`, `l.3`, `l.4`), explicit Vandermonde inverse formula (`p.3`), and transformed root evaluations for $\beta = 0, 1$, and general $\beta_\ell$ (Appendix A.1). |
| `Papers/arxiv_2607_01340/SplitUniqueness.lean` | Explicit Vandermonde isomorphism $V_\beta^{-1} V_\alpha$ for split polynomials (Appendix A.1), root distinctness (`distintc_roots`), uniqueness of split ring isomorphisms up to root permutation (`uniqueness_isomorphism`), and non-vacuity witness over $\mathbb{F}_5$. |
| `Papers/arxiv_2607_01340/Example.lean` | Complete formal verification of the degree-7 worked example over $\mathbb{F}_{31}$ in Section 4.5 / Appendix A.3 (`main.tex:1559-1700`). |

## Mapping to `main.tex`

| Paper Item | Source Location | Lean Declaration(s) in `Papers.arxiv_2607_01340` |
| --- | --- | --- |
| Definition (PLWE distribution) | `main.tex:233-244` | `IntPolyQuot`, `IntPolyQuotMod`, `intPolyQuotModEquiv`, `plweDistribution`, `plweDistribution_apply` |
| Definition `d.3` ($n$-ideal factor) | `main.tex:247-253` | `IsIdealFactor`, `isIdealFactor_iff`, `natCast_ne_zero_of_irreducible_X_pow_sub_C` |
| $\mathrm{ev}_\alpha$, $R_{q,0}$, $\Phi_\alpha$ | `main.tex:258-309` | `evalQuotAlgHom`, `evalQuotHom`, `evalBaseSubring`, `traceEvalMap`, `traceEvalMap_sub_mul`, `traceEvalMap_sub_mul_of_eval_eq`, `traceEvalMap_surjective`, `traceEvalMap_surjective_of_isIdealFactor` |
| Algorithms 1–2 (`SSAAlg`, `Extended_SSAAlg`) | `main.tex:327-404` | `smallSetCandidates`, `smallSetAttack`, `extendedSmallSetAttack` |
| Proposition `Extended_SSA_Success` | `main.tex:406-423` | `extendedSmallSetAttack_plwe_success` (Part 1), `extendedSmallSetAttack_uniform_success_union_bound` & `extendedSmallSetAttack_uniform_success_of_small_table` (Part 2 repaired), `counterexample_extended_ssa_uniform_literal`, `witness_section2_plwe_success_hypotheses` |
| Algorithms 3–4 (`SVAAlg`, `Extended_SVAAlg`) | `main.tex:428-502` | `smallValuesInterval`, `card_smallValuesInterval_odd_prime`, `smallValuesAttack`, `extendedSmallValuesAttack` |
| Proposition `Extended_SVA_Success` | `main.tex:504-522` | `extendedSmallValuesAttack_plwe_success` (Part 1), `extendedSmallValuesAttack_uniform_success_union_bound` & `extendedSmallValuesAttack_uniform_success_of_large_block` (Part 2 repaired), `counterexample_extended_sva_uniform_literal`, `witness_section2_repaired_bounds`, `witness_section2_plwe_success_hypotheses` |
| Algorithm 5 (`USVAAlg`) | `main.tex:526-563` | `usvaCount`, `unboundedSmallValuesAttack` |
| Proposition `USVA_Success` | `main.tex:565-586` | `usva_plwe_independent_model`, `usva_uniform_independent_model`, `usvaCount_sample_of_evalBaseVal_ne_zero`, `counterexample_usva_actual_samples` |
| Lemma `l.1` (trace recurrence) | `main.tex:648-667` | `trace_pow_recurrence`, `trace_pow_piecewise`, `trace_aeval_eq_sum_coeff_mul_trace_pow` |
| Definition `d.1` (same factorization structure) | `main.tex:715-725` | `SameFactorizationStructure`, `sameFactorizationStructure_iff` |
| Proposition `p.1` (existence of ring iso) | `main.tex:727-752` | `exists_ringEquiv_of_sameFactorizationStructure`, `exists_ringEquiv_of_intPoly_sameFactorizationStructure` |
| Lemma `gen_comp_iso` | `main.tex:819-830` | `exists_ringHom_comp_of_ringEquiv` |
| Lemma `unique_eval_hom` | `main.tex:833-854` | `ringHom_eq_evalQuotHom`, `ringHom_root_degree_dvd`, `surjective_ringHom_eq_evalQuotHom`, `counterexample_unique_eval_hom_without_surjective` |
| Lemma `equality_evaluation` | `main.tex:859-877` | `evalQuotHom_surjective_of_minpoly_natDegree_eq`, `evalQuotHom_comp_ringEquiv` |
| Corollary `c.1` and Equation `eq.5` | `main.tex:880-898` | `evalQuotHom_comp_ringEquiv`, `trace_evalQuotHom_comp_eq` |
| Appendix A.1 split isomorphism | `main.tex:922-970` | `splitPoly`, `polyQuotCoeffEquiv`, `splitEvalTupleEquiv`, `splitEvalTupleEquiv_eq_vandermonde_mulVec`, `explicitSplitIso`, `explicitSplitIso_coeffEquiv` |
| Proposition `p.2` | `main.tex:973-1021` | `vandermonde_inv_row_sum`, `vandermonde_inv_mul_vandermonde_col_zero` |
| Definition `d.2` ($E_j$, $E_{j,k}$, $G_k$, $Q_j$) | `main.tex:1024-1107` | `elemSymm`, `elemSymmErase`, `deletedProd`, `vandermondeDenom` |
| Lemma `l.2` | `main.tex:1035-1048` | `sum_elemSymm_eq_prod_sub` |
| Lemma `l.3` | `main.tex:1059-1071` | `sum_elemSymmErase_eq_deletedProd` |
| Proposition `p.3` | `main.tex:1073-1100` | `vandermonde_inv_apply` |
| Appendix A.1 ($\beta = 0, 1$, general $\beta_\ell$) | `main.tex:1134-1410` | `vandermonde_iso_apply`, `vandermonde_inv_row_zero_of_root_zero`, `vandermonde_iso_mulVec_zero_of_root_zero`, `colSum_vandermonde_iso_of_root_one`, `weightedColSum_vandermonde_iso_eq_pow`, `eval_transformed_at_root` |
| Lemma `l.4` | `main.tex:1248-1259` | `vandermondeDenom_eq_sign_mul_deletedProd`, `vandermondeDenom_ne_zero` |
| Theorem `uniqueness_isomorphism` | `main.tex:1420-1557` | `uniqueness_split_ringEquiv`, `witness_fully_split_iso_f5` |
| Lemma `distintc_roots` | `main.tex:1438-1458` | `distinct_corresponding_roots` |
| Section 4.5 worked example ($\mathbb{F}_{31}$) | `main.tex:1559-1700` | `exampleF_eq_mul`, `exampleG_eq_mul`, `exampleF₁_irreducible`, `exampleF₂_irreducible`, `exampleG₁_irreducible`, `exampleG₂_irreducible`, `example_orderOf_five`, `example_sameFactorizationStructure`, `examplePsi`, `examplePsiMat_mul_inv`, `examplePsi_pow_X`, `examplePsi_fs_eq_gs`, `example_eval_fs_alpha`, `example_eval_gs_beta`, `example_end_fs_matrix`, `example_end_gs_matrix`, `example_trace_fs_alpha`, `example_trace_gs_beta`, `example_trace_eq` |

## Upstream Library Reuse

- **Mathlib**: `Matrix.vandermonde`, `Matrix.det_vandermonde_ne_zero_iff`, `Matrix.inv_eq_right_inv`, `Multiset.prod_X_sub_X_eq_sum_esymm`, `Multiset.esymm`, `MvPolynomial.esymm`, `FiniteField.ringEquivOfCardEq`, `AdjoinRoot.powerBasis`, `Ideal.quotientInfRingEquivPiQuotient`, `Algebra.trace`, `traceForm_nondegenerate_tfae`, and `ZMod.valMinAbs`.
- **Cslib & CslibFrontier**: `Cslib.Probability.PMF.uniformOfFintype`, `Cslib.Probability.PMF.uniformOfFintype_prod`, `Cslib.Probability.PMF.pi`, `Cslib.Probability.PMF.pi_fin_succ`, `Cslib.Probability.PMF.pi_map_eval`, `Cslib.Probability.PMF.uniformOfFintype_map_addHom`, `Cslib.Probability.PMF.uniformOfFintype_map_add_right`, `Cslib.Probability.PMF.toOuterMeasure_apply_toReal`, `Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite`, `Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl`, `Cslib.Probability.PMF.sum_map_mul`, and `Cslib.Probability.PMF.sum_bind_mul`.

## Formalization Notes

All theorems, definitions, witnesses, and counterexamples compile `sorry`-free under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). During formalization of `main.tex` (`arXiv:2607.01340`), we noted four places where a statement requires an explicit side condition or distributional modeling assumption beyond the literal wording in the preprint. Every main algebraic contribution in Sections 3, 4, and Appendix A holds in full generality (and all three Section 2 propositions below are cited background results from `[BDM:2025:GARB]` not used in the proofs of Sections 3–4 or Appendix A).

1. **Lemma `unique_eval_hom` (`main.tex:833-854`, `arXiv:2607.01340`)**:
   - The statement writes $\mathbb{F}_q^k$ at `main.tex:837` (and similarly at `main.tex:867, 871`) for the degree-$k$ extension field $\mathbb{F}_{q^k}$ (as clarified at `main.tex:839, 893, 1646`).
   - Every ring homomorphism $\phi \colon \mathbb{F}_q[x]/(f) \to \mathbb{F}_{q^k}$ is of the form $\mathrm{ev}_\alpha$ for a unique root $\alpha \in \mathbb{F}_{q^k}$ of $f$ (`Papers.arxiv_2607_01340.ringHom_eq_evalQuotHom`), whose degree over $\mathbb{F}_q$ divides $k$ (`Papers.arxiv_2607_01340.ringHom_root_degree_dvd`). Without assuming $\phi$ is surjective, $\alpha$ need not have degree $k$: in `Papers.arxiv_2607_01340.counterexample_unique_eval_hom_without_surjective`, for $q = 3$ and the monic $\mathbb{Z}$-irreducible polynomial $f(x) = x^3 + 2x^2 + x + 5$ (which factors mod $3$ as $(x - 1)(x^2 + 1)$), the evaluation map $\mathrm{ev}_1 \colon \mathbb{F}_3[x]/(f) \to E$ into a degree-$2$ extension $E/\mathbb{F}_3$ is a ring homomorphism whose unique root $\alpha = 1$ has degree $1 \ne 2$.
   - **Sharp repair**: adding `Function.Surjective φ` gives exact degree $k$ (`Papers.arxiv_2607_01340.surjective_ringHom_eq_evalQuotHom`). Downstream Lemma `equality_evaluation` (`Papers.arxiv_2607_01340.evalQuotHom_comp_ringEquiv`) and Corollary `c.1` (`Papers.arxiv_2607_01340.trace_evalQuotHom_comp_eq`) require no extra hypothesis because $\mathrm{ev}_\beta$ is automatically surjective when $\deg_{\mathbb{F}_q}(\beta) = [E : \mathbb{F}_q]$ (`evalQuotHom_surjective_of_minpoly_natDegree_eq`) and $\psi$ is bijective.

2. **Proposition `Extended_SSA_Success` (`main.tex:406-423`, `arXiv:2607.01340`, citing `[BDM:2025:GARB]`)**:
   - **Part 1 (PLWE samples)**: Since `main.tex:236, 269-273` does not specify a concrete discrete Gaussian PMF on $\mathcal{O}_f/q\mathcal{O}_f$ (defining $p_0 \approx 0.954499$ via the continuous $2\sigma$ Gaussian interval and specifying the lookup table $\Sigma$ at `main.tex:333-335` by its event probability $\ge p_0^r$), `Papers.arxiv_2607_01340.extendedSmallSetAttack_plwe_success` takes this table-coverage bound explicitly as `hTable : p₀ ^ r ≤ P(Φ_α(e) ∈ Σ)` (jointly witnessed with a non-degenerate $\chi$ in `Papers.arxiv_2607_01340.witness_section2_plwe_success_hypotheses`) and derives the exact binomial tail bound $1 - F(T - 1, \lfloor M / M_0 \rfloor, p_0^{M_0 r})$.
   - **Part 2 (uniform samples)** states the lower bound $F(T - 1, \lfloor M / M_0 \rfloor, 1 - (|\Sigma|/q)^{M_0})$ assuming only $|\Sigma| < q$. Without a small-table / large-block condition, this literal bound does not hold in general: in `Papers.arxiv_2607_01340.counterexample_extended_ssa_uniform_literal`, for $q = 3$, $f(x) = x^2 + 2 \in \mathbb{Z}[x]$ ($1$-ideal factor $x - 1$ mod $3$), $\Sigma = \{0, 1\}$, and $M = M_0 = T = 1$, Algorithm 2 outputs `UNIFORM` with probability $1/9 < 2/3 = F(0, 1, 1 - 2/3)$.
   - **Sharp repair**: assuming `hΦ : Function.Surjective (traceEvalMap f α hα n)` (which holds automatically for every $n$-ideal factor $x^n - a$ on $E = \mathbb{F}_q[x]/(x^n - a)$ via `Papers.arxiv_2607_01340.traceEvalMap_surjective_of_isIdealFactor`), a union bound over $g \in \mathbb{F}_q$ yields the unconditional lower bound $F(T - 1, \lfloor M / M_0 \rfloor, \min(1, q (|\Sigma|/q)^{M_0}))$ (`Papers.arxiv_2607_01340.extendedSmallSetAttack_uniform_success_union_bound`), which implies the literal formula whenever $(q + 1)(|\Sigma|/q)^{M_0} \le 1$ (`Papers.arxiv_2607_01340.extendedSmallSetAttack_uniform_success_of_small_table`).

3. **Proposition `Extended_SVA_Success` (`main.tex:504-522`, `arXiv:2607.01340`, citing `[BDM:2025:GARB]`)**:
   - **Part 1 (PLWE samples)**: Mirroring `Extended_SSA_Success` Part 1, `Papers.arxiv_2607_01340.extendedSmallValuesAttack_plwe_success` abstracts the informal Gaussian assumption $2\overline{\sigma} < q/4$ (`main.tex:505`) into the explicit error-tail hypothesis `hS : p₀ ≤ P(Φ_α(e) ∈ S_q)` on the PMF $\chi$ (jointly witnessed in `Papers.arxiv_2607_01340.witness_section2_plwe_success_hypotheses`), and `[BDM:2025:GARB, Lemma 1]` gives $|S_q|/q = \frac{1}{2} \pm \frac{1}{2q}$ for every odd prime $q$ (`Papers.arxiv_2607_01340.card_smallValuesInterval_odd_prime`).
   - **Part 2 (uniform samples)** has the same small-block phenomenon: in `Papers.arxiv_2607_01340.counterexample_extended_sva_uniform_literal`, for $q = 5$, $f(x) = x^2 + 4 \in \mathbb{Z}[x]$ ($1$-ideal factor $x - 1$ mod $5$), and $M = M_0 = T = 1$, Algorithm 4 outputs `UNIFORM` with probability $2/25 < 3/5 = F(0, 1, 1 - 3/5)$.
   - **Sharp repair**: assuming `hΦ : Function.Surjective (traceEvalMap f α hα n)` (automatic on $E = \mathbb{F}_q[x]/(x^n - a)$ via `traceEvalMap_surjective_of_isIdealFactor`), `Papers.arxiv_2607_01340.extendedSmallValuesAttack_uniform_success_union_bound` proves the unconditional union bound, and `Papers.arxiv_2607_01340.extendedSmallValuesAttack_uniform_success_of_large_block` recovers the literal bound whenever $(q + 1)(\frac{1}{2} \pm \frac{1}{2q})^{M_0} \le 1$ (instantiated non-vacuously on $q = 5, M_0 = 5$ in `Papers.arxiv_2607_01340.witness_section2_repaired_bounds`).

4. **Proposition `USVA_Success` (`main.tex:565-586`, `arXiv:2607.01340`, citing `[BDM:2025:GARB]`)**:
   - On actual samples $(a_i, b_i) \in R_{q,0} \times R_q$ in Algorithm 5, whenever $a_i(\alpha) \ne 0$, the map $g \mapsto \frac{1}{n}(\mathrm{Tr}(b_i(\alpha)) - a_i(\alpha) g)$ is a bijection on $\mathbb{F}_q$, so the inner count over $g \in \mathbb{F}_q$ is deterministically equal to $|S_q|$ (`Papers.arxiv_2607_01340.usvaCount_sample_of_evalBaseVal_ne_zero`). Because the $\ell \cdot q$ indicators are therefore correlated across $g$, both literal equalities fail for actual samples in $R_{q,0} \times R_q$: in `Papers.arxiv_2607_01340.counterexample_usva_actual_samples` ($q = 5$, $f(x) = x^2 + 4$, $\ell = 1$, $\delta = 1/5$, and Algorithm 5's threshold $T = 4$), Algorithm 5 returns `UNIFORM` on uniform samples with probability $22/25 \ne 2072/3125 = F(3, 5, 3/5)$, and returns `PLWE` on a PLWE distribution with $\mathrm{P}(\Phi_1(e) \in S_5) = \frac{1}{2} + \frac{1}{5}$ with probability $7/50 \ne 2322/6250$.
   - **Independent-indicator model**: under the independent-indicator heuristic model of `[BDM:2025:GARB]`, both closed-form formulas hold verbatim (`Papers.arxiv_2607_01340.usva_plwe_independent_model` and `Papers.arxiv_2607_01340.usva_uniform_independent_model`), using integer-threshold `binomCdf` so $F(T - i - 1, \cdot, \cdot) = 0$ when $T - i - 1 < 0$.

5. **Definition `d.1` (`main.tex:715-725`)**: `main.tex:720-722` initially phrases the degree condition existentially ("for any $i$ there exists $j$"), while `main.tex:724-725` immediately clarifies that there is a one-to-one correspondence between irreducible factors of the same degree. `SameFactorizationStructure` formalizes the exact multiset-of-degrees equality (`main.tex:724-725`), which is required for Proposition `p.1`.
