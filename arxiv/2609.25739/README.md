# Formalization of `arXiv:2609.25739v1` — *On the positivity of truncated pentagonal number series and some conjectures of Merca*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Manjil P. Saikia and Abhishek Sarma, *On the positivity of truncated pentagonal number series and some conjectures of Merca* ([arXiv:2609.25739](https://arxiv.org/abs/2609.25739), `arXiv:2609.25739v1`, posted 2026-09-22)
- **Root module**: [`Papers/arxiv_2609_25739.lean`](Papers/arxiv_2609_25739/) (`Papers.arxiv_2609_25739`, namespace `Papers.arxiv_2609_25739`)
- **Dependencies**: `Mathlib`, `TauCeti`, and `PaperLib` (`PaperLib.NumberTheory.QSeries.{RestrictedPartition,Partitions145,PentagonalTail,PentagonalTailPositivity}`)
- **Axioms**: Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms
- **Build**: `lake build`

## Formalization Notes

All four main theorems (Theorems 1–4) and three supporting lemmas (Lemmas 1–3) of `arXiv:2609.25739v1` are formalized directly as stated in the paper, without substantive modifications or additional assumptions. In particular, Lemma 1 (citing Liu 2025, Corollary 2.3) is proved from scratch in `PaperLib.NumberTheory.QSeries.PentagonalTailPositivity` under standard Lean axioms rather than assumed as an external axiom.

## Source & Attribution

- **Title**: *On the positivity of truncated pentagonal number series and some conjectures of Merca*
- **Author(s)**: Manjil P. Saikia, Abhishek Sarma
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (`SOURCE_LICENSE.txt`).
- **Source**: https://arxiv.org/abs/2609.25739 (`arXiv:2609.25739v1`, `math.NT`, posted 2026-09-22)
- **Source Paper License**: [CC0 1.0 Universal (CC0 1.0) Public Domain Dedication](https://creativecommons.org/publicdomain/zero/1.0/) ([legal code](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

Every definition, identity, remark, lemma, and theorem in `arXiv:2609.25739v1` is formalized over formal power series rings `R⟦X⟧` (`[CommRing R]`) and `ℤ⟦X⟧` under standard Lean axioms:

- **Liu's `(1, 4, 5)` Pentagonal Tail Quotient Theorem (`PaperLib.NumberTheory.QSeries`, specialized as Lemma 1 in `Section2`)**: Rather than assuming Lemma 1 (Section 2.1, citing Liu 2025, Corollary 2.3) as an axiom or hypothesis, `PentagonalTailPositivity` proves `0 ≤ (pentagonalTailQuot145 ℤ k).coeff n` under standard Lean axioms for all $k \ge 1$ and $n \in \mathbb{N}$ via the exact period-$20$ quasi-polynomial formula $40\,\alpha(t) = (t + 5)^2 + \delta(t \bmod 20)$, period-$40$ alternating remainder cancellation ($\lvert D_k(n) \rvert \le 138$), quadratic telescoping of $Q_k(n)$, and finite recurrence verification on $k \in \{1, 2, 3\}$, $n \le 221$.
- **Forward-Orbit Telescoping Mechanism (`OrbitTelescoping`)**: Saikia and Sarma's forward-orbit dynamical telescoping method for strictly expanding maps $e : \mathbb{N} \to \mathbb{N}$ ($m < e(m)$, $e(m) = c(m)\,m$), establishing single-orbit partial-product cancellation, infinite-product collapse $\prod_{m \in \mathcal{O}_s} \frac{1 - q^{e(m)}}{1 - q^m} = \frac{1}{1 - q^s}$ (Eq. (2.6)), and disjoint-orbit product cancellation onto restricted-multiplicity partition generating series.
- **First Pair of Merca Conjectures (Sections 1–2, Lemma 2 & Theorem 1)**: For $e(m) = 2 N_m = m(\nu_2(m) + 2)$, the forward orbits seeded at $1, 4, 5$ are shown pairwise disjoint (`pairwiseDisjoint_orbit_145`), giving the nonnegative restricted-partition series $H(q) = \sum_{n \ge 0} h(n) q^n$ with exact support $\{0, 3\} \cup [7, \infty)$ (`coeffH_pos_iff`), the factorization $C_k(q) = H(q)\,B_k(q)$ (Eq. (2.8)), coefficient nonnegativity, canonical `ℕ⟦X⟧` lifting (`seriesC_eq_mk_natCast`), and exact support $c_k(n) > 0 \iff n \ge g_k = \frac{k(3k+1)}{2}$ (`coeff_seriesC_pos_iff`).
- **Cubic-Partition Pair of Merca Conjectures (Section 3, Lemma 3 & Theorem 3)**: For $f(m) = m\,\nu_2(4 m^2) = 2m(\nu_2(m) + 1)$, the formal infinite $q$-Pochhammer product identity $\prod_{m \ge 1}(1 - q^{f(m)}) = \mathcal{P}_{\mathrm{t}}(q) = \prod_{r \ge 1}(q^{2^r r}; q^{2^{r+1} r})_\infty$ (Eq. (3.4); `prodOneSubPow_cubicF_eq_cubicP`, `hasProd_cubicF_eq_cubicP`), strict monotonicity of $a_r = \nu_2(f^{(r)}(1))$ omitting $2$, odd-multiplier equivariance, disjointness of $\{1, 4, 5\}$-orbits under $f$ (`pairwiseDisjoint_cubicOrbit_145`), the series $H_{\mathrm{t}}(q)$ with exact support $\{0, 3, 6, 7\} \cup [9, \infty)$ (`cubicCoeffH_pos_iff`), and exact support $\tilde{c}_k(n) > 0 \iff n \ge g_k$ (`coeff_cubicSeriesC_pos_iff`).
- **Difference Identities & Symmetric Truncations (Section 4, Theorems 2 & 4)**: Binary decomposition witnesses $p_\nu(n) > 0$ and $\ddot{a}(n) > 0$ for all $n \in \mathbb{N}$ (`pNu_pos`, `aDdot_pos`), exact shift identities $\overline{C}_k = C_{k+1} + q^{g_k + (2k + 1)} \sum_{n \ge 0} p_\nu(n) q^n$ and $\hat{C}_k = \tilde{C}_{k+1} + q^{g_k + (2k + 1)} \sum_{n \ge 0} \ddot{a}(n) q^n$, nonnegativity, canonical `ℕ⟦X⟧` lifts, and exact support $\ge g_k + (2k + 1)$ (`coeff_overlineSeriesC_pos_iff`, `coeff_hatSeriesC_pos_iff`).

## Supporting `PaperLib` Modules

| Module | Mathematical Content |
|:--- |:--- |
| [`PaperLib/NumberTheory/QSeries/RestrictedPartition.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/QSeries/RestrictedPartition.lean) | Finite geometric factors `PowerSeries.geomFactor`, formal infinite products `PowerSeries.prodOneSubPow`, and restricted-multiplicity partition counts/series `Nat.Partition.boundedRestrictedCount` / `boundedRestrictedSeries`. |
| [`PaperLib/NumberTheory/QSeries/Partitions145.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/QSeries/Partitions145.lean) | $(1, 4, 5)$-partition count `Nat.Partition.countParts145`, exact sum formula `countParts145_eq_sum`, period-$20$ quasi-polynomial `forty_mul_countParts145`, polynomial `PowerSeries.poly145`, and inverse series `PowerSeries.inv145Series`. |
| [`PaperLib/NumberTheory/QSeries/PentagonalTail.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/QSeries/PentagonalTail.lean) | Generalized pentagonal numbers `PowerSeries.genPentagonal`, truncated pentagonal tail `PowerSeries.pentagonalTail`, two-term recurrence, low-degree support, and `(1, 4, 5)` quotient `PowerSeries.pentagonalTailQuot145` with exact initial coefficients `countParts145 t`. |
| [`PaperLib/NumberTheory/QSeries/PentagonalTailPositivity.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/QSeries/PentagonalTailPositivity.lean) | Proof under standard Lean axioms of Liu's $(1, 4, 5)$ pentagonal tail quotient theorem (`PowerSeries.coeff_pentagonalTailQuot145_nonneg`, `PowerSeries.pentagonalTailQuot145_eq_mk_natCast`). |

## Paper Module Overview

| Module | Source Coverage (`arXiv:2609.25739v1`) | Key Declarations (`namespace Papers.arxiv_2609_25739`) |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2609_25739/Defs.lean) | Section 1 (Eqs. (1.2)–(1.4); Remark 2 on $N_{2n}$ vs. $2N_m$) & Section 2.1 (Remark 4 on non-injectivity of $e$) | `valTwo`, `valTwo_eq_padicValNat`, `two_pow_dvd_iff_le_valTwo`, `halfExp`, `halfExp_rat`, `halfExp_two_mul`, `orbitExp`, `not_injOn_orbitExp_Ici`, `prodOneSubPow_halfExp_two_mul_ne`, `invPentagonalSeries`, `pNu`, `pNu_eq_card_partition`, `pNuSeries`, `hasProd_pNuSeries`, `one_sub_X_pow_mul_geomFactor_pNu`, `hasProd_pNuSeries_quot`, `pNuSeries_eq_prodOneSubPow_mul_inv`. |
| [`CubicDefs.lean`](Papers/arxiv_2609_25739/CubicDefs.lean) | Section 1 (series $C_k, \overline{C}_k, \tilde{C}_k, \hat{C}_k$, Eqs. (1.5)–(1.6)) & Section 3 (generating products, Eqs. (3.1)–(3.6)) | `qPochhammerInf`, `hasProd_qPochhammerInf`, `cubicP`, `hasProd_cubicP`, `seriesC`, `overlineSeriesC`, `cubicSeriesC`, `hatSeriesC`, `cubicF`, `cubicF_eq`, `prodOneSubPow_cubicF_eq_cubicP`, `hasProd_cubicF_eq_cubicP`, `aDdot`, `aDdot_eq_card_partition`, `aDdotSeries`, `aDdotSeries_eq_cubicP_mul_inv`. |
| [`OrbitTelescoping.lean`](Papers/arxiv_2609_25739/OrbitTelescoping.lean) | Section 2.1 (orbit telescoping, Eq. (2.6)) & Section 2.2 (pentagonal tail sum) | `orbit`, `strictMono_iterate`, `one_sub_X_pow_mul_prod_range_geomFactor`, `hasProd_one_sub_X_pow_mul_geomFactor_orbit`, `one_sub_X_pow_mul_tprod_geomFactor`, `tprod_quot_orbit_eq_invOneSubXPow`, `prod_one_sub_pow_mul_orbit_eq`, `hasSum_pentagonalTail`, `pentagonalTail_eq_tsum`. |
| [`Section2.lean`](Papers/arxiv_2609_25739/Section2.lean) | Section 2 (Lemmas 1–2, Remark 4, Eqs. (2.1)–(2.13)) & Theorem 1 | `seriesB`, `seriesB_eq_inv145Series_mul_tsum`, `coeff_seriesB_nonneg`, `orbitSet145`, `orbit_three_meet_orbit_one`, `pairwiseDisjoint_orbit_145`, `seriesH`, `coeffH`, `hasProd_seriesH`, `coeffH_nonneg`, `coeffH_pos_iff`, `seriesC_eq_seriesH_mul_seriesB`, `coeff_seriesC_nonneg`, `seriesC_eq_mk_natCast`, `coeff_seriesC_pos_iff`. |
| [`Section3.lean`](Papers/arxiv_2609_25739/Section3.lean) | Section 3 (Lemma 3, Eqs. (3.7)–(3.18)) & Theorem 3 | `cubicOrbitSet145`, `cubicXSeq`, `cubicASeq`, `cubicASeq_ne_two`, `cubicF_iterate_five`, `cubicF_iterate_four`, `pairwiseDisjoint_cubicOrbit_145`, `cubicSeriesH`, `cubicCoeffH`, `hasProd_cubicSeriesH`, `cubicCoeffH_nonneg`, `cubicCoeffH_pos_iff`, `cubicSeriesC_eq_cubicSeriesH_mul_seriesB`, `coeff_cubicSeriesC_nonneg`, `cubicSeriesC_eq_mk_natCast`, `coeff_cubicSeriesC_pos_iff`. |
| [`Section4.lean`](Papers/arxiv_2609_25739/Section4.lean) | Section 4, Theorem 2, & Theorem 4 | `pNu_pos`, `aDdot_pos`, `overlineSeriesC_eq_seriesC_succ_add`, `hatSeriesC_eq_cubicSeriesC_succ_add`, `coeff_overlineSeriesC_nonneg`, `overlineSeriesC_eq_mk_natCast`, `coeff_overlineSeriesC_pos_iff`, `coeff_hatSeriesC_nonneg`, `hatSeriesC_eq_mk_natCast`, `coeff_hatSeriesC_pos_iff`. |
| [`Papers/arxiv_2609_25739.lean`](Papers/arxiv_2609_25739/) | Umbrella re-export | Re-exports `Defs`, `CubicDefs`, `OrbitTelescoping`, `Section2`, `Section3`, and `Section4`. |

## Paper-to-Lean Correspondence

| Paper Result (`arXiv:2609.25739v1`) | Lean Declarations (`Papers.arxiv_2609_25739`) | Generality |
|:--- |:--- |:--- |
| Section 1, Eqs. (1.2)–(1.4) | `hasProd_pNuSeries`, `one_sub_X_pow_mul_geomFactor_pNu`, `hasProd_pNuSeries_quot`, `pNuSeries_mul_pentagonalSeries`, `pNuSeries_eq_prodOneSubPow_mul_inv` | Arbitrary commutative ring `R` (`TopologicalSpace R` for `HasProd`). |
| Section 1, **Remark 2** ($N_{2n}$ vs. $2N_m$ product comparison) | `halfExp_two_mul`, `halfExp_two`..`halfExp_twelve`, `orbitExp_one`..`orbitExp_six`, `prodOneSubPow_halfExp_two_mul_ne` | Exact formula `halfExp (2 * n) = n * (valTwo n + 3)` over `ℕ`; product inequality over any `[CommRing R] [Nontrivial R]`. |
| Section 2.1, **Lemma 1** | `coeff_seriesB_nonneg`, `seriesB_eq_mk_natCast`, `seriesB_eq_inv145Series_mul_tsum` (`PowerSeries.coeff_pentagonalTailQuot145_nonneg`) | Proved over `ℤ` under standard Lean axioms and lifted to `ℕ⟦X⟧` inside arbitrary `R⟦X⟧` for all $k \ge 1$. |
| Section 2.1, **Lemma 2** (Eq. (2.2)) & **Remark 4** ($\mathcal{O}_3 \cap \mathcal{O}_1$) | `pairwiseDisjoint_orbit_145`, `tprod_quot_orbitExp`, `hasProd_seriesH`, `coeffH_nonneg`, `coeffH_pos_iff`, `not_injOn_orbitExp_Ici`, `orbit_three_meet_orbit_one` | Product representation over any `[CommRing R] [TopologicalSpace R]`; exact positivity over `ℤ` (`n = 0 ∨ n = 3 ∨ 7 ≤ n`). |
| **Theorem 1** (Section 1 & Section 2.2) | `seriesC_eq_seriesH_mul_seriesB`, `coeff_seriesC_nonneg`, `seriesC_eq_mk_natCast`, `coeff_seriesC_eq_zero_of_lt`, `coeff_seriesC_pos_iff` | Factorization and vanishing over any `CommRing R`; nonnegativity, canonical `ℕ⟦X⟧` lift, and exact support `genPentagonal k ≤ n` for all $k \ge 1$. |
| Section 3, Eqs. (3.1)–(3.6) | `prodOneSubPow_cubicF_eq_cubicP`, `hasProd_cubicF_eq_cubicP`, `hasProd_aDdotSeries_quot`, `aDdotSeries_mul_pentagonalSeries`, `aDdotSeries_eq_cubicP_mul_inv` | Arbitrary `CommRing R` (`TopologicalSpace R` for `HasProd`). |
| Section 3, **Lemma 3** (Eqs. (3.7)–(3.9)) | `pairwiseDisjoint_cubicOrbit_145`, `hasProd_cubicSeriesH`, `cubicCoeffH_nonneg`, `cubicCoeffH_pos_iff` | Product representation over any `[CommRing R] [TopologicalSpace R]`; exact positivity over `ℤ` (`n = 0 ∨ n = 3 ∨ n = 6 ∨ n = 7 ∨ 9 ≤ n`). |
| **Theorem 3** (Section 1 & Section 3) | `cubicSeriesC_eq_cubicSeriesH_mul_seriesB`, `coeff_cubicSeriesC_nonneg`, `cubicSeriesC_eq_mk_natCast`, `coeff_cubicSeriesC_eq_zero_of_lt`, `coeff_cubicSeriesC_pos_iff` | Factorization and vanishing over any `CommRing R`; nonnegativity, canonical `ℕ⟦X⟧` lift, and exact support `genPentagonal k ≤ n` for all $k \ge 1$. |
| **Theorem 2** (Section 1 & Section 4, Eq. (1.5)) | `pNu_pos`, `overlineSeriesC_eq_seriesC_succ_add`, `coeff_overlineSeriesC_nonneg`, `overlineSeriesC_eq_mk_natCast`, `coeff_overlineSeriesC_eq_zero_of_lt`, `coeff_overlineSeriesC_pos_iff` | Shift identity and vanishing over any `CommRing R`; exact support `genPentagonal k + (2 * k + 1) ≤ n` for all $k \ge 1$. |
| **Theorem 4** (Section 1 & Section 4, Eq. (1.6)) | `aDdot_pos`, `hatSeriesC_eq_cubicSeriesC_succ_add`, `coeff_hatSeriesC_nonneg`, `hatSeriesC_eq_mk_natCast`, `coeff_hatSeriesC_eq_zero_of_lt`, `coeff_hatSeriesC_pos_iff` | Shift identity and vanishing over any `CommRing R`; exact support `genPentagonal k + (2 * k + 1) ≤ n` for all $k \ge 1$. |

## Verification

```bash
lake build --no-ansi -q PaperLib.NumberTheory.QSeries.RestrictedPartition PaperLib.NumberTheory.QSeries.Partitions145 PaperLib.NumberTheory.QSeries.PentagonalTail PaperLib.NumberTheory.QSeries.PentagonalTailPositivity Papers.arxiv_2609_25739
lake exe runLinter --no-build PaperLib.NumberTheory.QSeries.RestrictedPartition PaperLib.NumberTheory.QSeries.Partitions145 PaperLib.NumberTheory.QSeries.PentagonalTail PaperLib.NumberTheory.QSeries.PentagonalTailPositivity Papers.arxiv_2609_25739
lake exe module-system PaperLib.NumberTheory.QSeries.RestrictedPartition PaperLib.NumberTheory.QSeries.Partitions145 PaperLib.NumberTheory.QSeries.PentagonalTail PaperLib.NumberTheory.QSeries.PentagonalTailPositivity Papers.arxiv_2609_25739
lake exe axioms --module Papers.arxiv_2609_25739
```
