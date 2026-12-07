# Exact Dominion of the Prism Graph: Enumeration by Congruence Class via Cyclic Words (`arXiv:2601.03488v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Julian Allagan, *"Exact Dominion of the Prism Graph: Enumeration by Congruence Class via Cyclic Words"* (`arXiv:2601.03488v1`, submitted 2026-01-07).

## Formalization Notes

The notes below record localized statement discrepancies encountered when formalizing Julian Allagan, *"Exact Dominion of the Prism Graph: Enumeration by Congruence Class via Cyclic Words"* (`arXiv:2601.03488v1`). All headline enumeration theorems (Theorem 1.1, Theorem 3.1, Corollary 3.6, Corollary 3.8, Theorem 3.13, Proposition 3.16), explicit MDS lists, and Appendix Tables 1–3 (small prisms and $n = 5, 6$ robustness summaries) hold verbatim. Each item below has a formal counterexample and an adjusted formulation proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Lemma 3.4 (No D in minimum words)

- **Compiled statement**: *"If $n \ge 4$ and $w$ is a minimum dominating word for $G_n$, then $w$ contains no $D$."*
- **Note**: The lemma fails for every $n = 4t + 2 \ge 6$ ($t \ge 1$). In the proof of Lemma 3.4, when $w_i = D$ is flanked by $w_{i-1} = w_{i+1} = C$ with $w_{i-2}$ and $w_{i+2}$ complementary singletons (say $B$ and $A$), replacing $w_i = D$ by $A$ leaves $(b, i+1)$ undominated, while replacing it by $B$ leaves $(t, i-1)$ undominated. Concretely, `mod2DWord t` ($(ACBC)^t DC$) has minimum weight $2t + 2 = \gamma(G_{4t+2})$ and contains $D$ at column $4t$.
- **Counterexample**: `no_D_counterexample_mod2` in [DominationAndMod0.lean](Papers/arxiv_2601_03488/DominationAndMod0.lean) proves for every $t \ge 1$ that `IsMinDomWord (mod2DWord t)` holds while `mod2DWord t ⟨4 * t, _⟩ = .D`.
- **Formalization**: `no_D_of_isMinDomWord` in [DominationAndMod0.lean](Papers/arxiv_2601_03488/DominationAndMod0.lean) proves that $D$ is excluded from minimum dominating words whenever $n \ge 4$ and $n \not\equiv 2 \pmod 4$. For $n = 4t + 2 \ge 10$, minimum dominating words containing $D$ form Family I (`IsMod2FamilyI`, cardinality $2n$ in [ModTwoStructure.lean](Papers/arxiv_2601_03488/ModTwoStructure.lean) and [ModTwoCount.lean](Papers/arxiv_2601_03488/ModTwoCount.lean)).

---

### 2. Lemma 3.7 (Classification for odd $n$)

- **Compiled statement**: For every odd $n = 2m + 1 \ge 5$, every minimum dominating word has a unique size-2 gap of monochromatic form $(C, A, A, C)$ or $(C, B, B, C)$.
- **Note**: Each $C$ flanked by singletons forces a row-swap $A \leftrightarrow B$. When $n = 4k + 3$, $m = 2k + 1$ is odd, so traversing the $m$ alternating steps around the cycle swaps parity an odd number of times, forcing the unique size-2 gap to be **mixed** ($(C, A, B, C)$ or $(C, B, A, C)$) rather than monochromatic.
- **Counterexample**: `class_odd_counterexample_mod3` in [OddCase.lean](Papers/arxiv_2601_03488/OddCase.lean) proves for every $k \ge 1$ ($n = 4k + 3 \ge 7$) that `oddMod3Word k` (`B (A C B C)^k`) is minimum dominating with a mixed size-2 gap and no monochromatic size-2 gap.
- **Formalization**: `classification_odd_mod_one` (monochromatic gap for $n = 4k + 1 \ge 5$), `classification_odd_mod_three` (mixed gap for $n = 4k + 3 \ge 7$), and `classification_odd` in [OddCase.lean](Papers/arxiv_2601_03488/OddCase.lean). Corollary 3.8 ($\zeta(G_n) = 2n$ for odd $n \ge 5$) remains valid in both residue classes (`dominion_prismGraph_odd`).

---

### 3. Section 3.4 Intermediate Lemmas (Lemmas 3.9–3.15)

Although Theorem 3.13 ($\zeta(G_n) = n(n+2)$ for $n = 4t + 2 \ge 10$, $t \ge 2$) is true, six intermediate claims in Section 3.4 fail for every $t \ge 2$:

1. **Lemma 3.9 (Two-gap structure)**: Claims every minimum dominating word for $G_{4t+2}$ ($t \ge 2$) is $D$-free with two size-2 gaps. Besides Family I words containing $D$, even among $D$-free words, Family II words contain a size-3 singleton block and **zero** size-2 gaps.
   - **Counterexample**: `mod2_two_gap_counterexample` (`mod2FamilyIIWord t false false`) in [ModTwoFamilyIII.lean](Papers/arxiv_2601_03488/ModTwoFamilyIII.lean).
2. **Lemma 3.10 (Monochromatic size-2 gaps)**: Claims every size-2 gap in a $D$-free minimum dominating word for $G_{4t+2}$ ($t \ge 2$) is monochromatic. Because there are *two* size-2 gaps, both gaps can be mixed (each flipping parity once, restoring cyclic parity consistency).
   - **Counterexample**: `mod2_gap_mono_counterexample` (`mod2FamilyIIIWord t 0 false false`) in [ModTwoFamilyIII.lean](Papers/arxiv_2601_03488/ModTwoFamilyIII.lean).
3. **Lemma 3.12 (Forced backbone segment, using Definition 3.11)**: Claims cutting immediately after a size-2 gap always leaves the next $4t$ letters as a backbone interval $(CACB)^t$ (up to row-swap). In general, the second size-2 gap can occur at any separation along the cycle—even when both size-2 gaps are monochromatic.
   - **Counterexample**: `mod2_backbone_counterexample` (`mod2FamilyIIIWord t 0 false true`) in [ModTwoFamilyIII.lean](Papers/arxiv_2601_03488/ModTwoFamilyIII.lean).
4. **Lemma 3.14 (Trivial stabilizer)**: Claims every $D$-free minimum dominating word for $G_{4t+2}$ ($t \ge 2$) has trivial cyclic stabilizer. Placing the two size-2 gaps antipodally yields a half-period symmetric word invariant under shift $2t + 1 \not\equiv 0 \pmod{4t+2}$.
   - **Counterexample**: `trivial_stab_counterexample` (`halfPeriodMod2Word t`) in [ModTwoFamilyIII.lean](Papers/arxiv_2601_03488/ModTwoFamilyIII.lean).
5. **Lemma 3.15 (Orbit–anchor relation) & anchored-set count $|\mathcal{A}_n| = 2(n+2)$**: Claims every rotation orbit has size $n$ with $2$ anchored monochromatic words and $|\mathcal{A}_n| = 2(n+2)$. The half-period orbit has size $2t + 1 = n/2$ and contains `if Even t then 1 else 0` ($\le 1$) anchored monochromatic words, while the exact count of anchored monochromatic words is $|\mathcal{A}_{4t+2}| = 4t - 2 = n - 4$.
   - **Counterexamples**: `orbit_anchor_counterexample` and `anchor_count_counterexample` in [ModTwoFamilyIII.lean](Papers/arxiv_2601_03488/ModTwoFamilyIII.lean).

- **Adjusted formulation for Theorem 3.13**: [ModTwoStructure.lean](Papers/arxiv_2601_03488/ModTwoStructure.lean), [ModTwoFamilyIII.lean](Papers/arxiv_2601_03488/ModTwoFamilyIII.lean), and [ModTwoCount.lean](Papers/arxiv_2601_03488/ModTwoCount.lean) partition all minimum dominating words of $G_{4t+2}$ ($t \ge 2$) into three pairwise-disjoint families:
  - Family I (`IsMod2FamilyI`, containing one $D$): cardinality $2n$;
  - Family II (`IsMod2FamilyII`, $D$-free with one column of excess supply $2$): cardinality $4n$;
  - Family III (`IsMod2FamilyIII`, $D$-free with column excesses $\le 1$, i.e., two size-2 gaps): cardinality $n(n - 4)$.
  Summing $2n + 4n + n(n-4) = n(n+2)$ proves `dominion_prismGraph_mod_two_ge` and `dominion_prismGraph_mod_two_of_ge_ten` without relying on the six intermediate claims.

---

### 4. Observation 4.2 (Prism trichotomy)

1. **Part (i) factor-of-2 discrepancy**: States $\eta(G_n) = \frac{2}{n}$ when $n \equiv 0 \pmod 4$. Since $\gamma(G_n) = n/2$ and $\zeta(G_n) = 4$, Definition 4.1 gives
   $$\eta(G_n) = \frac{\log_2 4}{n/2} = \frac{2}{n/2} = \frac{4}{n} \neq \frac{2}{n}.$$
   - **Counterexamples**: `obs_trichotomy_mod0_counterexample` (all $n \ge 3$ with $n \equiv 0 \pmod 4$) and `obs_trichotomy_mod0_counterexample_four_mul` ($n = 4k$, $k \ge 1$) in [Flexibility.lean](Papers/arxiv_2601_03488/Flexibility.lean).
   - **Formalization**: `eta_prismGraph_of_mod_zero` proves $\eta(G_n) = 4/n$, and `tendsto_eta_lMod0` confirms $\eta(G_n) \to 0$ as $n \to \infty$ along $n \equiv 0 \pmod 4$.

2. **Part (ii) omitted $n \ge 5$ restriction**: States $\zeta(G_n) = 2n$ and $\rho(G_n) = 1$ *"for all odd $n$"* ($n \equiv 1, 3 \pmod 4$). While $\gamma(G_3) = (3+1)/2 = 2$ holds, $n = 3$ is an exceptional case (Proposition 3.16) with $\zeta(G_3) = 9 \neq 6$ and $\rho(G_3) = 3/2 \neq 1$ (as well as $\eta(G_3) = \log_2 3$ and $\mathcal{E}(G_3) = 3$).
   - **Counterexample**: `obs_trichotomy_odd_three_counterexample` in [Flexibility.lean](Papers/arxiv_2601_03488/Flexibility.lean).
   - **Formalization**: `OddTrichotomy` and `obs_flexibility_trichotomy` in [Flexibility.lean](Papers/arxiv_2601_03488/Flexibility.lean) establish all formulas, asymptotics, and limits sharply for odd $n \ge 5$.

## Source & Attribution

- **Title**: *Exact Dominion of the Prism Graph: Enumeration by Congruence Class via Cyclic Words*
- **Author(s)**: Julian Allagan
- **Copyright**: Copyright © 2026 Julian Allagan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.03488v1 (`arXiv:2601.03488v1`, submitted 2026-01-07); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Code License**: Apache License 2.0 (Apache-2.0) (https://www.apache.org/licenses/LICENSE-2.0)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All formalizable definitions, lemmas, propositions, theorems, corollaries, remarks, observations, explicit lists, and numerical tables in the source preprint (`arXiv:2601.03488v1`) are proved inside `namespace Papers.arxiv_2601_03488` strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatized pillars.

- **Main results verified**: All headline enumeration formulas (Theorem 1.1, Theorem 3.1, Corollary 3.6, Corollary 3.8, Theorem 3.13, Proposition 3.16), small-prism tables and minimum dominating set lists (Table 1, Appendix A.2), flexibility definitions and bounds (Definition 4.1, Sections 4.1–4.3, Section 5), and all 19 graph evaluations and comparative observations in Appendix Tables 2–3 ($n = 5$ and $n = 6$) and Appendix A.4.
- **Discrepancies and repairs**: Intermediate lemmas Lemma 3.4, Lemma 3.7, all six intermediate claims of Section 3.4 (Lemmas 3.9, 3.10, 3.12, 3.14, 3.15, and $|\mathcal{A}_n| = 2(n+2)$), and parts (i)–(ii) of Observation 4.2 contain localized statement discrepancies. Each discrepancy is formally disproved via explicit counterexamples and amended under standard Lean axioms without weakening any main theorem; see `## Formalization Notes`.
- **Numerical entries**: For rational and exact logarithmic invariants in Section 4.3 and Appendix Tables 2–3 ($n = 5$ and $n = 6$), exact identities are proved; for irrational algebraic connectivities of `T_5^bin` and `T_6^bin` and logarithmic/radical rounded decimals in Section 4.3, tight certified rational enclosures (proved via Rayleigh-quotient sum-of-squares lower bounds, test-vector upper bounds, and integer power comparisons) verify the reported 3-decimal values.

## Module Map

| Module | Summary | Key Public Declarations |
|:--- |:--- |:--- |
| [Papers/arxiv_2601_03488.lean](Papers/arxiv_2601_03488/) | Root module exporting all leaves | Re-exports all modules below |
| [Defs.lean](Papers/arxiv_2601_03488/Defs.lean) | Prism/ladder graphs, dominion, cyclic words, forcing | `prismGraph`, `ladderGraph`, `dominion`, `ColLetter`, `IsDomWord`, `IsMinDomWord`, `minDomWordEquivMinDomSet`, `cc_forces_D_of_isDomWord`, `c_forces_comp_of_isDomWord` |
| [DominationAndMod0.lean](Papers/arxiv_2601_03488/DominationAndMod0.lean) | Domination number `γ(G_n)`, `no-D` repair, `n ≡ 0 (mod 4)` | `dominationNumber_prismGraph`, `no_D_counterexample_mod2`, `no_D_of_isMinDomWord`, `classification_mod_zero`, `dominion_prismGraph_mod_zero` |
| [OddCase.lean](Papers/arxiv_2601_03488/OddCase.lean) | Size-2 gaps, `n ≡ 3 (mod 4)` mixed gap, `n ≥ 5` odd count | `IsSize2GapAt`, `class_odd_counterexample_mod3`, `classification_odd_mod_one`, `classification_odd_mod_three`, `classification_odd`, `dominion_prismGraph_odd` |
| [ModTwoStructure.lean](Papers/arxiv_2601_03488/ModTwoStructure.lean) | Excess accounting, ≤1 `D`, three-family partition | `sum_colExcess_mod_two`, `at_most_one_D_of_mod_two`, `IsMod2FamilyI`, `IsMod2FamilyII`, `IsMod2FamilyIII`, `mod2_family_trichotomy`, `isMod2FamilyI_unique_wordShiftBack`, `isMod2FamilyII_unique_wordShiftBack` |
| [ModTwoFamilyIII.lean](Papers/arxiv_2601_03488/ModTwoFamilyIII.lean) | Family III normal form/count and 6 Section 3.4 disproofs | `mod2FamilyIIIWord`, `card_isMod2FamilyIII`, `mod2_two_gap_counterexample`, `mod2_gap_mono_counterexample`, `mod2_backbone_counterexample`, `trivial_stab_counterexample`, `orbit_anchor_counterexample`, `anchor_count_counterexample` |
| [ModTwoCount.lean](Papers/arxiv_2601_03488/ModTwoCount.lean) | Quadratic count, `n = 6` count, main theorem, Table 1 | `card_isMod2FamilyI`, `card_isMod2FamilyII`, `dominion_prismGraph_mod_two_ge`, `twoDMod6Word`, `dominion_prismGraph_six`, `dominion_prismGraph`, `table_small_cases` |
| [FlexibilityDefs.lean](Papers/arxiv_2601_03488/FlexibilityDefs.lean) | Flexibility & composite robustness invariants | `eta`, `flexibilityBase`, `dominionDensity`, `dominatingSetDensity`, `cri`, `sfi`, `minDomOverlap`, `rri`, `maxDomLoad`, `ldi`, `iso_*_eq` |
| [SmallCases.lean](Papers/arxiv_2601_03488/SmallCases.lean) | `n = 3` count, explicit MDS lists, `ζ = 1` rigidity, `L_3` vs `Pr_3` | `rigidity_of_dominion_eq_one`, `prism{3,4,5,8}_mds_list`, `dominion_prismGraph_three`, `ladder_three_vs_prism_three` |
| [RobustnessTable5.lean](Papers/arxiv_2601_03488/RobustnessTable5.lean) | Connected 5-vertex robustness table (`n = 5`) | `fanGraph`, `binTree`, `robustness_table_n5` |
| [RobustnessTable6.lean](Papers/arxiv_2601_03488/RobustnessTable6.lean) | Connected 6-vertex robustness table and observations | `algebraicConnectivity_join_one`, `robustness_table_n6`, `app_robustness_observations` |
| [Flexibility.lean](Papers/arxiv_2601_03488/Flexibility.lean) | Flexibility trichotomy repairs, asymptotics, bounds | `obs_trichotomy_mod0_counterexample`, `obs_trichotomy_odd_three_counterexample`, `obs_flexibility_trichotomy`, `dominionDensity_unbounded`, `prism8_equilibrium_point`, `ladder3_prism3_decimal_bounds` |

## Source-to-Lean Correspondence

| Paper Result | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Section 2: `G_n`, `γ(G)`, `ζ(G)`, word encoding | `prismGraph`, `dominion`, `ColLetter`, `wordWeight`, `wordFinsetEquiv`, `dominion_prismGraph_eq_card_isMinDomWord` | [Defs.lean](Papers/arxiv_2601_03488/Defs.lean) |
| Lemma 2.1 (Local domination constraints) | `isDomWord_iff_isDominatingSet` | [Defs.lean](Papers/arxiv_2601_03488/Defs.lean) |
| Theorem 1.1 (Grinstead–Slater 1991) | `dominationNumber_prismGraph` | [DominationAndMod0.lean](Papers/arxiv_2601_03488/DominationAndMod0.lean) |
| Theorem 3.1 (Exact dominion of the prism) | `dominion_prismGraph` | [ModTwoCount.lean](Papers/arxiv_2601_03488/ModTwoCount.lean) |
| Lemma 3.2 (CC forces doubles) | `cc_forces_D_of_isDomWord` | [Defs.lean](Papers/arxiv_2601_03488/Defs.lean) |
| Lemma 3.3 (Empty column forces complementary neighbors) | `c_forces_bits_of_isDomWord`, `c_forces_comp_of_isDomWord` | [Defs.lean](Papers/arxiv_2601_03488/Defs.lean) |
| Lemma 3.4 (No D in minimum words; counterexample & repair) | `no_D_counterexample_mod2`, `no_D_of_isMinDomWord` | [DominationAndMod0.lean](Papers/arxiv_2601_03488/DominationAndMod0.lean) |
| Lemma 3.5 (Classification for `n ≡ 0 mod 4`) | `classification_mod_zero`, `minDomWordEquivModZero` | [DominationAndMod0.lean](Papers/arxiv_2601_03488/DominationAndMod0.lean) |
| Corollary 3.6 (Count for `n ≡ 0 mod 4`) | `dominion_prismGraph_mod_zero` | [DominationAndMod0.lean](Papers/arxiv_2601_03488/DominationAndMod0.lean) |
| Lemma 3.7 (Classification for odd `n`; counterexample & repair) | `class_odd_counterexample_mod3`, `classification_odd` | [OddCase.lean](Papers/arxiv_2601_03488/OddCase.lean) |
| Corollary 3.8 (Count for odd `n ≥ 5`) | `dominion_prismGraph_odd` | [OddCase.lean](Papers/arxiv_2601_03488/OddCase.lean) |
| Section 3.4 (Lemmas 3.9, 3.10, 3.12, 3.14, 3.15 & anchored-set count) | `mod2_family_trichotomy`, `mod2_two_gap_counterexample`, `mod2_gap_mono_counterexample`, `mod2_backbone_counterexample`, `trivial_stab_counterexample`, `orbit_anchor_counterexample`, `anchor_count_counterexample` | [ModTwoStructure.lean](Papers/arxiv_2601_03488/ModTwoStructure.lean), [ModTwoFamilyIII.lean](Papers/arxiv_2601_03488/ModTwoFamilyIII.lean) |
| Theorem 3.13 (Quadratic dominion for `n ≡ 2 mod 4`, `n ≥ 10`) | `dominion_prismGraph_mod_two_ge`, `dominion_prismGraph_mod_two_of_ge_ten` | [ModTwoCount.lean](Papers/arxiv_2601_03488/ModTwoCount.lean) |
| Proposition 3.16 & Remark 3.17 (Exceptional cases `n = 3, 6`) | `dominion_prismGraph_three`, `twoDMod6Word`, `isMod2FamilyI_twoDMod6Word`, `dominion_prismGraph_six` | [SmallCases.lean](Papers/arxiv_2601_03488/SmallCases.lean), [ModTwoCount.lean](Papers/arxiv_2601_03488/ModTwoCount.lean) |
| Definition 4.1 & Section 4.1 (Normalized flexibility parameters) | `eta`, `flexibilityBase`, `dominionDensity`, `dominionDensity_unbounded` | [FlexibilityDefs.lean](Papers/arxiv_2601_03488/FlexibilityDefs.lean), [Flexibility.lean](Papers/arxiv_2601_03488/Flexibility.lean) |
| Observation 4.2 (Prism trichotomy; counterexamples & repair) | `obs_trichotomy_mod0_counterexample`, `obs_trichotomy_odd_three_counterexample`, `obs_flexibility_trichotomy` | [Flexibility.lean](Papers/arxiv_2601_03488/Flexibility.lean) |
| Section 4.2 (Composite robustness parameters) | `dominatingSetDensity`, `cri`, `sfi`, `minDomOverlap`, `rri`, `maxDomLoad`, `ldi` | [FlexibilityDefs.lean](Papers/arxiv_2601_03488/FlexibilityDefs.lean) |
| Section 4.3 (Verifiable small cases: `L_3` vs `Pr_3`) | `rigidity_of_dominion_eq_one`, `ladder_three_vs_prism_three`, `ladder3_prism3_decimal_bounds` | [SmallCases.lean](Papers/arxiv_2601_03488/SmallCases.lean), [Flexibility.lean](Papers/arxiv_2601_03488/Flexibility.lean) |
| Section 5 (Future directions: `G_8` equilibrium) | `prism8_equilibrium_point` | [Flexibility.lean](Papers/arxiv_2601_03488/Flexibility.lean) |
| Table 1 (Small prisms, `3 ≤ n ≤ 10`) | `table_small_cases` | [ModTwoCount.lean](Papers/arxiv_2601_03488/ModTwoCount.lean) |
| Appendix A.2 (Explicit MDS lists for `n ∈ {3, 4, 5, 8}`) | `prism3_mds_list`, `prism4_mds_list`, `prism5_mds_list`, `prism8_mds_list` | [SmallCases.lean](Papers/arxiv_2601_03488/SmallCases.lean) |
| Table 2 (Connected 5-vertex robustness table, `9` graphs) | `robustness_table_n5` | [RobustnessTable5.lean](Papers/arxiv_2601_03488/RobustnessTable5.lean) |
| Table 3 (Connected 6-vertex robustness table, `10` graphs) | `robustness_table_n6` | [RobustnessTable6.lean](Papers/arxiv_2601_03488/RobustnessTable6.lean) |
| Appendix A.4 (Comparative robustness observations) | `uniform_rigidity_stars_wheels_fans`, `path_six_vs_cycle_six`, `prism_three_vs_k33_load_and_spectral`, `app_robustness_observations` | [RobustnessTable6.lean](Papers/arxiv_2601_03488/RobustnessTable6.lean) |
