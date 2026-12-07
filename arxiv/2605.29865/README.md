# Descending Chain Conditions on Leibniz Algebras (`arXiv:2605.29865`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Descending Chain Conditions on Leibniz Algebras* (`arXiv:2605.29865`, source TeX `Final_version_on_descending_chain_conditions.tex`).

All definitions, positive theorems, repaired constructions, and formal counterexamples are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms. Proposition 5.5 is irreparably false under the paper's standing hypotheses and is formally refuted (`Papers.arxiv_2605_29865.proposition55_refuted`); every sound definition, upstream lemma, repaired construction, and independent result in Sections 2–5 is proved in full, with all statement discrepancies documented in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Descending Chain Conditions on Leibniz Algebras*
- **Author(s)**: Calvin Tcheka, Guy R. Biyogmam, Bell Bogmis N. G, Batkam Mbatchou V. Jacky III
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2605.29865 (`arXiv:2605.29865v1`); arXiv math.RA (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map & Paper Correspondence

All paper declarations live strictly inside `namespace Papers.arxiv_2605_29865`, built atop the canonical shared Leibniz algebra library (`PaperLib.Algebra.NonAssociative.Leibniz.{Basic,Ideal,CentralSeries,Series}`, `PaperLib.FieldTheory.RatFunc.Derivative`, and `TauCeti.Algebra.Lie.Sl2.Basic`):

| Module | Paper Coverage & Main Formalized Results |
| :--- | :--- |
| [`Papers/arxiv_2605_29865.lean`](Papers/arxiv_2605_29865/) | Root umbrella importing all submodules below |
| [`Defs.lean`](Papers/arxiv_2605_29865/Defs.lean) | Sections 2–3, 5 definitions & foundational facts: Artinian/Noetherian/`min-◁_{E U}`/`min-◁ U`, `IsSolvableOfDerivedLengthLe`, `IsNilpotentOfClassLe`, Remark 2.2(1) (`IsClassR`, `isClassR_iff_lie_ne_self`, `isClassR_of_isLocallyNilpotent`), `IsSimpleLeibniz` (3-ideal simple Leibniz algebras), class operators (`SubClass`, `ExtClass`, `ResClass`, `QuotClass`, `extClass_isAbelian_iff_isSolvable`), Definition 3.1 & Remark 3.2(1,2,4) (`IsQuasiArtinian`), Definition 5.4 (`leibnizKernelSocle`, `liezationSocle`, `lieComplSocle`, `leibnizSocle`), Definition 5.6(i)–(vii) |
| [`QuasiArtinian.lean`](Papers/arxiv_2605_29865/QuasiArtinian.lean) | Remark 2.2(2) strictness (`Remark22Witness`, `remark22_strictness`), Proposition 3.3 (`isQuasiArtinian_iff_exists_solvable_quotient_and_wf`), Proposition 3.4(1) (`isQuasiArtinian_of_isSolvable`), unconditional Proposition 3.4(2) (`isSolvable_of_isHypercentral_of_isQuasiArtinian`), Corollary 3.5(1)–(2), Theorem 3.6 over arbitrary commutative rings and fields (`isQuasiArtinian_tfae`, `isQuasiArtinian_tfae_of_field`), Proposition 3.8 (`isQuasiArtinian_quotient`, `isQuasiArtinian_quotient_iff`, `isQClosed_isQuasiArtinian`) |
| [`HypercentralCounterexample.lean`](Papers/arxiv_2605_29865/HypercentralCounterexample.lean) | Counterexample `HyperCentralQuotient` to the proof argument in Proposition 3.4(2): `isHypercentral_hyperCentralQuotient`, `iInf_derivedSeries_hyperCentralQuotient_ne_bot`, `not_isSolvable_hyperCentralQuotient` |
| [`ExtensionsAndMinAbelian.lean`](Papers/arxiv_2605_29865/ExtensionsAndMinAbelian.lean) | Theorem 3.9(1)–(2), Corollary 3.10(1)–(2) for both general Leibniz-simple (`IsSimpleLeibniz`) and ideal-simple (`IsSimple`) ideals (`isQuasiArtinian_of_simple_ideal_and_solvable_quotient`, `isQuasiArtinian_of_simple_ideal_and_abelian_quotient`, `isQuasiArtinian_of_idealSimple_and_solvable_quotient`, `isQuasiArtinian_of_idealSimple_and_abelian_quotient`), Proposition 3.13 (`isQuasiArtinian_prod`, `isQuasiArtinian_pi`), Proposition 4.1 inclusion (`isQuotMinSolvable_of_isArtinianLeibniz`), Lemma 4.2 (`quotMinSolvable_iff_quotMinAbelian`), Theorem 4.3 (`isArtinianLeibniz_iff_quotMinAbelian_and_isQuasiArtinian`), Corollary 4.4 (`isArtinianLeibniz_of_isQuasiArtinian_of_quot_mem`, `isArtinianLeibniz_of_isQuasiArtinian_of_isQClosed`) |
| [`Remark37Counterexample.lean`](Papers/arxiv_2605_29865/Remark37Counterexample.lean) | Remark 3.7 raw refutations (`remark37Raw_not_sl2_rep`, `remark37Raw_not_leftLeibniz`), repaired hemisemidirect product `SemidirectSl2Q`, non-`E`-closure (`extClass_semidirectSl2Q`, `not_isEClosed_isQuasiArtinian`), and refutation of Remark 3.2(3) (`remark32_3_refuted`) |
| [`ExamplesAndProp41.lean`](Papers/arxiv_2605_29865/ExamplesAndProp41.lean) | Example 3.11 (`example311Raw_not_leftLeibniz`, `Example311LeftLeibniz`, `example311_idealI_not_isSimple`, `example311_idealI_not_isSimpleLeibniz`), Example 3.12 (`example312Raw_not_leftLeibniz`, `Example312Symmetrized`, `example312_idealI_not_isSimple`, `example312_idealI_not_isSimpleLeibniz`), and Proposition 4.1 strictness (`DirectSumSl2`, `exists_quotMinSolvable_not_isArtinianLeibniz`) |
| [`SubidealsAndSocle.lean`](Papers/arxiv_2605_29865/SubidealsAndSocle.lean) | Definition 5.1 Lie specializations (`isSemisimple_lie_iff`, `isSemisimple_lieIdeal_iff`), Proposition 5.2 (`finiteDimensional_of_isSolvable_of_twoStepCC`, `fg_of_isSolvable_of_twoStepCC`), Remark 5.3(1) quotient & complemented cases, unconditional Remark 5.3(2) (`remark_5_3_two_unique_max_solvable`, `remark_5_3_two_solvableRadical`), Definition 5.4 socle analysis (`atom_ideal_dichotomy`, `mem_leibnizKernel_ideal_iff_compl_invariant`, `leibnizSocle_eq_top_iff`, `isSimple_iff_isSimpleLeibniz_of_compl_semisimple`) |
| [`SocleWitness.lean`](Papers/arxiv_2605_29865/SocleWitness.lean) | Non-Lie split semisimple witness `Sl2SemiDirectQ2` (`sl₂(ℚ) ⋉ ℚ²`: `Sl2SemiDirectQ2.isSemisimple`, `Sl2SemiDirectQ2.isCompl_sl2Subalg`, `Sl2SemiDirectQ2.leibnizSocle_eq_top`, `Sl2SemiDirectQ2.sSup_isAtom_ne_top`) |
| [`PrimeIdeals.lean`](Papers/arxiv_2605_29865/PrimeIdeals.lean) | `WittSl2RatFunc` ideal and 2-step subideal classifications, Definition 5.4 socle `leibnizSocle_wittSl2RatFunc` / `leibnizSocle_wittSl2RatFunc_ne_top`, Proposition 5.5 standing-hypothesis non-vacuity and refutation (`proposition55_standing_nonvacuity`, `proposition55_refuted`), Remark 5.3(1) non-splitting counterexample `WittSl2CentralExt` (`remark53_1_not_split_general`), Remark 5.7(i)–(iv), Proposition 5.8 (`exists_finset_prime_iInf_eq_primeRadicalOver`, `finite_minimalPrimeOver_of_isNoetherian`), Proposition 5.9 (`primeRadical_eq_leibnizKernelIdeal_of_isSemisimple_of_isNoetherian`) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2605_29865
```

## Formalization Notes

### Statement Notes and Counterexamples (`arXiv:2605.29865`)

This section records mathematical statement discrepancies, repaired constructions, and formal counterexamples encountered while formalizing *Descending Chain Conditions on Leibniz Algebras* by Calvin Tcheka, Guy R. Biyogmam, Bell Bogmis N. G, and Batkam Mbatchou V. Jacky III (`arXiv:2605.29865`, compiled source `Final_version_on_descending_chain_conditions.tex`). All counterexamples and repaired theorems are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Proposition 5.5 (`Final_version_on_descending_chain_conditions.tex:947-956`, `arXiv:2605.29865`)

- **Statement in source**: Proposition 5.5 states that any semisimple Leibniz algebra $\mathfrak{g}$ satisfying the descending chain condition decomposes as a direct sum of finitely many simple ideals of a Lie complement $\mathcal{A}$ and simple $\mathcal{A}$-submodules of $\mathrm{Leib}(\mathfrak{g})$ (in particular implying that the Definition 5.4 socle $S = S_1 + S_2$ equals $\mathfrak{g}$).
- **Discrepancy**: Even over a field of characteristic $0$ ($\mathbb{Q}$), for an infinite-dimensional semisimple Lie algebra ($\mathrm{Leib}(\mathfrak{g}) = 0$, hence trivially admitting the Lie complement $\mathcal{A} = \mathfrak{g}$) satisfying both ACC and DCC on two-sided ideals and on 2-step subideals, the Definition 5.4 socle $S_1 + S_2$ can remain a proper ideal and no finite decomposition into simple ideals need exist.
- **Formalization & Counterexample**:
  - Faithful Definition 5.4 socle & non-Lie split semisimple witness: `Defs.lean` defines `leibnizSocle R L A := S₁ + S₂` (`lieComplSocle R L A` plus `leibnizKernelSocle R L`), `SubidealsAndSocle.lean` proves `mem_leibnizKernel_ideal_iff_compl_invariant` (two-sided ideals inside `Leib(L)` correspond 1-to-1 with `A`-submodules), `leibnizSocle_eq_top_iff`, and `isSimple_iff_isSimpleLeibniz_of_compl_semisimple`, and `SocleWitness.lean` constructs the genuine non-Lie split semisimple witness `Sl2SemiDirectQ2 := sl₂(ℚ) ⋉ ℚ²` (`Sl2SemiDirectQ2.isSemisimple`, `Sl2SemiDirectQ2.isCompl_sl2Subalg`, `Sl2SemiDirectQ2.leibnizSocle_eq_top`, contrasted with `Sl2SemiDirectQ2.sSup_isAtom_ne_top`).
  - Standing-hypothesis non-vacuity: `Papers.arxiv_2605_29865.proposition55_standing_nonvacuity` (`PrimeIdeals.lean`), witnessed by `WittSl2RatFunc := sl₂(ℚ(X)) ⋊ ℚ ∂_X`.
  - Formal refutation: `Papers.arxiv_2605_29865.proposition55_refuted` (`PrimeIdeals.lean`), proving `WittSl2RatFunc` is nontrivial, infinite-dimensional over `ℚ`, semisimple as a Lie algebra (`leibnizKernelIdeal ℚ WittSl2RatFunc = ⊥`, `IsSemisimple ℚ`), Artinian (`IsArtinianLeibniz ℚ`), Noetherian (`IsNoetherianLeibniz ℚ`), satisfies both DCC and ACC on 2-step subideals, and admits a Lie complement `A = ⊤`, yet for every Lie complement `A` has `leibnizSocle ℚ WittSl2RatFunc A = wittSl2Ideal.toLeftLeibnizSubalgebra ≠ ⊤` and admits no finite supremum decomposition into simple ideals plus `Leib(L)`.
  - Downstream impact: None — Definition 5.6, Remark 5.7, Proposition 5.8, and Proposition 5.9 do not depend on Proposition 5.5 and are proved unconditionally in `PrimeIdeals.lean`.

### 2. Remark 5.3(1) (`Final_version_on_descending_chain_conditions.tex:928-931`, `arXiv:2605.29865`)

- **Statement in source**: Remark 5.3(1) asserts that if $\mathfrak{g}$ is a semisimple Leibniz algebra, then $\mathfrak{g} \cong \mathcal{A} \oplus \mathrm{Leib}(\mathfrak{g})$ where $\mathcal{A}$ is a semisimple Lie algebra and $\mathrm{Leib}(\mathfrak{g})$ is an $\mathcal{A}$-module.
- **Discrepancy**: While the quotient $\mathfrak{g}/\mathrm{Leib}(\mathfrak{g})$ is unconditionally a semisimple Lie algebra, in infinite dimensions $\mathrm{Leib}(\mathfrak{g})$ need not admit a subalgebra complement $\mathcal{A}$ inside $\mathfrak{g}$.
- **Formalization & Counterexample**:
  - Unconditional quotient & complemented half: `Papers.arxiv_2605_29865.remark_5_3_one_quotient`, `remark_5_3_one_quotient_isSemisimple`, `remark_5_3_one_compl`, and `remark_5_3_one_compl_isSemisimple` (`SubidealsAndSocle.lean`).
  - General non-splitting refutation: `Papers.arxiv_2605_29865.remark53_1_not_split_general` (`PrimeIdeals.lean`) via the central extension `WittSl2CentralExt := WittSl2RatFunc × ℚ` with bracket `⁅(x, a), (y, b)⁆ = (⁅x, y⁆, x.coeff * y.coeff)`, which is semisimple over `ℚ` with 1-dimensional `Leib` admitting no subalgebra complement.

### 3. Remark 3.2(3) (`Final_version_on_descending_chain_conditions.tex:362-363`, `arXiv:2605.29865`)

- **Statement in source**: Remark 3.2(3) asserts that if $I$ is a two-sided ideal of $\mathfrak{g}$ with $\mathfrak{g}/I$ Artinian, then $\mathfrak{g}$ is quasi-Artinian.
- **Discrepancy**: An extension of an arbitrary ideal $I$ by an Artinian quotient need not be quasi-Artinian (cf. Theorem 3.9(1), where $I$ itself is additionally assumed Artinian).
- **Formalization & Counterexample**:
  - Formal refutation: `Papers.arxiv_2605_29865.remark32_3_refuted` (`Remark37Counterexample.lean`), witnessed by `SemidirectSl2Q` and `SemidirectSl2Q.idealH`, where `SemidirectSl2Q ⧸ idealH ≃ sl₂(ℚ)` is 3-dimensional (hence Artinian) yet `¬ IsQuasiArtinian ℚ SemidirectSl2Q`.

### 4. Proposition 3.4(2) Proof Argument (`Final_version_on_descending_chain_conditions.tex:443-446`, `arXiv:2605.29865`)

- **Argument in source**: The proof of Proposition 3.4(2) asserts that hypercentrality of $\mathfrak{g}$ implies $\mathfrak{g}^{(\omega)} = \bigcap_{\alpha < \omega} \mathfrak{g}^{(\alpha)} = 0$.
- **Discrepancy**: A hypercentral Lie (hence left Leibniz) algebra over $\mathbb{Q}$ can satisfy $\bigcap_{k \in \mathbb{N}} \mathfrak{g}^{(k)} \ne 0$ and fail to be solvable.
- **Formalization, Counterexample & Direct Repair**:
  - Counterexample to the intermediate claim: `Papers.arxiv_2605_29865.isHypercentral_hyperCentralQuotient`, `Papers.arxiv_2605_29865.iInf_derivedSeries_hyperCentralQuotient_ne_bot`, and `Papers.arxiv_2605_29865.not_isSolvable_hyperCentralQuotient` (`HypercentralCounterexample.lean`), constructed on the central-glued direct sum `HyperCentralQuotient` of strictly upper triangular nilpotent matrix algebras.
  - Direct unconditional proof of Proposition 3.4(2): `Papers.arxiv_2605_29865.isSolvable_of_isHypercentral_of_isQuasiArtinian` (`QuasiArtinian.lean`) establishes Proposition 3.4(2) unconditionally without assuming $\mathfrak{g}^{(\omega)} = 0$, by passing to a stabilized derived ideal $J = \mathfrak{g}^{(s+1)}$ satisfying $[J, J] = J$ and showing any hypercentral left Leibniz algebra with $[J, J] = J$ is trivial by minimal-ordinal analysis on $\zeta_\alpha(J)$.

### 5. Remark 3.7 Construction (`Final_version_on_descending_chain_conditions.tex:557-565`, `arXiv:2605.29865`)

- **Construction in source**: Remark 3.7 defines linear maps $a(x_\alpha) = x_{\alpha+1}$, $b(x_\alpha) = (\alpha - 1)x_{\alpha-1}$, $c(x_\alpha) = 2\alpha x_\alpha$ on $H = \langle x_\alpha : 0 \ne \alpha \in \mathbb{Q}\rangle$ and sets $[x_\alpha, v] = v(x_\alpha)$, $[v, x_\alpha] = 0$, $[u, v] = u \circ v - v \circ u$ for $u, v \in \{a, b, c\}$.
- **Discrepancies**:
  1. $(a \circ b - b \circ a)(x_\alpha) = -x_\alpha \ne 2\alpha x_\alpha = c(x_\alpha)$, so the raw maps fail $[a, b] = c$ (and also fail to preserve the index set $\mathbb{Q} \setminus \{0\}$).
  2. Setting $[v, x_\alpha] = 0$ with $[x_\alpha, v] = v(x_\alpha)$ violates the left Leibniz identity on `(x_1, a, c)`: `[x_1, [a, c]] = [[x_1, a], c] + [a, [x_1, c]]` fails (`-2 x_2 ≠ 4 x_2`; left Leibniz requires left multiplication by $v$, not right multiplication with zero left action).
- **Formalization & Repair**:
  - Raw refutations: `Papers.arxiv_2605_29865.remark37Raw_not_sl2_rep` and `Papers.arxiv_2605_29865.remark37Raw_not_leftLeibniz` (`Remark37Counterexample.lean`).
  - Repaired counterexample: `SemidirectSl2Q` (underlying space `(ℚ →₀ ℚ) ⊕ sl₂(ℚ)`) equipped with the genuine left-acting hemisemidirect bracket (`⁅v, x_α⁆ = v · x_α`, `⁅x_α, v⁆ = 0`), where `a` (`genA`) maps `x_α ↦ -α x_{α+1}`, `b` (`genB`) maps `x_α ↦ α x_{α-1}`, and `c` (`genC`) maps `x_α ↦ 2α x_α`, yielding `extClass_semidirectSl2Q` and `Papers.arxiv_2605_29865.not_isEClosed_isQuasiArtinian` (`Remark37Counterexample.lean`).

### 6. Example 3.11 (`Final_version_on_descending_chain_conditions.tex:682,687`, `arXiv:2605.29865`)

- **Statements in source**: Defines $[e_2, e_2] = e_1, [e_3, e_3] = e_4, [e_4, e_3] = e_5, [e_5, e_3] = e_6$ (line 682) and states that $I = \langle e_1, e_2\rangle$ is a simple ideal of $\mathfrak{g}$ (line 687).
- **Discrepancies**:
  1. The raw bracket satisfies the right Leibniz identity rather than the left Leibniz identity (`[e_3, [e_3, e_3]] ≠ [[e_3, e_3], e_3] + [e_3, [e_3, e_3]]` on the $e_5$-component).
  2. Under the repaired left-Leibniz orientation `[e_3, e_4] = e_5, [e_3, e_5] = e_6`, `I = \langle e_1, e_2\rangle` is a two-sided ideal of `L`, but it is not simple (`¬ IsSimple` and `¬ IsSimpleLeibniz`) because `\langle e_1\rangle` is a proper nonzero two-sided ideal of `I` (and of `L`) and `[I, I] ≤ Leib(I)`.
- **Formalization & Repair**: `example311Raw_not_leftLeibniz`, `Example311LeftLeibniz`, `Papers.arxiv_2605_29865.example311_idealI_not_isSimple`, `example311_idealI_not_isSimpleLeibniz`, `Example311LeftLeibniz.isArtinianLeibniz`, and `Example311LeftLeibniz.isQuasiArtinian` (`ExamplesAndProp41.lean`).

### 7. Example 3.12 (`Final_version_on_descending_chain_conditions.tex:697-698,702`, `arXiv:2605.29865`)

- **Statements in source**: Defines $[e_1, e_2] = e_1$ and $[e_i, e_3] = e_{i+1}$ ($i \ge 4$) without specifying the reversed brackets (lines 697–698) and states that $I = \langle e_1, e_2\rangle$ is a simple ideal (line 702).
- **Discrepancies**:
  1. Setting `[e_2, e_1] = 0` violates the left Leibniz identity on `(e_1, e_2, e_2)`: `[e_1, [e_2, e_2]] = [[e_1, e_2], e_2] + [e_2, [e_1, e_2]]` fails (`0 ≠ e_1`).
  2. Under the skew-symmetrized Lie algebra `Example312Symmetrized`, `I = \langle e_1, e_2\rangle` is a finite-dimensional (hence quasi-Artinian) two-sided ideal with solvable quotient `L ⧸ I`, so `L` is quasi-Artinian by Theorem 3.9(2) (`Example312Symmetrized.isQuasiArtinian`), yet `I` is not simple (`¬ IsSimple` and `¬ IsSimpleLeibniz`) because `\langle e_1\rangle` is a proper nonzero ideal (`Papers.arxiv_2605_29865.example312_idealI_not_isSimple`, `example312_idealI_not_isSimpleLeibniz`).
- **Formalization & Repair**: `example312Raw_not_leftLeibniz`, `Example312Symmetrized`, `Papers.arxiv_2605_29865.example312_idealI_not_isSimple`, `example312_idealI_not_isSimpleLeibniz`, `Example312Symmetrized.not_isArtinianLeibniz`, and `Example312Symmetrized.isQuasiArtinian` (`ExamplesAndProp41.lean`).
