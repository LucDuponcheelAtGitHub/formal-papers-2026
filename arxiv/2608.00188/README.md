# Formalization of *The Quaternionic Moment Problem* (`arXiv:2608.00188`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Quaternionic Moment Problem*
- **Author(s)**: R. Ben Taher, K. Schmüdgen, E. H. Zerouali
- **Copyright**: Copyright © 2026 R. Ben Taher, K. Schmüdgen, E. H. Zerouali (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.00188 (`arXiv:2608.00188v1`); Journal of Algebra 2026.07.008
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Verification Scope

This directory contains a complete Lean 4 formalization of all mathematical definitions, lemmas, propositions, theorems, corollaries, examples, and remarks in R. Ben Taher, K. Schmüdgen, and E. H. Zerouali, *The Quaternionic Moment Problem* (`arXiv:2608.00188`, `TheQuaternionicMP.tex`), formalized entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

Every declaration lives inside `namespace Papers.arxiv_2608_00188`, using `Quaternion ℝ` (`ℍ`), `C(ℍ, ℍ)`, `MvPolynomial (Fin 4) ℝ`, regular Borel measures `Measure ℍ` / `Measure K`, `Matrix.PosSemidef`, and shared real-algebraic-geometry infrastructure. Small statement discrepancies in the source TeX (such as the constant-term case in Lemma 4.2, the `x_3^3` exponent typo in Theorem 4.11, and the omitted slice-ideal compatibility / `p_0 ≥ 0` hypotheses in Theorem 5.10 and Case 1) are formally disproved by explicit counterexamples in `Errata.lean`, sharply repaired in the main modules, and documented under `## Formalization Notes` below.

## Module Map

### Paper Modules (`Papers/arxiv_2608_00188/`)

| Module | Sections / Source Labels | Summary of Formalized Content |
| :--- | :--- | :--- |
| `QuatPrelims.lean` | §2 (Lemma 2.1), Definition 3.3 | Quaternion conjugation identities, `IsRealQuat`/`IsNonnegRealQuat`, `TwoSidedHSubspace`, hermitian part `hermitianPart`, `herPart{Zero,One,Two,Three}`, two-sided `ℍ`-linear functionals, commutative real `∗`-subalgebra lemma. |
| `QuatChoquet.lean` | §3 (Definitions 3.1–3.4, Proposition 3.5, Corollary 3.6, Theorem 3.7) | Restriction maps to closed `K ⊆ ℍ`, cones `posHerCone`/`quatPosConeOn`, `IsQuatMomentFunctional`/`IsQuatKMomentFun`, hermitian extension (Proposition 3.5), quaternionic Richter–Tchakaloff (Corollary 3.6), quaternionic Choquet (Theorem 3.7), and ambient-`ℍ` descent. |
| `BasicPolySpace.lean` | §4.1 (Definition 4.1–Definition 4.4) | Basic monomials `(q^*)^k q^n`, `basicPolySpace` (`\mathbb{H}^0[q^*, q]`), generator commutativity (Eq. (19)), repaired sphere vanishing lemma (Lemma 4.2), and canonical left `ℍ`-module basis `\mathcal{B}` indexed by `\mathcal{N}` (Theorem 4.3, Definition 4.4). |
| `PolySpacesHermitian.lean` | §4.1–§4.4 (Theorem 4.5–Proposition 4.15) | `coordCMap`/`mvPolyToCMap`, symmetric algebra `\mathbb{R}[x_0, x_1^2 + x_2^2 + x_3^2]`, `\mathbb{H}^0_{\mathbb{R}}[q^*, q]` (Theorem 4.5, Remark 4.6), intermediate spaces `\mathbb{H}^k[q^*, q]` and repaired Theorem 4.11, full space `\mathbb{H}^\infty[q^*, q]` (Theorem 4.13, Remark 4.14), and adaptedness (Proposition 4.15). |
| `BasicMomentProblem.lean` | §5 (Definition 5.1–Theorem 5.10, Cases 1–5) | Riesz functional `L_S`, symmetry criteria (Lemmas 5.2–5.3, Proposition 5.4), `K`-moment sequences (Definition 5.5, Lemma 5.6, Theorem 5.7), spherical lemma (Lemma 5.8), slice characterization (Lemma 5.9), repaired Theorem 5.10, and all five concrete slice families. |
| `GeneralMoments.lean` | §6 (Definition 6.1–Remark 6.3) | Positive cones `polyHerPosCone`, `IsPolyKPositive`/`IsWeaklyPolyKPositive` (Definition 6.1), quaternionic Haviland theorem (Theorem 6.2) for `k ∈ ℕ₀ ∪ {∞}`, and non-algebra / symmetric-module remark (Remark 6.3). |
| `PreorderingMoments.lean` | §7 (Theorem 7.1–Corollary 7.3) | Real polynomial embedding `fullPolyFromMv`, semi-algebraic sets `quatBasicClosedSet`, Schmüdgen preordering theorem (Theorem 7.1), Putinar reduction (Example 7.2), localized Hankel matrices, and Corollary 7.3. |
| `Errata.lean` | Disproofs & non-vacuity witnesses | Standard-Lean-axioms disproofs of literal Definition 3.3, Lemma 4.2, Theorem 4.11 (`x_3^3` typo), Theorem 5.10, and Case 1 (`p_0 ≥ 0`), plus a joint non-vacuity witness on the unit cylinder `K_1`. |

### Reusable `PaperLib` Modules

- `PaperLib/MeasureTheory/Integral/AdaptedChoquet.lean` (adapted subspaces `MeasureTheory.IsAdaptedSubspace` and Choquet's theorem `MeasureTheory.isAdaptedMomentFunctional_tfae` on locally compact Hausdorff spaces, Definition 3.1, Theorem 3.2).
- `PaperLib/Probability/Moments/RichterTchakaloff.lean` (general finite-atomic quadrature theorem `Quadrature.exists_regular_finiteAtomic_eq_integral` for finite-dimensional adapted spaces).
- `PaperLib/Algebra/Order/Positivstellensatz.lean` and `PaperLib/Algebra/Order/QuadraticModule/Basic.lean` (Schmüdgen's and Putinar's Positivstellensätze and Archimedean quadratic modules).

## Formalization Notes

Every mathematical item below is verified by a `0`-`sorry`, standard-Lean-axioms (`propext`, `Classical.choice`, `Quot.sound`) counterexample in `Papers/arxiv_2608_00188/Errata.lean` and sharply repaired in the main modules:

1. **Second-term typo in Definition 3.3 (`TheQuaternionicMP.tex:462`, `arXiv:2608.00188`)**
   - *Source text*: Defines an `\mathbb{H}`-linear functional on a two-sided `\mathbb{H}`-vector space `E` by `L(afb + cgd) = a L(f) b + c L(f) d`.
   - *Formalization note*: The second term `c L(f) d` is a typographical slip for `c L(g) d`: any map `L` satisfying the literally printed equation vanishes identically (`L(0⋅0⋅0 + 1⋅g⋅1) = 0`), contradicting `L(1) = 1`.
   - *Verification & repair*: Literal printed identity refuted by `Papers.arxiv_2608_00188.erratum_defn33_false` (`Errata.lean`); `Papers.arxiv_2608_00188.TwoSidedHLinearMap` (`QuatPrelims.lean`) and downstream linearity predicates use the intended `a L(f) b + c L(g) d`.

2. **Constant term (`p = 0`) in the unit-sphere vanishing lemma, Lemma 4.2 (`TheQuaternionicMP.tex:698–710`, `arXiv:2608.00188`)**
   - *Source text*: States that if `f(q) = \sum_{p=0}^n \sum_{\sigma \in \Sigma} a_{p\sigma} q^p \sigma` (`\Sigma = \{1, \mathrm{i}, \mathrm{j}, \mathrm{k}\}`) vanishes for all `q \in \mathbb{S}`, then `a_{p\sigma} = 0` for all `p, \sigma`.
   - *Counterexample*: Because `q^0 \sigma = \sigma` is independent of `q`, only `b_0 := \sum_{\sigma \in \Sigma} a_{0\sigma} \sigma` must vanish when `p = 0`. Taking `n = 0`, `a_{0,1} = 1`, `a_{0,\mathrm{i}} = \mathrm{i}`, and `a_{0,\mathrm{j}} = a_{0,\mathrm{k}} = 0` gives `f(q) = 1 \cdot 1 + \mathrm{i} \cdot \mathrm{i} = 0` for all `q \in \mathbb{S}` while `a_{0,1} \neq 0`. Notice the paper's own proof sets `b_0 := \sum_{\sigma \in \Sigma} a_{0\sigma} \sigma` (line 718) and only concludes `b_0 = 0` (line 728).
   - *Verification & repair*: Literal statement disproved by `Papers.arxiv_2608_00188.erratum_fqzerolemma_false` (`Errata.lean`); sharp version (`∑ σ, a 0 σ * sigUnit σ = 0` together with `a_{p\sigma} = 0` for `p ≥ 1`) proved in `Papers.arxiv_2608_00188.unitSphere_trig_poly_eq_zero` (`BasicPolySpace.lean`), which suffices in full for Theorem 4.3 (`canonicalBasis`) because `\mathcal{N}` omits `(0, 0, \sigma)` for `\sigma \neq 1`.

3. **Exponent typo `x_3^3` in Theorem 4.11 and `E^k(K)_+` (`TheQuaternionicMP.tex:134, 1294, 1301, 1928`, `arXiv:2608.00188`)**
   - *Source text*: Lines 134 (Eq. (2)), 1294 (Theorem 4.11), 1301 (its proof), and 1928 (`E^k(K)_+`) print `\mathbb{R}[x_0, x_1^2 + x_2^2 + x_3^3]` with `x_3^3` in place of `x_3^2`.
   - *Counterexample*: For `k = 0`, `x_1^2 + x_2^2 + x_3^3` lies in the literally printed right-hand side (`1 \cdot \mathbb{R}[x_0, x_1^2 + x_2^2 + x_3^3]`) yet does not lie in `\mathbb{H}^0[q^*, q]_{\mathrm{her}}`, as seen by lifting to `ℝ[x_0, x_1, x_2, x_3]` and evaluating along `(0, T, 0, \mathrm{i}T)` over `\mathbb{C}[T]`.
   - *Verification & repair*: Literal printed identity disproved by `Papers.arxiv_2608_00188.erratum_herhk_cubic_typo_false` (`Errata.lean`); intended identity over `\mathbb{R}[x_0, x_1^2 + x_2^2 + x_3^2]` (`symmPolySubalg`) proved in `Papers.arxiv_2608_00188.hermitianPart_polySpace` (`PolySpacesHermitian.lean`) and used in `Papers.arxiv_2608_00188.polyHerPosCone` (`GeneralMoments.lean`).

4. **Omitted slice-ideal compatibility in Theorem 5.10 and `p_0(x_0) \ge 0` in Case 1 (`TheQuaternionicMP.tex:1867–1881, 1895–1896`, `arXiv:2608.00188`)**
   - *Source text*: Theorem 5.10 (`TheQuaternionicMP.tex:1867–1881`) states that an `\mathbb{H}`-linear functional `L : \mathbb{H}^0[q^*, q] \to \mathbb{H}` is a `K_h`-moment functional iff `L(p_0 + x_1 p_1 + x_2 p_2 + x_3 p_3) \ge 0` for all `p_0, \dots, p_3 \in \mathbb{R}[x_0]` satisfying `p_0 \ge 0` and `p_0^2 \ge h (p_1^2 + p_2^2 + p_3^2)` on `M_h`. Additionally, Case 1 (`h(x_0) = 1`, `TheQuaternionicMP.tex:1895–1896`) prints `E_+ = \{ p_0 + \sum_{j=1}^3 x_j p_j \in E : p_0^2 \ge p_1^2 + p_2^2 + p_3^2 \}` without `p_0 \ge 0`.
   - *Counterexamples*: Because `L` is defined on `\mathbb{H}^0[q^*, q]` rather than its quotient modulo the ideal `(x_1^2 + x_2^2 + x_3^2 - h(x_0)) \mathbb{H}^0[q^*, q]_{\mathrm{her}}`, testing representatives `p_0 + x_1 p_1 + x_2 p_2 + x_3 p_3` alone misses vanishing on multiples of `x_1^2 + x_2^2 + x_3^2 - h(x_0)`. For `h = 1`, point evaluation `L(f) := f(0)` (`0 \notin K_1`) is two-sided `\mathbb{H}`-linear and maps every qualifying `p_0 + \sum x_j p_j` to `p_0(0) \ge 0`, yet `L(x_1^2 + x_2^2 + x_3^2 - 1) = -1 \ne 0` prevents `L` from being a `K_1`-moment functional. In Case 1, `p_0 = -1, p_1 = p_2 = p_3 = 0` satisfies `p_1^2 + p_2^2 + p_3^2 \le p_0^2` identically on `\mathbb{R}` while evaluating to `-1 < 0` on `K_1`.
   - *Verification & repair*: Literal statements disproved by `Papers.arxiv_2608_00188.erratum_mpK_h_false` and `Papers.arxiv_2608_00188.erratum_case1_p0_nonneg_false` (`Errata.lean`); joint non-vacuity witnessed by `Papers.arxiv_2608_00188.nonvacuity_repaired_mpK_h_cylinder` (`Measure.dirac qI` on `K_1`); repaired equivalences (adding vanishing of `L` on `(x_1^2 + x_2^2 + x_3^2 - h(x_0)) P` and `0 \le p_0(x_0)`) proved in `Papers.arxiv_2608_00188.exists_isQuatKMomentFun_algebraicSliceSet_iff`, `Papers.arxiv_2608_00188.nonneg_on_cylinder_iff`, and `Papers.arxiv_2608_00188.exists_isQuatKMomentFun_cylinder_iff` (`BasicMomentProblem.lean`).
