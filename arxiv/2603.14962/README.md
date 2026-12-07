# Further Results on the Quadratic Embedding Constants of Corona Graphs (`arXiv:2603.14962`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- In several places the Lean theorems strictly generalize the source statements by removing the auxiliary spectral exclusion `-2 - ψ_H⁻¹(QEC(G)) ∉ ev(A_H)`: `qec_corona_eq_max_coronaGamma`, `qec_corona_eq_max_gamma2_gamma3`, `qec_corona_prop_of_isRegularOfDegree`, and `qec_corona_eq_coronaPsiInv_case_i`/`ii`/`iii` hold unconditionally for all finite graphs `H` (`|V₂| ≥ 1`).
- Two minor display typos in `FBS-Mathematical_Sciences.tex` (line 286 printing `\langle f, f \rangle = 0` instead of `\langle f, f \rangle = 1` in Eq. (9), and line 1111 printing `\gamma_3(\kappa + 1)` instead of `\gamma_3(\kappa + 2)` inside the proof of Theorem 9(i)) are automatically corrected in the corresponding definitions and proofs.
- Joint satisfiability of hypotheses on intended non-degenerate graphs is verified explicitly by `witness_corona_qe_c4` (`K₃ ⊙ K₂,₂`), `witness_corona_non_qe_k33` (`K₂ ⊙ K₃,₃`), and `witness_corona_psi_p3_k1` (`P₃ ⊙ K₁`) in `RegularCorona.lean`.

The notes below record the mathematical statement and proof discrepancies identified while formalizing Ferdi, Edy Tri Baskoro, and Aditya Purwa Santika, *"Further Results on the Quadratic Embedding Constants of Corona Graphs"* (`arXiv:2603.14962`, submitted `2026-03-16`, `FBS-Mathematical_Sciences.tex`). Every item below concerns compiled source text satisfying all standing assumptions of the paper (`G` connected with `|V₁| ≥ 2`, `H` finite with `|V₂| ≥ 1`) and is accompanied by a compiling Lean 4 counterexample on canonical `SimpleGraph` carriers and a sharp amended theorem proved under standard Lean axioms.

---

### 1. Pointwise vs. Maximal Characterization on `Γ₁` (Section 3, Lemma 2, lines 419--438)

- **Compiled statement**: For `λ ∈ Γ₁ = {λ ∈ ℝ | λ ≠ 0 ∧ -2 - λ ∉ ev(A_H)}`, asserts `λ ∈ λ(S) ↔ λ_max = ψ_H⁻¹(QEC(G))`.
- **Note**: Pointwise membership `λ ∈ λ(S) ∩ Γ₁` does not force `λ` (nor equate `λ ∈ λ(S)`) to the global maximum `ψ_H⁻¹(QEC(G))`. Specifically, poles `Q_H(λ) = 0` and non-maximal solutions of `ψ_H(λ) ∈ λ(S_G)` also lie in `λ(S) ∩ Γ₁`, while other points in `Γ₁` do not belong to `λ(S)`.
- **Compiling witness (`CoronaGeneral.lean`)**: `gamma1_nonmax_witness` on `G = K₂` (`SimpleGraph.completeGraph (Fin 2)`) and `H = K₁` (`SimpleGraph.completeGraph (Fin 1)`) shows `-1 ∈ λ(S_{K₂ ⊙ K₁}) ∩ Γ₁` (a pole `Q_{K₁}(-1) = 0`) even though `ψ_{K₁}⁻¹(QEC(K₂)) = -2 + √2 ≠ -1`, while `-3 ∈ Γ₁` satisfies `-3 ∉ λ(S_{K₂ ⊙ K₁})`.
- **Amended formalization (`GammaSpectrum.lean`)**:
  - `mem_qecLagrangeSpectrum_corona_of_mem_gamma1_iff`: `λ ∈ λ(S_{G ⊙ H}) ↔ Q_H(λ) = 0 ∨ (Q_H(λ) ≠ 0 ∧ ψ_H(λ) ∈ λ(S_G))`.
  - `le_coronaPsiInv_qec_of_mem_gamma1`: every `λ ∈ λ(S_{G ⊙ H}) ∩ Γ₁` satisfies `λ ≤ ψ_H⁻¹(QEC(G))`.
  - `isGreatest_gamma1_inter_qecLagrangeSpectrum`: `ψ_H⁻¹(QEC(G))` is the greatest element of `λ(S_{G ⊙ H}) ∩ Γ₁` whenever `ψ_H⁻¹(QEC(G)) ∈ Γ₁`.

---

### 2. Zero-Multiplier `⇒` Implication on `Γ₂` (Section 3, Lemma 3, lines 440--503)

- **Compiled statement**: For `λ ∈ Γ₂ = {0}`, asserts `0 ∈ λ(S) ↔ QEC(G) = 0 ∨ -2 ∈ ev(A_H)`.
- **Note**: In the `(⇒)` proof (lines 458--466), when `-2 ∉ ev(A_H)`, reducing `(D - 0) ξ = (μ/2) 1` on `G` shows only that `0 ∈ λ(S_G)`. Because `QEC(G) = max λ(S_G)` may be strictly positive, `0` can lie in `λ(S_G)` without `QEC(G) = 0`.
- **Compiling counterexample (`CoronaGeneral.lean`)**: `counterexample_lemma_gamma2` takes `G = K₂,₃ ⊙ K₂,₂` (`G.Connected` on `25 ≥ 2` vertices, `QEC(G) > 0`, `0 ∈ λ(S_G)`) and `H = K₁` (`ev(A_{K₁}) = {0}`), showing `0 ∈ Γ₂ ∩ λ(S_{G ⊙ H})` while `QEC(G) ≠ 0` and `-2 ∉ ev(A_H)`.
- **Amended formalization (`GammaPartition.lean`)**:
  - `mem_qecLagrangeSpectrum_corona_of_mem_gamma2_iff`: `0 ∈ λ(S_{G ⊙ H}) ↔ 0 ∈ λ(S_G) ∨ -2 ∈ ev(A_H)`.
  - `mem_qecLagrangeSpectrum_corona_gamma2_iff_of_qec_nonpos`: under `QEC(G) ≤ 0`, recovers `0 ∈ λ(S_{G ⊙ H}) ↔ QEC(G) = 0 ∨ -2 ∈ ev(A_H)`.

---

### 3. Shifted-Eigenvalue `⇒` Implication on `Γ₃` (Section 3, Lemma 4, lines 513--657)

- **Compiled statement**: For `λ ∈ Γ₃ = {λ ∈ ℝ | -2 - λ ∈ ev(A_H) \ {-2}}`, asserts `λ ∈ λ(S) ↔ ∃ x ≠ 0, (A_H + 2 + λ)x = 0 ∧ ⟨1, x⟩ = 0`.
- **Note**: In lines 633--642 of the `(⇒)` proof, the condition `⟨1_{V₁}, ξ_i⟩ = 0` (summing each `ξ_i : V₁ → ℝ` over the base vertex set `V₁`) is used as if it implied `ξ_i ∈ 1_{V₂}^⊥` (summing across the fiber index `i ∈ V₂`). When `ker(A_H + 2 + λ) ∩ 1_{V₂}^⊥ = {0}` and `ξ_o = 0`, the fiber components factor as `ξ_i = x_{0,i} u` where `x_0 ∈ ker(A_H + 2 + λ)` is a main eigenvector (`⟨1_{V₂}, x_0⟩ ≠ 0`) and `u` solves `D_G u = (η/2) 1`, yielding `0 ∈ λ(S_G)`.
- **Compiling counterexample (`CoronaGeneral.lean`)**: `counterexample_lemma_gamma3` takes `G = K₂,₂` (`QEC(G) = 0`, `0 ∈ λ(S_G)`), `H = K₁,₅` (connected star on `6` vertices), and `λ = √5 - 2 ∈ Γ₃` (`-2 - λ = -√5 ∈ ev(A_H)`), showing `λ ∈ λ(S_{G ⊙ H})` while `ker(A_H + √5 I) ∩ 1^⊥ = {0}`.
- **Amended formalization (`GammaSpectrum.lean`)**:
  - `mem_qecLagrangeSpectrum_corona_of_mem_gamma3_iff`: `λ ∈ λ(S_{G ⊙ H}) ↔ (∃ x ≠ 0, (A_H + 2 + λ)x = 0 ∧ ⟨1, x⟩ = 0) ∨ 0 ∈ λ(S_G)`.
  - `mem_qecLagrangeSpectrum_corona_gamma3_iff_of_qec_neg`: when `QEC(G) < 0` (or `0 ∉ λ(S_G)`), the original equivalence holds. Moreover, whenever the second disjunct applies, `-2 - λ` is a main eigenvalue so `λ ≤ ψ_H⁻¹(0) ≤ ψ_H⁻¹(QEC(G))`, and `qec_corona_eq_max_gamma2_gamma3` (Theorem 5) remains valid unconditionally.

---

### 4. Boundary Cases of `γ₃ = -2 - min ev(A_H)` (Section 4, Proposition 6, lines 717--754 and 800--813; Eq. (26) at lines 749--753)

- **Compiled statement**: For `κ`-regular `H` on `n = |V₂| ≥ 1` vertices, asserts `γ₃ = -2 - min ev(A_H)`.
- **Note**: With `γ₃ = max(Γ₃ ∩ λ(S))` and `Γ₃ = {λ | -2 - λ ∈ ev(A_H) \ {-2}}`, two edge cases fail to equal `-2 - min ev(A_H)`:
  1. When `n = 1` (`H = K₁`), `ev(A_{K₁}) = {0}` has no non-main eigenvector, so `Γ₃ ∩ λ(S) = ∅` and `γ₃ = -∞` (`⊥ : EReal`), whereas `-2 - min ev(A_{K₁}) = -2`.
  2. When `min ev(A_H) = -2` (e.g., `H = K₂,₂ ≅ C₄`), `-2` is excluded from `Γ₃` (and sits in `Γ₂` instead), so `γ₃ ≤ -2` (`γ₃ = -2` for `K₂,₂`) whereas `-2 - min ev(A_H) = 0`.
- **Compiling counterexamples (`RegularCorona.lean`)**: `prop_gamma3_subclaim_edge_cases` establishes both discrepancies on `(K₂, K₁)` and `(K₂, K₂,₂)`.
- **Amended formalization (`CoronaGeneral.lean`, `RegularCorona.lean`)**:
  - `coronaGamma3_of_isRegularOfDegree`: `γ₃ = -2 - min ev(A_H)` holds whenever `|V₂| ≥ 2` and `min ev(A_H) ≠ -2`.
  - `qec_corona_of_isRegularOfDegree` & `qec_corona_prop_of_isRegularOfDegree`: `QEC(G ⊙ H) = max (ψ_H⁻¹(QEC(G))) (-2 - min ev(A_H))` holds unconditionally for all `n ≥ 1` (and without needing `-2 - ψ_H⁻¹(QEC(G)) ∉ ev(A_H)`).

---

### 5. Missing Pole Sign Condition in Theorem 9(i) (Section 4, lines 1057--1062)

- **Compiled statement**: Asserts `QEC(G ⊙ H) = -2 - min ev(A_H)` whenever `γ₃ < 0` and `QEC(G) ≤ (γ₃² + γ₃(κ + 2)) / (γ₃(n + 1) + κ + 2)`.
- **Note**: Because `ψ_H` is strictly increasing with inverse `ψ_H⁻¹` mapping `ℝ` onto `(λ_0, ∞)` where `λ_0 = -(κ + 2)/(n + 1)` is the pole of `ψ_H`, the identity `ψ_H⁻¹((γ₃² + γ₃(κ + 2)) / (γ₃(n + 1) + κ + 2)) = γ₃` holds only when `γ₃ > λ_0`, i.e., `0 < γ₃(n + 1) + κ + 2`. When `γ₃(n + 1) + κ + 2 < 0`, `γ₃ < λ_0 < ψ_H⁻¹(QEC(G))` for every `QEC(G) ∈ ℝ`, so `QEC(G ⊙ H) = ψ_H⁻¹(QEC(G)) > γ₃` even when the inequality `QEC(G) ≤ ψ_H(γ₃)` holds; when `γ₃(n + 1) + κ + 2 = 0` (e.g., `H = K_m` for `m ≥ 2`), the denominator vanishes.
- **Compiling counterexamples (`RegularCorona.lean`)**:
  - `counterexample_theoIII_case_i`: `G = K₂`, `H = K₁` (`n = 1`, `κ = 0`, `γ₃ = -2 < 0`, denominator `-2 ≠ 0`, `QEC(K₂) = -1 ≤ 0`), yet `QEC(K₂ ⊙ K₁) = -2 + √2 ≠ -2`.
  - `counterexample_theoIII_case_i_nontrivial`: `G = K₂`, `H = K₂ ⊔ K₂` (`n = 4 ≥ 2`, `κ = 1 ≥ 1`, `min ev(A_H) = -1`, `γ₃ = -1 < 0`, denominator `-2 ≠ 0`, threshold `+1`, `QEC(K₂) = -1 ≤ 1`), yet `QEC(K₂ ⊙ (K₂ ⊔ K₂)) = -4 + √13 ≠ -1`.
- **Amended formalization (`RegularCorona.lean`)**:
  - `qec_corona_eq_gamma3_case_i_repaired` and sharp `qec_corona_eq_gamma3_iff_of_isRegularOfDegree` add the exact positivity hypothesis `0 < γ₃(n + 1) + κ + 2`, while `qec_corona_eq_coronaPsiInv_of_threshold_nonpos` shows that `γ₃(n + 1) + κ + 2 ≤ 0` unconditionally places `G ⊙ H` in the `ψ_H⁻¹(QEC(G))` regime of Theorem 7.

---

### 6. Omitted Singular Regime in Theorem 11 `(⇒)` (Section 5, lines 1226--1236 and 1429--1432)

- **Compiled statement**: For `G` connected (`|V₁| ≥ 2`) and `H` `κ`-regular (`|V₂| ≥ 1`), asserts `QEC(G ⊙ H) = δ₂(D[G ⊙ H]) ↔ QEC(G) = δ₂(D_G)`.
- **Note**: In the `(⇒)` proof (lines 1429--1432), the singular branch `-2 - λ ∈ ev(A_H)` (i.e. `λ ∈ {γ₂, γ₃}`) is noted without resolving whether `QEC(G) = δ₂(D_G)`. Whenever `ψ_H⁻¹(QEC(G)) ≤ -2 - min ev(A_H)` (which requires `|V₂| ≥ 2`), `QEC(G ⊙ H) = -2 - min ev(A_H)` is realized by a zero-sum non-leading eigenvector of `A_H` (Claim 1), forcing `QEC(G ⊙ H) = δ₂(D[G ⊙ H])` even when `QEC(G) ≠ δ₂(D_G)`.
- **Compiling counterexample (`SecondDistanceEigenvalue.lean`)**: `counterexample_thm11_mp` takes `G = P₃` (`QEC(P₃) = -2/3 ≠ δ₂(D_{P₃})`) and `H = K₂,₂ ≅ C₄` (`2`-regular, `min ev(A_H) = -2`, `ψ_H⁻¹(-2/3) < 0`): `QEC(P₃ ⊙ K₂,₂) = 0 = δ₂(D[P₃ ⊙ K₂,₂])` while `QEC(P₃) ≠ δ₂(D_{P₃})`.
- **Amended formalization (`SecondDistanceEigenvalue.lean`)**:
  - `qec_corona_eq_secondDistEigenvalue_of_qec_eq`: `(⇐)` holds unconditionally.
  - `qec_eq_secondDistEigenvalue_of_qec_corona_eq_of_not_mem_adjSpectrum`: `(⇒)` holds under `-2 - QEC(G ⊙ H) ∉ ev(A_H)`.
  - `qec_corona_eq_secondDistEigenvalue_iff_of_isRegularOfDegree`: sharp equivalence `QEC(G ⊙ H) = δ₂(D[G ⊙ H]) ↔ QEC(G) = δ₂(D_G) ∨ ψ_H⁻¹(QEC(G)) ≤ -2 - min ev(A_H)`.

---

### 7. Zero-QEC Corona Eigenvalue Coincidence in Remark 3 (Section 5, lines 1511--1537)

- **Compiled statement**: Asserts that under the assumptions of Theorem 8 and Theorem 9, `QEC(G ⊙ H) = δ₂(D[G ⊙ H])`, stating that `0` (in Theorem 8) and `-2 - min ev(A_H)` (in Theorem 9) correspond to distance eigenvalues arising from `ev(A_H)`.
- **Note**: For Theorem 8(ii) (`QEC(G) ≤ 0`, `min ev(A_H) = -2`) and amended Theorem 9, `-2 - min ev(A_H)` is indeed a distance eigenvalue arising from `ev(A_H)` via Claim 1. Under Theorem 8(i) (`QEC(G) = 0` and `-2 - min ev(A_H) ≤ 0`), however, when `min ev(A_H) > -2`, `-2` does not belong to `ev(A_H)`; hence `0 = ψ_H⁻¹(QEC(G))` equals `δ₂(D[G ⊙ H])` if and only if `QEC(G) = δ₂(D_G)`.
- **Compiling counterexample (`SecondDistanceEigenvalue.lean`)**: `counterexample_remark3_thm8_case_i` takes `G = K₂ + K̄₄` (`SimpleGraph.completeGraph (Fin 2)` joined with `⊥ : SimpleGraph (Fin 4)`, connected on `6` vertices with `QEC(G) = 0` and `0 ∉ ev(D_G)`) and `H = K₁` (`0`-regular, `min ev(A_H) = 0`, `-2 - min ev(A_H) = -2 ≤ 0`): Theorem 8(i) yields `QEC(G ⊙ H) = 0`, yet `QEC(G ⊙ H) ≠ δ₂(D[G ⊙ H])`.
- **Amended formalization (`SecondDistanceEigenvalue.lean`)**:
  - `qec_corona_eq_secondDistEigenvalue_of_minAdj_eq_neg_two` (Theorem 8(ii)).
  - `qec_corona_eq_secondDistEigenvalue_of_theoIII_sharp` (amended Theorem 9).
  - `qec_corona_eq_secondDistEigenvalue_of_qec_eq_zero_repaired` (Theorem 8(i) together with `QEC(G) = δ₂(D_G) ∨ min ev(A_H) = -2`).

## Source & Attribution

- **Title**: *Further Results on the Quadratic Embedding Constants of Corona Graphs*
- **Author(s)**: Ferdi, Edy Tri Baskoro, Aditya Purwa Santika
- **Copyright**: Copyright © 2026 Ferdi, Edy Tri Baskoro, Aditya Purwa Santika (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.14962 (`arXiv:2603.14962v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, corollaries, counterexamples, and finite-graph joint-satisfiability witnesses from the compiled source `FBS-Mathematical_Sciences.tex` (`arXiv:2603.14962`, submitted `2026-03-16`) are formalized in Lean 4 inside `namespace Papers.arxiv_2603_14962` **entirely under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`)—including the cited general corona QEC theorem (`Ferdi-Baskoro-Obata-Santika2025`), proved directly here without external axioms.

Every result is stated directly on canonical shared graph-theoretic and spectral carriers (`SimpleGraph.qec`, `SimpleGraph.IsOfQEClass`, `SimpleGraph.qecLagrangeSpectrum`, `SimpleGraph.distanceMatrix`, `SimpleGraph.corona`, `SimpleGraph.mainEigenvalues`, `SimpleGraph.adjSpectralRadius`). Seven statement/proof discrepancies uncovered during formalization (together with two minor display typos noted below) are recorded with compiling finite-graph counterexamples and sharp repaired equivalents in `## Formalization Notes`.

## Module Architecture

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`CoronaDistance.lean`](Papers/arxiv_2603_14962/CoronaDistance.lean) | Sec. 1 (eq. p. 174), Sec. 2 (eqs. 211--349) | `distEigenvalues`, `firstDistEigenvalue`, `secondDistEigenvalue`, `secondDistEigenvalue_le_qec`, `qec_lt_firstDistEigenvalue`, `qec_eq_secondDistEigenvalue_iff_exists_qecSphere_eigenvector`, `coronaJoinDist`, `dist_corona_eq`, `coronaBlockDistMatrix`, `distanceMatrix_corona_eq_coronaBlockDistMatrix`, `coronaVec`, `IsCoronaReducedLagrange`, `isQECLagrangeSolution_coronaVec_iff`, `corona_distanceMatrix_eigenvector_qecSphere_iff` |
| [`CoronaAnalytic.lean`](Papers/arxiv_2603_14962/CoronaAnalytic.lean) | Sec. 1--4 spectral preliminaries | `adjSpectrum`, `minAdjEigenvalue`, `exists_main_unit_ker_basis_of_ker_inter_ortho_eq_bot`, `exists_zero_sum_eigenvector_minAdjEigenvalue_of_isRegularOfDegree`, `mainEigenvalueFinset`, `mainEigenvalueWeight`, `coronaResolventVec`, `coronaResolventQuad`, `coronaPsi`, `coronaPsi_eq_resolvent_div` |
| [`CoronaPsiInverse.lean`](Papers/arxiv_2603_14962/CoronaPsiInverse.lean) | Sec. 3 (`ψ_H⁻¹`), Sec. 4 regular formulas | `coronaPsiPole`, `coronaPsiInv`, `strictMono_coronaPsiInv`, `coronaPsi_coronaPsiInv`, `coronaPsi_of_isRegularOfDegree`, `coronaPsiPole_of_isRegularOfDegree`, `coronaPsiInv_of_isRegularOfDegree`, `coronaPsiInv_le_iff_of_isRegularOfDegree`, `lt_coronaPsiInv_iff_of_isRegularOfDegree` |
| [`GammaPartition.lean`](Papers/arxiv_2603_14962/GammaPartition.lean) | Sec. 2 (Eq. (16)), Sec. 3 (`Γ₁`, `Γ₂`, `Γ₃`, Lemma 3) | `coronaGamma1Set`, `coronaGamma2Set`, `coronaGamma3Set`, `coronaGammaDetSet`, `coronaGamma`, `coronaGamma2`, `coronaGamma3`, `mem_qecLagrangeSpectrum_corona_of_mem_gamma2_iff`, `mem_qecLagrangeSpectrum_corona_gamma2_iff_of_qec_nonpos` |
| [`GammaSpectrum.lean`](Papers/arxiv_2603_14962/GammaSpectrum.lean) | Sec. 3 (Lemmas 2 and 4) | `mem_qecLagrangeSpectrum_corona_of_mem_gamma1_iff`, `le_coronaPsiInv_qec_of_mem_gamma1`, `isGreatest_gamma1_inter_qecLagrangeSpectrum`, `mem_qecLagrangeSpectrum_corona_of_mem_gamma3_iff`, `mem_qecLagrangeSpectrum_corona_gamma3_iff_of_qec_neg` |
| [`CoronaGeneral.lean`](Papers/arxiv_2603_14962/CoronaGeneral.lean) | Sec. 2 (Thm. 1), Sec. 3 (Thm. 5 & counterexamples), Sec. 4 bridge | `coronaPsiInv_qec_mem_qecLagrangeSpectrum`, `qec_corona_eq_max_coronaGamma`, `qec_corona_eq_max_gamma2_gamma3`, `coronaGamma3_of_isRegularOfDegree`, `qec_corona_of_isRegularOfDegree`, `gamma1_nonmax_witness`, `counterexample_lemma_gamma2`, `counterexample_lemma_gamma3` |
| [`RegularCorona.lean`](Papers/arxiv_2603_14962/RegularCorona.lean) | Sec. 4 (Prop. 6, Thms. 7--9, Cor. 10) | `qec_corona_prop_of_isRegularOfDegree`, `prop_gamma3_subclaim_edge_cases`, `qec_corona_eq_coronaPsiInv_iff_of_isRegularOfDegree`, `qec_corona_eq_coronaPsiInv_case_i`/`ii`/`iii`, `qec_corona_eq_zero_iff_of_isRegularOfDegree`, `qec_corona_eq_gamma3_iff_of_isRegularOfDegree`, `qec_corona_eq_gamma3_case_i_repaired`/`ii`/`iii`, `counterexample_theoIII_case_i`, `counterexample_theoIII_case_i_nontrivial`, `isOfQEClass_corona_iff_of_isRegularOfDegree`, `witness_corona_qe_c4`, `witness_corona_non_qe_k33`, `witness_corona_psi_p3_k1` |
| [`SecondDistanceEigenvalue.lean`](Papers/arxiv_2603_14962/SecondDistanceEigenvalue.lean) | Sec. 5 (Claims 1--2, Thm. 11, Rem. 3) | `exists_zero_sum_eigenvector_adjEigenvalues_of_isRegularOfDegree`, `neg_two_sub_adjEigenvalues_mem_spectrum_corona`, `root_corona_quad_mem_spectrum_of_exists_qecSphere_eigenvector`, `coronaPsiInv_secondDistEigenvalue_mem_spectrum_corona`, `qec_corona_eq_secondDistEigenvalue_of_qec_eq`, `qec_eq_secondDistEigenvalue_of_qec_corona_eq_of_not_mem_adjSpectrum`, `qec_corona_eq_secondDistEigenvalue_iff_of_isRegularOfDegree`, `counterexample_thm11_mp`, `qec_corona_eq_secondDistEigenvalue_of_minAdj_eq_neg_two`, `qec_corona_eq_secondDistEigenvalue_of_theoIII_sharp`, `qec_corona_eq_secondDistEigenvalue_of_qec_eq_zero_repaired`, `counterexample_remark3_thm8_case_i` |

Root re-export umbrella: [`Papers/arxiv-2603.14962.lean`](Papers/arxiv_2603_14962/).

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with:
- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2603_14962'`
- `lake exe axioms --module 'Papers.arxiv_2603_14962'`
